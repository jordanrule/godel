from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import tempfile
from threading import Lock, Thread
import time
import unittest
from unittest.mock import patch

from verus_search.core import file_digest
from verus_search.inference import (
    InferenceError, InferenceTimeout, LocalModel, lock_model, loopback, request_json,
)
from verus_search.runner import load_models


class EndpointTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.file = Path(self.tmp.name) / "fixture.gguf"
        self.file.write_bytes(b"synthetic protocol fixture, not model weights")
        self.requests = []
        test = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                self.reply()

            def do_POST(self):
                self.reply()

            def reply(self):
                body = self.rfile.read(int(self.headers.get("Content-Length", "0")))
                value = json.loads(body) if body else None
                test.requests.append((self.path, value))
                if self.path == "/redirect":
                    self.send_response(302)
                    self.send_header("Location", "https://example.com/")
                    self.end_headers()
                    return
                values = {
                    "/props": {"model_path": str(test.file), "default_generation_settings": {"n_ctx": 512},
                               "build_info": "b1234-ee4671584", "total_slots": 1,
                               "model_alias": "deepseek-ai/DeepSeek-R1-Distill-Qwen-7B"},
                    "/slots": [{"id": 0, "n_ctx": 512}],
                    "/apply-template": {"prompt": "<BOS>user<SEP>assistant<think>"},
                    "/tokenize": {"tokens": list(range(20))},
                    "/v1/chat/completions": {
                        "choices": [{"message": {"content": '{"actions":[]}',
                                                "reasoning_content": "private local reasoning"},
                                     "finish_reason": "stop"}],
                        "usage": {"prompt_tokens": 20, "completion_tokens": 9},
                    },
                }
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.end_headers()
                self.wfile.write(json.dumps(values[self.path]).encode())

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.thread = Thread(target=self.server.serve_forever)
        self.thread.start()
        self.addCleanup(self.stop)
        self.endpoint = f"http://127.0.0.1:{self.server.server_port}"
        self.profile = {"id": "deepseek-ai/DeepSeek-R1-Distill-Qwen-7B", "file": str(self.file),
                        "sha256": file_digest(self.file), "endpoint": self.endpoint,
                        "context_tokens": 512}

    def stop(self):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join()

    def test_local_chat_template_accounting_and_reasoning_round_trip(self):
        model = LocalModel(self.profile)
        response = model.generate("prove goal", 100, 42, 10, .6)
        self.assertEqual(response["reasoning_content"], "private local reasoning")
        self.assertEqual(response["usage"]["completion_tokens"], 9)
        tokenize = next(value for path, value in self.requests if path == "/tokenize")
        self.assertTrue(tokenize["add_special"])
        self.assertTrue(tokenize["parse_special"])
        completion = next(value for path, value in self.requests if path.endswith("completions"))
        self.assertNotIn("response_format", completion)
        self.assertEqual(completion["max_tokens"], 100)
        self.assertTrue(completion["cache_prompt"])
        self.assertEqual(response["client"]["prompt_tokens"], 20)
        self.assertGreaterEqual(response["client"]["queue_seconds"], 0)
        self.assertEqual(model.meta["slot_contexts"], [512])

    def test_context_limit_stops_before_generation(self):
        model = LocalModel(self.profile)
        with self.assertRaisesRegex(InferenceError, "context"):
            model.generate("too large", 500, 42, 10, .6)
        self.assertFalse(any(path.endswith("completions") for path, _ in self.requests))

    def test_wrong_model_context_or_hash_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "context"):
            LocalModel(dict(self.profile, context_tokens=1024))
        with self.assertRaisesRegex(ValueError, "hash"):
            LocalModel(dict(self.profile, sha256="0" * 64))
        with self.assertRaisesRegex(ValueError, "parallel"):
            LocalModel(dict(self.profile, slots=4))
        other = Path(self.tmp.name) / "other.gguf"
        other.write_bytes(self.file.read_bytes())
        with self.assertRaisesRegex(ValueError, "wrong GGUF"):
            LocalModel(dict(self.profile, file=str(other)))

    def test_redirect_never_leaves_loopback(self):
        with self.assertRaises(InferenceError):
            request_json(self.endpoint + "/redirect", None, 2)

    def test_model_lock_is_immutable_and_does_not_download(self):
        out = Path(self.tmp.name) / "profile.json"
        lock_model(self.file, self.profile["id"], self.endpoint, 512, out)
        self.assertEqual(json.loads(out.read_text())["sha256"], self.profile["sha256"])
        with self.assertRaises(FileExistsError):
            lock_model(self.file, self.profile["id"], self.endpoint, 512, out)

    def test_single_model_role_fallback_reuses_the_same_client(self):
        path = Path(self.tmp.name) / "r1.json"
        path.write_text(json.dumps(self.profile))
        models, meta = load_models({"models": {"planner": str(path), "coder": None},
                                    "request_timeout": 10})
        self.assertIs(models["planner"], models["coder"])
        self.assertEqual(meta["planner"], meta["coder"])

    def test_roles_with_different_profile_paths_share_endpoint_admission(self):
        paths = [Path(self.tmp.name) / f"role-{i}.json" for i in range(2)]
        for path in paths:
            path.write_text(json.dumps(self.profile))
        models, _ = load_models({"models": dict(zip(("planner", "coder"), map(str, paths))),
                                "request_timeout": 10, "inference_concurrency": 1})
        self.assertIs(models["planner"], models["coder"])
        self.assertEqual(sum(path == "/props" for path, _ in self.requests), 1)

    def test_per_slot_context_and_admission_capacity_are_checked(self):
        original = request_json

        def wrong_slots(url, payload, timeout):
            if url.endswith("/slots"):
                return [{"id": 0, "n_ctx": 128}]
            return original(url, payload, timeout)

        with patch("verus_search.inference.request_json", side_effect=wrong_slots):
            with self.assertRaisesRegex(ValueError, "per-slot context"):
                LocalModel(self.profile)
        for cap in (0, 2, True):
            with self.assertRaisesRegex(ValueError, "concurrency"):
                LocalModel(self.profile, concurrency=cap)

    def test_admission_timeout_never_sends_or_reserves_a_generation(self):
        model = LocalModel(self.profile)
        self.assertTrue(model.admission.acquire(blocking=False))
        try:
            before = len(self.requests)
            with self.assertRaises(InferenceTimeout) as caught:
                model.generate("queued", 10, 42, .01, .6)
            self.assertEqual(caught.exception.stage, "slot admission")
            self.assertFalse(caught.exception.generation_started)
            self.assertGreater(caught.exception.queue_seconds, 0)
            self.assertEqual(len(self.requests), before)
        finally:
            model.admission.release()
        self.assertEqual(model.generate("ready", 10, 42, 10, .6)["finish_reason"], "stop")

    def test_concurrent_calls_never_exceed_slot_capacity(self):
        model = LocalModel(self.profile)
        lock = Lock()
        active = maximum = 0

        def generation(*args):
            nonlocal active, maximum
            with lock:
                active += 1
                maximum = max(active, maximum)
            time.sleep(.02)
            with lock:
                active -= 1
            return "finished"

        with patch.object(model, "_generate", side_effect=generation):
            with ThreadPoolExecutor(max_workers=3) as pool:
                values = list(pool.map(lambda i: model.generate("p", 10, i, 1, .6), range(3)))
        self.assertEqual(values, ["finished"] * 3)
        self.assertEqual(maximum, 1)

    def test_http_timeout_records_exact_stage_and_releases_admission(self):
        model = LocalModel(self.profile)
        original = request_json
        for endpoint, stage, generated in (
            ("/apply-template", "template rendering", False),
            ("/tokenize", "token counting", False),
            ("/v1/chat/completions", "generation", True),
        ):
            def timeout(url, payload, seconds):
                if url.endswith(endpoint):
                    raise TimeoutError("synthetic slow HTTP")
                return original(url, payload, seconds)

            with self.subTest(stage=stage), \
                 patch("verus_search.inference.request_json", side_effect=timeout):
                with self.assertRaises(InferenceTimeout) as caught:
                    model.generate("prove", 10, 42, 10, .6)
                self.assertEqual(caught.exception.stage, stage)
                self.assertEqual(caught.exception.generation_started, generated)
            self.assertTrue(model.admission.acquire(blocking=False))
            model.admission.release()

    def test_model_lock_records_multiple_slots_and_rejects_bad_counts(self):
        out = Path(self.tmp.name) / "p4.json"
        lock_model(self.file, self.profile["id"], self.endpoint, 512, out, slots=4)
        self.assertEqual(json.loads(out.read_text())["slots"], 4)
        for bad in (0, -1, True):
            with self.assertRaisesRegex(ValueError, "slots"):
                lock_model(self.file, self.profile["id"], self.endpoint, 512,
                           Path(self.tmp.name) / "invalid.json", slots=bad)


class LoopbackTests(unittest.TestCase):
    def test_remote_urls_userinfo_and_lookalikes_are_rejected(self):
        for url in ("https://127.0.0.1:8080", "http://example.com", "http://localhost.example.com",
                    "http://localhost@evil.example", "http://user:password@localhost"):
            with self.assertRaises(ValueError):
                loopback(url)

    def test_request_disables_environment_proxy(self):
        with patch("verus_search.inference.urllib.request.ProxyHandler") as proxy, \
             patch("verus_search.inference.urllib.request.build_opener"):
            with self.assertRaises((TypeError, ValueError)):
                request_json("http://127.0.0.1:8080/props", None, 1)
            proxy.assert_called_once_with({})


if __name__ == "__main__":
    unittest.main()
