import os
import unittest
from unittest.mock import patch

from verus_search.inference import (
    ContextLimit, HostedHTTPError, HostedModel, InferenceError, hosted,
)
from verus_search.runner import load_models

PROFILE = {
    "id": "Qwen/Qwen3-Coder-30B-A3B-Instruct", "backend": "openrouter",
    "endpoint": "https://openrouter.ai/api/v1", "model": "qwen/qwen3-coder-30b-a3b-instruct",
    "provider": "amazon-bedrock", "quantization": "unknown", "context_tokens": 1000,
    "sampling": {"top_p": 0.95, "top_k": 40}, "send_seed": False,
    "proxy_credential": True, "concurrency": 2, "max_retries": 2,
}
LISTING = {"data": {"endpoints": [{
    "provider_name": "Amazon Bedrock", "tag": "amazon-bedrock/us-west-2",
    "quantization": "unknown", "context_length": 1000,
    "supported_parameters": ["max_tokens", "temperature", "top_p", "top_k"],
}]}}


def completion(provider="Amazon Bedrock", finish="stop", prompt=20, generated=5):
    return {"provider": provider, "model": PROFILE["model"],
            "choices": [{"message": {"content": "```rust\n```"}, "finish_reason": finish}],
            "usage": {"prompt_tokens": prompt, "completion_tokens": generated, "cost": 1e-6}}


class Transport:
    def __init__(self, *replies):
        self.replies, self.calls = list(replies), []

    def __call__(self, url, payload, timeout, key):
        self.calls.append((url, payload, key))
        if url.endswith("/endpoints"):
            return LISTING
        reply = self.replies.pop(0)
        if isinstance(reply, Exception):
            raise reply
        return reply


class HostedTests(unittest.TestCase):
    def model(self, *replies, **changes):
        transport = Transport(*replies)
        with patch.dict(os.environ, {}, clear=False):
            os.environ.pop("OPENROUTER_API_KEY", None)
            return HostedModel({**PROFILE, **changes}, request=transport), transport

    def test_endpoint_allowlist(self):
        self.assertEqual(hosted("https://openrouter.ai/api/v1/"), "https://openrouter.ai/api/v1")
        for url in ("http://openrouter.ai/api/v1", "https://evil.example/api",
                    "https://openrouter.ai.evil.example/", "https://u:p@openrouter.ai/",
                    "https://openrouter.ai:8443/"):
            with self.assertRaises(ValueError):
                hosted(url)

    def test_request_pins_provider_without_transforms_or_fallbacks(self):
        model, transport = self.model(completion())
        result = model.generate("prompt", 50, 7, 30, 0.6)
        url, payload, key = transport.calls[-1]
        self.assertTrue(url.endswith("/chat/completions"))
        self.assertEqual(key, "proxy-injected")
        self.assertEqual(payload["transforms"], [])
        self.assertEqual(payload["provider"]["only"], ["amazon-bedrock"])
        self.assertFalse(payload["provider"]["allow_fallbacks"])
        self.assertTrue(payload["provider"]["require_parameters"])
        self.assertNotIn("seed", payload)
        self.assertEqual((payload["temperature"], payload["top_k"]), (0.6, 40))
        self.assertEqual(result["finish_reason"], "stop")
        self.assertEqual(result["client"]["provider"], "Amazon Bedrock")
        self.assertFalse(model.meta["seed_honored"])

    def test_startup_rejects_unsupported_or_drifted_settings(self):
        with self.assertRaisesRegex(ValueError, "does not support"):
            self.model(sampling={"min_p": 0.0})
        with self.assertRaisesRegex(ValueError, "does not support"):
            self.model(send_seed=True)
        with self.assertRaisesRegex(ValueError, "quantization"):
            self.model(quantization="fp8")
        with self.assertRaisesRegex(ValueError, "context"):
            self.model(context_tokens=2000)
        with self.assertRaisesRegex(ValueError, "not uniquely available"):
            self.model(provider="together")
        with self.assertRaisesRegex(ValueError, "API key"):
            self.model(proxy_credential=False)

    def test_unpinned_provider_and_bad_accounting_fail(self):
        model, _ = self.model(completion(provider="Other"))
        with self.assertRaisesRegex(InferenceError, "unpinned"):
            model.generate("p", 50, 1, 30, 0.6)
        model, _ = self.model(completion(prompt=990, generated=50))
        with self.assertRaisesRegex(InferenceError, "context"):
            model.generate("p", 50, 1, 30, 0.6)

    def test_context_rejection_is_context_limit_and_rate_limits_retry(self):
        model, _ = self.model(HostedHTTPError(400, "This endpoint's maximum context length is"))
        with self.assertRaises(ContextLimit):
            model.generate("p", 50, 1, 30, 0.6)
        model, transport = self.model(HostedHTTPError(429, "rate limited"), completion())
        with patch("verus_search.inference.time.sleep"):
            result = model.generate("p", 50, 1, 30, 0.6)
        self.assertEqual([r["status"] for r in result["client"]["retries"]], [429])
        model, _ = self.model(*[HostedHTTPError(503, "down")] * 3)
        with patch("verus_search.inference.time.sleep"), self.assertRaises(HostedHTTPError):
            model.generate("p", 50, 1, 30, 0.6)

    def test_connection_resets_are_retried_and_logged(self):
        import urllib.error
        with patch("verus_search.inference.time.sleep"):
            model, transport = self.model(ConnectionResetError(104, "reset"),
                                          urllib.error.URLError(ConnectionResetError()),
                                          completion())
            result = model.generate("prompt", 50, 7, 30, 0.6)
            self.assertEqual([r["status"] for r in result["client"]["retries"]],
                             ["connection_reset", "connection_reset"])
            model, _ = self.model(*[ConnectionResetError()] * 3)
            with self.assertRaises(ConnectionResetError):
                model.generate("prompt", 50, 7, 30, 0.6)

    def test_reasoning_override_replaces_profile_request_for_one_call(self):
        listing = {"data": {"endpoints": [dict(LISTING["data"]["endpoints"][0], supported_parameters=[
            "max_tokens", "temperature", "top_p", "top_k", "reasoning"])]}}
        with patch.dict(LISTING, listing):
            model, transport = self.model(completion(), completion(), reasoning={"max_tokens": 10})
        model.generate("prompt", 50, 7, 30, 0.6)
        self.assertEqual(transport.calls[-1][1]["reasoning"], {"max_tokens": 10})
        model.generate("prompt", 50, 7, 30, 0.6, reasoning={"enabled": False})
        self.assertEqual(transport.calls[-1][1]["reasoning"], {"enabled": False})

    def test_roles_sharing_a_profile_share_one_client(self):
        import json
        import tempfile
        from pathlib import Path
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "profile.json"
            path.write_text(json.dumps(PROFILE))
            with patch("verus_search.inference.hosted_request", Transport()):
                models, meta = load_models({"models": {"planner": str(path), "coder": None},
                                            "request_timeout": 5})
        self.assertIs(models["planner"], models["coder"])
        self.assertEqual(meta["coder"]["provider_endpoint"]["provider_name"], "Amazon Bedrock")

    def test_reasoning_budget_exact_tag_and_quantization_routing(self):
        listing = {"data": {"endpoints": [
            {"provider_name": "DeepInfra", "tag": "deepinfra/fp8", "quantization": "fp8",
             "context_length": 1000, "supported_parameters":
                 ["max_tokens", "temperature", "top_p", "top_k", "seed", "reasoning"]},
            {"provider_name": "DeepInfra", "tag": "deepinfra/fp8/flex", "quantization": "fp8",
             "context_length": 1000, "supported_parameters": ["max_tokens"]},
        ]}}
        reply = completion(provider="DeepInfra")
        reply["usage"]["completion_tokens_details"] = {"reasoning_tokens": 3}
        transport = Transport(reply)
        original = transport.__call__

        def call(url, payload, timeout, key):
            return listing if url.endswith("/endpoints") else original(url, payload, timeout, key)
        transport.__call__ = call
        model = HostedModel({**PROFILE, "id": "deepseek/any", "provider": "deepinfra/fp8",
                             "quantization": "fp8", "send_seed": True,
                             "reasoning": {"max_tokens": 40}},
                            request=lambda *args: call(*args))
        self.assertEqual(model.meta["provider_endpoint"]["tag"], "deepinfra/fp8")
        result = model.generate("p", 50, 9, 30, 0.6)
        payload = transport.calls[-1][1]
        self.assertEqual(payload["reasoning"], {"max_tokens": 40})
        self.assertEqual(payload["provider"]["quantizations"], ["fp8"])
        self.assertEqual(payload["seed"], 9)
        self.assertEqual(result["client"]["reasoning_tokens"], 3)
        with self.assertRaisesRegex(ValueError, "not uniquely available"):
            HostedModel({**PROFILE, "provider": "deepinfra"}, request=lambda *args: call(*args))

    def test_repository_profile_is_well_formed(self):
        import json
        from pathlib import Path
        profile = json.loads(Path("configs/profiles/qwen3-coder-30b-openrouter.json").read_text())
        config = json.loads(Path("configs/qwen-openrouter.json").read_text())
        self.assertEqual(config["models"]["planner"], "configs/profiles/qwen3-coder-30b-openrouter.json")
        self.assertEqual(profile["backend"], "openrouter")
        self.assertFalse(profile["send_seed"])
        self.assertEqual(hosted(profile["endpoint"]), profile["endpoint"])


if __name__ == "__main__":
    unittest.main()
