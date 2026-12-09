"""Local llama.cpp chat inference; no tokenizer, training stack, or hosted API."""

import json
from pathlib import Path
import re
from threading import BoundedSemaphore
import time
import urllib.error
from urllib.parse import urlparse
import urllib.request

from .core import file_digest, save_json


class InferenceError(RuntimeError):
    pass


class ContextLimit(InferenceError):
    pass


class InferenceTimeout(InferenceError):
    def __init__(self, stage, generation_started, queue_seconds=0):
        super().__init__(f"Inference timeout during {stage}")
        self.stage = stage
        self.generation_started = generation_started
        self.queue_seconds = queue_seconds


RUNTIME_COMMIT = "ee4671584cbb7da8a281e7ee846c61083fb63f58"


def loopback(url):
    parsed = urlparse(url)
    if (parsed.scheme != "http" or parsed.hostname not in ("127.0.0.1", "localhost", "::1")
            or parsed.username or parsed.password or parsed.query or parsed.fragment):
        raise ValueError("Only plain loopback HTTP inference URLs are permitted")
    return url.rstrip("/")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise InferenceError("Inference redirects are forbidden")


def request_json(url, payload, timeout):
    loopback(url)
    request = urllib.request.Request(
        url, data=json.dumps(payload).encode() if payload is not None else None,
        headers={"Content-Type": "application/json"},
    )
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
    with opener.open(request, timeout=timeout) as response:
        body = response.read(32 * 1024 * 1024 + 1)
        if len(body) > 32 * 1024 * 1024:
            raise InferenceError("Inference response exceeded 32 MiB")
        return json.loads(body)


class LocalModel:
    def __init__(self, profile, timeout=30, concurrency=None):
        self.profile = profile
        self.endpoint = loopback(profile["endpoint"])
        if not re.fullmatch(r"[a-f0-9]{64}", profile.get("sha256", "")):
            raise ValueError("Lock the local GGUF SHA256 before inference")
        if file_digest(profile["file"]) != profile["sha256"]:
            raise ValueError("GGUF hash mismatch")
        props = request_json(self.endpoint + "/props", None, timeout)
        if RUNTIME_COMMIT[:7] not in props["build_info"]:
            raise ValueError("llama.cpp server build does not match the pinned commit")
        if Path(props["model_path"]).resolve() != Path(profile["file"]).resolve():
            raise ValueError("Server is serving the wrong GGUF")
        if props["model_alias"] != profile["id"] or props["total_slots"] != profile.get("slots", 1):
            raise ValueError("Server must use the profile's --alias and --parallel <slots>")
        context = props["default_generation_settings"]["n_ctx"]
        if context != profile["context_tokens"]:
            raise ValueError("Server context differs from model configuration")
        slots = request_json(self.endpoint + "/slots", None, timeout)
        if (not isinstance(slots, list) or len(slots) != props["total_slots"]
                or any(s.get("n_ctx") != context for s in slots)):
            raise ValueError("Server per-slot context differs from model configuration")
        concurrency = props["total_slots"] if concurrency is None else concurrency
        if (type(concurrency) is not int or not 1 <= concurrency <= props["total_slots"]):
            raise ValueError("Inference concurrency must be between 1 and the server slot count")
        self.admission = BoundedSemaphore(concurrency)
        self.meta = {"profile": profile, "server_properties": props,
                     "slot_contexts": [s["n_ctx"] for s in slots], "concurrency": concurrency}

    def generate(self, prompt, max_tokens, seed, timeout, temperature):
        started = time.monotonic()
        if timeout <= 0 or not self.admission.acquire(timeout=max(0, timeout)):
            raise InferenceTimeout("slot admission", False, time.monotonic() - started)
        queued = time.monotonic() - started

        def request(path, payload):
            stage = {"/apply-template": "template rendering", "/tokenize": "token counting",
                     "/v1/chat/completions": "generation"}[path]
            remaining = timeout - (time.monotonic() - started)
            if remaining <= 0:
                raise InferenceTimeout(stage, False, queued)
            try:
                return request_json(self.endpoint + path, payload, remaining)
            except (TimeoutError, urllib.error.URLError) as error:
                if isinstance(error, urllib.error.URLError) and not isinstance(error.reason, TimeoutError):
                    raise
                raise InferenceTimeout(stage, stage == "generation", queued) from error

        try:
            return self._generate(prompt, max_tokens, seed, temperature, request,
                                  started, queued)
        finally:
            self.admission.release()

    def _generate(self, prompt, max_tokens, seed, temperature, request, started, queued):
        messages = [{"role": "user", "content": prompt}]
        # Render/count with the actual server template, including R1/Qwen special tokens.
        rendered = request("/apply-template", {"messages": messages})
        tokens = request("/tokenize", {
            "content": rendered["prompt"], "add_special": True, "parse_special": True,
        })["tokens"]
        if len(tokens) + max_tokens + 32 > self.profile["context_tokens"]:
            raise ContextLimit("Prompt plus output budget exceeds model context; not truncated")
        payload = {
            "model": self.profile["id"], "messages": messages, "max_tokens": max_tokens,
            "seed": seed, "temperature": temperature, "stream": False,
            "cache_prompt": True, "top_p": 0.95, "top_k": 40, "min_p": 0.0,
            "repeat_penalty": 1.0, "presence_penalty": 0.0, "frequency_penalty": 0.0,
        }
        response = request("/v1/chat/completions", payload)
        choice = response["choices"][0]
        usage = response["usage"]
        if type(usage["completion_tokens"]) is not int or usage["completion_tokens"] < 0:
            raise InferenceError("Server omitted valid completion-token accounting")
        if type(usage["prompt_tokens"]) is not int or usage["prompt_tokens"] < 0:
            raise InferenceError("Server omitted valid prompt-token accounting")
        return {
            "content": choice["message"].get("content") or "",
            "reasoning_content": choice["message"].get("reasoning_content"),
            "finish_reason": choice["finish_reason"], "usage": usage, "raw": response,
            "client": {"queue_seconds": queued, "seconds": time.monotonic() - started,
                       "prompt_tokens": len(tokens)},
        }


def lock_model(path, model_id, endpoint, context, out, slots=1):
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    loopback(endpoint)
    if Path(path).suffix.lower() != ".gguf" or context < 512:
        raise ValueError("Expected a GGUF file and context of at least 512")
    if type(slots) is not int or slots < 1:
        raise ValueError("slots must be a positive integer")
    if not (model_id.startswith("deepseek-ai/DeepSeek-R1-Distill-")
            or model_id.startswith("Qwen/Qwen3-Coder-")):
        raise ValueError("Use a DeepSeek-R1 distill or Qwen3-Coder model ID")
    save_json(out, {"id": model_id, "file": str(Path(path).resolve()),
                    "endpoint": endpoint, "context_tokens": context,
                    "slots": slots,
                    "sha256": file_digest(path)})
