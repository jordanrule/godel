"""Local llama.cpp chat inference; no tokenizer, training stack, or hosted API."""

import json
from pathlib import Path
import re
import time
from urllib.parse import urlparse
import urllib.request

from .core import file_digest, save_json


class InferenceError(RuntimeError):
    pass


class ContextLimit(InferenceError):
    pass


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
    def __init__(self, profile, timeout=30):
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
        if props["model_alias"] != profile["id"] or props["total_slots"] != 1:
            raise ValueError("Server must use the profile's --alias and --parallel 1")
        context = props["default_generation_settings"]["n_ctx"]
        if context != profile["context_tokens"]:
            raise ValueError("Server context differs from model configuration")
        self.meta = {"profile": profile, "server_properties": props}

    def generate(self, prompt, max_tokens, seed, timeout, temperature, schema=None):
        started = time.monotonic()
        messages = [{"role": "user", "content": prompt}]
        # Render/count with the actual server template, including R1/Qwen special tokens.
        rendered = request_json(self.endpoint + "/apply-template", {"messages": messages}, timeout)
        remaining = timeout - (time.monotonic() - started)
        if remaining <= 0:
            raise TimeoutError("Inference deadline during template rendering")
        tokens = request_json(self.endpoint + "/tokenize", {
            "content": rendered["prompt"], "add_special": True, "parse_special": True,
        }, remaining)["tokens"]
        if len(tokens) + max_tokens + 32 > self.profile["context_tokens"]:
            raise ContextLimit("Prompt plus output budget exceeds model context; not truncated")
        remaining = timeout - (time.monotonic() - started)
        if remaining <= 0:
            raise TimeoutError("Inference deadline during token counting")
        payload = {
            "model": self.profile["id"], "messages": messages, "max_tokens": max_tokens,
            "seed": seed, "temperature": temperature, "stream": False,
            "cache_prompt": False, "top_p": 0.95, "top_k": 40, "min_p": 0.0,
            "repeat_penalty": 1.0, "presence_penalty": 0.0, "frequency_penalty": 0.0,
        }
        if schema is not None:
            payload["response_format"] = {
                "type": "json_schema",
                "json_schema": {"name": "proof_search", "strict": True, "schema": schema},
            }
        response = request_json(self.endpoint + "/v1/chat/completions", payload, remaining)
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
        }


def lock_model(path, model_id, endpoint, context, out):
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    loopback(endpoint)
    if Path(path).suffix.lower() != ".gguf" or context < 512:
        raise ValueError("Expected a GGUF file and context of at least 512")
    if not (model_id.startswith("deepseek-ai/DeepSeek-R1-Distill-")
            or model_id.startswith("Qwen/Qwen3-Coder-")):
        raise ValueError("Use a DeepSeek-R1 distill or Qwen3-Coder model ID")
    save_json(out, {"id": model_id, "file": str(Path(path).resolve()),
                    "endpoint": endpoint, "context_tokens": context,
                    "sha256": file_digest(path)})
