"""Hosted chat inference through OpenRouter, pinned to one provider endpoint; no fallbacks."""

import json
import os
import re
from threading import BoundedSemaphore
import time
import urllib.error
from urllib.parse import urlparse
import urllib.request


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


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise InferenceError("Inference redirects are forbidden")




HOSTED_HOSTS = ("openrouter.ai",)
HOSTED_PARAMETERS = ("temperature", "top_p", "top_k", "min_p", "seed", "repetition_penalty",
                     "presence_penalty", "frequency_penalty")
RETRY_STATUSES = (429, 500, 502, 503, 504)


def hosted(url):
    parsed = urlparse(url)
    if (parsed.scheme != "https" or parsed.hostname not in HOSTED_HOSTS
            or parsed.port not in (None, 443) or parsed.username or parsed.password
            or parsed.query or parsed.fragment):
        raise ValueError("Hosted inference must use an allowlisted HTTPS endpoint")
    return url.rstrip("/")


class HostedHTTPError(InferenceError):
    def __init__(self, code, detail):
        super().__init__(f"Hosted inference HTTP {code}: {detail[:2000]}")
        self.code, self.detail = code, detail


def hosted_request(url, payload, timeout, key):
    """HTTPS through the environment's proxy (no redirects); errors carry status and body."""
    hosted(url)
    request = urllib.request.Request(
        url, data=json.dumps(payload).encode() if payload is not None else None,
        headers={"Content-Type": "application/json", "Authorization": "Bearer " + key},
    )
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(request, timeout=timeout) as response:
            body = response.read(32 * 1024 * 1024 + 1)
    except urllib.error.HTTPError as error:
        detail = error.read(64 * 1024).decode(errors="replace")
        raise HostedHTTPError(error.code, detail) from None
    if len(body) > 32 * 1024 * 1024:
        raise InferenceError("Inference response exceeded 32 MiB")
    return json.loads(body)


def context_error(detail):
    return re.search(r"context|too long|maximum.*tokens|token limit", detail, re.I) is not None


class HostedModel:
    """OpenRouter chat completions pinned to one provider; no fallbacks or prompt transforms.

    Context is never truncated: `transforms: []` disables OpenRouter's middle-out
    compression and provider over-length rejections (which generate nothing) become
    ContextLimit. `context_tokens` must equal the provider's listed context. Sampling
    parameters the pinned provider does not support are refused at startup, not dropped.
    """

    def __init__(self, profile, timeout=30, concurrency=None, request=None):
        self.profile = profile
        self.request = request or hosted_request
        self.endpoint = hosted(profile["endpoint"])
        self.key = os.environ.get(profile.get("api_key_env", "OPENROUTER_API_KEY")) or (
            "proxy-injected" if profile.get("proxy_credential") else None)
        if not self.key:
            raise ValueError("Set the API key variable, or mark the profile proxy_credential")
        if not profile.get("provider") or not profile.get("model"):
            raise ValueError("Hosted profiles must pin a model slug and one provider")
        sampling = profile.get("sampling", {})
        if set(sampling) - set(HOSTED_PARAMETERS):
            raise ValueError("Unsupported sampling parameter in hosted profile")
        listing = self.request(f"{self.endpoint}/models/{profile['model']}/endpoints", None,
                               timeout, self.key)["data"]
        # An exact endpoint tag (e.g. "deepinfra/fp8") wins over a provider-slug prefix.
        matches = ([e for e in listing["endpoints"] if e.get("tag") == profile["provider"]]
                   or [e for e in listing["endpoints"]
                       if e.get("tag", "").split("/")[0] == profile["provider"]])
        if len(matches) != 1:
            raise ValueError(f"Pinned provider {profile['provider']} is not uniquely available")
        endpoint = matches[0]
        sent = (set(sampling) | {"max_tokens"} | ({"seed"} if profile.get("send_seed") else set())
                | ({"reasoning"} if profile.get("reasoning") is not None else set()))
        missing = sent - set(endpoint.get("supported_parameters", []))
        if missing:
            raise ValueError(f"Pinned provider does not support: {sorted(missing)}")
        if endpoint["context_length"] != profile["context_tokens"]:
            raise ValueError("Provider context differs from the profile's context_tokens")
        if (profile.get("quantization") is not None
                and endpoint.get("quantization") != profile["quantization"]):
            raise ValueError("Provider quantization differs from the profile")
        concurrency = profile.get("concurrency", 1) if concurrency is None else concurrency
        if type(concurrency) is not int or concurrency < 1:
            raise ValueError("Inference concurrency must be a positive integer")
        self.admission = BoundedSemaphore(concurrency)
        self.meta = {"profile": profile, "backend": "openrouter", "provider_endpoint": endpoint,
                     "listed_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                     "seed_honored": bool(profile.get("send_seed")),
                     "concurrency": concurrency}

    def generate(self, prompt, max_tokens, seed, timeout, temperature, reasoning=None):
        """`reasoning` overrides the profile's reasoning request for this call only."""
        started = time.monotonic()
        if timeout <= 0 or not self.admission.acquire(timeout=max(0, timeout)):
            raise InferenceTimeout("admission", False, time.monotonic() - started)
        queued = time.monotonic() - started
        try:
            return self._generate(prompt, max_tokens, seed, temperature, timeout, started, queued,
                                  reasoning)
        finally:
            self.admission.release()

    def _generate(self, prompt, max_tokens, seed, temperature, timeout, started, queued,
                  reasoning=None):
        profile = self.profile
        payload = {
            "model": profile["model"], "messages": [{"role": "user", "content": prompt}],
            "max_tokens": max_tokens, "stream": False, "transforms": [],
            "usage": {"include": True},
            **profile.get("sampling", {}), "temperature": temperature,
            "provider": {"only": [profile["provider"]], "order": [profile["provider"]],
                         "allow_fallbacks": False, "require_parameters": True,
                         "data_collection": profile.get("data_collection", "deny")},
        }
        if profile.get("quantization") not in (None, "unknown"):
            payload["provider"]["quantizations"] = [profile["quantization"]]
        if profile.get("reasoning") is not None:
            # Thinking budget (or {"enabled": false}); reasoning counts against max_tokens.
            payload["reasoning"] = profile["reasoning"] if reasoning is None else reasoning
        if profile.get("send_seed"):
            payload["seed"] = seed
        retries = []
        while True:
            remaining = timeout - (time.monotonic() - started)
            if remaining <= 0:
                raise InferenceTimeout("generation", False, queued)
            try:
                response = self.request(self.endpoint + "/chat/completions", payload,
                                        remaining, self.key)
                break
            except HostedHTTPError as error:
                if error.code == 400 and context_error(error.detail):
                    raise ContextLimit("Provider rejected the prompt length; not truncated: "
                                       + error.detail[:500]) from None
                if error.code in RETRY_STATUSES and len(retries) < profile.get("max_retries", 4):
                    # Rate limits/outages are not model calls; the wall-time ceiling still applies.
                    retries.append({"status": error.code, "at": time.monotonic() - started})
                    time.sleep(min(2 ** len(retries), max(0, remaining - 1)))
                    continue
                raise
            except (ConnectionResetError, ConnectionAbortedError, urllib.error.URLError) as error:
                reason = error.reason if isinstance(error, urllib.error.URLError) else error
                if (isinstance(reason, (ConnectionResetError, ConnectionAbortedError))
                        and len(retries) < profile.get("max_retries", 4)):
                    # A dropped connection returns no response. It is retried like an outage
                    # and logged; any provider-side billing for it is not visible to us.
                    retries.append({"status": "connection_reset", "at": time.monotonic() - started})
                    time.sleep(min(2 ** len(retries), max(0, remaining - 1)))
                    continue
                if isinstance(error, urllib.error.URLError) and not isinstance(error.reason, TimeoutError):
                    raise
                if not isinstance(error, urllib.error.URLError):
                    raise
                # A sent request may have generated (and been billed); reserve its tokens.
                raise InferenceTimeout("generation", True, queued) from error
            except TimeoutError as error:
                # A sent request may have generated (and been billed); reserve its tokens.
                raise InferenceTimeout("generation", True, queued) from error
        if "error" in response:
            raise InferenceError(f"Hosted inference error: {response['error']}")
        served = response.get("provider")
        if served is not None and served != self.meta["provider_endpoint"].get("provider_name"):
            raise InferenceError(f"Response served by unpinned provider {served}")
        choice = response["choices"][0]
        usage = response["usage"]
        for key in ("completion_tokens", "prompt_tokens"):
            if type(usage.get(key)) is not int or usage[key] < 0:
                raise InferenceError(f"Provider omitted valid {key} accounting")
        if usage["prompt_tokens"] + usage["completion_tokens"] > profile["context_tokens"]:
            raise InferenceError("Provider accounting exceeds the pinned context; usage recorded")
        message = choice["message"]
        details = usage.get("completion_tokens_details") or {}
        reasoning_tokens = details.get("reasoning_tokens") or 0
        if type(reasoning_tokens) is not int or reasoning_tokens < 0:
            raise InferenceError("Provider returned invalid reasoning-token accounting")
        return {
            "content": message.get("content") or "",
            "reasoning_content": message.get("reasoning_content") or message.get("reasoning"),
            "finish_reason": choice.get("finish_reason"), "usage": usage, "raw": response,
            "client": {"queue_seconds": queued, "seconds": time.monotonic() - started,
                       "prompt_tokens": usage["prompt_tokens"], "provider": served,
                       "reasoning_tokens": reasoning_tokens,
                       "retries": retries},
        }
