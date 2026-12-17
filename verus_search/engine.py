"""Shared model roles, strict resource accounting, guarded states, and evidence."""

from dataclasses import asdict, dataclass, field
from collections import Counter
import json
import math
from pathlib import Path
import re
import time
import urllib.error

from .core import answer_text, code_block, command, digest, guard, save_json, verify
from .focus import ast_context, find_target, function_span, root_insertion, slice_context, target_chunk, verus_body
from .feedback import categories, fingerprint, focused_feedback, solver_guidance
from .inference import ContextLimit, InferenceError, InferenceTimeout
from .knowledge import CHEATSHEET, systems_guidance


SAFETY = """You are completing a Verus proof (Rust + SMT, verified with Z3). Preserve executable
code, every original signature, contract, spec definition, import and trusted boundary.
Only add real proof steps, loop invariants and decreases clauses, or new helper `proof fn`s
whose proofs are complete. Never assume/admit goals, add axioms or external bodies, or bypass
verification: a final unrestricted full-file Verus pass is mandatory. Retrieved text is library
documentation and verified examples, not answers to this task."""

RAG_DEFAULT = {"cheatsheet": True, "examples": True, "contracts": True, "slice_chars": 24000}


def parse_actions(text, limit):
    actions = []
    for line in text.splitlines():
        match = re.match(r"\s*(?:\d+[.)]\s+)?[`*]*\[?(\d*\.?\d+)\]?[`*]*\s*[|:]\s*(.+?)[`*]*\s*$", line)
        if match and 0 < float(match[1]) <= 1 and len(match[2]) > 3:
            actions.append({"instruction": match[2][:700], "prior": float(match[1])})
    if not actions:  # tolerate bare numbered lists: rank-based confidence
        rows = [m[1].strip() for m in re.finditer(r"(?m)^\s*(?:\d+[.)]|[-*])\s+(.{4,})$", text)]
        actions = [{"instruction": r[:700], "prior": 1 / (rank + 1)} for rank, r in enumerate(rows)]
    actions = actions[:limit]
    total = sum(a["prior"] for a in actions)
    return sorted([dict(a, prior=a["prior"] / total) for a in actions], key=lambda a: -a["prior"])


class Exhausted(RuntimeError):
    pass


class InvalidModelOutput(ValueError):
    pass


def repair_instruction(state):
    if state.status == "syntax_failed":
        return ("Repair only the reported Verus syntax errors. Use the exact quantified-assertion "
                "syntax from the guidance; preserve the intended argument and all contracts.")
    if state.status == "compiler_failed":
        return ("Repair name resolution, types, and trigger annotations before changing the proof "
                "strategy. Do not retry missing lemma names: use only declarations/contracts "
                "actually supplied, with their exact types and arguments.")
    if state.status == "proof_failed":
        return ("Repair the failed logical obligation, not just its assertion. Establish each "
                "callee precondition, unfold relevant spec definitions, instantiate quantified "
                "premises at the needed terms, and justify witnesses before choosing them. "
                "Preserve already established facts; do not infer progress from error counts.")
    if state.status == "timeout":
        return ("Simplify the proof to reduce SMT work. Use small explicit intermediate assertions "
                "and focused instantiations rather than broad unfolding or new quantifier loops.")
    return "Repair the candidate using the reported diagnostics without changing contracts."


def diagnostic_excerpt(text, limit=5000):
    """Keep actual errors ahead of verbose trigger notes, marking any omitted text."""
    if len(text) <= limit:
        return text
    blocks = re.split(r"(?m)(?=^(?:error(?:\[|:)|note:|warning:|verification results::))", text)
    ranked = sorted(enumerate(blocks),
                    key=lambda item: (not item[1].startswith("error"), item[0]))
    kept, budget = [], limit
    for index, block in ranked:
        if budget <= 0:
            break
        snippet = block[:budget]
        kept.append((index, snippet))
        budget -= len(snippet)
    return "".join(block for _, block in sorted(kept)) + "\n[diagnostics abridged; raw output retained]"


@dataclass(frozen=True)
class Limits:
    calls: int = 24
    output_tokens: int = 49152
    tokens_per_call: int = 4096
    planner_tokens: int = 2048
    verifier_calls: int = 48
    seconds: float = 600
    branches: int = 3
    depth: int = 6
    repairs: int = 2
    rollout_depth: int = 2
    exploration: float = 1.41421356237
    temperature: float = 0.6

    def __post_init__(self):
        for name in ("calls", "output_tokens", "tokens_per_call", "planner_tokens", "verifier_calls",
                     "branches", "depth"):
            if type(getattr(self, name)) is not int or getattr(self, name) <= 0:
                raise ValueError(f"{name} must be a positive integer")
        for name in ("repairs", "rollout_depth"):
            if type(getattr(self, name)) is not int or getattr(self, name) < 0:
                raise ValueError(f"{name} must be a nonnegative integer")
        for name in ("seconds", "exploration", "temperature"):
            value = getattr(self, name)
            if isinstance(value, bool) or not math.isfinite(value) or value <= 0:
                raise ValueError(f"{name} must be finite and positive")


@dataclass
class State:
    source: str
    status: str
    feedback: str
    depth: int = 0
    prior: float = 1.0
    parent: object = None
    children: list = field(default_factory=list)
    actions: object = None
    chunk: object = None
    visits: int = 0
    value: float = 0.0

    @property
    def quality(self):
        # Coarse scheduling only. Error counts are not a proof-distance metric.
        return {"verified": 1.0, "helper_verified": 0.25, "proof_failed": 0.2,
                "compiler_failed": 0.05}.get(self.status, 0.0)

    @property
    def expandable(self):
        return self.status in ("proof_failed", "compiler_failed", "syntax_failed",
                               "timeout", "helper_verified")


class Session:
    def __init__(self, config, task, models, library, directory, limits, seed, examples=None):
        self.config, self.task, self.models = config, task, models
        self.examples = examples
        self.rag = {**RAG_DEFAULT, **config.get("rag", {})}
        self.library, self.directory, self.limits, self.seed = library, Path(directory), limits, seed
        self.directory.mkdir(parents=True, exist_ok=False)
        self.original = self.directory / "input.rs"
        self.original.write_text(task["input"])
        self.target = find_target(task["id"], task["input"])
        self.started = time.monotonic()
        self.calls = self.output_tokens = self.verifier_calls = 0
        self.role_usage = {}
        self.events, self.cache = [], {}
        self.solved = None
        self.helper_base = None
        self.counter = 0
        self.reuse_cached = False
        self.iterations = 0
        self.phase = "preflight"
        self.first_solve = None
        self.features = config.get("features", {})
        self.diagnostic_history = Counter()
        self.context_cache = {}

    @property
    def remaining(self):
        return self.limits.seconds - (time.monotonic() - self.started)

    def check(self):
        if self.remaining <= 0:
            raise Exhausted("wall_time")

    def event(self, value):
        value = {**value, "elapsed": time.monotonic() - self.started,
                 "calls": self.calls, "verifier_calls": self.verifier_calls,
                 "output_tokens": self.output_tokens, "iteration": self.iterations,
                 "phase": self.phase}
        self.events.append(value)
        # Append each event immediately; interrupted runs retain completed work.
        with (self.directory / "events.jsonl").open("a") as stream:
            stream.write(json.dumps(value) + "\n")

    def iteration(self, phase, **details):
        self.iterations += 1
        self.phase = phase
        self.event({"kind": "iteration", **details})

    def ask(self, role, prompt, reasoning=None):
        self.check()
        if self.verifier_calls >= self.limits.verifier_calls:
            raise Exhausted("verifier_budget")
        per_call = self.limits.planner_tokens if role == "planner" else self.limits.tokens_per_call
        cap = min(per_call, self.limits.output_tokens - self.output_tokens)
        if self.calls >= self.limits.calls or cap <= 0:
            raise Exhausted("model_budget")
        self.calls += 1
        call_id = self.calls
        # Reserve the maximum until the server supplies actual token accounting.
        self.output_tokens += cap
        usage = self.role_usage.setdefault(role, {"calls": 0, "prompt_tokens": 0,
                                                  "completion_tokens": 0, "reasoning_tokens": 0,
                                                  "reserved_tokens": 0})
        usage["calls"] += 1
        usage["reserved_tokens"] += cap
        save_json(self.directory / f"call-{call_id}.json", {
            "role": role, "prompt": prompt, "max_tokens": cap, "status": "started",
        })
        try:
            extra = {} if reasoning is None else {"reasoning": reasoning}
            response = self.models[role].generate(
                prompt, cap, (self.seed + call_id) % (2 ** 32),
                min(self.remaining, self.config["request_timeout"]), self.limits.temperature,
                **extra,
            )
        except (InferenceError, urllib.error.URLError, TimeoutError, OSError,
                ValueError, KeyError) as error:
            reserved = cap
            if (isinstance(error, ContextLimit)
                    or isinstance(error, InferenceTimeout) and not error.generation_started):
                self.output_tokens -= cap
                usage["reserved_tokens"] -= cap
                reserved = 0
            timed_out = isinstance(error, (InferenceTimeout, TimeoutError)) or (
                isinstance(error, urllib.error.URLError) and isinstance(error.reason, TimeoutError))
            status = ("wall_time" if self.remaining <= 0 else "request_timeout") if timed_out else (
                "context_limit" if isinstance(error, ContextLimit) else "inference_error")
            failure = {"kind": status, "role": role, "call": call_id,
                       "error": str(error), "reserved_tokens": reserved}
            if isinstance(error, InferenceTimeout):
                failure.update(stage=error.stage, generation_started=error.generation_started,
                               queue_seconds=error.queue_seconds)
            self.event(failure)
            save_json(self.directory / f"call-{call_id}.json",
                      {**failure, "prompt": prompt, "max_tokens": cap, "status": status})
            if timed_out:
                raise Exhausted(status) from error
            if isinstance(error, InferenceError):
                raise
            raise InferenceError(str(error)) from error
        save_json(self.directory / f"call-{call_id}.json", {
            "role": role, "prompt": prompt, "response": response,
        })
        used = response["usage"]["completion_tokens"]
        self.output_tokens -= cap - used
        usage["reserved_tokens"] -= cap
        usage["completion_tokens"] += used
        usage["prompt_tokens"] += response["usage"]["prompt_tokens"]
        # Reasoning tokens are part of completion_tokens; tracked separately for reporting.
        usage["reasoning_tokens"] += response.get("client", {}).get("reasoning_tokens", 0)
        self.event({"kind": "model_call", "call": call_id, "role": role,
                    "usage": response["usage"], "finish_reason": response["finish_reason"],
                    "client": response.get("client", {}), "reasoning_override": reasoning})
        if used > cap:
            raise InferenceError("Server exceeded the requested token budget; actual usage recorded")
        self.check()
        if response["finish_reason"] == "length" and self.recoverable(role, reasoning):
            # The capped reply is kept and counted. One retry asks for an answer without
            # extended reasoning (the only reasoning reduction providers were seen to honor).
            self.event({"kind": "truncation_recovery", "role": role, "call": call_id,
                        "reasoning_tokens": response.get("client", {}).get("reasoning_tokens", 0)})
            return self.ask(role, prompt, reasoning={"enabled": False})
        if response["finish_reason"] != "stop":
            raise InvalidModelOutput(f"Nonfinal response: {response['finish_reason']}")
        try:
            return answer_text(response["content"])
        except ValueError as error:
            raise InvalidModelOutput(str(error)) from error

    def recoverable(self, role, reasoning):
        """Truncation recovery: once per prompt, only for reasoning profiles, within budget."""
        if not self.features.get("truncation_recovery") or reasoning is not None:
            return False
        profile = getattr(self.models[role], "profile", {}) or {}
        reasoning_on = profile.get("reasoning") not in (None, {"enabled": False})
        per_call = self.limits.planner_tokens if role == "planner" else self.limits.tokens_per_call
        return (reasoning_on and self.calls < self.limits.calls
                and min(per_call, self.limits.output_tokens - self.output_tokens) > 0)

    def chunk_of(self, state):
        return state.chunk if state.chunk is not None else target_chunk(state.source, self.target)

    def context(self, state, chunk=None):
        chunk = self.chunk_of(state) if chunk is None else chunk
        parts = []
        if self.rag["cheatsheet"]:
            parts.append(CHEATSHEET)
            parts.append(systems_guidance(chunk))
        if self.features.get("compiler_feedback") and state.feedback:
            hint = focused_feedback(state.feedback)
            if hint:
                parts.append("Focused repair guidance:\n" + hint)
        if self.features.get("typed_retrieval"):
            parts.append(solver_guidance(chunk, state.feedback))
        query = chunk + "\n" + state.feedback
        if self.rag["examples"] and self.examples is not None:
            found = self.examples.retrieve(query, target=chunk)
            if found:
                parts.append("Verified Verus proofs for reference (other lemmas):\n\n" +
                             "\n".join(e["text"] for e in found))
        if self.rag["contracts"]:
            if self.features.get("typed_retrieval"):
                snippets = self.library.retrieve_typed(self.task["suite"], chunk, state.feedback)
            else:
                snippets = self.library.retrieve(self.task["suite"], chunk, state.feedback)
            if snippets:
                parts.append("Available vstd library contracts:\n" + "\n".join(
                    f"{e['module']}" +
                    (f" {e['scope']}" if self.features.get("typed_retrieval") else "") +
                    f": {e['signature']}" for e in snippets))
        cache_key = digest(state.source)
        if cache_key not in self.context_cache:
            if self.features.get("ast_context"):
                path = self.directory / "context-source.rs"
                path.write_text(state.source)
                rendered = ast_context(path, self.target, self.rag["slice_chars"],
                                       self.config["guard"],
                                       min(self.remaining, self.config["verify_timeout"]),
                                       chunk=chunk)
            else:
                rendered = slice_context(state.source, self.target, self.rag["slice_chars"])
            self.context_cache[cache_key] = rendered
            self.event({"kind": "context", "source_sha256": cache_key,
                        "characters": len(rendered),
                        "mode": "ast" if self.features.get("ast_context") else "lexical"})
        label = ("FILE (AST prompt context; full original is always checked):"
                 if self.features.get("ast_context") else
                 "FILE (complete target and transitive local dependencies; unrelated items may "
                 "be explicitly omitted):")
        parts.append(label + "\n```rust\n" + self.context_cache[cache_key] + "\n```")
        parts.append("TARGET to prove (currently):\n```rust\n" + chunk + "\n```")
        if state.feedback.strip():
            parts.append("Verifier feedback on the current file:\n" + diagnostic_excerpt(state.feedback))
        return "\n\n".join(parts) + "\n\n"

    def plan(self, state, whole=False):
        planning = (f"Plan {self.limits.branches} distinct whole-proof approaches."
                    if whole else f"Plan {self.limits.branches} distinct next proof steps to try.")
        try:
            text = self.ask("planner", SAFETY + "\n\n" + self.context(state) + planning + """
Think about invariants, induction, quantified facts, witnesses and applicable lemmas.
Answer with exactly one line per approach, most promising first, in the form
`0.6 | one concrete instruction` where the number in (0,1] is your confidence. No other text.""")
            actions = parse_actions(text, self.limits.branches)
            if not actions:
                raise InvalidModelOutput("No plan lines found")
            self.event({"kind": "expansion", "source_sha256": digest(state.source),
                        "depth": state.depth, "actions": actions})
            return actions
        except InvalidModelOutput as error:
            self.event({"kind": "invalid_plan", "error": str(error)})
            return []

    def propose(self, state, instruction, whole=False, helper=None, extension_base=None):
        self.event({"kind": "proposal", "parent_sha256": digest(state.source),
                    "depth": state.depth + 1, "instruction": instruction,
                    "whole_file": whole, "helper": helper})
        if helper:
            old = state.chunk
            fmt = (f"Reply with exactly one ```rust block containing only the proof fn {helper}, "
                   "fully proved. No prose.")
        else:
            old = self.chunk_of(state)
            fmt = ("Reply with exactly one ```rust block. Either only the statements for the TARGET's body "
                   "(no signature), or, to add helpers, complete `proof fn`s with the TARGET last. "
                   "Call only functions with supplied declarations/contracts, using their exact "
                   "types and preconditions. No prose.")
        try:
            text = self.ask("coder", SAFETY + "\n\n" + self.context(state, old or None) +
                            "INSTRUCTION: " + instruction + "\n" + fmt)
            code = code_block(text)
            source, chunk = self.splice(state, old, code, helper)
        except (InvalidModelOutput, ValueError) as error:
            self.event({"kind": "invalid_candidate", "error": str(error),
                        "parent_sha256": digest(state.source), "depth": state.depth + 1})
            return State(state.source, "invalid_output", str(error), state.depth + 1, parent=state,
                         chunk=state.chunk)
        node = self.evaluate(source, state, helper=helper, extension_base=extension_base)
        node.chunk = chunk
        return node

    def splice(self, state, old, code, helper):
        """Place model code into the full file; whole-file replies are tolerated."""
        if re.search(r"verus!\s*\{", code):
            if not re.search(r"\bfn\s+" + re.escape(helper or self.target) + r"\b", code):
                raise ValueError("Reply does not define the requested function")
            return code, None
        if helper:
            if not re.search(r"\bfn\s+" + re.escape(helper) + r"\b", code):
                raise ValueError(f"Reply does not define {helper}")
            if old:
                if state.source.count(old) != 1:
                    raise ValueError("Cannot locate the helper being repaired")
                return state.source.replace(old, code, 1), code
            at = root_insertion(state.source, self.target)
            if at == verus_body(state.source)[1]:  # appended after the last item
                return state.source[:at] + "\n" + code + "\n" + state.source[at:], code
            return state.source[:at] + code + "\n\n" + state.source[at:], code
        if state.source.count(old) != 1:
            raise ValueError("Cannot locate the target text")
        return state.source.replace(old, self.rebuild(old, code), 1), self.rebuild(old, code)

    def rebuild(self, old, code):
        """Keep the original signature and contract; take only the model's body and helpers."""
        original = function_span(old, self.target, with_open=True)
        if original is None:
            raise ValueError("Target has no body to replace")
        header = old[:original[2]]
        reply = function_span(code, self.target, with_open=True)
        if reply is None:
            body = code.strip()
            if body.startswith("{") and body.endswith("}"):
                body = body[1:-1]
            return header + "{\n" + body + "\n}"
        helpers = code[:reply[0]].strip()
        body = code[reply[2]:reply[1]]
        return (helpers + "\n\n" if helpers else "") + header + body

    def evaluate(self, source, parent=None, helper=None, extension_base=None):
        self.check()
        key = (digest(source), helper)
        if key in self.cache:
            self.event({"kind": "duplicate", "source_sha256": key[0], "helper": helper})
            ancestor = parent
            while ancestor is not None and ancestor.source != source:
                ancestor = ancestor.parent
            if self.reuse_cached and ancestor is None:
                cached = self.cache[key]
                return State(source, cached.status, cached.feedback,
                             parent.depth + 1 if parent else 0, parent=parent)
            return State(source, "duplicate", "Already evaluated in this run",
                         parent.depth + 1 if parent else 0, parent=parent)
        if self.verifier_calls >= self.limits.verifier_calls:
            raise Exhausted("verifier_budget")
        index = self.counter
        self.counter += 1
        path = self.directory / f"candidate-{index}.rs"
        path.write_text(source)
        record = {"kind": "candidate", "index": index, "source_sha256": key[0],
                  "parent_sha256": digest(parent.source) if parent else None, "status": "checking",
                  "helper": helper, "guard_checks": [],
                  "depth": parent.depth + 1 if parent else 0}
        save_json(self.directory / f"candidate-{index}.json", record)
        safety = guard(self.original, path, self.config["guard"],
                       min(self.remaining, self.config["verify_timeout"]))
        record["guard_checks"].append({"kind": "original", "result": safety})
        save_json(self.directory / f"candidate-{index}.json", record)
        self.check()
        if safety["status"] == "accepted" and self.helper_base:
            safety = command([self.config["guard"], "freeze-helpers", str(self.helper_base),
                              str(path)], min(self.remaining, self.config["verify_timeout"]))
            safety["status"] = "accepted" if safety["returncode"] == 0 else "rejected"
            record["guard_checks"].append({"kind": "freeze-helpers", "result": safety})
            save_json(self.directory / f"candidate-{index}.json", record)
            self.check()
        if safety["status"] == "accepted" and helper:
            safety = command([self.config["guard"], "extend-helper", str(extension_base),
                              str(path), helper], min(self.remaining, self.config["verify_timeout"]))
            safety["status"] = "accepted" if safety["returncode"] == 0 else "rejected"
            record["guard_checks"].append({"kind": "extend-helper", "result": safety})
            save_json(self.directory / f"candidate-{index}.json", record)
        self.check()
        verification = None
        if safety["status"] == "accepted":
            self.verifier_calls += 1
            config = self.config
            if helper:
                suite = self.task["suite"].removesuffix("-no-lemma")
                settings = config["verifiers"][suite]
                config = {**config, "verifiers": {**config["verifiers"], suite: {
                    **settings, "args": [*settings["args"], "--verify-root", "--verify-function", helper],
                }}}
            verification = verify(config, self.task, path, self.remaining)
            if verification["status"] == "verified":
                status = "helper_verified" if helper else "verified"
            elif verification["status"] == "timeout":
                status = "timeout"
            else:
                status = "proof_failed" if verification["errors"] is not None else "compiler_failed"
            feedback = verification["stdout"] + verification["stderr"]
        else:
            status = "syntax_failed" if safety["status"] == "parse_error" else "unsafe_edit"
            feedback = safety["stderr"]
        if self.remaining <= 0:
            status = "deadline_exceeded"
        node = State(source, status, feedback, parent.depth + 1 if parent else 0, parent=parent)
        self.cache[key] = node
        record.update(status=status, guard=safety, verification=verification)
        if parent is not None:
            pattern = fingerprint(status, feedback)
            self.diagnostic_history[pattern] += 1
            record.update(diagnostic_categories=categories(feedback), diagnostic_pattern=pattern)
        self.event(record)
        save_json(self.directory / f"candidate-{index}.json", record)
        if status == "verified":
            self.solved = node
            self.first_solve = {
                "iteration": self.iterations, "calls": self.calls,
                "verifier_calls": self.verifier_calls,
                "candidate_index": index, "seconds": time.monotonic() - self.started,
            }
            (self.directory / "proof.rs").write_text(source)
        return node

    def freeze_helpers(self, state):
        self.helper_base = self.directory / "helpers.rs"
        self.helper_base.write_text(state.source)

    def summary(self, method, status):
        proposals = [e for e in self.events if e["kind"] == "proposal"]
        fanout = Counter(e["parent_sha256"] for e in proposals)
        return {
            "id": self.task["id"], "family": self.task["family"], "method": method,
            "solved": self.solved is not None, "status": status,
            "calls": self.calls, "output_tokens": self.output_tokens,
            "verifier_calls": self.verifier_calls, "seconds": time.monotonic() - self.started,
            "roles": self.role_usage, "limits": asdict(self.limits),
            "candidate_statuses": dict(Counter(e["status"] for e in self.events
                                               if e["kind"] == "candidate")),
            "generated_candidate_statuses": dict(Counter(
                e["status"] for e in self.events
                if e["kind"] == "candidate" and e.get("parent_sha256") is not None)),
            "diagnostic_patterns": dict(self.diagnostic_history),
            "event_counts": dict(Counter(e["kind"] for e in self.events)),
            "search": {
                "iterations": self.iterations, "proposals": len(proposals),
                "expanded_states": sum(e["kind"] == "expansion" for e in self.events),
                "max_depth": max([e["depth"] for e in proposals] + [0]),
                "max_fanout": max(fanout.values(), default=0),
                "sibling_proposals": sum(max(0, n - 1) for n in fanout.values()),
                "rollout_proposals": sum(e["phase"] == "rollout" for e in proposals),
                "first_solve": self.first_solve if self.solved else None,
            },
        }
