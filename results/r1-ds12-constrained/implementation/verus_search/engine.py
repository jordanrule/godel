"""Shared model roles, strict resource accounting, guarded states, and evidence."""

from dataclasses import asdict, dataclass, field
from collections import Counter
import json
import math
from pathlib import Path
import time
import urllib.error

from .core import apply_edits, command, digest, final_json, guard, save_json, verify
from .inference import ContextLimit, InferenceError
from .schemas import candidate_schema, plan_schema


SAFETY = """Work in Rust/Verus. Preserve executable code, all original signatures,
contracts, spec definitions, imports, and trusted boundaries. Only add real proof
steps, loop invariants, or new proved helper functions. Never assume/admit goals,
add axioms/external bodies, or bypass verification. A final full-file Verus pass
is mandatory. Retrieved text is pinned vstd contracts, not benchmark answers.
Use fully qualified available library calls; impl-scoped entries are methods.
Return your final answer as one JSON object. Reason separately if necessary."""


class Exhausted(RuntimeError):
    pass


class InvalidModelOutput(ValueError):
    pass


@dataclass(frozen=True)
class Limits:
    calls: int = 24
    output_tokens: int = 49152
    tokens_per_call: int = 4096
    verifier_calls: int = 48
    seconds: float = 600
    branches: int = 3
    depth: int = 6
    repairs: int = 2
    rollout_depth: int = 2
    exploration: float = 1.41421356237
    temperature: float = 0.6

    def __post_init__(self):
        for name in ("calls", "output_tokens", "tokens_per_call", "verifier_calls",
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
    def __init__(self, config, task, models, library, directory, limits, seed):
        self.config, self.task, self.models = config, task, models
        self.library, self.directory, self.limits, self.seed = library, Path(directory), limits, seed
        self.directory.mkdir(parents=True, exist_ok=False)
        self.original = self.directory / "input.rs"
        self.original.write_text(task["input"])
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

    def ask(self, role, prompt, schema=None):
        self.check()
        if self.verifier_calls >= self.limits.verifier_calls:
            raise Exhausted("verifier_budget")
        cap = min(self.limits.tokens_per_call, self.limits.output_tokens - self.output_tokens)
        if self.calls >= self.limits.calls or cap <= 0:
            raise Exhausted("model_budget")
        self.calls += 1
        call_id = self.calls
        # Reserve the maximum until the server supplies actual token accounting.
        self.output_tokens += cap
        usage = self.role_usage.setdefault(role, {"calls": 0, "prompt_tokens": 0,
                                                  "completion_tokens": 0, "reserved_tokens": 0})
        usage["calls"] += 1
        usage["reserved_tokens"] += cap
        save_json(self.directory / f"call-{call_id}.json", {
            "role": role, "prompt": prompt, "max_tokens": cap, "status": "started",
            "schema": schema if self.config.get("constrained_output") else None,
        })
        try:
            kwargs = {"schema": schema} if self.config.get("constrained_output") else {}
            response = self.models[role].generate(
                prompt, cap, (self.seed + call_id) % (2 ** 32),
                min(self.remaining, self.config["request_timeout"]), self.limits.temperature,
                **kwargs,
            )
        except (InferenceError, urllib.error.URLError, TimeoutError, OSError,
                ValueError, KeyError) as error:
            reserved = cap
            if isinstance(error, ContextLimit):
                # This failure is known to happen before any generation request.
                self.output_tokens -= cap
                usage["reserved_tokens"] -= cap
                reserved = 0
            self.event({"kind": "inference_error", "role": role, "call": call_id,
                        "error": str(error), "reserved_tokens": reserved})
            save_json(self.directory / f"call-{call_id}.json", {
                "role": role, "prompt": prompt, "status": "inference_error", "error": str(error),
                "schema": schema if self.config.get("constrained_output") else None,
            })
            if isinstance(error, InferenceError):
                raise
            raise InferenceError(str(error)) from error
        save_json(self.directory / f"call-{call_id}.json", {
            "role": role, "prompt": prompt, "response": response,
            "schema": schema if self.config.get("constrained_output") else None,
        })
        used = response["usage"]["completion_tokens"]
        self.output_tokens -= cap - used
        usage["reserved_tokens"] -= cap
        usage["completion_tokens"] += used
        usage["prompt_tokens"] += response["usage"]["prompt_tokens"]
        self.event({"kind": "model_call", "call": call_id, "role": role,
                    "usage": response["usage"], "finish_reason": response["finish_reason"]})
        if used > cap:
            raise InferenceError("Server exceeded the requested token budget; actual usage recorded")
        self.check()
        if response["finish_reason"] != "stop":
            raise InvalidModelOutput(f"Nonfinal response: {response['finish_reason']}")
        try:
            return final_json(response["content"])
        except ValueError as error:
            raise InvalidModelOutput(str(error)) from error

    def context(self, state):
        snippets = self.library.retrieve(self.task["suite"], state.source, state.feedback)
        return (f"\nCURRENT source:\n{state.source}\n"
                f"Verifier feedback:\n{state.feedback}\n"
                f"Available pinned library contracts:\n{json.dumps(snippets)}\n")

    def plan(self, state, whole=False):
        planning = (f"Plan up to {self.limits.branches} distinct whole-file proof approaches."
                    if whole else f"Plan up to {self.limits.branches} distinct small proof steps, "
                    "not whole rewrites.")
        try:
            value = self.ask("planner", SAFETY + self.context(state) + "\n" + planning + """
Prioritize invariants, quantified facts, state-machine preservation, witnesses,
and applicable library lemmas. Return exactly:
{"actions":[{"instruction":"one concrete proof step or approach","prior":0.5}]}
Each prior must be finite and in (0,1]. These are scheduling priors, not proof credit.""",
                             schema=plan_schema(self.limits.branches))
            if set(value) != {"actions"} or not isinstance(value["actions"], list):
                raise InvalidModelOutput("Expected actions array")
            actions = value["actions"]
            if not 1 <= len(actions) <= self.limits.branches:
                raise InvalidModelOutput("Wrong number of planned actions")
            for action in actions:
                if (not isinstance(action, dict) or set(action) != {"instruction", "prior"}
                        or not isinstance(action["instruction"], str) or not action["instruction"].strip()
                        or type(action["prior"]) not in (int, float)
                        or not math.isfinite(action["prior"]) or not 0 < action["prior"] <= 1):
                    raise InvalidModelOutput("Invalid action instruction/prior")
            total = sum(a["prior"] for a in actions)
            actions = sorted([dict(a, prior=a["prior"] / total) for a in actions],
                             key=lambda a: -a["prior"])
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
        protocol = ('Return exactly {"source":"the complete Verus file"}.'
                    if whole else 'Return exactly {"edits":[{"old":"unique exact existing text",'
                    '"new":"replacement text"}]}. Edits are applied in order.')
        try:
            schema = candidate_schema(state.source, whole) if self.config.get("constrained_output") else None
            value = self.ask("coder", SAFETY + self.context(state) + "\n" + instruction + "\n" + protocol,
                             schema=schema)
            if whole:
                if set(value) != {"source"} or not isinstance(value["source"], str) or not value["source"]:
                    raise ValueError("Expected complete source")
                source = value["source"]
            else:
                source = apply_edits(state.source, value)
        except (InvalidModelOutput, ValueError) as error:
            self.event({"kind": "invalid_candidate", "error": str(error),
                        "parent_sha256": digest(state.source), "depth": state.depth + 1})
            return State(state.source, "invalid_output", str(error), state.depth + 1, parent=state)
        return self.evaluate(source, state, helper=helper, extension_base=extension_base)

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
