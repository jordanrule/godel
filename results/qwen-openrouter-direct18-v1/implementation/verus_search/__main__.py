import argparse
import json
from pathlib import Path

from .core import provenance
from .inference import lock_model
from .library import Library, build_index
from .reporting import report
from .runner import load_models, run
from .strategies import METHODS
from .tasks import select
from .experiment import experiment


def main():
    parser = argparse.ArgumentParser(description="Inference-only distributed-systems Verus proof search")
    sub = parser.add_subparsers(dest="command", required=True)
    selection = sub.add_parser("select", help="Freeze reference-free development tasks from pinned inputs")
    selection.add_argument("--benchmark-root",
                           default="verus-proof-synthesis/benchmarks/VeruSAGE-Bench")
    selection.add_argument("--out", required=True)
    selection.add_argument("--per-family", type=int)
    selection.add_argument("--max-chars", type=int,
                           help="Only tasks whose input fits the local model context")
    selection.add_argument("--stratify-length", action="store_true",
                           help="Sample each family's short/middle/long thirds, with no size filter")
    selection.add_argument("--seed", type=int, default=20261202)
    lock = sub.add_parser("lock-model", help="Hash a user-supplied local GGUF; never download")
    lock.add_argument("--file", required=True)
    lock.add_argument("--id", required=True)
    lock.add_argument("--endpoint", required=True)
    lock.add_argument("--context", type=int, default=16384)
    lock.add_argument("--slots", type=int, default=1,
                      help="Server --parallel value; --context is per slot, not the total")
    lock.add_argument("--out", required=True)
    index = sub.add_parser("index", help="Index exported pinned vstd contracts")
    index.add_argument("--config", default="configs/local.json")
    index.add_argument("--out", required=True)
    evaluation = sub.add_parser("run", help="Run selected algorithms with matched per-task budgets")
    evaluation.add_argument("--config", default="configs/local.json")
    evaluation.add_argument("--selection", required=True)
    evaluation.add_argument("--out", required=True)
    evaluation.add_argument("--methods", nargs="+", choices=list(METHODS),
                            default=["bestfs", "mcts", "best-of-n", "hierarchical", "typed-library"])
    comparison = sub.add_parser("report", help="Compare compatible completed runs")
    comparison.add_argument("--runs", nargs="+", required=True)
    comparison.add_argument("--out", required=True)
    doctor = sub.add_parser("doctor", help="Validate tools, library, and model serving without generating")
    doctor.add_argument("--config", default="configs/qwen-iterate.json")
    ladder = sub.add_parser("experiment", help="Run a frozen one-component development ladder")
    ladder.add_argument("--plan", default="configs/qwen-improvements.json")
    ladder.add_argument("--out", required=True)
    args = parser.parse_args()
    if args.command == "select":
        select(args.benchmark_root, args.out, args.seed, args.per_family, args.max_chars,
               args.stratify_length)
    elif args.command == "lock-model":
        lock_model(args.file, args.id, args.endpoint, args.context, args.out, args.slots)
    elif args.command == "index":
        build_index(json.loads(Path(args.config).read_text()), args.out)
    elif args.command == "run":
        run(json.loads(Path(args.config).read_text()), args.selection, args.out, args.methods)
    elif args.command == "experiment":
        experiment(args.plan, args.out)
    elif args.command == "doctor":
        config = json.loads(Path(args.config).read_text())
        provenance(config)
        library = Library(config["library"], config)
        _, models = load_models(config)
        print(json.dumps({"status": "ready", "library_entries": len(library.entries),
                          "models": {role: {
                              "id": details["profile"]["id"],
                              "context_per_slot": details["profile"]["context_tokens"],
                              "slot_contexts": details["slot_contexts"],
                              "concurrency": details["concurrency"],
                              "backend": details.get("backend", "llama.cpp"),
                              "provider": details.get("provider_endpoint", {}).get("provider_name"),
                          } for role, details in models.items()}}, indent=2))
    else:
        report(args.runs, args.out)


if __name__ == "__main__":
    main()
