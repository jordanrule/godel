import argparse
import json
from pathlib import Path

from .core import provenance
from .library import Library, build_index
from .reporting import report
from .runner import load_models, run
from .strategies import METHODS
from .tasks import select
from .experiment import experiment


def main():
    parser = argparse.ArgumentParser(description="Proof-search methods for distributed-systems Verus benchmarks")
    sub = parser.add_subparsers(dest="command", required=True)
    selection = sub.add_parser("select", help="Freeze reference-free development tasks from pinned inputs")
    selection.add_argument("--benchmark-root",
                           default="verus-proof-synthesis/benchmarks/VeruSAGE-Bench")
    selection.add_argument("--out", required=True)
    selection.add_argument("--per-family", type=int)
    selection.add_argument("--max-chars", type=int,
                           help="Only tasks with inputs up to this many characters")
    selection.add_argument("--stratify-length", action="store_true",
                           help="Sample each family's short/middle/long thirds, with no size filter")
    selection.add_argument("--seed", type=int, default=20261202)
    index = sub.add_parser("index", help="Index exported pinned vstd contracts")
    index.add_argument("--config", default="configs/deepseek-v4.1-flash-recover.json")
    index.add_argument("--out", required=True)
    evaluation = sub.add_parser("run", help="Run selected algorithms with matched per-task budgets")
    evaluation.add_argument("--config", default="configs/deepseek-v4.1-flash-recover.json")
    evaluation.add_argument("--selection", required=True)
    evaluation.add_argument("--out", required=True)
    evaluation.add_argument("--repeat", type=int, default=0,
                            help="Repeat index: same frozen seed, different per-call sampling seeds")
    evaluation.add_argument("--methods", nargs="+", choices=list(METHODS),
                            default=["bestfs", "mcts", "best-of-n", "hierarchical", "typed-library"])
    comparison = sub.add_parser("report", help="Compare compatible completed runs")
    comparison.add_argument("--runs", nargs="+", required=True)
    comparison.add_argument("--out", required=True)
    comparison.add_argument("--labels", help="Obligation-type label directory (from `label`)")
    labelling = sub.add_parser("label", help="Label a selection's tasks by obligation type")
    labelling.add_argument("--selection", required=True)
    labelling.add_argument("--out", required=True)
    ledger = sub.add_parser("steps", help="Export a labeled ledger of checked proof steps")
    ledger.add_argument("--runs", nargs="+", required=True)
    ledger.add_argument("--labels")
    ledger.add_argument("--out", required=True)
    doctor = sub.add_parser("doctor", help="Validate tools, library, and model serving without generating")
    doctor.add_argument("--config", default="configs/deepseek-v4.1-flash-recover.json")
    ladder = sub.add_parser("experiment", help="Run a frozen one-component development ladder")
    ladder.add_argument("--plan", default="configs/ladder.json")
    ladder.add_argument("--out", required=True)
    args = parser.parse_args()
    if args.command == "select":
        select(args.benchmark_root, args.out, args.seed, args.per_family, args.max_chars,
               args.stratify_length)
    elif args.command == "index":
        build_index(json.loads(Path(args.config).read_text()), args.out)
    elif args.command == "run":
        config = json.loads(Path(args.config).read_text())
        if args.repeat:
            config["repeat"] = args.repeat
        run(config, args.selection, args.out, args.methods)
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
                              "context_tokens": details["profile"]["context_tokens"],
                              "concurrency": details["concurrency"],
                              "provider": details["provider_endpoint"]["provider_name"],
                              "quantization": details["provider_endpoint"].get("quantization"),
                          } for role, details in models.items()}}, indent=2))
    elif args.command == "label":
        from .obligations import label
        label(args.selection, args.out)
    elif args.command == "steps":
        from .steps import ledger
        ledger(args.runs, args.out, args.labels)
    else:
        report(args.runs, args.out, args.labels)


if __name__ == "__main__":
    main()
