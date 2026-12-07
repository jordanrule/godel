# Local environment restoration, 2026-12-07

**The local inference/verification environment is ready. No new benchmark
evaluation or leaderboard measurement was performed.**

## What was broken

The application checkout contained source and historical reports, but lacked
the local model, runtime checkout, pinned verifier/Z3, benchmark/Lynette
dependency, compiled guard, and contract index. Their absence prevented a
provenance-checked run. The reason those directories disappeared was not
established.

An older Qwen server still responded while holding deleted runtime/model files
open. Restoring the model pathname did not free that old mapping: disk space
briefly fell below 1 GiB. With explicit user approval, the identified old server
was stopped and replaced with the rebuilt server using the restored model.
Available space then recovered to approximately **26 GiB**. No unrelated
files or processes were removed.

## Restored dependencies

| Component | Identity |
|---|---|
| Benchmark inputs / Lynette | `cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1` |
| Verus | `0.2025.09.11.ddc6611`, source `ddc66116aa7a844a9e19cc50922fe85c84b8b4a5` |
| Z3 | `4.12.5` |
| Guard | Built release/locked with Rust `1.100.0` and the existing Cargo lockfile |
| llama.cpp | Build 12949, `ee4671584cbb7da8a281e7ee846c61083fb63f58` |
| Qwen model | `Qwen/Qwen3-Coder-30B-A3B-Instruct`, Q4_K_M, 18,556,689,568 bytes |
| Model SHA256 | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` |
| Download source | `unsloth/Qwen3-Coder-30B-A3B-Instruct-GGUF` at `b17cb02dd882d5b6ab62fc777ad2995f19668350` |
| Library | 608 exported pinned vstd contracts; no reference-proof retrieval |

Dependency repositories were checked out at the required pins and not patched.
The benchmark checkout uses sparse checkout for unverified task inputs and
Lynette; answer JSON and source-project reference proofs were not inspected.
CMake was missing and was installed to build the pinned inference runtime.

The replacement server is loopback-only at `http://127.0.0.1:8081` and was
explicitly authorized to remain running after the session. It has four
16,384-token slots (65,536 total); the iteration client admits two concurrent
calls. Runtime logs are at `/tmp/godel-qwen-server.log`.

## Validation evidence

`python3 -m unittest discover -s tests -v`: **75 passed, zero skipped** ([output](unittest.log)), including
all six real guard/Verus fixtures that were previously unavailable. This includes
two new tests for the no-generation `doctor` command.

```bash
python3 -m verus_search doctor --config configs/qwen-iterate.json
```

The command reported `ready`, validated both role profiles, checked each slot's
context, and loaded all 608 indexed contracts.

Two **synthetic plumbing checks**, neither a benchmark task:

| Check | Model calls / generated tokens | Outcome |
|---|---|---|
| [Direct synthetic attempt](../qwen-local-restoration-smoke/summary.json), before replacing the old server | 1 / 128 | Guard accepted; Verus rejected unsupported nonlinear assertions. Preserved as unsolved. |
| [Explicitly guided synthetic attempt](../qwen-local-restoration-guided-smoke/summary.json), against the replacement server | 1 / 83 | Original failed; generated proof passed the original guard and unrestricted full-file Verus, exit 0 with nonzero obligations and zero errors. |

The guided prompt supplied the nonlinear-arithmetic assertion/solver explicitly.
Its success establishes model-to-guard-to-verifier plumbing, **not autonomous
proof-search quality**. The direct failure is retained, not relabeled or replaced.
Both directories contain raw prompts/responses, candidates, checker diagnostics,
timestamped events, summaries, and environment/model provenance.

## Frozen next comparison

The [18-task manifest](../../data/ds-qwen-stratified18-v2/manifest.json) selects six
tasks per project family, two per input-length third, without a size filter.
Inputs range from 204 to 202,201 characters. Its `tasks.jsonl` SHA256 is
`8bf668a83ee196b2fea27a80e732837f39bf4d04c86e8f8930525e1b6b327be5`.

This is exposed development data with unknown pretraining contamination, not
a new held-out set. The bounded comparison in
[`configs/qwen-iterate.json`](../../configs/qwen-iterate.json) is still unmeasured.
The previous best **3/24** development result is unchanged.
