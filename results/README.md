# Results

No DeepSeek-R1-distill / Qwen3-Coder four-method benchmark experiment has been
run yet. The inference-only implementation is not itself a benchmark result.

New runs generate JSON, CSV, Markdown and SVG comparisons using
`python -m verus_search report`; see the root README for the frozen selection,
model lock, search and reporting protocol.

[`historical/`](historical/) preserves the earlier, unrelated
DeepSeek-Coder-1.3B experiments. The useful final finding was **7/12 exposed
development tasks solved by model-free typed library search**, with no added
neural solves. Six of eight distributed-system tasks and one of four algorithm
tasks were solved. Neither direct-edit model solved a task.

Start with [`historical/hybrid-final/report.md`](historical/hybrid-final/report.md)
and its seven proof files/re-verification evidence. Older attempt plots are in
[`historical/pilot-analysis/`](historical/pilot-analysis/).

Historical files retain their original contents, paths, command examples and
base/trained labels for provenance. Relative cross-directory links inside them
may describe the old layout. Their old scripts/configurations are not the
active experiment API. Do not mix their scores, models or task denominators with
new DS-only R1/Qwen runs.
