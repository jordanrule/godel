"""Bounded, model-free enumeration of proof-hint templates for an empty proof body."""

import itertools
import re

from .focus import function_span

# Exported vstd broadcast groups, keyed by the collection type whose facts they supply.
GROUPS = {
    "Seq": ("vstd::seq::group_seq_axioms", "vstd::seq_lib::group_seq_properties"),
    "Set": ("vstd::set::group_set_axioms", "vstd::set_lib::group_set_properties"),
    "Map": ("vstd::map::group_map_axioms", "vstd::map_lib::group_map_properties"),
    "Multiset": ("vstd::multiset::group_multiset_axioms",
                 "vstd::multiset::group_multiset_properties"),
}


def hint_sets(chunk, limit):
    """Ordered hint-group tuples: each relevant group alone, then each type's groups together."""
    kinds = [kind for kind in GROUPS if re.search(r"\b" + kind + r"\b", chunk)]
    singles = [(group,) for kind in kinds for group in GROUPS[kind]]
    pairs = [GROUPS[kind] for kind in kinds if len(GROUPS[kind]) > 1]
    everything = [tuple(itertools.chain.from_iterable(GROUPS[kind] for kind in kinds))] if len(kinds) > 1 else []
    ordered = []
    for item in pairs + singles + everything:
        if item not in ordered:
            ordered.append(item)
    return ordered[:limit]


def candidates(source, name, limit):
    """Yield (source, hints) for targets whose body is empty; never edits any other text."""
    span = function_span(source, name, with_open=True)
    if span is None:
        return
    start, end, opening = span
    if source[opening + 1:end - 1].strip():
        return
    for hints in hint_sets(source[start:end], limit):
        body = "".join(f"\n    broadcast use {group};" for group in hints)
        yield source[:opening + 1] + body + "\n" + source[end - 1:], hints
