use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    // We will use lemma_filter_map_insert with a trivial Option mapping
    // to show the desired equality.
    
    // Define a trivial mapping that always returns Some
    let trivial_map = |a: A| -> Option<B> {
        Some(f(a))
    };

    // Apply lemma_filter_map_insert with the trivial map
    lemma_filter_map_insert(s, trivial_map, x);

    // The result of applying lemma_filter_map_insert gives us:
    // s.insert(x).filter_map(trivial_map) == s.filter_map(trivial_map).insert(f(x))
    //
    // Since trivial_map always returns Some(f(a)), we have:
    // filter_map(trivial_map) is equivalent to map(f)
    //
    // So we can rewrite both sides:
    // s.insert(x).map(f) == s.map(f).insert(f(x))

    // More precisely, we know:
    // s.insert(x).filter_map(trivial_map) == s.filter_map(trivial_map).insert(f(x))
    // and
    // s.insert(x).filter_map(trivial_map) =~= s.insert(x).map(f)
    // and
    // s.filter_map(trivial_map) =~= s.map(f)

    // Using these equivalences, we get:
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!