use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert_commute<A, B>(s: Set<A>, elt: A, f: spec_fn(A) -> B)
    ensures
        s.insert(elt).map(f) == s.map(f).insert(f(elt)),
{
    // This lemma is a standard property of set maps and inserts.
    // It states that inserting an element and then mapping is equivalent
    // to mapping and then inserting the mapped element.
    assert forall|x: A| #[trigger] s.insert(elt).map(f)[x] == s.map(f).insert(f(elt))[x] by {
        if s.contains(x) {
            // If x is in s, then it's also in s.insert(elt)
            assert(s.insert(elt).map(f)[x] == f(x));
            assert(s.map(f).insert(f(elt))[x] == f(x));
        } else if x == elt {
            // If x equals elt, then it's in s.insert(elt) but not in s
            assert(s.insert(elt).map(f)[x] == f(x));
            assert(s.map(f).insert(f(elt))[x] == f(x));
        } else {
            // If x != elt and x not in s, then x not in s.insert(elt)
            assert(!s.insert(elt).contains(x));
            assert(!s.map(f).contains(f(x)));
            assert(s.insert(elt).map(f)[x] == s.map(f).insert(f(elt))[x]);
        }
    }
    assert(s.insert(elt).map(f) =~= s.map(f).insert(f(elt)));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    lemma_set_map_insert_commute(s, x, f);
}

} // verus!