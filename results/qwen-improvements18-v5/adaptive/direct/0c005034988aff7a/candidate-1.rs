use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert forall|a: A| #[trigger] s.insert(x).contains(a) <==> s.contains(a) || a == x by {
                // Base case: s.insert(x) contains a iff s contains a or a is x
                assert(s.insert(x).contains(a) <==> s.contains(a) || a == x);
            }
            assert forall|a: A| #[trigger] s.contains(a) <==> s.insert(x).contains(a) || a == x by {
                // Reverse direction: s contains a iff s.insert(x) contains a or a is x
                assert(s.contains(a) <==> s.insert(x).contains(a) || a == x);
            }
            // Map membership equivalence
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
        }
    }
}

} // verus!
