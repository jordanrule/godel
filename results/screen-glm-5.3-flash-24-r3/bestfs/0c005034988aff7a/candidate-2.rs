use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert forall|a: A| #[trigger] s.insert(x).contains(a) &&& f(a) === y
                <==> (s.contains(a) &&& f(a) === y) ||| a === x by {
                if a === x {
                    assert(s.insert(x).contains(a));
                }
            }
        }
    }
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));
}

} // verus!
