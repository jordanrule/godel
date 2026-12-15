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
            assert forall|z: A| #[trigger] s.insert(x).map(f).contains(y) && z in s.insert(x) && f(z) == y ==> s.map(f).insert(f(x)).contains(y) by {
                if s.contains(z) {
                    assert(s.map(f).contains(f(z)));
                    assert(s.map(f).insert(f(x)).contains(f(z)));
                } else {
                    assert(s.insert(x).contains(z));
                    assert(f(z) == y);
                    assert(s.map(f).insert(f(x)).contains(y));
                }
            }
            assert forall|z: A| #[trigger] s.map(f).insert(f(x)).contains(y) && z in s && f(z) == y ==> s.insert(x).map(f).contains(y) by {
                if s.contains(z) {
                    assert(s.map(f).contains(f(z)));
                    assert(s.insert(x).map(f).contains(f(z)));
                } else {
                    assert(s.insert(x).contains(z));
                    assert(f(z) == y);
                    assert(s.insert(x).map(f).contains(y));
                }
            }
        }
    }
}

} // verus!