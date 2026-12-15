use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        reveal(Set::map);
        let s1 = s.insert(x);
        let s2 = s.map(f);
        let s3 = s2.insert(f(x));
        assert forall|y: B| s1.map(f).contains(y) ==> s3.contains(y) by {
            if s1.map(f).contains(y) {
                assert(s1.contains(y) == s.contains(y) || s.contains(x) && y == f(x));
                if s.contains(y) {
                    assert(s2.contains(y));
                } else {
                    assert(y == f(x));
                    assert(s3.contains(y));
                }
            }
        }
        assert forall|y: B| s3.contains(y) ==> s1.map(f).contains(y) by {
            if s3.contains(y) {
                if s2.contains(y) {
                    assert(s1.contains(y));
                } else {
                    assert(y == f(x));
                    assert(s1.contains(x));
                }
            }
        }
    }
}

} // verus!