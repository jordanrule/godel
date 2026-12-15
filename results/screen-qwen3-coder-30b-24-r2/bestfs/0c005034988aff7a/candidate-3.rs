use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: A| #[trigger] s.insert(x).contains(y) ==> s.map(f).contains(f(y)) by {
        if s.insert(x).contains(y) {
            if y == x {
                assert(s.insert(x).contains(y));
                assert(s.map(f).contains(f(x)));
            } else {
                assert(s.contains(y));
                assert(s.map(f).contains(f(y)));
            }
        }
    }

    assert forall|z: B| #[trigger] s.map(f).contains(z) ==> s.insert(x).map(f).contains(z) by {
        if s.map(f).contains(z) {
            match s.contains(z) {
                true => {
                    assert(s.insert(x).contains(z));
                    assert(s.insert(x).map(f).contains(z));
                }
                false => {
                    assert(s.insert(x).contains(x));
                    assert(s.insert(x).map(f).contains(f(x)));
                }
            }
        }
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
