use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    reveal(Set::insert);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) ==> s.map(f).insert(f(x)).contains(y) by {
            if s.insert(x).map(f).contains(y) {
                let w = choose|w: A| #[trigger] s.insert(x).contains(w) && f(w) == y;
                if s.contains(w) {
                    assert(s.map(f).contains(y));
                    assert(s.map(f).insert(f(x)).contains(y));
                } else {
                    assert(w == x);
                    assert(s.map(f).insert(f(x)).contains(y));
                }
            }
        }
        assert forall|y: B| #[trigger] s.map(f).insert(f(x)).contains(y) ==> s.insert(x).map(f).contains(y) by {
            if s.map(f).insert(f(x)).contains(y) {
                if y == f(x) {
                    assert(s.insert(x).contains(x));
                    assert(s.insert(x).map(f).contains(y));
                } else {
                    let w = choose|w: A| #[trigger] s.contains(w) && f(w) == y;
                    assert(s.insert(x).contains(w));
                    assert(s.insert(x).map(f).contains(y));
                }
            }
        }
    }
}

} // verus!