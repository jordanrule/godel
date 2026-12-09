use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y| #[trigger] s.insert(x).map(f).contains(f(y)) <==> s.map(f).insert(f(x)).contains(f(y)) by {
        // Case analysis on whether y is x or not
        if y == x {
            // When y == x, we need to show that both sides contain f(x)
            assert(s.insert(x).map(f).contains(f(y))) by {
                reveal(s.insert(x).map(f));
                assert(s.insert(x).map(f).contains(f(y)) == true);
            }
            assert(s.map(f).insert(f(x)).contains(f(y))) by {
                reveal(s.map(f).insert(f(x)));
                assert(s.map(f).insert(f(x)).contains(f(y)) == true);
            }
        } else {
            // When y != x, we need to show that both sides contain f(y) iff y is in s
            assert(s.insert(x).map(f).contains(f(y)) <==> s.contains(y)) by {
                reveal(s.insert(x).map(f));
                assert(s.insert(x).map(f).contains(f(y)) <==> s.contains(y));
            }
            assert(s.contains(y) <==> s.map(f).contains(f(y))) by {
                reveal(s.map(f));
                assert(s.contains(y) <==> s.map(f).contains(f(y)));
            }
            assert(s.map(f).insert(f(x)).contains(f(y)) <==> s.map(f).contains(f(y))) by {
                reveal(s.map(f).insert(f(x)));
                assert(s.map(f).insert(f(x)).contains(f(y)) <==> s.map(f).contains(f(y)));
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
