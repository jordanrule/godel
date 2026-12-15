use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        reveal(Set::map);
        reveal(Set::insert);
        let lhs = s.insert(x).map(f);
        let rhs = s.map(f).insert(f(x));
        assert forall|b: B| #[trigger] lhs.contains(b) <==> rhs.contains(b) by {
            assert(lhs.contains(b) <==> exists|a: A| a in s.insert(x) && f(a) == b) by {
                reveal(Set::contains);
            };
            assert(rhs.contains(b) <==> exists|a: A| a in s && f(a) == b || f(x) == b) by {
                reveal(Set::contains);
                reveal(Set::insert);
            };
            assert(lhs.contains(b) <==> rhs.contains(b)) by {
                if b in lhs {
                    assert(exists|a: A| a in s.insert(x) && f(a) == b);
                    if x in s.insert(x) {
                        assert(f(x) == b);
                    } else {
                        assert(exists|a: A| a in s && f(a) == b);
                    }
                } else {
                    assert(!exists|a: A| a in s.insert(x) && f(a) == b);
                    if x in s.insert(x) {
                        assert(f(x) == b ==> false);
                    } else {
                        assert(!exists|a: A| a in s && f(a) == b);
                    }
                }
            }
        }
    }
}

} // verus!