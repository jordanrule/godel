use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| #[trigger] s.insert(x).map(f)[y] == s.map(f).insert(f(x))[y]) by {
        assert(forall|y: A| y != x ==> s.insert(x).map(f)[y] == s.map(f)[y]) by {
            assert forall|y: A| y != x implies s.insert(x).map(f)[y] == s.map(f)[y] by {
                reveal(Set::map);
                reveal(Set::insert);
                assert(s.insert(x).map(f)[y] == f(y));
                assert(s.map(f)[y] == f(y));
            }
        }
        assert(forall|y: A| y == x ==> s.insert(x).map(f)[y] == s.map(f).insert(f(x))[y]) by {
            assert forall|y: A| y == x implies s.insert(x).map(f)[y] == s.map(f).insert(f(x))[y] by {
                reveal(Set::map);
                reveal(Set::insert);
                assert(s.insert(x).map(f)[x] == f(x));
                assert(s.map(f).insert(f(x))[x] == f(x));
            }
        }
        assert(forall|y: A| s.insert(x).map(f)[y] == s.map(f).insert(f(x))[y]);
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!