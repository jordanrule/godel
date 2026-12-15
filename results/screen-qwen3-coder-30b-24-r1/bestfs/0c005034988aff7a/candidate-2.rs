use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[
        trigger(s.insert(x).map(f), y),
        trigger(s.map(f).insert(f(x)), y)
    ] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) <==> (exists|z: A| z in s.insert(x) && f(z) == y)) by {
            reveal(s.insert(x).map(f));
            assert(s.insert(x).map(f).contains(y) <==> (exists|z: A| z in s.insert(x) && f(z) == y));
        }
        assert(s.map(f).insert(f(x)).contains(y) <==> (exists|z: A| z in s && f(z) == y || (f(x) == y))) by {
            reveal(s.map(f).insert(f(x)));
            assert(s.map(f).insert(f(x)).contains(y) <==> (exists|z: A| z in s && f(z) == y || (f(x) == y)));
        }

        if s.insert(x).map(f).contains(y) {
            assert(exists|z: A| z in s.insert(x) && f(z) == y);
            if x in s {
                assert(exists|z: A| z in s && f(z) == y);
            } else {
                assert(f(x) == y);
            }
            assert(s.map(f).insert(f(x)).contains(y));
        } else {
            assert(!(exists|z: A| z in s.insert(x) && f(z) == y));
            assert(!(exists|z: A| z in s && f(z) == y || (f(x) == y)));
            assert(!((exists|z: A| z in s && f(z) == y) || (f(x) == y)));
            assert(!(exists|z: A| z in s && f(z) == y));
            assert(!f(x) == y);
            assert(s.map(f).insert(f(x)).contains(y));
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
