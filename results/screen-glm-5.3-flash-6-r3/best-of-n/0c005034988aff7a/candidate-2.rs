use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert(s.insert(x).map(f).contains(y)) implies (exists|a: A|
                #[trigger] s.insert(x).contains(a) && f(a) === y);
            assert(s.map(f).insert(f(x)).contains(y)) implies (exists|a: A|
                #[trigger] s.contains(a) && f(a) === y);
        }
        assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    }

}

} // verus!
