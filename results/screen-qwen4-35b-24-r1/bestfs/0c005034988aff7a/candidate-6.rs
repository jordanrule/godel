use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert forall|y: B| y in s.insert(x).map(f) <==> y in s.map(f).insert(f(x)) by {
        assert forall|y: B| y in s.insert(x).map(f) implies y in s.map(f).insert(f(x)) by {
            reveal(Set::insert);
            reveal(Set::map);
        };
        assert forall|y: B| y in s.map(f).insert(f(x)) implies y in s.insert(x).map(f) by {
            reveal(Set::insert);
            reveal(Set::map);
        };
    };
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));

}

} // verus!
