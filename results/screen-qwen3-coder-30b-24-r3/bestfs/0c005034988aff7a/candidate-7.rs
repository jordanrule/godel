use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    lemma_set_map_insert_pointwise(s, f, x);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

proof fn lemma_set_map_insert_pointwise<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) =~= s.map(f).insert(f(x)),
{
    let left = s.insert(x).map(f);
    let right = s.map(f).insert(f(x));

    assert forall |y: B| left.contains(y) <==> right.contains(y) by {
        assert(left.contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y) by {
            reveal(Set::map);
        };
        assert(right.contains(y) <==> exists|z: A| z in s && f(z) == y || f(x) == y) by {
            reveal(Set::map);
        };

        if left.contains(y) {
            assert(exists|z: A| z in s.insert(x) && f(z) == y ==> exists|z: A| z in s && f(z) == y || f(x) == y);
        } else {
            assert(exists|z: A| z in s && f(z) == y || f(x) == y ==> exists|z: A| z in s.insert(x) && f(z) == y);
        }
    }
}

} // verus!