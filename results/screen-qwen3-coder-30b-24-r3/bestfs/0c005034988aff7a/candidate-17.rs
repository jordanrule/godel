use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_exists_eq<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        exists|z: A| z in s.insert(x) && f(z) == y <==> exists|z: A| z in s && f(z) == y || (x == z && f(x) == y),
{
    assert(exists|z: A| z in s.insert(x) && f(z) == y <==> exists|z: A| z in s && f(z) == y || (x == z && f(x) == y)) by {
        if y == f(x) {
            assert(exists|z: A| z in s.insert(x) && f(z) == y <==> exists|z: A| z in s && f(z) == y || (x == z && f(x) == y));
        } else {
            assert(exists|z: A| z in s.insert(x) && f(z) == y <==> exists|z: A| z in s && f(z) == y);
        }
    }
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y) by {
                reveal(Set::map);
            };
            assert(s.map(f).insert(f(x)).contains(y) <==> exists|z: A| z in s && f(z) == y || (x == z && f(x) == y)) by {
                reveal(Set::map);
                reveal(Set::insert);
            };
            lemma_exists_eq(s, f, x, y);
        }
    }
}

} // verus!
