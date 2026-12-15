use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(vstd::set_lib::SetSpec::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        let s1 = s.insert(x);
        let s2 = s.map(f);
        let s3 = s2.insert(f(x));
        // Prove both sides are equal by showing each element in one is in the other
        assert forall|y: B| #[trigger] s1.map(f).contains(y) implies s3.contains(y) by {
            if s1.map(f).contains(y) {
                match s1.contains(x) {
                    true => {
                        // x is in s1, so y = f(x) and thus y is in s3
                        assert(s3.contains(y));
                    }
                    false => {
                        // x is not in s1, so s1 = s and y = f(z) for some z in s
                        assert(s.contains(x));
                        assert(s.map(f).contains(y));
                        assert(s2.contains(y));
                        assert(s3.contains(y));
                    }
                }
            }
        }

        assert forall|y: B| #[trigger] s3.contains(y) implies s1.map(f).contains(y) by {
            if s3.contains(y) {
                match s2.contains(y) {
                    true => {
                        // y is in s2 = s.map(f), so there exists z in s such that f(z) = y
                        let z = choose|z: A| s.contains(z) && f(z) == y;
                        assert(s1.map(f).contains(y));
                    }
                    false => {
                        // y must be f(x) since s3 = s2.insert(f(x))
                        assert(y == f(x));
                        assert(s1.map(f).contains(y));
                    }
                }
            }
        }
    }
}

} // verus!