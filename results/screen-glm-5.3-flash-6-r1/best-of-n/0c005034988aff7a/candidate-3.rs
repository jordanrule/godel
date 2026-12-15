use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    let mapped = s.insert(x).map(f);
    let target = s.map(f).insert(f(x));
    assert(mapped =~= target) by {
        assert forall|b: B| mapped.contains(b) <==> target.contains(b) by {
            if mapped.contains(b) {
                let a = choose|a: A| s.insert(x).contains(a) && f(a) == b;
                if s.contains(a) {
                    assert(s.map(f).contains(b));
                } else {
                    assert(a == x);
                    assert(f(x) == b);
                    assert(s.map(f).insert(f(x)).contains(b));
                }
            }
            if target.contains(b) {
                if s.map(f).contains(b) {
                    let a = choose|a: A| s.contains(a) && f(a) == b;
                    assert(s.insert(x).contains(a));
                    assert(mapped.contains(b));
                } else {
                    assert(f(x) == b);
                    assert(s.insert(x).contains(x));
                    assert(mapped.contains(b));
                }
            }
        }
    }

}

} // verus!
