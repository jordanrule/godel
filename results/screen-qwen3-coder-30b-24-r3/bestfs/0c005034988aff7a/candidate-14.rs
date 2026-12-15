use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: A| s.insert(x).contains(y) ==> f(y) == f(y) by {
        reveal(s.insert(x).contains(y));
    }
    assert forall|y: A| s.map(f).contains(f(y)) ==> s.contains(y) by {
        reveal(s.map(f).contains(f(y)));
        reveal(s.contains(y));
    }
    assert forall|y: A| s.insert(x).contains(y) ==> s.contains(y) || y == x by {
        reveal(s.insert(x).contains(y));
        if y != x {
            assert(s.contains(y));
        }
    }
    assert forall|y: A| s.contains(y) ==> s.insert(x).contains(y) by {
        reveal(s.contains(y));
        reveal(s.insert(x).contains(y));
    }
    assert forall|y: A| s.contains(y) ==> f(y) == f(y) by {
        reveal(s.contains(y));
        reveal(f(y) == f(y));
    }
    assert forall|y: A| s.insert(x).contains(y) ==> f(y) == f(y) || y == x by {
        reveal(s.insert(x).contains(y));
        if y == x {
            assert(f(y) == f(y));
        } else {
            assert(s.contains(y));
            assert(f(y) == f(y));
        }
    }
    reveal(s.insert(x).map(f));
    reveal(s.map(f).insert(f(x)));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
