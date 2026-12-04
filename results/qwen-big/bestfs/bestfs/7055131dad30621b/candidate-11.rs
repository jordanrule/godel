use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn push_filter_and_filter_push<A>(s: Seq<A>, pred: spec_fn(A) -> bool, e: A)
    ensures
        pred(e) ==> s.push(e).filter(pred) == s.filter(pred).push(e),
        !pred(e) ==> s.push(e).filter(pred) == s.filter(pred),
{
    reveal(Seq::filter);
    broadcast use vstd::seq_lib::group_seq_properties;

    if pred(e) {
        // Case 1: pred(e) is true
        // We want to show s.push(e).filter(pred) == s.filter(pred).push(e)
        assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
            // Prove by extensionality: for all i, (s.push(e).filter(pred))[i] == (s.filter(pred).push(e))[i]
            assert forall|i: int| 0 <= i < s.push(e).filter(pred).len() implies (s.push(e).filter(pred))[i] == (s.filter(pred).push(e))[i] by {
                if i < s.len() {
                    // Element comes from s
                    assert((s.push(e).filter(pred))[i] == s[i]);
                    assert((s.filter(pred).push(e))[i] == s[i]);
                } else {
                    // Element is e, so it must be that pred(e) is true and we're at the last index
                    assert(i == s.len());
                    assert((s.push(e).filter(pred))[i] == e);
                    assert((s.filter(pred).push(e))[i] == e);
                }
            }
        }
    } else {
        // Case 2: pred(e) is false
        // We want to show s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            // Prove by extensionality: for all i, (s.push(e).filter(pred))[i] == (s.filter(pred))[i]
            assert forall|i: int| 0 <= i < s.push(e).filter(pred).len() implies (s.push(e).filter(pred))[i] == (s.filter(pred))[i] by {
                assert((s.push(e).filter(pred))[i] == s[i]);
                assert((s.filter(pred))[i] == s[i]);
            }
        }
    }
}

}