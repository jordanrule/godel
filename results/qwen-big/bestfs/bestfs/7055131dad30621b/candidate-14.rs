use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque function and needs to be revealed */ 

pub proof fn push_filter_and_filter_push<A>(s: Seq<A>, pred: spec_fn(A) -> bool, e: A)
    ensures
        pred(e) ==> s.push(e).filter(pred) == s.filter(pred).push(e),
        !pred(e) ==> s.push(e).filter(pred) == s.filter(pred),
{
    reveal(Seq::filter);
    if pred(e) {
        // Case: pred(e) is true
        // We need to show s.push(e).filter(pred) == s.filter(pred).push(e)
        assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
            // Direct proof using seq properties
            assert(s.push(e).filter(pred) =~= (s.filter(pred)).push(e)) by {
                // By definition of filter on push
                reveal(Seq::filter);
                assert forall|i: int| 0 <= i < (s.push(e)).filter(pred).len() implies 
                    (s.push(e)).filter(pred)[i] == (s.filter(pred)).push(e)[i] by {
                    lemma_filter_pred(s.push(e), pred, i);
                    assert((s.push(e)).filter(pred)[i] == s.filter(pred)[i]);
                }
                assert((s.push(e)).filter(pred).len() == (s.filter(pred)).push(e).len());
            }
        }
    } else {
        // Case: pred(e) is false
        // We need to show s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            // Direct proof using seq properties
            reveal(Seq::filter);
            assert forall|i: int| 0 <= i < (s.push(e)).filter(pred).len() implies 
                (s.push(e)).filter(pred)[i] == s.filter(pred)[i] by {
                lemma_filter_pred(s.push(e), pred, i);
                assert((s.push(e)).filter(pred)[i] == s.filter(pred)[i]);
            }
            assert((s.push(e)).filter(pred).len() == s.filter(pred).len());
        }
    }
}

}
