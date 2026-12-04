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
            // Direct reasoning using the definition of filter
            // s.push(e).filter(pred) = (s + [e]).filter(pred)
            // Since pred(e) is true, e is included in the filtered result
            // The filtered result is s.filter(pred) + [e]
            let filtered_s = s.filter(pred);
            let filtered_s_push_e = filtered_s.push(e);
            assert(s.push(e).filter(pred) =~= filtered_s_push_e);
        }
    } else {
        // Case: pred(e) is false
        // We need to show s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            // Direct reasoning using the definition of filter
            // s.push(e).filter(pred) = (s + [e]).filter(pred)
            // Since pred(e) is false, e is not included in the filtered result
            // The filtered result is s.filter(pred)
            let filtered_s = s.filter(pred);
            assert(s.push(e).filter(pred) =~= filtered_s);
        }
    }
}

}
