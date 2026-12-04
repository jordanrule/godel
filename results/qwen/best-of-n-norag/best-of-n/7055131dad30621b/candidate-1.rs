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
    reveal(Seq::push);
    
    if pred(e) {
        // When pred(e) is true, we need to show:
        // s.push(e).filter(pred) == s.filter(pred).push(e)
        
        // By definition of push, s.push(e) = s ++ [e]
        // So s.push(e).filter(pred) = (s ++ [e]).filter(pred)
        // = s.filter(pred) ++ [e] (since pred(e) is true)
        // = s.filter(pred).push(e)
        
        // Let's prove this step by step using sequence properties.
        // First, we know that filter preserves order and elements that satisfy pred.
        // Since pred(e) is true, the element e will be included in the filtered result.
        
        let s_push_e = s.push(e);
        let filtered_s_push_e = s_push_e.filter(pred);
        let filtered_s = s.filter(pred);
        let filtered_s_push_e_result = filtered_s.push(e);
        
        // We want to show filtered_s_push_e == filtered_s_push_e_result
        
        // Note: s.push(e) = s ++ [e]
        // So s.push(e).filter(pred) = (s ++ [e]).filter(pred)
        // = s.filter(pred) ++ [e] (because pred(e) is true)
        // = s.filter(pred).push(e)
        
        // To prove this, we can show that both sequences have the same length
        // and the same elements in the same order.
        
        // The length of s.push(e).filter(pred) is equal to the length of s.filter(pred).push(e)
        // because we're adding one element that satisfies pred to s.filter(pred)
        
        // The elements are also the same in the same order.
        // The first part is s.filter(pred) and the last part is [e].
        
        // Use the properties of filter and push to establish equality.
        assert(filtered_s_push_e == filtered_s_push_e_result) by {
            // Use sequence extensionality.
            // For all i, filtered_s_push_e[i] == filtered_s_push_e_result[i]
            // The first len(s.filter(pred)) elements are equal by definition.
            // The last element is e in both cases.
            assert forall |i: int| #[
                auto
            ] 0 <= i && i < filtered_s_push_e.len() ==> filtered_s_push_e[i] == filtered_s_push_e_result[i] by {
                if i < s.filter(pred).len() {
                    // The element is from s.filter(pred)
                    assert(filtered_s_push_e[i] == filtered_s[i]);
                    assert(filtered_s_push_e_result[i] == filtered_s[i]);
                } else {
                    // The element is e, the last element
                    assert(filtered_s_push_e[i] == e);
                    assert(filtered_s_push_e_result[i] == e);
                }
            }
        }
    } else {
        // When pred(e) is false, we need to show:
        // s.push(e).filter(pred) == s.filter(pred)
        
        // Since pred(e) is false, e is not included in s.filter(pred) or s.push(e).filter(pred)
        // So both sides are equal to s.filter(pred).
        
        let s_push_e = s.push(e);
        let filtered_s_push_e = s_push_e.filter(pred);
        let filtered_s = s.filter(pred);
        
        assert(filtered_s_push_e == filtered_s) by {
            // Both sequences are equal because e is not included in either.
            assert forall |i: int| #[
                auto
            ] 0 <= i && i < filtered_s_push_e.len() ==> filtered_s_push_e[i] == filtered_s[i] by {
                // Since pred(e) is false, the element e is not included in the filtered sequence.
                // Therefore, the filtered sequence is exactly s.filter(pred).
                // So we can directly compare elements.
                assert(filtered_s_push_e[i] == filtered_s[i]);
            }
        }
    }
}

}
