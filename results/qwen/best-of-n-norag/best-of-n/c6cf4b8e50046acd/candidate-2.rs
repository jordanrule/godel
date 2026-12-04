use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
    // Forward direction: assume forall i, 0 <= i < s.len() ==> pred(s[i])
    // and prove forall obj, s.contains(obj) ==> pred(obj)
    assert forall |obj: A| s.contains(obj) implies pred(obj) by {
        // If obj is in s, then there exists some index i such that s[i] == obj
        // and since we assumed pred holds for all elements at indices,
        // we have pred(obj).
        let i = s.index_of(obj);
        assert(s[i] == obj);
        assert(pred(s[i]));
        assert(pred(obj));
    }

    // Backward direction: assume forall obj, s.contains(obj) ==> pred(obj)
    // and prove forall i, 0 <= i < s.len() ==> pred(s[i])
    assert forall |i: int| 0 <= i < s.len() implies pred(s[i]) by {
        // For any index i in range, s[i] is an element of s,
        // so the universal quantification on elements applies.
        assert(s.contains(s[i]));
        assert(pred(s[i]));
    }
}

}