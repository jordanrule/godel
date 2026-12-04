use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
    // Forward direction: assume forall obj, s.contains(obj) ==> pred(obj)
    // and prove forall i, 0 <= i < s.len() ==> pred(s[i])
    assert forall |i: int| 0 <= i < s.len() implies pred(s[i]) by {
        // Since s[i] is an element of s, it must be contained in s
        assert(s.contains(s[i]));
        // Apply the assumption to s[i]
        assert(pred(s[i]));
    }

    // Backward direction: assume forall i, 0 <= i < s.len() ==> pred(s[i])
    // and prove forall obj, s.contains(obj) ==> pred(obj)
    assert forall |obj: A| s.contains(obj) implies pred(obj) by {
        // If obj is contained in s, then it must be equal to s[i] for some i
        // such that 0 <= i < s.len()
        let i = s.index_of(obj);
        assert(0 <= i < s.len());
        assert(pred(s[i]));
        assert(obj == s[i]);
    }
}

}