use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
    assert forall|obj: A| s.contains(obj) implies pred(obj) by {
        assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
            reveal(s);
            let i = choose|j: int| 0 <= j < s.len() && s[j] == obj;
            assert(s[i] == obj);
            assert(pred(s[i]));
        }
    }
    assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
        reveal(s);
        if s.len() == 0 {
            // Base case: empty sequence
            assert(true);
        } else {
            // Inductive step: assume for smaller sequence and prove for current
            let smaller = s.drop_last();
            let last = s.last();
            assert forall|j: int| 0 <= j < smaller.len() implies pred(smaller[j]) by {
                // By induction hypothesis
                assert(pred(smaller[j]));
            }
            // Prove for last element
            assert(s.contains(last));
            assert(pred(last));
        }
    }
}

}
