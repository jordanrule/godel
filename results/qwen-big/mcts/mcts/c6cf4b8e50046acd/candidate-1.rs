use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
    assert forall|obj: A| #[trigger] s.contains(obj) ==> pred(obj) implies forall|i: int| 0 <= i < s.len() ==> pred(s[i]) by {
        assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
            assert(s.contains(obj));
            let i = choose|j: int| 0 <= j < s.len() && s[j] == obj;
            assert(s[i] == obj);
            assert(pred(obj));
            assert(pred(s[i]));
        }
    }
    assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) implies forall|obj: A| #[trigger] s.contains(obj) ==> pred(obj) by {
        assert forall|obj: A| #[trigger] s.contains(obj) implies pred(obj) by {
            assert(s.contains(obj));
            let i = choose|j: int| 0 <= j < s.len() && s[j] == obj;
            assert(s[i] == obj);
            assert(pred(s[i]));
            assert(pred(obj));
        }
    }
}

}
