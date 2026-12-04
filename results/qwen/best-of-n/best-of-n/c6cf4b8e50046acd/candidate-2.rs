use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
    assert forall|obj: A| #[trigger] s.contains(obj) implies pred(obj) implies forall|i: int| 0 <= i < s.len() ==> pred(s[i]) by {
        assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
            let obj = s[i];
            assert(s.contains(obj));
            assert(pred(obj));
        }
    }

    assert forall|obj: A| #[trigger] s.contains(obj) implies pred(obj) by {
        assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
            let obj = s[i];
            assert(s.contains(obj));
            assert(pred(obj));
        }
    }

    assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) implies forall|obj: A| #[trigger] s.contains(obj) implies pred(obj) by {
        assert forall|obj: A| #[trigger] s.contains(obj) implies pred(obj) by {
            let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] == obj;
            assert(s.contains(obj));
            assert(pred(obj));
        }
    }
}

}