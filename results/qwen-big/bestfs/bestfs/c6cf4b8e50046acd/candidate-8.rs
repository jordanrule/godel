use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
    assert forall|obj: A| s.contains(obj) implies pred(obj) by {
        assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
            assert(s.contains(obj));
            assert(s.contains(obj) ==> pred(obj));
        }
    }
    assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
        lemma_index_contains(s, i);
        assert(s.contains(s[i]));
        assert(s.contains(s[i]) ==> pred(s[i]));
    }
}

}
