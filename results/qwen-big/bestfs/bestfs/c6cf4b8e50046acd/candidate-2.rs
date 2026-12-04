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
            assert(obj == s[i]) by {
                assert(s.contains(obj));
                assert(s.contains(obj) ==> exists|i: int| 0 <= i < s.len() && s[i] == obj) by {
                    reveal(Seq::contains);
                }
                assert(exists|i: int| 0 <= i < s.len() && s[i] == obj);
                let i = choose|i: int| 0 <= i < s.len() && s[i] == obj;
                assert(s[i] == obj);
            }
        }
    }
    assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
        assert(s.contains(s[i]));
        assert(pred(s[i]));
    }
}

}
