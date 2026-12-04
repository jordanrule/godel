use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn godel_subgoal_0<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires
        forall|obj: A| #[trigger] s.contains(obj) ==> pred(obj),
    ensures
        forall|i: int| 0 <= i < s.len() ==> pred(s[i]),
{
    assert forall|i: int| 0 <= i < s.len() implies pred(s[i]) by {
        assert(s.contains(s[i]));
        assert(pred(s[i])) by {
            reveal(Seq::contains);
            assert(s.contains(s[i]));
        }
    }
}

pub proof fn godel_subgoal_1<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> pred(s[i]),
    ensures
        forall|obj: A| #[trigger] s.contains(obj) ==> pred(obj),
{
    assert forall|obj: A| #[trigger] s.contains(obj) implies pred(obj) by {
        assert(exists|i: int| 0 <= i < s.len() && s[i] == obj) by {
            reveal(Seq::contains);
            assert(s.contains(obj));
        }
        let i = choose|i: int| 0 <= i < s.len() && s[i] == obj;
        assert(s[i] == obj);
        assert(pred(s[i]));
    }
}

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
}

}
