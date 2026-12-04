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

pub proof fn godel_subgoal_2<A>(s: Seq<A>, obj: A)
    ensures
        #[trigger] s.contains(obj) <==> exists|i: int| 0 <= i < s.len() && #[trigger] s[i] == obj,
{
    // Prove left to right: s.contains(obj) implies exists|i| 0 <= i < s.len() && s[i] == obj
    assert forall|obj: A| #[trigger] s.contains(obj) implies exists|i: int| 0 <= i < s.len() && #[trigger] s[i] == obj by {
        reveal(Seq::contains);
        assert(s.contains(obj));
        assert(exists|i: int| 0 <= i < s.len() && s[i] == obj) by {
            // The definition of s.contains(obj) is that there exists an i such that
            // 0 <= i < s.len() and s[i] == obj.
            // So we can directly use the definition.
        }
    };

    // Prove right to left: exists|i| 0 <= i < s.len() && s[i] == obj implies s.contains(obj)
    assert forall|obj: A| exists|i: int| 0 <= i < s.len() && #[trigger] s[i] == obj implies #[trigger] s.contains(obj) by {
        assert(exists|i: int| 0 <= i < s.len() && s[i] == obj);
        let i = choose|i: int| 0 <= i < s.len() && s[i] == obj;
        assert(0 <= i < s.len());
        assert(s[i] == obj);
        reveal(Seq::contains);
        assert(s.contains(obj));
    };
}

pub proof fn godel_subgoal_3<A>(s: Seq<A>, obj: A)
    requires
        s.contains(obj),
    ensures
        exists|i: int| 0 <= i < s.len() && #[trigger] s[i] == obj,
{
    reveal(Seq::contains);
    assert(s.contains(obj));
    assert(exists|i: int| 0 <= i < s.len() && s[i] == obj) by {
        // The definition of s.contains(obj) directly states that there exists an index i
        // such that 0 <= i < s.len() and s[i] == obj.
        // This is exactly what we need to prove.
    }
}

pub proof fn true_pred_on_all_element_equal_to_pred_on_all_index<A>(s: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        (forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)) <==> (forall |i: int| 0 <= i < s.len() ==> pred(s[i]))
{
    let forward = |s: Seq<A>, pred: spec_fn(A) -> bool| {
        forall |obj: A| #[trigger] s.contains(obj) ==> pred(obj)
    };
    let backward = |s: Seq<A>, pred: spec_fn(A) -> bool| {
        forall |i: int| 0 <= i < s.len() ==> pred(s[i])
    };

    // Prove forward direction: forall obj. s.contains(obj) ==> pred(obj) implies forall i. 0 <= i < s.len() ==> pred(s[i])
    assert(forward(s, pred) ==> backward(s, pred)) by {
        assert forall|s: Seq<A>, pred: spec_fn(A) -> bool| forward(s, pred) implies backward(s, pred) by {
            godel_subgoal_0(s, pred);
        }
    };

    // Prove reverse direction: forall i. 0 <= i < s.len() ==> pred(s[i]) implies forall obj. s.contains(obj) ==> pred(obj)
    assert(backward(s, pred) ==> forward(s, pred)) by {
        assert forall|s: Seq<A>, pred: spec_fn(A) -> bool| backward(s, pred) implies forward(s, pred) by {
            godel_subgoal_1(s, pred);
        }
    };
}

}
