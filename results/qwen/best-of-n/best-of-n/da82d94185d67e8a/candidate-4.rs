use vstd::prelude::*;

fn main() {}

verus!{

pub open spec fn seq_to_set<A>(seq: Seq<A>) -> Set<A> {
    Set::new(|a: A| seq.contains(a))
}

// File: spec/utils.rs
spec fn seq_to_set_rec<A>(seq: Seq<A>) -> Set<A>
    decreases seq.len(),
    when seq.len() >= 0
    via seq_to_set_rec_decreases::<A>
{
    if seq.len() == 0 {
        Set::empty()
    } else {
        seq_to_set_rec(seq.drop_last()).insert(seq.last())
    }
}

#[via_fn]
proof fn seq_to_set_rec_decreases<A>(seq: Seq<A>) {
    if seq.len() == 0 {
    } else {
        assert(seq.drop_last().len() < seq.len());  // INCOMPLETENESS weird incompleteness again
    }
}

proof fn seq_to_set_rec_contains<A>(seq: Seq<A>)
    ensures
        forall|a| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a),
    decreases seq.len(),
{
    if seq.len() == 0 {
        assert(seq_to_set_rec(seq).contains(a) <==> false);
        assert(seq.contains(a) <==> false);
    } else {
        assert(forall|a| #[trigger] seq.drop_last().contains(a) <==> seq_to_set_rec(seq.drop_last()).contains(a)) by {
            seq_to_set_rec_contains(seq.drop_last());
        }
        assert(seq =~= seq.drop_last().push(seq.last()));
        assert(seq.contains(a) <==> seq.drop_last().contains(a) || a == seq.last());
        assert(seq_to_set_rec(seq).contains(a) <==> seq_to_set_rec(seq.drop_last()).contains(a) || a == seq.last());
    }
}

proof fn seq_to_set_equal_rec<A>(seq: Seq<A>)
    ensures
        seq_to_set(seq) == seq_to_set_rec(seq),
{
    if seq.len() == 0 {
        assert(seq_to_set(seq) == Set::<A>::empty());
        assert(seq_to_set_rec(seq) == Set::<A>::empty());
        assert(seq_to_set(seq) == seq_to_set_rec(seq));
    } else {
        seq_to_set_equal_rec(seq.drop_last());
        assert(seq_to_set(seq) == seq_to_set_rec(seq.drop_last()).insert(seq.last()));
        assert(seq_to_set_rec(seq) == seq_to_set_rec(seq.drop_last()).insert(seq.last()));
        assert(seq_to_set(seq) == seq_to_set_rec(seq));
    }
}

}