use vstd::prelude::*;

fn main() {}

verus!{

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

proof fn seq_to_set_rec_is_finite<A>(seq: Seq<A>)
    ensures
        seq_to_set_rec(seq).finite(),
{
    seq_to_set_is_finite(seq);
    assert(seq_to_set_rec(seq) == seq.to_set()) by {
        reveal(seq_to_set_rec);
        if seq.len() == 0 {
            assert(seq_to_set_rec(seq) =~= Set::<A>::empty());
            assert(seq.to_set() =~= Set::<A>::empty());
        } else {
            let last = seq.last();
            let rest = seq.drop_last();
            assert(seq_to_set_rec(seq) =~= seq_to_set_rec(rest).insert(last));
            assert(seq.to_set() =~= rest.to_set().insert(last));
            seq_to_set_rec_is_finite(rest);
        }
    }
}


}
