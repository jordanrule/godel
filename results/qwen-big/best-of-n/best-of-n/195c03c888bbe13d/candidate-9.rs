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
        assert(seq.drop_last().len() < seq.len());
    }
}

proof fn seq_to_set_rec_contains<A>(seq: Seq<A>)
    ensures
        forall|n| #[trigger] seq.contains(n) <==> seq_to_set_rec(seq).contains(n),
{
    reveal(seq_to_set_rec);
    if seq.len() == 0 {
        assert(forall|n| !seq.contains(n));
        assert(forall|n| !seq_to_set_rec(seq).contains(n));
    } else {
        let last = seq.last();
        let rest = seq.drop_last();
        seq_to_set_rec_contains(rest);
        assert(forall|n| #[trigger] seq.contains(n) <==> seq_to_set_rec(seq).contains(n)) by {
            assert forall|n| seq.contains(n) <==> seq_to_set_rec(seq).contains(n) by {
                if seq.contains(n) {
                    if n == last {
                        assert(seq_to_set_rec(seq).contains(n));
                    } else {
                        assert(seq_to_set_rec(seq).contains(n));
                    }
                } else {
                    if n == last {
                        assert(!seq_to_set_rec(seq).contains(n));
                    } else {
                        assert(!seq_to_set_rec(seq).contains(n));
                    }
                }
            }
        }
    }
}

proof fn seq_to_set_equal_rec<A>(seq: Seq<A>)
    ensures
        seq.to_set() == seq_to_set_rec(seq),
{
    reveal(seq_to_set_rec);
    assert(forall|n| #[trigger] seq.contains(n) <==> seq_to_set_rec(seq).contains(n)) by {
        seq_to_set_rec_contains(seq);
    }
    assert(forall|n| #[trigger] seq.contains(n) <==> seq.to_set().contains(n));
    assert(seq.to_set() =~= seq_to_set_rec(seq));
}

proof fn seq_to_set_rec_is_finite<A>(seq: Seq<A>)
    ensures
        seq_to_set_rec(seq).finite(),
{
    seq_to_set_equal_rec(seq);
    vstd::seq_lib::seq_to_set_is_finite(seq);
}

}