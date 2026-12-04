use vstd::prelude::*;

fn main() {}

verus!{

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
    if seq.len() == 0 {
        assert(Set::empty().finite());
    } else {
        seq_to_set_rec_decreases(seq);
        seq_to_set_rec_is_finite(seq.drop_last());
        lemma_set_insert_finite_iff_helper(seq_to_set_rec(seq.drop_last()), seq.last());
    }
}

proof fn lemma_set_insert_finite_iff_helper<A>(s: Set<A>, a: A)
    ensures
        s.insert(a).finite() <==> s.finite(),
{
    lemma_set_insert_finite_iff(s, a);
}

}