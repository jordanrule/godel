use vstd::prelude::*;

fn main() {}

verus!{

pub open spec fn seq_to_set<A>(seq: Seq<A>) -> Set<A> {
    Set::new(|a: A| seq.contains(a))
}

// File: spec/utils.rs
spec fn seq_to_set_rec<A>(seq: Seq<A>) -> Set<A>
    decreases seq.len(),
{
    if seq.len() == 0 {
        Set::empty()
    } else {
        seq_to_set_rec(seq.drop_last()).insert(seq.last())
    }
}

proof fn seq_to_set_rec_contains<A>(seq: Seq<A>)
    ensures
        forall|a| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a),
    decreases seq.len(),
{
    if seq.len() == 0 {
    } else {
        seq_to_set_rec_contains(seq.drop_last());
        assert forall|a| #[trigger] seq.contains(a) <==> seq_to_set_rec(seq).contains(a) by {
            if seq.contains(a) {
                if a == seq.last() {
                    assert(seq_to_set_rec(seq).contains(a));
                } else {
                    assert(seq.drop_last().contains(a));
                    assert(seq_to_set_rec(seq.drop_last()).contains(a));
                    assert(seq_to_set_rec(seq).contains(a));
                }
            } else {
                assert(!seq_to_set_rec(seq).contains(a));
            }
        }
    }
}

proof fn seq_to_set_equal_rec<A>(seq: Seq<A>)
    ensures
        seq_to_set(seq) == seq_to_set_rec(seq),
{
    if seq.len() == 0 {
        assert(seq_to_set(seq) == Set::<A>::empty());
        assert(seq_to_set_rec(seq) == Set::<A>::empty());
        assert(seq_to_set(seq) =~= seq_to_set_rec(seq));
    } else {
        seq_to_set_equal_rec(seq.drop_last());
        assert(seq_to_set(seq) == seq_to_set_rec(seq.drop_last()).insert(seq.last()));
        assert(seq_to_set_rec(seq) == seq_to_set_rec(seq.drop_last()).insert(seq.last()));
        assert(seq_to_set(seq) =~= seq_to_set_rec(seq));
    }
}

}