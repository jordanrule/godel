use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) == (m =~= Multiset::empty()));
    {
        let empty_multiset = Multiset::empty();
        lemma_multiset_empty_len(m);
        assert(m.len() == 0 <==> m =~= empty_multiset);
        reveal(empty_multiset);
        assert(forall |v| m.count(v) == 0 <==> m =~= empty_multiset);
        assert((forall |v| m.count(v) == 0) == (m.len() == 0));
    }
}

}
