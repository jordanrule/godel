use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0));
    {
        // If all counts are zero, then m has length 0
        // By lemma_multiset_empty_len, if m.len() == 0, then m =~= Multiset::empty()
        lemma_multiset_empty_len(m);
        assert(m.len() == 0 ==> m =~= Multiset::empty());
        assert(m.len() == 0);
    }

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0));
    {
        // If m has length 0, then by lemma_multiset_empty_len,
        // m is equivalent to Multiset::empty(), so all counts must be 0
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        assert(forall |v| m.count(v) == 0);
    }
}

}
