use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // If all counts are zero, then the multiset is empty.
        // This follows directly from lemma_multiset_empty_len.
        reveal(Multiset::<V>::empty);
        assert(m =~= Multiset::empty());
        assert(m.len() == 0);
    }

    assert(m.len() == 0 implies forall |v| m.count(v) == 0) by {
        // If the multiset has length 0, then it must be empty,
        // which means all elements have count 0.
        // We can use lemma_multiset_empty_len to establish this.
        reveal(Multiset::<V>::empty);
        if m.len() == 0 {
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        }
    }
}

}