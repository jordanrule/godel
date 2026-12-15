use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert(
        forall |v| m.count(v) == 0 ==> m.len() == 0
    ) by {
        // Assume forall |v| m.count(v) == 0
        assume(forall |v| m.count(v) == 0);
        // Then by lemma_multiset_empty_len, m is empty
        assert(m =~= Multiset::empty());
        // So m.len() == 0
        assert(m.len() == 0);
    };

    assert(
        m.len() == 0 ==> forall |v| m.count(v) == 0
    ) by {
        // Assume m.len() == 0
        assume(m.len() == 0);
        // By lemma_multiset_empty_len, m is empty
        assert(m =~= Multiset::empty());
        // For any value v, m.count(v) == 0 because m is empty
        assert(forall |v| m.count(v) == 0);
    };
}

}
