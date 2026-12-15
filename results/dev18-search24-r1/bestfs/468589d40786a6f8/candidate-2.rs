use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) == (m.len() == 0)) by {
        // Forward direction: assume m.len() == 0, prove forall |v| m.count(v) == 0
        assert forall |v| m.count(v) == 0 by {
            lemma_multiset_empty_len(m);
            if m.len() == 0 {
                assert(m =~= Multiset::empty());
                assert(m.count(v) == 0);
            }
        }

        // Backward direction: assume forall |v| m.count(v) == 0, prove m.len() == 0
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0) by {
            lemma_multiset_empty_len(m);
            if m.len() != 0 {
                assert(exists |v| 0 < m.count(v));
                assert(false); // contradiction with forall |v| m.count(v) == 0
            }
        }
    }
}

}
