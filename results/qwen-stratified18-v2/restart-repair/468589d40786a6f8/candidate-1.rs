use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            assert(m.len() == 0) by {
                reveal(Multiset::empty());
                assert(m =~= Multiset::empty()) by {
                    assert(m.len() == 0) by {
                        // Use lemma_multiset_empty_len
                        lemma_multiset_empty_len(m);
                    }
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        assert forall |v| m.len() == 0 implies m.count(v) == 0 by {
            // If m is empty, then for all v, count(v) must be 0
            lemma_multiset_empty_len(m);
        }
    };
}

}
