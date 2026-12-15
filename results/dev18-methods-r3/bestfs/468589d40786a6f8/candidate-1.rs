use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty()) by {
            lemma_multiset_empty_len(m);
        }
        assert(m.len() == 0) by {
            lemma_multiset_empty_len(m);
        }
    }

    assert(m.len() == 0) implies (forall |v| m.count(v) == 0) by {
        if m.len() == 0 {
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
            }
            assert(forall |v| m.count(v) == 0) by {
                assert forall |v| m.count(v) == 0 by {
                    // By lemma_multiset_empty_len, if m.len() == 0, then m == Multiset::empty()
                    // And by definition of empty multiset, all counts are zero
                    lemma_multiset_empty_len(m);
                }
            }
        }
    }
}

}
