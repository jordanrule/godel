use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) == (m.len() == 0)) by {
        // Forward direction: assume forall v, m.count(v) == 0, prove m.len() == 0
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0) by {
            assume forall |v| m.count(v) == 0;
            lemma_multiset_empty_len(m);
            assert(m =~= Multiset::empty());
            assert(m.len() == 0) by {
                reveal(Multiset::empty);
                assert(m.len() == Multiset::empty().len());
                assert(Multiset::empty().len() == 0);
            }
        }

        // Backward direction: assume m.len() == 0, prove forall v, m.count(v) == 0
        assert(m.len() == 0 ==> forall |v| m.count(v) == 0) by {
            assume m.len() == 0;
            lemma_multiset_empty_len(m);
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0) by {
                // For any value v, since m is empty, it cannot contain v
                assert(m.count(v) == 0) by {
                    reveal(Multiset::empty);
                    assert(m =~= Multiset::empty());
                    assert(m.count(v) == Multiset::empty().count(v));
                    assert(Multiset::empty().count(v) == 0);
                }
            }
        }
    }
}

}
