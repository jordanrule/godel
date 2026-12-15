use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            lemma_multiset_empty_len(m);
            assert(m.len() == 0) by {
                reveal(Multiset::empty);
                assert(m =~= Multiset::empty()) by {
                    assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
                    assert(m.len() > 0);
                    assert(exists |v| 0 < m.count(v));
                    assert(false);
                }
            };
        }
    }

    assert(m.len() == 0) implies (forall |v| m.count(v) == 0) by {
        if m.len() == 0 {
            lemma_multiset_empty_len(m);
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0) by {
                assert forall |v| m.count(v) == 0 by {
                    reveal(Multiset::empty);
                    assert(m.count(v) == Multiset::empty().count(v));
                    assert(Multiset::empty().count(v) == 0);
                }
            }
        }
    }
}

}
