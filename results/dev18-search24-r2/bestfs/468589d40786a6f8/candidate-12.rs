use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            reveal(m);
            let some_v = choose|v| 0 < m.count(v) by {
                decreases m.len();
                if m.len() != 0 {
                    reveal(m);
                    assert(exists|v| 0 < m.count(v)) by {
                        lemma_multiset_empty_len(m);
                        assert(m.len() == m.count(some_v) + (m.len() - m.count(some_v)));
                        assert(m.len() > 0);
                    }
                }
            };
            assert(0 < m.count(some_v));
            assert(m.len() == m.count(some_v) + (m.len() - m.count(some_v)));
            assert(m.len() > 0);
        }
    }

    assert(m.len() == 0 implies forall|v| m.count(v) == 0) by {
        if m.len() == 0 {
            reveal(m);
            assert(m =~= Multiset::empty());
            assert(forall|v| m.count(v) == 0) by {
                assert forall|v| m.count(v) == 0 by {
                    assert(m.count(v) == 0);
                }
            }
        }
    }
}

}
