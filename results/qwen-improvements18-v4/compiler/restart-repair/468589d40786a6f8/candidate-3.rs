use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            if m.len() != 0 {
                reveal(Multiset::empty());
                let m_nonempty = m;
                assert(m_nonempty.len() > 0) by {
                    assert(m_nonempty.len() == m.len());
                    assert(m.len() > 0);
                }
                assert(exists |v| 0 < m_nonempty.count(v)) by {
                    lemma_multiset_empty_len(m_nonempty);
                }
                let v = choose |v| 0 < m_nonempty.count(v);
                assert(m_nonempty.count(v) > 0);
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        if m.len() == 0 {
            reveal(Multiset::empty());
            assert(forall |v| m.count(v) == 0) by {
                assert forall|v| m.count(v) == 0 by {
                    lemma_multiset_empty_len(m);
                }
            }
        }
    };
}

}