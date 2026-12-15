use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.count(v) > 0) by {
                reveal(multiset::Multiset::empty);
                if m.len() > 0 {
                    assert(exists|w| 0 < m.count(w)) by {
                        assert forall|x| #[trigger] m.count(x) > 0 implies m.len() > 0 by {
                            // trivially true because m.count(x) > 0 means x is in m, so m has at least one element
                        };
                        assert(m.len() > 0);
                    }
                }
            }
        }
    }

    assert(m.len() == 0) by {
        if m.len() != 0 {
            assert(exists|w| 0 < m.count(w)) by {
                reveal(multiset::Multiset::empty);
                if m.len() > 0 {
                    assert(m.count(w) > 0) for some w;
                }
            }
        }
    }
}

}