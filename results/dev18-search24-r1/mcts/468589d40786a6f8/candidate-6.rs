use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) == (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            if m.len() != 0 {
                assert(m.len() > 0) by {
                    reveal(Multiset::<V>::len);
                }
                assert(exists|v| 0 < m.count(v)) by {
                    reveal(Multiset::<V>::len);
                }
                let v = choose|v| 0 < m.count(v);
                assert(m.count(v) != 0);
            }
        }

        assert(m.len() == 0 implies forall|v| m.count(v) == 0) by {
            if m.len() == 0 {
                assert(forall|v| m.count(v) == 0) by {
                    assert forall|v| m.count(v) == 0 by {
                        reveal(Multiset::<V>::len);
                        assert(m.len() == 0);
                        assert(m.len() == 0 ==> forall|v| m.count(v) == 0) by {
                            // This is true by the lemma
                            assert(m.len() == 0 implies forall|v| m.count(v) == 0);
                        }
                    }
                }
            }
        }
    }
}

}
