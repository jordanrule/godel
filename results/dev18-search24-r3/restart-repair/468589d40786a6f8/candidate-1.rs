use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            if m.len() != 0 {
                assert(m.count(v) > 0) by {
                    reveal(Multiset::empty);
                    assert(m.len() > 0 ==> exists |x| 0 < m.count(x)) by {
                        if m.len() > 0 {
                            assert(m.count(v) > 0);
                        }
                    }
                }
                assert(false);
            }
        }
    }

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        if m.len() == 0 {
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0) by {
                assert forall |v| m.count(v) == 0 by {
                    assert(m.count(v) == 0);
                }
            }
        }
    }
}

}
