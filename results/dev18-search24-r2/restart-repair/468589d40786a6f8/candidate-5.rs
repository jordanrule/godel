use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0));
    {
        let m_empty = Multiset::<V>::empty();
        reveal(Multiset::<V>::empty);
        assert(m =~= m_empty);
        assert(m.len() == m_empty.len());
        assert(m_empty.len() == 0);
        assert(m.len() == 0);
    }

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0));
    {
        let m_empty = Multiset::<V>::empty();
        reveal(Multiset::<V>::empty);
        assert(m =~= m_empty);
        assert(m_empty.len() == 0);
        assert(m.len() == 0);
        assert forall |v| m.count(v) == 0 by {
            assert(m.count(v) == m_empty.count(v));
            assert(m_empty.count(v) == 0);
        }
    }
}

}