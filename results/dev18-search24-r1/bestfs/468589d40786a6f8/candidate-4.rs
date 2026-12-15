use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0));
    {
        let m_seq = m.to_seq();
        reveal(m_seq);
        assert(m_seq.len() == m.len());
        assert(m_seq.to_multiset() == m);
        assert(m.len() == 0 ==> forall |v| m.count(v) == 0);
    }
}

}
