use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0));
    {
        let s = m.to_seq();
        reveal::<Multiset<V>>(m);
        reveal::<Seq<V>>(s);
        assert(m.len() == s.len());
        assert(s.len() == m.to_multiset().len());
        assert(m.to_multiset().len() == 0);
        assert(forall |v| m.count(v) == 0);
    }

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0));
    {
        let s = m.to_seq();
        reveal::<Multiset<V>>(m);
        reveal::<Seq<V>>(s);
        assert(m.len() == s.len());
        assert(s.len() == m.to_multiset().len());
        assert(m.to_multiset().len() == 0);
        assert(forall |v| m.count(v) == 0);
    }
}

}
