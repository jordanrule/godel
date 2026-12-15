use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0));
    {
        let mut m = m;
        let mut n: nat = 0;
        while m.len() > 0
            invariant (
                m.len() >= 0,
                n >= 0,
                m@.len() == n + m.len(),
                forall |v| m.count(v) == 0,
            )
            decreases m.len()
        {
            let x = choose|v| 0 < m.count(v);
            assert(m.count(x) > 0) by {
                reveal(Multiset::count);
                assert(m.count(x) > 0);
            }
            assert(m.len() > 0) by {
                lemma_insert_len(m, x);
                assert(m.insert(x).len() == m.len() + 1);
                assert(m.insert(x).len() > 0);
                assert(m.len() > 0);
            }
            m = m.remove(x);
            n = n + 1;
        }
        assert(m.len() == 0);
        assert(n == m@.len());
        assert(forall |v| m.count(v) == 0);
    }
    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0));
}

}
