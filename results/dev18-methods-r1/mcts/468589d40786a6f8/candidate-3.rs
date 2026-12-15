use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    if m.len() == 0 {
        assert(m =~= Multiset::empty());
        assert(forall |v| m.count(v) == 0);
    } else {
        assert(m.len() > 0);
        assert(exists |v| 0 < m.count(v));
        let v = choose |v| 0 < m.count(v);
        assert(m.count(v) > 0);
        assert(m.len() == m.insert(v).len() - 1);
        assert(m.insert(v).len() > 0);
        assert(m.insert(v) != m);
        assert(m.insert(v).count(v) == m.count(v) + 1);
        assert(m.insert(v).count(v) > 0);
        assert(forall |w| w != v ==> m.insert(v).count(w) == m.count(w));
        assert(forall |w| w != v ==> m.count(w) == 0);
        assert(forall |w| w != v ==> m.count(w) == 0);
        assert(forall |w| m.count(w) == 0 || w == v);
        assert(m.count(v) > 0);
        assert(!(forall |w| m.count(w) == 0));
        assert(!(m.len() == 0));
    }
}

}
