use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    if m.len() == 0 {
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        let e = Seq::<V>::empty().to_multiset();
        to_multiset_len(Seq::<V>::empty());
        lemma_multiset_empty_len(e);
        assert(e =~= Multiset::empty());
        assert forall|v: V| m.count(v) == 0 by {
            assert(e.count(v) == Multiset::empty().count(v));
        }
    } else {
        lemma_multiset_empty_len(m);
        assert(m.len() > 0 ==> exists|v: V| 0 < m.count(v));
        let v = choose|v: V| 0 < m.count(v);
        assert(m.count(v) != 0);
    }
}

}
