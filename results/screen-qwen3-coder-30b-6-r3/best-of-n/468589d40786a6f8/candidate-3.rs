use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let s = m.to_seq();
    assert(s.to_multiset() =~= m);
    assert(s.len() == m.len());
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.len() > 0);
            assert(exists|w| 0 < m.count(w));
            let w = choose|w| 0 < m.count(w);
            assert(m.count(w) > 0);
            assert(s.contains(w));
            assert(s.to_multiset().count(w) > 0);
            assert(s.len() > 0);
            assert(s.len() == m.len());
        }
    }
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            assert(s.len() == 0);
            assert(s =~= Seq::<V>::empty());
            assert forall|x| s.contains(x) implies s.to_multiset().count(x) > 0 by {
                reveal(Seq::<V>::empty().to_multiset());
                assert(s.to_multiset().count(x) == 0);
            }
            assert(forall|x| s.contains(x) ==> s.to_multiset().count(x) > 0);
            assert forall|x| s.contains(x) implies m.count(x) == 0 by {
                assert(s.to_multiset().count(x) == 0);
                assert(m.count(x) == 0);
            }
        }
    }
}

}