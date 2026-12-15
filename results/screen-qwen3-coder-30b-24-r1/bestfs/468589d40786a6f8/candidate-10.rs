use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            // Case analysis on the multiset being empty or not
            assert(m.len() > 0 ==> exists |w| 0 < m.count(w)) by {
                lemma_multiset_empty_len(m);
                // If m.len() > 0, then m is not empty, so there must exist some element w with count > 0
                assert(m =~= Multiset::empty() ==> m.len() == 0);
                assert(m.len() != 0 ==> m =~= Multiset::empty() == false);
                assert(m.len() != 0 ==> exists |w| 0 < m.count(w));
            }
            assert(m.len() != 0);
            assert(exists |w| 0 < m.count(w));
            let w = choose |w| 0 < m.count(w);
            assert(m.count(w) > 0);
            assert(m.count(v) == 0);
        }
    }

    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            lemma_multiset_empty_len(m);
            assert(m =~= Multiset::empty());
            assert(m.count(v) == 0);
        }
    }
}

}
