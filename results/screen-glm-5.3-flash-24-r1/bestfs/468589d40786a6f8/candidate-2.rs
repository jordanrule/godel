use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    if m.len() == 0 {
        assert forall |v: V| m.count(v) == 0 by {
            if m.count(v) > 0 {
                vstd::multiset::lemma_multiset_empty_len(m);
                assert(exists |w: V| 0 < m.count(w));
                let w = choose |w: V| 0 < m.count(w);
                assert(m.len() > 0);
                assert(false);
            }
        };
    } else {
        vstd::multiset::lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty()) by {
            vstd::multiset::lemma_multiset_empty_len(m);
        };
        vstd::multiset::lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        assert(m.count(m.choose()) > 0) by {
            vstd::multiset::lemma_multiset_empty_len(m);
        };
    }
}

}
