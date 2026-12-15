use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    if m.len() == 0 {
        assert(m =~= Multiset::empty()) by {
            lemma_multiset_empty_len(m);
        }
        assert forall|v: V| m.count(v) == 0 by {
            if m.count(v) > 0 {
                assert(m =~= Multiset::empty());
                assert(Multiset::empty().count(v) == 0);
            }
        }
        assert(forall|v: V| m.count(v) == 0);
    } else {
        assert(m.len() > 0);
        lemma_multiset_empty_len(m);
        let w = choose|v: V| m.count(v) > 0;
        assert(m.count(w) != 0);
        assert(!(forall|v: V| m.count(v) == 0));
    }
}

}