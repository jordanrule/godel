use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        reveal(Multiset::empty);
        if m.len() != 0 {
            assert(m != Multiset::empty());
            assert(exists |v| 0 < m.count(v)) by {
                lemma_multiset_empty_len(m);
            }
            assert(false);
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        if m.len() == 0 {
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty());
            lemma_multiset_empty_len(m);
        }
    };
}

}
