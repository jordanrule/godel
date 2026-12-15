use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    reveal(m.len());
    assert((m.len() == 0) <==> m =~= Multiset::empty()) by {
        lemma_multiset_empty_len(m);
    };
    assert((m =~= Multiset::empty()) ==> (forall |v| m.count(v) == 0)) by {
        assert forall |v| m.count(v) == 0 by {
            reveal(m.len());
            lemma_multiset_empty_len(m);
        }
    };
    assert((forall |v| m.count(v) == 0) ==> (m =~= Multiset::empty())) by {
        assert forall |v| m.count(v) == 0 implies m =~= Multiset::empty() by {
            reveal(m.len());
            lemma_multiset_empty_len(m);
        }
    };
}

}
