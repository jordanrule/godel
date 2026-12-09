use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        if m.len() != 0 {
            lemma_multiset_empty_len(m);
            assert(m.len() == 0 <==> m =~= Multiset::empty());
            assert(m.len() != 0);
            // The above two facts together lead to a contradiction
            // We must show that if m.len() != 0, then m is not empty
            // This is exactly what lemma_multiset_empty_len gives us
            assert(m =~= Multiset::empty() ==> m.len() == 0);
            assert(m.len() != 0);
            assert(false); // contradiction
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        if m.len() == 0 {
            lemma_multiset_empty_len(m);
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        }
    };
}

}