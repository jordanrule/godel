use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove the forward direction: if m.len() == 0, then forall v, m.count(v) == 0
    assert forall|v| m.count(v) == 0 by {
        if m.len() == 0 {
            reveal(multiset::lemma_multiset_empty_len(m));
            assert(m =~= Multiset::empty());
            assert(m.count(v) == 0);
        }
    }

    // Prove the reverse direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert forall|m: Multiset<V>| (forall |v| m.count(v) == 0) ==> (m.len() == 0) by {
        if !(forall |v| m.count(v) == 0) {
            // This branch is unreachable because we're proving the implication
            // so we assume the antecedent holds.
        } else {
            // By the lemma about multiset properties:
            reveal(multiset::lemma_multiset_properties());
            assert(m.len() == 0 ==> m =~= Multiset::empty());
            assert(m =~= Multiset::empty());
            assert(m.len() == 0);
        }
    }

    // Now we can conclude the biconditional
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0));
    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0));
    assert((forall |v| m.count(v) == 0) == (m.len() == 0));
}

}
