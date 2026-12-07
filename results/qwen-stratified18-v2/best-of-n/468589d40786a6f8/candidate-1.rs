use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // If for all v, count(v) == 0, then m is empty
        // Use lemma_multiset_empty_len which states:
        // m.len() == 0 <==> m =~= Multiset::empty()
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        assert(m.len() == 0);
    }

    // Prove (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        // If m.len() == 0, then by lemma_multiset_empty_len,
        // m is equivalent to Multiset::empty(), so all counts are zero.
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        assert(m.count(v) == 0);
    }
}

}