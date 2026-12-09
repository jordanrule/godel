use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // If all counts are zero, then the multiset is empty
        // Use the lemma that says m.len() == 0 <==> m is empty
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        assert(m.len() == 0);
    }

    // Prove (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        // If the multiset is empty, then every element has count 0
        // This is a direct consequence of the definition of empty multiset
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        assert(m.count(v) == 0);
    }
}

}