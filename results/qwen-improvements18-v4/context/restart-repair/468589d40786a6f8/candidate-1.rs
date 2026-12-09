use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            // If all counts are zero, then the multiset is empty
            assert(m =~= Multiset::empty()) by {
                reveal(Multiset::empty);
                assert(m.len() == 0 <==> m =~= Multiset::empty()) by {
                    // Use the lemma that states: m.len() == 0 iff m is empty
                    lemma_multiset_empty_len(m);
                }
            };
            // Since m is empty, its length is 0
            assert(m.len() == 0);
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // If the multiset is empty, then all elements have count 0
        assert(m =~= Multiset::empty()) by {
            // Use the lemma that states: m.len() == 0 iff m is empty
            lemma_multiset_empty_len(m);
        };
        // Since m is empty, for any value v, the count of v in m is 0
        assert forall|v| m.count(v) == 0 by {
            // This follows from the definition of empty multiset
            // and the fact that count is zero for all elements in empty multiset
        };
    };
}

}
