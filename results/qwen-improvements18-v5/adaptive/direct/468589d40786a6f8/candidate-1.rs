use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.count(v) == 0 {
            assert(m.len() == 0) by {
                reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
                assert(m.len() == 0 <==> m =~= Multiset::empty());
                assert(m =~= Multiset::empty()) by {
                    // If for all v, m.count(v) == 0, then m is empty
                    // This follows from the lemma about multiset emptiness
                    assert(forall |v| m.count(v) == 0 ==> m =~= Multiset::empty());
                }
            }
        }
    }

    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
            assert(m =~= Multiset::empty());
            assert(m.count(v) == 0) by {
                // Since m is empty, for any element v, count of v in m is 0
                assert(m.count(v) == 0);
            }
        }
    }
}

}
