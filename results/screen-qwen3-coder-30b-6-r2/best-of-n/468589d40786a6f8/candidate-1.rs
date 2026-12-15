use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_to_right = |v: V| m.count(v) == 0;
    let right_to_left = |v: V| m.count(v) == 0;

    // prove left to right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall |v| #![auto] m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            lemma_multiset_empty_len(m);
            assert(m.len() == 0 <==> m =~= Multiset::empty());
            assert(m.len() != 0);
            assert(m =~= Multiset::empty());
            assert(exists |v| 0 < m.count(v));
            assert(false);
        }
    };

    // prove right to left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert forall |v| #![auto] m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            lemma_multiset_empty_len(m);
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        }
    };
}

}