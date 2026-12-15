use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_to_right = |m: Multiset<V>| (forall |v| m.count(v) == 0) ==> (m.len() == 0);
    let right_to_left = |m: Multiset<V>| (m.len() == 0) ==> (forall |v| m.count(v) == 0);

    assert(left_to_right(m));
    assert(right_to_left(m));

    // prove left_to_right: assume forall v, m.count(v) == 0, show m.len() == 0
    assert forall|m: Multiset<V>| #[trigger] (forall |v| m.count(v) == 0) implies (m.len() == 0) by {
        if m.len() != 0 {
            assert(exists |v: V| 0 < m.count(v)) by {
                reveal(multiset::lemma_multiset_empty_len::<V>);
                assert(m.len() > 0 ==> exists |v: V| 0 < m.count(v));
            }
            let v = choose |v: V| 0 < m.count(v);
            assert(0 < m.count(v));
            assert(m.count(v) != 0);
        }
    }

    // prove right_to_left: assume m.len() == 0, show forall v, m.count(v) == 0
    assert forall|m: Multiset<V>| #[trigger] (m.len() == 0) implies (forall |v| m.count(v) == 0) by {
        reveal(multiset::lemma_multiset_empty_len::<V>);
        if m.len() == 0 {
            assert(forall |v| m.count(v) == 0);
        }
    }
}

}