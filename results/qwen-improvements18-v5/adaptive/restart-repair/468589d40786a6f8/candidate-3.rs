use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
        assert(m.len() == 0 <==> m =~= Multiset::empty());
        assert(m =~= Multiset::empty() ==> (forall |v| m.count(v) == 0));
    }
    assert forall|m: Multiset<V>| m.len() == 0 implies (forall |v| m.count(v) == 0) by {
        reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
        assert(m.len() == 0 <==> m =~= Multiset::empty());
        assert(m =~= Multiset::empty() ==> (forall |v| m.count(v) == 0));
    }
}

}
