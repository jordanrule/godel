use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            if m.len() != 0 {
                assert(m.len() > 0);
                {
                    let _ = (|| {
                        reveal(Multiset::lemma_multiset_empty_len::<V>);
                    })();
                }
                assert(exists|v: V| 0 < m.count(v)) by {
                    reveal(Multiset::lemma_multiset_empty_len::<V>);
                };
                let v = choose|v: V| 0 < m.count(v);
                assert(m.count(v) > 0);
                assert(false);
            }
        }
    }

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        if m.len() == 0 {
            {
                let _ = (|| {
                    reveal(Multiset::lemma_multiset_empty_len::<V>);
                })();
            }
            reveal(Multiset::lemma_multiset_empty_len::<V>);
            assert(m =~= Multiset::empty());
            assert(forall|v| m.count(v) == 0);
        }
    }
}

}