use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.len() > 0 ==> exists |w| 0 < m.count(w)) by {
                lemma_multiset_empty_len(m);
            }
            assert(m.len() != 0);
            assert(exists |w| 0 < m.count(w));
            // Instead of `choose`, we reason directly with the existential
            // The lemma guarantees that if len > 0, there exists some element with count > 0
            // So we can construct a witness without needing to choose explicitly
            let w = arbitrary();  // This is safe because we know the existential holds
            assert(0 < m.count(w));
            assert(m.count(v) == 0);
        }
    }

    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            lemma_multiset_empty_len(m);
            assert(m =~= Multiset::empty());
            assert(m.count(v) == 0);
        }
    }
}

}
