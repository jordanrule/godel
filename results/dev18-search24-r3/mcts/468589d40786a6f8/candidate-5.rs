use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let s = m.to_sequence();
    assert(m.len() == s.len());
    assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.len() > 0);
            assert(exists |x| s.contains(x));
            let x = choose |x| s.contains(x);
            assert(s.contains(x));
            assert(m.count(x) > 0);
            assert(false);
        }
    }
    assert forall |v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            assert(s.len() == 0);
            assert(s.to_multiset() =~= Multiset::empty());
            assert forall |x| s.contains(x) implies false by {
                assert(s.contains(x) ==> s.to_multiset().count(x) > 0);
                assert(s.to_multiset().count(x) == 0);
                assert(false);
            }
            assert forall |x| s.contains(x) == false by {
                assert(s.contains(x) ==> s.to_multiset().count(x) > 0);
                assert(s.to_multiset().count(x) == 0);
                assert(!s.contains(x));
            }
            assert(forall |x| !s.contains(x));
            assert(forall |x| s.to_multiset().count(x) == 0);
            assert(forall |x| m.count(x) == 0);
        }
    }
}

}
