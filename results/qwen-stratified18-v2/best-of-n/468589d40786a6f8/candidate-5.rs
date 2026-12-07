use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    reveal(Multiset::to_seq);
    let s = m.to_seq();
    let ms = s.to_multiset();
    assert(ms =~= m) by {
        reveal(Multiset::to_seq);
    };
    assert(m.len() == 0 <==> ms.len() == 0) by {
        assert(ms.len() == s.len());
        assert(s.len() == 0 <==> m.len() == 0);
    };
    assert(forall |v| m.count(v) == 0 <==> ms.count(v) == 0) by {
        assert(forall |v| ms.count(v) == 0 <==> s.contains(v) == false) by {
            assert(forall |v| s.contains(v) == false <==> s.to_multiset().count(v) == 0) by {
                assert(forall |v| s.contains(v) == false <==> s.to_multiset().count(v) == 0);
            };
        };
    };
    assert((forall |v| m.count(v) == 0) <==> (m.len() == 0)) by {
        assert((forall |v| m.count(v) == 0) <==> (ms.len() == 0));
        assert((ms.len() == 0) <==> (m.len() == 0));
    };
}

}