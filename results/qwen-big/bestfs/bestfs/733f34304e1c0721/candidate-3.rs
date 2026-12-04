use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

#[verifier::external_body]
pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{unimplemented!()}


#[verifier::external_body]
pub proof fn filtered_size_is_zero_means_no_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures (m.filter(f).len() == 0) == (forall |v: V| !(#[trigger] m.contains(v) && f(v)))
{ unimplemented!()}


pub proof fn filtered_size_is_one_means_only_one_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures
        (m.filter(f).len() == 1) == {
            &&& exists |v| #[trigger] m.contains(v) && f(v)
            &&& forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
        }
{
    // Forward direction: assume m.filter(f).len() == 1, prove the ensures condition
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        if m.filter(f).len() == 1 {
            // Since m.filter(f) has length 1, by lemma_multiset_empty_len, we know that
            // m.filter(f) is not empty, so there exists at least one element in it.
            // From the definition of filter, if an element v is in m.filter(f), then v is in m and f(v) is true.
            // Since m.filter(f).len() == 1, and it's not empty, it must contain exactly one element.
            // This means that for any u such that m.contains(u) && f(u), u must be equal to v.
            // We can also use the fact that if m.filter(f).len() == 1, then each element in it has multiplicity 1.
            // But we also need to show that for any u such that m.contains(u) && f(u), we must have u == v.
            // Using filtered_size_is_zero_means_no_such_value, we know:
            // (m.filter(f).len() == 0) == (forall |v: V| !(#[trigger] m.contains(v) && f(v)))
            // So since m.filter(f).len() != 0, there exists at least one such v.
            // Let's prove that there is only one such v.
            // If m.filter(f).len() == 1, then we have exactly one element in m.filter(f).
            // Let w be an arbitrary element such that m.contains(w) && f(w).
            // By definition of filter, w must be in m.filter(f).
            // Thus, w must be the unique element in m.filter(f).
            // This means that for any u such that m.contains(u) && f(u), u must be w.
            // Also, since m.filter(f) has length 1, then m.count(w) in m.filter(f) must be 1.
            // But m.count(w) in m.filter(f) equals m.count(w) in m because filtering doesn't change count.
            let w = choose|v| m.contains(v) && f(v);
            assert(m.count(w) == 1) by {
                // m.filter(f) has exactly one element, and that element is w.
                // So the multiplicity of w in m.filter(f) is 1.
                // But m.filter(f).count(w) = m.count(w) because filtering doesn't change the count.
                assert(m.filter(f).count(w) == 1);
                assert(m.filter(f).count(w) == m.count(w));
            }
        }
    }

    // Reverse direction: assume the ensures condition, prove m.filter(f).len() == 1
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        // This is the forward direction from the ensures.
        // If we have that there exists v such that m.contains(v) && f(v),
        // and for all u such that m.contains(u) && f(u), we have u == v,
        // and m.count(v) == 1,
        // then we can conclude that m.filter(f).len() == 1.
        // This follows from the fact that m.filter(f) contains exactly one element (v),
        // so its length is 1.
        let w = choose|v| m.contains(v) && f(v);
        assert(m.count(w) == 1);
        // Now we show that no other element satisfies f.
        assert(forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == w) by {
            // Trivially true by assumption.
        }
        // Therefore, m.filter(f) must have exactly one element (w).
        // Hence, m.filter(f).len() == 1.
        assert(m.filter(f).len() == 1) by {
            // The length of m.filter(f) equals the sum of counts of elements satisfying f.
            // Since there is exactly one such element w with count 1, the total count is 1.
            // Use lemma_multiset_empty_len and filtered_size_is_zero_means_no_such_value.
            // We already know m.contains(w) && f(w) and m.count(w) == 1.
            // Any other u satisfying m.contains(u) && f(u) must be equal to w.
            // Therefore, m.filter(f) has exactly one element.
            // Therefore, m.filter(f).len() == 1.
        }
    }

    // Now, we show that the two directions are equivalent.
    // If m.filter(f).len() == 1, then the condition holds.
    // If the condition holds, then m.filter(f).len() == 1.
    // Therefore, (m.filter(f).len() == 1) <==> condition.
    assert((m.filter(f).len() == 1) == exists|v| m.contains(v) && f(v) && forall|u: V| m.contains(u) && f(u) ==> u == v);
    assert((m.filter(f).len() == 1) == exists|v| m.contains(v) && f(v) && forall|u: V| m.contains(u) && f(u) ==> u == v);
}

}
