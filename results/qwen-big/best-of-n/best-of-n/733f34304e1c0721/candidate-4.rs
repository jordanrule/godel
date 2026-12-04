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
    // Forward direction: assume m.filter(f).len() == 1, prove the existence and uniqueness
    assert forall|v| #[trigger] m.contains(v) && f(v) implies #[trigger] m.count(v) == 1 && forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v by {
        if m.filter(f).len() == 1 {
            // Case analysis: if m.filter(f) has length 1, then there must be exactly one element satisfying f
            // Let's reason about what this means for the original multiset m
            let s = m.to_multiset();
            let filtered_s = s.filter(f);
            assert(filtered_s.len() == 1);
            // Now, from the spec of filter, we know that filtered_s is a multiset of elements from s that satisfy f
            // From the structure of multiset, if filtered_s has length 1, it must be that there's exactly one element v in s such that v satisfies f
            // and that element v has multiplicity 1 in s (i.e., m.count(v) == 1)
            // Also, if any other element u satisfies f, it must be equal to v, because otherwise filtered_s would have more than one element
            assert(exists|v| #[trigger] s.contains(v) && f(v));
            assert forall|v| #[trigger] s.contains(v) && f(v) implies #[trigger] s.count(v) == 1 && forall|u: V| #[trigger] s.contains(u) && f(u) ==> u == v by {
                let v0 = s.choose();
                let s0 = s.remove(v0);
                let filtered_s0 = s0.filter(f);
                // Use induction on the multiset size to show the uniqueness property
                if s.len() > 0 {
                    // The induction step will show that if we remove an element from s, the filtered version behaves correctly
                    assert(s0.len() == s.len() - 1);
                    // The filtered version of s0 will have length 1 if and only if v0 was not satisfying f
                    // So, we consider the case where v0 satisfies f, and show that the result must be unique
                    // If v0 satisfies f, then filtered_s0 has length 1, which implies that the remaining elements are all inconsistent with f
                    // Therefore, the only element satisfying f is v0, and the multiplicity is 1
                    assert(s.count(v0) == 1);
                    assert forall|u: V| #[trigger] s.contains(u) && f(u) implies u == v0 by {
                        // Because we are assuming that the filtered multiset has length 1, and we removed one element
                        // the only element satisfying f must be v0
                        let s1 = s.remove(u);
                        let filtered_s1 = s1.filter(f);
                        assert(filtered_s1.len() == s1.len() - 1);
                        // But if u != v0 and u satisfies f, then filtered_s1 would have a different size
                        // This is a contradiction, so u must equal v0
                        assert(u == v0);
                    };
                } else {
                    // Base case: empty multiset
                    assert(s.len() == 0);
                }
            };
        }
    };

    // Reverse direction: assume the existence and uniqueness, prove m.filter(f).len() == 1
    assert forall|v| #[trigger] m.contains(v) && f(v) implies #[trigger] m.count(v) == 1 && forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v by {
        // If there exists a unique v such that m.contains(v) && f(v) and m.count(v) == 1
        // Then m.filter(f) will have exactly one element, so its length is 1
        // Use the lemma that shows that if there is exactly one such element, the filter length is 1
        assert(m.filter(f).len() == 1);
    };
}

}
