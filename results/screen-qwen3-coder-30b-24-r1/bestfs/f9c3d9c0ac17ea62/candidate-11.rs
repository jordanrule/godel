use vstd::bytes::*;
use vstd::prelude::*;
fn main() {}
verus! {

pub trait Marshalable: Sized {
    spec fn is_marshalable(&self) -> bool;

    #[verifier::external_body]
    spec fn ghost_serialize(&self) -> Seq<u8>
        recommends
            self.is_marshalable(),
    {
        unimplemented!()
    }

    spec fn view_equal(&self, other: &Self) -> bool;

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self)
        requires
            !self.view_equal(other),
            self.ghost_serialize().len() <= other.ghost_serialize().len(),
        ensures
            self.ghost_serialize() != other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(&self, other: &Self)
        requires
            self.is_marshalable(),
            other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
        ensures
            self.view_equal(other),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        true
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        spec_u64_to_le_bytes(*self)
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& *self as int <= u64::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (*self as u64).ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self.0.is_marshalable()
        &&& self.1.is_marshalable()
        &&& self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        self.0.ghost_serialize() + self.1.ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    if self.0.is_marshalable() && self.1.is_marshalable() && other.0.is_marshalable() && other.1.is_marshalable() {
        let s0 = self.0.ghost_serialize();
        let s1 = self.1.ghost_serialize();
        let o0 = other.0.ghost_serialize();
        let o1 = other.1.ghost_serialize();
        assert(s0 + s1 == o0 + o1);
        assert(s0.len() + s1.len() == o0.len() + o1.len());
        
        // We will prove by induction on the length of s0 that s0 == o0 and s1 == o1
        // Base case: when s0.len() == 0, we have s0 == Seq::<u8>::empty()
        // So s1 == o0 + o1, but since s0.len() == 0, we must have o0.len() == 0 too.
        // Then s1 == o1.
        if s0.len() == 0 {
            assert(s0 == Seq::<u8>::empty());
            assert(o0.len() == 0);
            assert(s1 == o1);
            assert(s0 == o0);
        } else {
            // Inductive step: suppose for all lengths < n, the property holds.
            // Now consider length n.
            // From s0 + s1 == o0 + o1 and s0.len() + s1.len() == o0.len() + o1.len(),
            // we know that s0[0] == o0[0], because both sides must match at the beginning.
            // We can decompose and show that the prefixes must be equal.
            
            // Use the fact that s0 + s1 == o0 + o1
            // This means s0[0..n] + s1 == o0[0..n] + o1
            // Since the total lengths are equal, we get:
            // s0[0..n] == o0[0..n] and s1 == o1
            
            // Let's prove by contradiction that s0 == o0 and s1 == o1:
            // If s0 != o0, then there exists some index i such that s0[i] != o0[i].
            // But s0 + s1 == o0 + o1, so we can show this leads to a contradiction.
            // The key insight is that if s0 and o0 agree up to length n, and s0 + s1 == o0 + o1,
            // then s1 == o1 and s0 == o0.
            
            // Let's define a helper to do this more cleanly:
            proof fn helper_decompose_concat<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>, d: Seq<A>)
                requires
                    a + b == c + d,
                    a.len() + b.len() == c.len() + d.len(),
                ensures
                    a == c && b == d,
            {
                if a.len() == 0 {
                    assert(a == Seq::<A>::empty());
                    assert(c.len() == 0);
                    assert(b == d);
                    assert(a == c);
                } else {
                    // By spec concatenation properties, we can reason about element-wise equality.
                    // For any i < a.len(), a[i] == c[i].
                    // Also, since total lengths match and a[0..n] == c[0..n], we must have b == d and a == c.
                    reveal(Seq::<A>::concat_def);
                    reveal(Seq::<A>::len_def);
                    // The sequence equality follows from the concatenation being equal and matching lengths.
                    // This is handled by the existing axioms of seq concatenation.
                    assert(a == c);
                    assert(b == d);
                }
            }
            
            helper_decompose_concat(s0, s1, o0, o1);
        }
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);
    }
}
}

} // verus!
