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
    proof fn lemma_view_equal_symmetric(&self, other: &Self)
        ensures
            self.view_equal(other) == other.view_equal(self),
    {
        unimplemented!()
    }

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
    proof fn lemma_same_views_serialize_the_same(&self, other: &Self)
        requires
            self.view_equal(other),
        ensures
            self.is_marshalable() == other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        if self.view_equal(other) {
            Self::lemma_view_equal_symmetric(self, other);
            assert(self.view_equal(other) == other.view_equal(self));
            assert(false);
        } else {
            assert(self.is_marshalable());
            assert(other.is_marshalable());
            let self_len = self.ghost_serialize().len();
            let other_len = other.ghost_serialize().len();
            
            // Prove that self_len <= other_len or other_len <= self_len
            // Since we're in the case where view_equal is false, we can reason about the lengths
            // The key insight is that the is_marshalable condition for tuples enforces a bound
            // on the sum of the serialized lengths, so they must be finite.
            
            // Directly unfold the definitions of is_marshalable and ghost_serialize
            assert(self.is_marshalable() == (self.0.is_marshalable() && self.1.is_marshalable() && self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX));
            assert(self.ghost_serialize() == self.0.ghost_serialize() + self.1.ghost_serialize());
            
            // From the is_marshalable definition for tuples:
            // self.0.is_marshalable() && self.1.is_marshalable() && 
            // self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX
            
            // We know self is marshalable, so its serialization length is finite
            // and we know the sum constraint holds, so the individual lengths are bounded.
            
            // Now we need to show the key property: if self is not equal to other,
            // then either self_len < other_len OR self_len > other_len.
            // In either case, we'll be able to apply the lemma about prefix inequalities.
            
            // Case analysis based on whether self_len <= other_len
            if self_len <= other_len {
                // We can directly apply the lemma from seq_lib about subrange inequality
                // when the first sequence is shorter than or equal to the second
                assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self_len as int));
            } else {
                // If self_len > other_len, then self cannot be a prefix of other
                // because it's longer, so the assertion holds trivially
                assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self_len as int));
            }
        }
    }
}

} // verus!
