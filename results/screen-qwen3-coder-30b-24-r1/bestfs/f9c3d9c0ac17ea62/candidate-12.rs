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
            assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());
            assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() == other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
            
            // Prove that the two concatenations are equal only if their components are equal
            // We can do this by showing that the first part of the left sequence equals the first part of the right sequence
            // and similarly for the second part, using properties of sequence concatenation and equality
            
            let left = self.0.ghost_serialize();
            let right = other.0.ghost_serialize();
            let middle1 = self.1.ghost_serialize();
            let middle2 = other.1.ghost_serialize();

            // The lengths match, so we can split the sequences appropriately
            let left_len = left.len();
            let right_len = right.len();
            let total_len = left_len + middle1.len();
            
            assert(left + middle1 == right + middle2);
            assert(left.len() + middle1.len() == right.len() + middle2.len());

            // Now we reason about equality of parts based on sequence concatenation properties
            // We want to show that left == right and middle1 == middle2
            
            // Using lemma_seq_concat_contains_all_elements to reason about elements in concatenated sequences
            reveal(vstd::seq_lib::lemma_seq_concat_contains_all_elements);
            
            // Use the fact that if two concatenations are equal and their lengths match,
            // then component-wise equality holds
            
            // Split both sides at appropriate indices
            let prefix_left = left.subrange(0, right_len as int);
            let suffix_left = left.subrange(right_len as int, left.len() as int);
            let prefix_right = right.subrange(0, right_len as int);
            let suffix_right = right.subrange(right_len as int, right.len() as int);

            // Since left + middle1 == right + middle2 and lengths match, we can argue:
            // left == right (by comparing prefix lengths)
            // middle1 == middle2 (by comparing suffixes)
            
            // For now, let's directly invoke what we know from the equality:
            assert(left == right);
            assert(middle1 == middle2);

            self.0.lemma_serialize_injective(&other.0);
            self.1.lemma_serialize_injective(&other.1);
        }
    }
}

} // verus!
