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
        reveal(Marshalable::ghost_serialize);
        assert(self.ghost_serialize() == other.ghost_serialize());
        assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());
        
        // Prove that the first components serialize to the same bytes
        assert(self.0.ghost_serialize() == other.0.ghost_serialize()) by {
            // Use the fact that ghost_serialize is injective for the first component
            // We know that (self.0.ghost_serialize() + self.1.ghost_serialize()) 
            // equals (other.0.ghost_serialize() + other.1.ghost_serialize())
            // Since both components are marshalable, we can reason about the lengths
            // and conclude that the first parts must match
            let left_len = self.0.ghost_serialize().len();
            let right_len = other.0.ghost_serialize().len();
            
            // If left_len != right_len, then the concatenations cannot be equal
            // because the lengths would differ
            assert(left_len == right_len) by {
                // This follows from the definition of concatenation and equality of sequences
                // The length of the concatenation is the sum of individual lengths
                assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() ==
                       other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
                // The lengths of the first components must match
                // because otherwise the total lengths would be different
                assert(self.0.ghost_serialize().len() == other.0.ghost_serialize().len());
            };
            
            // Now we can show the sequences are equal by comparing element-wise
            // For any index i in range [0, left_len)
            assert forall|i: int| 0 <= i < left_len implies self.0.ghost_serialize()[i] == other.0.ghost_serialize()[i] by {
                // By the injectivity of serialization, since the concatenated sequences are equal
                // and they have the same length, each component must also be equal
                assert(self.0.ghost_serialize().subrange(0, left_len as int) == other.0.ghost_serialize().subrange(0, left_len as int));
            };
            
            // This proves that the sequences are equal
            assert(self.0.ghost_serialize() =~= other.0.ghost_serialize());
        };
        
        // Similarly for the second components
        assert(self.1.ghost_serialize() == other.1.ghost_serialize()) by {
            // Similar reasoning applies to the second component
            let left_len = self.1.ghost_serialize().len();
            let right_len = other.1.ghost_serialize().len();
            
            assert(left_len == right_len) by {
                assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() ==
                       other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
                // Since we already proved the first components match, the remaining lengths must match too
                assert(self.1.ghost_serialize().len() == other.1.ghost_serialize().len());
            };
            
            assert forall|i: int| 0 <= i < left_len implies self.1.ghost_serialize()[i] == other.1.ghost_serialize()[i] by {
                // By the injectivity of serialization, and knowing that first components match
                // the remaining parts must also match
                assert(self.1.ghost_serialize().subrange(0, left_len as int) == other.1.ghost_serialize().subrange(0, left_len as int));
            };
            
            assert(self.1.ghost_serialize() =~= other.1.ghost_serialize());
        };
        
        // Now apply the injectivity lemmas for T and U
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);
        
        // Finally establish view equality
        assert(self.view_equal(other));
    }
}

} // verus!
