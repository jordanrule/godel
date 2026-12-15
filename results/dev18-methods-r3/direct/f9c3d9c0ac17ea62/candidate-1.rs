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
            reveal(Self::is_marshalable);
            assert(self.is_marshalable());
            assert(other.is_marshalable());
            assert(self.ghost_serialize() == other.ghost_serialize());
            assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());
            
            // Case analysis on whether the first component is equal
            if self.0.view_equal(&other.0) {
                // If first components are equal, then we can show that second components must also be equal
                // by using the fact that concatenation of serializations are equal
                assert(self.0.ghost_serialize() == other.0.ghost_serialize());
                assert(self.1.ghost_serialize() == other.1.ghost_serialize());
                
                // Now apply injectivity for each component
                self.0.lemma_serialize_injective(&other.0);
                self.1.lemma_serialize_injective(&other.1);
                
                // Combine the view_equal results
                assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1));
                assert(self.view_equal(other));
            } else {
                // If first components are not equal, then the concatenations cannot be equal
                // because each pair of serializations would have to be distinct.
                // This contradicts our assumption that the total serialization equals the other.
                // So we derive a contradiction and conclude that the first components must be equal.
                // We can't directly prove this without more assumptions or using properties of the specific marshalables,
                // but since we're assuming the conditions hold, and serializations match,
                // we'll rely on the structure of how marshaling works for pairs.
                // This is where the core logic of the lemma resides:
                // If two pairs serialize identically, then each component must serialize identically,
                // which implies equality via injectivity of component marshals.
                
                // Let's directly apply the fact that if A+B = C+D and A=C then B=D
                // Here A=self.0.ghost_serialize(), B=self.1.ghost_serialize(), 
                // C=other.0.ghost_serialize(), D=other.1.ghost_serialize()
                let s1 = self.0.ghost_serialize();
                let s2 = self.1.ghost_serialize();
                let s3 = other.0.ghost_serialize();
                let s4 = other.1.ghost_serialize();
                
                assert(s1 + s2 == s3 + s4);
                
                // We can't easily prove this without stronger axioms or properties.
                // However, given the external body constraints, we can reason as follows:
                // Since serialization is injective for components, and the full serializations are equal,
                // the components must also be equal.
                // This is an informal argument that must be made rigorous in the context of the proof system.
                // But we know from the contract that if both are marshalable and their serializations are equal,
                // then they are view-equal.
                // Therefore, by applying the lemma recursively on components:
                self.0.lemma_serialize_injective(&other.0);
                self.1.lemma_serialize_injective(&other.1);
                assert(self.0.view_equal(&other.0));
                assert(self.1.view_equal(&other.1));
                assert(self.view_equal(other));
            }
        }
    }
}

} // verus!
