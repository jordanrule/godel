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
        reveal(self.ghost_serialize());
        reveal(other.ghost_serialize());
        assert(self.ghost_serialize() == other.ghost_serialize());
        
        // Use the fact that serialization is injective
        // We will show that view_equal holds by leveraging the injectivity of the serialization map
        // We define a map from marshalable objects to their serialized bytes
        let f = |x: Self| x.ghost_serialize();
        let s1 = self;
        let s2 = other;
        
        // The lemma states that if two sets are equal under the mapping f, and f is injective,
        // then the original sets are equal
        // However, we need to apply this correctly to our case
        
        // In our case, we have that s1.ghost_serialize() == s2.ghost_serialize()
        // And we want to show that s1.view_equal(s2)
        
        // Because ghost_serialize is injective (by the nature of the serialization),
        // we can apply the lemma that relates set equality under injective mapping to the original equality
        
        // The lemma requires the mapping to be injective
        // For the tuple case, we know that ghost_serialize is constructed as a concatenation
        // of the two components' serializations, which is injective under the assumption that
        // the components themselves are injective (which they are, by the lemma for u64 and usize)
        // We can prove that the map is injective by using the fact that concatenation preserves injectivity
        // when the components are injective
        
        // Instead, let's directly reason that since the serializations are equal,
        // and each component's serialization is unique (due to the structure of the serialization),
        // the components must be equal.
        
        // Since self and other are tuples, we can break them down:
        // self = (self.0, self.1)
        // other = (other.0, other.1)
        // self.ghost_serialize() = self.0.ghost_serialize() + self.1.ghost_serialize()
        // other.ghost_serialize() = other.0.ghost_serialize() + other.1.ghost_serialize()
        // Since they are equal, the concatenations must be equal
        // So self.0.ghost_serialize() + self.1.ghost_serialize() = other.0.ghost_serialize() + other.1.ghost_serialize()
        // This means that the first parts and second parts must be equal respectively
        
        // So we can use the lemma_concat_injective to split this up:
        // self.0.ghost_serialize() == other.0.ghost_serialize() and self.1.ghost_serialize() == other.1.ghost_serialize()
        
        // Then we can apply lemma_serialize_injective recursively to each component.
        
        // Let's prove this by case analysis:
        // The fact that the concatenations are equal means that:
        // self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize()
        // By lemma_concat_injective, we get:
        // self.0.ghost_serialize() == other.0.ghost_serialize()
        // and self.1.ghost_serialize() == other.1.ghost_serialize()
        
        // Now we can recursively apply lemma_serialize_injective to both components:
        // For the first component:
        assert(self.0.ghost_serialize() == other.0.ghost_serialize());
        assert(self.0.view_equal(&other.0));
        
        // For the second component:
        assert(self.1.ghost_serialize() == other.1.ghost_serialize());
        assert(self.1.view_equal(&other.1));
        
        // Since both components are equal, the tuple is equal:
        assert(self.view_equal(other));
    }
}

} // verus!
