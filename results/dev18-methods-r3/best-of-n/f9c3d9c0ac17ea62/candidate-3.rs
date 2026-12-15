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
        
        // Case analysis on whether the first component's serialization is empty
        if self.0.ghost_serialize().len() == 0 {
            assert(self.0.ghost_serialize() == other.0.ghost_serialize());
            assert(self.1.ghost_serialize() == other.1.ghost_serialize());
            assert(self.0.view_equal(&other.0));
            assert(self.1.view_equal(&other.1));
            assert(self.view_equal(other));
        } else {
            // We know that self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize()
            // Since self.0.ghost_serialize() is non-empty, we can consider two subcases:
            // 1. other.0.ghost_serialize() is longer than self.0.ghost_serialize()
            // 2. other.0.ghost_serialize() has the same length as self.0.ghost_serialize()
            // In both cases, by the properties of sequence concatenation and equality,
            // we must have that the first parts match and the second parts match.
            
            // Because the total lengths match, and the first component's serialization matches,
            // the remaining parts must also match.
            let len_self0 = self.0.ghost_serialize().len();
            let len_other0 = other.0.ghost_serialize().len();
            
            // If len_self0 < len_other0, then the prefix of other.0.ghost_serialize() 
            // matching self.0.ghost_serialize() would mean the rest of other.0.ghost_serialize() 
            // would be a prefix of self.1.ghost_serialize(), which contradicts the fact that 
            // they're all equal.
            // If len_self0 > len_other0, similarly it's impossible.
            // So we must have len_self0 == len_other0.
            assert(len_self0 == len_other0);
            
            // Now, since the prefixes match, we can deduce that the suffixes also match.
            assert(self.0.ghost_serialize() == other.0.ghost_serialize());
            assert(self.1.ghost_serialize() == other.1.ghost_serialize());
            
            // Apply injectivity of the components
            self.0.lemma_serialize_injective(&other.0);
            self.1.lemma_serialize_injective(&other.1);
            
            assert(self.0.view_equal(&other.0));
            assert(self.1.view_equal(&other.1));
            assert(self.view_equal(other));
        }
    }
}

} // verus!
