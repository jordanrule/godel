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
            // Use the lemma about sequence equality and concatenation
            // If a + b = c + d and a is non-empty, then either:
            // 1. a is a prefix of c, and d = prefix(c,len(a)) + suffix(c,len(a))
            // 2. c is a prefix of a, and b = prefix(a,len(c)) + suffix(a,len(c))
            // But since a and c are both non-empty, and the lengths of a + b and c + d match,
            // we can show that a = c and b = d
            
            let len_self0 = self.0.ghost_serialize().len();
            let len_other0 = other.0.ghost_serialize().len();
            
            // We know that len_self0 > 0
            assert(len_self0 > 0);
            
            // From the equality of concatenated sequences, we can derive that
            // the lengths must match, so len_self0 == len_other0
            assert(len_self0 == len_other0);
            
            // Now, since the first parts have equal lengths and their concatenations are equal,
            // we must have that the first parts are equal and the second parts are equal.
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