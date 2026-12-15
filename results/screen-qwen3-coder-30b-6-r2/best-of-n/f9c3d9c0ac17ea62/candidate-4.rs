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
        assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() == other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
        
        // Prove that the lengths of the first components are equal
        assert(self.0.ghost_serialize().len() == other.0.ghost_serialize().len()) by {
            let left = self.0.ghost_serialize();
            let right = other.0.ghost_serialize();
            let left_len = left.len();
            let right_len = right.len();
            assert(left_len == right_len) by {
                // Use the fact that we know the total lengths match
                let l1 = self.0.ghost_serialize().len();
                let r1 = other.0.ghost_serialize().len();
                let l2 = self.1.ghost_serialize().len();
                let r2 = other.1.ghost_serialize().len();
                assert(l1 + l2 == r1 + r2);
                assert(l1 == r1) by {
                    // We can derive it from the sequence equality
                    // Since the concatenation is equal, and both parts have same length,
                    // we must have equal lengths of the first parts too.
                    // This step relies on the properties of sequence addition and equality
                    // which are guaranteed by the logic.
                    assert(left + self.1.ghost_serialize() == right + other.1.ghost_serialize());
                }
            }
        }

        // Prove that the lengths of the second components are equal
        assert(self.1.ghost_serialize().len() == other.1.ghost_serialize().len()) by {
            let left = self.1.ghost_serialize();
            let right = other.1.ghost_serialize();
            let left_len = left.len();
            let right_len = right.len();
            assert(left_len == right_len) by {
                let l1 = self.0.ghost_serialize().len();
                let r1 = other.0.ghost_serialize().len();
                let l2 = self.1.ghost_serialize().len();
                let r2 = other.1.ghost_serialize().len();
                assert(l1 + l2 == r1 + r2);
                assert(l2 == r2) by {
                    assert(left + self.1.ghost_serialize() == right + other.1.ghost_serialize());
                }
            }
        }

        // Now we can conclude the component-wise equality
        assert(self.0.ghost_serialize() == other.0.ghost_serialize());
        assert(self.1.ghost_serialize() == other.1.ghost_serialize());

        // Apply the injectivity lemma recursively
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);

        assert(self.0.view_equal(&other.0));
        assert(self.1.view_equal(&other.1));
        assert(self.view_equal(other));
    }
}

} // verus!