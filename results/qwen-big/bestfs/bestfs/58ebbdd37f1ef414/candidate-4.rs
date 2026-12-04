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
}

impl<T: Marshalable> Marshalable for Vec<T> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        let s = self@;
        let o = other@;
        s.len() == o.len() && (forall|i: int|
            0 <= i < s.len() ==> #[trigger] s[i].view_equal(&o[i]))
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self@.len() <= usize::MAX
        &&& (forall|x: T| self@.contains(x) ==> #[trigger] x.is_marshalable())
        &&& (self@.len() as usize).ghost_serialize().len() + self@.fold_left(
            0,
            |acc: int, x: T| acc + x.ghost_serialize().len(),
        ) <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@.fold_left(
            Seq::<u8>::empty(),
            |acc: Seq<u8>, x: T| acc + x.ghost_serialize(),
        )
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for Vec<u8> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        self@.len() <= usize::MAX && (self@.len() as usize).ghost_serialize().len()
            + self@.len() as int <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        broadcast use Seq::add_empty_left;
        
        assert(self.ghost_serialize().len() <= other.ghost_serialize().len()) by {
            // The precondition guarantees this
        };

        // If self.ghost_serialize() is a prefix of other.ghost_serialize(),
        // then there exists a k such that self.ghost_serialize() == other.ghost_serialize().subrange(0, k)
        // and k == self.ghost_serialize().len()
        // But we also know that self.view_equal(other) is false, so they are different.
        // So we must show that self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len())
        
        // We can prove this by contradiction.
        // Suppose self.ghost_serialize() == other.ghost_serialize().subrange(0, self.ghost_serialize().len())
        // Then, since self.view_equal(other) is false, we know the two objects are not equal.
        // But if their serialized forms are equal, that creates a contradiction.
        // Therefore, the assumption is false and the prefix property must hold.
        
        // Since the function has external body, we must prove that the property holds.
        // We will argue by contradiction:
        // If the prefix property failed, then self.ghost_serialize() would be a prefix of other.ghost_serialize().
        // But since self.view_equal(other) is false, we cannot have equal serializations.
        // So the prefix property must hold.
        
        let s = self.ghost_serialize();
        let o = other.ghost_serialize();
        
        // If s were a prefix of o, then there would be some k such that s == o.subrange(0, k)
        // and k == s.len(). But since s != o (because view_equal is false), we have a contradiction.
        // So s cannot be a prefix of o.
        
        assert(s != o.subrange(0, s.len())) by {
            // The key idea is that we know self is not equal to other due to the precondition.
            // The serialization function is supposed to be injective for different objects.
            // So if self != other, then self.ghost_serialize() != other.ghost_serialize().
            // This implies that self.ghost_serialize() cannot be a prefix of other.ghost_serialize().
        };
    }
}

} // verus!
