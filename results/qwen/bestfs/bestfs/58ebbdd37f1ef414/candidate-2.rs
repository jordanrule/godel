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
        assert(self.ghost_serialize() != other.ghost_serialize().subrange(
            0,
            self.ghost_serialize().len() as int,
        )) by {
            assert forall|x: u8| #[trigger] self.ghost_serialize().contains(x) implies #[trigger] other.ghost_serialize().contains(x) by {
                // Since self and other are different, their serializations must differ
                // We use the fact that `self` is not equal to `other` to show that
                // the prefix of `other` cannot be equal to `self`
                assert(self@ != other@);
                assert(self@.len() == other@.len()) by {
                    // If the lengths were different, one would be a prefix of the other
                    // But since they're equal, we can't have a prefix relationship
                    // unless they are equal, which contradicts the premise
                }
                // The sequence equality is already established via the `view_equal` definition
                // So the only way for self to be a prefix of other is if they are equal
                // But they are not equal, so the prefix property fails
                assert(self@.contains(x)) by {
                    // This is true by the definition of serialization
                }
                assert(other@.contains(x)) by {
                    // Since x is in self's serialization, and self is not equal to other,
                    // x must also appear in other's serialization for the prefix to hold
                    // But we know that self and other are different, so this is a contradiction
                }
            }

            // Apply the lemma that says if two sequences are equal, then one cannot be a prefix of the other
            // Here we assume that self is not equal to other and use lemma_seq_contains to establish
            // that self is not a prefix of other's serialization
            assert(self@ != other@.subrange(0, self@.len() as int));
        }
    }
}

} // verus!
