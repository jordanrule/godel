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
        let a0 = self.0.ghost_serialize();
        let b0 = other.0.ghost_serialize();
        let a1 = self.1.ghost_serialize();
        let b1 = other.1.ghost_serialize();

        if !self.0.view_equal(&other.0) {
            if a0.len() <= b0.len() {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(a0 != b0.subrange(0, a0.len() as int));
            } else {
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(b0 != a0.subrange(0, b0.len() as int));
            }
            assert(a0 + a1 != b0 + b1) by {
                if a0.len() <= b0.len() {
                    assert(a0 == (a0 + a1).subrange(0, a0.len() as int));
                    assert(b0 == (b0 + b1).subrange(0, b0.len() as int));
                    assert((a0 + a1).subrange(0, a0.len() as int) != b0.subrange(0, a0.len() as int));
                } else {
                    assert(b0 == (b0 + b1).subrange(0, b0.len() as int));
                    assert(a0 == (a0 + a1).subrange(0, a0.len() as int));
                    assert((b0 + b1).subrange(0, b0.len() as int) != a0.subrange(0, b0.len() as int));
                }
            }
            assert(false);
        }
        assert(self.0.view_equal(&other.0));

        assert(a0 == b0) by {
            self.0.lemma_serialize_injective(&other.0);
        }
        assert(a0 + a1 == b0 + b1);
        assert(a1 == b1) by {
            assert(a0 + a1 == a0 + b1);
        }
        self.1.lemma_serialize_injective(&other.1);
    }
}

} // verus!
