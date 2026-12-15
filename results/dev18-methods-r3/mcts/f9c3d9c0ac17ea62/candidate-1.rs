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
        reveal(self.0.is_marshalable());
        reveal(self.1.is_marshalable());
        reveal(other.0.is_marshalable());
        reveal(other.1.is_marshalable());

        let s0 = self.0.ghost_serialize();
        let s1 = self.1.ghost_serialize();
        let o0 = other.0.ghost_serialize();
        let o1 = other.1.ghost_serialize();

        assert(s0 + s1 == o0 + o1) by {
            reveal(self.0.ghost_serialize());
            reveal(self.1.ghost_serialize());
            reveal(other.0.ghost_serialize());
            reveal(other.1.ghost_serialize());
        };

        if s0.len() == 0 {
            assert(s1 == o1) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
            };
            assert(s1.len() == o1.len()) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
            };
            assert(s1 == o1) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
                assert(s0.len() == 0);
                assert(s0 == o0);
            };
            assert(self.1.view_equal(&other.1));
        } else if s1.len() == 0 {
            assert(s0 == o0) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
            };
            assert(s0.len() == o0.len()) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
            };
            assert(s0 == o0) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
                assert(s1.len() == 0);
                assert(s1 == o1);
            };
            assert(self.0.view_equal(&other.0));
        } else {
            assert(s0.len() == o0.len()) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
                assert(s1.len() == o1.len());
            };
            assert(s1.len() == o1.len()) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
                assert(s0.len() == o0.len());
            };
            assert(s0 == o0) by {
                reveal(s0);
                reveal(o0);
                assert(s0 + s1 == o0 + o1);
                assert(s1.len() == o1.len());
                assert(s0.len() == o0.len());
                self.0.lemma_serialize_injective(&other.0);
            };
            assert(s1 == o1) by {
                reveal(s1);
                reveal(o1);
                assert(s0 + s1 == o0 + o1);
                assert(s0.len() == o0.len());
                assert(s1.len() == o1.len());
                self.1.lemma_serialize_injective(&other.1);
            };
            assert(self.0.view_equal(&other.0));
            assert(self.1.view_equal(&other.1));
        }

        assert(self.view_equal(other));
    }
}

} // verus!
