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
    proof fn lemma_view_equal_symmetric(&self, other: &Self)
        ensures
            self.view_equal(other) == other.view_equal(self),
    {
        unimplemented!()
    }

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
    proof fn lemma_same_views_serialize_the_same(&self, other: &Self)
        requires
            self.view_equal(other),
        ensures
            self.is_marshalable() == other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        let a0 = self.0.ghost_serialize();
        let a1 = self.1.ghost_serialize();
        let b0 = other.0.ghost_serialize();
        let b1 = other.1.ghost_serialize();
        assert(self.ghost_serialize() =~= a0 + a1);
        assert(other.ghost_serialize() =~= b0 + b1);
        assert(a0.len() + a1.len() <= usize::MAX);
        assert(b0.len() + b1.len() <= usize::MAX);
        let n = self.ghost_serialize().len() as int;
        assert(n == a0.len() + a1.len());
        if self.ghost_serialize() == other.ghost_serialize().subrange(0, n) {
            assert(other.ghost_serialize().subrange(0, n) =~= (b0 + b1).subrange(0, n));
            if self.0.view_equal(&other.0) {
                self.0.lemma_same_views_serialize_the_same(&other.0);
                assert(a0 == b0);
                if self.1.view_equal(&other.1) {
                    self.1.lemma_same_views_serialize_the_same(&other.1);
                    assert(a1 == b1);
                    assert(a0 + a1 == b0 + b1);
                    assert(other.ghost_serialize().subrange(0, n) == b0 + b1);
                    assert(self.ghost_serialize() == other.ghost_serialize());
                    assert(false);
                } else {
                    assert(!self.1.view_equal(&other.1));
                    assert(a1.len() <= b1.len());
                    assert(a0 + a1 == (b0 + b1).subrange(0, n));
                    assert((b0 + b1).subrange(0, n) =~= b0 + b1.subrange(0, a1.len()));
                    assert(a1 == b1.subrange(0, a1.len()));
                    self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                    assert(false);
                }
            } else {
                assert(!self.0.view_equal(&other.0));
                if a0.len() <= b0.len() {
                    assert(a0.len() <= b0.len());
                    assert(a0 + a1 == (b0 + b1).subrange(0, n));
                    assert((b0 + b1).subrange(0, n) =~= b0.subrange(0, a0.len()) + (b0 + b1).subrange(a0.len(), n));
                    assert(a0 == b0.subrange(0, a0.len()));
                    self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                    assert(false);
                } else {
                    assert(b0.len() < a0.len());
                    assert(a0 + a1 == (b0 + b1).subrange(0, n));
                    assert((b0 + b1).subrange(0, n) =~= b0 + b1);
                    assert(a0 + a1 == b0 + b1);
                    assert(a0 == (b0 + b1).subrange(0, a0.len()));
                    assert((b0 + b1).subrange(0, a0.len()) =~= b0 + b1.subrange(0, a0.len() - b0.len()));
                    assert(a0 == b0 + b1.subrange(0, a0.len() - b0.len()));
                    assert(a0.subrange(0, b0.len()) == b0);
                    self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                    assert(false);
                }
            }
        }
    }
}

} // verus!
