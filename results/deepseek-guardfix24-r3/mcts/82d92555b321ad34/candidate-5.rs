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
    assert(self.ghost_serialize() == a0 + a1);
    assert(other.ghost_serialize() == b0 + b1);
    if !self.0.view_equal(&other.0) {
        if a0.len() <= b0.len() {
            if self.ghost_serialize() == other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ) {
                assert(a0 + a1 == (b0 + b1).subrange(0, (a0 + a1).len() as int));
                assert forall|i: int| 0 <= i < a0.len() implies a0[i] == b0.subrange(
                    0,
                    a0.len() as int,
                )[i] by {
                    assert((a0 + a1)[i] == a0[i]);
                    assert((b0 + b1).subrange(0, (a0 + a1).len() as int)[i] == (b0 + b1)[i]);
                    assert((b0 + b1)[i] == b0[i]);
                };
                assert(a0 =~= b0.subrange(0, a0.len() as int));
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(false);
            }
        } else {
            if self.ghost_serialize() == other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ) {
                assert(a0 + a1 == (b0 + b1).subrange(0, (a0 + a1).len() as int));
                assert forall|i: int| 0 <= i < b0.len() implies b0[i] == a0.subrange(
                    0,
                    b0.len() as int,
                )[i] by {
                    assert((a0 + a1)[i] == a0[i]);
                    assert((b0 + b1).subrange(0, (a0 + a1).len() as int)[i] == (b0 + b1)[i]);
                    assert((b0 + b1)[i] == b0[i]);
                };
                assert(b0 =~= a0.subrange(0, b0.len() as int));
                self.0.lemma_view_equal_symmetric(&other.0);
                assert(!other.0.view_equal(&self.0));
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(false);
            }
        }
    } else {
        self.0.lemma_same_views_serialize_the_same(&other.0);
        assert(a0 == b0);
        assert(a0.len() == b0.len());
        assert(!self.1.view_equal(&other.1));
        assert(a1.len() <= b1.len());
        if self.ghost_serialize() == other.ghost_serialize().subrange(
            0,
            self.ghost_serialize().len() as int,
        ) {
            assert(a0 + a1 == (b0 + b1).subrange(0, (a0 + a1).len() as int));
            assert forall|i: int| 0 <= i < a1.len() implies a1[i] == b1.subrange(
                0,
                a1.len() as int,
            )[i] by {
                assert((a0 + a1)[a0.len() + i] == a1[i]);
                assert((b0 + b1).subrange(0, (a0 + a1).len() as int)[a0.len() + i]
                    == (b0 + b1)[a0.len() + i]);
                assert((b0 + b1)[a0.len() + i] == b1[i]);
            };
            assert(a1 =~= b1.subrange(0, a1.len() as int));
            self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
            assert(false);
        }
    }
}
}

} // verus!
