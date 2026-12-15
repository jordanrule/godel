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
let a = self.ghost_serialize();
        let b = other.ghost_serialize();
        let a0 = self.0.ghost_serialize();
        let a1 = self.1.ghost_serialize();
        let b0 = other.0.ghost_serialize();
        let b1 = other.1.ghost_serialize();

        if a == b.subrange(0, a.len() as int) {
            if a0.len() <= b0.len() {
                assert forall|i: int|
                    0 <= i && i < a0.len()
                    implies a0[i] == b0.subrange(0, a0.len() as int)[i]
                by {
                    assert(a0[i] == a[i]);
                    assert(a[i] == b.subrange(0, a.len() as int)[i]);
                    assert(b.subrange(0, a.len() as int)[i] == b[i]);
                    assert(b[i] == b0[i]);
                    assert(b0[i] == b0.subrange(0, a0.len() as int)[i]);
                }
                assert(a0 =~= b0.subrange(0, a0.len() as int));

                if !self.0.view_equal(&other.0) {
                    self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                    assert(false);
                }
                assert(self.0.view_equal(&other.0));
            } else {
                assert(b0.len() < a0.len());
                assert forall|i: int|
                    0 <= i && i < b0.len()
                    implies b0[i] == a0.subrange(0, b0.len() as int)[i]
                by {
                    assert(b0[i] == b[i]);
                    assert(b[i] == b.subrange(0, a.len() as int)[i]);
                    assert(b.subrange(0, a.len() as int)[i] == a[i]);
                    assert(a[i] == a0[i]);
                    assert(a0[i] == a0.subrange(0, b0.len() as int)[i]);
                }
                assert(b0 =~= a0.subrange(0, b0.len() as int));

                if !other.0.view_equal(&self.0) {
                    other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                    assert(false);
                }
                assert(other.0.view_equal(&self.0));
                other.0.lemma_view_equal_symmetric(&self.0);
                assert(self.0.view_equal(&other.0));
            }

            self.0.lemma_same_views_serialize_the_same(&other.0);
            assert(a0 == b0);
            assert(a1.len() <= b1.len());

            assert forall|j: int|
                0 <= j && j < a1.len()
                implies a1[j] == b1.subrange(0, a1.len() as int)[j]
            by {
                assert(a[a0.len() + j] == a1[j]);
                assert(a[a0.len() + j] == b.subrange(0, a.len() as int)[a0.len() + j]);
                assert(b.subrange(0, a.len() as int)[a0.len() + j] == b[a0.len() + j]);
                assert(b[a0.len() + j] == b1[j]);
                assert(b1[j] == b1.subrange(0, a1.len() as int)[j]);
            }
            assert(a1 =~= b1.subrange(0, a1.len() as int));

            if !self.1.view_equal(&other.1) {
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                assert(false);
            }
            assert(self.1.view_equal(&other.1));
            assert(self.view_equal(other));
            assert(false);
        }
}
}

} // verus!
