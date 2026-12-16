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
        let a = self.0.ghost_serialize();
        let b = self.0.ghost_serialize();
        let c = self.1.ghost_serialize();
        let d = other.1.ghost_serialize();
        let sa = self.ghost_serialize();
        let sb = other.ghost_serialize();
        if !self.0.view_equal(&other.0) {
            if self.0.ghost_serialize().len() <= other.0.ghost_serialize().len() {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(self.0.ghost_serialize() != other.0.ghost_serialize().subrange(
                    0,
                    self.0.ghost_serialize().len() as int,
                ));
                if sa == sb.subrange(0, sa.len() as int) {
                    let n = self.0.ghost_serialize().len() as int;
                    assert(sa.subrange(0, n) == self.0.ghost_serialize());
                    assert(sb.subrange(0, n) == other.0.ghost_serialize().subrange(0, n));
                    assert(sa.subrange(0, n) == sb.subrange(0, n));
                    assert(self.0.ghost_serialize() == other.0.ghost_serialize().subrange(0, n));
                }
            } else {
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(other.0.ghost_serialize() != self.0.ghost_serialize().subrange(
                    0,
                    other.0.ghost_serialize().len() as int,
                ));
                if sa == sb.subrange(0, sa.len() as int) {
                    let m = other.0.ghost_serialize().len() as int;
                    assert(sb.subrange(0, m) == other.0.ghost_serialize());
                    assert(sa.subrange(0, m) == self.0.ghost_serialize().subrange(0, m));
                    assert(sb.subrange(0, m) == sa.subrange(0, m));
                    assert(other.0.ghost_serialize() == self.0.ghost_serialize().subrange(0, m));
                }
            }
        } else {
            self.0.lemma_same_views_serialize_the_same(&other.0);
            assert(self.0.ghost_serialize() == other.0.ghost_serialize());
            if !self.1.view_equal(&other.1) {
                if self.1.ghost_serialize().len() <= other.1.ghost_serialize().len() {
                    self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                    assert(self.1.ghost_serialize() != other.1.ghost_serialize().subrange(
                        0,
                        self.1.ghost_serialize().len() as int,
                    ));
                    if sa == sb.subrange(0, sa.len() as int) {
                        let n0 = self.0.ghost_serialize().len() as int;
                        let n1 = self.1.ghost_serialize().len() as int;
                        assert(sa.subrange(n0, n0 + n1) == self.1.ghost_serialize());
                        assert(sb.subrange(n0, n0 + n1) == other.1.ghost_serialize().subrange(0, n1));
                        assert(sa.subrange(n0, n0 + n1) == sb.subrange(n0, n0 + n1));
                        assert(self.1.ghost_serialize() == other.1.ghost_serialize().subrange(0, n1));
                    }
                } else {
                    other.1.lemma_serialization_is_not_a_prefix_of(&self.1);
                    assert(other.1.ghost_serialize() != self.1.ghost_serialize().subrange(
                        0,
                        other.1.ghost_serialize().len() as int,
                    ));
                    if sa == sb.subrange(0, sa.len() as int) {
                        let n0 = self.0.ghost_serialize().len() as int;
                        let m1 = other.1.ghost_serialize().len() as int;
                        assert(sb.subrange(n0, n0 + m1) == other.1.ghost_serialize());
                        assert(sa.subrange(n0, n0 + m1) == self.1.ghost_serialize().subrange(0, m1));
                        assert(sb.subrange(n0, n0 + m1) == sa.subrange(n0, n0 + m1));
                        assert(other.1.ghost_serialize() == self.1.ghost_serialize().subrange(0, m1));
                    }
                }
            } else {
                self.1.lemma_same_views_serialize_the_same(&other.1);
                assert(self.1.ghost_serialize() == other.1.ghost_serialize());
                assert(self.view_equal(other));
            }
        }
    }
}

} // verus!
