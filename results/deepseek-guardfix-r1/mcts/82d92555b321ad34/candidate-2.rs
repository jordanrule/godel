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
        let b = other.0.ghost_serialize();
        let c = self.1.ghost_serialize();
        let d = other.1.ghost_serialize();
        let la: int = a.len() as int;
        let lb: int = b.len() as int;
        let lc: int = c.len() as int;
        let ld: int = d.len() as int;
        assert(self.ghost_serialize() == a + c);
        assert(other.ghost_serialize() == b + d);
        assert(self.ghost_serialize().len() == la + lc);
        assert(other.ghost_serialize().len() == lb + ld);
        if self.ghost_serialize() == other.ghost_serialize().subrange(0, self.ghost_serialize().len()) {
            assert(other.ghost_serialize().subrange(0, la + lc) == (b + d).subrange(0, la + lc));
            assert((b + d).subrange(0, la + lc) == (b + d).take(la + lc));
            assert(a + c == (b + d).take(la + lc));
            if la <= lb {
                assert((a + c).take(la) == a);
                assert((b + d).take(la) == b.take(la));
                assert(a == b.take(la));
                assert(a == b.subrange(0, la));
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(self.0.view_equal(&other.0));
                self.0.lemma_same_views_serialize_the_same(&other.0);
                assert(la == lb);
            } else {
                assert(lb <= la);
                assert((b + d).take(lb) == b);
                assert((a + c).take(lb) == a.take(lb));
                assert(b == a.take(lb));
                assert(b == a.subrange(0, lb));
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(other.0.view_equal(&self.0));
                other.0.lemma_same_views_serialize_the_same(&self.0);
                assert(self.0.view_equal(&other.0));
                assert(la == lb);
            }
            assert(la == lb);
            assert(a == b);
            assert(a + c == b + d);
            assert(c == d);
            if lc <= ld {
                assert((a + c).subrange(la, la + lc) == c);
                assert((b + d).subrange(la, la + lc) == d.subrange(0, lc));
                assert(c == d.subrange(0, lc));
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                assert(self.1.view_equal(&other.1));
                self.1.lemma_same_views_serialize_the_same(&other.1);
                assert(lc == ld);
            } else {
                assert(ld <= lc);
                assert((b + d).subrange(la, la + ld) == d);
                assert((a + c).subrange(la, la + ld) == c.subrange(0, ld));
                assert(d == c.subrange(0, ld));
                other.1.lemma_serialization_is_not_a_prefix_of(&self.1);
                assert(other.1.view_equal(&self.1));
                other.1.lemma_same_views_serialize_the_same(&self.1);
                assert(self.1.view_equal(&other.1));
                assert(lc == ld);
            }
            assert(self.1.view_equal(&other.1));
            assert(self.view_equal(other));
            assert(false);
        }
}
}

} // verus!
