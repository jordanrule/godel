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
        let s = self.0.ghost_serialize();
        let t = self.0.ghost_serialize();
        let u = self.1.ghost_serialize();
        let v = other.0.ghost_serialize();
        let w = other.1.ghost_serialize();
        let sl = s.len();
        let ul = u.len();
        let vl = v.len();
        let wl = w.len();
        if self.0.view_equal(&other.0) {
            self.0.lemma_same_views_serialize_the_same(&other.0);
            assert(s == v);
            assert(self.0.is_marshalable() == other.0.is_marshalable());
            assert(sl == vl);
            if self.1.view_equal(&other.1) {
                self.1.lemma_same_views_serialize_the_same(&other.1);
                assert(u == w);
                assert(self.1.is_marshalable() == other.1.is_marshalable());
                assert(ul == wl);
                assert(self.ghost_serialize() == other.ghost_serialize());
                assert(other.ghost_serialize().subrange(0, (sl + ul) as int) == other.ghost_serialize());
                assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, (sl + ul) as int));
            } else {
                self.1.lemma_view_equal_symmetric(&other.1);
                assert(!other.1.view_equal(&self.1));
                assert(other.1.ghost_serialize().len() <= self.1.ghost_serialize().len() || self.1.ghost_serialize().len() <= other.1.ghost_serialize().len());
                if ul <= wl {
                    self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                    assert(u != w.subrange(0, ul as int));
                    assert(other.ghost_serialize().subrange(0, (sl + ul) as int) == v + w.subrange(0, ul as int));
                    assert(self.ghost_serialize() == s + u);
                    assert(s == v);
                    assert(s + u != v + w.subrange(0, ul as int));
                } else {
                    other.1.lemma_view_equal_symmetric(&self.1);
                    other.1.lemma_serialization_is_not_a_prefix_of(&self.1);
                    assert(w != u.subrange(0, wl as int));
                    assert(other.ghost_serialize().subrange(0, (sl + ul) as int) == v + w);
                    assert(self.ghost_serialize() == s + u);
                    assert(s == v);
                    assert(s + u != v + w);
                }
            }
        } else {
            self.0.lemma_view_equal_symmetric(&other.0);
            assert(!other.0.view_equal(&self.0));
            if sl <= vl {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(s != v.subrange(0, sl as int));
                assert(other.ghost_serialize().subrange(0, (sl + ul) as int) == v.subrange(0, (sl + ul) as int));
                assert(v.subrange(0, sl as int) == v.subrange(0, (sl + ul) as int).subrange(0, sl as int));
                assert(s != v.subrange(0, (sl + ul) as int).subrange(0, sl as int));
                assert(s + u != v.subrange(0, (sl + ul) as int));
            } else {
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(v != s.subrange(0, vl as int));
                assert(other.ghost_serialize().subrange(0, (sl + ul) as int) == v);
                assert(s + u != v);
            }
        }
    }
}

} // verus!
