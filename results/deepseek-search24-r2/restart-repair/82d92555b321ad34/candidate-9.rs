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
        let s = self.ghost_serialize();
        let o = other.ghost_serialize();
        let sl = s.len();
        let ol = o.len();
        assert(sl <= usize::MAX) by {
            assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX);
            assert(sl == self.0.ghost_serialize().len() + self.1.ghost_serialize().len());
        };
        assert(ol <= usize::MAX) by {
            assert(other.0.ghost_serialize().len() + other.1.ghost_serialize().len() <= usize::MAX);
            assert(ol == other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
        };
        assert(sl <= ol);
        assert(sl <= sl);
        assert(0 <= 0 <= sl <= sl);
        assert(o.subrange(0, sl as int).len() == sl);
        if self.0.view_equal(&other.0) {
            if self.1.view_equal(&other.1) {
                self.0.lemma_same_views_serialize_the_same(&other.0);
                self.1.lemma_same_views_serialize_the_same(&other.1);
                assert(s == o);
                assert(o.subrange(0, sl as int) == s);
            } else {
                self.1.lemma_view_equal_symmetric(&other.1);
                assert(!other.1.view_equal(&self.1));
                assert(self.1.ghost_serialize().len() <= other.1.ghost_serialize().len()) by {
                    assert(sl <= ol);
                    assert(sl == self.0.ghost_serialize().len() + self.1.ghost_serialize().len());
                    assert(ol == other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
                    self.0.lemma_same_views_serialize_the_same(&other.0);
                    assert(self.0.ghost_serialize() == other.0.ghost_serialize());
                    assert(self.0.ghost_serialize().len() == other.0.ghost_serialize().len());
                };
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                let a = self.1.ghost_serialize();
                let b = other.1.ghost_serialize();
                let al = a.len();
                let bl = b.len();
                assert(al <= bl);
                assert(s == self.0.ghost_serialize() + a);
                assert(o == other.0.ghost_serialize() + b);
                assert(o.subrange(0, sl as int) == other.0.ghost_serialize() + b.subrange(0, al as int));
                assert(b.subrange(0, al as int) != a);
                assert(o.subrange(0, sl as int) != s);
            }
        } else {
            self.0.lemma_view_equal_symmetric(&other.0);
            assert(!other.0.view_equal(&self.0));
            assert(self.0.ghost_serialize().len() <= other.0.ghost_serialize().len());
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            let a = self.0.ghost_serialize();
            let b = other.0.ghost_serialize();
            let al = a.len();
            let bl = b.len();
            assert(al <= bl);
            assert(al <= sl);
            assert(s == a + self.1.ghost_serialize());
            assert(o == b + other.1.ghost_serialize());
            assert(o.subrange(0, al as int) == b.subrange(0, al as int));
            assert(b.subrange(0, al as int) != a);
            assert(s.subrange(0, al as int) == a);
            assert(o.subrange(0, al as int) != s.subrange(0, al as int));
            if o.subrange(0, sl as int) == s {
                assert(o.subrange(0, al as int) == o.subrange(0, sl as int).subrange(0, al as int));
                assert(s.subrange(0, al as int) == o.subrange(0, sl as int).subrange(0, al as int));
                assert(o.subrange(0, al as int) == s.subrange(0, al as int));
            }
        }
    }
}

} // verus!
