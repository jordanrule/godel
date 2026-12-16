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

proof fn lemma_prefix_of_concat_left<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>, d: Seq<T>)
    requires
        a.len() <= c.len(),
        a + b == (c + d).subrange(0, a.len() + b.len()),
    ensures
        a == c.take(a.len()),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == c.take(a.len())[i] by {
        assert((c + d).subrange(0, a.len() + b.len())[i] == (c + d)[i]);
        assert((c + d)[i] == c[i]);
        assert(c.take(a.len())[i] == c[i]);
    }
    assert(a =~= c.take(a.len()));
}

proof fn lemma_prefix_of_concat_right<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>, d: Seq<T>)
    requires
        c.len() <= a.len(),
        a + b == (c + d).subrange(0, a.len() + b.len()),
    ensures
        c == a.take(c.len()),
{
    assert forall|i: int| 0 <= i < c.len() implies c[i] == a.take(c.len())[i] by {
        assert((c + d).subrange(0, a.len() + b.len())[i] == (c + d)[i]);
        assert((c + d)[i] == c[i]);
        assert((a + b)[i] == a[i]);
        assert(a.take(c.len())[i] == a[i]);
    }
    assert(c =~= a.take(c.len()));
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    let a = self.0.ghost_serialize();
    let b = self.1.ghost_serialize();
    let c = other.0.ghost_serialize();
    let d = other.1.ghost_serialize();
    if self.0.view_equal(&other.0) {
        self.0.lemma_same_views_serialize_the_same(&other.0);
        assert(a == c);
        if self.1.view_equal(&other.1) {
            self.1.lemma_same_views_serialize_the_same(&other.1);
            assert(b == d);
            assert(self.ghost_serialize() == other.ghost_serialize());
            assert(other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int)
                == other.ghost_serialize());
        } else {
            self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
            assert(b != d.subrange(0, b.len() as int));
            if a + b == (c + d).subrange(0, a.len() + b.len()) {
                assert((c + d).subrange(0, a.len() + b.len())
                    == (a + d).subrange(0, a.len() + b.len()));
                assert forall|i: int| 0 <= i < b.len() implies
                    b[i] == d.subrange(0, b.len() as int)[i] by {
                    assert((a + b)[a.len() + i] == b[i]);
                    assert((c + d).subrange(0, a.len() + b.len())[a.len() + i]
                        == (c + d)[a.len() + i]);
                    assert((c + d)[a.len() + i] == d[i]);
                    assert(d.subrange(0, b.len() as int)[i] == d[i]);
                }
                assert(b =~= d.subrange(0, b.len() as int));
            }
        }
    } else {
        self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
        assert(a != c.subrange(0, a.len() as int));
        if a.len() <= c.len() {
            if a + b == (c + d).subrange(0, a.len() + b.len()) {
                lemma_prefix_of_concat_left(a, b, c, d);
                assert(a == c.subrange(0, a.len() as int));
            }
        } else {
            if a + b == (c + d).subrange(0, a.len() + b.len()) {
                lemma_prefix_of_concat_right(a, b, c, d);
                assert(c == a.subrange(0, c.len() as int));
                assert(c.subrange(0, a.len() as int) == c);
            }
        }
    }
}
}

} // verus!
