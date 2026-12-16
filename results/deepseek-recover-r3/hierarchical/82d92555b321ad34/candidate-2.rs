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

proof fn godel_subgoal_0(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        a.len() + b.len() <= c.len() + d.len(),
        a + b == (c + d).subrange(0, (a.len() + b.len()) as int),
    ensures
        (a.len() <= c.len() ==> a == c.subrange(0, a.len() as int)) &&
        (c.len() <= a.len() ==> c == a.subrange(0, c.len() as int)) &&
        (a == c ==> b == d.subrange(0, b.len() as int)),
{
    if a.len() <= c.len() {
        assert forall|i: int| 0 <= i < a.len() implies
            a[i] == c.subrange(0, a.len() as int)[i]
        by {
            assert(0 <= i < a.len() + b.len());
            assert((a + b)[i] == a[i]);
            assert((a + b)[i] == (c + d).subrange(0, (a.len() + b.len()) as int)[i]);
            assert((c + d).subrange(0, (a.len() + b.len()) as int)[i] == (c + d)[i]);
            assert(i < c.len());
            assert((c + d)[i] == c[i]);
            assert(c.subrange(0, a.len() as int)[i] == c[i]);
        }
        assert(c.subrange(0, a.len() as int).len() == a.len());
        assert(a =~= c.subrange(0, a.len() as int));
    }

    if c.len() <= a.len() {
        assert forall|i: int| 0 <= i < c.len() implies
            c[i] == a.subrange(0, c.len() as int)[i]
        by {
            assert(i < a.len());
            assert(0 <= i < a.len() + b.len());
            assert((a + b)[i] == a[i]);
            assert((a + b)[i] == (c + d).subrange(0, (a.len() + b.len()) as int)[i]);
            assert((c + d).subrange(0, (a.len() + b.len()) as int)[i] == (c + d)[i]);
            assert((c + d)[i] == c[i]);
            assert(a.subrange(0, c.len() as int)[i] == a[i]);
        }
        assert(a.subrange(0, c.len() as int).len() == c.len());
        assert(c =~= a.subrange(0, c.len() as int));
    }

    if a == c {
        assert(a.len() == c.len());
        assert(b.len() <= d.len());
        assert forall|j: int| 0 <= j < b.len() implies
            b[j] == d.subrange(0, b.len() as int)[j]
        by {
            let i = a.len() + j;
            assert(0 <= i < a.len() + b.len());
            assert((a + b)[i] == b[j]);
            assert((a + b)[i] == (c + d).subrange(0, (a.len() + b.len()) as int)[i]);
            assert((c + d).subrange(0, (a.len() + b.len()) as int)[i] == (c + d)[i]);
            assert(i < c.len() + d.len());
            assert(i >= c.len());
            assert((c + d)[i] == d[j]);
            assert(d.subrange(0, b.len() as int)[j] == d[j]);
        }
        assert(d.subrange(0, b.len() as int).len() == b.len());
        assert(b =~= d.subrange(0, b.len() as int));
    }

    assert(
        (a.len() <= c.len() ==> a == c.subrange(0, a.len() as int)) &&
        (c.len() <= a.len() ==> c == a.subrange(0, c.len() as int)) &&
        (a == c ==> b == d.subrange(0, b.len() as int))
    );
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
