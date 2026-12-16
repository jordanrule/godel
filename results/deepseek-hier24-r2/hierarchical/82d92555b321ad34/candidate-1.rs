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
        (a.len() <= c.len() && a != c.take(a.len()))
            || (c.len() <= a.len() && c != a.take(c.len())),
    ensures
        a + b != (c + d).take(a.len() + b.len()),
{
    let n = a.len();
    let m = c.len();
    let l = n + b.len();

    if n <= m && a != c.take(n) {
        assert(c.take(n).len() == n);
        assert(exists|i: int| 0 <= i && i < n && a[i] != c.take(n)[i]) by {
            if !(exists|i: int| 0 <= i && i < n && a[i] != c.take(n)[i]) {
                assert forall|i: int| 0 <= i && i < n implies a[i] == c.take(n)[i];
                assert(a.len() == c.take(n).len());
                assert(a =~= c.take(n));
            }
        }

        let i: int = choose|i: int| 0 <= i && i < n && a[i] != c.take(n)[i];
        assert(0 <= i && i < n);
        assert(a[i] != c.take(n)[i]);
        assert(c.take(n)[i] == c[i]);
        assert((a + b)[i] == a[i]);
        assert((c + d)[i] == c[i]);
        assert((c + d).take(l)[i] == (c + d)[i]);

        if a + b == (c + d).take(l) {
            assert((a + b)[i] == (c + d).take(l)[i]);
            assert(false);
        }
        assert(a + b != (c + d).take(l));
    } else {
        assert(m <= n && c != a.take(m));

        assert(a.take(m).len() == m);
        assert(exists|j: int| 0 <= j && j < m && c[j] != a.take(m)[j]) by {
            if !(exists|j: int| 0 <= j && j < m && c[j] != a.take(m)[j]) {
                assert forall|j: int| 0 <= j && j < m implies c[j] == a.take(m)[j];
                assert(c.len() == a.take(m).len());
                assert(c =~= a.take(m));
            }
        }

        let j: int = choose|j: int| 0 <= j && j < m && c[j] != a.take(m)[j];
        assert(0 <= j && j < m);
        assert(c[j] != a.take(m)[j]);
        assert(a.take(m)[j] == a[j]);
        assert((a + b)[j] == a[j]);
        assert((c + d)[j] == c[j]);
        assert((c + d).take(l)[j] == (c + d)[j]);

        if a + b == (c + d).take(l) {
            assert((a + b)[j] == (c + d).take(l)[j]);
            assert(false);
        }
        assert(a + b != (c + d).take(l));
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
