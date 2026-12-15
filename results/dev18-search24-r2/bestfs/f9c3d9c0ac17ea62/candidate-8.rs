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
    proof fn lemma_serialize_injective(&self, other: &Self)
        requires
            self.is_marshalable(),
            other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
        ensures
            self.view_equal(other),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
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
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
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
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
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
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

proof fn lemma_concatenation_injectivity<T, U>(
    a: Seq<u8>,
    b: Seq<u8>,
    c: Seq<u8>,
    d: Seq<u8>,
) requires
    a.len() + b.len() == c.len() + d.len(),
    a + b == c + d,
ensures
    a == c && b == d,
{
    reveal(Seq::<u8>::+);
    reveal(Seq::<u8>::len);
    let len_a = a.len();
    let len_c = c.len();
    let len_b = b.len();
    let len_d = d.len();

    assert(len_a + len_b == len_c + len_d);

    // Case analysis based on whether len_a >= len_c
    if len_a >= len_c {
        // Then a[:len_c] == c and a[len_c:] == b
        let prefix_a = a.subrange(0, len_c as int);
        let suffix_a = a.subrange(len_c as int, (len_a + len_b) as int);
        assert(prefix_a == c);
        assert(suffix_a == b);
        assert(a == prefix_a + suffix_a);
        assert(c + b == a);
        assert(c + d == a);
        assert(b == d);
        assert(a == c + b);
        assert(a == c + d);
        assert(c == c);
        assert(a == c && b == d);
    } else {
        // Then c[:len_a] == a and c[len_a:] == d
        let prefix_c = c.subrange(0, len_a as int);
        let suffix_c = c.subrange(len_a as int, (len_c + len_d) as int);
        assert(prefix_c == a);
        assert(suffix_c == d);
        assert(c == prefix_c + suffix_c);
        assert(a + d == c);
        assert(a + b == c);
        assert(d == b);
        assert(c == a + d);
        assert(a == a);
        assert(a == c && b == d);
    }
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    if self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize() {
        assert(self.0.ghost_serialize() == other.0.ghost_serialize() && self.1.ghost_serialize() == other.1.ghost_serialize()) by {
            reveal(Marshalable::ghost_serialize);
            reveal(Marshalable::is_marshalable);
            reveal((T, U)::ghost_serialize);
            assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() == other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
            lemma_concatenation_injectivity::<T, U>(
                self.0.ghost_serialize(),
                self.1.ghost_serialize(),
                other.0.ghost_serialize(),
                other.1.ghost_serialize(),
            );
        }
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);
        assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1));
        assert(self.view_equal(other));
    }
}
}

} // verus!
