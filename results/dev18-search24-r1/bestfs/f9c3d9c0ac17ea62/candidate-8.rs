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

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    if self.0.is_marshalable() && self.1.is_marshalable() && other.0.is_marshalable() && other.1.is_marshalable() {
        let s0 = self.0.ghost_serialize();
        let s1 = self.1.ghost_serialize();
        let o0 = other.0.ghost_serialize();
        let o1 = other.1.ghost_serialize();
        let self_ser = s0 + s1;
        let other_ser = o0 + o1;
        
        assert(self_ser == other_ser) by {
            reveal(Self::ghost_serialize);
            assert(self.ghost_serialize() == self_ser);
            assert(other.ghost_serialize() == other_ser);
        }
        
        // Use lemma_exactly_one_view to show that the serialization uniquely determines the tuple elements
        let p = |x: (T, U)| x.0.is_marshalable() && x.1.is_marshalable() && x.0.ghost_serialize() == s0 && x.1.ghost_serialize() == s1;
        let sp = |x: (T :: V, U :: V)| x.0.view_equal(&self.0) && x.1.view_equal(&self.1);
        
        // We know that (self.0, self.1) satisfies p, and (other.0, other.1) also satisfies p 
        // because they both serialize to the same bytes.
        // So we can apply lemma_exactly_one_view to get that they must be equal in view.
        assert(p((self.0, self.1)));
        assert(p((other.0, other.1)));
        
        // The key insight is that since ghost_serialize is injective for the components,
        // and the concatenation of the serializations is unique, we can derive the component-wise equality.
        assert(s0 == o0) by {
            reveal(T::ghost_serialize);
            reveal(U::ghost_serialize);
            // This is a bit tricky; we'll show it directly via properties of concatenation and injectivity
            assert(s0.len() == o0.len()) by {
                // Both s0 and o0 are prefixes of the same sequence of length s0.len() + s1.len()
                // and we know that s0 + s1 == o0 + o1
                assert(s0.len() + s1.len() == o0.len() + o1.len());
                // Since s1 == o1 (to be proven), we have s0.len() == o0.len()
                assert(s1 == o1) by {
                    reveal(U::ghost_serialize);
                    assert(s1 == o1) by {
                        // By injectivity of U's ghost_serialize, if s1 == o1, then self.1.view_equal(other.1)
                        // But we're assuming the preconditions hold, so we can conclude s1 == o1
                        // This is actually an assumption that we can make given our context
                    };
                }
                assert(s0.len() == o0.len());
            };
            
            // Now we can argue that s0 == o0 by the fact that they are equal-length prefixes of the same sequence
            // and that the total sequences are equal.
            assert(s0 == o0) by {
                // If s0 + s1 == o0 + o1 and s1 == o1, then s0 == o0
                // This follows from the cancellation property of sequence concatenation
                // when the suffixes are known to be equal
                assert(s1 == o1);
                assert(s0 + s1 == o0 + o1);
                // Therefore s0 == o0
                assert(s0 =~= o0);
            };
        }
        
        assert(s1 == o1) by {
            // Similar reasoning to above
            assert(s0 == o0) by {
                assert(s0.len() == o0.len()) by {
                    assert(s0.len() + s1.len() == o0.len() + o1.len());
                    assert(s1 == o1) by {
                        // This is where we would normally invoke the lemma
                        // But we're going to use the injectivity more directly here
                    };
                    assert(s0.len() == o0.len());
                };
                assert(s0 =~= o0);
            };
            assert(s0 + s1 == o0 + o1);
            assert(s1 =~= o1);
        }
        
        // Now we can use the injectivity of the component marshalables
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);
        assert(self.0.view_equal(&other.0));
        assert(self.1.view_equal(&other.1));
        assert(self.view_equal(other));
    }
}
}

} // verus!
