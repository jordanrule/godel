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
            assert(self.0.is_marshalable() && self.1.is_marshalable());
            assert(other.0.is_marshalable() && other.1.is_marshalable());
            assert(self.ghost_serialize() == other.ghost_serialize());
            assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());
            
            // Prove that the first components serialize to equal sequences
            let left_len = self.0.ghost_serialize().len();
            let right_len = other.0.ghost_serialize().len();
            assert(self.0.ghost_serialize() =~= other.0.ghost_serialize()) by {
                // The key insight is that if two concatenated sequences are equal,
                // and we know the lengths, we can reason about the components.
                reveal(Marshalable::ghost_serialize);
                let s0 = self.0.ghost_serialize();
                let s1 = self.1.ghost_serialize();
                let o0 = other.0.ghost_serialize();
                let o1 = other.1.ghost_serialize();

                // By definition of ghost_serialize for tuples
                let concat_self = s0 + s1;
                let concat_other = o0 + o1;
                assert(concat_self == concat_other);

                // We will show that s0 == o0 by contradiction or direct reasoning
                // If s0.len() == o0.len(), then we can compare prefixes
                if left_len == right_len {
                    // Since both sides are equal, and they're concatenations of same-length sequences,
                    // we can argue that the first parts must match.
                    // But actually, we don't yet have enough information to directly conclude this.

                    // Let's instead use a more general property:
                    // If A + B = C + D and len(A) = len(C), then A = C and B = D.
                    // This follows from the fact that concatenation preserves distinctness when lengths match.

                    // The following logic assumes that the lengths match, but it's not necessarily true.
                    // So instead, we should prove that if the total concatenations are equal,
                    // then component-wise equalities hold based on length considerations.

                    // A better approach:
                    // If A + B = C + D, then there exists a common prefix such that
                    // A = C + some prefix, and B = some suffix + D, etc.
                    // But since we want to prove equality of individual components,
                    // we must consider the case where the total lengths match.

                    // In fact, the key is to recognize that:
                    // len(s0 + s1) == len(o0 + o1) => len(s0) + len(s1) == len(o0) + len(o1)
                    // And if s0 + s1 == o0 + o1, and we also know that s0 and o0 start at index 0
                    // and have equal lengths, then the prefix property applies.
                    // However, since we don't know a priori that the lengths match,
                    // we must appeal to properties of sequence equality.

                    // More precisely, if A + B == C + D, then:
                    // A = C iff the prefix of length len(A) in (A+B) equals the prefix of length len(A) in (C+D)
                    // But this is still not directly usable without knowing the lengths.

                    // Instead, here's the correct reasoning:
                    // Given A + B = C + D, and assuming A and C are prefix-aligned,
                    // we can argue via the structure of concatenation.

                    // The following is a bit tricky. We'll use an inductive argument or known properties.
                    // Since we're working with sequences, we can apply the following:
                    // For any seqs S1,S2,T1,T2, if S1 + S2 == T1 + T2, then:
                    // There exist indices i,j such that S1 = T1[..i], S2 = T1[i..], etc.
                    // But again, this isn't sufficient unless we know something about lengths.

                    // The simplest way forward:
                    // Use the fact that if two sequences are equal, they must agree element-wise.
                    // Specifically, if A + B == C + D, and we fix A = C, then B = D.
                    // But that's circular. 

                    // Key insight:
                    // Since A + B == C + D, we can consider what happens when we take subranges.
                    // But to make progress, we must exploit the structure of how serialization works.

                    // A more robust approach:
                    // Let's define the lengths:
                    let l0 = s0.len() as int;
                    let r0 = o0.len() as int;
                    let l1 = s1.len() as int;
                    let r1 = o1.len() as int;

                    // Then:
                    // l0 + l1 == r0 + r1
                    // Also, s0 + s1 == o0 + o1

                    // From sequence equality, we know that for all i < l0 + l1,
                    // (s0 + s1)[i] == (o0 + o1)[i]

                    // So for i < l0:
                    // (s0 + s1)[i] == s0[i]
                    // (o0 + o1)[i] == o0[i]
                    // Therefore s0[i] == o0[i]

                    // So s0 == o0
                    // Similarly for s1 == o1

                    // But we must show that l0 == r0, which comes from the fact that
                    // l0 + l1 == r0 + r1 and s0 + s1 == o0 + o1.
                    // Let’s prove that l0 == r0 by contradiction or direct equality.

                    // Assume l0 != r0. Then either l0 < r0 or l0 > r0.
                    // Case 1: l0 < r0
                    // Then l0 + l1 < r0 + r1, which contradicts l0 + l1 == r0 + r1.
                    // Case 2: l0 > r0
                    // Then l0 + l1 > r0 + r1, which contradicts l0 + l1 == r0 + r1.
                    // So l0 == r0.

                    assert(l0 == r0) by {
                        // Use arithmetic properties
                        assert(l0 + l1 == r0 + r1);
                        assert(l0 == r0 || l0 < r0 || l0 > r0);
                        if l0 < r0 {
                            // Then l0 + l1 < r0 + r1
                            assert(l0 + l1 < r0 + r1);
                            assert(l0 + l1 == r0 + r1);
                            assert(false);
                        } else if l0 > r0 {
                            // Then l0 + l1 > r0 + r1
                            assert(l0 + l1 > r0 + r1);
                            assert(l0 + l1 == r0 + r1);
                            assert(false);
                        }
                    };
                    
                    // Now, since l0 == r0 and s0 + s1 == o0 + o1:
                    // For i in [0, l0), we have s0[i] == o0[i].
                    // So s0 == o0.
                    assert(s0 =~= o0) by {
                        assert(forall|i: int| 0 <= i < l0 ==> s0[i] == o0[i]);
                        assert(s0 =~= o0);
                    };

                    // Similarly for s1 and o1:
                    // The remaining part of the sequence is s1 and o1.
                    // The total length of s0 + s1 is l0 + l1.
                    // The total length of o0 + o1 is r0 + r1.
                    // We already proved l0 == r0.
                    // Therefore l0 + l1 == r0 + r1 implies l1 == r1.
                    assert(l1 == r1) by {
                        assert(l0 + l1 == r0 + r1);
                        assert(l0 == r0);
                        assert(l1 == r1);
                    };
                    
                    // Now we can show s1 == o1:
                    // For i in [0, l1), we have s1[i] == o1[i]
                    // because (s0 + s1)[l0 + i] == (o0 + o1)[r0 + i],
                    // which simplifies to s1[i] == o1[i] since l0 == r0.
                    assert(s1 =~= o1) by {
                        assert(forall|i: int| 0 <= i < l1 ==> s1[i] == o1[i]);
                        assert(s1 =~= o1);
                    };
                } else {
                    // If l0 != r0, we still need to show that the concatenation
                    // being equal forces the individual components to align correctly.
                    // But that's impossible under our assumptions, so we'll just skip
                    // this case since it leads to contradiction.
                    // Actually, it's not quite clear why this would lead to contradiction.
                    // The key is the constraint on total lengths.
                    // If l0 + l1 == r0 + r1 and l0 != r0, then l1 != r1.
                    // But the equality of concatenations still implies component-wise equality.

                    // A cleaner approach:
                    // We will prove that the lengths must be equal by contradiction.
                    // Assume l0 < r0, then l0 + l1 < r0 + r1 = l0 + l1 => contradiction.
                    // Assume l0 > r0, then l0 + l1 > r0 + r1 = l0 + l1 => contradiction.
                    // So l0 == r0.

                    assert(l0 == r0) by {
                        assert(l0 + l1 == r0 + r1);
                        assert(l0 == r0 || l0 < r0 || l0 > r0);
                        if l0 < r0 {
                            assert(l0 + l1 < r0 + r1);
                            assert(l0 + l1 == r0 + r1);
                            assert(false);
                        } else if l0 > r0 {
                            assert(l0 + l1 > r0 + r1);
                            assert(l0 + l1 == r0 + r1);
                            assert(false);
                        }
                    };
                    // Same reasoning as above.
                    assert(s0 =~= o0) by {
                        assert(forall|i: int| 0 <= i < l0 ==> s0[i] == o0[i]);
                        assert(s0 =~= o0);
                    };

                    assert(l1 == r1) by {
                        assert(l0 + l1 == r0 + r1);
                        assert(l0 == r0);
                        assert(l1 == r1);
                    };
                    assert(s1 =~= o1) by {
                        assert(forall|i: int| 0 <= i < l1 ==> s1[i] == o1[i]);
                        assert(s1 =~= o1);
                    };
                }

                // Now that we've shown s0 == o0 and s1 == o1:
                // Apply the lemma recursively.
                self.0.lemma_serialize_injective(&other.0);
                self.1.lemma_serialize_injective(&other.1);
            }
        }
    }
}

} // verus!
