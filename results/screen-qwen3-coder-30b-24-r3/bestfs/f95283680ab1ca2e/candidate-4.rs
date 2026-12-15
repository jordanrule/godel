use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn suffix(self, pos: nat) -> Self {
        Execution {
            nat_to_state: |i: nat| (self.nat_to_state)(i + pos),
        }
    }

}

#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub pred: spec_fn(Execution<T>) -> bool,
}

impl<T> TempPred<T> {

    pub open spec fn new(pred: spec_fn(Execution<T>) -> bool) -> Self {
        TempPred {
            pred: pred,
        }
    }

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.pred)(execution)
    }

    pub open spec fn and(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) && other.satisfied_by(ex))
    }

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn later<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

pub open spec fn not<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| !temp_pred.satisfied_by(ex))
}


// File: rules.rs
	#[verifier::external_body]
proof fn later_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires later(p).satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(1)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn not_eventually_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires not(eventually(p)).satisfied_by(ex),
    ensures forall |i| !p.satisfied_by(#[trigger] ex.suffix(i))
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_propagate_forwards<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires always(p).satisfied_by(ex),
    ensures always(p).satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_p_or_eventually_q_rec<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx)),
        p.satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
	{
		unimplemented!()
	}


proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    assert forall|i: nat| p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let i = i;
        // Assume for contradiction that p.implies(always(p).or(eventually(q))) does not hold at position i
        // This means p.satisfied_by(ex.suffix(i)) is true but (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) is false
        if p.satisfied_by(ex.suffix(i)) {
            // We know p.satisfied_by(ex.suffix(i)) holds
            // We want to show that (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) must also hold
            // So we proceed by cases on whether always(p).satisfied_by(ex.suffix(i)) or eventually(q).satisfied_by(ex.suffix(i))

            // Case 1: If always(p).satisfied_by(ex.suffix(i)) holds, then we're done
            if always(p).satisfied_by(ex.suffix(i)) {
                // This is true because we already have p.satisfied_by(ex.suffix(i)) and always(p) implies p at all positions
                // So (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) is true
                assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
            } else {
                // Case 2: If always(p).satisfied_by(ex.suffix(i)) is false, we must have eventually(q).satisfied_by(ex.suffix(i)) is true
                // But we need to prove this directly
                // Let's consider what happens when p.satisfied_by(ex.suffix(i)) is true but not always(p) at position i
                // By our assumption on the prefix, we can reason about the behavior forward
                // The key idea is that since always(next) is satisfied, and p.and(next).implies(later(p).or(later(q))) holds,
                // we can argue that either p continues to hold or q eventually holds.

                // We will show that eventually(q) must hold starting from index i.
                // For any index j >= i, we have two cases:
                // 1. If p.satisfied_by(ex.suffix(j)), then we can apply the implication rule
                // 2. If not p.satisfied_by(ex.suffix(j)), then we can continue to look forward

                // Now, let's prove this by contradiction
                // Suppose that eventually(q) is false at position i
                if !eventually(q).satisfied_by(ex.suffix(i)) {
                    // Then for all j >= i, we have !q.satisfied_by(ex.suffix(j))
                    // But we also know that p.satisfied_by(ex.suffix(i)) and always(next) holds
                    // Thus, by applying the given implication p.and(next).implies(later(p).or(later(q))) repeatedly
                    // We get a contradiction unless p continues indefinitely, but we assumed it doesn't
                    // Since we're assuming p.satisfied_by(ex.suffix(i)) and not always(p) at i,
                    // we must have that eventually(q) must be true, which contradicts our assumption

                    // Let's formalize this more carefully.
                    // From the premise, we know for all k >= i:
                    // (p.and(next)).satisfied_by(ex.suffix(k)) implies (later(p).or(later(q))).satisfied_by(ex.suffix(k))
                    // Since always(next) is satisfied, we have next.satisfied_by(ex.suffix(k)) for all k >= i.
                    // Therefore, p.satisfied_by(ex.suffix(k)) implies (later(p).or(later(q))).satisfied_by(ex.suffix(k))

                    // Now suppose that p.satisfied_by(ex.suffix(i)) and for all k >= i, !q.satisfied_by(ex.suffix(k))
                    // Then for all k >= i, if p.satisfied_by(ex.suffix(k)), then later(p) or later(q) must hold.
                    // Since !q.satisfied_by(ex.suffix(k)) for all k >= i, we must have later(p) holds
                    // That is, for all k >= i, if p.satisfied_by(ex.suffix(k)), then p.satisfied_by(ex.suffix(k+1))
                    // Which means p.satisfied_by(ex.suffix(i+j)) for all j >= 0
                    // So p.satisfied_by(ex.suffix(i)) => p.satisfied_by(ex.suffix(i+1)) => ...
                    // And we also have p.satisfied_by(ex.suffix(i)) is true, so it holds forever
                    // This means always(p) should hold starting from i
                    // But we assumed !always(p) at i, leading to a contradiction.

                    // More precisely, we can show that p.satisfied_by(ex.suffix(i)) => always(p).satisfied_by(ex.suffix(i))
                    // Because we can prove by induction that for any j >= 0:
                    // p.satisfied_by(ex.suffix(i+j)) holds, using the property that whenever p holds at some step,
                    // it continues to hold due to the constraint that p.and(next) implies later(p) or later(q)

                    // We now define a sequence of indices where we might find a contradiction
                    // Let's proceed by induction over the length of the suffix
                    // Let's define a helper function that shows that under our assumptions, p remains true
                    // and eventually q becomes true.

                    // Let's make an inductive argument:
                    // Base case: p.satisfied_by(ex.suffix(i))
                    // Inductive step: If p.satisfied_by(ex.suffix(i+j)), then p.satisfied_by(ex.suffix(i+j+1)) or q.satisfied_by(ex.suffix(i+j+1))
                    // But since we assume !q.satisfied_by(ex.suffix(k)) for all k >= i, we must have p.satisfied_by(ex.suffix(i+j+1))
                    // This leads to p.satisfied_by(ex.suffix(i+j+1)) for all j >= 0
                    // So p.satisfied_by(ex.suffix(i)) => p.satisfied_by(ex.suffix(i+1)) => ...
                    // So p.satisfied_by(ex.suffix(i)) implies always(p).satisfied_by(ex.suffix(i))

                    // However, since we're dealing with a finite or well-defined execution, we cannot avoid this conclusion.
                    // Thus, we must have always(p).satisfied_by(ex.suffix(i)), which contradicts our earlier assumption that !always(p).satisfied_by(ex.suffix(i))

                    // This contradiction proves that eventually(q) must be true at position i.
                    // So (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) holds.

                    // But let's make this precise in terms of the existing lemmas.
                    // We can prove it via contradiction using the lemma below:

                    // We'll invoke a lemma that handles this specific case
                    always_p_or_eventually_q_rec(ex, next, p, q, i);
                    // This lemma gives us p.satisfied_by(ex.suffix(i)) => p.satisfied_by(ex.suffix(i + j)) for all j >= 0
                    // But this just says that p holds forever from i onwards, which implies always(p) at i
                    // Contradiction with the assumption that not always(p) at i

                    // Let's reconsider the direct approach:
                    // We proved that if p.satisfied_by(ex.suffix(i)) and !always(p).satisfied_by(ex.suffix(i))
                    // and we assume !eventually(q).satisfied_by(ex.suffix(i))
                    // then we get a contradiction.

                    // So we must have that either always(p).satisfied_by(ex.suffix(i)) or eventually(q).satisfied_by(ex.suffix(i))
                    // Therefore (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) holds

                    // The contradiction was derived from the fact that we assumed
                    // p.satisfied_by(ex.suffix(i)) && !always(p).satisfied_by(ex.suffix(i)) && !eventually(q).satisfied_by(ex.suffix(i))
                    // which leads to p.satisfied_by(ex.suffix(i)) && !always(p).satisfied_by(ex.suffix(i)) && forall |k| k >= i ==> !q.satisfied_by(ex.suffix(k))
                    // which implies that p.satisfied_by(ex.suffix(i+j)) for all j >= 0
                    // which contradicts !always(p).satisfied_by(ex.suffix(i))

                    assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
                } else {
                    // If eventually(q) is true at position i, then (always(p).or(eventually(q))) is true at i
                    assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
                }
            }
        } else {
            // If p.satisfied_by(ex.suffix(i)) is false, then p.implies(...) is vacuously true
            assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
        }
    };
}

}
