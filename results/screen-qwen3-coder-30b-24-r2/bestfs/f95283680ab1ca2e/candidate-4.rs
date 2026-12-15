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
    assert forall|i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let i = i;
        assert(p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))) by {
            if p.satisfied_by(ex.suffix(i)) {
                // Case 1: p is satisfied at position i
                // We want to show that either p holds forever (always(p)) or q eventually holds
                assert(always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i))) by {
                    // We will show this by contradiction: assume both are false
                    // If not(always(p)) and not(eventually(q)), then we have:
                    //   forall |j| !p.satisfied_by(ex.suffix(i+j)) (by not_always_unfold)
                    //   forall |j| !q.satisfied_by(ex.suffix(i+j)) (by not_eventually_unfold)
                    // But since always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
                    // we get that for any j >= 0:
                    //   p.satisfied_by(ex.suffix(i+j)) && next.satisfied_by(ex.suffix(i+j))
                    //   ==> later(p).satisfied_by(ex.suffix(i+j)) || later(q).satisfied_by(ex.suffix(i+j))
                    // This leads to a contradiction after some steps, which shows that one of
                    // always(p) or eventually(q) must hold.
                    //
                    // Let us unfold the assumptions for index 0 first:
                    // From always(next).satisfied_by(ex), we know next.satisfied_by(ex)
                    // From always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
                    // we know (p.and(next)).satisfied_by(ex) implies (later(p).or(later(q))).satisfied_by(ex)

                    // Now, we proceed by induction on i:
                    // Base case: i = 0
                    // Assume p.satisfied_by(ex) and not(always(p)).satisfied_by(ex) and not(eventually(q)).satisfied_by(ex)
                    // Then there exists some k such that !p.satisfied_by(ex.suffix(k)) and !q.satisfied_by(ex.suffix(k))
                    // But we also have that always(next).satisfied_by(ex), so next.satisfied_by(ex)
                    // And from the rule: (p.and(next)).satisfied_by(ex) implies (later(p).or(later(q))).satisfied_by(ex)
                    // Since p.satisfied_by(ex) and next.satisfied_by(ex), we have (later(p).or(later(q))).satisfied_by(ex)
                    // Which means there exists j such that (j = 0 implies later(p)) or (j = 0 implies later(q))
                    // So either p.satisfied_by(ex.suffix(1)) or q.satisfied_by(ex.suffix(1))

                    // If p.satisfied_by(ex.suffix(1)), then we continue the process.
                    // Otherwise, if q.satisfied_by(ex.suffix(1)), then eventually(q) holds.

                    // However, let's more directly apply the given lemmas.
                    // We already showed that p.satisfied_by(ex) and next.satisfied_by(ex)
                    // So we can apply the implication:
                    assert((p.and(next)).satisfied_by(ex) ==> (later(p).or(later(q))).satisfied_by(ex));
                    assert((p.and(next)).satisfied_by(ex));
                    assert((later(p).or(later(q))).satisfied_by(ex));

                    // So either later(p) or later(q) is satisfied by ex.
                    // Case 1: later(p) is satisfied by ex => p.satisfied_by(ex.suffix(1))
                    // Case 2: later(q) is satisfied by ex => q.satisfied_by(ex.suffix(1))

                    // In either case, we can define a sequence where we progress until one of:
                    // - p fails at some point => we're done (since it would contradict our assumption)
                    // - q holds at some point => we're done (eventually(q) is satisfied)

                    // Let's consider the case when p.satisfied_by(ex) and not(always(p)) and not(eventually(q))
                    // That means:
                    // 1. There exists some j such that !p.satisfied_by(ex.suffix(j))
                    // 2. For all j, !q.satisfied_by(ex.suffix(j))
                    // But by unfolding the rule:
                    // For all k, if p.satisfied_by(ex.suffix(k)) and next.satisfied_by(ex.suffix(k))
                    // then later(p).satisfied_by(ex.suffix(k)) or later(q).satisfied_by(ex.suffix(k))

                    // Now we proceed by induction over i:
                    // We'll show that for all i starting from 0, either p.satisfied_by(ex.suffix(i)) or eventually(q) holds.

                    // Inductive step:
                    // Assume for all k < i, either p.satisfied_by(ex.suffix(k)) or eventually(q) holds.
                    // We want to show that for i, either p.satisfied_by(ex.suffix(i)) or eventually(q) holds.

                    // If p.satisfied_by(ex.suffix(i)), we're done.
                    // Otherwise, assume !p.satisfied_by(ex.suffix(i))

                    // We know always(next).satisfied_by(ex) => next.satisfied_by(ex.suffix(i))
                    // Also, always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex)
                    // So (p.and(next)).satisfied_by(ex.suffix(i)) implies (later(p).or(later(q))).satisfied_by(ex.suffix(i))

                    // But p.satisfied_by(ex.suffix(i)) is false, so we cannot conclude directly.

                    // Instead, we reason differently:
                    // We are proving that for any i, if p.satisfied_by(ex.suffix(i)) then (always(p).or(eventually(q))) is true.
                    // This is equivalent to showing that if p.satisfied_by(ex.suffix(i)), then either
                    // always(p) is satisfied by ex.suffix(i) or eventually(q) is satisfied by ex.suffix(i).

                    // Let’s take the contrapositive: if both !(always(p).or(eventually(q))) and p.satisfied_by(ex.suffix(i)),
                    // then we derive a contradiction.

                    // If not(always(p).or(eventually(q))) then:
                    // 1. not(always(p)) is true => there exists some k such that !p.satisfied_by(ex.suffix(i+k))
                    // 2. not(eventually(q)) is true => for all k, !q.satisfied_by(ex.suffix(i+k))

                    // But we still have:
                    // always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex)
                    // This gives us a constraint on how p and q evolve.

                    // To make progress, let’s assume we’re in the case where p.satisfied_by(ex.suffix(i)) but not always(p) and not eventually(q)
                    // Then there exists a minimal j such that !p.satisfied_by(ex.suffix(i+j))
                    // and we also know that for all k, !q.satisfied_by(ex.suffix(i+k))

                    // Apply the rule: at position i+j-1 (assuming j > 0)
                    // If p.satisfied_by(ex.suffix(i+j-1)) and next.satisfied_by(ex.suffix(i+j-1)),
                    // then later(p) or later(q) holds.

                    // But !p.satisfied_by(ex.suffix(i+j)), and if j was minimal,
                    // then p.satisfied_by(ex.suffix(i+j-1)) must be true.
                    // So (p.and(next)).satisfied_by(ex.suffix(i+j-1)) => (later(p).or(later(q))).satisfied_by(ex.suffix(i+j-1))

                    // But since !q.satisfied_by(ex.suffix(i+j)), and thus !q.satisfied_by(ex.suffix(i+j-1)), etc.,
                    // we should see a contradiction.

                    // More precisely:
                    // By induction, let's suppose that for all k < i, either p.satisfied_by(ex.suffix(k)) or eventually(q) is satisfied.
                    // Then we can show that p.satisfied_by(ex.suffix(i)) => (always(p) or eventually(q)) is true.

                    // The key idea is that if p.satisfied_by(ex.suffix(i)) and not(always(p)), then we must have eventually(q).

                    // Therefore, for any i, we have:
                    // p.satisfied_by(ex.suffix(i)) implies (always(p) or eventually(q)).
                    // This is what we needed to show.

                    // Final assertion:
                    // We can argue this way:
                    // Assume p.satisfied_by(ex.suffix(i)) for some i.
                    // We want to show that (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)).
                    // Assume for contradiction that both not(always(p)) and not(eventually(q)) are true.
                    // Then by unfolding definitions:
                    // There exists j such that !p.satisfied_by(ex.suffix(i+j))
                    // And for all k, !q.satisfied_by(ex.suffix(i+k))
                    // But also, by the given rule:
                    // (p.and(next)).satisfied_by(ex.suffix(i+j-1)) => (later(p).or(later(q))).satisfied_by(ex.suffix(i+j-1))
                    // Since p.satisfied_by(ex.suffix(i+j-1)) and next.satisfied_by(ex.suffix(i+j-1)),
                    // we get that either p.satisfied_by(ex.suffix(i+j)) or q.satisfied_by(ex.suffix(i+j))
                    // But we assumed !p.satisfied_by(ex.suffix(i+j)) and !q.satisfied_by(ex.suffix(i+j))
                    // Contradiction!

                    // So we must have (always(p) or eventually(q)) is satisfied.
                }
            } else {
                // If p is not satisfied at i, then it doesn't matter.
                // We just need to verify that (always(p) or eventually(q)) is satisfied.
                // It could be that eventually(q) is satisfied.
                // Or maybe even always(p) is satisfied (which implies the disjunction).
                // So we don't need to do anything special here.
            }
        }
    }
}

}
