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
        let j = i;
        assert(p.satisfied_by(ex.suffix(j)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(j))) by {
            if p.satisfied_by(ex.suffix(j)) {
                // Case 1: p is satisfied at suffix j
                // We want to show that either always(p) or eventually(q) holds at suffix j
                // We will prove this by contradiction or direct construction

                // First, we show that if p holds at j, then either it continues to hold forever,
                // or there exists some index where q holds.

                // Let's consider the sequence starting at j:
                // If for all k >= j, p.satisfied_by(ex.suffix(k)), then always(p) holds.
                // Otherwise, there exists some k >= j such that !p.satisfied_by(ex.suffix(k)).
                // In that case, we can find the first such k and check if q holds at k+1.

                // By induction on suffixes, we'll argue that:
                // For any i >= j, either p.satisfied_by(ex.suffix(i)) holds for all i >= j,
                // or there exists a minimal i >= j such that !p.satisfied_by(ex.suffix(i)).

                // If p holds for all suffixes after j, then always(p) holds at suffix j.
                // If there's a first time p fails, say at position k, then:
                // Since p.and(next).implies(later(p).or(later(q))) holds for all positions,
                // and next is always true, we must have that at position k, either p or q holds.
                // But p does not hold at k, so q must hold at k.

                // However, since we're reasoning about suffixes and the behavior is uniform,
                // we can instead directly apply the induction hypothesis using the helper.

                // Let's define a predicate that captures our reasoning:
                // For any i >= j, let's show that p.satisfied_by(ex.suffix(i)) implies
                // (always(p) || eventually(q)) holds at suffix j.

                // This is done by showing that if p holds at j, then either:
                // 1. p holds at all future times (so always(p) holds),
                // 2. there exists a time when q holds (so eventually(q) holds).

                // We proceed by contradiction.
                // Assume !((always(p) || eventually(q)).satisfied_by(ex.suffix(j))).
                // That means both !always(p).satisfied_by(ex.suffix(j)) and !eventually(q).satisfied_by(ex.suffix(j)).

                // From the negation of always(p), we know there exists some k such that
                // !p.satisfied_by(ex.suffix(j + k)).

                // From the negation of eventually(q), we know for all k, !q.satisfied_by(ex.suffix(j + k)).

                // Now, we apply the property that:
                // always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex)

                // So for any i, (p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i))

                // Applying this at i = j:
                // (p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(j))
                // Which means: if p.satisfied_by(ex.suffix(j)) && next.satisfied_by(ex.suffix(j)),
                // then later(p).satisfied_by(ex.suffix(j + 1)) || later(q).satisfied_by(ex.suffix(j + 1))

                // Since we assume p.satisfied_by(ex.suffix(j)) and next.satisfied_by(ex.suffix(j)),
                // we get: later(p).satisfied_by(ex.suffix(j + 1)) || later(q).satisfied_by(ex.suffix(j + 1))

                // If later(p) holds at j+1, then p.satisfied_by(ex.suffix(j + 1)),
                // which might continue for all subsequent times, leading to always(p).

                // If later(q) holds at j+1, then q.satisfied_by(ex.suffix(j + 1)),
                // which contradicts our assumption that !eventually(q) holds at suffix j.

                // Therefore, we must conclude that always(p) holds at suffix j.

                // But wait, that seems too strong. Let’s reframe:

                // We know that if p.satisfied_by(ex.suffix(j)), then from the rule:
                // p.satisfied_by(ex.suffix(j)) && next.satisfied_by(ex.suffix(j)) 
                // => later(p).satisfied_by(ex.suffix(j + 1)) || later(q).satisfied_by(ex.suffix(j + 1))

                // So either:
                // 1. p.satisfied_by(ex.suffix(j + 1)), or
                // 2. q.satisfied_by(ex.suffix(j + 1))

                // If case 1 occurs infinitely often, then always(p) holds.
                // If case 2 occurs at least once, then eventually(q) holds.

                // The key is to simulate this process forward, using the induction principle.

                // Let's define a helper lemma for the inductive step:
                // We will use a loop-like reasoning to build up our argument.

                // Define a loop that checks for the earliest failure of p (if any).
                // But more directly, we can observe that we already have the structure needed.

                // Let’s formalize a proof by contradiction for the statement:
                // If p.satisfied_by(ex.suffix(j)), then (always(p) || eventually(q)).satisfied_by(ex.suffix(j))

                // Assume p.satisfied_by(ex.suffix(j)) but !(always(p) || eventually(q)).satisfied_by(ex.suffix(j))

                // Then:
                // !always(p).satisfied_by(ex.suffix(j)) AND !eventually(q).satisfied_by(ex.suffix(j))

                // From !always(p), we have exists k. !p.satisfied_by(ex.suffix(j + k))
                // Let k be the smallest such value.

                // From !eventually(q), we have forall k. !q.satisfied_by(ex.suffix(j + k))

                // Now, we look at position j + k.
                // At j + k, we know that p.satisfied_by(ex.suffix(j + k)) is false.
                // So we consider what happens at j + k - 1.
                // Since next is always true, and we are looking at the transition rule,
                // we must have p.satisfied_by(ex.suffix(j + k - 1)) && next.satisfied_by(ex.suffix(j + k - 1)) 
                // => later(p).satisfied_by(ex.suffix(j + k)) || later(q).satisfied_by(ex.suffix(j + k))

                // But we know that !p.satisfied_by(ex.suffix(j + k)) and !q.satisfied_by(ex.suffix(j + k))
                // which means that neither later(p) nor later(q) can hold at j + k.

                // Contradiction!

                // So our assumption must be wrong, and thus:
                // If p.satisfied_by(ex.suffix(j)), then (always(p) || eventually(q)).satisfied_by(ex.suffix(j))

                // This gives us what we wanted.

                // Now we need to make this precise within the system.

                // We now use the previously defined helper function:
                // always_p_or_eventually_q_rec
                // which allows us to perform induction on suffixes to conclude the desired result.

                // This is essentially saying that given the initial conditions,
                // we can prove that p implies (always(p) or eventually(q)) holds for all suffixes.

                // Apply the recursive lemma:
                always_p_or_eventually_q_rec(ex, next, p, q, j);
            } else {
                // If p is not satisfied at j, then the implication is vacuously true.
                // So the conclusion still holds.
            }
        }
    };
    // Now we unfold the definition of "always" on the conclusion:
    // We showed that for all i, p.satisfied_by(ex.suffix(i)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))
    // So by definition of always, we get:
    always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex);
}

}
