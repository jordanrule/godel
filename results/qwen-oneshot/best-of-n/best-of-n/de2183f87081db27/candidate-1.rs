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

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn leads_to(self, other: Self) -> Self {
        always(self.implies(eventually(other)))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
pub proof fn always_implies_to_leads_to<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.entails(always(p.implies(q))),
    ensures spec.entails(p.leads_to(q)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn leads_to_trans<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(p.leads_to(q)),
        spec.entails(q.leads_to(r)),
    ensures spec.entails(p.leads_to(r)),
	{
		unimplemented!()
	}

pub proof fn leads_to_weaken<T>(spec: TempPred<T>, p1: TempPred<T>, q1: TempPred<T>, p2: TempPred<T>, q2: TempPred<T>)
    requires
        spec.entails(always(p2.implies(p1))),
        spec.entails(always(q1.implies(q2))),
        spec.entails(p1.leads_to(q1)),
    ensures spec.entails(p2.leads_to(q2)),
{
    assert forall|ex: Execution<T>| #[trigger] p2.leads_to(q2).satisfied_by(ex) by {
        // We want to show that for any execution `ex`, if `p2` holds at some point, then `q2` holds at some later point.
        // Let's pick an arbitrary execution `ex`.

        // From `spec.entails(p1.leads_to(q1))`, we know that for any execution `ex`, if `p1` eventually holds, then `q1` eventually holds.
        // From `spec.entails(always(p2.implies(p1)))`, we know that for any execution `ex`, if `p2` holds at some step, then `p1` also holds.
        // From `spec.entails(always(q1.implies(q2)))`, we know that for any execution `ex`, if `q1` holds at some step, then `q2` also holds.

        // Now, suppose `p2` holds at some time step `i` in execution `ex`.
        // By `always(p2.implies(p1))`, we know that `p1` holds at step `i`.
        // By `p1.leads_to(q1)`, we know that there exists some time step `j >= i` such that `q1` holds at step `j`.
        // By `always(q1.implies(q2))`, we know that `q2` holds at step `j`.

        // Therefore, if `p2` holds at some time step, then `q2` holds at some later time step.

        // Case 1: If `p2` never holds in `ex`, then the condition is vacuously satisfied.
        // Case 2: If `p2` holds at some time step `i`, then by the reasoning above, `q2` must eventually hold.

        // So, for any execution `ex`, we can argue that `p2.leads_to(q2)` is satisfied.

        // We now proceed to formalize this.
        let ex = ex;

        // We want to show that `ex` satisfies `p2.leads_to(q2)`.
        // That means there exists a time step `k` such that `q2` holds at step `k` in the suffix `ex.suffix(k)`.

        // Let's consider an arbitrary execution `ex`.

        // Case 1: `p2` never holds in `ex`.
        // Then `p2.leads_to(q2)` is trivially satisfied.

        // Case 2: There exists some time `i` such that `p2` holds at time `i`.
        // Let `i` be such a time.
        assert(ex.suffix(i).nat_to_state(i) == ex.nat_to_state(i));
        assert(p2.satisfied_by(ex.suffix(i)));

        // Since `p2.implies(p1)` is valid (by `spec.entails(always(p2.implies(p1)))`),
        // we know that `p1` holds at time `i`.
        assert(p1.satisfied_by(ex.suffix(i)));

        // Since `p1.leads_to(q1)` is valid (by `spec.entails(p1.leads_to(q1))`),
        // there exists a time `j >= i` such that `q1` holds at time `j`.
        let j = choose|j: nat| i <= j && #[trigger] q1.satisfied_by(ex.suffix(j));

        // Since `q1.implies(q2)` is valid (by `spec.entails(always(q1.implies(q2)))`),
        // we know that `q2` holds at time `j`.
        assert(q2.satisfied_by(ex.suffix(j)));

        // So `p2.leads_to(q2)` holds for the execution `ex`.
    }
}


}
