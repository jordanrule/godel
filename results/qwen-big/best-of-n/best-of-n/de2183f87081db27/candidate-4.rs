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
    // Proof by contradiction: assume spec.entails(p2.leads_to(q2)) is false
    // and derive a contradiction from the three given entailments.

    // Assume for contradiction that spec.entails(p2.leads_to(q2)) is false.
    // This means there exists some execution `ex` such that !(p2.leads_to(q2))(ex).
    // That is, there exists an execution `ex` such that for all `i`, !(q2.satisfied_by(ex.suffix(i))) is true,
    // or equivalently, for all `i`, !(q2.satisfied_by(ex.suffix(i))) is true.
    // That is, for all `i`, q2.satisfied_by(ex.suffix(i)) is false.
    // That is, q2.satisfied_by(ex) is false, and for all `i > 0`, q2.satisfied_by(ex.suffix(i)) is false.
    // That is, q2 is not satisfied by any suffix of `ex`.

    // But we know that spec.entails(p1.leads_to(q1)), so for any execution `ex`, 
    // there exists an `i` such that q1.satisfied_by(ex.suffix(i)) is true.
    // Also, spec.entails(always(p2.implies(p1))), so for any execution `ex` and any `i`, 
    // p2.satisfied_by(ex.suffix(i)) implies p1.satisfied_by(ex.suffix(i)).
    // Similarly, spec.entails(always(q1.implies(q2))), so for any execution `ex` and any `i`, 
    // q1.satisfied_by(ex.suffix(i)) implies q2.satisfied_by(ex.suffix(i)).

    // Let's take any execution `ex`.
    // From spec.entails(p1.leads_to(q1)), there exists an `i` such that q1.satisfied_by(ex.suffix(i)) is true.
    // From spec.entails(always(p2.implies(p1))), we have p2.satisfied_by(ex.suffix(i)) implies p1.satisfied_by(ex.suffix(i)).
    // From spec.entails(always(q1.implies(q2))), we have q1.satisfied_by(ex.suffix(i)) implies q2.satisfied_by(ex.suffix(i)).

    // If q1.satisfied_by(ex.suffix(i)) is true, then q2.satisfied_by(ex.suffix(i)) is also true.
    // This contradicts the assumption that p2.leads_to(q2) is not satisfied by `ex`.

    // So we derive a contradiction, and hence spec.entails(p2.leads_to(q2)) must be true.

    // More formally:
    // Let `ex` be an arbitrary execution.
    // By spec.entails(p1.leads_to(q1)), there exists `i` such that q1.satisfied_by(ex.suffix(i)) is true.
    // By spec.entails(always(p2.implies(p1))), p2.satisfied_by(ex.suffix(i)) implies p1.satisfied_by(ex.suffix(i)).
    // By spec.entails(always(q1.implies(q2))), q1.satisfied_by(ex.suffix(i)) implies q2.satisfied_by(ex.suffix(i)).
    // Therefore, q2.satisfied_by(ex.suffix(i)) is true.
    // So p2.leads_to(q2) is satisfied by `ex`.
    // Since `ex` was arbitrary, spec.entails(p2.leads_to(q2)).

    assert forall|ex: Execution<T>| p2.leads_to(q2).satisfied_by(ex) by {
        // Let `ex` be an arbitrary execution.
        // Since spec.entails(p1.leads_to(q1)), there exists `i` such that q1.satisfied_by(ex.suffix(i)) is true.
        let i = choose|i: nat| q1.satisfied_by(ex.suffix(i));
        // Since spec.entails(always(p2.implies(p1))), p2.satisfied_by(ex.suffix(i)) implies p1.satisfied_by(ex.suffix(i)).
        // Since spec.entails(always(q1.implies(q2))), q1.satisfied_by(ex.suffix(i)) implies q2.satisfied_by(ex.suffix(i)).
        // Therefore, q2.satisfied_by(ex.suffix(i)) is true.
        // So p2.leads_to(q2) is satisfied by `ex`.
        assert(q2.satisfied_by(ex.suffix(i)));
    }
}


}
