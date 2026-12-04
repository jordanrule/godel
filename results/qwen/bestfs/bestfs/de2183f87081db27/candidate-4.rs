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
        assert forall|i: nat| #[trigger] p2.leads_to(q2).satisfied_by(ex.suffix(i)) by {
            // From spec.entails(always(p2.implies(p1))), we know that for all executions,
            // p2 implies p1. So in ex.suffix(i), we have p2 => p1.
            assert(p2.satisfied_by(ex.suffix(i)) ==> p1.satisfied_by(ex.suffix(i)));

            // From spec.entails(always(q1.implies(q2))), we know that for all executions,
            // q1 implies q2. So in ex.suffix(i), we have q1 => q2.
            assert(q1.satisfied_by(ex.suffix(i)) ==> q2.satisfied_by(ex.suffix(i)));

            // From spec.entails(p1.leads_to(q1)), we know that in ex,
            // p1 leads to q1. So there exists some j such that p1.suffix(j) satisfies q1.
            // Since we are looking at ex.suffix(i), we can shift the suffix by i to get
            // the same property for ex.suffix(i+j).
            assert(p1.leads_to(q1).satisfied_by(ex.suffix(i)));

            // Therefore, p2.suffix(i) leads to q2.suffix(i).
            // We now prove that p2.suffix(i) leads to q2.suffix(i).
            // We know that p1.suffix(i) leads to q1.suffix(i) due to the leads_to property.
            // Since p2 implies p1 and q1 implies q2, we can show p2.suffix(i) leads to q2.suffix(i).
            let j = choose|j: nat| #[trigger] p1.satisfied_by(ex.suffix(i + j));
            assert(p1.satisfied_by(ex.suffix(i + j)));
            assert(p2.satisfied_by(ex.suffix(i + j))); // because p2 implies p1
            assert(q1.satisfied_by(ex.suffix(i + j))); // because p1 implies q1
            assert(q2.satisfied_by(ex.suffix(i + j))); // because q1 implies q2
        }
        // Since the suffix property holds for all i, we know that p2 leads to q2.
        assert(p2.leads_to(q2).satisfied_by(ex));
    }
}


}
