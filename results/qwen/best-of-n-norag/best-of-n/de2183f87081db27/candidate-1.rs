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
    let p2_leads_to_q2 = p2.leads_to(q2);
    let p1_leads_to_q1 = p1.leads_to(q1);
    let always_p2_implies_p1 = always(p2.implies(p1));
    let always_q1_implies_q2 = always(q1.implies(q2));

    assert forall |ex: Execution<T>| #[trigger] p2_leads_to_q2.satisfied_by(ex) by {
        // We want to show that p2.leads_to(q2) is satisfied by any execution ex
        // That is, there exists some i such that q2 is satisfied by ex.suffix(i)
        // We will use the given hypotheses to establish this.

        // From spec.entails(p1.leads_to(q1)), we know that for any execution ex:
        // there exists i such that q1 is satisfied by ex.suffix(i)
        let i = choose |i: nat| #[trigger] p1_leads_to_q1.satisfied_by(ex) ==> q1.satisfied_by(ex.suffix(i));
        assert(q1.satisfied_by(ex.suffix(i)));

        // From spec.entails(always(q1.implies(q2))), we know that for any execution ex:
        // for all i, q1.satisfied_by(ex.suffix(i)) implies q2.satisfied_by(ex.suffix(i))
        assert forall |j: nat| #[trigger] q1.satisfied_by(ex.suffix(j)) implies q2.satisfied_by(ex.suffix(j)) by {
            assert(always_q1_implies_q2.satisfied_by(ex));
        }

        // Therefore, q2 is satisfied by ex.suffix(i)
        assert(q2.satisfied_by(ex.suffix(i)));

        // Now we need to show that p2.leads_to(q2) is satisfied by ex
        // This means we need to show that there exists some i such that q2.satisfied_by(ex.suffix(i))
        // We already have such an i.
        assert(p2_leads_to_q2.satisfied_by(ex));
    }

    // Since we showed that for any execution ex, p2_leads_to_q2.satisfied_by(ex),
    // we conclude that spec.entails(p2_leads_to_q2)
    assert(spec.entails(p2_leads_to_q2));
}


}
