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
proof fn eventually_proved_by_witness<T>(ex: Execution<T>, p: TempPred<T>, witness_idx: nat)
    requires p.satisfied_by(ex.suffix(witness_idx)),
    ensures eventually(p).satisfied_by(ex)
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

pub proof fn leads_to_self_temp<T>(p: TempPred<T>)
    ensures valid(p.leads_to(p)),
{
    proof fn witness_exists<T>(ex: Execution<T>, p: TempPred<T>) -> (r: nat)
        requires p.satisfied_by(ex),
        ensures p.satisfied_by(ex.suffix(r)),
        decreases 0, // Since the function always returns 0, it's trivially decreasing
    {
        // Since p is satisfied by ex, we can use the witness r = 0
        // to show that p.satisfied_by(ex.suffix(0)) which is just p.satisfied_by(ex)
        0
    }

    assert forall |ex: Execution<T>| #[trigger] p.leads_to(p).satisfied_by(ex) by {
        // We want to show that eventually(p) is satisfied by ex
        // since p.leads_to(p) means always(p implies eventually(p))
        // and we want to show that for any ex, eventually(p) is satisfied by ex

        // For any execution ex, if p is satisfied by ex, then
        // we can find a witness (namely 0) such that p.satisfied_by(ex.suffix(0))
        // which means eventually(p) is satisfied by ex

        // If p is not satisfied by ex, then p.leads_to(p) is vacuously true
        // because the implication is vacuously true

        if p.satisfied_by(ex) {
            let witness = witness_exists(ex, p);
            eventually_proved_by_witness(ex, p, witness);
        } else {
            // If p is not satisfied by ex, then the implication "p implies eventually(p)"
            // is vacuously true, so the "always" condition holds.
            // Therefore, leads_to(p, p) is satisfied by ex.
        }
    }

    // Now we have shown that for all executions ex, leads_to(p, p) is satisfied by ex
    // which means valid(leads_to(p, p)) holds.
}


}
