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

pub proof fn godel_subgoal_0<T>(p: TempPred<T>)
    ensures valid(p.leads_to(p)),
{
    proof fn base_case<T>(p: TempPred<T>)
        ensures valid(p.leads_to(p)),
    {
        // We need to show that for all executions ex, leads_to(p, p).satisfied_by(ex) holds.
        // By definition, leads_to(p, p) = always(p.implies(eventually(p))).
        // So we need to show that for all executions ex and all suffixes i,
        // (p.implies(eventually(p))).satisfied_by(ex.suffix(i)) holds.
        //
        // Now, p.implies(eventually(p)) is defined as:
        // |ex| p.satisfied_by(ex) ==> eventually(p).satisfied_by(ex)
        //
        // So for any ex and i, we want to show:
        // p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i))
        //
        // The right-hand side is true if there exists some j such that p.satisfied_by(ex.suffix(i + j)).
        // We can choose j = 0, so that ex.suffix(i + 0) = ex.suffix(i).
        // Thus, the right-hand side becomes eventually(p).satisfied_by(ex.suffix(i)).
        // This is true because p.satisfied_by(ex.suffix(i)) implies that we can satisfy p at time i,
        // which means there exists a time (namely i) such that p holds, so eventually p holds.
        //
        // Therefore, the implication holds trivially because we can always choose j=0.
        assert forall |ex: Execution<T>| #![auto] valid(p.implies(eventually(p))).satisfied_by(ex) by {
            assert forall |i: nat| #![auto] p.implies(eventually(p)).satisfied_by(ex.suffix(i)) by {
                // We want to show: p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i))
                assert(p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i))) by {
                    // Let's prove this by witness.
                    // If p.satisfied_by(ex.suffix(i)), then we can take witness_idx = 0.
                    // This means eventually(p).satisfied_by(ex.suffix(i)) because we have p.satisfied_by(ex.suffix(i + 0)).
                    eventually_proved_by_witness(ex.suffix(i), p, 0);
                }
            }
        }
        // Now we show that always(p.implies(eventually(p))) is valid.
        // i.e., forall ex, forall i, p.implies(eventually(p)).satisfied_by(ex.suffix(i))
        // which we just proved above.
    }

    base_case(p);
}

pub proof fn leads_to_self_temp<T>(p: TempPred<T>)
    ensures valid(p.leads_to(p)),
{
}


}
