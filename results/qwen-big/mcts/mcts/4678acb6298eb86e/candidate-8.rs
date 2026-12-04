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
    assert forall|ex: Execution<T>| p.leads_to(p).satisfied_by(ex) by {
        // p.leads_to(p) = always(p.implies(eventually(p)))
        // We need to show that for all suffixes of ex, if p is satisfied at that suffix,
        // then eventually(p) is satisfied at that suffix.
        //
        // For any suffix i of execution ex, we want to show:
        // p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i))
        //
        // Case 1: If p.satisfied_by(ex.suffix(i)) is true, then by definition of eventually(p),
        // there exists j=0 such that p.satisfied_by(ex.suffix(i+j)) = p.satisfied_by(ex.suffix(i)),
        // so eventually(p).satisfied_by(ex.suffix(i)) is true.
        //
        // Case 2: If p.satisfied_by(ex.suffix(i)) is false, then the implication is vacuously true.
        // So the implication holds in both cases.

        assert forall|i: nat| p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i)) by {
            // Base case: i = 0
            // We want to show p.satisfied_by(ex.suffix(0)) ==> eventually(p).satisfied_by(ex.suffix(0))
            // Since ex.suffix(0) is just ex, we have:
            // p.satisfied_by(ex) ==> eventually(p).satisfied_by(ex)
            // The right side is true because there exists j=0 such that p.satisfied_by(ex.suffix(0+j)) = p.satisfied_by(ex).
            // So the implication holds.

            // For the general case, we can use the fact that eventually(p).satisfied_by(ex.suffix(i)) is true
            // if there exists j such that p.satisfied_by(ex.suffix(i+j)).
            // If p.satisfied_by(ex.suffix(i)) is true, then we can choose j=0 to satisfy this condition.
            // If p.satisfied_by(ex.suffix(i)) is false, the implication is vacuously true.
            let j: nat = 0;
            assert(p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i))) by {
                if p.satisfied_by(ex.suffix(i)) {
                    // Since p.satisfied_by(ex.suffix(i)) is true, we know that there exists j=0 such that
                    // p.satisfied_by(ex.suffix(i+j)), which means eventually(p).satisfied_by(ex.suffix(i)) is true.
                    assert(exists |j: nat| p.satisfied_by(ex.suffix(i + j)));
                    assert(eventually(p).satisfied_by(ex.suffix(i)));
                } else {
                    // If p.satisfied_by(ex.suffix(i)) is false, then the implication is vacuously true.
                }
            }
        }
    }
}


}
