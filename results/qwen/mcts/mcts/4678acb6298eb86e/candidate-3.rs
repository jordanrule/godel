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
    assert forall |ex: Execution<T>| p.leads_to(p).satisfied_by(ex) by {
        // Show that `ex` satisfies `p.leads_to(p)`, i.e., `always(p.implies(eventually(p)))`
        assert forall |i: nat| #[trigger] (p.implies(eventually(p))).satisfied_by(ex.suffix(i)) by {
            // We need to show that for any suffix `ex.suffix(i)`, the predicate
            // `p.implies(eventually(p))` holds.
            // That is, if `p` is satisfied by `ex.suffix(i)`, then `eventually(p)` is also satisfied.
            // But `eventually(p)` is satisfied if there exists some `j` such that `p` is satisfied by `ex.suffix(i + j)`.
            // We can choose `j = 0` to get `p` satisfied by `ex.suffix(i + 0) = ex.suffix(i)`.
            // So we use `eventually_proved_by_witness` with witness index `0` to prove `eventually(p)` holds.
            assert p.satisfied_by(ex.suffix(i));
            eventually_proved_by_witness(ex.suffix(i), p, 0);
        }
        // Now, by definition of `always`, we have `always(p.implies(eventually(p)))`.
        // This means that for all suffixes of `ex`, the implication holds.
        // So `p.leads_to(p)` is satisfied by `ex`.
    }
}


}
