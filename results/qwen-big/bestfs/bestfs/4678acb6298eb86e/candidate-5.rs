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
        reveal(TempPred::leads_to);
        reveal(TempPred::satisfied_by);
        reveal(always);
        reveal(eventually);
        reveal(TempPred::implies);
        reveal(TempPred::new);
        reveal(valid);
        // p.leads_to(p) is equivalent to always(p.implies(eventually(p)))
        // which is equivalent to forall i, p.satisfied_by(ex.suffix(i)) ==> exists j, p.satisfied_by(ex.suffix(i+j))
        // But since we want to prove p.leads_to(p) is valid, we just need to show that
        // for any execution ex, there exists a suffix where p is satisfied.
        // We can use the fact that p.leads_to(p) means that eventually p is satisfied.
        // So we just need to show that for any execution ex, eventually(p) is satisfied by ex.
        // But that's trivial, because p implies itself, so p.satisfied_by(ex.suffix(0)) is true.
        // Therefore, exists i. p.satisfied_by(ex.suffix(i)) is true.
        assert(exists |i: nat| #[trigger] p.satisfied_by(ex.suffix(i))) by {
            assert(p.satisfied_by(ex.suffix(0)));
        }
    }
}


}
