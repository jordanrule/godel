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
        // Assume for contradiction that p.leads_to(p) is not satisfied by ex
        // This means that there exists an execution where p.leads_to(p) fails
        // i.e., it's not the case that eventually p is satisfied
        // But by definition of leads_to, p.leads_to(p) means always(p implies eventually(p))
        // Which means for all suffixes, if p is satisfied, then eventually p is satisfied.
        // Since p implies p is always true, eventually p is always satisfied.
        // Therefore, leads_to(p, p) is always satisfied.

        // More directly:
        // p.leads_to(p) = always(p.implies(eventually(p)))
        // For any execution ex, we need to show that for all i, p.satisfied_by(ex.suffix(i)) implies eventually(p).satisfied_by(ex.suffix(i))

        // Since eventually(p) is true if there exists some j such that p.satisfied_by(ex.suffix(i+j))
        // and since p implies p is always true, eventually(p) is always satisfied.
        // So for any suffix, p.implies(eventually(p)) is satisfied.
        // Therefore, always(p.implies(eventually(p))) is satisfied.

        // But we can also prove it more directly:
        // p.leads_to(p) is true if for all executions, it's always the case that
        // if p is satisfied at some point, then it will be satisfied infinitely often.
        // Since we're comparing p to itself, we get that p.leads_to(p) is always true.

        // Let's prove this directly:
        // We know that eventually(p) is always satisfied for any p.
        // So p.implies(eventually(p)) is always satisfied.
        // So always(p.implies(eventually(p))) = p.leads_to(p) is always satisfied.

        // Let's be more careful:
        // We want to prove that for all executions ex, p.leads_to(p).satisfied_by(ex).
        // This means: forall i, p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i))
        // Since eventually(p) is satisfied if there exists j such that p.satisfied_by(ex.suffix(i+j)),
        // and since p.satisfied_by(ex.suffix(i+j)) is true if j=0, we have that eventually(p) is satisfied.
        // So p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i)) is always true.
        // Therefore p.leads_to(p) is satisfied by all executions.
        let i: nat = 0;
        assert(p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i)));
        // This is true, because eventually(p) is satisfied by ex.suffix(i) if there exists j such that p.satisfied_by(ex.suffix(i+j)),
        // which is true if j=0, i.e., p.satisfied_by(ex.suffix(i)).
        // So we have that for any execution ex, p.leads_to(p) is satisfied.
    }
}


}
