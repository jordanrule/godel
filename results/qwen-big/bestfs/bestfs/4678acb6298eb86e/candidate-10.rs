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
    proof fn base_case<T>(p: TempPred<T>)
        ensures valid(p.leads_to(p)),
    {
        assert forall |ex: Execution<T>| #[trigger] eventually(p).satisfied_by(ex) by {
            eventually_proved_by_witness(ex, p, 0nat);
        }
    }
    
    // Prove that p.leads_to(p) is equivalent to always(p.implies(eventually(p)))
    proof fn leads_to_equiv<T>(p: TempPred<T>)
        ensures valid(p.leads_to(p) <==> always(p.implies(eventually(p)))),
    {
        assert forall |ex: Execution<T>| #[trigger] (p.leads_to(p)).satisfied_by(ex) <==>
            always(p.implies(eventually(p))).satisfied_by(ex) by {
            let leads_to_satisfied = (p.leads_to(p)).satisfied_by(ex);
            let always_implies_satisfied = always(p.implies(eventually(p))).satisfied_by(ex);
            
            // p.leads_to(p) means eventually(p) holds
            assert(leads_to_satisfied <==> eventually(p).satisfied_by(ex));
            
            // eventually(p) means there exists some index where p holds
            assert(eventually(p).satisfied_by(ex) <==> exists |i: nat| p.satisfied_by(ex.suffix(i)));
            
            // always(p.implies(eventually(p))) means for all suffixes, if p holds then eventually(p) holds
            assert(always_implies_satisfied <==> forall |i: nat| p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i)));
            
            // But eventually(p) is trivially satisfied when p holds at some point
            assert(forall |i: nat| p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i)));
            
            // Therefore, leads_to(p) implies always(p.implies(eventually(p)))
            assert(leads_to_satisfied ==> always_implies_satisfied);
            
            // Conversely, if always(p.implies(eventually(p))) holds, and we know p holds at some point,
            // then eventually(p) holds
            assert(always_implies_satisfied ==> leads_to_satisfied);
        }
    }
    
    leads_to_equiv(p);
    
    // Now show that always(p.implies(eventually(p))) is valid
    proof fn always_implies_eventually_valid<T>(p: TempPred<T>)
        ensures valid(always(p.implies(eventually(p)))),
    {
        assert forall |ex: Execution<T>| #[trigger] always(p.implies(eventually(p))).satisfied_by(ex) by {
            assert forall |i: nat| #[trigger] (p.implies(eventually(p))).satisfied_by(ex.suffix(i)) by {
                // For any suffix, if p is satisfied, then eventually(p) is satisfied (trivially)
                assert(p.satisfied_by(ex.suffix(i)) ==> eventually(p).satisfied_by(ex.suffix(i)));
            }
        }
    }
    
    always_implies_eventually_valid(p);
    
    // Since both sides of the equivalence are valid, the original leads_to is valid
    base_case(p);
}


}
