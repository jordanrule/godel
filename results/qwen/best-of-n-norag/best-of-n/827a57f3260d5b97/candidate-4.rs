use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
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

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn not<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| !temp_pred.satisfied_by(ex))
}

pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
pub proof fn temp_pred_equality<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        q.entails(p),
    ensures p == q,
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn a_to_temp_pred_equality<T, A>(p: spec_fn(A) -> TempPred<T>, q: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #[trigger] p(a).entails(q(a)) && q(a).entails(p(a)),
    ensures p == q,
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn tla_forall_or_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).or(q)) == tla_forall(a_to_p).or(q),
	{
		unimplemented!()
	}

proof fn tla_forall_implies_equality2<T, A>(p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>)
    ensures tla_forall(|a: A| p.implies(a_to_q(a))) == p.implies(tla_forall(a_to_q)),
{
    let a_to_p_implies_q = |a: A| p.implies(a_to_q(a));
    let p_implies_forall_q = p.implies(tla_forall(a_to_q));

    assert forall |a: A| #[trigger] a_to_p_implies_q(a).entails(p_implies_forall_q) by {
        assert forall |ex: Execution<T>| #[trigger] a_to_p_implies_q(a).satisfied_by(ex) implies p_implies_forall_q.satisfied_by(ex) by {
            // For any execution, if p implies a_to_q(a) holds, then p implies forall a. a_to_q(a) also holds
            // This is true because if p holds and for all a, a_to_q(a) holds, then p implies forall a. a_to_q(a)
            // is true.
            let satisfied_by_p_implies_a_to_q_a = a_to_p_implies_q(a).satisfied_by(ex);
            let satisfied_by_p_implies_forall_a_to_q_a = p_implies_forall_q.satisfied_by(ex);
            if satisfied_by_p_implies_a_to_q_a {
                // If p implies a_to_q(a) is satisfied, then either p is false or a_to_q(a) is satisfied
                // If p is false, then p implies forall a. a_to_q(a) is satisfied (since false ==> anything is true)
                // If p is true and a_to_q(a) is satisfied, then for all a, a_to_q(a) is satisfied (by the nature of a_to_q(a))
                // So p implies forall a. a_to_q(a) is satisfied.
                assert(satisfied_by_p_implies_forall_a_to_q_a);
            }
        }
    }

    assert forall |a: A| #[trigger] p_implies_forall_q.entails(a_to_p_implies_q(a)) by {
        assert forall |ex: Execution<T>| #[trigger] p_implies_forall_q.satisfied_by(ex) implies a_to_p_implies_q(a).satisfied_by(ex) by {
            // If p implies forall a. a_to_q(a) holds, then for any specific a, p implies a_to_q(a) holds
            let satisfied_by_p_implies_forall_a_to_q_a = p_implies_forall_q.satisfied_by(ex);
            let satisfied_by_p_implies_a_to_q_a = a_to_p_implies_q(a).satisfied_by(ex);
            if satisfied_by_p_implies_forall_a_to_q_a {
                // If p implies forall a. a_to_q(a) is satisfied, then either p is false or forall a. a_to_q(a) is satisfied
                // If p is false, then p implies a_to_q(a) is satisfied (since false ==> anything is true)
                // If p is true and forall a. a_to_q(a) is satisfied, then a_to_q(a) is satisfied for any specific a
                // So p implies a_to_q(a) is satisfied.
                assert(satisfied_by_p_implies_a_to_q_a);
            }
        }
    }

    a_to_temp_pred_equality(a_to_p_implies_q, |a: A| p_implies_forall_q);
}


}
