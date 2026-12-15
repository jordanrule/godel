use vstd::prelude::*;

fn main() {}

verus!{

pub type StatePred<T> = spec_fn(T) -> bool;

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn head(self) -> T {
        (self.nat_to_state)(0)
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

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn lift_state<T>(state_pred: StatePred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| state_pred(ex.head()))
}

pub open spec fn tla_exists<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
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

proof fn tla_exists_equality<T, A>(f: spec_fn(A, T) -> bool)
    ensures lift_state(|t| exists |a| #[trigger] f(a, t)) == tla_exists(|a| lift_state(|t| f(a, t))),
{
    let left = lift_state(|t| exists |a| #[trigger] f(a, t));
    let right = tla_exists(|a| lift_state(|t| f(a, t)));
    
    assert forall |ex: Execution<T>| left.satisfied_by(ex) <==> right.satisfied_by(ex) by {
        reveal(left.pred);
        reveal(right.pred);
        assert(left.satisfied_by(ex) <==> (exists |a| #[trigger] f(a, ex.head()))) by {
            // The left side is satisfied if there exists an 'a' such that f(a, ex.head()) holds.
            // This is exactly the definition of the lifted state predicate.
        }
        assert(right.satisfied_by(ex) <==> (exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex))) by {
            // By definition of tla_exists, this is true.
            // We unfold the lifted state predicate.
            reveal(lift_state(|t| f(a, t)).pred);
            assert(lift_state(|t| f(a, t)).satisfied_by(ex) <==> f(a, ex.head())) by {
                // This is the definition of satisfied_by for a lifted state predicate.
            }
        }
        // Now we show that both sides are equivalent:
        // left: exists a. f(a, ex.head())
        // right: exists a. f(a, ex.head()) (by unfolding the lifted predicate)
        assert(left.satisfied_by(ex) <==> right.satisfied_by(ex));
    }
    
    temp_pred_equality(left, right);
}


}
