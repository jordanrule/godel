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
    assert forall|ex: Execution<T>| #[trigger] lift_state(|t| exists |a| #[trigger] f(a, t)).satisfied_by(ex) <==> tla_exists(|a| lift_state(|t| f(a, t))).satisfied_by(ex) by {
        let left = lift_state(|t| exists |a| #[trigger] f(a, t)).satisfied_by(ex);
        let right = tla_exists(|a| lift_state(|t| f(a, t))).satisfied_by(ex);
        assert(left <==> (exists |a| #[trigger] f(a, ex.head())) <==> (exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex)) <==> right) by {
            // Left side: lift_state applies the state predicate "exists a. f(a, ex.head())" to the head of execution
            reveal(lift_state);
            assert(left <==> exists |a| #[trigger] f(a, ex.head()));
            // Right side: tla_exists checks if there exists an 'a' such that lift_state(|t| f(a, t)) holds for ex
            reveal(tla_exists);
            assert(right <==> exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex));
            // Now we show that these two conditions are equivalent
            assert((exists |a| #[trigger] f(a, ex.head())) <==> (exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex))) by {
                // For any a, f(a, ex.head()) holds iff lift_state(|t| f(a, t)) holds on ex
                assert forall|a| #[trigger] f(a, ex.head()) <==> lift_state(|t| f(a, t)).satisfied_by(ex) by {
                    reveal(lift_state);
                    assert(lift_state(|t| f(a, t)).satisfied_by(ex) <==> f(a, ex.head()));
                }
                // Since both sides have the same trigger and same quantified variable,
                // we can conclude the equivalence of the existential formulas
                assert(exists |a| #[trigger] f(a, ex.head()) <==> exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex));
            }
        }
    }
    temp_pred_equality(
        lift_state(|t| exists |a| #[trigger] f(a, t)),
        tla_exists(|a| lift_state(|t| f(a, t)))
    );
}


}
