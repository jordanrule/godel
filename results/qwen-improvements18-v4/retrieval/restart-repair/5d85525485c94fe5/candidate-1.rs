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
    reveal(TempPred::new);
    reveal(lift_state);
    reveal(tla_exists);
    assert(forall|ex: Execution<T>| 
        (lift_state(|t| exists |a| #[trigger] f(a, t))).satisfied_by(ex) <==> 
        (tla_exists(|a| lift_state(|t| f(a, t)))).satisfied_by(ex)
    ) by {
        assert forall|ex: Execution<T>| 
            (lift_state(|t| exists |a| #[trigger] f(a, t))).satisfied_by(ex) <==> 
            (tla_exists(|a| lift_state(|t| f(a, t)))).satisfied_by(ex)
        by {
            assert((lift_state(|t| exists |a| #[trigger] f(a, t))).satisfied_by(ex) <==> 
                exists |a| #[trigger] f(a, ex.head())) by {
                reveal(lift_state);
                assert((lift_state(|t| exists |a| #[trigger] f(a, t))).satisfied_by(ex) <==> 
                    (|t| exists |a| #[trigger] f(a, t))(ex.head())) by {
                    reveal(TempPred::satisfied_by);
                };
                assert((|t| exists |a| #[trigger] f(a, t))(ex.head()) <==> 
                    exists |a| #[trigger] f(a, ex.head())) by {
                    // This is just the definition of the lambda applied to ex.head()
                };
            };
            assert((tla_exists(|a| lift_state(|t| f(a, t)))).satisfied_by(ex) <==> 
                exists |a| #[trigger] f(a, ex.head())) by {
                reveal(tla_exists);
                reveal(TempPred::satisfied_by);
                assert(exists |a| #[trigger] f(a, ex.head()) <==> 
                    exists |a| (lift_state(|t| f(a, t))).satisfied_by(ex)) by {
                    assert forall|a| #[trigger] f(a, ex.head()) <==> 
                        (lift_state(|t| f(a, t))).satisfied_by(ex) by {
                        reveal(lift_state);
                        reveal(TempPred::satisfied_by);
                    };
                };
            };
        };
    };
    assert(lift_state(|t| exists |a| #[trigger] f(a, t)) == tla_exists(|a| lift_state(|t| f(a, t)))) by {
        // Use extensionality of TempPred based on their satisfaction relation
        // Both sides are TempPreds, so equality follows from their satisfaction being equal for all executions
    };
}


}
