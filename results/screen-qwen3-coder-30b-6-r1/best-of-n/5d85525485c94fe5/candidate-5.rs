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

    assert(left.entails(right)) by {
        assert forall |ex: Execution<T>| left.satisfied_by(ex) implies right.satisfied_by(ex) by {
            let execution = ex;
            assert(left.satisfied_by(execution)) by {
                reveal(left.pred);
                assert(exists |a| #[trigger] f(a, execution.head())) by {
                    // The left predicate is satisfied, so there exists an 'a' such that f(a, head(ex))
                }
            };
            assert(right.satisfied_by(execution)) by {
                reveal(right.pred);
                assert(exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(execution)) by {
                    // Since we know that exists a. f(a, head(ex)), we can choose such an 'a'
                    let a = choose |a| #[trigger] f(a, execution.head());
                    assert(lift_state(|t| f(a, t)).satisfied_by(execution)) by {
                        reveal(lift_state(|t| f(a, t)).pred);
                        assert(f(a, execution.head()));
                    }
                }
            }
        }
    }

    assert(right.entails(left)) by {
        assert forall |ex: Execution<T>| right.satisfied_by(ex) implies left.satisfied_by(ex) by {
            let execution = ex;
            assert(right.satisfied_by(execution)) by {
                reveal(right.pred);
                assert(exists |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(execution)) by {
                    // Right predicate is satisfied, so there exists an 'a' such that lift_state(f(a, _)) holds
                }
            };

            assert(left.satisfied_by(execution)) by {
                reveal(left.pred);
                let a = choose |a| #[trigger] lift_state(|t| f(a, t)).satisfied_by(execution);
                assert(lift_state(|t| f(a, t)).satisfied_by(execution)) by {
                    reveal(lift_state(|t| f(a, t)).pred);
                }
                assert(exists |a| #[trigger] f(a, execution.head()));
            }
        }
    }

    temp_pred_equality(left, right);
}


}
