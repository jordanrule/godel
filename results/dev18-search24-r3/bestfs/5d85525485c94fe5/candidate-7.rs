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

    assert(left == right) by {
        reveal(TempPred::new);
        reveal(lift_state);
        reveal(tla_exists);

        let left_def = TempPred::new(|ex: Execution<T>| exists |a| #[trigger] f(a, ex.head()));
        let right_def = TempPred::new(|ex: Execution<T>| exists |a: A| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex));

        // Instead of quantifying over all executions, we show equality by showing both directions
        // of the iff hold for an arbitrary execution, which suffices since both sides are defined
        // pointwise on executions.

        // Forward direction: if left side holds for execution ex, then right side holds for ex
        assert forall |ex: Execution<T>| left_def.satisfied_by(ex) implies right_def.satisfied_by(ex) by {
            reveal(lift_state);
            reveal(TempPred::satisfied_by);
            assert(exists |a| #[trigger] f(a, ex.head()) ==> exists |a: A| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex)) by {
                assert forall |a| #[trigger] f(a, ex.head()) implies exists |a: A| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex) by {
                    // For any `a` such that `f(a, ex.head())` holds, we have that `lift_state(|t| f(a, t))` is satisfied by `ex`
                    // because `f(a, ex.head())` is true, so `exists |a| #[trigger] f(a, ex.head())` holds.
                    // This means `lift_state(|t| f(a, t)).satisfied_by(ex)` is true.
                    assert(lift_state(|t| f(a, t)).satisfied_by(ex)) by {
                        reveal(lift_state);
                        reveal(TempPred::satisfied_by);
                        assert(f(a, ex.head()));
                    }
                }
            }
        }

        // Backward direction: if right side holds for execution ex, then left side holds for ex
        assert forall |ex: Execution<T>| right_def.satisfied_by(ex) implies left_def.satisfied_by(ex) by {
            reveal(lift_state);
            reveal(TempPred::satisfied_by);
            assert(exists |a: A| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex) ==> exists |a| #[trigger] f(a, ex.head())) by {
                assert forall |a: A| #[trigger] lift_state(|t| f(a, t)).satisfied_by(ex) implies exists |a| #[trigger] f(a, ex.head()) by {
                    // If `lift_state(|t| f(a, t))` is satisfied by `ex`, it means `f(a, ex.head())` is true.
                    assert(f(a, ex.head()));
                }
            }
        }

        // Now we know that for any execution ex, left_def.satisfied_by(ex) <==> right_def.satisfied_by(ex)
        // So the two TempPreds define the same predicate on all executions, hence they are equal.
        assert(forall |ex: Execution<T>| left_def.satisfied_by(ex) <==> right_def.satisfied_by(ex)) by {
            assert forall |ex: Execution<T>| left_def.satisfied_by(ex) <==> right_def.satisfied_by(ex) by {
                // We already proved both directions above
                assert(left_def.satisfied_by(ex) ==> right_def.satisfied_by(ex));
                assert(right_def.satisfied_by(ex) ==> left_def.satisfied_by(ex));
            }
        }

        assert(left_def == right_def) by {
            temp_pred_equality(left_def, right_def);
        }
    }
}


}
