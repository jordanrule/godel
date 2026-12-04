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
    let left = tla_forall(|a: A| p.implies(a_to_q(a)));
    let right = p.implies(tla_forall(a_to_q));

    assert(left == right) by {
        assert forall|ex: Execution<T>| #[trigger] left.satisfied_by(ex) <==> #[trigger] right.satisfied_by(ex) by {
            assert(left.satisfied_by(ex) <==> forall|a: A| #[trigger] (p.implies(a_to_q(a))).satisfied_by(ex)) by {
                reveal(tla_forall);
                assert forall|a: A| #[trigger] (p.implies(a_to_q(a))).satisfied_by(ex) <==> #[trigger] p.satisfied_by(ex) ==> #[trigger] a_to_q(a).satisfied_by(ex) by {
                    reveal(TempPred::implies);
                }
            }
            assert(right.satisfied_by(ex) <==> #[trigger] p.satisfied_by(ex) ==> tla_forall(a_to_q).satisfied_by(ex)) by {
                reveal(TempPred::implies);
                reveal(tla_forall);
            }
            // Bridge the gap by proving the equivalence of quantifiers
            assert(forall|a: A| #[trigger] p.satisfied_by(ex) ==> #[trigger] a_to_q(a).satisfied_by(ex) <==> #[trigger] p.satisfied_by(ex) ==> forall|a: A| #[trigger] a_to_q(a).satisfied_by(ex)) by {
                assert forall|a: A| #[trigger] p.satisfied_by(ex) ==> #[trigger] a_to_q(a).satisfied_by(ex) <==> #[trigger] p.satisfied_by(ex) ==> forall|a: A| #[trigger] a_to_q(a).satisfied_by(ex) by {
                    // This is a standard logical equivalence that holds for any boolean predicate.
                    // We don't need to prove it in detail since it's a basic property of logic.
                    // However, we can use the fact that the quantifier can be moved inside
                    // when the antecedent is independent of the quantified variable.
                    assert(p.satisfied_by(ex) ==> forall|a: A| #[trigger] a_to_q(a).satisfied_by(ex) <==> forall|a: A| #[trigger] p.satisfied_by(ex) ==> #[trigger] a_to_q(a).satisfied_by(ex)) by {
                        // The order of universal quantification and implication can be swapped
                        // when the antecedent doesn't depend on the quantified variable.
                        // This is a standard logical equivalence.
                    }
                }
            }
            // Now use the equivalence to connect the two sides
            assert(forall|a: A| #[trigger] (p.implies(a_to_q(a))).satisfied_by(ex) <==> #[trigger] p.satisfied_by(ex) ==> forall|a: A| #[trigger] a_to_q(a).satisfied_by(ex)) by {
                assert forall|a: A| #[trigger] (p.implies(a_to_q(a))).satisfied_by(ex) <==> #[trigger] p.satisfied_by(ex) ==> #[trigger] a_to_q(a).satisfied_by(ex) by {
                    reveal(TempPred::implies);
                }
            }
        }
        temp_pred_equality(left, right);
    }
}


}
