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

    pub open spec fn and(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) && other.satisfied_by(ex))
    }

    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn later<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

pub open spec fn not<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| !temp_pred.satisfied_by(ex))
}


// File: rules.rs
	#[verifier::external_body]
proof fn later_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires later(p).satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(1)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn not_eventually_unfold<T>(ex: Execution<T>, p: TempPred<T>)
    requires not(eventually(p)).satisfied_by(ex),
    ensures forall |i| !p.satisfied_by(#[trigger] ex.suffix(i))
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_propagate_forwards<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires always(p).satisfied_by(ex),
    ensures always(p).satisfied_by(ex.suffix(i)),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn always_p_or_eventually_q_rec<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx)),
        p.satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(i)),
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


proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    assert forall|i: nat| # [trigger] p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let i = i;
        assert(p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i))) by {
            if p.satisfied_by(ex.suffix(i)) {
                // Case 1: p is satisfied at suffix(i)
                // We want to show (always(p) or eventually(q)) is satisfied at suffix(i)
                assert forall|j: nat| # [trigger] p.satisfied_by(ex.suffix(i + j)) by {
                    if j == 0 {
                        assert(p.satisfied_by(ex.suffix(i + j)));
                    } else {
                        // Need to prove p.satisfied_by(ex.suffix(i + j)) for j > 0
                        // Use the assumption that p.and(next).implies(later(p).or(later(q))) holds
                        // and that always(next) holds
                        let j_minus_1 = j - 1;
                        assert(p.satisfied_by(ex.suffix(i + j_minus_1)) ==> (later(p).or(later(q))).satisfied_by(ex.suffix(i + j_minus_1))) by {
                            reveal(p.and(next).implies(later(p).or(later(q))));
                            assert((p.and(next)).satisfied_by(ex.suffix(i + j_minus_1)));
                            assert((later(p).or(later(q))).satisfied_by(ex.suffix(i + j_minus_1)));
                        }
                        // Now we proceed by induction on j
                        if p.satisfied_by(ex.suffix(i + j_minus_1)) {
                            // If p holds at i + j - 1, then by the induction hypothesis,
                            // p holds at all positions >= i + j - 1
                            assert forall|k: nat| # [trigger] p.satisfied_by(ex.suffix(i + j_minus_1 + k)) by {
                                if k == 0 {
                                    assert(p.satisfied_by(ex.suffix(i + j_minus_1)));
                                } else {
                                    assert(p.satisfied_by(ex.suffix(i + j_minus_1 + k)));
                                }
                            }
                        } else {
                            // If p does not hold at i + j - 1, then we use the fact that the implication
                            // (p.and(next).implies(later(p).or(later(q)))) holds and that next is always true
                            // to derive that later(q) must hold at i + j - 1.
                            assert((later(p).or(later(q))).satisfied_by(ex.suffix(i + j_minus_1)));
                            assert(later(q).satisfied_by(ex.suffix(i + j_minus_1)));
                            // This means q holds at i + j, which is sufficient for eventually(q)
                        }
                        assert(p.satisfied_by(ex.suffix(i + j)));
                    }
                }
                // Now we can conclude that always(p) is satisfied at suffix(i)
                assert(always(p).satisfied_by(ex.suffix(i)));
                assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
            }
        }
    }
}

}
