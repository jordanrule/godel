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
    assert forall|i: nat| p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let i = i;
        let ex_i = ex.suffix(i);
        assert(p.satisfied_by(ex_i) ==> (always(p).or(eventually(q))).satisfied_by(ex_i)) by {
            assert(forall |j: nat| p.satisfied_by(ex_i.suffix(j)) ==> (always(p).or(eventually(q))).satisfied_by(ex_i.suffix(j))) by {
                assert forall |j: nat| p.satisfied_by(ex_i.suffix(j)) implies (always(p).or(eventually(q))).satisfied_by(ex_i.suffix(j)) by {
                    let j = j;
                    let ex_ij = ex_i.suffix(j);
                    // Case 1: p holds at position j
                    if p.satisfied_by(ex_ij) {
                        // We want to show that either always(p) or eventually(q) holds at ex_ij
                        // If p holds at all future positions, then always(p) holds
                        // Otherwise, we look for eventual q
                        assert(p.satisfied_by(ex_ij) && always(next).satisfied_by(ex_ij)) by {
                            reveal(always(next));
                            assert(always(next).satisfied_by(ex_ij));
                        }
                        
                        // Now, we use the main rule: p and next implies later(p) or later(q)
                        assert((p.and(next)).satisfied_by(ex_ij) ==> (later(p).or(later(q))).satisfied_by(ex_ij)) by {
                            reveal(always(p.and(next).implies(later(p).or(later(q)))));
                            assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex_ij));
                        }
                        
                        // Consider two cases: either q ever holds or not
                        assert(forall |k| !q.satisfied_by(#[trigger] ex_ij.suffix(k))) ==> forall |k| p.satisfied_by(#[trigger] ex_ij.suffix(k)) by {
                            // This is a key step: if q never holds, then p must hold forever
                            assert forall |k| !q.satisfied_by(#[trigger] ex_ij.suffix(k)) implies p.satisfied_by(#[trigger] ex_ij.suffix(k)) by {
                                let k = k;
                                // Apply the induction hypothesis via the helper
                                always_p_or_eventually_q_rec(ex_ij, next, p, q, k);
                            }
                        }
                        
                        // Contradiction approach:
                        // Assume not eventually q, so q never holds
                        assert(not(eventually(q)).satisfied_by(ex_ij)) by {
                            reveal(eventually(q));
                            assert(!exists |k| q.satisfied_by(#[trigger] ex_ij.suffix(k)));
                        }
                        
                        // Use unfolding of not eventually to get contradiction
                        not_eventually_unfold(ex_ij, q);
                        
                        // So p must hold forever
                        assert(always(p).satisfied_by(ex_ij));
                        assert(always(p).or(eventually(q)).satisfied_by(ex_ij));
                    } else {
                        // p doesn't hold at position j, so the implication vacuously holds
                        assert(true);
                    }
                }
            }
            // This shows the inner property for all positions
            assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex_i));
        }
    }
    reveal(always(p.implies(always(p).or(eventually(q)))));
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
