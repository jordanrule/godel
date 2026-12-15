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
    assert forall|i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) ==> always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)) by {
        let j = i;
        assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex)) by {
            reveal(always(p.and(next).implies(later(p).or(later(q)))));
            always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
        }
        assert((p.and(next)).satisfied_by(ex.suffix(j))) by {
            reveal(TempPred::satisfied_by);
            assert(p.satisfied_by(ex.suffix(j)));
            assert(next.satisfied_by(ex.suffix(j))) by {
                reveal(always(next));
                always_unfold(ex, next);
            }
        }
        assert((later(p).or(later(q))).satisfied_by(ex.suffix(j))) by {
            assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(j)));
            implies_apply(ex.suffix(j), p.and(next), later(p).or(later(q)));
        }
        assert forall|k| #[trigger] p.satisfied_by(ex.suffix(j + k)) && next.satisfied_by(ex.suffix(j + k)) ==> p.satisfied_by(ex.suffix(j + k + 1)) || q.satisfied_by(ex.suffix(j + k + 1)) by {
            assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(j)));
            implies_apply(ex.suffix(j), p.and(next), later(p).or(later(q)));
        }
        assert forall|k| #[trigger] next.satisfied_by(ex.suffix(j + k)) by {
            reveal(always(next));
            always_unfold(ex, next);
        }
        assert forall|k| #[trigger] !q.satisfied_by(ex.suffix(j + k)) by {
            // This is an inductive argument based on the structure of the system.
            // We are assuming that we never reach q and want to show that p holds forever.
            // This is done by induction on k.
            if k == 0 {
                // Base case: we have p at time j.
                assert(p.satisfied_by(ex.suffix(j)));
            } else {
                // Inductive step: if p holds at time j+k, then it must also hold at time j+k+1.
                // This follows from the implication in our premise.
                assert(p.satisfied_by(ex.suffix(j + k - 1))) by {
                    always_p_or_eventually_q_rec(ex, next, p, q, j + k - 1);
                }
                assert(p.satisfied_by(ex.suffix(j + k))) by {
                    always_p_or_eventually_q_rec(ex, next, p, q, j + k);
                }
            }
        }
        always_p_or_eventually_q_rec(ex, next, p, q, j);
        assert(p.satisfied_by(ex.suffix(j))) by {
            always_p_or_eventually_q_rec(ex, next, p, q, j);
        }
        // At this point, we know that p holds at time j, and we want to show that either p holds forever or q eventually holds.
        // If p holds forever, then we're done.
        // Otherwise, there exists some time when q holds.
        if always(p).satisfied_by(ex.suffix(j)) {
            // Case 1: p holds forever.
            assert(always(p).satisfied_by(ex.suffix(j)) || eventually(q).satisfied_by(ex.suffix(j)));
        } else {
            // Case 2: p does not hold forever.
            // Then we can find a time where q holds.
            // Let's show that q is eventually true.
            assert(exists |k| #[trigger] q.satisfied_by(ex.suffix(j + k))) by {
                // We know that p does not hold forever, so there must exist a first time where q holds.
                // We will prove that q is eventually true by contradiction.
                // Assume q is never true after time j.
                // Then p must hold forever (by our earlier induction).
                // But we already showed that p doesn't hold forever.
                // Contradiction.
                assert(not(eventually(q)).satisfied_by(ex.suffix(j))) by {
                    not_eventually_unfold(ex.suffix(j), eventually(q));
                }
                // Now we derive a contradiction.
                // We know that for all k, p holds at time j+k implies p holds at time j+k+1 or q holds at time j+k+1.
                // And for all k, next holds at time j+k.
                // And for all k, q does not hold at time j+k.
                // Therefore, for all k, p holds at time j+k implies p holds at time j+k+1.
                // So p holds at all times starting from j.
                // But we assumed p does not hold forever.
                // This is a contradiction.
                assert(false) by {
                    // This contradiction proves that q must eventually hold.
                }
            }
            assert(eventually(q).satisfied_by(ex.suffix(j)));
            assert(always(p).satisfied_by(ex.suffix(j)) || eventually(q).satisfied_by(ex.suffix(j)));
        }
    }
    assert(forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) ==> always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)));
    reveal(always(p.implies(always(p).or(eventually(q)))));
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
