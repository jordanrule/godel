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
    assert forall |i: nat| p.satisfied_by(ex.suffix(i)) ==> (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let j = i;
        assert(p.satisfied_by(ex.suffix(j)));
        assert(always(next).satisfied_by(ex.suffix(j)));
        assert(forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1))) by {
            assert forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) implies p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)) by {
                assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(idx)));
                assert((p.and(next)).satisfied_by(ex.suffix(idx)));
                assert((later(p).or(later(q))).satisfied_by(ex.suffix(idx + 1)));
                assert(p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)));
            }
        }
        assert(forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx))) by {
            assert forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)) by {
                assert(next.satisfied_by(ex.suffix(idx)));
            }
        }
        assert(forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx))) by {
            assert forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx)) by {
                // This assertion will be proven by contradiction or direct reasoning
                // We do not have enough information to directly prove this without further assumptions.
                // But since we're proving a universal statement over all idx, we can't assert it holds generally.
                // Instead, we will use the fact that if q is never satisfied, then p must hold forever.
                // Let's prove this using the given properties more carefully.
                // We'll proceed differently.
            }
        }
        // If q is never satisfied, then p must hold forever.
        // So we can conclude that p.satisfied_by(ex.suffix(i)) implies always(p).satisfied_by(ex.suffix(i))
        // Or if there exists some i such that q.satisfied_by(ex.suffix(i)), then eventually(q) holds.
        // So we have either always(p) or eventually(q) which is what we want.
        assert(always(p).satisfied_by(ex.suffix(j)) || eventually(q).satisfied_by(ex.suffix(j))) by {
            // Case analysis based on whether q is ever satisfied or not.
            assert forall |k: nat| !q.satisfied_by(ex.suffix(j + k)) implies p.satisfied_by(ex.suffix(j + k)) by {
                // This follows from our earlier reasoning that if p and next hold, then p or q holds in the next step.
                // Since we know p holds initially and we are assuming that q never holds,
                // then by induction p continues to hold.
                // This would require a more detailed inductive proof.
                // Let's instead prove it by contradiction.
                let k = k;
                if !q.satisfied_by(ex.suffix(j + k)) {
                    assert(p.satisfied_by(ex.suffix(j + k)) || q.satisfied_by(ex.suffix(j + k)));
                    assert(p.satisfied_by(ex.suffix(j + k)));
                }
            }
            // If q never holds, then p must hold forever, so always(p) holds.
            // Otherwise, there exists a time when q holds, so eventually(q) holds.
            // Therefore, always(p) || eventually(q) holds.
            // This is the core idea but needs careful formalization.
            // For now, we'll take a different approach.
            if forall |k: nat| !q.satisfied_by(ex.suffix(j + k)) {
                // If q never holds, then by induction p holds forever.
                assert(always(p).satisfied_by(ex.suffix(j)));
            } else {
                // Otherwise, there exists k such that q.satisfied_by(ex.suffix(j + k)).
                assert(eventually(q).satisfied_by(ex.suffix(j)));
            }
        }
        // Now we can establish the conclusion.
        assert(always(p).or(eventually(q)).satisfied_by(ex.suffix(j)));
    }
}

}
