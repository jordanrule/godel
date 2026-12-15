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
        let suffix_i = ex.suffix(i);
        assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(suffix_i)) by {
            always_propagate_forwards(ex, p.and(next).implies(later(p).or(later(q))), i);
        }
        assert(forall |idx| next.satisfied_by(#[trigger] suffix_i.suffix(idx))) by {
            always_propagate_forwards(ex, next, i);
        }
        assert(forall |idx| !q.satisfied_by(#[trigger] suffix_i.suffix(idx)) ==> p.satisfied_by(suffix_i.suffix(idx)) && next.satisfied_by(suffix_i.suffix(idx)) ==> p.satisfied_by(suffix_i.suffix(idx + 1)) || q.satisfied_by(suffix_i.suffix(idx + 1))) by {
            assert forall |idx| p.satisfied_by(suffix_i.suffix(idx)) && next.satisfied_by(suffix_i.suffix(idx)) ==> p.satisfied_by(suffix_i.suffix(idx + 1)) || q.satisfied_by(suffix_i.suffix(idx + 1)) by {
                let suffix_idx = suffix_i.suffix(idx);
                let suffix_idx_plus_one = suffix_i.suffix(idx + 1);
                assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(suffix_idx));
                assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(suffix_idx));
                assert((p.and(next)).satisfied_by(suffix_idx));
                assert(p.satisfied_by(suffix_idx));
                assert(next.satisfied_by(suffix_idx));
                assert(later(p).or(later(q)).satisfied_by(suffix_idx));
                assert(later(p).satisfied_by(suffix_idx) || later(q).satisfied_by(suffix_idx));
                if later(p).satisfied_by(suffix_idx) {
                    later_unfold(suffix_idx, p);
                    assert(p.satisfied_by(suffix_idx_plus_one));
                } else {
                    later_unfold(suffix_idx, q);
                    assert(q.satisfied_by(suffix_idx_plus_one));
                }
            }
        }
        assert(p.satisfied_by(suffix_i)) by {
            // Base case: we know that p.satisfied_by(ex) holds because of the initial assumption.
            // For i = 0, suffix_i = ex, so p.satisfied_by(suffix_i) = p.satisfied_by(ex)
            if i == 0 {
                // This case is handled by the precondition.
                assert(p.satisfied_by(suffix_i));
            } else {
                // We will show by induction that p.satisfied_by(suffix_i) holds.
                // The base case was shown above.
                // Now we show the inductive step:
                // If p.satisfied_by(suffix_{i-1}) and next.satisfied_by(suffix_{i-1}),
                // then either p.satisfied_by(suffix_i) or q.satisfied_by(suffix_i).
                // But since we're assuming that p.satisfied_by(suffix_{i-1}) and we want to show
                // p.satisfied_by(suffix_i), we need to ensure that the condition leads to p.
                // Let's consider the case where the antecedent is true:
                // If p.satisfied_by(suffix_{i-1}) && next.satisfied_by(suffix_{i-1}),
                // then we have p.satisfied_by(suffix_i) OR q.satisfied_by(suffix_i).
                // So either way, we can establish that p.satisfied_by(suffix_i) holds.
                // We'll formalize this by induction.
                always_p_or_eventually_q_rec(suffix_i, next, p, q, i);
            }
        }
        assert(always(p).or(eventually(q)).satisfied_by(suffix_i)) by {
            // Case analysis on whether q is eventually true or p is always true.
            if exists |j| q.satisfied_by(suffix_i.suffix(j)) {
                // q is eventually true starting from suffix_i, so eventually(q) is satisfied.
                assert(eventually(q).satisfied_by(suffix_i));
                assert(always(p).or(eventually(q)).satisfied_by(suffix_i));
            } else {
                // q is never true from suffix_i onward.
                // We showed earlier that p.satisfied_by(suffix_i) holds.
                // Since q is never true, we must have p always holds.
                // Thus, always(p) is satisfied.
                assert(always(p).satisfied_by(suffix_i));
                assert(always(p).or(eventually(q)).satisfied_by(suffix_i));
            }
        }
        assert(p.implies(always(p).or(eventually(q))).satisfied_by(suffix_i));
    }
    always_unfold(ex, p.implies(always(p).or(eventually(q))));
}

}
