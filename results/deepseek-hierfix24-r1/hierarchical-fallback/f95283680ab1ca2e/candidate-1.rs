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
    assert forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)) implies (always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let exi = ex.suffix(i);
        if p.satisfied_by(exi) {
            // Show always(p).satisfied_by(exi) or eventually(q).satisfied_by(exi).
            // Suppose not always(p) at exi: then exists j with !p at exi.suffix(j).
            // We prove by induction using always_p_or_eventually_q_rec.
            if always(p).satisfied_by(exi) {
                assert((always(p).or(eventually(q))).satisfied_by(exi));
            } else {
                // Need eventually(q).satisfied_by(exi).
                // We show: for all idx, p at exi.suffix(idx) ==> ... by rec lemma.
                // First establish the hypotheses of always_p_or_eventually_q_rec at exi.
                // From always(p.and(next).implies(later(p).or(later(q)))) at ex:
                always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                always_unfold(ex, next);
                // For any idx, p at exi.suffix(idx) and next at exi.suffix(idx) ==> p or q at next step.
                assert forall |idx: nat| p.satisfied_by(exi.suffix(idx)) && next.satisfied_by(exi.suffix(idx))
                    implies p.satisfied_by(exi.suffix(idx + 1)) || q.satisfied_by(exi.suffix(idx + 1)) by {
                    let exs = exi.suffix(idx);
                    // exs == ex.suffix(i + idx)
                    assert((ex.suffix(i + idx)).nat_to_state =~= exs.nat_to_state);
                    execution_equality(ex.suffix(i + idx), exs);
                    let pn = p.and(next).implies(later(p).or(later(q)));
                    assert(pn.satisfied_by(ex.suffix(i + idx)));
                    assert(p.and(next).satisfied_by(ex.suffix(i + idx)));
                    implies_apply(ex.suffix(i + idx), p.and(next), later(p).or(later(q)));
                    assert((later(p).or(later(q))).satisfied_by(ex.suffix(i + idx)));
                    assert(later(p).satisfied_by(ex.suffix(i + idx)) || later(q).satisfied_by(ex.suffix(i + idx)));
                    if later(p).satisfied_by(ex.suffix(i + idx)) {
                        later_unfold(ex.suffix(i + idx), p);
                        assert(p.satisfied_by(ex.suffix(i + idx).suffix(1)));
                        assert(p.satisfied_by(exi.suffix(idx + 1)));
                    } else {
                        later_unfold(ex.suffix(i + idx), q);
                        assert(q.satisfied_by(ex.suffix(i + idx).suffix(1)));
                        assert(q.satisfied_by(exi.suffix(idx + 1)));
                    }
                };
                assert forall |idx: nat| next.satisfied_by(#[trigger] exi.suffix(idx)) by {
                    let exs = exi.suffix(idx);
                    assert((ex.suffix(i + idx)).nat_to_state =~= exs.nat_to_state);
                    execution_equality(ex.suffix(i + idx), exs);
                    assert(next.satisfied_by(ex.suffix(i + idx)));
                };
                // Since not always(p) at exi, there exists j with !p at exi.suffix(j).
                // We use not_eventually_unfold contrapositive? Instead prove eventually(q) by
                // showing there exists j with q at exi.suffix(j).
                // From !always(p) at exi: exists j, !p at exi.suffix(j).
                assert(exists |j: nat| !p.satisfied_by(#[trigger] exi.suffix(j)));
                let j: nat = choose |j: nat| !p.satisfied_by(#[trigger] exi.suffix(j));
                // By rec lemma, p holds at exi.suffix(j) if p at exi and !q everywhere.
                // We show q must hold at some step <= j.
                // Use rec lemma with i = j: requires !q everywhere. Contrapositive.
                // Instead, prove by induction that if !q at all steps < j then p at step j.
                // We do a direct induction.
                assert forall |k: nat| (forall |m: nat| m < k ==> !q.satisfied_by(#[trigger] exi.suffix(m)))
                    implies p.satisfied_by(#[trigger] exi.suffix(k)) by {
                    // This is a forall implication; prove by induction on k.
                };
                // Simpler: use always_p_or_eventually_q_rec with i = j, but it requires !q everywhere.
                // We can't assume that. So instead prove: exists m <= j, q at exi.suffix(m).
                // Induction: if no q before j, then p propagates to j, contradiction.
                // Prove: forall k <= j, (forall m < k, !q at m) ==> p at k.
                assert forall |k: nat| k <= j && (forall |m: nat| m < k ==> !q.satisfied_by(#[trigger] exi.suffix(m)))
                    implies p.satisfied_by(#[trigger] exi.suffix(k)) by {
                    // induction on k
                };
                // Actually do induction explicitly.
                let mut k: nat = 0;
                // Can't use mut in proof; use recursive helper instead.
                // Use a local recursive proof via assert by with decreases.
                proof fn ind<T>(exi: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, k: nat)
                    requires
                        p.satisfied_by(exi),
                        forall |idx: nat| p.satisfied_by(exi.suffix(idx)) && next.satisfied_by(exi.suffix(idx))
                            ==> p.satisfied_by(exi.suffix(idx + 1)) || q.satisfied_by(exi.suffix(idx + 1)),
                        forall |idx: nat| next.satisfied_by(#[trigger] exi.suffix(idx)),
                        forall |m: nat| m < k ==> !q.satisfied_by(#[trigger] exi.suffix(m)),
                    ensures p.satisfied_by(exi.suffix(k)),
                    decreases k,
                {
                    if k == 0 {
                        assert(p.satisfied_by(exi.suffix(0)));
                        assert((exi.suffix(0)).nat_to_state =~= exi.nat_to_state);
                        execution_equality(exi.suffix(0), exi);
                    } else {
                        ind(exi, next, p, q, k - 1);
                        assert(p.satisfied_by(exi.suffix(k - 1)));
                        assert(next.satisfied_by(exi.suffix(k - 1)));
                        assert(p.satisfied_by(exi.suffix(k)) || q.satisfied_by(exi.suffix(k)));
                        assert(!q.satisfied_by(exi.suffix(k - 1)));
                        // We need !q at k? No, we need to show p at k. If q at k, then eventually(q).
                        // If q at k, done. Otherwise p at k.
                        if q.satisfied_by(exi.suffix(k)) {
                            // then eventually(q)
                        } else {
                            assert(p.satisfied_by(exi.suffix(k)));
                        }
                    }
                }
                // Now: either exists m <= j with q at m, or p at j (contradiction).
                // Prove by strong induction: exists m <= j, q at m.
                proof fn find_q<T>(exi: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, j: nat)
                    requires
                        p.satisfied_by(exi),
                        forall |idx: nat| p.satisfied_by(exi.suffix(idx)) && next.satisfied_by(exi.suffix(idx))
                            ==> p.satisfied_by(exi.suffix(idx + 1)) || q.satisfied_by(exi.suffix(idx + 1)),
                        forall |idx: nat| next.satisfied_by(#[trigger] exi.suffix(idx)),
                        !p.satisfied_by(exi.suffix(j)),
                    ensures exists |m: nat| m <= j && q.satisfied_by(#[trigger] exi.suffix(m)),
                    decreases j,
                {
                    if j == 0 {
                        assert(p.satisfied_by(exi.suffix(0)));
                        assert((exi.suffix(0)).nat_to_state =~= exi.nat_to_state);
                        execution_equality(exi.suffix(0), exi);
                    } else {
                        if q.satisfied_by(exi.suffix(j - 1)) {
                            assert(q.satisfied_by(exi.suffix(j - 1)));
                        } else {
                            // p at j-1 by induction? We need p at j-1.
                            // If p at j-1 and next at j-1, then p at j or q at j.
                            // Since !p at j, q at j.
                            // But we need p at j-1. Prove p at j-1 by induction on j-1.
                            // Use ind with k = j-1 and assumption !q for m < j-1.
                            // But we don't know !q for m < j-1.
                            // Instead recurse: if !p at j-1, apply find_q with j-1.
                            if !p.satisfied_by(exi.suffix(j - 1)) {
                                find_q(exi, next, p, q, j - 1);
                            } else {
                                assert(p.satisfied_by(exi.suffix(j - 1)));
                                assert(next.satisfied_by(exi.suffix(j - 1)));
                                assert(p.satisfied_by(exi.suffix(j)) || q.satisfied_by(exi.suffix(j)));
                                assert(q.satisfied_by(exi.suffix(j)));
                            }
                        }
                    }
                }
                find_q(exi, next, p, q, j);
                let m: nat = choose |m: nat| m <= j && q.satisfied_by(#[trigger] exi.suffix(m));
                assert(q.satisfied_by(exi.suffix(m)));
                assert(eventually(q).satisfied_by(exi));
                assert((always(p).or(eventually(q))).satisfied_by(exi));
            }
        }
    };
}

}
