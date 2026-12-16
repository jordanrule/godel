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
    assert forall |i: nat| p.implies(always(p).or(eventually(q))).satisfied_by(#[trigger] ex.suffix(i)) by {
        let exi = ex.suffix(i);
        if p.satisfied_by(exi) {
            // Prove always(p).satisfied_by(exi) || eventually(q).satisfied_by(exi)
            // Case: if there is no j with !p.satisfied_by(exi.suffix(j)), then always(p) holds.
            // Otherwise, let j be the first index where !p holds; then q holds at j.
            if forall |j: nat| p.satisfied_by(exi.suffix(j)) {
                assert(always(p).satisfied_by(exi));
            } else {
                // There exists some j where !p.satisfied_by(exi.suffix(j)).
                // We prove by strong induction that p holds at all indices before the first failure,
                // and q holds at the failure index.
                // Use a helper argument via always_p_or_eventually_q_rec.
                // First establish the transition property at exi.
                let ex_suffix_i = exi;
                // From always(p.and(next).implies(later(p).or(later(q)))) at ex,
                // propagate to exi.
                always_propagate_forwards(ex, p.and(next).implies(later(p).or(later(q))), i);
                // Now at exi, for all idx: p.and(next) at idx ==> later(p) or later(q) at idx.
                // Unfold always at exi.
                always_unfold(exi, p.and(next).implies(later(p).or(later(q))));
                // Also always(next) at exi.
                always_propagate_forwards(ex, next, i);
                always_unfold(exi, next);
                // Now we need: exists j: q.satisfied_by(exi.suffix(j)).
                // Choose the first j where !p holds.
                // We use the fact that p holds at exi (index 0) and there's some failure.
                // Prove by induction on j that p holds at all indices < j where j is minimal failure.
                // Since we can't easily do minimization, use the recursive lemma:
                // For any k, if p holds at 0, next holds everywhere, and !q everywhere up to k,
                // then p holds at k.
                // Then at the first failure index j, we have p at j-1 and next at j-1,
                // so later(p) or later(q) at j-1, i.e., p at j or q at j.
                // Since !p at j, q at j.
                // So eventually(q) holds at exi.
                // We need to find such j. Since not forall j: p at j, exists j: !p at j.
                // Let j0 be such an index (witness).
                // But we need the FIRST such index. Instead, prove: for all k,
                // if !q at all indices <= k, then p at k.
                // Then at j0 (where !p), we must have q at some index <= j0.
                // That gives eventually(q).
                // Prove the induction: forall k: (forall m <= k: !q at m) ==> p at k.
                assert forall |k: nat| (forall |m: nat| m <= k ==> !q.satisfied_by(exi.suffix(m))) implies p.satisfied_by(exi.suffix(k)) by {
                    // induction on k
                    if k == 0 {
                        // p at exi (index 0) - given
                        assert(p.satisfied_by(exi));
                    } else {
                        // By induction, p at k-1.
                        assert(p.satisfied_by(exi.suffix(k - 1)));
                        // next at k-1.
                        assert(next.satisfied_by(exi.suffix(k - 1)));
                        // So p.and(next) at k-1.
                        assert(p.and(next).satisfied_by(exi.suffix(k - 1)));
                        // Unfold the always at exi for the transition.
                        // We have: forall idx: p.and(next) at idx ==> later(p) or later(q) at idx.
                        // Instantiate at k-1.
                        assert(p.and(next).satisfied_by(exi.suffix(k - 1)) ==> later(p).satisfied_by(exi.suffix(k - 1)) || later(q).satisfied_by(exi.suffix(k - 1)));
                        // So later(p) or later(q) at k-1.
                        // later(p) at k-1 means p at (k-1)+1 = k.
                        // later(q) at k-1 means q at k, contradicting !q at k.
                        if later(p).satisfied_by(exi.suffix(k - 1)) {
                            // later(p) at suffix(k-1) means p at suffix(k-1).suffix(1) = suffix(k)
                            assert(p.satisfied_by(exi.suffix(k - 1).suffix(1)));
                            // suffix(k-1).suffix(1) == suffix(k) extensionally
                            assert(exi.suffix(k - 1).suffix(1) =~= exi.suffix(k));
                            assert(p.satisfied_by(exi.suffix(k)));
                        } else {
                            // later(q) at k-1 means q at k
                            assert(later(q).satisfied_by(exi.suffix(k - 1)));
                            assert(q.satisfied_by(exi.suffix(k - 1).suffix(1)));
                            assert(exi.suffix(k - 1).suffix(1) =~= exi.suffix(k));
                            assert(q.satisfied_by(exi.suffix(k)));
                            // Contradicts !q at k
                            assert(false);
                        }
                    }
                };
                // Now since there exists j0 with !p at j0, we must have q at some m <= j0.
                // Suppose for contradiction !q at all m <= j0. Then p at j0, contradiction.
                // So exists m <= j0: q at m.
                // Hence eventually(q) at exi.
                // We need to exhibit the witness. We have exists j0: !p at j0.
                // Actually we don't have that directly; we're in the else branch of
                // "forall j: p at j", so we have exists j: !p at j.
                // In Verus, from !(forall j: P(j)) we get exists j: !P(j) via classical logic.
                // Let's assert it.
                assert(exists |j: nat| !p.satisfied_by(exi.suffix(j)));
                // Choose such j0.
                let j0: nat = choose |j: nat| !p.satisfied_by(exi.suffix(j));
                // Now if !q at all m <= j0, then p at j0 by the induction above, contradiction.
                // So exists m <= j0: q at m.
                assert(exists |m: nat| m <= j0 && q.satisfied_by(exi.suffix(m)));
                let m0: nat = choose |m: nat| m <= j0 && q.satisfied_by(exi.suffix(m));
                assert(q.satisfied_by(exi.suffix(m0)));
                assert(eventually(q).satisfied_by(exi));
            }
        }
    };
    // Now show always(p.implies(always(p).or(eventually(q)))) at ex.
    // We've proven for all i: p.implies(...) at ex.suffix(i).
    // That's exactly always at ex.
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
