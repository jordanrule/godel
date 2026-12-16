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
    assert forall |k: nat| p.implies(always(p).or(eventually(q))).satisfied_by(#[trigger] ex.suffix(k)) by {
        let exk = ex.suffix(k);
        if p.satisfied_by(exk) {
            // Show always(p).or(eventually(q)) holds at exk
            // First, establish the transition property at exk
            assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(exk)) by {
                always_propagate_forwards(ex, p.and(next).implies(later(p).or(later(q))), k);
            }
            assert(always(next).satisfied_by(exk)) by {
                always_propagate_forwards(ex, next, k);
            }
            // Unfold always at exk for the transition
            always_unfold(exk, p.and(next).implies(later(p).or(later(q))));
            always_unfold(exk, next);
            // Now we have: forall idx, (p.and(next).implies(later(p).or(later(q)))).satisfied_by(exk.suffix(idx))
            // and forall idx, next.satisfied_by(exk.suffix(idx))
            // We want to show always(p).or(eventually(q)) at exk
            // Case: p holds at all suffixes of exk => always(p) at exk
            // Case: there exists some suffix where !p, then by induction q holds at some suffix
            // Use classical reasoning: either always(p) at exk, or not
            if always(p).satisfied_by(exk) {
                // done
            } else {
                // not always(p) at exk, so exists i where !p at exk.suffix(i)
                // We need to prove eventually(q) at exk
                // Since !always(p), there exists some i with !p.satisfied_by(exk.suffix(i))
                // Actually not(always(p)) means exists i, !p at exk.suffix(i)
                // Let's use the recursive lemma: since p holds at exk (index 0), and transition holds,
                // and next holds everywhere, and q never holds... contradiction
                // Prove by contradiction: assume forall i, !q at exk.suffix(i)
                // Then by always_p_or_eventually_q_rec with i = some witness, p holds at all
                // Actually we need to find the first index where p fails, then q holds at next
                // Use classical: either exists i, !p at exk.suffix(i), or forall i, p at exk.suffix(i)
                // The latter is always(p) at exk, contradiction
                // So exists i, !p at exk.suffix(i)
                // Let's prove eventually(q) by strong induction on the first failure index
                // Simpler: assume !eventually(q) at exk, derive contradiction
                // !eventually(q) at exk means forall i, !q at exk.suffix(i)
                // Then by always_p_or_eventually_q_rec, p holds at all suffixes => always(p) at exk, contradiction
                // But we need to instantiate the rec lemma properly
                // The rec lemma requires: forall idx, p && next ==> p at idx+1 || q at idx+1
                // We have: (p.and(next).implies(later(p).or(later(q)))).satisfied_by(exk.suffix(idx))
                // which unfolds to: (p && next) at exk.suffix(idx) ==> (later(p) or later(q)) at exk.suffix(idx)
                // later(p) at exk.suffix(idx) means p at exk.suffix(idx).suffix(1) = exk.suffix(idx+1)
                // We need to relate exk.suffix(idx).suffix(1) with exk.suffix(idx+1)
                // exk = ex.suffix(k), exk.suffix(idx) = ex.suffix(k+idx)
                // exk.suffix(idx).suffix(1) = ex.suffix(k+idx).suffix(1) = ex.suffix(k+idx+1) = exk.suffix(idx+1)
                // This needs execution_equality
                assert forall |idx: nat| p.satisfied_by(exk.suffix(idx)) && next.satisfied_by(exk.suffix(idx)) 
                    ==> p.satisfied_by(exk.suffix(idx + 1)) || q.satisfied_by(exk.suffix(idx + 1)) by {
                    let s = exk.suffix(idx);
                    // (p.and(next).implies(later(p).or(later(q)))).satisfied_by(s)
                    // From always_unfold at exk
                    assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(s));
                    // Unfold implies
                    assert(p.and(next).satisfied_by(s) ==> later(p).or(later(q)).satisfied_by(s));
                    if p.satisfied_by(s) && next.satisfied_by(s) {
                        assert(p.and(next).satisfied_by(s));
                        assert(later(p).or(later(q)).satisfied_by(s));
                        if later(p).satisfied_by(s) {
                            // later(p) at s means p at s.suffix(1)
                            // s.suffix(1) = exk.suffix(idx).suffix(1) = ex.suffix(k+idx).suffix(1) = ex.suffix(k+idx+1)
                            // exk.suffix(idx+1) = ex.suffix(k+idx+1)
                            // Need execution_equality
                            let s1 = s.suffix(1);
                            let t1 = exk.suffix(idx + 1);
                            assert forall |j: nat| #[trigger] (s1.nat_to_state)(j) == (t1.nat_to_state)(j) by {
                                // s1.nat_to_state(j) = s.nat_to_state(j+1) = exk.nat_to_state(idx + (j+1))
                                // t1.nat_to_state(j) = exk.nat_to_state((idx+1) + j)
                                // Both equal exk.nat_to_state(idx + j + 1)
                                assert((s1.nat_to_state)(j) == (s.nat_to_state)(j + 1));
                                assert((s.nat_to_state)(j + 1) == (exk.nat_to_state)(idx + (j + 1)));
                                assert((t1.nat_to_state)(j) == (exk.nat_to_state)((idx + 1) + j));
                                assert(idx + (j + 1) == (idx + 1) + j);
                            }
                            execution_equality(s1, t1);
                            assert(p.satisfied_by(t1));
                        } else {
                            let s1 = s.suffix(1);
                            let t1 = exk.suffix(idx + 1);
                            assert forall |j: nat| #[trigger] (s1.nat_to_state)(j) == (t1.nat_to_state)(j) by {
                                assert((s1.nat_to_state)(j) == (s.nat_to_state)(j + 1));
                                assert((s.nat_to_state)(j + 1) == (exk.nat_to_state)(idx + (j + 1)));
                                assert((t1.nat_to_state)(j) == (exk.nat_to_state)((idx + 1) + j));
                                assert(idx + (j + 1) == (idx + 1) + j);
                            }
                            execution_equality(s1, t1);
                            assert(q.satisfied_by(t1));
                        }
                    }
                };
                // Now apply rec lemma with i = 0 to get p at exk.suffix(0) = exk
                // Actually we need forall idx, !q at exk.suffix(idx) to apply rec
                // Let's do proof by contradiction
                if !eventually(q).satisfied_by(exk) {
                    // !exists i, q at exk.suffix(i) => forall i, !q at exk.suffix(i)
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] exk.suffix(idx)) by {
                        if q.satisfied_by(exk.suffix(idx)) {
                            assert(eventually(q).satisfied_by(exk));
                        }
                    };
                    // Apply rec with i = 0
                    always_p_or_eventually_q_rec(exk, next, p, q, 0);
                    // rec ensures p at exk.suffix(0) = exk, which we already have
                    // Hmm, we need to get always(p) at exk
                    // Actually rec gives p at any suffix i. Let's use it for all i
                    assert forall |i: nat| p.satisfied_by(#[trigger] exk.suffix(i)) by {
                        always_p_or_eventually_q_rec(exk, next, p, q, i);
                    };
                    // So always(p) at exk
                    assert(always(p).satisfied_by(exk));
                }
            }
        }
    };
}

}
