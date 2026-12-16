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

    assert forall |i: nat| p.satisfied_by(ex.suffix(i)) implies always(p).or(eventually(q)).satisfied_by(ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            if always(p).satisfied_by(ex.suffix(i)) {
            } else {
                // Not always p from i: there exists some k where !p at suffix(i+k)
                // We prove eventually(q) from suffix(i) by induction on the first failure.
                assert(!always(p).satisfied_by(ex.suffix(i)));
                // Unfold: not (forall k. p.satisfied_by(suffix(i).suffix(k)))
                // We use the recursive lemma to show p holds until some point, then q.
                // First, establish the transition property at ex.suffix(i).
                always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                always_unfold(ex, next);
                assert forall |idx: nat| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx))
                    implies p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)) by {
                    let exi = ex.suffix(idx);
                    assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(idx)));
                    assert(p.and(next).satisfied_by(ex.suffix(idx)));
                    implies_apply(ex.suffix(idx), p.and(next), later(p).or(later(q)));
                    assert(later(p).or(later(q)).satisfied_by(ex.suffix(idx)));
                    if later(p).satisfied_by(ex.suffix(idx)) {
                        later_unfold(ex.suffix(idx), p);
                        assert(p.satisfied_by(ex.suffix(idx).suffix(1)));
                        assert(ex.suffix(idx).suffix(1) == ex.suffix(idx + 1)) by {
                            execution_equality(ex.suffix(idx).suffix(1), ex.suffix(idx + 1));
                        }
                        assert(p.satisfied_by(ex.suffix(idx + 1)));
                    } else {
                        later_unfold(ex.suffix(idx), q);
                        assert(q.satisfied_by(ex.suffix(idx).suffix(1)));
                        assert(ex.suffix(idx).suffix(1) == ex.suffix(idx + 1)) by {
                            execution_equality(ex.suffix(idx).suffix(1), ex.suffix(idx + 1));
                        }
                        assert(q.satisfied_by(ex.suffix(idx + 1)));
                    }
                }
                // Now find the witness j where q holds, by contradiction using not_eventually.
                if !eventually(q).satisfied_by(ex.suffix(i)) {
                    not_eventually_unfold(ex.suffix(i), q);
                    // We have forall j. !q.satisfied_by((ex.suffix(i)).suffix(j))
                    // Use the recursive lemma to derive p at all suffixes from i, contradiction.
                    assert forall |idx: nat| next.satisfied_by(#[trigger] ex.suffix(idx)) by {
                        always_unfold(ex, next);
                        assert(next.satisfied_by(ex.suffix(idx)));
                    }
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] ex.suffix(idx)) by {
                        assert forall |j: nat| !q.satisfied_by((ex.suffix(i)).suffix(j)) by {
                            assert(!q.satisfied_by((ex.suffix(i)).suffix(j)));
                        }
                        // For idx < i we don't know; but recursive lemma only needs from i onward.
                        // We instead apply recursive lemma on ex.suffix(i) with p' = p, q' = q.
                    }
                    // Apply recursive lemma on ex.suffix(i) for all k, using the transition property
                    // shifted to ex.suffix(i).
                    assert forall |idx: nat| p.satisfied_by((ex.suffix(i)).suffix(idx)) && next.satisfied_by((ex.suffix(i)).suffix(idx))
                        implies p.satisfied_by((ex.suffix(i)).suffix(idx + 1)) || q.satisfied_by((ex.suffix(i)).suffix(idx + 1)) by {
                        assert((ex.suffix(i)).suffix(idx) == ex.suffix(i + idx)) by {
                            execution_equality((ex.suffix(i)).suffix(idx), ex.suffix(i + idx));
                        }
                        assert((ex.suffix(i)).suffix(idx + 1) == ex.suffix(i + idx + 1)) by {
                            execution_equality((ex.suffix(i)).suffix(idx + 1), ex.suffix(i + idx + 1));
                        }
                        assert(p.satisfied_by(ex.suffix(i + idx)) && next.satisfied_by(ex.suffix(i + idx)));
                        assert(p.satisfied_by(ex.suffix(i + idx + 1)) || q.satisfied_by(ex.suffix(i + idx + 1)));
                    }
                    assert forall |idx: nat| next.satisfied_by(#[trigger] (ex.suffix(i)).suffix(idx)) by {
                        assert((ex.suffix(i)).suffix(idx) == ex.suffix(i + idx)) by {
                            execution_equality((ex.suffix(i)).suffix(idx), ex.suffix(i + idx));
                        }
                        always_unfold(ex, next);
                        assert(next.satisfied_by(ex.suffix(i + idx)));
                    }
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] (ex.suffix(i)).suffix(idx)) by {
                        assert((ex.suffix(i)).suffix(idx) == ex.suffix(i + idx)) by {
                            execution_equality((ex.suffix(i)).suffix(idx), ex.suffix(i + idx));
                        }
                        assert(!q.satisfied_by((ex.suffix(i)).suffix(idx)));
                    }
                    // Now apply recursive lemma with i = 0 to get p at suffix(i).suffix(0)
                    // Actually we need a contradiction: use recursive lemma for arbitrary k.
                    // To derive contradiction, use the fact that not always p at suffix(i) means
                    // there exists k with !p at suffix(i).suffix(k). But recursive lemma gives p there.
                    // We need to extract that witness k from !always(p).
                    // !always(p).satisfied_by(ex.suffix(i)) means !forall k. p.satisfied_by(suffix(i).suffix(k))
                    // i.e. exists k. !p.satisfied_by(suffix(i).suffix(k)).
                    // We can prove by contradiction: assume p holds at all suffixes of suffix(i).
                    if forall |k: nat| p.satisfied_by((ex.suffix(i)).suffix(k)) {
                        assert(always(p).satisfied_by(ex.suffix(i)));
                    }
                    // So there exists k with !p at suffix(i).suffix(k).
                    // Use recursive lemma to show p holds at that k, contradiction.
                    // We need to pick the witness k. Since not always p, there is some k.
                    // Use choose.
                    let k: nat = choose |k: nat| !p.satisfied_by((ex.suffix(i)).suffix(k));
                    assert(!p.satisfied_by((ex.suffix(i)).suffix(k)));
                    always_p_or_eventually_q_rec(ex.suffix(i), next, p, q, k);
                    assert(p.satisfied_by((ex.suffix(i)).suffix(k)));
                    assert(false);
                }
                // Therefore eventually(q).satisfied_by(ex.suffix(i))
                assert(eventually(q).satisfied_by(ex.suffix(i)));
            }
        }
    };
    // Now conclude always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex)
    assert forall |i: nat| p.implies(always(p).or(eventually(q))).satisfied_by(#[trigger] ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            if always(p).satisfied_by(ex.suffix(i)) {
                assert(always(p).or(eventually(q)).satisfied_by(ex.suffix(i)));
            } else {
                // Same argument as above: eventually q
                always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                always_unfold(ex, next);
                assert forall |idx: nat| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx))
                    implies p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)) by {
                    assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(idx)));
                    assert(p.and(next).satisfied_by(ex.suffix(idx)));
                    implies_apply(ex.suffix(idx), p.and(next), later(p).or(later(q)));
                    if later(p).satisfied_by(ex.suffix(idx)) {
                        later_unfold(ex.suffix(idx), p);
                        assert(ex.suffix(idx).suffix(1) == ex.suffix(idx + 1)) by {
                            execution_equality(ex.suffix(idx).suffix(1), ex.suffix(idx + 1));
                        }
                        assert(p.satisfied_by(ex.suffix(idx + 1)));
                    } else {
                        later_unfold(ex.suffix(idx), q);
                        assert(ex.suffix(idx).suffix(1) == ex.suffix(idx + 1)) by {
                            execution_equality(ex.suffix(idx).suffix(1), ex.suffix(idx + 1));
                        }
                        assert(q.satisfied_by(ex.suffix(idx + 1)));
                    }
                }
                if !eventually(q).satisfied_by(ex.suffix(i)) {
                    not_eventually_unfold(ex.suffix(i), q);
                    assert forall |idx: nat| p.satisfied_by((ex.suffix(i)).suffix(idx)) && next.satisfied_by((ex.suffix(i)).suffix(idx))
                        implies p.satisfied_by((ex.suffix(i)).suffix(idx + 1)) || q.satisfied_by((ex.suffix(i)).suffix(idx + 1)) by {
                        assert((ex.suffix(i)).suffix(idx) == ex.suffix(i + idx)) by {
                            execution_equality((ex.suffix(i)).suffix(idx), ex.suffix(i + idx));
                        }
                        assert((ex.suffix(i)).suffix(idx + 1) == ex.suffix(i + idx + 1)) by {
                            execution_equality((ex.suffix(i)).suffix(idx + 1), ex.suffix(i + idx + 1));
                        }
                        assert(p.satisfied_by(ex.suffix(i + idx)) && next.satisfied_by(ex.suffix(i + idx)));
                        assert(p.satisfied_by(ex.suffix(i + idx + 1)) || q.satisfied_by(ex.suffix(i + idx + 1)));
                    }
                    assert forall |idx: nat| next.satisfied_by(#[trigger] (ex.suffix(i)).suffix(idx)) by {
                        assert((ex.suffix(i)).suffix(idx) == ex.suffix(i + idx)) by {
                            execution_equality((ex.suffix(i)).suffix(idx), ex.suffix(i + idx));
                        }
                        always_unfold(ex, next);
                        assert(next.satisfied_by(ex.suffix(i + idx)));
                    }
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] (ex.suffix(i)).suffix(idx)) by {
                        assert((ex.suffix(i)).suffix(idx) == ex.suffix(i + idx)) by {
                            execution_equality((ex.suffix(i)).suffix(idx), ex.suffix(i + idx));
                        }
                        assert(!q.satisfied_by((ex.suffix(i)).suffix(idx)));
                    }
                    let k: nat = choose |k: nat| !p.satisfied_by((ex.suffix(i)).suffix(k));
                    assert(!p.satisfied_by((ex.suffix(i)).suffix(k)));
                    always_p_or_eventually_q_rec(ex.suffix(i), next, p, q, k);
                    assert(p.satisfied_by((ex.suffix(i)).suffix(k)));
                    assert(false);
                }
                assert(eventually(q).satisfied_by(ex.suffix(i)));
                assert(always(p).or(eventually(q)).satisfied_by(ex.suffix(i)));
            }
        }
    };

}

}
