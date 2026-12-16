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
    assert forall |i: nat| #[trigger] (p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            // Show: always(p).or(eventually(q)).satisfied_by(ex.suffix(i))
            // i.e. always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i))
            //
            // Suppose not eventually(q) at ex.suffix(i). Then show always(p) at ex.suffix(i).
            if !eventually(q).satisfied_by(ex.suffix(i)) {
                // not(eventually(q)).satisfied_by(ex.suffix(i))
                // From definition of eventually: exists j. q.satisfied_by(ex.suffix(i).suffix(j))
                // We need: forall j. !q.satisfied_by(ex.suffix(i).suffix(j))
                // Note ex.suffix(i).suffix(j) == ex.suffix(i+j) extensionally.
                assert forall |j: nat| !q.satisfied_by(#[trigger] ex.suffix(i + j)) by {
                    // ex.suffix(i).suffix(j).nat_to_state == ex.suffix(i+j).nat_to_state
                    assert forall |k: nat| #[trigger] ((ex.suffix(i).suffix(j)).nat_to_state)(k) == (ex.suffix(i + j).nat_to_state)(k) by {
                        assert((ex.suffix(i).suffix(j)).nat_to_state(k) == (ex.suffix(i).nat_to_state)(k + j));
                        assert((ex.suffix(i).nat_to_state)(k + j) == (ex.nat_to_state)((k + j) + i));
                        assert((ex.suffix(i + j).nat_to_state)(k) == (ex.nat_to_state)(k + (i + j)));
                    };
                    execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
                    if q.satisfied_by(ex.suffix(i + j)) {
                        assert(q.satisfied_by(ex.suffix(i).suffix(j)));
                        assert(eventually(q).satisfied_by(ex.suffix(i)));
                    }
                };
                // Now show always(p).satisfied_by(ex.suffix(i))
                // i.e. forall m. p.satisfied_by(ex.suffix(i).suffix(m))
                // Equivalently forall m. p.satisfied_by(ex.suffix(i+m))
                assert forall |m: nat| #[trigger] p.satisfied_by(ex.suffix(i + m)) by {
                    // Use always_p_or_eventually_q_rec on ex.suffix(i) with next, p, q, and index m
                    // Need premises at ex.suffix(i):
                    // 1. forall idx. p.satisfied_by(ex.suffix(i).suffix(idx)) && next.satisfied_by(ex.suffix(i).suffix(idx))
                    //      ==> p.satisfied_by(ex.suffix(i).suffix(idx+1)) || q.satisfied_by(ex.suffix(i).suffix(idx+1))
                    // 2. forall idx. next.satisfied_by(ex.suffix(i).suffix(idx))
                    // 3. forall idx. !q.satisfied_by(ex.suffix(i).suffix(idx))
                    // 4. p.satisfied_by(ex.suffix(i))
                    //
                    // First, establish the step premise from the always(p.and(next).implies(later(p).or(later(q)))) at ex.
                    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                    assert forall |idx: nat| p.satisfied_by(ex.suffix(i).suffix(idx)) && next.satisfied_by(ex.suffix(i).suffix(idx))
                        ==> p.satisfied_by(ex.suffix(i).suffix(idx + 1)) || q.satisfied_by(ex.suffix(i).suffix(idx + 1)) by {
                        // ex.suffix(i).suffix(idx) == ex.suffix(i+idx)
                        assert forall |k: nat| #[trigger] ((ex.suffix(i).suffix(idx)).nat_to_state)(k) == (ex.suffix(i + idx).nat_to_state)(k) by {
                            assert((ex.suffix(i).suffix(idx)).nat_to_state(k) == (ex.suffix(i).nat_to_state)(k + idx));
                            assert((ex.suffix(i).nat_to_state)(k + idx) == (ex.nat_to_state)((k + idx) + i));
                            assert((ex.suffix(i + idx).nat_to_state)(k) == (ex.nat_to_state)(k + (i + idx)));
                        };
                        execution_equality(ex.suffix(i).suffix(idx), ex.suffix(i + idx));
                        assert forall |k: nat| #[trigger] ((ex.suffix(i).suffix(idx + 1)).nat_to_state)(k) == (ex.suffix(i + idx + 1).nat_to_state)(k) by {
                            assert((ex.suffix(i).suffix(idx + 1)).nat_to_state(k) == (ex.suffix(i).nat_to_state)(k + (idx + 1)));
                            assert((ex.suffix(i).nat_to_state)(k + (idx + 1)) == (ex.nat_to_state)((k + (idx + 1)) + i));
                            assert((ex.suffix(i + idx + 1).nat_to_state)(k) == (ex.nat_to_state)(k + (i + idx + 1)));
                        };
                        execution_equality(ex.suffix(i).suffix(idx + 1), ex.suffix(i + idx + 1));
                        // From always_unfold: (p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i+idx))
                        assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i + idx)));
                        // Unfold implies: p.and(next).satisfied_by(ex.suffix(i+idx)) ==> (later(p).or(later(q))).satisfied_by(ex.suffix(i+idx))
                        assert(p.and(next).satisfied_by(ex.suffix(i + idx)));
                        implies_apply(ex.suffix(i + idx), p.and(next), later(p).or(later(q)));
                        assert((later(p).or(later(q))).satisfied_by(ex.suffix(i + idx)));
                        // Unfold or
                        if later(p).satisfied_by(ex.suffix(i + idx)) {
                            later_unfold(ex.suffix(i + idx), p);
                            assert(p.satisfied_by((ex.suffix(i + idx)).suffix(1)));
                            // (ex.suffix(i+idx)).suffix(1) == ex.suffix(i+idx+1) == ex.suffix(i).suffix(idx+1)
                            assert forall |k: nat| #[trigger] (((ex.suffix(i + idx)).suffix(1)).nat_to_state)(k) == ((ex.suffix(i).suffix(idx + 1)).nat_to_state)(k) by {
                                assert(((ex.suffix(i + idx)).suffix(1)).nat_to_state(k) == (ex.suffix(i + idx).nat_to_state)(k + 1));
                                assert((ex.suffix(i + idx).nat_to_state)(k + 1) == (ex.nat_to_state)((k + 1) + (i + idx)));
                                assert(((ex.suffix(i).suffix(idx + 1)).nat_to_state)(k) == (ex.suffix(i).nat_to_state)(k + (idx + 1)));
                                assert((ex.suffix(i).nat_to_state)(k + (idx + 1)) == (ex.nat_to_state)((k + (idx + 1)) + i));
                            };
                            execution_equality((ex.suffix(i + idx)).suffix(1), ex.suffix(i).suffix(idx + 1));
                            assert(p.satisfied_by(ex.suffix(i).suffix(idx + 1)));
                        } else {
                            assert(later(q).satisfied_by(ex.suffix(i + idx)));
                            later_unfold(ex.suffix(i + idx), q);
                            assert(q.satisfied_by((ex.suffix(i + idx)).suffix(1)));
                            assert forall |k: nat| #[trigger] (((ex.suffix(i + idx)).suffix(1)).nat_to_state)(k) == ((ex.suffix(i).suffix(idx + 1)).nat_to_state)(k) by {
                                assert(((ex.suffix(i + idx)).suffix(1)).nat_to_state(k) == (ex.suffix(i + idx).nat_to_state)(k + 1));
                                assert((ex.suffix(i + idx).nat_to_state)(k + 1) == (ex.nat_to_state)((k + 1) + (i + idx)));
                                assert(((ex.suffix(i).suffix(idx + 1)).nat_to_state)(k) == (ex.suffix(i).nat_to_state)(k + (idx + 1)));
                                assert((ex.suffix(i).nat_to_state)(k + (idx + 1)) == (ex.nat_to_state)((k + (idx + 1)) + i));
                            };
                            execution_equality((ex.suffix(i + idx)).suffix(1), ex.suffix(i).suffix(idx + 1));
                            assert(q.satisfied_by(ex.suffix(i).suffix(idx + 1)));
                        }
                    };
                    // 2. next at every suffix of ex.suffix(i)
                    always_unfold(ex, next);
                    assert forall |idx: nat| next.satisfied_by(#[trigger] ex.suffix(i).suffix(idx)) by {
                        assert forall |k: nat| #[trigger] ((ex.suffix(i).suffix(idx)).nat_to_state)(k) == (ex.suffix(i + idx).nat_to_state)(k) by {
                            assert((ex.suffix(i).suffix(idx)).nat_to_state(k) == (ex.suffix(i).nat_to_state)(k + idx));
                            assert((ex.suffix(i).nat_to_state)(k + idx) == (ex.nat_to_state)((k + idx) + i));
                            assert((ex.suffix(i + idx).nat_to_state)(k) == (ex.nat_to_state)(k + (i + idx)));
                        };
                        execution_equality(ex.suffix(i).suffix(idx), ex.suffix(i + idx));
                        assert(next.satisfied_by(ex.suffix(i + idx)));
                    };
                    // 3. !q at every suffix of ex.suffix(i)
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] ex.suffix(i).suffix(idx)) by {
                        assert forall |k: nat| #[trigger] ((ex.suffix(i).suffix(idx)).nat_to_state)(k) == (ex.suffix(i + idx).nat_to_state)(k) by {
                            assert((ex.suffix(i).suffix(idx)).nat_to_state(k) == (ex.suffix(i).nat_to_state)(k + idx));
                            assert((ex.suffix(i).nat_to_state)(k + idx) == (ex.nat_to_state)((k + idx) + i));
                            assert((ex.suffix(i + idx).nat_to_state)(k) == (ex.nat_to_state)(k + (i + idx)));
                        };
                        execution_equality(ex.suffix(i).suffix(idx), ex.suffix(i + idx));
                        assert(!q.satisfied_by(ex.suffix(i + idx)));
                    };
                    // 4. p at ex.suffix(i) - already assumed
                    always_p_or_eventually_q_rec(ex.suffix(i), next, p, q, m);
                    assert(p.satisfied_by((ex.suffix(i)).suffix(m)));
                    assert forall |k: nat| #[trigger] (((ex.suffix(i)).suffix(m)).nat_to_state)(k) == ((ex.suffix(i + m)).nat_to_state)(k) by {
                        assert(((ex.suffix(i)).suffix(m)).nat_to_state(k) == (ex.suffix(i).nat_to_state)(k + m));
                        assert((ex.suffix(i).nat_to_state)(k + m) == (ex.nat_to_state)((k + m) + i));
                        assert((ex.suffix(i + m).nat_to_state)(k) == (ex.nat_to_state)(k + (i + m)));
                    };
                    execution_equality((ex.suffix(i)).suffix(m), ex.suffix(i + m));
                    assert(p.satisfied_by(ex.suffix(i + m)));
                };
                // Conclude always(p).satisfied_by(ex.suffix(i))
                assert forall |m: nat| p.satisfied_by(#[trigger] ex.suffix(i).suffix(m)) by {
                    assert forall |k: nat| #[trigger] ((ex.suffix(i).suffix(m)).nat_to_state)(k) == (ex.suffix(i + m).nat_to_state)(k) by {
                        assert((ex.suffix(i).suffix(m)).nat_to_state(k) == (ex.suffix(i).nat_to_state)(k + m));
                        assert((ex.suffix(i).nat_to_state)(k + m) == (ex.nat_to_state)((k + m) + i));
                        assert((ex.suffix(i + m).nat_to_state)(k) == (ex.nat_to_state)(k + (i + m)));
                    };
                    execution_equality(ex.suffix(i).suffix(m), ex.suffix(i + m));
                    assert(p.satisfied_by(ex.suffix(i + m)));
                };
                assert(always(p).satisfied_by(ex.suffix(i)));
                assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
            } else {
                assert(eventually(q).satisfied_by(ex.suffix(i)));
                assert((always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
            }
        }
    };
}

}
