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
    assert forall |i: nat| p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            if always(p).satisfied_by(ex.suffix(i)) {
                assert(always(p).or(eventually(q)).satisfied_by(ex.suffix(i)));
            } else {
                assert(!always(p).satisfied_by(ex.suffix(i)));
                assert(!forall |j: nat| p.satisfied_by(#[trigger] ex.suffix(i).suffix(j)));
                assert(exists |j: nat| !p.satisfied_by(ex.suffix(i).suffix(j)));
                let j: nat = choose |j: nat| !p.satisfied_by(ex.suffix(i).suffix(j));
                assert(!p.satisfied_by(ex.suffix(i).suffix(j)));

                assert forall |k: nat| k < j implies p.satisfied_by(ex.suffix(i).suffix(k)) by {
                    if k < j {
                        assert(p.satisfied_by(ex.suffix(i).suffix(k)));
                    }
                };

                assert(always(p).satisfied_by(ex.suffix(i + j)) ==> false) by {
                    if always(p).satisfied_by(ex.suffix(i + j)) {
                        always_unfold(ex.suffix(i + j), p);
                        assert(p.satisfied_by(ex.suffix(i + j).suffix(0)));
                        assert(ex.suffix(i + j).suffix(0) == ex.suffix(i).suffix(j));
                        assert(p.satisfied_by(ex.suffix(i).suffix(j)));
                        assert(false);
                    }
                };

                assert(forall |idx: nat| p.satisfied_by(ex.suffix(i + idx)) && next.satisfied_by(ex.suffix(i + idx)) ==> p.satisfied_by(ex.suffix(i + idx + 1)) || q.satisfied_by(ex.suffix(i + idx + 1))) by {
                    assert forall |idx: nat| p.satisfied_by(ex.suffix(i + idx)) && next.satisfied_by(ex.suffix(i + idx)) implies p.satisfied_by(ex.suffix(i + idx + 1)) || q.satisfied_by(ex.suffix(i + idx + 1)) by {
                        always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                        assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(i + idx)));
                        assert(p.and(next).satisfied_by(ex.suffix(i + idx)));
                        implies_apply(ex.suffix(i + idx), p.and(next), later(p).or(later(q)));
                        assert(later(p).or(later(q)).satisfied_by(ex.suffix(i + idx)));
                        if later(p).satisfied_by(ex.suffix(i + idx)) {
                            later_unfold(ex.suffix(i + idx), p);
                            assert(p.satisfied_by(ex.suffix(i + idx).suffix(1)));
                            assert(ex.suffix(i + idx).suffix(1) == ex.suffix(i + idx + 1));
                            assert(p.satisfied_by(ex.suffix(i + idx + 1)));
                        } else {
                            later_unfold(ex.suffix(i + idx), q);
                            assert(q.satisfied_by(ex.suffix(i + idx).suffix(1)));
                            assert(ex.suffix(i + idx).suffix(1) == ex.suffix(i + idx + 1));
                            assert(q.satisfied_by(ex.suffix(i + idx + 1)));
                        }
                    };
                };

                assert(forall |idx: nat| next.satisfied_by(#[trigger] ex.suffix(i + idx))) by {
                    assert forall |idx: nat| next.satisfied_by(#[trigger] ex.suffix(i + idx)) by {
                        always_unfold(ex, next);
                        assert(next.satisfied_by(ex.suffix(i + idx)));
                    };
                };

                assert(forall |idx: nat| !q.satisfied_by(#[trigger] ex.suffix(i + idx))) by {
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] ex.suffix(i + idx)) by {
                        if q.satisfied_by(ex.suffix(i + idx)) {
                            assert(eventually(q).satisfied_by(ex.suffix(i)));
                            assert(always(p).or(eventually(q)).satisfied_by(ex.suffix(i)));
                        }
                    };
                };

                // Show that q must occur before j: prove by induction that p holds at all suffixes < j.
                // We prove: for all k <= j, p.satisfied_by(ex.suffix(i + k)) ==> k < j.
                // Actually we use the recurrence: if p holds at k and !q at k+1, then p holds at k+1.
                // By induction, p holds at all k <= j, contradicting !p at j.
                assert(forall |k: nat| k <= j ==> p.satisfied_by(ex.suffix(i + k))) by {
                    assert forall |k: nat| k <= j implies p.satisfied_by(ex.suffix(i + k)) by {
                        if k == 0 {
                            assert(p.satisfied_by(ex.suffix(i + 0)));
                        } else {
                            assert(k - 1 < j);
                            assert(p.satisfied_by(ex.suffix(i + (k - 1))));
                            assert(next.satisfied_by(ex.suffix(i + (k - 1))));
                            assert(p.satisfied_by(ex.suffix(i + (k - 1) + 1)) || q.satisfied_by(ex.suffix(i + (k - 1) + 1)));
                            assert(!q.satisfied_by(ex.suffix(i + (k - 1) + 1)));
                            assert(p.satisfied_by(ex.suffix(i + (k - 1) + 1)));
                            assert(i + (k - 1) + 1 == i + k);
                        }
                    };
                };
                assert(p.satisfied_by(ex.suffix(i + j)));
                assert(false);
            }
        }
    };
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));
}

}
