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

    let premises = always(p.and(next).implies(later(p).or(later(q))));
    let next_always = always(next);
    assert forall |j: nat| p.satisfied_by(ex.suffix(j)) implies always(p).or(eventually(q)).satisfied_by(ex.suffix(j)) by {
        if p.satisfied_by(ex.suffix(j)) {
            let exj = ex.suffix(j);
            assert(always(next).satisfied_by(exj)) by {
                always_propagate_forwards(ex, next, j);
            }
            assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(exj)) by {
                always_propagate_forwards(ex, p.and(next).implies(later(p).or(later(q))), j);
            }
            if !always(p).satisfied_by(exj) {
                assert(exists |k: nat| !p.satisfied_by(exj.suffix(k))) by {
                    if !(exists |k: nat| !p.satisfied_by(exj.suffix(k))) {
                        assert forall |k: nat| p.satisfied_by(#[trigger] exj.suffix(k)) by {
                            assert(!p.satisfied_by(exj.suffix(k)) ==> false);
                        }
                        assert(always(p).satisfied_by(exj));
                    }
                }
                let k = choose |k: nat| !p.satisfied_by(exj.suffix(k));
                assert(!p.satisfied_by(exj.suffix(k)));
                assert forall |idx: nat| p.satisfied_by(exj.suffix(idx)) && next.satisfied_by(exj.suffix(idx)) ==> p.satisfied_by(exj.suffix(idx + 1)) || q.satisfied_by(exj.suffix(idx + 1)) by {
                    let exi = exj.suffix(idx);
                    assert(exi == ex.suffix(j + idx)) by {
                        execution_equality(exi, ex.suffix(j + idx));
                        assert forall |m: nat| #[trigger] (exi.nat_to_state)(m) == (ex.suffix(j + idx).nat_to_state)(m) by {
                            assert((exi.nat_to_state)(m) == (ex.nat_to_state)(m + (j + idx)));
                            assert((ex.suffix(j + idx).nat_to_state)(m) == (ex.nat_to_state)(m + (j + idx)));
                        }
                    }
                    assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(j + idx))) by {
                        always_propagate_forwards(ex, p.and(next).implies(later(p).or(later(q))), j + idx);
                    }
                    if p.satisfied_by(exj.suffix(idx)) && next.satisfied_by(exj.suffix(idx)) {
                        implies_apply(ex.suffix(j + idx), p.and(next), later(p).or(later(q)));
                        assert(later(p).satisfied_by(ex.suffix(j + idx)) || later(q).satisfied_by(ex.suffix(j + idx)));
                        if later(p).satisfied_by(ex.suffix(j + idx)) {
                            later_unfold(ex.suffix(j + idx), p);
                            assert(p.satisfied_by(ex.suffix(j + idx).suffix(1)));
                            assert(ex.suffix(j + idx).suffix(1) == exj.suffix(idx + 1)) by {
                                execution_equality(ex.suffix(j + idx).suffix(1), exj.suffix(idx + 1));
                                assert forall |m: nat| #[trigger] (ex.suffix(j + idx).suffix(1).nat_to_state)(m) == (exj.suffix(idx + 1).nat_to_state)(m) by {
                                    assert((ex.suffix(j + idx).suffix(1).nat_to_state)(m) == (ex.nat_to_state)(m + 1 + (j + idx)));
                                    assert((exj.suffix(idx + 1).nat_to_state)(m) == (ex.nat_to_state)(m + (idx + 1) + j));
                                }
                            }
                            assert(p.satisfied_by(exj.suffix(idx + 1)));
                        } else {
                            later_unfold(ex.suffix(j + idx), q);
                            assert(q.satisfied_by(ex.suffix(j + idx).suffix(1)));
                            assert(ex.suffix(j + idx).suffix(1) == exj.suffix(idx + 1)) by {
                                execution_equality(ex.suffix(j + idx).suffix(1), exj.suffix(idx + 1));
                                assert forall |m: nat| #[trigger] (ex.suffix(j + idx).suffix(1).nat_to_state)(m) == (exj.suffix(idx + 1).nat_to_state)(m) by {
                                    assert((ex.suffix(j + idx).suffix(1).nat_to_state)(m) == (ex.nat_to_state)(m + 1 + (j + idx)));
                                    assert((exj.suffix(idx + 1).nat_to_state)(m) == (ex.nat_to_state)(m + (idx + 1) + j));
                                }
                            }
                            assert(q.satisfied_by(exj.suffix(idx + 1)));
                        }
                    }
                }
                assert forall |idx: nat| next.satisfied_by(#[trigger] exj.suffix(idx)) by {
                    assert(always(next).satisfied_by(exj));
                    always_unfold(exj, next);
                }
                if exists |idx: nat| q.satisfied_by(exj.suffix(idx)) {
                    let w = choose |w: nat| q.satisfied_by(exj.suffix(w));
                    assert(q.satisfied_by(exj.suffix(w)));
                    assert(eventually(q).satisfied_by(exj));
                    assert(always(p).or(eventually(q)).satisfied_by(exj));
                } else {
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] exj.suffix(idx)) by {
                        if q.satisfied_by(exj.suffix(idx)) {
                            assert(exists |i: nat| q.satisfied_by(exj.suffix(i))) by {
                                assert(q.satisfied_by(exj.suffix(idx)));
                            }
                            assert(false);
                        }
                    }
                    always_p_or_eventually_q_rec(exj, next, p, q, k);
                    assert(p.satisfied_by(exj.suffix(k)));
                    assert(!p.satisfied_by(exj.suffix(k)));
                    assert(false);
                    assert(always(p).or(eventually(q)).satisfied_by(exj));
                }
                assert(always(p).or(eventually(q)).satisfied_by(exj));
            }
            assert(always(p).or(eventually(q)).satisfied_by(exj));
        }
    }
    assert(always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex));

}

}
