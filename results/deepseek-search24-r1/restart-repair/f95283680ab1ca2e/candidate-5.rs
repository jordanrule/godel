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

    assert forall |k: nat| #[trigger] (p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(k)) by {
        if p.satisfied_by(ex.suffix(k)) {
            let exk = ex.suffix(k);
            always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
            always_unfold(ex, next);
            if exists |i: nat| #[trigger] q.satisfied_by(ex.suffix(k + i)) {
                assert(eventually(q).satisfied_by(exk)) by {
                    let i: nat = choose |i: nat| #[trigger] q.satisfied_by(ex.suffix(k + i));
                    assert(q.satisfied_by(exk.suffix(i)));
                    execution_equality(exk.suffix(i), ex.suffix(k + i));
                }
                assert((always(p).or(eventually(q))).satisfied_by(exk));
            } else {
                assert forall |i: nat| #[trigger] p.satisfied_by(exk.suffix(i)) by {
                    assert(p.satisfied_by(ex.suffix(k + i))) by {
                        assert forall |idx: nat|
                            p.satisfied_by(exk.suffix(idx)) && next.satisfied_by(exk.suffix(idx))
                            implies p.satisfied_by(exk.suffix(idx + 1)) || q.satisfied_by(exk.suffix(idx + 1))
                        by {
                            execution_equality(exk.suffix(idx), ex.suffix(k + idx));
                            execution_equality(exk.suffix(idx + 1), ex.suffix(k + idx + 1));
                            let pr = p.and(next).implies(later(p).or(later(q)));
                            assert(pr.satisfied_by(ex.suffix(k + idx)));
                            assert(p.and(next).satisfied_by(ex.suffix(k + idx)));
                            implies_apply(ex.suffix(k + idx), p.and(next), later(p).or(later(q)));
                            if later(p).satisfied_by(ex.suffix(k + idx)) {
                                later_unfold(ex.suffix(k + idx), p);
                                execution_equality(ex.suffix(k + idx).suffix(1), ex.suffix(k + idx + 1));
                                assert(p.satisfied_by(ex.suffix(k + idx + 1)));
                            } else {
                                later_unfold(ex.suffix(k + idx), q);
                                execution_equality(ex.suffix(k + idx).suffix(1), ex.suffix(k + idx + 1));
                                assert(q.satisfied_by(ex.suffix(k + idx + 1)));
                            }
                        }
                        assert forall |idx: nat| next.satisfied_by(#[trigger] exk.suffix(idx)) by {
                            execution_equality(exk.suffix(idx), ex.suffix(k + idx));
                            always_unfold(ex, next);
                        }
                        assert forall |idx: nat| !q.satisfied_by(#[trigger] exk.suffix(idx)) by {
                            execution_equality(exk.suffix(idx), ex.suffix(k + idx));
                        }
                        always_p_or_eventually_q_rec(exk, next, p, q, i);
                    }
                    execution_equality(exk.suffix(i), ex.suffix(k + i));
                }
                assert(always(p).satisfied_by(exk));
                assert((always(p).or(eventually(q))).satisfied_by(exk));
            }
        }
    };

}

}
