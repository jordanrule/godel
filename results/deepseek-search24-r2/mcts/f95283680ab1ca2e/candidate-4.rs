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
    assert forall |i: nat, j: nat| ex.suffix(i).suffix(j) == ex.suffix(i + j) by {
        let ex1 = ex.suffix(i).suffix(j);
        let ex2 = ex.suffix(i + j);
        assert forall |k: nat| #[trigger] (ex1.nat_to_state)(k) == (ex2.nat_to_state)(k) by {
            assert((ex1.nat_to_state)(k) == (ex.suffix(i).nat_to_state)(k + j));
            assert((ex.suffix(i).nat_to_state)(k + j) == (ex.nat_to_state)((k + j) + i));
            assert((ex2.nat_to_state)(k) == (ex.nat_to_state)(k + (i + j)));
            assert((k + j) + i == k + (i + j));
        }
        execution_equality(ex1, ex2);
    }

    assert forall |i: nat| #[trigger] p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        let exi = ex.suffix(i);
        always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
        assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(exi));
        always_unfold(ex, next);
        assert(always(next).satisfied_by(exi));

        if p.satisfied_by(exi) {
            assert forall |idx: nat| p.satisfied_by(exi.suffix(idx)) && next.satisfied_by(exi.suffix(idx)) ==> p.satisfied_by(exi.suffix(idx + 1)) || q.satisfied_by(exi.suffix(idx + 1)) by {
                let exidx = exi.suffix(idx);
                assert(exidx == ex.suffix(i + idx));
                always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
                assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(exidx));
                if p.satisfied_by(exidx) && next.satisfied_by(exidx) {
                    implies_apply(exidx, p.and(next), later(p).or(later(q)));
                    assert((p.and(next)).satisfied_by(exidx));
                    assert((later(p).or(later(q))).satisfied_by(exidx));
                    if later(p).satisfied_by(exidx) {
                        later_unfold(exidx, p);
                        assert(p.satisfied_by(exidx.suffix(1)));
                        assert(exidx.suffix(1) == exi.suffix(idx + 1));
                    } else {
                        assert(later(q).satisfied_by(exidx));
                        later_unfold(exidx, q);
                        assert(q.satisfied_by(exidx.suffix(1)));
                        assert(exidx.suffix(1) == exi.suffix(idx + 1));
                    }
                }
            }
            assert forall |idx: nat| next.satisfied_by(#[trigger] exi.suffix(idx)) by {
                assert(exi.suffix(idx) == ex.suffix(i + idx));
                always_unfold(ex, next);
            }
            if !exists |k: nat| #[trigger] q.satisfied_by(exi.suffix(k)) {
                assert forall |idx: nat| !q.satisfied_by(#[trigger] exi.suffix(idx)) by {
                    assert(exi.suffix(idx) == ex.suffix(i + idx));
                }
                assert forall |k: nat| p.satisfied_by(#[trigger] exi.suffix(k)) by {
                    assert forall |k: nat| p.satisfied_by(#[trigger] exi.suffix(k)) by {
                        always_p_or_eventually_q_rec(exi, next, p, q, k);
                    }
                }
                assert(always(p).satisfied_by(exi));
                assert(always(p).satisfied_by(exi) || eventually(q).satisfied_by(exi));
            } else {
                let k: nat = choose |k: nat| #[trigger] q.satisfied_by(exi.suffix(k));
                assert(q.satisfied_by(exi.suffix(k)));
                assert(eventually(q).satisfied_by(exi));
                assert(always(p).satisfied_by(exi) || eventually(q).satisfied_by(exi));
            }
        }
    }
}

}
