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


proof fn suffix_compose<T>(ex: Execution<T>, a: nat, b: nat)
    ensures
        ex.suffix(a).suffix(b) == ex.suffix(a + b),
{
    let exab = ex.suffix(a).suffix(b);
    let exsum = ex.suffix(a + b);
    assert forall |i: nat| #[trigger] (exab.nat_to_state)(i) == (exsum.nat_to_state)(i) by {
        assert((exab.nat_to_state)(i) == (ex.nat_to_state)(i + b + a));
        assert((exsum.nat_to_state)(i) == (ex.nat_to_state)(i + (a + b)));
        assert(i + b + a == i + (a + b));
    };
    execution_equality(exab, exsum);
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
    always_unfold(ex, next);
    assert forall |j: nat| p.satisfied_by(ex.suffix(j)) && next.satisfied_by(ex.suffix(j))
        implies p.satisfied_by(ex.suffix(j + 1)) || q.satisfied_by(ex.suffix(j + 1)) by {
        let exj = ex.suffix(j);
        suffix_compose(ex, j, 1);
        assert(exj.suffix(1) == ex.suffix(j + 1));
        assert((p.and(next)).satisfied_by(exj));
        assert((p.and(next).implies(later(p).or(later(q)))).satisfied_by(exj));
        implies_apply(exj, p.and(next), later(p).or(later(q)));
        assert((later(p).or(later(q))).satisfied_by(exj));
        if p.satisfied_by(ex.suffix(j + 1)) {
        } else {
            assert(!later(p).satisfied_by(exj));
            assert(later(q).satisfied_by(exj));
            later_unfold(exj, q);
            assert(q.satisfied_by(exj.suffix(1)));
            assert(q.satisfied_by(ex.suffix(j + 1)));
        }
    };
    assert forall |i: nat| (p.implies(always(p).or(eventually(q)))).satisfied_by(ex.suffix(i)) by {
        let exi = ex.suffix(i);
        if p.satisfied_by(exi) {
            assert forall |k: nat| p.satisfied_by(exi.suffix(k)) by {
                assert forall |idx: nat| !q.satisfied_by(#[trigger] exi.suffix(idx)) implies p.satisfied_by(exi.suffix(idx)) by {
                    if idx == 0 {
                        assert(p.satisfied_by(exi.suffix(0)));
                    } else {
                        assert(forall |m: nat| p.satisfied_by(exi.suffix(m)) && next.satisfied_by(exi.suffix(m))
                            ==> p.satisfied_by(exi.suffix(m + 1)) || q.satisfied_by(exi.suffix(m + 1))) by {
                            assert forall |m: nat| p.satisfied_by(exi.suffix(m)) && next.satisfied_by(exi.suffix(m))
                                implies p.satisfied_by(exi.suffix(m + 1)) || q.satisfied_by(exi.suffix(m + 1)) by {
                                assert(exi.suffix(m) == ex.suffix(i + m));
                                assert(exi.suffix(m + 1) == ex.suffix(i + m + 1));
                                assert(p.satisfied_by(ex.suffix(i + m)) && next.satisfied_by(ex.suffix(i + m))
                                    ==> p.satisfied_by(ex.suffix(i + m + 1)) || q.satisfied_by(ex.suffix(i + m + 1)));
                            };
                        };
                        assert(forall |m: nat| next.satisfied_by(#[trigger] exi.suffix(m))) by {
                            assert forall |m: nat| next.satisfied_by(exi.suffix(m)) by {
                                assert(exi.suffix(m) == ex.suffix(i + m));
                                assert(next.satisfied_by(ex.suffix(i + m)));
                            };
                        };
                        assert(forall |m: nat| !q.satisfied_by(#[trigger] exi.suffix(m))) by {
                            assert forall |m: nat| !q.satisfied_by(exi.suffix(m)) by {
                                assert(exi.suffix(m) == ex.suffix(i + m));
                                assert(!q.satisfied_by(ex.suffix(i + m)));
                            };
                        };
                        always_p_or_eventually_q_rec(exi, next, p, q, idx);
                    }
                };
                assert(p.satisfied_by(exi.suffix(k)));
            };
            assert(always(p).satisfied_by(exi));
            assert((always(p).or(eventually(q))).satisfied_by(exi));
        }
    };
}

}
