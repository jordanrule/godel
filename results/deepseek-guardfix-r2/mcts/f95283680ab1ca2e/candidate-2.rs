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

    assert forall |i: nat| #[trigger] p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)) by {
        assert(p.implies(always(p).or(eventually(q))).satisfied_by(ex.suffix(i)));
        if p.satisfied_by(ex.suffix(i)) {
            assert(always(p).or(eventually(q)).satisfied_by(ex.suffix(i)));
            let ex_i = ex.suffix(i);
            assert forall |idx: nat| #[trigger] p.satisfied_by(ex_i.suffix(idx)) && next.satisfied_by(ex_i.suffix(idx)) ==> p.satisfied_by(ex_i.suffix(idx + 1)) || q.satisfied_by(ex_i.suffix(idx + 1)) by {
                let j = i + idx;
                assert(ex.suffix(j) == ex_i.suffix(idx)) by {
                    execution_equality(ex.suffix(j), ex_i.suffix(idx));
                    assert forall |m: nat| #[trigger] (ex.suffix(j).nat_to_state)(m) == (ex_i.suffix(idx).nat_to_state)(m) by {
                        assert((ex.suffix(j).nat_to_state)(m) == (ex.nat_to_state)(m + j));
                        assert((ex_i.suffix(idx).nat_to_state)(m) == (ex.nat_to_state)(m + idx + i));
                        assert(m + j == m + idx + i);
                    };
                };
                assert(ex.suffix(j + 1) == ex_i.suffix(idx + 1)) by {
                    execution_equality(ex.suffix(j + 1), ex_i.suffix(idx + 1));
                    assert forall |m: nat| #[trigger] (ex.suffix(j + 1).nat_to_state)(m) == (ex_i.suffix(idx + 1).nat_to_state)(m) by {
                        assert((ex.suffix(j + 1).nat_to_state)(m) == (ex.nat_to_state)(m + j + 1));
                        assert((ex_i.suffix(idx + 1).nat_to_state)(m) == (ex.nat_to_state)(m + idx + 1 + i));
                        assert(m + j + 1 == m + idx + 1 + i);
                    };
                };
                assert(always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex.suffix(j)));
                always_unfold(ex.suffix(j), p.and(next).implies(later(p).or(later(q))));
                assert(p.and(next).implies(later(p).or(later(q))).satisfied_by(ex.suffix(j)));
                assert(p.and(next).satisfied_by(ex.suffix(j)));
                implies_apply(ex.suffix(j), p.and(next), later(p).or(later(q)));
                assert(later(p).or(later(q)).satisfied_by(ex.suffix(j)));
                if later(p).satisfied_by(ex.suffix(j)) {
                    later_unfold(ex.suffix(j), p);
                    assert(p.satisfied_by(ex.suffix(j + 1)));
                } else {
                    later_unfold(ex.suffix(j), q);
                    assert(q.satisfied_by(ex.suffix(j + 1)));
                }
            };
            assert forall |idx: nat| next.satisfied_by(#[trigger] ex_i.suffix(idx)) by {
                let j = i + idx;
                assert(ex.suffix(j) == ex_i.suffix(idx)) by {
                    execution_equality(ex.suffix(j), ex_i.suffix(idx));
                    assert forall |m: nat| #[trigger] (ex.suffix(j).nat_to_state)(m) == (ex_i.suffix(idx).nat_to_state)(m) by {
                        assert((ex.suffix(j).nat_to_state)(m) == (ex.nat_to_state)(m + j));
                        assert((ex_i.suffix(idx).nat_to_state)(m) == (ex.nat_to_state)(m + idx + i));
                        assert(m + j == m + idx + i);
                    };
                };
                assert(always(next).satisfied_by(ex.suffix(j)));
                always_unfold(ex.suffix(j), next);
                assert(next.satisfied_by(ex.suffix(j)));
            };
            if exists |k: nat| !p.satisfied_by(ex_i.suffix(k)) {
                let k: nat = choose |k: nat| !p.satisfied_by(ex_i.suffix(k));
                if !eventually(q).satisfied_by(ex_i) {
                    assert forall |idx: nat| !q.satisfied_by(#[trigger] ex_i.suffix(idx)) by {
                        assert(not(eventually(q)).satisfied_by(ex_i));
                        not_eventually_unfold(ex_i, q);
                    };
                    assert(p.satisfied_by(ex_i));
                    always_p_or_eventually_q_rec(ex_i, next, p, q, k);
                    assert(p.satisfied_by(ex_i.suffix(k)));
                    assert(ex_i.suffix(k) == ex.suffix(i + k)) by {
                        execution_equality(ex_i.suffix(k), ex.suffix(i + k));
                        assert forall |m: nat| #[trigger] (ex_i.suffix(k).nat_to_state)(m) == (ex.suffix(i + k).nat_to_state)(m) by {
                            assert((ex_i.suffix(k).nat_to_state)(m) == (ex.nat_to_state)(m + k + i));
                            assert((ex.suffix(i + k).nat_to_state)(m) == (ex.nat_to_state)(m + i + k));
                            assert(m + k + i == m + i + k);
                        };
                    };
                    assert(p.satisfied_by(ex.suffix(i + k)));
                    assert(!p.satisfied_by(ex.suffix(i + k)));
                    assert(false);
                }
                assert(eventually(q).satisfied_by(ex_i));
            } else {
                assert forall |idx: nat| p.satisfied_by(#[trigger] ex_i.suffix(idx)) by {
                    assert(!(!p.satisfied_by(ex_i.suffix(idx))));
                };
                assert(always(p).satisfied_by(ex_i));
            }
        }
    };
    always_unfold(ex, p.implies(always(p).or(eventually(q))));

}

}
