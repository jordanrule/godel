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


proof fn suffix_compose<T>(ex: Execution<T>, i: nat, j: nat)
    ensures ex.suffix(i).suffix(j) == ex.suffix(i + j),
{
    assert forall |k: nat| #[trigger] (ex.suffix(i).suffix(j).nat_to_state)(k)
        == (ex.suffix(i + j).nat_to_state)(k) by {};
    execution_equality::<T>(ex.suffix(i).suffix(j), ex.suffix(i + j));
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    let hyp = p.and(next).implies(later(p).or(later(q)));
    assert forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i))
        implies always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)) by {
        let ei = ex.suffix(i);
        if p.satisfied_by(ei) {
            let has_q = exists |j: nat| j >= i && q.satisfied_by(ex.suffix(j));
            if has_q {
                let j = choose |j: nat| j >= i && q.satisfied_by(ex.suffix(j));
                suffix_compose(ex, i, (j - i) as nat);
                assert(q.satisfied_by(ei.suffix((j - i) as nat)));
                assert(eventually(q).satisfied_by(ei));
            } else {
                assert forall |jj: nat| jj >= i implies !q.satisfied_by(#[trigger] ex.suffix(jj)) by {};
                assert forall |idx: nat| !q.satisfied_by(#[trigger] ei.suffix(idx)) by {
                    suffix_compose(ex, i, idx);
                }
                always_propagate_forwards::<T>(ex, next, i);
                always_propagate_forwards::<T>(ex, hyp, i);
                always_unfold::<T>(ei, next);
                always_unfold::<T>(ei, hyp);
                assert forall |idx: nat| p.satisfied_by(#[trigger] ei.suffix(idx)) by {
                    assert forall |idx2: nat|
                        p.satisfied_by(ei.suffix(idx2)) && next.satisfied_by(ei.suffix(idx2))
                            ==> p.satisfied_by(ei.suffix(idx2 + 1)) || q.satisfied_by(ei.suffix(idx2 + 1)) by {
                        suffix_compose(ei, idx2, 1);
                        if p.satisfied_by(ei.suffix(idx2)) && next.satisfied_by(ei.suffix(idx2)) {
                            assert(later(p).satisfied_by(ei.suffix(idx2)) || later(q).satisfied_by(ei.suffix(idx2)));
                            if later(p).satisfied_by(ei.suffix(idx2)) {
                                later_unfold::<T>(ei.suffix(idx2), p);
                                assert(p.satisfied_by(ei.suffix(idx2).suffix(1)));
                                assert(p.satisfied_by(ei.suffix(idx2 + 1)));
                            } else {
                                later_unfold::<T>(ei.suffix(idx2), q);
                                assert(q.satisfied_by(ei.suffix(idx2).suffix(1)));
                                assert(q.satisfied_by(ei.suffix(idx2 + 1)));
                            }
                        }
                    }
                    always_p_or_eventually_q_rec::<T>(ei, next, p, q, idx);
                }
                assert(always(p).satisfied_by(ei));
            }
        }
    }
    assert forall |i: nat| (p.implies(always(p).or(eventually(q)))).satisfied_by(#[trigger] ex.suffix(i)) by {
        if p.satisfied_by(ex.suffix(i)) {
            assert(always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)));
        }
    }
}

}
