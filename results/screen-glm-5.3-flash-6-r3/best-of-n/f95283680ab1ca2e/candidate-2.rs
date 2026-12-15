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


proof fn suffix_compose<T>(ex: Execution<T>, i: nat, k: nat)
    ensures ex.suffix(i).suffix(k) == ex.suffix(i + k),
{
    assert forall |j: nat| #[trigger] (ex.suffix(i).suffix(k).nat_to_state)(j)
        == (ex.suffix(i + k).nat_to_state)(j) by {
        assert((ex.suffix(i).suffix(k).nat_to_state)(j) == (ex.nat_to_state)(j + k + i));
        assert((ex.suffix(i + k).nat_to_state)(j) == (ex.nat_to_state)(j + i + k));
    }
    execution_equality(ex.suffix(i).suffix(k), ex.suffix(i + k));
}

proof fn step<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat, k: nat)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
        p.satisfied_by(ex.suffix(i)),
        forall |l: nat| l < k ==> !q.satisfied_by(ex.suffix(i + l + 1)),
    ensures p.satisfied_by(ex.suffix(i + k)),
    decreases k,
{
    if k == 0 {
    } else {
        always_unfold(ex, p.and(next).implies(later(p).or(later(q))), i);
        assert(p.and(next).satisfied_by(ex.suffix(i)));
        always_unfold(ex, next, i);
        assert(next.satisfied_by(ex.suffix(i)));
        implies_apply(ex.suffix(i), p.and(next), later(p).or(later(q)));
        assert(later(p).satisfied_by(ex.suffix(i)) || later(q).satisfied_by(ex.suffix(i)));
        suffix_compose(ex, i, 1);
        assert(!q.satisfied_by(ex.suffix(i).suffix(1)));
        if later(q).satisfied_by(ex.suffix(i)) {
            assert(q.satisfied_by(ex.suffix(i).suffix(1)));
            assert(false);
        }
        assert(p.satisfied_by(ex.suffix(i).suffix(1)));
        assert(p.satisfied_by(ex.suffix(i + 1)));
        assert(forall |l: nat| l < k - 1 ==> !q.satisfied_by(ex.suffix(i + 1 + l + 1)));
        step(ex, next, p, q, (i + 1) as nat, (k - 1) as nat);
        suffix_compose(ex, (i + 1) as nat, (k - 1) as nat);
    }
}

proof fn always_p_or_eventually_q<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
if k == 0 {
    } else {
        always_unfold(ex, p.and(next).implies(later(p).or(later(q))));
        assert forall |idx: nat| p.and(next).satisfied_by(ex.suffix(idx)) by {
            assert(p.satisfied_by(ex.suffix(idx)));
            assert(next.satisfied_by(ex.suffix(idx)));
        }
        assert(p.and(next).satisfied_by(ex.suffix(i)));
        implies_apply(ex.suffix(i), p.and(next), later(p).or(later(q)));
        assert(later(p).satisfied_by(ex.suffix(i)) || later(q).satisfied_by(ex.suffix(i)));
        suffix_compose(ex, i, 1);
        assert(!q.satisfied_by(ex.suffix(i).suffix(1)));
        if later(q).satisfied_by(ex.suffix(i)) {
            assert(q.satisfied_by(ex.suffix(i).suffix(1)));
            assert(false);
        }
        assert(p.satisfied_by(ex.suffix(i).suffix(1)));
        assert(p.satisfied_by(ex.suffix(i + 1)));
        assert(forall |l: nat| l < k - 1 ==> !q.satisfied_by(ex.suffix(i + 1 + l + 1)));
        step(ex, next, p, q, (i + 1) as nat, (k - 1) as nat);
        suffix_compose(ex, (i + 1) as nat, (k - 1) as nat);
    }
}

}
