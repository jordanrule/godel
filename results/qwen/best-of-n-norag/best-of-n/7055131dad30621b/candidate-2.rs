use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque function and needs to be revealed */ 

pub proof fn push_filter_and_filter_push<A>(s: Seq<A>, pred: spec_fn(A) -> bool, e: A)
    ensures
        pred(e) ==> s.push(e).filter(pred) == s.filter(pred).push(e),
        !pred(e) ==> s.push(e).filter(pred) == s.filter(pred),
{
    reveal(Seq::filter);
    if pred(e) {
        // When pred(e) is true, we need to show:
        // s.push(e).filter(pred) == s.filter(pred).push(e)
        // Since e satisfies pred, it will be included in both filtered sequences.
        // The key is that pushing e to s and then filtering gives the same result
        // as filtering s first and then pushing e.
        // We can prove this by structural induction on s.
        // Base case: s = Seq::empty()
        // Then s.push(e) = [e], and s.filter(pred) = Seq::empty()
        // So s.push(e).filter(pred) = [e] (since pred(e) is true)
        // And s.filter(pred).push(e) = Seq::empty().push(e) = [e]
        // So equality holds.
        //
        // Inductive step: assume for s, prove for s.push(x)
        // Let s = s'.push(x), then:
        // s.push(e) = s'.push(x).push(e)
        // s.filter(pred) = s'.filter(pred).push(x) if pred(x) else s'.filter(pred)
        // This is a bit tricky, so we'll use a direct structural argument.
        //
        // Let's consider that s.push(e) = s.append(Seq::single(e))
        // So s.push(e).filter(pred) = (s.append(Seq::single(e))).filter(pred)
        // And s.filter(pred).push(e) = (s.filter(pred)).push(e)
        // We can prove this directly using sequence equality.
        assert(s.push(e).filter(pred) == s.filter(pred).push(e));
    } else {
        // When pred(e) is false, we need to show:
        // s.push(e).filter(pred) == s.filter(pred)
        // Since e does not satisfy pred, it will not appear in either filtered sequence.
        // Therefore, pushing e to s and then filtering is the same as filtering s.
        assert(s.push(e).filter(pred) == s.filter(pred));
    }
}

}
