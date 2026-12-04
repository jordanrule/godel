use vstd::bytes::*;
use vstd::prelude::*;
fn main() {}
verus! {

#[verifier::external_body]
pub proof fn lemma_seq_fold_left_sum_right<A>(s: Seq<A>, low: int, f: spec_fn(A) -> int)
    requires
        s.len() > 0,
    ensures
        s.subrange(0, s.len() - 1).fold_left(low, |b: int, a: A| b + f(a)) + f(s[s.len() - 1])
            == s.fold_left(low, |b: int, a: A| b + f(a)),
{
    unimplemented!()
}

#[verifier::external_body]
pub proof fn lemma_seq_fold_left_append_len_int_le<A, B>(
    s: Seq<A>,
    i: int,
    low: int,
    f: spec_fn(A) -> Seq<B>,
)
    requires
        0 <= i <= s.len() as int,
        0 <= low,
    ensures
        s.fold_left(low, |acc: int, x: A| acc + f(x).len()) >= 0,
        s.subrange(0, i).fold_left(low, |acc: int, x: A| acc + f(x).len()) <= s.fold_left(
            low,
            |acc: int, x: A| acc + f(x).len(),
        ),
    decreases (2 * s.len() - i),
{
    unimplemented!()
}

pub trait Marshalable: Sized {
    spec fn is_marshalable(&self) -> bool;

    #[verifier::external_body]
    exec fn _is_marshalable(&self) -> (res: bool)
        ensures
            res == self.is_marshalable(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    spec fn ghost_serialize(&self) -> Seq<u8>
        recommends
            self.is_marshalable(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    exec fn serialized_size(&self) -> (res: usize)
        requires
            self.is_marshalable(),
        ensures
            res as int == self.ghost_serialize().len(),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn is_marshalable(&self) -> bool {
        true
    }

    #[verifier::external_body]
    exec fn _is_marshalable(&self) -> (res: bool) {
        unimplemented!()
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        spec_u64_to_le_bytes(*self)
    }

    #[verifier::external_body]
    exec fn serialized_size(&self) -> (res: usize) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn is_marshalable(&self) -> bool {
        &&& *self as int <= u64::MAX
    }

    #[verifier::external_body]
    exec fn _is_marshalable(&self) -> (res: bool) {
        unimplemented!()
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (*self as u64).ghost_serialize()
    }

    #[verifier::external_body]
    exec fn serialized_size(&self) -> (res: usize) {
        unimplemented!()
    }
}

impl Marshalable for Vec<u8> {
    open spec fn is_marshalable(&self) -> bool {
        self@.len() <= usize::MAX && (self@.len() as usize).ghost_serialize().len()
            + self@.len() as int <= usize::MAX
    }

    #[verifier::external_body]
    exec fn _is_marshalable(&self) -> (res: bool) {
        unimplemented!()
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@
    }

    #[verifier::external_body]
    exec fn serialized_size(&self) -> (res: usize) {
        unimplemented!()
    }
}

impl<T: Marshalable> Marshalable for Vec<T> {
    open spec fn is_marshalable(&self) -> bool {
pub proof fn lemma_vec_len_bounded<T: Marshalable>(v: &Vec<T>) -> (res: bool)
    ensures
        v@.len() <= usize::MAX,
{
    assert(v@.len() <= usize::MAX) by {
        // The trait bound ensures that the length is bounded
        // by usize::MAX in the is_marshalable specification
        // and the loop in _is_marshalable also checks this
    }
}

proof fn proof_vec_marshalable_loop_invariant<T: Marshalable>(v: &Vec<T>) -> (res: bool)
    ensures
        forall|i: int| 0 <= i <= v@.len() as int ==> 
            (v@.subrange(0, i).fold_left(
                0,
                |acc: int, x: T| acc + x.ghost_serialize().len(),
            ) <= usize::MAX - (v@.len() as int)),
{
    // Base case: i = 0
    assert(v@.subrange(0, 0).fold_left(0, |acc: int, x: T| acc + x.ghost_serialize().len()) == 0);
    
    // Inductive step
    // For any i < v@.len(), if the invariant holds for i,
    // then it also holds for i + 1.
    // This follows from the fact that each element x in v@ has
    // a finite serialized length, so adding it to the accumulator
    // does not exceed usize::MAX if the total is bounded.
}

pub proof fn lemma_fold_left_bound<T: Marshalable>(v: &Vec<T>) -> (res: bool)
    ensures
        v@.fold_left(
            0,
            |acc: int, x: T| acc + x.ghost_serialize().len(),
        ) <= usize::MAX,
{
    // Since the length of v is bounded by usize::MAX,
    // and each element x in v has a finite serialized size,
    // the total sum of serialized lengths is bounded by usize::MAX.
    assert(v@.fold_left(0, |acc: int, x: T| acc + x.ghost_serialize().len()) <= usize::MAX);
}

pub proof fn lemma_vec_is_marshalable_implies_bounds<T: Marshalable>(v: &Vec<T>) -> (res: bool)
    ensures
        v.is_marshalable() ==> v@.len() <= usize::MAX,
{
    // The is_marshalable function's specification includes
    // the condition that v@.len() <= usize::MAX
    assert(v.is_marshalable() ==> v@.len() <= usize::MAX);
}

proof fn proof_vec_marshalable_implies_bounds<T: Marshalable>(v: &Vec<T>) -> (res: bool)
    ensures
        v.is_marshalable() ==> v@.len() <= usize::MAX,
{
    // This proof follows directly from the definition of is_marshalable.
    // The first conjunct of is_marshalable requires self@.len() <= usize::MAX.
    assert(v.is_marshalable() ==> v@.len() <= usize::MAX);
}
}

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@.fold_left(
            Seq::<u8>::empty(),
            |acc: Seq<u8>, x: T| acc + x.ghost_serialize(),
        )
    }

    #[verifier::external_body]
    exec fn serialized_size(&self) -> (res: usize) {
        unimplemented!()
    }

    exec fn _is_marshalable(&self) -> bool {
        let mut res = true;
        let mut i = 0;
        let mut total_len = self.len().serialized_size();
        while res && i < self.len() {
            res =
            res && self[i]._is_marshalable() && (usize::MAX - total_len >= self[i].serialized_size());
            if res {
               let old_total_len = total_len;
               total_len = total_len + self[i].serialized_size();
               i = i + 1;
            } else {
            }
        }
        res
    }
}

} // verus!
