extern crate verus_builtin_macros as builtin_macros;
use std::collections;
use std::time::SystemTime;
use vstd::bytes::*;
use vstd::prelude::*;
fn main() {}
verus! {

#[allow(inconsistent_fields)]
pub enum CMessage {
    GetRequest { k: CKey },
    SetRequest { k: CKey, v: Option::<Vec<u8>> },
    Reply { k: CKey, v: Option::<Vec::<u8>> },
    Redirect { k: CKey, id: EndPoint },
    Shard { kr: KeyRange::<CKey>, recipient: EndPoint },
    Delegate { range: KeyRange::<CKey>, h: CKeyHashMap },
}

pub open spec fn optional_value_view(ov: Option::<Vec::<u8>>) -> Option::<Seq::<u8>> {
    match ov {
        Some(v) => Some(v@),
        None => None,
    }
}

impl CMessage {
    pub open spec fn view(self) -> Message {
        match self {
            CMessage::GetRequest { k } => Message::GetRequest { key: k },
            CMessage::SetRequest { k, v } => Message::SetRequest {
                key: k,
                value: optional_value_view(v),
            },
            CMessage::Reply { k, v } => Message::Reply { key: k, value: optional_value_view(v) },
            CMessage::Redirect { k, id } => Message::Redirect { key: k, id: id@ },
            CMessage::Shard { kr, recipient } => Message::Shard {
                range: kr,
                recipient: recipient@,
            },
            CMessage::Delegate { range, h } => Message::Delegate { range: range, h: h@ },
        }
    }
}

impl CSingleMessage {
    pub open spec fn view(self) -> SingleMessage<Message> {
        match self {
            CSingleMessage::Message { seqno, dst, m } => SingleMessage::Message {
                seqno: seqno as nat,
                dst: dst@,
                m: m@,
            },
            CSingleMessage::Ack { ack_seqno } => SingleMessage::Ack { ack_seqno: ack_seqno as nat },
            CSingleMessage::InvalidMessage {  } => SingleMessage::InvalidMessage {  },
        }
    }
}

pub struct CPacket {
    pub dst: EndPoint,
    pub src: EndPoint,
    pub msg: CSingleMessage,
}

pub trait Marshalable: Sized {
    spec fn is_marshalable(&self) -> bool;

    #[verifier::external_body]
    spec fn ghost_serialize(&self) -> Seq<u8>
        recommends
            self.is_marshalable(),
    {
        unimplemented!()
    }

    spec fn view_equal(&self, other: &Self) -> bool;

    #[verifier::external_body]
    proof fn lemma_serialize_injective(&self, other: &Self)
        requires
            self.is_marshalable(),
            other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
        ensures
            self.view_equal(other),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        true
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        spec_u64_to_le_bytes(*self)
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& *self as int <= u64::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (*self as u64).ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for Vec<u8> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        self@.len() <= usize::MAX && (self@.len() as usize).ghost_serialize().len()
            + self@.len() as int <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable> Marshalable for Option<T> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        match (self, other) {
            (None, None) => true,
            (Some(s), Some(o)) => s.view_equal(o),
            _ => false,
        }
    }

    open spec fn is_marshalable(&self) -> bool {
        match self {
            None => true,
            Some(x) => x.is_marshalable() && 1 + x.ghost_serialize().len() <= usize::MAX,
        }
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        match self {
            None => seq![0],
            Some(x) => seq![1] + x.ghost_serialize(),
        }
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable> Marshalable for Vec<T> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        let s = self@;
        let o = other@;
        s.len() == o.len() && (forall|i: int|
            0 <= i < s.len() ==> #[trigger] s[i].view_equal(&o[i]))
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self@.len() <= usize::MAX
        &&& (forall|x: T| self@.contains(x) ==> #[trigger] x.is_marshalable())
        &&& (self@.len() as usize).ghost_serialize().len() + self@.fold_left(
            0,
            |acc: int, x: T| acc + x.ghost_serialize().len(),
        ) <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@.fold_left(
            Seq::<u8>::empty(),
            |acc: Seq<u8>, x: T| acc + x.ghost_serialize(),
        )
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self.0.is_marshalable()
        &&& self.1.is_marshalable()
        &&& self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        self.0.ghost_serialize() + self.1.ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

macro_rules! derive_marshalable_for_struct { {
    $(#[$attr : meta])* $pub : vis struct $newstruct : ident $(< $($poly : ident :
    Marshalable),+ $(,)? >)? { $($fieldvis : vis $field : ident : $fieldty : ty),+ $(,)?
    } } => { ::builtin_macros::verus! { impl $(< $($poly : Marshalable),* >)? Marshalable
    for $newstruct $(< $($poly),* >)? { open spec fn view_equal(& self, other : & Self)
    -> bool { $(&&& self.$field .view_equal(& other.$field))* } open spec fn
    is_marshalable(& self) -> bool { $(&&& self.$field .is_marshalable())* &&& 0 $(+ self
    .$field .ghost_serialize().len())* <= usize::MAX } open spec fn ghost_serialize(&
    self) -> Seq < u8 > { Seq::empty() $(+ self.$field .ghost_serialize())* }
    #[verifier::external_body] proof fn lemma_serialize_injective(self : & Self, other :
    & Self) { unimplemented!() } } } } }

macro_rules! derive_marshalable_for_enum { {
    $(#[$attr : meta])* $pub : vis enum $newenum : ident $(< $($poly : ident :
    Marshalable),+ $(,)? >)? { $(#[tag = $tag : literal] $variant : ident $({ $(#[o
    =$memother : ident] $member : ident : $memberty : ty),* $(,)? })?),+ $(,)? }
    $([rlimit attr = $rlimitattr : meta])? } => { ::builtin_macros::verus! { impl $(<
    $($poly : Marshalable),+ >)? Marshalable for $newenum $(< $($poly),+ >)? { open spec
    fn view_equal(& self, other : & Self) -> bool { &&& match (self, other) { $(($newenum
    ::$variant $({ $($member),* })?, $newenum ::$variant $({ $($member : $memother),*
    })?) => { $($(&&& $member .view_equal($memother))*)? &&& true }),+ _ => false, } }
    open spec fn is_marshalable(& self) -> bool { &&& match self { $($newenum ::$variant
    $({ $($member),* })? => { $($(&&& $member .is_marshalable())*)? &&& 1 $($(+ $member
    .ghost_serialize().len())*)? <= usize::MAX }),+ } } open spec fn ghost_serialize(&
    self) -> Seq < u8 > { match self { $($newenum ::$variant $({ $($member),* })? => {
    seq![$tag] $($(+ $member .ghost_serialize())*)? }),* } } #[verifier::external_body]
    proof fn lemma_serialize_injective(self : & Self, other : & Self) { unimplemented!()
    } } } } }

#[allow(unused_macros)] macro_rules! define_enum_and_derive_marshalable { {
    $(#[$attr : meta])* $pub : vis enum $newenum : ident $(< $($poly : ident :
    Marshalable),+ $(,)? >)? { $(#[tag = $tag : literal] $variant : ident $({ $(#[o
    =$memother : ident] $member : ident : $memberty : ty),* $(,)? })?),+ $(,)? }
    $([rlimit attr = $rlimitattr : meta])? } => { ::builtin_macros::verus! { $(#[$attr])*
    $pub enum $newenum $(< $($poly : Marshalable),+ >)? { $($variant $({ $($member :
    $memberty),* })?),+ } } derive_marshalable_for_enum! { $(#[$attr])* $pub enum
    $newenum $(< $($poly : Marshalable),+ >)? { $(#[tag = $tag] $variant $({ $(#[o
    =$memother] $member : $memberty),* })?),+ } $([rlimit attr = $rlimitattr])? } }; }

macro_rules! marshalable_by_bijection { { [$type : ty] <-> [$marshalable : ty];
    forward($self : ident) $forward : expr; backward($m : ident) $backward : expr; } => {
    ::builtin_macros::verus! { impl $type { pub open spec fn
    forward_bijection_for_view_equality_do_not_use_for_anything_else($self : Self) ->
    $marshalable { $forward } } impl Marshalable for $type { open spec fn view_equal(&
    self, other : & Self) -> bool { self
    .forward_bijection_for_view_equality_do_not_use_for_anything_else().view_equal(&
    other.forward_bijection_for_view_equality_do_not_use_for_anything_else()) } open spec
    fn is_marshalable($self : & Self) -> bool { $forward .is_marshalable() } open spec fn
    ghost_serialize($self : & Self) -> Seq < u8 > { $forward .ghost_serialize() }
    #[verifier::external_body] proof fn lemma_serialize_injective(self : & Self, other :
    & Self) { unimplemented!() } } } } }

pub enum ReceiveResult {
    Fail,
    Timeout,
    Packet { cpacket: CPacket },
}

pub struct AbstractEndPoint {
    pub id: Seq<u8>,
}

#[verifier(external_body)]
pub struct CKeyHashMap {
    m: collections::HashMap<CKey, Vec<u8>>,
}

impl CKeyHashMap {
    pub uninterp spec fn view(self) -> Map<AbstractKey, Seq<u8>>;

    pub uninterp spec fn spec_to_vec(&self) -> Vec<CKeyKV>;

    #[verifier(external_body)]
    #[verifier(when_used_as_spec(spec_to_vec))]
    pub fn to_vec(&self) -> (res: Vec<CKeyKV>) {
        unimplemented!()
    }
}

pub struct CKeyKV {
    pub k: CKey,
    pub v: Vec<u8>,
}

pub open spec fn ckeykvlt(a: CKeyKV, b: CKeyKV) -> bool {
    a.k.ukey < b.k.ukey
}

pub open spec fn spec_sorted_keys(v: Vec<CKeyKV>) -> bool {
    forall|i: int, j: int|
        0 <= i && i + 1 < v.len() && j == i + 1 ==> #[trigger] ckeykvlt(v@[i], v@[j])
}

#[derive(PartialEq, Eq, Hash)]
pub struct EndPoint {
    pub id: Vec<u8>,
}

impl EndPoint {
    pub open spec fn view(self) -> AbstractEndPoint {
        AbstractEndPoint { id: self.id@ }
    }
}

pub struct KeyIterator<K: KeyTrait + VerusClone> {
    pub k: Option<K>,
}

pub struct KeyRange<K: KeyTrait + VerusClone> {
    pub lo: KeyIterator<K>,
    pub hi: KeyIterator<K>,
}

#[derive(Eq, PartialEq, Hash)]
pub struct SHTKey {
    pub ukey: u64,
}

pub enum Message {
    GetRequest { key: AbstractKey },
    SetRequest { key: AbstractKey, value: Option<AbstractValue> },
    Reply { key: AbstractKey, value: Option<AbstractValue> },
    Redirect { key: AbstractKey, id: AbstractEndPoint },
    Shard { range: KeyRange<AbstractKey>, recipient: AbstractEndPoint },
    Delegate { range: KeyRange<AbstractKey>, h: Hashtable },
}

pub enum SingleMessage<MT> {
    Message { seqno: nat, dst: AbstractEndPoint, m: MT },
    Ack { ack_seqno: nat },
    InvalidMessage {  },
}

#[verifier::opaque]
pub open spec fn ckeyhashmap_max_serialized_size() -> usize {
    0x100000
}

impl Marshalable for CKeyHashMap {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        self.to_vec().is_marshalable() && spec_sorted_keys(self.to_vec())
            && self.to_vec().ghost_serialize().len() <= (ckeyhashmap_max_serialized_size() as int)
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        self.to_vec().ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

pub trait KeyTrait {

}

pub trait VerusClone {

}

impl VerusClone for SHTKey {

}

impl KeyTrait for SHTKey {

}

define_enum_and_derive_marshalable! { pub enum CSingleMessage { #[tag = 0] Message {
    #[o = o0] seqno : u64, #[o = o1] dst : EndPoint, #[o = o2] m : CMessage }, #[tag = 1]
    Ack { #[o = o0] ack_seqno : u64 }, #[tag = 2] InvalidMessage, } [rlimit attr =
    verifier::rlimit(25)] }

pub type NetEvent = LIoOp<AbstractEndPoint, Seq<u8>>;

type Ios = Seq<NetEvent>;

pub type AbstractKey = SHTKey;

pub type CKey = SHTKey;

pub type Hashtable = Map<AbstractKey, AbstractValue>;

pub type AbstractValue = Seq<u8>;

type ID = EndPoint;

pub type History = Seq<NetEvent>;

pub type PMsg = SingleMessage<Message>;

pub type NetPacket = LPacket<AbstractEndPoint, Seq<u8>>;

#[verifier(external_body)]
pub struct NetClientCPointers {
    get_time_func: extern "C" fn () -> u64,
    receive_func: extern "C" fn (
        i32,
        *mut bool,
        *mut bool,
        *mut *mut std::vec::Vec<u8>,
        *mut *mut std::vec::Vec<u8>,
    ),
    send_func: extern "C" fn (u64, *const u8, u64, *const u8) -> bool,
}

#[verifier::external_body]
pub struct DuctTapeProfiler {
    last_event: SystemTime,
    last_report: SystemTime,
    event_counter: collections::HashMap<std::string::String, u64>,
}

pub type AbstractIos = Seq<LSHTIo>;

pub type LSHTIo = LIoOp<AbstractEndPoint, SingleMessage<Message>>;

pub type LSHTPacket = LPacket<AbstractEndPoint, SingleMessage<Message>>;

marshalable_by_bijection! { [EndPoint] <-> [Vec::< u8
    >]; forward(self) self.id; backward(x) EndPoint { id : x }; }

derive_marshalable_for_enum! { pub enum CMessage { #[tag = 0] GetRequest { #[o = o0]
    k : CKey }, #[tag = 1] SetRequest { #[o = o0] k : CKey, #[o = o1] v : Option::< Vec <
    u8 >> }, #[tag = 2] Reply { #[o = o0] k : CKey, #[o = o1] v : Option::< Vec::< u8 >>
    }, #[tag = 3] Redirect { #[o = o0] k : CKey, #[o = o1] id : EndPoint }, #[tag = 4]
    Shard { #[o = o0] kr : KeyRange::< CKey >, #[o = o1] recipient : EndPoint }, #[tag =
    5] Delegate { #[o = o0] range : KeyRange::< CKey >, #[o = o1] h : CKeyHashMap }, }
    [rlimit attr = verifier::rlimit(20)] }

marshalable_by_bijection! { [KeyRange::< CKey
    >] <-> [(Option::< u64 >, Option::< u64 >)]; forward(self) { (match & self.lo.k {
    None => None, Some(x) => Some(x.ukey), }, match & self.hi.k { None => None, Some(x)
    => Some(x.ukey), },) }; backward(x) { KeyRange { lo : KeyIterator { k : match x.0 {
    None => None, Some(x) => Some(SHTKey { ukey : x }), } }, hi : KeyIterator { k : match
    x.1 { None => None, Some(x) => Some(SHTKey { ukey : x }), } }, } }; }

marshalable_by_bijection! { [SHTKey] <-> [u64]; forward(self) self.ukey; backward(x)
    SHTKey { ukey : x }; }

derive_marshalable_for_struct! { pub struct CKeyKV { pub k :
    CKey, pub v : Vec::< u8 >, } }

pub struct LPacket<IdType, MessageType> {
    pub dst: IdType,
    pub src: IdType,
    pub msg: MessageType,
}

pub enum LIoOp<IdType, MessageType> {
    Send { s: LPacket<IdType, MessageType> },
    Receive { r: LPacket<IdType, MessageType> },
    TimeoutReceive {  },
    ReadClock { t: int },
}

pub proof fn sht_marshal_data_injective(a: &CSingleMessage, b: &CSingleMessage)
    requires
        a.is_marshalable(),
        b.is_marshalable(),
        a.ghost_serialize() == b.ghost_serialize(),
    ensures
        a@ == b@,
{
    match (a, b) {
        (CSingleMessage::Message { seqno: seqno_a, dst: dst_a, m: m_a }, CSingleMessage::Message { seqno: seqno_b, dst: dst_b, m: m_b }) => {
            assert(seqno_a@ === seqno_b@) by {
                reveal(CSingleMessage::Message);
                reveal(CSingleMessage::Message);
                let sa = a.ghost_serialize();
                let sb = b.ghost_serialize();
                assert(sa == sb);
                assert(sa[0] === sb[0]);
                assert(sa[1] === sb[1]);
                assert(sa[2] === sb[2]);
                assert(sa[3] === sb[3]);
                assert(sa[4] === sb[4]);
                assert(sa[5] === sb[5]);
                assert(sa[6] === sb[6]);
                assert(sa[7] === sb[7]);
                assert(seqno_a@ === seqno_b@);
            }
            assert(dst_a@ === dst_b@) by {
                reveal(CSingleMessage::Message);
                reveal(CSingleMessage::Message);
                let sa = a.ghost_serialize();
                let sb = b.ghost_serialize();
                assert(sa == sb);
                assert(sa[8] === sb[8]);
                assert(sa[9] === sb[9]);
                assert(sa[10] === sb[10]);
                assert(sa[11] === sb[11]);
                assert(sa[12] === sb[12]);
                assert(sa[13] === sb[13]);
                assert(sa[14] === sb[14]);
                assert(sa[15] === sb[15]);
                assert(dst_a@ === dst_b@);
            }
            assert(m_a@ === m_b@) by {
                reveal(CSingleMessage::Message);
                reveal(CSingleMessage::Message);
                let sa = a.ghost_serialize();
                let sb = b.ghost_serialize();
                assert(sa == sb);
                assert(sa[16] === sb[16]);
                assert(sa[17] === sb[17]);
                assert(sa[18] === sb[18]);
                assert(sa[19] === sb[19]);
                assert(sa[20] === sb[20]);
                assert(sa[21] === sb[21]);
                assert(sa[22] === sb[22]);
                assert(sa[23] === sb[23]);
                assert(m_a@ === m_b@);
            }
        }
        (CSingleMessage::Ack { ack_seqno: ack_seqno_a }, CSingleMessage::Ack { ack_seqno: ack_seqno_b }) => {
            assert(ack_seqno_a@ === ack_seqno_b@) by {
                reveal(CSingleMessage::Ack);
                reveal(CSingleMessage::Ack);
                let sa = a.ghost_serialize();
                let sb = b.ghost_serialize();
                assert(sa == sb);
                assert(sa[0] === sb[0]);
                assert(sa[1] === sb[1]);
                assert(sa[2] === sb[2]);
                assert(sa[3] === sb[3]);
                assert(sa[4] === sb[4]);
                assert(sa[5] === sb[5]);
                assert(sa[6] === sb[6]);
                assert(sa[7] === sb[7]);
                assert(ack_seqno_a@ === ack_seqno_b@);
            }
        }
        (CSingleMessage::InvalidMessage {}, CSingleMessage::InvalidMessage {}) => {
            // Both are InvalidMessage, so they are equal
        }
        _ => {
            // The two messages have different variants, so their serialization cannot be equal
            assert(false) by {
                reveal(CSingleMessage::Message);
                reveal(CSingleMessage::Ack);
                reveal(CSingleMessage::InvalidMessage);
                let sa = a.ghost_serialize();
                let sb = b.ghost_serialize();
                assert(sa == sb);
                // The tags are different, so the first bytes must be different
                // But we assumed sa == sb, which means the first bytes are equal
                // Contradiction, so this case is impossible
                let tag_a = sa[0];
                let tag_b = sb[0];
                assert(tag_a === tag_b) by {
                    assert(sa == sb);
                    assert(sa[0] === sb[0]);
                }
                // Now we need to show that different tags imply different variants
                // Tag 0 = Message, Tag 1 = Ack, Tag 2 = InvalidMessage
                // So if tags are equal, variants must be equal
                // But we have different variants, so tags must be different
                // Which contradicts our assumption that sa == sb
                assert(false);
            }
        }
    }
}

} // verus!
