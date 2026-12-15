use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

pub trait Dispatch: Sized {
    /// Type of a read-only operation. Operations of this type do not mutate the data structure.
    type ReadOperation: Sized;

    /// Type of a write operation. Operations of this type may mutate the data structure.
    /// Write operations are sent between replicas.
    type WriteOperation: Sized + Send;

    /// Type of the response of either a read or write operation.
    type Response: Sized;

    /// Type of the view of the data structure for specs and proofs.
    type View;
}

// File: spec/types.rs
/// This represents an entry in the abstract log
pub tracked struct LogEntry<DT: Dispatch> {
    pub op: DT::WriteOperation,
    pub node_id: NodeId,
}


// File: spec/unbounded_log.rs
pub ghost enum UpdateState<DT: Dispatch> {
    /// upated request has entered the system
    Init { op: DT::WriteOperation },
    /// update has been placed into the log
    Placed { op: DT::WriteOperation, idx: LogIdx },
    /// the update has been applied to the data structure
    Applied { ret: DT::Response, idx: LogIdx },
    /// the update is ready to be returned
    Done { ret: DT::Response, idx: LogIdx },
}

/// the log contains all entries up to, but not including the provided end
pub open spec fn LogContainsEntriesUpToHere<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    end: LogIdx,
) -> bool {
    forall|i: nat| 0 <= i < end ==> log.contains_key(i)
}

/// the log contains no entries with the given node id between the supplied indices
pub open spec fn LogRangeNoNodeId<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    start: LogIdx,
    end: LogIdx,
    node_id: NodeId,
) -> bool {
    decreases_when(start <= end);
    decreases(end - start);
    (start < end ==> {
        &&& log.contains_key(start)
        &&& log.index(start).node_id != node_id
        &&& LogRangeNoNodeId(log, start + 1, end, node_id)
    })
}

/// predicate that the a range in the log matches the queue of updates
pub open spec fn LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: LogIdx,
    logIndexUpper: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
) -> bool {
    recommends([0 <= queueIndex <= queue.len(), LogContainsEntriesUpToHere(log, logIndexUpper)]);
    decreases_when(logIndexLower <= logIndexUpper);
    decreases(logIndexUpper - logIndexLower);
    // if we hit the end of the log range, we should be at the end of the queue
    &&& (logIndexLower == logIndexUpper ==> queueIndex
        == queue.len())
    // otherwise, we check the log

    &&& (logIndexLower < logIndexUpper ==> {
        &&& log.contains_key(
            logIndexLower,
        )
        // local case: the entry has been written by the local node

        &&& (log.index(logIndexLower).node_id == nodeId ==> {
            // there must be an entry in the queue that matches the log entry
            &&& queueIndex < queue.len()
            &&& updates.contains_key(queue.index(queueIndex as int))
            &&& updates.index(queue.index(queueIndex as int)) is Placed
            &&& updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower
            &&& LogRangeMatchesQueue(
                queue,
                log,
                queueIndex + 1,
                logIndexLower + 1,
                logIndexUpper,
                nodeId,
                updates,
            )
        })
        // remote case: the entry has been written by the local node, there is nothing to match, recourse

        &&& (log.index(logIndexLower).node_id != nodeId ==> LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower + 1,
            logIndexUpper,
            nodeId,
            updates,
        ))
    })
}

proof fn lemma_LogContainsEntriesUpToHere_from_ranges<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    a: nat,
    b: nat,
    c: nat,
)
    requires
        a <= b <= c,
        LogRangeNoNodeId(log, a, b, _nodeId),
        LogRangeMatchesQueue(_queue, log, _queueIndex, b, c, _nodeId, _updates),
    ensures
        LogContainsEntriesUpToHere(log, c),
{
    // The proof proceeds by showing that if LogRangeNoNodeId(log, a, b, nodeId)
    // holds, then all indices from a to b-1 are in the log.
    // And if LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
    // holds, then all indices from b to c-1 are in the log.
    // Therefore, all indices from a to c-1 are in the log.
    //
    // We unfold LogRangeNoNodeId and LogRangeMatchesQueue to get the required
    // properties, and then we show that for all i in [a, c), log contains key i.
    if a < b {
        reveal(LogRangeNoNodeId::<DT>);
        let i = a;
        assert(log.contains_key(i));
        lemma_LogContainsEntriesUpToHere_from_ranges::<DT>(log, a + 1, b, c);
    } else {
        // Base case: a == b
        // We know that LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
        // holds, which means that for all i in [b, c), log contains key i.
        // So we just need to show that for i in [a, b) = empty, log contains key i.
        // This is vacuously true.
    }
}

proof fn concat_LogRangeNoNodeId_LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    a: nat,
    b: nat,
    c: nat,
    nodeId: nat,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        a <= b <= c,
        0 <= queueIndex <= queue.len(),
        LogRangeNoNodeId(log, a, b, nodeId),
        LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates),
{
    if a < b {
        // We need to show that LogContainsEntriesUpToHere(log, c) holds
        // to satisfy the recommendation in the ensures clause.
        // This follows from the fact that LogRangeNoNodeId(log, a, b, nodeId) 
        // implies that all indices from a to b-1 are in the log.
        // And LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
        // implies that all indices from b to c-1 are in the log.
        // Therefore, all indices from a to c-1 are in the log.
        lemma_LogContainsEntriesUpToHere_from_ranges::<DT>(log, a, b, c);
        
        // Now proceed with the inductive case by unfolding the definition
        // of LogRangeMatchesQueue at index a.
        reveal(LogRangeMatchesQueue::<DT>);
        let entry = log.index(a);
        if entry.node_id == nodeId {
            // Local case
            assert(queueIndex < queue.len());
            assert(updates.contains_key(queue.index(queueIndex as int)));
            assert(updates.index(queue.index(queueIndex as int)) is Placed);
            assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == a);
            concat_LogRangeNoNodeId_LogRangeMatchesQueue::<DT>(
                queue,
                log,
                queueIndex + 1,
                a + 1,
                b,
                c,
                nodeId,
                updates,
            );
        } else {
            // Remote case
            concat_LogRangeNoNodeId_LogRangeMatchesQueue::<DT>(
                queue,
                log,
                queueIndex,
                a + 1,
                b,
                c,
                nodeId,
                updates,
            );
        }
    } else {
        // Base case: a == b
        // In this case, we're essentially checking that the empty range
        // from b to b satisfies the property, which is trivially true.
        // The ensures clause simply says that the range from a to c satisfies
        // the property, which when a == b becomes the range from b to c.
        // Since we have LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
        // and a == b, this is directly satisfied.
    }
}
}