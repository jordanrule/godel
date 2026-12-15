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
    if a == b {
        // Base case: when a equals b, the range [a, b) is empty
        // So LogRangeNoNodeId(log, a, b, nodeId) is vacuously true
        // And LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) means
        // we're checking if the range [b, c) matches the queue starting from queueIndex
        // Since a == b, we want to show [a, c) matches queue starting from queueIndex
        // which is equivalent to [b, c) matching queue starting from queueIndex
        // This is already ensured by the precondition.
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    } else {
        // Inductive step: a < b
        // We know:
        // 1. LogRangeNoNodeId(log, a, b, nodeId) holds
        // 2. LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) holds
        // We want to show LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)

        // Case analysis on the first element of the range [a, b)
        reveal(LogRangeNoNodeId);
        assert(log.contains_key(a));
        assert(log.index(a).node_id != nodeId);

        // Now we unfold the definition of LogRangeMatchesQueue for the range [a, b)
        // The first element of the range is not from the local node (nodeId)
        // So it doesn't affect the queue index
        reveal(LogRangeMatchesQueue);
        
        // By the definition of LogRangeMatchesQueue, since log.index(a).node_id != nodeId,
        // we have:
        // LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates)
        // But we also have that LogRangeNoNodeId(log, a+1, b, nodeId) holds because
        // we assumed LogRangeNoNodeId(log, a, b, nodeId) and a < b
        
        // The inductive hypothesis can be applied:
        // We want to show LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
        // Given that:
        // - log.contains_key(a) and log.index(a).node_id != nodeId
        // - LogRangeNoNodeId(log, a+1, b, nodeId) holds (by unfolding)
        // - LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) holds
        // - We can recursively call the same lemma with smaller ranges
        
        // Recursively call the lemma with the sub-range [a+1, b) and [b, c)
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
        
        // At this point we've established that:
        // LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates) holds
        // Which directly implies the desired result due to the structure of the definition.
        
        // Unfolding the definition again:
        // We must verify:
        // - log.contains_key(a)
        // - log.index(a).node_id != nodeId
        // - And the rest follows from our inductive call.
        
        // Final verification step:
        // The definition of LogRangeMatchesQueue[queue, log, queueIndex, a, c, nodeId, updates]
        // says:
        // - If a == c, then queueIndex == queue.len()
        // - Otherwise, we check log.contains_key(a) and log.index(a).node_id
        //   - If it's the local node, we advance the queue index
        //   - Else, we don't advance the queue index
        //
        // We have established that log.index(a).node_id != nodeId,
        // so we don't advance the queue index.
        // Also, we know that LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates)
        // holds, which satisfies the inductive step.
        
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    }
}
}
