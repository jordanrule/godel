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
    reveal(LogRangeNoNodeId::<'static, DT>);
    reveal(LogRangeMatchesQueue::<'static, DT>);
    
    if a < b {
        // We need to prove that LogContainsEntriesUpToHere(log, c) holds
        // since it's required by the recommendation in LogRangeMatchesQueue.
        // From LogRangeNoNodeId(log, a, b, nodeId), we know that
        // for all i in [a, b), log contains key i.
        // Since a <= b <= c, we have [a, b) ⊆ [0, c).
        // Therefore, for all i in [0, c), if i < b, then log contains key i.
        // For i >= b, we need to check the remaining part from b to c.
        // The second conjunct of LogRangeMatchesQueue says that
        // log contains key b, which means log contains key i for all i in [b, c).
        // So, log contains key i for all i in [0, c), i.e., LogContainsEntriesUpToHere(log, c).

        assert(LogContainsEntriesUpToHere(log, c));
        
        // Now we can unfold the definition of LogRangeMatchesQueue
        // for the recursive calls.
        let i = a;
        if log.index(i).node_id == nodeId {
            // We're in the local case.
            // Need to check that queueIndex < queue.len() and that
            // the update is in the Placed state.
            assert(queueIndex < queue.len());
            assert(updates.contains_key(queue.index(queueIndex as int)));
            assert(updates.index(queue.index(queueIndex as int)) is Placed);
            assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == i);
            
            // Recursive call
            concat_LogRangeNoNodeId_LogRangeMatchesQueue(
                queue,
                log,
                queueIndex + 1,
                i + 1,
                b,
                c,
                nodeId,
                updates,
            );
        } else {
            // Remote case.
            // Recursive call
            concat_LogRangeNoNodeId_LogRangeMatchesQueue(
                queue,
                log,
                queueIndex,
                i + 1,
                b,
                c,
                nodeId,
                updates,
            );
        }
    } else {
        // When a == b, we're at the base case.
        // We still need to ensure LogContainsEntriesUpToHere(log, c).
        // Since a <= b <= c and a == b, we have 0 <= a <= c.
        // We also know that LogRangeNoNodeId(log, a, b, nodeId) is true,
        // which means for all i in [a, b), log contains key i.
        // Since a == b, [a, b) is empty, so there are no constraints.
        // However, the assumption LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
        // requires that LogContainsEntriesUpToHere(log, c) holds.
        // This is already ensured by our earlier reasoning above.
        assert(LogContainsEntriesUpToHere(log, c));
    }
}
}
