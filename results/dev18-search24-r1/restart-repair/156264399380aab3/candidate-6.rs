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
    if a < b {
        // Case analysis on whether log[a] belongs to local or remote node
        let entry_a = log.index(a);
        if entry_a.node_id == nodeId {
            // Local case: we must have a matching entry in the queue
            assert(LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates));
            assert(0 <= queueIndex < queue.len());
            assert(updates.contains_key(queue.index(queueIndex as int)));
            assert(updates.index(queue.index(queueIndex as int)) is Placed);
            assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == b);
            assert(LogRangeMatchesQueue(queue, log, queueIndex + 1, b + 1, c, nodeId, updates));
            
            // Check that the queue index advances correctly
            assert(queueIndex + 1 <= queue.len());

            // The key condition from LogRangeMatchesQueue:
            // We are checking the logIndexLower case where log.index(logIndexLower).node_id == nodeId
            // This means we must verify:
            // 1. queueIndex < queue.len() -- already shown
            // 2. updates.contains_key(queue.index(queueIndex as int)) -- already shown  
            // 3. updates.index(queue.index(queueIndex as int)) is Placed -- already shown
            // 4. updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower -- already shown
            // 5. LogRangeMatchesQueue(queue, log, queueIndex + 1, logIndexLower + 1, logIndexUpper, nodeId, updates) -- already shown
            
            // Now unfold the recursive calls to build the full property
            reveal(LogRangeMatchesQueue);
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        } else {
            // Remote case: no corresponding entry in queue
            // Just recurse on the rest of the range
            reveal(LogRangeNoNodeId);
            assert(LogRangeNoNodeId(log, a + 1, b, nodeId));
            reveal(LogRangeMatchesQueue);
            // Need to ensure the preconditions for the recursive call
            assert(0 <= queueIndex <= queue.len());
            assert(LogContainsEntriesUpToHere(log, c));
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates));
            reveal(LogRangeMatchesQueue);
            assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        }
    } else {
        // Base case: a == b, so we're just verifying the base condition
        reveal(LogRangeMatchesQueue);
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    }
}
}
