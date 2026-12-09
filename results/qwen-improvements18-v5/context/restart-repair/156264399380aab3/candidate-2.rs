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
    reveal(LogRangeMatchesQueue::<DT>);
    reveal(LogRangeNoNodeId::<DT>);
    reveal(LogContainsEntriesUpToHere::<DT>);

    // Case analysis on the structure of LogRangeMatchesQueue
    // We proceed by induction on the structure of the log range.
    // Since we're proving a property about a range [a, c) where a <= b <= c,
    // and we know that LogRangeNoNodeId(log, a, b, nodeId) holds,
    // and LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) holds,
    // we want to show that LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates) holds.
    
    // Base case when a == b: LogRangeMatchesQueue(queue, log, queueIndex, a, a, nodeId, updates) should be true.
    // This means the range is empty, so queueIndex should equal queue.len().
    if a == b {
        assert(queueIndex == queue.len());
        return;
    }

    // Inductive step:
    // We proceed by induction on the decreasing measure (c - a).
    // We know:
    // 1. a < b <= c
    // 2. LogRangeNoNodeId(log, a, b, nodeId) holds
    // 3. LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) holds
    // 4. a <= b <= c
    
    // Let's unfold the definition of LogRangeMatchesQueue for [a,c)
    // We need to show:
    //   (a == c ==> queueIndex == queue.len())
    //   &&
    //   (a < c ==> 
    //     (log.contains_key(a) &&
    //      (log.index(a).node_id == nodeId ==> 
    //        (queueIndex < queue.len() && 
    //         updates.contains_key(queue.index(queueIndex as int)) &&
    //         updates.index(queue.index(queueIndex as int)) is Placed &&
    //         updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == a &&
    //         LogRangeMatchesQueue(queue, log, queueIndex + 1, a + 1, c, nodeId, updates)
    //        ) 
    //      ) &&
    //      (log.index(a).node_id != nodeId ==> 
    //        LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates)
    //      )
    //     )
    //   )

    // Since a < b, and we have LogRangeNoNodeId(log, a, b, nodeId),
    // we know that log.contains_key(a) and log.index(a).node_id != nodeId.
    // This is because LogRangeNoNodeId ensures no entries with nodeId in [a,b).
    assert(log.contains_key(a));
    assert(log.index(a).node_id != nodeId);
    
    // Now apply the inductive hypothesis to show that the remaining part holds.
    // We already have that log.contains_key(a) and log.index(a).node_id != nodeId.
    // Therefore, we can proceed to show that LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates) holds.
    concat_LogRangeNoNodeId_LogRangeMatchesQueue(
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
}
