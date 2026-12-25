import I9.Machine

namespace I9.MachineTests

private def q : Question :=
  ⟨[((0,0), 0), ((1,0), 0)], 2, 2, fun paper => paper.lookup (0,1) == some 1⟩

private def decideRow : List Op :=
  [.branch ⟨.equal (0,0) (1,0), true⟩ [.put 1 (0,1)] [.put 0 (0,1)]]

-- One startup tick, three for equality, two for the write.
#guard (run {maxTicks := 6} [(0, decideRow)] 0 q).any fun r =>
  r.ticks == 6 && r.trace.map Event.weight == [10, 9] &&
  r.visits.map Visit.parent == [none, some 0]
#guard (run {maxTicks := 5} [(0, decideRow)] 0 q).isNone
#guard (run {maxInk := 2} [(0, decideRow)] 0 q).isNone
#guard (run {} [(0, decideRow)] 0 q (change := some (.cell (0,0) (some 1)))).isNone
#guard (run {} [(0, decideRow)] 0 q (off := some ⟨[0,1,0], (0,0), [], false, q.ink⟩)).isNone

-- Calls use structural tokens. A distinct callee name alone changes nothing.
private def aliases : Library :=
  [(0,[.call 2]), (1,[.call 3]), (2,[.call 4]), (3,[.call 5]), (4,decideRow), (5,decideRow)]

#guard (run {} aliases 0 q).any fun r =>
  (run {} aliases 1 q).any fun s => r.trace == s.trace && r.calls != s.calls

-- A zero-direction walk may never terminate, but the tick bound always does.
#guard (run {maxTicks := 20} [(0,[.walk (0,0) ⟨.blank (0,0), true⟩ [] []])] 0 q).isNone

-- A write to scratch is recorded and charged but cannot satisfy a public answer.
private def scratch : Library := [(0,[.put 1 (0,2), .put 1 (0,1)])]
#guard (run {} scratch 0 { q with accepts := fun paper =>
  paper == [((0,0),0), ((0,1),1), ((1,0),0)] }).any fun r =>
    r.paper.lookup (0,2) == some 1 && r.footprint.area == 6
#guard (run {} scratch 0 { q with accepts := fun paper => paper.lookup (0,2) == some 1 }).isNone
#guard (run {maxFootprint := 5} scratch 0 q).isNone

end I9.MachineTests
