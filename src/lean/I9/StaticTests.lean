import I9.Static

namespace I9.StaticControls

private def qs : List (Nat × Question) := [(0, ⟨[], 1, 1, fun _ => true⟩)]
private def zero : Point := (0,0)
private def east : Point := (1,0)
private def table : Table := [[none, some 1], [some 0, some 1]]
private def inferOp : Op := .infer table [zero,east] 1
private def defs : Library := [(0,[.call 1, inferOp]), (1,[inferOp])]

-- One optional name + call + two bindings + four shared table cells.
#guard (validate {} defs qs).map Prod.fst == some 12
#guard (validate {maxLength := 11} defs qs).isNone
#guard (validate {maxArity := 1} defs qs).isNone
#guard (validate {maxRows := 1} defs qs).isNone
#guard (validate {} [(0,[.call 1]), (1,[.call 0])] qs).isNone

-- Malformed syntax is rejected even inside dormant arms.
private def dormant (op : Op) := validate {} [(0,[.branch ⟨.blank zero,true⟩ [] [op]])] qs
#guard (dormant (.call 3)).isNone
#guard (dormant (.copy zero zero)).isNone
#guard (dormant (.atOffset zero [])).isNone
#guard (dormant (.walk zero ⟨.blank zero,true⟩ [] [])).isSome
#guard (dormant (.infer table [zero,zero] 0)).isNone
#guard (dormant (.infer table.reverse [zero,east] 0)).isNone
#guard (dormant (.infer (table.map List.reverse) [zero,east] 0)).isNone
#guard (dormant (.infer (table ++ table) [zero,east] 0)).isNone

end I9.StaticControls
