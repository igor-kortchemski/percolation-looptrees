module

public import PercolationLooptrees.Proofs.Shared.PeelingHistory
public import PercolationLooptrees.Defs.LocalMaps

/-!
# Sealing rounds of a peeling exploration

Interface between the geometry of explored maps and exhaustion: a labelling of the hole vertices by
birth times, the sealing rounds it defines, and the properties of the labelling used by exhaustion.
-/

@[expose] public section

namespace PercolationLooptrees.Peeling

namespace History

/-- `h` seals radius `r` for the labelling `ages` (birth times of the hole vertices): every history
seals radius `0`, and `h` seals radius `r + 1` if some prefix `h.drop i` seals radius `r` and every
hole vertex of `h` was born after that prefix. -/
def SealsWith (ages : History → List ℕ) : ℕ → History → Prop
  | 0, _ => True
  | r + 1, h => ∃ i ≤ h.length, SealsWith ages r (h.drop i) ∧
      ∀ a ∈ ages h, (h.drop i).length < a

end History

/-- Properties of a birth-time labelling of the hole vertices along histories following `rule`, used
for exhaustion. A vertex born at the step producing a history of length `n` has label `n`; the initial
hole vertex (the root vertex) has label `0`. -/
structure AgeStructure (rule : History → ℕ) (ages : History → List ℕ) : Prop where
  /-- Labels are birth times. -/
  le_length : ∀ h, History.Follows rule h → ∀ a ∈ ages h, a ≤ h.length
  /-- No resurrection: after a step, a label is an old label or the label of the new vertex. -/
  mem_child : ∀ (h : History) (s : Step), History.Follows rule (s :: h) →
    ∀ a ∈ ages (s :: h), a ∈ ages h ∨ a = h.length + 1
  /-- The ear at the targeted vertex: on a hole of perimeter `p ≥ 2` the rule peels an edge at an
  oldest hole vertex `m`, and the step whose filled part is the single edge (no inner vertex)
  swallows `m` and creates nothing. -/
  ear : ∀ h, History.Follows rule h → 2 ≤ History.perim h →
    ∃ s : Step, s.ValidAt (History.perim h) ∧ s.pos = rule h ∧ s.cost = 0 ∧
      s.perimAfter (History.perim h) = History.perim h - 1 ∧
      ∃ m ∈ ages h, (∀ a ∈ ages h, m ≤ a) ∧ ∀ a ∈ ages (s :: h), a ∈ ages h ∧ a ≠ m

/-- A rooted map on a dart type as an undecorated dart map (all darts, root `root`). -/
def AMap.toDartMap {D : Type} (M : AMap D) : DartMap D Unit where
  darts := Set.univ
  edge := M.edge
  vertex := M.vertex
  deco := fun _ => ()
  root := some M.root

end PercolationLooptrees.Peeling
