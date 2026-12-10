module

public import PercolationLooptrees.Proofs.Shared.Peeling

/-!
# Peeling histories

Data of the peeling exploration used to construct the UIPT: a history is the list of the peeling
steps performed so far, newest first.
-/

@[expose] public section

namespace PercolationLooptrees.Peeling

open BGW.RandomMaps

/-- One peeling step on a hole of perimeter `p`, at the boundary position `k` (the hole is rerooted
by `reroot k` before the root-edge decomposition `rootPeelEquiv`). -/
inductive Step : Type where
  /-- Case (A): the third vertex of the peeled triangle is new; the perimeter grows by one. -/
  | grow (k : ℕ)
  /-- Case (B) with `a`: the hole splits into a left part of perimeter `a + 1` and a right part of
  perimeter `p - a`. If `keepLeft`, the left part stays a hole and the right part is filled by `V`
  (`q = p - a`); otherwise the right part stays a hole and the left part is filled by `V`
  (`q = a + 1`). `x` is the number of inner vertices of `V`. -/
  | split (k a : ℕ) (keepLeft : Bool) (x q : ℕ) (V : SimpleBoundaryTriangulation x q)

namespace Step

/-- The peeled position. -/
def pos : Step → ℕ
  | grow k => k
  | split k _ _ _ _ _ => k

/-- The perimeter of the hole after the step, from the perimeter `p` before it. -/
def perimAfter (p : ℕ) : Step → ℕ
  | grow _ => p + 1
  | split _ a true _ _ _ => a + 1
  | split _ a false _ _ _ => p - a

/-- The number of vertices removed from the unexplored part by the step. -/
def cost : Step → ℕ
  | grow _ => 1
  | split _ _ _ x _ _ => x

/-- The step can be performed on a hole of perimeter `p`. -/
def ValidAt (p : ℕ) : Step → Prop
  | grow _ => True
  | split _ a keepLeft _ q _ => a < p ∧ q = if keepLeft then p - a else a + 1

end Step

/-- A peeling history, newest step first. -/
abbrev History : Type := List Step

namespace History

/-- The perimeter of the hole (the initial hole is the external face of a 1-gon). -/
def perim : History → ℕ
  | [] => 1
  | s :: h => s.perimAfter (perim h)

/-- The number of vertices of the explored part that are not on the hole. -/
def cost : History → ℕ
  | [] => 0
  | s :: h => cost h + s.cost

/-- `h` is a valid history whose positions are the ones chosen by `rule`. -/
def Follows (rule : History → ℕ) : History → Prop
  | [] => True
  | s :: h => Follows rule h ∧ s.ValidAt (perim h) ∧ s.pos = rule h

end History

end PercolationLooptrees.Peeling
