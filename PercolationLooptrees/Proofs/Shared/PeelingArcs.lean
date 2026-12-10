module

public import PercolationLooptrees.Proofs.Shared.PeelingTree
public import PercolationLooptrees.Defs.Percolation

/-!
# Arc counts of an interface-following peeling

Interface between the combinatorics of the interface-following rule (CL-A) and the killing estimate (CL-B). The
colour of the vertex born at time `t` is `ξ t` (`t = 0`: the root vertex). `W ξ h` and `B ξ h` are the numbers of
white and black vertices on the hole of `h`. Convention: a split keeping the left part fills the right part, which
swallows `q - 1` white vertices; a split keeping the right part swallows `q - 1` black vertices.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open BGW.RandomMaps

namespace PercolationLooptrees.Peeling

/-- A finite colour prefix, extended by white. -/
def colourExtend {n : ℕ} (c : Fin n → Colour) (t : ℕ) : Colour :=
  if h : t < n then c ⟨t, h⟩ else .white

/-- The Bernoulli weight of a finite colour prefix. -/
def prefixWeight (a : ℝ) {n : ℕ} (c : Fin n → Colour) : ℝ≥0∞ :=
  ∏ i, if c i = .white then ENNReal.ofReal a else ENNReal.ofReal (1 - a)

/-- Both arcs are nonempty at every prefix of positive length. -/
def ArcAlive (W B : (ℕ → Colour) → History → ℕ) (ξ : ℕ → Colour) (h : History) : Prop :=
  ∀ i < h.length, 1 ≤ W ξ (h.drop i) ∧ 1 ≤ B ξ (h.drop i)

/-- Both arcs are nonempty after the first step. -/
def NiceStart (W B : (ℕ → Colour) → History → ℕ) (ξ : ℕ → Colour) (h : History) : Prop :=
  1 ≤ h.length ∧ 1 ≤ W ξ (h.drop (h.length - 1)) ∧ 1 ≤ B ξ (h.drop (h.length - 1))

/-- Arc dynamics of a colour-dependent peeling rule. -/
structure ArcStructure (rule : (ℕ → Colour) → History → ℕ) (W B : (ℕ → Colour) → History → ℕ) :
    Prop where
  local_rule : ∀ ξ ξ' h, (∀ t ≤ h.length, ξ t = ξ' t) → rule ξ h = rule ξ' h
  local_arcs : ∀ ξ ξ' h, (∀ t ≤ h.length, ξ t = ξ' t) → W ξ h = W ξ' h ∧ B ξ h = B ξ' h
  start : ∀ ξ (s : Step), History.Follows (rule ξ) [s] →
    (1 ≤ W ξ [s] ∧ 1 ≤ B ξ [s] ↔ s = .grow (rule ξ []) ∧ ξ 0 = .white ∧ ξ 1 = .black)
  start_one : ∀ ξ, ξ 0 = .white → ξ 1 = .black →
    W ξ [.grow (rule ξ [])] = 1 ∧ B ξ [.grow (rule ξ [])] = 1
  sum : ∀ ξ h, History.Follows (rule ξ) h → 1 ≤ W ξ h → 1 ≤ B ξ h →
    W ξ h + B ξ h = History.perim h
  grow : ∀ ξ h, History.Follows (rule ξ) h → 1 ≤ W ξ h → 1 ≤ B ξ h →
    W ξ (.grow (rule ξ h) :: h) = W ξ h + (if ξ (h.length + 1) = .white then 1 else 0) ∧
    B ξ (.grow (rule ξ h) :: h) = B ξ h + (if ξ (h.length + 1) = .black then 1 else 0)
  split_left : ∀ ξ h (a x q : ℕ) (V : SimpleBoundaryTriangulation x q),
    History.Follows (rule ξ) h → 1 ≤ W ξ h → 1 ≤ B ξ h →
    (Step.split (rule ξ h) a true x q V).ValidAt (History.perim h) →
    (q - 1 < W ξ h → W ξ (.split (rule ξ h) a true x q V :: h) = W ξ h - (q - 1) ∧
        B ξ (.split (rule ξ h) a true x q V :: h) = B ξ h) ∧
      (W ξ h ≤ q - 1 → W ξ (.split (rule ξ h) a true x q V :: h) = 0)
  split_right : ∀ ξ h (a x q : ℕ) (V : SimpleBoundaryTriangulation x q),
    History.Follows (rule ξ) h → 1 ≤ W ξ h → 1 ≤ B ξ h →
    (Step.split (rule ξ h) a false x q V).ValidAt (History.perim h) →
    (q - 1 < B ξ h → B ξ (.split (rule ξ h) a false x q V :: h) = B ξ h - (q - 1) ∧
        W ξ (.split (rule ξ h) a false x q V :: h) = W ξ h) ∧
      (B ξ h ≤ q - 1 → B ξ (.split (rule ξ h) a false x q V :: h) = 0)

/-- Weight of the coloured histories of length `n` that are still alive. -/
def aliveMass (a : ℝ) (rule : (ℕ → Colour) → History → ℕ) (W B : (ℕ → Colour) → History → ℕ)
    (n : ℕ) : ℝ≥0∞ :=
  ∑' c : Fin (n + 1) → Colour, prefixWeight a c *
    ∑' e : {e : History // e.length = n ∧ History.Follows (rule (colourExtend c)) e ∧
        ArcAlive W B (colourExtend c) e}, peelWeight (rule (colourExtend c)) e.1

/-- Weight of the coloured histories of length `n` with a nice start. -/
def startMass (a : ℝ) (rule : (ℕ → Colour) → History → ℕ) (W B : (ℕ → Colour) → History → ℕ)
    (n : ℕ) : ℝ≥0∞ :=
  ∑' c : Fin (n + 1) → Colour, prefixWeight a c *
    ∑' e : {e : History // e.length = n ∧ History.Follows (rule (colourExtend c)) e ∧
        NiceStart W B (colourExtend c) e}, peelWeight (rule (colourExtend c)) e.1

end PercolationLooptrees.Peeling
