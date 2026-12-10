module

public import PercolationLooptrees.Proofs.Proposition42

/-!
# Proposition 4.2 for the vertex map
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology Asymptotics
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete Classical

namespace PercolationLooptrees.Proofs.Proposition42VertexMap

/-- Proposition 4.2 for `h = †`, obtained from the unified hull form. -/
theorem main_of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) = if N ≤ 2 then 0 else w (N - 1) 1)
    (hweighted : ∀ (N : ℕ) (h : ExposureBoundaryMap), IsHullMap h → ∀ m : ℕ,
      0 < h.perimeter + m →
      ∑' b : BallType Colour,
          (if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
              b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0) =
        ENNReal.ofReal (a ^ h.exposedVertexCount * ((h.perimeter + m).choose h.perimeter : ℝ)) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
              then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0))
    (hloc : ∀ (h : ExposureBoundaryMap) (m : ℕ), ∃ (R : ℕ) (S : Set (BallType Colour)),
      (∀ b : BallType Colour, b.IsColouredTriangulation →
        (b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞) ↔ b.truncate R ∈ S)) ∧
      ∀ M : LocalMap Colour, M.IsTriangulationLimit →
        (M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞) ↔ M.ball R ∈ S))
    (h34 : ∀ p : ℕ, 1 ≤ p → IsEquivalent atTop
      (fun n : ℕ => (Q (1 - a) {T | T.perimeter = p ∧ T.totalVertexCount = n}).toReal)
      (fun n : ℕ => Ka (1 - a) p * (n : ℝ) ^ (-(5 / 2 : ℝ))))
    (m : ℕ) (hm : 1 ≤ m) :
    ν {M | M.IsNice ∧ M.IsWhiteHull none ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ m * Ka (1 - a) m) *
        Qhull a {none} := by
  simpa using Proposition42.core_of ha0 ha1 hμ hν hfin hcap hweighted hloc h34
    (none : ExposureBoundaryMap) (Or.inl rfl) m hm

/-- Proposition 4.2 for the vertex map. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (m : ℕ) (hm : 1 ≤ m) :
    ν {M | M.IsNice ∧ M.IsWhiteHull none ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ m * Ka (1 - a) m) *
        Qhull a {none} := by
  simpa using Proposition42.core ha0 ha1 hμ hν (none : ExposureBoundaryMap) (Or.inl rfl) m hm

end PercolationLooptrees.Proofs.Proposition42VertexMap
