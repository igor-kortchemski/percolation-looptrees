module

public import PercolationLooptrees.Defs.Exposure
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import PercolationLooptrees.Proofs.Proposition3_2
public import PercolationLooptrees.Proofs.Proposition3_4

/-!
# Section 3: Boltzmann triangulations with exposure and Galton–Watson trees

Statements of Proposition 3.2 and Proposition 3.4 (Lemma 3.5 and Proposition 3.6 are in
`PercolationLooptrees.Statements.Section3Trees`).
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees MeasureTheory Filter Topology Asymptotics
open scoped BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

/-- **Proposition 3.2** (corrected range). For every `a ∈ (0,1)` and every plane tree `t` with
`|t| ≥ 2`, `Q_a({T ∈ 𝕋^B : Tree(T) = t}) = (r_c(2a + γ)/2)^{|t|} GW_{μ∘_a,μ•}(t)`.

Correction: the paper states it for `|t| ≥ 1`. For the one-vertex tree the left side is `0` (every
`T ∈ 𝕋^B` has `#∂T ≥ 1`, so `|Tree(T)| = #∂T + 1 ≥ 2`) while the right side is
`(r_c(2a + γ)/2)(1 − ξ) = a r_c > 0`. -/
theorem proposition_3_2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : PlaneTree) (ht : 2 ≤ t.size) :
    Q a {T | treeOf T = t} =
      ENNReal.ofReal ((rc * (2 * a + gammaC) / 2) ^ t.size * twoTypeGW (muWhite a) muBlack t) := by
  exact Proofs.Proposition3_2.main ha0 ha1 t ht

/-- **Proposition 3.4.** For every fixed `p ≥ 1`, `Q_a(𝕋_{n,p}) ∼ K_a(p) n^{−5/2}` as `n → ∞`, where
`𝕋_{n,p}` is the set of triangulations with boundary of perimeter `p` with `n` vertices in total;
moreover `φ(k) ∼ (4/9) √(6/π) k³` as `k → ∞`. -/
theorem proposition_3_4 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p : ℕ) (hp : 1 ≤ p) :
    IsEquivalent atTop
        (fun n : ℕ => (Q a {T | T.perimeter = p ∧ T.totalVertexCount = n}).toReal)
        (fun n : ℕ => Ka a p * (n : ℝ) ^ (-(5 / 2 : ℝ))) ∧
      IsEquivalent atTop (fun k : ℕ => phi k)
        (fun k : ℕ => 4 / 9 * Real.sqrt (6 / Real.pi) * (k : ℝ) ^ 3) := by
  have _ha1 : a < 1 := ha1
  exact ⟨Proofs.Proposition3_4.Q_isEquivalent ha0 hp,
    Proofs.Proposition3_4.phi_equivalent⟩

end PercolationLooptrees
