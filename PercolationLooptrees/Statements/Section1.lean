module

public import PercolationLooptrees.Defs.ScalingLimits
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import PercolationLooptrees.Proofs.ContinuousGhScale
public import PercolationLooptrees.Proofs.WhiteHullLawGivenPerimeterEq
public import PercolationLooptrees.Proofs.GenFunAEq
public import PercolationLooptrees.Proofs.TiltParamSpec
public import PercolationLooptrees.Proofs.CaEqOneSubMean
public import PercolationLooptrees.Proofs.Theorem12Supercritical
public import PercolationLooptrees.Proofs.Theorem12Critical
public import PercolationLooptrees.Proofs.Theorem12Subcritical
public import PercolationLooptrees.Proofs.Theorem13

/-!
# Statements: Theorems 1.2 and 1.3 (scaling limits of the hull boundary)

Every statement is proved; each body calls its helper in `PercolationLooptrees.Proofs`. Proofs in Section 4.3
of the paper.

`H°_a(n)` is the white hull of the percolated UIPT conditioned on `{nice, #∂H° = n, |H°| < ∞}`
(`whiteHullLawGivenPerimeter ν n`, a law on finite hulls); `∂H°_a(n)` is its boundary seen as a
compact metric space (exterior vertices, graph distance of the boundary graph, `scoopGH`), and
`s · ∂H` is its GH class with distances multiplied by `s` (`scaledBoundaryLaw`). Convergence in
distribution for the Gromov–Hausdorff topology is `ConvergesInDistribution` (bounded continuous test
functions on `GHSpace` with its Borel σ-algebra).
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology Asymptotics GromovHausdorff
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

/-! ### Supporting statements -/

/-- Scaling a GH class by `c` is continuous (it is `c`-Lipschitz for `c > 0`), so the pushforward
limit law in Theorem 1.2 (ii) is a genuine image measure. -/
theorem continuous_ghScale (c : ℝ) : Continuous (ghScale c) := by
  exact Proofs.ContinuousGhScale.continuous_ghScale_aux c

/-- The law of `H°_a(n)` is `Q_a(· | #∂T = n)` (Section 4.3, first paragraph; a consequence of
Proposition 4.2). In particular the conditioning event has positive probability. -/
theorem whiteHullLawGivenPerimeter_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) {n : ℕ} (hn : 1 ≤ n) :
    whiteHullLawGivenPerimeter ν n = ProbabilityTheory.cond (Q a) {T | T.perimeter = n} := by
  exact Proofs.WhiteHullLawGivenPerimeterEq.main ha0 ha1 hμ hν hn

/-- Eq. `eq:nua`: the generating function of `ν_a` is
`F_a(z) = (2a − 1 + √3 z + (1 − z)^{3/2}) / (2a − 1 + √3)` on `[−1, 1]`. -/
theorem genFunA_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    genFunA a z =
      (2 * a - 1 + Real.sqrt 3 * z + (1 - z) ^ (3 / 2 : ℝ)) / (2 * a - 1 + Real.sqrt 3) := by
  exact Proofs.GenFunAEq.genFunA_eq_aux ha0 ha1 hz0 hz1

/-- For `0 < a < 1/2` the tilting parameter `λ_a` exists (eq. `def:lambdaa`) and the tilted law
`ν̃_a` is a critical probability distribution with finite positive variance. -/
theorem tiltParam_spec {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    0 < tiltParam a ∧ tiltParam a < 1 ∧ HasSum (nuTilde a) 1 ∧ nuTildeMean a = 1 ∧
      0 < sigmaTildeSq a := by
  exact Proofs.TiltParamSpec.main ha0 ha1

/-- For `1/2 < a < 1`, `C_a = 1 − Σ_i i ν_a(i)` (the limit of `Δ_n / n` in the proof of
Theorem 1.2 (i)), which is the closed form of eq. `eq:Ca`. -/
theorem Ca_eq_one_sub_mean {a : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1) :
    Ca a = 1 - ∑' i : ℕ, (i : ℝ) * nuA a i := by
  exact PercolationLooptrees.Proofs.CaEqOneSubMean.main ha0 ha1

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2 (i)**, `1/2 < a < 1`: `n^{−1} · ∂H°_a(n) → C_a · 𝒞_1` in distribution for the
Gromov–Hausdorff topology, where `C_a · 𝒞_1` is the circle of length `C_a > 0`
(`circleGH (C_a)`, the unit-length circle with distances multiplied by `C_a`). -/
theorem theorem_1_2_supercritical {a : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    0 < Ca a ∧
      ConvergesInDistribution
        (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ)⁻¹))
        (Measure.dirac (BGW.Looptrees.circleGH (Ca a))) := by
  exact Proofs.Theorem12Supercritical.theorem_1_2_supercritical_of_hullLaw ha0 ha1
    (fun n hn => whiteHullLawGivenPerimeter_eq (by linarith) ha1 hμ hν hn)

/-- **Theorem 1.2 (ii)** (corrected constant), `a = 1/2`:
`n^{−2/3} · ∂H°_{1/2}(n) → 3^{−1/3} · 𝓛_{3/2}` in distribution for the Gromov–Hausdorff topology,
`𝓛_{3/2}` being the stable looptree of index `3/2` (normalization of [CK13]: Laplace exponent
`λ^{3/2}`).

Correction: the paper prints `3^{1/3}`, obtained from eq. `eq:invprinc`, whose constant should be
`(c |Γ(−α)|)^{1/α}` (not `^{−1/α}`): the Łukasiewicz path of a tree with `μ_k ∼ c k^{−1−α}` is
normalized by `(c |Γ(−α)| n)^{1/α}`. Here `ν(k) ∼ (√3/(4√π)) k^{−5/2}`, `|Γ(−3/2)| = 4√π/3`, so
`c |Γ(−3/2)| = 3^{−1/2}` and the constant is `(3^{−1/2})^{2/3} = 3^{−1/3}`. -/
theorem theorem_1_2_critical {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation (1 / 2) μ ν) :
    ConvergesInDistribution
      (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ) ^ (-(2 / 3 : ℝ))))
      ((BGW.Looptrees.looptreeLaw (3 / 2) : Measure GHSpace).map
        (ghScale ((3 : ℝ) ^ (-(1 / 3 : ℝ))))) := by
  exact Proofs.Theorem12Critical.theorem_1_2_critical_of_hullLaw
    (fun n hn => whiteHullLawGivenPerimeter_eq (by norm_num) (by norm_num) hμ hν hn)

/-- **Theorem 1.2 (iii)**, `0 < a < 1/2`: `n^{−1/2} · ∂H°_a(n) → C_a · 𝒯_𝐞` in distribution for the
Gromov–Hausdorff topology, with `C_a > 0` given by eq. `eq:Ca`, and `𝒯_𝐞` the tree coded by the
normalized Brownian excursion `𝐞` (as in the paper: half of Aldous' CRT `𝒯_{2𝐞}`; the library's
`scaledCrtGHLaw C` is the law of `C · 𝒯_𝐞`). -/
theorem theorem_1_2_subcritical {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    ∃ hC : 0 < Ca a,
      ConvergesInDistribution
        (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ) ^ (-(1 / 2 : ℝ))))
        (BGW.Combinatorics.Dissection.scaledCrtGHLaw (Ca a) hC : Measure GHSpace) := by
  exact Proofs.Theorem12Subcritical.theorem_1_2_subcritical_of ha0 ha1
    (fun n hn => whiteHullLawGivenPerimeter_eq ha0 (by linarith) hμ hν hn)
    (Proofs.Theorem12Subcritical.htree_of ha0 ha1)

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3** (near-critical scaling constants):
`C_a ∼ (2/√3)(a − 1/2)` as `a ↓ 1/2`, and `C_a ∼ (3^{3/4}/8)(1/2 − a)^{−1/2}` as `a ↑ 1/2`. -/
theorem theorem_1_3 :
    IsEquivalent (𝓝[>] (1 / 2 : ℝ)) Ca (fun a => 2 / Real.sqrt 3 * (a - 1 / 2)) ∧
      IsEquivalent (𝓝[<] (1 / 2 : ℝ)) Ca
        (fun a => (3 : ℝ) ^ (3 / 4 : ℝ) / 8 * (1 / 2 - a) ^ (-(1 / 2 : ℝ))) := by
  exact Proofs.Theorem13.theorem_1_3_aux

end PercolationLooptrees
