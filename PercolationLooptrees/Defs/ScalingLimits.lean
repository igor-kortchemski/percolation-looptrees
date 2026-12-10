module

public import PercolationLooptrees.Defs.UIPT
public import BGW.RandomMaps.ScoopLawAuxCore
public import BGW.Looptrees.StableConvergence
public import BGW.Looptrees.CircleLimit
public import BGW.Combinatorics.Dissection.GaussianLimit
public import BGW.MetricMeasure.RootedScalingBase
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Scaling limits of the hull boundary (Section 1: Theorems 1.2 and 1.3)

Definitions for Theorems 1.2 and 1.3 of N. Curien and I. Kortchemski, *Percolation on random
triangulations and stable looptrees* (proofs in Section 4.3).

* The Gromov–Hausdorff space `GHSpace` (Mathlib) carries its **Borel** σ-algebra (declared here;
  the library only uses local instances, all equal to `borel GHSpace`).
* `ghScale c X`: the GH class `c · X` (distances multiplied by `c > 0`); the one-point class for
  `c ≤ 0` (convention: `0 · X` is a point; negative factors are never used). The library's scaling
  (`GaussianLimitAux.ghScale`) is private.
* `ConvergesInDistribution P L`: `∫ f dP_n → ∫ f dL` for every bounded continuous `f`, i.e. weak
  convergence (the definition of convergence in distribution when the `P_n` and `L` are probability
  measures; a junk `P_n`, e.g. zero, fails the test `f = 1`).
* `whiteHullLawGivenPerimeter ν n`: the law of `H°_a(n)`, the white hull `H°` under the percolated
  UIPT conditioned on `{nice, #∂H° = n, |H°| < ∞}` (Section 1). It is a law on finite hulls
  (`ExposureBoundaryMap`), defined through its masses `P(H° = h | ·)`, so no measurability of the hull
  map is needed. By Proposition 4.2 it equals `Q_a(· | #∂T = n)` (`whiteHullLawGivenPerimeter_eq`).
* `scaledBoundaryLaw P s`: the law of `s · ∂H` for `H ∼ P`, where `∂H` is the boundary of `H` as a
  compact metric space: its exterior vertices with the graph distance of the boundary graph (the
  library's `scoopGH`, which by the paper's remark in Section 2.3 is the same metric space as the
  scooped-out triangulation `Scoop(H)`; `†` is the one-point space).
* `nuA a = ν_a` (Section 3.2, *Application*), its generating function `genFunA a = F_a`, the tilting
  parameter `tiltParam a = λ_a` (eq. `def:lambdaa`: `λ F_a'(λ) = F_a(λ)`, `λ ∈ (0,1)`), the tilted
  critical law `nuTilde a = ν̃_a` (generating function `z ↦ F_a(λ_a z)/F_a(λ_a)`), its variance
  `sigmaTildeSq a = σ̃_a²` and even mass `nuTildeEven a = ν̃_a(2ℤ₊)`, and the constant `Ca a = C_a`
  of eq. `eq:Ca`.

Limits (library): the circle `C_1` of length `1` scaled by `C`, `BGW.Looptrees.circleGH C`; the
stable looptree `𝓛_{3/2}` (Laplace exponent `λ^{3/2}`, the normalization of [CK13]),
`BGW.Looptrees.looptreeLaw (3/2)`; the law of `C · 𝒯_𝐞` (the tree coded by the normalized Brownian
excursion `𝐞`, as in the paper, i.e. half of Aldous' CRT `𝒯_{2𝐞}`),
`BGW.Combinatorics.Dissection.scaledCrtGHLaw C`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology GromovHausdorff
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete BoundedContinuousFunction

namespace PercolationLooptrees

/-! ### Gromov–Hausdorff space: Borel σ-algebra and scaling -/

/-- The Borel σ-algebra of the Gromov–Hausdorff space. -/
instance ghSpaceMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

instance ghSpaceBorelSpace : BorelSpace GHSpace := ⟨rfl⟩

/-- Scaling of a GH class: `c · X` is the isometry class of `X` with all distances multiplied by
`c`, for `c > 0` (represented on the canonical representative `X.Rep`); for `c ≤ 0` it is the
one-point class (convention). -/
def ghScale (c : ℝ) (X : GHSpace) : GHSpace :=
  if h : 0 < c then toGHSpace (BGW.MetricMeasure.ScaledMetric ⟨c, h⟩ X.Rep)
  else toGHSpace PUnit.{1}

/-- Convergence in distribution (weak convergence): the integrals of every bounded continuous
function converge. -/
def ConvergesInDistribution {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : ℕ → Measure X) (L : Measure X) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂P n) atTop (𝓝 (∫ x, f x ∂L))

/-! ### The conditioned hull `H°_a(n)` and its boundary -/

/-- The law of `H°_a(n)` (Section 1): the white hull of the percolated UIPT of law `ν`, conditioned
on the event that the percolation is nice, `#∂H° = n` and `|H°| < ∞`, as a law on finite hulls
(`h` ranges over `ExposureBoundaryMap`; `†` is the hull of an isolated origin). -/
def whiteHullLawGivenPerimeter (ν : Measure (LocalMap Colour)) (n : ℕ) :
    Measure ExposureBoundaryMap :=
  Measure.sum fun h : ExposureBoundaryMap =>
    ProbabilityTheory.cond ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ M.IsWhiteHullFinite}
      {M | M.IsWhiteHull h} • Measure.dirac h

/-- The law of `s · ∂H` (as a GH class) for a random finite hull `H` of law `P`: `∂H` is the set of
exterior vertices of `H` with the graph distance of its boundary (`scoopGH`). -/
def scaledBoundaryLaw (P : Measure ExposureBoundaryMap) (s : ℝ) : Measure GHSpace :=
  P.map fun T => ghScale s (scoopGH T)

/-! ### The offspring law `ν_a`, its critical tilt and the constant `C_a` -/

/-- `ν_a` (Section 3.2, *Application*): `ν_a(0) = 2a/(γ + 2a)`, `ν_a(k) = 2 q_k/(r_c(γ + 2a))`
(`k ≥ 1`), the image of `GW_{μ∘_a, μ•}` under the Janson–Stefánsson map (Proposition 3.6 with
`λ = ξ`, `μ = μ•`). -/
def nuA (a : ℝ) : ℕ → ℝ := nuJS (xi a) muBlack

/-- The generating function `F_a(z) = Σ_k ν_a(k) z^k` (eq. `eq:nua` gives its closed form). -/
def genFunA (a z : ℝ) : ℝ := ∑' k : ℕ, nuA a k * z ^ k

/-- `λ_a` (eq. `def:lambdaa`): the unique `λ ∈ (0, 1)` with `λ F_a'(λ) = F_a(λ)`, i.e. such that the
tilted law `ν_a(k) λ^k / F_a(λ)` has mean `1`. It exists and is unique for `0 < a < 1/2`
([Jan12, Section 4]); chosen by `Classical.epsilon` (junk otherwise). -/
def tiltParam (a : ℝ) : ℝ :=
  Classical.epsilon fun l : ℝ =>
    0 < l ∧ l < 1 ∧ ∑' k : ℕ, (k : ℝ) * nuA a k * l ^ k = genFunA a l

/-- The critical tilted offspring law `ν̃_a(k) = ν_a(k) λ_a^k / F_a(λ_a)`, whose generating function
is `z ↦ F_a(λ_a z)/F_a(λ_a)`. -/
def nuTilde (a : ℝ) (k : ℕ) : ℝ := nuA a k * tiltParam a ^ k / genFunA a (tiltParam a)

/-- The mean of `ν̃_a` (equal to `1` for `0 < a < 1/2`). -/
def nuTildeMean (a : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * nuTilde a k

/-- `σ̃_a²`: the variance of `ν̃_a`. -/
def sigmaTildeSq (a : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k

/-- `ν̃_a(2ℤ₊) = ν̃_a(0) + ν̃_a(2) + ν̃_a(4) + ⋯`. -/
def nuTildeEven (a : ℝ) : ℝ := ∑' k : ℕ, if k % 2 = 0 then nuTilde a k else 0

/-- The constant `C_a` of Theorem 1.2 (eq. `eq:Ca`):
`C_a = (2a − 1)/(√3 − 1 + 2a)` for `1/2 < a < 1` (the asymptotic proportion `1 − F_a'(1)` of the
maximal degree), and `C_a = (2/σ̃_a) · (1/4)(σ̃_a² + ν̃_a(2ℤ₊))` for `0 < a < 1/2` (the constant of
[CHK13, Theorem 14] for the contracted looptree of a critical finite-variance tree). At `a = 1/2` the
paper uses no `C_a` (the limit is `3^{−1/3} 𝓛_{3/2}`); the value `0` there is a convention.

The proof of Theorem 1.2 in the paper prints `σ̃_a` instead of `σ̃_a²` inside the bracket; eq. `eq:Ca`
and Theorem 1.3 use `σ̃_a²`, which is the value used here. -/
def Ca (a : ℝ) : ℝ :=
  if 1 / 2 < a then (2 * a - 1) / (Real.sqrt 3 - 1 + 2 * a)
  else if a < 1 / 2 then
    2 / Real.sqrt (sigmaTildeSq a) * (1 / 4 * (sigmaTildeSq a + nuTildeEven a))
  else 0

end PercolationLooptrees
