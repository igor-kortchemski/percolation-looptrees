module

public import BGW.RandomMaps.ScoopBoltzmannTriangulation
public import BGW.Looptrees.Cactus
public import BGW.Looptrees.Discrete
public import BGW.Multitype.TwoType.GeometricReduction

/-!
# Boltzmann triangulations with exposure (Section 3 of the paper)

Definitions of Section 2.4 and Section 3 of N. Curien and I. Kortchemski, *Percolation on random
triangulations and stable looptrees*: the constants `r_c`, `γ`, `ξ`, the counts `w_{n,p}`, the
weights `q_k`, the constants `C_p`, the measure `Q_a` (Definition 3.1), the offspring laws
`μ^•`, `μ^∘_a`, the two-type Galton–Watson weight, and the function `φ` and constant `K_a(p)` of
Proposition 3.4.

Maps are those of the library `random-trees-lean` (`BGW.RandomMaps`): a triangulation with
(general) boundary is a rooted planar map in which every face other than the external face (the
face on the right of the root edge) is a triangle; loops and multiple edges are allowed. The type
`BGW.RandomMaps.ExposureBoundaryMap` is `Option (Σ m, BoundaryMap m)`, where `none` is the vertex
map (one vertex, no edge, perimeter `0`). The paper's set `𝕋^B` is the set of `some T` with `T` a
triangulation; `Q_a` gives no mass to `none` or to non-triangulations.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees MeasureTheory
open scoped BGW.RandomMaps.ExposureDiscrete ENNReal

namespace PercolationLooptrees

/-- The critical radius `r_c = 1/√432 = 1/(12√3)` (Section 2.4). -/
def rc : ℝ := 1 / Real.sqrt 432

/-- `γ = √3 − 1` (Section 3.1). -/
def gammaC : ℝ := Real.sqrt 3 - 1

/-- `ξ = γ/(γ + 2a)` (Section 3.1). -/
def xi (a : ℝ) : ℝ := gammaC / (gammaC + 2 * a)

/-- `w_{n,p}`: the number of rooted triangulations with simple boundary of perimeter `p` and `n`
inner vertices (Section 2.4). The single edge is the triangulation of perimeter `2` with no inner
vertex (the convention `𝕋_{2,2}` of Section 2.3). -/
def w (n p : ℕ) : ℕ := Nat.card (SimpleBoundaryTriangulation n p)

/-- `q_k = 12^{-k} Σ_n w_{n,k} r_c^n` (eq:defqk). -/
def q (k : ℕ) : ℝ := (12 : ℝ)⁻¹ ^ k * ∑' n : ℕ, (w n k : ℝ) * rc ^ n

/-- `C_p = 3^{p−2} p (2p)! / (4 √(2π) (p!)²)` (eq:equiwnp). -/
def Cp (p : ℕ) : ℝ :=
  (3 : ℝ) ^ ((p : ℤ) - 2) * p * (2 * p).factorial / (4 * Real.sqrt (2 * Real.pi) * (p.factorial : ℝ) ^ 2)

/-- A triangulation with (general) boundary, i.e. an element of `𝕋^B` (the vertex map `none` is
not one). -/
def IsTriangulationWithBoundary : ExposureBoundaryMap → Prop
  | none => False
  | some T => T.2.IsTriangulation

/-- The weight `Q_a(T) = r_c^{#V(T)} 12^{−#∂T} a^{#𝓔(T)}` of Definition 3.1 (zero off triangulations).
Here `#V` is the total number of vertices, `#∂T` the perimeter, and `#𝓔(T)` the number of exterior
(exposed) vertices. -/
def exposureWeight (a : ℝ) (T : ExposureBoundaryMap) : ℝ≥0∞ := by
  classical
  exact if IsTriangulationWithBoundary T then
    ENNReal.ofReal (rc ^ T.totalVertexCount * (12 : ℝ)⁻¹ ^ T.perimeter * a ^ T.exposedVertexCount)
  else 0

/-- **Definition 3.1.** The critical Boltzmann measure with exposure `a`, `Q_a`, on triangulations
with boundary. -/
def Q (a : ℝ) : Measure ExposureBoundaryMap :=
  Measure.sum fun T => exposureWeight a T • Measure.dirac T

/-- The tree of components `Tree(T)` of Section 2.3 (the one-vertex tree for the vertex map). -/
abbrev treeOf (T : ExposureBoundaryMap) : PlaneTree := T.scoopTree

/-- The two-type Galton–Watson weight
`GW_{μ∘,μ•}(t) = ∏_{u ∈ •(t)} μ•(k_u) ∏_{u ∈ ∘(t)} μ∘(k_u)` (Section 3.1): vertices at even height
are white, at odd height black. -/
def twoTypeGW (μw μb : ℕ → ℝ) (t : PlaneTree) : ℝ :=
  (∏ᶠ u : BlackVertex t, μb (childCount t u.1.1)) * ∏ᶠ u : WhiteVertex t, μw (childCount t u.1.1)

/-- The one-type Galton–Watson weight `GW_ν(t) = ∏_{u ∈ t} ν(k_u)`. -/
def gwWeight (ν : ℕ → ℝ) (t : PlaneTree) : ℝ := ∏ u : t.Vertex, ν (childCount t u.1)

/-- The normalizing constant `Z_• = Σ_{j ≥ 0} q_{j+1}` (Section 3.1). -/
def Zbullet : ℝ := ∑' j : ℕ, q (j + 1)

/-- `μ^•(j) = q_{j+1}/Z_•` (Section 3.1). -/
def muBlack (j : ℕ) : ℝ := q (j + 1) / Zbullet

/-- `μ^∘_a(j) = (1 − ξ) ξ^j` (Section 3.1). -/
def muWhite (a : ℝ) (j : ℕ) : ℝ := (1 - xi a) * xi a ^ j

/-- `φ(k) = C_{k+1}/(12^{k+1} q_{k+1})` (Proposition 3.4). -/
def phi (k : ℕ) : ℝ := Cp (k + 1) / ((12 : ℝ) ^ (k + 1) * q (k + 1))

/-- `K_a(p) = (r_c(γ + 2a)/2)^{p+1} GW_{μ∘_a,μ•}[Σ_{u ∈ •(τ)} φ(k_u) 1_{|τ| = p+1}]`
(Proposition 3.4). -/
def Ka (a : ℝ) (p : ℕ) : ℝ :=
  (rc * (gammaC + 2 * a) / 2) ^ (p + 1) *
    ∑' t : {t : PlaneTree // t.size = p + 1},
      twoTypeGW (muWhite a) muBlack t.1 * ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1)

/-- The offspring law `ν` of Proposition 3.6: `ν_0 = 1 − λ`, `ν_k = λ μ_{k−1}` (`k ≥ 1`). -/
def nuJS (lam : ℝ) (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - lam
  | k + 1 => lam * μ k

/-- The Janson–Stefánsson bijection `𝒢` of Section 3.2, from the library (`jsCollapseEven`):
white (even-height) vertices become leaves and black vertices with `k` children become vertices
with `k + 1` children. -/
abbrev jsBijection : PlaneTree ≃ PlaneTree := BGW.Multitype.TwoType.jsCollapseEquiv

end PercolationLooptrees
