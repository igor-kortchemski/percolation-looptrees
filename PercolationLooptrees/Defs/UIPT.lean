module

public import PercolationLooptrees.Defs.Percolation
public import PercolationLooptrees.Defs.Exposure
public import Mathlib.Probability.UniformOn

/-!
# The uniform infinite planar triangulation (type I) and critical Boltzmann triangulations

Definitions of Section 1 (`eq:charT`), Section 4.1 and Section 5.1 of N. Curien and
I. Kortchemski, *Percolation on random triangulations and stable looptrees*.

* `sphereTriangulations N`: the set `𝕋_N` of rooted triangulations of the sphere with `N` vertices,
  type I (loops and multiple edges allowed): the library's boundary maps all of whose faces are
  triangles, i.e. triangulations with boundary of perimeter `3`.
* `uniformTriangulation N`: the uniform law on `𝕋_N`.
* `IsUIPT μ`: `μ` is a probability measure on the local space and, for every radius `r`, the law of
  the ball `[T_N]_r` converges to the law of `[T_∞]_r` (`eq:charT`). Ball types are countable and
  discrete, so convergence in distribution is convergence of the probability of each ball type.
  Existence (`exists_uipt`) and uniqueness (`IsUIPT.unique`) are proved in `Statements/Section4`;
  results on the UIPT are stated for every `μ` with `IsUIPT μ`.
* `boltzmannLaw`: the critical Boltzmann law `P_b(T) ∝ r_c^{#V(T)}` on finite triangulations of the
  sphere (Section 5.1).
* Possible hulls: `IsHullMap` (`𝕋^B ∪ {†}`), `BallType.IsHullShaped` (finite, coloured, `†`
  included with perimeter `0`), `LocalMap.IsHullShaped` (possibly infinite), and the hull weight
  `Qhull a = Q a + r_c a · δ_†`.

Deviation: `eq:charT` uses the ball `B_r(m)` of the edges and vertices at distance `≤ r` from the
root vertex; here Curien's ball `[m]_r` (edges with an endpoint at distance `< r`) is used. Since
`[m]_r ⊆ B_r(m) ⊆ [m]_{r+1}` and each is a function of the next, the two families of convergences
are equivalent.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

/-- A rooted triangulation of the sphere (type I): every face, including the one on the right of the
root, is a triangle. -/
def IsSphereTriangulation (T : ExposureBoundaryMap) : Prop :=
  IsTriangulationWithBoundary T ∧ T.perimeter = 3

/-- `𝕋_N`: the rooted triangulations of the sphere with `N` vertices (finite set). -/
def sphereTriangulations (N : ℕ) : Set ExposureBoundaryMap :=
  {T | IsSphereTriangulation T ∧ T.totalVertexCount = N}

/-- `T_N`: the uniform law on `𝕋_N`. -/
def uniformTriangulation (N : ℕ) : Measure ExposureBoundaryMap :=
  ProbabilityTheory.uniformOn (sphereTriangulations N)

/-- **The UIPT** (Section 1, `eq:charT`): `μ` is a probability measure on the local space of rooted
maps such that, for every `r`, `[T_N]_r → [T_∞]_r` in distribution as `N → ∞`. -/
def IsUIPT (μ : Measure (LocalMap Unit)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (r : ℕ) (b : BallType Unit),
      Tendsto (fun N : ℕ => uniformTriangulation N {T | (ballOf T).truncate r = b}) atTop
        (𝓝 (μ {M | M.ball r = b}))

/-- A finite coloured triangulation of the sphere with a vertex colouring. -/
def BallType.IsColouredTriangulation (b : BallType Colour) : Prop :=
  IsSphereTriangulation b.shape ∧ b.IsVertexColouring

/-- The possible finite hulls: the finite triangulations with boundary (`𝕋^B`) and the vertex map
`†` (`none`, perimeter `0`). The hull of an origin with no cluster edge is `†`, which is not in the
paper's `𝕋^B` (nor in `IsTriangulationWithBoundary`, nor charged by `Q`). -/
def IsHullMap (T : ExposureBoundaryMap) : Prop :=
  T = none ∨ IsTriangulationWithBoundary T

/-- A possible finite hull of colour `c` and perimeter `n` (Section 2.2): either the vertex map `†`
(then `n = 0`; its single vertex carries no recorded colour, it has colour `c` by construction), or
a finite triangulation with boundary of perimeter `n`, vertex-coloured, all of whose boundary
vertices have colour `c`. -/
def BallType.IsHullShaped (c : Colour) (n : ℕ) (b : BallType Colour) : Prop :=
  (b.shape = none ∧ n = 0) ∨
    (IsTriangulationWithBoundary b.shape ∧ b.shape.perimeter = n ∧ b.IsVertexColouring ∧
      b.BoundaryHasColour c)

/-- A possible (finite or infinite) hull of colour `c` and perimeter `n`, in the local space: either
the vertex map `†` (`n = 0`), or a rooted map whose external face (the face of `edge ρ`, on the right
of the root) has degree `n ≥ 1` and all of whose other faces are triangles (a possibly infinite
triangulation with boundary; planarity and local finiteness are automatic in the local space), with
a vertex colouring giving colour `c` to all the boundary vertices. -/
def LocalMap.IsHullShaped (c : Colour) (n : ℕ) (H : LocalMap Colour) : Prop :=
  (H = LocalMap.vertexMap ∧ n = 0) ∨
    ∃ ρ, H.realize.root = some ρ ∧ 0 < n ∧
      Function.minimalPeriod H.realize.face (H.realize.edge ρ) = n ∧
      (∀ d ∈ H.realize.darts, ¬ H.realize.SameFace (H.realize.edge ρ) d →
        Function.minimalPeriod H.realize.face d = 3) ∧
      H.realize.IsVertexColouring ∧ H.realize.BoundaryHasColour c

/-- `M` is in the closure of the finite coloured triangulations of the sphere: each of its balls is a
ball of some finite coloured triangulation. The percolated UIPT is supported by this closed set. -/
def LocalMap.IsTriangulationLimit (M : LocalMap Colour) : Prop :=
  ∀ r, ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate r = M.ball r

/-- The weight `r_c^{#V(T)}` of a finite triangulation of the sphere (zero otherwise). -/
def boltzmannWeight (T : ExposureBoundaryMap) : ℝ≥0∞ := by
  classical
  exact if IsSphereTriangulation T then ENNReal.ofReal (rc ^ T.totalVertexCount) else 0

/-- The partition function `Σ_{T ∈ 𝕋} r_c^{#V(T)}` of Section 5.1. -/
def boltzmannPartition : ℝ≥0∞ := ∑' T, boltzmannWeight T

/-- The critical Boltzmann law `P_b(T) = r_c^{#V(T)} / Σ_t r_c^{#V(t)}` on finite triangulations of the
sphere (Section 5.1). -/
def boltzmannLaw : Measure ExposureBoundaryMap :=
  boltzmannPartition⁻¹ • Measure.sum fun T => boltzmannWeight T • Measure.dirac T

/-! ### Hull weights: `Q_a` extended to the vertex map -/

/-- The weight of a possible finite hull: `Q_a` (Definition 3.1, carried by `𝕋^B`) plus the mass
`Q_a(†) = r_c^{#V(†)} 12^{−#∂†} a^{#𝓔(†)} = r_c a` of the vertex map (one vertex, exposed, perimeter
`0`), which is the formula of Definition 3.1 evaluated at `†`. Used wherever a hull can be `†`
(Propositions 4.2 and 5.1, Theorem 1.1); `Q` itself is unchanged. -/
def Qhull (a : ℝ) : Measure ExposureBoundaryMap :=
  Q a + ENNReal.ofReal (a * rc) • Measure.dirac none

end PercolationLooptrees
