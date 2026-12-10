/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Int.Lemmas
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Sym.NatCard
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Order.Fin.InsertNth
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Probability.StrongLaw
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.Cadlag

/-!
# Theorem 1.3 of *Percolation on random triangulations and stable looptrees* (Palomar Challenge)

N. Curien and I. Kortchemski, Probab. Theory Related Fields 163 (2015), arXiv:1307.6818.
Theorem 1.3 gives the behaviour of the constant `C_a` of Theorem 1.2 near the critical
parameter `a = 1/2`: `C_a ∼ (2/√3)(a − 1/2)` as `a ↓ 1/2` and `C_a ∼ (3^{3/4}/8)(1/2 − a)^{−1/2}`
as `a ↑ 1/2`.

`C_a` is defined from the offspring law `ν_a`, built from the weights `q_k`, which count rooted
triangulations with a simple boundary (`w n p`). This file restates, with Mathlib imports only,
the definitions of the formalization that the statement reaches: rooted planar maps with a
boundary (rotation systems up to root-preserving isomorphism, from `random-trees-lean`), the
counts `w`, the weights `q_k`, `ν_a`, its critical tilt `ν̃_a` and `C_a`.

Holes. The compared statement `theorem_1_3`; four facts making the map invariants well defined
on isomorphism classes (`*_eq_of_iso`, `rawBoundaryMapIso_equivalence`); and the proofs
`*._proof_n` of `Nat.AtLeastTwo` that the formalization's numerals `2, 3, 4, 12, 432` carry.
There is no definition hole.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

/-- The real literal `n ≥ 2`, with the proof `h : n.AtLeastTwo` the formalization uses. -/
macro "litR[" n:num ", " h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit $n) (@instOfNatAtLeastTwo ℝ (nat_lit $n) Real.instNatCast $h))

/-! ## Rooted planar maps with a boundary (`random-trees-lean`, `BGW.RandomMaps`) -/

public section

noncomputable section

namespace BGW.RandomMaps

/-- Permutation orbits, quotienting by Mathlib's `SameCycle` relation. -/
abbrev OrbitClass {D : Type*} (f : Equiv.Perm D) :=
  Quotient (Equiv.Perm.SameCycle.setoid f)

/-- The orbit containing a chosen dart. -/
@[expose] def orbit {D : Type*} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d

/-- Reachability by a finite word in `α`, `σ`, and their inverses. -/
@[expose] def RotationConnected {D : Type*} (α σ : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      (gs.foldl (fun x g => g x) d = e)

end BGW.RandomMaps

end

open scoped Classical

noncomputable section

namespace BGW.RandomMaps

/-- A connected genus-zero rotation system on `2m` darts: `edge` is a fixed-point-free involution,
`vertex` rotates the darts around their origin, and faces are the orbits of `edge.trans vertex`. -/
structure PlanarRotationSystem (m : ℕ) where
  /-- Pairs each dart with its opposite dart along the same edge. -/
  edge : Equiv.Perm (Fin (2 * m))
  /-- Rotates darts around their common origin vertex. -/
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2

namespace PlanarRotationSystem

variable {m : ℕ}

/-- The face permutation `d ↦ vertex (edge d)`; the face on the right of `d` is the orbit of
`edge d`. -/
@[expose]
def facePerm (R : PlanarRotationSystem m) : Equiv.Perm (Fin (2 * m)) :=
  R.edge.trans R.vertex

/-- The degree of a face, counted with corner multiplicity. -/
@[expose]
def faceDegree (R : PlanarRotationSystem m) (f : OrbitClass R.facePerm) : ℕ :=
  Nat.card {d // orbit R.facePerm d = f}

end PlanarRotationSystem

/-- A raw rooted planar map with a boundary: the external face is the face on the right of the
root dart. -/
structure RawBoundaryMap (m : ℕ) where
  /-- The underlying planar rotation system. -/
  rotation : PlanarRotationSystem m
  /-- The oriented root dart, with the external face on its right. -/
  rootDart : Fin (2 * m)

/-- Dart renamings preserving both rotations and the root dart. -/
@[expose] def RawBoundaryMapIso {m : ℕ} (R S : RawBoundaryMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart

/-- Rooted isomorphism of raw boundary maps is an equivalence relation. -/
theorem rawBoundaryMapIso_equivalence (m : ℕ) :
    Equivalence (@RawBoundaryMapIso m) := by sorry -- construction hole

/-- The setoid of raw boundary maps with `m` edges under rooted isomorphism. -/
@[expose] def boundaryMapSetoid (m : ℕ) : Setoid (RawBoundaryMap m) where
  r := RawBoundaryMapIso
  iseqv := rawBoundaryMapIso_equivalence m

/-- Rooted planar maps with a boundary and `m` edges, up to root-preserving isomorphism. -/
@[expose] def BoundaryMap (m : ℕ) := Quotient (boundaryMapSetoid m)

namespace BoundaryMap

/-- Eliminate a boundary map using invariance under rooted isomorphism. -/
@[expose] protected def elim {m : ℕ} {α : Sort*} (f : RawBoundaryMap m → α)
    (h : ∀ R S, RawBoundaryMapIso R S → f R = f S) : BoundaryMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

end BoundaryMap

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

/-- A dart is external when it lies in the face on the right of the root dart. -/
@[expose]
def IsExternal (d : Fin (2 * m)) : Prop :=
  R.rotation.facePerm.SameCycle (R.rotation.edge R.rootDart) d

/-- The external face, on the right of the root dart. -/
@[expose]
def externalFace : OrbitClass R.rotation.facePerm :=
  orbit R.rotation.facePerm (R.rotation.edge R.rootDart)

/-- The darts of the external face. -/
abbrev ExternalDart := {d : Fin (2 * m) // R.IsExternal d}

/-- The perimeter: the degree of the external face. An isthmus counts twice. -/
@[expose]
def perimeter : ℕ := Nat.card R.ExternalDart

/-- Exterior vertices: vertex orbits containing an external dart. -/
abbrev ExteriorVertex : Type :=
  {v : OrbitClass R.rotation.vertex // ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v}

/-- The number of inner vertices: vertex orbits containing no external dart. -/
@[expose]
def innerVertexCount : ℕ :=
  Nat.card {v : OrbitClass R.rotation.vertex //
    ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d}

/-- The boundary is simple when it has as many exterior vertices as its perimeter. -/
@[expose]
def IsSimpleBoundary : Prop := Nat.card R.ExteriorVertex = R.perimeter

/-- A triangulation with boundary: every face other than the external face has degree three. -/
@[expose]
def IsTriangulation : Prop :=
  ∀ f, f ≠ R.externalFace → R.rotation.faceDegree f = 3

end RawBoundaryMap

end BGW.RandomMaps

end

noncomputable section

namespace BGW.RandomMaps

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

/-- Rooted-isomorphic raw maps have the same perimeter. -/
theorem perimeter_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.perimeter = S.perimeter := by sorry -- construction hole

/-- Rooted-isomorphic raw maps have simple boundaries simultaneously. -/
theorem isSimpleBoundary_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsSimpleBoundary = S.IsSimpleBoundary := by sorry -- construction hole

/-- Rooted-isomorphic raw maps have the same number of inner vertices. -/
theorem innerVertexCount_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.innerVertexCount = S.innerVertexCount := by sorry -- construction hole

/-- Rooted-isomorphic raw maps are triangulations with boundary simultaneously. -/
theorem isTriangulation_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsTriangulation = S.IsTriangulation := by sorry -- construction hole

end RawBoundaryMap

namespace BoundaryMap

variable {m : ℕ}

/-- The perimeter of a boundary map. -/
@[expose] def perimeter : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.perimeter fun R _ => R.perimeter_eq_of_iso

/-- Simplicity of the boundary of a boundary map. -/
@[expose] def IsSimpleBoundary : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsSimpleBoundary fun R _ => R.isSimpleBoundary_eq_of_iso

/-- The number of inner vertices of a boundary map. -/
@[expose] def innerVertexCount : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.innerVertexCount fun R _ => R.innerVertexCount_eq_of_iso

/-- A boundary map is a triangulation with boundary. -/
@[expose] def IsTriangulation : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsTriangulation fun R _ => R.isTriangulation_eq_of_iso

end BoundaryMap

/-- Boundary maps with simple boundary and perimeter `p`, with any number of edges. -/
abbrev SimpleFilling (p : ℕ) : Type :=
  {M : Σ k, BoundaryMap k // M.2.IsSimpleBoundary ∧ M.2.perimeter = p}

/-- Rooted triangulations with simple boundary of perimeter `p` and `j` inner vertices. -/
abbrev SimpleBoundaryTriangulation (j p : ℕ) : Type :=
  {F : SimpleFilling p // F.1.2.IsTriangulation ∧ F.1.2.innerVertexCount = j}

end BGW.RandomMaps

end

end

/-! ## The weights `q_k`, the law `ν_a` and the constant `C_a` (`PercolationLooptrees.Defs`) -/

@[expose] public section

noncomputable section
open BGW BGW.RandomMaps

namespace PercolationLooptrees

theorem rc._proof_1 : ((431 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The critical radius `r_c = 1/√432`. -/
def rc : ℝ := 1 / Real.sqrt litR[432, PercolationLooptrees.rc._proof_1]

theorem gammaC._proof_1 : ((2 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `γ = √3 − 1`. -/
def gammaC : ℝ := Real.sqrt litR[3, PercolationLooptrees.gammaC._proof_1] - 1

theorem xi._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `ξ = γ/(γ + 2a)`. -/
def xi (a : ℝ) : ℝ := gammaC / (gammaC + litR[2, PercolationLooptrees.xi._proof_1] * a)

/-- `w_{n,p}`: the number of rooted triangulations with simple boundary of perimeter `p` and `n`
inner vertices (loops and multiple edges allowed). -/
def w (n p : ℕ) : ℕ := Nat.card (SimpleBoundaryTriangulation n p)

theorem q._proof_1 : ((11 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `q_k = 12^{-k} Σ_n w_{n,k} r_c^n`. -/
def q (k : ℕ) : ℝ := (litR[12, PercolationLooptrees.q._proof_1])⁻¹ ^ k * ∑' n : ℕ, (w n k : ℝ) * rc ^ n

/-- The normalizing constant `Z_• = Σ_{j ≥ 0} q_{j+1}`. -/
def Zbullet : ℝ := ∑' j : ℕ, q (j + 1)

/-- `μ^•(j) = q_{j+1}/Z_•`. -/
def muBlack (j : ℕ) : ℝ := q (j + 1) / Zbullet

-- `bootstrap.genMatcherCode false` only gives `nuJS` its own `match` auxiliary, as in the formalization.
set_option bootstrap.genMatcherCode false in
/-- The offspring law `ν` of Proposition 3.6: `ν_0 = 1 − λ`, `ν_k = λ μ_{k−1}` (`k ≥ 1`). -/
def nuJS (lam : ℝ) (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - lam
  | k + 1 => lam * μ k

/-- `ν_a` (Section 3.2): `ν_a(0) = 1 − ξ`, `ν_a(k) = ξ μ^•(k − 1)` for `k ≥ 1`. -/
def nuA (a : ℝ) : ℕ → ℝ := nuJS (xi a) muBlack

/-- The generating function `F_a(z) = Σ_k ν_a(k) z^k`. -/
def genFunA (a z : ℝ) : ℝ := ∑' k : ℕ, nuA a k * z ^ k

/-- `λ_a`: a `λ ∈ (0, 1)` with `λ F_a'(λ) = F_a(λ)` (unique for `0 < a < 1/2`), chosen by
`Classical.epsilon`. -/
def tiltParam (a : ℝ) : ℝ :=
  Classical.epsilon fun l : ℝ =>
    0 < l ∧ l < 1 ∧ ∑' k : ℕ, (k : ℝ) * nuA a k * l ^ k = genFunA a l

/-- The critical tilted offspring law `ν̃_a(k) = ν_a(k) λ_a^k / F_a(λ_a)`. -/
def nuTilde (a : ℝ) (k : ℕ) : ℝ := nuA a k * tiltParam a ^ k / genFunA a (tiltParam a)

/-- The mean of `ν̃_a`. -/
def nuTildeMean (a : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * nuTilde a k

/-- `σ̃_a²`: the variance of `ν̃_a`. -/
def sigmaTildeSq (a : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k

/-- `ν̃_a(2ℤ₊) = ν̃_a(0) + ν̃_a(2) + ν̃_a(4) + ⋯`. -/
def nuTildeEven (a : ℝ) : ℝ := ∑' k : ℕ, if k % 2 = 0 then nuTilde a k else 0

theorem Ca._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem Ca._proof_2 : ((2 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem Ca._proof_3 : ((3 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The constant `C_a` of Theorem 1.2: `(2a − 1)/(√3 − 1 + 2a)` for `a > 1/2`,
`(2/σ̃_a) · (1/4)(σ̃_a² + ν̃_a(2ℤ₊))` for `a < 1/2`; the value `0` at `a = 1/2` is a convention. -/
def Ca (a : ℝ) : ℝ :=
  if 1 / litR[2, PercolationLooptrees.Ca._proof_1] < a then
    (litR[2, PercolationLooptrees.Ca._proof_1] * a - 1) /
      (Real.sqrt litR[3, PercolationLooptrees.Ca._proof_2] - 1 + litR[2, PercolationLooptrees.Ca._proof_1] * a)
  else if a < 1 / litR[2, PercolationLooptrees.Ca._proof_1] then
    litR[2, PercolationLooptrees.Ca._proof_1] / Real.sqrt (sigmaTildeSq a) *
      (1 / litR[4, PercolationLooptrees.Ca._proof_3] * (sigmaTildeSq a + nuTildeEven a))
  else 0

end PercolationLooptrees

end

/-! ## The statement -/

noncomputable section
open Filter Topology Asymptotics

namespace PercolationLooptrees

/-- **Theorem 1.3** (near-critical scaling constants):
`C_a ∼ (2/√3)(a − 1/2)` as `a ↓ 1/2`, and `C_a ∼ (3^{3/4}/8)(1/2 − a)^{−1/2}` as `a ↑ 1/2`. -/
theorem theorem_1_3 :
    IsEquivalent (𝓝[>] (1 / 2 : ℝ)) Ca (fun a => 2 / Real.sqrt 3 * (a - 1 / 2)) ∧
      IsEquivalent (𝓝[<] (1 / 2 : ℝ)) Ca
        (fun a => (3 : ℝ) ^ (3 / 4 : ℝ) / 8 * (1 / 2 - a) ^ (-(1 / 2 : ℝ))) := by
  sorry -- statement

end PercolationLooptrees

end

end
