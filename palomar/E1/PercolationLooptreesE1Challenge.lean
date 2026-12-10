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
# Theorem 1.1 of *Percolation on random triangulations and stable looptrees*

N. Curien, I. Kortchemski, PTRF 163 (2015), arXiv:1307.6818; Palomar Challenge, Mathlib only.
Site percolation of parameter `1/2` on the UIPT (type I triangulations: loops and multiple edges
allowed): conditionally on the root edge going from a white to a black vertex ("nice"), the
perimeter `#∂H°` of the hull of the white cluster of the root satisfies
`P(#∂H° = n) ∼ 4 · 3^{1/6} / Γ(−2/3)² · n^{−4/3}`.

The UIPT and the percolation are characterized by the laws of their balls (`IsUIPT`,
`IsBernoulliPercolation`); their existence (and the uniqueness of the UIPT) is compared too.

One definition hole (`definition_names`): `ExposureBoundaryMap.exposedVertexCount`, the number of
exterior vertices of a map with boundary, pinned on every map by `exposedVertexCount_some_ofRaw`
(every map is `ofRaw R`, by `BoundaryMap.ofRaw_surjective`); its value at the vertex map `†` is
never used (`totalVertexCount none := 1` is stated directly). The other holes are facts used
inside definitions.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section
noncomputable section

/-! ## Rooted maps with a boundary (`random-trees-lean`) -/

namespace BGW.RandomMaps
/-- Permutation orbits, quotienting by Mathlib's `SameCycle` relation. -/
abbrev OrbitClass {D : Type*} (f : Equiv.Perm D) :=
  Quotient (Equiv.Perm.SameCycle.setoid f)
def orbit {D : Type*} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d
/-- Reachability by a finite word in `α`, `σ`, and their inverses. -/
def RotationConnected {D : Type*} (α σ : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      (gs.foldl (fun x g => g x) d = e)
end BGW.RandomMaps

section
open scoped Classical
namespace BGW.RandomMaps
/-- A connected genus-zero rotation system on `2m` darts (`edge` a fixed-point-free involution,
`vertex` the rotation around vertices; faces are the orbits of `edge.trans vertex`). -/
structure PlanarRotationSystem (m : ℕ) where
  edge : Equiv.Perm (Fin (2 * m))
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2
namespace PlanarRotationSystem
variable {m : ℕ}
def facePerm (R : PlanarRotationSystem m) : Equiv.Perm (Fin (2 * m)) :=
  R.edge.trans R.vertex
def faceDegree (R : PlanarRotationSystem m) (f : OrbitClass R.facePerm) : ℕ :=
  Nat.card {d // orbit R.facePerm d = f}
end PlanarRotationSystem
/-- A raw rooted planar map with a boundary: the external face is on the right of the root dart. -/
structure RawBoundaryMap (m : ℕ) where
  rotation : PlanarRotationSystem m
  rootDart : Fin (2 * m)
/-- Dart renamings preserving both rotations and the root dart. -/
def RawBoundaryMapIso {m : ℕ} (R S : RawBoundaryMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart
theorem rawBoundaryMapIso_equivalence (m : ℕ) :
    Equivalence (@RawBoundaryMapIso m) := by sorry -- construction hole
def boundaryMapSetoid (m : ℕ) : Setoid (RawBoundaryMap m) where
  r := RawBoundaryMapIso
  iseqv := rawBoundaryMapIso_equivalence m
/-- Rooted planar maps with a boundary and `m` edges, up to root-preserving isomorphism. -/
def BoundaryMap (m : ℕ) := Quotient (boundaryMapSetoid m)
namespace BoundaryMap
def ofRaw {m : ℕ} (R : RawBoundaryMap m) : BoundaryMap m := Quotient.mk _ R
theorem ofRaw_surjective {m : ℕ} : Function.Surjective (@ofRaw m) := by sorry -- construction hole
protected def elim {m : ℕ} {α : Sort*} (f : RawBoundaryMap m → α)
    (h : ∀ R S, RawBoundaryMapIso R S → f R = f S) : BoundaryMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)
end BoundaryMap
namespace RawBoundaryMap
variable {m : ℕ} (R : RawBoundaryMap m)
/-- A dart is external when it lies in the face on the right of the root dart. -/
def IsExternal (d : Fin (2 * m)) : Prop :=
  R.rotation.facePerm.SameCycle (R.rotation.edge R.rootDart) d
def externalFace : OrbitClass R.rotation.facePerm :=
  orbit R.rotation.facePerm (R.rotation.edge R.rootDart)
abbrev ExternalDart := {d : Fin (2 * m) // R.IsExternal d}
/-- The perimeter: the degree of the external face. -/
def perimeter : ℕ := Nat.card R.ExternalDart
/-- Exterior vertices: vertex orbits containing an external dart. -/
abbrev ExteriorVertex : Type :=
  {v : OrbitClass R.rotation.vertex // ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v}
/-- The number of inner vertices: vertex orbits containing no external dart. -/
def innerVertexCount : ℕ :=
  Nat.card {v : OrbitClass R.rotation.vertex //
    ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d}
/-- Every face other than the external face has degree three. -/
def IsTriangulation : Prop :=
  ∀ f, f ≠ R.externalFace → R.rotation.faceDegree f = 3
end RawBoundaryMap
end BGW.RandomMaps
end

namespace BGW.RandomMaps
namespace RawBoundaryMap
variable {m : ℕ} (R : RawBoundaryMap m)
theorem perimeter_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.perimeter = S.perimeter := by sorry -- construction hole
theorem innerVertexCount_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.innerVertexCount = S.innerVertexCount := by sorry -- construction hole
theorem isTriangulation_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsTriangulation = S.IsTriangulation := by sorry -- construction hole
end RawBoundaryMap
namespace BoundaryMap
variable {m : ℕ}
def perimeter : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.perimeter fun R _ => R.perimeter_eq_of_iso
def innerVertexCount : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.innerVertexCount fun R _ => R.innerVertexCount_eq_of_iso
def IsTriangulation : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsTriangulation fun R _ => R.isTriangulation_eq_of_iso
end BoundaryMap
/-- Boundary maps, extended by the perimeter-zero vertex map `† = none`. -/
abbrev OptionalBoundaryMap : Type := Option (Σ m, BoundaryMap m)
/-- Maps with boundary and the vertex map `none` (hulls live here). -/
abbrev ExposureBoundaryMap : Type := OptionalBoundaryMap
namespace ExposureBoundaryMap
/-- Perimeter, with the distinguished vertex assigned zero. -/
def perimeter : ExposureBoundaryMap → ℕ
  | none => 0
  | some M => M.2.perimeter
/-- Definition hole: the number of exposed (exterior) vertices, pinned by
`exposedVertexCount_some_ofRaw`. The `let` only reproduces the library's definitional height, on
which the reducibility hint of `totalVertexCount` depends. -/
def exposedVertexCount (M : ExposureBoundaryMap) : ℕ :=
  let _height := @Real.norm
  M.elim 1 fun M => BoundaryMap.elim (fun R => Nat.card R.ExteriorVertex) (fun _ _ _ => by sorry) M.2
/-- Total vertices: exposed plus inner vertices; the singleton has one. -/
def totalVertexCount : ExposureBoundaryMap → ℕ
  | none => 1
  | some M => M.2.innerVertexCount + exposedVertexCount (some M)
/-- Pin of `exposedVertexCount`: the exposed vertices of a map are its exterior vertices. -/
theorem exposedVertexCount_some_ofRaw {m : ℕ} (R : RawBoundaryMap m) :
    exposedVertexCount (some ⟨m, BoundaryMap.ofRaw R⟩) = Nat.card R.ExteriorVertex := by sorry
end ExposureBoundaryMap
abbrev exposureDiscreteMeasurableSpace : MeasurableSpace ExposureBoundaryMap := ⊤
namespace ExposureDiscrete
/-- The discrete measurable space on maps with boundary. -/
scoped instance exposureMeasurableSpace : MeasurableSpace ExposureBoundaryMap :=
  exposureDiscreteMeasurableSpace
end ExposureDiscrete
end BGW.RandomMaps

/-! ## Local maps, percolation, hulls, the UIPT (`PercolationLooptrees.Defs`) -/

namespace PercolationLooptrees
/-- The `match` auxiliary of `IsTriangulationWithBoundary`, spelled out: in one file a `match` would
reuse the identical auxiliary of `ExposureBoundaryMap.perimeter` (separate modules in the library). -/
abbrev IsTriangulationWithBoundary.match_1.{u_1} (motive : BGW.RandomMaps.ExposureBoundaryMap → Sort u_1)
    (x : BGW.RandomMaps.ExposureBoundaryMap)
    (h_1 : Unit → motive (@Option.none (Σ m, BGW.RandomMaps.BoundaryMap m)))
    (h_2 : (T : Σ m, BGW.RandomMaps.BoundaryMap m) → motive (@Option.some (Σ m, BGW.RandomMaps.BoundaryMap m) T)) :
    motive x :=
  @Option.casesOn (Σ m, BGW.RandomMaps.BoundaryMap m) (fun x : BGW.RandomMaps.ExposureBoundaryMap => motive x) x
    (h_1 Unit.unit) fun val => h_2 val
/-- A triangulation with (general) boundary, an element of `𝕋^B` (not the vertex map `none`):
`match x with | none => False | some T => T.2.IsTriangulation`. -/
def IsTriangulationWithBoundary : BGW.RandomMaps.ExposureBoundaryMap → Prop :=
  fun x => IsTriangulationWithBoundary.match_1 (fun _ => Prop) x (fun _ => False) fun T => T.2.IsTriangulation
end PercolationLooptrees

section
open BGW BGW.RandomMaps MeasureTheory

namespace PercolationLooptrees
/-- The dart-level data of a rooted map on the dart type `D`: darts, edge involution `α`, rotation
`σ` around vertices, a decoration of each dart, and the root dart (`none` for the vertex map `†`). -/
structure DartMap (D : Type) (α : Type) where
  darts : Set D
  edge : D → D
  vertex : D → D
  deco : D → α
  root : Option D
def firstReturn {D : Type} (f : D → D) (S : Set D) (d : D) : D := by
  classical
  exact if h : ∃ k : ℕ, f^[k + 1] d ∈ S then f^[Nat.find h + 1] d else d
namespace DartMap
variable {D α : Type} (X : DartMap D α)
def face (d : D) : D := X.vertex (X.edge d)
def SameVertex (d d' : D) : Prop := ∃ k : ℕ, X.vertex^[k] d = d'
/-- `reach n`: the darts whose origin is at graph distance `≤ n` from the root vertex. -/
def reach : ℕ → Set D
  | 0 => {d | d ∈ X.darts ∧ ∃ ρ, X.root = some ρ ∧ X.SameVertex ρ d}
  | n + 1 => reach n ∪ {d | d ∈ X.darts ∧ ∃ d' ∈ reach n, X.SameVertex (X.edge d') d}
/-- The darts of Curien's ball `[M]_r`. -/
def ballDarts (r : ℕ) : Set D :=
  {d | d ∈ X.darts ∧ ∃ n < r, d ∈ X.reach n ∨ X.edge d ∈ X.reach n}
def restrict (S : Set D) (root : Option D) : DartMap D α where
  darts := S
  edge := X.edge
  vertex := firstReturn X.vertex S
  deco := X.deco
  root := root
/-- Curien's ball `[M]_r` as a dart map. -/
def ball (r : ℕ) : DartMap D α :=
  X.restrict (X.ballDarts r) (if r = 0 then none else X.root)
/-- **Genuine rooted maps**: the root is a dart, connected, `edge` a fixed-point-free involution
of the darts, `vertex` preserving the darts with finite cycles. -/
structure IsWellFormed : Prop where
  root_mem : ∀ ρ, X.root = some ρ → ρ ∈ X.darts
  darts_subset_reach : X.darts ⊆ ⋃ n, X.reach n
  edge_mem : ∀ d ∈ X.darts, X.edge d ∈ X.darts
  edge_edge : ∀ d ∈ X.darts, X.edge (X.edge d) = d
  edge_ne : ∀ d ∈ X.darts, X.edge d ≠ d
  vertex_mem : ∀ d ∈ X.darts, X.vertex d ∈ X.darts
  vertex_periodic : ∀ d ∈ X.darts, ∃ k : ℕ, 0 < k ∧ X.vertex^[k] d = d
/-- `X` is isomorphic to the library's raw map `R` decorated by `κ`. -/
def IsIsoToRaw {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → α) : Prop :=
  ∃ g : Fin (2 * m) → D, Function.Injective g ∧ Set.range g = X.darts ∧
    X.root = some (g R.rootDart) ∧
    ∀ i, X.edge (g i) = g (R.rotation.edge i) ∧ X.vertex (g i) = g (R.rotation.vertex i) ∧
      X.deco (g i) = κ i
def ofRawMap {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → α) : DartMap (Fin (2 * m)) α where
  darts := Set.univ
  edge := R.rotation.edge
  vertex := R.rotation.vertex
  deco := κ
  root := some R.rootDart
end DartMap
def chosenRaw {m : ℕ} (M : BoundaryMap m) : RawBoundaryMap m :=
  Function.surjInv (f := BoundaryMap.ofRaw) BoundaryMap.ofRaw_surjective M
-- `bootstrap.genMatcherCode false` only gives `Decoration` its own `match` auxiliary, as in the formalization.
set_option bootstrap.genMatcherCode false in
/-- Decorations of a finite rooted map: a value on each dart of the chosen representative. -/
def Decoration (α : Type) : ExposureBoundaryMap → Type
  | none => Unit
  | some M => Fin (2 * M.1) → α
/-- A finite rooted map with a decoration of the darts of its chosen representative. -/
structure BallType (α : Type) where
  shape : ExposureBoundaryMap
  deco : Decoration α shape
instance (α : Type) : Inhabited (BallType α) := ⟨⟨none, ()⟩⟩
instance (α : Type) : MeasurableSpace (BallType α) := ⊤
-- `bootstrap.genMatcherCode false` only makes `unitDecoration` share `Decoration`'s `match` auxiliary.
set_option bootstrap.genMatcherCode false in
def unitDecoration : (T : ExposureBoundaryMap) → Decoration Unit T
  | none => ()
  | some _ => fun _ => ()
def ballOf (T : ExposureBoundaryMap) : BallType Unit := ⟨T, unitDecoration T⟩
namespace DartMap
variable {D α : Type} (X : DartMap D α)
/-- `X` is isomorphic to the decorated finite rooted map `b`. -/
def IsIsoTo : BallType α → Prop
  | ⟨none, _⟩ => X.root = none ∧ X.darts = ∅
  | ⟨some ⟨_, M⟩, κ⟩ => X.IsIsoToRaw (chosenRaw M) κ
def classify : BallType α := by
  classical
  exact if h : ∃ b, X.IsIsoTo b then h.choose else default
end DartMap
/-- Curien's truncation `[·]_r` on finite decorated rooted maps. -/
def BallType.truncate {α : Type} (r : ℕ) : BallType α → BallType α
  | ⟨none, _⟩ => default
  | ⟨some ⟨_, M⟩, κ⟩ => ((DartMap.ofRawMap (chosenRaw M) κ).ball r).classify
/-- A (possibly infinite) decorated rooted map in the local topology: compatible balls. -/
structure LocalMap (α : Type) where
  ball : ℕ → BallType α
  coherent : ∀ r, (ball (r + 1)).truncate r = ball r
/-- The σ-algebra of the local space: the product σ-algebra of the discrete ball types. -/
instance (α : Type) : MeasurableSpace (LocalMap α) :=
  MeasurableSpace.comap LocalMap.ball inferInstance
/-- `X` realizes the local map `M`: a genuine rooted map whose balls are those of `M`. -/
def DartMap.IsRealization {D α : Type} (X : DartMap D α) (M : LocalMap α) : Prop :=
  X.IsWellFormed ∧ ∀ r, (X.ball r).IsIsoTo (M.ball r)
theorem LocalMap.realize._proof_1 : ∀ {α : Type} [Inhabited α], Nonempty (DartMap ℕ α) := by sorry
/-- A realization of the local map `M` on the darts `ℕ`, chosen by `Classical.epsilon`. -/
def LocalMap.realize {α : Type} [Inhabited α] (M : LocalMap α) : DartMap ℕ α :=
  @Classical.epsilon (DartMap ℕ α) LocalMap.realize._proof_1 fun X : DartMap ℕ α => X.IsRealization M
end PercolationLooptrees

open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees
/-- The two colours of the site percolation. -/
inductive Colour where
  | white
  | black
  deriving DecidableEq, Inhabited
def DartMap.empty {D : Type} : DartMap D Unit := ⟨∅, id, id, fun _ => (), none⟩
namespace DartMap
variable {D : Type} (X : DartMap D Colour)
/-- The decoration is a vertex colouring: constant along the rotation. -/
def IsVertexColouring : Prop := ∀ d ∈ X.darts, X.deco (X.vertex d) = X.deco d
/-- The percolation is nice: the root edge goes from a white vertex to a black vertex. -/
def IsNice : Prop :=
  ∃ ρ, X.root = some ρ ∧ ρ ∈ X.darts ∧ X.deco ρ = .white ∧ X.deco (X.edge ρ) = .black
def monoStep (c : Colour) (d d' : D) : Prop :=
  d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.vertex d = d' ∨ X.vertex d' = d ∨ (X.edge d = d' ∧ X.deco d = c ∧ X.deco d' = c))
/-- The origin of `d` is in the `c`-cluster of the origin of `t`. -/
def InCluster (c : Colour) (t d : D) : Prop := Relation.ReflTransGen (X.monoStep c) t d
def IsClusterDart (c : Colour) (t d : D) : Prop := X.InCluster c t d ∧ X.InCluster c t (X.edge d)
def exteriorStep (c : Colour) (t : D) (d d' : D) : Prop :=
  d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.face d = d' ∨ X.face d' = d ∨ (X.edge d = d' ∧ ¬ X.IsClusterDart c t d))
/-- The face of `d` lies in the exterior component of the cluster. -/
def IsExterior (c : Colour) (t d : D) : Prop := Relation.ReflTransGen (X.exteriorStep c t) t d
def hullDarts (c : Colour) (t : D) : Set D :=
  {d | d ∈ X.darts ∧ (X.IsClusterDart c t d ∨ ¬ X.IsExterior c t d)}
def hullRoot (c : Colour) (t : D) : Option D := by
  classical
  exact
    let j := Nat.findGreatest (fun j => X.vertex^[j] t ∈ X.hullDarts c t)
      (Function.minimalPeriod X.vertex t - 1)
    if X.vertex^[j] t ∈ X.hullDarts c t then some (X.vertex^[j] t) else none
/-- The hull of the `c`-cluster of the origin of `t`. -/
def hullAt (c : Colour) (t : D) : DartMap D Unit where
  darts := X.hullDarts c t
  edge := X.edge
  vertex := firstReturn X.vertex (X.hullDarts c t)
  deco := fun _ => ()
  root := X.hullRoot c t
def hullPerimeterAt (c : Colour) (t : D) : ℕ∞ :=
  {d | d ∈ X.hullDarts c t ∧ X.IsExterior c t d}.encard
/-- The white hull `H°`. Not used by the statements; kept because, as in the formalization, its
`match` auxiliary is the one `whitePerimeter` uses. -/
def whiteHull : DartMap D Unit :=
  match X.root with
  | none => DartMap.empty
  | some ρ => X.hullAt .white ρ
/-- The perimeter `#∂H°`. -/
def whitePerimeter : ℕ∞ :=
  match X.root with
  | none => 0
  | some ρ => X.hullPerimeterAt .white ρ
end DartMap
namespace BallType
/-- Not used by the statements; kept because, as in the formalization, its `match` auxiliary is the
one `colourWeight` uses. -/
def IsVertexColouring : BallType Colour → Prop
  | ⟨none, _⟩ => True
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring
def forget (b : BallType Colour) : BallType Unit := ballOf b.shape
end BallType
def vertexCountOfColour {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → Colour) (c : Colour) :
    ℕ :=
  Nat.card {d : Fin (2 * m) // κ d = c ∧ ∀ k : ℕ, d ≤ (⇑R.rotation.vertex)^[k] d}
/-- The probability `a^{#white vertices} (1 − a)^{#black vertices}` of a vertex colouring. -/
def colourWeight (a : ℝ) : BallType Colour → ℝ≥0∞
  | ⟨none, _⟩ => 1
  | ⟨some ⟨_, M⟩, κ⟩ => by
    classical
    exact if (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring then
      ENNReal.ofReal a ^ vertexCountOfColour (chosenRaw M) κ .white *
        ENNReal.ofReal (1 - a) ^ vertexCountOfColour (chosenRaw M) κ .black
    else 0
/-- `ν` is the law of the site percolation of parameter `a` on a random map of law `μ`. -/
def IsBernoulliPercolation (a : ℝ) (μ : Measure (LocalMap Unit)) (ν : Measure (LocalMap Colour)) :
    Prop :=
  ∀ (r : ℕ) (b : BallType Colour),
    ν {M | M.ball r = b} = μ {M | M.ball r = b.forget} * colourWeight a b
namespace LocalMap
variable (M : LocalMap Colour)
def IsNice : Prop := M.realize.IsNice
def whitePerimeter : ℕ∞ := M.realize.whitePerimeter
end LocalMap
end PercolationLooptrees

open Filter Topology

namespace PercolationLooptrees
/-- A rooted triangulation of the sphere (type I). -/
def IsSphereTriangulation (T : ExposureBoundaryMap) : Prop :=
  IsTriangulationWithBoundary T ∧ T.perimeter = 3
/-- `𝕋_N`: the rooted triangulations of the sphere with `N` vertices. -/
def sphereTriangulations (N : ℕ) : Set ExposureBoundaryMap :=
  {T | IsSphereTriangulation T ∧ T.totalVertexCount = N}
/-- `T_N`: the uniform law on `𝕋_N`. -/
def uniformTriangulation (N : ℕ) : Measure ExposureBoundaryMap :=
  ProbabilityTheory.uniformOn (sphereTriangulations N)
/-- **The UIPT** (`eq:charT`): for every `r`, `[T_N]_r → [T_∞]_r` in distribution as `N → ∞`. -/
def IsUIPT (μ : Measure (LocalMap Unit)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (r : ℕ) (b : BallType Unit),
      Tendsto (fun N : ℕ => uniformTriangulation N {T | (ballOf T).truncate r = b}) atTop
        (𝓝 (μ {M | M.ball r = b}))
end PercolationLooptrees
end

/-! ## The statements -/

section
open BGW BGW.RandomMaps MeasureTheory Filter Topology Asymptotics
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

/-- Existence of the UIPT (type I) as the local limit of uniform triangulations. -/
theorem exists_uipt : ∃ μ : Measure (LocalMap Unit), IsUIPT μ := by
  sorry -- statement

/-- Uniqueness of the UIPT: the ball laws determine the law on the local space. -/
theorem IsUIPT.unique {μ μ' : Measure (LocalMap Unit)} (hμ : IsUIPT μ) (hμ' : IsUIPT μ') :
    μ = μ' := by
  sorry -- statement

/-- Existence of the Bernoulli site percolation of a random map. -/
theorem exists_isBernoulliPercolation {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (μ : Measure (LocalMap Unit)) [IsProbabilityMeasure μ] :
    ∃ ν : Measure (LocalMap Colour), IsProbabilityMeasure ν ∧ IsBernoulliPercolation a μ ν := by
  sorry -- statement

/-- **Theorem 1.1** (corrected constant). For `a = 1/2`, conditionally on nice,
`P(#∂H° = n) ∼ 4 · 3^{1/6} / Γ(−2/3)² · n^{−4/3}`.

Correction: the paper's constant is `3/(2 |Γ(−2/3)|³)`; it inherits the errors of Proposition 4.2
(normalisation) and Corollary 6.7 (second constant). -/
theorem theorem_1_1 {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation (1 / 2) μ ν) :
    IsEquivalent atTop
      (fun n : ℕ => (ProbabilityTheory.cond ν {M | M.IsNice} {M | M.whitePerimeter = n}).toReal)
      (fun n : ℕ => 4 * (3 : ℝ) ^ (1 / 6 : ℝ) / Real.Gamma (-2 / 3) ^ 2 * (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  sorry -- statement

/-- Theorem 1.1, joint form: `P(nice, #∂H° = n) ∼ 3^{2/3} / (2 Γ(−2/3)²) · n^{−4/3}`. -/
theorem theorem_1_1_joint {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation (1 / 2) μ ν) :
    IsEquivalent atTop
      (fun n : ℕ => (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal)
      (fun n : ℕ => (3 : ℝ) ^ (2 / 3 : ℝ) / (2 * Real.Gamma (-2 / 3) ^ 2) *
        (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  sorry -- statement

end PercolationLooptrees
end

end
end
