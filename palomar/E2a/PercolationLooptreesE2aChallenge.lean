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
# Theorem 1.2 (i), (iii) of *Percolation on random triangulations and stable looptrees*

N. Curien, I. Kortchemski, PTRF 163 (2015), arXiv:1307.6818; Palomar Challenge, Mathlib only.
`H°_a(n)`: white hull of site percolation of parameter `a` on the UIPT, conditioned on
`{nice, #∂H° = n, |H°| < ∞}`; `∂H°_a(n)`: its exterior vertices with the boundary graph distance.
Definition holes (`definition_names`), each pinned by compared theorems:
`exposedVertexCount` (by `exposedVertexCount_some_ofRaw`; its value at `†` is never used),
`ScaledMetric.instMetricSpace` (by `dist_toScaled`), `SimpleGraph.Connected.metricSpace`
(by `Palomar.dist_connectedMetricSpace`), and `Dissection.scaledCrtGHLaw`, the law of `c · 𝒯_𝐞`
(by `clockwiseDissection_gh_tendsto`, the Curien–Haas–Kortchemski limit of Boltzmann dissections,
and `Palomar.scaledCrtGHLaw_eq_map_ghScale`; together they fix it for every `c > 0`, the hypotheses
of the former being satisfiable by `Palomar.exists_admissible_offspring_crt`). The other holes are
the compared statements and facts used inside definitions.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

/-- The real literal `n ≥ 2`, with the proof `h : n.AtLeastTwo` the formalization uses. -/
macro "litR[" n:num ", " h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit $n) (@instOfNatAtLeastTwo ℝ (nat_lit $n) Real.instNatCast $h))
/-- `c • μ` for measures, with the `IsScalarTower` proof `h` the formalization uses. -/
macro "smulMeasure[" h:term "]" : term =>
  `(@HSMul.hSMul ENNReal (MeasureTheory.Measure _) (MeasureTheory.Measure _)
    (@instHSMul ENNReal (MeasureTheory.Measure _) (@MeasureTheory.Measure.instSMul _ ENNReal _
      (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal (@instDistribOfSemiring ENNReal
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) $h)))

@[expose] public section
noncomputable section
universe u

/-! ## Scaled and graph metrics, rooted maps with a boundary (`random-trees-lean`) -/

namespace BGW.MetricMeasure
/-- A carrier whose distances are multiplied by one fixed positive real number. -/
def ScaledMetric (_c : Set.Ioi (0 : ℝ)) (X : Type u) : Type u := X
namespace ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
def ofScaled (x : ScaledMetric c X) : X := x
def toScaled (x : X) : ScaledMetric c X := x
instance [TopologicalSpace X] : TopologicalSpace (ScaledMetric c X) :=
  inferInstanceAs (TopologicalSpace X)
/-- Definition hole: the metric `c · dist` with the topology of `X`; pinned by `dist_toScaled`. -/
instance instMetricSpace [MetricSpace X] : MetricSpace (ScaledMetric c X) :=
  MetricSpace.ofDistTopology (fun x y => (c : ℝ) * dist (ofScaled c x) (ofScaled c y)) sorry sorry sorry
    sorry sorry
/-- Pin of `instMetricSpace` (a metric space structure is determined by its distance). -/
theorem dist_toScaled [MetricSpace X] (x y : X) :
    dist (toScaled c x) (toScaled c y) = c * dist x y := by sorry
end ScaledMetric
end BGW.MetricMeasure

namespace SimpleGraph
/-- Definition hole: the path metric `dist u v = G.dist u v` of a connected graph; pinned by
`PercolationLooptrees.Palomar.dist_connectedMetricSpace`. -/
@[instance_reducible] noncomputable def Connected.metricSpace {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) : MetricSpace V := sorry
end SimpleGraph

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
/-- The boundary is simple when it has as many exterior vertices as its perimeter. -/
def IsSimpleBoundary : Prop := Nat.card R.ExteriorVertex = R.perimeter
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
theorem isSimpleBoundary_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsSimpleBoundary = S.IsSimpleBoundary := by sorry -- construction hole
theorem innerVertexCount_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.innerVertexCount = S.innerVertexCount := by sorry -- construction hole
theorem isTriangulation_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsTriangulation = S.IsTriangulation := by sorry -- construction hole
end RawBoundaryMap
namespace BoundaryMap
variable {m : ℕ}
def perimeter : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.perimeter fun R _ => R.perimeter_eq_of_iso
def IsSimpleBoundary : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsSimpleBoundary fun R _ => R.isSimpleBoundary_eq_of_iso
def innerVertexCount : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.innerVertexCount fun R _ => R.innerVertexCount_eq_of_iso
def IsTriangulation : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsTriangulation fun R _ => R.isTriangulation_eq_of_iso
end BoundaryMap
/-- Boundary maps with simple boundary and perimeter `p`, with any number of edges. -/
abbrev SimpleFilling (p : ℕ) : Type :=
  {M : Σ k, BoundaryMap k // M.2.IsSimpleBoundary ∧ M.2.perimeter = p}
/-- Rooted triangulations with simple boundary of perimeter `p` and `j` inner vertices. -/
abbrev SimpleBoundaryTriangulation (j p : ℕ) : Type :=
  {F : SimpleFilling p // F.1.2.IsTriangulation ∧ F.1.2.innerVertexCount = j}
namespace RawBoundaryMap
variable {m : ℕ} (R : RawBoundaryMap m)
/-- The boundary graph `∂T`: exterior vertices joined by an external dart. -/
def scoopGraph : SimpleGraph R.ExteriorVertex :=
  SimpleGraph.fromRel fun x y => ∃ d : R.ExternalDart,
    orbit R.rotation.vertex d.1 = x.1 ∧ orbit R.rotation.vertex (R.rotation.edge d.1) = y.1
theorem scoopGraph_connected : R.scoopGraph.Connected := by sorry -- construction hole
end RawBoundaryMap
/-- Boundary maps, extended by the perimeter-zero vertex map `† = none`. -/
abbrev OptionalBoundaryMap : Type := Option (Σ m, BoundaryMap m)
end BGW.RandomMaps

section
open GromovHausdorff
open scoped Classical
namespace BGW.RandomMaps
abbrev RawBoundaryMap.exteriorMetricSpace {m : ℕ} (R : RawBoundaryMap m) :
    MetricSpace R.ExteriorVertex :=
  R.scoopGraph_connected.metricSpace
theorem rawScoopGH._proof_1 :
  ∀ {m : Nat} (R : BGW.RandomMaps.RawBoundaryMap m),
    @CompactSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
      (@UniformSpace.toTopologicalSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
        (@PseudoMetricSpace.toUniformSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
          (@MetricSpace.toPseudoMetricSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
            (@BGW.RandomMaps.RawBoundaryMap.exteriorMetricSpace m R)))) := by sorry -- construction hole
theorem rawScoopGH._proof_2 :
  ∀ {m : Nat} (R : BGW.RandomMaps.RawBoundaryMap m), Nonempty.{1} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R) := by sorry -- construction hole
/-- The GH class of a raw map's boundary (exterior vertices, graph metric). -/
def rawScoopGH :
  {m : Nat} → BGW.RandomMaps.RawBoundaryMap m → GromovHausdorff.GHSpace :=
  fun {m} R =>
    @GromovHausdorff.toGHSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
      (@BGW.RandomMaps.RawBoundaryMap.exteriorMetricSpace m R) (@BGW.RandomMaps.rawScoopGH._proof_1 m R)
      (@BGW.RandomMaps.rawScoopGH._proof_2 m R)
theorem rawScoopGH_eq_of_iso {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : rawScoopGH R = rawScoopGH S := by sorry -- construction hole
def boundaryScoopGH {m : ℕ} : BoundaryMap m → GHSpace :=
  BoundaryMap.elim rawScoopGH fun _ _ => rawScoopGH_eq_of_iso
theorem scoopGH._proof_1 :
  @CompactSpace.{0} PUnit.{1}
    (@UniformSpace.toTopologicalSpace.{0} PUnit.{1}
      (@PseudoMetricSpace.toUniformSpace.{0} PUnit.{1}
        (@MetricSpace.toPseudoMetricSpace.{0} PUnit.{1} instMetricSpacePUnit.{0}))) := by sorry -- construction hole
/-- The boundary of a map with boundary as a GH class; `†` is the one-point space. -/
def scoopGH : OptionalBoundaryMap → GHSpace
  | none => @toGHSpace PUnit.{1} _ scoopGH._proof_1 _
  | some M => boundaryScoopGH M.2
end BGW.RandomMaps
end

namespace BGW.RandomMaps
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

/-! ## The circle; Boltzmann dissections and the CRT law (`random-trees-lean`) -/

section
open BGW.MetricMeasure GromovHausdorff
namespace BGW.Looptrees
-- The topology of `AddCircle 1` is spelled as in the formalization (the metric one).
theorem circleGH._proof_1 : ∀ (r : ℝ) (h : (0 : ℝ) < r),
    @CompactSpace (ScaledMetric (⟨r, h⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ)))
      (@ScaledMetric.instTopologicalSpace ⟨r, h⟩ (AddCircle (1 : ℝ))
        (@UniformSpace.toTopologicalSpace (AddCircle (1 : ℝ)) (@PseudoMetricSpace.toUniformSpace (AddCircle (1 : ℝ))
          (@MetricSpace.toPseudoMetricSpace (AddCircle (1 : ℝ)) (@NormedAddCommGroup.toMetricSpace (AddCircle (1 : ℝ))
            (AddCircle.instNormedAddCommGroupReal (1 : ℝ))))))) := by sorry
theorem circleGH._proof_2 : ∀ (r : ℝ) (h : (0 : ℝ) < r),
    Nonempty (ScaledMetric (⟨r, h⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ))) := by sorry
theorem circleGH._proof_3 : @CompactSpace PUnit.{1} (@UniformSpace.toTopologicalSpace PUnit.{1}
    (@PseudoMetricSpace.toUniformSpace PUnit.{1} (@MetricSpace.toPseudoMetricSpace PUnit.{1} instMetricSpacePUnit))) := by
  sorry
/-- The circle of length `r` (unit circle, distances times `r`), as a GH class; a point if `r ≤ 0`. -/
noncomputable def circleGH (r : ℝ) : GHSpace :=
  if h : 0 < r then
    @toGHSpace (ScaledMetric (⟨r, h⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ))) _ (circleGH._proof_1 r h)
      (circleGH._proof_2 r h)
  else @toGHSpace PUnit.{1} _ circleGH._proof_3 _
end BGW.Looptrees
end

section
open MeasureTheory ProbabilityTheory Filter Topology BGW.MetricMeasure
open scoped ENNReal

namespace BGW.LocallyFinite
/-- The offspring mean `Σ k μ{k}` (in `ℝ≥0∞`). -/
noncomputable def offspringMean (μ : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ
end BGW.LocallyFinite

namespace BGW.Probability
theorem weightedFinitePMF._proof_1 {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0) :
    tsum W ≠ 0 := by sorry -- construction hole
theorem weightedFinitePMF._proof_2 {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (htop : ∑ x, W x ≠ ∞) :
    tsum W ≠ ∞ := by sorry -- construction hole
/-- The law `x ↦ W x / ∑ y, W y` on a finite type. -/
noncomputable def weightedFinitePMF {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) : PMF X :=
  PMF.normalize W (weightedFinitePMF._proof_1 W h0) (weightedFinitePMF._proof_2 W htop)
end BGW.Probability

namespace BGW.Combinatorics.Dissection
/-- `n + 1 ≠ 0`, the instance behind `1 : Fin (n + 1)` (its `Zero ℕ` spelled as in the formalization). -/
theorem boundarySide._proof_1 {n : ℕ} : @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (n + 1) := by
  sorry -- construction hole
/-- `1 : Fin (n + 1)`, through `boundarySide._proof_1` as in the formalization. -/
macro "finOne[" n:term "]" : term =>
  `(@OfNat.ofNat (Fin ($n + 1)) (nat_lit 1)
    (@Fin.instOfNat ($n + 1) (@BGW.Combinatorics.Dissection.boundarySide._proof_1 $n) (nat_lit 1)))
/-- A side of the `(n+1)`-gon, indexed by its counterclockwise initial vertex. -/
def boundarySide {n : ℕ} (i : Fin (n+1)) : Sym2 (Fin (n+1)) :=
  s(i, i + finOne[n])
def IsBoundary {n : ℕ} (e : Sym2 (Fin (n+1))) : Prop :=
  ∃ i, e = boundarySide i
/-- A diagonal is nondegenerate and is not a boundary edge. -/
def IsDiagonal {n : ℕ} (e : Sym2 (Fin (n+1))) : Prop :=
  ¬e.IsDiag ∧ ¬IsBoundary e
/-- `b` lies strictly between `a` and `c` in counterclockwise order. -/
def CyclicBetween {n : ℕ} (a b c : Fin (n+1)) : Prop :=
  0 < (b-a).val ∧ (b-a).val < (c-a).val
/-- Two chords cross when their endpoints strictly alternate on the boundary. -/
def Cross {n : ℕ} (e f : Sym2 (Fin (n+1))) : Prop :=
  ∃ a b c d : Fin (n+1), e = s(a,c) ∧ f = s(b,d) ∧
    CyclicBetween a b c ∧ CyclicBetween c d a
/-- A dissection of the `(n+1)`-gon: a noncrossing set of diagonals. -/
structure PolygonDissection (n : ℕ) where
  diagonals : Finset (Sym2 (Fin (n+1)))
  isDiagonal : ∀ e ∈ diagonals, IsDiagonal e
  noncrossing : ∀ e ∈ diagonals, ∀ f ∈ diagonals, ¬Cross e f
/-- The extensionality lemma generated by `@[ext]` in the formalization. -/
theorem PolygonDissection.ext {n : ℕ} {x y : PolygonDissection n} (diagonals : x.diagonals = y.diagonals) :
    x = y := by sorry -- construction hole
noncomputable instance PolygonDissection.instFintype (n : ℕ) : Fintype (PolygonDissection n) :=
  Fintype.ofInjective PolygonDissection.diagonals fun _ _ h => PolygonDissection.ext h
def IsEdge {n : ℕ} (D : PolygonDissection n) (e : Sym2 (Fin (n+1))) : Prop :=
  IsBoundary e ∨ e ∈ D.diagonals
abbrev Dart (n : ℕ) := Fin (n+1) × Fin (n+1)
def IsDart {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Prop :=
  s(d.1,d.2) ∈ D.diagonals ∨ ∃ i, d = (i, i + finOne[n])
noncomputable def darts {n : ℕ} (D : PolygonDissection n) : Finset (Dart n) := by
  classical
  exact Finset.univ.filter (IsDart D)
/-- The next vertex after `u` around `v` (`u` if there is none). -/
noncomputable def nextVertex {n : ℕ} (D : PolygonDissection n) (v u : Fin (n+1)) : Fin (n+1) := by
  classical
  exact if h : {w | w ≠ u ∧ IsEdge D s(v,w)}.Nonempty then
    Function.argminOn (fun w : Fin (n+1) => (u-w).val) _ h
  else u
noncomputable def nextDart {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Dart n :=
  (d.2, nextVertex D d.2 d.1)
noncomputable def faceOf {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Finset (Dart n) :=
  (List.iterate (nextDart D) d (Fintype.card (Dart n))).toFinset
/-- The faces, as sets of darts. -/
noncomputable def faces {n : ℕ} (D : PolygonDissection n) : Finset (Finset (Dart n)) :=
  (darts D).image (faceOf D)
def faceDegree {n : ℕ} (F : Finset (Dart n)) : ℕ := F.card
theorem reflect._proof_1 {n : ℕ} (D : PolygonDissection n) :
    ∀ e ∈ Finset.image (Sym2.map Neg.neg) D.diagonals, IsDiagonal e := by sorry
theorem reflect._proof_2 {n : ℕ} (D : PolygonDissection n) :
    ∀ e ∈ Finset.image (Sym2.map Neg.neg) D.diagonals,
      ∀ f ∈ Finset.image (Sym2.map Neg.neg) D.diagonals, ¬Cross e f := by sorry
/-- The reflected dissection (clockwise orientation of Curien–Haas–Kortchemski). -/
def reflect {n : ℕ} (D : PolygonDissection n) : PolygonDissection n where
  diagonals := D.diagonals.image (Sym2.map Neg.neg)
  isDiagonal := reflect._proof_1 D
  noncrossing := reflect._proof_2 D
theorem reflect_reflect {n : ℕ} (D : PolygonDissection n) : reflect (reflect D) = D := by sorry
/-- Dissections of an `m`-gon in the clockwise convention (index `m - 1`). -/
structure ClockwiseDissection (m : ℕ) where
  dissection : PolygonDissection (m-1)
theorem reflectToClockwise._proof_1 {n : ℕ} (D : ClockwiseDissection (n + 1)) :
    (fun D : PolygonDissection n => (⟨reflect D⟩ : ClockwiseDissection (n + 1)))
      ((fun D : ClockwiseDissection (n + 1) => (reflect D.dissection : PolygonDissection n)) D) = D := by sorry
def reflectToClockwise {n : ℕ} : PolygonDissection n ≃ ClockwiseDissection (n+1) where
  toFun D := ⟨reflect D⟩
  invFun D := reflect D.dissection
  left_inv D := reflect_reflect D
  right_inv D := reflectToClockwise._proof_1 D
theorem ClockwiseDissection.instFintype._proof_1 (m : ℕ) (x : PolygonDissection (m - 1)) :
    (ClockwiseDissection.mk x).dissection = (ClockwiseDissection.mk x).dissection := by
  sorry -- construction hole
theorem ClockwiseDissection.instFintype._proof_2 (m : ℕ) (x : ClockwiseDissection m) :
    ClockwiseDissection.mk x.dissection = ClockwiseDissection.mk x.dissection := by
  sorry -- construction hole
instance ClockwiseDissection.instFintype (m : ℕ) : Fintype (ClockwiseDissection m) :=
  Fintype.ofEquiv (PolygonDissection (m - 1))
    ⟨ClockwiseDissection.mk, ClockwiseDissection.dissection, ClockwiseDissection.instFintype._proof_1 m,
      ClockwiseDissection.instFintype._proof_2 m⟩
/-- The product of the face weights `w (degree − 1)`. -/
def dissectionWeight (w : ℕ → ℝ≥0∞) {n : ℕ} (D : PolygonDissection n) : ℝ≥0∞ :=
  ∏ F ∈ faces D, w (faceDegree F - 1)
def dissectionNormalizer (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ D : PolygonDissection n, dissectionWeight w D
theorem dissectionNormalizer_ne_top (μ : PMF ℕ) (n : ℕ) :
    dissectionNormalizer μ n ≠ ∞ := by sorry
theorem weightedDissectionPMF._proof_1 (w : ℕ → ℝ≥0∞) (n : ℕ) (hpos : 0 < dissectionNormalizer w n) :
    dissectionNormalizer w n ≠ 0 := by sorry -- construction hole
def weightedDissectionPMF (w : ℕ → ℝ≥0∞) (n : ℕ) (hpos : 0 < dissectionNormalizer w n)
    (htop : dissectionNormalizer w n ≠ ∞) : PMF (PolygonDissection n) :=
  BGW.Probability.weightedFinitePMF (dissectionWeight w) (weightedDissectionPMF._proof_1 w n hpos) htop
/-- The Boltzmann dissection law of an offspring distribution. -/
def dissectionPMF (μ : PMF ℕ) (n : ℕ) (h : 0 < dissectionNormalizer μ n) :
    PMF (PolygonDissection n) :=
  weightedDissectionPMF μ n h (dissectionNormalizer_ne_top μ n)
def clockwiseDissectionWeight (w : ℕ → ℝ≥0∞) {n : ℕ} (D : ClockwiseDissection (n+1)) : ℝ≥0∞ :=
  dissectionWeight w ((reflectToClockwise (n := n)).symm D)
def clockwiseDissectionNormalizer (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ D : ClockwiseDissection (n+1), clockwiseDissectionWeight w D
theorem clockwiseDissectionPMF._proof_1 (μ : PMF ℕ) (n : ℕ) (h : 0 < clockwiseDissectionNormalizer μ n) :
    0 < dissectionNormalizer μ n := by sorry
/-- The Boltzmann dissection law on `(n+1)`-gons, clockwise convention. -/
def clockwiseDissectionPMF (μ : PMF ℕ) (n : ℕ) (h : 0 < clockwiseDissectionNormalizer μ n) :
    PMF (ClockwiseDissection (n+1)) :=
  (dissectionPMF μ n (clockwiseDissectionPMF._proof_1 μ n h)).map (reflectToClockwise (n := n))
theorem ClockwiseDissection.graph._proof_2 {n : ℕ} (D : ClockwiseDissection (n + 1)) :
    Std.Symm fun u v : Fin (n + 1) => IsEdge D.dissection s(u, v) := by sorry
theorem ClockwiseDissection.graph._proof_3 {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    Std.Irrefl fun u v : Fin (n + 1) => IsEdge D.dissection s(u, v) := by sorry
/-- The graph of a dissection: sides and diagonals. -/
def ClockwiseDissection.graph {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v := IsEdge D.dissection s(u,v)
  symm := ClockwiseDissection.graph._proof_2 D
  loopless := ClockwiseDissection.graph._proof_3 hn D
theorem ClockwiseDissection.graph_connected {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    (ClockwiseDissection.graph hn D).Connected := by sorry
noncomputable def offspringEvenMass (μ : Measure ℕ) : ℝ≥0∞ :=
  ∑' i, μ {2 * i}
theorem meanGeodesicIncrement._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem meanGeodesicIncrement._proof_2 : ((3 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The constant `(σ² + μ{0} e/(2e − μ{0}))/4` of Curien–Haas–Kortchemski (`e` the even mass). -/
noncomputable def meanGeodesicIncrement (μ : Measure ℕ) : ℝ :=
  (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ +
    (μ {0}).toReal * (offspringEvenMass μ).toReal /
      (litR[2, meanGeodesicIncrement._proof_1] * (offspringEvenMass μ).toReal - (μ {0}).toReal)) /
    litR[4, meanGeodesicIncrement._proof_2]
theorem meanGeodesicIncrement_pos (μ : PMF ℕ)
    (hmean : BGW.LocallyFinite.offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0) :
    0 < meanGeodesicIncrement μ.toMeasure := by sorry
/-- The Borel σ-algebra of the GH space (a local instance of the library). -/
noncomputable def ghMeasurableSpace : MeasurableSpace GromovHausdorff.GHSpace :=
  borel GromovHausdorff.GHSpace
attribute [instance_reducible, local instance] ghMeasurableSpace
theorem ghBorelSpace : BorelSpace GromovHausdorff.GHSpace := ⟨rfl⟩
attribute [local instance] ghBorelSpace
-- `0`, `<` and `⁻¹` are spelled through the field structure of `ℝ`, as in the formalization.
theorem polygonUnitScale._proof_1 (N : ℕ) (hN : 0 < N) :
    @LT.lt ℝ (@Preorder.toLT ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder))
      (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ (@MulZeroClass.toZero ℝ (@MulZeroOneClass.toMulZeroClass ℝ
        (@MonoidWithZero.toMulZeroOneClass ℝ (@GroupWithZero.toMonoidWithZero ℝ
          (@DivisionSemiring.toGroupWithZero ℝ (@Semifield.toDivisionSemiring ℝ
            (@Field.toSemifield ℝ Real.instField)))))))))
      (@Inv.inv ℝ (@InvOneClass.toInv ℝ (@DivInvOneMonoid.toInvOneClass ℝ (@DivisionMonoid.toDivInvOneMonoid ℝ
        (@GroupWithZero.toDivisionMonoid ℝ (@DivisionSemiring.toGroupWithZero ℝ (@Semifield.toDivisionSemiring ℝ
          (@Field.toSemifield ℝ Real.instField)))))))
        (Real.sqrt (N : ℝ))) := by sorry -- construction hole
/-- The scale `1 / √N` of an `N`-gon. -/
def polygonUnitScale (N : ℕ) (hN : 0 < N) : Set.Ioi (0 : ℝ) :=
  ⟨(Real.sqrt N)⁻¹, polygonUnitScale._proof_1 N hN⟩
theorem leafConditionedTreeScale._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The tree scale `2 / (σ √μ₀)`. -/
noncomputable def leafConditionedTreeScale (μ : PMF ℕ) : ℝ :=
  litR[2, leafConditionedTreeScale._proof_1] /
    (Real.sqrt (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ.toMeasure) * Real.sqrt (μ 0).toReal)
theorem leafConditionedTreeScale_pos (μ : PMF ℕ)
    (hmean : BGW.LocallyFinite.offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    0 < leafConditionedTreeScale μ := by sorry
theorem clockwiseDissectionGH._proof_1 {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (c : Set.Ioi (0 : ℝ)) :
    @CompactSpace (ScaledMetric c (Fin (n + 1)))
      (@ScaledMetric.instTopologicalSpace c (Fin (n + 1))
        (@UniformSpace.toTopologicalSpace (Fin (n + 1)) (@PseudoMetricSpace.toUniformSpace (Fin (n + 1))
          (@MetricSpace.toPseudoMetricSpace (Fin (n + 1))
            (SimpleGraph.Connected.metricSpace (ClockwiseDissection.graph_connected hn D)))))) := by sorry
theorem clockwiseDissectionGH._proof_2 {n : ℕ} (c : Set.Ioi (0 : ℝ)) :
    Nonempty (ScaledMetric c (Fin (n + 1))) := by sorry
/-- The GH class of `c · D` (vertices of the dissection, graph distance times `c`). -/
noncomputable def clockwiseDissectionGH {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (c : Set.Ioi (0 : ℝ)) : GromovHausdorff.GHSpace :=
  @GromovHausdorff.toGHSpace (ScaledMetric c (Fin (n + 1)))
    (@ScaledMetric.instMetricSpace c (Fin (n + 1))
      (SimpleGraph.Connected.metricSpace (ClockwiseDissection.graph_connected hn D)))
    (clockwiseDissectionGH._proof_1 hn D c) (clockwiseDissectionGH._proof_2 c)
theorem clockwiseDissectionGHLaw._proof_1 (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c : Set.Ioi (0 : ℝ)) :
    IsProbabilityMeasure ((clockwiseDissectionPMF μ n h).map (fun D => clockwiseDissectionGH hn D c)).toMeasure := by
  sorry -- construction hole
/-- The GH law of `c · D_n` for the Boltzmann dissection `D_n` of the `(n+1)`-gon. -/
noncomputable def clockwiseDissectionGHLaw (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c : Set.Ioi (0 : ℝ)) :
    ProbabilityMeasure GromovHausdorff.GHSpace :=
  ⟨((clockwiseDissectionPMF μ n h).map (fun D => clockwiseDissectionGH hn D c)).toMeasure,
    clockwiseDissectionGHLaw._proof_1 μ hn h c⟩
/-- Definition hole: the law of `c · 𝒯_𝐞`, the tree coded by `c` times the normalized Brownian
excursion (in the library: the `c / 2` scaling of the law of `𝒯_{2𝐞}`, through the Vervaat
transform of the Brownian bridge). Pinned by `clockwiseDissection_gh_tendsto` and
`PercolationLooptrees.Palomar.scaledCrtGHLaw_eq_map_ghScale`. -/
noncomputable def scaledCrtGHLaw (c : ℝ) (hc : 0 < c) : ProbabilityMeasure GromovHausdorff.GHSpace :=
  sorry
/-- **Curien–Haas–Kortchemski** (pin of `scaledCrtGHLaw`): for a critical offspring law with no
unary offspring and an exponential moment, the Boltzmann dissection of the `(q_k+1)`-gon with
distances divided by `√(q_k+1)` converges in law to `scaledCrtGHLaw (c_tree · c_geo)`. -/
theorem clockwiseDissection_gh_tendsto (μ : PMF ℕ)
    (hmean : BGW.LocallyFinite.offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) :
    Tendsto (fun k => clockwiseDissectionGHLaw μ (hq k) (hμq k)
      (polygonUnitScale (q k + 1) (Nat.succ_pos _))) atTop
      (𝓝 (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)))) := by sorry
/-- Satisfiability of the hypotheses of `clockwiseDissection_gh_tendsto` (so that it determines
`scaledCrtGHLaw`): an admissible offspring law exists (in the Solution, the law of uniform
dissections, `μ 0 = (1 − 2c)/(1 − c)`, `μ 1 = 0`, `μ (k + 2) = c^{k+1}`, `c = 1 − √2/2`). -/
theorem _root_.PercolationLooptrees.Palomar.exists_admissible_offspring_crt :
    ∃ μ : PMF ℕ, BGW.LocallyFinite.offspringMean μ.toMeasure = 1 ∧ μ 1 = 0 ∧
      (∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) ∧
      ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧ (∀ k, 2 ≤ q k) ∧
        ∀ k, 0 < BGW.Combinatorics.Dissection.clockwiseDissectionNormalizer μ (q k) := by sorry
end BGW.Combinatorics.Dissection
end

/-! ## Local maps, percolation, hulls, the UIPT, `C_a` (`PercolationLooptrees.Defs`) -/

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
/-- The white hull `H°`. -/
def whiteHull : DartMap D Unit :=
  match X.root with
  | none => DartMap.empty
  | some ρ => X.hullAt .white ρ
/-- The perimeter `#∂H°`. -/
def whitePerimeter : ℕ∞ :=
  match X.root with
  | none => 0
  | some ρ => X.hullPerimeterAt .white ρ
/-- `H° = h`. -/
def IsWhiteHull (h : ExposureBoundaryMap) : Prop := X.whiteHull.IsIsoTo (ballOf h)
end DartMap
namespace BallType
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
def IsWhiteHull (h : ExposureBoundaryMap) : Prop := M.realize.IsWhiteHull h
def IsWhiteHullFinite : Prop := M.realize.whiteHull.darts.Finite
end LocalMap

theorem rc._proof_1 : ((431 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The critical radius `r_c = 1/√432`. -/
def rc : ℝ := 1 / Real.sqrt litR[432, PercolationLooptrees.rc._proof_1]
theorem gammaC._proof_1 : ((2 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `γ = √3 − 1`. -/
def gammaC : ℝ := Real.sqrt litR[3, PercolationLooptrees.gammaC._proof_1] - 1
theorem xi._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `ξ = γ/(γ + 2a)`. -/
def xi (a : ℝ) : ℝ := gammaC / (gammaC + litR[2, PercolationLooptrees.xi._proof_1] * a)
/-- `w_{n,p}`: the number of rooted triangulations with simple boundary of perimeter `p` and `n` inner
vertices (loops and multiple edges allowed). -/
def w (n p : ℕ) : ℕ := Nat.card (SimpleBoundaryTriangulation n p)
theorem q._proof_1 : ((11 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `q_k = 12^{-k} Σ_n w_{n,k} r_c^n`. -/
def q (k : ℕ) : ℝ := (litR[12, PercolationLooptrees.q._proof_1])⁻¹ ^ k * ∑' n : ℕ, (w n k : ℝ) * rc ^ n
def Zbullet : ℝ := ∑' j : ℕ, q (j + 1)
/-- `μ^•(j) = q_{j+1}/Z_•` with `Z_• = Σ_{j ≥ 0} q_{j+1}`. -/
def muBlack (j : ℕ) : ℝ := q (j + 1) / Zbullet
-- `bootstrap.genMatcherCode false` only gives `nuJS` its own `match` auxiliary, as in the formalization.
set_option bootstrap.genMatcherCode false in
/-- The offspring law `ν_0 = 1 − λ`, `ν_k = λ μ_{k−1}` (`k ≥ 1`) of Proposition 3.6. -/
def nuJS (lam : ℝ) (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - lam
  | k + 1 => lam * μ k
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

open GromovHausdorff
open scoped BoundedContinuousFunction

namespace PercolationLooptrees
/-- The Borel σ-algebra of the Gromov–Hausdorff space. -/
instance ghSpaceMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace
theorem ghScale._proof_1 : ∀ (c : ℝ) (X : GHSpace) (h : (0 : ℝ) < c),
    CompactSpace (BGW.MetricMeasure.ScaledMetric (⟨c, h⟩ : Set.Ioi (0 : ℝ)) X.Rep) := by sorry
theorem ghScale._proof_2 : ∀ (c : ℝ) (X : GHSpace) (h : (0 : ℝ) < c),
    Nonempty (BGW.MetricMeasure.ScaledMetric (⟨c, h⟩ : Set.Ioi (0 : ℝ)) X.Rep) := by sorry
theorem ghScale._proof_3 : @CompactSpace PUnit.{1} (@UniformSpace.toTopologicalSpace PUnit.{1}
    (@PseudoMetricSpace.toUniformSpace PUnit.{1} (@MetricSpace.toPseudoMetricSpace PUnit.{1} instMetricSpacePUnit))) := by
  sorry
/-- Scaling of a GH class: `c · X` for `c > 0`; the one-point class for `c ≤ 0`. -/
def ghScale (c : ℝ) (X : GHSpace) : GHSpace :=
  if h : 0 < c then
    @toGHSpace (BGW.MetricMeasure.ScaledMetric ⟨c, h⟩ X.Rep) _ (ghScale._proof_1 c X h) (ghScale._proof_2 c X h)
  else @toGHSpace PUnit.{1} _ ghScale._proof_3 _
/-- Convergence in distribution (weak convergence): integrals of bounded continuous functions converge. -/
def ConvergesInDistribution {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : ℕ → Measure X) (L : Measure X) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂P n) atTop (𝓝 (∫ x, f x ∂L))
theorem whiteHullLawGivenPerimeter._proof_1 : @IsScalarTower ENNReal ENNReal ENNReal (@Algebra.toSMul ENNReal ENNReal
  ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal
  ENNReal.instCommSemiring)) (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal (@instDistribOfSemiring ENNReal
  (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) (@Algebra.toSMul ENNReal ENNReal
  ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal
  ENNReal.instCommSemiring)) := by sorry
/-- The law of `H°_a(n)`: the white hull of the percolated UIPT of law `ν`, conditioned on the event that the
percolation is nice, `#∂H° = n` and `|H°| < ∞`, as a law on finite hulls. -/
def whiteHullLawGivenPerimeter (ν : Measure (LocalMap Colour)) (n : ℕ) :
    Measure ExposureBoundaryMap :=
  Measure.sum fun h : ExposureBoundaryMap =>
    smulMeasure[PercolationLooptrees.whiteHullLawGivenPerimeter._proof_1]
      (ProbabilityTheory.cond ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ M.IsWhiteHullFinite}
        {M | M.IsWhiteHull h}) (Measure.dirac h)
/-- The law of `s · ∂H` (as a GH class) for a random finite hull `H` of law `P`. -/
def scaledBoundaryLaw (P : Measure ExposureBoundaryMap) (s : ℝ) : Measure GHSpace :=
  P.map fun T => ghScale s (scoopGH T)
/-- `ν_a` (Section 3.2). -/
def nuA (a : ℝ) : ℕ → ℝ := nuJS (xi a) muBlack
/-- The generating function `F_a(z) = Σ_k ν_a(k) z^k`. -/
def genFunA (a z : ℝ) : ℝ := ∑' k : ℕ, nuA a k * z ^ k
/-- `λ_a`: a `λ ∈ (0, 1)` with `λ F_a'(λ) = F_a(λ)`, chosen by `Classical.epsilon`. -/
def tiltParam (a : ℝ) : ℝ :=
  Classical.epsilon fun l : ℝ =>
    0 < l ∧ l < 1 ∧ ∑' k : ℕ, (k : ℝ) * nuA a k * l ^ k = genFunA a l
/-- The critical tilted offspring law `ν̃_a(k) = ν_a(k) λ_a^k / F_a(λ_a)`. -/
def nuTilde (a : ℝ) (k : ℕ) : ℝ := nuA a k * tiltParam a ^ k / genFunA a (tiltParam a)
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

/-! ## The statements -/

section
open BGW BGW.RandomMaps MeasureTheory Filter Topology Asymptotics GromovHausdorff
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

/-- Existence of the UIPT (type I) as the local limit of uniform triangulations. -/
theorem exists_uipt : ∃ μ : Measure (LocalMap Unit), IsUIPT μ := by
  sorry -- statement

/-- Existence of the Bernoulli site percolation of a random map. -/
theorem exists_isBernoulliPercolation {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (μ : Measure (LocalMap Unit)) [IsProbabilityMeasure μ] :
    ∃ ν : Measure (LocalMap Colour), IsProbabilityMeasure ν ∧ IsBernoulliPercolation a μ ν := by
  sorry -- statement

/-- Pin of `SimpleGraph.Connected.metricSpace`: its distance is the graph distance. -/
theorem Palomar.dist_connectedMetricSpace {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (x y : V) :
    @dist V hG.metricSpace.toDist x y = (G.dist x y : ℝ) := by
  sorry -- statement

/-- Pin of `scaledCrtGHLaw`: `c · 𝒯_𝐞` is `𝒯_𝐞` with distances multiplied by `c`. -/
theorem Palomar.scaledCrtGHLaw_eq_map_ghScale (c : ℝ) (hc : 0 < c) (h1 : (0 : ℝ) < 1) :
    (BGW.Combinatorics.Dissection.scaledCrtGHLaw c hc : Measure GHSpace) =
      (BGW.Combinatorics.Dissection.scaledCrtGHLaw 1 h1 : Measure GHSpace).map (ghScale c) := by
  sorry -- statement

/-- **Theorem 1.2 (i)**, `1/2 < a < 1`: `n^{−1} · ∂H°_a(n) → C_a · 𝒞_1` in distribution for the
Gromov–Hausdorff topology (`𝒞_1` the circle of length `1`). -/
theorem theorem_1_2_supercritical {a : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    0 < Ca a ∧
      ConvergesInDistribution
        (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ)⁻¹))
        (Measure.dirac (BGW.Looptrees.circleGH (Ca a))) := by
  sorry -- statement

/-- **Theorem 1.2 (iii)**, `0 < a < 1/2`: `n^{−1/2} · ∂H°_a(n) → C_a · 𝒯_𝐞` in distribution for the
Gromov–Hausdorff topology (`𝒯_𝐞` the tree coded by the normalized Brownian excursion). -/
theorem theorem_1_2_subcritical {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    ∃ hC : 0 < Ca a,
      ConvergesInDistribution
        (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ) ^ (-(1 / 2 : ℝ))))
        (BGW.Combinatorics.Dissection.scaledCrtGHLaw (Ca a) hC : Measure GHSpace) := by
  sorry -- statement

end PercolationLooptrees
end

end
end
