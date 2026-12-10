module

public import PercolationLooptrees.Defs.UIPT
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.ConditionalProbability
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization
public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.DartMapOfRawMapIsRealization
public import PercolationLooptrees.Proofs.LocalMapHullDataOfIsRealization
public import PercolationLooptrees.Proofs.ExistsUipt
public import PercolationLooptrees.Proofs.IsUIPTUnique
public import PercolationLooptrees.Proofs.ExistsIsBernoulliPercolation
public import PercolationLooptrees.Proofs.IsBernoulliPercolationUnique
public import PercolationLooptrees.Proofs.IsBernoulliPercolationAeIsTriangulationLimit
public import PercolationLooptrees.Proofs.IsUIPTReverseInvariant
public import PercolationLooptrees.Proofs.UiptProbIsNice
public import PercolationLooptrees.Proofs.UiptHullDichotomy
public import PercolationLooptrees.Proofs.PercolateTruncate
public import PercolationLooptrees.Proofs.HullEventDeterminedByBall
public import PercolationLooptrees.Proofs.MeasurableSetIsNice
public import PercolationLooptrees.Proofs.MeasurableSetHullEvent
public import PercolationLooptrees.Proofs.MeasurableSetWhitePerimeterEq
public import PercolationLooptrees.Proofs.MeasurableHulls
public import PercolationLooptrees.Proofs.CardNecklace
public import PercolationLooptrees.Proofs.Proposition21
public import PercolationLooptrees.Proofs.Proposition21Finite
public import PercolationLooptrees.Proofs.Proposition21Weighted
public import PercolationLooptrees.Proofs.Proposition41
public import PercolationLooptrees.Proofs.Proposition42
public import PercolationLooptrees.Proofs.Proposition42Conditioned
public import PercolationLooptrees.Proofs.Proposition42VertexMap
public import PercolationLooptrees.Proofs.Proposition42Zero
public import PercolationLooptrees.Proofs.Theorem11
public import PercolationLooptrees.Proofs.Theorem11Joint
public import PercolationLooptrees.Proofs.BoltzmannPartitionEq
public import PercolationLooptrees.Proofs.Proposition51
public import PercolationLooptrees.Proofs.Proposition51Conditioned

/-!
# Statements: the UIPT, Propositions 2.1, 4.1, 4.2, 5.1 and Theorem 1.1

Every statement is proved; each body calls its helper in `PercolationLooptrees.Proofs`. Corrected statements
say what changed.

Sample spaces. `μ : Measure (LocalMap Unit)` with `IsUIPT μ` is the law of the UIPT `T_∞`;
`ν : Measure (LocalMap Colour)` with `IsBernoulliPercolation a μ ν` is the law of `T_∞` with its site
percolation of parameter `a` (unconditioned). The paper's laws are conditioned on the percolation being
nice (Section 4.1); they are written `ProbabilityTheory.cond ν {M | M.IsNice}`. Hull events forget the
colours (`H° = h` is an isomorphism of uncoloured maps), perimeters take values in `ℕ∞`.

Hulls of local maps are computed on a realization (`LocalMap.realize`), which is now required to be a
genuine rooted map (`DartMap.IsWellFormed`); realizations exist and are unique up to root-preserving
isomorphism, so hulls do not depend on the choice (first group of statements).

The vertex map `†` (`none`: perimeter `0`, one exposed vertex) is a possible hull: `IsHullMap`,
`IsHullShaped` include it, and its weight is `Qhull a {†} = r_c a` (`Q` itself, the paper's measure on
`𝕋^B`, gives it no mass).
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology Asymptotics
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

/-! ### Realizations: existence, uniqueness, independence of the choice -/

/-- (R1) Every local map has a realization on the darts `ℕ`: a well-formed dart map whose balls
are the given ones (the nested union of the balls). The decoration type must be inhabited: a dart
map carries a decoration function on all of `ℕ`. -/
theorem LocalMap.exists_isRealization {α : Type} [Nonempty α] (M : LocalMap α) :
    ∃ X : DartMap ℕ α, X.IsRealization M := by
  exact Proofs.LocalMapExistsIsRealization.main M

/-- (R2) Two realizations of the same local map are root-preservingly isomorphic (rigidity of
rooted maps makes the isomorphisms of the balls compatible). -/
theorem DartMap.IsRealization.isIsomorphic {α : Type} {M : LocalMap α} {X Y : DartMap ℕ α}
    (hX : X.IsRealization M) (hY : Y.IsRealization M) : X.IsIsomorphic Y := by
  exact Proofs.DartMapIsRealizationIsIsomorphic.main hX hY

/-- The dart map of a finite (library) map realizes its local map. -/
theorem DartMap.ofRawMap_isRealization {α : Type} {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → α) :
    (DartMap.ofRawMap R κ).IsRealization (DartMap.ofRawMap R κ).toLocal := by
  exact Proofs.DartMapOfRawMapIsRealization.main R κ

/-- (R3) The hull data of a local map are those of any of its realizations (on any dart type): the
definitions through `LocalMap.realize` do not depend on the choice. -/
theorem LocalMap.hullData_of_isRealization {M : LocalMap Colour} {D : Type}
    {X : DartMap D Colour} (hX : X.IsRealization M) :
    (M.IsNice ↔ X.IsNice) ∧ M.whitePerimeter = X.whitePerimeter ∧
      M.blackPerimeter = X.blackPerimeter ∧
      M.whiteHull = X.whiteHull.toLocal ∧ M.blackHull = X.blackHull.toLocal ∧
      M.whiteHullColoured = X.whiteHullColoured.toLocal ∧
      M.blackHullColoured = X.blackHullColoured.toLocal ∧
      (M.IsWhiteHullFinite ↔ X.whiteHull.darts.Finite) ∧
      (M.IsBlackHullFinite ↔ X.blackHull.darts.Finite) ∧
      (∀ h, M.IsWhiteHull h ↔ X.IsWhiteHull h) ∧ (∀ h, M.IsBlackHull h ↔ X.IsBlackHull h) ∧
      M.necklaceWord = X.necklaceWord ∧ M.flipReverse = X.flip.reverse.toLocal := by
  exact Proofs.LocalMapHullDataOfIsRealization.of_isIsomorphic hX.1
    (DartMap.IsRealization.isIsomorphic_of hX M.realize_isRealization)

/-! ### Supporting statements: the UIPT and its percolation (self-containment) -/

/-- Existence of the UIPT (type I) as the local limit of uniform triangulations (`eq:charT`). -/
theorem exists_uipt : ∃ μ : Measure (LocalMap Unit), IsUIPT μ := by
  exact Proofs.ExistsUipt.main

/-- Uniqueness of the UIPT: the ball laws determine the law on the local space. -/
theorem IsUIPT.unique {μ μ' : Measure (LocalMap Unit)} (hμ : IsUIPT μ) (hμ' : IsUIPT μ') :
    μ = μ' := by
  exact IsUIPT.unique_aux hμ hμ'

/-- Existence of the Bernoulli site percolation of a random map. -/
theorem exists_isBernoulliPercolation {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (μ : Measure (LocalMap Unit)) [IsProbabilityMeasure μ] :
    ∃ ν : Measure (LocalMap Colour), IsProbabilityMeasure ν ∧ IsBernoulliPercolation a μ ν := by
  exact Proofs.ExistsIsBernoulliPercolation.main ha0 ha1 μ

/-- Uniqueness of the law of the Bernoulli site percolation. -/
theorem IsBernoulliPercolation.unique {a : ℝ} {μ : Measure (LocalMap Unit)} [IsFiniteMeasure μ]
    {ν ν' : Measure (LocalMap Colour)} (hν : IsBernoulliPercolation a μ ν)
    (hν' : IsBernoulliPercolation a μ ν') : ν = ν' := by
  exact IsBernoulliPercolation.unique_aux hν hν'

/-- The percolated UIPT is supported by the closure of the finite coloured triangulations. -/
theorem IsBernoulliPercolation.ae_isTriangulationLimit {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) : ∀ᵐ M ∂ν, M.IsTriangulationLimit := by
  exact Proofs.IsBernoulliPercolationAeIsTriangulationLimit.main ha0 ha1 hμ hν

/-- Invariance of the UIPT under root reversal (used in Proposition 4.1). -/
theorem IsUIPT.reverse_invariant {μ : Measure (LocalMap Unit)} (hμ : IsUIPT μ)
    (S : Set (LocalMap Unit)) (hS : MeasurableSet S) : μ (LocalMap.reverse ⁻¹' S) = μ S := by
  exact Proofs.IsUIPTReverseInvariant.reverse_invariant_of_realizations hμ
    (fun M => LocalMap.exists_isRealization M) S hS

/-- The probability that the percolation is nice: `P_a(∘ → •) = (√3/2) a (1 − a)`, where `√3/2` is the
probability that the root edge of the UIPT is not a loop (limit of `w_{N−2,2}/w_{N−1,1}`). -/
theorem uipt_prob_isNice {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν) :
    ν {M | M.IsNice} = ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)) := by
  exact Proofs.UiptProbIsNice.main ha0 ha1 hμ hν

/-- **Finite interface and one infinite hull** (the facts quoted from Angel [Ang03] at the start of
Section 4.1 and used in the proof of Theorem 1.1): almost surely, if the percolation is nice, the
interface through the root edge is finite, i.e. both hull perimeters are finite, and, the UIPT being
infinite and one-ended, exactly one of the two hulls is finite. -/
theorem uipt_hull_dichotomy {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    ∀ᵐ M ∂ν, M.IsNice →
      M.whitePerimeter ≠ ⊤ ∧ M.blackPerimeter ≠ ⊤ ∧ Xor M.IsWhiteHullFinite M.IsBlackHullFinite := by
  exact Proofs.UiptHullDichotomy.main ha0 ha1 hμ hν

/-- The colour law of the balls of percolated finite maps: given the ball, its vertex colours are
i.i.d. (finite analogue of `IsBernoulliPercolation`). -/
theorem percolate_truncate {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (P : Measure ExposureBoundaryMap)
    (r : ℕ) (B : BallType Colour) :
    percolate a P {b | b.truncate r = B} = P {T | (ballOf T).truncate r = B.forget} * colourWeight a B := by
  exact Proofs.PercolateTruncate.percolate_truncate_aux ha0 ha1 P r B

/-- Locality of the hull events (the clopen test behind the passage to the limit in Proposition 4.2):
the event `{nice, H° = h, #∂H• = m}` is decided by the ball of a radius depending only on `(h, m)`,
uniformly over finite coloured triangulations and their local limits (`h = †` and `m = 0`
included). -/
theorem hullEvent_determined_by_ball (h : ExposureBoundaryMap) (m : ℕ) :
    ∃ (R : ℕ) (S : Set (BallType Colour)),
      (∀ b : BallType Colour, b.IsColouredTriangulation →
        (b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞) ↔ b.truncate R ∈ S)) ∧
      ∀ M : LocalMap Colour, M.IsTriangulationLimit →
        (M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞) ↔ M.ball R ∈ S) := by
  exact Proofs.HullEventDeterminedByBall.of_local
    (fun M => Proofs.LocalMapExistsIsRealization.main M) h m (DartMap.hullEvent_local h m)

/-- Measurability of the hull events and of the hull pair (true for every local map: the
realization is genuine and unique up to isomorphism). -/
theorem measurableSet_isNice : MeasurableSet {M : LocalMap Colour | M.IsNice} := by
  exact Proofs.MeasurableSetIsNice.main

theorem measurableSet_hullEvent (h : ExposureBoundaryMap) (m : ℕ∞) :
    MeasurableSet {M : LocalMap Colour | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = m} := by
  exact Proofs.MeasurableSetHullEvent.main h m

theorem measurableSet_whitePerimeter_eq (n : ℕ∞) :
    MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n} := by
  exact Proofs.MeasurableSetWhitePerimeterEq.main n

theorem measurable_hulls : Measurable fun M : LocalMap Colour => (M.whiteHull, M.blackHull) := by
  exact Proofs.MeasurableHulls.main

/-! ### Proposition 2.1 (necklace surgery) -/

/-- The number of `(n, m)`-necklaces is `binom(n+m, n)` (Section 2.2). -/
theorem card_necklace (n m : ℕ) : Nat.card (Necklace n m) = (n + m).choose n := by
  exact Proofs.CardNecklace.natCard_necklace n m

/-- **Proposition 2.1** (necklace surgery). For `n + m > 0`, the decomposition
`M ↦ (H°, H•, necklace)` (coloured hulls, possibly infinite, and the word read along the interface
through the root edge) is a bijection from the nicely percolated triangulations, finite or infinite
(the local maps of `IsTriangulationLimit`: vertex-coloured, locally finite planar maps all of whose
faces are triangles), whose root interface is finite, i.e. `#∂H° = n` and `#∂H• = m`, onto the
triples formed by a possible hull of perimeter `n` with white boundary, a possible hull of perimeter
`m` with black boundary (either may be infinite, or `†`), and an `(n, m)`-necklace. Its inverse is
the gluing of the two hulls along the necklace, the root of the necklace being the root of the
triangulation. -/
theorem proposition_2_1 (n m : ℕ) (hnm : 0 < n + m) :
    Set.BijOn
      (fun M : LocalMap Colour => (M.whiteHullColoured, M.blackHullColoured, M.necklaceWord))
      {M | M.IsTriangulationLimit ∧ M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
        M.blackPerimeter = (m : ℕ∞)}
      {p | p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧ p.2.2 ∈ necklaceWords n m} := by
  exact Proofs.Proposition21.main n m hnm

/-- **Proposition 2.1**, finite triangulations (the form used to count in Propositions 4.2 and 5.1):
the same decomposition is a bijection between nicely percolated finite triangulations of the sphere
with `#∂H° = n`, `#∂H• = m` and the triples (finite possible hulls of perimeters `n`, `m` with white,
resp. black, boundary, `(n, m)`-necklace), and the vertices of the triangulation are those of its two
hulls (the necklace has no vertex of its own). -/
theorem proposition_2_1_finite (n m : ℕ) (hnm : 0 < n + m) :
    Set.BijOn
      (fun b : BallType Colour => (b.whiteHullColoured, b.blackHullColoured, b.necklaceWord))
      {b | b.IsColouredTriangulation ∧ b.IsNice ∧ b.whitePerimeter = (n : ℕ∞) ∧
        b.blackPerimeter = (m : ℕ∞)}
      {p | p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧ p.2.2 ∈ necklaceWords n m} ∧
    ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice → b.whitePerimeter = (n : ℕ∞) →
      b.blackPerimeter = (m : ℕ∞) →
      b.shape.totalVertexCount =
        b.whiteHullColoured.shape.totalVertexCount + b.blackHullColoured.shape.totalVertexCount := by
  exact Proofs.Proposition21Finite.main n m hnm

open scoped Classical in
/-- **Proposition 2.1**, weighted counting form (the first display of the proof of Proposition 4.2):
for a possible finite hull `h` (a triangulation with boundary of perimeter `n`, or `†` with `n = 0`)
and `n + m > 0`, the percolation weight of the nicely coloured triangulations of the sphere with `N`
vertices, `H° = h` and `#∂H• = m` is `a^{#𝓔(h)} binom(n+m, n) Σ_t (1 − a)^{#𝓔(t)}`, the sum running
over the possible finite hulls `t` of perimeter `m` (`t = †` if `m = 0`) with `N − #V(h)` vertices.
(For `n = m = 0` the left side vanishes and the right side does not.) -/
theorem proposition_2_1_weighted {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (N : ℕ)
    (h : ExposureBoundaryMap) (hh : IsHullMap h) (m : ℕ) (hnm : 0 < h.perimeter + m) :
    ∑' b : BallType Colour,
        (if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
            b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0) =
      ENNReal.ofReal (a ^ h.exposedVertexCount * ((h.perimeter + m).choose h.perimeter : ℝ)) *
        ∑' t : ExposureBoundaryMap,
          (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
            then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) := by
  exact Proofs.Proposition21Weighted.of ha0 ha1 Proofs.Proposition21Finite.main
    (fun _ hb hn => BallType.colourWeight_eq_hulls
      DartMap.whiteHull_isHullShaped DartMap.blackHull_isHullShaped a hb hn)
    (fun _ hb hn h => BallType.isWhiteHull_iff_whiteHullColoured_shape hb hn h) N h hh m hnm

/-! ### Section 4.1 -/

/-- **Proposition 4.1.** `(H°_a, H•_a) = (H•_{1−a}, H°_{1−a})` in distribution, both laws conditioned
on the percolation being nice. Stated on measurable sets of pairs of (possibly infinite) hulls, with
preimages evaluated by the outer measure (not vacuous if measurability failed). -/
theorem proposition_4_1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ : Measure (LocalMap Unit)}
    {ν ν' : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    (hν' : IsBernoulliPercolation (1 - a) μ ν') (S : Set (LocalMap Unit × LocalMap Unit))
    (hS : MeasurableSet S) :
    ProbabilityTheory.cond ν {M | M.IsNice}
        ((fun M : LocalMap Colour => (M.whiteHull, M.blackHull)) ⁻¹' S) =
      ProbabilityTheory.cond ν' {M | M.IsNice}
        ((fun M : LocalMap Colour => (M.blackHull, M.whiteHull)) ⁻¹' S) := by
  exact Proofs.Proposition41.main ha0 ha1 hμ hν hν' S hS

/-- **Proposition 4.2** (as printed, corrected normalisation: joint law). For a finite triangulation
with boundary `h ∈ 𝕋^B` of perimeter `n` and every `m ≥ 1`,
`P_a(nice, H° = h, #∂H• = m) = 72 √(6π) 12^n Q_a(h) binom(n+m, n) 12^m K_{1−a}(m)`.

Correction: the paper states this formula for the law conditioned on nice; its proof computes the
joint probability with the event `nice` (the conditioned form is `proposition_4_2_conditioned`). The
cases `h = †` and `m = 0` are `proposition_4_2_vertexMap` and `proposition_4_2_zero`. -/
theorem proposition_4_2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    (h : ExposureBoundaryMap) (hh : IsTriangulationWithBoundary h) (m : ℕ) (hm : 1 ≤ m) :
    ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
          ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m) * Q a {h} := by
  exact Proofs.Proposition42.main ha0 ha1 hμ hν h hh m hm

/-- **Proposition 4.2** (as printed, corrected normalisation: conditioned law). For `h ∈ 𝕋^B` and
`m ≥ 1`, conditionally on nice,
`P_a(H° = h, #∂H• = m | nice) = 72 √(6π) / ((√3/2) a (1 − a)) · 12^n Q_a(h) binom(n+m, n) 12^m K_{1−a}(m)`.

Correction: the paper's display lacks the factor `1/P_a(nice) = 1/((√3/2) a (1 − a))`. -/
theorem proposition_4_2_conditioned {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (h : ExposureBoundaryMap)
    (hh : IsTriangulationWithBoundary h) (m : ℕ) (hm : 1 ≤ m) :
    ProbabilityTheory.cond ν {M | M.IsNice}
        {M | M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) / (Real.sqrt 3 / 2 * a * (1 - a)) *
          12 ^ h.perimeter * ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m *
          Ka (1 - a) m) * Q a {h} := by
  exact Proofs.Proposition42Conditioned.of_joint ha0 ha1 Proofs.MeasurableSetIsNice.main
    (Proofs.UiptProbIsNice.main ha0 ha1 hμ hν) h m
    (Proofs.Proposition42.main ha0 ha1 hμ hν h hh m hm)

/-- **Proposition 4.2 for `H° = †`** (not stated in the paper; used in the proof of Theorem 1.1, in
the sum over finite hulls of perimeter `0`): for `m ≥ 1`,
`P_a(nice, H° = †, #∂H• = m) = 72 √(6π) · r_c a · 12^m K_{1−a}(m)`, i.e. the formula of
Proposition 4.2 with `n = 0` and `Q_a(†) := Qhull a {†} = r_c a`. -/
theorem proposition_4_2_vertexMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (m : ℕ) (hm : 1 ≤ m) :
    ν {M | M.IsNice ∧ M.IsWhiteHull none ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ m * Ka (1 - a) m) * Qhull a {none} := by
  exact Proofs.Proposition42VertexMap.main ha0 ha1 hμ hν m hm

/-- **Proposition 4.2 for `m = 0`** (not stated in the paper): a finite white hull never comes with
`H• = †` in the UIPT (`#∂H• = 0` forces `H•= †`, and then `H°` is the whole infinite map minus the
star of the black origin). -/
theorem proposition_4_2_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (h : ExposureBoundaryMap) :
    ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = 0} = 0 := by
  exact Proofs.Proposition42Zero.main ha0 ha1 hμ hν h

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1** (corrected constant). For `a = 1/2`, conditionally on nice,
`P(#∂H° = n) ∼ 4 · 3^{1/6} / Γ(−2/3)² · n^{−4/3}`.

Correction: the paper's constant is `3/(2 |Γ(−2/3)|³)`; it inherits the errors of Proposition 4.2
(normalisation) and Corollary 6.7 (second constant). -/
theorem theorem_1_1 {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation (1 / 2) μ ν) :
    IsEquivalent atTop
      (fun n : ℕ => (ProbabilityTheory.cond ν {M | M.IsNice} {M | M.whitePerimeter = n}).toReal)
      (fun n : ℕ => 4 * (3 : ℝ) ^ (1 / 6 : ℝ) / Real.Gamma (-2 / 3) ^ 2 * (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  exact Proofs.Theorem11.of_joint Proofs.MeasurableSetIsNice.main
    (by rw [Proofs.UiptProbIsNice.main (by norm_num) (by norm_num) hμ hν]; congr 1; ring)
    (Proofs.Theorem11Joint.main_of_dich hμ hν
        (Proofs.UiptHullDichotomy.hdich_of (by norm_num) (by norm_num) hμ hν
          (Proofs.UiptOneEnded.hend (by norm_num) (by norm_num) hμ hν)))

/-- Theorem 1.1, joint form: `P(nice, #∂H° = n) ∼ 3^{2/3} / (2 Γ(−2/3)²) · n^{−4/3}`. -/
theorem theorem_1_1_joint {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation (1 / 2) μ ν) :
    IsEquivalent atTop
      (fun n : ℕ => (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal)
      (fun n : ℕ => (3 : ℝ) ^ (2 / 3 : ℝ) / (2 * Real.Gamma (-2 / 3) ^ 2) *
        (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  exact Proofs.Theorem11Joint.main_of_dich hμ hν
      (Proofs.UiptHullDichotomy.hdich_of (by norm_num) (by norm_num) hμ hν
        (Proofs.UiptOneEnded.hend (by norm_num) (by norm_num) hμ hν))

/-! ### Section 5.1 -/

/-- The Boltzmann partition function of Section 5.1 over rooted triangulations of the sphere:
`Σ_{T ∈ 𝕋} r_c^{#V(T)} = r_c Z_1 − r_c²` with `Z_1 = Σ_n w_{n,1} r_c^n = (2 − √3)/4`.

Correction: the paper states `(192 √3)^{−1} = r_c² Z_2` (`Z_2 = 3√3/4`), which is the sum over
triangulations of the 2-gon including the single edge, not over triangulations of the sphere. -/
theorem boltzmannPartition_eq :
    boltzmannPartition = ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2) := by
  exact Proofs.BoltzmannPartitionEq.main

/-- **Proposition 5.1** (corrected constant, joint law). Under the critical Boltzmann law with site
percolation of parameter `a`, for a possible finite hull `h` of perimeter `n` (a triangulation with
boundary, or `†`; both sides vanish for other `h`),
`P_b(nice, H° = h) = (r_c Z_1 − r_c²)^{−1} 12^n Q_a(h) Σ_{m ≥ 0, n + m > 0} 12^m binom(n+m, n) Q_{1−a}(#∂T = m)`,
where `Q` is extended to `†` by `Q_a(†) = r_c a` (`Qhull`): the term `m = 0` (`H• = †`) has weight
`Qhull (1−a) {#∂T = 0} = r_c (1 − a)`.

Correction: the paper's constant `192 √3` becomes `(r_c (2 − √3)/4 − r_c²)^{−1}`, and the term
`n = m = 0` is excluded (no triangulation of the sphere has two isolated origins). -/
theorem proposition_5_1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h : ExposureBoundaryMap) :
    percolate a boltzmannLaw {b | b.IsNice ∧ b.IsWhiteHull h} =
      ENNReal.ofReal ((rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)⁻¹ * 12 ^ h.perimeter) *
        Qhull a {h} *
        ∑' m : ℕ, if 0 < h.perimeter + m then
          ENNReal.ofReal (12 ^ m * ((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}
        else 0 := by
  exact Proofs.Proposition51.main ha0 ha1 h

/-- **Proposition 5.1** (corrected, conditioned on nice): the constant is
`(a (1 − a) r_c² (Z_2 − 1))^{−1}` with `Z_2 = 3√3/4` (`r_c² (Z_2 − 1)` is the Boltzmann mass of the
triangulations of the sphere whose root edge is not a loop); `Q` extended to `†` as in
`proposition_5_1`. -/
theorem proposition_5_1_conditioned {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h : ExposureBoundaryMap) :
    ProbabilityTheory.cond (percolate a boltzmannLaw) {b | b.IsNice} {b | b.IsWhiteHull h} =
      ENNReal.ofReal ((a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1))⁻¹ * 12 ^ h.perimeter) *
        Qhull a {h} *
        ∑' m : ℕ, if 0 < h.perimeter + m then
          ENNReal.ofReal (12 ^ m * ((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}
        else 0 := by
  exact Proofs.Proposition51Conditioned.of ha0 ha1 h Proofs.Cap.finite_sphereTriangulations
    Proofs.Cap.card_sphereTriangulations Proofs.Cap.card_sphereTriangulations_not_rootLoop
    Proofs.BoltzmannPartitionEq.main (Proofs.Proposition51.main ha0 ha1 h)

end PercolationLooptrees
