module

public import PercolationLooptrees.Proofs.Shared.ColouredCylinders
public import PercolationLooptrees.Proofs.IsBernoulliPercolationAeIsTriangulationLimit
public import PercolationLooptrees.Proofs.Shared.Cap
public import PercolationLooptrees.Proofs.Shared.LibraryBridge
public import PercolationLooptrees.Proofs.Shared.HullShape
public import PercolationLooptrees.Proofs.Shared.HullPartition
public import PercolationLooptrees.Proofs.Proposition21Weighted
public import PercolationLooptrees.Proofs.Proposition21Finite
public import PercolationLooptrees.Proofs.HullEventDeterminedByBall
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization
public import Mathlib.MeasureTheory.Measure.Count
public import Lean.Elab.Tactic.Omega

/-!
# Proposition 4.2 at black perimeter zero

The finite weighted sum is eventually empty. The proof does not require Proposition 3.4.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete Classical

namespace PercolationLooptrees.Proofs.Proposition42Zero

private lemma percolate_apply_eq_tsum (a : ℝ) (P : Measure ExposureBoundaryMap)
    (E : Set (BallType Colour)) :
    percolate a P E = ∑' b : BallType Colour,
      if b ∈ E then P {b.shape} * colourWeight a b else 0 := by
  classical
  rw [percolate, Measure.sum_apply _ MeasurableSet.of_discrete]
  apply tsum_congr
  intro b
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  by_cases hb : b ∈ E
  · rw [ite_eq_left hb, Set.indicator_of_mem hb]
    simp
  · rw [ite_eq_right hb, Set.indicator_of_notMem hb]
    simp

private lemma uniformTriangulation_singleton {N : ℕ} {T : ExposureBoundaryMap}
    (hfin : (sphereTriangulations N).Finite) (hT : T ∈ sphereTriangulations N) :
    uniformTriangulation N {T} = (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformTriangulation, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    Measure.count_apply MeasurableSet.of_discrete]
  have hinter : sphereTriangulations N ∩ {T} = {T} := by
    rw [Set.inter_eq_right]
    exact Set.singleton_subset_iff.mpr hT
  rw [hinter, Measure.count_singleton, mul_one]
  congr 2
  let _ : Finite (sphereTriangulations N) := hfin
  exact congrArg (fun x : ℕ∞ => (x : ℝ≥0∞))
    (ENat.card_eq_coe_natCard (sphereTriangulations N))

private lemma percolate_uniform_apply (a : ℝ) (N : ℕ) (E : Set (BallType Colour))
    (hfin : (sphereTriangulations N).Finite) :
    percolate a (uniformTriangulation N) E = (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
      ∑' b : BallType Colour, if b.shape ∈ sphereTriangulations N ∧ b ∈ E then
        colourWeight a b else 0 := by
  classical
  rw [percolate_apply_eq_tsum]
  have huniform : ∀ b : BallType Colour,
      (if b ∈ E then uniformTriangulation N {b.shape} * colourWeight a b else 0) =
        (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
          (if b.shape ∈ sphereTriangulations N ∧ b ∈ E then colourWeight a b else 0) := by
    intro b
    by_cases hshape : b.shape ∈ sphereTriangulations N
    · rw [uniformTriangulation_singleton hfin hshape]
      by_cases hE : b ∈ E <;> simp [hshape, hE]
    · have hz : uniformTriangulation N {b.shape} = 0 := by
        rw [uniformTriangulation, ProbabilityTheory.uniformOn,
          ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
        have hempty : sphereTriangulations N ∩ {b.shape} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro T hT
          rcases hT with ⟨hTs, rfl⟩
          exact hshape hTs
        rw [hempty]
        simp
      simp [hshape, hz]
  calc
    _ = ∑' b : BallType Colour, (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
        (if b.shape ∈ sphereTriangulations N ∧ b ∈ E then colourWeight a b else 0) :=
      tsum_congr huniform
    _ = _ := ENNReal.tsum_mul_left

private lemma tendsto_event {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hloc : ∀ (h : ExposureBoundaryMap) (m : ℕ), ∃ (R : ℕ) (S : Set (BallType Colour)),
      (∀ b : BallType Colour, b.IsColouredTriangulation →
        (b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞) ↔ b.truncate R ∈ S)) ∧
      ∀ M : LocalMap Colour, M.IsTriangulationLimit →
        (M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞) ↔ M.ball R ∈ S))
    (h : ExposureBoundaryMap) :
    Tendsto (fun N : ℕ => percolate a (uniformTriangulation N)
      {b | b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = 0}) atTop
      (𝓝 (ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = 0})) := by
  obtain ⟨R, S, hfinite, hinfinite⟩ := hloc h 0
  have hlimit := IsBernoulliPercolation.tendsto_percolate_ball_mem ha0 ha1 hμ hν R S
  have hae : ∀ᵐ M ∂ν, M.IsTriangulationLimit :=
    Proofs.IsBernoulliPercolationAeIsTriangulationLimit.main ha0 ha1 hμ hν
  have hcongr : ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = 0} =
      ν {M | M.ball R ∈ S} := by
    apply measure_congr
    filter_upwards [hae] with M hM
    exact propext (hinfinite M hM)
  rw [hcongr]
  apply hlimit.congr'
  filter_upwards [] with N
  classical
  rw [percolate_uniform_apply _ _ _ (hfin N), percolate_uniform_apply _ _ _ (hfin N)]
  congr 1
  apply tsum_congr
  intro b
  by_cases hshape : b.shape ∈ sphereTriangulations N
  · by_cases hb : b.IsColouredTriangulation
    · have heq := hfinite b hb
      by_cases hE : b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = 0
      · have hS : b.truncate R ∈ S := heq.mp hE
        simp [hshape, hE, hS]
      · have hS : b.truncate R ∉ S := fun hS => hE (heq.mpr hS)
        simp [hshape, hE, hS]
    · have hw : colourWeight a b = 0 := by
        by_contra hw
        exact hb ⟨hshape.1, Proofs.Colouring.isVertexColouring_of_colourWeight_ne_zero hw⟩
      simp [hw]
  · simp [hshape]

private lemma perimeter_pos_of_isTriangulationWithBoundary {T : ExposureBoundaryMap}
    (hT : IsTriangulationWithBoundary T) : 0 < T.perimeter := by
  cases T with
  | none => exact hT.elim
  | some M =>
      obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective M.2
      rw [ExposureBoundaryMap.perimeter_some, ← hR, BoundaryMap.perimeter_ofRaw]
      exact R.perimeter_pos

private lemma colourWeight_eq_zero_of_not_isVertexColouring {a : ℝ} {b : BallType Colour}
    (hb : ¬ b.IsVertexColouring) : colourWeight a b = 0 := by
  by_contra hw
  exact hb (Proofs.Colouring.isVertexColouring_of_colourWeight_ne_zero hw)

/-- A finite white vertex hull cannot have black perimeter zero. -/
theorem blackPerimeter_ne_zero_of_isWhiteHull_none {b : BallType Colour}
    (hb : b.IsColouredTriangulation) (hn : b.IsNice) (h0 : b.IsWhiteHull none) :
    b.blackPerimeter ≠ 0 := by
  have hp : 0 < b.whitePerimeter + b.blackPerimeter := by
    rcases b with ⟨_ | ⟨k, M⟩, κ⟩
    · simp [BallType.IsColouredTriangulation, IsSphereTriangulation,
        IsTriangulationWithBoundary] at hb
    · exact DartMap.whitePerimeter_add_blackPerimeter_pos hb.isColTri hn
  have hw := (BallType.isWhiteHull_imp hb hn h0).2
  have hp' : 0 < b.blackPerimeter := by
    simpa [hw, Proofs.LibraryBridge.perimeter_none] using hp
  exact hp'.ne'

/-- Proposition 4.2 in the excluded case `m = 0`. -/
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
    (hhull : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      ∀ h, b.IsWhiteHull h → IsHullMap h)
    (hpos : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      b.IsWhiteHull none → b.blackPerimeter ≠ 0) (h : ExposureBoundaryMap) :
    ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = 0} = 0 := by
  have _hcap := hcap
  have hevent : ∀ᶠ N : ℕ in atTop, percolate a (uniformTriangulation N)
      {b | b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = 0} = 0 := by
    filter_upwards [eventually_gt_atTop
      (h.totalVertexCount + ExposureBoundaryMap.totalVertexCount (none : ExposureBoundaryMap))] with N hN
    rw [percolate_uniform_apply _ _ _ (hfin N)]
    have hsum : (∑' b : BallType Colour,
        if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
          b.blackPerimeter = 0 then colourWeight a b else 0) = 0 := by
      by_cases hh : IsHullMap h
      · by_cases hn : h = none
        · subst h
          apply ENNReal.tsum_eq_zero.mpr
          intro b
          by_cases hb : b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull none ∧
            b.blackPerimeter = 0
          · by_cases hvc : b.IsVertexColouring
            · have hzero := hpos b ⟨hb.1.1, hvc⟩ hb.2.1 hb.2.2.1
              exact (hzero hb.2.2.2).elim
            · rw [ite_eq_left hb, colourWeight_eq_zero_of_not_isVertexColouring hvc]
          · rw [ite_eq_right hb]
        · have htri : IsTriangulationWithBoundary h := hh.resolve_left hn
          have hp : 0 < h.perimeter := perimeter_pos_of_isTriangulationWithBoundary htri
          have hw := hweighted N h hh 0 (by omega)
          simp only [Nat.cast_zero, Nat.add_zero] at hw
          erw [hw]
          suffices (∑' t : ExposureBoundaryMap,
              if IsHullMap t ∧ t.perimeter = 0 ∧ h.totalVertexCount + t.totalVertexCount = N
                then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) = 0 by
            rw [this, mul_zero]
          apply ENNReal.tsum_eq_zero.mpr
          intro t
          rw [ite_eq_right]
          intro ht
          rcases ht.1 with htn | htri'
          · subst t
            omega
          · have hp' := perimeter_pos_of_isTriangulationWithBoundary htri'
            omega
      · apply ENNReal.tsum_eq_zero.mpr
        intro b
        by_cases hb : b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
          b.blackPerimeter = 0
        · by_cases hvc : b.IsVertexColouring
          · exact (hh (hhull b ⟨hb.1.1, hvc⟩ hb.2.1 h hb.2.2.1)).elim
          · rw [ite_eq_left hb, colourWeight_eq_zero_of_not_isVertexColouring hvc]
        · rw [ite_eq_right hb]
    simp only [Set.mem_ofPred_eq]
    have heq := congrArg (fun x : ℝ≥0∞ =>
      (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ * x) hsum
    rw [mul_zero] at heq
    convert heq using 1
    congr 1
    apply tsum_congr
    intro b
    exact Proofs.Colouring.ite_inst_congr _ _ _ _
  have hzero : Tendsto (fun N : ℕ => percolate a (uniformTriangulation N)
      {b | b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = 0}) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with N hN
    exact hN.symm
  exact tendsto_nhds_unique (tendsto_event ha0.le ha1.le hμ hν hfin hloc h) hzero

/-- Proposition 4.2 at black perimeter zero. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (h : ExposureBoundaryMap) :
    ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = 0} = 0 := by
  exact main_of ha0 ha1 hμ hν Cap.finite_sphereTriangulations Cap.card_sphereTriangulations
    (fun N h hh m hnm => Proofs.Proposition21Weighted.of ha0.le ha1.le Proofs.Proposition21Finite.main
      (fun _ hb hn => BallType.colourWeight_eq_hulls
        DartMap.whiteHull_isHullShaped DartMap.blackHull_isHullShaped a hb hn)
      (fun _ hb hn h => BallType.isWhiteHull_iff_whiteHullColoured_shape hb hn h) N h hh m hnm)
    (fun h m => Proofs.HullEventDeterminedByBall.of_local
      (fun M => Proofs.LocalMapExistsIsRealization.main M) h m (DartMap.hullEvent_local h m))
    (fun b hb hn _ hh => (BallType.isWhiteHull_imp hb hn hh).1)
    (fun b hb hn h0 => blackPerimeter_ne_zero_of_isWhiteHull_none hb hn h0) h

end PercolationLooptrees.Proofs.Proposition42Zero
