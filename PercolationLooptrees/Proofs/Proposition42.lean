module

public import PercolationLooptrees.Proofs.Shared.ColouredCylinders
public import PercolationLooptrees.Proofs.Shared.Enumeration
public import PercolationLooptrees.Proofs.Shared.LibraryBridge
public import PercolationLooptrees.Proofs.Shared.HullWeights
public import PercolationLooptrees.Proofs.IsBernoulliPercolationAeIsTriangulationLimit
public import PercolationLooptrees.Proofs.Shared.Cap
public import PercolationLooptrees.Proofs.Shared.HullShape
public import PercolationLooptrees.Proofs.Shared.HullPartition
public import PercolationLooptrees.Proofs.Proposition21Weighted
public import PercolationLooptrees.Proofs.Proposition21Finite
public import PercolationLooptrees.Proofs.HullEventDeterminedByBall
public import PercolationLooptrees.Proofs.Proposition3_4
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# Conditional proof of Proposition 4.2

The finite weighted count and the identification of the hull event by a finite ball are inputs.
This module proves the passage to the limit and the asymptotic calculation.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology Asymptotics
open scoped ENNReal BigOperators BGW.RandomMaps.ExposureDiscrete Classical

namespace PercolationLooptrees.Proofs.Proposition42

private lemma rc_pos : 0 < rc := by
  unfold rc
  positivity

private lemma rc_inv_pos : 0 < rc⁻¹ := inv_pos.mpr rc_pos

private lemma cp_one_pos : 0 < Cp 1 := by
  unfold Cp
  positivity

private lemma tendsto_nat_sub_atTop' (c : ℕ) : Tendsto (fun N : ℕ => N - c) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact eventually_atTop.2 ⟨b + c, fun N hN => by omega⟩

/-- The measure of a set of coloured finite maps under percolation. -/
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

/-- `Q` evaluated on a set, as a sum of exposure weights. -/
private lemma Q_apply_eq_tsum (a : ℝ) (S : Set ExposureBoundaryMap) :
    Q a S = ∑' T : ExposureBoundaryMap, if T ∈ S then exposureWeight a T else 0 := by
  classical
  rw [Q, Measure.sum_apply _ MeasurableSet.of_discrete]
  apply tsum_congr
  intro T
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  by_cases hT : T ∈ S
  · rw [ite_eq_left hT, Set.indicator_of_mem hT]
    simp
  · rw [ite_eq_right hT, Set.indicator_of_notMem hT]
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

/-- On the support of `percolate a (uniformTriangulation N)`, arbitrary events have the
weighted sum formula used in Proposition 2.1. -/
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

/-- The finite-ball version of the hull event agrees with the infinite event almost everywhere. -/
theorem tendsto_event {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hloc : ∀ (h : ExposureBoundaryMap) (m : ℕ), ∃ (R : ℕ) (S : Set (BallType Colour)),
      (∀ b : BallType Colour, b.IsColouredTriangulation →
        (b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞) ↔ b.truncate R ∈ S)) ∧
      ∀ M : LocalMap Colour, M.IsTriangulationLimit →
        (M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞) ↔ M.ball R ∈ S))
    (h : ExposureBoundaryMap) (m : ℕ) :
    Tendsto (fun N : ℕ => percolate a (uniformTriangulation N)
      {b | b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞)}) atTop
      (𝓝 (ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)})) := by
  obtain ⟨R, S, hfinite, hinfinite⟩ := hloc h m
  have hlimit := IsBernoulliPercolation.tendsto_percolate_ball_mem ha0 ha1 hμ hν R S
  have hae : ∀ᵐ M ∂ν, M.IsTriangulationLimit :=
    Proofs.IsBernoulliPercolationAeIsTriangulationLimit.main ha0 ha1 hμ hν
  have hcongr : ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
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
      by_cases hE : b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞)
      · have hS : b.truncate R ∈ S := heq.mp hE
        simp [hshape, hE, hS]
      · have hS : b.truncate R ∉ S := fun hS => hE (heq.mpr hS)
        simp [hshape, hE, hS]
    · have hw : colourWeight a b = 0 := by
        by_contra hw
        exact hb ⟨hshape.1, Proofs.Colouring.isVertexColouring_of_colourWeight_ne_zero hw⟩
      simp [hw]
  · simp [hshape]


private lemma Q_singleton (a : ℝ) (T : ExposureBoundaryMap) :
    Q a {T} = exposureWeight a T := by
  classical
  rw [Q_apply_eq_tsum]
  rw [tsum_eq_single T (fun U hU => by simp [hU])]
  simp

private lemma Qhull_singleton_of_isHullMap {a : ℝ} {h : ExposureBoundaryMap}
    (hh : IsHullMap h) :
    Qhull a {h} = ENNReal.ofReal
      (rc ^ h.totalVertexCount * (12 : ℝ)⁻¹ ^ h.perimeter * a ^ h.exposedVertexCount) := by
  classical
  by_cases hn : h = none
  · subst h
    simp [Qhull, Q_singleton, exposureWeight, IsTriangulationWithBoundary]
    have hs : ExposureBoundaryMap.scoopTree (none : ExposureBoundaryMap) = PlaneTree.leaf :=
      LibraryBridge.scoopTree_none
    have hE : ExposureBoundaryMap.exposedVertexCount (none : ExposureBoundaryMap) = 1 := by
      rw [ExposureBoundaryMap.exposedVertexCount_def, hs]
      let x : BGW.Looptrees.WhiteVertex PlaneTree.leaf :=
        ⟨⟨[], PlaneTree.isVertex_nil _⟩, by simp⟩
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨x, fun v => ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have hv := (PlaneTree.mem_vertices_iff PlaneTree.leaf v.1.1).mpr v.1.2
      rw [PlaneTree.vertices_leaf] at hv
      simpa using hv
    congr 1
    rw [hE]
    ring
  · have htri : IsTriangulationWithBoundary h := hh.resolve_left hn
    simp [Qhull, Q_singleton, exposureWeight, hn, htri]

private lemma Qhull_eq_Q_singleton {a : ℝ} {h : ExposureBoundaryMap} (hn : h ≠ none) :
    Qhull a {h} = Q a {h} := by
  classical
  simp [Qhull, hn]

private lemma weighted_tsum_eq {a : ℝ} (_ha1 : a < 1) (h : ExposureBoundaryMap) {m N : ℕ}
    (hm : 1 ≤ m) (hN : h.totalVertexCount ≤ N) :
    (∑' t : ExposureBoundaryMap,
      (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
        then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)) =
      ENNReal.ofReal (rc⁻¹ ^ (N - h.totalVertexCount) * 12 ^ m) *
        Q (1 - a) {T | T.perimeter = m ∧ T.totalVertexCount = N - h.totalVertexCount} := by
  classical
  rw [Q_apply_eq_tsum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro t
  have htri_of {t : ExposureBoundaryMap}
      (ht : IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N) :
      IsTriangulationWithBoundary t := by
    apply ht.1.resolve_left
    intro hnone
    subst t
    have hp := ht.2.1
    have hp0 : ExposureBoundaryMap.perimeter (none : ExposureBoundaryMap) = 0 :=
      LibraryBridge.perimeter_none
    rw [hp0] at hp
    omega
  by_cases htri : IsTriangulationWithBoundary t
  · have hhull : IsHullMap t := Or.inr htri
    by_cases ht : IsHullMap t ∧ t.perimeter = m ∧
        h.totalVertexCount + t.totalVertexCount = N
    · have hmem : t ∈ {T : ExposureBoundaryMap |
          T.perimeter = m ∧ T.totalVertexCount = N - h.totalVertexCount} := by
        refine ⟨ht.2.1, ?_⟩
        omega
      rw [ite_eq_left ht, ite_eq_left hmem, exposureWeight, ite_eq_left htri,
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg rc_inv_pos.le _) (by positivity))]
      congr 1
      symm
      have htV : t.totalVertexCount = N - h.totalVertexCount := by omega
      rw [htV, ht.2.1]
      calc
        _ = (rc⁻¹ ^ (N - h.totalVertexCount) * rc ^ (N - h.totalVertexCount)) *
            (12 ^ m * (12 : ℝ)⁻¹ ^ m) * (1 - a) ^ t.exposedVertexCount := by ring
        _ = _ := by
          rw [← mul_pow, ← mul_pow]
          simp [rc_pos.ne']
    · have hnotmem : t ∉ {T : ExposureBoundaryMap |
          T.perimeter = m ∧ T.totalVertexCount = N - h.totalVertexCount} := by
        intro hmem
        apply ht
        have htV := hmem.2
        exact ⟨hhull, hmem.1, by omega⟩
      rw [ite_eq_right ht, ite_eq_right hnotmem, mul_zero]
  · have ht : ¬ (IsHullMap t ∧ t.perimeter = m ∧
        h.totalVertexCount + t.totalVertexCount = N) := by
      intro ht
      exact htri (htri_of ht)
    rw [ite_eq_right ht]
    by_cases hmem : t ∈ {T : ExposureBoundaryMap |
        T.perimeter = m ∧ T.totalVertexCount = N - h.totalVertexCount}
    · rw [ite_eq_left hmem, exposureWeight, ite_eq_right htri, mul_zero]
    · rw [ite_eq_right hmem, mul_zero]

private lemma natSub_cast_isEquivalent (c : ℕ) :
    IsEquivalent atTop (fun N : ℕ => ((N - c : ℕ) : ℝ)) (fun N : ℕ => (N : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  have h := (tendsto_natCast_div_add_atTop (-(c : ℝ))).inv₀ one_ne_zero
  have h' : Tendsto (fun N : ℕ => ((N : ℝ) / ((N : ℝ) + -(c : ℝ)))⁻¹)
      atTop (𝓝 1) := by simpa only [inv_one] using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (max 1 c)] with N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNc : c ≤ N := le_trans (le_max_right _ _) hN
  have hNR : (N : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [Nat.cast_sub hNc]
  field_simp [hNR]
  ring

private lemma natSub_rpow_isEquivalent (c : ℕ) :
    IsEquivalent atTop (fun N : ℕ => ((N - c : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)))
      (fun N : ℕ => (N : ℝ) ^ (-(5 / 2 : ℝ))) :=
  (natSub_cast_isEquivalent c).rpow (fun N => by positivity)

private lemma rcInv_natSub_isEquivalent (c : ℕ) :
    IsEquivalent atTop (fun N : ℕ => rc⁻¹ ^ (N - c))
      (fun N : ℕ => rc ^ c * rc⁻¹ ^ N) := by
  apply (IsEquivalent.refl (u := fun N : ℕ => rc ^ c * rc⁻¹ ^ N)).congr_left
  filter_upwards [eventually_ge_atTop c] with N hN
  rw [show N = N - c + c by omega, pow_add]
  rw [show N - c + c - c = N - c by omega]
  calc
    rc ^ c * (rc⁻¹ ^ (N - c) * rc⁻¹ ^ c) =
        rc⁻¹ ^ (N - c) * (rc ^ c * rc⁻¹ ^ c) := by ring
    _ = rc⁻¹ ^ (N - c) := by
      rw [← mul_pow, mul_inv_cancel₀ rc_pos.ne', one_pow, mul_one]

private lemma asymptotic_product {a K : ℝ} (ha0 : 0 < a) (V E n m : ℕ)
    (_hK : 0 ≤ K) (q : ℕ → ℝ)
    (hq : IsEquivalent atTop q (fun N : ℕ => K * (N : ℝ) ^ (-(5 / 2 : ℝ)))) :
    Tendsto (fun N : ℕ => (w (N - 1) 1 : ℝ)⁻¹ * (a ^ E * (n + m).choose n) *
      (rc⁻¹ ^ (N - V) * 12 ^ m) * q (N - V)) atTop
      (𝓝 (a ^ E * (n + m).choose n * 12 ^ m * K * rc ^ V / (rc * Cp 1))) := by
  have hW := (Enumeration.w_isEquivalent 1 (by omega)).comp_tendsto (tendsto_nat_sub_atTop' 1)
  have hQ := hq.comp_tendsto (tendsto_nat_sub_atTop' V)
  have hp1 := natSub_rpow_isEquivalent 1
  have hpV := natSub_rpow_isEquivalent V
  have hr1 := rcInv_natSub_isEquivalent 1
  have hrV := rcInv_natSub_isEquivalent V
  have hW' := hW.trans (((IsEquivalent.refl (u := fun _ : ℕ => Cp 1)).mul hp1).mul hr1)
  have hQ' := hQ.trans ((IsEquivalent.refl (u := fun _ : ℕ => K)).mul hpV)
  have hmain := (IsEquivalent.refl
    (u := fun _ : ℕ => a ^ E * (n + m).choose n * 12 ^ m)).mul
      (hrV.mul (hW'.inv.mul hQ'))
  have hleft' :
      (fun x : ℕ => a ^ E * (n + m).choose n * 12 ^ m) *
        ((fun N : ℕ => rc ^ V * rc⁻¹ ^ N) *
          ((((fun _ : ℕ => Cp 1) * fun N : ℕ => (N : ℝ) ^ (-(5 / 2 : ℝ))) *
            (fun N : ℕ => rc ^ 1 * rc⁻¹ ^ N))⁻¹ *
            ((fun _ : ℕ => K) * fun N : ℕ => (N : ℝ) ^ (-(5 / 2 : ℝ))))) =ᶠ[atTop]
        (fun _ => a ^ E * (n + m).choose n * 12 ^ m * K * rc ^ V / (rc * Cp 1)) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [Pi.mul_apply, Pi.inv_apply, pow_one]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hx : (N : ℝ) ^ (-(5 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hNR _).ne'
    have hrcN : rc⁻¹ ^ N ≠ 0 := pow_ne_zero _ rc_inv_pos.ne'
    field_simp [hNR.ne', cp_one_pos.ne', rc_pos.ne', hx, hrcN]
  have heq := hmain.congr_right hleft'
  apply heq.tendsto_const.congr'
  filter_upwards [] with N
  simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_def]
  ring

private lemma sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  rw [show (432 : ℝ) = 12 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_six_pi : Real.sqrt (6 * Real.pi) =
    Real.sqrt 3 * Real.sqrt (2 * Real.pi) := by
  rw [show 6 * Real.pi = 3 * (2 * Real.pi) by ring, Real.sqrt_mul (by positivity)]

private lemma cp_one : Cp 1 = 1 / (6 * Real.sqrt (2 * Real.pi)) := by
  norm_num [Cp, Nat.factorial]
  field_simp
  ring

private lemma normalization : 1 / (rc * Cp 1) = 72 * Real.sqrt (6 * Real.pi) := by
  rw [cp_one, rc, sqrt_432, sqrt_six_pi]
  have hs2 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs2, hs3]
  ring

/-- Proposition 4.2 in the unified hull form, conditional on the finite counts, weighted
hull decomposition, localization, and Proposition 3.4. -/
theorem core_of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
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
    (h34 : ∀ p : ℕ, 1 ≤ p → IsEquivalent atTop
      (fun n : ℕ => (Q (1 - a) {T | T.perimeter = p ∧ T.totalVertexCount = n}).toReal)
      (fun n : ℕ => Ka (1 - a) p * (n : ℝ) ^ (-(5 / 2 : ℝ))))
    (h : ExposureBoundaryMap) (hh : IsHullMap h) (m : ℕ) (hm : 1 ≤ m) :
    ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
        ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m) * Qhull a {h} := by
  let q : ℕ → ℝ := fun N =>
    (Q (1 - a) {T | T.perimeter = m ∧ T.totalVertexCount = N}).toReal
  let F : ℕ → ℝ := fun N => (w (N - 1) 1 : ℝ)⁻¹ *
    (a ^ h.exposedVertexCount * (h.perimeter + m).choose h.perimeter) *
    (rc⁻¹ ^ (N - h.totalVertexCount) * 12 ^ m) * q (N - h.totalVertexCount)
  let L : ℝ := a ^ h.exposedVertexCount * (h.perimeter + m).choose h.perimeter * 12 ^ m *
    Ka (1 - a) m * rc ^ h.totalVertexCount / (rc * Cp 1)
  have hqtop : Q (1 - a) {T | T.perimeter = m} ≠ ⊤ :=
    HullWeights.Q_perimeter_ne_top (by linarith) (by linarith) m
  have hsettop (N : ℕ) :
      Q (1 - a) {T | T.perimeter = m ∧ T.totalVertexCount = N} ≠ ⊤ := by
    apply ne_top_of_le_ne_top hqtop
    apply measure_mono
    intro T hT
    exact hT.1
  have hfinite (N : ℕ) (hN3 : 3 ≤ N) (hNV : h.totalVertexCount ≤ N) :
      percolate a (uniformTriangulation N)
        {b | b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞)} = ENNReal.ofReal (F N) := by
    rw [percolate_uniform_apply _ _ _ (hfin N)]
    apply Eq.trans (b := (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
      (∑' b : BallType Colour,
        if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
          b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0))
    · congr 1
      apply tsum_congr
      intro b
      exact Proofs.Colouring.ite_inst_congr _ _ _ _
    · rw [hweighted N h hh m (by omega), weighted_tsum_eq ha1 h hm hNV,
        hcap N, ite_eq_right (by omega)]
      have hw : 0 < (w (N - 1) 1 : ℝ) := by
        exact_mod_cast Enumeration.w_pos (N - 1) 1 (by omega) (by omega)
      have hwinv : ((w (N - 1) 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (w (N - 1) 1 : ℝ)⁻¹ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hw]
      change _ = ENNReal.ofReal ((w (N - 1) 1 : ℝ)⁻¹ *
        (a ^ h.exposedVertexCount * (h.perimeter + m).choose h.perimeter) *
        (rc⁻¹ ^ (N - h.totalVertexCount) * 12 ^ m) * q (N - h.totalVertexCount))
      have hw0 : 0 ≤ (w (N - 1) 1 : ℝ)⁻¹ := inv_nonneg.mpr hw.le
      have hA : 0 ≤ a ^ h.exposedVertexCount * ((h.perimeter + m).choose h.perimeter : ℝ) := by
        positivity
      have hR : 0 ≤ rc⁻¹ ^ (N - h.totalVertexCount) * 12 ^ m :=
        mul_nonneg (pow_nonneg rc_inv_pos.le _) (by positivity)
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (w (N - 1) 1 : ℝ)⁻¹ *
          (a ^ h.exposedVertexCount * (h.perimeter + m).choose h.perimeter) *
          (rc⁻¹ ^ (N - h.totalVertexCount) * 12 ^ m)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (w (N - 1) 1 : ℝ)⁻¹ *
          (a ^ h.exposedVertexCount * (h.perimeter + m).choose h.perimeter)),
        ENNReal.ofReal_mul hw0, hwinv]
      dsimp only [q]
      rw [ENNReal.ofReal_toReal (hsettop (N - h.totalVertexCount))]
      ac_rfl
  have hF : Tendsto F atTop (𝓝 L) := by
    exact asymptotic_product ha0 h.totalVertexCount h.exposedVertexCount h.perimeter m
      (HullWeights.Ka_nonneg (by linarith) (by linarith) m) q (h34 m hm)
  have hlim : Tendsto (fun N : ℕ => percolate a (uniformTriangulation N)
      {b | b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞)}) atTop
      (𝓝 (ENNReal.ofReal L)) := by
    apply (ENNReal.tendsto_ofReal hF).congr'
    filter_upwards [eventually_ge_atTop (max 3 h.totalVertexCount)] with N hN
    exact (hfinite N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN)).symm
  have hnu := tendsto_nhds_unique
    (tendsto_event ha0.le ha1.le hμ hν hfin hloc h m) hlim
  have hKa : 0 ≤ Ka (1 - a) m := HullWeights.Ka_nonneg (by linarith) (by linarith) m
  have hC : 0 ≤ 72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
      ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m := by
    positivity
  rw [hnu, Qhull_singleton_of_isHullMap hh, ← ENNReal.ofReal_mul hC]
  congr 1
  dsimp only [L]
  have hnorm : (rc * Cp 1)⁻¹ = 72 * Real.sqrt (6 * Real.pi) := by
    simpa only [one_div] using normalization
  rw [div_eq_mul_inv, hnorm]
  field_simp
  simp only [mul_assoc]
  rw [← mul_pow]
  norm_num

/-- Proposition 4.2 for a triangulation with boundary. -/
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
    (h34 : ∀ p : ℕ, 1 ≤ p → IsEquivalent atTop
      (fun n : ℕ => (Q (1 - a) {T | T.perimeter = p ∧ T.totalVertexCount = n}).toReal)
      (fun n : ℕ => Ka (1 - a) p * (n : ℝ) ^ (-(5 / 2 : ℝ))))
    (h : ExposureBoundaryMap) (hh : IsTriangulationWithBoundary h) (m : ℕ) (hm : 1 ≤ m) :
    ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
          ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m) * Q a {h} := by
  have hn : h ≠ none := by
    intro hn
    subst h
    exact hh
  rw [← Qhull_eq_Q_singleton hn]
  exact core_of ha0 ha1 hμ hν hfin hcap hweighted hloc h34 h (Or.inr hh) m hm

/-- Proposition 4.2 in the unified hull form, with all finite-count inputs discharged. -/
theorem core {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (h : ExposureBoundaryMap) (hh : IsHullMap h)
    (m : ℕ) (hm : 1 ≤ m) :
    ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
        ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m) * Qhull a {h} := by
  exact core_of ha0 ha1 hμ hν Cap.finite_sphereTriangulations Cap.card_sphereTriangulations
    (fun N h hh m hnm => Proofs.Proposition21Weighted.of ha0.le ha1.le Proofs.Proposition21Finite.main
      (fun _ hb hn => BallType.colourWeight_eq_hulls
        DartMap.whiteHull_isHullShaped DartMap.blackHull_isHullShaped a hb hn)
      (fun _ hb hn h => BallType.isWhiteHull_iff_whiteHullColoured_shape hb hn h) N h hh m hnm)
    (fun h m => Proofs.HullEventDeterminedByBall.of_local
      (fun M => Proofs.LocalMapExistsIsRealization.main M) h m (DartMap.hullEvent_local h m))
    (fun p hp => Proofs.Proposition3_4.Q_isEquivalent (by linarith) hp) h hh m hm

/-- Proposition 4.2 for a triangulation with boundary. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (h : ExposureBoundaryMap)
    (hh : IsTriangulationWithBoundary h) (m : ℕ) (hm : 1 ≤ m) :
    ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
        ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m) * Q a {h} := by
  have hn : h ≠ none := by
    intro hn
    subst h
    exact hh
  rw [← Qhull_eq_Q_singleton hn]
  exact core ha0 ha1 hμ hν h (Or.inr hh) m hm

end PercolationLooptrees.Proofs.Proposition42
