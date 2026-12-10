module

public import PercolationLooptrees.Proofs.Shared.RootLoop
public import PercolationLooptrees.Proofs.Shared.QExplicit
public import PercolationLooptrees.Proofs.Shared.Cap
public import PercolationLooptrees.Proofs.BoltzmannPartitionEq
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The niceness probability for the critical Boltzmann triangulation
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete Classical

namespace PercolationLooptrees.Proofs.Proposition51Conditioned

private lemma rc_nonneg : 0 ≤ rc := by
  rw [rc]
  positivity

private lemma rc_pos : 0 < rc := by
  rw [rc]
  positivity

private lemma ofReal_rc :
    ENNReal.ofReal rc = (criticalExposureRadius : ℝ≥0∞) := by
  rw [rc, ← coe_criticalExposureRadius, ENNReal.ofReal_coe_nnreal]

private lemma ofReal_rc_pow (N : ℕ) :
    ENNReal.ofReal (rc ^ N) = (criticalExposureRadius : ℝ≥0∞) ^ N := by
  rw [ENNReal.ofReal_pow rc_nonneg, ofReal_rc]

private lemma boltzmannLaw_singleton (T : ExposureBoundaryMap) :
    boltzmannLaw {T} = boltzmannPartition⁻¹ * boltzmannWeight T := by
  classical
  simp only [boltzmannLaw, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  rw [tsum_eq_single T (fun U hU => by simp [hU])]
  simp

private lemma card_nonloop_zero_of_le_two
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1) (N : ℕ) (hN : N ≤ 2) :
    Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬IsRootLoop T} = 0 := by
  let _ : Finite (sphereTriangulations N) := hfin N
  have hzero : Nat.card (sphereTriangulations N) = 0 := by simp [hcap N, hN]
  let _ : IsEmpty (sphereTriangulations N) := Finite.card_eq_zero_iff.mp hzero
  let _ : IsEmpty {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬IsRootLoop T} :=
    ⟨fun T => isEmptyElim (⟨T.1, T.2.1⟩ : sphereTriangulations N)⟩
  exact Nat.card_of_isEmpty

private lemma nonloop_fiber
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite) (N : ℕ) :
    ∑' T : ExposureBoundaryMap.totalVertexCount ⁻¹' {N},
      (if T.1 ∈ sphereTriangulations T.1.totalVertexCount ∧ ¬IsRootLoop T.1 then
        ENNReal.ofReal (rc ^ T.1.totalVertexCount) else 0) =
      (Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧
        ¬IsRootLoop T} : ℝ≥0∞) * (criticalExposureRadius : ℝ≥0∞) ^ N := by
  let S := {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬IsRootLoop T}
  let _ : Finite S := (hfin N).subset (fun _ hT => hT.1)
  let e : S → ExposureBoundaryMap.totalVertexCount ⁻¹' {N} :=
    fun T => ⟨T.1, T.2.1.2⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z => z.1) h
  have hsupp : Function.support (fun T : ExposureBoundaryMap.totalVertexCount ⁻¹' {N} =>
      (if T.1 ∈ sphereTriangulations T.1.totalVertexCount ∧ ¬IsRootLoop T.1 then
        ENNReal.ofReal (rc ^ T.1.totalVertexCount) else 0)) ⊆ Set.range e := by
    intro T hT
    have hs : IsSphereTriangulation T.1 := by
      by_contra hn
      exact hT (by simp [sphereTriangulations, hn])
    have hl : ¬IsRootLoop T.1 := by
      intro hl
      exact hT (by simp [hl])
    exact ⟨⟨T.1, ⟨hs, T.2⟩, hl⟩, rfl⟩
  calc
    _ = ∑' T : S, ENNReal.ofReal (rc ^ N) := by
      rw [← he.tsum_eq hsupp]
      apply tsum_congr
      intro T
      have hN : T.1.totalVertexCount = N := T.2.1.2
      change (if T.1 ∈ sphereTriangulations T.1.totalVertexCount ∧ ¬IsRootLoop T.1 then
        ENNReal.ofReal (rc ^ T.1.totalVertexCount) else 0) = ENNReal.ofReal (rc ^ N)
      rw [hN, ite_eq_left ⟨T.2.1, T.2.2⟩]
    _ = (ENat.card S : ℝ≥0∞) * ENNReal.ofReal (rc ^ N) := ENNReal.tsum_const _
    _ = _ := by
      rw [ENat.card_eq_coe_natCard, ofReal_rc_pow]
      norm_cast

private lemma fillingPartition_two_eq_tail :
    criticalFillingPartition 2 = 1 + ∑' j : ℕ, (w (j + 1) 2 : ℝ≥0∞) *
      (criticalExposureRadius : ℝ≥0∞) ^ (j + 1) := by
  rw [criticalFillingPartition_eq_tsum_count]
  have hcount (j : ℕ) : simpleBoundaryTriangulationCount j 2 = w j 2 := by
    rw [w, simpleBoundaryTriangulationCount_def]
  simp_rw [hcount]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp [Proofs.QExplicit.w_zero_two]

private lemma sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  calc
    Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
    _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
    _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]

private lemma rc_eq_sqrt : rc = Real.sqrt 3 / 36 := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsquare : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [rc, sqrt_432]
  field_simp
  nlinarith

private lemma partition_constant_identity :
    rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2 = (3 * Real.sqrt 3 - 5) / 216 := by
  have hsquare : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [rc_eq_sqrt]
  nlinarith

private lemma partition_constant_pos :
    0 < rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2 := by
  have hs : (5 : ℝ) / 3 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num [div_pow])
  rw [partition_constant_identity]
  linarith

private lemma filling_two_minus_one_pos : 0 < 3 * Real.sqrt 3 / 4 - 1 := by
  have hs : (4 : ℝ) / 3 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num [div_pow])
  linarith

private lemma nice_numerator_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1) := by
  have hC : 0 < a * (1 - a) := mul_pos ha0 (sub_pos.mpr ha1)
  exact mul_pos (mul_pos hC (pow_pos rc_pos 2)) filling_two_minus_one_pos

private lemma fillingPartition_two_eq_ofReal :
    criticalFillingPartition 2 = ENNReal.ofReal (3 * Real.sqrt 3 / 4) := by
  rw [← Proofs.QExplicit.criticalFillingPartition_two_toReal]
  exact (ENNReal.ofReal_toReal (criticalFillingPartition_ne_top 2)).symm

/-- The Boltzmann niceness probability from the finite cap and digon counts. -/
theorem percolate_isNice_of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1)
    (hdigon : ∀ N : ℕ, 3 ≤ N →
      Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬IsRootLoop T} =
        w (N - 2) 2)
    (hpart : boltzmannPartition = ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)) :
    percolate a boltzmannLaw {b | b.IsNice} =
      ENNReal.ofReal (a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1) /
        (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)) := by
  have hseries : percolate a boltzmannLaw {b | b.IsNice} = boltzmannPartition⁻¹ *
      ENNReal.ofReal (a * (1 - a)) * ∑' N : ℕ,
        (Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧
          ¬IsRootLoop T} : ℝ≥0∞) * (criticalExposureRadius : ℝ≥0∞) ^ N := by
    rw [RootLoop.percolate_isNice_apply ha0.le ha1.le]
    calc
      _ = boltzmannPartition⁻¹ * ENNReal.ofReal (a * (1 - a)) *
          ∑' T : ExposureBoundaryMap,
            (if T ∈ sphereTriangulations T.totalVertexCount ∧ ¬IsRootLoop T then
              ENNReal.ofReal (rc ^ T.totalVertexCount) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro T
        rw [boltzmannLaw_singleton]
        by_cases hs : IsSphereTriangulation T
        · have hne : T ≠ none := by
            intro h
            subst T
            exact (show IsTriangulationWithBoundary none from hs.1).elim
          have hmem : T ∈ sphereTriangulations T.totalVertexCount := ⟨hs, rfl⟩
          rw [boltzmannWeight, ite_eq_left hs]
          by_cases hl : IsRootLoop T <;> simp [hne, hmem, hl, ofReal_rc_pow]
          all_goals ac_rfl
        · have hnotmem : T ∉ sphereTriangulations T.totalVertexCount := fun h => hs h.1
          rw [boltzmannWeight, ite_eq_right hs]
          by_cases hne : T = none
          · rw [ite_eq_left hne]
            simp [hnotmem]
          · rw [ite_eq_right hne]
            by_cases hl : IsRootLoop T
            · rw [ite_eq_left hl]
              simp [hnotmem]
            · rw [ite_eq_right hl]
              simp [hnotmem]
      _ = _ := by
        rw [← ENNReal.tsum_fiberwise (fun T : ExposureBoundaryMap =>
          if T ∈ sphereTriangulations T.totalVertexCount ∧ ¬IsRootLoop T then
            ENNReal.ofReal (rc ^ T.totalVertexCount) else 0)
          ExposureBoundaryMap.totalVertexCount]
        simp_rw [nonloop_fiber hfin]
  rw [hseries]
  have htail : (∑' N : ℕ,
      (Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧
        ¬IsRootLoop T} : ℝ≥0∞) * (criticalExposureRadius : ℝ≥0∞) ^ N) =
      ∑' j : ℕ, (w (j + 1) 2 : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞) ^ (j + 3) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    rw [card_nonloop_zero_of_le_two hfin hcap 0 (by omega)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [tsum_eq_zero_add' ENNReal.summable]
    rw [card_nonloop_zero_of_le_two hfin hcap 1 (by omega)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [tsum_eq_zero_add' ENNReal.summable]
    rw [card_nonloop_zero_of_le_two hfin hcap 2 (by omega)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply tsum_congr
    intro j
    rw [hdigon (j + 3) (by omega)]
    congr 3
  rw [htail]
  have hfactor : (∑' j : ℕ, (w (j + 1) 2 : ℝ≥0∞) *
      (criticalExposureRadius : ℝ≥0∞) ^ (j + 3)) =
      (criticalExposureRadius : ℝ≥0∞) ^ 2 *
        ∑' j : ℕ, (w (j + 1) 2 : ℝ≥0∞) *
          (criticalExposureRadius : ℝ≥0∞) ^ (j + 1) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    rw [show j + 3 = 2 + (j + 1) by omega, pow_add]
    ac_rfl
  rw [hfactor]
  have htail_two : (∑' j : ℕ, (w (j + 1) 2 : ℝ≥0∞) *
      (criticalExposureRadius : ℝ≥0∞) ^ (j + 1)) = criticalFillingPartition 2 - 1 :=
    ENNReal.eq_sub_of_add_eq (by simp) (by simpa [add_comm] using fillingPartition_two_eq_tail.symm)
  rw [htail_two, fillingPartition_two_eq_ofReal, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1), ← ofReal_rc_pow, hpart]
  have hZ := partition_constant_pos
  have hC : 0 ≤ a * (1 - a) := mul_nonneg ha0.le (sub_nonneg.mpr ha1.le)
  rw [ENNReal.ofReal_div_of_pos hZ,
    ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg rc_nonneg 2)),
    ENNReal.ofReal_mul hC, ENNReal.ofReal_pow rc_nonneg]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The unconditional Boltzmann niceness probability. -/
theorem percolate_isNice {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    percolate a boltzmannLaw {b | b.IsNice} =
      ENNReal.ofReal (a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1) /
        (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)) := by
  exact percolate_isNice_of ha0 ha1 Cap.finite_sphereTriangulations
    Cap.card_sphereTriangulations Cap.card_sphereTriangulations_not_rootLoop
    BoltzmannPartitionEq.main

/-- Proposition 5.1 conditioned on niceness, from its joint form. -/
theorem of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h : ExposureBoundaryMap)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1)
    (hdigon : ∀ N : ℕ, 3 ≤ N →
      Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬IsRootLoop T} =
        w (N - 2) 2)
    (hpart : boltzmannPartition = ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2))
    (h51 : percolate a boltzmannLaw {b | b.IsNice ∧ b.IsWhiteHull h} =
      ENNReal.ofReal ((rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)⁻¹ * 12 ^ h.perimeter) *
        Qhull a {h} *
        ∑' m : ℕ, if 0 < h.perimeter + m then
          ENNReal.ofReal (12 ^ m * ((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}
        else 0) :
    ProbabilityTheory.cond (percolate a boltzmannLaw) {b | b.IsNice} {b | b.IsWhiteHull h} =
      ENNReal.ofReal ((a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1))⁻¹ * 12 ^ h.perimeter) *
        Qhull a {h} *
        ∑' m : ℕ, if 0 < h.perimeter + m then
          ENNReal.ofReal (12 ^ m * ((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}
        else 0 := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
  have hinter : {b : BallType Colour | b.IsNice} ∩ {b | b.IsWhiteHull h} =
      {b | b.IsNice ∧ b.IsWhiteHull h} := rfl
  rw [hinter, h51, percolate_isNice_of ha0 ha1 hfin hcap hdigon hpart]
  have hZ := partition_constant_pos
  have hN := nice_numerator_pos ha0 ha1
  have hNZ : 0 < (a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1)) /
      (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2) := div_pos hN hZ
  have hscalar :
      (ENNReal.ofReal ((a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1)) /
        (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)))⁻¹ *
        ENNReal.ofReal ((rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)⁻¹ * 12 ^ h.perimeter) =
      ENNReal.ofReal ((a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1))⁻¹ *
        12 ^ h.perimeter) := by
    rw [← ENNReal.ofReal_inv_of_pos hNZ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hNZ.le)]
    congr 1
    let Z : ℝ := rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2
    let N : ℝ := a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1)
    let P : ℝ := 12 ^ h.perimeter
    change (N / Z)⁻¹ * (Z⁻¹ * P) = N⁻¹ * P
    have hZ' : Z ≠ 0 := hZ.ne'
    have hN' : N ≠ 0 := hN.ne'
    field_simp [hZ', hN']
  calc
    _ = ((ENNReal.ofReal ((a * (1 - a) * rc ^ 2 * (3 * Real.sqrt 3 / 4 - 1)) /
          (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)))⁻¹ *
        ENNReal.ofReal ((rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)⁻¹ * 12 ^ h.perimeter)) *
          Qhull a {h} *
        ∑' m : ℕ, if 0 < h.perimeter + m then
          ENNReal.ofReal (12 ^ m * ((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}
        else 0 := by ac_rfl
    _ = _ := by rw [hscalar]

end PercolationLooptrees.Proofs.Proposition51Conditioned
