module

public import PercolationLooptrees.Defs.ScalingLimits
public import BGW.RandomMaps.ScoopBoltzmannTriangulation
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Helpers for `PercolationLooptrees.tiltParam_spec`

The bridge to Krikun's critical generating function and the analytic lemmas used
for the critical exponential tilt.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology
open scoped ENNReal NNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.TiltParamSpec

open PercolationLooptrees

/-- The project's coefficient `q` agrees with the library's critical filling coefficient. -/
private theorem coe_criticalQ_eq (p : ℕ) : (BGW.RandomMaps.criticalQ p : ℝ) = q p := by
  have hsum : (criticalFillingPartition p).toReal = ∑' j : ℕ,
      (w j p : ℝ) * rc ^ j := by
    rw [criticalFillingPartition_eq_tsum_count]
    rw [ENNReal.tsum_toReal_eq (by simp [ENNReal.mul_ne_top])]
    apply tsum_congr
    intro j
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.coe_toReal, coe_criticalExposureRadius]
    simp [w, rc, simpleBoundaryTriangulationCount_def]
  have hQ := congrArg ENNReal.toReal (coe_criticalQ p)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at hQ
  rw [q, ← hsum]
  simpa [mul_comm] using hQ

private theorem coe_criticalBlackNormalizer :
    (criticalBlackNormalizer : ℝ) = Zbullet := by
  have hZ : Zbullet = (criticalBlackNormalizer : ℝ) *
      ∑' k : ℕ, (criticalBlackOffspring k : ℝ) := by
    rw [Zbullet]
    simp_rw [← coe_criticalQ_eq, criticalQ_eq_normalizer_mul_offspring]
    simp only [NNReal.coe_mul, tsum_mul_left]
  have hs : (∑' k : ℕ, (criticalBlackOffspring k : ℝ)) = 1 := by
    rw [← NNReal.coe_tsum, hasSum_criticalBlackOffspring.tsum_eq]
    simp
  rw [hZ, hs, mul_one]

private theorem coe_muBlack (k : ℕ) :
    (criticalBlackOffspring k : ℝ) = muBlack k := by
  have hQ1 : 0 < (criticalQ 1 : ℝ) := by
    rw [← ENNReal.coe_toReal, coe_criticalQ]
    exact ENNReal.toReal_pos (mul_ne_zero (by simp) criticalFillingPartition_one_pos.ne')
      (ENNReal.mul_ne_top (by simp) (criticalFillingPartition_ne_top 1))
  have hQ : (criticalQ (k + 1) : ℝ) =
      (criticalBlackNormalizer : ℝ) * (criticalBlackOffspring k : ℝ) := by
    exact_mod_cast criticalQ_eq_normalizer_mul_offspring k
  have hZ : (criticalBlackNormalizer : ℝ) ≠ 0 := by
    intro hZ
    have hZnn : criticalBlackNormalizer = 0 := by exact_mod_cast hZ
    have h0 : (criticalQ (0 + 1) : ℝ) =
        (criticalBlackNormalizer : ℝ) * (criticalBlackOffspring 0 : ℝ) := by
      exact_mod_cast criticalQ_eq_normalizer_mul_offspring 0
    simp [hZnn] at h0
    exact hQ1.ne' (by simpa using h0)
  rw [muBlack, ← coe_criticalQ_eq, hQ, ← coe_criticalBlackNormalizer,
    mul_div_cancel_left₀ _ hZ]



private theorem criticalQ_zero : (criticalQ 0 : ℝ) = 0 := by
  rw [← ENNReal.coe_toReal, coe_criticalQ, criticalFillingPartition_zero]
  simp

/-- Krikun's formula for the coefficient `q`, with the perimeter weight absorbed in the
coefficient. -/
private theorem hasSum_criticalQ_mul_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun p : ℕ => (criticalQ p : ℝ) * z ^ p)
      (z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) := by
  have hQ (p : ℕ) : (criticalQ p : ℝ) =
      (criticalFillingPartition p).toReal * (1 / 12 : ℝ) ^ p := by
    rw [← ENNReal.coe_toReal, coe_criticalQ]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    ring
  have h := hasSum_criticalFillingPartition_mul_pow (y := z / 12)
    (div_nonneg hz0 (by norm_num)) (by linarith)
  convert h using 1
  · funext p
    rw [hQ]
    ring
  · field_simp
    ring

private theorem hasSum_criticalQ_tail {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun k : ℕ => (criticalQ (k + 1) : ℝ) * z ^ (k + 1))
      (z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_criticalQ_mul_pow hz0 hz1)
  simpa [criticalQ_zero] using h

private theorem sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  rw [show (432 : ℝ) = 12 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private theorem Zbullet_eq : Zbullet = gammaC * rc / 2 := by
  have hsum := hasSum_criticalQ_tail (z := 1) (by norm_num) (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  have hformula : (1 : ℝ) / 24 + ((1 - 1 : ℝ) ^ (3 / 2 : ℝ) - 1) /
      (24 * Real.sqrt 3) = gammaC * rc / 2 := by
    rw [gammaC, rc, sqrt_432]
    field_simp
    ring
  rw [hformula] at hsum
  have hlocal : HasSum (fun k : ℕ => q (k + 1)) (gammaC * rc / 2) := by
    convert hsum using 1
    funext k
    rw [← coe_criticalQ_eq]
    simp
  calc
    Zbullet = ∑' k : ℕ, q (k + 1) := rfl
    _ = gammaC * rc / 2 := hlocal.tsum_eq

/- `F_a(z)`, directly from Krikun's generating function. -/
set_option maxHeartbeats 200000 in
private lemma genFunA_formula (a z : ℝ) (ha0 : 0 < a) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    genFunA a z =
      (2 * a - 1 + Real.sqrt 3 * z + (1 - z) ^ (3 / 2 : ℝ)) /
        (2 * a - 1 + Real.sqrt 3) := by
  let G : ℝ := z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)
  have hs := (hasSum_criticalQ_tail hz0 hz1).mul_left (xi a / Zbullet)
  have htail : HasSum (fun k : ℕ => nuA a (k + 1) * z ^ (k + 1))
      (xi a / Zbullet * G) := by
    have heq : (fun k : ℕ => nuA a (k + 1) * z ^ (k + 1)) =
        (fun k : ℕ => (xi a / Zbullet) *
          ((criticalQ (k + 1) : ℝ) * z ^ (k + 1))) := by
      funext k
      rw [nuA, nuJS, muBlack, ← coe_criticalQ_eq]
      ring
    rw [heq]
    exact hs
  have hzero : nuA a 0 = 1 - xi a := rfl
  have hfull : HasSum (fun k : ℕ => nuA a k * z ^ k)
      (xi a / Zbullet * G + ∑ i ∈ Finset.range 1, nuA a i * z ^ i) :=
    (hasSum_nat_add_iff (f := fun k : ℕ => nuA a k * z ^ k) 1).mp htail
  have hsum : HasSum (fun k : ℕ => nuA a k * z ^ k)
      (1 - xi a + xi a / Zbullet * G) := by
    simpa only [G, hzero, pow_zero, mul_one, Finset.sum_range_one, add_comm] using hfull
  have heq : genFunA a z = 1 - xi a + xi a / Zbullet * G := by
    calc
      genFunA a z = ∑' k : ℕ, nuA a k * z ^ k := rfl
      _ = 1 - xi a + xi a / Zbullet * G := hsum.tsum_eq
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hgamma : gammaC ≠ 0 := by
    have hs : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [gammaC]
    linarith
  have hA : 2 * a - 1 + Real.sqrt 3 ≠ 0 := by
    have hs : 0 < Real.sqrt 3 - 1 := by
      have hs : 1 < Real.sqrt 3 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith
  have hd : gammaC + 2 * a = 2 * a - 1 + Real.sqrt 3 := by
    rw [gammaC]
    ring
  rw [heq, Zbullet_eq, xi, rc, sqrt_432, hd]
  dsimp [G]
  field_simp [hgamma, hA, hsqrt]
  simp only [gammaC]
  ring


private lemma gammaC_pos : 0 < gammaC := by
  have hs : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [gammaC]
  linarith

private lemma xi_bounds {a : ℝ} (ha0 : 0 < a) (_ha1 : a < 1 / 2) :
    0 < xi a ∧ xi a < 1 := by
  have hden : 0 < gammaC + 2 * a := add_pos gammaC_pos (by linarith)
  rw [xi]
  exact ⟨div_pos gammaC_pos hden, (div_lt_one hden).mpr (by linarith)⟩

private lemma Zbullet_pos : 0 < Zbullet := by
  rw [Zbullet_eq]
  have hr : 0 < rc := by dsimp [rc]; positivity
  exact div_pos (mul_pos gammaC_pos hr) (by norm_num)

private lemma nuA_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (k : ℕ) :
    0 ≤ nuA a k := by
  obtain ⟨hxi0, hxi1⟩ := xi_bounds ha0 ha1
  cases k with
  | zero => exact sub_nonneg.mpr hxi1.le
  | succ k =>
    dsimp [nuA, nuJS, muBlack]
    have hq : 0 ≤ q (k + 1) := by rw [← coe_criticalQ_eq]; positivity
    exact mul_nonneg hxi0.le (div_nonneg hq Zbullet_pos.le)

private lemma hasSum_nuA_taylor {a z : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1 / 2)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun k : ℕ => nuA a k * z ^ k) (genFunA a z) := by
  let G : ℝ := z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)
  have hs := (hasSum_criticalQ_tail hz0 hz1).mul_left (xi a / Zbullet)
  have htail : HasSum (fun k : ℕ => nuA a (k + 1) * z ^ (k + 1))
      (xi a / Zbullet * G) := by
    have heq : (fun k : ℕ => nuA a (k + 1) * z ^ (k + 1)) =
        (fun k : ℕ => (xi a / Zbullet) *
          ((criticalQ (k + 1) : ℝ) * z ^ (k + 1))) := by
      funext k
      rw [nuA, nuJS, muBlack, ← coe_criticalQ_eq]
      ring
    rw [heq]
    exact hs
  have hfull : HasSum (fun k : ℕ => nuA a k * z ^ k)
      (xi a / Zbullet * G + ∑ i ∈ Finset.range 1, nuA a i * z ^ i) :=
    (hasSum_nat_add_iff (f := fun k : ℕ => nuA a k * z ^ k) 1).mp htail
  have hzero : nuA a 0 = 1 - xi a := rfl
  have hsum : HasSum (fun k : ℕ => nuA a k * z ^ k)
      (1 - xi a + xi a / Zbullet * G) := by
    simpa only [G, hzero, pow_zero, mul_one, Finset.sum_range_one, add_comm] using hfull
  have heq : genFunA a z = 1 - xi a + xi a / Zbullet * G := by
    calc
      genFunA a z = ∑' k : ℕ, nuA a k * z ^ k := rfl
      _ = 1 - xi a + xi a / Zbullet * G := hsum.tsum_eq
  rw [← heq] at hsum
  exact hsum

private lemma hasSum_nuA_first_moment {a l : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (hl0 : 0 < l) (hl1 : l < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * nuA a k * l ^ k)
      (l * ((Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - l)) /
        (2 * a - 1 + Real.sqrt 3))) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := .ofScalars ℝ (nuA a)
  let F : ℝ → ℝ := fun z =>
    (2 * a - 1 + Real.sqrt 3 * z + (1 - z) ^ (3 / 2 : ℝ)) /
      (2 * a - 1 + Real.sqrt 3)
  have hsone := (hasSum_nuA_taylor ha0 ha1 (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 1)).summable
  have hp : HasFPowerSeriesWithinOnBall F p (Set.Ici 0) 0 1 := by
    refine ⟨?_, by simp, ?_⟩
    · apply p.le_radius_of_summable_norm (r := 1)
      simpa [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
        abs_of_nonneg (nuA_nonneg ha0 ha1 _)] using hsone
    · intro y hy h'y
      have hy0 : 0 ≤ y := by simpa using hy
      have hE : ‖y‖ₑ < (1 : ℝ≥0∞) := by
        simpa only [Metric.mem_eball, edist_zero_right] using h'y
      have hnorm : ‖y‖₊ < (1 : ℝ≥0) := (enorm_lt_coe (x := y) (r := 1)).mp hE
      have hy1 : y ≤ 1 := by
        have h : |y| ≤ (1 : ℝ) := by exact_mod_cast hnorm.le
        linarith [le_abs_self y]
      have hs := hasSum_nuA_taylor (a := a) (z := y) ha0 ha1 hy0 hy1
      rw [genFunA_formula a y ha0 hy0 hy1] at hs
      simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
        F] using hs
  have hy_norm : (‖l‖₊ : ℝ≥0∞) < (1 : ℝ≥0∞) := by
    have hl : ‖l‖₊ < (1 : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]
      simpa [Real.norm_eq_abs, abs_of_pos hl0] using hl1
    exact (enorm_lt_coe (x := l) (r := 1)).mpr hl
  have hbase : HasDerivAt (fun z : ℝ => 1 - z) (-1) l := (hasDerivAt_id l).const_sub 1
  have hrpow : HasDerivAt (fun z : ℝ => (1 - z) ^ (3 / 2 : ℝ))
      (-1 * (3 / 2 : ℝ) * Real.sqrt (1 - l)) l := by
    convert hbase.rpow_const (p := (3 / 2 : ℝ))
      (Or.inl (ne_of_gt (sub_pos.mpr hl1))) using 1
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hF : HasDerivAt F ((Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - l)) /
      (2 * a - 1 + Real.sqrt 3)) l := by
    have h := (((hasDerivAt_const l (2 * a - 1 : ℝ)).add
      ((hasDerivAt_id l).const_mul (Real.sqrt 3))).add hrpow).div_const
        (2 * a - 1 + Real.sqrt 3)
    dsimp [F]
    have heq : (fun z : ℝ =>
        (2 * a - 1 + Real.sqrt 3 * z + (1 - z) ^ (3 / 2 : ℝ)) /
          (2 * a - 1 + Real.sqrt 3)) =
        (fun x : ℝ => (((fun x : ℝ => 2 * a - 1) +
          fun y : ℝ => Real.sqrt 3 * id y) +
          fun z : ℝ => (1 - z) ^ (3 / 2 : ℝ)) x / (2 * a - 1 + Real.sqrt 3)) := by
      funext z
      simp only [Pi.add_apply, id_eq]
    rw [heq]
    convert h using 1
    ring_nf
  have hu : UniqueDiffOn ℝ (insert (0 : ℝ) (Set.Ici 0)) := by
    rw [Set.insert_eq_of_mem (by simp)]
    exact uniqueDiffOn_Ici 0
  have hD := hp.hasSum_derivSeries_of_hasFDerivWithinAt hy_norm (by simp [hl0.le])
    (by simpa only [zero_add] using
      (hF.hasFDerivAt.hasFDerivWithinAt (s := insert (0 : ℝ) (Set.Ici 0)))) hu
  have hEval := hD.mapL (ContinuousLinearMap.apply ℝ ℝ l)
  have hEval' : HasSum (fun k : ℕ => ((k : ℝ) + 1) * nuA a (k + 1) * l ^ (k + 1))
      (l * ((Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - l)) /
        (2 * a - 1 + Real.sqrt 3))) := by
    simpa only [zero_add, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      nsmul_eq_mul,
      FormalMultilinearSeries.derivSeries_apply_diag, p,
      FormalMultilinearSeries.ofScalars_apply_eq, Nat.cast_add, Nat.cast_one,
      mul_assoc] using hEval
  have hEval'' : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * nuA a (k + 1) * l ^ (k + 1))
      (l * ((Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - l)) /
        (2 * a - 1 + Real.sqrt 3))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hEval'
  have hFull := (hasSum_nat_add_iff
    (f := fun k : ℕ => (k : ℝ) * nuA a k * l ^ k) 1).mp hEval''
  simpa only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_range_one, pow_zero, mul_zero,
    add_zero, mul_comm] using hFull


private lemma exists_tilt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∑' k : ℕ, (k : ℝ) * nuA a k * l ^ k = genFunA a l := by
  let g : ℝ → ℝ := fun t => 3 * t - t ^ 3
  have hg : Continuous g := by continuity
  have hmem := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) (f := g)
    (by norm_num) hg.continuousOn
  have htmem : 2 * (1 - 2 * a) ∈ Set.Icc (g 0) (g 1) := by
    dsimp [g]
    constructor <;> norm_num <;> linarith
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := hmem htmem
  dsimp [g] at ht
  have ht0' : 0 < t := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h] at ht
      norm_num at ht
      linarith
    · exact h
  have ht1' : t < 1 := by
    rcases ht1.lt_or_eq with h | h
    · exact h
    · rw [h] at ht
      norm_num at ht
      linarith
  have hlt : 0 < 1 - t ^ 2 := by nlinarith [mul_pos ht0' (sub_pos.mpr ht1')]
  have hll : 1 - t ^ 2 < 1 := by nlinarith [sq_pos_of_pos ht0']
  have hsqrt : Real.sqrt (1 - (1 - t ^ 2)) = t := by
    rw [show 1 - (1 - t ^ 2) = t ^ 2 by ring, Real.sqrt_sq ht0'.le]
  have hrpow : (1 - (1 - t ^ 2)) ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [show 1 - (1 - t ^ 2) = t ^ 2 by ring,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (pow_pos ht0' 2),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht0'.le]
    ring
  refine ⟨1 - t ^ 2, hlt, hll, ?_⟩
  have hm := hasSum_nuA_first_moment ha0 ha1 hlt hll
  calc
    (∑' k : ℕ, (k : ℝ) * nuA a k * (1 - t ^ 2) ^ k) =
        (1 - t ^ 2) * ((Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - (1 - t ^ 2))) /
          (2 * a - 1 + Real.sqrt 3)) := hm.tsum_eq
    _ = genFunA a (1 - t ^ 2) := by
      rw [genFunA_formula a (1 - t ^ 2) ha0 hlt.le hll.le, hsqrt, hrpow]
      have hA : 0 < 2 * a - 1 + Real.sqrt 3 := by
        have hgamma := gammaC_pos
        dsimp [gammaC] at hgamma
        linarith
      field_simp [ne_of_gt hA]
      nlinarith [ht]

private lemma tiltParam_facts {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    0 < tiltParam a ∧ tiltParam a < 1 ∧
      ∑' k : ℕ, (k : ℝ) * nuA a k * tiltParam a ^ k = genFunA a (tiltParam a) := by
  simpa only [tiltParam] using Classical.epsilon_spec (exists_tilt ha0 ha1)

/-- The critical exponential tilt of `ν_a`, including its positive finite variance. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    0 < tiltParam a ∧ tiltParam a < 1 ∧ HasSum (nuTilde a) 1 ∧ nuTildeMean a = 1 ∧
      0 < sigmaTildeSq a := by
  obtain ⟨hl0, hl1, hmean⟩ := tiltParam_facts ha0 ha1
  have hnu (k : ℕ) : 0 ≤ nuA a k := nuA_nonneg ha0 ha1 k
  have hFhas := hasSum_nuA_taylor (a := a) (z := tiltParam a) ha0 ha1 hl0.le hl1.le
  have hnneg (k : ℕ) : 0 ≤ nuA a k * tiltParam a ^ k :=
    mul_nonneg (hnu k) (pow_nonneg hl0.le k)
  have hF0 : 0 < genFunA a (tiltParam a) := by
    have hsingle : (∑ i ∈ Finset.range 1, nuA a i * tiltParam a ^ i) ≤
        genFunA a (tiltParam a) := sum_le_hasSum (Finset.range 1) (fun k _ => hnneg k) hFhas
    obtain ⟨_, hxi1⟩ := xi_bounds ha0 ha1
    have hz : 0 < 1 - xi a := sub_pos.mpr hxi1
    have hz' : 0 < nuA a 0 * tiltParam a ^ 0 := by simpa [nuA, nuJS] using hz
    rw [Finset.sum_range_one] at hsingle
    exact hz'.trans_le hsingle
  have hProb : HasSum (nuTilde a) 1 := by
    have h := hFhas.div_const (genFunA a (tiltParam a))
    rw [div_self hF0.ne'] at h
    simpa only [nuTilde] using! h
  have hmoment : HasSum (fun k : ℕ => (k : ℝ) * nuA a k * tiltParam a ^ k)
      (genFunA a (tiltParam a)) := by
    have h := (hasSum_nuA_first_moment ha0 ha1 hl0 hl1).summable.hasSum
    rw [hmean] at h
    exact h
  have hmomentTilt : HasSum (fun k : ℕ => (k : ℝ) * nuTilde a k) 1 := by
    have h := hmoment.div_const (genFunA a (tiltParam a))
    rw [div_self hF0.ne'] at h
    have heq : (fun k : ℕ => (k : ℝ) * nuTilde a k) =
        (fun k : ℕ => ((k : ℝ) * nuA a k * tiltParam a ^ k) /
          genFunA a (tiltParam a)) := by
      funext k
      rw [nuTilde]
      ring
    rw [heq]
    exact h
  have hmeanTilt : nuTildeMean a = 1 := by
    calc
      nuTildeMean a = ∑' k : ℕ, (k : ℝ) * nuTilde a k := rfl
      _ = 1 := hmomentTilt.tsum_eq
  have hTiltNonneg (k : ℕ) : 0 ≤ nuTilde a k := div_nonneg (hnneg k) hF0.le
  have hTilt0 : 0 < nuTilde a 0 := by
    dsimp [nuTilde, nuA, nuJS]
    simp only [pow_zero, mul_one]
    obtain ⟨_, hxi1⟩ := xi_bounds ha0 ha1
    exact div_pos (sub_pos.mpr hxi1) hF0
  let r : ℝ := (1 + tiltParam a) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hlr : tiltParam a < r := by dsimp [r]; linarith
  let ρ : ℝ := tiltParam a / r
  have hρ0 : 0 < ρ := div_pos hl0 hr0
  have hρ1 : ρ < 1 := (div_lt_one hr0).mpr hlr
  have hgeo : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ρ ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := ρ)
      (by simpa [Real.norm_eq_abs, abs_of_pos hρ0] using hρ1)
    simpa only [Nat.cast_ofNat] using h
  let C : ℝ := ∑' k : ℕ, (k : ℝ) ^ 2 * ρ ^ k
  have hCle (k : ℕ) : (k : ℝ) ^ 2 * ρ ^ k ≤ C :=
    hgeo.le_tsum k (fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg hρ0.le i))
  have hpow (k : ℕ) : ρ ^ k * r ^ k = tiltParam a ^ k := by
    dsimp [ρ]
    rw [← mul_pow, div_mul_cancel₀ _ hr0.ne']
  have hbound (k : ℕ) : (k : ℝ) ^ 2 * nuA a k * tiltParam a ^ k ≤
      C * (nuA a k * r ^ k) := by
    calc
      (k : ℝ) ^ 2 * nuA a k * tiltParam a ^ k =
          ((k : ℝ) ^ 2 * ρ ^ k) * (nuA a k * r ^ k) := by
        rw [← hpow k]
        ring
      _ ≤ C * (nuA a k * r ^ k) := by
        exact mul_le_mul_of_nonneg_right (hCle k)
          (mul_nonneg (hnu k) (pow_nonneg hr0.le k))
  have hmajor : Summable (fun k : ℕ => C * (nuA a k * r ^ k)) :=
    (hasSum_nuA_taylor (a := a) (z := r) ha0 ha1 hr0.le hr1.le).summable.mul_left C
  have hsecondRaw : Summable
      (fun k : ℕ => (k : ℝ) ^ 2 * nuA a k * tiltParam a ^ k) := by
    exact Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (sq_nonneg _) (hnu k)) (pow_nonneg hl0.le k))
      hbound hmajor
  have hsecond : Summable (fun k : ℕ => (k : ℝ) ^ 2 * nuTilde a k) := by
    have h := hsecondRaw.div_const (genFunA a (tiltParam a))
    have heq : (fun k : ℕ => (k : ℝ) ^ 2 * nuTilde a k) =
        (fun k : ℕ => ((k : ℝ) ^ 2 * nuA a k * tiltParam a ^ k) /
          genFunA a (tiltParam a)) := by
      funext k
      rw [nuTilde]
      ring
    rw [heq]
    exact h
  have hvar : Summable (fun k : ℕ => ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k) := by
    have h := hsecond.sub ((hmomentTilt.summable.mul_left 2).sub hProb.summable)
    have heq : (fun k : ℕ => ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k) =
        (fun k : ℕ => (k : ℝ) ^ 2 * nuTilde a k -
          (2 * ((k : ℝ) * nuTilde a k) - nuTilde a k)) := by
      funext k
      rw [hmeanTilt]
      ring
    rw [heq]
    exact h
  have hvar0 : 0 < ((0 : ℝ) - nuTildeMean a) ^ 2 * nuTilde a 0 := by
    rw [hmeanTilt]
    norm_num
    exact hTilt0
  refine ⟨hl0, hl1, hProb, hmeanTilt, ?_⟩
  change 0 < ∑' k : ℕ, ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k
  have hsingle : (∑ i ∈ Finset.range 1, ((i : ℝ) - nuTildeMean a) ^ 2 * nuTilde a i) ≤
      ∑' k : ℕ, ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k :=
    sum_le_hasSum (Finset.range 1)
      (fun k _ => mul_nonneg (sq_nonneg _) (hTiltNonneg k)) hvar.hasSum
  rw [Finset.sum_range_one] at hsingle
  have hsingle' : ((0 : ℝ) - nuTildeMean a) ^ 2 * nuTilde a 0 ≤
      ∑' k : ℕ, ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k := by
    simpa only [Nat.cast_zero] using hsingle
  exact hvar0.trans_le hsingle'

end PercolationLooptrees.Proofs.TiltParamSpec
