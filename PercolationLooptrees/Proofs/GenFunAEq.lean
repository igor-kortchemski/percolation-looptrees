module

public import PercolationLooptrees.Defs.ScalingLimits
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Helpers for `PercolationLooptrees.genFunA_eq`

The main point is to extend the library's exact critical
boundary generating function from nonnegative arguments to the whole interval `[-1/12, 1/12]`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter Topology
open scoped ENNReal NNReal

namespace PercolationLooptrees.Proofs.GenFunAEq

private lemma criticalFillingPartition_toReal (p : ℕ) :
    (criticalFillingPartition p).toReal = ∑' n : ℕ, (w n p : ℝ) * rc ^ n := by
  rw [criticalFillingPartition_eq_tsum_count, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro n
    simp [w, simpleBoundaryTriangulationCount_def, rc, coe_criticalExposureRadius]
  · intro n
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)

private lemma q_eq_critical (p : ℕ) :
    q p = (criticalFillingPartition p).toReal * (1 / 12 : ℝ) ^ p := by
  rw [criticalFillingPartition_toReal, q, inv_pow, one_div]
  rw [← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [← inv_pow]
  ring

private lemma q_zero : q 0 = 0 := by
  rw [q_eq_critical, criticalFillingPartition_zero]
  simp

private lemma rc_eq : rc = 1 / (12 * Real.sqrt 3) := by
  have hs : Real.sqrt 432 = 12 * Real.sqrt 3 := by
    rw [show (432 : ℝ) = 12 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [rc, hs]

private lemma zbullet_eq : Zbullet = gammaC * rc / 2 := by
  let c : ℕ → ℝ := fun p => (criticalFillingPartition p).toReal
  have hfull := hasSum_criticalFillingPartition_mul_pow
    (y := (1 / 12 : ℝ)) (by norm_num) (by norm_num)
  have hshift : HasSum (fun n : ℕ => c (n + 1) * (1 / 12 : ℝ) ^ (n + 1))
      ((Real.sqrt 3 - 1) * rc / 2) := by
    have h := (hasSum_nat_add_iff' 1).mpr hfull
    have hendpoint : (12 : ℝ)⁻¹ / 2 + -1 / (24 * Real.sqrt 3) =
        (Real.sqrt 3 - 1) * rc / 2 := by
      rw [rc_eq]
      have hs : 0 < Real.sqrt 3 := by positivity
      have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith
    simpa [c, criticalFillingPartition_zero, hendpoint] using h
  have htail : HasSum (fun n : ℕ => q (n + 1)) (gammaC * rc / 2) := by
    convert hshift using 1
    · ext n
      rw [q_eq_critical]
    · rfl
  rw [Zbullet, htail.tsum_eq]



private def critR : ℝ≥0 := ⟨1 / 12, by norm_num⟩

private def criticalCoeff (p : ℕ) : ℝ := (criticalFillingPartition p).toReal

private def criticalSum (y : ℝ) : ℝ := ∑' p : ℕ, criticalCoeff p * y ^ p

private def criticalClosed (y : ℝ) : ℝ :=
  y / 2 + ((1 - 12 * y) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)

private def criticalFormalSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  .ofScalars ℝ criticalCoeff

private lemma mem_eball_critR {y : ℝ} (hy : |y| < 1 / 12) :
    y ∈ Metric.eball 0 (critR : ℝ≥0∞) := by
  rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact hy

private lemma abs_lt_critR {y : ℝ} (hy : y ∈ Metric.eball 0 (critR : ℝ≥0∞)) :
    |y| < 1 / 12 := by
  rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
  exact hy

private lemma summable_criticalCoeff {y : ℝ} (hy : |y| ≤ 1 / 12) :
    Summable (fun p : ℕ => criticalCoeff p * y ^ p) := by
  have h := (hasSum_criticalFillingPartition_mul_pow (y := |y|)
    (abs_nonneg y) hy).summable
  apply h.of_norm_bounded
  intro p
  simp [criticalCoeff, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]

private lemma criticalSum_hasSum {y : ℝ} (hy : y ∈ Metric.eball 0 (critR : ℝ≥0∞)) :
    HasSum (fun p : ℕ => criticalCoeff p * y ^ p) (criticalSum y) :=
  (summable_criticalCoeff (abs_lt_critR hy).le).hasSum

private lemma criticalPowerSeries :
    HasFPowerSeriesOnBall criticalSum criticalFormalSeries 0 (critR : ℝ≥0∞) := by
  have critR_pos : (0 : ℝ≥0∞) < critR := by
    exact_mod_cast (show (0 : ℝ) < 1 / 12 by norm_num)
  have hsumR : Summable (fun n : ℕ => ‖criticalFormalSeries n‖ * (critR : ℝ) ^ n) := by
    change Summable (fun n : ℕ => ‖criticalFormalSeries n‖ * (1 / 12 : ℝ) ^ n)
    simpa [criticalFormalSeries, criticalCoeff, FormalMultilinearSeries.ofScalars_norm,
      critR, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
      (hasSum_criticalFillingPartition_mul_pow (y := (1 / 12 : ℝ))
        (by norm_num) (by norm_num)).summable
  refine ⟨criticalFormalSeries.le_radius_of_summable_norm hsumR, critR_pos, ?_⟩
  intro y hy
  simpa [criticalSum, criticalFormalSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using criticalSum_hasSum hy

private lemma criticalClosed_analytic :
    AnalyticOnNhd ℝ criticalClosed (Metric.eball 0 (critR : ℝ≥0∞)) := by
  let u : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ (-12)
  have hbase : HasFPowerSeriesOnBall (fun x : ℝ => (1 + x) ^ (3 / 2 : ℝ))
      (binomialSeries ℝ (3 / 2 : ℝ)) (u 0) 1 := by
    simpa [u] using Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (3 / 2 : ℝ))
  have hcomp := hbase.compContinuousLinearMap (u := u)
  have critR_pos : (0 : ℝ≥0∞) < critR := by
    exact_mod_cast (show (0 : ℝ) < 1 / 12 by norm_num)
  have hu : ‖u‖ₑ = (12 : ℝ≥0∞) := by simp [u, enorm_eq_nnnorm]
  have hr : (critR : ℝ≥0∞) ≤ 1 / ‖u‖ₑ := by
    rw [hu, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.coe_toReal]
    norm_num [critR]
    exact le_rfl
  have hcompR := hcomp.mono critR_pos hr
  have hpow : AnalyticOnNhd ℝ (fun y : ℝ => (1 - 12 * y) ^ (3 / 2 : ℝ))
      (Metric.eball 0 (critR : ℝ≥0∞)) := by
    intro y hy
    simpa [u, Function.comp_def, sub_eq_add_neg] using hcompR.analyticAt_of_mem hy
  intro y hy
  exact (analyticAt_id.div_const.add
    (((hpow y hy).sub analyticAt_const).div_const))

private lemma criticalSum_eq_closed {y : ℝ}
    (hy : y ∈ Metric.eball 0 (critR : ℝ≥0∞)) : criticalSum y = criticalClosed y := by
  have hfreq : ∃ᶠ y in 𝓝[≠] (0 : ℝ), criticalSum y = criticalClosed y := by
    have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), criticalSum y = criticalClosed y := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 12 by norm_num)] with y hy'
      have hy : |y| < 1 / 12 := by simpa [abs_of_pos hy'.1] using hy'.2
      apply (criticalSum_hasSum (mem_eball_critR hy)).unique
      simpa [criticalCoeff, criticalClosed] using
        hasSum_criticalFillingPartition_mul_pow hy'.1.le hy'.2.le
    exact hev.frequently.filter_mono (nhdsGT_le_nhdsNE 0)
  exact criticalPowerSeries.analyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    criticalClosed_analytic Metric.isPreconnected_eball (z₀ := 0)
    (by
      have hpos : (0 : ℝ≥0∞) < critR := by
        exact_mod_cast (show (0 : ℝ) < 1 / 12 by norm_num)
      simpa using hpos) hfreq hy


private lemma criticalCoeff_nonneg (p : ℕ) : 0 ≤ criticalCoeff p := ENNReal.toReal_nonneg

private lemma continuous_criticalSum : ContinuousOn criticalSum (Set.Icc (-1 / 12) (1 / 12)) := by
  have hsumR : Summable (fun p : ℕ => criticalCoeff p * (1 / 12 : ℝ) ^ p) :=
    (hasSum_criticalFillingPartition_mul_pow (y := (1 / 12 : ℝ))
      (by norm_num) (by norm_num)).summable
  unfold criticalSum
  refine continuousOn_tsum (fun p => by fun_prop) hsumR ?_
  intro p y hy
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (criticalCoeff_nonneg p)]
  gcongr
  · exact criticalCoeff_nonneg p
  · exact abs_le.mpr ⟨by simpa only [neg_div] using hy.1, hy.2⟩

private lemma criticalSum_eq_closed_neg_endpoint :
    criticalSum (-1 / 12) = criticalClosed (-1 / 12) := by
  let y : ℕ → ℝ := fun n => -(1 / 12) + (1 / 12) * (1 / (n + 1 : ℝ))
  have hy_lim : Tendsto y atTop (𝓝 (-1 / 12)) := by
    simpa only [y, neg_div, mul_zero, add_zero] using (tendsto_const_nhds (x := -(1 / 12 : ℝ))).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 12 : ℝ))
  have hy_mem (n : ℕ) : y n ∈ Set.Icc (-1 / 12) (1 / 12) := by
    have h0 : 0 < 1 / (n + 1 : ℝ) := by positivity
    have h1 : 1 / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      norm_num
    dsimp [y]
    constructor <;> nlinarith
  have hy_abs (n : ℕ) : |y n| < 1 / 12 := by
    have h0 : 0 < 1 / (n + 1 : ℝ) := by positivity
    have h1 : 1 / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      norm_num
    rw [abs_lt]
    dsimp [y]
    constructor <;> nlinarith
  have hy_eq (n : ℕ) : criticalSum (y n) = criticalClosed (y n) :=
    criticalSum_eq_closed (mem_eball_critR (hy_abs n))
  have hy_lim_Icc : Tendsto y atTop (𝓝[Set.Icc (-1 / 12) (1 / 12)] (-1 / 12)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Eventually.of_forall hy_mem⟩
  have hleft := (continuous_criticalSum (-1 / 12) (by constructor <;> norm_num)).tendsto.comp
    hy_lim_Icc
  have hclosed : Continuous criticalClosed := by
    unfold criticalClosed
    fun_prop
  have hright := hclosed.continuousAt.tendsto.comp hy_lim
  have hleft' : Tendsto (fun n => criticalClosed (y n)) atTop
      (𝓝 (criticalSum (-1 / 12))) :=
    hleft.congr' (Eventually.of_forall fun n => by
      simpa only [Function.comp_apply] using hy_eq n)
  exact tendsto_nhds_unique hleft' hright

private lemma hasSum_criticalClosed {y : ℝ} (hy0 : -1 / 12 ≤ y) (hy1 : y ≤ 1 / 12) :
    HasSum (fun p : ℕ => criticalCoeff p * y ^ p) (criticalClosed y) := by
  have hy0' : -(1 / 12) ≤ y := by simpa only [neg_div] using hy0
  have habs : |y| ≤ 1 / 12 := abs_le.mpr ⟨hy0', hy1⟩
  by_cases hypos : 0 ≤ y
  · simpa [criticalCoeff, criticalClosed] using
      hasSum_criticalFillingPartition_mul_pow hypos hy1
  by_cases hy : |y| < 1 / 12
  · rw [← criticalSum_eq_closed (mem_eball_critR hy)]
    exact criticalSum_hasSum (mem_eball_critR hy)
  · have hye : y = -1 / 12 := by
      rw [abs_of_neg (lt_of_not_ge hypos)] at hy
      have heq : -y = 1 / 12 := le_antisymm (by simpa [abs_of_neg (lt_of_not_ge hypos)] using habs)
        (le_of_not_gt hy)
      linarith
    subst y
    rw [← criticalSum_eq_closed_neg_endpoint]
    exact (summable_criticalCoeff habs).hasSum

private lemma hasSum_q_closed {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun p : ℕ => q p * z ^ p) (criticalClosed (z / 12)) := by
  have h := hasSum_criticalClosed (y := z / 12) (by linarith) (by linarith)
  convert h using 1
  ext p
  rw [q_eq_critical]
  simp only [criticalCoeff, div_pow]
  ring

private lemma genFunA_eq_preclosed {a : ℝ} {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    genFunA a z = (1 - xi a) + (xi a / Zbullet) * criticalClosed (z / 12) := by
  let f : ℕ → ℝ := fun k => nuA a k * z ^ k
  have htail : HasSum (fun n : ℕ => q (n + 1) * z ^ (n + 1)) (criticalClosed (z / 12)) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_q_closed hz0 hz1)
    simpa [q_zero] using h
  have hscaled : HasSum (fun n : ℕ => f (n + 1)) ((xi a / Zbullet) * criticalClosed (z / 12)) := by
    convert htail.mul_left (xi a / Zbullet) using 1
    ext n
    simp only [f, nuA, nuJS, muBlack]
    ring
  have hfull := (hasSum_nat_add_iff (f := f) 1).mp hscaled
  rw [genFunA, hfull.tsum_eq]
  simp [f, nuA, nuJS, add_comm]

/-- Proof of Eq. `eq:nua`, including the negative arguments. -/
theorem genFunA_eq_aux {a : ℝ} (ha0 : 0 < a) (_ha1 : a < 1) {z : ℝ}
    (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    genFunA a z =
      (2 * a - 1 + Real.sqrt 3 * z + (1 - z) ^ (3 / 2 : ℝ)) /
        (2 * a - 1 + Real.sqrt 3) := by
  rw [genFunA_eq_preclosed hz0 hz1]
  have hs1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    gcongr
    norm_num
  have hdenpos : 0 < 2 * a - 1 + Real.sqrt 3 := by nlinarith
  have hden : 2 * a - 1 + Real.sqrt 3 ≠ 0 := hdenpos.ne'
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hgamma : Real.sqrt 3 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
  simp only [criticalClosed, xi, zbullet_eq, rc_eq, gammaC]
  field_simp
  ring

end PercolationLooptrees.Proofs.GenFunAEq
