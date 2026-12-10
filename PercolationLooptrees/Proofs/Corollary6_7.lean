module

public import PercolationLooptrees.Defs.Appendix
public import PercolationLooptrees.Proofs.Proposition3_6
public import PercolationLooptrees.Proofs.GenFunAEq
public import PercolationLooptrees.Proofs.Proposition6_3
public import PercolationLooptrees.Proofs.Theorem6_4
public import PercolationLooptrees.Proofs.Lemma6_5
public import PercolationLooptrees.Proofs.Lemma6_1
public import PercolationLooptrees.Proofs.Lemma6_2
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Helpers for Corollary 6.7

* The explicit `q_k` (via the closed form of the critical filling partition function) gives
  `q_k ∼ (√3/(96√π)) k^{−5/2}`, hence the tail of `ν = ν_{1/2}`, and the identities
  `Σ ν = 1`, `Σ k ν_k = 1`.
* The central binomial coefficients of `C_k` and `q_k` cancel, so `φ` is an explicit cubic and
  `φ(k − 1) ∼ (4/9)√(6/π) k³`.
* Proposition 3.6 transports the two-type sums over black vertices to one-type sums of
  `degreeShift φ`, and Proposition 6.3 applies with `α = 3/2`, `β = 3`; the constants are
  `D = 3^{−1/3}` and `M = 3√π/(2|Γ(−2/3)|)`.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees BGW.RandomMaps Filter Topology Asymptotics
open scoped ENNReal NNReal BigOperators

namespace PercolationLooptrees.Proofs.Corollary6_7

private lemma criticalFillingPartition_toReal (p : ℕ) :
    (criticalFillingPartition p).toReal = ∑' n : ℕ, (w n p : ℝ) * rc ^ n := by
  rw [criticalFillingPartition_eq_tsum_count, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro n
    simp [w, simpleBoundaryTriangulationCount_def, rc, coe_criticalExposureRadius]
  · intro n
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)

private lemma q_eq_krikun (p : ℕ) :
    q p = (criticalFillingPartition p).toReal * (1 / 12 : ℝ) ^ p := by
  rw [criticalFillingPartition_toReal, q, inv_pow, one_div]
  rw [← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [← inv_pow]
  ring

private lemma q_zero : q 0 = 0 := by
  rw [q_eq_krikun, criticalFillingPartition_zero]
  simp

private lemma q_nonneg (p : ℕ) : 0 ≤ q p := by
  rw [q_eq_krikun]
  positivity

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

private def halfLinear : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ (1 / 2)
private def negTwelveLinear : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ (-12)

private def criticalClosedSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  halfLinear.fpowerSeries 0 +
    (24 * Real.sqrt 3)⁻¹ •
      ((binomialSeries ℝ (3 / 2 : ℝ)).compContinuousLinearMap negTwelveLinear -
        constFormalMultilinearSeries ℝ ℝ 1)

private lemma criticalClosedPowerSeries :
    HasFPowerSeriesAt criticalClosed criticalClosedSeries 0 := by
  have hbase : HasFPowerSeriesOnBall (fun x : ℝ => (1 + x) ^ (3 / 2 : ℝ))
      (binomialSeries ℝ (3 / 2 : ℝ)) (negTwelveLinear 0) 1 := by
    simpa [negTwelveLinear] using
      Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (3 / 2 : ℝ))
  have hcomp := hbase.compContinuousLinearMap (u := negTwelveLinear)
  have hsub := hcomp.hasFPowerSeriesAt.sub (hasFPowerSeriesAt_const (c := (1 : ℝ)))
  have hscaled := hsub.const_smul (c := (24 * Real.sqrt 3)⁻¹)
  have hlin := halfLinear.hasFPowerSeriesAt 0
  have hadd := hlin.add hscaled
  apply hadd.congr
  filter_upwards with y
  simp [criticalClosed, halfLinear, negTwelveLinear, Function.comp_def,
    div_eq_inv_mul, add_comm]
  congr 1

private lemma criticalCoeff_eq_choose (k : ℕ) (hk : 2 ≤ k) :
    criticalCoeff k * (1 / 12 : ℝ) ^ k =
      (-1 : ℝ) ^ k * Ring.choose (3 / 2 : ℝ) k / (24 * Real.sqrt 3) := by
  let j := k - 2
  have hkj : k = j + 2 := by dsimp [j]; omega
  rw [hkj]
  have hk0 : j + 2 ≠ 0 := by omega
  have hcritical : HasFPowerSeriesAt criticalClosed criticalFormalSeries 0 := by
    apply criticalPowerSeries.hasFPowerSeriesAt.congr
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ)
      (show (0 : ℝ≥0∞) < critR by exact_mod_cast (show (0 : ℝ) < 1 / 12 by norm_num))]
      with y hy
    exact criticalSum_eq_closed hy
  have heq := hcritical.eq_formalMultilinearSeries criticalClosedPowerSeries
  have heval := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p (j + 2) (fun _ => (1 : ℝ))) heq
  simp only [criticalFormalSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, one_pow, mul_one] at heval
  change criticalCoeff (j + 2) = criticalClosedSeries (j + 2) (fun _ => (1 : ℝ)) at heval
  have hcomp : ((binomialSeries ℝ (3 / 2 : ℝ)).compContinuousLinearMap negTwelveLinear)
      (j + 2) (fun _ => (1 : ℝ)) = Ring.choose (3 / 2 : ℝ) (j + 2) * (-12 : ℝ) ^ (j + 2) := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    simp [binomialSeries, negTwelveLinear, smul_eq_mul, Function.comp_def]
    ring
  rw [heval]
  simp only [criticalClosedSeries, FormalMultilinearSeries.add_apply,
    FormalMultilinearSeries.smul_apply, FormalMultilinearSeries.sub_apply,
    ContinuousLinearMap.fpowerSeries_apply_add_two, zero_add,
    constFormalMultilinearSeries_apply_of_nonzero hk0, sub_zero]
  change (24 * Real.sqrt 3)⁻¹ *
      (((binomialSeries ℝ (3 / 2 : ℝ)).compContinuousLinearMap negTwelveLinear)
        (j + 2) (fun _ => (1 : ℝ))) * (1 / 12 : ℝ) ^ (j + 2) = _
  rw [hcomp]
  rw [show (-12 : ℝ) = (-1) * 12 by norm_num, mul_pow]
  field_simp [pow_ne_zero]
  ring_nf
  have hcancel : (1 / 12 : ℝ) ^ j * 12 ^ j = 1 := by
    rw [div_pow, one_pow]
    exact div_mul_cancel₀ 1 (pow_ne_zero _ (by norm_num : (12 : ℝ) ≠ 0))
  calc
    _ = Ring.choose (3 / 2 : ℝ) (2 + j) * ((1 / 12 : ℝ) ^ j * 12 ^ j) := by ring
    _ = _ := by rw [hcancel, mul_one]


private lemma centralBinom_cast (n : ℕ) :
    (Nat.centralBinom n : ℝ) = ((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2 := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.cast_choose ℝ (show n ≤ 2 * n by omega)]
  have hsub : 2 * n - n = n := by omega
  rw [hsub]
  ring

private lemma centralBinom_mul_sqrt_wallis (n : ℕ) :
    (Nat.centralBinom n : ℝ) * Real.sqrt (((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n) =
      (4 : ℝ) ^ n := by
  have hs : (0 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.Wallis.W_pos n).le
  apply (sq_eq_sq₀ (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hs, centralBinom_cast, Real.Wallis.W_eq_factorial_ratio]
  push_cast
  have hf : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  have hp : (2 : ℝ) ^ (4 * n) = 4 ^ (2 * n) := by
    rw [show 4 * n = 2 * (2 * n) by omega, pow_mul]
    norm_num
  have hp2 : (4 : ℝ) ^ (2 * n) = (4 ^ n) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hp, hp2]


private lemma centralBinom_equivalent :
    IsEquivalent atTop (fun n : ℕ => (Nat.centralBinom n : ℝ))
      (fun n : ℕ => (4 : ℝ) ^ n / (Real.sqrt Real.pi * Real.sqrt n)) := by
  let A : ℕ → ℝ := fun n => ((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n
  let v : ℕ → ℝ := fun n => (Real.pi * n) / A n
  have hApos (n : ℕ) : 0 < A n := by
    dsimp [A]
    exact mul_pos (by positivity) (Real.Wallis.W_pos n)
  have hAv : Tendsto (fun n => A n / (Real.pi * n)) atTop (𝓝 1) := by
    have hlin : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ) / n) atTop (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).add
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      have heq : (fun n : ℕ => (2 : ℝ) + (n : ℝ)⁻¹) =ᶠ[atTop]
          (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ) / n) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
        field_simp
        push_cast
        ring
      simpa only [add_zero, one_div] using h.congr' heq
    have hmul := hlin.mul Real.Wallis.tendsto_W_nhds_pi_div_two
    convert hmul.div_const Real.pi using 1
    · funext n
      dsimp [A]
      field_simp [Real.pi_ne_zero]
    · field_simp [Real.pi_ne_zero]
  have hv : Tendsto v atTop (𝓝 1) := by
    have h := hAv.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1
    · funext n
      dsimp [v]
      exact (inv_div (A n) (Real.pi * n)).symm
    · norm_num
  have hsqrtv : Tendsto (fun n => Real.sqrt (v n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hv
  apply isEquivalent_of_tendsto_one
  apply hsqrtv.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := centralBinom_mul_sqrt_wallis n
  have hA0 : Real.sqrt (A n) ≠ 0 := (Real.sqrt_pos.2 (hApos n)).ne'
  have hp0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hn0' : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have hc' : (Nat.centralBinom n : ℝ) = (4 : ℝ) ^ n / Real.sqrt (A n) := by
    apply (eq_div_iff hA0).2
    simpa only [A, mul_comm] using hc
  symm
  change (Nat.centralBinom n : ℝ) / ((4 : ℝ) ^ n / (Real.sqrt Real.pi * Real.sqrt n)) =
    Real.sqrt ((Real.pi * n) / A n)
  rw [hc', Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
  field_simp


private lemma affine_add_const_equivalent (a b : ℝ) (ha : 0 < a) :
    IsEquivalent atTop (fun n : ℕ => a * n + b) (fun n : ℕ => a * n) := by
  apply IsEquivalent.refl.add_const_of_norm_tendsto_atTop
  exact tendsto_norm_atTop_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

private lemma quadratic_factor_equivalent :
    IsEquivalent atTop
      (fun n : ℕ => ((2 * (n : ℝ) - 1) * (2 * n - 3))⁻¹)
      (fun n : ℕ => (4 * (n : ℝ) ^ 2)⁻¹) := by
  have h₁ := affine_add_const_equivalent 2 (-1) (by norm_num)
  have h₂ := affine_add_const_equivalent 2 (-3) (by norm_num)
  convert (h₁.mul h₂).inv using 1
  ext n
  simp only [Pi.inv_apply, Pi.mul_apply, pow_two]
  ring


private lemma choose_three_halves_step (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.choose (3 / 2 : ℝ) (n + 1) =
      (3 / 2 - n) * Ring.choose (3 / 2 : ℝ) n := by
  have h₁ := Ring.descPochhammer_eq_factorial_smul_choose (3 / 2 : ℝ) (n + 1)
  have h₀ := Ring.descPochhammer_eq_factorial_smul_choose (3 / 2 : ℝ) n
  rw [Nat.factorial_succ, descPochhammer_succ_right] at h₁
  simp only [nsmul_eq_mul, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast] at h₁ h₀
  rw [h₀] at h₁
  push_cast at h₁
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
  calc
    (n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) * Ring.choose (3 / 2 : ℝ) (n + 1)) =
        (n.factorial : ℝ) * Ring.choose (3 / 2 : ℝ) n *
          (3 / 2 - n) := by
      have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
      rw [hc]
      norm_num at h₁
      linear_combination -h₁
    _ = (n.factorial : ℝ) * ((3 / 2 - n) * Ring.choose (3 / 2 : ℝ) n) := by ring

private lemma signed_choose_three_halves_step (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * Ring.choose (3 / 2 : ℝ) (n + 1) =
      ((n - 3 / 2 : ℝ) / (n + 1)) *
        ((-1 : ℝ) ^ n * Ring.choose (3 / 2 : ℝ) n) := by
  have h := choose_three_halves_step n
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h' : Ring.choose (3 / 2 : ℝ) (n + 1) =
      ((3 / 2 - n) / (n + 1)) * Ring.choose (3 / 2 : ℝ) n := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hn).2
    calc
      Ring.choose (3 / 2 : ℝ) (n + 1) * ((n : ℝ) + 1) =
          ((n + 1 : ℕ) : ℝ) * Ring.choose (3 / 2 : ℝ) (n + 1) := by norm_num; ring
      _ = (3 / 2 - n) * Ring.choose (3 / 2 : ℝ) n := h
      _ = (3 / 2 - n) * Ring.choose (3 / 2 : ℝ) n := rfl
  rw [pow_succ, h']
  ring


private lemma signed_choose_three_halves_formula (n : ℕ) :
    (-1 : ℝ) ^ (n + 2) * Ring.choose (3 / 2 : ℝ) (n + 2) =
      3 * (Nat.centralBinom (n + 2) : ℝ) /
        ((4 : ℝ) ^ (n + 2) * (2 * (n + 2 : ℕ) - 1) * (2 * (n + 2 : ℕ) - 3)) := by
  induction n with
  | zero =>
      have hs := choose_three_halves_step 1
      have h₁ : Ring.choose (3 / 2 : ℝ) 1 = 3 / 2 := by simp
      norm_num [h₁] at hs
      have h₂ : Ring.choose (3 / 2 : ℝ) 2 = 3 / 8 := by nlinarith
      norm_num [h₂, Nat.centralBinom, Nat.choose]
  | succ n ih =>
      have hs := signed_choose_three_halves_step (n + 2)
      have hc := congrArg (fun m : ℕ => (m : ℝ)) (Nat.succ_mul_centralBinom_succ (n + 2))
      have hc' : ((n + 3 : ℕ) : ℝ) * (Nat.centralBinom (n + 3) : ℝ) =
          2 * (2 * (n + 2 : ℕ) + 1) * (Nat.centralBinom (n + 2) : ℝ) := by exact_mod_cast hc
      rw [show n + 1 + 2 = (n + 2) + 1 by omega]
      have hp₃ : (n : ℝ) + 3 ≠ 0 := by positivity
      have hc'' : (Nat.centralBinom (n + 3) : ℝ) =
          (2 * (2 * ((n + 2 : ℕ) : ℝ) + 1) / (n + 3)) *
            (Nat.centralBinom (n + 2) : ℝ) := by
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff hp₃).2
        calc
          (Nat.centralBinom (n + 3) : ℝ) * ((n : ℝ) + 3) =
              ((n + 3 : ℕ) : ℝ) * (Nat.centralBinom (n + 3) : ℝ) := by
            have hc : ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 := by norm_num
            rw [hc]
            ring
          _ = 2 * (2 * ((n + 2 : ℕ) : ℝ) + 1) * (Nat.centralBinom (n + 2) : ℝ) := hc'
      rw [hs, hc'', ih]
      push_cast at hc' ⊢
      have hp₂₃ : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
      have hp₁ : (2 * ((n + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
        nlinarith
      have hp₂ : (2 * ((n + 2 : ℕ) : ℝ) - 3) ≠ 0 := by
        nlinarith
      have hp₄ : (2 * ((n + 3 : ℕ) : ℝ) - 1) ≠ 0 := by
        push_cast
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hp₅ : (2 * ((n + 3 : ℕ) : ℝ) - 3) ≠ 0 := by
        push_cast
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hpₐ : (3 + (n : ℝ) * 8 + (n : ℝ) ^ 2 * 4) ≠ 0 := by positivity
      have hpᵦ : (15 + (n : ℝ) * 16 + (n : ℝ) ^ 2 * 4) ≠ 0 := by positivity
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hd₁ : (2 * ((n : ℝ) + 2) - 3) * (2 * ((n : ℝ) + 2) - 1) ≠ 0 :=
        mul_ne_zero (by nlinarith) (by nlinarith)
      have hd₂ : (2 * ((n : ℝ) + 2 + 1) - 1) * (2 * ((n : ℝ) + 2 + 1) - 3) ≠ 0 :=
        mul_ne_zero (by nlinarith) (by nlinarith)
      field_simp [hp₁, hp₂, hp₃, hp₄, hp₅, pow_ne_zero]
      rw [div_eq_div_iff hd₁ hd₂]
      simp only [pow_succ]
      ring

private lemma q_eq_centralBinom (n : ℕ) :
    q (n + 2) = (Nat.centralBinom (n + 2) : ℝ) /
      (8 * Real.sqrt 3 * (4 : ℝ) ^ (n + 2) *
        (2 * (n + 2 : ℕ) - 1) * (2 * (n + 2 : ℕ) - 3)) := by
  rw [q_eq_krikun]
  change criticalCoeff (n + 2) * (1 / 12 : ℝ) ^ (n + 2) = _
  rw [criticalCoeff_eq_choose (n + 2) (by omega)]
  rw [signed_choose_three_halves_formula n]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  ring

private lemma binomial_tail_equivalent :
    IsEquivalent atTop
      (fun n : ℕ => (-1 : ℝ) ^ (n + 2) * Ring.choose (3 / 2 : ℝ) (n + 2) /
        (24 * Real.sqrt 3))
      (fun n : ℕ => Real.sqrt 3 / (96 * Real.sqrt Real.pi) *
        ((n + 2 : ℕ) : ℝ) ^ (-5 / 2 : ℝ)) := by
  have hC := centralBinom_equivalent.comp_tendsto (tendsto_add_atTop_nat 2)
  have hQ := quadratic_factor_equivalent.comp_tendsto (tendsto_add_atTop_nat 2)
  have hmul : IsEquivalent atTop (fun _ : ℕ => 3 / (24 * Real.sqrt 3))
      (fun _ : ℕ => 3 / (24 * Real.sqrt 3)) := IsEquivalent.refl
  have hpow : IsEquivalent atTop (fun n : ℕ => (4 : ℝ) ^ (n + 2))
      (fun n : ℕ => (4 : ℝ) ^ (n + 2)) := IsEquivalent.refl
  have h := hmul.smul ((hC.mul hQ).mul hpow.inv)
  have hl : (fun n : ℕ => 3 / (24 * Real.sqrt 3) *
      ((Nat.centralBinom (n + 2) : ℝ) *
        ((2 * ((n + 2 : ℕ) : ℝ) - 1) * (2 * ((n + 2 : ℕ) : ℝ) - 3))⁻¹ *
        ((4 : ℝ) ^ (n + 2))⁻¹)) =ᶠ[atTop]
      (fun n : ℕ => (-1 : ℝ) ^ (n + 2) * Ring.choose (3 / 2 : ℝ) (n + 2) /
        (24 * Real.sqrt 3)) := by
    filter_upwards with n
    rw [signed_choose_three_halves_formula n]
    have hm : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
    have hp1 : (2 * ((n + 2 : ℕ) : ℝ) - 1) ≠ 0 := by nlinarith
    have hp2 : (2 * ((n + 2 : ℕ) : ℝ) - 3) ≠ 0 := by nlinarith
    have hd : (2 * ((n + 2 : ℕ) : ℝ) - 1) * (2 * ((n + 2 : ℕ) : ℝ) - 3) ≠ 0 :=
      mul_ne_zero hp1 hp2
    field_simp [hd, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3), pow_ne_zero]
  have hr : (fun n : ℕ => 3 / (24 * Real.sqrt 3) *
      ((4 : ℝ) ^ (n + 2) /
          (Real.sqrt Real.pi * Real.sqrt (((n + 2 : ℕ) : ℝ))) *
        (4 * (((n + 2 : ℕ) : ℝ) ^ 2))⁻¹ * ((4 : ℝ) ^ (n + 2))⁻¹)) =ᶠ[atTop]
      (fun n : ℕ => Real.sqrt 3 / (96 * Real.sqrt Real.pi) *
        ((n + 2 : ℕ) : ℝ) ^ (-5 / 2 : ℝ)) := by
    filter_upwards with n
    let m : ℝ := (n + 2 : ℕ)
    have hm : 0 < m := by dsimp [m]; positivity
    have hm0 : m ≠ 0 := hm.ne'
    change 3 / (24 * Real.sqrt 3) *
      ((4 : ℝ) ^ (n + 2) / (Real.sqrt Real.pi * Real.sqrt m) *
        (4 * m ^ 2)⁻¹ * ((4 : ℝ) ^ (n + 2))⁻¹) = Real.sqrt 3 / (96 * Real.sqrt Real.pi) * m ^ (-5 / 2 : ℝ)
    rw [show (-5 / 2 : ℝ) = -(1 / 2 + 2) by norm_num,
      Real.rpow_neg hm.le, Real.rpow_add hm, ← Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, hm0, pow_ne_zero]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring_nf
    change m ^ ((2 : ℕ) : ℝ) * 288 = m ^ (2 : ℕ) * 288
    rw [Real.rpow_natCast m 2]
  exact (h.congr_left hl).congr_right hr


private lemma q_shift_equivalent :
    IsEquivalent atTop (fun n : ℕ => q (n + 2))
      (fun n : ℕ => Real.sqrt 3 / (96 * Real.sqrt Real.pi) *
        ((n + 2 : ℕ) : ℝ) ^ (-5 / 2 : ℝ)) := by
  apply binomial_tail_equivalent.congr_left
  filter_upwards with n
  rw [q_eq_krikun]
  exact (criticalCoeff_eq_choose (n + 2) (by omega)).symm

private lemma unshift_two_equivalent {f g : ℕ → ℝ}
    (h : IsEquivalent atTop (fun n => f (n + 2)) (fun n => g (n + 2))) :
    IsEquivalent atTop f g := by
  rw [isEquivalent_iff_exists_eq_mul] at h ⊢
  obtain ⟨φ, hφ, heq⟩ := h
  refine ⟨fun n => φ (n - 2), ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 2]
    simpa using hφ
  · obtain ⟨N, hN⟩ := eventually_atTop.1 heq
    filter_upwards [eventually_ge_atTop (N + 2)] with k hk
    have hk2 : k - 2 + 2 = k := by omega
    simpa only [hk2, Pi.mul_apply] using hN (k - 2) (by omega)


private lemma q_tail_equivalent :
    IsEquivalent atTop q
      (fun k : ℕ => Real.sqrt 3 / (96 * Real.sqrt Real.pi) * (k : ℝ) ^ (-5 / 2 : ℝ)) :=
  unshift_two_equivalent q_shift_equivalent


private lemma hasSum_deriv_of_nonneg {a : ℕ → ℝ} {F D : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (ha : ∀ n, 0 ≤ a n)
    (hF : ∀ y, 0 ≤ y → y < R → HasSum (fun n => a n * y ^ n) (F y))
    (hD : ∀ x, 0 < x → x < R → HasDerivAt F (D x) x) :
    ∀ x, 0 < x → x < R → HasSum (fun (n : ℕ) => (n : ℝ) * a n * x ^ (n - 1)) (D x) := by
  intro x hx hxR
  let r := (x + R) / 2
  let s := (r + R) / 2
  let t := r / s
  have hxr : x < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hr : 0 < r := hx.trans hxr
  have hs : 0 < s := hr.trans hrs
  have ht0 : 0 < t := div_pos hr hs
  have ht1 : t < 1 := (div_lt_one hs).mpr hrs
  have hsum_s : Summable (fun n => a n * s ^ n) := (hF s hs.le hsR).summable
  have hsum_t : Summable (fun n : ℕ => (n : ℝ) * t ^ n) := by
    apply HasSum.summable
    apply hasSum_coe_mul_geometric_of_norm_lt_one
    rwa [Real.norm_eq_abs, abs_of_pos ht0]
  have hprod : Summable (fun z : ℕ × ℕ =>
      (a z.1 * s ^ z.1) * ((z.2 : ℝ) * t ^ z.2)) :=
    hsum_s.mul_of_nonneg hsum_t
      (fun z => mul_nonneg (ha z) (pow_nonneg hs.le z))
      (fun z => mul_nonneg (Nat.cast_nonneg z) (pow_nonneg ht0.le z))
  have hdiag : Summable (fun n : ℕ => (a n * s ^ n) * ((n : ℝ) * t ^ n)) := by
    simpa only [Function.comp_def] using hprod.comp_injective
      (i := fun n : ℕ => (n, n)) (fun _ _ h => congrArg Prod.fst h)
  have hu : Summable (fun n : ℕ => ((a n * s ^ n) * ((n : ℝ) * t ^ n)) / r) :=
    hdiag.div_const r
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
      ‖(n : ℝ) * a n * y ^ (n - 1)‖ ≤ ((a n * s ^ n) * ((n : ℝ) * t ^ n)) / r := by
    intro n y hy
    have hyabs : |y| ≤ r := by
      exact abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    have hy0 : 0 ≤ |y| := abs_nonneg y
    have hmain : (n : ℝ) * a n * |y| ^ (n - 1) ≤
        ((a n * s ^ n) * ((n : ℝ) * t ^ n)) / r := by
      calc
        (n : ℝ) * a n * |y| ^ (n - 1) ≤ (n : ℝ) * a n * r ^ (n - 1) := by
          gcongr
          exact mul_nonneg (Nat.cast_nonneg n) (ha n)
        _ = ((a n * s ^ n) * ((n : ℝ) * t ^ n)) / r := by
          have htn : t ^ n = r ^ n / s ^ n := by
            exact div_pow r s n
          rw [htn]
          cases n with
          | zero => simp
          | succ n =>
            have hsn : s ^ (n + 1) = s ^ n * s := by rw [pow_succ]
            have hrn : r ^ (n + 1) = r ^ n * r := by rw [pow_succ]
            rw [hsn, hrn]
            simp only [Nat.add_sub_cancel]
            field_simp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (ha n), abs_pow]
    exact hmain
  have hg : ∀ (n : ℕ) (y : ℝ), HasDerivAt (fun z => a n * z ^ n)
      ((n : ℝ) * a n * y ^ (n - 1)) y := by
    intro n y
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_pow n y).const_mul (a n)
  have hbase : Summable (fun n => a n * (0 : ℝ) ^ n) := by
    convert (hF 0 le_rfl hR).summable using 1
  have hseries : HasDerivAt (fun z => ∑' n, a n * z ^ n)
      (∑' (n : ℕ), (n : ℝ) * a n * x ^ (n - 1)) x :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun (n : ℕ) (y : ℝ) _ => hg n y) hbound ⟨neg_lt_zero.mpr hr, hr⟩
      hbase ⟨by linarith, hxr⟩
  have heq : F =ᶠ[nhds x] (fun z => ∑' n, a n * z ^ n) := by
    filter_upwards [Ioo_mem_nhds hx hxR] with y hy
    exact (hF y hy.1.le hy.2).tsum_eq.symm
  have hseriesF : HasDerivAt F (∑' (n : ℕ), (n : ℝ) * a n * x ^ (n - 1)) x :=
    hseries.congr_of_eventuallyEq heq
  have hsum : Summable (fun (n : ℕ) => (n : ℝ) * a n * x ^ (n - 1)) :=
    Summable.of_norm_bounded hu (fun n => hbound n x ⟨by linarith, hxr⟩)
  convert hsum.hasSum using 1
  exact (hD x hx hxR).unique hseriesF

/-- Monotone passage of a differentiated nonnegative power series to its endpoint. -/
private lemma hasSum_deriv_endpoint {a : ℕ → ℝ} {D : ℝ → ℝ} {R L : ℝ}
    (hR : 0 < R) (ha : ∀ n, 0 ≤ a n)
    (hD : ∀ y, 0 < y → y < R →
      HasSum (fun (n : ℕ) => (n : ℝ) * a n * y ^ (n - 1)) (D y))
    (hcont : ContinuousWithinAt D (Set.Iio R) R) (hR' : D R = L) :
    HasSum (fun (n : ℕ) => (n : ℝ) * a n * R ^ (n - 1)) L := by
  let f : ℕ → ℝ := fun (n : ℕ) => (n : ℝ) * a n * R ^ (n - 1)
  have hnn : ∀ n, 0 ≤ f n := fun n => by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ha n)) (pow_nonneg hR.le _)
  have hpartial : ∀ N, ∑ n ∈ Finset.range N, f n ≤ L := by
    intro N
    have hlim : Tendsto (fun y => ∑ n ∈ Finset.range N,
        (n : ℝ) * a n * y ^ (n - 1)) (nhdsWithin R (Set.Iio R))
        (nhds (∑ n ∈ Finset.range N, f n)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      apply Continuous.tendsto
      exact continuous_finsetSum _ fun n _ =>
        (continuous_const.mul continuous_const).mul (continuous_pow (n - 1))
    have hFlim : Tendsto D (nhdsWithin R (Set.Iio R)) (nhds L) := by
      rw [← hR']
      exact hcont
    apply le_of_tendsto_of_tendsto hlim hFlim
    filter_upwards [Ioo_mem_nhdsLT hR] with y hy
    exact sum_le_hasSum (Finset.range N)
      (fun n _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ha n))
        (pow_nonneg hy.1.le _))
      (hD y hy.1 hy.2)
  have hsum : Summable f := summable_of_sum_range_le hnn hpartial
  have hle : ∑' n, f n ≤ L := Real.tsum_le_of_sum_range_le hnn hpartial
  have hge : L ≤ ∑' n, f n := by
    have hFlim : Tendsto D (nhdsWithin R (Set.Iio R)) (nhds L) := by
      rw [← hR']
      exact hcont
    apply le_of_tendsto hFlim
    filter_upwards [Ioo_mem_nhdsLT hR] with y hy
    rw [← (hD y hy.1 hy.2).tsum_eq]
    exact (hD y hy.1 hy.2).summable.tsum_le_tsum (fun n => by
      by_cases hn : n = 0
      · simp [hn, f]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hexp : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
        calc
          (n : ℝ) * a n * y ^ (n - 1) ≤ (n : ℝ) * a n * R ^ (n - 1) := by
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hy.1.le hy.2.le (n - 1))
              (mul_nonneg (Nat.cast_nonneg n) (ha n))
          _ = f n := rfl) hsum
  exact (le_antisymm hle hge) ▸ hsum.hasSum

private def krikunF (y : ℝ) : ℝ :=
  y / 2 + ((1 - 12 * y) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)

private def krikunD (y : ℝ) : ℝ :=
  1 / 2 - (3 / 4) * (1 - 12 * y) ^ (1 / 2 : ℝ) / Real.sqrt 3

private lemma hasDerivAt_krikunF {x : ℝ} (hx : x < 1 / 12) :
    HasDerivAt krikunF (krikunD x) x := by
  have hbase : 1 - 12 * x ≠ 0 := by linarith
  have hlinear : HasDerivAt (fun y : ℝ => 1 - 12 * y) (-12) x := by
    convert (hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 12) using 1
    · funext y
      simp
    · ring
  have hpow := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hbase)).comp x hlinear
  have hmain := (hpow.sub_const 1).div_const (24 * Real.sqrt 3)
  have hfull := (hasDerivAt_id x).div_const 2 |>.add hmain
  change HasDerivAt krikunF
    (1 / 2 + 3 / 2 * (1 - 12 * x) ^ (3 / 2 - 1) * -12 / (24 * Real.sqrt 3)) x at hfull
  convert hfull using 1
  dsimp only [krikunD]
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

private lemma continuous_krikunD : Continuous krikunD := by
  apply Continuous.sub continuous_const
  apply Continuous.div_const
  apply Continuous.mul continuous_const
  exact (Real.continuous_rpow_const (by norm_num)).comp
    (continuous_const.sub (continuous_const.mul continuous_id))

private lemma krikunD_endpoint : krikunD (1 / 12) = 1 / 2 := by
  norm_num [krikunD, Real.zero_rpow]

/-- The perimeter-weighted sum of the critical triangulation weights. -/
private lemma hasSum_nat_mul_q :
    HasSum (fun p : ℕ => (p : ℝ) * q p) (1 / 24) := by
  let A : ℕ → ℝ := fun p => (1 / 12 : ℝ) *
    (BGW.RandomMaps.criticalFillingPartition p).toReal
  let F : ℝ → ℝ := fun y => (1 / 12 : ℝ) * krikunF y
  let D : ℝ → ℝ := fun y => (1 / 12 : ℝ) * krikunD y
  have hA : ∀ p, 0 ≤ A p := fun p => mul_nonneg (by norm_num) (ENNReal.toReal_nonneg)
  have hF : ∀ y, 0 ≤ y → y < 1 / 12 →
      HasSum (fun p => A p * y ^ p) (F y) := by
    intro y hy hyR
    simpa only [A, F, krikunF, mul_assoc] using
      (BGW.RandomMaps.hasSum_criticalFillingPartition_mul_pow hy hyR.le).mul_left
        (1 / 12 : ℝ)
  have hD : ∀ x, 0 < x → x < 1 / 12 →
      HasSum (fun p : ℕ => (p : ℝ) * A p * x ^ (p - 1)) (D x) := by
    intro x hx hxR
    exact hasSum_deriv_of_nonneg (by norm_num) hA hF
      (fun y _ hy => (hasDerivAt_krikunF hy).const_mul (1 / 12 : ℝ)) x hx hxR
  have hcont : ContinuousWithinAt D (Set.Iio (1 / 12)) (1 / 12) :=
    (continuous_const.mul continuous_krikunD).continuousWithinAt
  have hvalue : D (1 / 12) = 1 / 24 := by
    dsimp only [D]
    rw [krikunD_endpoint]
    norm_num
  have hfull : HasSum (fun p : ℕ => (p : ℝ) * A p * (1 / 12 : ℝ) ^ (p - 1))
      (1 / 24) :=
    hasSum_deriv_endpoint (a := A) (D := D) (R := 1 / 12) (L := 1 / 24)
      (by norm_num) hA hD hcont hvalue
  have hq : HasSum (fun p : ℕ => (p : ℝ) * q p) (1 / 24) := by
    convert hfull using 1
    funext p
    cases p with
    | zero => simp
    | succ p =>
      simp only [Nat.add_sub_cancel, q_eq_krikun, A]
      rw [pow_succ]
      ring
  exact hq

/-- The shifted perimeter weights have sum `1/24`. -/
private lemma hasSum_shifted_q :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * q (j + 1)) (1 / 24) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_nat_mul_q
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- The black normalization constant, from the positive-perimeter endpoint identity. -/
private lemma hasSum_q_shift :
    HasSum (fun j : ℕ => q (j + 1)) ((Real.sqrt 3 - 1) * rc / 2) := by
  let e : ℕ ≃ {p : ℕ // 1 ≤ p} :=
    { toFun := fun n => ⟨n + 1, by omega⟩
      invFun := fun p => p.1 - 1
      left_inv := fun n => by dsimp
      right_inv := fun p => by apply Subtype.ext; dsimp; omega }
  have hend : HasSum (fun p : {p : ℕ // 1 ≤ p} => q p.1)
      ((Real.sqrt 3 - 1) * (BGW.RandomMaps.criticalExposureRadius : ℝ) / 2) := by
    convert BGW.RandomMaps.hasSum_criticalFillingPartition_endpoint using 1
    · funext p
      exact q_eq_krikun p.1
  have hshift : HasSum (fun j : ℕ => q (j + 1))
      ((Real.sqrt 3 - 1) * (BGW.RandomMaps.criticalExposureRadius : ℝ) / 2) := by
    simpa only [Function.comp_def, e, Equiv.coe_fn_mk] using e.hasSum_iff.mpr hend
  simpa [rc, BGW.RandomMaps.coe_criticalExposureRadius] using hshift

private lemma zbullet_eq : Zbullet = (Real.sqrt 3 - 1) * rc / 2 := by
  rw [Zbullet, hasSum_q_shift.tsum_eq]

private lemma sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  rw [show (432 : ℝ) = 12 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

private lemma rc_eq : rc = 1 / (12 * Real.sqrt 3) := by
  rw [rc, sqrt_432]

private lemma zbullet_pos : 0 < Zbullet := by
  rw [zbullet_eq]
  have hs : 1 < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr : 0 < rc := by dsimp [rc]; positivity
  positivity

private lemma xi_pos : 0 < xi (1 / 2) := by
  have hs : 1 < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [xi, gammaC]
  positivity

private lemma xi_lt_one : xi (1 / 2) < 1 := by
  have hs : 1 < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [xi, div_lt_one (by dsimp [gammaC]; positivity)]
  dsimp [gammaC]
  norm_num

private lemma xi_div_zbullet : xi (1 / 2) / Zbullet = 24 := by
  rw [zbullet_eq, xi, rc_eq]
  have hs : 1 < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  have hg : gammaC ≠ 0 := by dsimp [gammaC]; nlinarith
  have hden : gammaC + 2 * (1 / 2 : ℝ) = Real.sqrt 3 := by dsimp [gammaC]; ring
  rw [hden]
  field_simp [hs0, hg]
  dsimp [gammaC]
  ring

private lemma nuCrit_succ (n : ℕ) : nuCrit (n + 1) = 24 * q (n + 1) := by
  rw [nuCrit, nuJS]
  change xi (1 / 2) * muBlack n = 24 * q (n + 1)
  rw [muBlack]
  have hz : Zbullet ≠ 0 := zbullet_pos.ne'
  rw [← xi_div_zbullet]
  field_simp

private lemma nuCrit_nonneg (k : ℕ) : 0 ≤ nuCrit k := by
  cases k with
  | zero => exact sub_nonneg.mpr xi_lt_one.le
  | succ k =>
    rw [nuCrit_succ]
    exact mul_nonneg (by norm_num) (q_nonneg _)

private lemma hasSum_nuCrit : HasSum nuCrit 1 := by
  have hs := hasSum_q_shift.mul_left (xi (1 / 2) / Zbullet)
  have htail : HasSum (fun n : ℕ => nuCrit (n + 1)) (xi (1 / 2)) := by
    convert hs using 1
    · funext n
      simp only [nuCrit, nuJS, muBlack]
      ring
    · rw [← zbullet_eq]
      exact (div_mul_cancel₀ (xi (1 / 2)) zbullet_pos.ne').symm
  have hf := (hasSum_nat_add_iff (f := nuCrit) 1).mp htail
  simpa [nuCrit, nuJS, xi_pos.ne'] using hf

private lemma hasSum_mean_nuCrit : HasSum (fun k : ℕ => (k : ℝ) * nuCrit k) 1 := by
  have hscaled := hasSum_shifted_q.mul_left (xi (1 / 2) / Zbullet)
  have hshift : HasSum (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * nuCrit (j + 1)) 1 := by
    convert hscaled using 1
    · funext j
      simp only [Nat.cast_add, Nat.cast_one, nuCrit, nuJS, muBlack]
      ring
    · rw [xi_div_zbullet]
      norm_num
  have hfull : HasSum (fun i : ℕ => (i : ℝ) * nuCrit i) 1 := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa using hshift
  exact hfull

private lemma unshift_one_equivalent {f g : ℕ → ℝ}
    (h : IsEquivalent atTop (fun n => f (n + 1)) (fun n => g (n + 1))) :
    IsEquivalent atTop f g := by
  rw [isEquivalent_iff_exists_eq_mul] at h ⊢
  obtain ⟨φ, hφ, heq⟩ := h
  refine ⟨fun n => φ (n - 1), ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    simpa using hφ
  · obtain ⟨N, hN⟩ := eventually_atTop.1 heq
    filter_upwards [eventually_ge_atTop (N + 1)] with k hk
    have hk1 : k - 1 + 1 = k := by omega
    simpa only [hk1, Pi.mul_apply] using hN (k - 1) (by omega)

private lemma nuCrit_tail_equivalent :
    IsEquivalent atTop nuCrit
      (fun k : ℕ => Real.sqrt 3 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-5 / 2 : ℝ)) := by
  apply unshift_one_equivalent
  have h := q_tail_equivalent.comp_tendsto (tendsto_add_atTop_nat 1)
  have hc : IsEquivalent atTop (fun _ : ℕ => (24 : ℝ)) (fun _ : ℕ => (24 : ℝ)) :=
    IsEquivalent.refl
  have hs := hc.smul h
  have hl : (fun n : ℕ => (24 : ℝ) • q (n + 1)) =ᶠ[atTop]
      (fun n : ℕ => nuCrit (n + 1)) := by
    filter_upwards with n
    simp only [smul_eq_mul, nuCrit_succ]
  have hr : (fun n : ℕ => (24 : ℝ) •
      (Real.sqrt 3 / (96 * Real.sqrt Real.pi) *
        ((n + 1 : ℕ) : ℝ) ^ (-5 / 2 : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => Real.sqrt 3 / (4 * Real.sqrt Real.pi) *
        ((n + 1 : ℕ) : ℝ) ^ (-5 / 2 : ℝ)) := by
    filter_upwards with n
    simp only [smul_eq_mul]
    ring
  exact (hs.congr_left hl).congr_right hr

private lemma Cp_eq_centralBinom (p : ℕ) :
    Cp p = (3 : ℝ) ^ ((p : ℤ) - 2) * p * (Nat.centralBinom p : ℝ) /
      (4 * Real.sqrt (2 * Real.pi)) := by
  rw [Cp, Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.cast_choose ℝ (show p ≤ 2 * p by omega)]
  have hsub : 2 * p - p = p := by omega
  rw [hsub]
  ring

open BGW.Multitype.TwoType

/-- `(4/9)√(6/π) = 4 · 2√3/(9√(2π))`. -/
private lemma const_phi :
    4 / 9 * Real.sqrt (6 / Real.pi) =
      4 * (2 * Real.sqrt 3 / (9 * Real.sqrt (2 * Real.pi))) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [mul_pow, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 6 / Real.pi by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  ring

/-- Explicit form of `φ`: for `k ≥ 2`, `φ(k − 1) = (2√3/(9√(2π))) k (2k − 1)(2k − 3)`; the central
binomial coefficients of `C_k` and of `q_k` cancel. -/
private lemma degreeShift_phi_eq (n : ℕ) :
    degreeShift phi (n + 2) =
      2 * Real.sqrt 3 / (9 * Real.sqrt (2 * Real.pi)) *
        (((n : ℝ) + 2) * (2 * ((n : ℝ) + 2) - 1) * (2 * ((n : ℝ) + 2) - 3)) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, degreeShift_succ, phi]
  show Cp (n + 2) / ((12 : ℝ) ^ (n + 2) * q (n + 2)) = _
  rw [Cp_eq_centralBinom, q_eq_centralBinom]
  have h3 : (3 : ℝ) ^ (((n + 2 : ℕ) : ℤ) - 2) = 3 ^ n := by
    rw [show (((n + 2 : ℕ) : ℤ) - 2) = (n : ℤ) by omega, zpow_natCast]
  have h12 : (12 : ℝ) ^ (n + 2) = 3 ^ n * 4 ^ (n + 2) * 9 := by
    rw [show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]
    ring
  rw [h3, h12]
  have hcb : (Nat.centralBinom (n + 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos _).ne'
  generalize (Nat.centralBinom (n + 2) : ℝ) = B at hcb ⊢
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd1 : 2 * ((n : ℝ) + 2) - 1 ≠ 0 :=
    (show (0 : ℝ) < 2 * ((n : ℝ) + 2) - 1 by linarith).ne'
  have hd2 : 2 * ((n : ℝ) + 2) - 3 ≠ 0 :=
    (show (0 : ℝ) < 2 * ((n : ℝ) + 2) - 3 by linarith).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs2π : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  ring

/-- `φ(k − 1) ∼ (4/9)√(6/π) k³`. -/
private lemma degreeShift_phi_equivalent :
    IsEquivalent atTop (degreeShift phi)
      (fun k : ℕ => 4 / 9 * Real.sqrt (6 / Real.pi) * (k : ℝ) ^ (3 : ℝ)) := by
  have h1 := affine_add_const_equivalent 2 (-1) two_pos
  have h2 := affine_add_const_equivalent 2 (-3) two_pos
  have hc : IsEquivalent atTop (fun _ : ℕ => 2 * Real.sqrt 3 / (9 * Real.sqrt (2 * Real.pi)))
      (fun _ : ℕ => 2 * Real.sqrt 3 / (9 * Real.sqrt (2 * Real.pi))) := IsEquivalent.refl
  have hid : IsEquivalent atTop (fun k : ℕ => (k : ℝ)) (fun k : ℕ => (k : ℝ)) :=
    IsEquivalent.refl
  refine ((hc.mul ((hid.mul h1).mul h2)).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    simp only [Pi.mul_apply]
    rw [degreeShift_phi_eq]
    push_cast
    ring
  · filter_upwards with k
    simp only [Pi.mul_apply]
    have hk3 : (k : ℝ) ^ (3 : ℝ) = (k : ℝ) ^ 3 := by
      exact_mod_cast Real.rpow_natCast (k : ℝ) 3
    rw [hk3, const_phi]
    ring

private def blackVertexNodeEquiv (ts : List PlaneTree) :
    BlackVertex (PlaneTree.node ts) ≃ Σ i : Fin ts.length, WhiteVertex ts[i.1] where
  toFun b := by
    match hb : b.1.1 with
    | [] => exact False.elim (by
        have ho := b.2
        rw [hb] at ho
        exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) ho)
    | i :: u =>
      have hs := b.1.2
      rw [hb, PlaneTree.IsVertex, PlaneTree.fringe?_node_cons] at hs
      have hi : i < ts.length := by
        by_contra hi
        have hs' := hs
        have hget : ts[i]? = none := List.getElem?_eq_none_iff.mpr (le_of_not_gt hi)
        rw [hget] at hs'
        simp at hs'
      let s := ts[i]
      have hu : s.IsVertex u := by
        simpa only [PlaneTree.IsVertex, List.getElem?_eq_getElem hi, Option.bind_some, s] using hs
      have he : Even u.length := by
        have ho := b.2
        rw [hb] at ho
        obtain ⟨k, hk⟩ := ho
        simp only [List.length_cons] at hk
        exact ⟨k, by omega⟩
      exact ⟨⟨i, hi⟩, ⟨⟨u, hu⟩, he⟩⟩
  invFun x :=
    let i := x.1
    let u := x.2
    ⟨⟨i.1 :: u.1.1, by
        obtain ⟨s, hs⟩ := u.1.2
        refine ⟨s, ?_⟩
        simp only [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem i.isLt,
          Option.bind_some]
        exact hs⟩, by
        obtain ⟨k, hk⟩ := u.2
        simp only [List.length_cons]
        exact ⟨k, by omega⟩⟩
  left_inv := by
    rintro ⟨⟨v, hv⟩, ho⟩
    cases v with
    | nil => exact False.elim ((Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) ho)
    | cons i u => rfl
  right_inv := by
    rintro ⟨i, ⟨⟨u, hu⟩, he⟩⟩
    rfl

private def whiteVertexNodeEquiv (ts : List PlaneTree) :
    WhiteVertex (PlaneTree.node ts) ≃ Option (Σ i : Fin ts.length, BlackVertex ts[i.1]) where
  toFun w := by
    match hw : w.1.1 with
    | [] => exact none
    | i :: u =>
      have hs := w.1.2
      rw [hw, PlaneTree.IsVertex, PlaneTree.fringe?_node_cons] at hs
      have hi : i < ts.length := by
        by_contra hi
        have hs' := hs
        have hget : ts[i]? = none := List.getElem?_eq_none_iff.mpr (le_of_not_gt hi)
        rw [hget] at hs'
        simp at hs'
      let s := ts[i]
      have hu : s.IsVertex u := by
        simpa only [PlaneTree.IsVertex, List.getElem?_eq_getElem hi, Option.bind_some, s] using hs
      have ho : Odd u.length := by
        have he := w.2
        rw [hw] at he
        obtain ⟨k, hk⟩ := he
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      exact some ⟨⟨i, hi⟩, ⟨⟨u, hu⟩, ho⟩⟩
  invFun x :=
    match x with
    | none => ⟨⟨[], ⟨PlaneTree.node ts, rfl⟩⟩, ⟨0, rfl⟩⟩
    | some y =>
      let i := y.1
      let u := y.2
      ⟨⟨i.1 :: u.1.1, by
          obtain ⟨s, hs⟩ := u.1.2
          refine ⟨s, ?_⟩
          simp only [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem i.isLt,
            Option.bind_some]
          exact hs⟩, by
          obtain ⟨k, hk⟩ := u.2
          simp only [List.length_cons]
          exact ⟨k + 1, by omega⟩⟩
  left_inv := by
    rintro ⟨⟨v, hv⟩, he⟩
    cases v <;> rfl
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some y =>
      obtain ⟨i, ⟨⟨u, hu⟩, ho⟩⟩ := y
      rfl

private theorem fin_sum_eq_list_sum (ts : List PlaneTree) (f : PlaneTree → ℝ) :
    (∑ i : Fin ts.length, f ts[i.1]) = (ts.map f).sum := by
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]

private theorem sum_map_flatten_map (ts : List PlaneTree) (g : PlaneTree → List ℕ)
    (f : ℕ → ℝ) :
    (((ts.map g).flatten).map f).sum = (ts.map fun t => ((g t).map f).sum).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
      List.sum_cons, ih]

/-- Sums over white and black vertices are sums over the even and odd degree lists. -/
private theorem vertexSums_eq_parityDegrees (f : ℕ → ℝ) (t : PlaneTree) :
    (∑ᶠ w : WhiteVertex t, f (childCount t w.1.1)) = ((parityDegrees t).1.map f).sum ∧
      (∑ᶠ b : BlackVertex t, f (childCount t b.1.1)) = ((parityDegrees t).2.map f).sum := by
  induction t with
  | node ts ih =>
    let _ : Finite (WhiteVertex (PlaneTree.node ts)) :=
      Finite.of_injective (fun w : WhiteVertex (PlaneTree.node ts) => w.1) Subtype.val_injective
    let _ : Finite (BlackVertex (PlaneTree.node ts)) :=
      Finite.of_injective (fun b : BlackVertex (PlaneTree.node ts) => b.1) Subtype.val_injective
    let _ := Fintype.ofFinite (WhiteVertex (PlaneTree.node ts))
    let _ := Fintype.ofFinite (BlackVertex (PlaneTree.node ts))
    let _ : ∀ i : Fin ts.length, Finite (WhiteVertex ts[i.1]) := fun i =>
      Finite.of_injective (fun w : WhiteVertex ts[i.1] => w.1) Subtype.val_injective
    let _ : ∀ i : Fin ts.length, Finite (BlackVertex ts[i.1]) := fun i =>
      Finite.of_injective (fun b : BlackVertex ts[i.1] => b.1) Subtype.val_injective
    let _ : ∀ i : Fin ts.length, Fintype (WhiteVertex ts[i.1]) := fun i => Fintype.ofFinite _
    let _ : ∀ i : Fin ts.length, Fintype (BlackVertex ts[i.1]) := fun i => Fintype.ofFinite _
    have hW :
        (∑ᶠ w : WhiteVertex (PlaneTree.node ts), f (childCount (PlaneTree.node ts) w.1.1)) =
          f ts.length + ∑ i : Fin ts.length,
            ∑ᶠ b : BlackVertex ts[i.1], f (childCount ts[i.1] b.1.1) := by
      calc
        (∑ᶠ w : WhiteVertex (PlaneTree.node ts), f (childCount (PlaneTree.node ts) w.1.1)) =
            ∑ᶠ x : Option (Σ i : Fin ts.length, BlackVertex ts[i.1]),
              f (childCount (PlaneTree.node ts) ((whiteVertexNodeEquiv ts).symm x).1.1) :=
          (finsum_comp_equiv (whiteVertexNodeEquiv ts).symm).symm
        _ = f ts.length + ∑ᶠ x : Σ i : Fin ts.length, BlackVertex ts[i.1],
              f (childCount (PlaneTree.node ts) (x.1.1 :: x.2.1.1)) := by
          rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_option]
          simp [whiteVertexNodeEquiv, childCount, PlaneTree.fringe?]
        _ = f ts.length + ∑ i : Fin ts.length,
              ∑ᶠ b : BlackVertex ts[i.1], f (childCount ts[i.1] b.1.1) := by
          congr 1
          rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
          apply Finset.sum_congr rfl
          intro i _
          rw [finsum_eq_sum_of_fintype]
          apply Finset.sum_congr rfl
          intro b _
          change f (childCount (PlaneTree.node ts) (i.1 :: b.1.1)) = f (childCount ts[i.1] b.1.1)
          simp [childCount, PlaneTree.fringe?]
    have hB :
        (∑ᶠ b : BlackVertex (PlaneTree.node ts), f (childCount (PlaneTree.node ts) b.1.1)) =
          ∑ i : Fin ts.length,
            ∑ᶠ w : WhiteVertex ts[i.1], f (childCount ts[i.1] w.1.1) := by
      calc
        (∑ᶠ b : BlackVertex (PlaneTree.node ts), f (childCount (PlaneTree.node ts) b.1.1)) =
            ∑ᶠ x : Σ i : Fin ts.length, WhiteVertex ts[i.1],
              f (childCount (PlaneTree.node ts) ((blackVertexNodeEquiv ts).symm x).1.1) :=
          (finsum_comp_equiv (blackVertexNodeEquiv ts).symm).symm
        _ = ∑ i : Fin ts.length,
              ∑ᶠ w : WhiteVertex ts[i.1], f (childCount ts[i.1] w.1.1) := by
          rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
          apply Finset.sum_congr rfl
          intro i _
          rw [finsum_eq_sum_of_fintype]
          apply Finset.sum_congr rfl
          intro w _
          change f (childCount (PlaneTree.node ts) (i.1 :: w.1.1)) = f (childCount ts[i.1] w.1.1)
          simp [childCount, PlaneTree.fringe?]
    simp only [parityDegrees_node]
    refine ⟨?_, ?_⟩
    · rw [hW, List.map_cons, List.sum_cons, sum_map_flatten_map, ← fin_sum_eq_list_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (ih ts[i.1] (List.get_mem ts i)).2
    · rw [hB, sum_map_flatten_map, ← fin_sum_eq_list_sum]
      exact Finset.sum_congr rfl fun i _ => (ih ts[i.1] (List.get_mem ts i)).1

private def jsSizeEquiv (n : ℕ) : {t : PlaneTree // t.size = n} ≃ {t : PlaneTree // t.size = n} where
  toFun t := ⟨jsBijection t.1, by
    change (jsCollapseEven t.1).size = n
    rw [size_jsCollapseEven, t.2]⟩
  invFun t := ⟨jsBijection.symm t.1, by
    change (jsExpandEven t.1).size = n
    rw [size_jsExpandEven, t.2]⟩
  left_inv t := by apply Subtype.ext; exact jsBijection.symm_apply_apply t.1
  right_inv t := by apply Subtype.ext; exact jsBijection.apply_symm_apply t.1

private lemma muBlack_nonneg (k : ℕ) : 0 ≤ muBlack k :=
  div_nonneg (q_nonneg _) zbullet_pos.le

private lemma hasSum_muBlack' : HasSum muBlack 1 := by
  have hs := hasSum_q_shift.div_const Zbullet
  rw [← zbullet_eq, div_self zbullet_pos.ne'] at hs
  exact hs

private lemma twoType_weight (τ : PlaneTree) :
    twoTypeGW (muWhite (1 / 2)) muBlack (jsBijection.symm τ) = gwWeight nuCrit τ := by
  exact Proofs.Proposition3_6.main xi_pos xi_lt_one muBlack muBlack_nonneg hasSum_muBlack' τ

private lemma twoType_size_sum (n : ℕ) :
    ∑' t : {t : PlaneTree // t.size = n}, twoTypeGW (muWhite (1 / 2)) muBlack t.1 =
      gwSizeProb nuCrit n := by
  calc ∑' t : {t : PlaneTree // t.size = n}, twoTypeGW (muWhite (1 / 2)) muBlack t.1
      = ∑' t : {t : PlaneTree // t.size = n},
          twoTypeGW (muWhite (1 / 2)) muBlack ((jsSizeEquiv n).symm t).1 :=
        ((jsSizeEquiv n).symm.tsum_eq
          (fun t : {t : PlaneTree // t.size = n} =>
            twoTypeGW (muWhite (1 / 2)) muBlack t.1)).symm
    _ = gwSizeProb nuCrit n := tsum_congr fun t => twoType_weight t.1

private theorem degrees_eq_childCount (t : PlaneTree) :
    t.degrees = t.vertices.map (childCount t) := by
  have h := congrArg (List.map fun d : Option ℕ => d.getD 0)
    (PlaneTree.map_fringe?_vertices_rootDegree t).symm
  change t.degrees = t.vertices.map
    (fun u => ((t.fringe? u).map PlaneTree.rootDegree).getD 0)
  simpa [List.map_map, Function.comp_def] using h

private theorem sum_vertex_eq_listDegrees (F : ℕ → ℝ) (t : PlaneTree) :
    (∑ u : t.Vertex, F (childCount t u.1)) = (t.degrees.map F).sum := by
  classical
  rw [degrees_eq_childCount, List.map_map, ← List.sum_toFinset _ (PlaneTree.nodup_vertices t)]
  symm
  exact Finset.sum_subtype _ (fun a => by rw [List.mem_toFinset, PlaneTree.mem_vertices_iff]) _

private lemma twoType_additive_sum (n : ℕ) :
    (∑' t : {t : PlaneTree // t.size = n}, twoTypeGW (muWhite (1 / 2)) muBlack t.1 *
      ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1)) =
      gwAdditive nuCrit (degreeShift phi) n := by
  calc (∑' t : {t : PlaneTree // t.size = n}, twoTypeGW (muWhite (1 / 2)) muBlack t.1 *
        ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1))
      = ∑' t : {t : PlaneTree // t.size = n},
          twoTypeGW (muWhite (1 / 2)) muBlack ((jsSizeEquiv n).symm t).1 *
            ∑ᶠ u : BlackVertex ((jsSizeEquiv n).symm t).1,
              phi (childCount ((jsSizeEquiv n).symm t).1 u.1.1) :=
        ((jsSizeEquiv n).symm.tsum_eq
          (fun t : {t : PlaneTree // t.size = n} =>
            twoTypeGW (muWhite (1 / 2)) muBlack t.1 *
              ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1))).symm
    _ = ∑' t : {t : PlaneTree // t.size = n},
          gwWeight nuCrit t.1 * ∑ u : t.1.Vertex, degreeShift phi (childCount t.1 u.1) := by
      apply tsum_congr
      intro t
      change twoTypeGW (muWhite (1 / 2)) muBlack (jsBijection.symm t.1) *
          ∑ᶠ u : BlackVertex (jsBijection.symm t.1),
            phi (childCount (jsBijection.symm t.1) u.1.1) =
        gwWeight nuCrit t.1 * ∑ u : t.1.Vertex, degreeShift phi (childCount t.1 u.1)
      rw [twoType_weight, (vertexSums_eq_parityDegrees phi (jsBijection.symm t.1)).2,
        sum_vertex_eq_listDegrees]
      congr 1
      exact sum_map_parityDegrees_jsExpandEven phi t.1
    _ = gwAdditive nuCrit (degreeShift phi) n := rfl

private lemma phi_nonneg (k : ℕ) : 0 ≤ phi k := by
  have hc : 0 ≤ Cp (k + 1) := by
    rw [Cp_eq_centralBinom]
    positivity
  exact div_nonneg hc (mul_nonneg (pow_nonneg (by norm_num) _) (q_nonneg _))

private lemma degreeShift_phi_nonneg (k : ℕ) : 0 ≤ degreeShift phi k := by
  cases k with
  | zero => simp
  | succ k => rw [degreeShift_succ]; exact phi_nonneg k

/-! ### The constants at `α = 3/2`, `β = 3` -/

private lemma gamma_neg_three_halves : Real.Gamma (-(3 / 2)) = 4 * Real.sqrt Real.pi / 3 := by
  have h1 := Real.Gamma_add_one (show (-(3 / 2) : ℝ) ≠ 0 by norm_num)
  have h2 := Real.Gamma_add_one (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
  rw [show (-(3 / 2) : ℝ) + 1 = -1 / 2 by norm_num] at h1
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h2
  linarith

private lemma gamma_neg_two_thirds_neg : Real.Gamma (-2 / 3) < 0 := by
  have h := Real.Gamma_add_one (show (-2 / 3 : ℝ) ≠ 0 by norm_num)
  have hp : 0 < Real.Gamma (-2 / 3 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  linarith

/-- `Γ(−3/2) C = 1/√3` for `C = √3/(4√π)`. -/
private lemma gammaC_const :
    Real.Gamma (-(3 / 2)) * (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) = (Real.sqrt 3)⁻¹ := by
  have hsπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [gamma_neg_three_halves]
  apply eq_inv_of_mul_eq_one_left
  calc 4 * Real.sqrt Real.pi / 3 * (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) * Real.sqrt 3
      = Real.sqrt 3 * Real.sqrt 3 / 3 * (Real.sqrt Real.pi / Real.sqrt Real.pi) := by ring
    _ = 1 := by
      rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), div_self hsπ]
      norm_num

/-- The norming constant `D = (Γ(−3/2) C)^{2/3} = 3^{−1/3}`. -/
private lemma norming_constant :
    (Real.Gamma (-(3 / 2)) * (Real.sqrt 3 / (4 * Real.sqrt Real.pi))) ^ (1 / (3 / 2) : ℝ) =
      ((3 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
  have h : Real.sqrt 3 ^ (1 / (3 / 2) : ℝ) = (3 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [gammaC_const, Real.inv_rpow (Real.sqrt_nonneg 3), h]

private lemma Dpow_half :
    ((3 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ^ (1 / 2 : ℝ) = ((3 : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
  rw [Real.inv_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma rpow_neg_sixth : (3 : ℝ) ^ (-1 / 6 : ℝ) = ((3 : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
  rw [show (-1 / 6 : ℝ) = -(1 / 6) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]

/-- `M = Γ(3/2)/((3/2) Γ(4/3)) = 3√π/(2|Γ(−2/3)|)`. -/
private lemma second_M :
    Real.Gamma (1 + 1 / 2) / (3 / 2 * Real.Gamma (1 + 1 / 2 / (3 / 2))) =
      3 * Real.sqrt Real.pi / (2 * |Real.Gamma (-2 / 3)|) := by
  have hneg := gamma_neg_two_thirds_neg
  have hG32 : Real.Gamma (1 + 1 / 2) = Real.sqrt Real.pi / 2 := by
    rw [add_comm, Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hG43 : Real.Gamma (1 + 1 / 2 / (3 / 2)) = -(2 / 9) * Real.Gamma (-2 / 3) := by
    rw [show (1 + 1 / 2 / (3 / 2) : ℝ) = -2 / 3 + 1 + 1 by norm_num,
      Real.Gamma_add_one (show (-2 / 3 + 1 : ℝ) ≠ 0 by norm_num),
      Real.Gamma_add_one (show (-2 / 3 : ℝ) ≠ 0 by norm_num)]
    ring
  have hb : (3 / 2 : ℝ) * (-(2 / 9) * Real.Gamma (-2 / 3)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hneg.ne)
  have hd : (2 : ℝ) * -Real.Gamma (-2 / 3) ≠ 0 :=
    mul_ne_zero two_ne_zero (neg_ne_zero.mpr hneg.ne)
  rw [hG32, hG43, abs_of_neg hneg, div_eq_div_iff hb hd]
  ring

/-- `κ C M = 1/(√(2π) |Γ(−2/3)|)`. -/
private lemma final_constant :
    4 / 9 * Real.sqrt (6 / Real.pi) * (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) *
        (3 * Real.sqrt Real.pi / (2 * |Real.Gamma (-2 / 3)|)) =
      1 / (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hG : 0 < |Real.Gamma (-2 / 3)| := abs_pos.mpr gamma_neg_two_thirds_neg.ne
  have hG' : |Real.Gamma (-2 / 3)| ≠ 0 := hG.ne'
  have hπ' : Real.pi ≠ 0 := hπ.ne'
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt hπ.le,
    Real.sq_sqrt (show (0 : ℝ) ≤ 6 / Real.pi by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  field_simp
  ring

/-- **Corollary 6.7** (second estimate corrected): Proposition 3.6 transports the two-type
quantities to `GW_ν`, and Proposition 6.3 applies with `α = 3/2`, `β = 3`, `C = √3/(4√π)`,
`κ = (4/9)√(6/π)`. -/
theorem main :
    (∀ n : ℕ, ∑' t : {t : PlaneTree // t.size = n}, twoTypeGW (muWhite (1 / 2)) muBlack t.1 =
        gwSizeProb nuCrit n) ∧
      IsEquivalent atTop (gwSizeProb nuCrit)
        (fun n : ℕ => (3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3)| * (n : ℝ) ^ (-5 / 3 : ℝ)) ∧
      IsEquivalent atTop
        (fun n : ℕ => ∑' t : {t : PlaneTree // t.size = n},
          twoTypeGW (muWhite (1 / 2)) muBlack t.1 * ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1))
        (fun n : ℕ => (3 : ℝ) ^ (-1 / 6 : ℝ) / (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|) *
          (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have htail : IsEquivalent atTop nuCrit
      (fun k : ℕ => Real.sqrt 3 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-1 - 3 / 2 : ℝ)) := by
    rw [show (-1 - 3 / 2 : ℝ) = -5 / 2 by norm_num]
    exact nuCrit_tail_equivalent
  obtain ⟨h1, -, h3⟩ := Proofs.Proposition6_3.main (α := (3 / 2 : ℝ)) (β := 3)
    (C := Real.sqrt 3 / (4 * Real.sqrt Real.pi))
    (κ := 4 / 9 * Real.sqrt (6 / Real.pi)) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) nuCrit nuCrit_nonneg hasSum_nuCrit hasSum_mean_nuCrit
    htail (degreeShift phi) degreeShift_phi_nonneg degreeShift_phi_equivalent
    (Proofs.Theorem6_4.main (by norm_num) (by norm_num) (by positivity) nuCrit nuCrit_nonneg
      hasSum_nuCrit htail)
    (Proofs.Lemma6_5.main nuCrit)
    (Proofs.Lemma6_1.stableDensity_zero_eq_inv_abs_gamma (by norm_num) (by norm_num))
    (fun b hb => Proofs.Lemma6_2.integral_rpow_mul_stableDensity_neg (by norm_num) (by norm_num) hb)
  refine ⟨twoType_size_sum, h1.congr_right ?_, (h3.congr_left ?_).congr_right ?_⟩
  · filter_upwards with n
    rw [norming_constant, show (-1 / (3 / 2) : ℝ) = -2 / 3 by norm_num,
      show (-1 - 1 / (3 / 2) : ℝ) = -5 / 3 by norm_num]
    simp only [one_div, mul_inv, inv_inv]
    ring
  · filter_upwards with n
    exact (twoType_additive_sum n).symm
  · filter_upwards with n
    rw [norming_constant, show (3 - 3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, second_M, Dpow_half,
      show (1 / 2 / (3 / 2) : ℝ) = 1 / 3 by norm_num, rpow_neg_sixth]
    calc _ = (4 / 9 * Real.sqrt (6 / Real.pi) * (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) *
          (3 * Real.sqrt Real.pi / (2 * |Real.Gamma (-2 / 3)|))) *
          ((3 : ℝ) ^ (1 / 6 : ℝ))⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ) := by ring
      _ = _ := by rw [final_constant]; ring

end PercolationLooptrees.Proofs.Corollary6_7
