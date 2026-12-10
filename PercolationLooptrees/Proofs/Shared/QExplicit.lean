module

public import PercolationLooptrees.Defs.ScalingLimits
public import BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Explicit coefficients and tails for the critical perimeter distribution (EN-2 and EN-3)
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter Topology Asymptotics
open scoped ENNReal NNReal Nat

namespace PercolationLooptrees.Proofs.QExplicit

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := by positivity

private lemma sqrt_three_gt_one : 1 < Real.sqrt 3 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  calc
    Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
    _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
    _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]

private lemma rc_eq : rc = 1 / (12 * Real.sqrt 3) := by rw [rc, sqrt_432]

private lemma q_eq_critical (k : ℕ) :
    q k = (criticalFillingPartition k).toReal * (1 / 12 : ℝ) ^ k := by
  rw [q, criticalFillingPartition_eq_tsum_count, ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.coe_toReal, coe_criticalExposureRadius]
    simp only [simpleBoundaryTriangulationCount_def, rc, one_div]
    exact mul_comm _ _
  · intro n
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))

private lemma q_zero : q 0 = 0 := by
  rw [q_eq_critical, criticalFillingPartition_zero]
  simp

private lemma q_nonneg (k : ℕ) : 0 ≤ q k := by
  rw [q_eq_critical]
  positivity

private lemma hasSum_q (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun k : ℕ => q k * z ^ k)
      (z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) := by
  have h := hasSum_criticalFillingPartition_mul_pow (y := z / 12)
    (by positivity) (by linarith)
  convert h using 1
  · ext k
    rw [q_eq_critical]
    simp only [div_pow, one_pow]
    ring
  · ring_nf

theorem w_one_one : w 1 1 = 1 := by
  rw [w]
  exact (simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient 1 1).trans (by
    norm_num [krikunSimpleBoundaryCoefficient_def, Nat.doubleFactorial, Nat.choose])

theorem w_zero_two : w 0 2 = 1 := by
  rw [w, ← simpleBoundaryTriangulationCount_def]
  exact simpleBoundaryTriangulationCount_zero_two

theorem w_zero_one : w 0 1 = 0 := by
  rw [w]
  exact (simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient 0 1).trans (by
    norm_num [krikunSimpleBoundaryCoefficient_def])

private def qSum (z : ℝ) : ℝ := ∑' k : ℕ, q k * z ^ k

private def qClosed (z : ℝ) : ℝ :=
  z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)

private def qFormalSeries : FormalMultilinearSeries ℝ ℝ ℝ := .ofScalars ℝ q

private lemma summable_q_mul_pow {z : ℝ} (hz : |z| ≤ 1) : Summable (fun k : ℕ => q k * z ^ k) := by
  have h := (hasSum_q |z| (abs_nonneg z) hz).summable
  apply h.of_norm_bounded
  intro k
  simp [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (q_nonneg k)]

private lemma qSum_hasSum {z : ℝ} (hz : z ∈ Metric.eball 0 (1 : ℝ≥0∞)) :
    HasSum (fun k : ℕ => q k * z ^ k) (qSum z) := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right] at hz
  exact (summable_q_mul_pow (ENNReal.ofReal_lt_one.mp (by simpa [Real.norm_eq_abs] using hz)).le).hasSum

private lemma qPowerSeries : HasFPowerSeriesOnBall qSum qFormalSeries 0 1 := by
  have hsumR : Summable (fun n : ℕ => ‖qFormalSeries n‖ * (1 : ℝ) ^ n) := by
    simpa [qFormalSeries, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
      abs_of_nonneg (q_nonneg _)] using (hasSum_q 1 (by norm_num) (by norm_num)).summable
  refine ⟨qFormalSeries.le_radius_of_summable_norm hsumR, zero_lt_one, ?_⟩
  intro z hz
  simpa [qSum, qFormalSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, mul_comm] using qSum_hasSum hz

private lemma qClosed_analytic : AnalyticOnNhd ℝ qClosed (Metric.eball 0 (1 : ℝ≥0∞)) := by
  let u : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ (-1)
  have hbase : HasFPowerSeriesOnBall (fun x : ℝ => (1 + x) ^ (3 / 2 : ℝ))
      (binomialSeries ℝ (3 / 2 : ℝ)) (u 0) 1 := by
    simpa [u] using Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (3 / 2 : ℝ))
  have hcomp := hbase.compContinuousLinearMap (u := u)
  have hu : ‖u‖ₑ = 1 := by simp [u, enorm_eq_nnnorm]
  have hcompR := hcomp.mono (zero_lt_one : (0 : ℝ≥0∞) < 1) (by simp [hu])
  have hpow : AnalyticOnNhd ℝ (fun z : ℝ => (1 - z) ^ (3 / 2 : ℝ))
      (Metric.eball 0 (1 : ℝ≥0∞)) := by
    intro z hz
    simpa [u, Function.comp_def, sub_eq_add_neg] using hcompR.analyticAt_of_mem hz
  intro z hz
  exact analyticAt_id.div_const.add (((hpow z hz).sub analyticAt_const).div_const)

private lemma qSum_eq_closed {z : ℝ} (hz : z ∈ Metric.eball 0 (1 : ℝ≥0∞)) : qSum z = qClosed z := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℝ), qSum z = qClosed z := by
    have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), qSum z = qClosed z := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz'
      have hz : |z| < 1 := by simpa [abs_of_pos hz'.1] using hz'.2
      apply (qSum_hasSum (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right,
          ENNReal.ofReal_lt_one]
        simpa [Real.norm_eq_abs] using hz)).unique
      simpa [qClosed] using hasSum_q z hz'.1.le hz'.2.le
    exact hev.frequently.filter_mono (nhdsGT_le_nhdsNE 0)
  exact qPowerSeries.analyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    qClosed_analytic Metric.isPreconnected_eball (z₀ := 0) (by simp) hfreq hz

private def qExplicitSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  (1 / 24 : ℝ) • (ContinuousLinearMap.id ℝ ℝ).fpowerSeries 0 +
    (1 / (24 * Real.sqrt 3) : ℝ) •
      ((binomialSeries ℝ (3 / 2 : ℝ)).compContinuousLinearMap
          (-ContinuousLinearMap.id ℝ ℝ) - constFormalMultilinearSeries ℝ ℝ 1)

private lemma qClosed_hasExplicitSeries :
    HasFPowerSeriesAt qClosed qExplicitSeries 0 := by
  have hbase : HasFPowerSeriesOnBall (fun x : ℝ => (1 + x) ^ (3 / 2 : ℝ))
      (binomialSeries ℝ (3 / 2 : ℝ)) ((-ContinuousLinearMap.id ℝ ℝ) 0) 1 := by
    simpa using Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (3 / 2 : ℝ))
  have hcomp := hbase.compContinuousLinearMap
    (u := -ContinuousLinearMap.id ℝ ℝ)
  let u : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hu : ‖u‖ₑ = 1 := by simp [u, enorm_eq_nnnorm]
  have hr : (1 : ℝ≥0∞) ≤ 1 / ‖u‖ₑ := by rw [hu]; simp
  have hcompR := hcomp.mono zero_lt_one hr
  have hbin : HasFPowerSeriesAt (fun z : ℝ => (1 - z) ^ (3 / 2 : ℝ))
      ((binomialSeries ℝ (3 / 2 : ℝ)).compContinuousLinearMap
        (-ContinuousLinearMap.id ℝ ℝ)) 0 := by
    simpa [Function.comp_def, sub_eq_add_neg] using hcompR.hasFPowerSeriesAt
  have hlin := (ContinuousLinearMap.id ℝ ℝ).hasFPowerSeriesAt 0
  have h := hlin.const_smul (c := (1 / 24 : ℝ)) |>.add
    ((hbin.sub (hasFPowerSeriesAt_const (c := (1 : ℝ)))).const_smul
      (c := (1 / (24 * Real.sqrt 3) : ℝ)))
  simp only [qExplicitSeries]
  convert h using 1
  ext z
  simp [qClosed]
  ring

private lemma q_explicitCoeff (k : ℕ) :
    q k = qExplicitSeries.coeff k := by
  have heq : qFormalSeries = qExplicitSeries :=
    qPowerSeries.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      qClosed_hasExplicitSeries (by
        filter_upwards [Metric.eball_mem_nhds 0 (zero_lt_one : (0 : ℝ≥0∞) < 1)] with z hz
        exact qSum_eq_closed hz)
  have h := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff k) heq
  simpa [qFormalSeries] using h

private lemma ofScalars_apply_one (c : ℕ → ℝ) (k : ℕ) :
    (FormalMultilinearSeries.ofScalars ℝ c k) 1 = c k := by
  change (FormalMultilinearSeries.ofScalars ℝ c).coeff k = c k
  exact FormalMultilinearSeries.coeff_ofScalars

private lemma q_eq_binomial (k : ℕ) (hk : 2 ≤ k) :
    q k = ((-1 : ℝ) ^ k * Ring.choose (3 / 2 : ℝ) k) / (24 * Real.sqrt 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [q_explicitCoeff]
  simp only [qExplicitSeries, binomialSeries, FormalMultilinearSeries.ofScalars_comp_neg_id,
    FormalMultilinearSeries.add_apply, FormalMultilinearSeries.smul_apply,
    FormalMultilinearSeries.sub_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.fpowerSeries_apply_add_two, zero_apply,
    constFormalMultilinearSeries_apply_of_nonzero (by omega : n + 2 ≠ 0),
    FormalMultilinearSeries.coeff, ofScalars_apply_one]
  ring

private lemma choose_three_halves_succ (k : ℕ) :
    Ring.choose (3 / 2 : ℝ) (k + 1) * (k + 1 : ℝ) =
      Ring.choose (3 / 2 : ℝ) k * (3 / 2 - k : ℝ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (3 / 2 : ℝ) (k + 1)
  have hk := Ring.descPochhammer_eq_factorial_smul_choose (3 / 2 : ℝ) k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, hk, Nat.factorial_succ] at h
  simpa [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    nsmul_eq_mul, Nat.cast_succ, Nat.factorial_ne_zero,
    mul_comm, mul_left_comm, mul_assoc] using h.symm

private lemma gamma_neg_three_halves_ne : Real.Gamma (-(3 / 2) : ℝ) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro n h
  have hn := neg_injective h
  have heq : (2 * n : ℕ) = 3 := by
    exact_mod_cast (show (2 * (n : ℝ) = 3) by linarith)
  omega

private lemma Ring_choose_three_halves (k : ℕ) :
    Ring.choose (3 / 2 : ℝ) k =
      (-1 : ℝ) ^ k * (Real.Gamma ((k : ℝ) - 3 / 2) /
        (Real.Gamma (-(3 / 2)) * (k.factorial : ℝ))) := by
  induction k with
  | zero => simp [gamma_neg_three_halves_ne]
  | succ k ih =>
      have hk : (k : ℝ) - 3 / 2 ≠ 0 := by
        intro hk
        have heq : (2 * k : ℕ) = 3 := by
          exact_mod_cast (show (2 * (k : ℝ) = 3) by linarith)
        omega
      have hg := Real.Gamma_add_one hk
      have hg' : Real.Gamma (((k + 1 : ℕ) : ℝ) - 3 / 2) =
          ((k : ℝ) - 3 / 2) * Real.Gamma ((k : ℝ) - 3 / 2) := by
        rw [show (((k + 1 : ℕ) : ℝ) - 3 / 2) = ((k : ℝ) - 3 / 2) + 1 by push_cast; ring]
        exact hg
      have hstep := choose_three_halves_succ k
      calc
        Ring.choose (3 / 2 : ℝ) (k + 1) =
            Ring.choose (3 / 2 : ℝ) k * (3 / 2 - k : ℝ) / (k + 1 : ℝ) := by
          apply (eq_div_iff (by positivity : (k + 1 : ℝ) ≠ 0)).mpr
          exact hstep
        _ = _ := by
          rw [hg', ih, pow_succ, Nat.factorial_succ]
          push_cast
          field_simp [gamma_neg_three_halves_ne]
          ring

theorem q_one : q 1 = (2 - Real.sqrt 3) / 48 := by
  rw [q_explicitCoeff]
  simp only [qExplicitSeries, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.add_apply, FormalMultilinearSeries.smul_apply,
    FormalMultilinearSeries.sub_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.fpowerSeries_apply_one, continuousMultilinearCurryFin1_symm_apply,
    ContinuousLinearMap.coe_id', id_eq, binomialSeries,
    FormalMultilinearSeries.ofScalars_comp_neg_id, Ring.choose_one_right,
    ofScalars_apply_one, constFormalMultilinearSeries_apply_of_nonzero (by omega : 1 ≠ 0),
    zero_apply, Pi.one_apply, ContinuousLinearMap.coe_id', smul_eq_mul]
  have hs : Real.sqrt 3 ≠ 0 := sqrt_three_pos.ne'
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem q_eq_gamma (k : ℕ) (hk : 2 ≤ k) :
    q k = Real.Gamma ((k : ℝ) - 3 / 2) /
      (Real.Gamma (-(3 / 2)) * (k.factorial : ℝ) * (24 * Real.sqrt 3)) := by
  rw [q_eq_binomial k hk, Ring_choose_three_halves]
  have hs : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨k, rfl⟩
  rw [← mul_assoc, hs, one_mul]
  ring

theorem criticalFillingPartition_one_toReal :
    (BGW.RandomMaps.criticalFillingPartition 1).toReal = (2 - Real.sqrt 3) / 4 := by
  calc
    (BGW.RandomMaps.criticalFillingPartition 1).toReal = q 1 * 12 := by
      rw [q_eq_critical]
      norm_num
      ring
    _ = (2 - Real.sqrt 3) / 4 := by rw [q_one]; ring

theorem criticalFillingPartition_two_toReal :
    (BGW.RandomMaps.criticalFillingPartition 2).toReal = 3 * Real.sqrt 3 / 4 := by
  have hc : Ring.choose (3 / 2 : ℝ) 2 = 3 / 8 := by
    have h := choose_three_halves_succ 1
    norm_num [Ring.choose_one_right] at h
    linarith
  calc
    (BGW.RandomMaps.criticalFillingPartition 2).toReal = q 2 * 144 := by
      rw [q_eq_critical]
      norm_num
      ring
    _ = 3 * Real.sqrt 3 / 4 := by
      rw [q_eq_binomial 2 (by norm_num), hc]
      norm_num
      field_simp [sqrt_three_pos.ne']
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private def gammaRatio (n : ℕ) : ℝ := Real.Gamma ((n : ℝ) - 3 / 2) / (n.factorial : ℝ)

private def elementaryTail (n : ℕ) : ℝ :=
  Real.sqrt Real.pi * (n : ℝ) ^ (1 / 2 : ℝ) * (n.factorial : ℝ) /
    (((n + 2).factorial : ℝ) * ((n : ℝ) + 1 / 2))

private lemma gamma_prod (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℝ) + j) =
      Real.Gamma ((n : ℝ) + 1 + 1 / 2) / Real.Gamma (1 / 2) := by
  induction n with
  | zero =>
      have hg : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.Gamma (1 / 2) := by
        convert Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num) using 1
        norm_num
      norm_num
      rw [hg]
      field_simp [(Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)).ne']
  | succ n ih =>
      have hg : Real.Gamma ((n : ℝ) + 1 + 1 + 1 / 2) =
          ((n : ℝ) + 1 + 1 / 2) * Real.Gamma ((n : ℝ) + 1 + 1 / 2) := by
        rw [show (n : ℝ) + 1 + 1 + 1 / 2 = ((n : ℝ) + 1 + 1 / 2) + 1 by ring]
        exact Real.Gamma_add_one (by positivity)
      rw [Finset.prod_range_succ, ih]
      have hs : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      push_cast
      rw [hg]
      field_simp
      ring

private lemma gamma_prod_ne (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℝ) + j)) ≠ 0 := by
  rw [gamma_prod]
  exact div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
    (Real.Gamma_pos_of_pos (by norm_num)).ne'

private lemma gammaSeq_pos {n : ℕ} (hn : 0 < n) : 0 < Real.GammaSeq (1 / 2 : ℝ) n := by
  unfold Real.GammaSeq
  have hp : 0 < ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℝ) + j) := by
    apply Finset.prod_pos
    intro j hj
    positivity
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) (by positivity)) hp

private lemma gamma_shift_mul_gammaSeq (n : ℕ) :
    gammaRatio (n + 2) * Real.GammaSeq (1 / 2 : ℝ) n = elementaryTail n := by
  have harg : (((n + 2 : ℕ) : ℝ) - 3 / 2) = (n : ℝ) + 1 / 2 := by push_cast; ring
  have hg : Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    rw [show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  rw [gammaRatio, elementaryTail, Real.GammaSeq, gamma_prod, harg]
  rw [hg, Real.Gamma_one_half_eq]
  have hgamma : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [gamma_prod_ne, hgamma]

private lemma gamma_shift_exact {n : ℕ} (hn : 0 < n) :
    gammaRatio (n + 2) = elementaryTail n * (Real.GammaSeq (1 / 2 : ℝ) n)⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff (gammaSeq_pos hn).ne']
  exact gamma_shift_mul_gammaSeq n

private lemma elementaryTail_eq (n : ℕ) :
    elementaryTail n = Real.sqrt Real.pi *
      ((n : ℝ) ^ (1 / 2 : ℝ) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 1 / 2))) := by
  rw [elementaryTail]
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma natCast_add_isEquivalent (c : ℝ) :
    IsEquivalent atTop (fun n : ℕ => (n : ℝ) + c) (fun n : ℕ => (n : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  convert (tendsto_natCast_div_add_atTop c).inv₀ one_ne_zero using 1
  · ext n
    simp [Pi.div_apply]
  · norm_num

private lemma elementaryTail_isEquivalent :
    IsEquivalent atTop elementaryTail
      (fun n : ℕ => Real.sqrt Real.pi * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hp : IsEquivalent atTop
      (fun n : ℕ => ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 1 / 2))
      (fun n : ℕ => (n : ℝ) ^ 3) := by
    convert (natCast_add_isEquivalent 1).mul
      ((natCast_add_isEquivalent 2).mul (natCast_add_isEquivalent (1 / 2))) using 1
    · ext n
      simp only [Pi.mul_apply]
      ring
    · ext n
      simp only [Pi.mul_apply]
      ring
  have hpow : IsEquivalent atTop (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) := IsEquivalent.refl
  have h := (IsEquivalent.refl (u := fun _ : ℕ => Real.sqrt Real.pi)).mul (hpow.div hp)
  refine (h.congr_left (Filter.Eventually.of_forall fun n => (elementaryTail_eq n).symm)).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) by norm_cast, ← Real.rpow_sub (by positivity)]
  norm_num

private lemma gammaRatio_shift_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => gammaRatio (n + 2))
      (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := by positivity
  have hgs : IsEquivalent atTop (fun n : ℕ => (Real.GammaSeq (1 / 2 : ℝ) n)⁻¹)
      (fun _ : ℕ => (Real.sqrt Real.pi)⁻¹) := by
    apply (isEquivalent_const_iff_tendsto (u := fun n : ℕ =>
      (Real.GammaSeq (1 / 2 : ℝ) n)⁻¹) (inv_ne_zero hsqrt)).mpr
    have hgne : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simpa only [Real.Gamma_one_half_eq] using
      (Real.GammaSeq_tendsto_Gamma (1 / 2 : ℝ)).inv₀ hgne
  have h := elementaryTail_isEquivalent.mul hgs
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (gamma_shift_exact hn).symm
  filter_upwards [] with n
  simp only [Pi.mul_apply]
  field_simp

private lemma gammaRatio_isEquivalent :
    IsEquivalent atTop gammaRatio (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  rw [isEquivalent_iff_tendsto_one (eventually_gt_atTop 0 |>.mono fun n hn =>
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')]
  rw [← tendsto_add_atTop_iff_nat 2]
  change Tendsto ((fun n : ℕ => gammaRatio (n + 2)) /
    (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))))) atTop (𝓝 1)
  rw [← isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun n =>
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)) _).ne')]
  exact gammaRatio_shift_isEquivalent.trans (by
    convert ((natCast_add_isEquivalent 2).rpow (fun n => Nat.cast_nonneg n)
      (r := -(5 / 2 : ℝ))).symm using 1
    ext n
    norm_num)

private lemma gamma_neg_three_halves : Real.Gamma (-(3 / 2) : ℝ) = 4 * Real.sqrt Real.pi / 3 := by
  have h₁ := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
  have h₂ := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  norm_num at h₁ h₂
  rw [Real.Gamma_one_half_eq, h₁] at h₂
  linarith

theorem q_isEquivalent : IsEquivalent atTop q
    (fun k : ℕ => 1 / (32 * Real.sqrt (3 * Real.pi)) * (k : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hq : q =ᶠ[atTop] (fun k : ℕ =>
      (1 / (Real.Gamma (-(3 / 2)) * (24 * Real.sqrt 3))) * gammaRatio k) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [q_eq_gamma k hk, gammaRatio]
    ring
  have h := (IsEquivalent.refl (u := fun _ : ℕ =>
    1 / (Real.Gamma (-(3 / 2)) * (24 * Real.sqrt 3)))).mul gammaRatio_isEquivalent
  refine (h.congr_left hq.symm).congr_right ?_
  filter_upwards [] with k
  simp only [Pi.mul_apply, gamma_neg_three_halves]
  congr 1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [sqrt_three_pos.ne', hpi]
  ring

theorem nuA_isEquivalent {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : IsEquivalent atTop (nuA a)
    (fun k : ℕ => xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi))) *
      (k : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have _ha : 0 < a ∧ a < 1 := ⟨ha0, ha1⟩
  have h := (IsEquivalent.refl (u := fun _ : ℕ => xi a / Zbullet)).mul q_isEquivalent
  refine h.congr_left ?_ |>.congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Pi.mul_apply, nuA, nuJS, muBlack]
    ring
  · filter_upwards [] with k
    simp only [Pi.mul_apply]
    ring

end PercolationLooptrees.Proofs.QExplicit
