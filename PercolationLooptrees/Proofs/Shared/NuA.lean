module

public import PercolationLooptrees.Proofs.CaEqOneSubMean
public import PercolationLooptrees.Proofs.Shared.QExplicit
public import PercolationLooptrees.Proofs.Shared.HullTreeLaw
public import BGW.LocallyFinite.NongenericInvarianceAuxModel
public import BGW.Analysis.RegularVariation.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Properties of the explicit offspring law `nuA`

This module packages `nuA` as a PMF, computes its mean, proves its positive admissibility,
and identifies its regularly varying tail.  The endpoint power-series estimates used for the
mean are the ones from `Proofs/CaEqOneSubMean.lean`; they are restated privately here because
that module does not export them.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators ENNReal NNReal Topology

namespace PercolationLooptrees.Proofs.NuA

open BGW.Analysis.RegularVariation

/-- Termwise differentiation of a nonnegative real power series on the positive part of its
interval of convergence. -/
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

/-- The project's real weight `q_p` is the real Krikun coefficient at the critical point. -/
private lemma q_eq_krikun (p : ℕ) :
    q p = (BGW.RandomMaps.criticalFillingPartition p).toReal * (1 / 12 : ℝ) ^ p := by
  have hpart : (BGW.RandomMaps.criticalFillingPartition p).toReal =
      ∑' j : ℕ, (w j p : ℝ) * rc ^ j := by
    rw [BGW.RandomMaps.criticalFillingPartition_eq_tsum_count,
      ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro j
      simp [w, BGW.RandomMaps.simpleBoundaryTriangulationCount_def, rc,
        BGW.RandomMaps.coe_criticalExposureRadius]
    · intro j
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  rw [q, ← hpart]
  ring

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

/-- The normalization constant in the form used by the explicit formulae for `nuA`. -/
theorem Zbullet_eq : Zbullet = gammaC * rc / 2 := by
  rw [Zbullet, hasSum_q_shift.tsum_eq, gammaC]

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := by positivity

private lemma sqrt_three_gt_one : 1 < Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

private lemma rc_pos : 0 < rc := by
  rw [rc]
  positivity

private lemma gammaC_pos : 0 < gammaC := by
  dsimp only [gammaC]
  linarith [sqrt_three_gt_one]

private lemma gamma_neg_three_halves : Real.Gamma (-(3 / 2) : ℝ) = 4 * Real.sqrt Real.pi / 3 := by
  have h₁ := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
  have h₂ := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  norm_num at h₁ h₂
  rw [Real.Gamma_one_half_eq, h₁] at h₂
  linarith

private lemma gamma_neg_three_halves_pos : 0 < Real.Gamma (-(3 / 2) : ℝ) := by
  rw [gamma_neg_three_halves]
  positivity

private lemma q_zero : q 0 = 0 := by
  rw [q_eq_krikun, BGW.RandomMaps.criticalFillingPartition_zero]
  simp

private lemma q_pos (k : ℕ) (hk : 1 ≤ k) : 0 < q k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases j with
  | zero =>
      rw [QExplicit.q_one]
      exact div_pos (sub_pos.mpr sqrt_three_lt_two) (by norm_num)
  | succ j =>
      rw [QExplicit.q_eq_gamma (j + 2) (by omega)]
      apply div_pos
      · apply Real.Gamma_pos_of_pos
        push_cast
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      · exact mul_pos (mul_pos gamma_neg_three_halves_pos (by positivity))
          (mul_pos (by norm_num) sqrt_three_pos)

private lemma Zbullet_pos : 0 < Zbullet := by
  rw [Zbullet_eq]
  exact div_pos (mul_pos gammaC_pos rc_pos) (by norm_num)

private lemma xi_pos {a : ℝ} (ha0 : 0 < a) : 0 < xi a := by
  exact div_pos gammaC_pos (add_pos gammaC_pos (by positivity))

private lemma xi_lt_one {a : ℝ} (ha0 : 0 < a) : xi a < 1 := by
  rw [xi, div_lt_one (add_pos gammaC_pos (by positivity))]
  linarith

/-- Every mass of `nuA a` is strictly positive for `0 < a < 1`. -/
theorem nuA_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) : 0 < nuA a k := by
  have _ha1 : a < 1 := ha1
  cases k with
  | zero =>
      change 0 < 1 - xi a
      exact sub_pos.mpr (xi_lt_one ha0)
  | succ k =>
      change 0 < xi a * (q (k + 1) / Zbullet)
      exact mul_pos (xi_pos ha0) (div_pos (q_pos (k + 1) (by omega)) Zbullet_pos)

/-- The mean of `nuA`, before packaging the real weights as a measure. -/
theorem hasSum_nat_mul_nuA {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * nuA a k) (Real.sqrt 3 / (gammaC + 2 * a)) := by
  have _ha1 : a < 1 := ha1
  have hscaled := hasSum_shifted_q.mul_left (xi a / Zbullet)
  have hshift : HasSum (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * nuA a (j + 1))
      (xi a / Zbullet * (1 / 24)) := by
    convert hscaled using 1
    funext j
    simp only [Nat.cast_add, Nat.cast_one, nuA, nuJS, muBlack]
    ring
  have hfull : HasSum (fun i : ℕ => (i : ℝ) * nuA a i)
      (xi a / Zbullet * (1 / 24)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa using hshift
  have hs3 : 0 < Real.sqrt 3 := sqrt_three_pos
  have hs1 : 1 < Real.sqrt 3 := sqrt_three_gt_one
  have hgamma : gammaC ≠ 0 := gammaC_pos.ne'
  have hden : gammaC + 2 * a ≠ 0 := by
    dsimp only [gammaC]
    nlinarith
  have hs432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
    calc
      Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
      _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
      _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]
  have hrc : rc = 1 / (12 * Real.sqrt 3) := by rw [rc, hs432]
  convert hfull using 1
  rw [zbullet_eq, hrc, xi]
  field_simp [hgamma, hden, hs3.ne']
  dsimp only [gammaC] at *
  field_simp [hden, hs3.ne']
  ring

private lemma nuAMeasure_singleton (a : ℝ) (k : ℕ) :
    nuAMeasure a {k} = ENNReal.ofReal (nuA a k) := by
  classical
  simp only [nuAMeasure, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k), smul_eq_mul]
  rw [tsum_eq_single k (fun j hj => by simp [hj])]
  simp

/-- The probability mass function with masses `ENNReal.ofReal (nuA a k)`. -/
def nuAPMF (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : PMF ℕ :=
  let _ : IsProbabilityMeasure (nuAMeasure a) := nuAMeasure_isProbability ha0 ha1
  (nuAMeasure a).toPMF

theorem nuAPMF_apply {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    nuAPMF a ha0 ha1 k = ENNReal.ofReal (nuA a k) := by
  let _ : IsProbabilityMeasure (nuAMeasure a) := nuAMeasure_isProbability ha0 ha1
  change (nuAMeasure a).toPMF k = _
  rw [Measure.toPMF_apply, nuAMeasure_singleton]

/-- The measure underlying `nuAPMF` is `nuAMeasure`. -/
theorem nuAPMF_toMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (nuAPMF a ha0 ha1).toMeasure = nuAMeasure a := by
  let _ : IsProbabilityMeasure (nuAMeasure a) := nuAMeasure_isProbability ha0 ha1
  exact Measure.toPMF_toMeasure (nuAMeasure a)

/-- Every positive size is admissible for the Bienaymé law with offspring `nuA a`. -/
theorem bienaymeLaw_sizeEvent_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (let _ := nuAMeasure_isProbability ha0 ha1
     BGW.LocallyFinite.bienaymeLaw (nuAMeasure a)) (BGW.LocallyFinite.sizeEvent (n + 1)) ≠ 0 := by
  let _ : IsProbabilityMeasure (nuAMeasure a) := nuAMeasure_isProbability ha0 ha1
  rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff]
  refine ⟨BGW.PlaneTree.node (List.replicate n BGW.PlaneTree.leaf), ?_, ?_⟩
  · simp only [BGW.PlaneTree.size_node, List.map_replicate, BGW.PlaneTree.size_leaf,
      List.sum_replicate, smul_eq_mul, mul_one]
    omega
  · rw [BGW.PlaneTree.weight_ne_zero_iff]
    intro d _
    rw [nuAMeasure_singleton]
    exact ENNReal.ofReal_ne_zero_iff.mpr (nuA_pos ha0 ha1 d)

private lemma xi_div_Zbullet_half : xi (1 / 2) / Zbullet = 24 := by
  have hs : Real.sqrt 3 ≠ 0 := sqrt_three_pos.ne'
  have hgamma : Real.sqrt 3 - 1 ≠ 0 := (sub_pos.mpr sqrt_three_gt_one).ne'
  rw [Zbullet_eq, xi]
  have hrc : rc = 1 / (12 * Real.sqrt 3) := by
    have hs432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
      calc
        Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
        _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
        _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]
    rw [rc, hs432]
  rw [hrc]
  dsimp only [gammaC] at *
  field_simp [hs, hgamma]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The explicit stable tail at the critical exposure `a = 1/2`. -/
theorem nuA_half_isEquivalent :
    IsEquivalent atTop (nuA (1 / 2))
      (fun k : ℕ => Real.sqrt 3 / (4 * Real.sqrt Real.pi) * (k : ℝ) ^ (-1 - (3 / 2 : ℝ))) := by
  have h := QExplicit.nuA_isEquivalent (a := 1 / 2) (by norm_num) (by norm_num)
  refine h.congr_right ?_
  filter_upwards [] with k
  simp only [xi_div_Zbullet_half]
  rw [show -1 - (3 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hs : Real.sqrt 3 ≠ 0 := sqrt_three_pos.ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hs, hpi]
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  ring

private lemma integral_nat_nuAMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ k, (k : ℝ) ∂nuAMeasure a = Real.sqrt 3 / (gammaC + 2 * a) := by
  rw [nuAMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (nuA_pos ha0 ha1 _).le, smul_eq_mul]
  convert (hasSum_nat_mul_nuA ha0 ha1).tsum_eq using 1
  apply tsum_congr
  intro k
  ring

private lemma nuA_tail_constant_pos {a : ℝ} (ha0 : 0 < a) :
    0 < xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi))) := by
  exact mul_pos (div_pos (xi_pos ha0) Zbullet_pos) (by positivity)

private lemma nuA_floor_mul_rpow_isEquivalent {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsEquivalent atTop (fun x : ℝ => nuA a ⌊x⌋₊ * x ^ (5 / 2 : ℝ))
      (fun _ : ℝ => xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi)))) := by
  let K : ℝ := xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi)))
  have hfloor : IsEquivalent atTop (fun x : ℝ => (⌊x⌋₊ : ℝ)) (fun x : ℝ => |x|) :=
    Asymptotics.isEquivalent_nat_floor.congr_right (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (abs_of_nonneg hx).symm)
  have hfloorpow : IsEquivalent atTop (fun x : ℝ => (⌊x⌋₊ : ℝ) ^ (-(5 / 2 : ℝ)))
      (fun x : ℝ => x ^ (-(5 / 2 : ℝ))) := by
    have h := hfloor.rpow (fun x => abs_nonneg x) (r := -(5 / 2 : ℝ))
    exact h.congr_right (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      change |x| ^ (-(5 / 2 : ℝ)) = x ^ (-(5 / 2 : ℝ))
      rw [abs_of_nonneg hx])
  have hcomp := (QExplicit.nuA_isEquivalent ha0 ha1).comp_tendsto
    (tendsto_nat_floor_atTop (α := ℝ))
  have hnu : IsEquivalent atTop (fun x : ℝ => nuA a ⌊x⌋₊)
      (fun x : ℝ => K * x ^ (-(5 / 2 : ℝ))) := by
    have hright := (IsEquivalent.refl (u := fun _ : ℝ => K)).mul hfloorpow.symm
    have h := hcomp.trans hright.symm
    change IsEquivalent atTop (fun x : ℝ => nuA a ⌊x⌋₊)
      (fun x : ℝ => K * x ^ (-(5 / 2 : ℝ))) at h
    exact h
  have hmul := hnu.mul (IsEquivalent.refl (u := fun x : ℝ => x ^ (5 / 2 : ℝ)))
  refine (hmul.congr_left ?_).congr_right ?_
  · filter_upwards [] with x
    rfl
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change K * x ^ (-(5 / 2 : ℝ)) * x ^ (5 / 2 : ℝ) = K
    rw [mul_assoc, ← Real.rpow_add hx]
    norm_num

/-- For `a > 1/2`, `nuAMeasure a` is non-generic of index `3/2`. -/
theorem isNongenericLaw_nuAMeasure {a : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1) :
    let _ := nuAMeasure_isProbability (a := a) (by linarith) ha1
    BGW.LocallyFinite.IsNongenericLaw (nuAMeasure a) (3 / 2)
      (fun x : ℝ => nuA a ⌊x⌋₊ * x ^ (5 / 2 : ℝ)) := by
  have ha : 0 < a := by linarith
  let _ : IsProbabilityMeasure (nuAMeasure a) := nuAMeasure_isProbability ha ha1
  let L : ℝ → ℝ := fun x => nuA a ⌊x⌋₊ * x ^ (5 / 2 : ℝ)
  have hmean : ∫ k, (k : ℝ) ∂nuAMeasure a = Real.sqrt 3 / (gammaC + 2 * a) :=
    integral_nat_nuAMeasure ha ha1
  have hden : 0 < gammaC + 2 * a := add_pos gammaC_pos (by positivity)
  have hden_gt : Real.sqrt 3 < gammaC + 2 * a := by
    dsimp only [gammaC]
    linarith
  have hK : 0 < xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi))) :=
    nuA_tail_constant_pos ha
  have hL : IsEquivalent atTop L
      (fun _ : ℝ => xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi)))) :=
    nuA_floor_mul_rpow_isEquivalent ha ha1
  refine {
    one_lt := by norm_num
    measurable := (measurable_from_top.comp Nat.measurable_floor).mul
      (measurable_id.pow_const (5 / 2 : ℝ))
    slowlyVarying := ?_
    nonneg := ?_
    eventually_pos := ?_
    atom := ?_
    mean_pos := ?_
    mean_lt_one := ?_ }
  · intro c hc
    have hT := (isEquivalent_const_iff_tendsto hK.ne').mp hL
    have hcTop : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
    have hnum : Tendsto (fun x : ℝ => L (c * x)) atTop
        (𝓝 (xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi))))) := hT.comp hcTop
    change Tendsto (fun x : ℝ => L (c * x) / L x) atTop (𝓝 1)
    have hratio := hnum.div hT hK.ne'
    change Tendsto (fun x : ℝ => L (c * x) / L x) atTop
      (𝓝 (xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi))) /
        (xi a / Zbullet * (1 / (32 * Real.sqrt (3 * Real.pi)))))) at hratio
    simpa only [div_self hK.ne'] using hratio
  · intro x hx
    exact mul_nonneg (nuA_pos ha ha1 _).le (Real.rpow_nonneg hx _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    exact mul_pos (nuA_pos ha ha1 _) (Real.rpow_pos_of_pos hx0 _)
  · intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
    change (nuAMeasure a).real {k} = L k / (k : ℝ) ^ (1 + 3 / 2 : ℝ)
    rw [measureReal_def, nuAMeasure_singleton,
      ENNReal.toReal_ofReal (nuA_pos ha ha1 k).le]
    dsimp only [L]
    rw [Nat.floor_natCast, show 1 + (3 / 2 : ℝ) = 5 / 2 by norm_num]
    field_simp [Real.rpow_ne_zero hk0.le]
  · rw [hmean]
    exact div_pos sqrt_three_pos hden
  · rw [hmean, div_lt_one hden]
    exact hden_gt

end PercolationLooptrees.Proofs.NuA
