module

public import PercolationLooptrees.Defs.ScalingLimits
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Helpers for `PercolationLooptrees.Ca_eq_one_sub_mean`

The mean is computed from the derivative of Krikun's generating function at the critical
endpoint.  On the open interval we differentiate the series using a locally summable majorant;
at the endpoint we use monotonicity of its nonnegative coefficients.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators

namespace PercolationLooptrees.Proofs.CaEqOneSubMean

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

private lemma mean_nuA {a : ℝ} (ha : 1 / 2 < a) :
    ∑' i : ℕ, (i : ℝ) * nuA a i = Real.sqrt 3 / (gammaC + 2 * a) := by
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
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hgamma : gammaC ≠ 0 := by
    dsimp only [gammaC]
    nlinarith
  have hden : gammaC + 2 * a ≠ 0 := by
    dsimp only [gammaC]
    nlinarith
  have hs432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
    calc
      Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
      _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
      _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]
  have hrc : rc = 1 / (12 * Real.sqrt 3) := by rw [rc, hs432]
  rw [hfull.tsum_eq, zbullet_eq, hrc, xi]
  field_simp [hgamma, hden, hs3.ne']
  dsimp only [gammaC] at *
  field_simp [hden, hs3.ne']
  ring

/-- The supercritical constant is one minus the offspring mean. -/
theorem main {a : ℝ} (ha : 1 / 2 < a) (_ha : a < 1) :
    Ca a = 1 - ∑' i : ℕ, (i : ℝ) * nuA a i := by
  rw [Ca, ite_eq_left ha, mean_nuA ha]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hden : gammaC + 2 * a ≠ 0 := by
    dsimp only [gammaC]
    nlinarith
  dsimp only [gammaC] at hden ⊢
  field_simp [hden, hs3.ne']
  ring

end PercolationLooptrees.Proofs.CaEqOneSubMean
