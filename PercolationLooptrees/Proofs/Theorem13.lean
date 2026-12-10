module

public import PercolationLooptrees.Defs.ScalingLimits
public import BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Helpers for `PercolationLooptrees.theorem_1_3`

The generating function is derived directly from Krikun's generating function (as proved in the
library), independently of the statement `genFunA_eq`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter Topology Asymptotics
open scoped ENNReal

namespace PercolationLooptrees.Proofs.Theorem13

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := by positivity
private lemma sqrt_three_gt_one : 1 < Real.sqrt 3 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma gamma_pos : 0 < gammaC := sub_pos.mpr sqrt_three_gt_one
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

private lemma Zbullet_hasSum :
    HasSum (fun j : ℕ => q (j + 1)) ((Real.sqrt 3 - 1) / (24 * Real.sqrt 3)) := by
  have h := hasSum_q 1 (by norm_num) (by norm_num)
  have ht := (hasSum_nat_add_iff' 1).mpr h
  convert ht using 1
  · ext n
    simp
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      q_zero, sub_zero]
    field_simp [sqrt_three_pos.ne']
    ring

private lemma Zbullet_eq : Zbullet = (Real.sqrt 3 - 1) / (24 * Real.sqrt 3) :=
  Zbullet_hasSum.tsum_eq

private lemma Zbullet_pos : 0 < Zbullet := by
  rw [Zbullet_eq]
  exact div_pos (sub_pos.mpr sqrt_three_gt_one) (by positivity)

private lemma xi_pos {a : ℝ} (ha : 0 < a) : 0 < xi a := by
  apply div_pos gamma_pos
  change 0 < Real.sqrt 3 - 1 + 2 * a
  linarith [sqrt_three_gt_one]

private lemma genFun_hasSum {a z : ℝ} (ha : 0 < a) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun k : ℕ => nuA a k * z ^ k)
      ((2 * a - 1 + Real.sqrt 3 * z + (1 - z) ^ (3 / 2 : ℝ)) /
        (2 * a - 1 + Real.sqrt 3)) := by
  have hden : 0 < 2 * a - 1 + Real.sqrt 3 := by linarith [sqrt_three_gt_one]
  have htail : HasSum (fun n : ℕ => q (n + 1) * z ^ (n + 1))
      (z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_q z hz0 hz1)
    simpa [q_zero] using h
  have hshift : HasSum (fun k : ℕ => nuA a k * z ^ k)
      (nuA a 0 * z ^ 0 + xi a / Zbullet *
        (z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3))) := by
    apply HasSum.zero_add
    convert htail.mul_left (xi a / Zbullet) using 1
    ext n
    simp only [nuA, nuJS, muBlack]
    ring
  have hg : HasSum (fun k : ℕ => nuA a k * z ^ k)
      ((1 - xi a) + xi a / Zbullet *
        (z / 24 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3))) := by
    simpa [nuA, nuJS] using hshift
  have hratio : xi a / Zbullet = 24 * Real.sqrt 3 / (2 * a - 1 + Real.sqrt 3) := by
    rw [xi, gammaC, Zbullet_eq]
    have hd : Real.sqrt 3 - 1 + 2 * a ≠ 0 := by
      linarith [sqrt_three_gt_one]
    have hg : Real.sqrt 3 - 1 ≠ 0 := gamma_pos.ne'
    have hg' : -1 + Real.sqrt 3 ≠ 0 := by linarith [sqrt_three_gt_one]
    field_simp [sqrt_three_pos.ne', hg, hg', hd, hden.ne']
    ring
  have hxone : 1 - xi a = 2 * a / (2 * a - 1 + Real.sqrt 3) := by
    rw [xi, gammaC]
    have hd : Real.sqrt 3 - 1 + 2 * a ≠ 0 := by
      linarith [sqrt_three_gt_one]
    field_simp [hd, hden.ne']
    ring
  convert hg using 1
  rw [hratio, hxone]
  field_simp [hden.ne']
  ring

private lemma xi_lt_one {a : ℝ} (ha : 0 < a) : xi a < 1 := by
  have hd : 0 < gammaC + 2 * a := by
    change 0 < Real.sqrt 3 - 1 + 2 * a
    linarith [sqrt_three_gt_one]
  rw [xi, div_lt_one hd]
  change gammaC < gammaC + 2 * a
  linarith

private lemma q_succ_le_Z (n : ℕ) : q (n + 1) ≤ Zbullet := by
  rw [Zbullet]
  exact Zbullet_hasSum.summable.le_tsum n (fun k _ => q_nonneg (k + 1))

private lemma nuA_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 ≤ nuA a n := by
  cases n with
  | zero => simp [nuA, nuJS, (xi_lt_one ha).le]
  | succ n =>
      exact mul_nonneg (xi_pos ha).le (div_nonneg (q_nonneg _) Zbullet_pos.le)

private lemma nuA_le_one {a : ℝ} (ha : 0 < a) (n : ℕ) : nuA a n ≤ 1 := by
  cases n with
  | zero => simp [nuA, nuJS, (xi_pos ha).le]
  | succ n =>
      calc
        nuA a (n + 1) = xi a * (q (n + 1) / Zbullet) := rfl
        _ ≤ xi a * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one Zbullet_pos).mpr (q_succ_le_Z n)) (xi_pos ha).le
        _ ≤ 1 := by simpa using (xi_lt_one ha).le

private lemma summable_nuA_pow {a z : ℝ} (ha : 0 < a) (hz : |z| < 1) :
    Summable (fun n : ℕ => nuA a n * z ^ n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_norm_lt_one (x := |z|)
    (by simpa only [Real.norm_of_nonneg (abs_nonneg z)] using hz))
  intro n
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (nuA_nonneg ha n)]
  calc
    nuA a n * |z| ^ n ≤ 1 * |z| ^ n := mul_le_mul_of_nonneg_right
      (nuA_le_one ha n) (by positivity)
    _ = |z| ^ n := one_mul _

private lemma genFun_hasDerivAt {a z : ℝ} (ha : 0 < a) (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (genFunA a) (∑' n : ℕ, (n : ℝ) * nuA a n * z ^ (n - 1)) z := by
  let r := (z + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : z < r := by dsimp [r]; linarith
  have hu : Summable (fun n : ℕ => r⁻¹ * ((n : ℝ) ^ 1 * r ^ n)) := by
    apply Summable.mul_left
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  change HasDerivAt (fun z => ∑' n : ℕ, nuA a n * z ^ n) _ z
  apply hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (y : ℝ) => nuA a n * y ^ n)
      (g' := fun n y => (n : ℝ) * nuA a n * y ^ (n - 1)) (y := z)
      hu isOpen_Ioo isPreconnected_Ioo (t := Set.Ioo (-r) r) (y₀ := 0)
  · intro n y _
    convert ((hasDerivAt_id y).pow n).const_mul (nuA a n) using 1
    · ext x
      simp [id]
    · simp [id]
      ring
  · intro n y hy
    have hy' : |y| < r := abs_lt.mpr ⟨hy.1, hy.2⟩
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (nuA_nonneg ha n),
      Real.norm_eq_abs]
    calc
      (n : ℝ) * nuA a n * |y| ^ (n - 1) ≤ (n : ℝ) * 1 * r ^ (n - 1) := by
        gcongr
        exact nuA_le_one ha n
      _ = r⁻¹ * ((n : ℝ) ^ 1 * r ^ n) := by
        cases n with
        | zero => simp
        | succ n =>
            rw [pow_succ]
            field_simp [hr0.ne']
            simp [pow_succ]
  · constructor <;> linarith
  · exact summable_nuA_pow ha (by simp)
  · constructor <;> linarith

private lemma genFun_first_hasDerivAt {a z : ℝ} (ha : 0 < a) (hz0 : 0 < z)
    (hz1 : z < 1) :
    HasDerivAt (fun x => ∑' n : ℕ, (n : ℝ) * nuA a n * x ^ (n - 1))
      (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * nuA a n * z ^ (n - 2)) z := by
  let r := (z + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : z < r := by dsimp [r]; linarith
  have hu : Summable (fun n : ℕ => r⁻¹ ^ 2 * ((n : ℝ) ^ 2 * r ^ n)) := by
    apply Summable.mul_left
    simpa using summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  apply hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (y : ℝ) => (n : ℝ) * nuA a n * y ^ (n - 1))
      (g' := fun n y => (n : ℝ) * ((n : ℝ) - 1) * nuA a n * y ^ (n - 2)) (y := z)
      hu isOpen_Ioo isPreconnected_Ioo (t := Set.Ioo (-r) r) (y₀ := 0)
  · intro n y _
    cases n with
    | zero => simpa using hasDerivAt_const y (0 : ℝ)
    | succ n =>
        convert (((hasDerivAt_id y).pow n).const_mul
          (((n + 1 : ℕ) : ℝ) * nuA a (n + 1))) using 1 <;>
          simp [id]
        ring
  · intro n y hy
    have hy' : |y| < r := abs_lt.mpr ⟨hy.1, hy.2⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (n + 1)),
        abs_of_nonneg (nuA_nonneg ha (n + 1)), Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ ((n + 1 : ℕ) : ℝ) - 1 by push_cast; linarith)]
      calc
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * nuA a (n + 1) *
            |y| ^ (n + 1 - 2) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * 1 * r ^ (n + 1 - 2) := by
          have hn : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) ≤
              ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
          gcongr
          · exact nuA_nonneg ha (n + 1)
          · exact nuA_le_one ha (n + 1)
        _ ≤ r⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) := by
          cases n with
          | zero =>
              norm_num
              calc
                (1 : ℝ) ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
                _ = (r ^ 2)⁻¹ * r := by field_simp [hr0.ne']
          | succ n =>
              rw [show n + 1 + 1 - 2 = n by omega, pow_succ, pow_succ]
              field_simp [hr0.ne']
              rw [show n + 1 + 1 = n + 2 by omega, pow_add]
  · constructor <;> linarith
  · convert (hasSum_ite_eq 1 (nuA a 1)).summable using 1
    ext n
    by_cases hn : n = 1
    · subst n
      simp
    · cases n with
      | zero => simp
      | succ n =>
          have hn0 : n ≠ 0 := by omega
          rw [show n + 1 - 1 = n by omega, zero_pow hn0]
          simp [hn0]
  · constructor <;> linarith

private lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt x ^ 3 := by
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
    Real.rpow_mul_natCast hx, Real.sqrt_eq_rpow]

private lemma genFun_first_eq {a z : ℝ} (ha : 0 < a) (hz0 : 0 < z) (hz1 : z < 1) :
    (∑' n : ℕ, (n : ℝ) * nuA a n * z ^ (n - 1)) =
      (Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - z)) /
        (2 * a - 1 + Real.sqrt 3) := by
  have hx : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z) using 1
    · ext x
      rfl
    · ring
  have hr : HasDerivAt (fun x : ℝ => (1 - x) ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) * (1 - z) ^ (3 / 2 - 1 : ℝ) * (-1)) z := by
    exact (Real.hasDerivAt_rpow_const (x := 1 - z) (p := 3 / 2)
      (Or.inr (by norm_num))).comp z hx
  have hc : HasDerivAt
      (fun x : ℝ => (2 * a - 1 + Real.sqrt 3 * x + (1 - x) ^ (3 / 2 : ℝ)) /
        (2 * a - 1 + Real.sqrt 3))
      ((Real.sqrt 3 + (3 / 2 : ℝ) * (1 - z) ^ (3 / 2 - 1 : ℝ) * (-1)) /
        (2 * a - 1 + Real.sqrt 3)) z := by
    convert (((hasDerivAt_const z (2 * a - 1)).add
      ((hasDerivAt_id z).const_mul (Real.sqrt 3))).add hr).div_const
      (2 * a - 1 + Real.sqrt 3) using 1
    · ext x
      simp only [Pi.add_apply, id_eq]
    · ring
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hc
  have heq : genFunA a =ᶠ[𝓝 z]
      (fun x : ℝ => (2 * a - 1 + Real.sqrt 3 * x + (1 - x) ^ (3 / 2 : ℝ)) /
        (2 * a - 1 + Real.sqrt 3)) := by
    filter_upwards [Ioo_mem_nhds hz0 hz1] with x hx
    exact (genFun_hasSum ha hx.1.le hx.2.le).tsum_eq
  calc
    (∑' n : ℕ, (n : ℝ) * nuA a n * z ^ (n - 1)) = deriv (genFunA a) z :=
      (genFun_hasDerivAt ha hz0 hz1).deriv.symm
    _ = deriv (fun x : ℝ => (2 * a - 1 + Real.sqrt 3 * x + (1 - x) ^ (3 / 2 : ℝ)) /
        (2 * a - 1 + Real.sqrt 3)) z := heq.deriv_eq
    _ = _ := by
      convert hc.deriv using 1
      ring

private lemma genFun_second_eq {a z : ℝ} (ha : 0 < a) (hz0 : 0 < z) (hz1 : z < 1) :
    (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * nuA a n * z ^ (n - 2)) =
      3 / (4 * (2 * a - 1 + Real.sqrt 3) * Real.sqrt (1 - z)) := by
  have hx : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z) using 1
    · ext x
      rfl
    · ring
  have hs : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x))
      (-1 / (2 * Real.sqrt (1 - z))) z := by
    convert hx.sqrt (by linarith : 1 - z ≠ 0) using 1
  have hc : HasDerivAt
      (fun x : ℝ => (Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - x)) /
        (2 * a - 1 + Real.sqrt 3))
      ((3 / 2 : ℝ) / (2 * Real.sqrt (1 - z)) / (2 * a - 1 + Real.sqrt 3)) z := by
    convert (((hasDerivAt_const z (Real.sqrt 3)).sub
      (hs.const_mul (3 / 2 : ℝ))).div_const (2 * a - 1 + Real.sqrt 3)) using 1
    all_goals ring
  have heq : (fun x => ∑' n : ℕ, (n : ℝ) * nuA a n * x ^ (n - 1)) =ᶠ[𝓝 z]
      (fun x : ℝ => (Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - x)) /
        (2 * a - 1 + Real.sqrt 3)) := by
    filter_upwards [Ioo_mem_nhds hz0 hz1] with x hx
    exact genFun_first_eq ha hx.1 hx.2
  calc
    (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * nuA a n * z ^ (n - 2)) =
        deriv (fun x => ∑' n : ℕ, (n : ℝ) * nuA a n * x ^ (n - 1)) z :=
      (genFun_first_hasDerivAt ha hz0 hz1).deriv.symm
    _ = deriv (fun x : ℝ => (Real.sqrt 3 - (3 / 2 : ℝ) * Real.sqrt (1 - x)) /
        (2 * a - 1 + Real.sqrt 3)) z := heq.deriv_eq
    _ = _ := by
      rw [hc.deriv]
      field_simp [sqrt_three_pos.ne', (show 0 < 1 - z by linarith).ne']
      ring

private lemma first_power_sum {a z : ℝ} :
    (∑' n : ℕ, (n : ℝ) * nuA a n * z ^ n) =
      z * ∑' n : ℕ, (n : ℝ) * nuA a n * z ^ (n - 1) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]; ring

private lemma second_power_sum {a z : ℝ} :
    (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * nuA a n * z ^ n) =
      z ^ 2 * ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * nuA a n * z ^ (n - 2) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp
  | succ n =>
      cases n with
      | zero => simp
      | succ n =>
          rw [show n + 1 + 1 - 2 = n by omega]
          simp only [pow_succ]
          ring

private lemma genFun_eq {a z : ℝ} (ha : 0 < a) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    genFunA a z =
      (2 * a - 1 + Real.sqrt 3 * z + (1 - z) ^ (3 / 2 : ℝ)) /
        (2 * a - 1 + Real.sqrt 3) := by
  exact (genFun_hasSum ha hz0 hz1).tsum_eq

private lemma summable_first {a z : ℝ} (ha : 0 < a) (hz : |z| < 1) :
    Summable (fun n : ℕ => (n : ℝ) * nuA a n * z ^ n) := by
  apply Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one 1
    (r := |z|) (by simpa only [Real.norm_of_nonneg (abs_nonneg z)] using hz))
  intro n
  rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (nuA_nonneg ha n)]
  calc
    (n : ℝ) * nuA a n * |z| ^ n ≤ (n : ℝ) ^ 1 * |z| ^ n := by
      rw [pow_one]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg z) _)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (nuA_le_one ha n) (Nat.cast_nonneg n)

private lemma summable_second {a z : ℝ} (ha : 0 < a) (hz : |z| < 1) :
    Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * nuA a n * z ^ n) := by
  apply Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one 2
    (r := |z|) (by simpa only [Real.norm_of_nonneg (abs_nonneg z)] using hz))
  intro n
  cases n with
  | zero => simp
  | succ n =>
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (n + 1)),
        abs_of_nonneg (nuA_nonneg ha (n + 1)),
        abs_of_nonneg (show 0 ≤ ((n + 1 : ℕ) : ℝ) - 1 by push_cast; linarith)]
      calc
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * nuA a (n + 1) *
            |z| ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * |z| ^ (n + 1) := by
          have hn : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) ≤
              ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg z) _)
          calc
            ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * nuA a (n + 1) ≤
                ((n + 1 : ℕ) : ℝ) ^ 2 * nuA a (n + 1) :=
              mul_le_mul_of_nonneg_right hn (nuA_nonneg ha (n + 1))
            _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (nuA_le_one ha (n + 1)) (sq_nonneg _)
            _ = ((n + 1 : ℕ) : ℝ) ^ 2 := mul_one _

private lemma tilt_properties {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    0 < tiltParam a ∧ tiltParam a < 1 ∧
      HasSum (nuTilde a) 1 ∧ nuTildeMean a = 1 ∧
      3 * Real.sqrt (1 - tiltParam a) - Real.sqrt (1 - tiltParam a) ^ 3 =
        4 * (1 / 2 - a) := by
  have hden : 0 < 2 * a - 1 + Real.sqrt 3 := by linarith [sqrt_three_gt_one]
  have hc : Continuous fun t : ℝ => 3 * t - t ^ 3 := by fun_prop
  have him := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show 4 * (1 / 2 - a) ∈ Set.Icc ((fun t : ℝ => 3 * t - t ^ 3) 0)
      ((fun t : ℝ => 3 * t - t ^ 3) 1) by constructor <;> norm_num <;> linarith)
  obtain ⟨t, ht, hval⟩ := him
  have ht0 : 0 < t := by
    have ht0' : 0 ≤ t := ht.1
    have hne : t ≠ 0 := by
      intro h
      subst t
      norm_num at hval
      linarith
    exact ht0'.lt_of_ne hne.symm
  have ht1 : t < 1 := by
    have ht1' : t ≤ 1 := ht.2
    apply ht1'.lt_of_ne
    intro h
    subst t
    norm_num at hval
    linarith
  let l : ℝ := 1 - t ^ 2
  have hl0 : 0 < l := by dsimp [l]; nlinarith
  have hl1 : l < 1 := by dsimp [l]; nlinarith
  have hsl : Real.sqrt (1 - l) = t := by
    dsimp [l]
    rw [show 1 - (1 - t ^ 2) = t ^ 2 by ring, Real.sqrt_sq ht0.le]
  have hm : (∑' n : ℕ, (n : ℝ) * nuA a n * l ^ n) = genFunA a l := by
    rw [first_power_sum, genFun_first_eq ha0 hl0 hl1, genFun_eq ha0 hl0.le hl1.le,
      rpow_three_halves (show 0 ≤ 1 - l by linarith), hsl]
    field_simp [hden.ne']
    dsimp [l]
    nlinarith [hval]
  have hex : ∃ l : ℝ, 0 < l ∧ l < 1 ∧
      ∑' k : ℕ, (k : ℝ) * nuA a k * l ^ k = genFunA a l := ⟨l, hl0, hl1, hm⟩
  have heps := Classical.epsilon_spec (p := fun l : ℝ =>
    0 < l ∧ l < 1 ∧ ∑' k : ℕ, (k : ℝ) * nuA a k * l ^ k = genFunA a l) hex
  change 0 < tiltParam a ∧ tiltParam a < 1 ∧
    (∑' k : ℕ, (k : ℝ) * nuA a k * (tiltParam a) ^ k) = genFunA a (tiltParam a) at heps
  let T := Real.sqrt (1 - tiltParam a)
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hTsq : T ^ 2 = 1 - tiltParam a := Real.sq_sqrt (by linarith [heps.1, heps.2.1])
  have hFpos : 0 < genFunA a (tiltParam a) := by
    rw [genFunA]
    apply Summable.tsum_pos (genFun_hasSum ha0 heps.1.le heps.2.1.le).summable
      (fun i => mul_nonneg (nuA_nonneg ha0 i) (pow_nonneg heps.1.le _)) 0
    simp only [nuA, nuJS, pow_zero, mul_one]
    exact sub_pos.mpr (xi_lt_one ha0)
  have htotal : HasSum (nuTilde a) 1 := by
    have h := (genFun_hasSum ha0 heps.1.le heps.2.1.le).div_const
      (genFunA a (tiltParam a))
    convert h using 1
    · ext n
      rfl
    · rw [← genFun_eq ha0 heps.1.le heps.2.1.le, div_self hFpos.ne']
  have hmeanRaw : HasSum (fun n : ℕ => (n : ℝ) * nuA a n * (tiltParam a) ^ n)
      (genFunA a (tiltParam a)) := by
    have h := (summable_first ha0 (by rw [abs_of_pos heps.1]; exact heps.2.1)).hasSum
    rwa [heps.2.2] at h
  have hmean : nuTildeMean a = 1 := by
    have h := hmeanRaw.div_const (genFunA a (tiltParam a))
    have hm : HasSum (fun n : ℕ => (n : ℝ) * nuTilde a n) 1 := by
      convert h using 1
      · ext n
        simp only [nuTilde]
        ring
      · exact (div_self hFpos.ne').symm
    exact hm.tsum_eq
  have htilt : 3 * T - T ^ 3 = 4 * (1 / 2 - a) := by
    have hm := heps.2.2
    rw [first_power_sum, genFun_first_eq ha0 heps.1 heps.2.1,
      genFun_eq ha0 heps.1.le heps.2.1.le,
      rpow_three_halves (show 0 ≤ 1 - tiltParam a by linarith [heps.2.1])] at hm
    change tiltParam a * ((Real.sqrt 3 - 3 / 2 * T) /
      (2 * a - 1 + Real.sqrt 3)) = (2 * a - 1 + Real.sqrt 3 * tiltParam a + T ^ 3) /
        (2 * a - 1 + Real.sqrt 3) at hm
    have hL : tiltParam a = 1 - T ^ 2 := by linarith [hTsq]
    rw [hL] at hm
    field_simp [hden.ne'] at hm
    nlinarith [hm]
  exact ⟨heps.1, heps.2.1, htotal, hmean, by simpa [T] using htilt⟩

private lemma genFun_tilt_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    0 < genFunA a (tiltParam a) := by
  have h := tilt_properties ha0 ha1
  rw [genFunA]
  apply Summable.tsum_pos (genFun_hasSum ha0 h.1.le h.2.1.le).summable
    (fun i => mul_nonneg (nuA_nonneg ha0 i) (pow_nonneg h.1.le _)) 0
  simp only [nuA, nuJS, pow_zero, mul_one]
  exact sub_pos.mpr (xi_lt_one ha0)

private lemma variance_formula {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    sigmaTildeSq a = (tiltParam a) ^ 2 *
      (3 / (4 * (2 * a - 1 + Real.sqrt 3) * Real.sqrt (1 - tiltParam a))) /
        genFunA a (tiltParam a) ∧ 0 < sigmaTildeSq a := by
  have hp := tilt_properties ha0 ha1
  let l := tiltParam a
  let T := Real.sqrt (1 - l)
  let D := 2 * a - 1 + Real.sqrt 3
  let F := genFunA a l
  let V := l ^ 2 * (3 / (4 * D * T)) / F
  have hF : 0 < F := genFun_tilt_pos ha0 ha1
  have hl : |l| < 1 := by rw [abs_of_pos hp.1]; exact hp.2.1
  have hs : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * nuA a n * l ^ n)
      (l ^ 2 * (3 / (4 * D * T))) := by
    have h := (summable_second ha0 hl).hasSum
    rw [second_power_sum, genFun_second_eq ha0 hp.1 hp.2.1] at h
    exact h
  have hst : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * nuTilde a n) V := by
    have h := hs.div_const F
    convert h using 1
    ext n
    simp only [nuTilde, F, l]
    ring
  have hm : HasSum (fun n : ℕ => (n : ℝ) * nuTilde a n) 1 := by
    have hsum : Summable (fun n : ℕ => (n : ℝ) * nuTilde a n) := by
      have h := (summable_first ha0 hl).div_const F
      convert h using 1
      ext n
      simp only [nuTilde]
      ring
    have heq : (∑' n : ℕ, (n : ℝ) * nuTilde a n) = 1 := hp.2.2.2.1
    rw [← heq]
    exact hsum.hasSum
  have hv : HasSum (fun n : ℕ => ((n : ℝ) - 1) ^ 2 * nuTilde a n) V := by
    convert (hst.sub hm).add hp.2.2.1 using 1
    · ext n
      ring
    · dsimp [V]
      ring
  have hmean : nuTildeMean a = 1 := hp.2.2.2.1
  have hEq : sigmaTildeSq a = V := by
    change (∑' k : ℕ, ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k) = V
    rw [hmean]
    exact hv.tsum_eq
  constructor
  · exact hEq
  · rw [hEq]
    have hT : 0 < T := Real.sqrt_pos.2 (sub_pos.mpr hp.2.1)
    have hD : 0 < D := by dsimp [D]; linarith [sqrt_three_gt_one]
    exact div_pos (mul_pos (pow_pos hp.1 2) (by positivity)) hF

private lemma even_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    0 ≤ nuTildeEven a ∧ nuTildeEven a ≤ 1 := by
  have hp := tilt_properties ha0 ha1
  have hF := genFun_tilt_pos ha0 ha1
  have hn (n : ℕ) : 0 ≤ nuTilde a n :=
    div_nonneg (mul_nonneg (nuA_nonneg ha0 n) (pow_nonneg hp.1.le _)) hF.le
  have hs : Summable (fun k : ℕ => if k % 2 = 0 then nuTilde a k else 0) := by
    apply Summable.of_nonneg_of_le (f := nuTilde a)
      (g := fun k : ℕ => if k % 2 = 0 then nuTilde a k else 0)
    · intro n
      by_cases h : n % 2 = 0 <;> simp [h, hn n]
    · intro n
      by_cases h : n % 2 = 0 <;> simp [h, hn n]
    · exact hp.2.2.1.summable
  constructor
  · exact tsum_nonneg fun n => by by_cases h : n % 2 = 0 <;> simp [h, hn n]
  · rw [← hp.2.2.1.tsum_eq]
    exact Summable.tsum_le_tsum (fun n => by by_cases h : n % 2 = 0 <;> simp [h, hn n])
      hs hp.2.2.1.summable

public theorem theorem_1_3_aux :
    IsEquivalent (𝓝[>] (1 / 2 : ℝ)) Ca (fun a => 2 / Real.sqrt 3 * (a - 1 / 2)) ∧
      IsEquivalent (𝓝[<] (1 / 2 : ℝ)) Ca
        (fun a => (3 : ℝ) ^ (3 / 4 : ℝ) / 8 * (1 / 2 - a) ^ (-(1 / 2 : ℝ))) := by
  constructor
  · apply isEquivalent_of_tendsto_one
    have heq : (fun a => Ca a / (2 / Real.sqrt 3 * (a - 1 / 2))) =ᶠ[𝓝[>] (1 / 2 : ℝ)]
        (fun a => Real.sqrt 3 / (Real.sqrt 3 - 1 + 2 * a)) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : (1 / 2 : ℝ) < a := ha
      simp only [Ca, ha', ↓reduceIte]
      have hd : 0 < a - 1 / 2 := sub_pos.mpr ha
      have hD : 0 < Real.sqrt 3 - 1 + 2 * a := by
        have ha' : (1 / 2 : ℝ) < a := ha
        linarith [sqrt_three_gt_one]
      field_simp [hd.ne', sqrt_three_pos.ne', hD.ne',
        (show -1 + 2 * a ≠ 0 by linarith)]
      exact div_self (by linarith : 2 * a - 1 ≠ 0)
    have hc : ContinuousAt (fun a : ℝ => Real.sqrt 3 / (Real.sqrt 3 - 1 + 2 * a))
        (1 / 2) := by
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      norm_num [sqrt_three_pos.ne']
    have ht : Tendsto (fun a : ℝ => Real.sqrt 3 / (Real.sqrt 3 - 1 + 2 * a))
        (𝓝[>] (1 / 2 : ℝ)) (𝓝 1) := by
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
      norm_num
    exact ht.congr' heq.symm
  · let L := 𝓝[<] (1 / 2 : ℝ)
    let T : ℝ → ℝ := fun a => Real.sqrt (1 - tiltParam a)
    let V : ℝ → ℝ := sigmaTildeSq
    let E : ℝ → ℝ := nuTildeEven
    let K : ℝ := 3 / (4 * Real.sqrt 3)
    let δ : ℝ → ℝ := fun a => 1 / 2 - a
    have hev : ∀ᶠ a in L, 0 < a ∧ a < 1 / 2 := by
      have hp : Set.Ioi (0 : ℝ) ∈ 𝓝 (1 / 2 : ℝ) := Ioi_mem_nhds (by norm_num)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hp] with a ha ha0
      exact ⟨ha0, ha⟩
    have hδ0 : ∀ᶠ a in L, 0 < δ a := by
      filter_upwards [hev] with a ha
      exact sub_pos.mpr ha.2
    have hT0 : ∀ᶠ a in L, 0 < T a := by
      filter_upwards [hev] with a ha
      exact Real.sqrt_pos.2 (sub_pos.mpr (tilt_properties ha.1 ha.2).2.1)
    have hV0 : ∀ᶠ a in L, 0 < V a := by
      filter_upwards [hev] with a ha
      exact (variance_formula ha.1 ha.2).2
    have hc : ∀ᶠ a in L, 3 * T a - T a ^ 3 = 4 * δ a := by
      filter_upwards [hev] with a ha
      exact (tilt_properties ha.1 ha.2).2.2.2.2
    have hδ : Tendsto δ L (𝓝 0) := by
      have h : Tendsto (fun a : ℝ => 1 / 2 - a) (𝓝 (1 / 2 : ℝ)) (𝓝 (1 / 2 - 1 / 2)) :=
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_id
      have h' : Tendsto (fun a : ℝ => 1 / 2 - a) L (𝓝 (1 / 2 - 1 / 2)) :=
        h.mono_left nhdsWithin_le_nhds
      simpa [δ] using h'
    have hTle : ∀ᶠ a in L, T a ≤ 2 * δ a := by
      filter_upwards [hev, hT0, hc] with a ha hTa hca
      have hTle1 : T a ≤ 1 := by
        have hs := Real.sq_sqrt (show 0 ≤ 1 - tiltParam a by
          linarith [(tilt_properties ha.1 ha.2).1, (tilt_properties ha.1 ha.2).2.1])
        change T a ^ 2 = 1 - tiltParam a at hs
        nlinarith [Real.sqrt_nonneg (1 - tiltParam a), (tilt_properties ha.1 ha.2).1]
      have hnonneg : 0 ≤ T a - T a ^ 3 := by
        have hf : T a - T a ^ 3 = T a * (1 - T a ^ 2) := by ring
        rw [hf]
        exact mul_nonneg hTa.le (by nlinarith)
      nlinarith
    have hTz : Tendsto T L (𝓝 0) := by
      apply squeeze_zero' (hT0.mono fun a h => h.le) hTle
      simpa using hδ.const_mul 2
    have hTe : IsEquivalent L T (fun a => (4 / 3 : ℝ) * δ a) := by
      apply isEquivalent_of_tendsto_one
      have heq : (fun a => T a / ((4 / 3 : ℝ) * δ a)) =ᶠ[L]
          (fun a => 3 / (3 - T a ^ 2)) := by
        filter_upwards [hT0, hδ0, hc] with a hTa hδa hca
        have h3 : 0 < 3 - T a ^ 2 := by
          have hf : T a * (3 - T a ^ 2) = 4 * δ a := by nlinarith
          have hp : 0 < T a * (3 - T a ^ 2) := by rw [hf]; positivity
          exact (mul_pos_iff_of_pos_left hTa).mp hp
        field_simp [hTa.ne', hδa.ne', h3.ne']
        nlinarith [hca]
      have ht : Tendsto (fun a => 3 / (3 - T a ^ 2)) L (𝓝 1) := by
        have hd : Tendsto (fun a => 3 - T a ^ 2) L (𝓝 (3 - 0 ^ 2)) :=
          tendsto_const_nhds.sub (hTz.pow 2)
        have hq : Tendsto (fun a => 3 / (3 - T a ^ 2)) L (𝓝 (3 / (3 - 0 ^ 2))) :=
          (tendsto_const_nhds (x := (3 : ℝ))).div hd (by norm_num)
        convert hq using 1
        norm_num
      exact ht.congr' heq.symm
    have hlam : Tendsto (tiltParam) L (𝓝 1) := by
      have heq : tiltParam =ᶠ[L] (fun a => 1 - T a ^ 2) := by
        filter_upwards [hev] with a ha
        have h := (tilt_properties ha.1 ha.2)
        have hs := Real.sq_sqrt (show 0 ≤ 1 - tiltParam a by linarith [h.1, h.2.1])
        change T a ^ 2 = 1 - tiltParam a at hs
        linarith
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hTz.pow 2)
      simpa using ht.congr' heq.symm
    have hN : Tendsto (fun a => 2 * a - 1 + Real.sqrt 3 * tiltParam a + T a ^ 3)
        L (𝓝 (Real.sqrt 3)) := by
      have ha : Tendsto (fun a : ℝ => 2 * a - 1) L (𝓝 0) := by
        have h : Tendsto (fun a : ℝ => 2 * a - 1) (𝓝 (1 / 2 : ℝ))
            (𝓝 (2 * (1 / 2 : ℝ) - 1)) := (tendsto_id.const_mul 2).sub_const 1
        have h' : Tendsto (fun a : ℝ => 2 * a - 1) L (𝓝 (2 * (1 / 2 : ℝ) - 1)) :=
          h.mono_left nhdsWithin_le_nhds
        simpa using h'
      have ht : Tendsto (fun a => 2 * a - 1 + Real.sqrt 3 * tiltParam a + T a ^ 3) L
          (𝓝 (0 + (Real.sqrt 3 * 1 + 0 ^ 3))) := by
        convert ha.add (((tendsto_const_nhds (x := Real.sqrt 3)).mul hlam).add
          (hTz.pow 3)) using 1
        funext a
        ring
      have hlim : 0 + (Real.sqrt 3 * 1 + 0 ^ 3) = Real.sqrt 3 := by norm_num
      rw [hlim] at ht
      apply ht.congr'
      filter_upwards [] with a
      ring
    have hvar : ∀ᶠ a in L, V a = (tiltParam a) ^ 2 *
        (3 / (4 * (2 * a - 1 + Real.sqrt 3) * T a)) / genFunA a (tiltParam a) := by
      filter_upwards [hev] with a ha
      exact (variance_formula ha.1 ha.2).1
    have hprod : Tendsto (fun a => V a * T a) L (𝓝 K) := by
      have heq : (fun a => V a * T a) =ᶠ[L]
          (fun a => 3 * tiltParam a ^ 2 /
            (4 * (2 * a - 1 + Real.sqrt 3 * tiltParam a + T a ^ 3))) := by
        filter_upwards [hev, hvar, hT0] with a ha hv hTa
        have hF := genFun_tilt_pos ha.1 ha.2
        rw [hv, genFun_eq ha.1 (tilt_properties ha.1 ha.2).1.le
          (tilt_properties ha.1 ha.2).2.1.le,
          rpow_three_halves (show 0 ≤ 1 - tiltParam a by
            linarith [(tilt_properties ha.1 ha.2).2.1])]
        have hD : 0 < 2 * a - 1 + Real.sqrt 3 := by linarith [sqrt_three_gt_one]
        field_simp [hF.ne', hD.ne', hTa.ne']
        ring
      have ht : Tendsto (fun a => 3 * tiltParam a ^ 2 /
          (4 * (2 * a - 1 + Real.sqrt 3 * tiltParam a + T a ^ 3))) L
          (𝓝 (3 * 1 ^ 2 / (4 * Real.sqrt 3))) :=
        ((tendsto_const_nhds (x := (3 : ℝ))).mul (hlam.pow 2)).div
          ((tendsto_const_nhds (x := (4 : ℝ))).mul hN)
          (mul_ne_zero (by norm_num) sqrt_three_pos.ne')
      have hlim : 3 * 1 ^ 2 / (4 * Real.sqrt 3) = 3 / (4 * Real.sqrt 3) := by ring
      rw [hlim] at ht
      exact ht.congr' heq.symm
    have hVe : IsEquivalent L V (fun a => K / T a) := by
      apply isEquivalent_of_tendsto_one
      have heq : (fun a => V a / (K / T a)) =ᶠ[L] (fun a => V a * T a / K) := by
        filter_upwards [hT0] with a hTa
        have hK : 0 < K := by dsimp [K]; positivity
        field_simp [hTa.ne', hK.ne']
      have hK : 0 < K := by dsimp [K]; positivity
      have ht := hprod.div_const K
      rw [div_self hK.ne'] at ht
      exact ht.congr' heq.symm
    have hE : ∀ᶠ a in L, 0 ≤ E a ∧ E a ≤ 1 := by
      filter_upwards [hev] with a ha
      exact even_bounds ha.1 ha.2
    have hEV : Tendsto (fun a => E a / V a) L (𝓝 0) := by
      have hK : 0 < K := by dsimp [K]; positivity
      have hlow : ∀ᶠ a in L, K / 2 < V a * T a :=
        (tendsto_order.1 hprod).1 _ (by exact half_lt_self hK)
      apply squeeze_zero' (g := fun a => 2 * T a / K)
      · filter_upwards [hE, hV0] with a hE hV
        exact div_nonneg hE.1 hV.le
      · filter_upwards [hE, hV0, hT0, hlow] with a hE hV hT hl
        rw [div_le_div_iff₀ hV (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hE.2 hK.le]
      · simpa using (hTz.const_mul 2).div_const K
    have hCaE : IsEquivalent L Ca (fun a => Real.sqrt (V a) / 2) := by
      apply isEquivalent_of_tendsto_one
      have heq : (fun a => Ca a / (Real.sqrt (V a) / 2)) =ᶠ[L]
          (fun a => 1 + E a / V a) := by
        filter_upwards [hev, hV0, hδ0] with a ha hV hδa
        have hna : ¬1 / 2 < a := not_lt.mpr ha.2.le
        simp only [Ca, hna, ha.2, ↓reduceIte]
        change (2 / Real.sqrt (sigmaTildeSq a) *
          (1 / 4 * (sigmaTildeSq a + nuTildeEven a))) /
            (Real.sqrt (sigmaTildeSq a) / 2) =
          1 + nuTildeEven a / sigmaTildeSq a
        have hs : Real.sqrt (sigmaTildeSq a) ^ 2 = sigmaTildeSq a :=
          Real.sq_sqrt (show 0 ≤ sigmaTildeSq a from hV.le)
        field_simp [hV.ne', (Real.sqrt_pos.2 hV).ne', hs]
        rw [hs]
        have hS : sigmaTildeSq a ≠ 0 := hV.ne'
        field_simp [hS]
        ring
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).add hEV
      change Tendsto (fun a => Ca a / (Real.sqrt (V a) / 2)) L (𝓝 1)
      simpa only [add_zero] using ht.congr' heq.symm
    have hVr : IsEquivalent L (fun a => Real.sqrt (V a))
        (fun a => Real.sqrt K / Real.sqrt (T a)) := by
      have hr := hVe.rpow (fun a => div_nonneg (by dsimp [K]; positivity) (Real.sqrt_nonneg _))
        (r := (1 / 2 : ℝ))
      change IsEquivalent L (fun a => (V a) ^ (1 / 2 : ℝ))
        (fun a => (K / T a) ^ (1 / 2 : ℝ)) at hr
      have hK0 : 0 ≤ K := by
        change 0 ≤ (3 : ℝ) / (4 * Real.sqrt 3)
        positivity
      have heq : (fun a => (K / T a) ^ (1 / 2 : ℝ)) =ᶠ[L]
          (fun a => K ^ (1 / 2 : ℝ) / (T a) ^ (1 / 2 : ℝ)) := by
        filter_upwards [] with a
        exact Real.div_rpow hK0 (Real.sqrt_nonneg _) (1 / 2 : ℝ)
      simpa only [Real.sqrt_eq_rpow] using hr.congr_right heq
    have hTr : IsEquivalent L (fun a => Real.sqrt (T a))
        (fun a => Real.sqrt ((4 / 3 : ℝ) * |δ a|)) := by
      have habs : (fun a => (4 / 3 : ℝ) * δ a) =ᶠ[L] (fun a => (4 / 3 : ℝ) * |δ a|) :=
        hδ0.mono fun a ha => by dsimp; rw [abs_of_pos ha]
      have ht := hTe.congr_right habs
      have hr := ht.rpow (fun a => by positivity) (r := (1 / 2 : ℝ))
      change IsEquivalent L (fun a => (T a) ^ (1 / 2 : ℝ))
        (fun a => ((4 / 3 : ℝ) * |δ a|) ^ (1 / 2 : ℝ)) at hr
      simpa only [Real.sqrt_eq_rpow] using hr
    have hmain : IsEquivalent L Ca
        (fun a => (1 / 2 : ℝ) * (Real.sqrt K / Real.sqrt ((4 / 3 : ℝ) * |δ a|))) := by
      apply hCaE.trans
      have hb := hVr.trans ((IsEquivalent.refl (u := fun _ : ℝ => Real.sqrt K)).div hTr)
      have hh := hb.mul (IsEquivalent.refl (u := fun _ : ℝ => (1 / 2 : ℝ)))
      have hc : IsEquivalent L (fun a => Real.sqrt (V a) / 2)
          (fun a => (1 / 2 : ℝ) * (Real.sqrt K / Real.sqrt ((4 / 3 : ℝ) * |δ a|))) := by
        apply hh.congr'
        · filter_upwards [] with a
          dsimp
          ring
        · filter_upwards [] with a
          dsimp
          ring
      exact hc
    apply hmain.congr_right
    have hKroot : Real.sqrt K = (3 : ℝ) ^ (1 / 4 : ℝ) / 2 := by
      have hp : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num [Real.sqrt_eq_rpow]
      have hs : ((3 : ℝ) ^ (1 / 4 : ℝ) / 2) ^ 2 = K := by
        rw [div_pow, hp]
        dsimp [K]
        field_simp [sqrt_three_pos.ne']
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hc := congrArg Real.sqrt hs
      rw [Real.sqrt_sq (by positivity)] at hc
      exact hc.symm
    filter_upwards [hδ0] with a hδa
    have h4root : Real.sqrt ((4 / 3 : ℝ) * δ a) = 2 / Real.sqrt 3 * Real.sqrt (δ a) := by
      have hs : (2 / Real.sqrt 3 * Real.sqrt (δ a)) ^ 2 = (4 / 3 : ℝ) * δ a := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt hδa.le]
        field_simp [sqrt_three_pos.ne']
        ring
      have hc := congrArg Real.sqrt hs
      rw [Real.sqrt_sq (by positivity)] at hc
      exact hc.symm
    rw [abs_of_pos hδa]
    rw [hKroot, h4root, Real.rpow_neg hδa.le, ← Real.sqrt_eq_rpow]
    have hp : (3 : ℝ) ^ (3 / 4 : ℝ) = (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      norm_num
    rw [hp, ← Real.sqrt_eq_rpow]
    field_simp [sqrt_three_pos.ne', (Real.sqrt_pos.2 hδa).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne']
    ring

end PercolationLooptrees.Proofs.Theorem13
