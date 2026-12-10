module

public import PercolationLooptrees.Defs.UIPT
public import PercolationLooptrees.Proofs.Proposition3_2
public import PercolationLooptrees.Proofs.Corollary6_7
public import PercolationLooptrees.Proofs.Shared.HullWeights
public import PercolationLooptrees.Proofs.Shared.LibraryBridge
public import PercolationLooptrees.Proofs.Shared.HullSupport
public import PercolationLooptrees.Proofs.Shared.LocalMeasurability
public import PercolationLooptrees.Proofs.Shared.RealizationMeasurable
public import PercolationLooptrees.Proofs.Proposition42
public import PercolationLooptrees.Proofs.Proposition42Zero
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Binomial concentration for the joint form of Theorem 1.1

This file proves the deterministic negative-binomial averaging lemma used by TH-3.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Multitype.TwoType BGW.Looptrees MeasureTheory Filter Topology Asymptotics
open scoped BigOperators ENNReal

namespace PercolationLooptrees.Proofs.Theorem11Joint

private def nbWeight (n m : ℕ) : ℝ :=
  ((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m)

private lemma nbWeight_nonneg (n m : ℕ) : 0 ≤ nbWeight n m := by
  unfold nbWeight
  positivity

private lemma hasSum_nbWeight_mul_pow (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    HasSum (fun m => nbWeight n m * r ^ m)
      ((1 / 2 : ℝ) ^ n / (1 - r / 2) ^ (n + 1)) := by
  have hr : ‖r / 2‖ < 1 := by
    rw [norm_div, Real.norm_of_nonneg hr0]
    norm_num
    linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) n hr).mul_left
    ((1 / 2 : ℝ) ^ n)
  convert h using 1
  · funext m
    simp only [nbWeight]
    rw [show n + m = m + n by omega]
    field_simp
    ring
  · simp [div_eq_mul_inv]

private lemma summable_nbWeight_mul_pow (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    Summable (fun m => nbWeight n m * r ^ m) :=
  (hasSum_nbWeight_mul_pow n hr0 hr2).summable

private lemma tsum_nbWeight_mul_pow (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    (∑' m, nbWeight n m * r ^ m) = (1 / 2 : ℝ) ^ n / (1 - r / 2) ^ (n + 1) :=
  (hasSum_nbWeight_mul_pow n hr0 hr2).tsum_eq

private lemma hasSum_nbWeight (n : ℕ) : HasSum (nbWeight n) 2 := by
  have h := hasSum_nbWeight_mul_pow n (r := 1) zero_le_one (by norm_num)
  convert h using 1
  · simp
  · rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, pow_succ]
    field_simp

private lemma summable_nbWeight (n : ℕ) : Summable (nbWeight n) :=
  (hasSum_nbWeight n).summable

private lemma tsum_nbWeight (n : ℕ) : ∑' m, nbWeight n m = 2 :=
  (hasSum_nbWeight n).tsum_eq

private lemma leftChernoffBase_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < ((1 + ρ) / 2) ^ (-ρ) / (2 - (1 + ρ) / 2) := by
  have ht : (0 : ℝ) < (1 + ρ) / 2 := by linarith
  have hd : (0 : ℝ) < 2 - (1 + ρ) / 2 := by linarith
  positivity

private lemma leftChernoffBase_lt_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ((1 + ρ) / 2) ^ (-ρ) / (2 - (1 + ρ) / 2) < 1 := by
  let t : ℝ := (1 + ρ) / 2
  let d : ℝ := 2 - t
  have ht : 0 < t := by dsimp [t]; linarith
  have hd : 0 < d := by dsimp [d, t]; linarith
  have hq : 0 < t ^ (-ρ) / d := by positivity
  apply (Real.log_neg_iff hq).mp
  rw [Real.log_div (Real.rpow_pos_of_pos ht _).ne' hd.ne', Real.log_rpow ht]
  have h1 : -Real.log t ≤ t⁻¹ - 1 := by
    simpa only [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  have h2 : -Real.log d ≤ d⁻¹ - 1 := by
    simpa only [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  have htinv : t⁻¹ = 2 / (1 + ρ) := by dsimp [t]; field_simp
  have hdinv : d⁻¹ = 2 / (3 - ρ) := by dsimp [d, t]; field_simp; ring
  calc
    -ρ * Real.log t - Real.log d = ρ * (-Real.log t) + (-Real.log d) := by ring
    _ ≤ ρ * (t⁻¹ - 1) + (d⁻¹ - 1) := by gcongr
    _ = -(1 - ρ) ^ 3 / ((1 + ρ) * (3 - ρ)) := by
      rw [htinv, hdinv]
      have h1ρ : (1 + ρ) ≠ 0 := by linarith
      have h3ρ : (3 - ρ) ≠ 0 := by linarith
      field_simp [h1ρ, h3ρ]
      ring
    _ < 0 := by
      apply div_neg_of_neg_of_pos
      · exact neg_lt_zero.mpr (pow_pos (sub_pos.mpr hρ1) 3)
      · exact mul_pos (by linarith) (by linarith)

private lemma rightChernoffBase_pos {σ : ℝ} (hσ : 1 < σ) :
    0 < (1 + (σ - 1) / (2 * σ)) ^ (-σ) / (2 - (1 + (σ - 1) / (2 * σ))) := by
  have hσ0 : 0 < σ := by linarith
  let t : ℝ := 1 + (σ - 1) / (2 * σ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hd : 0 < 2 - t := by
    dsimp [t]
    have : (σ - 1) / (2 * σ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  change 0 < t ^ (-σ) / (2 - t)
  positivity

private lemma rightChernoffBase_lt_one {σ : ℝ} (hσ : 1 < σ) :
    (1 + (σ - 1) / (2 * σ)) ^ (-σ) / (2 - (1 + (σ - 1) / (2 * σ))) < 1 := by
  have hσ0 : 0 < σ := by linarith
  let e : ℝ := (σ - 1) / (2 * σ)
  let t : ℝ := 1 + e
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e < 1 := by
    dsimp [e]
    rw [div_lt_one (by positivity)]
    linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hd : 0 < 2 - t := by dsimp [t]; linarith
  have hbern : 1 + σ * e ≤ t ^ σ := by
    dsimp [t]
    exact one_add_mul_self_le_rpow_one_add (by linarith) hσ.le
  have hse : σ * e = (σ - 1) / 2 := by
    dsimp [e]
    field_simp
  have hprod : 1 < (1 + σ * e) * (2 - t) := by
    have ht' : 2 - t = 1 - e := by dsimp [t]; ring
    rw [ht', hse]
    have he' : 0 < (σ - 1) / 2 := by positivity
    nlinarith [sq_pos_of_pos he']
  have htd : 1 < t ^ σ * (2 - t) :=
    hprod.trans_le (mul_le_mul_of_nonneg_right hbern hd.le)
  change t ^ (-σ) / (2 - t) < 1
  rw [div_lt_one hd, Real.rpow_neg ht.le,
    inv_lt_iff_one_lt_mul₀' (Real.rpow_pos_of_pos ht σ)]
  exact htd

private lemma tsum_leftTail_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    (∑' m : ℕ, if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) ≤
      2 * (2 - (1 + ρ) / 2)⁻¹ *
        (((1 + ρ) / 2) ^ (-ρ) / (2 - (1 + ρ) / 2)) ^ n := by
  let t : ℝ := (1 + ρ) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have ht2 : t < 2 := by linarith
  have hs : Summable (fun m => t ^ (-ρ * (n : ℝ)) * (nbWeight n m * t ^ m)) :=
    (summable_nbWeight_mul_pow n ht.le ht2).mul_left _
  have hpoint (m : ℕ) : (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) ≤
      t ^ (-ρ * (n : ℝ)) * (nbWeight n m * t ^ m) := by
    split_ifs with hm
    · have hbase : (1 : ℝ) ≤ t ^ (-ρ * (n : ℝ)) * t ^ (m : ℝ) := by
        rw [← Real.rpow_add ht]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le (by linarith)
      calc
        nbWeight n m = 1 * nbWeight n m := by ring
        _ ≤ (t ^ (-ρ * (n : ℝ)) * t ^ (m : ℝ)) * nbWeight n m :=
          mul_le_mul_of_nonneg_right hbase (nbWeight_nonneg n m)
        _ = t ^ (-ρ * (n : ℝ)) * (nbWeight n m * t ^ m) := by
          rw [Real.rpow_natCast]
          ring
    · exact mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg (nbWeight_nonneg n m) (by positivity))
  have hleft : Summable (fun m : ℕ => if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) :=
    Summable.of_nonneg_of_le
      (fun m => by split_ifs; exact nbWeight_nonneg n m; exact le_rfl) hpoint hs
  have hqpow : (t ^ (-ρ) / (2 - t)) ^ n = t ^ (-ρ * (n : ℝ)) / (2 - t) ^ n := by
    calc
      (t ^ (-ρ) / (2 - t)) ^ n = (t ^ (-ρ) / (2 - t)) ^ (n : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = (t ^ (-ρ)) ^ (n : ℝ) / (2 - t) ^ (n : ℝ) :=
        Real.div_rpow (Real.rpow_nonneg ht.le _) (by positivity) _
      _ = (t ^ (-ρ)) ^ n / (2 - t) ^ n := by rw [Real.rpow_natCast, Real.rpow_natCast]
      _ = t ^ (-ρ * (n : ℝ)) / (2 - t) ^ n := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  calc
    (∑' m : ℕ, if (m : ℝ) ≤ ρ * n then nbWeight n m else 0)
        ≤ ∑' m, t ^ (-ρ * (n : ℝ)) * (nbWeight n m * t ^ m) :=
      hleft.tsum_le_tsum hpoint hs
    _ = t ^ (-ρ * (n : ℝ)) * ((1 / 2 : ℝ) ^ n / (1 - t / 2) ^ (n + 1)) := by
      rw [tsum_mul_left, tsum_nbWeight_mul_pow n ht.le ht2]
    _ = 2 * (2 - t)⁻¹ * (t ^ (-ρ) / (2 - t)) ^ n := by
      rw [hqpow, show 1 - t / 2 = (2 - t) / 2 by ring, div_pow, div_pow]
      field_simp
      ring

private lemma tsum_rightTail_le {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    (∑' m : ℕ, if σ * n ≤ (m : ℝ) then nbWeight n m else 0) ≤
      2 * (2 - (1 + (σ - 1) / (2 * σ)))⁻¹ *
        ((1 + (σ - 1) / (2 * σ)) ^ (-σ) /
          (2 - (1 + (σ - 1) / (2 * σ)))) ^ n := by
  have hσ0 : 0 < σ := by linarith
  let t : ℝ := 1 + (σ - 1) / (2 * σ)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 < t := by
    dsimp [t]
    have he : 0 < (σ - 1) / (2 * σ) := div_pos (by linarith) (by positivity)
    linarith
  have ht2 : t < 2 := by
    dsimp [t]
    have he : (σ - 1) / (2 * σ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hs : Summable (fun m => t ^ (-σ * (n : ℝ)) * (nbWeight n m * t ^ m)) :=
    (summable_nbWeight_mul_pow n ht.le ht2).mul_left _
  have hpoint (m : ℕ) : (if σ * n ≤ (m : ℝ) then nbWeight n m else 0) ≤
      t ^ (-σ * (n : ℝ)) * (nbWeight n m * t ^ m) := by
    split_ifs with hm
    · have hbase : (1 : ℝ) ≤ t ^ (-σ * (n : ℝ)) * t ^ (m : ℝ) := by
        rw [← Real.rpow_add ht]
        exact Real.one_le_rpow ht1.le (by linarith)
      calc
        nbWeight n m = 1 * nbWeight n m := by ring
        _ ≤ (t ^ (-σ * (n : ℝ)) * t ^ (m : ℝ)) * nbWeight n m :=
          mul_le_mul_of_nonneg_right hbase (nbWeight_nonneg n m)
        _ = t ^ (-σ * (n : ℝ)) * (nbWeight n m * t ^ m) := by
          rw [Real.rpow_natCast]
          ring
    · exact mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg (nbWeight_nonneg n m) (by positivity))
  have hleft : Summable (fun m : ℕ => if σ * n ≤ (m : ℝ) then nbWeight n m else 0) :=
    Summable.of_nonneg_of_le
      (fun m => by split_ifs; exact nbWeight_nonneg n m; exact le_rfl) hpoint hs
  have hqpow : (t ^ (-σ) / (2 - t)) ^ n = t ^ (-σ * (n : ℝ)) / (2 - t) ^ n := by
    calc
      (t ^ (-σ) / (2 - t)) ^ n = (t ^ (-σ) / (2 - t)) ^ (n : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = (t ^ (-σ)) ^ (n : ℝ) / (2 - t) ^ (n : ℝ) :=
        Real.div_rpow (Real.rpow_nonneg ht.le _) (by positivity) _
      _ = (t ^ (-σ)) ^ n / (2 - t) ^ n := by rw [Real.rpow_natCast, Real.rpow_natCast]
      _ = t ^ (-σ * (n : ℝ)) / (2 - t) ^ n := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  calc
    (∑' m : ℕ, if σ * n ≤ (m : ℝ) then nbWeight n m else 0)
        ≤ ∑' m, t ^ (-σ * (n : ℝ)) * (nbWeight n m * t ^ m) :=
      hleft.tsum_le_tsum hpoint hs
    _ = t ^ (-σ * (n : ℝ)) * ((1 / 2 : ℝ) ^ n / (1 - t / 2) ^ (n + 1)) := by
      rw [tsum_mul_left, tsum_nbWeight_mul_pow n ht.le ht2]
    _ = 2 * (2 - t)⁻¹ * (t ^ (-σ) / (2 - t)) ^ n := by
      rw [hqpow, show 1 - t / 2 = (2 - t) / 2 by ring, div_pow, div_pow]
      field_simp
      ring

/-- A Chernoff bound for the remote right tail, with an extra exponential factor. -/
private lemma tsum_farRight_le (n : ℕ) :
    (∑' m : ℕ, if 2 * n ≤ m then nbWeight n m * (21 / 20 : ℝ) ^ m else 0) ≤
      (100 / 37 : ℝ) * (625 / 666 : ℝ) ^ n := by
  let r : ℝ := 21 / 20
  let t : ℝ := 63 / 50
  have hr0 : 0 ≤ r := by norm_num [r]
  have ht0 : 0 ≤ t := by norm_num [t]
  have ht2 : t < 2 := by norm_num [t]
  have hs : Summable (fun m => (25 / 36 : ℝ) ^ n * (nbWeight n m * t ^ m)) :=
    (summable_nbWeight_mul_pow n ht0 ht2).mul_left _
  have hpoint (m : ℕ) :
      (if 2 * n ≤ m then nbWeight n m * r ^ m else 0) ≤
        (25 / 36 : ℝ) ^ n * (nbWeight n m * t ^ m) := by
    split_ifs with hm
    · have ha : (1 : ℝ) ≤ 6 / 5 := by norm_num
      have hbase : (1 : ℝ) ≤ (25 / 36 : ℝ) ^ n * (6 / 5 : ℝ) ^ m := by
        have heq : (25 / 36 : ℝ) ^ n * (6 / 5 : ℝ) ^ (2 * n) = 1 := by
          rw [pow_mul, show (25 / 36 : ℝ) = ((6 / 5) ^ 2)⁻¹ by norm_num, ← inv_pow,
            ← mul_pow]
          norm_num
        calc
          (1 : ℝ) = (25 / 36 : ℝ) ^ n * (6 / 5 : ℝ) ^ (2 * n) := heq.symm
          _ ≤ (25 / 36 : ℝ) ^ n * (6 / 5 : ℝ) ^ m := by
            gcongr
      calc
        nbWeight n m * r ^ m = 1 * (nbWeight n m * r ^ m) := by ring
        _ ≤ ((25 / 36 : ℝ) ^ n * (6 / 5 : ℝ) ^ m) * (nbWeight n m * r ^ m) :=
          mul_le_mul_of_nonneg_right hbase (mul_nonneg (nbWeight_nonneg n m) (by positivity))
        _ = (25 / 36 : ℝ) ^ n * (nbWeight n m * t ^ m) := by
          simp only [r, t]
          rw [show (63 / 50 : ℝ) = (21 / 20) * (6 / 5) by norm_num, mul_pow]
          ring
    · exact mul_nonneg (by positivity)
        (mul_nonneg (nbWeight_nonneg n m) (by positivity))
  have hleft : Summable (fun m : ℕ => if 2 * n ≤ m then nbWeight n m * r ^ m else 0) :=
    Summable.of_nonneg_of_le
      (fun m => by
        split_ifs
        · exact mul_nonneg (nbWeight_nonneg n m) (by positivity)
        · exact le_rfl)
      hpoint hs
  calc
    (∑' m : ℕ, if 2 * n ≤ m then nbWeight n m * r ^ m else 0)
        ≤ ∑' m, (25 / 36 : ℝ) ^ n * (nbWeight n m * t ^ m) :=
      hleft.tsum_le_tsum hpoint hs
    _ = (25 / 36 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n / (1 - t / 2) ^ (n + 1)) := by
      rw [tsum_mul_left, tsum_nbWeight_mul_pow n ht0 ht2]
    _ = (100 / 37 : ℝ) * (625 / 666 : ℝ) ^ n := by
      simp only [t]
      rw [show (625 / 666 : ℝ) = (25 / 36) * ((1 / 2) * (100 / 37)) by norm_num,
        show (1 - (63 / 50 : ℝ) / 2) = 37 / 100 by norm_num]
      simp only [mul_pow, pow_succ]
      field_simp
      rw [← mul_pow]
      norm_num

private lemma tendsto_one_add_rpow_mul_pow_zero (s : ℝ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : Tendsto (fun n : ℕ => (1 + n : ℝ) ^ s * q ^ n) atTop (𝓝 0) := by
  let b : ℝ := -Real.log q
  have hb : 0 < b := by dsimp [b]; exact neg_pos.mpr (Real.log_neg hq0 hq1)
  have hshift : Tendsto (fun n : ℕ => (1 + n : ℝ)) atTop atTop := by
    simpa [add_comm] using tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).comp hshift
  have hqb : q = Real.exp (-b) := by dsimp [b]; rw [neg_neg, Real.exp_log hq0]
  have hmul := h.mul_const (Real.exp b)
  convert hmul using 1
  · funext n
    simp only [Function.comp_def]
    rw [hqb]
    rw [show ∀ k : ℕ, (Real.exp (-b)) ^ k = Real.exp (-b * k) from
      fun k => by rw [← Real.exp_nat_mul]; congr 1; ring]
    have he : Real.exp (-b * (1 + (n : ℝ))) * Real.exp b = Real.exp (-b * n) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (1 + n : ℝ) ^ s * (Real.exp (-b * (1 + (n : ℝ))) * Real.exp b) := by rw [he]
      _ = _ := by ring
  · simp

private lemma scaled_shifted_tendsto {z : ℕ → ℝ} {C γ : ℝ} (hC : 0 < C)
    (hz : IsEquivalent atTop z (fun n : ℕ => C * (n : ℝ) ^ γ)) :
    Tendsto (fun n : ℕ => z n / (1 + n : ℝ) ^ γ) atTop (𝓝 C) := by
  have hden : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ γ ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h0 := (isEquivalent_iff_tendsto_one hden).mp hz
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) / (1 + n : ℝ)) ^ γ) atTop (𝓝 1) := by
    have hi : Tendsto (fun n : ℕ => (1 + n : ℝ)⁻¹) atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ => (1 + n : ℝ)) atTop atTop := by
        simpa [add_comm] using
          tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      exact htop.inv_tendsto_atTop.congr' (Eventually.of_forall fun n => rfl)
    have hbase : Tendsto (fun n : ℕ => (n : ℝ) / (1 + n : ℝ)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ => (n : ℝ) / (1 + n : ℝ)) =
          (fun n : ℕ => 1 - (1 + n : ℝ)⁻¹) := by
        funext n
        have hn : (1 + n : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      rw [heq]
      simpa using tendsto_const_nhds.sub hi
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero)).tendsto.comp hbase
  have hlim : Tendsto
      (fun n : ℕ => (z / fun n : ℕ => C * (n : ℝ) ^ γ) n * C *
        ((n : ℝ) / (1 + n : ℝ)) ^ γ) atTop (𝓝 C) := by
    simpa using (h0.mul_const C).mul hratio
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply]
  have hn1 : (1 + n : ℝ) ≠ 0 := by positivity
  have hnp : (n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  have hnp' : (1 + n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [show ((n : ℝ) / (1 + n : ℝ)) ^ γ = (n : ℝ) ^ γ / (1 + n : ℝ) ^ γ by
    exact Real.div_rpow hn'.le (by positivity) _]
  field_simp

private lemma exists_scaled_upper_bound {z : ℕ → ℝ} {C γ : ℝ}
    (hz0 : ∀ n, 0 ≤ z n) (hu : Tendsto (fun n : ℕ => z n / (1 + n : ℝ) ^ γ) atTop (𝓝 C)) :
    ∃ U : ℝ, 0 < U ∧ ∀ n, z n ≤ U * (1 + n : ℝ) ^ γ := by
  obtain ⟨U, hU⟩ := (Metric.isBounded_range_of_tendsto _ hu).subset_closedBall 0
  refine ⟨max U 1, lt_max_of_lt_right zero_lt_one, fun n => ?_⟩
  have h := hU ⟨n, rfl⟩
  have hp : (0 : ℝ) < (1 + n : ℝ) ^ γ := by positivity
  have hnon : 0 ≤ z n / (1 + n : ℝ) ^ γ := div_nonneg (hz0 n) hp.le
  change dist (z n / (1 + n : ℝ) ^ γ) 0 ≤ U at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon] at h
  exact (div_le_iff₀ hp).mp (h.trans (le_max_left _ _))

private lemma eventually_scaled_lower_bound {z : ℕ → ℝ} {C γ : ℝ} (hC : 0 < C)
    (hu : Tendsto (fun n : ℕ => z n / (1 + n : ℝ) ^ γ) atTop (𝓝 C)) :
    ∀ᶠ n : ℕ in atTop, C / 2 * (1 + n : ℝ) ^ γ ≤ z n ∧ 0 < z n := by
  have h := hu.eventually (Ioi_mem_nhds (half_lt_self hC))
  filter_upwards [h] with n hn
  have hp : (0 : ℝ) < (1 + n : ℝ) ^ γ := by positivity
  have hz : 0 < z n := by
    have := (div_pos_iff_of_pos_right hp).mp (lt_trans (by positivity) hn)
    exact this
  exact ⟨(le_div_iff₀ hp).mp hn.le, hz⟩

private lemma eventually_ratio_close {z : ℕ → ℝ} {C γ : ℝ} (hC : 0 < C)
    (hu : Tendsto (fun n : ℕ => z n / (1 + n : ℝ) ^ γ) atTop (𝓝 C))
    (hu0 : ∀ᶠ n : ℕ in atTop, 0 < z n) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, η < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (1 - η) * n ≤ (m : ℝ) → (m : ℝ) ≤ (1 + η) * n →
        |z m / z n - 1| < ε := by
  let F : ((ℝ × ℝ) × ℝ) → ℝ := fun p => (p.1.1 / p.1.2) * p.2 ^ γ
  have hdiv : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => p.1.1 / p.1.2) ((C, C), 1) :=
    (continuousAt_fst.comp continuousAt_fst).div
      (continuousAt_snd.comp continuousAt_fst) hC.ne'
  have hpow : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => p.2 ^ γ) ((C, C), 1) :=
    continuousAt_snd.rpow_const (Or.inl one_ne_zero)
  have hF : ContinuousAt F ((C, C), 1) := hdiv.mul hpow
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.mp hF ε hε
  let η : ℝ := min (δ / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have huδ : ∀ᶠ k : ℕ in atTop, dist (z k / (1 + k : ℝ) ^ γ) C < δ / 2 :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hu (δ / 2) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (huδ.and hu0)
  refine ⟨η, hη, hη1, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * N + 1)] with n hn
  intro m hml hmu
  have hnN : N ≤ n := by omega
  have hnN' := hN n hnN
  have hηhalf : η ≤ 1 / 2 := min_le_right _ _
  have hmN : N ≤ m := by
    by_contra h
    have hm : m < N := Nat.lt_of_not_ge h
    have hreal : (m : ℝ) < N := by exact_mod_cast hm
    have hnR : (2 * N + 1 : ℕ) ≤ n := hn
    have hnR' : (2 * N + 1 : ℝ) ≤ n := by exact_mod_cast hnR
    nlinarith
  have hmN' := hN m hmN
  have hmpos : 0 < z m := hmN'.2
  have hnpos : 0 < z n := hnN'.2
  have hnR : (0 : ℝ) < 1 + n := by positivity
  have hc : dist ((1 + m : ℝ) / (1 + n : ℝ)) 1 < δ / 2 := by
    rw [Real.dist_eq, show (1 + m : ℝ) / (1 + n : ℝ) - 1 =
      ((m : ℝ) - n) / (1 + n : ℝ) by field_simp; ring]
    rw [abs_div, abs_of_pos hnR]
    have hnum : |(m : ℝ) - n| ≤ η * n := by
      apply abs_le.mpr
      constructor <;> linarith
    calc
      |(m : ℝ) - n| / (1 + n : ℝ) ≤ η * n / (1 + n : ℝ) := by gcongr
      _ ≤ η := by
        rw [div_le_iff₀ hnR]
        nlinarith [mul_nonneg hη.le (Nat.cast_nonneg n)]
      _ < δ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpair : dist (((z m / (1 + m : ℝ) ^ γ, z n / (1 + n : ℝ) ^ γ),
      (1 + m : ℝ) / (1 + n : ℝ))) ((C, C), 1) < δ := by
    simp only [Prod.dist_eq]
    exact max_lt (max_lt (hmN'.1.trans (by linarith)) (hnN'.1.trans (by linarith))) (hc.trans (by linarith))
  have hout := hδF hpair
  have hid : z m / z n = ((z m / (1 + m : ℝ) ^ γ) / (z n / (1 + n : ℝ) ^ γ)) *
      ((1 + m : ℝ) / (1 + n : ℝ)) ^ γ := by
    have hmp : (1 + m : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hnp : (1 + n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [Real.div_rpow (by positivity) (by positivity)]
    field_simp
  rw [hid]
  simpa [F, hC.ne', Real.dist_eq] using hout

private lemma exists_rpow_le_mul_pow (s : ℝ) {r : ℝ} (hr : 1 < r) :
    ∃ R : ℝ, 0 < R ∧ ∀ m : ℕ, (1 + m : ℝ) ^ s ≤ R * r ^ m := by
  have hq0 : (0 : ℝ) < r⁻¹ := inv_pos.mpr (by linarith)
  have hq1 : r⁻¹ < 1 := inv_lt_one₀ (by linarith) |>.mpr hr
  have ht : Tendsto (fun m : ℕ => (1 + m : ℝ) ^ s * r⁻¹ ^ m) atTop (𝓝 0) :=
    tendsto_one_add_rpow_mul_pow_zero s hq0 hq1
  have ht' : Tendsto (fun m : ℕ => (1 + m : ℝ) ^ s / r ^ m) atTop (𝓝 0) := by
    convert ht using 1
    · funext m
      rw [div_eq_mul_inv, inv_pow]
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ ht').subset_closedBall 0
  refine ⟨max R 1, lt_max_of_lt_right zero_lt_one, fun m => ?_⟩
  have h := hR ⟨m, rfl⟩
  have hn : 0 ≤ (1 + m : ℝ) ^ s / r ^ m := div_nonneg (by positivity) (by positivity)
  change dist ((1 + m : ℝ) ^ s / r ^ m) 0 ≤ R at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn] at h
  have h' := h.trans (le_max_left R 1)
  have hp : (0 : ℝ) < r ^ m := by positivity
  have := (div_le_iff₀ hp).mp h'
  exact this

private lemma tendsto_of_nonneg_le_geom {f : ℕ → ℝ} {C q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hf0 : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ C * q ^ n) :
    Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero hf0 hf
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C

private lemma ratio_le_left {z : ℕ → ℝ} {C γ U : ℝ} (hC : 0 < C) (hU0 : 0 ≤ U)
    (hU : ∀ m, z m ≤ U * (1 + m : ℝ) ^ γ)
    (hγ : ∀ m : ℕ, (1 + m : ℝ) ^ γ ≤ (1 + m : ℝ) ^ |γ|) {n m : ℕ}
    (hl : C / 2 * (1 + n : ℝ) ^ γ ≤ z n) (hn : 0 < z n) (hm : m ≤ n) :
    z m / z n ≤ (2 * U / C) * (1 + n : ℝ) ^ (2 * |γ|) := by
  have hn1 : (0 : ℝ) < 1 + n := by positivity
  have hden : (0 : ℝ) < C / 2 * (1 + n : ℝ) ^ γ := by positivity
  have hma : (1 + m : ℝ) ^ |γ| ≤ (1 + n : ℝ) ^ |γ| := by
    apply Real.rpow_le_rpow (by positivity) _ (abs_nonneg γ)
    exact_mod_cast Nat.add_le_add_left hm 1
  have hnum : z m ≤ U * (1 + n : ℝ) ^ |γ| :=
    (hU m).trans (mul_le_mul_of_nonneg_left ((hγ m).trans hma) hU0)
  calc
    z m / z n ≤ (U * (1 + n : ℝ) ^ |γ|) / z n :=
      div_le_div_of_nonneg_right hnum hn.le
    _ ≤ (U * (1 + n : ℝ) ^ |γ|) / (C / 2 * (1 + n : ℝ) ^ γ) :=
      div_le_div_of_nonneg_left (by positivity) hden hl
    _ = (2 * U / C) * (1 + n : ℝ) ^ (|γ| - γ) := by
      rw [Real.rpow_sub hn1]
      field_simp
    _ ≤ (2 * U / C) * (1 + n : ℝ) ^ (2 * |γ|) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + n by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
          (by linarith [neg_abs_le γ])) (by positivity)

private lemma ratio_le_middle {z : ℕ → ℝ} {C γ U : ℝ} (hC : 0 < C) (hU0 : 0 ≤ U)
    (hU : ∀ m, z m ≤ U * (1 + m : ℝ) ^ γ)
    (hγ : ∀ m : ℕ, (1 + m : ℝ) ^ γ ≤ (1 + m : ℝ) ^ |γ|) {n m : ℕ}
    (hl : C / 2 * (1 + n : ℝ) ^ γ ≤ z n) (hn : 0 < z n) (hm : m ≤ 2 * n) :
    z m / z n ≤ (2 * U / C) * (1 + 2 * n : ℝ) ^ (2 * |γ|) := by
  have hn1 : (0 : ℝ) < 1 + n := by positivity
  have hden : (0 : ℝ) < C / 2 * (1 + n : ℝ) ^ γ := by positivity
  have hma : (1 + m : ℝ) ^ |γ| ≤ (1 + 2 * n : ℝ) ^ |γ| := by
    apply Real.rpow_le_rpow (by positivity) _ (abs_nonneg γ)
    exact_mod_cast Nat.add_le_add_left hm 1
  have hnum : z m ≤ U * (1 + 2 * n : ℝ) ^ |γ| :=
    (hU m).trans (mul_le_mul_of_nonneg_left ((hγ m).trans hma) hU0)
  calc
    z m / z n ≤ (U * (1 + 2 * n : ℝ) ^ |γ|) / z n :=
      div_le_div_of_nonneg_right hnum hn.le
    _ ≤ (U * (1 + 2 * n : ℝ) ^ |γ|) / (C / 2 * (1 + n : ℝ) ^ γ) :=
      div_le_div_of_nonneg_left (by positivity) hden hl
    _ = (2 * U / C) * (1 + 2 * n : ℝ) ^ |γ| * (1 + n : ℝ) ^ (-γ) := by
      rw [Real.rpow_neg hn1.le]
      field_simp
    _ ≤ (2 * U / C) * (1 + 2 * n : ℝ) ^ (2 * |γ|) := by
      have hneg : (1 + n : ℝ) ^ (-γ) ≤ (1 + n : ℝ) ^ |γ| :=
        Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + n by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith) (neg_le_abs γ)
      have hbase : (1 + n : ℝ) ≤ 1 + 2 * n := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      calc
        (2 * U / C) * (1 + 2 * n : ℝ) ^ |γ| * (1 + n : ℝ) ^ (-γ)
            ≤ (2 * U / C) * (1 + 2 * n : ℝ) ^ |γ| * (1 + n : ℝ) ^ |γ| :=
          mul_le_mul_of_nonneg_left hneg (by positivity)
        _ ≤ (2 * U / C) * (1 + 2 * n : ℝ) ^ |γ| * (1 + 2 * n : ℝ) ^ |γ| :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hbase (abs_nonneg γ)) (by positivity)
        _ = (2 * U / C) * (1 + 2 * n : ℝ) ^ (2 * |γ|) := by
          rw [show 2 * |γ| = |γ| + |γ| by ring, Real.rpow_add (by positivity)]
          ring

private lemma ratio_le_far {z : ℕ → ℝ} {C γ U R : ℝ} (hC : 0 < C) (hU0 : 0 ≤ U)
    (hR0 : 0 ≤ R) (hU : ∀ m, z m ≤ U * (1 + m : ℝ) ^ γ)
    (hγ : ∀ m : ℕ, (1 + m : ℝ) ^ γ ≤ (1 + m : ℝ) ^ |γ|)
    (hR : ∀ m : ℕ, (1 + m : ℝ) ^ |γ| ≤ R * (21 / 20 : ℝ) ^ m) {n m : ℕ}
    (hl : C / 2 * (1 + n : ℝ) ^ γ ≤ z n) (hn : 0 < z n) :
    z m / z n ≤ (2 * U * R / C) * (1 + n : ℝ) ^ |γ| * (21 / 20 : ℝ) ^ m := by
  have hn1 : (0 : ℝ) < 1 + n := by positivity
  have hden : (0 : ℝ) < C / 2 * (1 + n : ℝ) ^ γ := by positivity
  have hnum : z m ≤ (U * R) * (21 / 20 : ℝ) ^ m := by
    calc
      z m ≤ U * (1 + m : ℝ) ^ γ := hU m
      _ ≤ U * (1 + m : ℝ) ^ |γ| := mul_le_mul_of_nonneg_left (hγ m) hU0
      _ ≤ U * (R * (21 / 20 : ℝ) ^ m) := mul_le_mul_of_nonneg_left (hR m) hU0
      _ = (U * R) * (21 / 20 : ℝ) ^ m := by ring
  calc
    z m / z n ≤ ((U * R) * (21 / 20 : ℝ) ^ m) / z n :=
      div_le_div_of_nonneg_right hnum hn.le
    _ ≤ ((U * R) * (21 / 20 : ℝ) ^ m) / (C / 2 * (1 + n : ℝ) ^ γ) :=
      div_le_div_of_nonneg_left (by positivity) hden hl
    _ = (2 * U * R / C) * (1 + n : ℝ) ^ (-γ) * (21 / 20 : ℝ) ^ m := by
      rw [Real.rpow_neg hn1.le]
      field_simp
    _ ≤ (2 * U * R / C) * (1 + n : ℝ) ^ |γ| * (21 / 20 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + n by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
            (neg_le_abs γ)) (by positivity)) (by positivity)

private lemma summable_nb_average {z : ℕ → ℝ} {C γ : ℝ} (hC : 0 < C)
    (hz0 : ∀ n, 0 ≤ z n) (hz : IsEquivalent atTop z (fun n : ℕ => C * (n : ℝ) ^ γ)) (n : ℕ) :
    Summable (fun m => nbWeight n m * z m) := by
  have hu := scaled_shifted_tendsto hC hz
  obtain ⟨U, hU0, hU⟩ := exists_scaled_upper_bound hz0 hu
  have hγ (m : ℕ) : (1 + m : ℝ) ^ γ ≤ (1 + m : ℝ) ^ |γ| :=
    Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + m by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith) (le_abs_self γ)
  obtain ⟨R, hR0, hR⟩ := exists_rpow_le_mul_pow |γ| (show (1 : ℝ) < 21 / 20 by norm_num)
  apply Summable.of_nonneg_of_le (fun m => mul_nonneg (nbWeight_nonneg n m) (hz0 m))
    (fun m => ?_)
    ((summable_nbWeight_mul_pow n (by norm_num : (0 : ℝ) ≤ 21 / 20)
      (by norm_num : (21 / 20 : ℝ) < 2)).mul_left (U * R))
  calc
    nbWeight n m * z m ≤ nbWeight n m * (U * (1 + m : ℝ) ^ γ) :=
      mul_le_mul_of_nonneg_left (hU m) (nbWeight_nonneg n m)
    _ ≤ nbWeight n m * (U * (1 + m : ℝ) ^ |γ|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hγ m) hU0.le) (nbWeight_nonneg n m)
    _ ≤ nbWeight n m * (U * (R * (21 / 20 : ℝ) ^ m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR m) hU0.le) (nbWeight_nonneg n m)
    _ = (U * R) * (nbWeight n m * (21 / 20 : ℝ) ^ m) := by ring

private lemma nb_average_isEquivalent {z : ℕ → ℝ} {C γ : ℝ} (hC : 0 < C)
    (hz0 : ∀ n, 0 ≤ z n) (hz : IsEquivalent atTop z (fun n : ℕ => C * (n : ℝ) ^ γ)) :
    IsEquivalent atTop (fun n => ∑' m, nbWeight n m * z m) (fun n => 2 * z n) := by
  classical
  have hu := scaled_shifted_tendsto hC hz
  obtain ⟨U, hU0, hU⟩ := exists_scaled_upper_bound hz0 hu
  have hlo := eventually_scaled_lower_bound hC hu
  have hγ (m : ℕ) : (1 + m : ℝ) ^ γ ≤ (1 + m : ℝ) ^ |γ| :=
    Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + m by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith) (le_abs_self γ)
  obtain ⟨R, hR0, hR⟩ := exists_rpow_le_mul_pow |γ| (show (1 : ℝ) < 21 / 20 by norm_num)
  have hsumRatio (n : ℕ) (hl : C / 2 * (1 + n : ℝ) ^ γ ≤ z n) (hn : 0 < z n) :
      Summable (fun m => nbWeight n m * (z m / z n)) := by
    apply Summable.of_nonneg_of_le
      (fun m => mul_nonneg (nbWeight_nonneg n m) (div_nonneg (hz0 m) hn.le))
      (fun m => ?_)
      ((summable_nbWeight_mul_pow n (by norm_num : (0 : ℝ) ≤ 21 / 20)
        (by norm_num : (21 / 20 : ℝ) < 2)).mul_left
          ((2 * U * R / C) * (1 + n : ℝ) ^ |γ|))
    calc
      nbWeight n m * (z m / z n) ≤ nbWeight n m *
          ((2 * U * R / C) * (1 + n : ℝ) ^ |γ| * (21 / 20 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (ratio_le_far hC hU0.le hR0.le hU hγ hR hl hn) (nbWeight_nonneg n m)
      _ = ((2 * U * R / C) * (1 + n : ℝ) ^ |γ|) *
          (nbWeight n m * (21 / 20 : ℝ) ^ m) := by ring
  have herrorId (n : ℕ) (hl : C / 2 * (1 + n : ℝ) ^ γ ≤ z n) (hn : 0 < z n) :
      (∑' m, nbWeight n m * z m) / z n - 2 =
        ∑' m, nbWeight n m * (z m / z n - 1) := by
    rw [← tsum_nbWeight n]
    calc
      (∑' m, nbWeight n m * z m) / z n - ∑' m, nbWeight n m =
          (∑' m, nbWeight n m * z m / z n) - ∑' m, nbWeight n m := by rw [tsum_div_const]
      _ = (∑' m, nbWeight n m * (z m / z n)) - ∑' m, nbWeight n m := by
        congr 1
        apply tsum_congr
        intro m
        ring
      _ = ∑' m, (nbWeight n m * (z m / z n) - nbWeight n m) :=
        ((hsumRatio n hl hn).tsum_sub (summable_nbWeight n)).symm
      _ = ∑' m, nbWeight n m * (z m / z n - 1) := by
        apply tsum_congr
        intro m
        ring
  have hratio_tendsto : Tendsto (fun n => (∑' m, nbWeight n m * z m) / z n) atTop (𝓝 2) := by
    have hc : Tendsto (fun n => (∑' m, nbWeight n m * z m) / z n - 2) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨η, hη, hη1, hnear⟩ := eventually_ratio_close hC hu (hlo.mono fun _ h => h.2)
        (show 0 < ε / 4 by positivity)
      let ρ : ℝ := 1 - η
      let σ : ℝ := 1 + η
      have hρ : 0 < ρ := by dsimp [ρ]; linarith
      have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
      have hσ : 1 < σ := by dsimp [σ]; linarith
      let lq : ℝ := ((1 + ρ) / 2) ^ (-ρ) / (2 - (1 + ρ) / 2)
      let rq : ℝ := (1 + (σ - 1) / (2 * σ)) ^ (-σ) / (2 - (1 + (σ - 1) / (2 * σ)))
      have hlq0 : 0 < lq := leftChernoffBase_pos hρ hρ1
      have hlq1 : lq < 1 := leftChernoffBase_lt_one hρ hρ1
      have hrq0 : 0 < rq := rightChernoffBase_pos hσ
      have hrq1 : rq < 1 := rightChernoffBase_lt_one hσ
      let L : ℕ → ℝ := fun n => ∑' m : ℕ, if (m : ℝ) ≤ ρ * n then nbWeight n m else 0
      let R' : ℕ → ℝ := fun n => ∑' m : ℕ, if σ * n ≤ (m : ℝ) then nbWeight n m else 0
      let F : ℕ → ℝ := fun n => ∑' m : ℕ, if 2 * n ≤ m then
        nbWeight n m * (21 / 20 : ℝ) ^ m else 0
      have hL0 (n) : 0 ≤ L n := tsum_nonneg fun m => by split_ifs; exact nbWeight_nonneg n m; exact le_rfl
      have hR0' (n) : 0 ≤ R' n := tsum_nonneg fun m => by split_ifs; exact nbWeight_nonneg n m; exact le_rfl
      have hF0 (n) : 0 ≤ F n := tsum_nonneg fun m => by
        split_ifs
        · exact mul_nonneg (nbWeight_nonneg n m) (by positivity)
        · exact le_rfl
      have hLt : Tendsto L atTop (𝓝 0) :=
        tendsto_of_nonneg_le_geom hlq0.le hlq1 hL0 (fun n => tsum_leftTail_le hρ hρ1 n)
      have hRt : Tendsto R' atTop (𝓝 0) :=
        tendsto_of_nonneg_le_geom hrq0.le hrq1 hR0' (fun n => tsum_rightTail_le hσ n)
      have hFt : Tendsto F atTop (𝓝 0) :=
        tendsto_of_nonneg_le_geom (by norm_num : (0 : ℝ) ≤ 625 / 666) (by norm_num) hF0
          (fun n => tsum_farRight_le n)
      let KL : ℝ := 2 * U / C
      let KM : ℝ := (2 * U / C) * 2 ^ (2 * |γ|)
      let KF : ℝ := 2 * U * R / C
      let B : ℕ → ℝ := fun n => KL * (1 + n : ℝ) ^ (2 * |γ|) * L n +
        KM * (1 + n : ℝ) ^ (2 * |γ|) * R' n + KF * (1 + n : ℝ) ^ |γ| * F n + L n + R' n
      have ha : Tendsto (fun n : ℕ => (1 + n : ℝ) ^ (2 * |γ|) * L n) atTop (𝓝 0) := by
        refine squeeze_zero
          (g := fun n : ℕ => 2 * (2 - (1 + ρ) / 2)⁻¹ *
            ((1 + n : ℝ) ^ (2 * |γ|) * lq ^ n))
          (fun n : ℕ => mul_nonneg (by positivity) (hL0 n)) (fun n => ?_) ?_
        · calc
            (1 + n : ℝ) ^ (2 * |γ|) * L n ≤ (1 + n : ℝ) ^ (2 * |γ|) *
                (2 * (2 - (1 + ρ) / 2)⁻¹ * lq ^ n) :=
              mul_le_mul_of_nonneg_left (tsum_leftTail_le hρ hρ1 n) (by positivity)
            _ = 2 * (2 - (1 + ρ) / 2)⁻¹ * ((1 + n : ℝ) ^ (2 * |γ|) * lq ^ n) := by ring
        · simpa using (tendsto_one_add_rpow_mul_pow_zero (2 * |γ|) hlq0 hlq1).const_mul
            (2 * (2 - (1 + ρ) / 2)⁻¹)
      have hb : Tendsto (fun n : ℕ => (1 + n : ℝ) ^ (2 * |γ|) * R' n) atTop (𝓝 0) := by
        refine squeeze_zero
          (g := fun n : ℕ => 2 * (2 - (1 + (σ - 1) / (2 * σ)))⁻¹ *
            ((1 + n : ℝ) ^ (2 * |γ|) * rq ^ n))
          (fun n : ℕ => mul_nonneg (by positivity) (hR0' n)) (fun n => ?_) ?_
        · calc
            (1 + n : ℝ) ^ (2 * |γ|) * R' n ≤ (1 + n : ℝ) ^ (2 * |γ|) *
                (2 * (2 - (1 + (σ - 1) / (2 * σ)))⁻¹ * rq ^ n) :=
              mul_le_mul_of_nonneg_left (tsum_rightTail_le hσ n) (by positivity)
            _ = 2 * (2 - (1 + (σ - 1) / (2 * σ)))⁻¹ *
                ((1 + n : ℝ) ^ (2 * |γ|) * rq ^ n) := by ring
        · simpa using (tendsto_one_add_rpow_mul_pow_zero (2 * |γ|) hrq0 hrq1).const_mul
            (2 * (2 - (1 + (σ - 1) / (2 * σ)))⁻¹)
      have hc' : Tendsto (fun n : ℕ => (1 + n : ℝ) ^ |γ| * F n) atTop (𝓝 0) := by
        refine squeeze_zero
          (g := fun n : ℕ => (100 / 37 : ℝ) * ((1 + n : ℝ) ^ |γ| * (625 / 666 : ℝ) ^ n))
          (fun n : ℕ => mul_nonneg (by positivity) (hF0 n)) (fun n => ?_) ?_
        · calc
            (1 + n : ℝ) ^ |γ| * F n ≤ (1 + n : ℝ) ^ |γ| *
                ((100 / 37 : ℝ) * (625 / 666 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (tsum_farRight_le n) (by positivity)
            _ = (100 / 37 : ℝ) * ((1 + n : ℝ) ^ |γ| * (625 / 666 : ℝ) ^ n) := by ring
        · simpa using (tendsto_one_add_rpow_mul_pow_zero |γ| (by norm_num : (0 : ℝ) < 625 / 666)
            (by norm_num)).const_mul (100 / 37)
      have hB : Tendsto B atTop (𝓝 0) := by
        convert ((((ha.const_mul KL).add (hb.const_mul KM)).add (hc'.const_mul KF)).add hLt).add hRt
          using 1
        · funext n
          simp only [B]
          ring
        · simp
      have hBε := eventually_atTop.mpr (Metric.tendsto_atTop.mp hB (ε / 4) (by positivity))
      apply eventually_atTop.1
      filter_upwards [hnear, hlo, hBε] with n hn hl hBn
      have hserr : Summable (fun m => nbWeight n m * (z m / z n - 1)) := by
        convert (hsumRatio n hl.1 hl.2).sub (summable_nbWeight n) using 1
        funext m
        ring
      have hsNorm : Summable (fun m => ‖nbWeight n m * (z m / z n - 1)‖) := by
        simpa only [Real.norm_eq_abs] using hserr.abs
      have hnorm : |(∑' m, nbWeight n m * z m) / z n - 2| ≤
          ∑' m, |nbWeight n m * (z m / z n - 1)| := by
        rw [herrorId n hl.1 hl.2]
        exact norm_tsum_le_tsum_norm hsNorm
      rw [Real.dist_eq, sub_zero]
      apply hnorm.trans_lt
      let N : ℝ := ∑' m : ℕ, if (1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n
        then |nbWeight n m * (z m / z n - 1)| else 0
      let D : ℝ := ∑' m : ℕ, if ¬((1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n)
        then |nbWeight n m * (z m / z n - 1)| else 0
      have hNa : Summable (fun m : ℕ => if (1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n
        then |nbWeight n m * (z m / z n - 1)| else 0) :=
        Summable.of_nonneg_of_le
          (fun m => by
            by_cases h : (1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n
            all_goals simp [h]
            all_goals positivity)
          (fun m => by
            by_cases h : (1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n
            all_goals simp [h]
            all_goals positivity)
          hserr.abs
      have hDa : Summable (fun m : ℕ => if ¬((1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n)
        then |nbWeight n m * (z m / z n - 1)| else 0) :=
        Summable.of_nonneg_of_le
          (fun m => by
            by_cases h : (1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n
            all_goals simp [h]
            all_goals positivity)
          (fun m => by
            by_cases h : (1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n
            all_goals simp [h]
            all_goals positivity)
          hserr.abs
      have hsplit : (∑' m, |nbWeight n m * (z m / z n - 1)|) = N + D := by
        dsimp [N, D]
        rw [← hNa.tsum_add hDa]
        apply tsum_congr
        intro m
        by_cases h : (1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n <;> simp [h]
      rw [hsplit]
      have hNbound : N ≤ (ε / 4) * 2 := by
        have hmajor : Summable (fun m => (ε / 4) * nbWeight n m) := (summable_nbWeight n).mul_left _
        calc
          N ≤ ∑' m, (ε / 4) * nbWeight n m := hNa.tsum_le_tsum (fun m => by
            split_ifs with hm
            · rw [abs_mul, abs_of_nonneg (nbWeight_nonneg n m)]
              simpa [mul_comm] using mul_le_mul_of_nonneg_right
                (le_of_lt (hn m hm.1 hm.2)) (nbWeight_nonneg n m)
            · exact mul_nonneg (by positivity) (nbWeight_nonneg n m)) hmajor
          _ = (ε / 4) * 2 := by rw [tsum_mul_left, tsum_nbWeight]
      have hLi : Summable (fun m : ℕ => if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs; exact nbWeight_nonneg n m; exact le_rfl)
          (fun m => by split_ifs; exact le_rfl; exact nbWeight_nonneg n m) (summable_nbWeight n)
      have hRi : Summable (fun m : ℕ => if σ * n ≤ (m : ℝ) then nbWeight n m else 0) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs; exact nbWeight_nonneg n m; exact le_rfl)
          (fun m => by split_ifs; exact le_rfl; exact nbWeight_nonneg n m) (summable_nbWeight n)
      have hFi : Summable (fun m : ℕ => if 2 * n ≤ m then nbWeight n m * (21 / 20 : ℝ) ^ m else 0) :=
        Summable.of_nonneg_of_le
          (fun m => by
            split_ifs
            · exact mul_nonneg (nbWeight_nonneg n m) (by positivity)
            · exact le_rfl)
          (fun m => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (nbWeight_nonneg n m) (by positivity))
          (summable_nbWeight_mul_pow n (by norm_num : (0 : ℝ) ≤ 21 / 20) (by norm_num))
      have hKL : 0 ≤ KL := by dsimp [KL]; positivity
      have hKM : 0 ≤ KM := by dsimp [KM]; positivity
      have hKF : 0 ≤ KF := by dsimp [KF]; positivity
      have hM : Summable (fun m : ℕ =>
          KL * (1 + n : ℝ) ^ (2 * |γ|) * (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) +
          KM * (1 + n : ℝ) ^ (2 * |γ|) * (if σ * n ≤ (m : ℝ) then nbWeight n m else 0) +
          KF * (1 + n : ℝ) ^ |γ| * (if 2 * n ≤ m then nbWeight n m * (21 / 20 : ℝ) ^ m else 0) +
          (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) +
          (if σ * n ≤ (m : ℝ) then nbWeight n m else 0)) :=
        ((((hLi.mul_left _).add (hRi.mul_left _)).add (hFi.mul_left _)).add hLi).add hRi
      have hDpoint (m : ℕ) : (if ¬((1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n)
          then |nbWeight n m * (z m / z n - 1)| else 0) ≤
          KL * (1 + n : ℝ) ^ (2 * |γ|) * (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) +
          KM * (1 + n : ℝ) ^ (2 * |γ|) * (if σ * n ≤ (m : ℝ) then nbWeight n m else 0) +
          KF * (1 + n : ℝ) ^ |γ| * (if 2 * n ≤ m then nbWeight n m * (21 / 20 : ℝ) ^ m else 0) +
          (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) +
          (if σ * n ≤ (m : ℝ) then nbWeight n m else 0) := by
        have hM0 : 0 ≤
            KL * (1 + n : ℝ) ^ (2 * |γ|) * (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) +
            KM * (1 + n : ℝ) ^ (2 * |γ|) * (if σ * n ≤ (m : ℝ) then nbWeight n m else 0) +
            KF * (1 + n : ℝ) ^ |γ| * (if 2 * n ≤ m then nbWeight n m * (21 / 20 : ℝ) ^ m else 0) +
            (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) +
            (if σ * n ≤ (m : ℝ) then nbWeight n m else 0) := by
          have hw := nbWeight_nonneg n m
          split_ifs <;> positivity
        by_cases hm : (1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n
        · simpa [hm] using hM0
        · have hab : |nbWeight n m * (z m / z n - 1)| ≤
              nbWeight n m * (z m / z n) + nbWeight n m := by
            rw [abs_mul, abs_of_nonneg (nbWeight_nonneg n m)]
            calc
              nbWeight n m * |z m / z n - 1| ≤ nbWeight n m * (z m / z n + 1) := by
                apply mul_le_mul_of_nonneg_left _ (nbWeight_nonneg n m)
                simpa [abs_of_nonneg (div_nonneg (hz0 m) hl.2.le)] using abs_sub (z m / z n) 1
              _ = nbWeight n m * (z m / z n) + nbWeight n m := by ring
          by_cases hleft : (m : ℝ) ≤ ρ * n
          · have hmn : m ≤ n := by
              have hreal : (m : ℝ) ≤ n := by
                have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                dsimp [ρ] at hleft
                nlinarith
              exact_mod_cast hreal
            have hrat := ratio_le_left hC hU0.le hU hγ hl.1 hl.2 hmn
            have hr : nbWeight n m * (z m / z n) ≤
                KL * (1 + n : ℝ) ^ (2 * |γ|) * nbWeight n m := by
              calc
                nbWeight n m * (z m / z n) ≤ nbWeight n m *
                    ((2 * U / C) * (1 + n : ℝ) ^ (2 * |γ|)) :=
                  mul_le_mul_of_nonneg_left hrat (nbWeight_nonneg n m)
                _ = KL * (1 + n : ℝ) ^ (2 * |γ|) * nbWeight n m := by dsimp [KL]; ring
            simp only [hm, hleft, ite_true, not_false_eq_true]
            exact hab.trans (by
              calc
                nbWeight n m * (z m / z n) + nbWeight n m ≤
                    KL * (1 + n : ℝ) ^ (2 * |γ|) * nbWeight n m + nbWeight n m :=
                  add_le_add hr le_rfl
                _ ≤ _ := by
                  have hextraF : 0 ≤ KF * (1 + n : ℝ) ^ |γ| *
                      (if 2 * n ≤ m then nbWeight n m * (21 / 20 : ℝ) ^ m else 0) :=
                    mul_nonneg (mul_nonneg hKF (by positivity)) (by
                      split_ifs
                      · exact mul_nonneg (nbWeight_nonneg n m) (by positivity)
                      · exact le_rfl)
                  have hextraM : 0 ≤ KM * (1 + n : ℝ) ^ (2 * |γ|) *
                      (if σ * n ≤ (m : ℝ) then nbWeight n m else 0) :=
                    mul_nonneg (mul_nonneg hKM (by positivity)) (by
                      split_ifs
                      · exact nbWeight_nonneg n m
                      · exact le_rfl)
                  have hextraR : 0 ≤ if σ * n ≤ (m : ℝ) then nbWeight n m else 0 := by
                    split_ifs
                    · exact nbWeight_nonneg n m
                    · exact le_rfl
                  linarith)
          · have hright : σ * n ≤ (m : ℝ) := by
              by_contra h
              apply hm
              dsimp [ρ, σ] at *
              constructor <;> linarith
            by_cases hfar : 2 * n ≤ m
            · have hrat := ratio_le_far hC hU0.le hR0.le hU hγ hR hl.1 hl.2 (n := n) (m := m)
              have hr : nbWeight n m * (z m / z n) ≤
                  KF * (1 + n : ℝ) ^ |γ| * (nbWeight n m * (21 / 20 : ℝ) ^ m) := by
                calc
                  nbWeight n m * (z m / z n) ≤ nbWeight n m *
                      ((2 * U * R / C) * (1 + n : ℝ) ^ |γ| * (21 / 20 : ℝ) ^ m) :=
                    mul_le_mul_of_nonneg_left hrat (nbWeight_nonneg n m)
                  _ = KF * (1 + n : ℝ) ^ |γ| * (nbWeight n m * (21 / 20 : ℝ) ^ m) := by
                    dsimp [KF]
                    ring
              simp only [hm, hleft, hright, hfar, ite_false, ite_true, not_false_eq_true]
              exact hab.trans (by
                calc
                  nbWeight n m * (z m / z n) + nbWeight n m ≤
                      KF * (1 + n : ℝ) ^ |γ| * (nbWeight n m * (21 / 20 : ℝ) ^ m) + nbWeight n m :=
                    add_le_add hr le_rfl
                  _ ≤ _ := by
                    have hextra : 0 ≤ KM * (1 + n : ℝ) ^ (2 * |γ|) * nbWeight n m :=
                      mul_nonneg (mul_nonneg hKM (by positivity)) (nbWeight_nonneg n m)
                    linarith)
            · have hmiddle : m ≤ 2 * n := by omega
              have hrat0 := ratio_le_middle hC hU0.le hU hγ hl.1 hl.2 hmiddle
              have hpow : (1 + 2 * n : ℝ) ^ (2 * |γ|) ≤ 2 ^ (2 * |γ|) * (1 + n : ℝ) ^ (2 * |γ|) := by
                calc
                  (1 + 2 * n : ℝ) ^ (2 * |γ|) ≤ (2 * (1 + n : ℝ)) ^ (2 * |γ|) := by
                    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
                  _ = 2 ^ (2 * |γ|) * (1 + n : ℝ) ^ (2 * |γ|) := Real.mul_rpow (by positivity) (by positivity)
              have hrat : z m / z n ≤ KM * (1 + n : ℝ) ^ (2 * |γ|) := by
                calc
                  z m / z n ≤ (2 * U / C) * (1 + 2 * n : ℝ) ^ (2 * |γ|) := hrat0
                  _ ≤ (2 * U / C) * (2 ^ (2 * |γ|) * (1 + n : ℝ) ^ (2 * |γ|)) :=
                    mul_le_mul_of_nonneg_left hpow (by positivity)
                  _ = KM * (1 + n : ℝ) ^ (2 * |γ|) := by dsimp [KM]; ring
              have hr : nbWeight n m * (z m / z n) ≤
                  KM * (1 + n : ℝ) ^ (2 * |γ|) * nbWeight n m := by
                calc
                  nbWeight n m * (z m / z n) ≤ nbWeight n m *
                      (KM * (1 + n : ℝ) ^ (2 * |γ|)) :=
                    mul_le_mul_of_nonneg_left hrat (nbWeight_nonneg n m)
                  _ = KM * (1 + n : ℝ) ^ (2 * |γ|) * nbWeight n m := by ring
              simp only [hm, hleft, hright, hfar, ite_false, ite_true, not_false_eq_true]
              exact hab.trans (by
                convert add_le_add hr le_rfl using 1
                all_goals ring)
      have hDs : Summable (fun m : ℕ => if ¬((1 - η) * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * n)
        then |nbWeight n m * (z m / z n - 1)| else 0) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) hDpoint hM
      have hDbound : D ≤ B n := by
        calc
          D ≤ ∑' m : ℕ, (
              KL * (1 + n : ℝ) ^ (2 * |γ|) * (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) +
              KM * (1 + n : ℝ) ^ (2 * |γ|) * (if σ * n ≤ (m : ℝ) then nbWeight n m else 0) +
              KF * (1 + n : ℝ) ^ |γ| * (if 2 * n ≤ m then nbWeight n m * (21 / 20 : ℝ) ^ m else 0) +
              (if (m : ℝ) ≤ ρ * n then nbWeight n m else 0) +
              (if σ * n ≤ (m : ℝ) then nbWeight n m else 0)) := hDs.tsum_le_tsum hDpoint hM
          _ = B n := by
            rw [((((hLi.mul_left _).add (hRi.mul_left _)).add (hFi.mul_left _)).add hLi).tsum_add hRi,
              (((hLi.mul_left _).add (hRi.mul_left _)).add (hFi.mul_left _)).tsum_add hLi,
              ((hLi.mul_left _).add (hRi.mul_left _)).tsum_add (hFi.mul_left _),
              (hLi.mul_left _).tsum_add (hRi.mul_left _)]
            dsimp [B, L, R', F]
            simp only [tsum_mul_left]
      have hB0 : 0 ≤ B n := by
        dsimp [B]
        exact add_nonneg
          (add_nonneg
            (add_nonneg
              (add_nonneg (mul_nonneg (mul_nonneg hKL (by positivity)) (hL0 n))
                (mul_nonneg (mul_nonneg hKM (by positivity)) (hR0' n)))
              (mul_nonneg (mul_nonneg hKF (by positivity)) (hF0 n)))
            (hL0 n)) (hR0' n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hB0] at hBn
      linarith
    convert hc.const_add 2 using 1 <;> simp
  apply isEquivalent_of_tendsto_one
  convert hratio_tendsto.div_const 2 using 1
  · funext n
    simp only [Pi.div_apply]
    ring
  · norm_num

/-- TH-3: concentration of the negative-binomial mixture. -/
theorem binomial_mixture_isEquivalent {x y : ℕ → ℝ} {A B β δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hx0 : ∀ n, 0 ≤ x n) (hy0 : ∀ n, 0 ≤ y n)
    (hx : IsEquivalent atTop x (fun n : ℕ => A * (n : ℝ) ^ (-β)))
    (hy : IsEquivalent atTop y (fun n : ℕ => B * (n : ℝ) ^ δ)) :
    IsEquivalent atTop
      (fun n : ℕ => ∑' m : ℕ, ((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m) *
        (x n * y m + x m * y n))
      (fun n : ℕ => 4 * x n * y n) := by
  have _hβ : 0 < β := hβ
  have _hδ : 0 ≤ δ := hδ
  let Tx : ℕ → ℝ := fun n => ∑' m, nbWeight n m * x m
  let Ty : ℕ → ℝ := fun n => ∑' m, nbWeight n m * y m
  have hTx : IsEquivalent atTop Tx (fun n => 2 * x n) := nb_average_isEquivalent hA hx0 hx
  have hTy : IsEquivalent atTop Ty (fun n => 2 * y n) := nb_average_isEquivalent hB hy0 hy
  have hleft : IsEquivalent atTop (fun n => x n * Ty n) (fun n => 2 * (x n * y n)) := by
    apply ((IsEquivalent.refl (u := x)).mul hTy).congr_right
    filter_upwards [] with n
    simp only [Pi.mul_apply]
    ring
  have hright : IsEquivalent atTop (fun n => y n * Tx n) (fun n => 2 * (x n * y n)) := by
    apply ((IsEquivalent.refl (u := y)).mul hTx).congr_right
    filter_upwards [] with n
    simp only [Pi.mul_apply]
    ring
  have hadd := hleft.add_add_of_nonneg
    (fun n => mul_nonneg (by norm_num) (mul_nonneg (hx0 n) (hy0 n)))
    (fun n => mul_nonneg (by norm_num) (mul_nonneg (hx0 n) (hy0 n))) hright
  have hadd' : IsEquivalent atTop ((fun n => x n * Ty n) + fun n => y n * Tx n)
      (fun n => 4 * x n * y n) := by
    apply hadd.congr_right
    filter_upwards [] with n
    simp only [Pi.add_apply]
    ring
  apply hadd'.congr_left
  filter_upwards [] with n
  symm
  have hsx : Summable (fun m => nbWeight n m * x m) := summable_nb_average hA hx0 hx n
  have hsy : Summable (fun m => nbWeight n m * y m) := summable_nb_average hB hy0 hy n
  change (∑' m : ℕ, nbWeight n m * (x n * y m + x m * y n)) = x n * Ty n + y n * Tx n
  rw [show (fun m : ℕ => nbWeight n m * (x n * y m + x m * y n)) =
      (fun m => x n * (nbWeight n m * y m) + y n * (nbWeight n m * x m)) by
    funext m
    ring]
  rw [(hsy.mul_left (x n)).tsum_add (hsx.mul_left (y n))]
  dsimp [Tx, Ty]
  rw [tsum_mul_left, tsum_mul_left]
/-! ### TH-4: evaluation of the constants in the joint asymptotic -/

private lemma gamma_ne_zero : Real.Gamma (-2 / 3 : ℝ) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro m h
  have hm : (3 : ℝ) * (m : ℝ) = 2 := by linarith
  have hm' : 3 * m = 2 := by exact_mod_cast hm
  omega

private lemma sqrt_six_pi :
    Real.sqrt (6 * Real.pi) = Real.sqrt 3 * Real.sqrt (2 * Real.pi) := by
  rw [show 6 * Real.pi = 3 * (2 * Real.pi) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]

private lemma joint_power_constant :
    Real.sqrt 3 * (3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 6 : ℝ) =
      (3 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  norm_num

private lemma th4_constant :
    72 * Real.sqrt (6 * Real.pi) * 4 *
        (1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3 : ℝ)|)) *
        (1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
          (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)|))) =
      (3 : ℝ) ^ (2 / 3 : ℝ) / (2 * Real.Gamma (-2 / 3 : ℝ) ^ 2) := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hγ0 : |Real.Gamma (-2 / 3 : ℝ)| ≠ 0 := abs_ne_zero.mpr gamma_ne_zero
  have hγsq : |Real.Gamma (-2 / 3 : ℝ)| * |Real.Gamma (-2 / 3 : ℝ)| =
      Real.Gamma (-2 / 3 : ℝ) ^ 2 := by
    simpa only [pow_two] using sq_abs (Real.Gamma (-2 / 3 : ℝ))
  rw [sqrt_six_pi]
  calc
    72 * (Real.sqrt 3 * Real.sqrt (2 * Real.pi)) * 4 *
        (1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3 : ℝ)|)) *
        (1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
          (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)|))) =
        (1 / 2 : ℝ) *
          (Real.sqrt 3 * (3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 6 : ℝ)) *
          Real.sqrt (2 * Real.pi) /
          (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)| *
            |Real.Gamma (-2 / 3 : ℝ)|) := by ring
    _ = (1 / 2 : ℝ) * (3 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt (2 * Real.pi) /
          (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)| *
            |Real.Gamma (-2 / 3 : ℝ)|) := by rw [joint_power_constant]
    _ = (1 / 2 : ℝ) * (3 : ℝ) ^ (2 / 3 : ℝ) /
          (|Real.Gamma (-2 / 3 : ℝ)| * |Real.Gamma (-2 / 3 : ℝ)|) := by
      field_simp [hsqrt, hγ0]
    _ = (3 : ℝ) ^ (2 / 3 : ℝ) / (2 * Real.Gamma (-2 / 3 : ℝ) ^ 2) := by
      rw [hγsq]
      ring

/-- The joint form of Theorem 1.1 from its split formula and the two input asymptotics. -/
theorem joint_of_split {ν : Measure (LocalMap Colour)} {x y : ℕ → ℝ}
    (hx0 : ∀ n, 0 ≤ x n) (hy0 : ∀ n, 0 ≤ y n)
    (hx : IsEquivalent atTop x (fun n : ℕ => 1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) /
      |Real.Gamma (-2 / 3)|) * (n : ℝ) ^ (-(5 / 3 : ℝ))))
    (hy : IsEquivalent atTop y (fun n : ℕ => 1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
      (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|)) * (n : ℝ) ^ (1 / 3 : ℝ)))
    (hsplit : ∀ᶠ n : ℕ in atTop, (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal =
      72 * Real.sqrt (6 * Real.pi) * ∑' m : ℕ, ((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m) *
        (x n * y m + x m * y n)) :
    IsEquivalent atTop (fun n : ℕ => (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal)
      (fun n : ℕ => (3 : ℝ) ^ (2 / 3 : ℝ) / (2 * Real.Gamma (-2 / 3) ^ 2) *
        (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  have hγ : 0 < |Real.Gamma (-2 / 3 : ℝ)| := abs_pos.mpr gamma_ne_zero
  have hA : 0 < 1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) /
      |Real.Gamma (-2 / 3 : ℝ)|) := by positivity
  have hB : 0 < 1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
      (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)|)) := by positivity
  have hmix := binomial_mixture_isEquivalent hA hB (by norm_num : (0 : ℝ) < 5 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hx0 hy0 hx hy
  have hprod : IsEquivalent atTop (fun n : ℕ => 4 * x n * y n)
      (fun n : ℕ => 4 * ((1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) /
        |Real.Gamma (-2 / 3 : ℝ)|) * (n : ℝ) ^ (-(5 / 3 : ℝ))) *
        (1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
          (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)|)) *
          (n : ℝ) ^ (1 / 3 : ℝ)))) := by
    apply ((IsEquivalent.refl (u := fun _ : ℕ => (4 : ℝ))).mul (hx.mul hy)).congr'
    · filter_upwards [] with n
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    · filter_upwards [] with n
      simp only [Pi.mul_apply]
  have hscaled : IsEquivalent atTop
      (fun n : ℕ => 72 * Real.sqrt (6 * Real.pi) * (∑' m : ℕ,
        ((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m) * (x n * y m + x m * y n)))
      (fun n : ℕ => 72 * Real.sqrt (6 * Real.pi) *
        (4 * ((1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) /
          |Real.Gamma (-2 / 3 : ℝ)|) * (n : ℝ) ^ (-(5 / 3 : ℝ))) *
          (1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
            (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)|)) *
            (n : ℝ) ^ (1 / 3 : ℝ))))) := by
    apply ((IsEquivalent.refl (u := fun _ : ℕ => 72 * Real.sqrt (6 * Real.pi))).mul
      (hmix.trans hprod)).congr'
    · filter_upwards [] with n
      simp only [Pi.sub_apply, Pi.mul_apply]
    · filter_upwards [] with n
      simp only [Pi.mul_apply]
  have hsplit' : (fun n : ℕ => (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal) =ᶠ[atTop]
      (fun n : ℕ => 72 * Real.sqrt (6 * Real.pi) * ∑' m : ℕ,
        ((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m) * (x n * y m + x m * y n)) := hsplit
  apply (hscaled.congr_left hsplit'.symm).congr_right
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (-(5 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) =
      (n : ℝ) ^ (-4 / 3 : ℝ) := by
    rw [← Real.rpow_add hn']
    congr 1
    ring
  calc
    72 * Real.sqrt (6 * Real.pi) *
        (4 * ((1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) /
          |Real.Gamma (-2 / 3 : ℝ)|) * (n : ℝ) ^ (-(5 / 3 : ℝ))) *
          (1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
            (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)|)) *
            (n : ℝ) ^ (1 / 3 : ℝ)))) =
        (72 * Real.sqrt (6 * Real.pi) * 4 *
          (1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3 : ℝ)|)) *
          (1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
            (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3 : ℝ)|)))) *
          ((n : ℝ) ^ (-(5 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ = ((3 : ℝ) ^ (2 / 3 : ℝ) / (2 * Real.Gamma (-2 / 3 : ℝ) ^ 2)) *
        (n : ℝ) ^ (-4 / 3 : ℝ) := by rw [th4_constant, hpow]


open scoped BGW.RandomMaps.ExposureDiscrete

private lemma sqrt_432_th11 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  calc
    Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
    _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
    _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]

private lemma half_tree_factor : rc * (2 * (1 / 2 : ℝ) + gammaC) / 2 = 1 / 24 := by
  rw [rc, gammaC, sqrt_432_th11]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  ring

private lemma half_tree_factor' : rc * (gammaC + 2 * (1 / 2 : ℝ)) / 2 = 1 / 24 := by
  rw [add_comm gammaC, half_tree_factor]

private lemma q_nonneg_th11 (k : ℕ) : 0 ≤ q k := by
  rw [q]
  exact mul_nonneg (by positivity) (tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (by
    rw [rc]
    positivity))

private lemma muBlack_nonneg_th11 (k : ℕ) : 0 ≤ muBlack k := by
  rw [muBlack, Zbullet]
  exact div_nonneg (q_nonneg_th11 _) (tsum_nonneg fun j => q_nonneg_th11 _)

private lemma muWhite_half_nonneg (k : ℕ) : 0 ≤ muWhite (1 / 2) k := by
  have hg : 0 < gammaC := by
    rw [gammaC, sub_pos, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd : 0 < gammaC + 2 * (1 / 2 : ℝ) := by positivity
  have hx : 0 ≤ xi (1 / 2 : ℝ) := (div_pos hg hd).le
  have hx1 : xi (1 / 2 : ℝ) ≤ 1 := (div_le_one hd).mpr (by linarith)
  rw [muWhite]
  exact mul_nonneg (sub_nonneg.mpr hx1) (pow_nonneg hx _)

private lemma twoTypeGW_half_nonneg (t : PlaneTree) :
    0 ≤ twoTypeGW (muWhite (1 / 2)) muBlack t := by
  rw [twoTypeGW]
  exact mul_nonneg (finprod_nonneg fun _ => muBlack_nonneg_th11 _)
    (finprod_nonneg fun _ => muWhite_half_nonneg _)

open scoped Classical in
private lemma Q_apply_tsum (a : ℝ) (S : Set ExposureBoundaryMap) :
    Q a S = ∑' M : ExposureBoundaryMap, if M ∈ S then exposureWeight a M else 0 := by
  classical
  have hS : MeasurableSet S := by trivial
  rw [Q, Measure.sum_apply _ hS]
  apply tsum_congr
  intro M
  by_cases hM : M ∈ S <;>
    simp [Measure.smul_apply, Measure.dirac_apply' _ hS, hM]

private lemma Qhull_perimeter_eq_Q (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Qhull a {T | T.perimeter = n} = Q a {T | T.perimeter = n} := by
  classical
  let S : Set ExposureBoundaryMap := {T | T.perimeter = n}
  have hS : MeasurableSet S := by trivial
  have hp0 : ExposureBoundaryMap.perimeter (none : ExposureBoundaryMap) = 0 :=
    Proofs.LibraryBridge.perimeter_none
  have hnone : (none : ExposureBoundaryMap) ∉ S := by
    intro h
    have hp : ExposureBoundaryMap.perimeter (none : ExposureBoundaryMap) = n := h
    exact (show n ≠ 0 by omega) (hp.symm.trans hp0)
  have hzero : (Measure.dirac (none : ExposureBoundaryMap)) S = 0 := by
    rw [Measure.dirac_apply' _ hS]
    exact Set.indicator_of_notMem hnone _
  change (Q a + ENNReal.ofReal (a * rc) • Measure.dirac (none : ExposureBoundaryMap)) S = Q a S
  rw [Measure.add_apply, Measure.smul_apply, hzero]
  simp


private lemma Q_fibre_apply_tsum (a : ℝ) (t : PlaneTree) :
    Q a {M | treeOf M = t} =
      ∑' M : {M : ExposureBoundaryMap // M.scoopTree = t}, exposureWeight a M.1 := by
  classical
  rw [Q_apply_tsum]
  convert (tsum_subtype {M : ExposureBoundaryMap | M.scoopTree = t}
    (fun M => exposureWeight a M)).symm using 1
  simp only [Set.indicator, Set.mem_ofPred_eq]
  rfl

private lemma Q_perimeter_eq_tree_sum {n : ℕ} (hn : 1 ≤ n) :
    Q (1 / 2 : ℝ) {T | T.perimeter = n} =
      ∑' t : {t : PlaneTree // t.size = n + 1},
        ENNReal.ofReal ((1 / 24 : ℝ) ^ (n + 1) * twoTypeGW (muWhite (1 / 2)) muBlack t.1) := by
  classical
  calc
    Q (1 / 2 : ℝ) {T | T.perimeter = n} =
        ∑' M : ExposureBoundaryMap, if M.perimeter = n then exposureWeight (1 / 2) M else 0 := by
      rw [Q_apply_tsum]
      apply tsum_congr
      intro M
      by_cases hM : M.perimeter = n <;> simp [hM]
    _ = ∑' M : ExposureBoundaryMap,
        if M.scoopTree.size = n + 1 then exposureWeight (1 / 2) M else 0 := by
      apply tsum_congr
      intro M
      have hs := ExposureBoundaryMap.scoopTree_size_eq_perimeter_add_one M
      by_cases hp : M.perimeter = n
      · have hsz : M.scoopTree.size = n + 1 := by omega
        simp [hp, hsz]
      · have hsz : M.scoopTree.size ≠ n + 1 := by omega
        simp [hp, hsz]
    _ = ∑' t : PlaneTree, ∑' M : {M : ExposureBoundaryMap // M.scoopTree = t},
        if M.1.scoopTree.size = n + 1 then exposureWeight (1 / 2) M.1 else 0 :=
      (ENNReal.tsum_fiberwise _ (fun M : ExposureBoundaryMap => M.scoopTree)).symm
    _ = ∑' t : PlaneTree, if t.size = n + 1 then Q (1 / 2 : ℝ) {M | treeOf M = t} else 0 := by
      apply tsum_congr
      intro t
      by_cases ht : t.size = n + 1
      · rw [ite_eq_left ht, Q_fibre_apply_tsum]
        apply tsum_congr
        intro M
        rw [M.2, ite_eq_left ht]
      · rw [ite_eq_right ht]
        apply ENNReal.tsum_eq_zero.mpr
        intro M
        rw [M.2, ite_eq_right ht]
    _ = ∑' t : {t : PlaneTree // t.size = n + 1}, Q (1 / 2 : ℝ) {M | treeOf M = t.1} := by
      convert (tsum_subtype {t : PlaneTree | t.size = n + 1}
        (fun t => Q (1 / 2 : ℝ) {M | treeOf M = t})).symm using 1
      simp only [Set.indicator, Set.mem_ofPred_eq]
      rfl
    _ = _ := by
      apply tsum_congr
      intro t
      rw [Proofs.Proposition3_2.main (by norm_num) (by norm_num) t.1 (by omega), t.2,
        half_tree_factor]

/-- The hull kernel vanishes at perimeter zero. -/
theorem Ka_zero (a : ℝ) : Ka a 0 = 0 := by
  classical
  have hleaf : ∀ t : {t : PlaneTree // t.size = 1}, t.1 = PlaneTree.leaf := by
    intro t
    cases t with
    | mk t ht =>
      cases t with
      | node ts =>
        cases ts with
        | nil => rfl
        | cons s ss =>
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
          have hs := PlaneTree.size_pos s
          omega
  have hempty : IsEmpty (BlackVertex PlaneTree.leaf) := by
    constructor
    rintro ⟨⟨v, hv⟩, ho⟩
    cases v with
    | nil => simp at ho
    | cons i v =>
      rcases hv with ⟨s, hs⟩
      simp [PlaneTree.leaf] at hs
  unfold Ka
  simp only [Nat.zero_add, pow_one]
  have hzero : (∑' t : {t : PlaneTree // t.size = 1},
      twoTypeGW (muWhite a) muBlack t.1 *
        ∑ᶠ _u : BlackVertex t.1, phi (childCount t.1 _u.1.1)) = 0 := by
    have hfun : (fun t : {t : PlaneTree // t.size = 1} =>
        twoTypeGW (muWhite a) muBlack t.1 *
          ∑ᶠ _u : BlackVertex t.1, phi (childCount t.1 _u.1.1)) = (fun _ => 0) := by
      funext t
      have ht := hleaf t
      rw [ht]
      let _ : IsEmpty (BlackVertex PlaneTree.leaf) := hempty
      exact mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun u => isEmptyElim u)
    rw [hfun]
    exact tsum_zero
  rw [hzero, mul_zero]

/-- The perimeter mass at `a = 1/2`, with its critical rescaling. -/
theorem half_perimeter_eq (n : ℕ) (hn : 1 ≤ n) :
    (24 : ℝ) ^ n * (Qhull (1 / 2) {T | T.perimeter = n}).toReal =
      1 / 24 * gwSizeProb nuCrit (n + 1) := by
  rw [Qhull_perimeter_eq_Q _ hn, Q_perimeter_eq_tree_sum hn]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  have htree : (∑' t : {t : PlaneTree // t.size = n + 1},
      (ENNReal.ofReal ((1 / 24 : ℝ) ^ (n + 1) *
        twoTypeGW (muWhite (1 / 2)) muBlack t.1)).toReal) =
      ∑' t : {t : PlaneTree // t.size = n + 1},
        (1 / 24 : ℝ) ^ (n + 1) * twoTypeGW (muWhite (1 / 2)) muBlack t.1 := by
    apply tsum_congr
    intro t
    rw [ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (twoTypeGW_half_nonneg t.1)
  rw [htree]
  calc
    (24 : ℝ) ^ n * (∑' t : {t : PlaneTree // t.size = n + 1},
        (1 / 24 : ℝ) ^ (n + 1) * twoTypeGW (muWhite (1 / 2)) muBlack t.1) =
        ((24 : ℝ) ^ n * (1 / 24 : ℝ) ^ (n + 1)) *
          ∑' t : {t : PlaneTree // t.size = n + 1},
            twoTypeGW (muWhite (1 / 2)) muBlack t.1 := by
      rw [tsum_mul_left]
      ring
    _ = ((24 : ℝ) ^ n * (1 / 24 : ℝ) ^ (n + 1)) * gwSizeProb nuCrit (n + 1) := by
      rw [Proofs.Corollary6_7.main.1 (n + 1)]
    _ = ((24 : ℝ) ^ n * (1 / 24 : ℝ) ^ n) *
        (1 / 24 * gwSizeProb nuCrit (n + 1)) := by ring
    _ = _ := by rw [← mul_pow]; norm_num


private lemma natCast_add_one_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => (n : ℝ) + 1) (fun n : ℕ => (n : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  convert (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero using 1
  · ext n
    simp [Pi.div_apply]
  · norm_num

private lemma natCast_succ_rpow_isEquivalent (r : ℝ) :
    IsEquivalent atTop (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ r)
      (fun n : ℕ => (n : ℝ) ^ r) := by
  have h := IsEquivalent.rpow (fun n : ℕ => Nat.cast_nonneg n) natCast_add_one_isEquivalent (r := r)
  apply h.congr_left
  filter_upwards [] with n
  simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_one]

private lemma scaled_Ka_half (m : ℕ) :
    (24 : ℝ) ^ m * Ka (1 / 2) m =
      1 / 24 * ∑' t : {t : PlaneTree // t.size = m + 1},
        twoTypeGW (muWhite (1 / 2)) muBlack t.1 *
          ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1) := by
  rw [Ka, half_tree_factor', pow_succ]
  calc
    (24 : ℝ) ^ m * ((1 / 24 : ℝ) ^ m * (1 / 24) *
        ∑' t : {t : PlaneTree // t.size = m + 1},
          twoTypeGW (muWhite (1 / 2)) muBlack t.1 *
            ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1)) =
        ((24 : ℝ) ^ m * (1 / 24 : ℝ) ^ m) *
          (1 / 24 * ∑' t : {t : PlaneTree // t.size = m + 1},
            twoTypeGW (muWhite (1 / 2)) muBlack t.1 *
              ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1)) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

/-- The first rescaled input asymptotic for Theorem 1.1. -/
theorem x_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => (24 : ℝ) ^ n * (Qhull (1 / 2) {T | T.perimeter = n}).toReal)
      (fun n : ℕ => 1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3)|) *
        (n : ℝ) ^ (-(5 / 3 : ℝ))) := by
  have hcomp := Proofs.Corollary6_7.main.2.1.comp_tendsto (tendsto_add_atTop_nat 1)
  have hscaled : IsEquivalent atTop (fun n : ℕ => 1 / 24 * gwSizeProb nuCrit (n + 1))
      (fun n : ℕ => 1 / 24 * (((3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3)|) *
        ((n + 1 : ℕ) : ℝ) ^ (-5 / 3 : ℝ))) := by
    apply ((IsEquivalent.refl (u := fun _ : ℕ => (1 / 24 : ℝ))).mul hcomp).congr_left
    filter_upwards [] with n
    rfl
  have hshift : IsEquivalent atTop
      (fun n : ℕ => 1 / 24 * (((3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3)|) *
        ((n + 1 : ℕ) : ℝ) ^ (-5 / 3 : ℝ)))
      (fun n : ℕ => 1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3)|) *
        (n : ℝ) ^ (-5 / 3 : ℝ)) := by
    apply ((IsEquivalent.refl
      (u := fun _ : ℕ => 1 / 24 * ((3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3)|))).mul
        (natCast_succ_rpow_isEquivalent (-5 / 3))).congr_left
    filter_upwards [] with n
    simp only [Pi.mul_apply]
    ring
  have hfinal := hscaled.trans hshift
  have hfinal' := hfinal.congr_left (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (half_perimeter_eq n hn).symm)
  apply hfinal'.congr_right
  filter_upwards [] with n
  have he : (-5 / 3 : ℝ) = -(5 / 3) := by ring
  rw [he]

/-- The second rescaled input asymptotic for Theorem 1.1. -/
theorem y_isEquivalent :
    IsEquivalent atTop (fun m : ℕ => (24 : ℝ) ^ m * Ka (1 / 2) m)
      (fun m : ℕ => 1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
        (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|)) * (m : ℝ) ^ (1 / 3 : ℝ)) := by
  have hcomp := Proofs.Corollary6_7.main.2.2.comp_tendsto (tendsto_add_atTop_nat 1)
  have hscaled : IsEquivalent atTop (fun m : ℕ => 1 / 24 *
      (∑' t : {t : PlaneTree // t.size = m + 1},
        twoTypeGW (muWhite (1 / 2)) muBlack t.1 *
          ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1)))
      (fun m : ℕ => 1 / 24 * (((3 : ℝ) ^ (-1 / 6 : ℝ) /
        (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|)) *
          ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) := by
    apply ((IsEquivalent.refl (u := fun _ : ℕ => (1 / 24 : ℝ))).mul hcomp).congr_left
    filter_upwards [] with m
    rfl
  have hshift : IsEquivalent atTop
      (fun m : ℕ => 1 / 24 * (((3 : ℝ) ^ (-1 / 6 : ℝ) /
        (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|)) *
          ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)))
      (fun m : ℕ => 1 / 24 * ((3 : ℝ) ^ (-1 / 6 : ℝ) /
        (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|)) * (m : ℝ) ^ (1 / 3 : ℝ)) := by
    apply ((IsEquivalent.refl
      (u := fun _ : ℕ => 1 / 24 * (((3 : ℝ) ^ (-1 / 6 : ℝ) /
        (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|))))).mul
        (natCast_succ_rpow_isEquivalent (1 / 3))).congr_left
    filter_upwards [] with m
    simp only [Pi.mul_apply]
    ring
  have hfinal := hscaled.trans hshift
  apply hfinal.congr_left
  filter_upwards with m
  exact (scaled_Ka_half m).symm


private lemma isWhiteHullFinite_of_isWhiteHull {M : LocalMap Colour} {h : ExposureBoundaryMap}
    (hh : M.IsWhiteHull h) : M.IsWhiteHullFinite := by
  change M.realize.whiteHull.darts.Finite
  change M.realize.whiteHull.IsIsoTo (ballOf h) at hh
  cases h with
  | none =>
      change M.realize.whiteHull.root = none ∧ M.realize.whiteHull.darts = ∅ at hh
      rw [hh.2]
      exact Set.finite_empty
  | some hb =>
      obtain ⟨m, b⟩ := hb
      obtain ⟨g, hg, hrange, -, -⟩ := hh
      rw [← hrange]
      exact Set.finite_range g

private lemma isWhiteHull_unique {M : LocalMap Colour} {h k : ExposureBoundaryMap}
    (hh : M.IsWhiteHull h) (hk : M.IsWhiteHull k) : h = k := by
  classical
  change M.realize.whiteHull.IsIsoTo (ballOf h) at hh
  change M.realize.whiteHull.IsIsoTo (ballOf k) at hk
  cases h with
  | none =>
      cases k with
      | none => rfl
      | some kb =>
          obtain ⟨m, N⟩ := kb
          rcases hh with ⟨hroot, hdarts⟩
          rcases hk with ⟨g, hg, hgrange, hgroot, hgcomm⟩
          rw [hroot] at hgroot
          contradiction
  | some hb =>
      obtain ⟨m, L⟩ := hb
      cases k with
      | none =>
          rcases hk with ⟨hroot, hdarts⟩
          rcases hh with ⟨g, hg, hgrange, hgroot, hgcomm⟩
          rw [hroot] at hgroot
          contradiction
      | some kb =>
          obtain ⟨m', N⟩ := kb
          rcases hh with ⟨g, hg, hgrange, hgroot, hgcomm⟩
          rcases hk with ⟨g', hg', hgrange', hgroot', hgcomm'⟩
          let _ : Nonempty (Fin (2 * m')) := ⟨(chosenRaw N).rootDart⟩
          let e₀ : Fin (2 * m) → Fin (2 * m') := fun i => Function.invFun g' (g i)
          have he₀ (i : Fin (2 * m)) : g' (e₀ i) = g i := by
            apply Function.invFun_eq
            change g i ∈ Set.range g'
            rw [hgrange', ← hgrange]
            exact ⟨i, rfl⟩
          have he₀inj : Function.Injective e₀ := by
            intro i j hij
            apply hg
            rw [← he₀ i, ← he₀ j, hij]
          have he₀surj : Function.Surjective e₀ := by
            intro j
            have hj : g' j ∈ Set.range g := by
              rw [hgrange, ← hgrange']
              exact ⟨j, rfl⟩
            obtain ⟨i, hi⟩ := hj
            refine ⟨i, hg' ?_⟩
            rw [he₀, hi]
          let e : Fin (2 * m) ≃ Fin (2 * m') := Equiv.ofBijective e₀ ⟨he₀inj, he₀surj⟩
          have he (i : Fin (2 * m)) : g' (e i) = g i := he₀ i
          have hm : m = m' := by
            have hc := Fintype.card_congr e
            simp only [Fintype.card_fin] at hc
            omega
          subst m'
          have hraw : RawBoundaryMapIso (chosenRaw L) (chosenRaw N) := by
            rw [rawBoundaryMapIso_iff]
            refine ⟨e, ?_, ?_, ?_⟩
            · intro i
              apply hg'
              rw [he]
              calc
                g ((chosenRaw L).rotation.edge i) = M.realize.whiteHull.edge (g i) :=
                  (hgcomm i).1.symm
                _ = M.realize.whiteHull.edge (g' (e i)) :=
                  congrArg M.realize.whiteHull.edge (he i).symm
                _ = g' ((chosenRaw N).rotation.edge (e i)) := (hgcomm' (e i)).1
            · intro i
              apply hg'
              rw [he]
              calc
                g ((chosenRaw L).rotation.vertex i) = M.realize.whiteHull.vertex (g i) :=
                  (hgcomm i).2.1.symm
                _ = M.realize.whiteHull.vertex (g' (e i)) :=
                  congrArg M.realize.whiteHull.vertex (he i).symm
                _ = g' ((chosenRaw N).rotation.vertex (e i)) := (hgcomm' (e i)).2.1
            · apply hg'
              rw [he]
              exact Option.some.inj (hgroot.symm.trans hgroot')
          have hLN : L = N := by
            have hq : BoundaryMap.ofRaw (chosenRaw L) = BoundaryMap.ofRaw (chosenRaw N) :=
              BoundaryMap.ofRaw_eq_iff.mpr hraw
            simpa only [chosenRaw, Function.surjInv_eq] using hq
          subst N
          rfl


private lemma measure_whiteFinite_black_eq {ν : Measure (LocalMap Colour)}
    (hshape : ∀ᵐ M ∂ν, M.IsNice → M.IsWhiteHullFinite → ∃ h, IsHullMap h ∧ M.IsWhiteHull h ∧
      M.whitePerimeter = (h.perimeter : ℕ∞))
    (hmeasN : MeasurableSet {M : LocalMap Colour | M.IsNice})
    (hmeasH : ∀ h, MeasurableSet {M : LocalMap Colour | M.IsWhiteHull h})
    (_hmeasW : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n})
    (hmeasB : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.blackPerimeter = n})
    (_hmeasWF : MeasurableSet {M : LocalMap Colour | M.IsWhiteHullFinite}) (k l : ℕ) :
    ν {M | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧ M.IsWhiteHullFinite ∧
        M.blackPerimeter = (l : ℕ∞)} =
      ∑' h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k},
        ν {M | M.IsNice ∧ M.IsWhiteHull h.1 ∧ M.blackPerimeter = (l : ℕ∞)} := by
  classical
  let A : Set (LocalMap Colour) := {M | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧
    M.IsWhiteHullFinite ∧ M.blackPerimeter = (l : ℕ∞)}
  let U : Set (LocalMap Colour) := ⋃ h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k},
    {M | M.IsNice ∧ M.IsWhiteHull h.1 ∧ M.blackPerimeter = (l : ℕ∞)}
  have hset : A =ᵐ[ν] U := by
    filter_upwards [hshape] with M hs
    apply propext
    constructor
    · intro hM
      rcases hM with ⟨hn, hw, hf, hb⟩
      obtain ⟨h, hh, hMh, hp⟩ := hs hn hf
      have hk : h.perimeter = k := by
        have he : (k : ℕ∞) = (h.perimeter : ℕ∞) := hw.symm.trans hp
        exact_mod_cast he.symm
      apply Set.mem_iUnion.mpr
      refine ⟨⟨h, hh, hk⟩, ?_⟩
      exact ⟨hn, hMh, hb⟩
    · intro hM
      obtain ⟨h, hM⟩ := Set.mem_iUnion.mp hM
      rcases hM with ⟨hn, hMh, hb⟩
      obtain ⟨h', hh', hMh', hp⟩ := hs hn (isWhiteHullFinite_of_isWhiteHull hMh)
      have heq : h' = h.1 := isWhiteHull_unique hMh' hMh
      have hw : M.whitePerimeter = (k : ℕ∞) := by
        rw [hp, heq, h.2.2]
      exact ⟨hn, hw, isWhiteHullFinite_of_isWhiteHull hMh, hb⟩
  calc
    ν A = ν U := measure_congr hset
    _ = _ := by
      apply measure_iUnion
      · intro h₁ h₂ hne
        apply Set.disjoint_left.mpr
        intro M hM₁ hM₂
        apply hne
        apply Subtype.ext
        exact isWhiteHull_unique hM₁.2.1 hM₂.2.1
      · intro h
        have he : {M : LocalMap Colour | M.IsNice ∧ M.IsWhiteHull h.1 ∧
            M.blackPerimeter = (l : ℕ∞)} =
            {M : LocalMap Colour | M.IsNice} ∩ {M : LocalMap Colour | M.IsWhiteHull h.1} ∩
              {M : LocalMap Colour | M.blackPerimeter = (l : ℕ∞)} := by
          ext M
          simp [and_assoc]
        rw [he]
        exact (hmeasN.inter (hmeasH h.1)).inter (hmeasB l)


private lemma Qhull_singleton_offHull (a : ℝ) {T : ExposureBoundaryMap}
    (hT : ¬ IsHullMap T) : Qhull a {T} = 0 := by
  classical
  have htri : ¬ IsTriangulationWithBoundary T := fun ht => hT (Or.inr ht)
  have hne : T ≠ none := fun he => hT (he ▸ Or.inl rfl)
  have hQ : Q a {T} = exposureWeight a T := by
    simp only [Q, Measure.sum_apply _ (measurableSet_singleton T),
      Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton T), smul_eq_mul]
    rw [tsum_eq_single T (fun N hN => by simp [hN])]
    simp
  have hdirac : (Measure.dirac (none : ExposureBoundaryMap)) ({T} : Set ExposureBoundaryMap) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton T)]
    simp [hne]
  rw [Qhull, Measure.add_apply, Measure.smul_apply, hQ, hdirac, exposureWeight, ite_eq_right htri]
  simp

private lemma Qhull_perimeter_eq_tsum_hulls (a : ℝ) (k : ℕ) :
    Qhull a {T | T.perimeter = k} =
      ∑' h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k}, Qhull a {h.1} := by
  classical
  have hsingle : ∀ T : {T : ExposureBoundaryMap // ¬ IsHullMap T}, Qhull a {T.1} = 0 :=
    fun T => Qhull_singleton_offHull a T.2
  have hnull : Qhull a {T | ¬ IsHullMap T} = 0 := by
    have hset : {T : ExposureBoundaryMap | ¬ IsHullMap T} =
        ⋃ T : {T : ExposureBoundaryMap // ¬ IsHullMap T}, ({T.1} : Set ExposureBoundaryMap) := by
      ext T
      constructor
      · intro hT
        exact Set.mem_iUnion.mpr ⟨⟨T, hT⟩, rfl⟩
      · intro hT
        obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hT
        exact Set.mem_singleton_iff.mp hS ▸ S.2
    rw [hset]
    rw [measure_iUnion]
    · exact ENNReal.tsum_eq_zero.mpr hsingle
    · intro S T hne
      apply Set.disjoint_left.mpr
      intro U hU hU'
      apply hne
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp hU).symm.trans (Set.mem_singleton_iff.mp hU')
    · intro T
      exact measurableSet_singleton T.1
  have hsupport : ∀ᵐ T ∂(Qhull a), IsHullMap T := by
    rw [MeasureTheory.ae_iff]
    exact hnull
  have hset : {T : ExposureBoundaryMap | T.perimeter = k} =ᵐ[Qhull a]
      ⋃ h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k},
        ({h.1} : Set ExposureBoundaryMap) := by
    filter_upwards [hsupport] with T hT
    apply propext
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨⟨T, hT, hp⟩, rfl⟩
    · intro hp
      obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_singleton_iff.mp hh ▸ h.2.2
  calc
    Qhull a {T | T.perimeter = k} = Qhull a
        (⋃ h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k},
          ({h.1} : Set ExposureBoundaryMap)) := measure_congr hset
    _ = _ := by
      apply measure_iUnion
      · intro h₁ h₂ hne
        apply Set.disjoint_left.mpr
        intro T hT hT'
        apply hne
        apply Subtype.ext
        exact (Set.mem_singleton_iff.mp hT).symm.trans (Set.mem_singleton_iff.mp hT')
      · intro h
        exact measurableSet_singleton h.1


private def splitCoreConstant (k l : ℕ) : ℝ :=
  72 * Real.sqrt (6 * Real.pi) * 12 ^ k * ((k + l).choose k : ℝ) * 12 ^ l * Ka (1 / 2) l

private lemma tsum_whiteCore {ν : Measure (LocalMap Colour)}
    (hcore : ∀ h : ExposureBoundaryMap, IsHullMap h → ∀ m : ℕ, 1 ≤ m →
      ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
        ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
          ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - 1 / 2) m) *
          Qhull (1 / 2) {h})
    (hzero : ∀ h : ExposureBoundaryMap,
      ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = 0} = 0) (k l : ℕ) :
    (∑' h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k},
      ν {M | M.IsNice ∧ M.IsWhiteHull h.1 ∧ M.blackPerimeter = (l : ℕ∞)}) =
      ENNReal.ofReal (splitCoreConstant k l) * Qhull (1 / 2) {T | T.perimeter = k} := by
  by_cases hl : 1 ≤ l
  · calc
      _ = ∑' h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k},
          ENNReal.ofReal (splitCoreConstant k l) * Qhull (1 / 2) {h.1} := by
        apply tsum_congr
        intro h
        rw [hcore h.1 h.2.1 l hl, h.2.2]
        norm_num [splitCoreConstant]
      _ = ENNReal.ofReal (splitCoreConstant k l) *
          ∑' h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k},
            Qhull (1 / 2) {h.1} := ENNReal.tsum_mul_left
      _ = _ := by rw [← Qhull_perimeter_eq_tsum_hulls]
  · have hl0 : l = 0 := by omega
    subst l
    have hsum0 : (∑' h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = k},
        ν {M | M.IsNice ∧ M.IsWhiteHull h.1 ∧ M.blackPerimeter = ((0 : ℕ) : ℕ∞)}) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro h
      simpa using hzero h.1
    rw [hsum0]
    simp [splitCoreConstant, Ka_zero]

private lemma measure_whiteFixed_whiteFinite_tsum {ν : Measure (LocalMap Colour)}
    (hdich : ∀ᵐ M ∂ν, M.IsNice → M.whitePerimeter ≠ ⊤ ∨ M.blackPerimeter ≠ ⊤ →
      M.whitePerimeter ≠ ⊤ ∧ M.blackPerimeter ≠ ⊤ ∧ Xor M.IsWhiteHullFinite M.IsBlackHullFinite)
    (hmeasN : MeasurableSet {M : LocalMap Colour | M.IsNice})
    (hmeasW : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n})
    (hmeasB : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.blackPerimeter = n})
    (hmeasWF : MeasurableSet {M : LocalMap Colour | M.IsWhiteHullFinite}) (k : ℕ) :
    ν {M | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧ M.IsWhiteHullFinite} =
      ∑' l : ℕ, ν {M | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧ M.IsWhiteHullFinite ∧
        M.blackPerimeter = (l : ℕ∞)} := by
  classical
  let A : Set (LocalMap Colour) := {M | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧
    M.IsWhiteHullFinite}
  let U : Set (LocalMap Colour) := ⋃ l : ℕ, {M | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧
    M.IsWhiteHullFinite ∧ M.blackPerimeter = (l : ℕ∞)}
  have hset : A =ᵐ[ν] U := by
    filter_upwards [hdich] with M hd
    apply propext
    constructor
    · rintro ⟨hn, hw, hf⟩
      obtain ⟨hw', hb, hx⟩ := hd hn (Or.inl (by simp [hw]))
      obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp hb
      exact Set.mem_iUnion.mpr ⟨l, hn, hw, hf, hl.symm⟩
    · intro hM
      obtain ⟨l, hn, hw, hf, hb⟩ := Set.mem_iUnion.mp hM
      exact ⟨hn, hw, hf⟩
  calc
    ν A = ν U := measure_congr hset
    _ = _ := by
      apply measure_iUnion
      · intro l₁ l₂ hne
        apply Set.disjoint_left.mpr
        intro M hM₁ hM₂
        apply hne
        exact_mod_cast hM₁.2.2.2.symm.trans hM₂.2.2.2
      · intro l
        have he : {M : LocalMap Colour | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧
            M.IsWhiteHullFinite ∧ M.blackPerimeter = (l : ℕ∞)} =
            {M : LocalMap Colour | M.IsNice} ∩ {M : LocalMap Colour |
              M.whitePerimeter = (k : ℕ∞)} ∩ {M : LocalMap Colour | M.IsWhiteHullFinite} ∩
                {M : LocalMap Colour | M.blackPerimeter = (l : ℕ∞)} := by
          ext M
          simp [and_assoc]
        rw [he]
        exact ((hmeasN.inter (hmeasW k)).inter hmeasWF).inter (hmeasB l)

private lemma measure_whiteFinite_blackFixed_tsum {ν : Measure (LocalMap Colour)}
    (hshape : ∀ᵐ M ∂ν, M.IsNice → M.IsWhiteHullFinite → ∃ h, IsHullMap h ∧ M.IsWhiteHull h ∧
      M.whitePerimeter = (h.perimeter : ℕ∞))
    (hmeasN : MeasurableSet {M : LocalMap Colour | M.IsNice})
    (hmeasW : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n})
    (hmeasB : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.blackPerimeter = n})
    (hmeasWF : MeasurableSet {M : LocalMap Colour | M.IsWhiteHullFinite}) (l : ℕ) :
    ν {M | M.IsNice ∧ M.IsWhiteHullFinite ∧ M.blackPerimeter = (l : ℕ∞)} =
      ∑' k : ℕ, ν {M | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧ M.IsWhiteHullFinite ∧
        M.blackPerimeter = (l : ℕ∞)} := by
  classical
  let A : Set (LocalMap Colour) := {M | M.IsNice ∧ M.IsWhiteHullFinite ∧
    M.blackPerimeter = (l : ℕ∞)}
  let U : Set (LocalMap Colour) := ⋃ k : ℕ, {M | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧
    M.IsWhiteHullFinite ∧ M.blackPerimeter = (l : ℕ∞)}
  have hset : A =ᵐ[ν] U := by
    filter_upwards [hshape] with M hs
    apply propext
    constructor
    · rintro ⟨hn, hf, hb⟩
      obtain ⟨h, hh, hMh, hp⟩ := hs hn hf
      exact Set.mem_iUnion.mpr ⟨h.perimeter, hn, hp, hf, hb⟩
    · intro hM
      obtain ⟨k, hn, hw, hf, hb⟩ := Set.mem_iUnion.mp hM
      exact ⟨hn, hf, hb⟩
  calc
    ν A = ν U := measure_congr hset
    _ = _ := by
      apply measure_iUnion
      · intro k₁ k₂ hne
        apply Set.disjoint_left.mpr
        intro M hM₁ hM₂
        apply hne
        exact_mod_cast hM₁.2.1.symm.trans hM₂.2.1
      · intro k
        have he : {M : LocalMap Colour | M.IsNice ∧ M.whitePerimeter = (k : ℕ∞) ∧
            M.IsWhiteHullFinite ∧ M.blackPerimeter = (l : ℕ∞)} =
            {M : LocalMap Colour | M.IsNice} ∩ {M : LocalMap Colour |
              M.whitePerimeter = (k : ℕ∞)} ∩ {M : LocalMap Colour | M.IsWhiteHullFinite} ∩
                {M : LocalMap Colour | M.blackPerimeter = (l : ℕ∞)} := by
          ext M
          simp [and_assoc]
        rw [he]
        exact ((hmeasN.inter (hmeasW k)).inter hmeasWF).inter (hmeasB l)


private lemma Qhull_half_perimeter_ne_top (k : ℕ) :
    Qhull (1 / 2 : ℝ) {T | T.perimeter = k} ≠ ⊤ := by
  classical
  have hQ := Proofs.HullWeights.Q_perimeter_ne_top (a := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) k
  have hD : (Measure.dirac (none : ExposureBoundaryMap))
      {T : ExposureBoundaryMap | T.perimeter = k} ≠ ⊤ := by
    rw [Measure.dirac_apply' _ (by trivial)]
    by_cases hn : (none : ExposureBoundaryMap) ∈ {T : ExposureBoundaryMap | T.perimeter = k}
    · rw [Set.indicator_of_mem hn]
      simp
    · rw [Set.indicator_of_notMem hn]
      simp
  rw [Qhull, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.add_ne_top.mpr ⟨hQ, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD⟩

private lemma splitCoreConstant_nonneg (k l : ℕ) : 0 ≤ splitCoreConstant k l := by
  have hK := Proofs.HullWeights.Ka_nonneg (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) l
  dsimp [splitCoreConstant]
  positivity

private lemma split_twelve_pow (n m : ℕ) :
    (12 : ℝ) ^ n * 12 ^ m = (1 / 2 : ℝ) ^ (n + m) * ((24 : ℝ) ^ n * 24 ^ m) := by
  calc
    (12 : ℝ) ^ n * 12 ^ m = ((1 / 2 : ℝ) * 24) ^ n * ((1 / 2 : ℝ) * 24) ^ m := by norm_num
    _ = ((1 / 2 : ℝ) ^ n * 24 ^ n) * ((1 / 2 : ℝ) ^ m * 24 ^ m) := by
      rw [mul_pow, mul_pow]
    _ = _ := by rw [pow_add]; ring

private lemma splitCoreConstant_left_real (n m : ℕ) :
    splitCoreConstant n m * (Qhull (1 / 2) {T | T.perimeter = n}).toReal =
      72 * Real.sqrt (6 * Real.pi) * (((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m) *
        ((24 : ℝ) ^ n * (Qhull (1 / 2) {T | T.perimeter = n}).toReal *
          ((24 : ℝ) ^ m * Ka (1 / 2) m))) := by
  unfold splitCoreConstant
  calc
    _ = 72 * Real.sqrt (6 * Real.pi) * ((n + m).choose n : ℝ) *
        ((12 : ℝ) ^ n * 12 ^ m) * Ka (1 / 2) m *
          (Qhull (1 / 2) {T | T.perimeter = n}).toReal := by ring
    _ = _ := by rw [split_twelve_pow]; ring

private lemma splitCoreConstant_right_real (n m : ℕ) :
    splitCoreConstant m n * (Qhull (1 / 2) {T | T.perimeter = m}).toReal =
      72 * Real.sqrt (6 * Real.pi) * (((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m) *
        ((24 : ℝ) ^ m * (Qhull (1 / 2) {T | T.perimeter = m}).toReal *
          ((24 : ℝ) ^ n * Ka (1 / 2) n))) := by
  have hc : m + n = n + m := by omega
  have hchoose : ((m + n).choose m : ℝ) = ((m + n).choose n : ℝ) := by
    norm_cast
    exact Nat.choose_symm_add
  have hs : (12 : ℝ) ^ m * 12 ^ n =
      (1 / 2 : ℝ) ^ (n + m) * ((24 : ℝ) ^ m * 24 ^ n) := by
    calc
      (12 : ℝ) ^ m * 12 ^ n = (1 / 2 : ℝ) ^ (m + n) * ((24 : ℝ) ^ m * 24 ^ n) :=
        split_twelve_pow m n
      _ = _ := by rw [hc]
  unfold splitCoreConstant
  calc
    _ = 72 * Real.sqrt (6 * Real.pi) * ((n + m).choose n : ℝ) *
        ((12 : ℝ) ^ m * 12 ^ n) * Ka (1 / 2) n *
          (Qhull (1 / 2) {T | T.perimeter = m}).toReal := by
      rw [show n + m = m + n by omega, hchoose]
      ring
    _ = 72 * Real.sqrt (6 * Real.pi) * ((n + m).choose n : ℝ) *
        ((1 / 2 : ℝ) ^ (n + m) * ((24 : ℝ) ^ m * 24 ^ n)) * Ka (1 / 2) n *
          (Qhull (1 / 2) {T | T.perimeter = m}).toReal := by rw [hs]
    _ = _ := by ring

/-- The finite-interface split formula for Theorem 1.1. -/
theorem split_of {ν : Measure (LocalMap Colour)}
    (hcore : ∀ h : ExposureBoundaryMap, IsHullMap h → ∀ m : ℕ, 1 ≤ m →
      ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
        ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
          ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - 1 / 2) m) *
          Qhull (1 / 2) {h})
    (hzero : ∀ h : ExposureBoundaryMap,
      ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = 0} = 0)
    (hdich : ∀ᵐ M ∂ν, M.IsNice → M.whitePerimeter ≠ ⊤ ∨ M.blackPerimeter ≠ ⊤ →
      M.whitePerimeter ≠ ⊤ ∧ M.blackPerimeter ≠ ⊤ ∧ Xor M.IsWhiteHullFinite M.IsBlackHullFinite)
    (hshape : ∀ᵐ M ∂ν, M.IsNice → M.IsWhiteHullFinite → ∃ h, IsHullMap h ∧ M.IsWhiteHull h ∧
      M.whitePerimeter = (h.perimeter : ℕ∞))
    (hsym : ∀ n : ℕ, ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ ¬ M.IsWhiteHullFinite} =
      ν {M | M.IsNice ∧ M.blackPerimeter = (n : ℕ∞) ∧ ¬ M.IsBlackHullFinite})
    (hmeasN : MeasurableSet {M : LocalMap Colour | M.IsNice})
    (hmeasH : ∀ h, MeasurableSet {M : LocalMap Colour | M.IsWhiteHull h})
    (hmeasW : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n})
    (hmeasB : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.blackPerimeter = n})
    (hmeasWF : MeasurableSet {M : LocalMap Colour | M.IsWhiteHullFinite})
    (hmeasBF : MeasurableSet {M : LocalMap Colour | M.IsBlackHullFinite}) :
    ∀ᶠ n : ℕ in atTop, (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal =
      72 * Real.sqrt (6 * Real.pi) * ∑' m : ℕ, ((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m) *
        ((24 : ℝ) ^ n * (Qhull (1 / 2) {T | T.perimeter = n}).toReal * ((24 : ℝ) ^ m * Ka (1 / 2) m) +
          (24 : ℝ) ^ m * (Qhull (1 / 2) {T | T.perimeter = m}).toReal * ((24 : ℝ) ^ n * Ka (1 / 2) n)) := by
  classical
  have _hmeasBF := hmeasBF
  filter_upwards [eventually_ge_atTop 1] with n hn
  let A : Set (LocalMap Colour) := {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
    M.IsWhiteHullFinite}
  let B : Set (LocalMap Colour) := {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
    ¬ M.IsWhiteHullFinite}
  let C : Set (LocalMap Colour) := {M | M.IsNice ∧ M.IsWhiteHullFinite ∧
    M.blackPerimeter = (n : ℕ∞)}
  let D : Set (LocalMap Colour) := {M | M.IsNice ∧ M.blackPerimeter = (n : ℕ∞) ∧
    ¬ M.IsBlackHullFinite}
  have hBD : ν B = ν D := hsym n
  have hDC : ν D = ν C := by
    apply measure_congr
    filter_upwards [hdich] with M hd
    apply propext
    constructor
    · rintro ⟨hnice, hb, hbf⟩
      obtain ⟨hw, hb', hx⟩ := hd hnice (Or.inr (by simp [hb]))
      have hf : M.IsWhiteHullFinite := by
        cases hx with
        | inl h => exact h.1
        | inr h => exact False.elim (hbf h.1)
      exact ⟨hnice, hf, hb⟩
    · rintro ⟨hnice, hf, hb⟩
      obtain ⟨hw, hb', hx⟩ := hd hnice (Or.inr (by simp [hb]))
      have hbf : ¬ M.IsBlackHullFinite := by
        cases hx with
        | inl h => exact h.2
        | inr h => exact False.elim (h.2 hf)
      exact ⟨hnice, hb, hbf⟩
  have hEA : ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞)} = ν A + ν B := by
    have hset : {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞)} = A ∪ B := by
      ext M
      change M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ↔
        (M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ M.IsWhiteHullFinite) ∨
          (M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ ¬ M.IsWhiteHullFinite)
      by_cases hf : M.IsWhiteHullFinite <;> simp [hf]
    rw [hset]
    apply measure_union
    · apply Set.disjoint_left.mpr
      intro M hM hM'
      exact hM'.2.2 hM.2.2
    · have he : B = ({M : LocalMap Colour | M.IsNice} ∩
          {M : LocalMap Colour | M.whitePerimeter = (n : ℕ∞)} ∩
            {M : LocalMap Colour | M.IsWhiteHullFinite}ᶜ) := by
        ext M
        simp [B, and_assoc]
      rw [he]
      exact (hmeasN.inter (hmeasW n)).inter hmeasWF.compl
  have hA : ν A = ∑' m : ℕ, ENNReal.ofReal (splitCoreConstant n m) *
      Qhull (1 / 2) {T | T.perimeter = n} := by
    calc
      ν A = ∑' m : ℕ, ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
          M.IsWhiteHullFinite ∧ M.blackPerimeter = (m : ℕ∞)} :=
        measure_whiteFixed_whiteFinite_tsum hdich hmeasN hmeasW hmeasB hmeasWF n
      _ = ∑' m : ℕ, ∑' h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = n},
          ν {M | M.IsNice ∧ M.IsWhiteHull h.1 ∧ M.blackPerimeter = (m : ℕ∞)} := by
        apply tsum_congr
        intro m
        exact measure_whiteFinite_black_eq hshape hmeasN hmeasH hmeasW hmeasB hmeasWF n m
      _ = _ := by
        apply tsum_congr
        intro m
        exact tsum_whiteCore hcore hzero n m
  have hC : ν C = ∑' m : ℕ, ENNReal.ofReal (splitCoreConstant m n) *
      Qhull (1 / 2) {T | T.perimeter = m} := by
    calc
      ν C = ∑' m : ℕ, ν {M | M.IsNice ∧ M.whitePerimeter = (m : ℕ∞) ∧
          M.IsWhiteHullFinite ∧ M.blackPerimeter = (n : ℕ∞)} :=
        measure_whiteFinite_blackFixed_tsum hshape hmeasN hmeasW hmeasB hmeasWF n
      _ = ∑' m : ℕ, ∑' h : {h : ExposureBoundaryMap // IsHullMap h ∧ h.perimeter = m},
          ν {M | M.IsNice ∧ M.IsWhiteHull h.1 ∧ M.blackPerimeter = (n : ℕ∞)} := by
        apply tsum_congr
        intro m
        exact measure_whiteFinite_black_eq hshape hmeasN hmeasH hmeasW hmeasB hmeasWF m n
      _ = _ := by
        apply tsum_congr
        intro m
        exact tsum_whiteCore hcore hzero m n
  have hsum : ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞)} = ∑' m : ℕ,
      (ENNReal.ofReal (splitCoreConstant n m) * Qhull (1 / 2) {T | T.perimeter = n} +
        ENNReal.ofReal (splitCoreConstant m n) * Qhull (1 / 2) {T | T.perimeter = m}) := by
    rw [hEA, hBD, hDC, hA, hC, ENNReal.tsum_add]
  rw [hsum, ENNReal.tsum_toReal_eq (fun m => ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Qhull_half_perimeter_ne_top n),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Qhull_half_perimeter_ne_top m)⟩)]
  have hreal : ∀ m : ℕ,
      (ENNReal.ofReal (splitCoreConstant n m) * Qhull (1 / 2) {T | T.perimeter = n} +
        ENNReal.ofReal (splitCoreConstant m n) * Qhull (1 / 2) {T | T.perimeter = m}).toReal =
        72 * Real.sqrt (6 * Real.pi) * (((n + m).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + m) *
          ((24 : ℝ) ^ n * (Qhull (1 / 2) {T | T.perimeter = n}).toReal *
              ((24 : ℝ) ^ m * Ka (1 / 2) m) +
            (24 : ℝ) ^ m * (Qhull (1 / 2) {T | T.perimeter = m}).toReal *
              ((24 : ℝ) ^ n * Ka (1 / 2) n))) := by
    intro m
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Qhull_half_perimeter_ne_top n))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Qhull_half_perimeter_ne_top m)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (splitCoreConstant_nonneg n m),
      ENNReal.toReal_ofReal (splitCoreConstant_nonneg m n), splitCoreConstant_left_real,
      splitCoreConstant_right_real]
    ring
  rw [tsum_congr hreal, tsum_mul_left]

/-- The joint asymptotic in Theorem 1.1, conditional only on the hull-finiteness dichotomy. -/
theorem main_of_dich {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation (1 / 2) μ ν)
    (hdich : ∀ᵐ M ∂ν, M.IsNice → M.whitePerimeter ≠ ⊤ ∨ M.blackPerimeter ≠ ⊤ →
      M.whitePerimeter ≠ ⊤ ∧ M.blackPerimeter ≠ ⊤ ∧
        Xor M.IsWhiteHullFinite M.IsBlackHullFinite) :
    IsEquivalent atTop (fun n : ℕ => (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal)
      (fun n : ℕ => (3 : ℝ) ^ (2 / 3 : ℝ) / (2 * Real.Gamma (-2 / 3) ^ 2) *
        (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  have hmeasN : MeasurableSet {M : LocalMap Colour | M.IsNice} :=
    LocalMeasurability.measurableSet_isNice_of LocalMap.measurable_canonicalRealization
      (fun M => M.canonicalRealization_isRealization)
      (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY)
  have hmeasH (h : ExposureBoundaryMap) : MeasurableSet {M : LocalMap Colour | M.IsWhiteHull h} :=
    LocalMeasurability.measurableSet_isWhiteHull_of LocalMap.measurable_canonicalRealization
      (fun M => M.canonicalRealization_isRealization)
      (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY) h
  have hmeasW (n : ℕ∞) : MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n} :=
    LocalMeasurability.measurableSet_whitePerimeter_eq_of LocalMap.measurable_canonicalRealization
      (fun M => M.canonicalRealization_isRealization)
      (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY) n
  have hmeasB (n : ℕ∞) : MeasurableSet {M : LocalMap Colour | M.blackPerimeter = n} :=
    LocalMeasurability.measurableSet_blackPerimeter_eq_of LocalMap.measurable_canonicalRealization
      (fun M => M.canonicalRealization_isRealization)
      (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY) n
  have hmeasWF : MeasurableSet {M : LocalMap Colour | M.IsWhiteHullFinite} :=
    LocalMeasurability.measurableSet_isWhiteHullFinite_of LocalMap.measurable_canonicalRealization
      (fun M => M.canonicalRealization_isRealization)
      (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY)
  have hmeasBF : MeasurableSet {M : LocalMap Colour | M.IsBlackHullFinite} :=
    LocalMeasurability.measurableSet_isBlackHullFinite_of LocalMap.measurable_canonicalRealization
      (fun M => M.canonicalRealization_isRealization)
      (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY)
  have hshape : ∀ᵐ M ∂ν, M.IsNice → M.IsWhiteHullFinite → ∃ h, IsHullMap h ∧ M.IsWhiteHull h ∧
      M.whitePerimeter = (h.perimeter : ℕ∞) := by
    filter_upwards [HullSupport.hshape_of (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 ≤ 1) hμ hν
      (fun M => Proofs.LocalMapExistsIsRealization.main M)
      (fun hX hn hfin => DartMap.whiteHull_isHullShaped hX hn hfin)] with M hM
    intro hnice hfin
    obtain ⟨h, hh, hhM, hp, _⟩ := hM hnice hfin
    exact ⟨h, hh, hhM, hp⟩
  have hsym (n : ℕ) : ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ ¬ M.IsWhiteHullFinite} =
      ν {M | M.IsNice ∧ M.blackPerimeter = (n : ℕ∞) ∧ ¬ M.IsBlackHullFinite} :=
    HullSupport.hsym_of hμ hν (fun M => Proofs.LocalMapExistsIsRealization.main M)
      (fun M => Proofs.LocalMapExistsIsRealization.main M) hmeasN hmeasW hmeasB hmeasWF hmeasBF n
  have hsplit := split_of
    (fun h hh m hm => Proposition42.core (by norm_num) (by norm_num) hμ hν h hh m hm)
    (fun h => Proposition42Zero.main (by norm_num) (by norm_num) hμ hν h)
    hdich hshape hsym hmeasN hmeasH hmeasW hmeasB hmeasWF hmeasBF
  exact joint_of_split
    (x := fun n : ℕ => (24 : ℝ) ^ n * (Qhull (1 / 2) {T | T.perimeter = n}).toReal)
    (y := fun n : ℕ => (24 : ℝ) ^ n * Ka (1 / 2) n)
    (fun n => by positivity)
    (fun n => mul_nonneg (by positivity) (HullWeights.Ka_nonneg (by norm_num) (by norm_num) n))
    x_isEquivalent y_isEquivalent hsplit

end PercolationLooptrees.Proofs.Theorem11Joint
