module

public import PercolationLooptrees.Defs.Exposure
import BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration

/-!
# Helpers for `PercolationLooptrees.remark_3_3`

The generating function `G(z) = Σ_k q_k z^k = z/24 + ((1 − z)^{3/2} − 1)/(24√3)` on `[0,1]` gives
`Z• = G(1) = γ/(24√3)` and, by an Abel-type argument for nonnegative coefficients,
`Σ_k k q_k = lim_{z → 1⁻} (G(1) − G(z))/(1 − z) = 1/24`. Hence the mean of `μ•` is
`(1/24 − Z•)/Z• = 1/γ`. The mean of the geometric law `μ∘_a` is `ξ/(1 − ξ) = γ/(2a)`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter Topology
open scoped ENNReal NNReal

namespace PercolationLooptrees.Proofs.Remark3_3

open PercolationLooptrees

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := by positivity

private lemma sqrt_three_gt_one : 1 < Real.sqrt 3 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma gammaC_pos : 0 < gammaC := by
  rw [gammaC]
  linarith [sqrt_three_gt_one]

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

/-- `Σ_k q_k = 1/24 − 1/(24√3)`. -/
private lemma hasSum_q_one : HasSum q (1 / 24 - 1 / (24 * Real.sqrt 3)) := by
  have h := hasSum_q 1 (by norm_num) le_rfl
  rw [show ((1 : ℝ) - 1) ^ (3 / 2 : ℝ) = 0 by
    rw [sub_self]; exact Real.zero_rpow (by norm_num)] at h
  simp only [one_pow, mul_one] at h
  convert h using 1
  ring

private lemma hasSum_q_succ :
    HasSum (fun j : ℕ => q (j + 1)) (1 / 24 - 1 / (24 * Real.sqrt 3)) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_q_one
  simpa [q_zero] using h

/-- `Z• = γ/(24√3)`. -/
lemma Zbullet_eq : Zbullet = gammaC / (24 * Real.sqrt 3) := by
  rw [Zbullet, hasSum_q_succ.tsum_eq, gammaC]
  field_simp [sqrt_three_pos.ne']

/-- For `0 ≤ z < 1`: `Σ_k q_k (1 + z + ⋯ + z^{k−1}) = (G(1) − G(z))/(1 − z)
= 1/24 − √(1 − z)/(24√3)`. -/
private lemma hasSum_q_geom {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k : ℕ => q k * ∑ i ∈ Finset.range k, z ^ i)
      (1 / 24 - Real.sqrt (1 - z) / (24 * Real.sqrt 3)) := by
  have hd := (hasSum_q_one.sub (hasSum_q z hz0 hz1.le)).div_const (1 - z)
  have hpos : 0 < 1 - z := by linarith
  have hne : z - 1 ≠ 0 := by linarith
  have hr : (1 - z) ^ (3 / 2 : ℝ) = (1 - z) * Real.sqrt (1 - z) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_one]
  convert hd using 1
  · ext k
    rw [geom_sum_eq hz1.ne k]
    field_simp
    ring
  · rw [hr]
    field_simp [sqrt_three_pos.ne', hpos.ne']
    ring

/-- `Σ_k k q_k = 1/24`. -/
lemma hasSum_mul_q : HasSum (fun k : ℕ => (k : ℝ) * q k) (1 / 24) := by
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * q k := fun k => mul_nonneg k.cast_nonneg (q_nonneg k)
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, (k : ℝ) * q k ≤ 1 / 24 := by
    intro N
    let P : ℝ → ℝ := fun z => ∑ k ∈ Finset.range N, q k * ∑ i ∈ Finset.range k, z ^ i
    have hP : Continuous P :=
      continuous_finsetSum _ fun k _ =>
        continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_pow i)
    have hP1 : P 1 = ∑ k ∈ Finset.range N, (k : ℝ) * q k := by
      simp only [P, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have ht : Tendsto P (𝓝[<] 1) (𝓝 (P 1)) :=
      hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [← hP1]
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    have hs := hasSum_q_geom hz.1.le hz.2
    have h1 : P z ≤ 1 / 24 - Real.sqrt (1 - z) / (24 * Real.sqrt 3) :=
      sum_le_hasSum (Finset.range N) (fun k _ => mul_nonneg (q_nonneg k)
        (Finset.sum_nonneg fun i _ => pow_nonneg hz.1.le i)) hs
    have h2 : 0 ≤ Real.sqrt (1 - z) / (24 * Real.sqrt 3) := by positivity
    linarith
  have hsum : Summable (fun k : ℕ => (k : ℝ) * q k) := summable_of_sum_range_le hnn hbound
  have hle : ∑' k : ℕ, (k : ℝ) * q k ≤ 1 / 24 := Real.tsum_le_of_sum_range_le hnn hbound
  have hge : 1 / 24 ≤ ∑' k : ℕ, (k : ℝ) * q k := by
    let g : ℝ → ℝ := fun z => 1 / 24 - Real.sqrt (1 - z) / (24 * Real.sqrt 3)
    have hg : Continuous g :=
      continuous_const.sub
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).div_const _)
    have hg1 : g 1 = 1 / 24 := by simp [g]
    have ht : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) :=
      hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hg1] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    refine hasSum_le (fun k => ?_) (hasSum_q_geom hz.1.le hz.2) hsum.hasSum
    rw [mul_comm (k : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (q_nonneg k)
    calc ∑ i ∈ Finset.range k, z ^ i ≤ ∑ i ∈ Finset.range k, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ hz.1.le hz.2.le
      _ = k := by simp
  have h := hsum.hasSum
  rwa [le_antisymm hle hge] at h

/-- The mean of `μ•` is `1/γ`. -/
lemma hasSum_mul_muBlack : HasSum (fun j : ℕ => (j : ℝ) * muBlack j) (1 / gammaC) := by
  have hM := (hasSum_nat_add_iff' 1).mpr hasSum_mul_q
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hM
  have h := (hM.sub hasSum_q_succ).div_const Zbullet
  have hγ := gammaC_pos
  convert h using 1
  · ext j
    simp only [muBlack]
    push_cast
    ring
  · rw [Zbullet_eq]
    field_simp [sqrt_three_pos.ne', hγ.ne']
    ring

private lemma xi_pos {a : ℝ} (ha : 0 < a) : 0 < xi a :=
  div_pos gammaC_pos (by linarith [gammaC_pos])

private lemma xi_lt_one {a : ℝ} (ha : 0 < a) : xi a < 1 := by
  rw [xi, div_lt_one (by linarith [gammaC_pos])]
  linarith

/-- The mean of `μ∘_a` is `γ/(2a)`. -/
lemma hasSum_mul_muWhite {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℕ => (j : ℝ) * muWhite a j) (gammaC / (2 * a)) := by
  have hξ0 := xi_pos ha
  have hξ1 := xi_lt_one ha
  have hn : ‖xi a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hξ0]; exact hξ1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - xi a)
  have hγ := gammaC_pos
  have hd : gammaC + 2 * a ≠ 0 := by linarith
  have h1x : 1 - xi a = 2 * a / (gammaC + 2 * a) := by
    rw [xi]
    field_simp
    ring
  convert h using 1
  · ext j
    simp only [muWhite]
    ring
  · rw [h1x, xi]
    field_simp [ha.ne']

/-- **Remark 3.3.** -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasSum (fun j : ℕ => (j : ℝ) * muBlack j) (1 / gammaC) ∧
      HasSum (fun j : ℕ => (j : ℝ) * muWhite a j) (gammaC / (2 * a)) ∧
      ((∑' j : ℕ, (j : ℝ) * muBlack j) * (∑' j : ℕ, (j : ℝ) * muWhite a j) = 1 ↔ a = 1 / 2) := by
  have _ha1 := ha1
  have hB := hasSum_mul_muBlack
  have hW := hasSum_mul_muWhite ha0
  refine ⟨hB, hW, ?_⟩
  rw [hB.tsum_eq, hW.tsum_eq]
  have hγ := gammaC_pos
  rw [show 1 / gammaC * (gammaC / (2 * a)) = 1 / (2 * a) by field_simp [hγ.ne', ha0.ne']]
  constructor
  · intro h
    rw [div_eq_one_iff_eq (by positivity)] at h
    linarith
  · intro h
    rw [h]
    norm_num

end PercolationLooptrees.Proofs.Remark3_3
