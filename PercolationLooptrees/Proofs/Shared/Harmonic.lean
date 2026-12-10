module

public import PercolationLooptrees.Defs.Exposure
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Cast

/-!
# The harmonic identity for the perimeter constants

This module proves the coefficient identity `Cp_harmonic` by comparing two convergent real power
series.  The only input from planar-map enumeration is the library's proved generating function for
`criticalFillingPartition`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter Topology
open scoped ENNReal NNReal

namespace PercolationLooptrees.Proofs.Harmonic

private def part (p : ℕ) : ℝ := (criticalFillingPartition p).toReal

private def ac (n : ℕ) : ℝ := Cp (n + 1)

private lemma part_zero : part 0 = 0 := by
  simp [part, criticalFillingPartition_zero]

private lemma part_nonneg (p : ℕ) : 0 ≤ part p := ENNReal.toReal_nonneg

private lemma ac_nonneg (n : ℕ) : 0 ≤ ac n := by
  unfold ac Cp
  positivity

private lemma multichoose_succ_real (a : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * Ring.multichoose a (n + 1) = (a + n) * Ring.multichoose a n := by
  have h₁ := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (n + 1)
  have h₀ := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Nat.factorial_succ, ascPochhammer_succ_right] at h₁
  simp only [nsmul_eq_mul, Nat.cast_succ, Nat.cast_mul, Polynomial.smeval_mul,
    Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast] at h₁ h₀
  rw [← h₀] at h₁
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
  linear_combination h₁

private lemma multichoose_three_halves (n : ℕ) :
    (4 : ℝ) ^ n * Ring.multichoose (3 / 2 : ℝ) n =
      (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hrec := multichoose_succ_real (3 / 2 : ℝ) n
      have hrec' : Ring.multichoose (3 / 2 : ℝ) (n + 1) =
          ((3 / 2 : ℝ) + n) / (n + 1) * Ring.multichoose (3 / 2 : ℝ) n := by
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff (by positivity : (n + 1 : ℝ) ≠ 0)).mpr
        simpa only [mul_comm] using hrec
      have hcentral := congrArg (fun m : ℕ => (m : ℝ)) (Nat.succ_mul_centralBinom_succ n)
      push_cast at hcentral
      rw [pow_succ, hrec']
      calc
        4 ^ n * 4 * (((3 / 2 : ℝ) + n) / (n + 1) * Ring.multichoose (3 / 2 : ℝ) n) =
            (4 * ((3 / 2 : ℝ) + n) / (n + 1)) *
              (4 ^ n * Ring.multichoose (3 / 2 : ℝ) n) := by ring
        _ = (4 * ((3 / 2 : ℝ) + n) / (n + 1)) *
              ((2 * n + 1) * (Nat.centralBinom n : ℝ)) := by rw [ih]
        _ = (2 * (n + 1 : ℝ) + 1) *
              (Nat.centralBinom (n + 1) : ℝ) := by
          calc
            _ = (2 * (n : ℝ) + 3) / (n + 1) *
                (2 * (2 * n + 1) * (Nat.centralBinom n : ℝ)) := by ring
            _ = _ := by
              rw [← hcentral]
              field_simp
              ring
      all_goals (push_cast; rfl)

private lemma Cp_eq_centralBinom (p : ℕ) :
    Cp p = (3 : ℝ) ^ ((p : ℤ) - 2) * p * (Nat.centralBinom p : ℝ) /
      (4 * Real.sqrt (2 * Real.pi)) := by
  rw [Cp, Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.cast_choose ℝ (show p ≤ 2 * p by omega)]
  have hfac : 2 * p - p = p := by omega
  rw [hfac]
  ring

private lemma Cp_succ_eq (n : ℕ) :
    Cp (n + 1) = (3 : ℝ) ^ n / (6 * Real.sqrt (2 * Real.pi)) *
      (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
  have hcentral := congrArg (fun m : ℕ => (m : ℝ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at hcentral
  rw [Cp_eq_centralBinom]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring]
  rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
  calc
    _ = 3 ^ n * 3⁻¹ * ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ)) /
        (4 * Real.sqrt (2 * Real.pi)) := by ring
    _ = 3 ^ n * 3⁻¹ * (2 * (2 * n + 1) * (Nat.centralBinom n : ℝ)) /
        (4 * Real.sqrt (2 * Real.pi)) := by rw [hcentral]
    _ = _ := by ring

private lemma ac_eq_binomial (n : ℕ) (y : ℝ) :
    ac n * y ^ n = (1 / (6 * Real.sqrt (2 * Real.pi))) *
      (Ring.choose (3 / 2 + n - 1 : ℝ) n * (12 * y) ^ n) := by
  have hb := multichoose_three_halves n
  have hchoose : Ring.choose (3 / 2 + n - 1 : ℝ) n = Ring.multichoose (3 / 2 : ℝ) n := by
    rw [Ring.multichoose_eq]
  rw [hchoose]
  have hb' : Ring.multichoose (3 / 2 : ℝ) n =
      ((2 * n + 1) * (Nat.centralBinom n : ℝ)) / (4 : ℝ) ^ n := by
    apply (eq_div_iff (by positivity : (4 : ℝ) ^ n ≠ 0)).mpr
    simpa only [mul_comm] using hb
  rw [hb', mul_pow, ac, Cp_succ_eq]
  have h12 : (12 : ℝ) ^ n = (3 : ℝ) ^ n * (4 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  field_simp
  rw [h12]
  ring

private lemma hasSum_ac {y : ℝ} (hy : |12 * y| < 1) :
    HasSum (fun n : ℕ => ac n * y ^ n)
      ((1 / (6 * Real.sqrt (2 * Real.pi))) * (1 / (1 - 12 * y) ^ (3 / 2 : ℝ))) := by
  have hy' : 12 * y ∈ Metric.eball (0 : ℝ) 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (3 / 2 : ℝ)).hasSum hy'
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  convert h.mul_left (1 / (6 * Real.sqrt (2 * Real.pi))) using 1
  ext n
  exact ac_eq_binomial n y


private def bc (n : ℕ) : ℝ := (if n = 1 then (1 : ℝ) else 0) - if n = 0 then rc else 0

private def dc (n : ℕ) : ℝ := bc n - 2 * part n

private def pc (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), ac k * dc (n - k)

private def closedA (y : ℝ) : ℝ :=
  (1 / (6 * Real.sqrt (2 * Real.pi))) * (1 / (1 - 12 * y) ^ (3 / 2 : ℝ))

private def closedZ (y : ℝ) : ℝ :=
  y / 2 + ((1 - 12 * y) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)

private def closedD (y : ℝ) : ℝ := y - rc - 2 * closedZ y

private def fP : FormalMultilinearSeries ℝ ℝ ℝ := .ofScalars ℝ pc

private lemma hasSum_part {y : ℝ} (hy₀ : 0 ≤ y) (hy : y ≤ 1 / 12) :
    HasSum (fun p : ℕ => part p * y ^ p) (closedZ y) := by
  simpa [part, closedZ] using hasSum_criticalFillingPartition_mul_pow hy₀ hy

private lemma hasSum_bc (y : ℝ) : HasSum (fun n : ℕ => bc n * y ^ n) (y - rc) := by
  have h₁ : HasSum (fun n : ℕ => if n = 1 then y else 0) y := hasSum_ite_eq 1 y
  have h₀ : HasSum (fun n : ℕ => if n = 0 then rc else 0) rc := hasSum_ite_eq 0 rc
  convert h₁.sub h₀ using 1
  ext n
  by_cases hn₁ : n = 1 <;> by_cases hn₀ : n = 0 <;> simp [bc, hn₀, hn₁]

private lemma hasSum_dc {y : ℝ} (hy₀ : 0 ≤ y) (hy : y ≤ 1 / 12) :
    HasSum (fun n : ℕ => dc n * y ^ n) (closedD y) := by
  convert (hasSum_bc y).sub ((hasSum_part hy₀ hy).mul_left 2) using 1
  · ext n
    simp only [dc]
    ring
  · rfl

private lemma summable_norm_bc (y : ℝ) : Summable (fun n : ℕ => ‖bc n * y ^ n‖) := by
  have h₁ : Summable (fun n : ℕ => if n = 1 then ‖(1 : ℝ) * y ^ 1‖ else 0) :=
    (hasSum_ite_eq 1 ‖(1 : ℝ) * y ^ 1‖).summable
  have h₀ : Summable (fun n : ℕ => if n = 0 then ‖(-rc) * y ^ 0‖ else 0) :=
    (hasSum_ite_eq 0 ‖(-rc) * y ^ 0‖).summable
  apply (h₁.add h₀).congr
  intro n
  by_cases hn₁ : n = 1 <;> by_cases hn₀ : n = 0 <;> simp [bc, hn₀, hn₁]

private lemma summable_norm_ac {y : ℝ} (hy₀ : 0 ≤ y) (hy : |12 * y| < 1) :
    Summable (fun n : ℕ => ‖ac n * y ^ n‖) := by
  have h := (hasSum_ac hy).summable
  apply h.congr
  intro n
  exact (Real.norm_of_nonneg (mul_nonneg (ac_nonneg n) (pow_nonneg hy₀ n))).symm

private lemma summable_norm_part {y : ℝ} (hy₀ : 0 ≤ y) (hy : y ≤ 1 / 12) :
    Summable (fun n : ℕ => ‖part n * y ^ n‖) := by
  have h := (hasSum_part hy₀ hy).summable
  apply h.congr
  intro n
  exact (Real.norm_of_nonneg (mul_nonneg (part_nonneg n) (pow_nonneg hy₀ n))).symm

private lemma summable_norm_dc {y : ℝ} (hy₀ : 0 ≤ y) (hy : y ≤ 1 / 12) :
    Summable (fun n : ℕ => ‖dc n * y ^ n‖) := by
  have h := (summable_norm_bc y).add ((summable_norm_part hy₀ hy).mul_left 2)
  apply h.of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  calc
    ‖dc n * y ^ n‖ ≤ ‖bc n * y ^ n‖ + ‖(2 * part n) * y ^ n‖ := by
      simpa only [dc, sub_mul] using norm_sub_le (bc n * y ^ n) ((2 * part n) * y ^ n)
    _ = ‖bc n * y ^ n‖ + 2 * ‖part n * y ^ n‖ := by
      simp [norm_mul, norm_pow, mul_comm, mul_left_comm]

private lemma hasSum_pc {y : ℝ} (hy₀ : 0 < y) (hy : y < 1 / 12) :
    HasSum (fun n : ℕ => pc n * y ^ n) (closedA y * closedD y) := by
  have hAy : |12 * y| < 1 := by
    rw [abs_of_pos (by linarith : 0 < 12 * y)]
    linarith
  have hA := hasSum_ac hAy
  have hD := hasSum_dc hy₀.le hy.le
  have hnormA := summable_norm_ac hy₀.le hAy
  have hnormD := summable_norm_dc hy₀.le hy.le
  have h := hasSum_sum_range_mul_of_summable_norm hnormA hnormD
  rw [hA.tsum_eq, hD.tsum_eq] at h
  convert h using 1
  ext n
  rw [pc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by
    simp only [Finset.mem_range] at hk
    omega
  rw [show y ^ n = y ^ k * y ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hkn]]
  ring
  rfl

private lemma rc_eq_sqrt : rc = 1 / (12 * Real.sqrt 3) := by
  have hs : Real.sqrt 432 = 12 * Real.sqrt 3 := by
    rw [show (432 : ℝ) = 12 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [rc, hs]

private lemma Cp_one : Cp 1 = 1 / (6 * Real.sqrt (2 * Real.pi)) := by
  norm_num [Cp]
  ring

private lemma closed_identity {y : ℝ} (_hy₀ : 0 < y) (hy : y < 1 / 12) :
    closedA y * closedD y = -(rc * Cp 1) := by
  have hu : (1 - 12 * y) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hs₂ : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hs₃ : Real.sqrt 3 ≠ 0 := by positivity
  simp only [Cp_one, rc_eq_sqrt, closedA, closedD, closedZ]
  field_simp
  ring

private def rad : ℝ≥0 := ⟨1 / 24, by norm_num⟩

private lemma fP_radius_pos : 0 < fP.radius := by
  have hrad : (rad : ℝ) = 1 / 24 := rfl
  have hAy : |12 * (rad : ℝ)| < 1 := by rw [hrad]; norm_num [abs_of_pos]
  have hnormA := summable_norm_ac (y := (rad : ℝ)) (by rw [hrad]; norm_num) hAy
  have hnormD := summable_norm_dc (y := (rad : ℝ))
    (by rw [hrad]; norm_num) (by rw [hrad]; norm_num)
  have h := summable_norm_sum_mul_range_of_summable_norm hnormA hnormD
  have h' : Summable (fun n : ℕ => ‖fP n‖ * (rad : ℝ) ^ n) := by
    apply h.congr
    intro n
    have hsum : (∑ k ∈ Finset.range (n + 1),
        ac k * (rad : ℝ) ^ k * (dc (n - k) * (rad : ℝ) ^ (n - k))) =
        pc n * (rad : ℝ) ^ n := by
      rw [pc, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by
        simp only [Finset.mem_range] at hk
        omega
      rw [show (rad : ℝ) ^ n = (rad : ℝ) ^ k * (rad : ℝ) ^ (n - k) by
        rw [← pow_add, Nat.add_sub_cancel' hkn]]
      ring
    rw [hsum, norm_mul, norm_pow]
    simp [fP]
  have hr : (rad : ℝ≥0∞) ≤ fP.radius := fP.le_radius_of_summable_norm h'
  have hrpos : (0 : ℝ≥0∞) < rad := by exact_mod_cast (show (0 : ℝ) < 1 / 24 by norm_num)
  exact hrpos.trans_le hr

private lemma fP_sum_eq {y : ℝ} (hy₀ : 0 < y) (hy : y < 1 / 12) :
    fP.sum y = closedA y * closedD y := by
  have h := (hasSum_pc hy₀ hy).tsum_eq
  simpa [fP, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, mul_comm] using h

private lemma pc_vanish (n : ℕ) : pc (n + 1) = 0 := by
  have hP : HasFPowerSeriesAt fP.sum fP 0 := (fP.hasFPowerSeriesOnBall fP_radius_pos).hasFPowerSeriesAt
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), fP.sum y = -(rc * Cp 1) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 12 by norm_num)] with y hy
    rw [fP_sum_eq hy.1 hy.2]
    exact closed_identity hy.1 hy.2
  have hfreq : ∃ᶠ y in 𝓝[≠] (0 : ℝ), fP.sum y = -(rc * Cp 1) :=
    hev.frequently.filter_mono (nhdsGT_le_nhdsNE 0)
  have heq : ∀ᶠ y in 𝓝 (0 : ℝ), fP.sum y = -(rc * Cp 1) :=
    (AnalyticAt.frequently_eq_iff_eventually_eq hP.analyticAt analyticAt_const).mp hfreq
  have hseries := hP.eq_formalMultilinearSeries_of_eventually hasFPowerSeriesAt_const heq
  have hn := congrArg (fun s : FormalMultilinearSeries ℝ ℝ ℝ => s (n + 1) (fun _ => 1)) hseries
  simpa [fP, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hn

private lemma bc_far (n k : ℕ) (hk : k < n) : bc (n + 1 - k) = 0 := by
  have h₀ : n + 1 - k ≠ 0 := by omega
  have h₁ : n + 1 - k ≠ 1 := by omega
  simp [bc, h₀, h₁]

private lemma pc_succ (n : ℕ) :
    pc (n + 1) = ac n - rc * ac (n + 1) -
      2 * ∑ k ∈ Finset.range (n + 1), ac k * part (n + 1 - k) := by
  have hrest : (∑ k ∈ Finset.range n, ac k * dc (n + 1 - k)) =
      -2 * ∑ k ∈ Finset.range n, ac k * part (n + 1 - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [dc, bc_far n k hkn]
    ring
  have h₀ : dc 0 = -rc := by simp [dc, bc, part_zero]
  have h₁ : dc 1 = 1 - 2 * part 1 := by simp [dc, bc]
  have hinner : (∑ k ∈ Finset.range (n + 1), ac k * dc (n + 1 - k)) =
      ac n - 2 * ∑ k ∈ Finset.range (n + 1), ac k * part (n + 1 - k) := by
    rw [Finset.sum_range_succ, hrest]
    simp only [Nat.add_sub_cancel_left, h₁]
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_left, mul_add]
    ring
  rw [pc, Finset.sum_range_succ]
  simp only [Nat.sub_self, h₀]
  rw [hinner]
  ring

private lemma range_to_Icc (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Cp (k + 1) * part (n + 1 - k)) =
      ∑ i ∈ Finset.Icc 1 (n + 1), Cp i * part (n + 2 - i) := by
  apply Finset.sum_bij (fun k _ => k + 1)
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Icc]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    refine ⟨i - 1, ?_, by omega⟩
    simp only [Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    congr 2
    omega

private lemma Icc_swap (p : ℕ) (_hp : 1 ≤ p) :
    (∑ i ∈ Finset.Icc 1 p, part i * Cp (p + 1 - i)) =
      ∑ i ∈ Finset.Icc 1 p, Cp i * part (p + 1 - i) := by
  apply Finset.sum_bij (fun i _ => p + 1 - i)
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    refine ⟨p + 1 - i, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [show p + 1 - (p + 1 - i) = i by omega]
    ring

/-- The harmonic identity for `C_p` (Section 2.4). -/
theorem Cp_harmonic (p : ℕ) (hp : 1 ≤ p) :
    Cp p = rc * Cp (p + 1) + ∑ i ∈ Finset.Icc 1 p,
      (Cp i * (criticalFillingPartition (p + 1 - i)).toReal +
        (criticalFillingPartition i).toReal * Cp (p + 1 - i)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hz := pc_vanish n
  rw [pc_succ n] at hz
  simp only [ac] at hz
  rw [range_to_Icc n] at hz
  have hs := Icc_swap (n + 1) (by omega)
  simp only [part, Nat.succ_eq_add_one] at hz hs ⊢
  rw [Finset.sum_add_distrib, hs]
  linarith

end PercolationLooptrees.Proofs.Harmonic
