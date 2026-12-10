module

public import PercolationLooptrees.Proofs.Lemma3_5
public import PercolationLooptrees.Proofs.Shared.Enumeration
public import PercolationLooptrees.Proofs.Shared.NuA
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Cast

import BGW.RandomMaps.ScoopBoltzmannTriangulation

/-!
# Helpers for Proposition 3.4

A nonnegative-sequence version of Lemma 3.5, followed by the scoop decomposition and the
asymptotic identities used by Proposition 3.4.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees MeasureTheory Filter Topology Asymptotics
open scoped BigOperators ENNReal NNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.Proposition3_4

private lemma tendsto_normalized {β C : ℝ} (_hβ : 0 < β) {a : ℕ → ℝ}
    (ha : IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β * a n) atTop (𝓝 C) := by
  have hmul := (IsEquivalent.refl : (fun n : ℕ => (n : ℝ) ^ β) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ β).mul ha
  have heq : (fun n : ℕ => (n : ℝ) ^ β * (C * (n : ℝ) ^ (-β))) =ᶠ[atTop]
      (fun _ => C) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      (n : ℝ) ^ β * (C * (n : ℝ) ^ (-β)) =
          C * ((n : ℝ) ^ β * (n : ℝ) ^ (-β)) := by ring
      _ = C := by rw [← Real.rpow_add hn']; simp
  exact (hmul.congr_right heq).tendsto_const

/-- Positivity and the power-law asymptotic imply summability. -/
private lemma summable_of_power_law {β C : ℝ} (hβ : 1 < β) {a : ℕ → ℝ}
    (ha : IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β))) :
    Summable a := by
  apply summable_of_isEquivalent_nat _ ha
  exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left C

/-- A convergent real sequence is bounded above on its whole range. -/
private lemma exists_normalized_bound {β C : ℝ} (hβ : 0 < β) {a : ℕ → ℝ}
    (ha : IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, (n : ℝ) ^ β * a n ≤ M := by
  obtain ⟨M, hM⟩ := (tendsto_normalized hβ ha).bddAbove_range
  refine ⟨M, ?_, fun n => hM ⟨n, rfl⟩⟩
  have h0 := hM ⟨0, rfl⟩
  simpa [Real.zero_rpow hβ.ne'] using h0

/-- The ratio `n / (n - m)` tends to one, with exponent `β`. -/
private lemma tendsto_div_sub_rpow (β : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) / (n - m : ℕ)) ^ β) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ => ((n - m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat m)
  have hdiv : Tendsto (fun n : ℕ => (m : ℝ) / (n - m : ℕ)) atTop (𝓝 0) :=
    hsub.const_div_atTop (m : ℝ)
  have hone : Tendsto (fun n : ℕ => 1 + (m : ℝ) / (n - m : ℕ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have hpow := hone.rpow_const (p := β) (Or.inl one_ne_zero)
  have heq : (fun n : ℕ => (1 + (m : ℝ) / (n - m : ℕ)) ^ β) =ᶠ[atTop]
      (fun n : ℕ => ((n : ℝ) / (n - m : ℕ)) ^ β) := by
    filter_upwards [eventually_gt_atTop m] with n hn
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by
      rw [Nat.cast_sub (Nat.le_of_lt hn)]
    have hpos : (0 : ℝ) < (n - m : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt hn
    congr 1
    have hne : (n : ℝ) - m ≠ 0 := by
      rw [← hcast]
      exact ne_of_gt hpos
    rw [hcast]
    field_simp [hne]
    ring
  simpa only [Real.one_rpow] using hpow.congr' heq

/-- The part of a two-fold convolution in which the first index is at most `n / 2`. -/
private def leftTerm (β : ℝ) (a b : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if m ≤ n / 2 then (n : ℝ) ^ β * a m * b (n - m) else 0

/-- Tannery's theorem applies to either half of a two-fold convolution. -/
private lemma tendsto_tsum_leftTerm {β C D : ℝ} (hβ : 1 < β) {a b : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n) (hb_nonneg : ∀ n, 0 ≤ b n)
    (ha : IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β)))
    (hb : IsEquivalent atTop b (fun n : ℕ => D * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => ∑' m : ℕ, leftTerm β a b n m) atTop
      (𝓝 ((∑' m : ℕ, a m) * D)) := by
  have hβ0 : 0 < β := by linarith
  have ha_sum : Summable a := summable_of_power_law hβ ha
  obtain ⟨M, hM0, hM⟩ := exists_normalized_bound hβ0 hb
  have hpoint (m : ℕ) : Tendsto (fun n : ℕ => leftTerm β a b n m) atTop
      (𝓝 (a m * D)) := by
    have hshift := (tendsto_normalized hβ0 hb).comp (tendsto_sub_atTop_nat m)
    have hprod := (tendsto_div_sub_rpow β m).mul hshift
    have hmul := hprod.const_mul (a m)
    have heq : (fun n : ℕ => leftTerm β a b n m) =ᶠ[atTop]
        (fun n : ℕ => a m * (((n : ℝ) / (n - m : ℕ)) ^ β *
          (((n - m : ℕ) : ℝ) ^ β * b (n - m)))) := by
      filter_upwards [eventually_ge_atTop (2 * m + 1)] with n hn
      have hmn : m ≤ n / 2 := by omega
      have hnm : m < n := by omega
      have hj : (0 : ℝ) < (n - m : ℕ) := by
        exact_mod_cast Nat.sub_pos_of_lt hnm
      simp [leftTerm, hmn]
      rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hj β)]
    simpa only [one_mul, mul_one] using hmul.congr' heq.symm
  have hbound : ∀ n m : ℕ, ‖leftTerm β a b n m‖ ≤ a m * (M * 2 ^ β) := by
    intro n m
    by_cases hm : m ≤ n / 2
    · have hnj : n ≤ 2 * (n - m) := by omega
      have hpow : (n : ℝ) ^ β ≤ 2 ^ β * ((n - m : ℕ) : ℝ) ^ β := by
        calc
          (n : ℝ) ^ β ≤ ((2 * (n - m) : ℕ) : ℝ) ^ β :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnj) hβ0.le
          _ = 2 ^ β * ((n - m : ℕ) : ℝ) ^ β := by
            rw [Nat.cast_mul, Nat.cast_ofNat,
              Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      have hmain : (n : ℝ) ^ β * a m * b (n - m) ≤ a m * (M * 2 ^ β) := by
        calc
          (n : ℝ) ^ β * a m * b (n - m) =
              a m * ((n : ℝ) ^ β * b (n - m)) := by ring
          _ ≤ a m * ((2 ^ β * ((n - m : ℕ) : ℝ) ^ β) * b (n - m)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (hb_nonneg _)) (ha_nonneg _)
          _ = a m * (2 ^ β * (((n - m : ℕ) : ℝ) ^ β * b (n - m))) := by ring
          _ ≤ a m * (2 ^ β * M) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hM _) (Real.rpow_nonneg (by norm_num) _))
              (ha_nonneg _)
          _ = a m * (M * 2 ^ β) := by ring
      simp only [leftTerm, hm, ↓reduceIte]
      have hnonneg : 0 ≤ (n : ℝ) ^ β * a m * b (n - m) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ha_nonneg _))
          (hb_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hmain
    · simp [leftTerm, hm]
      exact mul_nonneg (ha_nonneg _) (mul_nonneg hM0 (Real.rpow_nonneg (by norm_num) _))
  have htan := tendsto_tsum_of_dominated_convergence
    (ha_sum.mul_right (M * 2 ^ β)) hpoint (Filter.Eventually.of_forall hbound)
  simpa only [tsum_mul_right] using htan

/-- The complementary half uses a strict cutoff; this avoids duplicating the central term. -/
private def rightTerm (β : ℝ) (a b : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if m < (n + 1) / 2 then (n : ℝ) ^ β * a m * b (n - m) else 0

/-- Tannery's theorem also applies to the complementary strict half. -/
private lemma tendsto_tsum_rightTerm {β C D : ℝ} (hβ : 1 < β) {a b : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n) (hb_nonneg : ∀ n, 0 ≤ b n)
    (ha : IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β)))
    (hb : IsEquivalent atTop b (fun n : ℕ => D * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => ∑' m : ℕ, rightTerm β a b n m) atTop
      (𝓝 ((∑' m : ℕ, a m) * D)) := by
  have hβ0 : 0 < β := by linarith
  have ha_sum : Summable a := summable_of_power_law hβ ha
  obtain ⟨M, hM0, hM⟩ := exists_normalized_bound hβ0 hb
  have hpoint (m : ℕ) : Tendsto (fun n : ℕ => rightTerm β a b n m) atTop
      (𝓝 (a m * D)) := by
    have hshift := (tendsto_normalized hβ0 hb).comp (tendsto_sub_atTop_nat m)
    have hprod := (tendsto_div_sub_rpow β m).mul hshift
    have hmul := hprod.const_mul (a m)
    have heq : (fun n : ℕ => rightTerm β a b n m) =ᶠ[atTop]
        (fun n : ℕ => a m * (((n : ℝ) / (n - m : ℕ)) ^ β *
          (((n - m : ℕ) : ℝ) ^ β * b (n - m)))) := by
      filter_upwards [eventually_ge_atTop (2 * m + 1)] with n hn
      have hmn : m < (n + 1) / 2 := by omega
      have hnm : m < n := by omega
      have hj : (0 : ℝ) < (n - m : ℕ) := by
        exact_mod_cast Nat.sub_pos_of_lt hnm
      simp [rightTerm, hmn]
      rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hj β)]
    simpa only [one_mul, mul_one] using hmul.congr' heq.symm
  have hbound : ∀ n m : ℕ, ‖rightTerm β a b n m‖ ≤ a m * (M * 2 ^ β) := by
    intro n m
    by_cases hm : m < (n + 1) / 2
    · have hm' : m ≤ n / 2 := by omega
      have hnj : n ≤ 2 * (n - m) := by omega
      have hpow : (n : ℝ) ^ β ≤ 2 ^ β * ((n - m : ℕ) : ℝ) ^ β := by
        calc
          (n : ℝ) ^ β ≤ ((2 * (n - m) : ℕ) : ℝ) ^ β :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnj) hβ0.le
          _ = 2 ^ β * ((n - m : ℕ) : ℝ) ^ β := by
            rw [Nat.cast_mul, Nat.cast_ofNat,
              Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      have hmain : (n : ℝ) ^ β * a m * b (n - m) ≤ a m * (M * 2 ^ β) := by
        calc
          (n : ℝ) ^ β * a m * b (n - m) =
              a m * ((n : ℝ) ^ β * b (n - m)) := by ring
          _ ≤ a m * ((2 ^ β * ((n - m : ℕ) : ℝ) ^ β) * b (n - m)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (hb_nonneg _)) (ha_nonneg _)
          _ = a m * (2 ^ β * (((n - m : ℕ) : ℝ) ^ β * b (n - m))) := by ring
          _ ≤ a m * (2 ^ β * M) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hM _) (Real.rpow_nonneg (by norm_num) _))
              (ha_nonneg _)
          _ = a m * (M * 2 ^ β) := by ring
      simp only [rightTerm, hm, ↓reduceIte]
      have hnonneg : 0 ≤ (n : ℝ) ^ β * a m * b (n - m) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ha_nonneg _))
          (hb_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hmain
    · simp [rightTerm, hm]
      exact mul_nonneg (ha_nonneg _) (mul_nonneg hM0 (Real.rpow_nonneg (by norm_num) _))
  have htan := tendsto_tsum_of_dominated_convergence
    (ha_sum.mul_right (M * 2 ^ β)) hpoint (Filter.Eventually.of_forall hbound)
  simpa only [tsum_mul_right] using htan

/-- Each half-convolution is a finite sum, although Tannery's theorem sees it as a series. -/
private lemma tsum_leftTerm (β : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    (∑' m : ℕ, leftTerm β a b n m) =
      ∑ m ∈ Finset.range (n + 1), leftTerm β a b n m := by
  apply tsum_eq_sum
  intro m hm
  simp only [Finset.mem_range, not_lt] at hm
  have hmn : ¬m ≤ n / 2 := by omega
  simp [leftTerm, hmn]

private lemma tsum_rightTerm (β : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    (∑' m : ℕ, rightTerm β a b n m) =
      ∑ m ∈ Finset.range (n + 1), rightTerm β a b n m := by
  apply tsum_eq_sum
  intro m hm
  simp only [Finset.mem_range, not_lt] at hm
  have hmn : ¬m < (n + 1) / 2 := by omega
  simp [rightTerm, hmn]

/-- The two halves exactly partition a convolution over the antidiagonal. -/
private lemma antidiagonal_sum_eq_leftTerm (β : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    (n : ℝ) ^ β * (∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) =
      (∑' m : ℕ, leftTerm β a b n m) + ∑' m : ℕ, rightTerm β b a n m := by
  let raw : ℕ → ℝ := fun m => (n : ℝ) ^ β * a m * b (n - m)
  let upper : ℕ → ℝ := fun m => if ¬m ≤ n / 2 then raw m else 0
  have hsplit : (∑ m ∈ Finset.range (n + 1), raw m) =
      (∑ m ∈ Finset.range (n + 1), leftTerm β a b n m) +
        ∑ m ∈ Finset.range (n + 1), upper m := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _hm
    by_cases hm : m ≤ n / 2 <;> simp [leftTerm, upper, raw, hm]
  have hswap : (∑ m ∈ Finset.range (n + 1), upper m) =
      ∑ m ∈ Finset.range (n + 1), rightTerm β b a n m := by
    apply Finset.sum_bij (fun m _ => n - m)
    · intro m hm
      simp only [Finset.mem_range] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_range] at hm₁ hm₂
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      refine ⟨n - m, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      have hmn : m ≤ n := by omega
      by_cases h : m ≤ n / 2
      · have hc : ¬n - m < (n + 1) / 2 := by omega
        simp [upper, rightTerm, h, hc]
      · have hc : n - m < (n + 1) / 2 := by omega
        have hsub : n - (n - m) = m := by omega
        simp [upper, rightTerm, raw, h, hc, hsub, mul_comm, mul_left_comm]
  calc
    (n : ℝ) ^ β * (∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) =
        (n : ℝ) ^ β * ∑ m ∈ Finset.range (n + 1), a m * b (n - m) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) n]
    _ = ∑ m ∈ Finset.range (n + 1), raw m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _hm
      simp only [raw]
      ring
    _ = (∑ m ∈ Finset.range (n + 1), leftTerm β a b n m) +
        ∑ m ∈ Finset.range (n + 1), rightTerm β b a n m := hsplit.trans (congrArg (fun z =>
        (∑ m ∈ Finset.range (n + 1), leftTerm β a b n m) + z) hswap)
    _ = (∑' m : ℕ, leftTerm β a b n m) + ∑' m : ℕ, rightTerm β b a n m := by
      rw [tsum_leftTerm, tsum_rightTerm]

/-- The two-factor form of Lemma 3.5. -/
private lemma tendsto_two {β C D : ℝ} (hβ : 1 < β) {a b : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n) (hb_nonneg : ∀ n, 0 ≤ b n)
    (ha : IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β)))
    (hb : IsEquivalent atTop b (fun n : ℕ => D * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β *
      ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) atTop
      (𝓝 (C * ∑' m : ℕ, b m + D * ∑' m : ℕ, a m)) := by
  have h₁ := tendsto_tsum_leftTerm hβ ha_nonneg hb_nonneg ha hb
  have h₂ := tendsto_tsum_rightTerm hβ hb_nonneg ha_nonneg hb ha
  have heq : (fun n : ℕ => (n : ℝ) ^ β *
      ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) =
      (fun n : ℕ => (∑' m : ℕ, leftTerm β a b n m) +
        ∑' m : ℕ, rightTerm β b a n m) := by
    funext n
    exact antidiagonal_sum_eq_leftTerm β a b n
  rw [heq]
  convert h₁.add h₂ using 1
  ring

/-- Restricting a tuple supported on the successors is inverse to prepending zero. -/
private lemma sum_piAntidiag_map_succ {k : ℕ} (F : (Fin (k + 1) → ℕ) → ℝ) (n : ℕ) :
    (∑ g ∈ Finset.piAntidiag (Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩) n, F g) =
      ∑ x ∈ Finset.piAntidiag Finset.univ n, F (Fin.cons 0 x) := by
  classical
  let succEmb : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have hmem (x : Fin k → ℕ) :
      Fin.cons 0 x ∈ Finset.piAntidiag (Finset.univ.map succEmb) n ↔
        x ∈ Finset.piAntidiag Finset.univ n := by
    simp only [Finset.mem_piAntidiag]
    have hsum : (Finset.univ.map succEmb).sum (Fin.cons 0 x) = ∑ i, x i := by
      calc
        (Finset.univ.map succEmb).sum (Fin.cons 0 x) =
            Finset.univ.sum (Fin.cons 0 x) := by rw [Fin.univ_succ]; simp [succEmb]
        _ = ∑ i, x i := by simp [Fin.sum_univ_succ]
    rw [hsum]
    apply and_congr_right
    intro _hn
    constructor
    · intro _hx i _hi
      simp
    · intro hx i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.cons_succ, ne_eq, Finset.mem_map]
        intro hij
        exact ⟨j, Finset.mem_univ _, rfl⟩
  have hzero {g : Fin (k + 1) → ℕ}
      (hg : g ∈ Finset.piAntidiag (Finset.univ.map succEmb) n) : g 0 = 0 := by
    by_contra hg0
    have := (Finset.mem_piAntidiag.mp hg).2 0 hg0
    simp [succEmb] at this
  symm
  apply Finset.sum_bij (ι := Fin k → ℕ) (κ := Fin (k + 1) → ℕ)
    (fun x _ => Fin.cons 0 x)
  · intro x hx
    exact (hmem x).mpr hx
  · intro x₁ _ x₂ _ h
    exact Fin.cons_right_injective 0 h
  · intro g hg
    refine ⟨fun i => g i.succ, ?_, ?_⟩
    · apply (hmem _).mp
      convert hg using 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hzero hg).symm
      · rfl
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (hzero hg).symm
      · rfl
  · intro x _hx
    rfl

/-- The finite convolution of a family of sequences. -/
private def convolution {k : ℕ} (A : Fin k → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.piAntidiag Finset.univ n, ∏ i, A i (x i)

/-- Peeling off the zeroth coordinate turns a `k + 1`-fold convolution into a two-fold one. -/
private lemma convolution_succ {k : ℕ} (A : Fin (k + 1) → ℕ → ℝ) (n : ℕ) :
    convolution A n = ∑ p ∈ Finset.antidiagonal n,
      A 0 p.1 * convolution (fun i => A i.succ) p.2 := by
  classical
  unfold convolution
  rw [Fin.univ_succ, Finset.piAntidiag_cons, Finset.sum_disjiUnion]
  apply Finset.sum_congr rfl
  intro p _hp
  simp only [Finset.sum_map, addRightEmbedding_apply]
  rw [sum_piAntidiag_map_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _hx
  simp

/-- The converse normalization step, valid since the power-law constant is nonzero. -/
private lemma equivalent_of_tendsto_normalized {β C : ℝ} (_hβ : 0 < β) (hC : C ≠ 0)
    {a : ℕ → ℝ} (h : Tendsto (fun n : ℕ => (n : ℝ) ^ β * a n) atTop (𝓝 C)) :
    IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β)) := by
  apply isEquivalent_of_tendsto_one
  have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) ^ β * a n) / C) atTop (𝓝 1) := by
    simpa [hC] using h.div_const C
  apply hdiv.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  change ((n : ℝ) ^ β * a n) / C = a n / (C * (n : ℝ) ^ (-β))
  field_simp [hC, hpow]
  calc
    (n : ℝ) ^ β * a n * (n : ℝ) ^ (-β) =
        a n * ((n : ℝ) ^ β * (n : ℝ) ^ (-β)) := by ring
    _ = a n := by rw [← Real.rpow_add hn']; simp

/-- Cauchy's product formula for the two-factor convolution. -/
private lemma tsum_two_convolution {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) =
      (∑' n : ℕ, a n) * ∑' n : ℕ, b n := by
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.norm hb.norm).symm

/-- Removing an entry from a finite product is the product over its `succAbove` image. -/
private lemma prod_erase_fin {k : ℕ} (f : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    (∏ j ∈ Finset.univ.erase i, f j) = ∏ j : Fin k, f (i.succAbove j) := by
  rw [Fin.univ_succAbove k i]
  simp

/-- The same formula after removing a successor uses one factor at zero and one fewer index. -/
private lemma prod_erase_succ {k : ℕ} {f : Fin (k + 2) → ℝ} (hf : ∀ i, 0 < f i)
    (i : Fin (k + 1)) :
    f 0 * (∏ j ∈ Finset.univ.erase i, f j.succ) =
      ∏ j ∈ Finset.univ.erase i.succ, f j := by
  apply mul_left_cancel₀ (hf i.succ).ne'
  calc
    f i.succ * (f 0 * ∏ j ∈ Finset.univ.erase i, f j.succ) =
        f 0 * (f i.succ * ∏ j : Fin k, f (i.succAbove j).succ) := by
      rw [prod_erase_fin]
      ring
    _ = ∏ j, f j := by
      rw [← Fin.prod_univ_succAbove (fun j : Fin (k + 1) => f j.succ) i,
        ← Fin.prod_univ_succ f]
    _ = f i.succ * ∏ j : Fin (k + 1), f (i.succ.succAbove j) :=
      Fin.prod_univ_succAbove f i.succ
    _ = f i.succ * ∏ j ∈ Finset.univ.erase i.succ, f j := by rw [prod_erase_fin]

private lemma convolution_zero (A : Fin 0 → ℕ → ℝ) (n : ℕ) :
    convolution A n = if n = 0 then 1 else 0 := by
  cases n <;> simp [convolution]

private lemma convolution_one (A : Fin 1 → ℕ → ℝ) (n : ℕ) :
    convolution A n = A 0 n := by
  unfold convolution
  rw [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple n 1,
    Finset.Nat.antidiagonalTuple_one]
  simp

/-- The convolution limit, together with the total mass formula used in its induction. -/
private lemma limit_and_tsum_convolution (k : ℕ) {β : ℝ} (hβ : 1 < β)
    (A : Fin k → ℕ → ℝ) (C : Fin k → ℝ)
    (hnonneg : ∀ i n, 0 ≤ A i n)
    (hCpos : ∀ i, 0 < C i)
    (hasymp : ∀ i, IsEquivalent atTop (A i) (fun n : ℕ => C i * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β * convolution A n) atTop
      (𝓝 (∑ i, C i * ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j m)) ∧
      (∑' n : ℕ, convolution A n) = ∏ i, ∑' m : ℕ, A i m := by
  induction k using Nat.twoStepInduction with
  | zero =>
      have heq : (fun n : ℕ => (n : ℝ) ^ β * convolution A n) = fun _ => 0 := by
        funext n
        rw [convolution_zero]
        cases n <;> simp [Real.zero_rpow (by linarith : β ≠ 0)]
      constructor
      · rw [heq]
        simp
      · simp only [convolution_zero, Fin.prod_univ_zero]
        rw [tsum_ite_eq]
  | one =>
      have hnorm := tendsto_normalized (by linarith : 0 < β) (hasymp 0)
      constructor
      · simpa [convolution_one] using hnorm
      · simp only [convolution_one, Fin.prod_univ_one]
  | more k _ihk ihk1 =>
      have hβ0 : 0 < β := by linarith
      have hsum (i : Fin (k + 2)) : Summable (A i) := summable_of_power_law hβ (hasymp i)
      have hSpos (i : Fin (k + 2)) : 0 < ∑' m : ℕ, A i m := by
        have hevent := (hasymp i).eventually_pos (by
          filter_upwards [eventually_gt_atTop 0] with n hn
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          exact mul_pos (hCpos i) (Real.rpow_pos_of_pos hn' _))
        obtain ⟨n, hn⟩ := hevent.exists
        exact (hsum i).tsum_pos (hnonneg i) n hn
      let B : ℕ → ℝ := convolution (fun i : Fin (k + 1) => A i.succ)
      let D : ℝ := ∑ i : Fin (k + 1), C i.succ *
        ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j.succ m
      have hi := ihk1 (fun i : Fin (k + 1) => A i.succ) (fun i => C i.succ)
        (fun i n => hnonneg i.succ n) (fun i => hCpos i.succ) (fun i => hasymp i.succ)
      have hBnorm : Tendsto (fun n : ℕ => (n : ℝ) ^ β * B n) atTop (𝓝 D) := hi.1
      have hDpos : 0 < D := by
        dsimp only [D]
        apply Finset.sum_pos
        · intro i _hi
          exact mul_pos (hCpos i.succ)
            (Finset.prod_pos fun j _hj => hSpos j.succ)
        · exact Finset.univ_nonempty
      have hBasymp : IsEquivalent atTop B (fun n : ℕ => D * (n : ℝ) ^ (-β)) :=
        equivalent_of_tendsto_normalized hβ0 hDpos.ne' hBnorm
      have hBsum : Summable B := summable_of_power_law hβ hBasymp
      have hBnonneg : ∀ n, 0 ≤ B n := by
        intro n
        dsimp only [B, convolution]
        apply Finset.sum_nonneg
        intro x _hx
        exact Finset.prod_nonneg fun i _hi => hnonneg i.succ _
      have hlim := tendsto_two hβ (hnonneg 0) hBnonneg (hasymp 0) hBasymp
      have hsource : (fun n : ℕ => (n : ℝ) ^ β * convolution A n) =
          (fun n : ℕ => (n : ℝ) ^ β *
            ∑ p ∈ Finset.antidiagonal n, A 0 p.1 * B p.2) := by
        funext n
        rw [convolution_succ]
      have hmass : (∑' n : ℕ, B n) = ∏ i : Fin (k + 1), ∑' m : ℕ, A i.succ m := hi.2
      have hrhs : C 0 * (∏ i : Fin (k + 1), ∑' m : ℕ, A i.succ m) +
          D * ∑' m : ℕ, A 0 m =
          ∑ i : Fin (k + 2), C i * ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j m := by
        dsimp only [D]
        conv_rhs => rw [Fin.sum_univ_succ]
        rw [Finset.sum_mul]
        apply congrArg₂ (· + ·)
        · rw [prod_erase_fin]
          rfl
        · apply Finset.sum_congr rfl
          intro i _hi
          calc
            (C i.succ * ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j.succ m) *
                (∑' m : ℕ, A 0 m) =
                C i.succ * ((∑' m : ℕ, A 0 m) *
                  ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j.succ m) := by ring
            _ = C i.succ * ∏ j ∈ Finset.univ.erase i.succ, ∑' m : ℕ, A j m := by
              rw [prod_erase_succ hSpos i]
      constructor
      · rw [hsource]
        rw [hmass, hrhs] at hlim
        exact hlim
      · calc
          (∑' n : ℕ, convolution A n) =
              ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, A 0 p.1 * B p.2 := by
            apply tsum_congr
            intro n
            rw [convolution_succ]
          _ = (∑' m : ℕ, A 0 m) * ∑' n : ℕ, B n :=
            tsum_two_convolution (hsum 0) hBsum
          _ = (∏ i : Fin (k + 2), ∑' m : ℕ, A i m) := by
            rw [hmass]
            exact (Fin.prod_univ_succ (fun i : Fin (k + 2) => ∑' m : ℕ, A i m)).symm

/-- Lemma 3.5 for nonnegative sequences with positive power-law constants. -/
theorem convolution_limit {β : ℝ} (hβ : 1 < β) {k : ℕ} (A : Fin k → ℕ → ℝ)
    (C : Fin k → ℝ) (hnonneg : ∀ i n, 0 ≤ A i n) (hCpos : ∀ i, 0 < C i)
    (hasymp : ∀ i, IsEquivalent atTop (A i) (fun n : ℕ => C i * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β *
      ∑ x ∈ Finset.piAntidiag Finset.univ n, ∏ i, A i (x i)) atTop
      (𝓝 (∑ i, C i * ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j m)) :=
  (limit_and_tsum_convolution k hβ A C hnonneg hCpos hasymp).1

private lemma reindex_convolution {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin k ≃ ι)
    (A : ι → ℕ → ℝ) (n : ℕ) :
    (∑ x ∈ Finset.piAntidiag Finset.univ n, ∏ i, A (e i) (x i)) =
      ∑ y ∈ Finset.piAntidiag Finset.univ n, ∏ b, A b (y b) := by
  classical
  apply Finset.sum_bij (fun x _ => fun b => x (e.symm b))
  · intro x hx
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true] at hx ⊢
    rw [← e.sum_comp]
    simpa using hx
  · intro x _hx y _hy hxy
    funext i
    have hi := congrFun hxy (e i)
    simpa using hi
  · intro y hy
    refine ⟨fun i => y (e i), ?_, ?_⟩
    · simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true] at hy ⊢
      rw [e.sum_comp]
      exact hy
    · funext b
      change y (e (e.symm b)) = y b
      rw [e.apply_symm_apply]
  · intro x _hx
    rw [← e.prod_comp]
    simp

private lemma reindex_convolution_limit {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin k ≃ ι)
    (A : ι → ℕ → ℝ) (C : ι → ℝ) :
    (∑ i, C (e i) * ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A (e j) m) =
      ∑ b, C b * ∏ c ∈ Finset.univ.erase b, ∑' m : ℕ, A c m := by
  classical
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _hi
  congr 2
  apply Finset.prod_bij (fun j _ => e j)
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (e.injective h)
  · intro j₁ _hj₁ j₂ _hj₂ heq
    exact e.injective heq
  · intro b hb
    have hb' : b ≠ e i := by simpa using hb
    refine ⟨e.symm b, ?_, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      apply hb'
      calc
        b = e (e.symm b) := (e.apply_symm_apply b).symm
        _ = e i := congrArg e h
    · simp
  · intro _j _hj
    rfl

/-- The nonnegative convolution limit with an arbitrary finite black-vertex index type. -/
theorem convolution_limit_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ℝ} (hβ : 1 < β)
    (A : ι → ℕ → ℝ) (C : ι → ℝ) (hnonneg : ∀ i n, 0 ≤ A i n) (hCpos : ∀ i, 0 < C i)
    (hasymp : ∀ i, IsEquivalent atTop (A i) (fun n : ℕ => C i * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β *
      ∑ x ∈ Finset.piAntidiag Finset.univ n, ∏ i, A i (x i)) atTop
      (𝓝 (∑ i, C i * ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j m)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have h := convolution_limit hβ (fun i => A (e i)) (fun i => C (e i))
    (fun i => hnonneg (e i)) (fun i => hCpos (e i)) (fun i => hasymp (e i))
  rw [show (fun n : ℕ => (n : ℝ) ^ β *
      ∑ x ∈ Finset.piAntidiag Finset.univ n, ∏ i, A (e i) (x i)) =
      (fun n : ℕ => (n : ℝ) ^ β *
        ∑ y ∈ Finset.piAntidiag Finset.univ n, ∏ b, A b (y b)) by
    funext n
    rw [reindex_convolution e A n]] at h
  rw [reindex_convolution_limit e A C] at h
  exact h

private lemma tendsto_normalized_sub {β L : ℝ} {F : ℕ → ℝ} (_hβ : 0 < β)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ β * F n) atTop (𝓝 L)) (c : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β * F (n - c)) atTop (𝓝 L) := by
  have hshift := h.comp (tendsto_sub_atTop_nat c)
  have hlim := (tendsto_div_sub_rpow β c).mul hshift
  have hlim' : Tendsto (fun n : ℕ => ((n : ℝ) / (n - c : ℕ)) ^ β *
      ((n - c : ℕ) : ℝ) ^ β * F (n - c)) atTop (𝓝 L) := by
    simpa only [one_mul, Function.comp_apply, mul_assoc] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop c] with n hn
  have hnm : c < n := hn
  have hj : (0 : ℝ) < (n - c : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hnm
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hj β)]

local instance blackVertexFinite (t : PlaneTree) : Finite (BlackVertex t) :=
  Finite.of_injective (fun b : BlackVertex t => b.1) Subtype.val_injective

local instance whiteVertexFinite (t : PlaneTree) : Finite (WhiteVertex t) :=
  Finite.of_injective (fun w : WhiteVertex t => w.1) Subtype.val_injective

local instance blackVertexFintype (t : PlaneTree) : Fintype (BlackVertex t) :=
  Fintype.ofFinite (BlackVertex t)

local instance blackVertexDecidableEq (t : PlaneTree) : DecidableEq (BlackVertex t) :=
  Classical.decEq _

local instance whiteVertexFintype (t : PlaneTree) : Fintype (WhiteVertex t) :=
  Fintype.ofFinite (WhiteVertex t)

/-- The total weight of simple fillings of perimeter `p` with exactly `j` inner vertices. -/
private def fixedFillingMass (p j : ℕ) : ℝ≥0∞ :=
  ∑' F : SimpleFilling p, if F.1.2.innerVertexCount = j then
    (criticalFillingWeight F.1 : ℝ≥0∞) else 0

private lemma fixedFillingMass_eq (p j : ℕ) :
    fixedFillingMass p j = (w j p : ℝ≥0∞) * (criticalExposureRadius : ℝ≥0∞) ^ j := by
  classical
  let S := ↥{F : SimpleFilling p | F.1.2.IsTriangulation ∧ F.1.2.innerVertexCount = j}
  let E : S ≃ SimpleBoundaryTriangulation j p :=
    ⟨fun F => ⟨F.1, F.2⟩, fun T => ⟨T.1, T.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let _ := finite_simpleBoundaryTriangulation j p
  calc
    fixedFillingMass p j = ∑' F : SimpleFilling p,
        if F.1.2.IsTriangulation ∧ F.1.2.innerVertexCount = j then
          (criticalExposureRadius : ℝ≥0∞) ^ j else 0 := by
      apply tsum_congr
      intro F
      by_cases ht : F.1.2.IsTriangulation <;> by_cases hj : F.1.2.innerVertexCount = j <;>
        simp [criticalFillingWeight_apply, ht, hj]
    _ = ∑' F : S, (criticalExposureRadius : ℝ≥0∞) ^ j := by
      dsimp only [S]
      simpa only [Set.indicator, Set.mem_ofPred_eq] using
        (tsum_subtype {F : SimpleFilling p |
          F.1.2.IsTriangulation ∧ F.1.2.innerVertexCount = j}
          (fun _ => (criticalExposureRadius : ℝ≥0∞) ^ j)).symm
    _ = ∑' _T : SimpleBoundaryTriangulation j p,
        (criticalExposureRadius : ℝ≥0∞) ^ j := by
      simpa using E.tsum_eq (fun _ : SimpleBoundaryTriangulation j p =>
        (criticalExposureRadius : ℝ≥0∞) ^ j)
    _ = (w j p : ℝ≥0∞) * (criticalExposureRadius : ℝ≥0∞) ^ j := by
      rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard]
      rfl

private def fillingFamily (t : ScoopTree) : Type :=
  ∀ b : BlackVertex t.1, SimpleFilling (childCount t.1 b.1.1 + 1)

private def fillingInner (t : ScoopTree) (f : fillingFamily t) (b : BlackVertex t.1) : ℕ :=
  (f b).1.2.innerVertexCount

private def fillingInnerSum (t : ScoopTree) (f : fillingFamily t) : ℕ :=
  ∑ b, fillingInner t f b

private def fillingProduct (t : ScoopTree) (f : fillingFamily t) : ℝ≥0∞ :=
  ∏ b, (criticalFillingWeight (f b).1 : ℝ≥0∞)

/-- Summing one fixed-inner-vertex fibre of a family of fillings gives the product of the
individual filling masses. -/
private lemma fillingProduct_inner_fibre {t : ScoopTree} (x : BlackVertex t.1 → ℕ) :
    (∑' f : (fun f : fillingFamily t => fillingInner t f) ⁻¹' {x}, fillingProduct t f) =
      ∏ b, fixedFillingMass (childCount t.1 b.1.1 + 1) (x b) := by
  classical
  let E : ((fun f : fillingFamily t => fillingInner t f) ⁻¹' {x}) ≃
      (∀ b, {F : SimpleFilling (childCount t.1 b.1.1 + 1) |
        F.1.2.innerVertexCount = x b}) :=
    { toFun := fun f b => ⟨f.1 b, congrFun f.2 b⟩
      invFun := fun f => ⟨fun b => (f b).1, funext fun b => (f b).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' f : (∀ b, {F : SimpleFilling (childCount t.1 b.1.1 + 1) |
        F.1.2.innerVertexCount = x b}),
        ∏ b, (criticalFillingWeight (f b).1.1 : ℝ≥0∞) := by
      simpa [fillingProduct, E] using E.tsum_eq (fun f : (∀ b, {F : SimpleFilling (childCount t.1 b.1.1 + 1) |
        F.1.2.innerVertexCount = x b}) =>
          ∏ b, (criticalFillingWeight (f b).1.1 : ℝ≥0∞))
    _ = ∏ b, ∑' F : {F : SimpleFilling (childCount t.1 b.1.1 + 1) |
        F.1.2.innerVertexCount = x b}, (criticalFillingWeight F.1.1 : ℝ≥0∞) :=
      ScoopBoltzmannTriangulationAux.tsum_pi_prod
        (M := fun b : BlackVertex t.1 =>
          {F : SimpleFilling (childCount t.1 b.1.1 + 1) | F.1.2.innerVertexCount = x b})
        (v := fun (b : BlackVertex t.1)
          (F : {F : SimpleFilling (childCount t.1 b.1.1 + 1) |
            F.1.2.innerVertexCount = x b}) => (criticalFillingWeight F.1.1 : ℝ≥0∞))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro b _hb
      rw [fixedFillingMass]
      simpa only [Set.indicator, Set.mem_ofPred_eq] using
        (tsum_subtype {F : SimpleFilling (childCount t.1 b.1.1 + 1) |
          F.1.2.innerVertexCount = x b}
          (fun F => (criticalFillingWeight F.1 : ℝ≥0∞)))

/-- The filling sum with total inner-vertex count `m` is a finite convolution. -/
private lemma fillingProduct_sum (t : ScoopTree) (m : ℕ) :
    (∑' f : fillingFamily t, if fillingInnerSum t f = m then fillingProduct t f else 0) =
      ∑ x ∈ Finset.piAntidiag Finset.univ m, ∏ (b : BlackVertex t.1),
        fixedFillingMass (childCount t.1 b.1.1 + 1) (x b) := by
  classical
  rw [← ENNReal.tsum_fiberwise (fun f : fillingFamily t =>
    if fillingInnerSum t f = m then fillingProduct t f else 0) (fillingInner t)]
  have hpoint (x : BlackVertex t.1 → ℕ) :
      (∑' f : (fillingInner t) ⁻¹' {x},
        if fillingInnerSum t f = m then fillingProduct t f else 0) =
        if ∑ b, x b = m then ∏ (b : BlackVertex t.1),
          fixedFillingMass (childCount t.1 b.1.1 + 1) (x b) else 0 := by
    by_cases hx : ∑ b, x b = m
    · rw [ite_eq_left hx]
      calc
        _ = ∑' f : (fillingInner t) ⁻¹' {x}, fillingProduct t f := by
          apply tsum_congr
          intro f
          have hf : fillingInner t f = x := f.2
          rw [ite_eq_left]
          rw [fillingInnerSum, hf]
          exact hx
        _ = _ := fillingProduct_inner_fibre x
    · rw [ite_eq_right hx]
      apply ENNReal.tsum_eq_zero.mpr
      intro f
      have hf : fillingInner t f = x := f.2
      rw [ite_eq_right]
      intro h
      apply hx
      rw [← h, fillingInnerSum, hf]
  simp_rw [hpoint]
  calc
    _ = ∑ x ∈ Finset.piAntidiag Finset.univ m,
        if ∑ b, x b = m then ∏ (b : BlackVertex t.1),
          fixedFillingMass (childCount t.1 b.1.1 + 1) (x b) else 0 := by
      apply tsum_eq_sum
      intro x hx
      rw [ite_eq_right]
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true] at hx
      exact hx
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ite_eq_left]
      simpa only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true] using hx

private lemma scoopEquiv_size (M : Σ m, BoundaryMap m) :
    (scoopEquiv M).1.1.size = M.2.perimeter + 1 := by
  rw [scoopEquiv_apply, BoundaryMap.scoopSplit_fst_fst]
  exact M.2.perimeter_add_one.symm

private lemma scoopEquiv_total (M : Σ m, BoundaryMap m) :
    ExposureBoundaryMap.totalVertexCount (some M) =
      fillingInnerSum (scoopEquiv M).1 (scoopEquiv M).2 +
        Nat.card (WhiteVertex (scoopEquiv M).1.1) := by
  rw [ExposureBoundaryMap.totalVertexCount_some, innerVertexCount_eq_finsum_filling,
    finsum_eq_sum_of_fintype]
  simp only [ExposureBoundaryMap.exposedVertexCount_def,
    ExposureBoundaryMap.scoopTree_some, BoundaryMap.scoopSplit_fst_fst,
    scoopEquiv_apply, fillingInnerSum, fillingInner]
  rw [scoopEquiv_apply]

private def scoopDataTerm (a : ℝ≥0) (n p : ℕ) (D : ScoopData) : ℝ≥0∞ :=
  if D.1.1.size = p + 1 then
    if fillingInnerSum D.1 D.2 + Nat.card (WhiteVertex D.1.1) = n then
      ((a * criticalExposureRadius) ^ Nat.card (WhiteVertex D.1.1) : ℝ≥0∞) *
        (12 : ℝ≥0∞)⁻¹ ^ (D.1.1.size - 1) * fillingProduct D.1 D.2
    else 0
  else 0

private lemma criticalExposureMeasure_cell (a : ℝ≥0) (n p : ℕ) (hp : 1 ≤ p) :
    criticalExposureMeasure a {T | T.perimeter = p ∧ T.totalVertexCount = n} =
      ∑' D : ScoopData, scoopDataTerm a n p D := by
  classical
  let S : Set ExposureBoundaryMap := {T | T.perimeter = p ∧ T.totalVertexCount = n}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [criticalExposureMeasure, Measure.sum_apply _ hS]
  have hmeasure : (∑' T : ExposureBoundaryMap,
      ((criticalExposureWeight a T : ℝ≥0∞) • Measure.dirac T) S) =
      ∑' T : ExposureBoundaryMap, if T.perimeter = p ∧ T.totalVertexCount = n then
        (criticalExposureWeight a T : ℝ≥0∞) else 0 := by
    apply tsum_congr
    intro T
    by_cases hT : T.perimeter = p ∧ T.totalVertexCount = n <;>
      simp [Measure.smul_apply, Measure.dirac_apply' _ hS, S, hT]
  rw [hmeasure, ScoopBoltzmannTriangulationAux.tsum_option]
  have hp0 : p ≠ 0 := by omega
  simp [ExposureBoundaryMap.perimeter, Ne.symm hp0]
  rw [← scoopEquiv.tsum_eq (fun D : ScoopData => scoopDataTerm a n p D)]
  apply tsum_congr
  intro M
  change (if M.2.perimeter = p ∧
      M.2.innerVertexCount + ExposureBoundaryMap.exposedVertexCount (some M) = n then
        (criticalExposureWeight a (some M) : ℝ≥0∞) else 0) =
    scoopDataTerm a n p (scoopEquiv M)
  have hsize := scoopEquiv_size M
  have htotal := scoopEquiv_total M
  by_cases hs : (scoopEquiv M).1.1.size = p + 1
  · have hperim : M.2.perimeter = p := by omega
    by_cases hn : fillingInnerSum (scoopEquiv M).1 (scoopEquiv M).2 +
        Nat.card (WhiteVertex (scoopEquiv M).1.1) = n
    · have hnRaw : M.2.innerVertexCount + ExposureBoundaryMap.exposedVertexCount (some M) = n := by
        rw [← ExposureBoundaryMap.totalVertexCount_some, htotal]
        exact hn
      rw [ite_eq_left ⟨hperim, hnRaw⟩]
      simp only [scoopDataTerm, hs, hn, ite_eq_left]
      rw [criticalExposureWeight_some_eq, hperim, criticalScoopWeight_def,
        finprod_eq_prod_of_fintype]
      simp only [Nat.add_sub_cancel, fillingProduct, scoopEquiv_apply,
        BoundaryMap.scoopSplit_fst_fst, ENNReal.coe_mul, ENNReal.coe_pow,
        ENNReal.ofNNReal_finsetProd]
      norm_num
    · have hnRaw : M.2.innerVertexCount + ExposureBoundaryMap.exposedVertexCount (some M) ≠ n := by
        intro h
        apply hn
        rw [← htotal, ExposureBoundaryMap.totalVertexCount_some]
        exact h
      rw [ite_eq_right (fun h => hnRaw h.2)]
      simp only [scoopDataTerm, hs, hn, ite_eq_left, ite_false]
  · have hperim : M.2.perimeter ≠ p := by omega
    rw [ite_eq_right (fun h => hperim h.1)]
    simp only [scoopDataTerm, hs, ite_false]

private lemma Q_cell_eq_scoopData {a : ℝ} (ha0 : 0 < a) (n p : ℕ) (hp : 1 ≤ p) :
    Q a {T | T.perimeter = p ∧ T.totalVertexCount = n} =
      ∑' D : ScoopData, scoopDataTerm (NNReal.mk a ha0.le) n p D := by
  classical
  let S : Set ExposureBoundaryMap := {T | T.perimeter = p ∧ T.totalVertexCount = n}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hnone : (none : ExposureBoundaryMap) ∉ S := by
    simp only [S, Set.mem_ofPred_eq, ExposureBoundaryMap.perimeter,
      ExposureBoundaryMap.totalVertexCount]
    omega
  calc
    Q a S = Qhull a S := by
      rw [Qhull, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply' _ hS, Set.indicator_of_notMem hnone]
      simp
    _ = criticalExposureMeasure (NNReal.mk a ha0.le : ℝ≥0) S := by
      rw [Qhull_eq_criticalExposureMeasure ha0.le]
    _ = _ := criticalExposureMeasure_cell _ n p hp

private abbrev SizeTree (p : ℕ) := {t : PlaneTree // t.size = p + 1}

private def sizeTreeScoop {p : ℕ} (hp : 1 ≤ p) (t : SizeTree p) : ScoopTree :=
  ⟨t.1, by have := t.2; omega⟩

private def sizeTreeEquiv {p : ℕ} (hp : 1 ≤ p) :
    ↥{D : ScoopData | D.1.1.size = p + 1} ≃
      (Σ t : SizeTree p, fillingFamily (sizeTreeScoop hp t)) where
  toFun D := ⟨⟨D.1.1.1, D.2⟩, D.1.2⟩
  invFun X := ⟨⟨sizeTreeScoop hp X.1, X.2⟩, X.1.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def treeWhiteFactor (a : ℝ≥0) (p : ℕ) (t : SizeTree p) : ℝ≥0∞ :=
  ((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) : ℝ≥0∞) *
    (12 : ℝ≥0∞)⁻¹ ^ p

private def treeFamilyMass {a : ℝ} (ha0 : 0 < a) {p : ℕ} (hp : 1 ≤ p)
    (n : ℕ) (t : SizeTree p) : ℝ≥0∞ :=
  treeWhiteFactor (NNReal.mk a ha0.le) p t *
    ∑' f : fillingFamily (sizeTreeScoop hp t),
      if fillingInnerSum (sizeTreeScoop hp t) f + Nat.card (WhiteVertex t.1) = n then
        fillingProduct (sizeTreeScoop hp t) f else 0

private lemma Q_cell_eq_treeFamily {a : ℝ} (ha0 : 0 < a) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    Q a {T | T.perimeter = p ∧ T.totalVertexCount = n} =
      ∑' t : SizeTree p, treeFamilyMass ha0 hp n t := by
  classical
  let E := sizeTreeEquiv (p := p) hp
  rw [Q_cell_eq_scoopData ha0 n p hp]
  calc
    _ = ∑' D : ↥{D : ScoopData | D.1.1.size = p + 1},
        if fillingInnerSum D.1.1 D.1.2 + Nat.card (WhiteVertex D.1.1.1) = n then
          (((NNReal.mk a ha0.le : ℝ≥0) * criticalExposureRadius) ^
              Nat.card (WhiteVertex D.1.1.1) : ℝ≥0∞) *
            (12 : ℝ≥0∞)⁻¹ ^ (D.1.1.1.size - 1) * fillingProduct D.1.1 D.1.2
        else 0 := by
      simpa only [scoopDataTerm, Set.indicator, Set.mem_ofPred_eq] using
        (tsum_subtype {D : ScoopData | D.1.1.size = p + 1} (fun D =>
          if fillingInnerSum D.1 D.2 + Nat.card (WhiteVertex D.1.1) = n then
            (((NNReal.mk a ha0.le : ℝ≥0) * criticalExposureRadius) ^
                Nat.card (WhiteVertex D.1.1) : ℝ≥0∞) *
              (12 : ℝ≥0∞)⁻¹ ^ (D.1.1.size - 1) * fillingProduct D.1 D.2
          else 0)).symm
    _ = ∑' X : (Σ t : SizeTree p, fillingFamily (sizeTreeScoop hp t)),
        if fillingInnerSum (sizeTreeScoop hp X.1) X.2 + Nat.card (WhiteVertex X.1.1) = n then
          treeWhiteFactor (NNReal.mk a ha0.le) p X.1 *
            fillingProduct (sizeTreeScoop hp X.1) X.2 else 0 := by
      let F : (Σ t : SizeTree p, fillingFamily (sizeTreeScoop hp t)) → ℝ≥0∞ := fun X =>
        if fillingInnerSum (sizeTreeScoop hp X.1) X.2 + Nat.card (WhiteVertex X.1.1) = n then
          treeWhiteFactor (NNReal.mk a ha0.le) p X.1 *
            fillingProduct (sizeTreeScoop hp X.1) X.2 else 0
      change _ = ∑' X, F X
      calc
        _ = ∑' D, F (E D) := by
          apply tsum_congr
          rintro ⟨⟨t, f⟩, hs⟩
          have hsize : t.1.size = p + 1 := hs
          change (if fillingInnerSum t f + Nat.card (WhiteVertex t.1) = n then
              (((NNReal.mk a ha0.le : ℝ≥0) * criticalExposureRadius) ^
                  Nat.card (WhiteVertex t.1) : ℝ≥0∞) *
                (12 : ℝ≥0∞)⁻¹ ^ (t.1.size - 1) * fillingProduct t f
            else 0) =
            if fillingInnerSum (sizeTreeScoop hp ⟨t.1, hsize⟩) f +
                Nat.card (WhiteVertex t.1) = n then
              treeWhiteFactor (NNReal.mk a ha0.le) p ⟨t.1, hsize⟩ *
                fillingProduct (sizeTreeScoop hp ⟨t.1, hsize⟩) f else 0
          simp [sizeTreeScoop, treeWhiteFactor, hsize]
        _ = _ := E.tsum_eq F
    _ = ∑' t : SizeTree p, ∑' f : fillingFamily (sizeTreeScoop hp t),
        if fillingInnerSum (sizeTreeScoop hp t) f + Nat.card (WhiteVertex t.1) = n then
          treeWhiteFactor (NNReal.mk a ha0.le) p t *
            fillingProduct (sizeTreeScoop hp t) f else 0 := by
      rw [ENNReal.tsum_sigma']
    _ = _ := by
      apply tsum_congr
      intro t
      rw [treeFamilyMass, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro f
      by_cases h : fillingInnerSum (sizeTreeScoop hp t) f + Nat.card (WhiteVertex t.1) = n <;>
        simp

private def weightedW (k j : ℕ) : ℝ := (w j k : ℝ) * rc ^ j

private lemma fixedFillingMass_toReal (k j : ℕ) :
    (fixedFillingMass k j).toReal = weightedW k j := by
  rw [fixedFillingMass_eq]
  simp [weightedW, rc, coe_criticalExposureRadius]

private lemma treeFamily_inner_eq {p : ℕ} (hp : 1 ≤ p) (t : SizeTree p) {n : ℕ}
    (hn : Nat.card (WhiteVertex t.1) ≤ n) :
    (∑' f : fillingFamily (sizeTreeScoop hp t),
      if fillingInnerSum (sizeTreeScoop hp t) f + Nat.card (WhiteVertex t.1) = n then
        fillingProduct (sizeTreeScoop hp t) f else 0) =
      ∑ x ∈ Finset.piAntidiag Finset.univ (n - Nat.card (WhiteVertex t.1)),
        ∏ (b : BlackVertex t.1), fixedFillingMass (childCount t.1 b.1.1 + 1) (x b) := by
  classical
  calc
    _ = ∑' f : fillingFamily (sizeTreeScoop hp t),
        if fillingInnerSum (sizeTreeScoop hp t) f = n - Nat.card (WhiteVertex t.1) then
          fillingProduct (sizeTreeScoop hp t) f else 0 := by
      apply tsum_congr
      intro f
      by_cases h : fillingInnerSum (sizeTreeScoop hp t) f =
          n - Nat.card (WhiteVertex t.1)
      · rw [ite_eq_left h, ite_eq_left (by omega : fillingInnerSum (sizeTreeScoop hp t) f +
          Nat.card (WhiteVertex t.1) = n)]
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬fillingInnerSum (sizeTreeScoop hp t) f +
          Nat.card (WhiteVertex t.1) = n)]
    _ = _ := fillingProduct_sum _ _

private lemma fixedFillingMass_ne_top (k j : ℕ) : fixedFillingMass k j ≠ ∞ := by
  rw [fixedFillingMass_eq]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)

private lemma fillingConvolution_ne_top (t : ScoopTree) (m : ℕ) :
    (∑ x ∈ Finset.piAntidiag Finset.univ m, ∏ (b : BlackVertex t.1),
      fixedFillingMass (childCount t.1 b.1.1 + 1) (x b)) ≠ ∞ := by
  apply ENNReal.sum_ne_top.mpr
  intro x _hx
  apply ENNReal.prod_ne_top
  intro b _hb
  exact fixedFillingMass_ne_top _ _

private lemma treeFamilyMass_ne_top {a : ℝ} (ha0 : 0 < a) {p : ℕ} (hp : 1 ≤ p)
    (n : ℕ) (t : SizeTree p) : treeFamilyMass ha0 hp n t ≠ ∞ := by
  classical
  rw [treeFamilyMass]
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (show (12 : ℝ≥0∞) ≠ 0 by norm_num)))
  · by_cases hn : Nat.card (WhiteVertex t.1) ≤ n
    · rw [treeFamily_inner_eq hp t hn]
      exact fillingConvolution_ne_top (sizeTreeScoop hp t) _
    · have hzero : (∑' f : fillingFamily (sizeTreeScoop hp t),
          if fillingInnerSum (sizeTreeScoop hp t) f + Nat.card (WhiteVertex t.1) = n then
            fillingProduct (sizeTreeScoop hp t) f else 0) = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro f
        rw [ite_eq_right]
        omega
      rw [hzero]
      exact ENNReal.zero_ne_top

private def fillingConvolutionReal (t : PlaneTree) (m : ℕ) : ℝ :=
  ∑ x ∈ Finset.piAntidiag Finset.univ m, ∏ b : BlackVertex t,
    weightedW (childCount t b.1.1 + 1) (x b)

private lemma Q_cell_toReal_eventually {a : ℝ} (ha0 : 0 < a) {p : ℕ} (hp : 1 ≤ p) :
    (fun n : ℕ => (Q a {T | T.perimeter = p ∧ T.totalVertexCount = n}).toReal) =ᶠ[atTop]
      fun n : ℕ => ∑' t : SizeTree p,
        (a * rc) ^ Nat.card (WhiteVertex t.1) * (12 : ℝ)⁻¹ ^ p *
          fillingConvolutionReal t.1 (n - Nat.card (WhiteVertex t.1)) := by
  classical
  filter_upwards [eventually_ge_atTop (p + 1)] with n hn
  have hW (t : SizeTree p) : Nat.card (WhiteVertex t.1) ≤ n := by
    have hadd := ScoopBoltzmannTriangulationAux.natCard_white_add_black t.1
    have ht := t.2
    omega
  rw [Q_cell_eq_treeFamily ha0 hp n, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro t
    rw [treeFamilyMass, treeWhiteFactor, treeFamily_inner_eq hp t (hW t),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_sum (fun x _ => ENNReal.prod_ne_top
        (fun b _ => fixedFillingMass_ne_top _ _))]
    simp only [fillingConvolutionReal]
    have hc : ((↑(NNReal.mk a ha0.le) * (criticalExposureRadius : ℝ≥0∞)).toReal) = a * rc := by
      simp [rc, coe_criticalExposureRadius]
    rw [hc]
    apply congrArg (fun z : ℝ => (a * rc) ^ Nat.card (WhiteVertex t.1) *
      (12 : ℝ)⁻¹ ^ p * z)
    apply Finset.sum_congr rfl
    intro x _hx
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro b _hb
    exact fixedFillingMass_toReal _ _
  · intro t
    exact treeFamilyMass_ne_top ha0 hp n t

private lemma rc_pos : 0 < rc := by rw [rc]; positivity

private lemma gammaC_pos : 0 < gammaC := by
  have hs : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [gammaC]
  linarith

private lemma Cp_pos (k : ℕ) (hk : 1 ≤ k) : 0 < Cp k := by
  rw [Cp]
  positivity

private lemma gamma_neg_three_halves : Real.Gamma (-(3 / 2) : ℝ) = 4 * Real.sqrt Real.pi / 3 := by
  have h₁ := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
  have h₂ := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  norm_num at h₁ h₂
  rw [Real.Gamma_one_half_eq, h₁] at h₂
  linarith

private lemma q_pos (k : ℕ) (hk : 1 ≤ k) : 0 < q k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases j with
  | zero =>
      rw [Proofs.QExplicit.q_one]
      have hs : Real.sqrt 3 < 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
      exact div_pos (sub_pos.mpr hs) (by norm_num)
  | succ j =>
      rw [Proofs.QExplicit.q_eq_gamma (j + 2) (by omega), gamma_neg_three_halves]
      exact div_pos (Real.Gamma_pos_of_pos (by
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        push_cast
        linarith)) (by positivity)

private lemma tsum_weightedW (k : ℕ) (_hk : 1 ≤ k) :
    (∑' j : ℕ, weightedW k j) = (12 : ℝ) ^ k * q k := by
  have hcrit : (criticalFillingPartition k).toReal = ∑' j : ℕ, weightedW k j := by
    rw [criticalFillingPartition_eq_tsum_count, ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro j
      simp [weightedW, w, simpleBoundaryTriangulationCount_def, rc, coe_criticalExposureRadius]
    · intro j
      exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  rw [← hcrit, q]
  rw [← mul_assoc, ← mul_pow]
  norm_num
  simpa only [weightedW] using hcrit

private lemma weightedW_asymp (k : ℕ) (hk : 1 ≤ k) :
    IsEquivalent atTop (weightedW k)
      (fun n : ℕ => Cp k * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  have hpow : IsEquivalent atTop (fun n : ℕ => rc ^ n) (fun n : ℕ => rc ^ n) := IsEquivalent.refl
  have h := (Enumeration.w_isEquivalent k hk).mul hpow
  convert h using 1 <;> ext n <;> simp [weightedW, rc_pos.ne']

private def treeRawLimit (a : ℝ) (p : ℕ) (t : SizeTree p) : ℝ :=
  (a * rc) ^ Nat.card (WhiteVertex t.1) * (12 : ℝ)⁻¹ ^ p *
    ∑ b : BlackVertex t.1, Cp (childCount t.1 b.1.1 + 1) *
      ∏ c ∈ Finset.univ.erase b, ∑' j : ℕ, weightedW (childCount t.1 c.1.1 + 1) j

private lemma tree_normalized_limit (a : ℝ) {p : ℕ} (t : SizeTree p) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 2 : ℝ) *
      ((a * rc) ^ Nat.card (WhiteVertex t.1) * (12 : ℝ)⁻¹ ^ p *
        fillingConvolutionReal t.1 (n - Nat.card (WhiteVertex t.1)))) atTop
      (𝓝 (treeRawLimit a p t)) := by
  let A : BlackVertex t.1 → ℕ → ℝ := fun b j => weightedW (childCount t.1 b.1.1 + 1) j
  let C : BlackVertex t.1 → ℝ := fun b => Cp (childCount t.1 b.1.1 + 1)
  have h := convolution_limit_fintype (β := (5 / 2 : ℝ)) (by norm_num) A C
    (fun b j => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg rc_pos.le _))
    (fun b => Cp_pos _ (Nat.succ_pos _))
    (fun b => weightedW_asymp _ (Nat.succ_pos _))
  have hs := tendsto_normalized_sub (by norm_num : (0 : ℝ) < 5 / 2) h (Nat.card (WhiteVertex t.1))
  have hm := hs.const_mul ((a * rc) ^ Nat.card (WhiteVertex t.1) * (12 : ℝ)⁻¹ ^ p)
  simpa only [A, C, treeRawLimit, fillingConvolutionReal, mul_assoc, mul_comm, mul_left_comm] using hm

private lemma twoTypeGW_factor (F b Z c : ℝ) (Q : ℕ → ℝ)
    (hsub : F * (1 - b) = c) (hxi : F * b = Z) (hZ : Z ≠ 0) (t : PlaneTree) :
    F ^ t.size * twoTypeGW (fun i => (1 - b) * b ^ i) (fun i => Z⁻¹ * Q (i + 1)) t =
      c ^ Nat.card (WhiteVertex t) * ∏ᶠ v : BlackVertex t, Q (childCount t v.1.1 + 1) := by
  classical
  have hwhite : (∏ᶠ w : WhiteVertex t, (1 - b) * b ^ childCount t w.1.1) =
      (1 - b) ^ Nat.card (WhiteVertex t) * b ^ Nat.card (BlackVertex t) := by
    rw [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum]
    simp only [Finset.card_univ, Nat.card_eq_fintype_card]
    rw [← finsum_eq_sum_of_fintype, ScoopBoltzmannTriangulationAux.finsum_childCount_whiteVertex,
      Nat.card_eq_fintype_card]
  have hblack : (∏ᶠ v : BlackVertex t, Z⁻¹ * Q (childCount t v.1.1 + 1)) =
      Z⁻¹ ^ Nat.card (BlackVertex t) * ∏ᶠ v : BlackVertex t, Q (childCount t v.1.1 + 1) := by
    rw [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, Finset.prod_const]
    simp only [Finset.card_univ, Nat.card_eq_fintype_card]
    rw [finprod_eq_prod_of_fintype]
  rw [twoTypeGW, hwhite, hblack, ← ScoopBoltzmannTriangulationAux.natCard_white_add_black, pow_add]
  calc
    _ = (F * (1 - b)) ^ Nat.card (WhiteVertex t) *
        (F * b * Z⁻¹) ^ Nat.card (BlackVertex t) *
        ∏ᶠ v : BlackVertex t, Q (childCount t v.1.1 + 1) := by
      simp only [mul_pow]
      ac_rfl
    _ = _ := by rw [hsub, hxi, mul_assoc, mul_inv_cancel₀ hZ, one_pow, one_mul]

private lemma twoTypeGW_exposure_eq {a : ℝ} (ha0 : 0 < a) (t : PlaneTree) :
    (rc * (gammaC + 2 * a) / 2) ^ t.size * twoTypeGW (muWhite a) muBlack t =
      (a * rc) ^ Nat.card (WhiteVertex t) *
        ∏ᶠ b : BlackVertex t, q (childCount t b.1.1 + 1) := by
  have hden : gammaC + 2 * a ≠ 0 := (add_pos gammaC_pos (by positivity)).ne'
  have hsub : rc * (gammaC + 2 * a) / 2 * (1 - xi a) = a * rc := by
    rw [xi]
    field_simp [hden]
    ring
  have hxi : rc * (gammaC + 2 * a) / 2 * xi a = Zbullet := by
    rw [xi, Proofs.NuA.Zbullet_eq]
    field_simp [hden]
  have hZ : Zbullet ≠ 0 := by
    rw [Proofs.NuA.Zbullet_eq]
    exact (div_pos (mul_pos gammaC_pos rc_pos) (by norm_num)).ne'
  change (rc * (gammaC + 2 * a) / 2) ^ t.size *
      twoTypeGW (fun i => (1 - xi a) * xi a ^ i) (fun i => q (i + 1) / Zbullet) t = _
  simpa only [div_eq_inv_mul] using
    twoTypeGW_factor (rc * (gammaC + 2 * a) / 2) (xi a) Zbullet (a * rc) q hsub hxi hZ t

private lemma black_term_normalize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (Q C : ι → ℝ) (hQ : ∀ i, 0 < Q i) {p : ℕ}
    (hp : ∑ i, d i = p) (b : ι) :
    (12 : ℝ)⁻¹ ^ p * (C b * ∏ c ∈ Finset.univ.erase b, (12 : ℝ) ^ d c * Q c) =
      (∏ c, Q c) * (C b / ((12 : ℝ) ^ d b * Q b)) := by
  have hp' : d b + ∑ c ∈ Finset.univ.erase b, d c = p := by
    calc
      d b + ∑ c ∈ Finset.univ.erase b, d c = ∑ c ∈ Finset.univ.erase b, d c + d b := by ac_rfl
      _ = ∑ c, d c := Finset.sum_erase_add _ _ (Finset.mem_univ b)
      _ = p := hp
  have hpow : (12 : ℝ)⁻¹ ^ p = (12 : ℝ)⁻¹ ^ d b *
      ∏ c ∈ Finset.univ.erase b, (12 : ℝ)⁻¹ ^ d c := by
    rw [← hp', pow_add, ← Finset.prod_pow_eq_pow_sum]
  rw [hpow]
  field_simp [pow_ne_zero, (hQ b).ne', (hQ _).ne']
  have hc : (∏ c ∈ Finset.univ.erase b, (1 / 12 : ℝ) ^ d c) *
      (∏ c ∈ Finset.univ.erase b, Q c * (12 : ℝ) ^ d c) = ∏ c ∈ Finset.univ.erase b, Q c := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _hc
    calc
      (1 / 12 : ℝ) ^ d c * (Q c * (12 : ℝ) ^ d c) =
          Q c * (((1 / 12 : ℝ) * 12) ^ d c) := by rw [mul_pow]; ring
      _ = Q c := by norm_num
  have hb : (1 / 12 : ℝ) ^ d b * Q b * (12 : ℝ) ^ d b = Q b := by
    calc
      _ = Q b * (((1 / 12 : ℝ) * 12) ^ d b) := by rw [mul_pow]; ring
      _ = _ := by norm_num
  calc
    _ = C b * ((∏ c ∈ Finset.univ.erase b, (1 / 12 : ℝ) ^ d c) *
        (∏ c ∈ Finset.univ.erase b, Q c * (12 : ℝ) ^ d c)) *
        ((1 / 12 : ℝ) ^ d b * Q b * (12 : ℝ) ^ d b) := by ring
    _ = C b * (∏ c ∈ Finset.univ.erase b, Q c) * Q b := by rw [hc, hb]
    _ = C b * ∏ c, Q c := by rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ b)]; ring

private lemma treeRawLimit_eq {a : ℝ} (ha0 : 0 < a) {p : ℕ} (t : SizeTree p) :
    treeRawLimit a p t = (rc * (gammaC + 2 * a) / 2) ^ t.1.size *
      twoTypeGW (muWhite a) muBlack t.1 * ∑ b : BlackVertex t.1, phi (childCount t.1 b.1.1) := by
  rw [treeRawLimit, mul_assoc, Finset.mul_sum]
  have hdeg : ∑ b : BlackVertex t.1, (childCount t.1 b.1.1 + 1) = p := by
    rw [← finsum_eq_sum_of_fintype, ScoopBoltzmannTriangulationAux.finsum_one_add_childCount_blackVertex,
      t.2, Nat.add_sub_cancel]
  have hnorm := black_term_normalize
    (fun b : BlackVertex t.1 => childCount t.1 b.1.1 + 1)
    (fun b => q (childCount t.1 b.1.1 + 1))
    (fun b => Cp (childCount t.1 b.1.1 + 1))
    (fun b => q_pos _ (Nat.succ_pos _)) hdeg
  simp_rw [tsum_weightedW _ (Nat.succ_pos _), hnorm]
  rw [← Finset.mul_sum, twoTypeGW_exposure_eq ha0, finprod_eq_prod_of_fintype]
  simp only [phi, mul_pow]
  ring

private def someSizeTree (p : ℕ) : SizeTree p :=
  ⟨PlaneTree.node (List.replicate p PlaneTree.leaf), by simp [PlaneTree.size_node, Nat.add_comm]⟩

private def blackVertex_of_size {t : PlaneTree} (ht : 2 ≤ t.size) : BlackVertex t :=
  ⟨⟨[0], isVertex_zero_of_size_ne_one (by omega)⟩, ⟨0, rfl⟩⟩

private lemma treeRawLimit_pos {a : ℝ} (ha0 : 0 < a) {p : ℕ} (hp : 1 ≤ p) (t : SizeTree p) :
    0 < treeRawLimit a p t := by
  rw [treeRawLimit]
  apply mul_pos (mul_pos (pow_pos (mul_pos ha0 rc_pos) _)
    (pow_pos (inv_pos.mpr (by norm_num)) _))
  have hterm (b : BlackVertex t.1) : 0 < Cp (childCount t.1 b.1.1 + 1) *
      ∏ c ∈ Finset.univ.erase b, ∑' j : ℕ, weightedW (childCount t.1 c.1.1 + 1) j := by
    apply mul_pos (Cp_pos _ (Nat.succ_pos _))
    apply Finset.prod_pos
    intro c _hc
    rw [tsum_weightedW _ (Nat.succ_pos _)]
    exact mul_pos (by positivity) (q_pos _ (Nat.succ_pos _))
  apply Finset.sum_pos'
  · intro b _hb
    exact (hterm b).le
  · exact ⟨blackVertex_of_size (by have := t.2; omega), Finset.mem_univ _, hterm _⟩

private lemma Ka_eq_sum_treeRawLimit {a : ℝ} (ha0 : 0 < a) (p : ℕ) :
    Ka a p = ∑' t : SizeTree p, treeRawLimit a p t := by
  rw [Ka]
  simp_rw [treeRawLimit_eq ha0]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro t
  rw [t.2, finsum_eq_sum_of_fintype]
  ring

private lemma Ka_pos {a : ℝ} (ha0 : 0 < a) {p : ℕ} (hp : 1 ≤ p) : 0 < Ka a p := by
  rw [Ka_eq_sum_treeRawLimit ha0, tsum_fintype]
  exact Finset.sum_pos (fun t _ => treeRawLimit_pos ha0 hp t)
    ⟨someSizeTree p, Finset.mem_univ _⟩

private lemma Q_normalized_tendsto {a : ℝ} (ha0 : 0 < a) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 2 : ℝ) *
      (Q a {T | T.perimeter = p ∧ T.totalVertexCount = n}).toReal) atTop (𝓝 (Ka a p)) := by
  have hcell := Q_cell_toReal_eventually ha0 hp
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 2 : ℝ) *
      ∑' t : SizeTree p, ((a * rc) ^ Nat.card (WhiteVertex t.1) * (12 : ℝ)⁻¹ ^ p *
        fillingConvolutionReal t.1 (n - Nat.card (WhiteVertex t.1)))) atTop
      (𝓝 (∑' t : SizeTree p, treeRawLimit a p t)) := by
    simp_rw [tsum_fintype, Finset.mul_sum]
    apply tendsto_finsetSum
    intro t _ht
    exact tree_normalized_limit a t
  rw [← Ka_eq_sum_treeRawLimit ha0] at hlim
  apply hlim.congr'
  filter_upwards [hcell] with n hn
  rw [hn]

/-- The first conjunct of Proposition 3.4. -/
theorem Q_isEquivalent {a : ℝ} (ha0 : 0 < a) {p : ℕ} (hp : 1 ≤ p) :
    IsEquivalent atTop
      (fun n : ℕ => (Q a {T | T.perimeter = p ∧ T.totalVertexCount = n}).toReal)
      (fun n : ℕ => Ka a p * (n : ℝ) ^ (-(5 / 2 : ℝ))) :=
  equivalent_of_tendsto_normalized (by norm_num) (Ka_pos ha0 hp).ne' (Q_normalized_tendsto ha0 hp)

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

private lemma Cp_eq_centralBinom (p : ℕ) :
    Cp p = (3 : ℝ) ^ ((p : ℤ) - 2) * p * (Nat.centralBinom p : ℝ) /
      (4 * Real.sqrt (2 * Real.pi)) := by
  rw [Cp, Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.cast_choose ℝ (show p ≤ 2 * p by omega)]
  have hsub : 2 * p - p = p := by omega
  rw [hsub]
  ring

private lemma Cp_shift_equivalent :
    IsEquivalent atTop (fun k : ℕ => Cp (k + 1))
      (fun k : ℕ => (12 : ℝ) ^ (k + 1) / (36 * Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi) *
        Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
  have hc := centralBinom_equivalent.comp_tendsto (tendsto_add_atTop_nat 1)
  have hconst : IsEquivalent atTop
      (fun k : ℕ => (3 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2) * ((k + 1 : ℕ) : ℝ) /
        (4 * Real.sqrt (2 * Real.pi)))
      (fun k : ℕ => (3 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2) * ((k + 1 : ℕ) : ℝ) /
        (4 * Real.sqrt (2 * Real.pi))) := IsEquivalent.refl
  have h := hconst.mul hc
  apply (h.congr_left ?_).congr_right ?_
  · filter_upwards [] with k
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [Cp_eq_centralBinom]
    ring
  · filter_upwards [] with k
    simp only [Pi.mul_apply, Function.comp_apply]
    have h12 : (12 : ℝ) ^ (k + 1) = (3 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
      rw [show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]
    have h3 : (3 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2) = (3 : ℝ) ^ (k + 1) / 9 := by
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
      norm_cast
    rw [h12, h3]
    push_cast
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    ring
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + k)]
    ring

private lemma phi_approx_constant (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ((12 : ℝ) ^ (k : ℕ) / (36 * Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi) * Real.sqrt x) /
      ((12 : ℝ) ^ (k : ℕ) *
        (1 / (32 * Real.sqrt (3 * Real.pi)) * x ^ (-(5 / 2 : ℝ)))) =
      4 / 9 * Real.sqrt (6 / Real.pi) * x ^ 3 := by
  have hs2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hs3 : Real.sqrt (3 * Real.pi) = Real.sqrt 3 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hs6 : Real.sqrt (6 / Real.pi) = Real.sqrt 6 / Real.sqrt Real.pi :=
    Real.sqrt_div (by norm_num) Real.pi
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [hs2, hs3, hs6, h6, show (-(5 / 2 : ℝ)) = -(1 / 2 + 2) by norm_num,
    Real.rpow_neg hx.le, Real.rpow_add hx, ← Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, hx.ne', pow_ne_zero]
  rw [Real.sq_sqrt hx.le]
  ring
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [Real.rpow_natCast]
  ring

theorem phi_equivalent :
    IsEquivalent atTop (fun k : ℕ => phi k)
      (fun k : ℕ => 4 / 9 * Real.sqrt (6 / Real.pi) * (k : ℝ) ^ 3) := by
  have hq := Proofs.QExplicit.q_isEquivalent.comp_tendsto (tendsto_add_atTop_nat 1)
  have h12 : IsEquivalent atTop (fun k : ℕ => (12 : ℝ) ^ (k + 1))
      (fun k : ℕ => (12 : ℝ) ^ (k + 1)) := IsEquivalent.refl
  have hd := h12.mul hq
  have h := Cp_shift_equivalent.div hd
  have hcubic : IsEquivalent atTop (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 3)
      (fun k : ℕ => (k : ℝ) ^ 3) := by
    have h := (affine_add_const_equivalent 1 1 one_pos).pow 3
    apply (h.congr_left (by filter_upwards [] with k; simp)).congr_right
    filter_upwards [] with k
    simp
  have hconst : IsEquivalent atTop (fun _ : ℕ => 4 / 9 * Real.sqrt (6 / Real.pi))
      (fun _ : ℕ => 4 / 9 * Real.sqrt (6 / Real.pi)) := IsEquivalent.refl
  refine (((h.congr_left ?_).congr_right ?_).trans (hconst.mul hcubic))
  · filter_upwards [] with k
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, phi]
  · filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    have hx : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    simpa using phi_approx_constant (k := k + 1) (by simpa using hx)

end PercolationLooptrees.Proofs.Proposition3_4
