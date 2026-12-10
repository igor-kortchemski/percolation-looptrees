module

public import PercolationLooptrees.Defs.Exposure
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Helpers for Lemma 3.5

This file proves the convolution lemma by induction on the number of factors. The two-factor
case uses Tannery's theorem after splitting the antidiagonal into two halves.
-/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics

namespace PercolationLooptrees.Proofs.Lemma3_5

/-- The normalized sequence in the hypothesis of Lemma 3.5. -/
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
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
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
              (mul_le_mul_of_nonneg_right hpow (hb_pos _).le) (ha_pos _).le
          _ = a m * (2 ^ β * (((n - m : ℕ) : ℝ) ^ β * b (n - m))) := by ring
          _ ≤ a m * (2 ^ β * M) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hM _) (Real.rpow_nonneg (by norm_num) _))
              (ha_pos _).le
          _ = a m * (M * 2 ^ β) := by ring
      simp only [leftTerm, hm, ↓reduceIte]
      have hnonneg : 0 ≤ (n : ℝ) ^ β * a m * b (n - m) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ha_pos _).le)
          (hb_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hmain
    · simp [leftTerm, hm]
      exact mul_nonneg (ha_pos _).le (mul_nonneg hM0 (Real.rpow_nonneg (by norm_num) _))
  have htan := tendsto_tsum_of_dominated_convergence
    (ha_sum.mul_right (M * 2 ^ β)) hpoint (Filter.Eventually.of_forall hbound)
  simpa only [tsum_mul_right] using htan

/-- The complementary half uses a strict cutoff; this avoids duplicating the central term. -/
private def rightTerm (β : ℝ) (a b : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if m < (n + 1) / 2 then (n : ℝ) ^ β * a m * b (n - m) else 0

/-- Tannery's theorem also applies to the complementary strict half. -/
private lemma tendsto_tsum_rightTerm {β C D : ℝ} (hβ : 1 < β) {a b : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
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
              (mul_le_mul_of_nonneg_right hpow (hb_pos _).le) (ha_pos _).le
          _ = a m * (2 ^ β * (((n - m : ℕ) : ℝ) ^ β * b (n - m))) := by ring
          _ ≤ a m * (2 ^ β * M) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hM _) (Real.rpow_nonneg (by norm_num) _))
              (ha_pos _).le
          _ = a m * (M * 2 ^ β) := by ring
      simp only [rightTerm, hm, ↓reduceIte]
      have hnonneg : 0 ≤ (n : ℝ) ^ β * a m * b (n - m) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ha_pos _).le)
          (hb_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hmain
    · simp [rightTerm, hm]
      exact mul_nonneg (ha_pos _).le (mul_nonneg hM0 (Real.rpow_nonneg (by norm_num) _))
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
    (ha_pos : ∀ n, 0 < a n) (hb_pos : ∀ n, 0 < b n)
    (ha : IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β)))
    (hb : IsEquivalent atTop b (fun n : ℕ => D * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β *
      ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) atTop
      (𝓝 (C * ∑' m : ℕ, b m + D * ∑' m : ℕ, a m)) := by
  have h₁ := tendsto_tsum_leftTerm hβ ha_pos hb_pos ha hb
  have h₂ := tendsto_tsum_rightTerm hβ hb_pos ha_pos hb ha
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

/-- Positivity propagates from a positive sequence to its power-law constant. -/
private lemma constant_pos {β C : ℝ} {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha : IsEquivalent atTop a (fun n : ℕ => C * (n : ℝ) ^ (-β))) : 0 < C := by
  have hevent := ha.symm.eventually_pos (Filter.Eventually.of_forall ha_pos)
  obtain ⟨n, hpos, hn⟩ := (hevent.and (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact pos_of_mul_pos_left hpos (Real.rpow_nonneg hn'.le _)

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
    (hpos : ∀ i n, 0 < A i n)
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
      have hSpos (i : Fin (k + 2)) : 0 < ∑' m : ℕ, A i m :=
        (hsum i).tsum_pos (fun m => (hpos i m).le) 0 (hpos i 0)
      have hCpos (i : Fin (k + 2)) : 0 < C i := constant_pos (hpos i) (hasymp i)
      let B : ℕ → ℝ := convolution (fun i : Fin (k + 1) => A i.succ)
      let D : ℝ := ∑ i : Fin (k + 1), C i.succ *
        ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j.succ m
      have hi := ihk1 (fun i : Fin (k + 1) => A i.succ) (fun i => C i.succ)
        (fun i n => hpos i.succ n) (fun i => hasymp i.succ)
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
      have hBpos : ∀ n, 0 < B n := by
        intro n
        dsimp only [B, convolution]
        apply Finset.sum_pos
        · intro x _hx
          exact Finset.prod_pos fun i _hi => hpos i.succ _
        · let x : Fin (k + 1) → ℕ := fun j => if j = 0 then n else 0
          refine ⟨x, ?_⟩
          simp [x]
      have hlim := tendsto_two hβ (hpos 0) hBpos (hasymp 0) hBasymp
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

/-- Proof of Lemma 3.5 (`PercolationLooptrees.lemma_3_5`). -/
theorem lemma_3_5_aux (k : ℕ) {β : ℝ} (hβ : 1 < β) (A : Fin k → ℕ → ℝ) (C : Fin k → ℝ)
    (hpos : ∀ i n, 0 < A i n)
    (hasymp : ∀ i, IsEquivalent atTop (A i) (fun n : ℕ => C i * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β *
      ∑ x ∈ Finset.piAntidiag Finset.univ n, ∏ i, A i (x i)) atTop
      (𝓝 (∑ i, C i * ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j m)) :=
  (limit_and_tsum_convolution k hβ A C hpos hasymp).1

end PercolationLooptrees.Proofs.Lemma3_5
