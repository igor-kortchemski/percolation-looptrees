module

public import PercolationLooptrees.Defs.Appendix
public import BGW.StableTrees.Scalar.AbstractLocalLimit
public import BGW.StableTrees.Attraction.CanonicalAttraction
public import BGW.StableTrees.Attraction.LaplaceExpansion
public import BGW.StableTrees.Attraction.QuantileInversion
public import BGW.StableTrees.Attraction.TransformConvergence
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxInversion
public import BGW.Probability.BridgeConvergence.TiltedA2
public import Looptrees.Proofs.Corollary1_3AuxTail
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Helpers for Theorem 6.4

Auxiliary lemmas for the proof of `PercolationLooptrees.theorem_6_4`.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees MeasureTheory Filter Topology Asymptotics
open BGW.StableTrees BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open BGW.Probability.BridgeConvergence BGW.Analysis.RegularVariation
open BGW.Probability
open scoped ENNReal BigOperators

namespace PercolationLooptrees.Proofs.Theorem6_4

private theorem hasSum_ennreal_ofReal {f : ℕ → ℝ} {x : ℝ}
    (hf : ∀ k, 0 ≤ f k) (h : HasSum f x) :
    HasSum (fun k => ENNReal.ofReal (f k)) (ENNReal.ofReal x) := by
  apply ENNReal.summable.hasSum_iff.mpr
  rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]

/-- The probability mass function attached to a real probability law on `ℕ`. -/
private noncomputable def pmf (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1) :
    PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (ρ k), by simpa using hasSum_ennreal_ofReal hρ0 hρ1⟩

private theorem pmf_apply_toReal {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (k : ℕ) : ((pmf ρ hρ0 hρ1 k).toReal) = ρ k := by
  change (ENNReal.ofReal (ρ k)).toReal = ρ k
  exact ENNReal.toReal_ofReal (hρ0 k)

private theorem summable_firstMoment {α C : ℝ} (hα1 : 1 < α) (ρ : ℕ → ℝ)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    Summable (fun k : ℕ => (k : ℝ) * ρ k) := by
  have he : IsEquivalent atTop (fun k : ℕ => (k : ℝ) * ρ k)
      (fun k : ℕ => C * (k : ℝ) ^ (-α)) := by
    apply ((IsEquivalent.refl (l := atTop) (u := fun k : ℕ => (k : ℝ))).mul htail).congr_right
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Pi.mul_apply]
    rw [show (-α) = 1 + (-1 - α) by ring, Real.rpow_add hk', Real.rpow_one]
    ring
  apply summable_of_isEquivalent_nat _ he
  exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left C

private theorem integrable_stepIntegerMeasure {α C : ℝ} (hα1 : 1 < α) (ρ : ℕ → ℝ)
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    Integrable (fun z : ℤ => (z : ℝ))
      (stepIntegerMeasure (pmf ρ hρ0 hρ1)) := by
  have hs := summable_firstMoment hα1 ρ htail
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  simp only [Function.comp_def, Int.cast_natCast]
  rw [← Measure.sum_smul_dirac (pmf ρ hρ0 hρ1).toMeasure]
  have hi := (integrable_sum_dirac (f := fun k : ℕ => (k : ℝ)) (x := fun k : ℕ => k)
    (c := fun k => pmf ρ hρ0 hρ1 k) (fun k => PMF.apply_ne_top _ k) ?_)
  · simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hi
  · simpa only [Real.norm_natCast, pmf_apply_toReal hρ0 hρ1, mul_comm] using hs

private theorem mean_stepIntegerMeasure {α C : ℝ} (hα1 : 1 < α) (ρ : ℕ → ℝ)
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    mean (stepIntegerMeasure (pmf ρ hρ0 hρ1)) = ∑' j : ℕ, (j : ℝ) * ρ j := by
  have hs : Summable (fun k : ℕ => (k : ℝ) * ((pmf ρ hρ0 hρ1 k).toReal)) := by
    simpa only [pmf_apply_toReal hρ0 hρ1] using summable_firstMoment hα1 ρ htail
  rw [stepIntegerMeasure, ← stepMean_eq_randomWalkMean_of_summable _ hs, stepMean]
  exact tsum_congr fun k => by rw [pmf_apply_toReal hρ0 hρ1]

private theorem stepIntegerMeasure_neg_one (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ1 : HasSum ρ 1) :
    stepIntegerMeasure (pmf ρ hρ0 hρ1) {z : ℤ | z < -1} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  have he : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < -1} = ∅ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [he, measure_empty]

/-- Sums preserve asymptotic equivalence in their tails. -/
private theorem isEquivalent_tsum_tail {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hg0 : ∀ k, 0 ≤ g k) (hfg : IsEquivalent atTop f g) :
    IsEquivalent atTop (fun k => ∑' j, f (j + k)) (fun k => ∑' j, g (j + k)) := by
  change (fun k => (∑' j, f (j + k)) - ∑' j, g (j + k)) =o[atTop]
    (fun k => ∑' j, g (j + k))
  apply isLittleO_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (isLittleO_iff.1 hfg.isLittleO hε)
  filter_upwards [eventually_ge_atTop N] with k hk

  have hfk : Summable (fun j => f (j + k)) := (summable_nat_add_iff k).2 hf
  have hgk : Summable (fun j => g (j + k)) := (summable_nat_add_iff k).2 hg
  have hdk : Summable (fun j => f (j + k) - g (j + k)) := hfk.sub hgk
  have hdiff : (∑' j, f (j + k)) - ∑' j, g (j + k) =
      ∑' j, (f (j + k) - g (j + k)) := (hfk.tsum_sub hgk).symm
  have hbound (j : ℕ) : ‖f (j + k) - g (j + k)‖ ≤ ε * g (j + k) := by
    have hjk : N ≤ j + k := hk.trans (Nat.le_add_left k j)
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg0 (j + k))] using hN (j + k) hjk
  rw [hdiff]
  calc
    ‖∑' j, (f (j + k) - g (j + k))‖ ≤ ∑' j, ‖f (j + k) - g (j + k)‖ :=
      norm_tsum_le_tsum_norm hdk.norm
    _ ≤ ∑' j, ε * g (j + k) := hdk.norm.tsum_le_tsum hbound (hgk.mul_left ε)
    _ = ε * ∑' j, g (j + k) := tsum_mul_left
    _ = ε * ‖∑' j, g (j + k)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun j => hg0 (j + k))]


private theorem rpow_neg_sub_rpow_neg_le_left {y s : ℝ} (hy : 0 < y) (hs : 1 ≤ s) :
    y ^ (-s) - (y + 1) ^ (-s) ≤ s * y ^ (-s - 1) := by
  set z := y + 1
  have hz : 0 < z := by dsimp [z]; linarith
  set w := y / z with hwdef
  have hw : 0 < w := div_pos hy hz
  have hw1 : w < 1 := by rw [hwdef, div_lt_one hz]; dsimp [z]; linarith
  have hyw : y = z * w := by rw [hwdef]; field_simp
  have hb : 1 + s * (w - 1) ≤ w ^ s := by
    simpa only [add_sub_cancel] using
      (one_add_mul_self_le_rpow_one_add (s := w - 1) (p := s) (by linarith) hs)
  have hwy : w ^ (-s) * w ^ s = 1 := by
    rw [← Real.rpow_add hw, neg_add_cancel, Real.rpow_zero]
  rw [hyw]
  simp only [Real.mul_rpow hz.le hw.le, Real.rpow_sub_one hz.ne', Real.rpow_sub_one hw.ne']
  have hnonneg : 0 ≤ z ^ (-s) * w ^ (-s) := by positivity
  calc
    z ^ (-s) * w ^ (-s) - z ^ (-s) = z ^ (-s) * w ^ (-s) * (1 - w ^ s) := by
      field_simp
      nlinarith
    _ ≤ z ^ (-s) * w ^ (-s) * (s * (1 - w)) := by
      apply mul_le_mul_of_nonneg_left _ hnonneg
      linarith
    _ ≤ s * (z ^ (-s) / z * (w ^ (-s) / w)) := by
      have hzws : 0 < z * w := mul_pos hz hw
      have heq : z * w * (1 - w) = w := by
        rw [hwdef]
        field_simp
        dsimp [z]
        ring
      rw [show s * (z ^ (-s) / z * (w ^ (-s) / w)) =
          (z ^ (-s) * w ^ (-s)) * (s / (z * w)) by field_simp]
      apply mul_le_mul_of_nonneg_left _ hnonneg
      rw [le_div_iff₀ hzws]
      nlinarith [hw1.le]

private theorem sum_Ioc_pred_rpow_neg_ge {s : ℝ} (hs : 1 ≤ s) {m : ℕ} (hm : 1 ≤ m)
    (N : ℕ) (hNm : m ≤ N) :
    ((m : ℝ) ^ (-s) - (N + 1 : ℕ) ^ (-s)) / s ≤
      ∑ q ∈ Finset.Ioc (m - 1) N, (q : ℝ) ^ (-s - 1) := by
  have key : ∀ N, m ≤ N →
      ((m : ℝ) ^ (-s) - (N + 1 : ℕ) ^ (-s)) / s ≤
        ∑ q ∈ Finset.Ioc (m - 1) N, (q : ℝ) ^ (-s - 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
        have h := rpow_neg_sub_rpow_neg_le_left hm0 hs
        have ht : ((m : ℝ) ^ (-s) - (m + 1 : ℕ) ^ (-s)) / s ≤
            (m : ℝ) ^ (-s - 1) := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < s)]
          push_cast
          simpa [mul_comm] using h
        have hset : Finset.Ioc (m - 1) m = {m} := by
          ext q
          simp only [Finset.mem_Ioc, Finset.mem_singleton]
          omega
        simpa [hset] using ht
    | succ N hmN ih =>
        rw [Finset.sum_Ioc_succ_top (by omega : m - 1 ≤ N)]
        have hN0 : (0 : ℝ) < N + 1 := by positivity
        have h := rpow_neg_sub_rpow_neg_le_left hN0 (s := s) hs
        have ht : ((N + 1 : ℕ) ^ (-s) - (N + 1 + 1 : ℕ) ^ (-s)) / s ≤
            (N + 1 : ℕ) ^ (-s - 1) := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < s)]
          push_cast
          simpa [mul_comm] using h
        calc
          ((m : ℝ) ^ (-s) - (N + 1 + 1 : ℕ) ^ (-s)) / s =
              ((m : ℝ) ^ (-s) - (N + 1 : ℕ) ^ (-s)) / s +
                ((N + 1 : ℕ) ^ (-s) - (N + 1 + 1 : ℕ) ^ (-s)) / s := by push_cast; ring
          _ ≤ (∑ q ∈ Finset.Ioc (m - 1) N, (q : ℝ) ^ (-s - 1)) +
                (N + 1 : ℕ) ^ (-s - 1) := add_le_add ih ht
  exact key N hNm


private theorem summable_shift_rpow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Summable (fun j : ℕ => ((j + k : ℕ) : ℝ) ^ (-1 - α)) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (-1 - α)
  change Summable (fun j => f (j + k))
  exact (summable_nat_add_iff k).2 (Real.summable_nat_rpow.mpr (by linarith))

private theorem tail_rpow_lower {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-α) / α ≤ ∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-1 - α) := by
  let f : ℕ → ℝ := fun N => ((k : ℝ) ^ (-α) - (k + N + 1 : ℕ) ^ (-α)) / α
  let g : ℕ → ℝ := fun N => ∑ j ∈ Finset.range (N + 1), ((j + k : ℕ) : ℝ) ^ (-1 - α)
  have hf : Tendsto f atTop (𝓝 ((k : ℝ) ^ (-α) / α)) := by
    have ht : Tendsto (fun N : ℕ => ((k + N + 1 : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using
        (tendsto_atTop_add_const_left atTop ((k : ℝ) + 1) tendsto_natCast_atTop_atTop)
    have hz := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < α)).comp ht
    have hh : Tendsto (fun N : ℕ => ((k : ℝ) ^ (-α) - ((k + N + 1 : ℕ) : ℝ) ^ (-α)) / α)
        atTop (𝓝 (((k : ℝ) ^ (-α) - 0) / α)) :=
      ((tendsto_const_nhds (x := (k : ℝ) ^ (-α))).sub hz).div_const α
    simpa only [f, sub_zero, Function.comp_def] using hh
  have hg : Tendsto g atTop (𝓝 (∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-1 - α))) := by
    simpa only [g, Function.comp_def] using ((summable_shift_rpow (by linarith : (0 : ℝ) < α) k).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1))
  apply le_of_tendsto_of_tendsto hf hg
  filter_upwards [] with N
  have hb := sum_Ioc_pred_rpow_neg_ge (by linarith : (1 : ℝ) ≤ α) hk (k + N) (by omega)
  have hset : Finset.Ioc (k - 1) (k + N) = Finset.Ico k (k + N + 1) := by
    ext q
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range] at hb
  have hexp : -α - 1 = -1 - α := by ring
  simp only [hexp] at hb
  dsimp only [f, g]
  rw [show k + N + 1 - k = N + 1 by omega] at hb
  convert hb using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_comm j k]

private theorem tail_shift_succ_rpow_upper {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    (∑' j : ℕ, ((j + (k + 1) : ℕ) : ℝ) ^ (-1 - α)) ≤ (k : ℝ) ^ (-α) / α := by
  apply Real.tsum_le_of_sum_range_le
  · intro j
    positivity
  · intro N
    have hb := sum_Ioc_rpow_neg_le hα hk (k + N)
    have hset : Finset.Ioc k (k + N) = Finset.Ico (k + 1) (k + N + 1) := by
      ext q
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range] at hb
    have hexp : -α - 1 = -1 - α := by ring
    simp only [hexp] at hb
    rw [show k + N + 1 - (k + 1) = N by omega] at hb
    convert hb using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_comm j (k + 1)]

private theorem tail_rpow_isEquivalent {α : ℝ} (hα : 1 < α) :
    IsEquivalent atTop (fun k : ℕ => ∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-1 - α))
      (fun k : ℕ => (1 / α) * (k : ℝ) ^ (-α)) := by
  have hnz : ∀ᶠ k : ℕ in atTop, (1 / α) * (k : ℝ) ^ (-α) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    positivity
  apply (isEquivalent_iff_tendsto_one hnz).2
  have hb : ∀ᶠ k : ℕ in atTop,
      1 ≤ (∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-1 - α)) / ((1 / α) * (k : ℝ) ^ (-α)) ∧
      (∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-1 - α)) / ((1 / α) * (k : ℝ) ^ (-α)) ≤
        1 + α * (k : ℝ) ^ (-1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hlo := tail_rpow_lower hα hk
    have hup := tail_shift_succ_rpow_upper (by linarith : (0 : ℝ) < α) hk
    have hs : Summable (fun j : ℕ => ((j + k : ℕ) : ℝ) ^ (-1 - α)) :=
      summable_shift_rpow (by linarith) k
    have hsucc : (∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-1 - α)) =
        (k : ℝ) ^ (-1 - α) + ∑' j : ℕ, ((j + (k + 1) : ℕ) : ℝ) ^ (-1 - α) := by
      simpa only [zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hs.tsum_eq_zero_add
    have hden : 0 < (1 / α) * (k : ℝ) ^ (-α) := by positivity
    constructor
    · rw [le_div_iff₀ hden]
      have he : (1 / α) * (k : ℝ) ^ (-α) = (k : ℝ) ^ (-α) / α := by ring
      rw [he]
      simpa only [one_mul] using hlo
    · rw [div_le_iff₀ hden, hsucc]
      have hterm : (k : ℝ) ^ (-1 - α) = α * (k : ℝ) ^ (-1 : ℝ) *
          ((1 / α) * (k : ℝ) ^ (-α)) := by
        rw [show (-1 - α) = -1 + -α by ring, Real.rpow_add hk0]
        field_simp

      rw [hterm]
      have he : (1 + α * (k : ℝ) ^ (-1 : ℝ)) * ((1 / α) * (k : ℝ) ^ (-α)) =
          α * (k : ℝ) ^ (-1 : ℝ) * ((1 / α) * (k : ℝ) ^ (-α)) +
            (1 / α) * (k : ℝ) ^ (-α) := by ring
      rw [he]
      exact add_le_add le_rfl (by convert hup using 1; ring)
  have hz : Tendsto (fun k : ℕ => (k : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => 1 + α * (k : ℝ) ^ (-1 : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hz.const_mul α)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)


private theorem tail_isEquivalent {α C : ℝ} (hα : 1 < α) (hC : 0 < C)
    (ρ : ℕ → ℝ) (_hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    IsEquivalent atTop (fun k : ℕ => ∑' j : ℕ, ρ (j + k))
      (fun k : ℕ => (C / α) * (k : ℝ) ^ (-α)) := by
  have hg : Summable (fun k : ℕ => C * (k : ℝ) ^ (-1 - α)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  have h := isEquivalent_tsum_tail hρ1.summable hg (fun k => mul_nonneg hC.le (by positivity)) htail
  have hbase := (IsEquivalent.refl (l := atTop) (u := fun _ : ℕ => C)).mul
    (tail_rpow_isEquivalent hα)
  have he : IsEquivalent atTop (fun k : ℕ => ∑' j : ℕ, C * ((j + k : ℕ) : ℝ) ^ (-1 - α))
      (fun k : ℕ => C * ((1 / α) * (k : ℝ) ^ (-α))) := by
    apply hbase.congr_left
    filter_upwards [] with k
    change C * (∑' j : ℕ, ((j + k : ℕ) : ℝ) ^ (-1 - α)) = _
    rw [tsum_mul_left]
  exact (h.trans he).congr_right (Eventually.of_forall fun k => by ring)

private theorem pmf_tail_eq_tsum {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (k : ℕ) :
    ((pmf ρ hρ0 hρ1).toMeasure (Set.Ici k)).toReal = ∑' j : ℕ, ρ (j + k) := by
  rw [PMF.toMeasure_apply_eq_tsum]
  have hfin (j : ℕ) : ((Set.Ici k).indicator (pmf ρ hρ0 hρ1) j) ≠ ∞ := by
    by_cases hj : j ∈ Set.Ici k
    · simpa [Set.indicator_of_mem hj] using PMF.apply_ne_top (pmf ρ hρ0 hρ1) j
    · simp [Set.indicator_of_notMem hj]
  rw [ENNReal.tsum_toReal_eq hfin]
  have hset : Set.Ici k = {j : ℕ | j ∉ Finset.range k} := by
    ext j
    simp only [Set.mem_Ici, Set.mem_ofPred_eq, Finset.mem_range, not_lt]
  rw [hset]
  have hind : (fun a => ({j : ℕ | j ∉ Finset.range k}.indicator (pmf ρ hρ0 hρ1) a).toReal) =
      {j : ℕ | j ∉ Finset.range k}.indicator (fun a => (pmf ρ hρ0 hρ1 a).toReal) := by
    funext a
    by_cases ha : k ≤ a <;> simp [ha]
  rw [hind, ← tsum_subtype]
  have he := (notMemRangeEquiv k).symm.tsum_eq
    (fun x : {j : ℕ | j ∉ Finset.range k} => (pmf ρ hρ0 hρ1 x).toReal)
  change (∑' b : {n : ℕ // n ∉ Finset.range k}, ((pmf ρ hρ0 hρ1) b).toReal) = _
  rw [← he]
  apply tsum_congr
  intro j
  simp only [coe_notMemRangeEquiv_symm, Set.mem_ofPred_eq,
    pmf_apply_toReal hρ0 hρ1]

private theorem pmf_tail_isEquivalent {α C : ℝ} (hα : 1 < α) (hC : 0 < C)
    (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    IsEquivalent atTop (fun k : ℕ => ((pmf ρ hρ0 hρ1).toMeasure (Set.Ici k)).toReal)
      (fun k : ℕ => (C / α) * (k : ℝ) ^ (-α)) := by
  exact (tail_isEquivalent hα hC ρ hρ0 hρ1 htail).congr_left
    (Eventually.of_forall fun k => (pmf_tail_eq_tsum hρ0 hρ1 k).symm)

private theorem stepIntegerMeasure_tail_eq (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ1 : HasSum ρ 1) {x : ℝ} (hx : 0 ≤ x) :
    (stepIntegerMeasure (pmf ρ hρ0 hρ1)).real {z : ℤ | x < (z : ℝ)} =
      ((pmf ρ hρ0 hρ1).toMeasure (Set.Ici (⌊x⌋₊ + 1))).toReal := by
  rw [measureReal_def, stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete)]
  congr 2
  ext k
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici]
  push_cast
  constructor
  · intro h
    have h1 := Nat.floor_le hx
    have hk : ((⌊x⌋₊ : ℝ) < k) := by linarith
    have hk' : ⌊x⌋₊ < k := by exact_mod_cast hk
    omega
  · intro h
    have h1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h
    push_cast at h2
    linarith

private theorem tendsto_stepInteger_tail_div {α C : ℝ} (hα : 1 < α) (hC : 0 < C)
    (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    Tendsto (fun x : ℝ => (stepIntegerMeasure (pmf ρ hρ0 hρ1)).real {z : ℤ | x < (z : ℝ)} /
      ((C / α) * x ^ (-α))) atTop (𝓝 1) := by
  have ht := pmf_tail_isEquivalent hα hC ρ hρ0 hρ1 htail
  have hnz : ∀ᶠ k : ℕ in atTop, (C / α) * (k : ℝ) ^ (-α) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have h1 : Tendsto (fun k : ℕ => ((pmf ρ hρ0 hρ1).toMeasure (Set.Ici k)).toReal /
      ((C / α) * (k : ℝ) ^ (-α))) atTop (𝓝 1) := (isEquivalent_iff_tendsto_one hnz).mp ht
  let q : ℝ → ℕ := fun x => ⌊x⌋₊ + 1
  have hq : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_add_right _ _) tendsto_nat_floor_atTop
  have h2 := h1.comp hq
  have h3 : Tendsto (fun x : ℝ => ((q x : ℝ) / x)) atTop (𝓝 1) := by
    have hf := tendsto_nat_floor_div_atTop (R := ℝ)
    have h2x : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hx := hf.add h2x
    rw [add_zero] at hx
    refine hx.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [q, Nat.cast_add, Nat.cast_one]
    field_simp
  have h4 : Tendsto (fun x : ℝ => ((q x : ℝ) / x) ^ (-α)) atTop (𝓝 1) := by
    have hx := h3.rpow_const (p := -α) (Or.inl one_ne_zero)
    simpa using hx
  have h5 := h2.mul h4
  rw [one_mul] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply]
  rw [stepIntegerMeasure_tail_eq ρ hρ0 hρ1 hx.le]
  have hqx : (0 : ℝ) < q x := by positivity
  rw [Real.div_rpow hqx.le hx.le]
  have h1' : (0 : ℝ) < (q x : ℝ) ^ (-α) := Real.rpow_pos_of_pos hqx _
  have h2' : (0 : ℝ) < x ^ (-α) := Real.rpow_pos_of_pos hx _
  field_simp
  rfl

private theorem isRegVaryAtTop_stepInteger_tail {α C : ℝ} (hα : 1 < α) (hC : 0 < C)
    (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    IsRegVaryAtTop (fun x : ℝ => (stepIntegerMeasure (pmf ρ hρ0 hρ1)).real
      {z : ℤ | x < (z : ℝ)}) (-α) := by
  intro l hl
  have h := tendsto_stepInteger_tail_div hα hC ρ hρ0 hρ1 htail
  have h1 := h.comp (tendsto_id.const_mul_atTop hl)
  have h2 := (h1.div h (by norm_num)).const_mul (l ^ (-α))
  rw [div_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_gt_nhds one_pos)] with x hx hx1
  simp only [Pi.div_apply, Function.comp_apply, id]
  rw [Real.mul_rpow hl.le hx.le]
  have h1' : (0 : ℝ) < x ^ (-α) := Real.rpow_pos_of_pos hx _
  have h2' : (0 : ℝ) < l ^ (-α) := Real.rpow_pos_of_pos hl _
  have h0 : (stepIntegerMeasure (pmf ρ hρ0 hρ1)).real {z : ℤ | x < z} ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hx1
    exact lt_irrefl _ hx1
  field_simp

private theorem norming_ratio_stepInteger {α C : ℝ} (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C)
    (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    Tendsto (fun n : ℕ => norming (stepIntegerMeasure (pmf ρ hρ0 hρ1)) α n /
      ((C / α) * |Real.Gamma (1 - α)| * n) ^ (1 / α)) atTop (𝓝 1) := by
  let μ := pmf ρ hρ0 hρ1
  let ν := stepIntegerMeasure μ
  let _ : IsProbabilityMeasure ν := by dsimp [ν, μ]; unfold stepIntegerMeasure; infer_instance
  have hT := isRegVaryAtTop_stepInteger_tail hα hC ρ hρ0 hρ1 htail
  have hα0 : 0 < α := by linarith
  have hQ := QuantileInversion.tailQuantile_tendsto_atTop hα0 hT
  have hnT := QuantileInversion.tailQuantile_mul_tail hα0 hT
  have hratio := (tendsto_stepInteger_tail_div hα hC ρ hρ0 hρ1 htail).comp hQ
  set Q := tailQuantile ν with hQdef
  set f := fun x : ℝ => ν.real {z : ℤ | x < z} with hf
  have hX : Tendsto (fun n : ℕ => (n : ℝ) * (C / α) * Q n ^ (-α)) atTop (𝓝 1) := by
    have hx := hnT.div hratio one_ne_zero
    rw [div_one] at hx
    refine hx.congr' ?_
    filter_upwards [hratio.eventually (eventually_gt_nhds one_pos),
      hQ.eventually (eventually_gt_atTop 0)] with n hn hQn
    simp only [Function.comp_apply] at hn ⊢
    have h0 : f (Q n) ≠ 0 := by
      intro h0
      simp only [hf] at h0
      rw [h0, zero_div] at hn
      exact lt_irrefl _ hn
    have hp : (0 : ℝ) < Q n ^ (-α) := Real.rpow_pos_of_pos hQn _
    simp only [hf] at h0
    simp only [Pi.div_apply, Function.comp_apply]
    dsimp only [f, ν, μ] at h0
    field_simp [h0]
  have hY := hX.rpow_const (p := -(1 / α)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hY
  have hGneg := gamma_one_sub_neg hα hα2
  have hG : 0 < -Real.Gamma (1 - α) := by linarith
  refine hY.congr' ?_
  filter_upwards [hQ.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hQn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change ((n : ℝ) * (C / α) * Q n ^ (-α)) ^ (-(1 / α)) =
    norming ν α n / ((C / α) * |Real.Gamma (1 - α)| * n) ^ (1 / α)
  rw [LaplaceExpansion.norming_eq_tailNorming (stepIntegerMeasure_neg_one ρ hρ0 hρ1) hα hα2 hT,
    LaplaceExpansion.tailNorming, abs_of_neg hGneg]
  rw [show (C / α) * -Real.Gamma (1 - α) * n = -Real.Gamma (1 - α) * ((C / α) * n) by ring,
    Real.mul_rpow hG.le (by positivity)]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hQn.le _), ← Real.rpow_mul hQn.le,
    show -α * -(1 / α) = 1 by field_simp, Real.rpow_one]
  have h1' : (0 : ℝ) < (-Real.Gamma (1 - α)) ^ (1 / α) := Real.rpow_pos_of_pos hG _
  have h2' : (0 : ℝ) < ((C / α) * n) ^ (1 / α) := Real.rpow_pos_of_pos (by positivity) _
  field_simp
  rw [← hQdef, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) * C / α)]
  field_simp

private theorem isStableAttracted_of_ratio {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {θ m : ℝ} {a b : ℕ → ℝ} (h : IsStableAttracted ν θ m a)
    (hr : Tendsto (fun n => a n / b n) atTop (𝓝 1)) (hb : ∀ᶠ n in atTop, 0 < b n) :
    IsStableAttracted ν θ m b := by
  have ha : ∀ᶠ n in atTop, 0 < a n := by
    obtain ⟨N, hN⟩ := h.pos
    exact eventually_atTop.2 ⟨N, hN⟩
  let Q : ProbabilityMeasure ℝ := stableLaw θ
  have hlim : Tendsto (fun n => TransformConvergence.centeredScaledWalkProb ν m b n)
      atTop (𝓝 Q) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    have hs : Tendsto (fun n => t * (a n / b n)) atTop (𝓝 t) := by
      simpa using hr.const_mul t
    have hc := h.tendsto_centeredScaledWalk_charFun_moving hs
    rw [charFun_stableLaw h.alpha_mem]
    refine hc.congr' ?_
    filter_upwards [ha, hb] with n han hbn
    exact (TransformConvergence.centeredScaledWalk_charFun_change_scale ν m (b n) (a n) n
      hbn.ne' han.ne' t).symm
  refine ⟨h.alpha_mem, eventually_atTop.1 hb, (Q : Measure ℝ), inferInstance, ?_, ?_⟩
  · intro lam hlam
    exact integral_exp_neg_mul_stableLaw h.alpha_mem hlam.le
  · intro f
    have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f
    simpa [Q, TransformConvergence.centeredScaledWalkProb,
      TransformConvergence.centeredScaledWalk_eq_map] using hf

private noncomputable def explicitNorming (α C : ℝ) (n : ℕ) : ℝ :=
  (Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α)

private theorem gamma_neg_pos {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    0 < Real.Gamma (-α) := by
  have h := (negGamma_eq hα hα2).2.2
  have he := (negGamma_eq hα hα2).1
  have ha : 0 < α := by linarith
  have hp : 0 < α * Real.Gamma (-α) := he ▸ h
  exact pos_of_mul_pos_right hp ha.le

private theorem explicitNorming_eq (α C : ℝ) (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C) (n : ℕ) :
    ((C / α) * |Real.Gamma (1 - α)| * n) ^ (1 / α) = explicitNorming α C n := by
  have hG := abs_of_neg (gamma_one_sub_neg hα hα2)
  have he := (negGamma_eq hα hα2).1
  have hGp := gamma_neg_pos hα hα2
  have hCp : 0 < Real.Gamma (-α) * C := mul_pos hGp hC
  rw [explicitNorming, hG, show (C / α) * -Real.Gamma (1 - α) * n =
    (Real.Gamma (-α) * C) * n by rw [he]; field_simp]
  exact Real.mul_rpow hCp.le (Nat.cast_nonneg n)

private theorem isStableAttracted_explicit {α C : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC : 0 < C) (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    IsStableAttracted (stepIntegerMeasure (pmf ρ hρ0 hρ1)) α
      (mean (stepIntegerMeasure (pmf ρ hρ0 hρ1))) (explicitNorming α C) := by
  let ν := stepIntegerMeasure (pmf ρ hρ0 hρ1)
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; unfold stepIntegerMeasure; infer_instance
  have hT := isRegVaryAtTop_stepInteger_tail hα hC ρ hρ0 hρ1 htail
  have hint := integrable_stepIntegerMeasure hα ρ hρ0 hρ1 htail
  have hcan : IsStableAttracted ν α (mean ν) (norming ν α) :=
    CanonicalAttraction.isStableAttracted_of_regVary_tail (stepIntegerMeasure_neg_one ρ hρ0 hρ1) hint hα hα2 hT
  have hratio0 := norming_ratio_stepInteger hα hα2 hC ρ hρ0 hρ1 htail
  have hratio : Tendsto (fun n => norming ν α n / explicitNorming α C n) atTop (𝓝 1) := by
    refine hratio0.congr' ?_
    filter_upwards [] with n
    change norming ν α n / ((C / α) * |Real.Gamma (1 - α)| * n) ^ (1 / α) = _
    rw [explicitNorming_eq α C hα hα2 hC n]
  apply isStableAttracted_of_ratio hcan hratio
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (gamma_neg_pos hα hα2) hC) _)
    (Real.rpow_pos_of_pos hn0 _)

private theorem monotone_explicitNorming {α C : ℝ} (_hα : 1 < α) (hα2 : α < 2) (hC : 0 < C) :
    Monotone (explicitNorming α C) := by
  intro n m hnm
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (mul_pos (gamma_neg_pos _hα hα2) hC) _).le
  exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnm) (by positivity)

private theorem not_isLatticeLaw_stepInteger {α C : ℝ} (_hα : 1 < α) (hC : 0 < C)
    (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    ¬ IsLatticeLaw (stepIntegerMeasure (pmf ρ hρ0 hρ1)) := by
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < ρ k := htail.eventually_pos (by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpos
  rintro ⟨b, d, hd, hae⟩
  rw [stepIntegerMeasure, ae_map_iff (measurable_of_countable _).aemeasurable
    MeasurableSet.of_discrete] at hae
  have hpoint (j : ℕ) (hj : 0 < ρ j) : (d : ℤ) ∣ (j : ℤ) - b := by
    by_contra hnot
    have hnull : (pmf ρ hρ0 hρ1).toMeasure {j : ℕ | ¬(d : ℤ) ∣ (j : ℤ) - b} = 0 := ae_iff.mp hae
    have hs : {j} ⊆ {j : ℕ | ¬(d : ℤ) ∣ (j : ℤ) - b} := Set.singleton_subset_iff.mpr hnot
    have hz := measure_mono_null hs hnull
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)] at hz
    have hz' : ENNReal.ofReal (ρ j) = 0 := by
      change ENNReal.ofReal (ρ j) = 0 at hz
      exact hz
    have hle := ENNReal.ofReal_eq_zero.mp hz'
    linarith
  have h0 := hpoint N (hN N le_rfl)
  have h1 := hpoint (N + 1) (hN (N + 1) (by omega))
  have hdz : (d : ℤ) ∣ (1 : ℤ) := by
    have he : ((N + 1 : ℕ) : ℤ) - b - ((N : ℤ) - b) = 1 := by push_cast; ring
    rw [← he]
    exact dvd_sub h1 h0
  have hdn : d ∣ 1 := by exact_mod_cast hdz
  have := Nat.eq_one_of_dvd_one hdn
  omega

private theorem intWalkProb_succ (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) (z : ℤ) :
    intWalkProb ν (n + 1) z = ∑' x : ℤ, intWalkProb ν n x * ν.real {z - x} := by
  rw [intWalkProb, intWalk, measureReal_def, ← lintegral_indicator_one (measurableSet_singleton z),
    Measure.lintegral_conv (measurable_of_countable _)]
  have hi (x : ℤ) : (∫⁻ y : ℤ, ({z} : Set ℤ).indicator (1 : ℤ → ℝ≥0∞) (x + y) ∂ν) = ν {z - x} := by
    rw [← lintegral_indicator_one (measurableSet_singleton (z - x))]
    congr 1
    funext y
    by_cases h : x + y = z
    · have hy : y = z - x := by omega
      have hxm : x + y ∈ ({z} : Set ℤ) := by simpa using h
      have hym : y ∈ ({z - x} : Set ℤ) := by simpa using hy
      rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hym]
      rfl
    · have hy : y ≠ z - x := by omega
      have hxm : x + y ∉ ({z} : Set ℤ) := by simpa using h
      have hym : y ∉ ({z - x} : Set ℤ) := by simpa using hy
      rw [Set.indicator_of_notMem hxm, Set.indicator_of_notMem hym]
  simp_rw [hi]
  rw [lintegral_countable']
  have hfin (x : ℤ) : ν {z - x} * (intWalk ν n) {x} ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hfin]
  apply tsum_congr
  intro x
  rw [intWalkProb, measureReal_def, measureReal_def, ENNReal.toReal_mul]
  ring

private theorem summable_measureReal_atoms {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Countable Ω] (ν : Measure Ω) [IsFiniteMeasure ν] :
    Summable (fun x : Ω => ν.real {x}) := by
  have hi : Integrable (fun _ : Ω => (1 : ℝ)) ν := integrable_const _
  rw [← Measure.sum_smul_dirac ν] at hi
  have hs := hi.summable_of_dirac
  simpa only [measureReal_def, norm_one, mul_one] using hs

private theorem intWalk_stepIntegerMeasure_eq_map_sum (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ1 : HasSum ρ 1) (n : ℕ) :
    intWalk (stepIntegerMeasure (pmf ρ hρ0 hρ1)) n =
      Measure.map (fun x : Fin n → ℕ => ∑ i, (x i : ℤ))
        (Measure.pi fun _ : Fin n => (pmf ρ hρ0 hρ1).toMeasure) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure (pmf ρ hρ0 hρ1)) := by
    unfold stepIntegerMeasure
    infer_instance
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi fun _ : Fin n => (pmf ρ hρ0 hρ1).toMeasure) =
      Measure.pi (fun _ : Fin n => stepIntegerMeasure (pmf ρ hρ0 hρ1)) :=
    (measurePreserving_pi (fun _ : Fin n => (pmf ρ hρ0 hρ1).toMeasure)
      (fun _ : Fin n => stepIntegerMeasure (pmf ρ hρ0 hρ1))
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [← map_sum_pi_eq_intWalk, ← hpi, Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  rfl

private theorem intWalkProb_neg {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (n : ℕ) {z : ℤ} (hz : z < 0) :
    intWalkProb (stepIntegerMeasure (pmf ρ hρ0 hρ1)) n z = 0 := by
  rw [intWalkProb, intWalk_stepIntegerMeasure_eq_map_sum ρ hρ0 hρ1, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  have he : (fun (x : Fin n → ℕ) => ∑ i, (x i : ℤ)) ⁻¹' {z} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    have hn : 0 ≤ ∑ i, (x i : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    omega
  rw [he, measure_empty]
  rfl

private theorem stepIntegerMeasure_real_sub_cast {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ1 : HasSum ρ 1) (j k : ℕ) :
    (stepIntegerMeasure (pmf ρ hρ0 hρ1)).real {(k : ℤ) - (j : ℤ)} =
      if j ≤ k then ρ (k - j) else 0 := by
  by_cases hjk : j ≤ k
  · rw [ite_eq_left hjk, show (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) by omega,
      measureReal_def, stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
        (measurableSet_singleton ((k - j : ℕ) : ℤ))]
    have he : (fun a : ℕ => (a : ℤ)) ⁻¹' {((k - j : ℕ) : ℤ)} = {k - j} := by
      ext a
      simp
    rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pmf_apply_toReal hρ0 hρ1]
  · rw [ite_eq_right hjk, measureReal_def, stepIntegerMeasure, Measure.map_apply
      (measurable_of_countable _) (measurableSet_singleton ((k : ℤ) - (j : ℤ)))]
    have he : (fun a : ℕ => (a : ℤ)) ⁻¹' {((k : ℤ) - (j : ℤ))} = ∅ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [he, measure_empty]
    rfl

private theorem intWalkProb_eq_walkProb {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ1 : HasSum ρ 1) (n : ℕ) (k : ℕ) :
    intWalkProb (stepIntegerMeasure (pmf ρ hρ0 hρ1)) n (k : ℤ) = PercolationLooptrees.walkProb ρ n k := by
  let ν := stepIntegerMeasure (pmf ρ hρ0 hρ1)
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; unfold stepIntegerMeasure; infer_instance
  induction n generalizing k with
  | zero =>
      by_cases hk : k = 0 <;>
        simp [intWalkProb, intWalk, PercolationLooptrees.walkProb, hk]
  | succ n ih =>
      rw [intWalkProb_succ]
      let F : ℤ → ℝ := fun x => intWalkProb ν n x * ν.real {(k : ℤ) - x}
      change (∑' x : ℤ, F x) = _
      have hF0 (x : ℤ) : 0 ≤ F x := mul_nonneg measureReal_nonneg measureReal_nonneg
      have hFle (x : ℤ) : F x ≤ intWalkProb ν n x := mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
      have hF : Summable F := Summable.of_nonneg_of_le hF0 hFle
        (summable_measureReal_atoms (intWalk ν n))
      have hneg : (∑' x : ℕ+, F (-x)) = 0 := by
        have hz : ∀ x : ℕ+, F (-x) = 0 := by
          intro x
          have hx : (0 : ℤ) < x := by exact_mod_cast x.pos
          dsimp [F, ν]
          rw [intWalkProb_neg hρ0 hρ1 n (neg_neg_of_pos hx), zero_mul]
        simp only [hz, tsum_zero]
      rw [tsum_int_eq_zero_add_tsum_pnat hF, hneg, add_zero,
        tsum_pnat_eq_tsum_succ (f := fun j : ℕ => F (j : ℤ))]
      have hFnat : Summable (fun j : ℕ => F (j : ℤ)) := hF.comp_injective Int.ofNat_injective
      have hzsum : F (0 : ℤ) + (∑' j : ℕ, F ((j + 1 : ℕ) : ℤ)) =
          ∑' j : ℕ, F (j : ℤ) := by
        simpa using hFnat.tsum_eq_zero_add.symm
      rw [hzsum]
      have hF_cast (j : ℕ) : F (j : ℤ) = intWalkProb ν n j *
          (if j ≤ k then ρ (k - j) else 0) := by
        dsimp [F, ν]
        rw [stepIntegerMeasure_real_sub_cast hρ0 hρ1]
      simp_rw [hF_cast]
      rw [tsum_eq_sum (s := Finset.range (k + 1))]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [ite_eq_left (by simp only [Finset.mem_range] at hj; omega), ih j]
      · intro j hj
        simp only [Finset.mem_range, not_lt] at hj
        have hnot : ¬j ≤ k := by omega
        rw [ite_eq_right hnot, mul_zero]

/-- The centered, uniform local limit theorem in the project's convolution notation. -/
theorem main {α C : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hC : 0 < C) (ρ : ℕ → ℝ)
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |(Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α) *
          (if 0 ≤ k then PercolationLooptrees.walkProb ρ n k.toNat else 0) -
        PercolationLooptrees.p1 α ((k - n * ∑' j : ℕ, (j : ℝ) * ρ j) /
          ((Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α)))| ≤ ε := by
  intro ε hε
  let ν := stepIntegerMeasure (pmf ρ hρ0 hρ1)
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; unfold stepIntegerMeasure; infer_instance
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepIntegerMeasure hα1 ρ hρ0 hρ1 htail
  obtain ⟨N, hN⟩ := Scalar.AbstractLaw.llt_abstract ν hint
    (not_isLatticeLaw_stepInteger hα1 hC ρ hρ0 hρ1 htail)
    (monotone_explicitNorming hα1 hα2 hC)
    (isStableAttracted_explicit hα1 hα2 hC ρ hρ0 hρ1 htail) hε
  rw [mean_stepIntegerMeasure hα1 ρ hρ0 hρ1 htail] at hN
  refine eventually_atTop.2 ⟨N, fun n hn k => ?_⟩
  have hk := hN n hn k
  change |explicitNorming α C n *
      (if 0 ≤ k then PercolationLooptrees.walkProb ρ n k.toNat else 0) -
    Scalar.stableDensity α ((k - n * ∑' j : ℕ, (j : ℝ) * ρ j) / explicitNorming α C n)| ≤ ε
  by_cases hk0 : 0 ≤ k
  · have hb := intWalkProb_eq_walkProb hρ0 hρ1 n k.toNat
    rw [Int.toNat_of_nonneg hk0] at hb
    rw [hb] at hk
    simpa only [ite_eq_left hk0] using hk
  · rw [intWalkProb_neg hρ0 hρ1 n (by omega)] at hk
    simpa only [ite_eq_right hk0] using hk

end PercolationLooptrees.Proofs.Theorem6_4
