module

public import PercolationLooptrees.Defs.ScalingLimits
public import PercolationLooptrees.Proofs.ContinuousGhScale
public import PercolationLooptrees.Proofs.Shared.NuA
public import BGW.Looptrees.StableConvergence
public import BGW.Looptrees.Contracted
public import BGW.StableTrees.Attraction.CanonicalAttraction
public import BGW.StableTrees.Attraction.LaplaceExpansion
public import BGW.StableTrees.Attraction.QuantileInversion
public import BGW.StableTrees.Attraction.TransformConvergence
public import BGW.StableTrees.LeafConditioning.Coding.Norming
public import BGW.RandomMaps.ScoopLawAuxCore
public import Looptrees.Proofs.Corollary1_3AuxTail
public import Looptrees.Proofs.Corollary1_3
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Critical contracted-looptree convergence (helper of Theorem 1.2)

The explicit power-law norming is obtained from the stable attraction theorem.  The
`LoopPrime` approximation is then transported to the contracted looptree through the
height estimate.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open BGW.StableTrees BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open BGW.Probability.BridgeConvergence BGW.Analysis.RegularVariation
open BGW.Probability GromovHausdorff
open scoped ENNReal BigOperators BoundedContinuousFunction

namespace PercolationLooptrees.Proofs.Theorem12Critical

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

private theorem summable_pmf_toReal (μ : PMF ℕ) : Summable (fun k : ℕ => (μ k).toReal) :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem hasSum_pmf_toReal (μ : PMF ℕ) : HasSum (fun k : ℕ => (μ k).toReal) 1 := by
  have h := (summable_pmf_toReal μ).hasSum
  rwa [show (∑' k : ℕ, (μ k).toReal) = 1 by
    rw [← ENNReal.tsum_toReal_eq (fun k => μ.apply_ne_top k), PMF.tsum_coe,
      ENNReal.toReal_one]] at h

private theorem pmf_toReal_reconstruct (μ : PMF ℕ) :
    pmf (fun k : ℕ => (μ k).toReal) (fun _ => ENNReal.toReal_nonneg)
      (hasSum_pmf_toReal μ) = μ := by
  ext k
  exact ENNReal.ofReal_toReal (μ.apply_ne_top k)

private theorem offspring_tail_isEquivalent {α C : ℝ} (hα : 1 < α) (hC : 0 < C)
    (μ : PMF ℕ) (htail : IsEquivalent atTop (fun k : ℕ => (μ k).toReal)
      (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    IsEquivalent atTop (fun k : ℕ => (μ.toMeasure (Set.Ici k)).toReal)
      (fun k : ℕ => (C / α) * (k : ℝ) ^ (-α)) := by
  have h := pmf_tail_isEquivalent hα hC (fun k : ℕ => (μ k).toReal)
    (fun _ => ENNReal.toReal_nonneg) (hasSum_pmf_toReal μ) htail
  rwa [pmf_toReal_reconstruct μ] at h

private theorem critical_of_hasSum (μ : PMF ℕ)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1) : IsCritical μ := by
  apply (ENNReal.toReal_eq_one_iff _).mp
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (by simp) (μ.apply_ne_top k))]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hcrit.tsum_eq

private theorem nondegenerate_of_tail {α C : ℝ} (hC : 0 < C) (μ : PMF ℕ)
    (htail : IsEquivalent atTop (fun k : ℕ => (μ k).toReal)
      (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) : μ 1 ≠ 1 := by
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < (μ k).toReal := htail.eventually_pos (by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpos
  intro h1
  have hs := (PMF.apply_eq_one_iff μ 1).mp h1
  have hk : (μ (N + 2)).toReal = 0 := by
    have hn : μ (N + 2) = 0 := by
      by_contra hn
      have hmem : N + 2 ∈ μ.support := hn
      rw [hs] at hmem
      simp at hmem
    rw [hn]
    simp
  exact (ne_of_gt (hN (N + 2) (by omega))) hk

private theorem gamma_neg_pos {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    0 < Real.Gamma (-α) := by
  have h := (negGamma_eq hα hα2).2.2
  have he := (negGamma_eq hα hα2).1
  have ha : 0 < α := by linarith
  have hp : 0 < α * Real.Gamma (-α) := he ▸ h
  exact pos_of_mul_pos_right hp ha.le

/-- The norming shifted by one so that its value at `n + 1` is exactly proportional to
`max n 1 ^ (1 / α)`. -/
private noncomputable def treeNorming (α C : ℝ) (m : ℕ) : ℝ :=
  (Real.Gamma (-α) * C) ^ (1 / α) * ((max (m - 1) 1 : ℕ) : ℝ) ^ (1 / α)

private theorem explicitNorming_eq (α C : ℝ) (hα : 1 < α) (hα2 : α < 2)
    (hC : 0 < C) (n : ℕ) :
    ((C / α) * |Real.Gamma (1 - α)| * n) ^ (1 / α) =
      (Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α) := by
  have hG := abs_of_neg (gamma_one_sub_neg hα hα2)
  have he := (negGamma_eq hα hα2).1
  have hGp := gamma_neg_pos hα hα2
  have hCp : 0 < Real.Gamma (-α) * C := mul_pos hGp hC
  rw [hG, show (C / α) * -Real.Gamma (1 - α) * n =
    (Real.Gamma (-α) * C) * n by rw [he]; field_simp]
  exact Real.mul_rpow hCp.le (Nat.cast_nonneg n)

private theorem monotone_treeNorming {α C : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC : 0 < C) : Monotone (treeNorming α C) := by
  intro m n hmn
  apply mul_le_mul_of_nonneg_left _
    (Real.rpow_pos_of_pos (mul_pos (gamma_neg_pos hα hα2) hC) _).le
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
  exact_mod_cast max_le_max (Nat.sub_le_sub_right hmn 1) le_rfl

private theorem treeNorming_pos {α C : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC : 0 < C) (m : ℕ) : 0 < treeNorming α C m := by
  apply mul_pos (Real.rpow_pos_of_pos (mul_pos (gamma_neg_pos hα hα2) hC) _)
  apply Real.rpow_pos_of_pos
  exact_mod_cast (show 0 < max (m - 1) 1 by omega)

private theorem shiftedIndex_div_tendsto_one (α : ℝ) :
    Tendsto (fun m : ℕ => (((max (m - 1) 1 : ℕ) : ℝ) / (m : ℝ)) ^ (1 / α))
      atTop (𝓝 1) := by
  have hi : Tendsto (fun m : ℕ => ((max (m - 1) 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_sub 1
    simp only [one_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have he : max (m - 1) 1 = m - 1 := by omega
    rw [he, Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    field_simp
  simpa using hi.rpow_const (p := 1 / α) (Or.inl one_ne_zero)

private theorem treeNorming_ratio {α C : ℝ} (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C) :
    Tendsto (fun m : ℕ => treeNorming α C m /
      ((C / α) * |Real.Gamma (1 - α)| * m) ^ (1 / α)) atTop (𝓝 1) := by
  have hD : 0 < (Real.Gamma (-α) * C) ^ (1 / α) :=
    Real.rpow_pos_of_pos (mul_pos (gamma_neg_pos hα hα2) hC) _
  have h := shiftedIndex_div_tendsto_one α
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmax : (0 : ℝ) < (max (m - 1) 1 : ℕ) := by exact_mod_cast (by omega : 0 < max (m - 1) 1)
  rw [treeNorming, explicitNorming_eq α C hα hα2 hC, Real.div_rpow hmax.le hm'.le,
    mul_div_mul_left _ _ hD.ne']

private theorem isRealStableAttracted_treeNorming {α C : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC : 0 < C) (μ : PMF ℕ) (hcrit : IsCritical μ)
    (htail : IsEquivalent atTop (fun k : ℕ => (μ.toMeasure (Set.Ici k)).toReal)
      (fun k : ℕ => (C / α) * (k : ℝ) ^ (-α))) :
    IsRealStableAttracted (realOffspringStepLaw μ) α (treeNorming α C) := by
  have hca : 0 < C / α := div_pos hC (by linarith)
  have hcan := Looptrees.Proofs.Corollary1_3.isRealStableAttracted_norming_of_tail
    ⟨hα, hα2⟩ hca hcrit htail
  apply Looptrees.Proofs.Corollary1_3.isRealStableAttracted_of_ratio hcan
  · have h := (Looptrees.Proofs.Corollary1_3.norming_ratio ⟨hα, hα2⟩ hca htail).div
      (treeNorming_ratio hα hα2 hC) one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hden : 0 < ((C / α) * |Real.Gamma (1 - α)| * m) ^ (1 / α) :=
      Real.rpow_pos_of_pos (by
        have hG : 0 < |Real.Gamma (1 - α)| :=
          abs_pos.mpr (gamma_one_sub_neg hα hα2).ne
        positivity) _
    exact div_div_div_cancel_right₀ hden.ne' _ _
  · exact Eventually.of_forall (treeNorming_pos hα hα2 hC)

private theorem stableDomain_treeNorming {α C : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC : 0 < C) (μ : PMF ℕ) (hcrit : IsCritical μ) (hne : μ 1 ≠ 1)
    (htail : IsEquivalent atTop (fun k : ℕ => (μ.toMeasure (Set.Ici k)).toReal)
      (fun k : ℕ => (C / α) * (k : ℝ) ^ (-α))) :
    StableDomain μ α (treeNorming α C) := by
  have hreal := isRealStableAttracted_treeNorming hα hα2 hC μ hcrit htail
  have hatt := BGW.StableTrees.LeafConditioning.Coding.Norming.isStableAttracted_of_isRealStableAttracted
    hreal
  obtain ⟨X, hX, hL, hw⟩ := hatt.converges
  refine ⟨hcrit, hne, hatt.alpha_mem, monotone_treeNorming hα hα2 hC,
    fun n _ => treeNorming_pos hα hα2 hC n, X, hX, hL, fun f => ?_⟩
  simpa only [intWalk_stepLaw, mul_zero, sub_zero] using hw f

/-- The project's real-valued `ghScale` computes on any compact representative. -/
private theorem ghScale_toGHSpace (c : ℝ) (hc : 0 < c) (X : Type)
    [MetricSpace X] [CompactSpace X] [Nonempty X] :
    PercolationLooptrees.ghScale c (toGHSpace X) =
      toGHSpace (BGW.MetricMeasure.ScaledMetric ⟨c, hc⟩ X) := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (toGHSpace X).toGHSpace_rep
  simp only [PercolationLooptrees.ghScale, hc, ↓reduceDIte]
  exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
    ⟨BGW.MetricMeasure.ScaledMetric.isometryEquiv ⟨c, hc⟩ e⟩

private theorem dist_ghScale_toGHSpace_le (c : ℝ) (hc : 0 < c)
    (X Y : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    dist (PercolationLooptrees.ghScale c (toGHSpace X))
      (PercolationLooptrees.ghScale c (toGHSpace Y)) ≤ c * ghDist X Y := by
  rw [ghScale_toGHSpace c hc X, ghScale_toGHSpace c hc Y]
  change ghDist (BGW.MetricMeasure.ScaledMetric ⟨c, hc⟩ X)
    (BGW.MetricMeasure.ScaledMetric ⟨c, hc⟩ Y) ≤ c * ghDist X Y
  exact BGW.Looptrees.BrownianLooptreeGluing.ghDist_scaled_le (X := X) (Y := Y) ⟨c, hc⟩

private theorem scaledLoopPrimeGH_eq_ghScale (t : PlaneTree) (c : ℝ) (hc : 0 < c) :
    scaledLoopPrimeGH (t, ⟨1 / c, one_div_pos.mpr hc⟩) =
      PercolationLooptrees.ghScale c (toGHSpace (LoopPrimePoint t)) := by
  rw [ghScale_toGHSpace c hc]
  apply congrArg (fun d : Set.Ioi (0 : ℝ) =>
    toGHSpace (BGW.MetricMeasure.ScaledMetric d (LoopPrimePoint t)))
  apply Subtype.ext
  exact one_div_one_div c

private theorem dist_contracted_scaledLoopPrime_le (t : PlaneTree) (c : ℝ) (hc : 0 < c) :
    dist (PercolationLooptrees.ghScale c (BGW.RandomMaps.contractedGH t))
      (scaledLoopPrimeGH (t, ⟨1 / c, one_div_pos.mpr hc⟩)) ≤
        c * (2 * (t.treeHeight : ℝ)) := by
  rw [scaledLoopPrimeGH_eq_ghScale t c hc, BGW.RandomMaps.contractedGH_eq_toGHSpace]
  calc
    dist (PercolationLooptrees.ghScale c (toGHSpace (ContractedLoopPoint t)))
        (PercolationLooptrees.ghScale c (toGHSpace (LoopPrimePoint t)))
        ≤ c * ghDist (ContractedLoopPoint t) (LoopPrimePoint t) :=
      dist_ghScale_toGHSpace_le c hc _ _
    _ ≤ c * (2 * (t.treeHeight : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [GromovHausdorff.ghDist, dist_comm]
      exact ghDist_loopPrime_contracted_le t

/-- Scaling a positively normalized `LoopPrime` by another positive constant multiplies the
metric scales. -/
private theorem ghScale_scaledLoopPrimeGH (t : PlaneTree) (K b : Set.Ioi (0 : ℝ)) :
    PercolationLooptrees.ghScale (K : ℝ) (scaledLoopPrimeGH (t, b)) =
      toGHSpace (BGW.MetricMeasure.ScaledMetric
        ⟨(K : ℝ) * (1 / (b : ℝ)), mul_pos K.2 (one_div_pos.mpr b.2)⟩
        (LoopPrimePoint t)) := by
  rw [scaledLoopPrimeGH, ghScale_toGHSpace (K : ℝ) K.2,
    Looptrees.Proofs.Corollary1_3.toGHSpace_scaledMetric_mul]
  rfl

private theorem ghScale_scaledLoopPrimeGH_eq (t : PlaneTree) (K b s : Set.Ioi (0 : ℝ))
    (h : (K : ℝ) * (1 / (b : ℝ)) = 1 / (s : ℝ)) :
    PercolationLooptrees.ghScale (K : ℝ) (scaledLoopPrimeGH (t, b)) =
      scaledLoopPrimeGH (t, s) := by
  rw [ghScale_scaledLoopPrimeGH]
  apply congrArg (fun d : Set.Ioi (0 : ℝ) =>
    toGHSpace (BGW.MetricMeasure.ScaledMetric d (LoopPrimePoint t)))
  exact Subtype.ext h

private theorem treeNorming_succ {α C : ℝ} (n : ℕ) (hn : 1 ≤ n) :
    treeNorming α C (n + 1) =
      (Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α) := by
  simp only [treeNorming, Nat.add_sub_cancel, max_eq_left hn]

/-- Critical size-conditioned contracted looptrees, at tree level (Theorem 1.2). -/
theorem contractedLoop_stable_limit {α C : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hC : 0 < C)
    (ρ : PMF ℕ) (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (ρ k).toReal) 1)
    (htail : IsEquivalent atTop (fun k : ℕ => (ρ k).toReal)
      (fun k : ℕ => C * (k : ℝ) ^ (-1 - α)))
    (hadm : ∀ n : ℕ, BGW.LocallyFinite.bienaymeLaw ρ.toMeasure
      (BGW.LocallyFinite.sizeEvent (n + 1)) ≠ 0) :
    ConvergesInDistribution
      (fun n : ℕ => ((BGW.LocallyFinite.bienaymeLaw ρ.toMeasure)[|BGW.LocallyFinite.sizeEvent (n + 1)]).map
        (fun τ => ghScale ((n : ℝ) ^ (-(1 / α)))
          (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))))
      ((BGW.Looptrees.looptreeLaw α : Measure GHSpace).map
        (ghScale ((Real.Gamma (-α) * C) ^ (1 / α)))) := by
  let q : ℕ → ℕ := fun n => n + 1
  let B : ℕ → ℝ := treeNorming α C
  let D : ℝ := (Real.Gamma (-α) * C) ^ (1 / α)
  have hD : 0 < D := Real.rpow_pos_of_pos (mul_pos (gamma_neg_pos hα1 hα2) hC) _
  have hc : IsCritical ρ := critical_of_hasSum ρ hcrit
  have hne : ρ 1 ≠ 1 := nondegenerate_of_tail hC ρ htail
  have ht := offspring_tail_isEquivalent hα1 hC ρ htail
  have hB : StableDomain ρ α B := stableDomain_treeNorming hα1 hα2 hC ρ hc hne ht
  have hqtop : Tendsto q atTop atTop := tendsto_add_atTop_nat 1
  have hq : ∀ n, Admissible ρ (q n) := hadm
  let P : ℕ → ProbabilityMeasure LocallyFinite.Tree := fun n => DiscreteForest.exactTreeLaw ρ (q n)
  let b : ℕ → Set.Ioi (0 : ℝ) := fun n => ⟨B (q n), norming_pos_of_admissible hB (hq n)⟩
  let F : ℕ → LocallyFinite.Tree → GHSpace := fun n τ =>
    ghScale ((n : ℝ) ^ (-(1 / α)))
      (BGW.RandomMaps.contractedGH (finiteTreeOrLeaf τ))
  let G : ℕ → LocallyFinite.Tree → GHSpace := fun n τ =>
    scaledLoopPrimeGH (finiteTreeOrLeaf τ, posScaleOrOne ((n : ℝ) ^ (1 / α)))
  let L : ProbabilityMeasure GHSpace :=
    (looptreeLaw α).map (ghScale D)
  have hF (n : ℕ) : Measurable (F n) := by
    exact (ContinuousGhScale.continuous_ghScale_aux _).measurable.comp
      BGW.RandomMaps.measurable_contractedGH_finiteTreeOrLeaf
  have hG (n : ℕ) : Measurable (G n) := by
    exact measurable_scaledLoopGH_maps.1.comp
      (measurable_finiteTreeOrLeaf.prodMk measurable_const)
  have hbase : Tendsto (fun n => (P n).map (fun τ => scaledLoopPrimeGH
      (finiteTreeOrLeaf τ, b n))) atTop (𝓝 (looptreeLaw α)) := by
    simpa only [P, b, scaledLoopPrimeGH, reciprocalScale] using
      (tendsto_exactTree_loop_laws hB ⟨hα1, hα2⟩ hqtop hq).2
  have hlim : Tendsto (fun n => (P n).map (G n)) atTop (𝓝 L) := by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hbase
      (ContinuousGhScale.continuous_ghScale_aux D)
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hbmeas : Measurable (fun τ : LocallyFinite.Tree =>
        scaledLoopPrimeGH (finiteTreeOrLeaf τ, b n)) :=
      measurable_scaledLoopGH_maps.1.comp
        (measurable_finiteTreeOrLeaf.prodMk measurable_const)
    rw [Measure.map_map (ContinuousGhScale.continuous_ghScale_aux D).measurable hbmeas]
    apply Measure.map_congr
    filter_upwards [] with τ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hn0 _
    have hsc : (D : ℝ) * (1 / (b n : ℝ)) =
        1 / ((posScaleOrOne ((n : ℝ) ^ (1 / α)) : Set.Ioi (0 : ℝ)) : ℝ) := by
      rw [posScaleOrOne_coe_of_pos hs]
      change D * (1 / B (q n)) = 1 / (n : ℝ) ^ (1 / α)
      rw [show B (q n) = D * (n : ℝ) ^ (1 / α) by
        exact treeNorming_succ n hn]
      field_simp
    exact ghScale_scaledLoopPrimeGH_eq (finiteTreeOrLeaf τ) ⟨D, hD⟩ (b n)
      (posScaleOrOne ((n : ℝ) ^ (1 / α))) hsc
  have herr : ∀ ε > 0, Tendsto (fun n => (P n : Measure LocallyFinite.Tree).real
      {τ | ε < dist (F n τ) (G n τ)}) atTop (𝓝 0) := by
    intro ε hε
    have hδ : 0 < ε / (2 * D) := div_pos hε (by positivity)
    have hH := tendsto_exactTree_height_div_norming hB hα2 hqtop hq
      (ε / (2 * D)) hδ
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hH
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [P]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro τ hτ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hn0 _
    have hc : 0 < (n : ℝ) ^ (-(1 / α)) := Real.rpow_pos_of_pos hn0 _
    have hbe : (⟨1 / ((n : ℝ) ^ (-(1 / α))), one_div_pos.mpr hc⟩ : Set.Ioi (0 : ℝ)) =
        posScaleOrOne ((n : ℝ) ^ (1 / α)) := by
      apply Subtype.ext
      rw [posScaleOrOne_coe_of_pos hs]
      change 1 / (n : ℝ) ^ (-(1 / α)) = (n : ℝ) ^ (1 / α)
      rw [Real.rpow_neg hn0.le]
      field_simp
    change ε < dist (F n τ) (G n τ) at hτ
    have hd : dist (F n τ) (G n τ) ≤
        (n : ℝ) ^ (-(1 / α)) * (2 * ((finiteTreeOrLeaf τ).treeHeight : ℝ)) := by
      rw [show G n τ = scaledLoopPrimeGH (finiteTreeOrLeaf τ,
        ⟨1 / ((n : ℝ) ^ (-(1 / α))), one_div_pos.mpr hc⟩) by simp only [G, hbe]]
      exact dist_contracted_scaledLoopPrime_le (finiteTreeOrLeaf τ) _ hc
    have hlt : ε < (n : ℝ) ^ (-(1 / α)) *
        (2 * ((finiteTreeOrLeaf τ).treeHeight : ℝ)) := hτ.trans_le hd
    have hlt' : ε * (n : ℝ) ^ (1 / α) <
        2 * ((finiteTreeOrLeaf τ).treeHeight : ℝ) := by
      rw [Real.rpow_neg hn0.le, inv_eq_one_div, one_div_mul_eq_div] at hlt
      have ht := (lt_div_iff₀ hs).mp hlt
      simpa only [mul_comm, mul_left_comm, mul_assoc] using ht
    change ε / (2 * D) < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B (q n)
    rw [show B (q n) = D * (n : ℝ) ^ (1 / α) by exact treeNorming_succ n hn]
    rw [div_lt_div_iff₀ (by positivity : 0 < 2 * D) (mul_pos hD hs)]
    have hm := mul_lt_mul_of_pos_left hlt' hD
    convert hm using 1 <;> ring
  have hlimF := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hF hG herr hlim
  rw [ConvergesInDistribution]
  intro f
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlimF f
  simpa only [P, F, L, ProbabilityMeasure.toMeasure_map,
    DiscreteForest.exactTreeLaw_toMeasure ρ (q _) (hq _)] using hi


section HullLaw

private lemma bienaymeLaw_congr_measure {μ₁ μ₂ : Measure ℕ}
    (i₁ : IsProbabilityMeasure μ₁) (i₂ : IsProbabilityMeasure μ₂) (h : μ₁ = μ₂) :
    @BGW.LocallyFinite.bienaymeLaw μ₁ i₁ = @BGW.LocallyFinite.bienaymeLaw μ₂ i₂ := by
  subst μ₂
  rfl

private lemma gamma_neg_three_halves_hullLaw :
    Real.Gamma (-(3 / 2) : ℝ) = 4 * Real.sqrt Real.pi / 3 := by
  have h₁ := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
  have h₂ := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  norm_num at h₁ h₂
  rw [Real.Gamma_one_half_eq, h₁] at h₂
  linarith

private lemma stable_hullLaw_scale :
    (Real.Gamma (-(3 / 2) : ℝ) * (Real.sqrt 3 / (4 * Real.sqrt Real.pi))) ^
        (1 / (3 / 2 : ℝ)) = (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hsqrt : 1 / Real.sqrt 3 = (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
  have hprod : Real.Gamma (-(3 / 2) : ℝ) *
      (Real.sqrt 3 / (4 * Real.sqrt Real.pi)) = (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← hsqrt, gamma_neg_three_halves_hullLaw]
    field_simp [hs, hpi]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [hprod, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- **Theorem 1.2 (ii), up to the identification of the perimeter-conditioned white-hull law.**
At the critical exposure, the contracted boundary converges to the `3/2`-stable looptree scaled by
`3^(-1/3)`. -/
theorem theorem_1_2_critical_of_hullLaw {ν : Measure (LocalMap Colour)}
    (hlaw : ∀ n : ℕ, 1 ≤ n → whiteHullLawGivenPerimeter ν n =
      ProbabilityTheory.cond (Q (1 / 2)) {T | T.perimeter = n}) :
    ConvergesInDistribution
      (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ) ^ (-(2 / 3 : ℝ))))
      ((BGW.Looptrees.looptreeLaw (3 / 2) : Measure GHSpace).map
        (ghScale ((3 : ℝ) ^ (-(1 / 3 : ℝ))))) := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 : ℝ) / 2 < 1 := by norm_num
  let ρ : PMF ℕ := NuA.nuAPMF (1 / 2) ha0 ha1
  have hmean : Real.sqrt 3 / (gammaC + 2 * (1 / 2 : ℝ)) = 1 := by
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    convert div_self hs using 1
    simp only [gammaC]
    ring
  have hcrit : HasSum (fun k : ℕ => (k : ℝ) * (ρ k).toReal) 1 := by
    have h := NuA.hasSum_nat_mul_nuA ha0 ha1
    rw [hmean] at h
    apply h.congr_fun
    intro k
    rw [show ρ k = ENNReal.ofReal (nuA (1 / 2) k) from NuA.nuAPMF_apply ha0 ha1 k,
      ENNReal.toReal_ofReal (NuA.nuA_pos ha0 ha1 k).le]
  have htail : IsEquivalent atTop (fun k : ℕ => (ρ k).toReal)
      (fun k : ℕ => Real.sqrt 3 / (4 * Real.sqrt Real.pi) *
        (k : ℝ) ^ (-1 - (3 / 2 : ℝ))) := by
    apply NuA.nuA_half_isEquivalent.congr_left
    filter_upwards [] with k
    rw [show ρ k = ENNReal.ofReal (nuA (1 / 2) k) from NuA.nuAPMF_apply ha0 ha1 k,
      ENNReal.toReal_ofReal (NuA.nuA_pos ha0 ha1 k).le]
  have hadm : ∀ n : ℕ, BGW.LocallyFinite.bienaymeLaw ρ.toMeasure
      (BGW.LocallyFinite.sizeEvent (n + 1)) ≠ 0 := by
    intro n
    have he := bienaymeLaw_congr_measure (inferInstance : IsProbabilityMeasure ρ.toMeasure)
      (nuAMeasure_isProbability ha0 ha1) (NuA.nuAPMF_toMeasure ha0 ha1)
    rw [he]
    exact NuA.bienaymeLaw_sizeEvent_ne_zero ha0 ha1 n
  have hlim := contractedLoop_stable_limit (α := 3 / 2)
    (C := Real.sqrt 3 / (4 * Real.sqrt Real.pi)) (by norm_num) (by norm_num) (by positivity)
    ρ hcrit htail hadm
  rw [← stable_hullLaw_scale]
  have hexp : -(1 / (3 / 2 : ℝ)) = -(2 / 3 : ℝ) := by norm_num
  rw [← hexp]
  intro f
  refine (hlim f).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have heq : scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ) ^ (-(1 / (3 / 2 : ℝ)))) =
      ((BGW.LocallyFinite.bienaymeLaw ρ.toMeasure)[|
        BGW.LocallyFinite.sizeEvent (n + 1)]).map
        (fun τ => ghScale ((n : ℝ) ^ (-(1 / (3 / 2 : ℝ))))
          (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))) := by
    calc
      _ = scaledBoundaryLaw (ProbabilityTheory.cond (Q (1 / 2)) {T | T.perimeter = n})
          ((n : ℝ) ^ (-(1 / (3 / 2 : ℝ)))) := by rw [hlaw n hn]
      _ = ((let _ : IsProbabilityMeasure (nuAMeasure (1 / 2)) :=
            nuAMeasure_isProbability ha0 ha1
            BGW.LocallyFinite.bienaymeLaw (nuAMeasure (1 / 2)))[|
              BGW.LocallyFinite.sizeEvent (n + 1)]).map
          (fun τ => ghScale ((n : ℝ) ^ (-(1 / (3 / 2 : ℝ))))
            (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))) :=
        scaledBoundaryLaw_cond_Q_eq ha0 ha1 hn _
      _ = _ := by
        have he := bienaymeLaw_congr_measure (nuAMeasure_isProbability ha0 ha1)
          (inferInstance : IsProbabilityMeasure ρ.toMeasure) (NuA.nuAPMF_toMeasure ha0 ha1).symm
        rw [he]
  rw [heq]

end HullLaw

end PercolationLooptrees.Proofs.Theorem12Critical
