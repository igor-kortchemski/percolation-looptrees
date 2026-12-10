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
public import BGW.StableTrees.Scalar.HeightTailCutting
public import BGW.StableTrees.LeafConditioning.LeafMass.YLaw
public import BGW.StableTrees.StableKendall
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Helpers for Proposition 6.3

Route (appendix proof of Proposition 6.3):

* (i) Lemma 6.5 (i) and the local limit theorem at `k = n − 1`, with `p_1(0) = 1/|Γ(−1/α)|`;
* (iii) by Lemma 6.5 (ii), `GW_ρ[Σ_u φ(k_u) 1_{|τ| = n}] = Σ_{k < n} φ(k) ρ_k P(S_{n−1} = n−1−k)`;
  written as the integral of a step function on the scale `a_{n−1}` (eq:cvdom), dominated
  convergence (local limit theorem pointwise, the library lower-deviation bound
  `exists_walkProb_neg_le_exp` for the domination) gives the limit `κ C M`, with
  `M = ∫_0^∞ x^s p_1(−x) dx = Γ(1+s)/(α Γ(1+s/α))` for every `s > −1`;
* the moment `M` for `s ∈ (−1, 0]` is computed through Kendall's identity: it is a positive
  moment of order `< 1/α` of the first passage time, whose Laplace transform is `exp(−q^{1/α})`;
* (ii) is (iii) divided by (i).

The stable-attraction facts for the step law are those of the proof of Theorem 6.4 (private there,
reproduced here), transported from `K` to `K − 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace PercolationLooptrees.Proofs.Proposition6_3

section Attraction

open BGW BGW.Looptrees Asymptotics
open BGW.StableTrees BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open BGW.Probability.BridgeConvergence BGW.Analysis.RegularVariation
open BGW.Probability

/-! ### Stable attraction of the step law (as in the proof of Theorem 6.4) -/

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

/-- The explicit norming `a_n = (Γ(−α) C)^{1/α} n^{1/α}`. -/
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

/-! ### From `K` to `K − 1`: the library lower-deviation bound -/

private theorem stepLaw_eq_map (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1) :
    stepLaw (pmf ρ hρ0 hρ1) =
      (stepIntegerMeasure (pmf ρ hρ0 hρ1)).map (fun z : ℤ => 1 * z + (-1)) := by
  rw [stepLaw, stepIntegerMeasure, Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  congr 1
  funext k
  show (k : ℤ) - 1 = 1 * (k : ℤ) + (-1)
  ring

private theorem intWalk_stepLaw_eq (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (n : ℕ) :
    intWalk (stepLaw (pmf ρ hρ0 hρ1)) n =
      (intWalk (stepIntegerMeasure (pmf ρ hρ0 hρ1)) n).map
        (fun z : ℤ => 1 * z + (n : ℤ) * (-1)) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure (pmf ρ hρ0 hρ1)) := by
    unfold stepIntegerMeasure
    infer_instance
  rw [stepLaw_eq_map ρ hρ0 hρ1]
  exact BGW.StableTrees.LeafConditioning.LeafMass.YLaw.intWalk_map_affine _ 1 (-1) n

private theorem isStableAttracted_stepLaw {α C : ℝ} (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C)
    (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * ρ k) 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    IsStableAttracted (stepLaw (pmf ρ hρ0 hρ1)) α 0 (explicitNorming α C) := by
  have h := isStableAttracted_explicit hα hα2 hC ρ hρ0 hρ1 htail
  rw [mean_stepIntegerMeasure hα ρ hρ0 hρ1 htail, hcrit.tsum_eq] at h
  obtain ⟨hal, hpos, X, hX, hL, hw⟩ := h
  refine ⟨hal, hpos, X, hX, hL, fun f => ?_⟩
  refine (hw f).congr' (Eventually.of_forall fun n => ?_)
  have hfun : (fun z : ℤ => ((z : ℝ) - n * 1) / explicitNorming α C n) =
      (fun z : ℤ => ((z : ℝ) - n * 0) / explicitNorming α C n) ∘
        (fun z : ℤ => 1 * z + (n : ℤ) * (-1)) := by
    funext z
    simp only [Function.comp_apply]
    push_cast
    ring
  dsimp only
  rw [intWalk_stepLaw_eq ρ hρ0 hρ1 n, Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _), hfun]

private theorem pmf_isCritical (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * ρ k) 1) : IsCritical (pmf ρ hρ0 hρ1) := by
  unfold IsCritical
  have h1 : ∀ j : ℕ, (j : ℝ≥0∞) * pmf ρ hρ0 hρ1 j = ENNReal.ofReal ((j : ℝ) * ρ j) := by
    intro j
    change (j : ℝ≥0∞) * ENNReal.ofReal (ρ j) = _
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast]
  simp_rw [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (Nat.cast_nonneg j) (hρ0 j))
    hcrit.summable, hcrit.tsum_eq, ENNReal.ofReal_one]

private theorem pmf_one_ne_one {α C : ℝ} (hC : 0 < C) (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ1 : HasSum ρ 1) (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    pmf ρ hρ0 hρ1 1 ≠ 1 := by
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < ρ k := htail.eventually_pos (by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpos
  have hk := hN (N + 2) (by omega)
  have hle : ρ 1 + ρ (N + 2) ≤ 1 := by
    have h := sum_le_hasSum ({1, N + 2} : Finset ℕ) (fun i _ => hρ0 i) hρ1
    rwa [Finset.sum_pair (by omega)] at h
  intro h
  have h' : ENNReal.ofReal (ρ 1) = 1 := h
  have h'' := congrArg ENNReal.toReal h'
  rw [ENNReal.toReal_ofReal (hρ0 1), ENNReal.toReal_one] at h''
  linarith

private theorem walkProb_lib_eq (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (N y : ℕ) (hy : y ≤ N) :
    BGW.StableTrees.walkProb (pmf ρ hρ0 hρ1) (N : ℤ) (-(y : ℤ)) =
      PercolationLooptrees.walkProb ρ N (N - y) := by
  rw [← intWalkProb_stepLaw, intWalkProb, intWalk_stepLaw_eq ρ hρ0 hρ1 N, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (fun z : ℤ => 1 * z + (N : ℤ) * (-1)) ⁻¹' {-(y : ℤ)} = {((N - y : ℕ) : ℤ)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, one_mul, mul_neg, mul_one]
    constructor <;> intro h <;> omega
  rw [hpre, ← intWalkProb_eq_walkProb hρ0 hρ1 N (N - y)]
  rfl

/-- Domination of the local probabilities (lower deviations), from the library's
`exists_walkProb_neg_le_exp` for the step law `K − 1`. -/
private theorem exists_walkProb_bound {α C : ℝ} (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C)
    (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * ρ k) 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ y : ℕ, y ≤ N →
      explicitNorming α C N * PercolationLooptrees.walkProb ρ N (N - y) ≤
        K * Real.exp (-c * y / explicitNorming α C N) := by
  have hatt := isStableAttracted_stepLaw hα hα2 hC ρ hρ0 hρ1 hcrit htail
  obtain ⟨a', hEq, hdom⟩ := hatt.exists_stableDomain (pmf_isCritical ρ hρ0 hρ1 hcrit)
    (pmf_one_ne_one hC ρ hρ0 hρ1 htail) (monotone_explicitNorming hα hα2 hC)
  obtain ⟨K, c, hK, hc, hb⟩ := Scalar.exists_walkProb_neg_le_exp hdom
  refine ⟨K, c, hK, hc, ?_⟩
  filter_upwards [hEq, eventually_ge_atTop 1] with N hN hN1 y hy
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hpos : 0 < explicitNorming α C N :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos (gamma_neg_pos hα hα2) hC) _)
      (Real.rpow_pos_of_pos hN0 _)
  have hpos' : explicitNorming α C N ≠ 0 := hpos.ne'
  have h := hb N y hN1
  rw [hN, walkProb_lib_eq ρ hρ0 hρ1 N y hy] at h
  calc explicitNorming α C N * PercolationLooptrees.walkProb ρ N (N - y)
      ≤ explicitNorming α C N *
          (K / explicitNorming α C N * Real.exp (-c * y / explicitNorming α C N)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = K * Real.exp (-c * y / explicitNorming α C N) := by
        field_simp

private theorem walkProb_nonneg {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (n k : ℕ) :
    0 ≤ PercolationLooptrees.walkProb ξ n k := by
  induction n generalizing k with
  | zero =>
    show 0 ≤ (if k = 0 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  | succ n ih =>
    show 0 ≤ ∑ j ∈ Finset.range (k + 1), PercolationLooptrees.walkProb ξ n j * ξ (k - j)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (hξ0 _)

end Attraction

section Moments

open Set BGW.StableTrees

/-! ### The moment `∫_0^∞ x^s p_1(−x) dx` for every `s > −1` -/

/-- The unit Kendall kernel `s ↦ (1/s) p_s(−1)` is measurable (as in Lemma 6.2). -/
private lemma measurable_kendallKernel_one {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    Measurable (kendallKernel θ 1) := by
  have hp : Measurable (Scalar.stableDensity θ) :=
    (Scalar.continuous_stableDensity hθ).measurable
  change Measurable
    (fun s : ℝ => 1 / s * (s ^ (-1 / θ) * Scalar.stableDensity θ (s ^ (-1 / θ) * -1)))
  fun_prop

/-- Laplace transform of the Kendall density: `∫_0^∞ e^{−qs} (1/s) p_s(−1) ds = e^{−q^{1/θ}}`. -/
private lemma lintegral_kendall_laplace {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s) *
        ENNReal.ofReal (Real.exp (-q * s)) =
      ENNReal.ofReal (Real.exp (-(q ^ (1 / θ)))) := by
  have hk : passageLaw θ 1 = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun s => ENNReal.ofReal (kendallKernel θ 1 s)) := by
    rw [kendall hθ (x := 1) one_pos]
    simp only [NNReal.coe_one, kendallKernel]
  have hL := integral_exp_neg_passageLaw hθ 1 hq
  have hint : Integrable (fun t : ℝ => Real.exp (-q * t)) (passageLaw θ 1) := by
    apply Integrable.of_integral_ne_zero
    rw [hL]
    exact (Real.exp_pos _).ne'
  have hg : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-q * t))) := by fun_prop
  calc
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-q * t)) ∂passageLaw θ 1 := by
      rw [hk, lintegral_withDensity_eq_lintegral_mul _
        (measurable_kendallKernel_one hθ).ennreal_ofReal hg]
      try rfl
    _ = ENNReal.ofReal (∫ t, Real.exp (-q * t) ∂passageLaw θ 1) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
    _ = _ := by
      rw [hL, NNReal.coe_one, neg_one_mul]

/-- `∫_0^v t e^{−tw} dw = 1 − e^{−tv}`. -/
private lemma integral_exp_neg_mul_interval {t v : ℝ} :
    ∫ w in (0 : ℝ)..v, t * Real.exp (-(t * w)) = 1 - Real.exp (-(t * v)) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) v,
      HasDerivAt (fun w : ℝ => -Real.exp (-(t * w))) (t * Real.exp (-(t * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun w : ℝ => -(t * w)) (-(t * 1)) x :=
      ((hasDerivAt_id x).const_mul t).neg
    have h2 := h1.exp.neg
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun w : ℝ => t * Real.exp (-(t * w))).intervalIntegrable 0 v)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

/-- `∫_0^∞ q^{−d−1} (1 − e^{−qt}) dq = t^d Γ(1−d)/d` for `0 < d < 1`, `t > 0` (Tonelli). -/
private lemma lintegral_rpow_one_sub_exp {d t : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (ht : 0 < t) :
    ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-d - 1)) * ENNReal.ofReal (1 - Real.exp (-q * t)) =
      ENNReal.ofReal (t ^ d * (Real.Gamma (1 - d) / d)) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ (-d - 1)) *
      (ENNReal.ofReal (t * Real.exp (-(t * p.2))) * (if p.2 < p.1 then (1 : ℝ≥0∞) else 0))) := by
    have hA : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ (-d - 1))) := by fun_prop
    have hB : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (t * Real.exp (-(t * p.2)))) := by
      fun_prop
    have hI : Measurable (fun p : ℝ × ℝ => if p.2 < p.1 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
        measurable_const
    exact hA.mul (hB.mul hI)
  have h1 : ∀ q : ℝ, 0 < q → ENNReal.ofReal (1 - Real.exp (-q * t)) =
      ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-(t * w))) *
        (if w < q then (1 : ℝ≥0∞) else 0) := by
    intro q hq
    have hind : ∀ w : ℝ, ENNReal.ofReal (t * Real.exp (-(t * w))) *
        (if w < q then (1 : ℝ≥0∞) else 0) =
        (Iio q).indicator (fun w => ENNReal.ofReal (t * Real.exp (-(t * w)))) w := by
      intro w
      by_cases hw : w < q
      · simp only [ite_eq_left hw, mul_one, Set.indicator_of_mem (Set.mem_Iio.2 hw)]
      · simp only [ite_eq_right hw, mul_zero,
          Set.indicator_of_notMem (fun h => hw (Set.mem_Iio.1 h))]
    have hset : Iio q ∩ Ioi (0 : ℝ) = Ioo 0 q := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo]
      tauto
    have hint : IntegrableOn (fun w : ℝ => t * Real.exp (-(t * w))) (Ioo 0 q) :=
      (by fun_prop : Continuous fun w : ℝ => t * Real.exp (-(t * w))).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 q)] fun w : ℝ => t * Real.exp (-(t * w)) :=
      Filter.Eventually.of_forall fun w => mul_nonneg ht.le (Real.exp_pos _).le
    have hI : ∫ w in Ioo 0 q, t * Real.exp (-(t * w)) = 1 - Real.exp (-q * t) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq.le,
        integral_exp_neg_mul_interval, show -q * t = -(t * q) by ring]
    simp_rw [hind]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn, hI]
  have h2 : ∀ w : ℝ, 0 < w → ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-d - 1)) *
      (ENNReal.ofReal (t * Real.exp (-(t * w))) * (if w < q then (1 : ℝ≥0∞) else 0)) =
      ENNReal.ofReal (t * Real.exp (-(t * w))) * ENNReal.ofReal (w ^ (-d) / d) := by
    intro w hw
    have hind : ∀ q : ℝ, ENNReal.ofReal (q ^ (-d - 1)) *
        (ENNReal.ofReal (t * Real.exp (-(t * w))) * (if w < q then (1 : ℝ≥0∞) else 0)) =
        ENNReal.ofReal (t * Real.exp (-(t * w))) *
          (Ioi w).indicator (fun q => ENNReal.ofReal (q ^ (-d - 1))) q := by
      intro q
      by_cases hq : w < q
      · simp only [ite_eq_left hq, mul_one, Set.indicator_of_mem (Set.mem_Ioi.2 hq)]
        ring
      · simp only [ite_eq_right hq, mul_zero,
          Set.indicator_of_notMem (fun h => hq (Set.mem_Ioi.1 h))]
    have hint : IntegrableOn (fun q : ℝ => q ^ (-d - 1)) (Ioi w) :=
      integrableOn_Ioi_rpow_of_lt (a := -d - 1) (by linarith) hw
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi w)] fun q : ℝ => q ^ (-d - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact Real.rpow_nonneg (hw.le.trans (le_of_lt hq)) _
    have hI : ∫ q in Ioi w, q ^ (-d - 1) = w ^ (-d) / d := by
      rw [integral_Ioi_rpow_of_lt (a := -d - 1) (by linarith) hw, show -d - 1 + 1 = -d by ring,
        neg_div_neg_eq]
    have hlin : ∫⁻ q in Ioi w, ENNReal.ofReal (q ^ (-d - 1)) = ENNReal.ofReal (w ^ (-d) / d) := by
      rw [← hI]
      exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    simp_rw [hind]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hw.le), hlin]
  have hI : ∫ w in Ioi (0 : ℝ), w ^ (1 - d - 1) * Real.exp (-(t * w)) =
      (1 / t) ^ (1 - d) * Real.Gamma (1 - d) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) ht
  have ht' : t ≠ 0 := ht.ne'
  have hd' : d ≠ 0 := hd0.ne'
  have htd : t ^ d ≠ 0 := (Real.rpow_pos_of_pos ht d).ne'
  have hval : t / d * ((1 / t) ^ (1 - d) * Real.Gamma (1 - d)) =
      t ^ d * (Real.Gamma (1 - d) / d) := by
    rw [one_div, Real.inv_rpow ht.le, Real.rpow_sub ht, Real.rpow_one]
    field_simp
  have hint : Integrable (fun w : ℝ => t / d * (w ^ (1 - d - 1) * Real.exp (-(t * w))))
      (volume.restrict (Ioi 0)) := by
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [hI]
    exact (mul_pos (Real.rpow_pos_of_pos (div_pos one_pos ht) _)
      (Real.Gamma_pos_of_pos (by linarith))).ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun w : ℝ => t / d * (w ^ (1 - d - 1) * Real.exp (-(t * w))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact mul_nonneg (div_nonneg ht.le hd0.le)
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hw) _) (Real.exp_pos _).le)
  calc ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-d - 1)) * ENNReal.ofReal (1 - Real.exp (-q * t))
      = ∫⁻ q in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-d - 1)) *
          (ENNReal.ofReal (t * Real.exp (-(t * w))) * (if w < q then (1 : ℝ≥0∞) else 0)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
        rw [h1 q hq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-d - 1)) *
          (ENNReal.ofReal (t * Real.exp (-(t * w))) * (if w < q then (1 : ℝ≥0∞) else 0)) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-(t * w))) *
          ENNReal.ofReal (w ^ (-d) / d) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        exact h2 w hw
    _ = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (t / d * (w ^ (1 - d - 1) * Real.exp (-(t * w)))) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        rw [← ENNReal.ofReal_mul (mul_nonneg ht.le (Real.exp_pos _).le)]
        congr 1
        rw [show (1 : ℝ) - d - 1 = -d by ring]
        ring
    _ = ENNReal.ofReal (∫ w in Ioi (0 : ℝ), t / d * (w ^ (1 - d - 1) * Real.exp (-(t * w)))) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal (t ^ d * (Real.Gamma (1 - d) / d)) := by
        rw [integral_const_mul, hI, hval]

/-- `∫_0^∞ q^{−d−1} (1 − e^{−q}) dq = Γ(1−d)/d` for `0 < d < 1`. -/
private lemma integral_rpow_one_sub_exp {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∫ q in Ioi (0 : ℝ), q ^ (-d - 1) * (1 - Real.exp (-q)) = Real.Gamma (1 - d) / d := by
  have h := lintegral_rpow_one_sub_exp hd0 hd1 one_pos
  simp only [mul_one, Real.one_rpow, one_mul] at h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun q : ℝ => q ^ (-d - 1) * (1 - Real.exp (-q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq0 : 0 < q := hq
    have he : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hq0.le)
    exact mul_nonneg (Real.rpow_nonneg hq0.le _) (by linarith)
  have hm : AEStronglyMeasurable (fun q : ℝ => q ^ (-d - 1) * (1 - Real.exp (-q)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  have h2 : ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-d - 1) * (1 - Real.exp (-q))) =
      ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-d - 1)) * ENNReal.ofReal (1 - Real.exp (-q)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hq) _)
  rw [h2, h, ENNReal.toReal_ofReal]
  exact div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le hd0.le

/-- `∫_0^∞ q^{−c−1} (1 − e^{−q^{1/θ}}) dq = θ Γ(1 − θc)/(θc)` (substitution `q = v^θ`). -/
private lemma integral_rpow_one_sub_exp_rpow {θ c : ℝ} (hθ : 0 < θ) (hc0 : 0 < c)
    (hc1 : θ * c < 1) :
    ∫ q in Ioi (0 : ℝ), q ^ (-c - 1) * (1 - Real.exp (-(q ^ (1 / θ)))) =
      θ * (Real.Gamma (1 - θ * c) / (θ * c)) := by
  have h := integral_comp_rpow_Ioi (fun q : ℝ => q ^ (-c - 1) * (1 - Real.exp (-(q ^ (1 / θ)))))
    hθ.ne'
  rw [← h, ← integral_rpow_one_sub_exp (mul_pos hθ hc0) hc1, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv' : 0 < v := hv
  have h1 : (v ^ θ) ^ (1 / θ) = v := by rw [one_div, Real.rpow_rpow_inv hv'.le hθ.ne']
  have h2 : v ^ (θ - 1) * (v ^ θ) ^ (-c - 1) = v ^ (-(θ * c) - 1) := by
    rw [← Real.rpow_mul hv'.le, ← Real.rpow_add hv']
    congr 1
    ring
  simp only [smul_eq_mul]
  rw [h1, abs_of_pos hθ, ← h2]
  ring

/-- Positive moments of the passage time: for `0 < c` with `θc < 1`,
`Γ(1−c)/c · ∫_0^∞ s^c (1/s) p_s(−1) ds = Γ(1−θc)/c` (lower-integral form, Tonelli). -/
private lemma lintegral_kendall_rpow_pos {θ c : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (hc0 : 0 < c)
    (hc1 : θ * c < 1) :
    ENNReal.ofReal (Real.Gamma (1 - c) / c) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s * s ^ c) =
      ENNReal.ofReal (Real.Gamma (1 - θ * c) / c) := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hc1' : c < 1 := by nlinarith [hθ.1]
  have hK := measurable_kendallKernel_one hθ
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (-c - 1)) *
      (ENNReal.ofReal (kendallKernel θ 1 p.1) * ENNReal.ofReal (1 - Real.exp (-p.2 * p.1)))) := by
    fun_prop
  have hG0 : 0 ≤ Real.Gamma (1 - c) / c :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le hc0.le
  have hinner : ∀ q : ℝ, 0 ≤ q →
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s) *
        ENNReal.ofReal (1 - Real.exp (-q * s)) =
        ENNReal.ofReal (1 - Real.exp (-(q ^ (1 / θ)))) := by
    intro q hq
    have hL := lintegral_kendall_laplace hθ hq
    have h1 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s) = 1 := by
      have h := lintegral_kendallKernel hθ (x := 1) one_pos
      rw [NNReal.coe_one] at h
      exact h
    have hgm : Measurable (fun s : ℝ => ENNReal.ofReal (kendallKernel θ 1 s) *
        ENNReal.ofReal (Real.exp (-q * s))) := by fun_prop
    have hsum : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s) *
          ENNReal.ofReal (1 - Real.exp (-q * s))) +
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s) *
          ENNReal.ofReal (Real.exp (-q * s)) = 1 := by
      rw [← lintegral_add_right _ hgm, ← h1]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 0 < s := hs
      have he : Real.exp (-q * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h1e : 0 ≤ 1 - Real.exp (-q * s) := by linarith
      rw [← mul_add, ← ENNReal.ofReal_add h1e (Real.exp_pos _).le, sub_add_cancel,
        ENNReal.ofReal_one, mul_one]
    rw [hL] at hsum
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hI := integral_rpow_one_sub_exp_rpow hθ0 hc0 hc1
  have hθ' : θ ≠ 0 := hθ0.ne'
  have hc' : c ≠ 0 := hc0.ne'
  have hval : θ * (Real.Gamma (1 - θ * c) / (θ * c)) = Real.Gamma (1 - θ * c) / c := by
    field_simp
  have hpos : 0 < Real.Gamma (1 - θ * c) / c :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) hc0
  have hint : Integrable (fun q : ℝ => q ^ (-c - 1) * (1 - Real.exp (-(q ^ (1 / θ)))))
      (volume.restrict (Ioi 0)) := by
    apply Integrable.of_integral_ne_zero
    rw [hI, hval]
    exact hpos.ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun q : ℝ => q ^ (-c - 1) * (1 - Real.exp (-(q ^ (1 / θ)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have hq0 : 0 < q := hq
    have he : Real.exp (-(q ^ (1 / θ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg hq0.le _))
    exact mul_nonneg (Real.rpow_nonneg hq0.le _) (by linarith)
  calc ENNReal.ofReal (Real.Gamma (1 - c) / c) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s * s ^ c)
      = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s) *
          ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-c - 1)) *
            ENNReal.ofReal (1 - Real.exp (-q * s)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hk0 := kendallKernel_nonneg hθ zero_le_one hs
        rw [lintegral_rpow_one_sub_exp hc0 hc1' hs, ← ENNReal.ofReal_mul hG0,
          ← ENNReal.ofReal_mul hk0]
        congr 1
        ring
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-c - 1)) *
          (ENNReal.ofReal (kendallKernel θ 1 s) * ENNReal.ofReal (1 - Real.exp (-q * s))) := by
        apply lintegral_congr
        intro s
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro q
        ring
    _ = ∫⁻ q in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-c - 1)) *
          (ENNReal.ofReal (kendallKernel θ 1 s) * ENNReal.ofReal (1 - Real.exp (-q * s))) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-c - 1)) *
          ENNReal.ofReal (1 - Real.exp (-(q ^ (1 / θ)))) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hinner q (le_of_lt hq)]
    _ = ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-c - 1) * (1 - Real.exp (-(q ^ (1 / θ))))) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hq) _)]
    _ = ENNReal.ofReal (∫ q in Ioi (0 : ℝ), q ^ (-c - 1) * (1 - Real.exp (-(q ^ (1 / θ))))) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal (Real.Gamma (1 - θ * c) / c) := by rw [hI, hval]

private lemma integral_kendall_rpow_pos {θ c : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (hc0 : 0 < c)
    (hc1 : θ * c < 1) :
    ∫ s in Ioi (0 : ℝ), kendallKernel θ 1 s * s ^ c =
      Real.Gamma (1 - θ * c) / Real.Gamma (1 - c) := by
  have hc1' : c < 1 := by nlinarith [hθ.1]
  have hK := measurable_kendallKernel_one hθ
  have hGc : 0 < Real.Gamma (1 - c) := Real.Gamma_pos_of_pos (by linarith)
  have hG : 0 < Real.Gamma (1 - c) / c := div_pos hGc hc0
  have hG' : 0 < Real.Gamma (1 - θ * c) / c := div_pos (Real.Gamma_pos_of_pos (by linarith)) hc0
  have hm : AEStronglyMeasurable (fun s : ℝ => kendallKernel θ 1 s * s ^ c)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (hK.mul (measurable_id.pow_const _)).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s : ℝ => kendallKernel θ 1 s * s ^ c) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (kendallKernel_nonneg hθ zero_le_one hs) (Real.rpow_nonneg (le_of_lt hs) _)
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  have h := congrArg ENNReal.toReal (lintegral_kendall_rpow_pos hθ hc0 hc1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hG.le, ENNReal.toReal_ofReal hG'.le,
    div_mul_eq_mul_div, div_left_inj' hc0.ne'] at h
  rw [eq_div_iff hGc.ne']
  linear_combination h

/-- Substitution `u = s^{−1/θ}`: `∫_0^∞ u^b p_1(−u) du = (1/θ) ∫_0^∞ s^{−b/θ} (1/s) p_s(−1) ds`. -/
private lemma integral_rpow_stableDensity_eq_kendall {θ b : ℝ} (hθ0 : 0 < θ) :
    ∫ x in Ioi (0 : ℝ), x ^ b * Scalar.stableDensity θ (-x) =
      (1 / θ) * ∫ s in Ioi (0 : ℝ), kendallKernel θ 1 s * s ^ (-(b / θ)) := by
  have hp : -1 / θ < 0 := div_neg_of_neg_of_pos (by norm_num) hθ0
  have hsub := integral_comp_rpow_Ioi (fun u : ℝ => u ^ b * Scalar.stableDensity θ (-u)) hp.ne
  rw [← hsub, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : 0 < s := hs
  have hA : (s ^ (-1 / θ)) ^ b = s ^ (-(b / θ)) := by
    rw [← Real.rpow_mul hs'.le]
    congr 1
    ring
  have hB : s ^ (-1 / θ - 1) = s ^ (-1 / θ) / s := by
    rw [Real.rpow_sub hs', Real.rpow_one]
  have hC : |-1 / θ| = 1 / θ := by
    rw [abs_of_neg hp]
    ring
  simp only [smul_eq_mul, kendallKernel, stableDensityAt, mul_neg_one]
  rw [hA, hB, hC]
  ring

/-- `∫_0^∞ x^s p_1(−x) dx = Γ(1+s)/(α Γ(1+s/α))` for every `s > −1` (Lemma 6.2 for `s > 0`). -/
private theorem integral_moment {α s : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hs : -1 < s)
    (hmom : ∀ b : ℝ, 0 < b → ∫ x in Ioi (0 : ℝ), x ^ b * Scalar.stableDensity α (-x) =
      Real.Gamma b / Real.Gamma (b / α)) :
    ∫ x in Ioi (0 : ℝ), x ^ s * Scalar.stableDensity α (-x) =
      Real.Gamma (1 + s) / (α * Real.Gamma (1 + s / α)) := by
  have hθ : 1 < α ∧ α ≤ 2 := ⟨hα1, hα2.le⟩
  have hα0 : 0 < α := by linarith
  rcases lt_trichotomy s 0 with hneg | hzero | hpos
  · rw [integral_rpow_stableDensity_eq_kendall hα0]
    have hc0 : 0 < -(s / α) := neg_pos.2 (div_neg_of_neg_of_pos hneg hα0)
    have hcs : α * -(s / α) = -s := by
      have := hα0.ne'
      field_simp
    have hc1 : α * -(s / α) < 1 := by rw [hcs]; linarith
    rw [integral_kendall_rpow_pos hθ hc0 hc1, hcs, show (1 : ℝ) - -s = 1 + s by ring,
      show (1 : ℝ) - -(s / α) = 1 + s / α by ring]
    ring
  · subst hzero
    rw [integral_rpow_stableDensity_eq_kendall hα0]
    simp only [zero_div, neg_zero, Real.rpow_zero, mul_one, add_zero, Real.Gamma_one]
    have hk1 : ∫ s in Ioi (0 : ℝ), kendallKernel α 1 s = 1 := by
      have hK := measurable_kendallKernel_one hθ
      have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] kendallKernel α 1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact kendallKernel_nonneg hθ zero_le_one hs
      rw [integral_eq_lintegral_of_nonneg_ae h0 hK.aestronglyMeasurable]
      have h := lintegral_kendallKernel hθ (x := 1) one_pos
      rw [NNReal.coe_one] at h
      rw [h, ENNReal.toReal_one]
    rw [hk1, mul_one]
  · rw [hmom s hpos]
    have h1 := Real.Gamma_add_one hpos.ne'
    have h2 := Real.Gamma_add_one (div_pos hpos hα0).ne'
    rw [add_comm 1 s, add_comm 1 (s / α), h1, h2]
    have hG : Real.Gamma (s / α) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hpos hα0)).ne'
    have hs0 : s ≠ 0 := hpos.ne'
    have hα0' : α ≠ 0 := hα0.ne'
    field_simp

end Moments

section StepFunctions

open Set

/-! ### Step functions on the scale `a` and dominated convergence (eq:cvdom) -/

/-- The step function equal to `c k` on `(k/a, (k+1)/a]`, `k ≤ N`, and `0` elsewhere. -/
private noncomputable def stepFn (a : ℝ) (N : ℕ) (c : ℕ → ℝ) : ℝ → ℝ := fun x =>
  ∑ k ∈ Finset.range (N + 1), (Ioc ((k : ℝ) / a) (((k : ℝ) + 1) / a)).indicator (fun _ => c k) x

private theorem measurable_stepFn (a : ℝ) (N : ℕ) (c : ℕ → ℝ) : Measurable (stepFn a N c) := by
  show Measurable (fun x => ∑ k ∈ Finset.range (N + 1),
    (Ioc ((k : ℝ) / a) (((k : ℝ) + 1) / a)).indicator (fun _ => c k) x)
  exact Finset.measurable_sum _ (fun k _ => measurable_const.indicator measurableSet_Ioc)

private theorem integral_stepFn {a : ℝ} (ha : 0 < a) (N : ℕ) (c : ℕ → ℝ) :
    ∫ x in Ioi (0 : ℝ), stepFn a N c x = (∑ k ∈ Finset.range (N + 1), c k) / a := by
  have hint : ∀ k : ℕ, Integrable ((Ioc ((k : ℝ) / a) (((k : ℝ) + 1) / a)).indicator
      (fun _ => c k)) (volume.restrict (Ioi (0 : ℝ))) := by
    intro k
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact integrableOn_const (C := c k) (by
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact ((measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top).ne)
  simp only [stepFn]
  rw [integral_finsetSum _ (fun k _ => hint k), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc]
  have hsub : Ioc ((k : ℝ) / a) (((k : ℝ) + 1) / a) ∩ Ioi 0 =
      Ioc ((k : ℝ) / a) (((k : ℝ) + 1) / a) :=
    Set.inter_eq_left.2 (fun x hx => lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) ha.le) hx.1)
  have hlen : ((k : ℝ) + 1) / a - (k : ℝ) / a = 1 / a := by ring
  rw [hsub, measureReal_def, Real.volume_Ioc, hlen,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one ha.le), smul_eq_mul]
  ring

private theorem stepFn_eval {a x : ℝ} (ha : 0 < a) (N : ℕ) (c : ℕ → ℝ) (j : ℕ)
    (h1 : (j : ℝ) < x * a) (h2 : x * a ≤ (j : ℝ) + 1) :
    stepFn a N c x = if j ≤ N then c j else 0 := by
  have hmem : ∀ k : ℕ, x ∈ Ioc ((k : ℝ) / a) (((k : ℝ) + 1) / a) ↔ k = j := by
    intro k
    rw [Set.mem_Ioc, div_lt_iff₀ ha, le_div_iff₀ ha]
    constructor
    · rintro ⟨hk1, hk2⟩
      have e1 : (k : ℝ) < (j : ℝ) + 1 := by linarith
      have e2 : (j : ℝ) < (k : ℝ) + 1 := by linarith
      have e1' : k < j + 1 := by exact_mod_cast e1
      have e2' : j < k + 1 := by exact_mod_cast e2
      omega
    · rintro rfl
      exact ⟨h1, h2⟩
  simp only [stepFn]
  split_ifs with hjN
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (show j < N + 1 by omega))]
    · exact Set.indicator_of_mem ((hmem j).2 rfl) _
    · intro k _ hk
      exact Set.indicator_of_notMem (fun h => hk ((hmem k).1 h)) _
  · apply Finset.sum_eq_zero
    intro k hk
    apply Set.indicator_of_notMem
    intro h
    rw [(hmem k).1 h, Finset.mem_range] at hk
    omega

private theorem ceil_facts {y : ℝ} (hy : 0 < y) :
    ((⌈y⌉₊ - 1 : ℕ) : ℝ) < y ∧ y ≤ ((⌈y⌉₊ - 1 : ℕ) : ℝ) + 1 := by
  have h1 : 1 ≤ ⌈y⌉₊ := by
    have := Nat.ceil_pos.2 hy
    omega
  have hc : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hc]
  exact ⟨by linarith [Nat.ceil_lt_add_one hy.le], by linarith [Nat.le_ceil y]⟩

/-- The Riemann sums `a^{−s} Σ_{k ≤ N} w_k Q_N(k)` converge to `L ∫_0^∞ x^s g(x) dx` when
`w_k ∼ L k^s`, `a_N Q_N(j_N) − g(j_N/a_N) → 0` along every `j_N ≤ N`, and
`a_N Q_N(y) ≤ K e^{−c y/a_N}` (dominated convergence for step functions). -/
private theorem main_limit {s L : ℝ} (hs : -1 < s) (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hsmall : ∀ x : ℝ, 0 < x → ∀ᶠ N : ℕ in atTop, x * a N ≤ N)
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hr : Tendsto (fun k : ℕ => w k / (k : ℝ) ^ s) atTop (𝓝 L))
    (Q : ℕ → ℕ → ℝ) (hQ0 : ∀ N k, 0 ≤ Q N k) (g : ℝ → ℝ) (hg : Continuous g)
    (hllt : ∀ j : ℕ → ℕ, (∀ᶠ N in atTop, j N ≤ N) →
      Tendsto (fun N => a N * Q N (j N) - g ((j N : ℝ) / a N)) atTop (𝓝 0))
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hdom : ∀ᶠ N in atTop, ∀ y : ℕ, y ≤ N → a N * Q N y ≤ K * Real.exp (-c * y / a N)) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N + 1), w k * Q N k) / a N ^ s) atTop
      (𝓝 (L * ∫ x in Ioi (0 : ℝ), x ^ s * g x)) := by
  have ha1 : ∀ᶠ N in atTop, 1 ≤ a N := ha.eventually_ge_atTop 1
  -- the integral of the step function
  have hint : ∀ᶠ N in atTop,
      ∫ x in Ioi (0 : ℝ), stepFn (a N) N (fun k => a N ^ (1 - s) * (w k * Q N k)) x =
        (∑ k ∈ Finset.range (N + 1), w k * Q N k) / a N ^ s := by
    filter_upwards [ha1] with N hN
    have haN : 0 < a N := by linarith
    have haN' : a N ≠ 0 := haN.ne'
    have has' : a N ^ s ≠ 0 := (Real.rpow_pos_of_pos haN s).ne'
    rw [integral_stepFn haN, ← Finset.mul_sum, Real.rpow_sub haN, Real.rpow_one]
    field_simp
  -- pointwise convergence
  have hlim : ∀ x : ℝ, 0 < x → Tendsto (fun N => stepFn (a N) N
      (fun k => a N ^ (1 - s) * (w k * Q N k)) x) atTop (𝓝 (L * (x ^ s * g x))) := by
    intro x hx
    have hjf : ∀ᶠ N in atTop, 0 < a N ∧ (((⌈x * a N⌉₊ - 1 : ℕ) : ℝ) < x * a N ∧
        x * a N ≤ ((⌈x * a N⌉₊ - 1 : ℕ) : ℝ) + 1) := by
      filter_upwards [ha1] with N hN
      have haN : 0 < a N := by linarith
      exact ⟨haN, ceil_facts (mul_pos hx haN)⟩
    have hjN : ∀ᶠ N in atTop, ⌈x * a N⌉₊ - 1 ≤ N := by
      filter_upwards [hjf, hsmall x hx] with N h hN
      have h' : ((⌈x * a N⌉₊ - 1 : ℕ) : ℝ) < N := lt_of_lt_of_le h.2.1 hN
      have h'' : ⌈x * a N⌉₊ - 1 < N := by exact_mod_cast h'
      omega
    have hjtop : Tendsto (fun N => ⌈x * a N⌉₊ - 1) atTop atTop := by
      have h1 : Tendsto (fun N => -1 + x * a N) atTop atTop :=
        tendsto_atTop_add_const_left atTop (-1) (ha.const_mul_atTop hx)
      have h2 : Tendsto (fun N => ((⌈x * a N⌉₊ - 1 : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ h1
        filter_upwards [hjf] with N h
        linarith [h.2.2]
      exact tendsto_natCast_atTop_iff.mp h2
    have hja : Tendsto (fun N => ((⌈x * a N⌉₊ - 1 : ℕ) : ℝ) / a N) atTop (𝓝 x) := by
      have hlow : Tendsto (fun N => x - 1 / a N) atTop (𝓝 (x - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ha)
      rw [sub_zero] at hlow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [hjf] with N h
        rw [le_div_iff₀ h.1, sub_mul, one_div_mul_cancel h.1.ne']
        linarith [h.2.2]
      · filter_upwards [hjf] with N h
        rw [div_le_iff₀ h.1]
        exact h.2.1.le
    have hjpos : ∀ᶠ N in atTop, 1 ≤ ⌈x * a N⌉₊ - 1 := hjtop.eventually_ge_atTop 1
    have h3 : Tendsto (fun N => a N * Q N (⌈x * a N⌉₊ - 1)) atTop (𝓝 (g x)) := by
      have h4 := hllt (fun N => ⌈x * a N⌉₊ - 1) hjN
      have h5 := (hg.tendsto x).comp hja
      have h6 := h4.add h5
      rw [zero_add] at h6
      refine h6.congr' (Eventually.of_forall fun N => ?_)
      simp only [Function.comp_apply]
      ring
    have hprod : Tendsto (fun N => (w (⌈x * a N⌉₊ - 1) / ((⌈x * a N⌉₊ - 1 : ℕ) : ℝ) ^ s) *
        (((⌈x * a N⌉₊ - 1 : ℕ) : ℝ) / a N) ^ s * (a N * Q N (⌈x * a N⌉₊ - 1))) atTop
        (𝓝 (L * x ^ s * g x)) :=
      ((hr.comp hjtop).mul (hja.rpow_const (p := s) (Or.inl hx.ne'))).mul h3
    rw [← mul_assoc]
    refine hprod.congr' ?_
    filter_upwards [hjf, hjN, hjpos] with N h hN hj1
    rw [stepFn_eval h.1 N _ _ h.2.1 h.2.2, ite_eq_left hN]
    have hj0 : (0 : ℝ) < ((⌈x * a N⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hj1
    have hjs : ((⌈x * a N⌉₊ - 1 : ℕ) : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hj0 s).ne'
    have has : a N ^ s ≠ 0 := (Real.rpow_pos_of_pos h.1 s).ne'
    have haN : a N ≠ 0 := h.1.ne'
    rw [Real.div_rpow hj0.le h.1.le, Real.rpow_sub h.1, Real.rpow_one]
    field_simp
  -- domination
  obtain ⟨B, hB⟩ := hr.bddAbove_range
  have hB'0 : (0 : ℝ) ≤ max B 0 := le_max_right _ _
  have hwB : ∀ k : ℕ, 1 ≤ k → w k ≤ max B 0 * (k : ℝ) ^ s := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hks : 0 < (k : ℝ) ^ s := Real.rpow_pos_of_pos hk0 s
    have h1 : w k / (k : ℝ) ^ s ≤ B := hB ⟨k, rfl⟩
    have h2 : w k / (k : ℝ) ^ s ≤ max B 0 := h1.trans (le_max_left _ _)
    rwa [div_le_iff₀ hks] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + (2 : ℝ) ^ (-s) := ⟨_, rfl⟩
  have h2s : 0 ≤ (2 : ℝ) ^ (-s) := Real.rpow_nonneg (by norm_num) _
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  have hE2 : (2 : ℝ) ^ (-s) ≤ E := by rw [hE]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = K * Real.exp c * (max B 0 * E + w 0) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = K * Real.exp c * w 0 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg hK.le (Real.exp_pos c).le)
      (add_nonneg (mul_nonneg hB'0 (by linarith)) (hw0 0))
  have hA'0 : 0 ≤ A' := by
    rw [hA']
    exact mul_nonneg (mul_nonneg hK.le (Real.exp_pos c).le) (hw0 0)
  have hGint : Integrable (fun x : ℝ => A * (x ^ s * Real.exp (-c * x)) + A' * Real.exp (-c * x))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : Integrable (fun x : ℝ => x ^ s * Real.exp (-c * x))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s) (p := 1) (b := c) hs
        zero_lt_one hc
      have h' : IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-c * x)) (Ioi 0) :=
        h.congr_fun (fun x _ => by simp only [Real.rpow_one]) measurableSet_Ioi
      exact h'
    have h2 : Integrable (fun x : ℝ => Real.exp (-c * x)) (volume.restrict (Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0
    exact (h1.const_mul A).add (h2.const_mul A')
  have hbound : ∀ᶠ N in atTop, ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖stepFn (a N) N (fun k => a N ^ (1 - s) * (w k * Q N k)) x‖ ≤
        A * (x ^ s * Real.exp (-c * x)) + A' * Real.exp (-c * x) := by
    filter_upwards [ha1, hdom] with N hN hdN
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have haN : 0 < a N := by linarith
    have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le s
    have hGx : 0 ≤ A * (x ^ s * Real.exp (-c * x)) + A' * Real.exp (-c * x) :=
      add_nonneg (mul_nonneg hA0 (mul_nonneg hxs (Real.exp_pos _).le))
        (mul_nonneg hA'0 (Real.exp_pos _).le)
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, (j : ℝ) < x * a N ∧ x * a N ≤ (j : ℝ) + 1 :=
      ⟨_, ceil_facts (mul_pos hx0 haN)⟩
    rw [stepFn_eval haN N _ j hj1 hj2]
    split_ifs with hjN
    · show ‖a N ^ (1 - s) * (w j * Q N j)‖ ≤ _
      have hwj := hw0 j
      have hQj := hQ0 N j
      have hQ := hdN j hjN
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg haN.le _) (mul_nonneg hwj hQj))]
      have hsplit : a N ^ (1 - s) * (w j * Q N j) = a N ^ (-s) * w j * (a N * Q N j) := by
        rw [show (1 : ℝ) - s = 1 + -s by ring, Real.rpow_add haN, Real.rpow_one]
        ring
      rw [hsplit]
      have hexp : Real.exp (-c * (j : ℝ) / a N) ≤ Real.exp c * Real.exp (-c * x) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have e1 : x - 1 / a N ≤ (j : ℝ) / a N := by
          rw [le_div_iff₀ haN, sub_mul, one_div_mul_cancel haN.ne']
          linarith
        have e2 : 1 / a N ≤ 1 := by
          rw [div_le_one haN]
          exact hN
        rw [mul_div_assoc]
        nlinarith [mul_le_mul_of_nonneg_left e1 hc.le, mul_le_mul_of_nonneg_left e2 hc.le]
      have hans : 0 ≤ a N ^ (-s) := Real.rpow_nonneg haN.le _
      have hP : a N ^ (-s) * w j ≤ max B 0 * E * x ^ s + w 0 * (1 + x ^ s) := by
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          have hxa : x * a N ≤ 1 := by simpa using hj2
          have hpre : a N ^ (-s) ≤ 1 + x ^ s := by
            rcases le_total 0 s with hs0 | hs0
            · have : a N ^ (-s) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
              linarith
            · have hxinv : x ≤ (a N)⁻¹ := by
                rw [← one_div, le_div_iff₀ haN]
                exact hxa
              have : a N ^ (-s) ≤ x ^ s := by
                rw [Real.rpow_neg haN.le, ← Real.inv_rpow haN.le]
                exact Real.rpow_le_rpow_of_nonpos hx0 hxinv hs0
              linarith
          calc a N ^ (-s) * w 0 ≤ (1 + x ^ s) * w 0 := mul_le_mul_of_nonneg_right hpre (hw0 0)
            _ = 0 + w 0 * (1 + x ^ s) := by ring
            _ ≤ max B 0 * E * x ^ s + w 0 * (1 + x ^ s) := by
                have := mul_nonneg (mul_nonneg hB'0 (by linarith : (0 : ℝ) ≤ E)) hxs
                linarith
        · have hjB := hwB j (by omega)
          have hj0' : (0 : ℝ) < j := by exact_mod_cast hj0
          have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
          have hja : (j : ℝ) / a N < x := by
            rw [div_lt_iff₀ haN]
            exact hj1
          have hja2 : x / 2 ≤ (j : ℝ) / a N := by
            rw [le_div_iff₀ haN, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
            linarith
          have hpow : ((j : ℝ) / a N) ^ s ≤ E * x ^ s := by
            rcases le_total 0 s with hs0 | hs0
            · calc ((j : ℝ) / a N) ^ s ≤ x ^ s :=
                    Real.rpow_le_rpow (div_nonneg hj0'.le haN.le) hja.le hs0
                _ ≤ E * x ^ s := le_mul_of_one_le_left hxs hE1
            · calc ((j : ℝ) / a N) ^ s ≤ (x / 2) ^ s :=
                    Real.rpow_le_rpow_of_nonpos (half_pos hx0) hja2 hs0
                _ = x ^ s * (2 : ℝ) ^ (-s) := by
                  rw [Real.div_rpow hx0.le (by norm_num : (0 : ℝ) ≤ 2),
                    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
                _ ≤ x ^ s * E := mul_le_mul_of_nonneg_left hE2 hxs
                _ = E * x ^ s := mul_comm _ _
          have hsplit2 : a N ^ (-s) * w j ≤ max B 0 * ((j : ℝ) / a N) ^ s := by
            rw [Real.div_rpow hj0'.le haN.le, Real.rpow_neg haN.le]
            calc (a N ^ s)⁻¹ * w j ≤ (a N ^ s)⁻¹ * (max B 0 * (j : ℝ) ^ s) :=
                  mul_le_mul_of_nonneg_left hjB (inv_nonneg.2 (Real.rpow_nonneg haN.le s))
              _ = max B 0 * ((j : ℝ) ^ s / a N ^ s) := by
                  rw [div_eq_mul_inv]
                  ring
          calc a N ^ (-s) * w j ≤ max B 0 * ((j : ℝ) / a N) ^ s := hsplit2
            _ ≤ max B 0 * (E * x ^ s) := mul_le_mul_of_nonneg_left hpow hB'0
            _ = max B 0 * E * x ^ s + 0 := by ring
            _ ≤ max B 0 * E * x ^ s + w 0 * (1 + x ^ s) := by
                have := mul_nonneg (hw0 0) (by linarith : (0 : ℝ) ≤ 1 + x ^ s)
                linarith
      calc a N ^ (-s) * w j * (a N * Q N j)
          ≤ a N ^ (-s) * w j * (K * (Real.exp c * Real.exp (-c * x))) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hans hwj)
            exact hQ.trans (mul_le_mul_of_nonneg_left hexp hK.le)
        _ ≤ (max B 0 * E * x ^ s + w 0 * (1 + x ^ s)) *
              (K * (Real.exp c * Real.exp (-c * x))) := by
            apply mul_le_mul_of_nonneg_right hP
            exact mul_nonneg hK.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = A * (x ^ s * Real.exp (-c * x)) + A' * Real.exp (-c * x) := by
            rw [hA, hA']
            ring
    · rw [norm_zero]
      exact hGx
  -- dominated convergence
  have hmeas : ∀ᶠ N in atTop, AEStronglyMeasurable
      (fun x => stepFn (a N) N (fun k => a N ^ (1 - s) * (w k * Q N k)) x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall fun N => (measurable_stepFn _ _ _).aestronglyMeasurable
  have hlim_ae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), Tendsto
      (fun N => stepFn (a N) N (fun k => a N ^ (1 - s) * (w k * Q N k)) x) atTop
      (𝓝 (L * (x ^ s * g x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hlim x hx
  have hDCT := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hGint hlim_ae
  rw [integral_const_mul] at hDCT
  exact hDCT.congr' hint

end StepFunctions

section Main

open Asymptotics BGW.StableTrees

/-- The local limit theorem along a sequence `k = N − j_N` (with `E[ρ] = 1`). -/
private theorem tendsto_llt_seq {α C : ℝ} (ρ : ℕ → ℝ)
    (hm : ∑' j : ℕ, (j : ℝ) * ρ j = 1)
    (hLLT : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |(Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α) *
          (if 0 ≤ k then PercolationLooptrees.walkProb ρ n k.toNat else 0) -
        PercolationLooptrees.p1 α ((k - n * ∑' j : ℕ, (j : ℝ) * ρ j) /
          ((Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α)))| ≤ ε)
    (j : ℕ → ℕ) (hj : ∀ᶠ N in atTop, j N ≤ N) :
    Tendsto (fun N : ℕ => explicitNorming α C N * PercolationLooptrees.walkProb ρ N (N - j N) -
      PercolationLooptrees.p1 α (-((j N : ℝ) / explicitNorming α C N))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hLLT (ε / 2) (half_pos hε), hj] with N hN hjN
  have h := hN ((N - j N : ℕ) : ℤ)
  have hk : (((N - j N : ℕ) : ℤ) : ℝ) - (N : ℝ) * ∑' i : ℕ, (i : ℝ) * ρ i = -(j N : ℝ) := by
    rw [hm]
    push_cast [Nat.cast_sub hjN]
    ring
  have ht : ((N - j N : ℕ) : ℤ).toNat = N - j N := by simp
  rw [hk, ht, ite_eq_left (show (0 : ℤ) ≤ ((N - j N : ℕ) : ℤ) by omega), neg_div] at h
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt h (half_lt_self hε)

/-- **Proposition 6.3** (corrected), with the proved inputs (Theorem 6.4, Lemma 6.5, Lemma 6.1,
Lemma 6.2) as hypotheses. -/
theorem main {α β C κ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hβ : α < β) (hC : 0 < C)
    (hκ : 0 < κ) (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * ρ k) 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α)))
    (φ : ℕ → ℝ) (hφ0 : ∀ k, 0 ≤ φ k) (hφ : IsEquivalent atTop φ (fun k : ℕ => κ * (k : ℝ) ^ β))
    (hLLT : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |(Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α) *
          (if 0 ≤ k then PercolationLooptrees.walkProb ρ n k.toNat else 0) -
        PercolationLooptrees.p1 α ((k - n * ∑' j : ℕ, (j : ℝ) * ρ j) /
          ((Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α)))| ≤ ε)
    (h65 : (∀ n : ℕ, 1 ≤ n → PercolationLooptrees.gwSizeProb ρ n =
        PercolationLooptrees.walkProb ρ n (n - 1) / n) ∧
      (∀ (F : ℕ → ℝ), (∀ k, 0 ≤ F k) → ∀ n : ℕ, 1 ≤ n → 0 < PercolationLooptrees.gwSizeProb ρ n →
        PercolationLooptrees.gwAdditive ρ F n / PercolationLooptrees.gwSizeProb ρ n =
          n * ((∑ k ∈ Finset.range n, F k * ρ k *
              PercolationLooptrees.walkProb ρ (n - 1) (n - 1 - k)) /
            PercolationLooptrees.walkProb ρ n (n - 1))))
    (hp10 : PercolationLooptrees.p1 α 0 = 1 / |Real.Gamma (-1 / α)|)
    (hmom : ∀ b : ℝ, 0 < b → ∫ x in Set.Ioi (0 : ℝ), x ^ b * PercolationLooptrees.p1 α (-x) =
      Real.Gamma b / Real.Gamma (b / α)) :
    IsEquivalent atTop (PercolationLooptrees.gwSizeProb ρ)
        (fun n : ℕ => 1 / (|Real.Gamma (-1 / α)| * (Real.Gamma (-α) * C) ^ (1 / α)) *
          (n : ℝ) ^ (-1 - 1 / α)) ∧
      IsEquivalent atTop (fun n : ℕ => PercolationLooptrees.gwAdditive ρ φ n /
          PercolationLooptrees.gwSizeProb ρ n)
        (fun n : ℕ => κ * C * ((Real.Gamma (-α) * C) ^ (1 / α)) ^ (β - α - 1 + 1) *
          (Real.Gamma (1 + (β - α - 1)) / (α * Real.Gamma (1 + (β - α - 1) / α))) *
          |Real.Gamma (-1 / α)| * (n : ℝ) ^ (β / α)) ∧
      IsEquivalent atTop (PercolationLooptrees.gwAdditive ρ φ)
        (fun n : ℕ => κ * C * ((Real.Gamma (-α) * C) ^ (1 / α)) ^ (β - α - 1) *
          (Real.Gamma (1 + (β - α - 1)) / (α * Real.Gamma (1 + (β - α - 1) / α))) *
          (n : ℝ) ^ ((β - α - 1) / α)) := by
  have hα0 : 0 < α := by linarith
  have hθ : 1 < α ∧ α ≤ 2 := ⟨hα1, hα2.le⟩
  have hGα : 0 < Real.Gamma (-α) := gamma_neg_pos hα1 hα2
  have hm : ∑' j : ℕ, (j : ℝ) * ρ j = 1 := hcrit.tsum_eq
  have hGam : Real.Gamma (-1 / α) ≠ 0 := by
    intro h0
    have hne : -1 / α ≠ 0 := (div_neg_of_neg_of_pos (by norm_num) hα0).ne
    have h1 := Real.Gamma_add_one hne
    rw [h0, mul_zero] at h1
    have h2 : -1 < -1 / α := by
      rw [lt_div_iff₀ hα0]
      linarith
    have h3 : 0 < Real.Gamma (-1 / α + 1) := Real.Gamma_pos_of_pos (by linarith)
    linarith
  have hGabs : 0 < |Real.Gamma (-1 / α)| := abs_pos.2 hGam
  have hp0pos : 0 < PercolationLooptrees.p1 α 0 := by
    rw [hp10]
    exact div_pos one_pos hGabs
  have hcont : Continuous (fun y : ℝ => PercolationLooptrees.p1 α (-y)) :=
    (Scalar.continuous_stableDensity hθ).comp continuous_neg
  generalize hD : (Real.Gamma (-α) * C) ^ (1 / α) = D
  generalize hs_def : β - α - 1 = s
  generalize hM_def : Real.Gamma (1 + s) / (α * Real.Gamma (1 + s / α)) = M
  have hDpos : 0 < D := by
    rw [← hD]
    exact Real.rpow_pos_of_pos (mul_pos hGα hC) _
  have hs : -1 < s := by
    rw [← hs_def]
    linarith
  have hsα : -1 < s / α := by
    rw [lt_div_iff₀ hα0]
    linarith
  have hMpos : 0 < M := by
    rw [← hM_def]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos hα0 (Real.Gamma_pos_of_pos (by linarith)))
  have hexpl : ∀ n : ℕ, explicitNorming α C n = D * (n : ℝ) ^ (1 / α) := fun n => by
    rw [← hD]
    rfl
  have ha_top : Tendsto (explicitNorming α C) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / α)) atTop atTop :=
      (tendsto_rpow_atTop (div_pos one_pos hα0)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul_atTop hDpos
    refine h2.congr' (Eventually.of_forall fun n => ?_)
    exact (hexpl n).symm
  -- the local limit at `k = n − 1`
  have hi : Tendsto (fun n : ℕ => explicitNorming α C n * PercolationLooptrees.walkProb ρ n (n - 1))
      atTop (𝓝 (PercolationLooptrees.p1 α 0)) := by
    have h1 := tendsto_llt_seq ρ hm hLLT (fun _ => 1) (eventually_ge_atTop 1)
    have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / explicitNorming α C n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ha_top
    have h4 := (hcont.tendsto 0).comp h3
    simp only [neg_zero] at h4
    have h5 := h1.add h4
    rw [zero_add] at h5
    refine h5.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_one]
    ring
  -- (i)
  have hpart1 : IsEquivalent atTop (PercolationLooptrees.gwSizeProb ρ)
      (fun n : ℕ => 1 / (|Real.Gamma (-1 / α)| * D) * (n : ℝ) ^ (-1 - 1 / α)) := by
    have hnz : ∀ᶠ n : ℕ in atTop,
        1 / (|Real.Gamma (-1 / α)| * D) * (n : ℝ) ^ (-1 - 1 / α) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact (mul_pos (div_pos one_pos (mul_pos hGabs hDpos)) (Real.rpow_pos_of_pos hn0 _)).ne'
    refine (isEquivalent_iff_tendsto_one hnz).2 ?_
    have hlim := hi.div_const (PercolationLooptrees.p1 α 0)
    rw [div_self hp0pos.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    show _ = PercolationLooptrees.gwSizeProb ρ n /
      (1 / (|Real.Gamma (-1 / α)| * D) * (n : ℝ) ^ (-1 - 1 / α))
    rw [h65.1 n hn, hp10, hexpl n, show (-1 - 1 / α) = -(1 + 1 / α) by ring,
      Real.rpow_neg hn0.le, Real.rpow_add hn0, Real.rpow_one]
    have h1 : (n : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have h2 : (n : ℝ) ≠ 0 := hn0.ne'
    have h3 : |Real.Gamma (-1 / α)| ≠ 0 := hGabs.ne'
    have h4 : D ≠ 0 := hDpos.ne'
    field_simp
  -- the weights `φ(k) ρ_k ∼ κ C k^s`
  have hr : Tendsto (fun k : ℕ => φ k * ρ k / (k : ℝ) ^ s) atTop (𝓝 (κ * C)) := by
    have he : IsEquivalent atTop (fun k : ℕ => φ k * ρ k) (fun k : ℕ => κ * C * (k : ℝ) ^ s) := by
      refine (hφ.mul htail).congr_right ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      show κ * (k : ℝ) ^ β * (C * (k : ℝ) ^ (-1 - α)) = κ * C * (k : ℝ) ^ s
      rw [← hs_def, show β - α - 1 = β + (-1 - α) by ring, Real.rpow_add hk0]
      ring
    have hnz : ∀ᶠ k : ℕ in atTop, κ * C * (k : ℝ) ^ s ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      exact (mul_pos (mul_pos hκ hC) (Real.rpow_pos_of_pos hk0 s)).ne'
    have h1 := ((isEquivalent_iff_tendsto_one hnz).1 he).const_mul (κ * C)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hks : (k : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hk0 s).ne'
    have hκ' : κ ≠ 0 := hκ.ne'
    have hC' : C ≠ 0 := hC.ne'
    show κ * C * (φ k * ρ k / (κ * C * (k : ℝ) ^ s)) = φ k * ρ k / (k : ℝ) ^ s
    field_simp
  -- `x a_N ≤ N` eventually
  have hsmall : ∀ x : ℝ, 0 < x → ∀ᶠ N : ℕ in atTop, x * explicitNorming α C N ≤ N := by
    intro x hx
    have hexp : 0 < 1 - 1 / α := by
      rw [sub_pos, div_lt_one hα0]
      exact hα1
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 - 1 / α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (x * D)
    rw [mul_zero] at h2
    filter_upwards [h2.eventually (eventually_le_nhds one_pos), eventually_ge_atTop 1] with N hN hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have key : (N : ℝ) ^ (1 / α) = (N : ℝ) ^ (-(1 - 1 / α)) * N := by
      rw [← Real.rpow_add_one hN0.ne']
      congr 1
      ring
    rw [hexpl N, key]
    calc x * (D * ((N : ℝ) ^ (-(1 - 1 / α)) * N))
        = (x * D * (N : ℝ) ^ (-(1 - 1 / α))) * N := by ring
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right hN hN0.le
      _ = N := one_mul _
  have hMint : ∫ x in Set.Ioi (0 : ℝ), x ^ s * PercolationLooptrees.p1 α (-x) = M := by
    rw [← hM_def]
    exact integral_moment hα1 hα2 hs hmom
  obtain ⟨K, c, hK, hc, hdom⟩ := exists_walkProb_bound hα1 hα2 hC ρ hρ0 hρ1 hcrit htail
  have hS : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N + 1),
      φ k * ρ k * PercolationLooptrees.walkProb ρ N (N - k)) / explicitNorming α C N ^ s) atTop
      (𝓝 (κ * C * ∫ x in Set.Ioi (0 : ℝ), x ^ s * PercolationLooptrees.p1 α (-x))) :=
    main_limit hs (explicitNorming α C) ha_top hsmall (fun k => φ k * ρ k)
      (fun k => mul_nonneg (hφ0 k) (hρ0 k)) hr
      (fun N k => PercolationLooptrees.walkProb ρ N (N - k))
      (fun N k => walkProb_nonneg hρ0 N (N - k)) (fun y => PercolationLooptrees.p1 α (-y)) hcont
      (fun j hj => tendsto_llt_seq ρ hm hLLT j hj) K c hK hc hdom
  rw [hMint] at hS
  have hratio : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / n) ^ (s / α)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp
    have h2 := h0.rpow_const (p := s / α) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h2
  have hwpos : ∀ᶠ n : ℕ in atTop, 0 < PercolationLooptrees.walkProb ρ n (n - 1) := by
    filter_upwards [hi.eventually (eventually_gt_nhds hp0pos), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have ha : 0 < explicitNorming α C n := by
      rw [hexpl n]
      exact mul_pos hDpos (Real.rpow_pos_of_pos hn0 _)
    exact pos_of_mul_pos_right hn ha.le
  have hgwpos : ∀ᶠ n : ℕ in atTop, 0 < PercolationLooptrees.gwSizeProb ρ n := by
    filter_upwards [hwpos, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [h65.1 n hn1]
    exact div_pos hn hn0
  have hgwT : ∀ᶠ n : ℕ in atTop, PercolationLooptrees.gwAdditive ρ φ n =
      ∑ k ∈ Finset.range n, φ k * ρ k * PercolationLooptrees.walkProb ρ (n - 1) (n - 1 - k) := by
    filter_upwards [hwpos, hgwpos, eventually_ge_atTop 1] with n hw hg hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
    have hw' : PercolationLooptrees.walkProb ρ n (n - 1) ≠ 0 := hw.ne'
    have h := h65.2 φ hφ0 n hn1 hg
    rw [div_eq_iff hg.ne', h65.1 n hn1] at h
    rw [h]
    field_simp
  -- (iii)
  have hpart3 : IsEquivalent atTop (PercolationLooptrees.gwAdditive ρ φ)
      (fun n : ℕ => κ * C * D ^ s * M * (n : ℝ) ^ (s / α)) := by
    have hL : 0 < κ * C * M := mul_pos (mul_pos hκ hC) hMpos
    have hnz : ∀ᶠ n : ℕ in atTop, κ * C * D ^ s * M * (n : ℝ) ^ (s / α) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact (mul_pos (mul_pos (mul_pos (mul_pos hκ hC) (Real.rpow_pos_of_pos hDpos s)) hMpos)
        (Real.rpow_pos_of_pos hn0 _)).ne'
    refine (isEquivalent_iff_tendsto_one hnz).2 ?_
    have hu := hS.comp (tendsto_sub_atTop_nat 1)
    have hlim := (hu.mul hratio).div_const (κ * C * M)
    rw [mul_one, div_self hL.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hgwT] with n hn hT
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hN0 : (0 : ℝ) < N := by
      have : 1 ≤ N := by omega
      exact_mod_cast this
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
    rw [Nat.add_sub_cancel] at hT
    show (∑ k ∈ Finset.range (N + 1 - 1 + 1), φ k * ρ k *
        PercolationLooptrees.walkProb ρ (N + 1 - 1) (N + 1 - 1 - k)) /
        explicitNorming α C (N + 1 - 1) ^ s *
          (((N + 1 - 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (s / α) /
        (κ * C * M) = PercolationLooptrees.gwAdditive ρ φ (N + 1) /
          (κ * C * D ^ s * M * ((N + 1 : ℕ) : ℝ) ^ (s / α))
    rw [Nat.add_sub_cancel, hT, hexpl N, Real.mul_rpow hDpos.le (Real.rpow_nonneg hN0.le _),
      ← Real.rpow_mul hN0.le, Real.div_rpow hN0.le hN1.le, show 1 / α * s = s / α by ring]
    have h1 : (N : ℝ) ^ (s / α) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
    have h2 : ((N + 1 : ℕ) : ℝ) ^ (s / α) ≠ 0 := (Real.rpow_pos_of_pos hN1 _).ne'
    have h3 : D ^ s ≠ 0 := (Real.rpow_pos_of_pos hDpos s).ne'
    have h4 : κ ≠ 0 := hκ.ne'
    have h5 : C ≠ 0 := hC.ne'
    have h6 : M ≠ 0 := hMpos.ne'
    field_simp
  -- (ii) = (iii)/(i)
  have hpart2 : IsEquivalent atTop (fun n : ℕ => PercolationLooptrees.gwAdditive ρ φ n /
      PercolationLooptrees.gwSizeProb ρ n)
      (fun n : ℕ => κ * C * D ^ (s + 1) * M * |Real.Gamma (-1 / α)| * (n : ℝ) ^ (β / α)) := by
    refine (hpart3.div hpart1).congr_right ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    show κ * C * D ^ s * M * (n : ℝ) ^ (s / α) /
        (1 / (|Real.Gamma (-1 / α)| * D) * (n : ℝ) ^ (-1 - 1 / α)) =
      κ * C * D ^ (s + 1) * M * |Real.Gamma (-1 / α)| * (n : ℝ) ^ (β / α)
    have h4 : α ≠ 0 := hα0.ne'
    have hβα : β / α = s / α - (-1 - 1 / α) := by
      rw [← hs_def]
      field_simp
      ring
    rw [Real.rpow_add_one hDpos.ne', hβα, Real.rpow_sub hn0 (s / α) (-1 - 1 / α)]
    have h1 : (n : ℝ) ^ (-1 - 1 / α) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have h2 : |Real.Gamma (-1 / α)| ≠ 0 := hGabs.ne'
    have h3 : D ≠ 0 := hDpos.ne'
    generalize (n : ℝ) ^ (-1 - 1 / α) = Y at h1 ⊢
    generalize (n : ℝ) ^ (s / α) = X
    generalize |Real.Gamma (-1 / α)| = G at h2 ⊢
    field_simp
  exact ⟨hpart1, hpart2, hpart3⟩

end Main

end PercolationLooptrees.Proofs.Proposition6_3
