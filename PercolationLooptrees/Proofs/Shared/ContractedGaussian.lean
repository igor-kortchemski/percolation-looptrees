module

public import PercolationLooptrees.Proofs.Shared.ContractedCoding
public import PercolationLooptrees.Proofs.Shared.CircleBound
public import BGW.Combinatorics.Dissection.GaussianLimit
public import BGW.ContinuumTrees.CodingGHCompat
public import BGW.StableTrees.BrownianPair
public import Looptrees.Proofs.Corollary1_3AuxDist
public import BGW.Looptrees.GaussianCRT
public import BGW.Probability.SkorokhodLift
public import BGW.Skorokhod.ContinuousEmbedding
public import BGW.Probability.WeakConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Gaussian heights for contracted looptrees

The difference between the two cycle costs is a bounded function of the spine step.
Its degree average determines the change in the CRT scaling constant. The GH comparison and
exact-tree coupling adapt the corresponding Gaussian CRT arguments in BGW.
-/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.Looptrees BGW.Spine BGW.StableTrees BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace PercolationLooptrees.Proofs.ContractedGaussian

open ContractedCoding

/-- The one-step decrease in cycle distance after contraction. -/
def cycleLoss (st : SpineStep) : ℕ :=
  if st.1.1 - st.1.2 < st.1.2 then 1 else 0

private theorem spineLoopHeight_eq_contracted_add_loss (st : SpineStep) :
    spineLoopHeight st = spineContractedHeight st + cycleLoss st := by
  rw [spineLoopHeight_eq_min]
  unfold spineContractedHeight cycleLoss
  split_ifs <;> omega

private theorem cycleLoss_le_one (st : SpineStep) : cycleLoss st ≤ 1 := by
  unfold cycleLoss
  split_ifs <;> omega

private def degreeCycleLoss (k : ℕ) : ℕ :=
  ∑ j : Fin k, cycleLoss ⟨(k, j.1 + 1), by omega⟩

private theorem degreeCycleLoss_eq (k : ℕ) :
    degreeCycleLoss k = (k + 1) / 2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [degreeCycleLoss]
  | one => simp [degreeCycleLoss, cycleLoss]
  | more k ih _ =>
      unfold degreeCycleLoss
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      have hmiddle :
          (∑ j : Fin k, cycleLoss ⟨(k + 2, j.1 + 1 + 1), by omega⟩) =
            degreeCycleLoss k := by
        unfold degreeCycleLoss
        apply Finset.sum_congr rfl
        intro j _
        change (if k + 2 - (j.1 + 1 + 1) < j.1 + 1 + 1 then 1 else 0) =
          if k - (j.1 + 1) < j.1 + 1 then 1 else 0
        split_ifs <;> (first | rfl | omega)
      have hfirst : cycleLoss ⟨(k + 2, 0 + 1), by omega⟩ = 0 := by
        change (if k + 2 - 1 < 1 then 1 else 0) = 0
        exact ite_eq_right (by omega)
      have hlast : cycleLoss ⟨(k + 2, k + 1 + 1), by omega⟩ = 1 := by
        change (if k + 2 - (k + 1 + 1) < k + 1 + 1 then 1 else 0) = 1
        exact ite_eq_left (by omega)
      rw [hfirst, hlast, hmiddle, ih]
      omega

/-- The probability loss on a spine step is centered by its critical size-biased mean. -/
def lossDefect (μ : PMF ℕ) (st : SpineStep) : ℝ :=
  (cycleLoss st : ℝ) - (1 - evenMass μ / 2)

private theorem abs_lossDefect_le_one (μ : PMF ℕ) (st : SpineStep) :
    |lossDefect μ st| ≤ 1 := by
  have hm₀ : 0 ≤ evenMass μ := measureReal_nonneg
  have hm₁ : evenMass μ ≤ 1 := measureReal_le_one
  have hs : (cycleLoss st : ℝ) ≤ 1 := by exact_mod_cast cycleLoss_le_one st
  rw [lossDefect, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (cycleLoss st)]

/-- The centered contracted cycle cost. -/
def contractedDefect (μ : PMF ℕ) (st : SpineStep) : ℝ :=
  (spineContractedHeight st : ℝ) - (spineRight st : ℝ) / 2 - evenMass μ / 4

private theorem contractedDefect_eq (μ : PMF ℕ) (st : SpineStep) :
    contractedDefect μ st = loopDefect μ st - lossDefect μ st := by
  rw [contractedDefect, loopDefect, lossDefect, spineLoopHeight_eq_contracted_add_loss]
  push_cast
  ring

private theorem critical_of_hasSum (μ : PMF ℕ)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1) : IsCritical μ := by
  unfold IsCritical
  have heq (k : ℕ) :
      (k : ℝ≥0∞) * μ k = ENNReal.ofReal ((k : ℝ) * (μ k).toReal) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg) hcrit.summable,
    hcrit.tsum_eq, ENNReal.ofReal_one]

private theorem hasSum_pmf_real_set (μ : PMF ℕ) (S : Set ℕ) :
    HasSum (S.indicator (fun k => (μ k).toReal)) (μ.toMeasure.real S) := by
  have hsum : Summable (fun k => (μ k).toReal) := by
    apply ENNReal.summable_toReal
    rw [PMF.tsum_coe]
    exact ENNReal.one_ne_top
  have heval : (∑' k, S.indicator (fun k => (μ k).toReal) k) = μ.toMeasure.real S := by
    calc
      _ = ∑' k : S, (μ k.1).toReal :=
        (@tsum_subtype ℝ ℕ _ _ S (fun k => (μ k).toReal)).symm
      _ = ∑' k : S, μ.toMeasure.real {k.1} := by
        apply tsum_congr
        intro k
        change (μ k.1).toReal = (μ.toMeasure {k.1}).toReal
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      _ = ∑' k : S, μ.toMeasure.real {k.1} • (1 : ℝ) := by
        apply tsum_congr
        intro k
        rw [smul_eq_mul, mul_one]
      _ = ∫ _k in S, (1 : ℝ) ∂μ.toMeasure := by
        rw [setIntegral_countable (fun _ : ℕ => (1 : ℝ)) S.to_countable
          (integrable_const (1 : ℝ)).integrableOn]
      _ = _ := by simp
  rw [← heval]
  exact (hsum.indicator S).hasSum

private def degreeLossDefect (μ : PMF ℕ) (k : ℕ) : ℝ :=
  ∑ j : Fin k, lossDefect μ ⟨(k, j.1 + 1), by omega⟩

private theorem degreeLossDefect_eq (μ : PMF ℕ) (k : ℕ) :
    degreeLossDefect μ k = ((k : ℝ) + (if Odd k then 1 else 0)) / 2 -
      k * (1 - evenMass μ / 2) := by
  have hcast : ((degreeCycleLoss k : ℕ) : ℝ) =
      ((k : ℝ) + (if Odd k then 1 else 0)) / 2 := by
    rw [degreeCycleLoss_eq]
    split_ifs with hk
    · rw [Nat.odd_iff] at hk
      have h : 2 * ((k + 1) / 2) = k + 1 := by omega
      exact (eq_div_iff (by norm_num)).2 (by exact_mod_cast (mul_comm _ _).trans h)
    · rw [Nat.odd_iff] at hk
      have h : 2 * ((k + 1) / 2) = k := by omega
      rw [add_zero]
      exact (eq_div_iff (by norm_num)).2 (by exact_mod_cast (mul_comm _ _).trans h)
  simp only [degreeLossDefect, lossDefect, Finset.sum_sub_distrib,
    ← Nat.cast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (degreeCycleLoss k : ℝ) - _ = _
  rw [hcast, mul_sub]

private theorem hasSum_degreeLossDefect (μ : PMF ℕ)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1) :
    HasSum (fun k : ℕ => (μ k).toReal * degreeLossDefect μ k) 0 := by
  have hoddCompl : {k : ℕ | Odd k} = {k : ℕ | Even k}ᶜ := by
    ext k
    simp [Nat.not_even_iff_odd]
  have hoddMass : μ.toMeasure.real {k : ℕ | Odd k} = 1 - evenMass μ := by
    rw [hoddCompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ, evenMass]
  have hodd := hasSum_pmf_real_set μ {k | Odd k}
  rw [hoddMass] at hodd
  have hsum := ((hcrit.add hodd).mul_left (1 / 2)).sub
    (hcrit.mul_left (1 - evenMass μ / 2))
  rw [show (1 / 2 : ℝ) * (1 + (1 - evenMass μ)) - (1 - evenMass μ / 2) * 1 = 0 by ring] at hsum
  apply hsum.congr
  intro t
  apply Finset.sum_congr rfl
  intro k _
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, degreeLossDefect_eq]
  split_ifs <;> ring

/-- Subtracting the bounded spine loss gives the contracted height at every DFS vertex. -/
theorem contractedHeight_residual (μ : PMF ℕ) (τ : PlaneTree) (i : Fin τ.size) :
    (contractedHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
        evenMass μ / 4 * (τ.height i : ℝ) =
      (loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
        (1 - evenMass μ / 4) * (τ.height i : ℝ) -
        (((trunkSteps τ (τ.dfsEquiv i).1).map (lossDefect μ)).sum : ℝ) := by
  rw [contractedHeight_eq_sum_trunkSteps, loopHeight_eq_sum_trunkSteps,
    height_eq_length_trunkSteps]
  suffices ∀ s : List SpineStep,
      ((s.map spineLoopHeight).sum : ℝ) = ((s.map spineContractedHeight).sum : ℝ) +
        (1 - evenMass μ / 2) * (s.length : ℝ) + (s.map (lossDefect μ)).sum by
    linarith [this (trunkSteps τ (τ.dfsEquiv i).1)]
  intro s
  induction s with
  | nil => simp
  | cons st s ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
      rw [spineLoopHeight_eq_contracted_add_loss, Nat.cast_add, lossDefect]
      linarith

private def stepEquiv : SpineStep ≃ Σ k : ℕ, Fin k where
  toFun p := ⟨p.1.1, ⟨p.1.2 - 1, by omega⟩⟩
  invFun p := ⟨(p.1, p.2.1 + 1), by omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Nat.sub_add_cancel p.2.1
  right_inv := by
    rintro ⟨k, j⟩
    apply Sigma.ext rfl
    simp

private theorem integral_lossDefect (μ : PMF ℕ)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤) :
    ∫ st, lossDefect μ st ∂(spineStepLaw μ.toMeasure hm0 hmfin).toMeasure = 0 := by
  let ν := spineStepLaw μ.toMeasure hm0 hmfin
  have hm := (isCritical_iff_offspringMean_eq_one μ).mp (critical_of_hasSum μ hcrit)
  have hatom (st : SpineStep) : ν st = μ st.1.1 := by
    simp [ν, hm, PMF.toMeasure_apply_singleton]
  let g : SpineStep → ℝ := fun st => (μ st.1.1).toReal * lossDefect μ st
  have hint : Integrable (lossDefect μ) ν.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun st => by simpa only [Real.norm_eq_abs] using abs_lossDefect_le_one μ st)
  change ∫ st, lossDefect μ st ∂ν.toMeasure = 0
  rw [PMF.integral_eq_tsum ν _ hint]
  have hg : Summable g := by
    have hs : Summable (fun st => (ν st).toReal) := by
      apply ENNReal.summable_toReal
      rw [PMF.tsum_coe]
      exact ENNReal.one_ne_top
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
    intro st
    change ‖(μ st.1.1).toReal * lossDefect μ st‖ ≤ (ν st).toReal
    rw [hatom, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_lossDefect_le_one μ st)
  simp_rw [smul_eq_mul, hatom]
  change (∑' st, g st) = 0
  rw [← stepEquiv.symm.tsum_eq g]
  change (∑' x, (g ∘ stepEquiv.symm) x) = 0
  rw [(stepEquiv.symm.summable_iff.mpr hg).tsum_sigma]
  simpa only [tsum_fintype, g, stepEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply, Finset.mul_sum,
    degreeLossDefect] using (hasSum_degreeLossDefect μ hcrit).tsum_eq

private theorem loss_trunk_tail (μ : PMF ℕ)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1)
    (h : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (criticalTrunkStarLaw μ (critical_of_hasSum μ hcrit) h).real
      {x | a < |∑ i : Fin h, lossDefect μ (x i)|} ≤
      2 * Real.exp (-a ^ 2 / (2 * h)) := by
  have hm := (isCritical_iff_offspringMean_eq_one μ).mp (critical_of_hasSum μ hcrit)
  let ν := spineStepLaw μ.toMeasure (by rw [hm]; exact one_ne_zero)
    (by rw [hm]; exact ENNReal.one_ne_top)
  let P := Measure.pi (fun _ : Fin h => ν.toMeasure)
  let X (i : Fin h) (x : Fin h → SpineStep) := lossDefect μ (x i)
  have hmX (i : Fin h) : AEMeasurable (X i) P :=
    (measurable_of_countable _).aemeasurable
  have hcenter (i : Fin h) : ∫ x, X i x ∂P = 0 := by
    dsimp [X, P]
    rw [integral_comp_eval (measurable_of_countable _).aestronglyMeasurable]
    exact integral_lossDefect μ hcrit _ _
  have hX (i : Fin h) : HasSubgaussianMGF (X i) 1 P := by
    have hb : ∀ᵐ x ∂P, X i x ∈ Icc (-1 : ℝ) 1 :=
      ae_of_all _ fun x => abs_le.mp (abs_lossDefect_le_one μ (x i))
    have hc : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      norm_num [show (1 : ℝ) - (-1) = 2 by norm_num]
    simpa only [hc] using hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hmX i) hb (hcenter i)
  have hind : iIndepFun X P :=
    iIndepFun_pi (fun _ => (measurable_of_countable _).aemeasurable)
  have hsum : HasSubgaussianMGF (fun x => ∑ i, X i x) (h : ℝ≥0) P := by
    simpa using HasSubgaussianMGF.sum_of_iIndepFun hind
      (s := Finset.univ) (c := fun _ => 1) (fun i _ => hX i)
  have hu := hsum.measure_ge_le ha
  have hl := hsum.neg.measure_ge_le ha
  simp only [Pi.neg_apply] at hl
  have hP : criticalTrunkStarLaw μ (critical_of_hasSum μ hcrit) h = P := by
    apply Measure.ext_of_singleton
    intro x
    rw [criticalTrunkStarLaw_apply_singleton]
    simp only [P, Measure.pi_singleton, trunkWeight, List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro i _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [ν, hm, PMF.toMeasure_apply_singleton]
  rw [hP]
  change P.real {x | a < |∑ i, X i x|} ≤ _
  calc
    _ ≤ P.real ({x | a ≤ ∑ i, X i x} ∪ {x | a ≤ -∑ i, X i x}) := by
      refine measureReal_mono ?_ (measure_ne_top P _)
      intro x hx
      change a < |∑ i, X i x| at hx
      rcases lt_abs.mp hx with hp | hn
      · exact Or.inl hp.le
      · exact Or.inr (show a ≤ -∑ i, X i x from by linarith)
    _ ≤ _ := (measureReal_union_le _ _).trans (by push_cast at hu hl; linarith)

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace
open BGW.StableTrees.DiscreteForest

private theorem exactPlaneTreeLaw_apply (μ : PMF ℕ) {n : ℕ} (hn : Admissible μ n)
    (A : Set PlaneTree) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree) A =
      ∑' τ : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.toLocallyFinite} *
          Set.indicator A 1 τ.1 := by
  change Measure.map finiteTreeOrLeaf (exactTreeLaw μ n : Measure Tree) A = _
  rw [Measure.map_apply measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
  have he : finiteTreeOrLeaf ⁻¹' A =ᵐ[(exactTreeLaw μ n : Measure Tree)]
      PlaneTree.toLocallyFinite '' A := by
    filter_upwards [ae_exactTreeLaw_finite_size hn] with τ hτ
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff τ).mpr hτ.1
    simp only [mem_preimage, finiteTreeOrLeaf_toLocallyFinite]
    apply propext
    refine ⟨fun ht => ⟨t, ht, rfl⟩, ?_⟩
    rintro ⟨s, hs, hst⟩
    have heq : s = t := by
      simpa only [finiteTreeOrLeaf_toLocallyFinite] using congrArg finiteTreeOrLeaf hst
    exact heq ▸ hs
  rw [measure_congr he, exactTreeLaw_toMeasure μ n hn, cond_sizeEvent_image_eq_tsum]

private theorem measure_eq_tsum_indicator {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Countable Ω] (P : Measure Ω) (A : Set Ω) :
    P A = ∑' x : Ω, P {x} * Set.indicator A 1 x := by
  conv_lhs => rw [← Measure.sum_smul_dirac P]
  rw [Measure.sum_apply _ A.to_countable.measurableSet]
  apply tsum_congr
  intro x
  rw [Measure.smul_apply, Measure.dirac_apply' _ A.to_countable.measurableSet, smul_eq_mul]

/-- A union bound over the trunks at heights at most `H`, using the exact-size trunk atom. -/
private theorem short_trunk_event_le (μ : PMF ℕ) (hc : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n) (H : ℕ) (E : List SpineStep → Prop) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree)
        {τ | ∃ v : τ.Vertex, (trunkSteps τ v.1).length ≤ H ∧ E (trunkSteps τ v.1)} ≤
      (∑' h : Fin (H + 1), criticalTrunkStarLaw μ hc h.1 {x | E (List.ofFn x)}) /
        bienaymeLaw μ.toMeasure (sizeEvent n) := by
  let I := Σ h : Fin (H + 1), Fin h.1 → SpineStep
  let A : Set PlaneTree :=
    {τ | ∃ v : τ.Vertex, (trunkSteps τ v.1).length ≤ H ∧ E (trunkSteps τ v.1)}
  let w (τ : PlaneTree) := (bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}
  let count (τ : PlaneTree) (x : I) :=
    (Finset.univ.filter fun v : τ.Vertex => trunkSteps τ v.1 = List.ofFn x.2).card
  let e (x : I) : ℝ≥0∞ := if E (List.ofFn x.2) then 1 else 0
  have hn0 : n ≠ 0 := by
    intro hz
    exact hn (by simp [hz, sizeEvent_zero])
  have hatom (x : I) :
      (∑' τ : {t : PlaneTree // t.size = n}, w τ.1 * count τ.1 x) ≤
        criticalTrunkStarLaw μ hc x.1.1 {x.2} / bienaymeLaw μ.toMeasure (sizeEvent n) := by
    have hh := exactUniformVertex_trunkSteps_eq hc hn x.2
    have hcancel : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hn0) (ENNReal.natCast_ne_top _)
    change (n : ℝ≥0∞)⁻¹ * (∑' τ : {t : PlaneTree // t.size = n}, w τ.1 * count τ.1 x) =
      _ at hh
    calc
      _ = (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ *
          (∑' τ : {t : PlaneTree // t.size = n}, w τ.1 * count τ.1 x)) := by
        rw [← mul_assoc, hcancel, one_mul]
      _ ≤ _ := by
        rw [hh, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hn)]
        simp only [← mul_assoc, hcancel, one_mul, ENNReal.div_eq_inv_mul]
        exact (mul_le_mul' (show _ ≤ _ from le_rfl) (Scalar.forestWeight_le_one μ _ _)).trans_eq
          (mul_one _)
  change (exactPlaneTreeLaw μ n : Measure PlaneTree) A ≤ _
  rw [exactPlaneTreeLaw_apply μ hn A]
  calc
    _ ≤ ∑' τ : {t : PlaneTree // t.size = n}, ∑' x : I, e x * (w τ.1 * count τ.1 x) := by
      apply ENNReal.tsum_le_tsum
      intro τ
      by_cases ht : τ.1 ∈ A
      · rw [Set.indicator_of_mem ht, Pi.one_apply, mul_one]
        obtain ⟨v, hv, hEv⟩ := ht
        let s := trunkSteps τ.1 v.1
        let x : I := ⟨⟨s.length, Nat.lt_succ_of_le hv⟩, (List.equivSigmaTuple s).2⟩
        have hx : List.ofFn x.2 = s := List.equivSigmaTuple.symm_apply_apply s
        have hc' : 1 ≤ count τ.1 x := by
          apply Finset.one_le_card.mpr
          exact ⟨v, by simp [hx, s]⟩
        apply le_trans _ (ENNReal.le_tsum x)
        simp only [e, hx, show E s from hEv, ite_true, one_mul]
        calc
          w τ.1 = w τ.1 * 1 := (mul_one _).symm
          _ ≤ _ := by
            gcongr
            exact_mod_cast hc'
      · simp [Set.indicator_of_notMem ht]
    _ = ∑' x : I, e x * (∑' τ : {t : PlaneTree // t.size = n}, w τ.1 * count τ.1 x) := by
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' x : I, (criticalTrunkStarLaw μ hc x.1.1 {x.2} * e x) /
        bienaymeLaw μ.toMeasure (sizeEvent n) := by
      apply ENNReal.tsum_le_tsum
      intro x
      rw [mul_comm _ (e x), mul_div_assoc]
      gcongr
      exact hatom x
    _ = _ := by
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      congr 1
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro h
      rw [measure_eq_tsum_indicator]
      apply tsum_congr
      intro x
      by_cases hx : E (List.ofFn x) <;> simp [e, Set.indicator, hx]

open BGW.ContinuumTrees BGW.ContinuumTrees.Coding BGW.MetricMeasure GromovHausdorff Metric
open BGW.StableTrees.ExactContour BGW.StableTrees.TailPair

private noncomputable def loopCodingTime (τ : PlaneTree) (i : Fin τ.size) : unitInterval :=
  if h : τ.size = 1 then 0 else
    ⟨(i : ℝ) / ((τ.size - 1 : ℕ) : ℝ), by
      have hn : 0 < ((τ.size - 1 : ℕ) : ℝ) := by
        have hpos := τ.size_pos
        exact_mod_cast (show 0 < τ.size - 1 by omega)
      exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
        (div_le_one hn).mpr (by exact_mod_cast (show (i : ℕ) ≤ τ.size - 1 by omega))⟩⟩

private theorem loopCodingIndex_loopCodingTime (τ : PlaneTree) (i : Fin τ.size) :
    loopCodingIndex τ (loopCodingTime τ i) = i := by
  apply Fin.ext
  by_cases h : τ.size = 1
  · have hi : (i : ℕ) = 0 := by
      have := i.isLt
      omega
    simp [loopCodingTime, loopCodingIndex, h, hi]
  · have hn : ((τ.size - 1 : ℕ) : ℝ) ≠ 0 := by
      have hpos := τ.size_pos
      exact_mod_cast (show τ.size - 1 ≠ 0 by omega)
    simp only [loopCodingTime, h, dite_false, loopCodingIndex]
    change min (Nat.floor (((τ.size - 1 : ℕ) : ℝ) *
      ((i : ℝ) / ((τ.size - 1 : ℕ) : ℝ)))) (τ.size - 1) = (i : ℕ)
    rw [mul_div_cancel₀ _ hn, Nat.floor_natCast]
    exact min_eq_left (by omega)

private theorem ghDist_contracted_codedTree_le
    (τ : PlaneTree) (c : Set.Ioi (0 : ℝ)) (g : C(unitInterval, ℝ)) (δ : ℝ)
    (hdist : ∀ s t : unitInterval,
      |(c : ℝ) * ((contractedGraph τ).dist
        (toContracted τ ⟨τ.dfsEquiv (loopCodingIndex τ s)⟩)
        (toContracted τ ⟨τ.dfsEquiv (loopCodingIndex τ t)⟩) : ℝ) -
        Coding.codingDist g s t| ≤ δ) :
    GromovHausdorff.ghDist (ScaledMetric c (ContractedLoopPoint τ)) (Coding.Space g) ≤
      δ / 2 := by
  let p : unitInterval → ScaledMetric c (ContractedLoopPoint τ) := fun s =>
    ScaledMetric.toScaled c (toContracted τ ⟨τ.dfsEquiv (loopCodingIndex τ s)⟩)
  let q : unitInterval → Coding.Space g := Coding.projection g
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, hy⟩ := toContracted_surjective τ (ScaledMetric.ofScaled c x)
    let i : Fin τ.size := τ.dfsEquiv.symm y.val
    refine ⟨loopCodingTime τ i, ?_⟩
    change ScaledMetric.toScaled c
      (toContracted τ ⟨τ.dfsEquiv (loopCodingIndex τ (loopCodingTime τ i))⟩) = x
    rw [loopCodingIndex_loopCodingTime]
    change ScaledMetric.toScaled c
      (toContracted τ ⟨τ.dfsEquiv (τ.dfsEquiv.symm y.val)⟩) = x
    rw [τ.dfsEquiv.apply_symm_apply]
    change ScaledMetric.toScaled c (toContracted τ y) = x
    rw [hy]
    rfl
  have hdis (s t : unitInterval) :
      |dist (p s) (p t) - dist (q s) (q t)| ≤ δ := by
    simpa only [p, q, ScaledMetric.dist_toScaled, dist_contracted_eq,
      Coding.dist_projection] using hdist s t
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hdis 0 0)
  apply le_of_forall_pos_le_add
  intro η hη
  let _ : MetricSpace (ScaledMetric c (ContractedLoopPoint τ) ⊕ Coding.Space g) :=
    Metric.glueMetricApprox p q (δ / 2 + η) (by linarith)
      (fun s t => (hdis s t).trans (by linarith))
  let Fl : ScaledMetric c (ContractedLoopPoint τ) →
      ScaledMetric c (ContractedLoopPoint τ) ⊕ Coding.Space g := Sum.inl
  let Fr : Coding.Space g → ScaledMetric c (ContractedLoopPoint τ) ⊕ Coding.Space g := Sum.inr
  have hFl : Isometry Fl := Isometry.of_dist_eq fun _ _ => rfl
  have hFr : Isometry Fr := Isometry.of_dist_eq fun _ _ => rfl
  have hhaus : hausdorffDist (Set.range Fl) (Set.range Fr) ≤ δ / 2 + η := by
    apply hausdorffDist_le_of_mem_dist (by linarith)
    · intro x hx
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hp x
      refine ⟨Fr (q s), Set.mem_range_self _, ?_⟩
      exact le_of_eq (Metric.glueDist_glued_points p q (δ / 2 + η) s)
    · intro x hx
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := Coding.projection_surjective g x
      refine ⟨Fl (p s), Set.mem_range_self _, ?_⟩
      rw [dist_comm]
      exact le_of_eq (Metric.glueDist_glued_points p q (δ / 2 + η) s)
  exact (GromovHausdorff.ghDist_le_hausdorffDist hFl hFr).trans hhaus

private theorem codingDist_scaled_at_vertices (τ : PlaneTree)
    (b : ℝ) (hb : 0 ≤ b) (i j m : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    codingDist (b • τ.contourFunction)
      (FiniteTree.vertexTime τ (τ.dfsEquiv i)) (FiniteTree.vertexTime τ (τ.dfsEquiv j)) =
      b * (τ.height i + τ.height j - 2 * (τ.height m : ℝ)) := by
  rw [Coding.codingDist_smul τ.contourFunction b hb]
  congr 1
  have hd := (FiniteTree.isometry_vertexEmbedding τ).dist_eq (τ.dfsEquiv i) (τ.dfsEquiv j)
  change codingDist τ.contourFunction
    (FiniteTree.vertexTime τ (τ.dfsEquiv i)) (FiniteTree.vertexTime τ (τ.dfsEquiv j)) =
      (graphDist (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 : ℝ) at hd
  rw [hd]
  have he := congrArg (fun n : ℕ => (n : ℝ))
    (graphDist_add_two_lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1)
  simp only [← hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he
  change (graphDist (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 : ℝ) =
    ((τ.dfsEquiv i).1.length : ℝ) + (τ.dfsEquiv j).1.length -
      2 * ((τ.dfsEquiv m).1.length : ℝ)
  linarith

private theorem ghDist_contracted_codedTree_le_of_vertex_error
    (τ : PlaneTree) (c : Set.Ioi (0 : ℝ)) (b : ℝ) (hb : 0 ≤ b)
    (g : C(unitInterval, ℝ)) {E P η M : ℝ}
    (hvertex : ∀ i : Fin τ.size, |(c : ℝ) * contractedHeight τ i - b * τ.height i| ≤ E)
    (hpath : ‖b • τ.contourFunction - g‖ ≤ P)
    (hclock : ∀ s : unitInterval,
      |(FiniteTree.vertexTime τ (τ.dfsEquiv (loopCodingIndex τ s)) : ℝ) - s| ≤ η)
    (hosc : ∀ s t : unitInterval, |(s : ℝ) - t| ≤ η → |g s - g t| ≤ M) :
    ghDist (ScaledMetric c (ContractedLoopPoint τ)) (Coding.Space g) ≤
      ((c : ℝ) * τ.maxDegree + 4 * E + 4 * P + 4 * M) / 2 := by
  apply ghDist_contracted_codedTree_le
  intro s t
  let i := loopCodingIndex τ s
  let j := loopCodingIndex τ t
  have hmem : τ.IsVertex (lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :=
    isVertex_lca (τ.dfsEquiv i).2 (τ.dfsEquiv j).2
  let m := τ.dfsEquiv.symm ⟨_, hmem⟩
  have hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 :=
    congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply ⟨_, hmem⟩)
  let u := FiniteTree.vertexTime τ (τ.dfsEquiv i)
  let v := FiniteTree.vertexTime τ (τ.dfsEquiv j)
  have hlca := mul_le_mul_of_nonneg_left
    (abs_dist_contracted_sub_contractedHeight_lca_le_maxDegree τ i j m hm) c.property.le
  have hlca' :
      |(c : ℝ) * ((contractedGraph τ).dist (toContracted τ ⟨τ.dfsEquiv i⟩) (toContracted τ ⟨τ.dfsEquiv j⟩) : ℝ) -
        (c : ℝ) * ((contractedHeight τ i : ℝ) + contractedHeight τ j - 2 * (contractedHeight τ m : ℝ))| ≤
        (c : ℝ) * τ.maxDegree := by
    rw [← mul_sub, abs_mul, abs_of_nonneg c.property.le]
    exact hlca
  have hscaled := codingDist_scaled_at_vertices τ b hb i j m hm
  change codingDist (b • τ.contourFunction) u v = _ at hscaled
  have hshape :
      |(c : ℝ) * ((contractedHeight τ i : ℝ) + contractedHeight τ j - 2 * (contractedHeight τ m : ℝ)) -
        codingDist (b • τ.contourFunction) u v| ≤ 4 * E := by
    rw [hscaled]
    obtain ⟨hi₁, hi₂⟩ := abs_le.mp (hvertex i)
    obtain ⟨hj₁, hj₂⟩ := abs_le.mp (hvertex j)
    obtain ⟨hm₁, hm₂⟩ := abs_le.mp (hvertex m)
    apply abs_le.mpr
    constructor <;> nlinarith only [hi₁, hi₂, hj₁, hj₂, hm₁, hm₂]
  have hcompare := (abs_codingDist_sub_le_norm (b • τ.contourFunction) g u v).trans
    (mul_le_mul_of_nonneg_left hpath (by norm_num))
  have hu := codingDist_le_of_oscillation g (hclock s) hosc
  have hv := codingDist_le_of_oscillation g (hclock t) hosc
  have hshift := dist_dist_dist_le (projection g u) (projection g v)
    (projection g s) (projection g t)
  simp only [Real.dist_eq, dist_projection] at hshift
  change |(c : ℝ) * ((contractedGraph τ).dist (toContracted τ ⟨τ.dfsEquiv i⟩) (toContracted τ ⟨τ.dfsEquiv j⟩) : ℝ) -
    codingDist g s t| ≤ _
  have h₁ := abs_sub_le ((c : ℝ) * ((contractedGraph τ).dist
    (toContracted τ ⟨τ.dfsEquiv i⟩) (toContracted τ ⟨τ.dfsEquiv j⟩) : ℝ))
    ((c : ℝ) * ((contractedHeight τ i : ℝ) + contractedHeight τ j - 2 * (contractedHeight τ m : ℝ)))
    (codingDist g s t)
  have h₂ := abs_sub_le
    ((c : ℝ) * ((contractedHeight τ i : ℝ) + contractedHeight τ j - 2 * (contractedHeight τ m : ℝ)))
    (codingDist (b • τ.contourFunction) u v) (codingDist g s t)
  have h₃ := abs_sub_le (codingDist (b • τ.contourFunction) u v)
    (codingDist g u v) (codingDist g s t)
  linarith only [h₁, h₂, h₃, hlca', hshape, hcompare, hu, hv, hshift]

private theorem coe_idxTime_fin (τ : PlaneTree) (i : Fin τ.size) :
    (LeafMeasure.idxTime τ.size i : ℝ) = (i : ℝ) / τ.size := by
  have hn : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have h0 : 0 ≤ (i : ℝ) / τ.size := by positivity
  have h1 : (i : ℝ) / τ.size ≤ 1 :=
    (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)
  simp only [LeafMeasure.idxTime, Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

private theorem loopHeightPath_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size) :
    loopHeightPath B τ.size τ (LeafMeasure.idxTime τ.size i) =
      (1 / B τ.size) * loopHeight τ i := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  rw [loopHeightPath_apply, coe_idxTime_fin,
    show (τ.size : ℝ) * ((i : ℝ) / τ.size) = i by field_simp [hn],
    loopHeightLin_natCast]

private theorem treeHeightPath_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size) :
    treeHeightPath B τ.size 1 τ.toLocallyFinite (LeafMeasure.idxTime τ.size i) =
      (B τ.size / τ.size) * τ.height i := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  erw [treeHeightPath_toLocallyFinite]
  change (B τ.size / τ.size) * τ.heightLin
    ((τ.size : ℝ) * (LeafMeasure.idxTime τ.size i : ℝ)) = _
  rw [coe_idxTime_fin, show (τ.size : ℝ) * ((i : ℝ) / τ.size) = i by field_simp [hn],
    heightLin_natCast, heightSeq_of_lt _ i.isLt]

private theorem abs_vertexTime_loopCodingIndex_sub_le (τ : PlaneTree) (hn : 2 ≤ τ.size)
    (s : unitInterval) :
    |(FiniteTree.vertexTime τ (τ.dfsEquiv (loopCodingIndex τ s)) : ℝ) - s| ≤
      (τ.treeHeight : ℝ) / (2 * ((τ.size - 1 : ℕ) : ℝ)) + 3 / (τ.size : ℝ) := by
  let i := loopCodingIndex τ s
  have hnR : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have hnm : ((τ.size - 1 : ℕ) : ℝ) = (τ.size : ℝ) - 1 := by
    rw [Nat.cast_sub τ.size_pos, Nat.cast_one]
  have hnn : (0 : ℝ) ≤ ((τ.size - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfloor : ⌊((τ.size - 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ ≤ τ.size - 1 := by
    apply Nat.floor_le_of_le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 hnn
  have hi : (i : ℕ) = ⌊((τ.size - 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ := min_eq_left hfloor
  have hil : (i : ℝ) ≤ ((τ.size - 1 : ℕ) : ℝ) * (s : ℝ) := by
    rw [show (i : ℝ) = ((i : ℕ) : ℝ) from rfl, hi]
    exact Nat.floor_le (mul_nonneg hnn s.property.1)
  have hir : ((τ.size - 1 : ℕ) : ℝ) * (s : ℝ) < (i : ℝ) + 1 := by
    rw [show (i : ℝ) = ((i : ℕ) : ℝ) from rfl, hi]
    exact Nat.lt_floor_add_one _
  have hclock : |(i : ℝ) / τ.size - (s : ℝ)| ≤ 2 / (τ.size : ℝ) := by
    rw [show (i : ℝ) / τ.size - (s : ℝ) = ((i : ℝ) - (τ.size : ℝ) * s) / τ.size by
      field_simp [hnR.ne'], abs_div, abs_of_pos hnR]
    apply (div_le_div_iff_of_pos_right hnR).mpr
    rw [hnm] at hil hir
    exact abs_le.mpr ⟨by nlinarith [s.property.2], by nlinarith [s.property.1]⟩
  have hidx : τ.vertices.idxOf (τ.dfsEquiv i).val = i.val := by
    rw [dfsEquiv_apply_val]
    exact (nodup_vertices τ).idxOf_getElem _ _
  have hvisit := FiniteTree.abs_vertexTime_sub_dfsTime_le τ hn (τ.dfsEquiv i)
  rw [hidx] at hvisit
  have hh : ((τ.dfsEquiv i).val.length : ℝ) ≤ τ.treeHeight := by
    exact_mod_cast (show τ.height i ≤ τ.treeHeight from Finset.le_sup (Finset.mem_univ i))
  have hdepth := div_le_div_of_nonneg_right hh (by positivity :
    0 ≤ 2 * ((τ.size - 1 : ℕ) : ℝ))
  have htri := abs_sub_le (FiniteTree.vertexTime τ (τ.dfsEquiv i) : ℝ)
    ((i : ℝ) / τ.size) (s : ℝ)
  calc
    _ ≤ _ := htri
    _ ≤ (((τ.dfsEquiv i).val.length : ℝ) / (2 * ((τ.size - 1 : ℕ) : ℝ)) +
        1 / (τ.size : ℝ)) + 2 / (τ.size : ℝ) := add_le_add hvisit hclock
    _ ≤ (τ.treeHeight : ℝ) / (2 * ((τ.size - 1 : ℕ) : ℝ)) +
        1 / (τ.size : ℝ) + 2 / (τ.size : ℝ) :=
      add_le_add (add_le_add hdepth le_rfl) le_rfl
    _ = _ := by ring


def centeredLoss (μ : PMF ℕ) (τ : PlaneTree) (i : Fin τ.size) : ℝ :=
  ((trunkSteps τ (τ.dfsEquiv i).1).map (lossDefect μ)).sum

private theorem short_loss_event_real_le (μ : PMF ℕ)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1)
    {n : ℕ} (hn : Admissible μ n) (H : ℕ) {a b : ℝ} (ha : 0 < a)
    (hH : (H : ℝ) ≤ b) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree).real
      {τ | ∃ i : Fin τ.size, τ.height i ≤ H ∧ a < |centeredLoss μ τ i|} ≤
      ((H : ℝ) + 1) * (2 * Real.exp (-a ^ 2 / (2 * b))) /
        (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
  let hc := critical_of_hasSum μ hcrit
  let E (s : List SpineStep) := a < |(s.map (lossDefect μ)).sum|
  let Q := bienaymeLaw μ.toMeasure
  let C := (H : ℝ) + 1
  let p := 2 * Real.exp (-a ^ 2 / (2 * b))
  have hQ : 0 < Q.real (sizeEvent n) := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have he (h : Fin (H + 1)) :
      criticalTrunkStarLaw μ hc h.1 {x | E (List.ofFn x)} ≤ ENNReal.ofReal p := by
    have hm := (isCritical_iff_offspringMean_eq_one μ).mp hc
    let ν := spineStepLaw μ.toMeasure (by rw [hm]; exact one_ne_zero)
      (by rw [hm]; exact ENNReal.one_ne_top)
    have hP : criticalTrunkStarLaw μ hc h.1 = Measure.pi (fun _ : Fin h.1 => ν.toMeasure) := by
      apply Measure.ext_of_singleton
      intro x
      rw [criticalTrunkStarLaw_apply_singleton]
      simp only [Measure.pi_singleton, trunkWeight, List.map_ofFn, List.prod_ofFn]
      apply Finset.prod_congr rfl
      intro i _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [ν, hm, PMF.toMeasure_apply_singleton]
    have hfin : criticalTrunkStarLaw μ hc h.1 {x | E (List.ofFn x)} ≠ ⊤ := by
      rw [hP]
      exact measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    change (criticalTrunkStarLaw μ hc h.1).real {x | E (List.ofFn x)} ≤ p
    have htail := loss_trunk_tail μ hcrit h.1 ha.le
    by_cases hz : h.1 = 0
    · have hEmpty : {x : Fin h.1 → SpineStep | E (List.ofFn x)} = ∅ := by
        ext x
        have hlist : List.ofFn x = [] := List.length_eq_zero_iff.mp (by simpa only [List.length_ofFn])
        change (a < |((List.ofFn x).map (lossDefect μ)).sum|) ↔ False
        rw [hlist]
        simp [ha.not_gt]
      rw [hEmpty, measureReal_empty]
      dsimp [p]
      positivity
    · have hh : 0 < (h.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hh' : (h.1 : ℝ) ≤ b := (Nat.cast_le.mpr (by omega : h.1 ≤ H)).trans hH
      have hbound : -a ^ 2 / (2 * (h.1 : ℝ)) ≤ -a ^ 2 / (2 * b) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) (by norm_num : (0 : ℝ) ≤ 2)
      have ht' : (criticalTrunkStarLaw μ hc h.1).real {x | E (List.ofFn x)} ≤
          2 * Real.exp (-a ^ 2 / (2 * (h.1 : ℝ))) := by
        simpa only [E, List.map_ofFn, List.sum_ofFn, Function.comp_apply, NNReal.coe_natCast] using htail
      exact ht'.trans this
  have hevent : {τ : PlaneTree | ∃ i : Fin τ.size, τ.height i ≤ H ∧ a < |centeredLoss μ τ i|} ⊆
      {τ | ∃ v : τ.Vertex, (trunkSteps τ v.1).length ≤ H ∧ E (trunkSteps τ v.1)} := by
    rintro τ ⟨i, hi, hbad⟩
    exact ⟨τ.dfsEquiv i, (height_eq_length_trunkSteps τ i) ▸ hi, hbad⟩
  have hbound := (measure_mono hevent).trans (short_trunk_event_le μ hc hn H E)
  have hsum : (∑' h : Fin (H + 1), criticalTrunkStarLaw μ hc h.1 {x | E (List.ofFn x)}) ≤
      ENNReal.ofReal (C * p) := by
    calc
      _ ≤ ∑' _h : Fin (H + 1), ENNReal.ofReal p := ENNReal.tsum_le_tsum he
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (show 0 ≤ C by dsimp [C]; positivity)]
        congr 1
        simpa only [C, Nat.cast_add, Nat.cast_one] using (ENNReal.ofReal_natCast (H + 1)).symm
  have hbound' := hbound.trans (by gcongr : _ ≤ ENNReal.ofReal (C * p) / Q (sizeEvent n))
  have htop : ENNReal.ofReal (C * p) / Q (sizeEvent n) ≠ ⊤ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hn)
  have hreal := ENNReal.toReal_mono htop hbound'
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by dsimp [C, p]; positivity)] at hreal
  exact hreal

/-- Under Gaussian norming the centered cycle loss is negligible simultaneously at every vertex. -/
theorem tendsto_uniform_centeredLoss {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ∃ i : Fin τ.size, ε * B (q k) < |centeredLoss μ τ i|}) atTop (𝓝 0) := by
  obtain ⟨R, hR, hrat⟩ := exists_natCast_div_norming_sq_le h
  obtain ⟨c, _, hc, _, hsize⟩ := Scalar.tree_size_asymp h
  have hB := (Survival.tendsto_B_atTop h).comp hqtop
  refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
  obtain ⟨M, hM, hheight⟩ := exactTree_normalized_height_tight h hqtop hq (ρ / 2) (half_pos hρ)
  let A := M * R
  let β := ε ^ 2 / (2 * A)
  have hA : 0 < A := mul_pos hM hR
  have hβ : 0 < β := by dsimp [β]; positivity
  have hdecay : Tendsto (fun k => (2 * (A + 1) * R / c) *
      ((B (q k)) ^ (4 : ℕ) * Real.exp (-β * B (q k)))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Function.comp_apply, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℕ) β hβ).comp hB).const_mul
        (2 * (A + 1) * R / c))
  filter_upwards [hqtop.eventually hrat, hB.eventually_ge_atTop 1,
    hheight, hdecay.eventually_lt_const (half_pos hρ)] with k hratio hkB hh hsmall
  let n := q k
  let z := B n
  let H := ⌊A * z⌋₊
  let P := (exactPlaneTreeLaw μ n : Measure PlaneTree)
  let Q := bienaymeLaw μ.toMeasure
  change 1 ≤ z at hkB
  have hz : 0 < z := lt_of_lt_of_le zero_lt_one hkB
  have hn : 1 ≤ n := by
    by_contra hzero
    have hzero' : q k = 0 := by omega
    exact hq k (by simp [hzero', sizeEvent_zero])
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnle : (n : ℝ) ≤ R * z ^ 2 := (div_le_iff₀ (by positivity : 0 < z ^ 2)).mp hratio
  have hH : (H : ℝ) ≤ A * z := Nat.floor_le (by positivity)
  have hprob : 0 < Q.real (sizeEvent n) := ENNReal.toReal_pos (hq k) (measure_ne_top _ _)
  have hlower : c / ((n : ℝ) * z) ≤ Q.real (sizeEvent n) := (hsize n hn (hq k)).1
  let S : Set PlaneTree := {τ | M < z * (τ.treeHeight : ℝ) / n}
  let T : Set PlaneTree :=
    {τ | ∃ i : Fin τ.size, τ.height i ≤ H ∧ ε * z < |centeredLoss μ τ i|}
  have hS : P.real S < ρ / 2 := by
    change (Measure.map finiteTreeOrLeaf (exactTreeLaw μ n : Measure Tree)).real S < _
    rw [map_measureReal_apply measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
    exact hh
  have hsub : {τ : PlaneTree | ∃ i : Fin τ.size, ε * z < |centeredLoss μ τ i|} ⊆ T ∪ S := by
    rintro τ ⟨i, hi⟩
    by_cases ht : τ ∈ S
    · exact Or.inr ht
    · change ¬ M < z * (τ.treeHeight : ℝ) / n at ht
      have ht' := (le_div_iff₀ hz).2
        (by linarith only [(div_le_iff₀ hnR).mp (le_of_not_gt ht)] :
          (τ.treeHeight : ℝ) * z ≤ M * n)
      have hbound : M * (n : ℝ) / z ≤ A * z := by
        apply (div_le_iff₀ hz).2
        dsimp [A]
        nlinarith only [mul_le_mul_of_nonneg_left hnle hM.le]
      have hfloor : τ.treeHeight ≤ H := Nat.le_floor (ht'.trans hbound)
      exact Or.inl ⟨i, (Finset.le_sup (Finset.mem_univ i)).trans hfloor, hi⟩
  have hT := short_loss_event_real_le μ hcrit (hq k) H (mul_pos hε hz) hH
  have hExp : -(ε * z) ^ 2 / (2 * (A * z)) = -β * z := by
    dsimp [β]
    field_simp [hA.ne', hz.ne']
  rw [hExp] at hT
  have hT' : P.real T < ρ / 2 := by
    refine hT.trans_lt (lt_of_le_of_lt ?_ hsmall)
    have htop : (H : ℝ) + 1 ≤ (A + 1) * z := by nlinarith only [hH, hkB]
    calc
      _ ≤ (((A + 1) * z) * (2 * Real.exp (-β * z))) / (c / ((n : ℝ) * z)) := by
        gcongr
      _ = 2 * (A + 1) / c * (n : ℝ) * (z ^ 2 * Real.exp (-β * z)) := by
        field_simp
      _ ≤ 2 * (A + 1) / c * (R * z ^ 2) * (z ^ 2 * Real.exp (-β * z)) := by gcongr
      _ = _ := by dsimp [n, z]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (measureReal_union_le T S)).trans_lt (by linarith)


private def normalizedLoss (μ : PMF ℕ) (z : ℝ) (τ : PlaneTree) : ℝ :=
  ⨆ i : Fin τ.size, |centeredLoss μ τ i| / z

private theorem le_normalizedLoss (μ : PMF ℕ) (z : ℝ) (τ : PlaneTree) (i : Fin τ.size) :
    |centeredLoss μ τ i| / z ≤ normalizedLoss μ z τ := by
  unfold normalizedLoss
  exact le_ciSup (f := fun j : Fin τ.size => |centeredLoss μ τ j| / z)
    (Set.finite_range _).bddAbove i

private theorem normalizedLoss_nonneg (μ : PMF ℕ) {z : ℝ} (hz : 0 < z) (τ : PlaneTree) :
    0 ≤ normalizedLoss μ z τ :=
  (div_nonneg (abs_nonneg _) hz.le).trans (le_normalizedLoss μ z τ ⟨0, τ.size_pos⟩)

private def scaledContractedGH (τ : PlaneTree) (c : Ioi (0 : ℝ)) : GHSpace :=
  toGHSpace (ScaledMetric c (ContractedLoopPoint τ))

private theorem normalizedHeight_le_pathNorm (B : ℕ → ℝ) (τ : PlaneTree) :
    B τ.size / τ.size * τ.treeHeight ≤
      ‖treeHeightPath B τ.size 1 τ.toLocallyFinite‖ := by
  let _ : Nonempty (Fin τ.size) := ⟨⟨0, τ.size_pos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max τ.height
  have hmax : τ.height i = τ.treeHeight :=
    le_antisymm (Finset.le_sup (Finset.mem_univ i)) (Finset.sup_le fun j _ => hi j)
  rw [← hmax, ← treeHeightPath_idxTime]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (ContinuousMap.norm_coe_le_norm _ _))

private theorem tendsto_scaledContractedGH_of_paths
    (τ : ℕ → PlaneTree) (B : ℕ → ℝ) (hB : ∀ k, 0 < B (τ k).size)
    (hn : Tendsto (fun k => (τ k).size) atTop atTop)
    (hBtop : Tendsto (fun k => B (τ k).size) atTop atTop)
    (hBn : Tendsto (fun k => B (τ k).size / (τ k).size) atTop (𝓝 0))
    (μ : PMF ℕ) {r a : ℝ}
    (hr : Tendsto (fun k => ((τ k).size : ℝ) / (B (τ k).size) ^ 2) atTop (𝓝 r))
    (ha : 0 ≤ a) (f : C(unitInterval, ℝ))
    (hC : Tendsto (fun k => treeContourPath B (τ k).size 1 (τ k).toLocallyFinite) atTop (𝓝 f))
    (hH : Tendsto (fun k => treeHeightPath B (τ k).size 1 (τ k).toLocallyFinite) atTop (𝓝 f))
    (hL : Tendsto (fun k => loopHeightPath B (τ k).size (τ k)) atTop
      (𝓝 ((a + (1 - evenMass μ / 2) * r) • f)))
    (hLoss : Tendsto (fun k => normalizedLoss μ (B (τ k).size) (τ k)) atTop (𝓝 0))
    (hD : Tendsto (fun k => ((τ k).maxDegree : ℝ) / B (τ k).size) atTop (𝓝 0)) :
    Tendsto (fun k => scaledContractedGH (τ k) (reciprocalScale (B (τ k).size) (hB k)))
      atTop (𝓝 (toGHSpace (Coding.Space (a • f)))) := by
  let g := a • f
  let c k : Ioi (0 : ℝ) := reciprocalScale (B (τ k).size) (hB k)
  let b k : ℝ := a * (B (τ k).size / (τ k).size)
  let C k : C(unitInterval, ℝ) := treeContourPath B (τ k).size 1 (τ k).toLocallyFinite
  let H k : C(unitInterval, ℝ) := treeHeightPath B (τ k).size 1 (τ k).toLocallyFinite
  have hC' : Tendsto C atTop (𝓝 f) := hC
  have hH' : Tendsto H atTop (𝓝 f) := hH
  let d := 1 - evenMass μ / 2
  let e k := a + d * (((τ k).size : ℝ) / (B (τ k).size) ^ 2)
  let E k := ‖loopHeightPath B (τ k).size (τ k) - e k • H k‖ +
    normalizedLoss μ (B (τ k).size) (τ k)
  let P k := ‖b k • (τ k).contourFunction - g‖
  have hE : Tendsto E atTop (𝓝 0) := by
    have he : Tendsto e atTop (𝓝 (a + d * r)) := (hr.const_mul d).const_add a
    simpa only [d, sub_self, norm_zero, add_zero, zero_add] using (hL.sub (he.smul hH')).norm.add hLoss
  have hP : Tendsto P atTop (𝓝 0) := by
    have hp0 : Tendsto (fun k => dist (b k • (τ k).contourFunction) (a • C k))
        atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => dist_nonneg)
        (g := fun k => a * (2 * |B (τ k).size / (τ k).size|)) _
        (by simpa only [abs_zero, mul_zero] using (hBn.abs.const_mul 2).const_mul a)
      intro k
      apply (ContinuousMap.dist_le (by positivity)).mpr
      intro s
      have hp := abs_treeContourPath_sub_contourFunction_le B (τ k) rfl s
      rw [Real.dist_eq, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        smul_eq_mul, smul_eq_mul]
      change |(a * (B (τ k).size / (τ k).size)) * (τ k).contourFunction s - a * C k s| ≤ _
      rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg ha, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hp ha
    have hp1 : Tendsto (fun k => dist (a • C k) g) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hC'.const_smul a)
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa only [add_zero] using hp0.add hp1)
    intro k
    change ‖b k • (τ k).contourFunction - g‖ ≤ _
    rw [← dist_eq_norm]
    exact dist_triangle (b k • (τ k).contourFunction) (a • C k) g
  have hc : Tendsto (fun k => (c k : ℝ)) atTop (𝓝 0) := by
    simpa only [c, reciprocalScale, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp hBtop
  have hninv : Tendsto (fun k => ((τ k).size : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hclockError : Tendsto (fun k => ‖H k‖ * (c k : ℝ) + 3 * ((τ k).size : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hH'.norm.mul hc).add (hninv.const_mul 3)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 8) (by positivity)
  filter_upwards [hn.eventually_ge_atTop 2,
    hclockError.eventually_lt_const (half_pos hη),
    hE.eventually_lt_const (show 0 < ε / 8 by positivity),
    hP.eventually_lt_const (show 0 < ε / 8 by positivity),
    hD.eventually_lt_const (show 0 < ε / 8 by positivity),
    hc.eventually_lt_const (show 0 < ε / 8 by positivity)] with k hk hclock he hp hd hck
  have hN : (0 : ℝ) < (τ k).size := by exact_mod_cast (τ k).size_pos
  have hdenom : ((τ k).size : ℝ) ≤ 2 * (((τ k).size - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show (τ k).size ≤ 2 * ((τ k).size - 1) by omega)
  have hheight := normalizedHeight_le_pathNorm B (τ k)
  have hdepth : ((τ k).treeHeight : ℝ) / (2 * (((τ k).size - 1 : ℕ) : ℝ)) ≤
      ‖H k‖ * (c k : ℝ) := by
    apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN hdenom).trans
    calc
      _ = (B (τ k).size / (τ k).size * (τ k).treeHeight) * (c k : ℝ) := by
        change _ = _ * (1 / B (τ k).size)
        field_simp [(hB k).ne', hN.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hheight (c k).property.le
  have hd' : (c k : ℝ) * (τ k).maxDegree < ε / 8 := by
    change (1 / B (τ k).size) * (τ k).maxDegree < _
    rwa [one_div_mul_eq_div]
  have hdist := ghDist_contracted_codedTree_le_of_vertex_error (τ k) (c k) (b k)
    (mul_nonneg ha (div_nonneg (hB k).le hN.le))
    g (E := E k) (P := P k) (η := η / 2) (M := ε / 8)
  have hgood := hdist (by
    intro i
    have heval := ContinuousMap.norm_coe_le_norm
      (loopHeightPath B (τ k).size (τ k) - e k • H k) (LeafMeasure.idxTime (τ k).size i)
    simp only [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul] at heval
    change |loopHeightPath B (τ k).size (τ k) _ -
      e k * treeHeightPath B (τ k).size 1 (τ k).toLocallyFinite _| ≤ _ at heval
    rw [loopHeightPath_idxTime, treeHeightPath_idxTime] at heval
    have hl := le_normalizedLoss μ (B (τ k).size) (τ k) i
    have hrel := contractedHeight_residual μ (τ k) i
    change _ = _ - centeredLoss μ (τ k) i at hrel
    have heq : (c k : ℝ) * contractedHeight (τ k) i - b k * (τ k).height i =
        ((1 / B (τ k).size) * loopHeight (τ k) i -
          e k * (B (τ k).size / (τ k).size * (τ k).height i)) -
          centeredLoss μ (τ k) i / B (τ k).size := by
      change (1 / B (τ k).size) * _ - _ = _
      have hrel' : (contractedHeight (τ k) i : ℝ) =
          loopHeight (τ k) i - d * (τ k).height i - centeredLoss μ (τ k) i := by
        dsimp [d]
        linarith only [hrel]
      rw [hrel']
      dsimp [b, e]
      field_simp [(hB k).ne', hN.ne']
      ring
    rw [heq]
    apply (abs_sub _ _).trans
    rw [abs_div, abs_of_pos (hB k)]
    exact add_le_add heval hl) le_rfl (by
      intro s
      have htime := abs_vertexTime_loopCodingIndex_sub_le (τ k) hk s
      rw [div_eq_mul_inv (3 : ℝ)] at htime
      linarith only [htime, hdepth, hclock]) (by
        intro s t hst
        have hs : dist s t < η :=
          (show dist s t ≤ η / 2 from hst).trans_lt (half_lt_self hη)
        simpa only [Real.dist_eq] using (hosc hs).le)
  change ghDist (ScaledMetric (c k) (ContractedLoopPoint (τ k))) (Coding.Space g) < ε
  exact hgood.trans_lt (by linarith only [he, hp, hd', hε])


attribute [local instance] BGW.Looptrees.ghMeasurableSpace BGW.Looptrees.ghBorelSpace

private theorem continuous_ghScale_joint :
    Continuous (fun p : Set.Ioi (0 : ℝ) × GromovHausdorff.GHSpace => ghScale p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨c, X⟩
  let D : ℝ := Metric.diam (Set.univ : Set X.Rep)
  have hcont : Continuous (fun p : Set.Ioi (0 : ℝ) × GromovHausdorff.GHSpace =>
      max (p.1 : ℝ) 1 * dist p.2 X + |(p.1 : ℝ) - (c : ℝ)| * D) := by
    fun_prop
  have hzero : Tendsto (fun p : Set.Ioi (0 : ℝ) × GromovHausdorff.GHSpace =>
      max (p.1 : ℝ) 1 * dist p.2 X + |(p.1 : ℝ) - (c : ℝ)| * D)
      (𝓝 (c, X)) (𝓝 0) := by
    simpa only [dist_self, sub_self, abs_zero, mul_zero, zero_mul, add_zero, zero_add] using
      hcont.tendsto (c, X)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) ?_ hzero
  intro p
  calc
    dist (ghScale p.1 p.2) (ghScale c X) ≤
        dist (ghScale p.1 p.2) (ghScale p.1 X) + dist (ghScale p.1 X) (ghScale c X) :=
      dist_triangle _ _ _
    _ ≤ max (p.1 : ℝ) 1 * dist p.2 X + |(p.1 : ℝ) - (c : ℝ)| * D := by
      apply add_le_add
      · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
        simp only [ghScale, dite_eq_left (show 0 < (p.1 : ℝ) from p.1.2)]
        change ghDist (ScaledMetric p.1 p.2.Rep) (ScaledMetric p.1 X.Rep) ≤ _
        rw [GromovHausdorff.dist_ghDist]
        exact BGW.Looptrees.BrownianLooptreeGluing.ghDist_scaled_le p.1
      · unfold ghScale
        rw [dite_eq_left (show 0 < (p.1 : ℝ) from p.1.2),
          dite_eq_left (show 0 < (c : ℝ) from c.2)]
        exact BGW.MetricMeasure.ghDist_scaledMetric_scaledMetric_le p.1 c

private theorem tendsto_exactContractedGH_of_paths
    {μ : PMF ℕ} {B : ℕ → ℝ} (h : StableDomain μ 2 B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1)
    {r a : ℝ} (ha : 0 ≤ a)
    (hr : Tendsto (fun k => (q k : ℝ) / (B (q k)) ^ 2) atTop (𝓝 r))
    {S : ℕ → Ioi (0 : ℝ)} {S₀ : Ioi (0 : ℝ)} (hS : Tendsto S atTop (𝓝 S₀))
    (hpath : Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
        loopHeightPath B (q k) (finiteTreeOrLeaf τ)))) atTop
      (𝓝 ((excLaw 2).map (fun p => (p.2, p.2, (a + (1 - evenMass μ / 2) * r) • p.2))))) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      ghScale (S k : ℝ) (scaledContractedGH (finiteTreeOrLeaf τ)
        (reciprocalScale (B (q k)) (norming_pos_of_admissible h (hq k)))))) atTop
      (𝓝 ((excLaw 2).map (fun p => toGHSpace (Coding.Space (((S₀ : ℝ) * a) • p.2))))) := by
  let P k := exactPlaneTreeLaw μ (q k)
  let CPath := C(unitInterval, ℝ)
  let : PolishSpace CPath :=
    (BGW.Skorokhod.isClosedEmbedding_ofContinuous (T := 1) (E := ℝ)).polishSpace
  let F k (τ : PlaneTree) : CPath × CPath × CPath :=
    (treeContourPath B (q k) 1 τ.toLocallyFinite,
      treeHeightPath B (q k) 1 τ.toLocallyFinite, loopHeightPath B (q k) τ)
  let b := a + (1 - evenMass μ / 2) * r
  let D k (τ : PlaneTree) := max ((τ.maxDegree : ℝ) / B (q k)) (normalizedLoss μ (B (q k)) τ)
  have hpos k := norming_pos_of_admissible h (hq k)
  have hD₀ k (τ : PlaneTree) : 0 ≤ D k τ :=
    (normalizedLoss_nonneg μ (hpos k) τ).trans (le_max_right _ _)
  let Q : ProbabilityMeasure ((CPath × CPath × CPath) × ℝ) :=
    (excLaw 2).map (fun p => ((p.2, p.2, b • p.2), (0 : ℝ)))
  have hF k : Measurable (F k) := measurable_from_top
  have hD k : Measurable (D k) := measurable_from_top
  have hseq k : (P k).map (F k) = (exactTreeLaw μ (q k)).map (fun τ =>
      (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
        loopHeightPath B (q k) (finiteTreeOrLeaf τ))) := by
    apply Subtype.ext
    change (Measure.map finiteTreeOrLeaf (exactTreeLaw μ (q k)).toMeasure).map (F k) = _
    rw [Measure.map_map (hF k) measurable_finiteTreeOrLeaf]
    apply Measure.map_congr
    filter_upwards [ae_exactTreeLaw_finite_size (hq k)] with τ hτ
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff τ).mpr hτ.1
    simp only [Function.comp_apply, finiteTreeOrLeaf_toLocallyFinite, F]
    rfl
  have htail (ε : ℝ) (hε : 0 < ε) : Tendsto (fun k =>
      (P k : Measure PlaneTree).real {τ | ε < dist (D k τ) 0}) atTop (𝓝 0) := by
    have hdeg := tendsto_exactMaxDegree_div_norming h hqtop hq hε
    have hloss := tendsto_uniform_centeredLoss h hcrit hqtop hq hε
    apply squeeze_zero (fun _ => measureReal_nonneg)
      (g := fun k => (P k : Measure PlaneTree).real
        {τ | ε * B (q k) < (τ.maxDegree : ℝ)} +
        (P k : Measure PlaneTree).real {τ | ∃ i : Fin τ.size,
          ε * B (q k) < |centeredLoss μ τ i|}) _
      (by simpa only [add_zero] using hdeg.add hloss)
    intro k
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro τ hτ
    change ε < dist (D k τ) 0 at hτ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD₀ k τ)] at hτ
    dsimp [D] at hτ
    rw [lt_max_iff] at hτ
    rcases hτ with hτ | hτ
    · exact Or.inl ((lt_div_iff₀ (hpos k)).mp hτ)
    · apply Or.inr
      by_contra hn
      apply hτ.not_ge
      have : Nonempty (Fin τ.size) := ⟨⟨0, τ.size_pos⟩⟩
      apply ciSup_le
      intro i
      exact (div_le_iff₀ (hpos k)).mpr (not_lt.mp fun hi => hn ⟨i, hi⟩)
  have hpath' : Tendsto (fun k => (P k).map (F k)) atTop
      (𝓝 ((excLaw 2).map (fun p => (p.2, p.2, b • p.2)))) :=
    hpath.congr' (Eventually.of_forall fun k => (hseq k).symm)
  have hJ := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P hF hD hpath' htail
  have hQ : (((excLaw 2).map (fun p => (p.2, p.2, b • p.2))).map
      (fun x => (x, (0 : ℝ)))) = Q := by
    apply Subtype.ext
    exact Measure.map_map (measurable_id.prodMk measurable_const)
      (measurable_snd.prodMk (measurable_snd.prodMk (measurable_snd.const_smul b)))
  rw [hQ] at hJ
  let G k (τ : PlaneTree) := (F k τ, D k τ)
  have hG k : Measurable (G k) := (hF k).prodMk (hD k)
  obtain ⟨T, X, Y, hT, hX, hY, hLaw, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P G hG Q hJ
  have htLaw (k : ℕ) : Measure.map (T k) (volume : Measure unitInterval) = (P k : Measure _) := by
    have hm : Measurable (fun c : PlaneTree => (c, G k c)) := measurable_id.prodMk (hG k)
    have hh := congrArg (Measure.map Prod.fst) (hLaw k)
    rw [Measure.map_map measurable_fst ((hT k).prodMk (hX k)),
      Measure.map_map measurable_fst hm] at hh
    change Measure.map (T k) volume = Measure.map id (P k : Measure _) at hh
    rwa [Measure.map_id] at hh
  have hsize (k : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval), (T k ω).size = q k := by
    apply ae_of_ae_map (hT k).aemeasurable (p := fun τ => τ.size = q k)
    rw [htLaw k]
    exact (ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable MeasurableSet.of_discrete).2
      ((ae_exactTreeLaw_finite_size (hq k)).mono fun _ hτ => hτ.2)
  have hYshape : ∀ᵐ ω ∂(volume : Measure unitInterval),
      (Y ω).1.2.1 = (Y ω).1.1 ∧ (Y ω).1.2.2 = b • (Y ω).1.1 ∧ (Y ω).2 = 0 := by
    let S := {y : (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ)) × ℝ |
      y.1.2.1 = y.1.1 ∧ y.1.2.2 = b • y.1.1 ∧ y.2 = 0}
    have hS : MeasurableSet S := by
      apply MeasurableSet.inter
      · exact measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (measurable_fst.comp measurable_fst)
      · exact (measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp measurable_fst))
          ((measurable_fst.comp measurable_fst).const_smul b)).inter
          (measurableSet_eq_fun measurable_snd measurable_const)
    change ∀ᵐ ω ∂(volume : Measure unitInterval), Y ω ∈ S
    apply ae_of_ae_map hY.aemeasurable (p := fun y => y ∈ S)
    rw [hYlaw]
    apply (ae_map_iff
      ((measurable_snd.prodMk (measurable_snd.prodMk (measurable_snd.const_smul b))).prodMk
        measurable_const).aemeasurable hS).2
    exact ae_of_all _ fun _ => ⟨rfl, rfl, rfl⟩
  let ψ (y : (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ)) × ℝ) :=
    toGHSpace (Coding.Space (((S₀ : ℝ) * a) • y.1.1))
  have hψ : Measurable ψ := lipschitzWith_two_toGHSpace.continuous.measurable.comp
    ((measurable_fst.comp measurable_fst).const_smul ((S₀ : ℝ) * a))
  let U k (τ : PlaneTree) :=
    ghScale (S k : ℝ) (scaledContractedGH τ (reciprocalScale (B (q k)) (hpos k)))
  have hU k : Measurable (U k) := measurable_from_top
  have hlim : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun k => U k (T k ω)) atTop (𝓝 (ψ (Y ω))) := by
    filter_upwards [hconv, ae_all_iff.mpr hsize, hYshape] with ω hω hs hy
    have hB k : 0 < B (T k ω).size := by
      rw [hs k]
      exact norming_pos_of_admissible h (hq k)
    have hN : Tendsto (fun k => (T k ω).size) atTop atTop := by simpa only [hs] using hqtop
    have hc := hω.2.fst_nhds.fst_nhds
    have hh := hω.2.fst_nhds.snd_nhds.fst_nhds
    have hl := hω.2.fst_nhds.snd_nhds.snd_nhds
    have hd := hω.2.snd_nhds
    simp only [hω.1, G, F, D, hy.1, hy.2.1, hy.2.2] at hc hh hl hd
    have hdeg : Tendsto (fun k => ((T k ω).maxDegree : ℝ) / B (q k)) atTop (𝓝 0) :=
      squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (hpos k).le)
        (fun k => le_max_left _ _) hd
    have hloss : Tendsto (fun k => normalizedLoss μ (B (q k)) (T k ω)) atTop (𝓝 0) :=
      squeeze_zero (fun k => normalizedLoss_nonneg μ (hpos k) _) (fun k => le_max_right _ _) hd
    have hGH := tendsto_scaledContractedGH_of_paths (fun k => T k ω) B hB hN
      ((Survival.tendsto_B_atTop h).comp hN) ((Survival.tendsto_B_div_n h).comp hN)
      μ (by simpa only [hs] using hr) ha (Y ω).1.1 (by simp only [hs]; exact hc) (by simp only [hs]; exact hh)
      (by simpa only [hs] using hl) (by simpa only [hs] using hloss)
      (by simpa only [hs] using hdeg)
    have hmap := (continuous_ghScale_joint.tendsto
      (S₀, toGHSpace (Coding.Space (a • (Y ω).1.1)))).comp (hS.prodMk_nhds hGH)
    have htarget : ghScale (S₀ : ℝ) (toGHSpace (Coding.Space (a • (Y ω).1.1))) = ψ (Y ω) := by
      rw [CircleBound.ghScale_toGHSpace' _ S₀.2]
      change _ = toGHSpace (Coding.Space (((S₀ : ℝ) * a) • (Y ω).1.1))
      rw [← smul_smul]
      exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
        ⟨Coding.scalingIsometry _ _ S₀.2⟩
    simpa only [Function.comp_def, U, hs, htarget] using hmap
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have hweak := tendsto_probabilityMeasure_map_of_ae_tendsto V
    (fun k => (hU k).comp (hT k)) (hψ.comp hY) hlim
  have hfinite k : V.map (U k ∘ T k) =
      (exactTreeLaw μ (q k)).map (U k ∘ finiteTreeOrLeaf) := by
    apply Subtype.ext
    change Measure.map (U k ∘ T k) (volume : Measure unitInterval) =
      Measure.map (U k ∘ finiteTreeOrLeaf) (exactTreeLaw μ (q k)).toMeasure
    rw [← Measure.map_map (hU k) (hT k), htLaw k]
    exact Measure.map_map (hU k) measurable_finiteTreeOrLeaf
  have htarget : V.map (ψ ∘ Y) =
      (excLaw 2).map (fun p => toGHSpace (Coding.Space (((S₀ : ℝ) * a) • p.2))) := by
    apply Subtype.ext
    change Measure.map (ψ ∘ Y) (volume : Measure unitInterval) =
      Measure.map (fun p => toGHSpace (Coding.Space (((S₀ : ℝ) * a) • p.2))) (excLaw 2).toMeasure
    rw [← Measure.map_map hψ hY, hYlaw]
    exact Measure.map_map hψ
      ((measurable_snd.prodMk (measurable_snd.prodMk (measurable_snd.const_smul b))).prodMk
        measurable_const)
  rw [htarget] at hweak
  exact hweak.congr' (Eventually.of_forall hfinite)


private theorem finiteVariance_norming (ρ : PMF ℕ) {σsq : ℝ}
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (ρ k).toReal) 1)
    (hvar : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (ρ k).toReal) σsq)
    (hσ : 0 < σsq) :
    StableDomain ρ 2 (fun n => Real.sqrt σsq * Real.sqrt ((n : ℝ) / 2)) := by
  have hc := critical_of_hasSum ρ hcrit
  have hne : ρ 1 ≠ 1 := by
    intro he
    have hs := (ρ.apply_eq_one_iff 1).mp he
    have hzero : (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (ρ k).toReal) = fun _ => 0 := by
      funext k
      by_cases hk : k = 1
      · simp [hk]
      · have hk' : ρ k = 0 := (ρ.apply_eq_zero_iff k).2 (by simp [hs, hk])
        simp [hk']
    have heq := hvar.tsum_eq
    rw [hzero, tsum_zero] at heq
    exact hσ.ne' heq.symm
  have hi : Integrable (fun k : ℕ => ((k : ℝ) - 1) ^ 2) ρ.toMeasure := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun k : ℕ => sq_nonneg ((k : ℝ) - 1)),
      lintegral_countable']
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have heq (k : ℕ) : ENNReal.ofReal (((k : ℝ) - 1) ^ 2) * ρ k =
        ENNReal.ofReal (((k : ℝ) - 1) ^ 2 * (ρ k).toReal) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (ρ.apply_ne_top k)]
    simp_rw [heq]
    exact hvar.summable.tsum_ofReal_lt_top
  have hcenter : MemLp (fun k : ℕ => (k : ℝ) - 1) 2 ρ.toMeasure :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hi
  have hfin : MemLp (fun k : ℕ => (k : ℝ)) 2 ρ.toMeasure := by
    have heq : ((fun k : ℕ => (k : ℝ) - 1) + fun _ : ℕ => (1 : ℝ)) = fun k : ℕ => (k : ℝ) := by
      funext k
      exact sub_add_cancel (k : ℝ) 1
    rw [← heq]
    exact hcenter.add (memLp_const (1 : ℝ))
  have hs : BGW.Probability.RandomWalk.variance (stepLaw ρ) = σsq := by
    rw [BGW.Probability.RandomWalk.variance, Attraction.mean_stepLaw hc]
    simp only [sub_zero]
    rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [PMF.integral_eq_tsum _ _ hi, ← hvar.tsum_eq]
    simp only [smul_eq_mul, mul_comm]
  have hB := Attraction.stableDomain_norming_finiteVariance hc hne hfin
  convert hB using 1
  funext n
  rw [Attraction.norming_of_integrable_sq
    (Scalar.memLp_step_of_memLp_offspring hfin).integrable_sq, hs]

private theorem excLaw_two_map_coding_eq (b : ℝ) (hb : 0 < b) :
    ((excLaw 2 : Measure _).map
        (fun p : BGW.Skorokhod.D 1 ℝ × C(unitInterval, ℝ) =>
          toGHSpace (Coding.Space (b • p.2))) : Measure GHSpace) =
      (BGW.Combinatorics.Dissection.scaledCrtGHLaw (b * Real.sqrt 2) (by positivity) :
        Measure GHSpace) := by
  have hF : Measurable (fun p : BGW.Skorokhod.D 1 ℝ × C(unitInterval, ℝ) =>
      toGHSpace (Coding.Space (b • p.2))) :=
    lipschitzWith_two_toGHSpace.continuous.measurable.comp (measurable_snd.const_smul b)
  rw [BrownianIdentification.excLaw_two]
  change Measure.map (fun p : BGW.Skorokhod.D 1 ℝ × C(unitInterval, ℝ) =>
      toGHSpace (Coding.Space (b • p.2)))
    (Measure.map (fun e : C(unitInterval, ℝ) =>
      (BGW.Skorokhod.ofContinuous (T := 1) (Real.sqrt 2 • e), Real.sqrt 2 • e))
      BGW.ContinuumTrees.VervaatBridge.law) = _
  rw [Measure.map_map hF BrownianIdentification.measurable_sqrtTwoPair,
    BGW.Combinatorics.Dissection.scaledCrtGHLaw_eq_map]
  congr 1
  funext e
  change toGHSpace (Coding.Space (b • (Real.sqrt 2 • e))) =
    Coding.forgetToGH (Coding.rootedMeasuredGHSpace ((b * Real.sqrt 2) • e))
  rw [smul_smul]
  rfl

/-- The contracted looptree of a critical finite-variance tree converges to the scaled CRT
as in Theorem 1.2. -/
theorem contractedLoop_crt_limit (ρ : PMF ℕ) {σsq : ℝ}
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * (ρ k).toReal) 1)
    (hvar : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (ρ k).toReal) σsq) (hσ : 0 < σsq)
    (hadm : ∀ n : ℕ, bienaymeLaw ρ.toMeasure (sizeEvent (n + 1)) ≠ 0) :
    ∃ hc : 0 < Real.sqrt σsq / 2 + evenMass ρ / (2 * Real.sqrt σsq),
      ConvergesInDistribution
        (fun n : ℕ => ((bienaymeLaw ρ.toMeasure)[|sizeEvent (n + 1)]).map
          (fun τ => ghScale ((n : ℝ) ^ (-(1 / 2 : ℝ)))
            (BGW.RandomMaps.contractedGH (finiteTreeOrLeaf τ))))
        (BGW.Combinatorics.Dissection.scaledCrtGHLaw
          (Real.sqrt σsq / 2 + evenMass ρ / (2 * Real.sqrt σsq)) hc : Measure GHSpace) := by
  let σ := Real.sqrt σsq
  let B (n : ℕ) := σ * Real.sqrt ((n : ℝ) / 2)
  let a := 1 / 2 + evenMass ρ / 4 * (2 / σsq)
  let K := σ / Real.sqrt 2
  have hB : StableDomain ρ 2 B := finiteVariance_norming ρ hcrit hvar hσ
  have hσ' : 0 < σ := Real.sqrt_pos.mpr hσ
  have hK : 0 < K := by dsimp [K]; positivity
  have hm : 0 ≤ evenMass ρ := measureReal_nonneg
  have ha : 0 < a := by dsimp [a]; positivity
  have hr (n : ℕ) : ((n + 1 : ℕ) : ℝ) / (B (n + 1)) ^ 2 = 2 / σsq := by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    dsimp [B, σ]
    rw [mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt (by positivity)]
    field_simp [hn.ne', hσ.ne']
  have hrt : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (B (n + 1)) ^ 2) atTop
      (𝓝 (2 / σsq)) := by simp only [hr, tendsto_const_nhds]
  have hpaths := tendsto_exactContourHeightLoopHeight_of_scale hB
    (tendsto_add_atTop_nat 1) hadm hrt
  have hb : a + (1 - evenMass ρ / 2) * (2 / σsq) =
      1 / 2 + (1 - evenMass ρ / 4) * (2 / σsq) := by dsimp [a]; ring
  let S (n : ℕ) : Ioi (0 : ℝ) :=
    ⟨K * Real.sqrt (1 + (n : ℝ)⁻¹), show 0 < K * Real.sqrt (1 + (n : ℝ)⁻¹) by positivity⟩
  let S₀ : Ioi (0 : ℝ) := ⟨K, hK⟩
  have hS : Tendsto S atTop (𝓝 S₀) := by
    apply tendsto_subtype_rng.2
    simpa [S, S₀] using
      (((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1).sqrt.const_mul K)
  have hlim := tendsto_exactContractedGH_of_paths hB (tendsto_add_atTop_nat 1) hadm
    hcrit ha.le hrt hS (by rwa [hb])
  have hconstant : (K * a) * Real.sqrt 2 = σ / 2 + evenMass ρ / (2 * σ) := by
    have hsq : σ ^ 2 = σsq := Real.sq_sqrt hσ.le
    calc
      _ = σ * a := by
        dsimp [K]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      _ = _ := by
        dsimp [a]
        field_simp [hσ.ne', hσ'.ne']
        nlinarith only [congrArg (fun x : ℝ => x * evenMass ρ) hsq]
  have hc : 0 < σ / 2 + evenMass ρ / (2 * σ) := by positivity
  refine ⟨hc, fun f => ?_⟩
  have hmeasure := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f
  rw [show (((excLaw 2).map (fun p => toGHSpace (Coding.Space ((K * a) • p.2)))) :
      Measure GHSpace) = BGW.Combinatorics.Dissection.scaledCrtGHLaw _ hc by
    rw [ProbabilityMeasure.toMeasure_map, excLaw_two_map_coding_eq _ (mul_pos hK ha)]
    have hcongr {x y : ℝ} (h : x = y) (hx : 0 < x) (hy : 0 < y) :
        (BGW.Combinatorics.Dissection.scaledCrtGHLaw x hx : Measure GHSpace) =
          BGW.Combinatorics.Dissection.scaledCrtGHLaw y hy := by
      subst y
      rfl
    exact hcongr hconstant _ hc] at hmeasure
  apply hmeasure.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  congr 1
  rw [ProbabilityMeasure.toMeasure_map, exactTreeLaw_toMeasure ρ (n + 1) (hadm n)]
  congr 1
  funext τ
  rw [BGW.RandomMaps.contractedGH_eq_toGHSpace]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hscale : (S n : ℝ) * (1 / B (n + 1)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow]
    have hiden : (1 + (n : ℝ)⁻¹) * n = (n : ℝ) + 1 := by field_simp
    have hsqrt := Real.sqrt_mul (show 0 ≤ 1 + (n : ℝ)⁻¹ by positivity) (n : ℝ)
    rw [hiden] at hsqrt
    change (σ / Real.sqrt 2 * Real.sqrt (1 + (n : ℝ)⁻¹)) * _ = _
    dsimp [B]
    rw [Nat.cast_add, Nat.cast_one, Real.sqrt_div (by positivity), hsqrt]
    field_simp [hσ'.ne', (Real.sqrt_pos.mpr hnR).ne',
      (Real.sqrt_pos.mpr (show 0 < 1 + (n : ℝ)⁻¹ by positivity)).ne']
  rw [scaledContractedGH, CircleBound.ghScale_toGHSpace' _ (S n).2,
    Looptrees.Proofs.Corollary1_3.toGHSpace_scaledMetric_mul,
    CircleBound.ghScale_toGHSpace' _ (by positivity)]
  exact congrArg (fun c : Ioi (0 : ℝ) =>
    toGHSpace (ScaledMetric c (ContractedLoopPoint (finiteTreeOrLeaf τ))))
    (Subtype.ext hscale)

end PercolationLooptrees.Proofs.ContractedGaussian
