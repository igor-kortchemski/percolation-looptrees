module

public import PercolationLooptrees.Proofs.Shared.PeelingMarkov
public import PercolationLooptrees.Proofs.Shared.PeelingSeal
public import PercolationLooptrees.Proofs.Shared.PeelingTree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# Exhaustion of sealing rounds

Almost sure exhaustion for an abstract birth-time labelling of the hole vertices.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Preorder ProbabilityTheory
open scoped BigOperators Classical ENNReal ProbabilityTheory Topology

namespace PercolationLooptrees.Peeling

open PercolationLooptrees
open PercolationLooptrees.Proofs.PeelingChain
open PercolationLooptrees.Proofs.PeelingChain.HarmonicTree

namespace Proofs.PeelingExhaust

variable {E : Type} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Almost every one-step transition lies in the tree's child set. -/
lemma ae_stepLaw_mem_children (S : HarmonicTree E) (e : E) (he : S.weight e ≠ 0) :
    ∀ᵐ e₁ ∂stepLaw S e, e₁ ∈ S.children e := by
  rw [ae_iff]
  change stepLaw S e (S.children e)ᶜ = 0
  rw [stepLaw_apply S e he]
  apply ENNReal.tsum_eq_zero.mpr
  intro e₁
  by_cases h₁ : e₁ ∈ S.children e <;> simp [h₁]

/-- The two-step entrance bound, expressed as a bound on the probability of avoiding `G`
after both steps. -/
lemma stepLaw_twoStep_compl_le (S : HarmonicTree E) (G : Set E) {c : ℝ≥0∞} {k : ℕ} {e : E}
    (hk : e ∈ S.reach k) (heG : e ∉ G) (he : S.weight e ≠ 0)
    (hG : ∀ k, ∀ e ∈ S.reach k, e ∉ G →
      c * S.weight e ≤ (∑' e₁ : ↥(S.children e ∩ G), S.weight e₁) +
        ∑' e₁ : ↥(S.children e \ G), ∑' e₂ : ↥(S.children e₁ ∩ G), S.weight e₂) :
    (∫⁻ e₁, (if e₁ ∉ G then stepLaw S e₁ Gᶜ else 0) ∂stepLaw S e) ≤ 1 - c := by
  let f : E → ℝ≥0∞ := fun e₁ =>
    if e₁ ∈ S.children e ∧ e₁ ∉ G then stepLaw S e₁ Gᶜ else 0
  let q : E → ℝ≥0∞ := fun e₁ => if e₁ ∈ S.children e then stepLaw S e₁ G else 1
  let g : E → ℝ≥0∞ := fun e₁ => if e₁ ∈ G then 1 else q e₁
  let _ (e₁ : E) := stepLaw_isProbability S e₁
  have hfg (e₁ : E) : f e₁ + g e₁ = 1 := by
    let _ := stepLaw_isProbability S e₁
    by_cases h₁ : e₁ ∈ G
    · simp [f, g, h₁]
    · by_cases hc : e₁ ∈ S.children e
      · simp only [f, g, q, h₁, hc, and_true, not_false_eq_true, ↓reduceIte]
        rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
        exact tsub_add_cancel_of_le (prob_le_one : stepLaw S e₁ G ≤ 1)
      · simp [f, g, q, h₁, hc]
  have hsum : (∫⁻ e₁, f e₁ ∂stepLaw S e) + (∫⁻ e₁, g e₁ ∂stepLaw S e) = 1 := by
    rw [← lintegral_add_left (measurable_of_countable f)]
    simp_rw [hfg]
    let _ := stepLaw_isProbability S e
    simp
  have hg_one : (∫⁻ e₁, g e₁ ∂stepLaw S e) ≤ 1 := by
    calc
      (∫⁻ e₁, g e₁ ∂stepLaw S e) ≤ ∫⁻ _e₁, (1 : ℝ≥0∞) ∂stepLaw S e := by
        apply lintegral_mono
        intro e₁
        by_cases h₁ : e₁ ∈ G
        · simp [g, h₁]
        · by_cases hc : e₁ ∈ S.children e
          · simp only [g, q, h₁, hc, ↓reduceIte]
            exact (prob_le_one : stepLaw S e₁ G ≤ 1)
          · simp [g, q, h₁, hc]
      _ = 1 := by let _ := stepLaw_isProbability S e; simp
  have hfirst : (∑' e₁ : ↥(S.children e ∩ G), S.weight e₁) / S.weight e ≤
      stepLaw S e G := by
    rw [← stepLaw_mem_inter S e G he]
    exact measure_mono Set.inter_subset_right
  have hsecondpoint (e₁ : ↥(S.children e \ G)) :
      (∑' e₂ : ↥(S.children e₁.1 ∩ G), S.weight e₂) / S.weight e ≤
        stepLaw S e₁.1 G * (S.weight e₁.1 / S.weight e) := by
    by_cases hw : S.weight e₁.1 = 0
    · have hzero : (∑' e₂ : ↥(S.children e₁.1 ∩ G), S.weight e₂) = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro e₂
        exact weight_eq_zero_of_mem_children hw e₂.2.1
      simp [hw, hzero]
    · have hle : (∑' e₂ : ↥(S.children e₁.1 ∩ G), S.weight e₂) / S.weight e₁.1 ≤
          stepLaw S e₁.1 G := by
        rw [← stepLaw_mem_inter S e₁.1 G hw]
        exact measure_mono Set.inter_subset_right
      calc
        (∑' e₂ : ↥(S.children e₁.1 ∩ G), S.weight e₂) / S.weight e =
            ((∑' e₂ : ↥(S.children e₁.1 ∩ G), S.weight e₂) / S.weight e₁.1) *
              (S.weight e₁.1 / S.weight e) := by
          simp only [div_eq_mul_inv]
          rw [show (∑' e₂ : ↥(S.children e₁.1 ∩ G), S.weight e₂) *
                (S.weight e₁.1)⁻¹ * (S.weight e₁.1 * (S.weight e)⁻¹) =
              (∑' e₂ : ↥(S.children e₁.1 ∩ G), S.weight e₂) * (S.weight e)⁻¹ *
                ((S.weight e₁.1)⁻¹ * S.weight e₁.1) by ac_rfl,
            ENNReal.inv_mul_cancel hw (S.weight_ne_top e₁.1), mul_one]
        _ ≤ stepLaw S e₁.1 G * (S.weight e₁.1 / S.weight e) := mul_le_mul_left hle _
  have hsecond : (∑' e₁ : ↥(S.children e \ G),
        ∑' e₂ : ↥(S.children e₁ ∩ G), S.weight e₂) / S.weight e ≤
      ∫⁻ e₁ in Gᶜ, q e₁ ∂stepLaw S e := by
    calc
      _ ≤ ∫⁻ e₁ in S.children e \ G, stepLaw S e₁ G ∂stepLaw S e := by
        rw [lintegral_countable _ (Set.to_countable _)]
        simp only [div_eq_mul_inv]
        rw [← ENNReal.tsum_mul_right]
        apply ENNReal.tsum_le_tsum
        intro e₁
        rw [stepLaw_singleton S e e₁.1 he, ite_eq_left e₁.2.1]
        exact hsecondpoint e₁
      _ = ∫⁻ e₁ in S.children e \ G, q e₁ ∂stepLaw S e := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict MeasurableSet.of_discrete] with e₁ he₁
        simp [q, he₁.1]
      _ ≤ _ := lintegral_mono_set (fun _ h => h.2)
  have hsplit : (∫⁻ e₁, g e₁ ∂stepLaw S e) =
      stepLaw S e G + ∫⁻ e₁ in Gᶜ, q e₁ ∂stepLaw S e := by
    calc
      (∫⁻ e₁, g e₁ ∂stepLaw S e) = ∫⁻ e₁,
          G.indicator (fun _ => 1) e₁ + Gᶜ.indicator q e₁ ∂stepLaw S e := by
        apply lintegral_congr
        intro e₁
        by_cases h₁ : e₁ ∈ G <;> simp [g, h₁]
      _ = (∫⁻ e₁, G.indicator (fun _ => 1) e₁ ∂stepLaw S e) +
          ∫⁻ e₁, Gᶜ.indicator q e₁ ∂stepLaw S e :=
        lintegral_add_left (measurable_of_countable _) _
      _ = _ := by rw [lintegral_indicator MeasurableSet.of_discrete,
        lintegral_indicator MeasurableSet.of_discrete]; simp
  have hnorm : c ≤ (∑' e₁ : ↥(S.children e ∩ G), S.weight e₁) / S.weight e +
      (∑' e₁ : ↥(S.children e \ G), ∑' e₂ : ↥(S.children e₁ ∩ G), S.weight e₂) /
        S.weight e := by
    calc
      c = (c * S.weight e) * (S.weight e)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel he (S.weight_ne_top e), mul_one]
      _ ≤ ((∑' e₁ : ↥(S.children e ∩ G), S.weight e₁) +
          ∑' e₁ : ↥(S.children e \ G), ∑' e₂ : ↥(S.children e₁ ∩ G), S.weight e₂) *
          (S.weight e)⁻¹ :=
        mul_le_mul_left (hG k e hk heG) _
      _ = _ := by simp only [div_eq_mul_inv, add_mul]
  have hcG : c ≤ ∫⁻ e₁, g e₁ ∂stepLaw S e := by
    rw [hsplit]
    exact hnorm.trans (add_le_add hfirst hsecond)
  have hf : (∫⁻ e₁, (if e₁ ∉ G then stepLaw S e₁ Gᶜ else 0) ∂stepLaw S e) =
      ∫⁻ e₁, f e₁ ∂stepLaw S e := by
    apply lintegral_congr_ae
    filter_upwards [ae_stepLaw_mem_children S e he] with e₁ he₁
    by_cases h₁ : e₁ ∈ G <;> simp [f, h₁, he₁]
  rw [hf, ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hg_one) hsum]
  exact tsub_le_tsub_left hcG 1

/-- Two-step entrance probability bounds the avoidance probabilities along the chain. -/
lemma chain_avoid_two (S : HarmonicTree E) (G : Set E) {c : ℝ≥0∞} (k : ℕ)
    (hG : ∀ k, ∀ e ∈ S.reach k, e ∉ G →
      c * S.weight e ≤ (∑' e₁ : ↥(S.children e ∩ G), S.weight e₁) +
        ∑' e₁ : ↥(S.children e \ G), ∑' e₂ : ↥(S.children e₁ ∩ G), S.weight e₂) :
    S.chain (S.avoid G (k + 2)) ≤ (1 - c) * S.chain (S.avoid G k) := by
  let _ := fun k => stepKernel_isMarkov S k
  let P := S.chain
  let F₁ : (ℕ → E) → (Π _ : Finset.Iic k, E) × E :=
    fun ω => (frestrictLe k ω, ω (k + 1))
  let F₂ : (ℕ → E) → (Π _ : Finset.Iic (k + 1), E) × E :=
    fun ω => (frestrictLe (k + 1) ω, ω (k + 2))
  let B := S.prefixAvoid G k
  let Φ : ((Π _ : Finset.Iic k, E) × E) → ℝ≥0∞ := fun z =>
    if z.1 ∈ B ∧ z.2 ∉ G then stepLaw S z.2 Gᶜ else 0
  have hT : MeasurableSet ({e | e ∉ G} : Set E) := MeasurableSet.of_discrete
  have hF₁ : P.map F₁ = (P.map (frestrictLe k)) ⊗ₘ stepKernel S k := by
    dsimp only [P, F₁, chain]
    exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => E) (μ₀ := Measure.dirac S.root) (κ := stepKernel S) (a := k)).symm
  have hF₂ : P.map F₂ = (P.map (frestrictLe (k + 1))) ⊗ₘ stepKernel S (k + 1) := by
    dsimp only [P, F₂, chain]
    exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => E) (μ₀ := Measure.dirac S.root) (κ := stepKernel S) (a := k + 1)).symm
  have hpre (ω : ℕ → E) :
      frestrictLe (k + 1) ω ∈ S.prefixAvoid G (k + 1) ↔
        frestrictLe k ω ∈ B ∧ ω (k + 1) ∉ G := by
    constructor
    · intro h
      refine ⟨fun j => h ⟨j.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp j.2))⟩,
        h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩⟩
    · rintro ⟨hk, hn⟩ j
      have hj := Finset.mem_Iic.mp j.2
      rcases Nat.eq_or_lt_of_le hj with hj' | hj'
      · have : j.1 = k + 1 := hj'
        simpa [this] using hn
      · exact hk ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hj')⟩
  have hpair : P.map F₂ (S.prefixAvoid G (k + 1) ×ˢ {e | e ∉ G}) =
      P (S.avoid G (k + 2)) := by
    rw [Measure.map_apply ((measurable_frestrictLe _).prodMk (measurable_pi_apply _))
      (MeasurableSet.of_discrete.prod hT)]
    congr 1
    ext ω
    change ((∀ j : Finset.Iic (k + 1), ω j.1 ∉ G) ∧ ω (k + 2) ∉ G) ↔
      ∀ j ≤ k + 2, ω j ∉ G
    constructor
    · rintro ⟨hp, hn⟩ j hj
      by_cases hjk : j ≤ k + 1
      · exact hp ⟨j, Finset.mem_Iic.mpr hjk⟩
      · have : j = k + 2 := by omega
        simpa [this] using hn
    · intro h
      exact ⟨fun j => h j.1 (by have := Finset.mem_Iic.mp j.2; omega), h (k + 2) le_rfl⟩
  have hrewrite : P (S.avoid G (k + 2)) = ∫⁻ z, Φ z ∂P.map F₁ := by
    rw [← hpair, hF₂, Measure.compProd_apply_prod MeasurableSet.of_discrete hT,
      ← lintegral_indicator MeasurableSet.of_discrete]
    rw [lintegral_map (measurable_of_countable _) (measurable_frestrictLe _),
      lintegral_map (measurable_of_countable _) ((measurable_frestrictLe _).prodMk
        (measurable_pi_apply _))]
    apply lintegral_congr
    intro ω
    change (S.prefixAvoid G (k + 1)).indicator
      (fun x => stepLaw S (x ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) Gᶜ)
      (frestrictLe (k + 1) ω) = Φ (F₁ ω)
    by_cases h : frestrictLe (k + 1) ω ∈ S.prefixAvoid G (k + 1)
    · rw [Set.indicator_of_mem h]
      change stepLaw S (ω (k + 1)) Gᶜ =
        if frestrictLe k ω ∈ B ∧ ω (k + 1) ∉ G then stepLaw S (ω (k + 1)) Gᶜ else 0
      rw [ite_eq_left ((hpre ω).mp h)]
    · rw [Set.indicator_of_notMem h]
      change 0 = if frestrictLe k ω ∈ B ∧ ω (k + 1) ∉ G then
        stepLaw S (ω (k + 1)) Gᶜ else 0
      rw [ite_eq_right]
      intro hcon
      exact h ((hpre ω).mpr hcon)
  have hdouble : P (S.avoid G (k + 2)) =
      ∫⁻ ω, (∫⁻ e₁, Φ (frestrictLe k ω, e₁) ∂stepLaw S (ω k)) ∂P := by
    rw [hrewrite, hF₁, Measure.lintegral_compProd (measurable_of_countable _),
      lintegral_map (measurable_of_countable _) (measurable_frestrictLe _)]
    rfl
  rw [hdouble]
  have hbound : (fun ω => ∫⁻ e₁, Φ (frestrictLe k ω, e₁) ∂stepLaw S (ω k)) ≤ᵐ[P]
      fun ω => (1 - c) * (S.avoid G k).indicator 1 ω := by
    filter_upwards [ae_good_step S k, ae_weight_ne_zero S k] with ω hω hw
    by_cases hp : frestrictLe k ω ∈ B
    · have hωG : ω k ∉ G := hp ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      have hstep : (∫⁻ e₁, Φ (frestrictLe k ω, e₁) ∂stepLaw S (ω k)) =
          ∫⁻ e₁, (if e₁ ∉ G then stepLaw S e₁ Gᶜ else 0) ∂stepLaw S (ω k) := by
        apply lintegral_congr
        intro e₁
        simp [Φ, hp]
      rw [hstep, Set.indicator_of_mem (show ω ∈ S.avoid G k from
        fun j hj => hp ⟨j, Finset.mem_Iic.mpr hj⟩), Pi.one_apply, mul_one]
      exact stepLaw_twoStep_compl_le S G hω.1 hωG hw hG
    · have hz : (∫⁻ e₁, Φ (frestrictLe k ω, e₁) ∂stepLaw S (ω k)) = 0 := by
        simp [Φ, hp]
      rw [hz]
      exact bot_le
  calc
    _ ≤ ∫⁻ ω, (1 - c) * (S.avoid G k).indicator 1 ω ∂P := lintegral_mono_ae hbound
    _ = (1 - c) * P (S.avoid G k) := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_indicator_one (measurableSet_avoid S G k)]

lemma chain_avoid_two_le_pow (S : HarmonicTree E) (G : Set E) {c : ℝ≥0∞}
    (hG : ∀ k, ∀ e ∈ S.reach k, e ∉ G →
      c * S.weight e ≤ (∑' e₁ : ↥(S.children e ∩ G), S.weight e₁) +
        ∑' e₁ : ↥(S.children e \ G), ∑' e₂ : ↥(S.children e₁ ∩ G), S.weight e₂) (k : ℕ) :
    S.chain (S.avoid G (2 * k)) ≤ (1 - c) ^ k := by
  let _ := isProbabilityMeasure_chain S
  induction k with
  | zero => simpa using (prob_le_one : S.chain (S.avoid G 0) ≤ 1)
  | succ k ih =>
      rw [Nat.mul_succ]
      calc
        S.chain (S.avoid G (2 * k + 2)) ≤ (1 - c) * S.chain (S.avoid G (2 * k)) :=
          chain_avoid_two S G (2 * k) hG
        _ ≤ (1 - c) * (1 - c) ^ k := mul_le_mul_right ih _
        _ = (1 - c) ^ (k + 1) := by rw [pow_succ]; ac_rfl

/-- Uniform two-step entrance probability gives almost sure entrance. -/
theorem ae_exists_mem_of_twoStep (S : HarmonicTree E) (G : Set E) {c : ℝ≥0∞}
    (hc : c ≠ 0)
    (hG : ∀ k, ∀ e ∈ S.reach k, e ∉ G →
      c * S.weight e ≤ (∑' e₁ : ↥(S.children e ∩ G), S.weight e₁) +
        ∑' e₁ : ↥(S.children e \ G), ∑' e₂ : ↥(S.children e₁ ∩ G), S.weight e₂) :
    ∀ᵐ ω ∂S.chain, ∃ k, ω k ∈ G := by
  rw [ae_iff]
  have hlim : Tendsto (fun k : ℕ => S.chain (S.avoid G (2 * k))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ => (0 : ℝ≥0∞)) (h := fun k : ℕ => (1 - c) ^ k)
      tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc)) (fun _ => bot_le)
      (fun k => chain_avoid_two_le_pow S G hG k)
  apply le_antisymm
  · apply ge_of_tendsto hlim
    filter_upwards [] with k
    apply measure_mono
    intro ω hω j hj hjG
    exact hω ⟨j, hjG⟩
  · exact bot_le

private lemma rc_pos_X6 : 0 < rc := by rw [rc]; positivity
private lemma rc_nonneg_X6 : 0 ≤ rc := rc_pos_X6.le

private lemma peelWeight_cons_X6 {rule : History → ℕ} {h : History} {s : Step}
    (hh : History.Follows rule h) (hs : s.ValidAt (History.perim h))
    (hpos : s.pos = rule h) :
    peelWeight rule (s :: h) = peelWeight rule h *
      ENNReal.ofReal (rc ^ s.cost * Cp (s.perimAfter (History.perim h)) / Cp (History.perim h)) := by
  have hf : History.Follows rule (s :: h) := ⟨hh, hs, hpos⟩
  have hp := one_le_perim hh
  simp only [peelWeight, hf, hh, ↓reduceIte, History.cost, History.perim, pow_add]
  rw [ENNReal.ofReal_div_of_pos (Cp_pos hp), ENNReal.ofReal_div_of_pos (Cp_pos (p := 1) (by omega)),
    ENNReal.ofReal_div_of_pos (Cp_pos (by simp))]
  have hpa : 0 < Cp (s.perimAfter (History.perim h)) := by
    have h := one_le_perim hf
    exact Cp_pos (by simpa [History.perim] using h)
  have hout : ENNReal.ofReal ((rc ^ History.cost h * rc ^ s.cost) *
      Cp (s.perimAfter (History.perim h))) =
      ENNReal.ofReal (rc ^ History.cost h * rc ^ s.cost) *
        ENNReal.ofReal (Cp (s.perimAfter (History.perim h))) :=
    @ENNReal.ofReal_mul (rc ^ History.cost h * rc ^ s.cost)
      (Cp (s.perimAfter (History.perim h)))
      (mul_nonneg (pow_nonneg rc_nonneg_X6 _) (pow_nonneg rc_nonneg_X6 _))
  have hin : ENNReal.ofReal (rc ^ History.cost h * rc ^ s.cost) =
      ENNReal.ofReal (rc ^ History.cost h) * ENNReal.ofReal (rc ^ s.cost) :=
    @ENNReal.ofReal_mul (rc ^ History.cost h) (rc ^ s.cost)
      (pow_nonneg rc_nonneg_X6 _)
  have hleft : ENNReal.ofReal (rc ^ History.cost h * Cp (History.perim h)) =
      ENNReal.ofReal (rc ^ History.cost h) * ENNReal.ofReal (Cp (History.perim h)) :=
    ENNReal.ofReal_mul (pow_nonneg rc_nonneg_X6 _)
  have hright : ENNReal.ofReal (rc ^ s.cost * Cp (s.perimAfter (History.perim h))) =
      ENNReal.ofReal (rc ^ s.cost) * ENNReal.ofReal (Cp (s.perimAfter (History.perim h))) :=
    ENNReal.ofReal_mul (pow_nonneg rc_nonneg_X6 _)
  rw [hout, hin, hleft, hright]
  simp only [div_eq_mul_inv]
  have hCp0 : ENNReal.ofReal (Cp (History.perim h)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Cp_pos hp)).ne'
  calc
    _ = 1 * (ENNReal.ofReal (Cp (s.perimAfter (History.perim h))) *
        (ENNReal.ofReal (rc ^ History.cost h) * (ENNReal.ofReal (rc ^ s.cost) *
          (ENNReal.ofReal (Cp 1))⁻¹))) := by rw [one_mul]; ac_rfl
    _ = (ENNReal.ofReal (Cp (History.perim h)) *
          (ENNReal.ofReal (Cp (History.perim h)))⁻¹) *
        (ENNReal.ofReal (Cp (s.perimAfter (History.perim h))) *
          (ENNReal.ofReal (rc ^ History.cost h) * (ENNReal.ofReal (rc ^ s.cost) *
            (ENNReal.ofReal (Cp 1))⁻¹))) := by
      rw [ENNReal.mul_inv_cancel hCp0 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by ac_rfl

private lemma peelWeight_ne_zero_X6 {rule : History → ℕ} {h : History}
    (hh : History.Follows rule h) : peelWeight rule h ≠ 0 := by
  have hp := one_le_perim hh
  simp only [peelWeight, hh, ↓reduceIte]
  exact (ENNReal.ofReal_pos.mpr (div_pos
    (mul_pos (pow_pos rc_pos_X6 _) (Cp_pos hp)) (Cp_pos (p := 1) (by omega)))).ne'

private lemma ear_weight_X6 {rule : History → ℕ} {h : History} {s : Step}
    (hh : History.Follows rule h) (hs : s.ValidAt (History.perim h))
    (hpos : s.pos = rule h) (hcost : s.cost = 0)
    (hperim : s.perimAfter (History.perim h) = History.perim h - 1)
    (hp : 2 ≤ History.perim h) :
    peelWeight rule h * ENNReal.ofReal (1 / 18 : ℝ) ≤ peelWeight rule (s :: h) := by
  rw [peelWeight_cons_X6 hh hs hpos, hcost, hperim]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  simpa using Cp_pred_div_Cp_ge (History.perim h) hp

private lemma grow_weight_X6 {rule : History → ℕ} {h : History} (k : ℕ)
    (hh : History.Follows rule h) (hk : k = rule h) (hp : History.perim h = 1) :
    peelWeight rule h * ENNReal.ofReal rc ≤ peelWeight rule (Step.grow k :: h) := by
  have hCp : Cp 2 = 18 * Cp 1 := by
    have h := Cp_succ (p := 1) (by omega)
    norm_num at h ⊢
    exact h
  rw [peelWeight_cons_X6 (s := Step.grow k) hh (by trivial)
    (show (Step.grow k).pos = rule h from hk)]
  simp only [Step.cost, Step.perimAfter, pow_one, hp]
  rw [show (1 + 1 : ℕ) = 2 by omega, hCp]
  have hCp1 : Cp 1 ≠ 0 := (Cp_pos (p := 1) (by omega)).ne'
  rw [show rc * (18 * Cp 1) / Cp 1 = 18 * rc by field_simp]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  have := rc_pos_X6
  nlinarith

private lemma grow_ear_weight_X6 {rule : History → ℕ} {h : History} {s : Step} (k : ℕ)
    (hh : History.Follows rule h) (hk : k = rule h) (hp : History.perim h = 1)
    (hs : s.ValidAt (History.perim (Step.grow k :: h)))
    (hpos : s.pos = rule (Step.grow k :: h)) (hcost : s.cost = 0)
    (hperim : s.perimAfter (History.perim (Step.grow k :: h)) =
      History.perim (Step.grow k :: h) - 1) :
    peelWeight rule h * ENNReal.ofReal rc ≤ peelWeight rule (s :: Step.grow k :: h) := by

  have hg : History.Follows rule (Step.grow k :: h) :=
    ⟨hh, trivial, show (Step.grow k).pos = rule h from hk⟩
  have hCp : Cp 2 = 18 * Cp 1 := by
    have h := Cp_succ (p := 1) (by omega)
    norm_num at h ⊢
    exact h
  have hCp1 : Cp 1 ≠ 0 := (Cp_pos (p := 1) (by omega)).ne'
  have hCp2 : Cp 2 ≠ 0 := (Cp_pos (p := 2) (by omega)).ne'
  have hratio : (rc ^ (Step.grow k).cost * Cp 2 / Cp 1) * (rc ^ s.cost * Cp 1 / Cp 2) = rc := by
    rw [hcost, hCp]
    simp only [Step.cost, pow_one, pow_zero, one_mul]
    field_simp
  rw [peelWeight_cons_X6 hg hs hpos,
    peelWeight_cons_X6 (s := Step.grow k) hh (by trivial)
      (show (Step.grow k).pos = rule h from hk)]
  simp only [History.perim, hp, Step.perimAfter] at hperim ⊢
  rw [hcost, hperim]
  simp only [Step.cost, pow_zero, pow_one, one_mul, Nat.reduceAdd, Nat.reduceSub]
  have hmul : ENNReal.ofReal ((rc ^ (Step.grow k).cost * Cp 2 / Cp 1) *
      (rc ^ s.cost * Cp 1 / Cp 2)) =
      ENNReal.ofReal (rc ^ (Step.grow k).cost * Cp 2 / Cp 1) *
        ENNReal.ofReal (rc ^ s.cost * Cp 1 / Cp 2) := by
    apply ENNReal.ofReal_mul
    exact div_nonneg (mul_nonneg (pow_nonneg rc_nonneg_X6 _) (Cp_pos (p := 2) (by omega)).le)
      (Cp_pos (p := 1) (by omega)).le
  conv_lhs =>
    rw [← hratio, hmul]
  rw [hcost]
  simp only [Step.cost, pow_one, pow_zero, one_mul, mul_assoc]
  exact le_rfl

private def oldLabels (ages : History → List ℕ) (t : ℕ) (h : History) : Finset ℕ :=
  (ages h).toFinset.filter (· ≤ t)

private def oldCard (ages : History → List ℕ) (t : ℕ) (h : History) : ℕ :=
  (oldLabels ages t h).card

private lemma mem_oldLabels {ages : History → List ℕ} {t : ℕ} {h : History} {a : ℕ} :
    a ∈ oldLabels ages t h ↔ a ∈ ages h ∧ a ≤ t := by simp [oldLabels]

private lemma oldCard_le_length (ages : History → List ℕ) (t : ℕ) (h : History) :
    oldCard ages t h ≤ (ages h).length := by
  exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)

private lemma oldCard_child_le {rule : History → ℕ} {ages : History → List ℕ}
    (hA : AgeStructure rule ages) {t : ℕ} {h : History} {s : Step}
    (hf : History.Follows rule (s :: h)) (ht : t ≤ h.length) :
    oldCard ages t (s :: h) ≤ oldCard ages t h := by
  apply Finset.card_le_card
  intro a ha
  have ha' := mem_oldLabels.mp ha
  rw [mem_oldLabels]
  rcases hA.mem_child h s hf a ha'.1 with hold | hnew
  · exact ⟨hold, ha'.2⟩
  · omega

private lemma oldCard_ear_lt {ages : History → List ℕ}
    {t : ℕ} {h : History} {s : Step}
    (hm : ∃ m ∈ ages h, (∀ a ∈ ages h, m ≤ a) ∧
      ∀ a ∈ ages (s :: h), a ∈ ages h ∧ a ≠ m)
    (hne : oldLabels ages t h ≠ ∅) : oldCard ages t (s :: h) < oldCard ages t h := by
  obtain ⟨m, hm, hmin, hnew⟩ := hm
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have ha' := mem_oldLabels.mp ha
  have hmt : m ≤ t := (hmin a ha'.1).trans ha'.2
  have hmold : m ∈ oldLabels ages t h := mem_oldLabels.mpr ⟨hm, hmt⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨m, hmold, ?_⟩
    intro hmchild
    exact (hnew m (mem_oldLabels.mp hmchild).1).2 rfl
  · intro a ha
    have ha' := mem_oldLabels.mp ha
    exact mem_oldLabels.mpr ⟨(hnew a ha'.1).1, ha'.2⟩

private lemma follows_of_below_X6 {rule : History → ℕ} {t : ℕ} {e h : History}
    (he : e ∈ (peelTree rule).reach t) (hh : h ∈ (peelTree rule).Below e) :
    History.Follows rule h := by
  obtain ⟨n, hn⟩ := exists_desc_of_mem_below hh
  have hr := descX3_reach he hn
  rw [peelTree_reach] at hr
  exact hr.1

private lemma append_of_below_X6 {rule : History → ℕ} {e h : History} {n : ℕ}
    (hn : h ∈ descX3 (peelTree rule) e n) : ∃ l : History, h = l ++ e ∧ l.length = n := by
  induction n generalizing h with
  | zero =>
      have he : h = e := mem_descX3_zero.mp hn
      exact ⟨[], by simp [he], rfl⟩
  | succ n ih =>
      obtain ⟨x, hx, hchild⟩ := mem_descX3_succ.mp hn
      obtain ⟨l, rfl, hl⟩ := ih hx
      rw [peelTree_children] at hchild
      obtain ⟨s, hs, _⟩ := hchild.2
      subst h
      exact ⟨s :: l, rfl, by simp [hl]⟩

private lemma drop_of_below_X6 {rule : History → ℕ} {t : ℕ} {e h : History}
    (he : e ∈ (peelTree rule).reach t) (hh : h ∈ (peelTree rule).Below e) :
    h.drop (h.length - t) = e := by
  obtain ⟨n, hn⟩ := exists_desc_of_mem_below hh
  obtain ⟨l, rfl, _⟩ := append_of_below_X6 hn
  have he' := he
  rw [peelTree_reach] at he'
  simp [he'.2]

private lemma twoStep_progress_X6 {rule : History → ℕ} {ages : History → List ℕ}
    (hA : AgeStructure rule ages) {t : ℕ} {h : History}
    (hf : History.Follows rule h) (ht : t ≤ h.length) {n : ℕ} (hn : 0 < n)
    (hle : oldCard ages t h ≤ n) (hnot : ¬ oldCard ages t h < n) :
    min (ENNReal.ofReal (1 / 18 : ℝ)) (ENNReal.ofReal rc) * peelWeight rule h ≤
      (∑' h₁ : ↥(peelChildren rule h ∩ {x | oldCard ages t x < n}), peelWeight rule h₁) +
        ∑' h₁ : ↥(peelChildren rule h \ {x | oldCard ages t x < n}),
          ∑' h₂ : ↥(peelChildren rule h₁ ∩ {x | oldCard ages t x < n}), peelWeight rule h₂ := by
  have hc : oldCard ages t h = n := by omega
  have hne : oldLabels ages t h ≠ ∅ := by
    apply Finset.nonempty_iff_ne_empty.mp
    rw [← Finset.card_pos]
    change 0 < oldCard ages t h
    omega
  by_cases hp : History.perim h = 1
  · let g : History := Step.grow (rule h) :: h
    have hg : History.Follows rule g := ⟨hf, trivial, rfl⟩
    have hgc : g ∈ peelChildren rule h := ⟨hf, Step.grow (rule h), rfl, trivial, rfl⟩
    by_cases hgood : oldCard ages t g < n
    · have hw : peelWeight rule h * min (ENNReal.ofReal (1 / 18 : ℝ)) (ENNReal.ofReal rc) ≤
          peelWeight rule g := by
        apply (mul_le_mul_right (min_le_right _ _) _).trans
        exact grow_weight_X6 (rule h) hf rfl hp
      have hm := hw.trans (ENNReal.le_tsum
        (f := fun x : ↥(peelChildren rule h ∩ {x | oldCard ages t x < n}) => peelWeight rule x.1)
        ⟨g, hgc, hgood⟩)
      simpa [mul_comm] using hm.trans (le_add_right le_rfl)
    · have hgt : t ≤ g.length := by simp [g]; omega
      have hmono := oldCard_child_le hA hg ht
      have hgne : oldLabels ages t g ≠ ∅ := by
        apply Finset.nonempty_iff_ne_empty.mp
        rw [← Finset.card_pos]
        change 0 < oldCard ages t g
        have hm := oldCard_child_le hA hg ht
        omega
      have hp2 : 2 ≤ History.perim g := by simp [g, History.perim, Step.perimAfter, hp]
      obtain ⟨s, hs, hpos, hcost, hperim, hm⟩ := hA.ear g hg hp2
      let e : History := s :: g
      have he : History.Follows rule e := ⟨hg, hs, hpos⟩
      have hec : e ∈ peelChildren rule g := ⟨hg, s, rfl, hs, hpos⟩
      have hegood : oldCard ages t e < n := by
        change oldCard ages t (s :: g) < n
        have hlt := oldCard_ear_lt hm hgne
        have hmle := oldCard_child_le hA hg ht
        rw [← hc]
        exact hlt.trans_le hmle
      have hw : peelWeight rule h * min (ENNReal.ofReal (1 / 18 : ℝ)) (ENNReal.ofReal rc) ≤
          peelWeight rule e := by
        apply (mul_le_mul_right (min_le_right _ _) _).trans
        exact grow_ear_weight_X6 (rule h) hf rfl hp hs hpos hcost hperim
      have hle' := (ENNReal.le_tsum
        (f := fun x : ↥(peelChildren rule g ∩ {x | oldCard ages t x < n}) => peelWeight rule x.1)
        ⟨e, hec, hegood⟩).trans
        (ENNReal.le_tsum
          (f := fun x : ↥(peelChildren rule h \ {x | oldCard ages t x < n}) =>
            ∑' y : ↥(peelChildren rule x.1 ∩ {z | oldCard ages t z < n}), peelWeight rule y.1)
          ⟨g, hgc, hgood⟩)
      simpa [mul_comm] using (hw.trans hle').trans (le_add_left le_rfl)
  · have hp2 : 2 ≤ History.perim h := by
      have := one_le_perim hf
      omega
    obtain ⟨s, hs, hpos, hcost, hperim, hm⟩ := hA.ear h hf hp2
    let e : History := s :: h
    have hec : e ∈ peelChildren rule h := ⟨hf, s, rfl, hs, hpos⟩
    have hegood : oldCard ages t e < n := by
      change oldCard ages t (s :: h) < n
      have hlt := oldCard_ear_lt hm hne
      rwa [← hc]
    have hw : peelWeight rule h * min (ENNReal.ofReal (1 / 18 : ℝ)) (ENNReal.ofReal rc) ≤
        peelWeight rule e := by
      apply (mul_le_mul_right (min_le_left _ _) _).trans
      exact ear_weight_X6 hf hs hpos hcost hperim hp2
    have hm := hw.trans (ENNReal.le_tsum
      (f := fun x : ↥(peelChildren rule h ∩ {x | oldCard ages t x < n}) => peelWeight rule x.1)
      ⟨e, hec, hegood⟩)
    simpa [mul_comm] using hm.trans (le_add_right le_rfl)

/-- Two-step uniform entrance below a reachable state. -/
theorem ae_exists_mem_of_twoStep_below_of_reach (S : HarmonicTree E) {k : ℕ} {e : E}
    (hk : e ∈ S.reach k) (he : S.weight e ≠ 0) (G : Set E) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hG : ∀ e' ∈ S.Below e, e' ∉ G →
      c * S.weight e' ≤ (∑' e₁ : ↥(S.children e' ∩ G), S.weight e₁) +
        ∑' e₁ : ↥(S.children e' \ G), ∑' e₂ : ↥(S.children e₁ ∩ G), S.weight e₂) :
    ∀ᵐ ω ∂(S.subtree e he).chain, ∃ n, ω n ∈ G := by
  apply ae_exists_mem_of_twoStep (S.subtree e he) G hc
  intro n x hx hxG
  obtain ⟨hxB, _⟩ := reach_subtreeX3 he hk hx
  rw [subtree_children S e he hxB, subtree_weight_of_belowX3 he hxB]
  have hsum (A : Set E) : (∑' y : ↥(S.children x ∩ A), (S.subtree e he).weight y.1) =
      (∑' y : ↥(S.children x ∩ A), S.weight y.1) / S.weight e := by
    calc
      _ = ∑' y : ↥(S.children x ∩ A), S.weight y.1 / S.weight e := by
        apply tsum_congr
        intro y
        exact subtree_weight_of_belowX3 he (children_subset_below hxB y.2.1)
      _ = _ := by simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  have hsum' (y : ↥(S.children x \ G)) :
      (∑' z : ↥((S.subtree e he).children y.1 ∩ G), (S.subtree e he).weight z.1) =
        (∑' z : ↥(S.children y.1 ∩ G), S.weight z.1) / S.weight e := by
    have hyB := children_subset_below hxB y.2.1
    rw [subtree_children S e he hyB]
    calc
      _ = ∑' z : ↥(S.children y.1 ∩ G), S.weight z.1 / S.weight e := by
        apply tsum_congr
        intro z
        exact subtree_weight_of_belowX3 he (children_subset_below hyB z.2.1)
      _ = _ := by simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  simp_rw [hsum']
  rw [hsum]
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  simpa only [div_eq_mul_inv, mul_assoc, add_mul, ENNReal.tsum_mul_right] using
    mul_le_mul_left (hG x hxB hxG) (S.weight e)⁻¹

private lemma oldCard_below_le {rule : History → ℕ} {ages : History → List ℕ}
    (hA : AgeStructure rule ages) {e h : History} {t u : ℕ}
    (he : e ∈ (peelTree rule).reach u) (hu : t ≤ e.length)
    (hh : h ∈ (peelTree rule).Below e) : oldCard ages t h ≤ oldCard ages t e := by
  obtain ⟨n, hn⟩ := exists_desc_of_mem_below hh
  induction n generalizing h with
  | zero => rw [mem_descX3_zero.mp hn]
  | succ n ih =>
      obtain ⟨x, hx, hchild⟩ := mem_descX3_succ.mp hn
      have hxB : x ∈ (peelTree rule).Below e := mem_below_of_desc ⟨u, he⟩ hx
      have hxR : x ∈ (peelTree rule).reach (u + n) := descX3_reach he hx
      have hxt : t ≤ x.length := by
        have hx' := hxR
        rw [peelTree_reach] at hx'
        have he' := he
        rw [peelTree_reach] at he'
        have hxlen := hx'.2
        have helen := he'.2
        omega
      rw [peelTree_children] at hchild
      obtain ⟨s, rfl, _⟩ := hchild.2
      exact (oldCard_child_le hA (follows_of_below_X6 he hh) hxt).trans (ih hxB hx)


omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma path_reach_X6 (T : HarmonicTree E) {n j : ℕ} (x : ℕ → E) (hj : j ≤ n)
    (hp : x 0 = T.root ∧ ∀ i < n, x (i + 1) ∈ T.children (x i)) : x j ∈ T.reach j := by
  induction n generalizing j with
  | zero =>
      have : j = 0 := by omega
      subst j
      exact mem_reach_zero.mpr hp.1
  | succ n ih =>
      have hpre : x 0 = T.root ∧ ∀ i < n, x (i + 1) ∈ T.children (x i) :=
        ⟨hp.1, fun i hi => hp.2 i (Nat.lt_succ_of_lt hi)⟩
      by_cases hjn : j = n + 1
      · subst j
        exact mem_reach_succ.mpr ⟨x n, ih (j := n) (by omega) hpre, hp.2 n (by omega)⟩
      · exact ih (j := j) (by omega) hpre

/-- Chain measures of nested subtrees agree: their finite descendant paths have the same
probabilities, although their children can differ at unreachable states. -/
private lemma subtree_subtree_chain_X6 (S : HarmonicTree E) {k l : ℕ} {e x : E}
    (hk : e ∈ S.reach k) (he : S.weight e ≠ 0) (hwx : S.weight x ≠ 0)
    (hxt : (S.subtree e he).weight x ≠ 0) (hxk : x ∈ (S.subtree e he).reach l) :
    ((S.subtree e he).subtree x hxt).chain = (S.subtree x hwx).chain := by
  let T := S.subtree e he
  let U := T.subtree x hxt
  let V := S.subtree x hwx
  have hxorig : x ∈ S.reach (k + l) := (reach_subtreeX3 he hk hxk).2
  have hnodup (n : ℕ) (y : ℕ → E)
      (hpN : y 0 = U.root ∧ ∀ i < n, y (i + 1) ∈ U.children (y i)) :
      ∀ j ≤ n, y j ∈ T.reach (l + j) := by
    intro j hj
    exact (reach_subtreeX3 hxt hxk (path_reach_X6 U y hj hpN)).2
  have hforward (n : ℕ) (y : ℕ → E)
      (hpN : y 0 = U.root ∧ ∀ i < n, y (i + 1) ∈ U.children (y i)) :
      y 0 = V.root ∧ ∀ i < n, y (i + 1) ∈ V.children (y i) := by
    have hroot : y 0 = x := hpN.1.trans (subtree_root T x hxt)
    have hreach : ∀ j ≤ n, y j ∈ V.reach j := by
      intro j hj
      induction j with
      | zero =>
          exact mem_reach_zero.mpr (hroot.trans (subtree_root S x hwx).symm)
      | succ j ih =>
          have hprevU : y j ∈ U.reach j := path_reach_X6 U y (by omega) hpN
          have hbelowT : y j ∈ T.Below x := (reach_subtreeX3 hxt hxk hprevU).1
          have hstep := hpN.2 j (by omega)
          rw [subtree_children T x hxt hbelowT] at hstep
          have hbelowE : y j ∈ S.Below e :=
            (reach_subtreeX3 he hk (hnodup n y hpN j (by omega))).1
          rw [subtree_children S e he hbelowE] at hstep
          have hbelowX : y j ∈ S.Below x :=
            (reach_subtreeX3 hwx hxorig (ih (by omega))).1
          apply mem_reach_succ.mpr ⟨y j, ih (by omega), ?_⟩
          rw [subtree_children S x hwx hbelowX]
          exact hstep
    refine ⟨hroot.trans (subtree_root S x hwx).symm, ?_⟩
    intro j hj
    have hprevU : y j ∈ U.reach j := path_reach_X6 U y (by omega) hpN
    have hbelowT : y j ∈ T.Below x := (reach_subtreeX3 hxt hxk hprevU).1
    have hstep := hpN.2 j hj
    rw [subtree_children T x hxt hbelowT] at hstep
    have hbelowE : y j ∈ S.Below e :=
      (reach_subtreeX3 he hk (hnodup n y hpN j (by omega))).1
    rw [subtree_children S e he hbelowE] at hstep
    have hbelowX : y j ∈ S.Below x :=
      (reach_subtreeX3 hwx hxorig (hreach j (by omega))).1
    rw [subtree_children S x hwx hbelowX]
    exact hstep
  have hbackward (n : ℕ) (y : ℕ → E)
      (hpO : y 0 = V.root ∧ ∀ i < n, y (i + 1) ∈ V.children (y i)) :
      y 0 = U.root ∧ ∀ i < n, y (i + 1) ∈ U.children (y i) := by
    have hroot : y 0 = x := hpO.1.trans (subtree_root S x hwx)
    have hreach : ∀ j ≤ n, y j ∈ T.reach (l + j) ∧ y j ∈ U.reach j := by
      intro j hj
      induction j with
      | zero =>
          exact ⟨by simpa only [Nat.add_zero, hroot, T] using hxk,
            mem_reach_zero.mpr (hroot.trans (subtree_root T x hxt).symm)⟩
      | succ j ih =>
          obtain ⟨hprevT, hprevU⟩ := ih (by omega)
          have hbelowE : y j ∈ S.Below e := (reach_subtreeX3 he hk hprevT).1
          have hbelowT : y j ∈ T.Below x := (reach_subtreeX3 hxt hxk hprevU).1
          have hstep : y (j + 1) ∈ T.children (y j) := by
            rw [subtree_children S e he hbelowE]
            have hs := hpO.2 j hj
            rw [subtree_children S x hwx
              (reach_subtreeX3 hwx hxorig (path_reach_X6 V y (by omega) hpO)).1] at hs
            exact hs
          refine ⟨?_, ?_⟩
          · simpa only [Nat.add_assoc] using
              (mem_reach_succ.mpr ⟨y j, hprevT, hstep⟩ :
                y (j + 1) ∈ T.reach ((l + j) + 1))
          · apply mem_reach_succ.mpr ⟨y j, hprevU, ?_⟩
            rw [subtree_children T x hxt hbelowT]
            exact hstep
    refine ⟨hroot.trans (subtree_root T x hxt).symm, ?_⟩
    intro j hj
    have hbelowT : y j ∈ T.Below x :=
      (reach_subtreeX3 hxt hxk (hreach j (by omega)).2).1
    have hstep : y (j + 1) ∈ T.children (y j) := by
      rw [subtree_children S e he
        (reach_subtreeX3 he hk (hreach j (by omega)).1).1]
      have hs := hpO.2 j hj
      rw [subtree_children S x hwx
        (reach_subtreeX3 hwx hxorig (path_reach_X6 V y (by omega) hpO)).1] at hs
      exact hs
    rw [subtree_children T x hxt hbelowT]
    exact hstep
  have hweight (n : ℕ) (y : ℕ → E)
      (hpN : y 0 = U.root ∧ ∀ i < n, y (i + 1) ∈ U.children (y i))
      (hpO : y 0 = V.root ∧ ∀ i < n, y (i + 1) ∈ V.children (y i)) :
      U.weight (y n) = V.weight (y n) := by
    have hyU : y n ∈ U.reach n := path_reach_X6 U y le_rfl hpN
    have hyT := reach_subtreeX3 hxt hxk hyU
    have hyE := reach_subtreeX3 he hk hyT.2
    have hyV : y n ∈ V.reach n := path_reach_X6 V y le_rfl hpO
    have hyX := reach_subtreeX3 hwx hxorig hyV
    change (T.subtree x hxt).weight (y n) = (S.subtree x hwx).weight (y n)
    rw [subtree_weight_of_belowX3 hxt hyT.1, subtree_weight_of_belowX3 he hyE.1,
      subtree_weight_of_belowX3 he (reach_subtreeX3 he hk hxk).1,
      subtree_weight_of_belowX3 hwx hyX.1]
    let a := S.weight (y n)
    let b := S.weight x
    let d := S.weight e
    change a / d / (b / d) = a / b
    calc
      a / d / (b / d) = (a * d⁻¹) * (b / d)⁻¹ := by simp only [div_eq_mul_inv]
      _ = (a * d⁻¹) * (d / b) := by
        rw [ENNReal.inv_div (Or.inl (S.weight_ne_top e)) (Or.inl he)]
      _ = a / b * (d⁻¹ * d) := by simp only [div_eq_mul_inv]; ac_rfl
      _ = a / b := by rw [ENNReal.inv_mul_cancel he (S.weight_ne_top e), mul_one]
  let _ := isProbabilityMeasure_chain U
  let _ := isProbabilityMeasure_chain V
  apply MeasureTheory.ext_of_generate_finite (pathCylindersX3 U)
    (generateFrom_pathCylindersX3 U) (isPiSystem_pathCylindersX3 U)
  · intro B hB
    rcases hB with rfl | ⟨n, y, rfl⟩
    · simp
    · change U.chain (pathCylinderX3 n y) = V.chain (pathCylinderX3 n y)
      rw [chain_pathCylinderX3, chain_pathCylinderX3]
      by_cases hpN : y 0 = U.root ∧ ∀ i < n, y (i + 1) ∈ U.children (y i)
      · have hpO := hforward n y hpN
        rw [ite_eq_left hpN, ite_eq_left hpO]
        exact hweight n y hpN hpO
      · have hpO : ¬ (y 0 = V.root ∧ ∀ i < n, y (i + 1) ∈ V.children (y i)) := by
          intro hpO
          exact hpN (hbackward n y hpO)
        rw [ite_eq_right hpN, ite_eq_right hpO]
  · simp

private lemma ae_zeroOld_below {rule : History → ℕ} {ages : History → List ℕ}
    (hA : AgeStructure rule ages) {t u : ℕ} {e : History}
    (he : e ∈ (peelTree rule).reach u) (hu : t ≤ e.length)
    (hw : (peelTree rule).weight e ≠ 0) (n : ℕ)
    (hn : oldCard ages t e ≤ n) :
    ∀ᵐ ω ∂((peelTree rule).subtree e hw).chain, ∃ k, oldCard ages t (ω k) = 0 := by
  induction n generalizing u e with
  | zero =>
      filter_upwards [ae_root_chain ((peelTree rule).subtree e hw)] with ω hω
      refine ⟨0, ?_⟩
      rw [hω, subtree_root]
      exact Nat.eq_zero_of_le_zero hn
  | succ n ih =>
      let S := peelTree rule
      let G : Set History := {h | oldCard ages t h < n + 1}
      let H : Set History := {h | oldCard ages t h = 0}
      apply ae_exists_mem_of_firstHit (S.subtree e hw) G H
      · apply ae_exists_mem_of_twoStep_below_of_reach S he hw G
          (lt_min (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 18))
            (ENNReal.ofReal_pos.mpr rc_pos_X6)).ne'
        intro x hxB hxG
        rw [peelTree_children, peelTree_weight]
        have hxF := follows_of_below_X6 he hxB
        obtain ⟨m, hm⟩ := exists_desc_of_mem_below hxB
        have hxR := descX3_reach he hm
        have hxT : t ≤ x.length := by
          have hx' := hxR
          rw [peelTree_reach] at hx'
          have he' := he
          rw [peelTree_reach] at he'
          have hxlen := hx'.2
          have helen := he'.2
          omega
        have hxle := (oldCard_below_le hA he hu hxB).trans hn
        exact twoStep_progress_X6 hA hxF hxT (Nat.zero_lt_succ n) hxle hxG
      · intro k x hx hwx
        obtain ⟨hxB, hxR⟩ := reach_subtreeX3 hw he hx.1
        have hxT : t ≤ x.length := by
          have he' := he
          rw [peelTree_reach] at he'
          have hxR' := hxR
          rw [peelTree_reach] at hxR'
          have hxlen := hxR'.2
          have helen := he'.2
          omega
        have hwx0 : (peelTree rule).weight x ≠ 0 := by
          rw [peelTree_weight]
          exact peelWeight_ne_zero_X6 (follows_of_below_X6 he hxB)
        have hxn : oldCard ages t x ≤ n := by
          have hxG : oldCard ages t x < n + 1 := hx.2.1
          omega
        have hrec : ∀ᵐ ω ∂((peelTree rule).subtree x hwx0).chain,
            ∃ n, oldCard ages t (ω n) = 0 :=
          ih (e := x) (u := u + k) (he := hxR) (hu := hxT) (hw := hwx0) hxn
        rw [subtree_subtree_chain_X6 (peelTree rule) he hw hwx0 hwx hx.1]
        exact hrec

private lemma ae_seals_succ_below {rule : History → ℕ} {ages : History → List ℕ}
    (hA : AgeStructure rule ages) {r t : ℕ} {e : History}
    (he : e ∈ (peelTree rule).reach t) (hseal : History.SealsWith ages r e)
    (hw : (peelTree rule).weight e ≠ 0) :
    ∀ᵐ ω ∂((peelTree rule).subtree e hw).chain,
      ∃ k, History.SealsWith ages (r + 1) (ω k) := by
  let S := peelTree rule
  have heLen : e.length = t := by
    have he' := he
    rw [peelTree_reach] at he'
    exact he'.2
  have hu : t ≤ e.length := by omega
  filter_upwards [ae_zeroOld_below hA he hu hw (ages e).length (oldCard_le_length _ _ _),
    ae_children (S.subtree e hw)] with ω hzero hgood
  obtain ⟨k, hk⟩ := hzero
  have hkB : ω k ∈ S.Below e := (reach_subtreeX3 hw he (hgood.2 k).1).1
  have hdrop := drop_of_below_X6 he hkB
  refine ⟨k, (ω k).length - t, Nat.sub_le _ _, ?_⟩
  rw [hdrop]
  refine ⟨hseal, ?_⟩
  have he' := he
  rw [peelTree_reach] at he'
  intro a ha
  by_contra! hat
  have haold : a ∈ oldLabels ages t (ω k) := mem_oldLabels.mpr ⟨ha, he'.2 ▸ hat⟩
  have hempty : oldLabels ages t (ω k) = ∅ := Finset.card_eq_zero.mp hk
  rw [hempty] at haold
  exact Finset.notMem_empty a haold

end Proofs.PeelingExhaust

/-- Almost every peeling path seals every round of an abstract birth-time labelling. -/
theorem ae_sealsWith {rule : History → ℕ} {ages : History → List ℕ}
    (hA : AgeStructure rule ages) (r : ℕ) :
    ∀ᵐ ω ∂(peelTree rule).chain, ∃ k, History.SealsWith ages r (ω k) := by
  induction r with
  | zero => filter_upwards [] with ω; exact ⟨0, trivial⟩
  | succ r ih =>
      apply ae_exists_mem_of_firstHit (peelTree rule) {h | History.SealsWith ages r h}
        {h | History.SealsWith ages (r + 1) h} ih
      intro t e he hw
      exact Proofs.PeelingExhaust.ae_seals_succ_below hA he.1 he.2.1 hw



end PercolationLooptrees.Peeling
