module

public import PercolationLooptrees.Defs.Exposure
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# Markov chains on harmonic trees

A harmonic weight on a rooted tree determines a probability measure on infinite paths.  This
module constructs that measure by the Ionescu--Tulcea theorem and proves the marginal and support
formulas used by the peeling exploration.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Preorder ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory Topology

namespace PercolationLooptrees.Proofs.PeelingChain

/-- A countable rooted tree equipped with a harmonic weight. -/
structure HarmonicTree (E : Type) where
  root : E
  children : E → Set E
  weight : E → ℝ≥0∞
  weight_root : weight root = 1
  weight_ne_top : ∀ e, weight e ≠ ⊤
  harmonic : ∀ e, ∑' e' : children e, weight e' = weight e
  disjoint : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (children e₁) (children e₂)
  root_not_mem : ∀ e, root ∉ children e

variable {E : Type} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The states reachable in exactly `k` steps. -/
def HarmonicTree.reach (S : HarmonicTree E) : ℕ → Set E
  | 0 => {S.root}
  | k + 1 => ⋃ e ∈ S.reach k, S.children e

namespace HarmonicTree

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma mem_reach_zero {S : HarmonicTree E} {e : E} :
    e ∈ S.reach 0 ↔ e = S.root := by
  simp [reach]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma mem_reach_succ {S : HarmonicTree E} {k : ℕ} {e' : E} :
    e' ∈ S.reach (k + 1) ↔ ∃ e ∈ S.reach k, e' ∈ S.children e := by
  simp [reach]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma parent_unique {S : HarmonicTree E} {e₁ e₂ e' : E}
    (h₁ : e' ∈ S.children e₁) (h₂ : e' ∈ S.children e₂) : e₁ = e₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (S.disjoint e₁ e₂ hne) h₁ h₂

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma weight_eq_zero_of_mem_children {S : HarmonicTree E} {e e' : E}
    (he : S.weight e = 0) (he' : e' ∈ S.children e) : S.weight e' = 0 := by
  have h := S.harmonic e
  rw [he] at h
  exact ENNReal.tsum_eq_zero.mp h ⟨e', he'⟩

/-- The one-step law, normalized by the weight of the current state.  The arbitrary return to the
root at a zero-weight state is irrelevant: such states have probability zero. -/
def stepLaw (S : HarmonicTree E) (e : E) : Measure E :=
  if S.weight e = 0 then Measure.dirac S.root else
    Measure.sum fun e' =>
      (if e' ∈ S.children e then S.weight e' / S.weight e else 0) • Measure.dirac e'

lemma stepLaw_apply (S : HarmonicTree E) (e : E) (he : S.weight e ≠ 0) (A : Set E) :
    stepLaw S e A = ∑' e', A.indicator
      (fun e' => if e' ∈ S.children e then S.weight e' / S.weight e else 0) e' := by
  rw [stepLaw, ite_eq_right he]
  simp only [Measure.sum_apply_of_countable, Measure.smul_apply, Measure.dirac_apply,
    smul_eq_mul]
  apply tsum_congr
  intro e'
  by_cases he'A : e' ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, he'A]

lemma stepLaw_singleton (S : HarmonicTree E) (e e' : E) (he : S.weight e ≠ 0) :
    stepLaw S e {e'} =
      if e' ∈ S.children e then S.weight e' / S.weight e else 0 := by
  rw [stepLaw_apply S e he]
  simp only [Set.indicator]
  refine (tsum_eq_single e' ?_).trans (by simp)
  intro e'' he''
  exact ite_eq_right he''

theorem stepLaw_isProbability (S : HarmonicTree E) (e : E) :
    IsProbabilityMeasure (stepLaw S e) := by
  by_cases he : S.weight e = 0
  · rw [stepLaw, ite_eq_left he]
    infer_instance
  · refine ⟨?_⟩
    rw [stepLaw_apply S e he]
    simp only [Set.indicator_univ]
    have hsum : (∑' e', if e' ∈ S.children e then S.weight e' / S.weight e else 0) =
        (∑' e' : S.children e, S.weight e') / S.weight e := by
      rw [tsum_subtype]
      simp only [Set.indicator]
      simp only [div_eq_mul_inv]
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro e'
      by_cases he' : e' ∈ S.children e <;> simp [he']
    rw [hsum, S.harmonic, ENNReal.div_self he (S.weight_ne_top e)]

def stepKernel (S : HarmonicTree E) (k : ℕ) :
    Kernel (Π _ : Finset.Iic k, E) E :=
  Kernel.ofFunOfCountable fun x => stepLaw S (x ⟨k, Finset.mem_Iic.mpr le_rfl⟩)

theorem stepKernel_isMarkov (S : HarmonicTree E) (k : ℕ) :
    IsMarkovKernel (stepKernel S k) :=
  ⟨fun x => stepLaw_isProbability S (x ⟨k, Finset.mem_Iic.mpr le_rfl⟩)⟩

/-- The law of the harmonic Markov chain started at the root. -/
def chain (S : HarmonicTree E) : Measure (ℕ → E) := by
  let _ := fun k => stepKernel_isMarkov S k
  exact Kernel.trajMeasure (Measure.dirac S.root) (stepKernel S)

theorem isProbabilityMeasure_chain (S : HarmonicTree E) : IsProbabilityMeasure S.chain := by
  let _ := fun k => stepKernel_isMarkov S k
  unfold chain
  infer_instance

def marginalMass (S : HarmonicTree E) (k : ℕ) (e : E) : ℝ≥0∞ :=
  if e ∈ S.reach k then S.weight e else 0

def marginalLaw (S : HarmonicTree E) (k : ℕ) : Measure E :=
  Measure.sum fun e => marginalMass S k e • Measure.dirac e

lemma marginalLaw_apply (S : HarmonicTree E) (k : ℕ) (A : Set E) :
    marginalLaw S k A = ∑' e, A.indicator (marginalMass S k) e := by
  rw [marginalLaw]
  simp only [Measure.sum_apply_of_countable, Measure.smul_apply, Measure.dirac_apply,
    smul_eq_mul]
  apply tsum_congr
  intro e
  by_cases he : e ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, he]

lemma marginalLaw_singleton (S : HarmonicTree E) (k : ℕ) (e : E) :
    marginalLaw S k {e} = marginalMass S k e := by
  rw [marginalLaw_apply]
  simp only [Set.indicator]
  refine (tsum_eq_single e ?_).trans (by simp)
  intro e' he'
  exact ite_eq_right he'

omit [Countable E] in
lemma lintegral_marginalLaw (S : HarmonicTree E) (k : ℕ) (f : E → ℝ≥0∞) :
    ∫⁻ e, f e ∂marginalLaw S k = ∑' e, marginalMass S k e * f e := by
  rw [marginalLaw, lintegral_sum_measure]
  apply tsum_congr
  intro e
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma marginalMass_zero_of_not_mem_reach {S : HarmonicTree E} {k : ℕ} {e : E}
    (he : e ∉ S.reach k) : marginalMass S k e = 0 := by
  classical
  rw [marginalMass, ite_eq_right he]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma marginalMass_of_mem_reach {S : HarmonicTree E} {k : ℕ} {e : E}
    (he : e ∈ S.reach k) : marginalMass S k e = S.weight e := by
  classical
  rw [marginalMass, ite_eq_left he]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma marginalMass_succ (S : HarmonicTree E) (k : ℕ) (e' : E) :
    marginalMass S (k + 1) e' =
      ∑' e, if e' ∈ S.children e then marginalMass S (k + 1) e' else 0 := by
  by_cases he' : e' ∈ S.reach (k + 1)
  · obtain ⟨e, he, he'e⟩ := mem_reach_succ.mp he'
    rw [tsum_eq_single e]
    · rw [ite_eq_left he'e]
    · intro e'' he''e
      by_cases hchild : e' ∈ S.children e''
      · exact (he''e (parent_unique hchild he'e)).elim
      · rw [ite_eq_right hchild]
  · rw [marginalMass_zero_of_not_mem_reach he']
    apply (ENNReal.tsum_eq_zero.mpr fun e => ?_).symm
    by_cases hchild : e' ∈ S.children e
    · by_cases he : e ∈ S.reach k
      · exact (he' (mem_reach_succ.mpr ⟨e, he, hchild⟩)).elim
      · rw [ite_eq_left hchild]
    · rw [ite_eq_right hchild]

lemma mul_stepLaw_singleton (S : HarmonicTree E) (k : ℕ) (e e' : E) :
    marginalMass S k e * stepLaw S e {e'} =
      if e' ∈ S.children e then marginalMass S (k + 1) e' else 0 := by
  classical
  by_cases hchild : e' ∈ S.children e
  · by_cases he : e ∈ S.reach k
    · have he' : e' ∈ S.reach (k + 1) := mem_reach_succ.mpr ⟨e, he, hchild⟩
      rw [marginalMass_of_mem_reach he, marginalMass_of_mem_reach he']
      by_cases hzero : S.weight e = 0
      · have hz := weight_eq_zero_of_mem_children hzero hchild
        simp [hzero, hz]
      · rw [stepLaw_singleton S e e' hzero]
        simp only [ite_eq_left hchild]
        exact ENNReal.mul_div_cancel hzero (S.weight_ne_top e)
    · have he' : e' ∉ S.reach (k + 1) := by
        intro hre'
        obtain ⟨e'', he'', hchild''⟩ := mem_reach_succ.mp hre'
        exact he (parent_unique hchild hchild'' ▸ he'')
      rw [marginalMass_zero_of_not_mem_reach he,
        marginalMass_zero_of_not_mem_reach he', ite_eq_left hchild, zero_mul]
  · rw [ite_eq_right hchild]
    by_cases hzero : S.weight e = 0
    · have hm : marginalMass S k e = 0 := by
        by_cases he : e ∈ S.reach k
        · rw [marginalMass_of_mem_reach he, hzero]
        · exact marginalMass_zero_of_not_mem_reach he
      rw [hm, zero_mul]
    · rw [stepLaw_singleton S e e' hzero, ite_eq_right hchild, mul_zero]

lemma marginalLaw_zero (S : HarmonicTree E) :
    marginalLaw S 0 = Measure.dirac S.root := by
  apply Measure.ext_of_singleton
  intro e
  rw [marginalLaw_singleton]
  rw [Measure.dirac_apply]
  by_cases he : e = S.root
  · subst e
    rw [marginalMass_of_mem_reach (mem_reach_zero.mpr rfl), S.weight_root]
    simp [Set.indicator]
  · have hre : e ∉ S.reach 0 := by simpa [mem_reach_zero] using he
    rw [marginalMass_zero_of_not_mem_reach hre]
    simp [Set.indicator, Ne.symm he]

lemma map_eval_chain (S : HarmonicTree E) (k : ℕ) :
    S.chain.map (fun ω => ω k) = marginalLaw S k := by
  let _ := fun k => stepKernel_isMarkov S k
  let P := S.chain
  have hpre : P.map (frestrictLe 0) =
      (Measure.dirac S.root).map (MeasurableEquiv.piUnique _).symm := by
    dsimp only [P, chain]
    change (Kernel.trajMeasure (X := fun _ : ℕ => E)
      (Measure.dirac S.root) (stepKernel S)).map (frestrictLe 0) = _
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
    simp
  induction k with
  | zero =>
      let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => E)
      calc
        P.map (fun x => x 0) = (P.map (frestrictLe 0)).map e := by
          rw [Measure.map_map e.measurable (measurable_frestrictLe _)]
          rfl
        _ = ((Measure.dirac S.root).map e.symm).map e := by rw [hpre]
        _ = Measure.dirac S.root := e.map_map_symm
        _ = marginalLaw S 0 := (marginalLaw_zero S).symm
  | succ k ihk =>
      let i : Finset.Iic k := ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      have hrec (e' : E) : P.map (fun x => x (k + 1)) {e'} = marginalMass S (k + 1) e' := by
        have hP := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (X := fun _ : ℕ => E) (μ₀ := Measure.dirac S.root) (κ := stepKernel S) (a := k)
        have hP' : (P.map (frestrictLe k)) ⊗ₘ stepKernel S k =
            P.map (fun x => (frestrictLe k x, x (k + 1))) := by
          dsimp only [P, chain]
          exact hP
        have hright : P.map (fun x => (frestrictLe k x, x (k + 1)))
            (Set.univ ×ˢ {e'}) = P.map (fun x => x (k + 1)) {e'} := by
          calc
            _ = P ((fun x => (frestrictLe k x, x (k + 1))) ⁻¹'
                (Set.univ ×ˢ {e'})) := Measure.map_apply
                  ((measurable_frestrictLe _).prodMk (measurable_pi_apply _))
                  (MeasurableSet.univ.prod (measurableSet_singleton e'))
            _ = P ((fun x => x (k + 1)) ⁻¹' {e'}) := by
              congr 1
              ext x
              simp
            _ = _ := (Measure.map_apply (measurable_pi_apply (k + 1))
              (measurableSet_singleton e')).symm
        rw [← hright, ← hP', Measure.compProd_apply_prod (s := Set.univ) (t := {e'})
          MeasurableSet.univ (measurableSet_singleton e'), Measure.restrict_univ]
        have hfun : (fun x : Π _ : Finset.Iic k, E => stepKernel S k x {e'}) =
            (fun x => stepLaw S (x i) {e'}) := rfl
        have hpreEval : (P.map (frestrictLe k)).map (fun x => x i) = marginalLaw S k := by
          calc
            _ = P.map ((fun x : Π _ : Finset.Iic k, E => x i) ∘ frestrictLe k) :=
              Measure.map_map (measurable_pi_apply i) (measurable_frestrictLe k)
            _ = P.map (fun x => x k) := by rfl
            _ = marginalLaw S k := ihk
        rw [hfun, ← lintegral_map
          (f := fun e : E => stepLaw S e {e'})
          (g := fun x : Π _ : Finset.Iic k, E => x i)
          (measurable_of_countable _) (measurable_pi_apply i), hpreEval,
          lintegral_marginalLaw]
        calc
          ∑' e, marginalMass S k e * stepLaw S e {e'} =
              ∑' e, if e' ∈ S.children e then marginalMass S (k + 1) e' else 0 := by
            apply tsum_congr
            intro e
            exact mul_stepLaw_singleton S k e e'
          _ = marginalMass S (k + 1) e' := (marginalMass_succ S k e').symm
      apply Measure.ext_of_singleton
      intro e
      rw [hrec, marginalLaw_singleton]

theorem chain_apply (S : HarmonicTree E) {k : ℕ} {e : E} (he : e ∈ S.reach k) :
    S.chain {ω | ω k = e} = S.weight e := by
  have hmap := congrArg (fun μ : Measure E => μ {e}) (map_eval_chain S k)
  rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton e),
    marginalLaw_singleton, marginalMass_of_mem_reach he] at hmap
  exact hmap

lemma chain_eval_eq_zero_of_not_mem_reach (S : HarmonicTree E) {k : ℕ} {e : E}
    (he : e ∉ S.reach k) : S.chain {ω | ω k = e} = 0 := by
  have hmap := congrArg (fun μ : Measure E => μ {e}) (map_eval_chain S k)
  rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton e),
    marginalLaw_singleton, marginalMass_zero_of_not_mem_reach he] at hmap
  exact hmap

lemma chain_null_bad_step (S : HarmonicTree E) (k : ℕ) :
    S.chain {ω | ω k ∉ S.reach k ∨ ω (k + 1) ∉ S.children (ω k)} = 0 := by
  let _ := fun k => stepKernel_isMarkov S k
  let P := S.chain
  let i : Finset.Iic k := ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  let F : (ℕ → E) → (Π _ : Finset.Iic k, E) × E :=
    fun x => (frestrictLe k x, x (k + 1))
  let A : Set ((Π _ : Finset.Iic k, E) × E) :=
    {z | z.1 i ∉ S.reach k ∨ z.2 ∉ S.children (z.1 i)}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hpair : P.map F A = P {x | x k ∉ S.reach k ∨ x (k + 1) ∉ S.children (x k)} := by
    rw [Measure.map_apply ((measurable_frestrictLe _).prodMk (measurable_pi_apply _)) hA]
    rfl
  have hP := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => E) (μ₀ := Measure.dirac S.root) (κ := stepKernel S) (a := k)
  have hP' : (P.map (frestrictLe k)) ⊗ₘ stepKernel S k = P.map F := by
    dsimp only [P, chain]
    exact hP
  have hpreEval : (P.map (frestrictLe k)).map (fun x => x i) = marginalLaw S k := by
    calc
      _ = P.map ((fun x : Π _ : Finset.Iic k, E => x i) ∘ frestrictLe k) :=
        Measure.map_map (measurable_pi_apply i) (measurable_frestrictLe k)
      _ = P.map (fun x => x k) := by rfl
      _ = marginalLaw S k := map_eval_chain S k
  rw [← hpair, ← hP', Measure.compProd_apply hA]
  have hfun : (fun x : Π _ : Finset.Iic k, E => stepKernel S k x (Prod.mk x ⁻¹' A)) =
      (fun x => stepLaw S (x i) {e' | x i ∉ S.reach k ∨ e' ∉ S.children (x i)}) := rfl
  rw [hfun, ← lintegral_map
    (f := fun e : E => stepLaw S e {e' | e ∉ S.reach k ∨ e' ∉ S.children e})
    (g := fun x : Π _ : Finset.Iic k, E => x i)
    (measurable_of_countable _) (measurable_pi_apply i), hpreEval, lintegral_marginalLaw]
  apply ENNReal.tsum_eq_zero.mpr
  intro e
  by_cases he : e ∈ S.reach k
  · simp only [marginalMass_of_mem_reach he]
    by_cases hzero : S.weight e = 0
    · simp [hzero]
    · suffices stepLaw S e {e' | e ∉ S.reach k ∨ e' ∉ S.children e} = 0 by simp [this]
      rw [stepLaw_apply S e hzero]
      apply ENNReal.tsum_eq_zero.mpr
      intro e'
      by_cases hchild : e' ∈ S.children e <;> simp [Set.indicator, he, hchild]
  · simp [marginalMass_zero_of_not_mem_reach he]

lemma ae_root_chain (S : HarmonicTree E) : ∀ᵐ ω ∂S.chain, ω 0 = S.root := by
  let _ := isProbabilityMeasure_chain S
  have hs : MeasurableSet {ω : ℕ → E | ω 0 = S.root} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  exact (mem_ae_iff_prob_eq_one hs).mpr
    ((chain_apply S (mem_reach_zero.mpr rfl)).trans S.weight_root)

lemma ae_good_step (S : HarmonicTree E) (k : ℕ) :
    ∀ᵐ ω ∂S.chain, ω k ∈ S.reach k ∧ ω (k + 1) ∈ S.children (ω k) := by
  rw [ae_iff]
  simpa only [Set.compl_ofPred, not_and_or, not_or, not_not] using chain_null_bad_step S k

theorem ae_children (S : HarmonicTree E) :
    ∀ᵐ ω ∂S.chain, ω 0 = S.root ∧ ∀ k, ω k ∈ S.reach k ∧ ω (k + 1) ∈ S.children (ω k) := by
  filter_upwards [ae_root_chain S, ae_all_iff.mpr (ae_good_step S)] with ω hroot hsteps
  exact ⟨hroot, hsteps⟩

/-- First entrance into `G` at step `k`, described by a finite tree path avoiding `G` before
`k`. -/
def firstHit (S : HarmonicTree E) (G : Set E) (k : ℕ) : Set E :=
  {e | e ∈ S.reach k ∧ e ∈ G ∧ ∃ f : ℕ → E,
    f 0 = S.root ∧ f k = e ∧ ∀ j < k, f j ∉ G ∧ f (j + 1) ∈ S.children (f j)}

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma reach_unique {S : HarmonicTree E} {k l : ℕ} {e : E}
    (hk : e ∈ S.reach k) (hl : e ∈ S.reach l) : k = l := by
  induction k generalizing l e with
  | zero =>
      have he : e = S.root := mem_reach_zero.mp hk
      cases l with
      | zero => rfl
      | succ l =>
          obtain ⟨e', _, he'⟩ := mem_reach_succ.mp hl
          exact (S.root_not_mem e' (he ▸ he')).elim
  | succ k ih =>
      obtain ⟨e₁, he₁, hchild₁⟩ := mem_reach_succ.mp hk
      cases l with
      | zero =>
          have he : e = S.root := mem_reach_zero.mp hl
          exact (S.root_not_mem e₁ (he ▸ hchild₁)).elim
      | succ l =>
          obtain ⟨e₂, he₂, hchild₂⟩ := mem_reach_succ.mp hl
          have hparent : e₁ = e₂ := parent_unique hchild₁ hchild₂
          exact congrArg Nat.succ (ih (hparent ▸ he₁) he₂)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma path_prefix_eq {S : HarmonicTree E} {ω f : ℕ → E}
    (hω0 : ω 0 = S.root) (hω : ∀ k, ω (k + 1) ∈ S.children (ω k))
    (hf0 : f 0 = S.root) {k : ℕ} (hend : f k = ω k)
    (hf : ∀ j < k, f (j + 1) ∈ S.children (f j)) : ∀ j ≤ k, f j = ω j := by
  induction k with
  | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact hf0.trans hω0.symm
  | succ k ih =>
      have hnext : f (k + 1) ∈ S.children (ω k) := by
        rw [hend]
        exact hω k
      have hcurrent : f k = ω k := parent_unique (hf k (Nat.lt_succ_self k)) hnext
      intro j hj
      rcases hj.eq_or_lt with rfl | hj
      · exact hend
      · exact ih hcurrent (fun l hl => hf l (hl.trans (Nat.lt_succ_self k))) j
          (Nat.lt_succ_iff.mp hj)

/-- The paths avoiding `G` through time `k`. -/
def avoid (_S : HarmonicTree E) (G : Set E) (k : ℕ) : Set (ℕ → E) :=
  {ω | ∀ j ≤ k, ω j ∉ G}

lemma measurableSet_avoid (S : HarmonicTree E) (G : Set E) (k : ℕ) :
    MeasurableSet (S.avoid G k) := by
  have heq : S.avoid G k = ⋂ j : Finset.Iic k, {ω : ℕ → E | ω j.1 ∉ G} := by
    ext ω
    simp only [avoid, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h j
      exact h j.1 (Finset.mem_Iic.mp j.2)
    · intro h j hj
      exact h ⟨j, Finset.mem_Iic.mpr hj⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  change MeasurableSet ((fun ω : ℕ → E => ω j.1) ⁻¹' Gᶜ)
  exact (measurable_pi_apply j.1) MeasurableSet.of_discrete

/-- The corresponding event on the finite history through time `k`. -/
def prefixAvoid (_S : HarmonicTree E) (G : Set E) (k : ℕ) : Set (Π _ : Finset.Iic k, E) :=
  {x | ∀ j : Finset.Iic k, x j ∉ G}

lemma ae_weight_ne_zero (S : HarmonicTree E) (k : ℕ) :
    ∀ᵐ ω ∂S.chain, S.weight (ω k) ≠ 0 := by
  rw [ae_iff]
  have hmap := congrArg (fun μ : Measure E => μ {e | S.weight e = 0}) (map_eval_chain S k)
  rw [Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete,
    marginalLaw_apply] at hmap
  simp only [not_ne_iff]
  change S.chain {ω : ℕ → E | S.weight (ω k) = 0} = 0
  rw [show {ω : ℕ → E | S.weight (ω k) = 0} =
    (fun ω : ℕ → E => ω k) ⁻¹' {e | S.weight e = 0} from rfl, hmap]
  apply ENNReal.tsum_eq_zero.mpr
  intro e
  by_cases he : S.weight e = 0
  · by_cases hre : e ∈ S.reach k
    · simp [Set.indicator, he, marginalMass_of_mem_reach hre]
    · simp [Set.indicator, he, marginalMass_zero_of_not_mem_reach hre]
  · simp [Set.indicator, he]

lemma stepLaw_mem_inter (S : HarmonicTree E) (e : E) (G : Set E) (he : S.weight e ≠ 0) :
    stepLaw S e (S.children e ∩ G) =
      (∑' e' : ↥(S.children e ∩ G), S.weight e') / S.weight e := by
  rw [stepLaw_apply S e he]
  rw [tsum_subtype]
  simp only [Set.indicator]
  simp only [div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro e'
  by_cases hchild : e' ∈ S.children e <;> by_cases he'G : e' ∈ G <;>
    simp [hchild, he'G]

lemma stepLaw_compl_le (S : HarmonicTree E) (G : Set E) {c : ℝ≥0∞} {k : ℕ} {e : E}
    (he : e ∈ S.reach k) (heG : e ∉ G) (hw : S.weight e ≠ 0)
    (hG : ∀ k, ∀ e ∈ S.reach k, e ∉ G →
      c * S.weight e ≤ ∑' e' : ↥(S.children e ∩ G), S.weight e') :
    stepLaw S e {e' | e' ∉ G} ≤ 1 - c := by
  let _ := stepLaw_isProbability S e
  have hcG : c ≤ stepLaw S e G := by
    have hle : stepLaw S e (S.children e ∩ G) ≤ stepLaw S e G :=
      measure_mono Set.inter_subset_right
    rw [stepLaw_mem_inter S e G hw] at hle
    exact ((ENNReal.le_div_iff_mul_le (Or.inl hw) (Or.inl (S.weight_ne_top e))).mpr
      (hG k e he heG)).trans hle
  change stepLaw S e Gᶜ ≤ 1 - c
  rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
  exact tsub_le_tsub_left hcG 1

lemma chain_avoid_succ (S : HarmonicTree E) (G : Set E) {c : ℝ≥0∞} (k : ℕ)
    (hG : ∀ k, ∀ e ∈ S.reach k, e ∉ G →
      c * S.weight e ≤ ∑' e' : ↥(S.children e ∩ G), S.weight e') :
    S.chain (S.avoid G (k + 1)) ≤ (1 - c) * S.chain (S.avoid G k) := by
  let _ := fun k => stepKernel_isMarkov S k
  let P := S.chain
  let i : Finset.Iic k := ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  let F : (ℕ → E) → (Π _ : Finset.Iic k, E) × E :=
    fun x => (frestrictLe k x, x (k + 1))
  let B := S.prefixAvoid G k
  let T : Set E := {e | e ∉ G}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hT : MeasurableSet T := MeasurableSet.of_discrete
  have hpair : P.map F (B ×ˢ T) = P (S.avoid G (k + 1)) := by
    rw [Measure.map_apply ((measurable_frestrictLe _).prodMk (measurable_pi_apply _))
      (hB.prod hT)]
    congr 1
    ext ω
    change ((∀ j : Finset.Iic k, ω j.1 ∉ G) ∧ ω (k + 1) ∉ G) ↔ ∀ j ≤ k + 1, ω j ∉ G
    constructor
    · rintro ⟨hpre, hnext⟩ j hj
      by_cases hjk : j ≤ k
      · exact hpre ⟨j, Finset.mem_Iic.mpr hjk⟩
      · have hj' : j = k + 1 := by omega
        subst j
        exact hnext
    · intro h
      exact ⟨fun j => h j.1 (by have := Finset.mem_Iic.mp j.2; omega), h (k + 1) le_rfl⟩
  have hP := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => E) (μ₀ := Measure.dirac S.root) (κ := stepKernel S) (a := k)
  have hP' : (P.map (frestrictLe k)) ⊗ₘ stepKernel S k = P.map F := by
    dsimp only [P, chain]
    exact hP
  rw [← hpair, ← hP', Measure.compProd_apply_prod hB hT]
  rw [← lintegral_indicator hB, lintegral_map
    (f := fun x => B.indicator (fun x => stepKernel S k x T) x)
    (g := frestrictLe k) (μ := P) (measurable_of_countable _) (measurable_frestrictLe k)]
  have hbound : (fun ω => B.indicator (fun x => stepKernel S k x T) (frestrictLe k ω)) ≤ᵐ[P]
      fun ω => (1 - c) * (S.avoid G k).indicator 1 ω := by
    filter_upwards [ae_good_step S k, ae_weight_ne_zero S k] with ω hω hw
    by_cases hpre : frestrictLe k ω ∈ B
    · have hωG : ω k ∉ G := hpre i
      rw [Set.indicator_of_mem hpre, Set.indicator_of_mem (show ω ∈ S.avoid G k from
        fun j hj => hpre ⟨j, Finset.mem_Iic.mpr hj⟩), Pi.one_apply, mul_one]
      exact stepLaw_compl_le S G hω.1 hωG hw hG
    · simp [Set.indicator_of_notMem hpre]
  calc
    ∫⁻ ω, B.indicator (fun x => stepKernel S k x T) (frestrictLe k ω) ∂P ≤
        ∫⁻ ω, (1 - c) * (S.avoid G k).indicator 1 ω ∂P := lintegral_mono_ae hbound
    _ = (1 - c) * P (S.avoid G k) := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_indicator_one (measurableSet_avoid S G k)]

lemma chain_avoid_le_pow (S : HarmonicTree E) (G : Set E) {c : ℝ≥0∞}
    (hG : ∀ k, ∀ e ∈ S.reach k, e ∉ G →
      c * S.weight e ≤ ∑' e' : ↥(S.children e ∩ G), S.weight e') (k : ℕ) :
    S.chain (S.avoid G k) ≤ (1 - c) ^ k := by
  let _ := isProbabilityMeasure_chain S
  induction k with
  | zero => simpa using (prob_le_one : S.chain (S.avoid G 0) ≤ 1)
  | succ k ih =>
      calc
        S.chain (S.avoid G (k + 1)) ≤ (1 - c) * S.chain (S.avoid G k) :=
          chain_avoid_succ S G k hG
        _ ≤ (1 - c) * (1 - c) ^ k := mul_le_mul_right ih _
        _ = (1 - c) ^ (k + 1) := by rw [pow_succ]; ac_rfl

/-- Uniform one-step entrance probability gives almost sure entrance. -/
theorem ae_exists_mem_of_uniform (S : HarmonicTree E) (G : Set E) {c : ℝ≥0∞}
    (hc : c ≠ 0)
    (hG : ∀ k, ∀ e ∈ S.reach k, e ∉ G →
      c * S.weight e ≤ ∑' e' : ↥(S.children e ∩ G), S.weight e') :
    ∀ᵐ ω ∂S.chain, ∃ k, ω k ∈ G := by
  rw [ae_iff]
  have hlim : Tendsto (fun k : ℕ => S.chain (S.avoid G k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ => (0 : ℝ≥0∞)) (h := fun k : ℕ => (1 - c) ^ k)
      tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc)) ?_ ?_
    · intro k
      exact bot_le
    · intro k
      exact chain_avoid_le_pow S G hG k
  apply le_antisymm
  · apply ge_of_tendsto hlim
    filter_upwards [] with k
    apply measure_mono
    intro ω hω j hj hjG
    exact hω ⟨j, hjG⟩
  · exact bot_le

/-- The states at which the first entrance into `G` can occur. -/
abbrev FirstHitState (S : HarmonicTree E) (G : Set E) :=
  {e // ∃ k, e ∈ S.firstHit G k}

/-- The uniquely determined entrance time of a first-entrance state. -/
def hitTime (S : HarmonicTree E) (G : Set E) (e : S.FirstHitState G) : ℕ :=
  Classical.choose e.property

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma hitTime_spec (S : HarmonicTree E) (G : Set E) (e : S.FirstHitState G) :
    e.1 ∈ S.firstHit G (S.hitTime G e) :=
  Classical.choose_spec e.property

/-- The cylinder selecting a first-entrance state at its entrance time. -/
def hitCylinder (S : HarmonicTree E) (G : Set E) (e : S.FirstHitState G) : Set (ℕ → E) :=
  {ω | ω (S.hitTime G e) = e.1}

lemma hitCylinder_aeDisjoint (S : HarmonicTree E) (G : Set E) :
    Pairwise (AEDisjoint S.chain on S.hitCylinder G) := by
  intro e₁ e₂ hne
  change S.chain (S.hitCylinder G e₁ ∩ S.hitCylinder G e₂) = 0
  apply measure_mono_null (show S.hitCylinder G e₁ ∩ S.hitCylinder G e₂ ⊆
      {ω | ω 0 = S.root ∧ ∀ k, ω k ∈ S.reach k ∧ ω (k + 1) ∈ S.children (ω k)}ᶜ from ?_)
    (ae_iff.mp (ae_children S))
  intro ω hω hgood
  have hstep : ∀ k, ω (k + 1) ∈ S.children (ω k) := fun k => (hgood.2 k).2
  have htime : S.hitTime G e₁ = S.hitTime G e₂ := by
    by_contra hne'
    rcases Nat.lt_or_ge (S.hitTime G e₁) (S.hitTime G e₂) with hlt | hge
    · obtain ⟨f, hf0, hfend, hf⟩ := (hitTime_spec S G e₂).2.2
      have hprefix := path_prefix_eq hgood.1 hstep hf0
        (hfend.trans hω.2.symm) (fun j hj => (hf j hj).2) (S.hitTime G e₁) hlt.le
      have heq : f (S.hitTime G e₁) = e₁.1 := hprefix.trans hω.1
      exact (hf (S.hitTime G e₁) hlt).1 (heq.symm ▸ (hitTime_spec S G e₁).2.1)
    · have hgt : S.hitTime G e₂ < S.hitTime G e₁ :=
        Nat.lt_of_le_of_ne hge (Ne.symm hne')
      obtain ⟨f, hf0, hfend, hf⟩ := (hitTime_spec S G e₁).2.2
      have hprefix := path_prefix_eq hgood.1 hstep hf0
        (hfend.trans hω.1.symm) (fun j hj => (hf j hj).2) (S.hitTime G e₂) hgt.le
      have heq : f (S.hitTime G e₂) = e₂.1 := hprefix.trans hω.2
      exact (hf (S.hitTime G e₂) hgt).1 (heq.symm ▸ (hitTime_spec S G e₂).2.1)
  apply hne
  apply Subtype.ext
  have hω₂ := hω.2
  change ω (S.hitTime G e₂) = e₂.1 at hω₂
  rw [← htime] at hω₂
  exact hω.1.symm.trans hω₂

lemma exists_mem_ae_iUnion_hitCylinder (S : HarmonicTree E) (G : Set E) :
    {ω | ∃ k, ω k ∈ G} =ᵐ[S.chain] ⋃ e : S.FirstHitState G, S.hitCylinder G e := by
  filter_upwards [ae_children S] with ω hω
  apply propext
  constructor
  · rintro ⟨k, hk⟩
    let hex : ∃ k, ω k ∈ G := ⟨k, hk⟩
    let k₀ := Nat.find hex
    have hfirst : ω k₀ ∈ S.firstHit G k₀ := by
      refine ⟨(hω.2 k₀).1, Nat.find_spec hex, ω, hω.1, rfl, ?_⟩
      intro j hj
      exact ⟨Nat.find_min hex hj, (hω.2 j).2⟩
    let e : S.FirstHitState G := ⟨ω k₀, k₀, hfirst⟩
    have ht : S.hitTime G e = k₀ := reach_unique (hitTime_spec S G e).1 hfirst.1
    refine Set.mem_iUnion.mpr ⟨e, ?_⟩
    change ω (S.hitTime G e) = ω k₀
    rw [ht]
  · intro h
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp h
    exact ⟨S.hitTime G e, he.symm ▸ (hitTime_spec S G e).2.1⟩

theorem chain_exists_mem (S : HarmonicTree E) (G : Set E) :
    S.chain {ω | ∃ k, ω k ∈ G} = ∑' e : {e // ∃ k, e ∈ S.firstHit G k}, S.weight e := by
  calc
    S.chain {ω | ∃ k, ω k ∈ G} = S.chain (⋃ e : S.FirstHitState G, S.hitCylinder G e) :=
      measure_congr (exists_mem_ae_iUnion_hitCylinder S G)
    _ = ∑' e : S.FirstHitState G, S.chain (S.hitCylinder G e) := by
      apply measure_iUnion₀ (hitCylinder_aeDisjoint S G)
      intro e
      have hm : MeasurableSet (S.hitCylinder G e) := by
        change MeasurableSet {ω : ℕ → E | ω (S.hitTime G e) = e.1}
        exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
      exact hm.nullMeasurableSet
    _ = ∑' e : S.FirstHitState G, S.weight e.1 := by
      apply tsum_congr
      intro e
      exact chain_apply S (hitTime_spec S G e).1

end HarmonicTree

lemma Cp_eq_centralBinom (p : ℕ) :
    Cp p = (3 : ℝ) ^ ((p : ℤ) - 2) * p * (Nat.centralBinom p : ℝ) /
      (4 * Real.sqrt (2 * Real.pi)) := by
  rw [Cp, Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.cast_choose ℝ (show p ≤ 2 * p by omega)]
  have hfac : 2 * p - p = p := by omega
  rw [hfac]
  ring

lemma Cp_succ_eq (n : ℕ) :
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

theorem Cp_pos {p : ℕ} (hp : 1 ≤ p) : 0 < Cp p := by
  unfold Cp
  positivity

theorem Cp_succ {p : ℕ} (hp : 1 ≤ p) :
    Cp (p + 1) = 6 * (2 * p + 1) / p * Cp p := by
  rw [Cp_succ_eq, Cp_eq_centralBinom]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hpow : (3 : ℝ) ^ ((p : ℤ) - 2) = (3 : ℝ) ^ p / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  rw [hpow]
  field_simp
  ring

end PercolationLooptrees.Proofs.PeelingChain
