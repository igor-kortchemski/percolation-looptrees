module

public import PercolationLooptrees.Proofs.Shared.PeelingArcs
public import PercolationLooptrees.Proofs.ExistsUipt
public import PercolationLooptrees.Proofs.UiptProbIsNice
public import PercolationLooptrees.Proofs.MeasurableSetIsNice
public import PercolationLooptrees.Proofs.MeasurableSetWhitePerimeterEq
public import PercolationLooptrees.Proofs.IsBernoulliPercolationAeIsTriangulationLimit
public import PercolationLooptrees.Proofs.Shared.Cap
public import Mathlib.MeasureTheory.Measure.Count
public import Lean.Elab.Tactic.Omega

/-!
# Assembly of the hull-perimeter closure estimate

This module transfers finite killed coloured peeling histories to the percolated UIPT.  The
analytic killing estimate and the finite-map comparison are hypotheses; the argument here is
only infinite-sum bookkeeping, passage to the limit, and a measure-theoretic conclusion.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter MeasureTheory
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete Topology

namespace PercolationLooptrees.Proofs.Closure

open PercolationLooptrees

private def colouredWeight (a : ℝ) (rule : (ℕ → Colour) → Peeling.History → ℕ) {n : ℕ}
    (ce : (Fin (n + 1) → Colour) × Peeling.History) : ℝ≥0∞ :=
  Peeling.prefixWeight a ce.1 * Peeling.peelWeight (rule (Peeling.colourExtend ce.1)) ce.2

private def historyMass (a : ℝ) (rule : (ℕ → Colour) → Peeling.History → ℕ)
    (_W _B : (ℕ → Colour) → Peeling.History → ℕ) (n : ℕ)
    (P : (ℕ → Colour) → Peeling.History → Prop) : ℝ≥0∞ := by
  classical
  exact ∑' ce : (Fin (n + 1) → Colour) × Peeling.History,
    if ce.2.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
      P (Peeling.colourExtend ce.1) ce.2 then colouredWeight a rule ce else 0

private def killedProperty (W B : (ℕ → Colour) → Peeling.History → ℕ)
    (ξ : ℕ → Colour) (e : Peeling.History) : Prop :=
  Peeling.NiceStart W B ξ e ∧ ¬Peeling.ArcAlive W B ξ e

private def killedMass (a : ℝ) (rule : (ℕ → Colour) → Peeling.History → ℕ)
    (W B : (ℕ → Colour) → Peeling.History → ℕ) (n : ℕ) : ℝ≥0∞ :=
  historyMass a rule W B n (killedProperty W B)

private lemma historyMass_eq (a : ℝ) (rule : (ℕ → Colour) → Peeling.History → ℕ)
    (W B : (ℕ → Colour) → Peeling.History → ℕ) (n : ℕ)
    (P : (ℕ → Colour) → Peeling.History → Prop) :
    historyMass a rule W B n P = ∑' c : Fin (n + 1) → Colour, Peeling.prefixWeight a c *
      ∑' e : {e : Peeling.History // e.length = n ∧
        Peeling.History.Follows (rule (Peeling.colourExtend c)) e ∧
          P (Peeling.colourExtend c) e}, Peeling.peelWeight (rule (Peeling.colourExtend c)) e.1 := by
  classical
  unfold historyMass
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro c
  calc
    _ = ∑' e : Peeling.History, Peeling.prefixWeight a c *
        (if e.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend c)) e ∧
          P (Peeling.colourExtend c) e then
            Peeling.peelWeight (rule (Peeling.colourExtend c)) e else 0) := by
      apply tsum_congr
      intro e
      by_cases h : e.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend c)) e ∧
          P (Peeling.colourExtend c) e <;>
        simp [colouredWeight, h]
    _ = Peeling.prefixWeight a c * ∑' e : Peeling.History,
        (if e.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend c)) e ∧
          P (Peeling.colourExtend c) e then
            Peeling.peelWeight (rule (Peeling.colourExtend c)) e else 0) := ENNReal.tsum_mul_left
    _ = _ := by
      congr 1
      change (∑' e : Peeling.History,
        if e.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend c)) e ∧
          P (Peeling.colourExtend c) e then
            Peeling.peelWeight (rule (Peeling.colourExtend c)) e else 0) =
        ∑' e : ↥{e : Peeling.History | e.length = n ∧
          Peeling.History.Follows (rule (Peeling.colourExtend c)) e ∧
            P (Peeling.colourExtend c) e}, Peeling.peelWeight (rule (Peeling.colourExtend c)) e.1
      rw [tsum_subtype]
      apply tsum_congr
      intro e
      by_cases h : e.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend c)) e ∧
          P (Peeling.colourExtend c) e <;>
        simp [Set.indicator, h]

private lemma aliveMass_eq_historyMass (a : ℝ) (rule : (ℕ → Colour) → Peeling.History → ℕ)
    (W B : (ℕ → Colour) → Peeling.History → ℕ) (n : ℕ) :
    Peeling.aliveMass a rule W B n = historyMass a rule W B n (Peeling.ArcAlive W B) := by
  rw [historyMass_eq]
  rfl

private lemma startMass_eq_historyMass (a : ℝ) (rule : (ℕ → Colour) → Peeling.History → ℕ)
    (W B : (ℕ → Colour) → Peeling.History → ℕ) (n : ℕ) :
    Peeling.startMass a rule W B n = historyMass a rule W B n (Peeling.NiceStart W B) := by
  rw [historyMass_eq]
  rfl

private lemma niceStart_of_arcAlive {W B : (ℕ → Colour) → Peeling.History → ℕ}
    {ξ : ℕ → Colour} {e : Peeling.History} (he : 1 ≤ e.length)
    (h : Peeling.ArcAlive W B ξ e) : Peeling.NiceStart W B ξ e := by
  refine ⟨he, ?_⟩
  apply h
  omega

private lemma startMass_eq_alive_add_killed (a : ℝ)
    (rule : (ℕ → Colour) → Peeling.History → ℕ)
    (W B : (ℕ → Colour) → Peeling.History → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Peeling.startMass a rule W B n = Peeling.aliveMass a rule W B n + killedMass a rule W B n := by
  classical
  rw [startMass_eq_historyMass, aliveMass_eq_historyMass]
  unfold killedMass historyMass killedProperty
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro ce
  by_cases hlen : ce.2.length = n
  · by_cases hf : Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2
    · by_cases ha : Peeling.ArcAlive W B (Peeling.colourExtend ce.1) ce.2
      · have hs : Peeling.NiceStart W B (Peeling.colourExtend ce.1) ce.2 :=
          niceStart_of_arcAlive (by omega) ha
        simp [hlen, hf, ha, hs]
      · by_cases hs : Peeling.NiceStart W B (Peeling.colourExtend ce.1) ce.2 <;>
          simp [hlen, hf, ha, hs]
    · simp [hlen, hf]
  · simp [hlen]

private lemma exists_killedMass_finset (a : ℝ)
    (rule : (ℕ → Colour) → Peeling.History → ℕ)
    (W B : (ℕ → Colour) → Peeling.History → ℕ) (n : ℕ)
    (hKtop : killedMass a rule W B n ≠ ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ F : Finset ((Fin (n + 1) → Colour) × Peeling.History),
      (∀ ce ∈ F, ce.2.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
        Peeling.NiceStart W B (Peeling.colourExtend ce.1) ce.2 ∧
        ¬Peeling.ArcAlive W B (Peeling.colourExtend ce.1) ce.2) ∧
      killedMass a rule W B n ≤ (∑ ce ∈ F, colouredWeight a rule ce) + δ := by
  classical
  by_cases hK0 : killedMass a rule W B n = 0
  · refine ⟨∅, by simp, ?_⟩
    simp [hK0]
  have hlt : killedMass a rule W B n - δ < killedMass a rule W B n :=
    ENNReal.sub_lt_self hKtop hK0 hδ
  have heq : killedMass a rule W B n =
      ⨆ F : Finset ((Fin (n + 1) → Colour) × Peeling.History),
        ∑ ce ∈ F, (if ce.2.length = n ∧
          Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
            killedProperty W B (Peeling.colourExtend ce.1) ce.2 then
                colouredWeight a rule ce else 0) := by
    unfold killedMass historyMass
    exact ENNReal.tsum_eq_iSup_sum
      (f := fun ce : (Fin (n + 1) → Colour) × Peeling.History =>
        if ce.2.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
          killedProperty W B (Peeling.colourExtend ce.1) ce.2 then
              colouredWeight a rule ce else 0)
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp (hlt.trans_eq heq)
  let G := F.filter (fun ce => ce.2.length = n ∧
    Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
      Peeling.NiceStart W B (Peeling.colourExtend ce.1) ce.2 ∧
      ¬Peeling.ArcAlive W B (Peeling.colourExtend ce.1) ce.2)
  have hsum : (∑ ce ∈ G, colouredWeight a rule ce) =
      ∑ ce ∈ F, (if ce.2.length = n ∧
        Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
          killedProperty W B (Peeling.colourExtend ce.1) ce.2 then
              colouredWeight a rule ce else 0) := by
    simp only [G, Finset.sum_filter, killedProperty]
    apply Finset.sum_congr rfl
    intro ce _
    by_cases h : ce.2.length = n ∧
        Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
          Peeling.NiceStart W B (Peeling.colourExtend ce.1) ce.2 ∧
          ¬Peeling.ArcAlive W B (Peeling.colourExtend ce.1) ce.2 <;> simp [h]
  refine ⟨G, ?_, ?_⟩
  · intro ce hce
    exact (Finset.mem_filter.mp hce).2
  · rw [hsum]
    exact tsub_le_iff_right.mp hF.le

private lemma percolate_apply_eq_tsum (a : ℝ) (P : Measure ExposureBoundaryMap)
    (E : Set (BallType Colour)) : by
  classical
  exact percolate a P E = ∑' b : BallType Colour,
      if b ∈ E then P {b.shape} * colourWeight a b else 0 := by
  classical
  rw [percolate, Measure.sum_apply _ MeasurableSet.of_discrete]
  apply tsum_congr
  intro b
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  by_cases hb : b ∈ E
  · rw [ite_eq_left hb, Set.indicator_of_mem hb]
    simp
  · rw [ite_eq_right hb, Set.indicator_of_notMem hb]
    simp

private lemma uniformTriangulation_singleton {N : ℕ} {T : ExposureBoundaryMap}
    (hfin : (sphereTriangulations N).Finite) (hT : T ∈ sphereTriangulations N) :
    uniformTriangulation N {T} = (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ := by
  rw [uniformTriangulation, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    Measure.count_apply MeasurableSet.of_discrete]
  have hinter : sphereTriangulations N ∩ {T} = {T} := by
    rw [Set.inter_eq_right]
    exact Set.singleton_subset_iff.mpr hT
  rw [hinter, Measure.count_singleton, mul_one]
  congr 2
  let _ : Finite (sphereTriangulations N) := hfin
  exact congrArg (fun x : ℕ∞ => (x : ℝ≥0∞))
    (ENat.card_eq_coe_natCard (sphereTriangulations N))

private lemma percolate_uniform_apply (a : ℝ) (N : ℕ) (E : Set (BallType Colour))
    (hfin : (sphereTriangulations N).Finite) : by
  classical
  exact percolate a (uniformTriangulation N) E = (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
      ∑' b : BallType Colour, if b.shape ∈ sphereTriangulations N ∧ b ∈ E then
        colourWeight a b else 0 := by
  classical
  rw [percolate_apply_eq_tsum]
  have huniform : ∀ b : BallType Colour,
      (if b ∈ E then uniformTriangulation N {b.shape} * colourWeight a b else 0) =
        (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
          (if b.shape ∈ sphereTriangulations N ∧ b ∈ E then colourWeight a b else 0) := by
    intro b
    by_cases hshape : b.shape ∈ sphereTriangulations N
    · rw [uniformTriangulation_singleton hfin hshape]
      by_cases hE : b ∈ E <;> simp [hshape, hE]
    · have hz : uniformTriangulation N {b.shape} = 0 := by
        rw [uniformTriangulation, ProbabilityTheory.uniformOn,
          ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
        have hempty : sphereTriangulations N ∩ {b.shape} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro T hT
          rcases hT with ⟨hTs, rfl⟩
          exact hshape hTs
        rw [hempty]
        simp
      simp [hshape, hz]
  calc
    _ = ∑' b : BallType Colour, (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
        (if b.shape ∈ sphereTriangulations N ∧ b ∈ E then colourWeight a b else 0) :=
      tsum_congr huniform
    _ = _ := ENNReal.tsum_mul_left

private lemma tendsto_percolate_event {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (E : Set (BallType Colour)) (A : Set (LocalMap Colour))
    (R : ℕ) (S : Set (BallType Colour))
    (hfinite : ∀ b : BallType Colour, b.IsColouredTriangulation → (b ∈ E ↔ b.truncate R ∈ S))
    (hinfinite : ∀ M : LocalMap Colour, M.IsTriangulationLimit → (M ∈ A ↔ M.ball R ∈ S)) :
    Tendsto (fun N : ℕ => percolate a (uniformTriangulation N) E) atTop (𝓝 (ν A)) := by
  have hlimit := IsBernoulliPercolation.tendsto_percolate_ball_mem ha0 ha1 hμ hν R S
  have hae : ∀ᵐ M ∂ν, M.IsTriangulationLimit :=
    Proofs.IsBernoulliPercolationAeIsTriangulationLimit.main ha0 ha1 hμ hν
  have hcongr : ν A = ν {M | M.ball R ∈ S} := by
    apply measure_congr
    filter_upwards [hae] with M hM
    exact propext (hinfinite M hM)
  rw [hcongr]
  apply hlimit.congr'
  filter_upwards [] with N
  classical
  rw [percolate_uniform_apply _ _ _ (Cap.finite_sphereTriangulations N),
    percolate_uniform_apply _ _ _ (Cap.finite_sphereTriangulations N)]
  congr 1
  apply tsum_congr
  intro b
  by_cases hshape : b.shape ∈ sphereTriangulations N
  · by_cases hb : b.IsColouredTriangulation
    · have heq := hfinite b hb
      by_cases hE : b ∈ E
      · have hS : b.truncate R ∈ S := heq.mp hE
        simp [hshape, hE, hS]
      · have hS : b.truncate R ∉ S := fun hS => hE (heq.mpr hS)
        simp [hshape, hE, hS]
    · have hw : colourWeight a b = 0 := by
        by_contra hw
        exact hb ⟨hshape.1, Proofs.Colouring.isVertexColouring_of_colourWeight_ne_zero hw⟩
      simp [hw]
  · simp [hshape]

private lemma finite_killed_sum_le_measure {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν)
    (rule : (ℕ → Colour) → Peeling.History → ℕ)
    (W B : (ℕ → Colour) → Peeling.History → ℕ)
    (hloc : ∀ L : ℕ, ∃ (R : ℕ) (S : Set (BallType Colour)),
      (∀ b : BallType Colour, b.IsColouredTriangulation →
        (b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤ (L : ℕ∞) ↔ b.truncate R ∈ S)) ∧
      ∀ M : LocalMap Colour, M.IsTriangulationLimit →
        (M.IsNice ∧ M.whitePerimeter + M.blackPerimeter ≤ (L : ℕ∞) ↔ M.ball R ∈ S))
    (hpg : ∀ (n : ℕ) (F : Finset ((Fin (n + 1) → Colour) × Peeling.History)),
      (∀ ce ∈ F, ce.2.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
        Peeling.NiceStart W B (Peeling.colourExtend ce.1) ce.2 ∧
        ¬Peeling.ArcAlive W B (Peeling.colourExtend ce.1) ce.2) →
      ∃ L : ℕ, ∀ N : ℕ, ∑ ce ∈ F, Peeling.prefixWeight a ce.1 *
          uniformTriangulation N
            {T | Proofs.ExistsUipt.peelingExposure (rule (Peeling.colourExtend ce.1)) N n T = ce.2} ≤
        percolate a (uniformTriangulation N)
          {b | b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤ (L : ℕ∞)})
    {n : ℕ} {F : Finset ((Fin (n + 1) → Colour) × Peeling.History)}
    (hF : ∀ ce ∈ F, ce.2.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
      Peeling.NiceStart W B (Peeling.colourExtend ce.1) ce.2 ∧
      ¬Peeling.ArcAlive W B (Peeling.colourExtend ce.1) ce.2) :
    ∃ L : ℕ, (∑ ce ∈ F, colouredWeight a rule ce) ≤
      ν {M | M.IsNice ∧ M.whitePerimeter + M.blackPerimeter ≤ (L : ℕ∞)} := by
  obtain ⟨L, hL⟩ := hpg n F hF
  obtain ⟨R, S, hfinite, hinfinite⟩ := hloc L
  have hlim : Tendsto (fun N : ℕ => ∑ ce ∈ F, Peeling.prefixWeight a ce.1 *
      uniformTriangulation N
        {T | Proofs.ExistsUipt.peelingExposure (rule (Peeling.colourExtend ce.1)) N n T = ce.2})
      atTop (𝓝 (∑ ce ∈ F, colouredWeight a rule ce)) := by
    apply tendsto_finsetSum
    intro ce hce
    unfold colouredWeight
    apply ENNReal.Tendsto.const_mul
    · have hr : ce.2 ∈ (Peeling.peelTree (rule (Peeling.colourExtend ce.1))).reach n := by
        rw [Peeling.peelTree_reach]
        exact ⟨(hF ce hce).2.1, (hF ce hce).1⟩
      simpa only [Peeling.peelTree_weight] using
        Proofs.ExistsUipt.peelingExposure_tendsto (rule (Peeling.colourExtend ce.1)) n ce.2 hr
    · apply Or.inr
      unfold Peeling.prefixWeight
      apply ENNReal.prod_ne_top
      intro i hi
      split <;> simp
  have hright := tendsto_percolate_event ha0 ha1 hμ hν
    {b | b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤ (L : ℕ∞)}
    {M | M.IsNice ∧ M.whitePerimeter + M.blackPerimeter ≤ (L : ℕ∞)} R S hfinite hinfinite
  exact ⟨L, le_of_tendsto_of_tendsto hlim hright (Eventually.of_forall hL)⟩

/-- **CL-E.** Killing of coloured interface histories implies the hull-perimeter closure
property for the percolated UIPT. -/
theorem hclosure_of {rule : (ℕ → Colour) → Peeling.History → ℕ}
    {W B : (ℕ → Colour) → Peeling.History → ℕ}
    (_hA : Peeling.ArcStructure rule W B)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (halive : Tendsto (Peeling.aliveMass a rule W B) atTop (𝓝 0))
    (hstart : ∀ n, 1 ≤ n → Peeling.startMass a rule W B n =
      ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)))
    (hloc : ∀ L : ℕ, ∃ (R : ℕ) (S : Set (BallType Colour)),
      (∀ b : BallType Colour, b.IsColouredTriangulation →
        (b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤ (L : ℕ∞) ↔ b.truncate R ∈ S)) ∧
      ∀ M : LocalMap Colour, M.IsTriangulationLimit →
        (M.IsNice ∧ M.whitePerimeter + M.blackPerimeter ≤ (L : ℕ∞) ↔ M.ball R ∈ S))
    (hpg : ∀ (n : ℕ) (F : Finset ((Fin (n + 1) → Colour) × Peeling.History)),
      (∀ ce ∈ F, ce.2.length = n ∧ Peeling.History.Follows (rule (Peeling.colourExtend ce.1)) ce.2 ∧
        Peeling.NiceStart W B (Peeling.colourExtend ce.1) ce.2 ∧
        ¬Peeling.ArcAlive W B (Peeling.colourExtend ce.1) ce.2) →
      ∃ L : ℕ, ∀ N : ℕ, ∑ ce ∈ F, Peeling.prefixWeight a ce.1 *
          uniformTriangulation N
            {T | Proofs.ExistsUipt.peelingExposure (rule (Peeling.colourExtend ce.1)) N n T = ce.2} ≤
        percolate a (uniformTriangulation N)
          {b | b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤ (L : ℕ∞)})
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    ∀ᵐ M ∂ν, M.IsNice → M.whitePerimeter ≠ ⊤ ∨ M.blackPerimeter ≠ ⊤ := by
  classical
  let _ : IsProbabilityMeasure ν := ⟨by rw [hν.measure_univ, hμ.1.measure_univ]⟩
  have hlower : ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)) ≤
      ν {M | M.IsNice ∧ M.whitePerimeter ≠ ⊤} := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
    have hδ : 0 < δ := by
      exact ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top
    have hev : ∃ n, 1 ≤ n ∧ Peeling.aliveMass a rule W B n ≤ δ := by
      have he := (eventually_ge_atTop 1).and
        (halive.eventually (Iio_mem_nhds hδ) : ∀ᶠ n in atTop, Peeling.aliveMass a rule W B n < δ)
      obtain ⟨n, hn, hna⟩ := he.exists
      exact ⟨n, hn, hna.le⟩
    obtain ⟨n, hn, hna⟩ := hev
    have hdecomp := startMass_eq_alive_add_killed a rule W B hn
    have hKtop : killedMass a rule W B n ≠ ⊤ := by
      have hle : killedMass a rule W B n ≤ Peeling.startMass a rule W B n := by
        rw [hdecomp]
        exact le_add_left le_rfl
      exact ne_top_of_le_ne_top (by rw [hstart n hn]; exact ENNReal.ofReal_ne_top) hle
    obtain ⟨F, hF, hK⟩ := exists_killedMass_finset a rule W B n hKtop hδ.ne'
    obtain ⟨L, hsum⟩ := finite_killed_sum_le_measure ha0.le ha1.le hμ hν rule W B hloc hpg hF
    have hPL : ν {M | M.IsNice ∧ M.whitePerimeter + M.blackPerimeter ≤ (L : ℕ∞)} ≤
        ν {M | M.IsNice ∧ M.whitePerimeter ≠ ⊤} := by
      apply measure_mono
      intro M hM
      refine ⟨hM.1, ?_⟩
      intro hw
      simpa [hw] using hM.2
    calc
      ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)) = Peeling.startMass a rule W B n :=
        (hstart n hn).symm
      _ = Peeling.aliveMass a rule W B n + killedMass a rule W B n := hdecomp
      _ ≤ δ + ((∑ ce ∈ F, colouredWeight a rule ce) + δ) := add_le_add hna hK
      _ = (∑ ce ∈ F, colouredWeight a rule ce) + (δ + δ) := by ac_rfl
      _ = (∑ ce ∈ F, colouredWeight a rule ce) + (ε : ℝ≥0∞) := by simp [δ]
      _ ≤ ν {M | M.IsNice ∧ M.whitePerimeter ≠ ⊤} + (ε : ℝ≥0∞) :=
        add_le_add (hsum.trans hPL) le_rfl
  have hNice : ν {M | M.IsNice} = ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)) :=
    Proofs.UiptProbIsNice.main ha0 ha1 hμ hν
  have hPle : ν {M | M.IsNice ∧ M.whitePerimeter ≠ ⊤} ≤ ν {M | M.IsNice} := by
    apply measure_mono
    intro M hM
    exact hM.1
  have hP : ν {M | M.IsNice ∧ M.whitePerimeter ≠ ⊤} = ν {M | M.IsNice} :=
    le_antisymm hPle (hNice.trans_le hlower)
  have hPmeas : MeasurableSet {M : LocalMap Colour | M.IsNice ∧ M.whitePerimeter ≠ ⊤} := by
    convert Proofs.MeasurableSetIsNice.main.inter
      (Proofs.MeasurableSetWhitePerimeterEq.main (⊤ : ℕ∞)).compl using 1
    ext M
    simp
  have hnull : ν ({M | M.IsNice} \ {M | M.IsNice ∧ M.whitePerimeter ≠ ⊤}) = 0 := by
    have hdiff := measure_sdiff (μ := ν) (s₁ := {M : LocalMap Colour | M.IsNice})
      (s₂ := {M : LocalMap Colour | M.IsNice ∧ M.whitePerimeter ≠ ⊤})
      (fun _ hM => hM.1) hPmeas.nullMeasurableSet (measure_ne_top _ _)
    rw [hdiff, hP, tsub_self]
  rw [ae_iff]
  apply measure_mono_null _ hnull
  intro M hM
  obtain ⟨hnice, hboth⟩ := not_imp.mp hM
  refine ⟨hnice, ?_⟩
  intro hwhite
  exact (not_or.mp hboth).1 hwhite.2

end PercolationLooptrees.Proofs.Closure
