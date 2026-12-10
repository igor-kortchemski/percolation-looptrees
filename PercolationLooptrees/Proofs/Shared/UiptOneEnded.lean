module

public import PercolationLooptrees.Proofs.ExistsUipt
public import PercolationLooptrees.Proofs.Shared.PeelingGeometry
public import PercolationLooptrees.Proofs.Shared.PeelingExhaust
public import PercolationLooptrees.Proofs.Shared.OneEndCriterion
public import PercolationLooptrees.Proofs.Shared.OneEnded
public import PercolationLooptrees.Proofs.Shared.ColouredCylinders
public import PercolationLooptrees.Proofs.Shared.ReversalColour
public import PercolationLooptrees.Proofs.Shared.Colouring
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization

/-!
# Almost-sure infinitude and one end of the percolated UIPT

Sealing histories have a definite finite geometric scale.  The transfer inequalities turn a finite
collection of such histories into a coloured ball event of large probability.  Exhaustion of every
radius then supplies arbitrarily small bad events, without requiring measurability of the geometric
conclusions themselves.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Function Topology Set
open scoped Classical ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.UiptOneEnded

open PeelingChain PeelingChain.HarmonicTree

private lemma sealsWith_child {rule : Peeling.History → ℕ} {ages : Peeling.History → List ℕ}
    (hA : Peeling.AgeStructure rule ages) {h : Peeling.History} {s : Peeling.Step}
    (hf : Peeling.History.Follows rule (s :: h)) {r : ℕ}
    (hs : Peeling.History.SealsWith ages r h) :
    Peeling.History.SealsWith ages r (s :: h) := by
  cases r with
  | zero => trivial
  | succ r =>
      obtain ⟨i, hi, hprefix, hage⟩ := hs
      refine ⟨i + 1, by simp; omega, by simpa using hprefix, ?_⟩
      intro a ha
      simp only [List.drop_succ_cons]
      rcases hA.mem_child h s hf a ha with hold | hnew
      · exact hage a hold
      · subst a
        have hlen : (h.drop i).length ≤ h.length := by simp
        omega

private lemma sealsWith_along_chain {ω : ℕ → Peeling.History}
    (hω : ∀ k, ω k ∈ (Peeling.peelTree Peeling.peelRule).reach k ∧
      ω (k + 1) ∈ (Peeling.peelTree Peeling.peelRule).children (ω k))
    {r k l : ℕ} (hkl : k ≤ l) (hs : Peeling.History.SealsWith Peeling.holeAges r (ω k)) :
    Peeling.History.SealsWith Peeling.holeAges r (ω l) := by
  induction l, hkl using Nat.le_induction with
  | base => exact hs
  | succ l hkl ih =>
      have hc := (hω l).2
      rw [Peeling.peelTree_children] at hc
      obtain ⟨s, hsnext, hvalid, hpos⟩ := hc.2
      rw [hsnext]
      exact sealsWith_child Peeling.ageStructure ⟨hc.1, hvalid, hpos⟩ ih

private lemma chain_event_eq_tsum (rule : Peeling.History → ℕ) (k : ℕ)
    (A : Set Peeling.History) :
    (Peeling.peelTree rule).chain {ω | ω k ∈ A} =
      ∑' e : {e // e ∈ A ∩ (Peeling.peelTree rule).reach k}, (Peeling.peelTree rule).weight e.1 := by
  let S := Peeling.peelTree rule
  let B : Set Peeling.History := A ∩ S.reach k
  have hm := congrArg (fun μ : Measure Peeling.History => μ A) (map_eval_chain S k)
  rw [Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete, marginalLaw_apply] at hm
  change S.chain ((fun ω => ω k) ⁻¹' A) = ∑' e : B, S.weight e.1
  rw [hm, tsum_subtype B (fun e => S.weight e)]
  apply tsum_congr
  intro e
  by_cases he : e ∈ B
  · rw [Set.indicator_of_mem he.1, marginalMass_of_mem_reach he.2, Set.indicator_of_mem he]
  · rw [Set.indicator_of_notMem he]
    by_cases heA : e ∈ A
    · have her : e ∉ S.reach k := fun hr => he ⟨heA, hr⟩
      rw [Set.indicator_of_mem heA, marginalMass_zero_of_not_mem_reach her]
    · rw [Set.indicator_of_notMem heA]

private lemma exists_finset_sealing (r : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∃ F : Finset {e : Peeling.History // Peeling.History.SealsWith Peeling.holeAges r e ∧
      e ∈ (Peeling.peelTree Peeling.peelRule).reach k},
      1 - ε < ∑ e ∈ F, (Peeling.peelTree Peeling.peelRule).weight e.1 := by
  let S := Peeling.peelTree Peeling.peelRule
  let _ : IsProbabilityMeasure S.chain := isProbabilityMeasure_chain S
  let Good : Set (ℕ → Peeling.History) := {ω | ω 0 = S.root ∧
    ∀ k, ω k ∈ S.reach k ∧ ω (k + 1) ∈ S.children (ω k)}
  let E : ℕ → Set (ℕ → Peeling.History) := fun k =>
    {ω | Good ω ∧ Peeling.History.SealsWith Peeling.holeAges r (ω k)}
  have hmono : Monotone E := by
    intro k l hkl ω hω
    exact ⟨hω.1, sealsWith_along_chain hω.1.2 hkl hω.2⟩
  have hae : ∀ᵐ ω ∂S.chain, ω ∈ ⋃ k, E k := by
    filter_upwards [ae_children S, Peeling.ae_sealsWith Peeling.ageStructure r] with ω hω hseal
    obtain ⟨k, hk⟩ := hseal
    exact Set.mem_iUnion.mpr ⟨k, ⟨hω, hk⟩⟩
  have hunion : S.chain (⋃ k, E k) = 1 := by
    apply le_antisymm prob_le_one
    calc
      (1 : ℝ≥0∞) = S.chain Set.univ := measure_univ.symm
      _ ≤ S.chain (⋃ k, E k) := measure_mono_ae (hae.mono fun ω hω _ => hω)
  have hlim : Tendsto (fun k => S.chain (E k)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := S.chain) hmono
    rw [hunion] at ht
    exact ht
  have hsub : 1 - ε < (1 : ℝ≥0∞) := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
  obtain ⟨k, hk⟩ := (hlim.eventually (Ioi_mem_nhds hsub)).exists
  have hk' : 1 - ε < S.chain {ω | Peeling.History.SealsWith Peeling.holeAges r (ω k)} :=
    hk.trans_le (measure_mono (fun _ h => h.2))
  change 1 - ε < (Peeling.peelTree Peeling.peelRule).chain
    {ω | ω k ∈ {h | Peeling.History.SealsWith Peeling.holeAges r h}} at hk'
  rw [chain_event_eq_tsum, ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hk'
  obtain ⟨F, hF⟩ := hk'
  exact ⟨k, F, hF⟩

private lemma chain_finset_event_eq_sum {k : ℕ} {I : Type} [DecidableEq I]
    (v : I → Peeling.History) (hv : Function.Injective v) (F : Finset I)
    (hreach : ∀ e ∈ F, v e ∈ (Peeling.peelTree Peeling.peelRule).reach k) :
    (Peeling.peelTree Peeling.peelRule).chain {ω | ∃ e ∈ F, ω k = v e} =
      ∑ e ∈ F, (Peeling.peelTree Peeling.peelRule).weight (v e) := by
  have hset : {ω : ℕ → Peeling.History | ∃ e ∈ F, ω k = v e} =
      ⋃ e ∈ F, {ω : ℕ → Peeling.History | ω k = v e} := by
    ext ω
    simp
  rw [hset, measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro e he
    exact chain_apply _ (hreach e he)
  · intro e₁ he₁ e₂ he₂ hne
    simp only [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (hv (h₁.symm.trans h₂))
  · intro e he
    exact measurableSet_eq_fun (measurable_pi_apply k) measurable_const

private lemma measure_compl_ball_le {a : ℝ} {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    {B : Set (LocalMap Colour)} (hB : MeasurableSet B) {ε : ℝ≥0∞} {x : ℝ≥0∞}
    (hx : 1 - ε < x) (hxB : x ≤ ν B) : ν Bᶜ ≤ ε := by
  let _ : IsProbabilityMeasure ν := ⟨by rw [hν.measure_univ, hμ.1.measure_univ]⟩
  rw [prob_compl_eq_one_sub hB]
  by_cases hε1 : 1 ≤ ε
  · exact tsub_le_self.trans hε1
  · have hleε : ε ≤ 1 := le_of_not_ge hε1
    have hεtop : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hleε
    have hadd := ENNReal.add_lt_add_right hεtop (hx.trans_le hxB)
    rw [tsub_add_cancel_of_le hleε] at hadd
    apply tsub_le_iff_right.mpr
    simpa only [add_comm] using hadd.le

private lemma ae_shell_exists
    (hsep : ∀ {r : ℕ} {h : Peeling.History}, Peeling.History.SealsWith Peeling.holeAges r h →
      ∀ {j : ℕ} (U : SimpleBoundaryTriangulation j 1), Peeling.explore Peeling.peelRule h.length U = h →
      ∀ {R : ℕ}, Peeling.History.cost h + h.length < R → (Peeling.rep U.1.1).toDartMap.ShellConnected r R)
    (hcapS : ∀ {N : ℕ} (hN : 3 ≤ N) (T : sphereTriangulations N) {r R : ℕ}, 1 ≤ r → r ≤ R →
      (Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ShellConnected r R → ∀ M : LocalMap Colour,
      (M.ball (R + 1)).forget = (ballOf T.1).truncate (R + 1) → M.realize.ShellConnected r R)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ᵐ M ∂ν, ∃ R, r ≤ R ∧ M.realize.ShellConnected r R := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨k, F, hF⟩ := exists_finset_sealing r hε
  let R := max r (F.sup fun e => Peeling.History.cost e.1 + e.1.length + 1)
  let A : Set Peeling.History := {h | ∃ e ∈ F, h = e.1}
  let S : Set (BallType Unit) := {b | ∃ N : ℕ, ∃ hN : 3 ≤ N, ∃ T : sphereTriangulations N,
    (Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ShellConnected r R ∧
      b = (ballOf T.1).truncate (R + 1)}
  have hrR : r ≤ R := le_max_left _ _
  have hAexp : ∀ N T, T ∈ sphereTriangulations N →
      ExistsUipt.peelingExposure Peeling.peelRule N k T ∈ A →
      (ballOf T).truncate (R + 1) ∈ S := by
    intro N T hT hexp
    obtain ⟨e, heF, he⟩ := hexp
    have hN := ExistsUipt.three_le_of_mem_sphereTriangulations hT
    let U : sphereTriangulations N := ⟨T, hT⟩
    have hreach : e.1 ∈ {h | Peeling.History.Follows Peeling.peelRule h ∧ h.length = k} := by
      rw [← Peeling.peelTree_reach Peeling.peelRule k]
      exact e.2.2
    have hlen : e.1.length = k := hreach.2
    have hexplore : Peeling.explore Peeling.peelRule e.1.length (Cap.capEquiv hN U) = e.1 := by
      have hNT : 3 ≤ N ∧ T ∈ sphereTriangulations N := ⟨hN, hT⟩
      have hx : ExistsUipt.peelingExposure Peeling.peelRule N k T = e.1 := he
      rw [ExistsUipt.peelingExposure, dite_eq_left hNT] at hx
      rw [hlen]
      exact hx
    have hsup : Peeling.History.cost e.1 + e.1.length + 1 ≤
        F.sup (fun e => Peeling.History.cost e.1 + e.1.length + 1) :=
      Finset.le_sup (f := fun e => Peeling.History.cost e.1 + e.1.length + 1) heF
    have hcost : Peeling.History.cost e.1 + e.1.length < R :=
      (Nat.lt_succ_self _).trans_le (hsup.trans (Nat.le_max_right _ _))
    exact ⟨N, hN, U, hsep e.2.1 (Cap.capEquiv hN U) hexplore hcost, rfl⟩
  have htransfer := ExistsUipt.chain_le_forget_ball ha0 ha1 hμ hν Peeling.peelRule k (R + 1) A S hAexp
  have hchain : (Peeling.peelTree Peeling.peelRule).chain {ω | ω k ∈ A} = ∑ e ∈ F,
      (Peeling.peelTree Peeling.peelRule).weight e.1 := by
    apply chain_finset_event_eq_sum (fun e : {e : Peeling.History // Peeling.History.SealsWith Peeling.holeAges r e ∧
      e ∈ (Peeling.peelTree Peeling.peelRule).reach k} => e.1) Subtype.val_injective F
    intro e he
    exact e.2.2
  have hprob : 1 - ε < (Peeling.peelTree Peeling.peelRule).chain {ω | ω k ∈ A} := by
    rw [hchain]
    exact hF
  have hsub : {M : LocalMap Colour | (M.ball (R + 1)).forget ∈ S} ⊆
      {M | M.realize.ShellConnected r R} := by
    intro M hM
    obtain ⟨N, hN, T, hT, hball⟩ := hM
    exact hcapS hN T hr hrR hT M hball
  let B : Set (LocalMap Colour) := {M | (M.ball (R + 1)).forget ∈ S}
  have hB : MeasurableSet B := by
    change MeasurableSet {M : LocalMap Colour | M.ball (R + 1) ∈ {b | b.forget ∈ S}}
    exact ((measurable_pi_apply (R + 1)).comp (Measurable.of_comap_le le_rfl))
      MeasurableSet.of_discrete
  have hcomp : ν Bᶜ ≤ ε := measure_compl_ball_le hμ hν hB hprob htransfer
  apply le_trans _ hcomp
  apply measure_mono
  intro M hM
  exact fun hball => hM ⟨R, hrR, hsub hball⟩

private lemma ae_reachesDist
    (hfar : ∀ {R : ℕ} {h : Peeling.History}, Peeling.History.SealsWith Peeling.holeAges (R + 1) h →
      ∀ {j : ℕ} (U : SimpleBoundaryTriangulation j 1), Peeling.explore Peeling.peelRule h.length U = h →
      (Peeling.rep U.1.1).toDartMap.ReachesDist R)
    (hcapF : ∀ {N : ℕ} (hN : 3 ≤ N) (T : sphereTriangulations N) {R : ℕ}, 1 ≤ R →
      (Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ReachesDist R → ∀ M : LocalMap Colour,
      (M.ball (R + 1)).forget = (ballOf T.1).truncate (R + 1) → M.realize.ReachesDist R)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    {R : ℕ} (hR : 1 ≤ R) :
    ∀ᵐ M ∂ν, M.realize.ReachesDist R := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨k, F, hF⟩ := exists_finset_sealing (R + 1) hε
  let A : Set Peeling.History := {h | ∃ e ∈ F, h = e.1}
  let S : Set (BallType Unit) := {b | ∃ N : ℕ, ∃ hN : 3 ≤ N, ∃ T : sphereTriangulations N,
    (Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ReachesDist R ∧
      b = (ballOf T.1).truncate (R + 1)}
  have hAexp : ∀ N T, T ∈ sphereTriangulations N →
      ExistsUipt.peelingExposure Peeling.peelRule N k T ∈ A →
      (ballOf T).truncate (R + 1) ∈ S := by
    intro N T hT hexp
    obtain ⟨e, heF, he⟩ := hexp
    have hN := ExistsUipt.three_le_of_mem_sphereTriangulations hT
    let U : sphereTriangulations N := ⟨T, hT⟩
    have hreach : e.1 ∈ {h | Peeling.History.Follows Peeling.peelRule h ∧ h.length = k} := by
      rw [← Peeling.peelTree_reach Peeling.peelRule k]
      exact e.2.2
    have hlen : e.1.length = k := hreach.2
    have hexplore : Peeling.explore Peeling.peelRule e.1.length (Cap.capEquiv hN U) = e.1 := by
      have hNT : 3 ≤ N ∧ T ∈ sphereTriangulations N := ⟨hN, hT⟩
      have hx : ExistsUipt.peelingExposure Peeling.peelRule N k T = e.1 := he
      rw [ExistsUipt.peelingExposure, dite_eq_left hNT] at hx
      rw [hlen]
      exact hx
    exact ⟨N, hN, U, hfar e.2.1 (Cap.capEquiv hN U) hexplore, rfl⟩
  have htransfer := ExistsUipt.chain_le_forget_ball ha0 ha1 hμ hν Peeling.peelRule k (R + 1) A S hAexp
  have hchain : (Peeling.peelTree Peeling.peelRule).chain {ω | ω k ∈ A} = ∑ e ∈ F,
      (Peeling.peelTree Peeling.peelRule).weight e.1 := by
    apply chain_finset_event_eq_sum (fun e : {e : Peeling.History // Peeling.History.SealsWith Peeling.holeAges (R + 1) e ∧
      e ∈ (Peeling.peelTree Peeling.peelRule).reach k} => e.1) Subtype.val_injective F
    intro e he
    exact e.2.2
  have hprob : 1 - ε < (Peeling.peelTree Peeling.peelRule).chain {ω | ω k ∈ A} := by
    rw [hchain]
    exact hF
  have hsub : {M : LocalMap Colour | (M.ball (R + 1)).forget ∈ S} ⊆
      {M | M.realize.ReachesDist R} := by
    intro M hM
    obtain ⟨N, hN, T, hT, hball⟩ := hM
    exact hcapF hN T hR hT M hball
  let B : Set (LocalMap Colour) := {M | (M.ball (R + 1)).forget ∈ S}
  have hB : MeasurableSet B := by
    change MeasurableSet {M : LocalMap Colour | M.ball (R + 1) ∈ {b | b.forget ∈ S}}
    exact ((measurable_pi_apply (R + 1)).comp (Measurable.of_comap_le le_rfl))
      MeasurableSet.of_discrete
  have hcomp : ν Bᶜ ≤ ε := measure_compl_ball_le hμ hν hB hprob htransfer
  apply le_trans _ hcomp
  apply measure_mono
  intro M hM hball
  exact hM (hsub hball)

/-- Almost every percolated UIPT realization is infinite and one-ended, given the finite sealing,
cap-transfer and deterministic one-end criteria. -/
theorem hend_of
    (hsep : ∀ {r : ℕ} {h : Peeling.History}, Peeling.History.SealsWith Peeling.holeAges r h →
      ∀ {j : ℕ} (U : SimpleBoundaryTriangulation j 1), Peeling.explore Peeling.peelRule h.length U = h →
      ∀ {R : ℕ}, Peeling.History.cost h + h.length < R → (Peeling.rep U.1.1).toDartMap.ShellConnected r R)
    (hfar : ∀ {R : ℕ} {h : Peeling.History}, Peeling.History.SealsWith Peeling.holeAges (R + 1) h →
      ∀ {j : ℕ} (U : SimpleBoundaryTriangulation j 1), Peeling.explore Peeling.peelRule h.length U = h →
      (Peeling.rep U.1.1).toDartMap.ReachesDist R)
    (hcapS : ∀ {N : ℕ} (hN : 3 ≤ N) (T : sphereTriangulations N) {r R : ℕ}, 1 ≤ r → r ≤ R →
      (Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ShellConnected r R → ∀ M : LocalMap Colour,
      (M.ball (R + 1)).forget = (ballOf T.1).truncate (R + 1) → M.realize.ShellConnected r R)
    (hcapF : ∀ {N : ℕ} (hN : 3 ≤ N) (T : sphereTriangulations N) {R : ℕ}, 1 ≤ R →
      (Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ReachesDist R → ∀ M : LocalMap Colour,
      (M.ball (R + 1)).forget = (ballOf T.1).truncate (R + 1) → M.realize.ReachesDist R)
    (hdet : ∀ {X : DartMap ℕ Colour}, X.IsWellFormed → (∀ r, ∃ b, (X.ball r).IsIsoTo b) →
      (∀ r, 1 ≤ r → ∃ R, r ≤ R ∧ X.ShellConnected r R) → (∀ R, 1 ≤ R → X.ReachesDist R) →
      X.darts.Infinite ∧ X.IsOneEnded)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν) :
    ∀ᵐ M ∂ν, M.realize.darts.Infinite ∧ M.realize.IsOneEnded := by
  have hs : ∀ r : ℕ, 1 ≤ r → ∀ᵐ M ∂ν, ∃ R, r ≤ R ∧ M.realize.ShellConnected r R :=
    fun r hr => ae_shell_exists hsep hcapS ha0 ha1 hμ hν hr
  have hf : ∀ R : ℕ, 1 ≤ R → ∀ᵐ M ∂ν, M.realize.ReachesDist R :=
    fun R hR => ae_reachesDist hfar hcapF ha0 ha1 hμ hν hR
  have hsall : ∀ᵐ M ∂ν, ∀ r : ℕ, 1 ≤ r → ∃ R, r ≤ R ∧ M.realize.ShellConnected r R := by
    rw [ae_all_iff]
    intro r
    by_cases hr : 1 ≤ r
    · filter_upwards [hs r hr] with M hM
      exact fun _ => hM
    · filter_upwards [] with M
      exact fun h => (hr h).elim
  have hfall : ∀ᵐ M ∂ν, ∀ R : ℕ, 1 ≤ R → M.realize.ReachesDist R := by
    rw [ae_all_iff]
    intro R
    by_cases hR : 1 ≤ R
    · filter_upwards [hf R hR] with M hM
      exact fun _ => hM
    · filter_upwards [] with M
      exact fun h => (hR h).elim
  filter_upwards [hsall, hfall] with M hMs hMf
  have hX : M.realize.IsRealization M :=
    M.realize_isRealization_of (Proofs.LocalMapExistsIsRealization.main M)
  apply hdet hX.1 (fun r => ⟨M.ball r, hX.2 r⟩)
  · intro r hr
    exact hMs r hr
  · intro R hR
    exact hMf R hR


/-- **One end** (UP-12): under a percolated UIPT, the realized map is almost surely infinite and one-ended. -/
theorem hend {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν) :
    ∀ᵐ M ∂ν, M.realize.darts.Infinite ∧ M.realize.IsOneEnded :=
  hend_of Peeling.shellConnected_of_sealsWith Peeling.reachesDist_of_sealsWith
    OneEndCriterion.shellConnected_of_cap OneEndCriterion.reachesDist_of_cap
    (fun hX hb hs hf => DartMap.oneEnded_of_shell hX hb hs hf) ha0 ha1 hμ hν

end PercolationLooptrees.Proofs.UiptOneEnded
