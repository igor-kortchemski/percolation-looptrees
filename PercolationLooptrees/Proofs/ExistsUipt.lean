module

public import PercolationLooptrees.Proofs.Shared.LocalSpaceExtension
public import PercolationLooptrees.Proofs.Shared.PeelingExplore
public import PercolationLooptrees.Proofs.Shared.PeelingTree
public import PercolationLooptrees.Proofs.Shared.PeelingSeal
public import PercolationLooptrees.Proofs.Shared.Cap
public import PercolationLooptrees.Proofs.Shared.PeelingChain
public import PercolationLooptrees.Proofs.Shared.RealizationBasics
public import PercolationLooptrees.Proofs.Shared.PeelingGeometry
public import PercolationLooptrees.Proofs.Shared.PeelingExhaust
public import PercolationLooptrees.Proofs.Shared.CapBall
public import PercolationLooptrees.Proofs.Shared.ColouredCylinders
public import PercolationLooptrees.Proofs.Shared.ReversalColour

/-!
# Construction of the UIPT from a sealing exploration

This module turns an exploration whose first entrances into the sealing sets form a
harmonic chain into consistent finite-ball laws.  The construction is abstract: the
exploration and sealing properties are hypotheses.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Function Topology Set
open scoped Classical ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.ExistsUipt

open PeelingChain
open PeelingChain.HarmonicTree

private lemma exploration_mem_reach_of_mem_reach {E : Type} [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (S : PeelingChain.HarmonicTree E) (X : ℕ → ℕ → ExposureBoundaryMap → E)
    (hstep : ∀ N k T, X N (k + 1) T ∈ S.reach (k + 1) →
      X N (k + 1) T ∈ S.children (X N k T))
    {N k : ℕ} {T : ExposureBoundaryMap} (hk : X N k T ∈ S.reach k) :
    ∀ j ≤ k, X N j T ∈ S.reach j := by
  induction k with
  | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      simpa only [hj0] using hk
  | succ k ih =>
      obtain ⟨parent, hparent, hechild⟩ := HarmonicTree.mem_reach_succ.mp hk
      have hxchild := hstep N k T hk
      have hxk : X N k T = parent := HarmonicTree.parent_unique hxchild hechild
      intro j hj
      rcases hj.eq_or_lt with rfl | hjlt
      · exact hk
      · exact ih (hxk ▸ hparent) j (Nat.lt_succ_iff.mp hjlt)


private lemma exploration_path_prefix_eq {E : Type} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {S : PeelingChain.HarmonicTree E} {ω f : ℕ → E}
    (hω0 : ω 0 = S.root) {k : ℕ} (hω : ∀ j < k, ω (j + 1) ∈ S.children (ω j))
    (hf0 : f 0 = S.root) (hend : f k = ω k)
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
        exact hω k (Nat.lt_succ_self k)
      have hcurrent : f k = ω k := HarmonicTree.parent_unique (hf k (Nat.lt_succ_self k)) hnext
      intro j hj
      rcases hj.eq_or_lt with rfl | hjlt
      · exact hend
      · exact ih (fun l hl => hω l (hl.trans (Nat.lt_succ_self k))) hcurrent
          (fun l hl => hf l (hl.trans (Nat.lt_succ_self k))) j (Nat.lt_succ_iff.mp hjlt)

private lemma tsum_singleton_indicator {ι : Type} [Countable ι] (f : ι → ℝ≥0∞) (i : ι) :
    (∑' j, ({i} : Set ι).indicator f j) = f i := by
  rw [tsum_eq_single i]
  · simp
  · intro j hji
    simp [Set.indicator, hji]

private lemma firstHit_events_disjoint {E : Type} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E]
    (S : PeelingChain.HarmonicTree E) (X : ℕ → ℕ → ExposureBoundaryMap → E)
    (hstep : ∀ N k T, X N (k + 1) T ∈ S.reach (k + 1) →
      X N (k + 1) T ∈ S.children (X N k T))
    (G : ℕ → Set E) (ball : ℕ → E → BallType Unit) (N r : ℕ) (b : BallType Unit) :
    Pairwise (Disjoint on fun e : {e : S.FirstHitState (G r) // ball r e.1 = b} =>
      sphereTriangulations N ∩ {T | X N (S.hitTime (G r) e.1) T = e.1}) := by
  intro e₁ e₂ hne
  simp only [Function.onFun, Set.disjoint_left]
  rintro T ⟨_, hx₁⟩ ⟨_, hx₂⟩
  let k₁ := S.hitTime (G r) e₁.1
  let k₂ := S.hitTime (G r) e₂.1
  have hs₁ := hitTime_spec S (G r) e₁.1
  have hs₂ := hitTime_spec S (G r) e₂.1
  have hreach₂ : ∀ j ≤ k₂, X N j T ∈ S.reach j :=
    exploration_mem_reach_of_mem_reach S X hstep (hx₂.symm ▸ hs₂.1)
  have hroot₂ : X N 0 T = S.root :=
    HarmonicTree.mem_reach_zero.mp (hreach₂ 0 (Nat.zero_le _))
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · obtain ⟨f, hf0, hfend, hf⟩ := hs₂.2.2
    have hsteps : ∀ j < k₂, X N (j + 1) T ∈ S.children (X N j T) := by
      intro j hj
      exact hstep N j T (hreach₂ (j + 1) hj)
    have hprefix := exploration_path_prefix_eq hroot₂ hsteps hf0
      (hfend.trans hx₂.symm) (fun j hj => (hf j hj).2) k₁ hlt.le
    have heq' : f k₁ = e₁.1.1 := hprefix.trans hx₁
    exact (hf k₁ hlt).1 (heq'.symm ▸ hs₁.2.1)
  · apply hne
    apply Subtype.ext
    apply Subtype.ext
    change e₁.1.1 = e₂.1.1
    have hXT : X N k₁ T = X N k₂ T := congrArg (fun k => X N k T) heq
    exact hx₁.symm.trans (hXT.trans hx₂)
  · obtain ⟨f, hf0, hfend, hf⟩ := hs₁.2.2
    have hreach₁ : ∀ j ≤ k₁, X N j T ∈ S.reach j :=
      exploration_mem_reach_of_mem_reach S X hstep (hx₁.symm ▸ hs₁.1)
    have hroot₁ : X N 0 T = S.root :=
      HarmonicTree.mem_reach_zero.mp (hreach₁ 0 (Nat.zero_le _))
    have hsteps : ∀ j < k₁, X N (j + 1) T ∈ S.children (X N j T) := by
      intro j hj
      exact hstep N j T (hreach₁ (j + 1) hj)
    have hprefix := exploration_path_prefix_eq hroot₁ hsteps hf0
      (hfend.trans hx₁.symm) (fun j hj => (hf j hj).2) k₂ hgt.le
    have heq' : f k₂ = e₂.1.1 := hprefix.trans hx₂
    exact (hf k₂ hgt).1 (heq'.symm ▸ hs₂.2.1)

private lemma uniformTriangulation_inter (N : ℕ) (A : Set ExposureBoundaryMap) :
    uniformTriangulation N (sphereTriangulations N ∩ A) = uniformTriangulation N A := by
  unfold uniformTriangulation ProbabilityTheory.uniformOn
  rw [ProbabilityTheory.cond_apply' MeasurableSet.of_discrete,
    ProbabilityTheory.cond_apply' MeasurableSet.of_discrete]
  congr 2
  ext T
  simp only [Set.mem_inter_iff]
  tauto

private lemma firstHit_tsum_le_liminf {E : Type} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E]
    (S : PeelingChain.HarmonicTree E) (X : ℕ → ℕ → ExposureBoundaryMap → E)
    (hstep : ∀ N k T, X N (k + 1) T ∈ S.reach (k + 1) →
      X N (k + 1) T ∈ S.children (X N k T))
    (hlim : ∀ k e, e ∈ S.reach k →
      Tendsto (fun N => uniformTriangulation N {T | X N k T = e}) atTop (𝓝 (S.weight e)))
    (G : ℕ → Set E) (ball : ℕ → E → BallType Unit)
    (hseal : ∀ r k e, e ∈ S.reach k → e ∈ G r → ∀ N, ∀ T ∈ sphereTriangulations N,
      X N k T = e → (ballOf T).truncate r = ball r e)
    (r : ℕ) (b : BallType Unit) :
    (∑' e : S.FirstHitState (G r), if ball r e.1 = b then S.weight e.1 else 0) ≤
      liminf (fun N => uniformTriangulation N {T | (ballOf T).truncate r = b}) atTop := by
  let I := {e : S.FirstHitState (G r) // ball r e.1 = b}
  let A : ℕ → I → Set ExposureBoundaryMap := fun N e =>
    sphereTriangulations N ∩ {T | X N (S.hitTime (G r) e.1) T = e.1}
  let m : ℕ → I → ℝ≥0∞ := fun N e => uniformTriangulation N (A N e)
  have hm (e : I) : Tendsto (fun N => m N e) atTop (𝓝 (S.weight e.1)) := by
    simpa only [m, A, uniformTriangulation_inter] using
      hlim (S.hitTime (G r) e.1) e.1 (hitTime_spec S (G r) e.1).1
  have hdisj (N : ℕ) : Pairwise (Disjoint on A N) := by
    simpa only [A, I] using firstHit_events_disjoint S X hstep G ball N r b
  have hsubset (N : ℕ) : (⋃ e, A N e) ⊆ {T | (ballOf T).truncate r = b} := by
    intro T hT
    obtain ⟨e : I, he⟩ := Set.mem_iUnion.mp hT
    change T ∈ sphereTriangulations N ∧ X N (S.hitTime (G r) e.1) T = e.1 at he
    have hs := hitTime_spec S (G r) e.1
    have hsealed := hseal r (S.hitTime (G r) e.1) e.1 hs.1 hs.2.1 N T he.1 he.2
    exact hsealed.trans e.2
  have hmass (N : ℕ) : (∑' e, m N e) ≤
      uniformTriangulation N {T | (ballOf T).truncate r = b} := by
    rw [← measure_iUnion (hdisj N) (fun _ => MeasurableSet.of_discrete)]
    exact measure_mono (hsubset N)
  have hfatou : (∑' e : I, S.weight e.1) ≤ liminf (fun N => ∑' e, m N e) atTop := by
    let _ : MeasurableSpace I := ⊤
    let _ : DiscreteMeasurableSpace I := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    have hf := lintegral_liminf_le (μ := Measure.count) (f := m) (u := atTop)
      (fun _ => measurable_of_countable _)
    have hme (e : I) : liminf (fun N => m N e) atTop = S.weight e.1 := (hm e).liminf_eq
    simp_rw [hme, lintegral_count] at hf
    exact hf
  calc
    (∑' e : S.FirstHitState (G r), if ball r e.1 = b then S.weight e.1 else 0) =
        ∑' e : I, S.weight e.1 := by
      convert
        (tsum_subtype {e : S.FirstHitState (G r) | ball r e.1 = b}
          (fun e => S.weight e.1)).symm using 1 <;>
        (simp [I, Set.indicator]; all_goals rfl)
    _ ≤ liminf (fun N => ∑' e, m N e) atTop := hfatou
    _ ≤ liminf (fun N => uniformTriangulation N {T | (ballOf T).truncate r = b}) atTop :=
      liminf_le_liminf (.of_forall hmass)

private lemma tendsto_of_firstHit_lower {ι : Type} [Countable ι]
    (a : ℕ → ι → ℝ≥0∞) (p : ι → ℝ≥0∞) (ha : ∀ N, ∑' i, a N i ≤ 1)
    (hp : ∑' i, p i = 1) (hlower : ∀ i, p i ≤ liminf (fun N => a N i) atTop) (i : ι) :
    Tendsto (fun N => a N i) atTop (𝓝 (p i)) := by
  let A : ℕ → ℝ≥0∞ := fun N => a N i
  let B : ℕ → ℝ≥0∞ := fun N => ∑' j, ({i} : Set ι)ᶜ.indicator (a N) j
  have h_fatou (T : Set ι) :
      (∑' j, T.indicator p j) ≤ liminf (fun N => ∑' j, T.indicator (a N) j) atTop := by
    let _ : MeasurableSpace ι := ⊤
    let _ : DiscreteMeasurableSpace ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    have hf := lintegral_liminf_le (μ := Measure.count)
      (f := fun N j => T.indicator (a N) j) (u := atTop) (fun _ => measurable_of_countable _)
    have hj (j : ι) : T.indicator p j ≤
        liminf (fun N => T.indicator (a N) j) atTop := by
      by_cases hjT : j ∈ T
      · simpa only [Set.indicator_of_mem hjT] using hlower j
      · simp only [Set.indicator_of_notMem hjT]
        exact bot_le
    calc
      (∑' j, T.indicator p j) ≤ ∑' j, liminf (fun N => T.indicator (a N) j) atTop :=
        ENNReal.tsum_le_tsum hj
      _ = ∫⁻ j, liminf (fun N => T.indicator (a N) j) atTop ∂Measure.count := by
        rw [lintegral_count]
      _ ≤ liminf (fun N => ∫⁻ j, T.indicator (a N) j ∂Measure.count) atTop := hf
      _ = liminf (fun N => ∑' j, T.indicator (a N) j) atTop := by
        simp only [lintegral_count]
  have h_lower : p i ≤ liminf A atTop := hlower i
  have h_sum (N : ℕ) : A N + B N ≤ 1 := by
    change a N i + (∑' j, ({i} : Set ι)ᶜ.indicator (a N) j) ≤ 1
    have hadd : a N i + (∑' j, ({i} : Set ι)ᶜ.indicator (a N) j) =
        ∑' j, (({i} : Set ι).indicator (a N) j + ({i} : Set ι)ᶜ.indicator (a N) j) := by
      rw [ENNReal.tsum_add, tsum_singleton_indicator]
    rw [hadd]
    simp_rw [show ∀ j, ({i} : Set ι).indicator (a N) j + ({i} : Set ι)ᶜ.indicator (a N) j = a N j by
      intro j
      by_cases hj : j ∈ ({i} : Set ι) <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hj]]
    exact ha N
  have h_target_sum : p i + (∑' j, ({i} : Set ι)ᶜ.indicator p j) = 1 := by
    have hadd : p i + (∑' j, ({i} : Set ι)ᶜ.indicator p j) =
        ∑' j, (({i} : Set ι).indicator p j + ({i} : Set ι)ᶜ.indicator p j) := by
      rw [ENNReal.tsum_add, tsum_singleton_indicator]
    rw [hadd, ← hp]
    apply tsum_congr
    intro j
    by_cases hj : j ∈ ({i} : Set ι) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hj]
  apply tendsto_of_le_liminf_of_limsup_le h_lower
  have hA_sub (N : ℕ) : A N ≤ 1 - B N := by
    apply ENNReal.le_sub_of_add_le_right _ (h_sum N)
    exact ne_top_of_le_ne_top (by simp) ((self_le_add_left _ _).trans (h_sum N))
  have hlimA : limsup A atTop ≤ limsup (fun N => 1 - B N) atTop :=
    limsup_le_limsup (.of_forall hA_sub)
  have key := antitone_const_tsub.map_liminf_of_continuousAt (F := atTop) B
    (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt
  have hp_sub : p i = 1 - (∑' j, ({i} : Set ι)ᶜ.indicator p j) :=
    ENNReal.eq_sub_of_add_eq' (by simp) h_target_sum
  calc
    limsup A atTop ≤ limsup (fun N => 1 - B N) atTop := hlimA
    _ = 1 - liminf B atTop := by simpa only [Function.comp_def] using key.symm
    _ ≤ 1 - (∑' j, ({i} : Set ι)ᶜ.indicator p j) := antitone_const_tsub (h_fatou ({i} : Set ι)ᶜ)
    _ = p i := hp_sub.symm

private lemma firstHit_tsum_ball_eq_one {E : Type} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (S : PeelingChain.HarmonicTree E)
    (G : ℕ → Set E) (ball : ℕ → E → BallType Unit)
    (hexh : ∀ r, ∀ᵐ ω ∂S.chain, ∃ k, ω k ∈ G r) (r : ℕ) :
    (∑' b, ∑' e : S.FirstHitState (G r),
      if ball r e.1 = b then S.weight e.1 else 0) = 1 := by
  let _ : IsProbabilityMeasure S.chain := isProbabilityMeasure_chain S
  have heq : {ω | ∃ k, ω k ∈ G r} =ᵐ[S.chain] Set.univ := by
    filter_upwards [hexh r] with ω hω
    simp only [Set.mem_univ, hω]
  calc
    (∑' b, ∑' e : S.FirstHitState (G r),
        if ball r e.1 = b then S.weight e.1 else 0) =
        ∑' e : S.FirstHitState (G r), ∑' b,
          if ball r e.1 = b then S.weight e.1 else 0 := ENNReal.tsum_comm
    _ = ∑' e : S.FirstHitState (G r), S.weight e.1 := by
      apply tsum_congr
      intro e
      rw [tsum_eq_single (ball r e.1)]
      · simp
      · intro b hb
        simp [Ne.symm hb]
    _ = S.chain {ω | ∃ k, ω k ∈ G r} := (chain_exists_mem S (G r)).symm
    _ = S.chain Set.univ := measure_congr heq
    _ = 1 := measure_univ

private lemma uniformTriangulation_truncate_mem (N r : ℕ) (T : Set (BallType Unit)) :
    uniformTriangulation N {M | (ballOf M).truncate r ∈ T} =
      ∑' b, T.indicator
        (fun b => uniformTriangulation N {M | (ballOf M).truncate r = b}) b := by
  have hset : {M | (ballOf M).truncate r ∈ T} =
      ⋃ b ∈ T, {M | (ballOf M).truncate r = b} := by
    ext M
    simp
  rw [hset, measure_biUnion (Set.to_countable T)]
  · exact tsum_subtype T (fun b => uniformTriangulation N {M | (ballOf M).truncate r = b})
  · intro b hb c hc hbc
    simp only [Set.disjoint_left, Set.mem_ofPred_eq]
    intro M hMb hMc
    exact hbc (hMb.symm.trans hMc)
  · intro b hb
    exact MeasurableSet.of_discrete

private lemma uniform_ball_consistency (N r : ℕ) (b : BallType Unit) :
    uniformTriangulation N {T | (ballOf T).truncate r = b} =
      ∑' b', {b' : BallType Unit | b'.truncate r = b}.indicator
        (fun b' => uniformTriangulation N {T | (ballOf T).truncate (r + 1) = b'}) b' := by
  rw [← uniformTriangulation_truncate_mem N (r + 1) {b' | b'.truncate r = b}]
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq]
  rw [BallType.truncate_truncate (Nat.le_succ r)]

/-- The consistent local limit obtained from a harmonic exploration which almost surely
seals every radius. -/
theorem of_exploration {E : Type} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (S : PeelingChain.HarmonicTree E) (X : ℕ → ℕ → ExposureBoundaryMap → E)
    (hstep : ∀ N k T, X N (k + 1) T ∈ S.reach (k + 1) →
      X N (k + 1) T ∈ S.children (X N k T))
    (hlim : ∀ k e, e ∈ S.reach k →
      Tendsto (fun N => uniformTriangulation N {T | X N k T = e}) atTop (𝓝 (S.weight e)))
    (G : ℕ → Set E) (ball : ℕ → E → BallType Unit)
    (hseal : ∀ r k e, e ∈ S.reach k → e ∈ G r → ∀ N, ∀ T ∈ sphereTriangulations N,
      X N k T = e → (ballOf T).truncate r = ball r e)
    (hexh : ∀ r, ∀ᵐ ω ∂S.chain, ∃ k, ω k ∈ G r) :
    ∃ μ : Measure (LocalMap Unit), IsUIPT μ := by
  classical
  let a : ℕ → ℕ → BallType Unit → ℝ≥0∞ := fun N r b =>
    uniformTriangulation N {T | (ballOf T).truncate r = b}
  let p : ℕ → BallType Unit → ℝ≥0∞ := fun r b =>
    ∑' e : S.FirstHitState (G r), if ball r e.1 = b then S.weight e.1 else 0
  have hp_sum (r : ℕ) : ∑' b, p r b = 1 := firstHit_tsum_ball_eq_one S G ball hexh r
  have ha_sum (N r : ℕ) : ∑' b, a N r b ≤ 1 := by
    have hmass : (∑' b, a N r b) = uniformTriangulation N Set.univ := by
      simpa only [a, Set.indicator_univ, Set.mem_univ, Set.ofPred_true] using
        (uniformTriangulation_truncate_mem N r Set.univ).symm
    rw [hmass]
    change ProbabilityTheory.uniformOn (sphereTriangulations N) Set.univ ≤ 1
    exact prob_le_one
  have hlower (r : ℕ) (b : BallType Unit) : p r b ≤ liminf (fun N => a N r b) atTop := by
    simpa only [p, a] using firstHit_tsum_le_liminf S X hstep hlim G ball hseal r b
  have ha (r : ℕ) (b : BallType Unit) : Tendsto (fun N => a N r b) atTop (𝓝 (p r b)) :=
    tendsto_of_firstHit_lower (fun N => a N r) (p r) (fun N => ha_sum N r) (hp_sum r)
      (hlower r) b
  have hp_cons (r : ℕ) (b : BallType Unit) : p r b =
      ∑' b', {b' : BallType Unit | b'.truncate r = b}.indicator (p (r + 1)) b' := by
    have ht := ENNReal.tendsto_tsum_indicator_of_tendsto (fun N => a N (r + 1)) (p (r + 1))
      (fun N => ha_sum N (r + 1)) (hp_sum (r + 1)) (ha (r + 1))
      {b' : BallType Unit | b'.truncate r = b}
    have ht' : Tendsto (fun N => a N r b) atTop
        (𝓝 (∑' b', {b' : BallType Unit | b'.truncate r = b}.indicator (p (r + 1)) b')) := by
      have hfun : (fun N => a N r b) = fun N =>
          ∑' b', {b' : BallType Unit | b'.truncate r = b}.indicator (a N (r + 1)) b' := by
        funext N
        exact uniform_ball_consistency N r b
      rw [hfun]
      exact ht
    exact tendsto_nhds_unique (ha r b) ht'
  have hp0_other (b : BallType Unit) (hb : b ≠ default) : p 0 b = 0 := by
    rw [hp_cons]
    apply ENNReal.tsum_eq_zero.mpr
    intro b'
    simp [Set.indicator, BallType.truncate_zero, Ne.symm hb]
  have hp0_default : p 0 default = 1 := by
    rw [hp_cons]
    simpa only [BallType.truncate_zero, Set.ofPred_true, Set.indicator_univ] using hp_sum 1
  have hp0 : ∑' b, p 0 b = 1 := by
    rw [← hp0_default]
    exact tsum_eq_single default hp0_other
  obtain ⟨μ, hμprob, hμball⟩ := LocalMap.exists_measure_of_consistent p hp0 hp_cons
  let _ : IsProbabilityMeasure μ := hμprob
  refine ⟨μ, ⟨hμprob, ?_⟩⟩
  intro r b
  rw [hμball r b]
  simpa only [a, p] using ha r b

end PercolationLooptrees.Proofs.ExistsUipt


namespace PercolationLooptrees.Proofs.ExistsUipt

open PeelingChain
open PeelingChain.HarmonicTree

/-- Histories read from a sphere after removing its cap; spheres outside the meaningful range are
sent to the empty history. -/
def peelingExposure (rule : Peeling.History → ℕ) (N k : ℕ)
    (T : ExposureBoundaryMap) : Peeling.History :=
  if hT : 3 ≤ N ∧ T ∈ sphereTriangulations N then
    Peeling.explore rule k (Cap.capEquiv hT.1 ⟨T, hT.2⟩)
  else []

/-- The ball associated with a sealing history, using any sphere which produces it. -/
private noncomputable def peelingSealingBall (rule : Peeling.History → ℕ) (r : ℕ)
    (e : Peeling.History) : BallType Unit :=
  if hx : ∃ N T, T ∈ sphereTriangulations N ∧ peelingExposure rule N e.length T = e then
    (ballOf hx.choose_spec.choose).truncate r
  else default

theorem three_le_of_mem_sphereTriangulations {N : ℕ} {T : ExposureBoundaryMap}
    (hT : T ∈ sphereTriangulations N) : 3 ≤ N := by
  obtain ⟨M, rfl⟩ := Cap.exists_some_of_mem hT
  exact Cap.three_le_of_sphereRep
    ⟨M, (Cap.mem_sphereTriangulations_iff M.2 N).mp hT⟩

theorem peelingExposure_step (rule : Peeling.History → ℕ) (N k : ℕ)
    (T : ExposureBoundaryMap)
    (hk : peelingExposure rule N (k + 1) T ∈ (Peeling.peelTree rule).reach (k + 1)) :
    peelingExposure rule N (k + 1) T ∈
      (Peeling.peelTree rule).children (peelingExposure rule N k T) := by
  rw [Peeling.peelTree_reach] at hk
  by_cases hT : 3 ≤ N ∧ T ∈ sphereTriangulations N
  · let U : sphereTriangulations N := ⟨T, hT.2⟩
    have hlen : (Peeling.explore rule (k + 1) (Cap.capEquiv hT.1 U)).length = k + 1 := by
      simpa only [peelingExposure, dite_eq_left hT] using hk.2
    have hdrop := Peeling.explore_drop (rule := rule) (k + 1) (Cap.capEquiv hT.1 U)
      hlen k (Nat.le_succ k)
    have hfollows := Peeling.follows_explore (rule := rule) (k + 1) (Cap.capEquiv hT.1 U)
    cases he : Peeling.explore rule (k + 1) (Cap.capEquiv hT.1 U) with
    | nil =>
        rw [he] at hlen
        simp at hlen
    | cons s h =>
        have hprev : Peeling.explore rule k (Cap.capEquiv hT.1 U) = h := by
          rw [hdrop, he]
          simp
        have hf : Peeling.History.Follows rule (s :: h) := he ▸ hfollows
        simp only [peelingExposure, dite_eq_left hT]
        rw [Peeling.peelTree_children, hprev]
        refine ⟨hf.1, s, ?_, hf.2.1, hf.2.2⟩
        exact he
  · simp [peelingExposure, hT] at hk

/-- Under the cap equivalence, the spheres producing a fixed history are the monogon
triangulations producing it. -/
noncomputable def capHistoryEquiv (rule : Peeling.History → ℕ) {N : ℕ}
    (hN : 3 ≤ N) (k : ℕ) (e : Peeling.History) :
    ↥(sphereTriangulations N ∩ {T | peelingExposure rule N k T = e}) ≃
      {U : SimpleBoundaryTriangulation (N - 1) 1 // Peeling.explore rule k U = e} where
  toFun T :=
    ⟨Cap.capEquiv hN ⟨T.1, T.2.1⟩, by
      have h := T.2.2
      change peelingExposure rule N k (T : ExposureBoundaryMap) = e at h
      have hTN : 3 ≤ N ∧ (T : ExposureBoundaryMap) ∈ sphereTriangulations N :=
        ⟨hN, T.2.1⟩
      simpa only [peelingExposure, dite_eq_left hTN] using h⟩
  invFun U :=
    ⟨((Cap.capEquiv hN).symm U.1 : sphereTriangulations N).1,
      ⟨((Cap.capEquiv hN).symm U.1 : sphereTriangulations N).2, by
        have h := U.2
        change peelingExposure rule N k
          ((Cap.capEquiv hN).symm U.1 : sphereTriangulations N).1 = e
        have hUN : 3 ≤ N ∧
            ((Cap.capEquiv hN).symm U.1 : sphereTriangulations N).1 ∈
              sphereTriangulations N :=
          ⟨hN, ((Cap.capEquiv hN).symm U.1 : sphereTriangulations N).2⟩
        rw [peelingExposure, dite_eq_left hUN]
        have hcapU : Cap.capEquiv hN
            ⟨((Cap.capEquiv hN).symm U.1 : sphereTriangulations N).1,
              ((Cap.capEquiv hN).symm U.1 : sphereTriangulations N).2⟩ = U.1 := by
          exact (Cap.capEquiv hN).apply_symm_apply U.1
        rw [hcapU]
        exact h⟩⟩
  left_inv T := by
    apply Subtype.ext
    change ((Cap.capEquiv hN).symm (Cap.capEquiv hN ⟨T.1, T.2.1⟩) :
      sphereTriangulations N).1 = T.1
    exact congrArg Subtype.val ((Cap.capEquiv hN).symm_apply_apply ⟨T.1, T.2.1⟩)
  right_inv U := by
    apply Subtype.ext
    change Cap.capEquiv hN ((Cap.capEquiv hN).symm U.1) = U.1
    exact (Cap.capEquiv hN).apply_symm_apply U.1

private lemma measure_count_eq_natCard {s : Set ExposureBoundaryMap} (hs : s.Finite) :
    Measure.count s = (Nat.card s : ℝ≥0∞) := by
  let _ : Finite s := hs
  rw [Measure.count_apply MeasurableSet.of_discrete, Set.encard, ENat.card_eq_coe_natCard]
  norm_cast

theorem uniformTriangulation_history_eq (rule : Peeling.History → ℕ) {N : ℕ}
    (hN : 3 ≤ N) (k : ℕ) (e : Peeling.History) :
    uniformTriangulation N {T | peelingExposure rule N k T = e} =
      (Nat.card {U : SimpleBoundaryTriangulation (N - 1) 1 //
        Peeling.explore rule k U = e} : ℝ≥0∞) /
        (Nat.card (sphereTriangulations N) : ℝ≥0∞) := by
  rw [uniformTriangulation, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
  have hfin : (sphereTriangulations N ∩
      {T | peelingExposure rule N k T = e}).Finite :=
    (Cap.finite_sphereTriangulations N).subset Set.inter_subset_left
  rw [measure_count_eq_natCard hfin,
    measure_count_eq_natCard (Cap.finite_sphereTriangulations N),
    Nat.card_congr (capHistoryEquiv rule hN k e)]
  rw [div_eq_mul_inv, mul_comm]

theorem peelingExposure_tendsto (rule : Peeling.History → ℕ) (k : ℕ)
    (e : Peeling.History) (hk : e ∈ (Peeling.peelTree rule).reach k) :
    Tendsto (fun N => uniformTriangulation N {T | peelingExposure rule N k T = e}) atTop
      (𝓝 ((Peeling.peelTree rule).weight e)) := by
  rw [Peeling.peelTree_reach] at hk
  rcases hk with ⟨hf, rfl⟩
  have hratio : Tendsto
      (fun N : ℕ => (w (N - 1 - Peeling.History.cost e) (Peeling.History.perim e) : ℝ) /
        w (N - 1) 1) atTop (𝓝 (Peeling.peelWeight rule e).toReal) := by
    simpa only [Function.comp_def] using
      (Peeling.tendsto_w_ratio_history hf).comp (tendsto_sub_atTop_nat 1)
  have ht := ENNReal.tendsto_ofReal hratio
  have hfinite : Peeling.peelWeight rule e ≠ ⊤ := by
    simp [Peeling.peelWeight, hf]
  rw [Peeling.peelTree_weight]
  rw [ENNReal.ofReal_toReal hfinite] at ht
  apply ht.congr'
  have hcard := (tendsto_sub_atTop_nat 1).eventually
    (Peeling.eventually_card_explore e hf)
  filter_upwards [eventually_ge_atTop 3, hcard] with N hN hcardN
  rw [uniformTriangulation_history_eq rule hN, Cap.card_sphereTriangulations,
    ite_eq_right (by omega), hcardN]
  have hw : 0 < (w (N - 1) 1 : ℝ) := by
    exact_mod_cast Enumeration.w_pos (N - 1) 1 (by omega) (by omega)
  rw [ENNReal.ofReal_div_of_pos hw, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private lemma peelingSealingBall_eq (rule : Peeling.History → ℕ)
    (ages : Peeling.History → List ℕ)
    (hseal : ∀ (r : ℕ) (h : Peeling.History), Peeling.History.SealsWith ages r h →
      ∀ {j j' : ℕ} (U : SimpleBoundaryTriangulation j 1)
        (U' : SimpleBoundaryTriangulation j' 1),
        Peeling.explore rule h.length U = h → Peeling.explore rule h.length U' = h →
        ((Peeling.rep U.1.1).toDartMap.ball r).IsIsomorphic
          ((Peeling.rep U'.1.1).toDartMap.ball r))
    (hcap : ∀ {N N' : ℕ} (hN : 3 ≤ N) (hN' : 3 ≤ N') (T : sphereTriangulations N)
      (T' : sphereTriangulations N') (r : ℕ),
      ((Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ball r).IsIsomorphic
        ((Peeling.rep (Cap.capEquiv hN' T').1.1).toDartMap.ball r) →
      (ballOf T.1).truncate r = (ballOf T'.1).truncate r)
    (r k : ℕ) (e : Peeling.History) (hk : e ∈ (Peeling.peelTree rule).reach k)
    (he : Peeling.History.SealsWith ages r e) (N : ℕ) (T : ExposureBoundaryMap)
    (hT : T ∈ sphereTriangulations N) (hX : peelingExposure rule N k T = e) :
    (ballOf T).truncate r = peelingSealingBall rule r e := by
  rw [Peeling.peelTree_reach] at hk
  obtain ⟨-, rfl⟩ := hk
  have hN : 3 ≤ N := three_le_of_mem_sphereTriangulations hT
  have hXe : Peeling.explore rule e.length (Cap.capEquiv hN ⟨T, hT⟩) = e := by
    have hNT : 3 ≤ N ∧ T ∈ sphereTriangulations N := ⟨hN, hT⟩
    simpa only [peelingExposure, dite_eq_left hNT] using hX
  have hx : ∃ N₀ T₀, T₀ ∈ sphereTriangulations N₀ ∧
      peelingExposure rule N₀ e.length T₀ = e := ⟨N, T, hT, hX⟩
  simp only [peelingSealingBall, dite_eq_left hx]
  let N₀ := hx.choose
  let T₀ := hx.choose_spec.choose
  have hT₀ : T₀ ∈ sphereTriangulations N₀ := hx.choose_spec.choose_spec.1
  have hX₀ : peelingExposure rule N₀ e.length T₀ = e := hx.choose_spec.choose_spec.2
  have hN₀ : 3 ≤ N₀ := three_le_of_mem_sphereTriangulations hT₀
  have hXe₀ : Peeling.explore rule e.length (Cap.capEquiv hN₀ ⟨T₀, hT₀⟩) = e := by
    have hNT₀ : 3 ≤ N₀ ∧ T₀ ∈ sphereTriangulations N₀ := ⟨hN₀, hT₀⟩
    simpa only [peelingExposure, dite_eq_left hNT₀] using hX₀
  exact hcap hN hN₀ ⟨T, hT⟩ ⟨T₀, hT₀⟩ r
    (hseal r e he (Cap.capEquiv hN ⟨T, hT⟩) (Cap.capEquiv hN₀ ⟨T₀, hT₀⟩) hXe hXe₀)

/-- Instantiate the abstract local-limit construction with the peeling exploration of capped
spheres.  Sealing geometry, cap transfer and almost-sure exhaustion are the three remaining
inputs. -/
theorem of_peeling (rule : Peeling.History → ℕ) (ages : Peeling.History → List ℕ)
    (hexh : ∀ r, ∀ᵐ ω ∂(Peeling.peelTree rule).chain,
      ∃ k, Peeling.History.SealsWith ages r (ω k))
    (hseal : ∀ (r : ℕ) (h : Peeling.History), Peeling.History.SealsWith ages r h →
      ∀ {j j' : ℕ} (U : SimpleBoundaryTriangulation j 1) (U' : SimpleBoundaryTriangulation j' 1),
        Peeling.explore rule h.length U = h → Peeling.explore rule h.length U' = h →
        ((Peeling.rep U.1.1).toDartMap.ball r).IsIsomorphic
          ((Peeling.rep U'.1.1).toDartMap.ball r))
    (hcap : ∀ {N N' : ℕ} (hN : 3 ≤ N) (hN' : 3 ≤ N') (T : sphereTriangulations N)
      (T' : sphereTriangulations N') (r : ℕ),
      ((Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ball r).IsIsomorphic
        ((Peeling.rep (Cap.capEquiv hN' T').1.1).toDartMap.ball r) →
      (ballOf T.1).truncate r = (ballOf T'.1).truncate r) :
    ∃ μ : Measure (LocalMap Unit), IsUIPT μ := by
  classical
  exact of_exploration (Peeling.peelTree rule) (peelingExposure rule)
    (peelingExposure_step rule) (peelingExposure_tendsto rule)
    (fun r => {h | Peeling.History.SealsWith ages r h}) (peelingSealingBall rule)
    (peelingSealingBall_eq rule ages hseal hcap) hexh

/-- **Existence of the UIPT**: the peeling exploration with the oldest-vertex rule seals every
radius almost surely (`Peeling.ae_sealsWith`), sealed histories determine the balls, and the cap
transfers balls of the filled 1-gons to the spheres. -/
theorem main : ∃ μ : Measure (LocalMap Unit), IsUIPT μ :=
  of_peeling Peeling.peelRule Peeling.holeAges
    (fun r => Peeling.ae_sealsWith Peeling.ageStructure r)
    (fun _ _ hs _ _ U U' hU hU' => Peeling.ball_isIsomorphic_of_sealsWith hs U U' hU hU')
    (fun hN hN' T T' r h => CapBall.truncate_eq_of_ball_isIsomorphic hN hN' T T' r h)

end PercolationLooptrees.Proofs.ExistsUipt

namespace PercolationLooptrees.Proofs.ExistsUipt

open PeelingChain PeelingChain.HarmonicTree

/-- The mass of a time-`k` history event is bounded by the lower limit of its finite-sphere
analogues. -/
theorem chain_le_liminf (rule : Peeling.History → ℕ) (k : ℕ) (A : Set Peeling.History) :
    (Peeling.peelTree rule).chain {ω | ω k ∈ A} ≤
      liminf (fun N => uniformTriangulation N {T | peelingExposure rule N k T ∈ A}) atTop := by
  classical
  let S := Peeling.peelTree rule
  let I := {e : Peeling.History // e ∈ A ∩ S.reach k}
  let B : Set Peeling.History := A ∩ S.reach k
  have hchain : S.chain {ω | ω k ∈ A} = ∑' e : I, S.weight e.1 := by
    have hm := congrArg (fun μ : Measure Peeling.History => μ A) (map_eval_chain S k)
    rw [Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete,
      marginalLaw_apply] at hm
    change S.chain ((fun ω => ω k) ⁻¹' A) = ∑' e : I, S.weight e.1
    rw [hm]
    change (∑' e : Peeling.History, A.indicator (S.marginalMass k) e) =
      ∑' e : B, S.weight e.1
    rw [tsum_subtype B (fun e => S.weight e)]
    apply tsum_congr
    intro e
    by_cases he : e ∈ B
    · rw [Set.indicator_of_mem he.1, marginalMass_of_mem_reach he.2]
      exact (Set.indicator_of_mem he _).symm
    · rw [Set.indicator_of_notMem (show e ∉ B from he)]
      by_cases heA : e ∈ A
      · have her : e ∉ S.reach k := fun hr => he ⟨heA, hr⟩
        rw [Set.indicator_of_mem heA, marginalMass_zero_of_not_mem_reach her]
      · rw [Set.indicator_of_notMem heA]
  let E : ℕ → I → Set ExposureBoundaryMap := fun N e =>
    sphereTriangulations N ∩ {T | peelingExposure rule N k T = e.1}
  let m : ℕ → I → ℝ≥0∞ := fun N e =>
    uniformTriangulation N {T | peelingExposure rule N k T = e.1}
  have hm (e : I) : Tendsto (fun N => m N e) atTop (𝓝 (S.weight e.1)) := by
    exact peelingExposure_tendsto rule k e.1 e.2.2
  have hdisj (N : ℕ) : Pairwise (Disjoint on E N) := by
    intro e₁ e₂ hne
    simp only [Function.onFun, Set.disjoint_left]
    rintro T ⟨_, h₁⟩ ⟨_, h₂⟩
    exact hne (Subtype.ext (h₁.symm.trans h₂))
  have hsubset (N : ℕ) : (⋃ e, E N e) ⊆ {T | peelingExposure rule N k T ∈ A} := by
    intro T hT
    obtain ⟨e : I, he⟩ := Set.mem_iUnion.mp hT
    change peelingExposure rule N k T ∈ A
    rw [show peelingExposure rule N k T = e.1 from he.2]
    exact e.2.1
  have hmass (N : ℕ) : (∑' e, m N e) ≤
      uniformTriangulation N {T | peelingExposure rule N k T ∈ A} := by
    calc
      (∑' e, m N e) = ∑' e, uniformTriangulation N (E N e) := by
        apply tsum_congr
        intro e
        exact (uniformTriangulation_inter N _).symm
      _ = uniformTriangulation N (⋃ e, E N e) :=
        (measure_iUnion (hdisj N) (fun _ => MeasurableSet.of_discrete)).symm
      _ ≤ uniformTriangulation N {T | peelingExposure rule N k T ∈ A} :=
        measure_mono (hsubset N)
  have hfatou : (∑' e : I, S.weight e.1) ≤ liminf (fun N => ∑' e, m N e) atTop := by
    let _ : MeasurableSpace I := ⊤
    let _ : DiscreteMeasurableSpace I := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    have hf := lintegral_liminf_le (μ := Measure.count) (f := m) (u := atTop)
      (fun _ => measurable_of_countable _)
    have hme (e : I) : liminf (fun N => m N e) atTop = S.weight e.1 := (hm e).liminf_eq
    simp_rw [hme, lintegral_count] at hf
    exact hf
  rw [hchain]
  exact hfatou.trans (liminf_le_liminf (.of_forall hmass))

private lemma percolate_forget_truncate_mem {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (P : Measure ExposureBoundaryMap) (R : ℕ) (S : Set (BallType Unit)) :
    percolate a P {b | b.forget.truncate R ∈ S} =
      P {T | (ballOf T).truncate R ∈ S} := by
  have hset : {b : BallType Colour | b.forget.truncate R ∈ S} =
      {b | (ballOf b.shape).truncate R ∈ S} := rfl
  rw [hset, percolate, Measure.sum_apply _ MeasurableSet.of_discrete]
  have hP : P {T | (ballOf T).truncate R ∈ S} =
      ∑' T : ExposureBoundaryMap,
        if (ballOf T).truncate R ∈ S then P {T} else 0 := by
    conv_lhs => rw [← Measure.sum_smul_dirac P]
    rw [Measure.sum_apply _ MeasurableSet.of_discrete]
    apply tsum_congr
    intro T
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hT : (ballOf T).truncate R ∈ S <;> simp [hT]
  let e : (Σ T : ExposureBoundaryMap, Decoration Colour T) ≃ BallType Colour :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun b => ⟨b.shape, b.deco⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq, ENNReal.tsum_sigma']
  calc
    (∑' T : ExposureBoundaryMap, ∑' κ : Decoration Colour T,
        (P {(⟨T, κ⟩ : BallType Colour).shape} * colourWeight a ⟨T, κ⟩) •
          Measure.dirac (⟨T, κ⟩ : BallType Colour) {b | (ballOf b.shape).truncate R ∈ S}) =
        ∑' T : ExposureBoundaryMap, P {T} *
          ∑' κ : Decoration Colour T,
            if (ballOf T).truncate R ∈ S then colourWeight a (⟨T, κ⟩ : BallType Colour) else 0 := by
      apply tsum_congr
      intro T
      calc
        (∑' κ : Decoration Colour T,
            (P {(⟨T, κ⟩ : BallType Colour).shape} * colourWeight a ⟨T, κ⟩) •
              (Measure.dirac (⟨T, κ⟩ : BallType Colour)
                {b | (ballOf b.shape).truncate R ∈ S})) =
            ∑' κ : Decoration Colour T, P {T} *
              (if (ballOf T).truncate R ∈ S then
                colourWeight a (⟨T, κ⟩ : BallType Colour) else 0) := by
          apply tsum_congr
          intro κ
          rw [smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          by_cases hT : (ballOf T).truncate R ∈ S <;> simp [hT]
        _ = P {T} * ∑' κ : Decoration Colour T,
              if (ballOf T).truncate R ∈ S then colourWeight a (⟨T, κ⟩ : BallType Colour) else 0 :=
          ENNReal.tsum_mul_left
    _ = ∑' T : ExposureBoundaryMap,
        if (ballOf T).truncate R ∈ S then P {T} else 0 := by
      have hweight (T : ExposureBoundaryMap) :
          ∑' κ : Decoration Colour T, colourWeight a (⟨T, κ⟩ : BallType Colour) = 1 := by
        cases T with
        | none =>
            change (∑' _ : Unit, (1 : ℝ≥0∞)) = 1
            simp
        | some M =>
            rcases M with ⟨n, M⟩
            exact Proofs.Colouring.tsum_colourWeight_some ha0 ha1 M
      apply tsum_congr
      intro T
      by_cases hT : (ballOf T).truncate R ∈ S
      · simp only [hT, ite_true, hweight, mul_one]
      · simp [hT]
    _ = P {T | (ballOf T).truncate R ∈ S} := hP.symm

/-- Finite uniform truncations converge to the forgotten balls of the percolated UIPT. -/
theorem tendsto_uniform_forget_ball {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν) (R : ℕ)
    (S : Set (BallType Unit)) :
    Tendsto (fun N => uniformTriangulation N {T | (ballOf T).truncate R ∈ S}) atTop
      (𝓝 (ν {M | (M.ball R).forget ∈ S})) := by
  let S' : Set (BallType Colour) := {b | b.forget ∈ S}
  have ht := IsBernoulliPercolation.tendsto_percolate_ball_mem ha0 ha1 hμ hν R S'
  have hleft (N : ℕ) :
      percolate a (uniformTriangulation N) {b | b.truncate R ∈ S'} =
        uniformTriangulation N {T | (ballOf T).truncate R ∈ S} := by
    change percolate a (uniformTriangulation N) {b | (b.truncate R).forget ∈ S} = _
    simp_rw [Proofs.ReversalColour.forget_truncate]
    exact percolate_forget_truncate_mem ha0 ha1 (uniformTriangulation N) R S
  change Tendsto (fun N => percolate a (uniformTriangulation N) {b | b.truncate R ∈ S'}) atTop
    (𝓝 (ν {M | (M.ball R).forget ∈ S})) at ht
  simpa only [hleft, S'] using ht

/-- Transfer a finite-history lower bound to a coloured ball event. -/
theorem chain_le_forget_ball {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    (rule : Peeling.History → ℕ) (k R : ℕ) (A : Set Peeling.History) (S : Set (BallType Unit))
    (hA : ∀ N T, T ∈ sphereTriangulations N → peelingExposure rule N k T ∈ A →
      (ballOf T).truncate R ∈ S) :
    (Peeling.peelTree rule).chain {ω | ω k ∈ A} ≤ ν {M | (M.ball R).forget ∈ S} := by
  have hmono (N : ℕ) : uniformTriangulation N {T | peelingExposure rule N k T ∈ A} ≤
      uniformTriangulation N {T | (ballOf T).truncate R ∈ S} := by
    rw [← uniformTriangulation_inter N {T | peelingExposure rule N k T ∈ A},
      ← uniformTriangulation_inter N {T | (ballOf T).truncate R ∈ S}]
    apply measure_mono
    rintro T ⟨hT, hexp⟩
    exact ⟨hT, hA N T hT hexp⟩
  calc
    (Peeling.peelTree rule).chain {ω | ω k ∈ A} ≤
        liminf (fun N => uniformTriangulation N {T | peelingExposure rule N k T ∈ A}) atTop :=
      chain_le_liminf rule k A
    _ ≤ liminf (fun N => uniformTriangulation N {T | (ballOf T).truncate R ∈ S}) atTop :=
      liminf_le_liminf (.of_forall hmono)
    _ = ν {M | (M.ball R).forget ∈ S} :=
      (tendsto_uniform_forget_ball ha0 ha1 hμ hν R S).liminf_eq

end PercolationLooptrees.Proofs.ExistsUipt
