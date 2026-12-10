module

public import PercolationLooptrees.Proofs.Shared.LocalSpace
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Measure extension on the local space

Consistent laws of finite balls determine a law on the local space, and convergence of
individual ball probabilities implies convergence on arbitrary sets of balls.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter MeasureTheory Set Preorder
open scoped ENNReal Topology ProbabilityTheory BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

namespace B1

variable {α : Type} [Countable α]

/-- The discrete measure with the prescribed point masses. -/
private def law (p : ℕ → BallType α → ℝ≥0∞) (r : ℕ) : Measure (BallType α) :=
  Measure.sum fun b => p r b • Measure.dirac b

private lemma law_apply (p : ℕ → BallType α → ℝ≥0∞) (r : ℕ) (S : Set (BallType α)) :
    law p r S = ∑' b, S.indicator (p r) b := by
  simp only [law, Measure.sum_apply_of_countable, Measure.smul_apply, Measure.dirac_apply,
    smul_eq_mul]
  apply tsum_congr
  intro b
  by_cases hb : b ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb]

private lemma law_singleton (p : ℕ → BallType α → ℝ≥0∞) (r : ℕ) (b : BallType α) :
    law p r {b} = p r b := by
  rw [law_apply]
  simp only [Set.indicator]
  refine (tsum_eq_single b ?_).trans (by simp)
  intro b' hb'
  exact ite_eq_right hb'

private lemma lintegral_law (p : ℕ → BallType α → ℝ≥0∞) (r : ℕ)
    (f : BallType α → ℝ≥0∞) : ∫⁻ b, f b ∂law p r = ∑' b, p r b * f b := by
  rw [law, lintegral_sum_measure]
  apply tsum_congr
  intro b
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

omit [Countable α] in
private lemma tsum_mass {p : ℕ → BallType α → ℝ≥0∞} (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b') :
    ∀ r, ∑' b, p r b = 1 := by
  intro r
  induction r with
  | zero => exact h0
  | succ r ihr =>
      calc
        ∑' b', p (r + 1) b' = ∑' b', ∑' b,
            {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b' := by
          apply tsum_congr
          intro b'
          simp [Set.indicator]
        _ = ∑' b, ∑' b',
            {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b' :=
          ENNReal.tsum_comm
        _ = ∑' b, p r b := by
          apply tsum_congr
          intro b
          exact (hc r b).symm
        _ = 1 := ihr

omit [Countable α] in
private lemma mass_ne_top {p : ℕ → BallType α → ℝ≥0∞} (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b')
    (r : ℕ) (b : BallType α) : p r b ≠ ∞ := by
  apply ENNReal.ne_top_of_tsum_ne_top _ b
  rw [tsum_mass h0 hc r]
  exact ENNReal.one_ne_top

omit [Countable α] in
private lemma mass_zero_not_default {p : ℕ → BallType α → ℝ≥0∞}
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b')
    {b : BallType α} (hb : b ≠ default) : p 0 b = 0 := by
  rw [hc 0 b]
  refine ENNReal.tsum_eq_zero.mpr fun b' => ?_
  simp only [BallType.truncate_zero]
  by_cases h : default = b
  · exact (hb h.symm).elim
  · simp [Set.indicator, h]

omit [Countable α] in
private lemma tsum_truncate_indicator (p : ℕ → BallType α → ℝ≥0∞) (r : ℕ)
    (b' : BallType α) :
    (∑' b, {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b') =
      p (r + 1) b' := by
  refine (tsum_eq_single (b'.truncate r) ?_).trans ?_
  · intro b hb
    simp only [Set.indicator]
    exact ite_eq_right (Ne.symm hb)
  · simp [Set.indicator]

private theorem law_isProbability {p : ℕ → BallType α → ℝ≥0∞} (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b')
    (r : ℕ) : IsProbabilityMeasure (law p r) := by
  refine ⟨?_⟩
  rw [law_apply]
  simpa only [Set.indicator_univ] using tsum_mass h0 hc r

/-- The one-step law extending a given ball of radius `r`. -/
private def stepLaw (p : ℕ → BallType α → ℝ≥0∞) (r : ℕ) (b : BallType α) :
    Measure (BallType α) :=
  if p r b = 0 then Measure.dirac default else
    Measure.sum fun b' =>
      ({b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b' / p r b) •
        Measure.dirac b'

private lemma stepLaw_apply {p : ℕ → BallType α → ℝ≥0∞} (r : ℕ) (b : BallType α)
    (hb : p r b ≠ 0) (S : Set (BallType α)) :
    stepLaw p r b S = ∑' b', S.indicator (fun b' =>
      {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b' / p r b) b' := by
  rw [stepLaw, ite_eq_right hb]
  simp only [Measure.sum_apply_of_countable, Measure.smul_apply, Measure.dirac_apply,
    smul_eq_mul]
  apply tsum_congr
  intro b'
  by_cases hb' : b' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb']

private lemma stepLaw_support {p : ℕ → BallType α → ℝ≥0∞} (r : ℕ) (b b' : BallType α)
    (hb : p r b ≠ 0) (hb' : b'.truncate r ≠ b) : stepLaw p r b {b'} = 0 := by
  rw [stepLaw_apply r b hb]
  simp [Set.indicator, hb']

private theorem stepLaw_isProbability {p : ℕ → BallType α → ℝ≥0∞} (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b')
    (r : ℕ) (b : BallType α) : IsProbabilityMeasure (stepLaw p r b) := by
  by_cases hb : p r b = 0
  · rw [stepLaw, ite_eq_left hb]
    infer_instance
  · refine ⟨?_⟩
    rw [stepLaw_apply r b hb]
    simp only [Set.indicator_univ]
    rw [show (∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b' / p r b) =
        (∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b') / p r b by
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]]
    rw [← hc r b, ENNReal.div_self hb (mass_ne_top h0 hc r b)]

private def stepKernel (p : ℕ → BallType α → ℝ≥0∞) (r : ℕ) :
    ProbabilityTheory.Kernel (Π _ : Finset.Iic r, BallType α) (BallType α) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun x =>
    stepLaw p r (x ⟨r, Finset.mem_Iic.mpr le_rfl⟩)

private theorem stepKernel_isMarkov {p : ℕ → BallType α → ℝ≥0∞} (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b')
    (r : ℕ) : ProbabilityTheory.IsMarkovKernel (stepKernel p r) :=
  ⟨fun x => stepLaw_isProbability h0 hc r (x ⟨r, Finset.mem_Iic.mpr le_rfl⟩)⟩

private def pathLaw {p : ℕ → BallType α → ℝ≥0∞} (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b') :
    Measure (ℕ → BallType α) := by
  let _ := fun r => stepKernel_isMarkov h0 hc r
  let _ := law_isProbability h0 hc 0
  exact ProbabilityTheory.Kernel.trajMeasure (law p 0) (stepKernel p)

private lemma pathLaw_isProbability {p : ℕ → BallType α → ℝ≥0∞} (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b') :
    IsProbabilityMeasure (pathLaw h0 hc) := by
  let _ := fun r => stepKernel_isMarkov h0 hc r
  let _ := law_isProbability h0 hc 0
  unfold pathLaw
  infer_instance

private lemma stepLaw_singleton {p : ℕ → BallType α → ℝ≥0∞} (r : ℕ) (b b' : BallType α)
    (hb : p r b ≠ 0) : stepLaw p r b {b'} =
      {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b' / p r b := by
  rw [stepLaw_apply r b hb]
  simp only [Set.indicator]
  refine (tsum_eq_single b' ?_).trans (by simp)
  intro c hc
  exact ite_eq_right hc

private lemma map_eval_pathLaw {p : ℕ → BallType α → ℝ≥0∞} (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b') :
    ∀ r, (pathLaw h0 hc).map (fun x => x r) = law p r := by
  let _ := fun r => stepKernel_isMarkov h0 hc r
  let _ := law_isProbability h0 hc 0
  let P := pathLaw h0 hc
  have hpre : P.map (frestrictLe 0) =
      (law p 0).map (MeasurableEquiv.piUnique _).symm := by
    change (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ => BallType α)
      (law p 0) (stepKernel p)).map
      (frestrictLe 0) = _
    rw [ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe _),
      ProbabilityTheory.Kernel.traj_map_frestrictLe,
      ProbabilityTheory.Kernel.partialTraj_self]
    simp
  intro r
  induction r with
  | zero =>
      let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => BallType α)
      calc
        P.map (fun x => x 0) = (P.map (frestrictLe 0)).map e := by
          rw [Measure.map_map e.measurable (measurable_frestrictLe _)]
          rfl
        _ = ((law p 0).map e.symm).map e := by rw [hpre]
        _ = law p 0 := e.map_map_symm
  | succ r ihr =>
      let i : Finset.Iic r := ⟨r, Finset.mem_Iic.mpr le_rfl⟩
      have hrec (b' : BallType α) : P.map (fun x => x (r + 1)) {b'} = p (r + 1) b' := by
        have hP := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (X := fun _ : ℕ => BallType α) (μ₀ := law p 0) (κ := stepKernel p) (a := r)
        change (P.map (frestrictLe r)) ⊗ₘ stepKernel p r =
          P.map (fun x => (frestrictLe r x, x (r + 1))) at hP
        have hright : P.map (fun x => (frestrictLe r x, x (r + 1)))
            (Set.univ ×ˢ {b'}) = P.map (fun x => x (r + 1)) {b'} := by
          calc
            _ = P ((fun x => (frestrictLe r x, x (r + 1))) ⁻¹'
                (Set.univ ×ˢ {b'})) := Measure.map_apply
                  ((measurable_frestrictLe _).prodMk (measurable_pi_apply _))
                  (MeasurableSet.univ.prod (measurableSet_singleton b'))
            _ = P ((fun x => x (r + 1)) ⁻¹' {b'}) := by
              congr 1
              ext x
              simp
            _ = _ := (Measure.map_apply (measurable_pi_apply (r + 1))
              (measurableSet_singleton b')).symm
        rw [← hright, ← hP, Measure.compProd_apply_prod (s := Set.univ) (t := {b'})
          MeasurableSet.univ (measurableSet_singleton b'),
          Measure.restrict_univ]
        have hfun : (fun x : Π _ : Finset.Iic r, BallType α => stepKernel p r x {b'}) =
            (fun x => stepLaw p r (x i) {b'}) := rfl
        have hpreEval : (P.map (frestrictLe r)).map (fun x => x i) = law p r := by
          calc
            _ = P.map ((fun x : Π _ : Finset.Iic r, BallType α => x i) ∘ frestrictLe r) :=
              Measure.map_map (measurable_pi_apply i) (measurable_frestrictLe r)
            _ = P.map (fun x => x r) := by rfl
            _ = law p r := ihr
        rw [hfun, ← lintegral_map
          (f := fun b : BallType α => stepLaw p r b {b'})
          (g := fun x : Π _ : Finset.Iic r, BallType α => x i)
          (measurable_of_countable _) (measurable_pi_apply i), hpreEval, lintegral_law]
        calc
          ∑' b, p r b * stepLaw p r b {b'} =
              ∑' b, {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b' := by
            apply tsum_congr
            intro b
            by_cases hb : p r b = 0
            · have hz := hc r b
              rw [hb] at hz
              have hi := ENNReal.tsum_eq_zero.mp hz.symm b'
              simpa [hb] using hi.symm
            · rw [stepLaw_singleton r b b' hb]
              by_cases hbb : b'.truncate r = b
              · simp only [Set.indicator, Set.mem_ofPred_eq, hbb, ite_true]
                exact ENNReal.mul_div_cancel hb (mass_ne_top h0 hc r b)
              · simp [Set.indicator, hbb]
          _ = p (r + 1) b' := tsum_truncate_indicator p r b'
      apply Measure.ext_of_singleton
      intro b
      rw [hrec, law_singleton]

private lemma pathLaw_null_incoherent {p : ℕ → BallType α → ℝ≥0∞}
    (h0 : ∑' b, p 0 b = 1) (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b')
    (r : ℕ) : pathLaw h0 hc {x | x r ≠ (x (r + 1)).truncate r} = 0 := by
  let _ := fun r => stepKernel_isMarkov h0 hc r
  let _ := law_isProbability h0 hc 0
  let P := pathLaw h0 hc
  let i : Finset.Iic r := ⟨r, Finset.mem_Iic.mpr le_rfl⟩
  let F : (ℕ → BallType α) → (Π _ : Finset.Iic r, BallType α) × BallType α :=
    fun x => (frestrictLe r x, x (r + 1))
  let E : Set ((Π _ : Finset.Iic r, BallType α) × BallType α) :=
    {z | z.1 i ≠ z.2.truncate r}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_of_countable (BallType.truncate r)).comp measurable_snd)).compl
  have hpair : P.map F E = P {x | x r ≠ (x (r + 1)).truncate r} := by
    rw [Measure.map_apply ((measurable_frestrictLe _).prodMk (measurable_pi_apply _)) hE]
    rfl
  have hP := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => BallType α) (μ₀ := law p 0) (κ := stepKernel p) (a := r)
  change (P.map (frestrictLe r)) ⊗ₘ stepKernel p r = P.map F at hP
  have hpreEval : (P.map (frestrictLe r)).map (fun x => x i) = law p r := by
    calc
      _ = P.map ((fun x : Π _ : Finset.Iic r, BallType α => x i) ∘ frestrictLe r) :=
        Measure.map_map (measurable_pi_apply i) (measurable_frestrictLe r)
      _ = P.map (fun x => x r) := by rfl
      _ = law p r := map_eval_pathLaw h0 hc r
  rw [← hpair, ← hP, Measure.compProd_apply hE]
  have hfun : (fun x : Π _ : Finset.Iic r, BallType α =>
      stepKernel p r x (Prod.mk x ⁻¹' E)) =
      (fun x => stepLaw p r (x i) {b' | x i ≠ b'.truncate r}) := rfl
  rw [hfun, ← lintegral_map
    (f := fun b : BallType α => stepLaw p r b {b' | b ≠ b'.truncate r})
    (g := fun x : Π _ : Finset.Iic r, BallType α => x i)
    (measurable_of_countable _) (measurable_pi_apply i), hpreEval, lintegral_law]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  by_cases hb : p r b = 0
  · simp [hb]
  · suffices stepLaw p r b {b' | b ≠ b'.truncate r} = 0 by simp [this]
    rw [stepLaw_apply r b hb]
    apply ENNReal.tsum_eq_zero.mpr
    intro b'
    by_cases hbb : b'.truncate r = b <;> simp [Set.indicator, hbb]

/-- The local map associated to a coherent sequence of balls (and the vertex map otherwise). -/
private def localOfPath {α : Type} (x : ℕ → BallType α) : LocalMap α := by
  classical
  exact if h : ∀ r, x r = (x (r + 1)).truncate r then
    ⟨x, fun r => (h r).symm⟩ else LocalMap.vertexMap

private lemma measurable_coherentSet {α : Type} [Countable α] :
    MeasurableSet {x : ℕ → BallType α | ∀ r, x r = (x (r + 1)).truncate r} := by
  have h : MeasurableSet (⋂ r : ℕ, {x : ℕ → BallType α |
      x r = (x (r + 1)).truncate r}) := by
    apply MeasurableSet.iInter
    intro r
    exact measurableSet_eq_fun (measurable_pi_apply r)
      ((measurable_of_countable (BallType.truncate r)).comp (measurable_pi_apply (r + 1)))
  convert h using 1
  ext x
  simp

private lemma measurable_localOfPath {α : Type} [Countable α] :
    Measurable (localOfPath (α := α)) := by
  classical
  have hball : Measurable (fun x : ℕ → BallType α => (localOfPath x).ball) := by
    rw [measurable_pi_iff]
    intro r
    have heq : (fun x : ℕ → BallType α => (localOfPath x).ball r) =
        fun x => if ∀ s, x s = (x (s + 1)).truncate s then x r else default := by
      funext x
      unfold localOfPath
      split <;> rfl
    rw [heq]
    exact Measurable.ite measurable_coherentSet (measurable_pi_apply r) measurable_const
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (localOfPath (α := α))
    (MeasurableSpace.comap (fun M : LocalMap α => M.ball)
      (inferInstance : MeasurableSpace (ℕ → BallType α))) ≤
    (inferInstance : MeasurableSpace (ℕ → BallType α))
  rw [MeasurableSpace.comap_comp]
  exact hball.comap_le

private lemma ae_coherent_pathLaw {p : ℕ → BallType α → ℝ≥0∞}
    (h0 : ∑' b, p 0 b = 1) (hc : ∀ r b, p r b =
      ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b') :
    ∀ᵐ x ∂pathLaw h0 hc, ∀ r, x r = (x (r + 1)).truncate r := by
  rw [ae_all_iff]
  intro r
  exact ae_iff.mpr (pathLaw_null_incoherent h0 hc r)


private lemma uniformTriangulation_truncate_mem (N r : ℕ) (S : Set (BallType Unit)) :
    uniformTriangulation N {T | (ballOf T).truncate r ∈ S} =
      ∑' b, S.indicator (fun b => uniformTriangulation N {T | (ballOf T).truncate r = b}) b := by
  have hset : {T | (ballOf T).truncate r ∈ S} =
      ⋃ b ∈ S, {T | (ballOf T).truncate r = b} := by
    ext T
    simp
  rw [hset, measure_biUnion (Set.to_countable S)]
  · exact tsum_subtype S (fun b =>
      uniformTriangulation N {T | (ballOf T).truncate r = b})
  · intro b hb c hc hbc
    simp only [Set.disjoint_left, Set.mem_ofPred_eq]
    intro T hTb hTc
    exact hbc (hTb.symm.trans hTc)
  · intro b hb
    exact MeasurableSet.of_discrete

private lemma measure_ball_mem (μ : Measure (LocalMap Unit)) (r : ℕ)
    (S : Set (BallType Unit)) : μ {M | M.ball r ∈ S} =
      ∑' b, S.indicator (fun b => μ {M | M.ball r = b}) b := by
  have hset : {M : LocalMap Unit | M.ball r ∈ S} =
      ⋃ b ∈ S, {M : LocalMap Unit | M.ball r = b} := by
    ext M
    simp
  rw [hset, measure_biUnion (Set.to_countable S)]
  · exact tsum_subtype S (fun b => μ {M | M.ball r = b})
  · intro b hb c hc hbc
    simp only [Set.disjoint_left, Set.mem_ofPred_eq]
    intro M hMb hMc
    exact hbc (hMb.symm.trans hMc)
  · intro b hb
    exact ((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq


end B1

theorem LocalMap.exists_measure_of_consistent {α : Type} [Countable α]
    (p : ℕ → BallType α → ℝ≥0∞) (h0 : ∑' b, p 0 b = 1)
    (hc : ∀ r b, p r b = ∑' b', {b' : BallType α | b'.truncate r = b}.indicator (p (r + 1)) b') :
    ∃ μ : Measure (LocalMap α), IsProbabilityMeasure μ ∧ ∀ r b, μ {M | M.ball r = b} = p r b := by
  classical
  let _ := B1.pathLaw_isProbability h0 hc
  let P := B1.pathLaw h0 hc
  let f : (ℕ → BallType α) → LocalMap α := B1.localOfPath
  refine ⟨P.map f, inferInstance, ?_⟩
  intro r b
  have hf : Measurable f := B1.measurable_localOfPath
  have hcoh : ∀ᵐ x ∂P, ∀ s, x s = (x (s + 1)).truncate s := B1.ae_coherent_pathLaw h0 hc
  have heq : f ⁻¹' {M | M.ball r = b} =ᵐ[P] (fun x => x r) ⁻¹' {b} := by
    filter_upwards [hcoh] with x hx
    apply propext
    change (B1.localOfPath x).ball r = b ↔ x r = b
    have hb : (B1.localOfPath x).ball r = x r := by
      unfold B1.localOfPath
      rw [dite_eq_left hx]
    rw [hb]
  calc
    P.map f {M | M.ball r = b} = P (f ⁻¹' {M | M.ball r = b}) :=
      Measure.map_apply hf
      (((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq)
    _ = P ((fun x => x r) ⁻¹' {b}) := measure_congr heq
    _ = P.map (fun x => x r) {b} :=
      (Measure.map_apply (measurable_pi_apply r) (measurableSet_singleton b)).symm
    _ = B1.law p r {b} := by rw [B1.map_eval_pathLaw h0 hc r]
    _ = p r b := B1.law_singleton p r b

theorem IsUIPT.tendsto_ball_mem {μ : Measure (LocalMap Unit)} (hμ : IsUIPT μ) (r : ℕ)
    (S : Set (BallType Unit)) :
    Tendsto (fun N : ℕ => uniformTriangulation N {T | (ballOf T).truncate r ∈ S}) atTop
      (𝓝 (μ {M | M.ball r ∈ S})) := by
  let p : ℕ → BallType Unit → ℝ≥0∞ := fun N b =>
    uniformTriangulation N {T | (ballOf T).truncate r = b}
  let q : BallType Unit → ℝ≥0∞ := fun b => μ {M | M.ball r = b}
  have hp : ∀ N, ∑' b, p N b ≤ 1 := by
    intro N
    have hmass : (∑' b, p N b) = uniformTriangulation N Set.univ := by
      simpa only [p, Set.indicator_univ, Set.mem_univ, Set.ofPred_true] using
        (B1.uniformTriangulation_truncate_mem N r Set.univ).symm
    rw [hmass]
    change ProbabilityTheory.uniformOn (sphereTriangulations N) Set.univ ≤ 1
    exact prob_le_one
  have hq : ∑' b, q b = 1 := by
    have hmass : (∑' b, q b) = μ Set.univ := by
      simpa only [q, Set.indicator_univ, Set.mem_univ, Set.ofPred_true] using
        (B1.measure_ball_mem μ r Set.univ).symm
    rw [hmass]
    exact hμ.1.measure_univ
  have ht := ENNReal.tendsto_tsum_indicator_of_tendsto p q hp hq (hμ.2 r) S
  simpa only [B1.uniformTriangulation_truncate_mem, B1.measure_ball_mem, p, q] using ht
