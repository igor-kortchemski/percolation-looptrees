module

public import PercolationLooptrees.Defs.UIPT
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The local space of balls

Cylinders, uniqueness of finite measures, and Scheffé's lemma on a countable set.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PercolationLooptrees

namespace W2

private lemma isIsoTo_default_iff {D α : Type} (X : DartMap D α) :
    X.IsIsoTo default ↔ X.root = none ∧ X.darts = ∅ := by
  rfl

private lemma eq_default_of_isIsoTo_of_empty {D α : Type} {X : DartMap D α} {b : BallType α}
    (hX : X.root = none ∧ X.darts = ∅) (hb : X.IsIsoTo b) : b = default := by
  rcases b with ⟨shape, deco⟩
  cases shape with
  | none => rfl
  | some M =>
      rcases M with ⟨m, M⟩
      rcases hb with ⟨g, hg, hrange, hroot, -⟩
      have he : Set.range g = (∅ : Set D) := hrange.trans hX.2
      have : g (chosenRaw M).rootDart ∈ (∅ : Set D) := by
        rw [← he]
        exact Set.mem_range_self (chosenRaw M).rootDart
      simp only [Set.mem_empty_iff_false] at this

private lemma classify_eq_default_of_empty {D α : Type} {X : DartMap D α}
    (hX : X.root = none ∧ X.darts = ∅) : X.classify = default := by
  classical
  unfold DartMap.classify
  split_ifs with h
  · exact eq_default_of_isIsoTo_of_empty hX h.choose_spec
  · exact False.elim (h ⟨default, isIsoTo_default_iff X |>.2 hX⟩)

private lemma ball_zero_isEmpty {D α : Type} (X : DartMap D α) :
    (X.ball 0).root = none ∧ (X.ball 0).darts = ∅ := by
  constructor
  · rfl
  · ext d
    simp [DartMap.ball, DartMap.ballDarts, DartMap.restrict]

end W2

/-- Every radius-zero ball is the vertex map. -/
theorem BallType.truncate_zero {α : Type} (b : BallType α) : b.truncate 0 = default := by
  rcases b with ⟨shape, deco⟩
  cases shape with
  | none => rfl
  | some M =>
      exact W2.classify_eq_default_of_empty (W2.ball_zero_isEmpty _)

/-- Every local map has the vertex map as its radius-zero ball. -/
theorem LocalMap.ball_zero {α : Type} (M : LocalMap α) : M.ball 0 = default := by
  rw [← M.coherent 0]
  exact BallType.truncate_zero _

namespace BallType

/-- The compatible lower balls obtained by iterated truncation from radius `s`. -/
def truncChain {α : Type} (s : ℕ) (b : BallType α) (i : ℕ) : BallType α :=
  if i < s then (truncChain s b (i + 1)).truncate i else b
termination_by s - i
decreasing_by omega

end BallType

/-- Lower balls are the iterated truncations of any higher ball. -/
theorem LocalMap.ball_eq_truncChain {α : Type} (M : LocalMap α) {i s : ℕ} (h : i ≤ s) :
    M.ball i = BallType.truncChain s (M.ball s) i := by
  induction hd : s - i generalizing i with
  | zero =>
      have his : i = s := by omega
      subst i
      simp [BallType.truncChain]
  | succ d ih =>
      have his : i < s := by omega
      rw [BallType.truncChain]
      split_ifs
      · rw [← M.coherent i]
        congr 1
        exact ih (i := i + 1) (by omega) (by omega)

namespace LocalMap

/-- Finite-measure laws on the local space are determined by all their ball cylinders. -/
theorem measure_ext_of_ball {α : Type} [Countable α] {μ ν : Measure (LocalMap α)}
    [IsFiniteMeasure μ]
    (h : ∀ r b, μ {M | M.ball r = b} = ν {M | M.ball r = b}) : μ = ν := by
  classical
  let C : Set (Set (LocalMap α)) :=
    {A | ∃ (r : ℕ) (b : ℕ → BallType α), A = {M | ∀ i ≤ r, M.ball i = b i}}
  have hmem (r : ℕ) (b : ℕ → BallType α) : {M | ∀ i ≤ r, M.ball i = b i} ∈ C :=
    ⟨r, b, rfl⟩
  have hprefix (r : ℕ) (b : ℕ → BallType α) :
      MeasurableSet {M : LocalMap α | ∀ i ≤ r, M.ball i = b i} := by
    have hm (i : ℕ) : MeasurableSet {M : LocalMap α | M.ball i = b i} :=
      ((measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq
    have hall : MeasurableSet (⋂ i : {i : ℕ // i ≤ r}, {M : LocalMap α | M.ball i = b i}) :=
      MeasurableSet.iInter fun i => hm i
    convert hall using 1
    ext M
    simp
  have hgen : (inferInstance : MeasurableSpace (LocalMap α)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change MeasurableSpace.comap LocalMap.ball MeasurableSpace.pi ≤ _
      rw [MeasurableSpace.pi_eq_generateFrom_projections, MeasurableSpace.comap_generateFrom]
      apply MeasurableSpace.generateFrom_le
      rintro A ⟨B, ⟨i, T, hT, rfl⟩, rfl⟩
      have hAT : LocalMap.ball ⁻¹' (Function.eval i ⁻¹' T) =
          ⋃ b ∈ T, {M : LocalMap α | M.ball i = b} := by
        ext M
        simp
      rw [hAT]
      apply MeasurableSet.biUnion (Set.to_countable T)
      intro b hb
      let c : ℕ → BallType α := fun j => if j = i then b else BallType.truncChain i b j
      have hsingle : {M : LocalMap α | M.ball i = b} = {M | ∀ j ≤ i, M.ball j = c j} := by
        ext M
        change (M.ball i = b) ↔ (∀ j ≤ i, M.ball j = c j)
        constructor
        · intro hM j hj
          by_cases hji : j = i
          · subst j
            simpa only [c, ↓reduceIte] using hM
          · simp only [c, hji, ↓reduceIte]
            rw [M.ball_eq_truncChain hj, hM]
        · intro hM
          simpa only [c, ↓reduceIte] using hM i le_rfl
      rw [hsingle]
      exact MeasurableSpace.measurableSet_generateFrom (hmem i c)
    · apply MeasurableSpace.generateFrom_le
      rintro A ⟨r, b, rfl⟩
      exact hprefix r b
  have hpi : IsPiSystem C := by
    rintro A ⟨r, b, rfl⟩ B ⟨s, c, rfl⟩ hAB
    let d : ℕ → BallType α := fun i => if i ≤ r then b i else c i
    refine ⟨max r s, d, ?_⟩
    ext M
    constructor
    · intro hM i hi
      by_cases hir : i ≤ r
      · simp only [d, hir, ↓reduceIte]
        exact hM.1 i hir
      · simp only [d, hir, ↓reduceIte]
        exact hM.2 i (by omega)
    · intro hM
      constructor
      · intro i hi
        have hi' := hM i (le_trans hi (le_max_left r s))
        simpa only [d, hi, ↓reduceIte] using hi'
      · intro i hi
        have hi' := hM i (le_trans hi (le_max_right r s))
        by_cases hir : i ≤ r
        · have nonempty := hAB
          rcases nonempty with ⟨N, hNr, hNs⟩
          have hri := hNr i hir
          have hdi : d i = b i := by simp only [d, hir, ↓reduceIte]
          rw [hdi] at hi'
          rw [← hri] at hi'
          exact hi'.trans (hNs i hi)
        · simpa only [d, hir, ↓reduceIte] using hi'
  have hC : ∀ A ∈ C, μ A = ν A := by
    rintro A ⟨r, b, rfl⟩
    by_cases hb : ∀ i ≤ r, b i = BallType.truncChain r (b r) i
    · have hset : {M : LocalMap α | ∀ i ≤ r, M.ball i = b i} = {M | M.ball r = b r} := by
        ext M
        constructor
        · intro hM
          exact hM r le_rfl
        · intro hM i hi
          rw [M.ball_eq_truncChain hi, hM]
          exact (hb i hi).symm
      rw [hset]
      exact h r (b r)
    · have hset : {M : LocalMap α | ∀ i ≤ r, M.ball i = b i} = ∅ := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hM
        apply hb
        intro i hi
        rw [← hM i hi, M.ball_eq_truncChain hi, hM r le_rfl]
      simp [hset]
  apply MeasureTheory.ext_of_generate_finite C hgen hpi hC
  have hμ : μ Set.univ = μ {M : LocalMap α | M.ball 0 = default} := by
    congr 1
    ext M
    simp [LocalMap.ball_zero]
  have hν : ν Set.univ = ν {M : LocalMap α | M.ball 0 = default} := by
    congr 1
    ext M
    simp [LocalMap.ball_zero]
  rw [hμ, hν, h 0 default]

end LocalMap

/-- Scheffé's lemma for masses bounded by one on a countable type. -/
theorem ENNReal.tendsto_tsum_indicator_of_tendsto {ι : Type} [Countable ι]
    (p : ℕ → ι → ℝ≥0∞) (q : ι → ℝ≥0∞) (hp : ∀ n, ∑' i, p n i ≤ 1)
    (hq : ∑' i, q i = 1) (h : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (q i)))
    (S : Set ι) :
    Tendsto (fun n => ∑' i, S.indicator (p n) i) atTop (𝓝 (∑' i, S.indicator q i)) := by
  let A : ℕ → ℝ≥0∞ := fun n => ∑' i, S.indicator (p n) i
  let B : ℕ → ℝ≥0∞ := fun n => ∑' i, Sᶜ.indicator (p n) i
  have h_lower (T : Set ι) :
      (∑' i, T.indicator q i) ≤ liminf (fun n => ∑' i, T.indicator (p n) i) atTop := by
    let _ : MeasurableSpace ι := ⊤
    let _ : DiscreteMeasurableSpace ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    have hf := lintegral_liminf_le (μ := Measure.count)
      (f := fun n i => T.indicator (p n) i) (u := atTop) (fun n => measurable_of_countable _)
    have hlim (i : ι) : liminf (fun n => T.indicator (p n) i) atTop = T.indicator q i := by
      by_cases hi : i ∈ T
      · simpa only [Set.indicator_of_mem hi] using (h i).liminf_eq
      · simp [Set.indicator_of_notMem hi]
    simp_rw [hlim, lintegral_count] at hf
    exact hf
  have h_sum (n : ℕ) : A n + B n ≤ 1 := by
    rw [← ENNReal.tsum_add]
    simp_rw [show ∀ i, S.indicator (p n) i + Sᶜ.indicator (p n) i = p n i by
      intro i
      by_cases hi : i ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi]]
    exact hp n
  have h_target_sum : (∑' i, S.indicator q i) + (∑' i, Sᶜ.indicator q i) = 1 := by
    rw [← ENNReal.tsum_add]
    simp_rw [show ∀ i, S.indicator q i + Sᶜ.indicator q i = q i by
      intro i
      by_cases hi : i ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi]]
    exact hq
  apply tendsto_of_le_liminf_of_limsup_le (h_lower S)
  have hA_sub (n : ℕ) : A n ≤ 1 - B n := by
    apply ENNReal.le_sub_of_add_le_right _ (h_sum n)
    exact ne_top_of_le_ne_top (by simp) ((self_le_add_left _ _).trans (h_sum n))
  have hlimA : limsup A atTop ≤ limsup (fun n => 1 - B n) atTop :=
    limsup_le_limsup (.of_forall hA_sub)
  have key := antitone_const_tsub.map_liminf_of_continuousAt (F := atTop) B
    (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt
  have hq_sub : (∑' i, S.indicator q i) = 1 - (∑' i, Sᶜ.indicator q i) :=
    ENNReal.eq_sub_of_add_eq' (by simp) h_target_sum
  calc
    limsup A atTop ≤ limsup (fun n => 1 - B n) atTop := hlimA
    _ = 1 - liminf B atTop := by simpa only [Function.comp_def] using key.symm
    _ ≤ 1 - (∑' i, Sᶜ.indicator q i) := antitone_const_tsub (h_lower Sᶜ)
    _ = ∑' i, S.indicator q i := hq_sub.symm

namespace IsBernoulliPercolation

/-- Percolation preserves the total mass. -/
theorem measure_univ {a : ℝ} {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hν : IsBernoulliPercolation a μ ν) : ν Set.univ = μ Set.univ := by
  have h0 := hν 0 (default : BallType Colour)
  have hsetC : {M : LocalMap Colour | M.ball 0 = default} = Set.univ := by
    ext M
    simp [LocalMap.ball_zero]
  have hsetU : {M : LocalMap Unit | M.ball 0 = default} = Set.univ := by
    ext M
    simp [LocalMap.ball_zero]
  have hforget : (default : BallType Colour).forget = default := rfl
  rw [hsetC, hforget, hsetU] at h0
  have hw : colourWeight a (default : BallType Colour) = 1 := by
    change colourWeight a ⟨none, ()⟩ = 1
    rfl
  rw [hw, mul_one] at h0
  exact h0

end IsBernoulliPercolation

end PercolationLooptrees
