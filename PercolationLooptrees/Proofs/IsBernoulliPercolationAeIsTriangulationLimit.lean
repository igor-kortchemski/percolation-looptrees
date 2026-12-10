module

public import PercolationLooptrees.Proofs.Shared.LocalSpace
public import PercolationLooptrees.Proofs.Shared.Colouring

/-!
# The percolated UIPT is almost surely a limit of finite coloured triangulations

A map outside the closure has a radius at which its ball is not the truncation of any coloured
triangulation of the sphere. There are countably many such bad cylinders. Each one is null: a
nonzero colour weight gives a vertex colouring, whose lift to a finite triangulation would
contradict badness, so all the finite approximating probabilities vanish.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter MeasureTheory
open scoped ENNReal Topology BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.IsBernoulliPercolationAeIsTriangulationLimit

open scoped Classical in
private lemma uncoloured_cylinder_eq_zero {a : ℝ} {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : PercolationLooptrees.IsUIPT μ)
    (hν : PercolationLooptrees.IsBernoulliPercolation a μ ν)
    (r : ℕ) (c : BallType Colour)
    (hc : ¬ ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate r = c) :
    ν {M | M.ball r = c} = 0 := by
  rw [hν r c]
  by_cases hw : colourWeight a c = 0
  · rw [hw, mul_zero]
  have hvc : c.IsVertexColouring := Proofs.Colouring.isVertexColouring_of_colourWeight_ne_zero hw
  have hzero (N : ℕ) :
      uniformTriangulation N {T | (ballOf T).truncate r = c.forget} = 0 := by
    have hinter : sphereTriangulations N ∩ {T | (ballOf T).truncate r = c.forget} = ∅ := by
      ext T
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hT, hTr⟩
      obtain ⟨κ, hκ, hκtr⟩ := exists_coloured_lift T r c hvc hTr
      apply hc
      exact ⟨⟨T, κ⟩, ⟨hT.1, hκ⟩, hκtr⟩
    rw [uniformTriangulation, ProbabilityTheory.uniformOn,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hinter]
    simp
  have hμzero : μ {M | M.ball r = c.forget} = 0 := by
    have ht := hμ.2 r c.forget
    simp_rw [hzero] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rw [hμzero, zero_mul]

/-- The Bernoulli-percolated UIPT is almost surely in the closure of the finite coloured
triangulations of the sphere. -/
theorem main {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : PercolationLooptrees.IsUIPT μ)
    (hν : PercolationLooptrees.IsBernoulliPercolation a μ ν) :
    ∀ᵐ M ∂ν, M.IsTriangulationLimit := by
  have _ha : 0 ≤ a ∧ a ≤ 1 := ⟨ha0, ha1⟩
  let _ : Countable Colour := Countable.of_equiv Bool ⟨
    fun b => cond b Colour.white Colour.black,
    fun c => match c with | .white => true | .black => false,
    by intro b; cases b <;> rfl,
    by intro c; cases c <;> rfl⟩
  let Bad : ℕ → Set (BallType Colour) := fun r =>
    {c | ¬ ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate r = c}
  have hsubset : {M : LocalMap Colour | ¬ M.IsTriangulationLimit} ⊆
      ⋃ r, ⋃ c ∈ Bad r, {M : LocalMap Colour | M.ball r = c} := by
    intro M hM
    change ¬ ∀ r, ∃ b : BallType Colour,
      b.IsColouredTriangulation ∧ b.truncate r = M.ball r at hM
    obtain ⟨r, hr⟩ := not_forall.mp hM
    simp only [Set.mem_iUnion]
    exact ⟨r, M.ball r, hr, rfl⟩
  have hnull : ν (⋃ r, ⋃ c ∈ Bad r, {M : LocalMap Colour | M.ball r = c}) = 0 := by
    apply measure_iUnion_null
    intro r
    apply measure_iUnion_null
    intro c
    apply measure_iUnion_null
    intro hc
    exact uncoloured_cylinder_eq_zero hμ hν r c hc
  rw [ae_iff]
  exact measure_mono_null hsubset hnull

end PercolationLooptrees.Proofs.IsBernoulliPercolationAeIsTriangulationLimit
