module

public import PercolationLooptrees.Proofs.PercolateTruncate
public import PercolationLooptrees.Proofs.Shared.LocalSpaceExtension

/-!
# Limits of coloured cylinders

The singleton coloured cylinders converge by PC-1 (`Shared/Colouring.lean`) and the definition of
the UIPT. Their total masses are at most one, so this upgrades to convergence of every countable
union of coloured cylinders.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter MeasureTheory
open scoped ENNReal Topology BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

private lemma colourWeight_ne_top (a : ℝ) (b : BallType Colour) : colourWeight a b ≠ ∞ := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · simp [colourWeight]
  · simp only [colourWeight]
    split
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    · simp

private lemma tsum_colourWeight_decoration {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (T : ExposureBoundaryMap) :
    ∑' κ : Decoration Colour T, colourWeight a (⟨T, κ⟩ : BallType Colour) = 1 := by
  cases T with
  | none =>
      change (∑' _ : Unit, (1 : ℝ≥0∞)) = 1
      simp
  | some M =>
      rcases M with ⟨m, M⟩
      exact Proofs.Colouring.tsum_colourWeight_some ha0 ha1 M

private lemma percolate_univ_eq_tsum (a : ℝ) (P : Measure ExposureBoundaryMap) :
    percolate a P Set.univ = ∑' b : BallType Colour, P {b.shape} * colourWeight a b := by
  rw [percolate, Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro b
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
  simp

private lemma tsum_singleton_eq_univ (P : Measure ExposureBoundaryMap) :
    (∑' T : ExposureBoundaryMap, P {T}) = P Set.univ := by
  conv_rhs => rw [← Measure.sum_smul_dirac P]
  rw [Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro T
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
  simp

private lemma percolate_univ_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (P : Measure ExposureBoundaryMap) (hP : P Set.univ ≤ 1) :
    percolate a P Set.univ ≤ 1 := by
  let e : (Σ T : ExposureBoundaryMap, Decoration Colour T) ≃ BallType Colour :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun b => ⟨b.shape, b.deco⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    percolate a P Set.univ = ∑' b : BallType Colour, P {b.shape} * colourWeight a b :=
      percolate_univ_eq_tsum a P
    _ = ∑' T : ExposureBoundaryMap, ∑' κ : Decoration Colour T,
        P {T} * colourWeight a (⟨T, κ⟩ : BallType Colour) := by
        rw [← e.tsum_eq, ENNReal.tsum_sigma']
        rfl
    _ = ∑' T : ExposureBoundaryMap, P {T} *
        ∑' κ : Decoration Colour T, colourWeight a (⟨T, κ⟩ : BallType Colour) := by
        apply tsum_congr
        intro T
        exact ENNReal.tsum_mul_left
    _ = ∑' T : ExposureBoundaryMap, P {T} := by
        apply tsum_congr
        intro T
        rw [tsum_colourWeight_decoration ha0 ha1, mul_one]
    _ = P Set.univ := tsum_singleton_eq_univ P
    _ ≤ 1 := hP

private lemma percolate_ball_mem_eq_tsum [Countable Colour] (a : ℝ)
    (P : Measure ExposureBoundaryMap) (r : ℕ) (S : Set (BallType Colour)) :
    percolate a P {b | b.truncate r ∈ S} =
      ∑' b, S.indicator (fun b => percolate a P {b' | b'.truncate r = b}) b := by
  have hset : {b : BallType Colour | b.truncate r ∈ S} =
      ⋃ b ∈ S, {b' : BallType Colour | b'.truncate r = b} := by
    ext b
    simp
  rw [hset, measure_biUnion (Set.to_countable S)]
  · exact tsum_subtype S (fun b => percolate a P {b' | b'.truncate r = b})
  · intro b hb c hc hbc
    simp only [Set.disjoint_left, Set.mem_ofPred_eq]
    intro b' hb' hc'
    exact hbc (hb'.symm.trans hc')
  · intro b hb
    exact MeasurableSet.of_discrete

private lemma measure_ball_mem_eq_tsum [Countable Colour] (ν : Measure (LocalMap Colour))
    (r : ℕ) (S : Set (BallType Colour)) : ν {M | M.ball r ∈ S} =
      ∑' b, S.indicator (fun b => ν {M | M.ball r = b}) b := by
  have hset : {M : LocalMap Colour | M.ball r ∈ S} =
      ⋃ b ∈ S, {M : LocalMap Colour | M.ball r = b} := by
    ext M
    simp
  rw [hset, measure_biUnion (Set.to_countable S)]
  · exact tsum_subtype S (fun b => ν {M : LocalMap Colour | M.ball r = b})
  · intro b hb c hc hbc
    simp only [Set.disjoint_left, Set.mem_ofPred_eq]
    intro M hMb hMc
    exact hbc (hMb.symm.trans hMc)
  · intro b hb
    exact ((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq

/-- Every countable union of coloured ball cylinders converges along the percolated
finite uniform triangulations to its mass under the percolated UIPT. -/
theorem IsBernoulliPercolation.tendsto_percolate_ball_mem {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (r : ℕ) (S : Set (BallType Colour)) :
    Tendsto (fun N : ℕ => percolate a (uniformTriangulation N) {b | b.truncate r ∈ S}) atTop
      (𝓝 (ν {M | M.ball r ∈ S})) := by
  let _ : Countable Colour := Countable.of_equiv Bool ⟨
    fun b => cond b Colour.white Colour.black,
    fun c => match c with | .white => true | .black => false,
    by intro b; cases b <;> rfl,
    by intro c; cases c <;> rfl⟩
  let p : ℕ → BallType Colour → ℝ≥0∞ := fun N b =>
    percolate a (uniformTriangulation N) {b' | b'.truncate r = b}
  let q : BallType Colour → ℝ≥0∞ := fun b => ν {M | M.ball r = b}
  have hp : ∀ N, ∑' b, p N b ≤ 1 := by
    intro N
    have hmass : (∑' b, p N b) = percolate a (uniformTriangulation N) Set.univ := by
      simpa only [p, Set.indicator_univ, Set.mem_univ, Set.ofPred_true] using
        (percolate_ball_mem_eq_tsum a (uniformTriangulation N) r Set.univ).symm
    rw [hmass]
    apply percolate_univ_le_one ha0 ha1 (uniformTriangulation N)
    change ProbabilityTheory.uniformOn (sphereTriangulations N) Set.univ ≤ 1
    exact prob_le_one
  have hq : ∑' b, q b = 1 := by
    have hmass : (∑' b, q b) = ν Set.univ := by
      simpa only [q, Set.indicator_univ, Set.mem_univ, Set.ofPred_true] using
        (measure_ball_mem_eq_tsum ν r Set.univ).symm
    rw [hmass, hν.measure_univ]
    exact hμ.1.measure_univ
  have hpoint : ∀ b, Tendsto (fun N => p N b) atTop (𝓝 (q b)) := by
    intro b
    dsimp only [p, q]
    simp_rw [Proofs.PercolateTruncate.percolate_truncate_aux ha0 ha1]
    rw [hν r b]
    exact ENNReal.Tendsto.mul_const (hμ.2 r b.forget) (Or.inr (colourWeight_ne_top a b))
  have ht := ENNReal.tendsto_tsum_indicator_of_tendsto p q hp hq hpoint S
  simpa only [percolate_ball_mem_eq_tsum, measure_ball_mem_eq_tsum, p, q] using ht

end PercolationLooptrees
