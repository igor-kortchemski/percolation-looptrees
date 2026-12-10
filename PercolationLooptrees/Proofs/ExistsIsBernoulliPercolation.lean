module

public import PercolationLooptrees.Proofs.Shared.LocalSpaceExtension
public import PercolationLooptrees.Proofs.Shared.Colouring

/-!
# Existence of Bernoulli site percolation on a random local map

The prescribed laws of coloured balls are consistent by PC-1 (`Shared/Colouring.lean`), so the
extension theorem `LocalMap.exists_measure_of_consistent` extends them to a probability measure on
the local space.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.ExistsIsBernoulliPercolation

private lemma eq_ballOf_shape (b : BallType Unit) : b = ballOf b.shape := by
  cases b with
  | mk shape deco =>
      unfold ballOf
      congr
      change deco = unitDecoration shape
      cases shape with
      | none =>
          cases deco
          rfl
      | some M =>
          funext i
          exact Subsingleton.elim _ _

private lemma eq_default_of_forget_eq_default {b : BallType Colour}
    (h : b.forget = default) : b = default := by
  rcases b with ⟨shape, deco⟩
  cases shape with
  | none =>
      cases deco
      rfl
  | some M =>
      change (⟨some M, unitDecoration (some M)⟩ : BallType Unit) = ⟨none, ()⟩ at h
      injection h with hshape
      cases hshape

open scoped Classical in
/-- The uncoloured radius-`r + 1` balls with a prescribed truncation, expressed as a sum over
their possible shapes. -/
private lemma measure_truncation_eq (μ : Measure (LocalMap Unit)) (r : ℕ)
    (b : BallType Unit) :
    μ {M | (M.ball (r + 1)).truncate r = b} =
      ∑' T : ExposureBoundaryMap,
        if (ballOf T).truncate r = b then μ {M | M.ball (r + 1) = ballOf T} else 0 := by
  classical
  let S : Set ExposureBoundaryMap := {T | (ballOf T).truncate r = b}
  have hset : {M : LocalMap Unit | (M.ball (r + 1)).truncate r = b} =
      ⋃ T ∈ S, {M : LocalMap Unit | M.ball (r + 1) = ballOf T} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hM
      let T := (M.ball (r + 1)).shape
      have hMT : M.ball (r + 1) = ballOf T := eq_ballOf_shape _
      refine ⟨T, ?_, hMT⟩
      change (ballOf T).truncate r = b
      rw [← hMT]
      exact hM
    · rintro ⟨T, hT, hM⟩
      rw [hM, hT]
  rw [hset, measure_biUnion (Set.to_countable S)]
  · simpa only [S, Set.indicator, Set.mem_ofPred_eq] using
      (tsum_subtype S (fun T => μ {M : LocalMap Unit | M.ball (r + 1) = ballOf T}))
  · intro T hT U hU hTU
    simp only [Set.disjoint_left, Set.mem_ofPred_eq]
    intro M hMT hMU
    apply hTU
    exact congrArg BallType.shape (hMT.symm.trans hMU)
  · intro T hT
    exact ((measurable_pi_apply (r + 1)).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq

/-- Every random local map has a Bernoulli site-percolated version. -/
theorem main {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (μ : Measure (LocalMap Unit)) [IsProbabilityMeasure μ] :
    ∃ ν : Measure (LocalMap Colour), IsProbabilityMeasure ν ∧
      PercolationLooptrees.IsBernoulliPercolation a μ ν := by
  classical
  let _ := Proofs.Colouring.colourFintype
  let p : ℕ → BallType Colour → ℝ≥0∞ := fun r b =>
    μ {M | M.ball r = b.forget} * colourWeight a b
  have h0 : ∑' b, p 0 b = 1 := by
    calc
      ∑' b, p 0 b = p 0 default := by
        apply tsum_eq_single default
        intro b hb
        have hf : b.forget ≠ default := fun h => hb (eq_default_of_forget_eq_default h)
        have hf' : (default : BallType Unit) ≠ b.forget := Ne.symm hf
        simp [p, LocalMap.ball_zero, hf']
      _ = 1 := by
        change μ {M : LocalMap Unit | M.ball 0 = default} *
          colourWeight a (default : BallType Colour) = 1
        have hset : {M : LocalMap Unit | M.ball 0 = default} = Set.univ := by
          ext M
          simp [LocalMap.ball_zero]
        have hw : colourWeight a (default : BallType Colour) = 1 := rfl
        rw [hset, hw]
        simp
  have hc : ∀ r b, p r b =
      ∑' b', {b' : BallType Colour | b'.truncate r = b}.indicator (p (r + 1)) b' := by
    intro r b
    have hsum : ∀ T : ExposureBoundaryMap, ∑' κ : Decoration Colour T,
        (if (⟨T, κ⟩ : BallType Colour).truncate r = b then
          μ {M | M.ball (r + 1) = ballOf T} * colourWeight a ⟨T, κ⟩ else 0) =
        (if (ballOf T).truncate r = b.forget then
          μ {M | M.ball (r + 1) = ballOf T} else 0) * colourWeight a b := by
      intro T
      calc
        ∑' κ : Decoration Colour T,
            (if (⟨T, κ⟩ : BallType Colour).truncate r = b then
              μ {M | M.ball (r + 1) = ballOf T} * colourWeight a ⟨T, κ⟩ else 0) =
            ∑' κ : Decoration Colour T, μ {M | M.ball (r + 1) = ballOf T} *
              (if (⟨T, κ⟩ : BallType Colour).truncate r = b then
                colourWeight a ⟨T, κ⟩ else 0) := by
              apply tsum_congr
              intro κ
              by_cases h : (⟨T, κ⟩ : BallType Colour).truncate r = b
              · rw [ite_eq_left h, ite_eq_left h]
              · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        _ = μ {M | M.ball (r + 1) = ballOf T} *
            ∑' κ : Decoration Colour T,
              (if (⟨T, κ⟩ : BallType Colour).truncate r = b then
                colourWeight a ⟨T, κ⟩ else 0) := ENNReal.tsum_mul_left
        _ = μ {M | M.ball (r + 1) = ballOf T} *
            (if (ballOf T).truncate r = b.forget then colourWeight a b else 0) := by
              rw [sum_colourWeight_truncate ha0 ha1 T r b]
        _ = (if (ballOf T).truncate r = b.forget then
              μ {M | M.ball (r + 1) = ballOf T} else 0) * colourWeight a b := by
              by_cases h : (ballOf T).truncate r = b.forget
              · rw [ite_eq_left h, ite_eq_left h]
              · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]
    let e : (Σ T : ExposureBoundaryMap, Decoration Colour T) ≃ BallType Colour :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.shape, x.deco⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      p r b = μ {M | (M.ball (r + 1)).truncate r = b.forget} * colourWeight a b := by
        have hset : {M : LocalMap Unit | M.ball r = b.forget} =
            {M : LocalMap Unit | (M.ball (r + 1)).truncate r = b.forget} := by
          ext M
          simp only [Set.mem_ofPred_eq]
          rw [M.coherent r]
        simp only [p]
        rw [hset]
      _ = (∑' T : ExposureBoundaryMap,
          if (ballOf T).truncate r = b.forget then
            μ {M | M.ball (r + 1) = ballOf T} else 0) * colourWeight a b := by
          rw [measure_truncation_eq]
      _ = ∑' T : ExposureBoundaryMap,
          (if (ballOf T).truncate r = b.forget then
            μ {M | M.ball (r + 1) = ballOf T} else 0) * colourWeight a b :=
          ENNReal.tsum_mul_right.symm
      _ = ∑' T : ExposureBoundaryMap, ∑' κ : Decoration Colour T,
          (if (⟨T, κ⟩ : BallType Colour).truncate r = b then
            μ {M | M.ball (r + 1) = ballOf T} * colourWeight a ⟨T, κ⟩ else 0) := by
          apply tsum_congr
          intro T
          exact (hsum T).symm
      _ = ∑' b' : BallType Colour,
          if b'.truncate r = b then p (r + 1) b' else 0 := by
          rw [← e.tsum_eq, ENNReal.tsum_sigma']
          apply tsum_congr
          intro b'
          rfl
      _ = ∑' b', {b' : BallType Colour | b'.truncate r = b}.indicator (p (r + 1)) b' := by
          apply tsum_congr
          intro b'
          by_cases h : b'.truncate r = b
          · rw [ite_eq_left h, Set.indicator_of_mem
              (show b' ∈ {b' : BallType Colour | b'.truncate r = b} from h)]
          · rw [ite_eq_right h, Set.indicator_of_notMem
              (show b' ∉ {b' : BallType Colour | b'.truncate r = b} from h)]
  obtain ⟨ν, hνprob, hν⟩ := LocalMap.exists_measure_of_consistent p h0 hc
  exact ⟨ν, hνprob, fun r b => (hν r b).trans rfl⟩

end PercolationLooptrees.Proofs.ExistsIsBernoulliPercolation
