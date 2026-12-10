module

public import PercolationLooptrees.Proofs.Shared.Reversal
public import PercolationLooptrees.Proofs.Shared.ReversalColour
public import PercolationLooptrees.Proofs.Shared.LocalSpaceExtension

/-!
# Helpers for `PercolationLooptrees.IsUIPT.reverse_invariant`
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter MeasureTheory Topology
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

namespace Proofs.IsUIPTReverseInvariant

private lemma measurable_reverse_of (hrev : ∀ (M : LocalMap Unit) (r : ℕ),
    M.reverse.ball r = BallType.revBall r (M.ball (r + 1))) :
    Measurable (LocalMap.reverse (α := Unit)) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (LocalMap.reverse (α := Unit))
    (MeasurableSpace.comap (fun M : LocalMap Unit => M.ball)
      (inferInstance : MeasurableSpace (ℕ → BallType Unit))) ≤
    (inferInstance : MeasurableSpace (LocalMap Unit))
  rw [MeasurableSpace.comap_comp]
  have hball : Measurable (fun M : LocalMap Unit => M.reverse.ball) := by
    rw [measurable_pi_iff]
    intro r
    have heval : Measurable (fun M : LocalMap Unit => M.ball (r + 1)) :=
      (measurable_pi_apply (r + 1)).comp (Measurable.of_comap_le le_rfl)
    have heq : (fun M : LocalMap Unit => M.reverse.ball r) =
        fun M => BallType.revBall r (M.ball (r + 1)) := by
      funext M
      exact hrev M r
    rw [heq]
    exact (measurable_of_countable (BallType.revBall r)).comp heval
  exact hball.comap_le

private lemma measurable_ball (r : ℕ) : Measurable (fun M : LocalMap Unit => M.ball r) :=
  (measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)

/-- UIPT reversal invariance, conditional on the deterministic ball identity. -/
theorem reverse_invariant_of {μ : Measure (LocalMap Unit)}
    (hμ : IsUIPT μ)
    (hrev : ∀ (M : LocalMap Unit) (r : ℕ),
      M.reverse.ball r = BallType.revBall r (M.ball (r + 1)))
    (S : Set (LocalMap Unit)) (hS : MeasurableSet S) :
    μ (LocalMap.reverse ⁻¹' S) = μ S := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hmeas : Measurable (LocalMap.reverse (α := Unit)) := measurable_reverse_of hrev
  have hcyl (r : ℕ) (b : BallType Unit) :
      (μ.map LocalMap.reverse) {M | M.ball r = b} = μ {M | M.ball r = b} := by
    change (μ.map LocalMap.reverse) ((fun M : LocalMap Unit => M.ball r) ⁻¹' {b}) = _
    rw [Measure.map_apply hmeas ((measurable_ball r) (measurableSet_singleton b))]
    have hmapset : LocalMap.reverse ⁻¹' ((fun M : LocalMap Unit => M.ball r) ⁻¹' {b}) =
        {M : LocalMap Unit | M.ball (r + 1) ∈ BallType.revBall r ⁻¹' {b}} := by
      ext M
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [hrev M r]
    rw [hmapset]
    let A : Set (BallType Unit) := BallType.revBall r ⁻¹' {b}
    have hseq (N : ℕ) :
        uniformTriangulation N {T | (ballOf T).truncate (r + 1) ∈ A} =
          uniformTriangulation N {T | (ballOf T).truncate r = b} := by
      calc
        _ = uniformTriangulation N (ExposureBoundaryMap.reverse ⁻¹'
            {T | (ballOf T).truncate r = b}) := by
          congr 1
          ext T
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, Set.mem_singleton_iff]
          rw [ballOf_reverse_truncate T r]
        _ = _ := uniformTriangulation_reverse_preimage N _
    have ht₁ := hμ.tendsto_ball_mem (r + 1) A
    have ht₂ : Tendsto (fun N : ℕ =>
        uniformTriangulation N {T | (ballOf T).truncate (r + 1) ∈ A}) atTop
        (𝓝 (μ {M | M.ball r = b})) := by
      have ht := hμ.2 r b
      simpa only [hseq] using ht
    exact tendsto_nhds_unique ht₁ ht₂
  have hmap : μ.map LocalMap.reverse = μ := by
    apply LocalMap.measure_ext_of_ball
    exact hcyl
  have h := congrArg (fun ν : Measure (LocalMap Unit) => ν S) hmap
  rw [Measure.map_apply hmeas hS] at h
  exact h

/-- UIPT reversal invariance when every local map has a realization. -/
theorem reverse_invariant_of_realizations
    {μ : Measure (LocalMap Unit)} (hμ : IsUIPT μ)
    (hR1 : ∀ M : LocalMap Unit, ∃ X : DartMap ℕ Unit, X.IsRealization M)
    (S : Set (LocalMap Unit)) (hS : MeasurableSet S) : μ (LocalMap.reverse ⁻¹' S) = μ S := by
  exact reverse_invariant_of hμ (fun M r => LocalMap.reverse_ball_of (hR1 M) r) S hS

end Proofs.IsUIPTReverseInvariant

end PercolationLooptrees
