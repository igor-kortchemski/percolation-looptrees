module

public import PercolationLooptrees.Proofs.Shared.LocalSpace
public import PercolationLooptrees.Proofs.Shared.Measurability
public import PercolationLooptrees.Proofs.Shared.Realization

/-!
# Measurability of the canonical realization

Every dart coordinate of `LocalMap.canonicalRealization` is determined by one sufficiently large
ball.  Since ball types carry the discrete σ-algebra, this gives measurability without any
countability assumption on the decoration type.
-/

@[expose] public section

noncomputable section

open BGW.RandomMaps

namespace PercolationLooptrees.Proofs.RealizationMeasurable

open PercolationLooptrees

private theorem measurable_of_ball_congr {α β : Type} [Inhabited α] [MeasurableSpace β]
    {f : LocalMap α → β} (r : ℕ) (h : ∀ M N, M.ball r = N.ball r → f M = f N) : Measurable f := by
  classical
  let g : BallType α → β := fun b =>
    if hb : ∃ M : LocalMap α, M.ball r = b then f hb.choose else f default
  have hfg : f = fun M => g (M.ball r) := by
    funext M
    have hb : ∃ N : LocalMap α, N.ball r = M.ball r := ⟨M, rfl⟩
    rw [show g (M.ball r) = f hb.choose from dite_eq_left hb]
    exact h M hb.choose hb.choose_spec.symm
  rw [hfg]
  change Measurable (g ∘ fun M : LocalMap α => M.ball r)
  exact (Measurable.of_discrete (f := g)).comp
    ((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl))

private theorem lower_balls_congr {α : Type} [Inhabited α] {M N : LocalMap α} {r : ℕ}
    (h : M.ball r = N.ball r) : ∀ s ≤ r, M.ball s = N.ball s := by
  intro s hs
  rw [M.ball_eq_truncChain hs, N.ball_eq_truncChain hs, h]

/-- The canonical choice of realization is measurable for the coordinate σ-algebra on dart maps. -/
public theorem _root_.PercolationLooptrees.LocalMap.measurable_canonicalRealization
    {α : Type} [Inhabited α] [MeasurableSpace α] :
    Measurable (LocalMap.canonicalRealization : LocalMap α → DartMap ℕ α) := by
  refine Proofs.Measurability.measurable_dartMap ?_ ?_ ?_ ?_ ?_
  · intro d
    apply measurableSet_setOfPred.mpr
    apply measurable_of_ball_congr ((Nat.unpair d).1 + 2)
    intro M N h
    exact propext (M.canonicalRealization_dart_congr d (lower_balls_congr h)).1
  · intro d
    apply measurable_of_ball_congr ((Nat.unpair d).1 + 2)
    intro M N h
    exact (M.canonicalRealization_dart_congr d (lower_balls_congr h)).2.1
  · intro d
    apply measurable_of_ball_congr ((Nat.unpair d).1 + 2)
    intro M N h
    exact (M.canonicalRealization_dart_congr d (lower_balls_congr h)).2.2.1
  · intro d
    apply measurable_of_ball_congr ((Nat.unpair d).1 + 2)
    intro M N h
    exact (M.canonicalRealization_dart_congr d (lower_balls_congr h)).2.2.2
  · intro d
    apply measurableSet_setOfPred.mpr
    apply measurable_of_ball_congr 1
    intro M N h
    exact congrArg (fun root => root = some d)
      (M.canonicalRealization_root_congr (lower_balls_congr h))

end PercolationLooptrees.Proofs.RealizationMeasurable
