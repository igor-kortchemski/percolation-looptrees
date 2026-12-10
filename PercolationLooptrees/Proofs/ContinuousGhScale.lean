module

public import PercolationLooptrees.Defs.ScalingLimits
public import BGW.Looptrees.BrownianLooptreeAuxScaling

/-!
# Helpers for `PercolationLooptrees.continuous_ghScale`
-/

@[expose] public section

noncomputable section

open GromovHausdorff Topology

namespace PercolationLooptrees.Proofs.ContinuousGhScale

/-- The extension of positive GH scaling by a constant map is continuous at every real scale. -/
theorem continuous_ghScale_aux (c : ℝ) : Continuous (PercolationLooptrees.ghScale c) := by
  by_cases hc : 0 < c
  · apply (show LipschitzWith ⟨c, hc.le⟩ (PercolationLooptrees.ghScale c) from
      LipschitzWith.of_dist_le_mul fun X Y => ?_).continuous
    simp only [PercolationLooptrees.ghScale, hc, ↓reduceDIte]
    change ghDist (BGW.MetricMeasure.ScaledMetric ⟨c, hc⟩ X.Rep)
      (BGW.MetricMeasure.ScaledMetric ⟨c, hc⟩ Y.Rep) ≤ c * dist X Y
    rw [dist_ghDist X Y]
    exact BGW.Looptrees.BrownianLooptreeGluing.ghDist_scaled_le ⟨c, hc⟩
  · have h : PercolationLooptrees.ghScale c = fun _ : GHSpace => toGHSpace PUnit.{1} := by
      funext X
      simp [PercolationLooptrees.ghScale, hc]
    rw [h]
    exact continuous_const

end PercolationLooptrees.Proofs.ContinuousGhScale
