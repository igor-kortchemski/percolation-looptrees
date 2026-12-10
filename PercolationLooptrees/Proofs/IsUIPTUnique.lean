module

public import PercolationLooptrees.Proofs.Shared.LocalSpace

/-!
# Helpers for `PercolationLooptrees.IsUIPT.unique`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PercolationLooptrees

/-- Uniqueness of a probability law with prescribed finite-dimensional UIPT ball limits. -/
theorem IsUIPT.unique_aux {μ μ' : Measure (LocalMap Unit)} (hμ : IsUIPT μ) (hμ' : IsUIPT μ') :
    μ = μ' := by
  let _ : IsProbabilityMeasure μ := hμ.1
  apply LocalMap.measure_ext_of_ball
  intro r b
  exact tendsto_nhds_unique (hμ.2 r b) (hμ'.2 r b)

end PercolationLooptrees
