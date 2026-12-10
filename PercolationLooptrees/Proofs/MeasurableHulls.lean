module

public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.Shared.LocalMeasurability
public import PercolationLooptrees.Proofs.Shared.RealizationMeasurable

/-!
# Measurability of the hull pair via the canonical realization
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees.Proofs.MeasurableHulls

open PercolationLooptrees

/-- The uncoloured white and black hulls form a measurable pair. -/
theorem main : Measurable fun M : LocalMap Colour => (M.whiteHull, M.blackHull) :=
  LocalMeasurability.measurable_hulls_of
    LocalMap.measurable_canonicalRealization
    (fun M => M.canonicalRealization_isRealization)
    (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY)

end PercolationLooptrees.Proofs.MeasurableHulls
