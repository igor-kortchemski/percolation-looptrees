module

public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.Shared.LocalMeasurability
public import PercolationLooptrees.Proofs.Shared.RealizationMeasurable

/-!
# Measurability of the combined hull event via the canonical realization
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.MeasurableSetHullEvent

open PercolationLooptrees

/-- The combined nice, fixed-white-hull, fixed-black-perimeter event is measurable. -/
theorem main (h : ExposureBoundaryMap) (m : ℕ∞) :
    MeasurableSet {M : LocalMap Colour | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = m} :=
  LocalMeasurability.measurableSet_hullEvent_of
    LocalMap.measurable_canonicalRealization
    (fun M => M.canonicalRealization_isRealization)
    (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY) h m

end PercolationLooptrees.Proofs.MeasurableSetHullEvent
