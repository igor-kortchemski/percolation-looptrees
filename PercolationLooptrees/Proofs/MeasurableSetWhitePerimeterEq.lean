module

public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.Shared.LocalMeasurability
public import PercolationLooptrees.Proofs.Shared.RealizationMeasurable

/-!
# Measurability of white-perimeter level sets via the canonical realization
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.MeasurableSetWhitePerimeterEq

open PercolationLooptrees

/-- Every level set of the white perimeter is measurable. -/
theorem main (n : ℕ∞) : MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n} :=
  LocalMeasurability.measurableSet_whitePerimeter_eq_of
    LocalMap.measurable_canonicalRealization
    (fun M => M.canonicalRealization_isRealization)
    (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY) n

end PercolationLooptrees.Proofs.MeasurableSetWhitePerimeterEq
