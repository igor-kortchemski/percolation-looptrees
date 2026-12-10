module

public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.Shared.LocalMeasurability
public import PercolationLooptrees.Proofs.Shared.RealizationMeasurable

/-!
# Measurability of niceness via the canonical realization
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees.Proofs.MeasurableSetIsNice

open PercolationLooptrees

/-- Niceness is measurable on local maps. -/
theorem main : MeasurableSet {M : LocalMap Colour | M.IsNice} :=
  LocalMeasurability.measurableSet_isNice_of
    LocalMap.measurable_canonicalRealization
    (fun M => M.canonicalRealization_isRealization)
    (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY)

end PercolationLooptrees.Proofs.MeasurableSetIsNice
