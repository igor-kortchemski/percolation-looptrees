/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.ScoopLawAuxBase
public import PercolationLooptreesChallenge.ScoopAuxSplitGraph
public import PercolationLooptreesChallenge.Distance

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

public section

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff

open BGW.PlaneTree BGW.Looptrees

open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-- The graph metric on exterior vertices of a raw map. -/
abbrev RawBoundaryMap.exteriorMetricSpace {m : ℕ} (R : RawBoundaryMap m) :
    MetricSpace R.ExteriorVertex :=
  R.scoopGraph_connected.metricSpace

theorem rawScoopGH._proof_1 :
  ∀ {m : Nat} (R : BGW.RandomMaps.RawBoundaryMap m),
    @CompactSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
      (@UniformSpace.toTopologicalSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
        (@PseudoMetricSpace.toUniformSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
          (@MetricSpace.toPseudoMetricSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
            (@BGW.RandomMaps.RawBoundaryMap.exteriorMetricSpace m R)))) := by sorry -- construction hole

theorem rawScoopGH._proof_2 :
  ∀ {m : Nat} (R : BGW.RandomMaps.RawBoundaryMap m), Nonempty.{1} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R) := by sorry -- construction hole

/-- The GH class of a raw map's simplified external metric space. -/
@[expose] def rawScoopGH :
  {m : Nat} → BGW.RandomMaps.RawBoundaryMap m → GromovHausdorff.GHSpace :=
  fun {m} R =>
    @GromovHausdorff.toGHSpace.{0} (@BGW.RandomMaps.RawBoundaryMap.ExteriorVertex m R)
      (@BGW.RandomMaps.RawBoundaryMap.exteriorMetricSpace m R) (@BGW.RandomMaps.rawScoopGH._proof_1 m R)
      (@BGW.RandomMaps.rawScoopGH._proof_2 m R)

/-- Rooted-isomorphic raw maps have the same external GH class. -/
theorem rawScoopGH_eq_of_iso {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : rawScoopGH R = rawScoopGH S := by sorry -- construction hole

/-- The GH class of a quotient boundary map's simplified external space. -/
@[expose] def boundaryScoopGH {m : ℕ} : BoundaryMap m → GHSpace :=
  BoundaryMap.elim rawScoopGH fun _ _ => rawScoopGH_eq_of_iso

theorem scoopGH._proof_1 :
  @CompactSpace.{0} PUnit.{1}
    (@UniformSpace.toTopologicalSpace.{0} PUnit.{1}
      (@PseudoMetricSpace.toUniformSpace.{0} PUnit.{1}
        (@MetricSpace.toPseudoMetricSpace.{0} PUnit.{1} instMetricSpacePUnit.{0}))) := by sorry -- construction hole

/-- The scoop GH class of a map of [KortchemskiRichier2020]; `†` is the one-point space. -/
@[expose] def scoopGH : OptionalBoundaryMap → GHSpace
  | none => @toGHSpace PUnit.{1} _ scoopGH._proof_1 _
  | some M => boundaryScoopGH M.2

end BGW.RandomMaps

end
