/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.ScoopLawAuxBase

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open BGW.PlaneTree BGW.Looptrees

open scoped ENNReal NNReal

namespace BGW.RandomMaps

/-- The extended carrier of general boundary maps, with a distinguished perimeter-zero
vertex map `none`. This is definitionally `OptionalBoundaryMap`; the exposure weight tests whether
a map is a triangulation. -/
abbrev ExposureBoundaryMap : Type := OptionalBoundaryMap

namespace ExposureBoundaryMap

/-- Perimeter, with the distinguished vertex assigned zero. -/
@[expose] def perimeter : ExposureBoundaryMap → ℕ
  | none => 0
  | some M => M.2.perimeter

/-- The component tree, with the distinguished white singleton for `none`. -/
@[expose] def scoopTree : ExposureBoundaryMap → PlaneTree
  | none => PlaneTree.leaf
  | some M => M.2.scoopSplit.1.1

/-- Exposed vertices are precisely the white vertices of the scoop tree. -/
@[expose] def exposedVertexCount (M : ExposureBoundaryMap) : ℕ :=
  Nat.card (WhiteVertex M.scoopTree)

/-- Total vertices: exposed plus inner vertices; the singleton has one. -/
@[expose] def totalVertexCount : ExposureBoundaryMap → ℕ
  | none => 1
  | some M => M.2.innerVertexCount + exposedVertexCount (some M)

end ExposureBoundaryMap

/-- The explicit discrete measurable-space interface for exposure maps. -/
abbrev exposureDiscreteMeasurableSpace : MeasurableSpace ExposureBoundaryMap := ⊤

namespace ExposureDiscrete

/-- The discrete measurable space on the extended exposure-map carrier. -/
scoped instance exposureMeasurableSpace : MeasurableSpace ExposureBoundaryMap :=
  exposureDiscreteMeasurableSpace

end ExposureDiscrete

open scoped ExposureDiscrete

namespace ExposureBoundaryMap

end ExposureBoundaryMap


end BGW.RandomMaps

end
