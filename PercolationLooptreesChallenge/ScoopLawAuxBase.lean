/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.ScoopAuxSplitFill

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open BGW.PlaneTree BGW.Looptrees

open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-- Boundary maps of [KortchemskiRichier2020], extended by the perimeter-zero vertex map
`† = none`. -/
abbrev OptionalBoundaryMap : Type := Option (Σ m, BoundaryMap m)

/-- Rooted triangulations with simple boundary of perimeter `p` and `j` inner vertices. -/
abbrev SimpleBoundaryTriangulation (j p : ℕ) : Type :=
  {F : SimpleFilling p // F.1.2.IsTriangulation ∧ F.1.2.innerVertexCount = j}

end BGW.RandomMaps

end
