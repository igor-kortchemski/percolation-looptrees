/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.GHPUnderlyingProjection

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open Filter MeasureTheory GromovHausdorff

open scoped Topology

open BGW.MetricMeasure

universe u

namespace BGW.ContinuumTrees.Coding

/-- Forget root and measure: the GH class of a rooted measured class. -/
noncomputable def forgetToGH : RootedMeasuredGHSpace.{u} → GHSpace :=
  MeasuredGHSpace.underlyingGH ∘ RootedMeasuredGHSpace.forgetRoot

end BGW.ContinuumTrees.Coding
