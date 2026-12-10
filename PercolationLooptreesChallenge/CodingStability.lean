/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.CodingMeasure
public import PercolationLooptreesChallenge.RootedMeasuredGHSpace

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory Metric Set

open BGW.MetricMeasure

namespace BGW.ContinuumTrees.Coding

/-- The rooted measured isometry class of the coded tree. -/
noncomputable def rootedMeasuredGHSpace (g : C(unitInterval, ℝ)) : RootedMeasuredGHSpace :=
  toRootedMeasuredGHSpace (rootedCompactMeasuredSpace g)

end BGW.ContinuumTrees.Coding
