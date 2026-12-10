/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.Decode

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory Metric Set

open scoped ENNReal NNReal

universe u

namespace BGW.MetricMeasure.ScaledMetric

variable (c : Set.Ioi (0 : ℝ)) {X : Type u}

/-- View a point in the carrier whose distances are scaled by `c`. -/
def toScaled (x : X) : ScaledMetric c X := x

instance [MeasurableSpace X] : MeasurableSpace (ScaledMetric c X) :=
  inferInstanceAs (MeasurableSpace X)

end BGW.MetricMeasure.ScaledMetric
