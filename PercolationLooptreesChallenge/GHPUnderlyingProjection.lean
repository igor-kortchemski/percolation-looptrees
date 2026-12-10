/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.RootedMeasuredGHSpace

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory GromovHausdorff

universe u

namespace BGW.MetricMeasure.MeasuredGHSpace

theorem underlyingGH._proof_1.{u_1} :
  ∀ (a b : BGW.MetricMeasure.CompactMeasuredSpace.{u_1}),
    @HasEquiv.Equiv.{u_1 + 2, 0} BGW.MetricMeasure.CompactMeasuredSpace.{u_1}
        (@instHasEquivOfSetoid.{u_1 + 2} BGW.MetricMeasure.CompactMeasuredSpace.{u_1}
          BGW.MetricMeasure.CompactMeasuredSpace.measuredIsometrySetoid.{u_1})
        a b →
      @Eq.{1} GromovHausdorff.GHSpace
        (@GromovHausdorff.toGHSpace.{u_1} a.carrier a.instMetricSpaceCarrier
          (BGW.MetricMeasure.CompactMeasuredSpace.instCompactSpaceCarrier.{u_1} a)
          (BGW.MetricMeasure.CompactMeasuredSpace.instNonemptyCarrier.{u_1} a))
        (@GromovHausdorff.toGHSpace.{u_1} b.carrier b.instMetricSpaceCarrier
          (BGW.MetricMeasure.CompactMeasuredSpace.instCompactSpaceCarrier.{u_1} b)
          (BGW.MetricMeasure.CompactMeasuredSpace.instNonemptyCarrier.{u_1} b)) := by sorry -- construction hole

/-- Forget the measure while retaining the entire underlying compact space. -/
noncomputable def underlyingGH :
  BGW.MetricMeasure.MeasuredGHSpace.{u} → GromovHausdorff.GHSpace :=
  @Quotient.lift.{u + 2, 1} BGW.MetricMeasure.CompactMeasuredSpace.{u} GromovHausdorff.GHSpace
    BGW.MetricMeasure.CompactMeasuredSpace.measuredIsometrySetoid.{u}
    (fun X =>
      @GromovHausdorff.toGHSpace.{u} X.carrier X.instMetricSpaceCarrier
        (BGW.MetricMeasure.CompactMeasuredSpace.instCompactSpaceCarrier.{u} X)
        (BGW.MetricMeasure.CompactMeasuredSpace.instNonemptyCarrier.{u} X))
    BGW.MetricMeasure.MeasuredGHSpace.underlyingGH._proof_1.{u}

end BGW.MetricMeasure.MeasuredGHSpace
