/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.CompactMeasuredSpace

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory

universe u

namespace BGW.MetricMeasure

/-- A compact metric probability space together with one distinguished point. -/
structure RootedCompactMeasuredSpace where
  /-- The underlying compact metric probability space. -/
  space : CompactMeasuredSpace.{u}
  /-- The distinguished point of the whole carrier, with no support requirement. -/
  root : space

namespace RootedCompactMeasuredSpace

theorem distance._proof_1.{u_1} :
  ∀ (X : BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}),
    @CompactSpace.{u_1} X.space.carrier
      (@UniformSpace.toTopologicalSpace.{u_1} X.space.carrier
        (@PseudoMetricSpace.toUniformSpace.{u_1} X.space.carrier
          (@MetricSpace.toPseudoMetricSpace.{u_1} X.space.carrier X.space.instMetricSpaceCarrier))) := by sorry -- construction hole

theorem distance._proof_2.{u_1} :
  ∀ (X : BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}),
    @BorelSpace.{u_1} X.space.carrier
      (@UniformSpace.toTopologicalSpace.{u_1} X.space.carrier
        (@PseudoMetricSpace.toUniformSpace.{u_1} X.space.carrier
          (@MetricSpace.toPseudoMetricSpace.{u_1} X.space.carrier X.space.instMetricSpaceCarrier)))
      X.space.instMeasurableSpaceCarrier := by sorry -- construction hole

/-- Root distance plus Hausdorff and Lévy–Prokhorov costs, minimized over common realizations. -/
noncomputable def distance :
  BGW.MetricMeasure.RootedCompactMeasuredSpace.{u} → BGW.MetricMeasure.RootedCompactMeasuredSpace.{u} → Real :=
  fun X Y =>
    @BGW.MetricMeasure.rootedGHPDistance.{u} X.space.carrier Y.space.carrier X.space.instMetricSpaceCarrier
      X.space.measurable Y.space.instMetricSpaceCarrier Y.space.measurable
      (BGW.MetricMeasure.RootedCompactMeasuredSpace.distance._proof_1.{u} X)
      (BGW.MetricMeasure.RootedCompactMeasuredSpace.distance._proof_2.{u} X)
      (BGW.MetricMeasure.RootedCompactMeasuredSpace.distance._proof_1.{u} Y)
      (BGW.MetricMeasure.RootedCompactMeasuredSpace.distance._proof_2.{u} Y)
      (@MeasureTheory.ProbabilityMeasure.toMeasure.{u} X.space.carrier X.space.measurable X.space.law)
      (@MeasureTheory.ProbabilityMeasure.toMeasure.{u} Y.space.carrier Y.space.measurable Y.space.law) X.root Y.root

end RootedCompactMeasuredSpace

end BGW.MetricMeasure
