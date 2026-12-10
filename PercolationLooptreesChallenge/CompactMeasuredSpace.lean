/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.RootedGHP

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory

universe u

namespace BGW.MetricMeasure

/-- A nonempty compact metric space equipped with a Borel probability measure.
Carriers lie in one fixed universe; the type of all represented spaces lies in
the next universe. No full-support assumption is imposed. -/
structure CompactMeasuredSpace where
  /-- The whole underlying space, including points outside the measure support. -/
  carrier : Type u
  /-- The metric structure on the carrier. -/
  metric : MetricSpace carrier
  nonempty : Nonempty carrier
  compact : @CompactSpace carrier metric.toUniformSpace.toTopologicalSpace
  /-- The measurable structure, required below to be the Borel structure. -/
  measurable : MeasurableSpace carrier
  borel : @BorelSpace carrier metric.toUniformSpace.toTopologicalSpace measurable
  /-- The probability measure on the carrier, without a full-support requirement. -/
  law : @ProbabilityMeasure carrier measurable

namespace CompactMeasuredSpace

instance : CoeSort CompactMeasuredSpace.{u} (Type u) := ⟨carrier⟩
instance (X : CompactMeasuredSpace) : MetricSpace X := X.metric
instance instNonemptyCarrier (X : CompactMeasuredSpace) : Nonempty X := by sorry -- construction hole

instance instCompactSpaceCarrier (X : CompactMeasuredSpace) : CompactSpace X := by sorry -- construction hole

instance (X : CompactMeasuredSpace) : MeasurableSpace X := X.measurable
instance (X : CompactMeasuredSpace) : BorelSpace X := X.borel


theorem of._proof_1.{u_1} :
  ∀ (X : Type u_1) [Nonempty.{u_1 + 1} X], Nonempty.{u_1 + 1} X := by sorry -- construction hole

theorem of._proof_2.{u_1} :
  ∀ (X : Type u_1) [inst : MetricSpace.{u_1} X]
    [@CompactSpace.{u_1} X
        (@UniformSpace.toTopologicalSpace.{u_1} X
          (@PseudoMetricSpace.toUniformSpace.{u_1} X (@MetricSpace.toPseudoMetricSpace.{u_1} X inst)))],
    @CompactSpace.{u_1} X
      (@UniformSpace.toTopologicalSpace.{u_1} X
        (@PseudoMetricSpace.toUniformSpace.{u_1} X
          (@MetricSpace.toPseudoMetricSpace.{u_1} X (@inferInstance.{u_1 + 1} (MetricSpace.{u_1} X) inst)))) := by sorry -- construction hole

theorem of._proof_3.{u_1} :
  ∀ (X : Type u_1) [inst : MetricSpace.{u_1} X] [inst_1 : MeasurableSpace.{u_1} X]
    [@BorelSpace.{u_1} X
        (@UniformSpace.toTopologicalSpace.{u_1} X
          (@PseudoMetricSpace.toUniformSpace.{u_1} X (@MetricSpace.toPseudoMetricSpace.{u_1} X inst)))
        inst_1],
    @BorelSpace.{u_1} X
      (@UniformSpace.toTopologicalSpace.{u_1} X
        (@PseudoMetricSpace.toUniformSpace.{u_1} X
          (@MetricSpace.toPseudoMetricSpace.{u_1} X (@inferInstance.{u_1 + 1} (MetricSpace.{u_1} X) inst))))
      (@inferInstance.{u_1 + 1} (MeasurableSpace.{u_1} X) inst_1) := by sorry -- construction hole

/-- Bundle an existing space and its actual probability measure. -/
noncomputable def of :
  (X : Type u) →
    [inst : MetricSpace.{u} X] →
      [Nonempty.{u + 1} X] →
        [@CompactSpace.{u} X
              (@UniformSpace.toTopologicalSpace.{u} X
                (@PseudoMetricSpace.toUniformSpace.{u} X (@MetricSpace.toPseudoMetricSpace.{u} X inst)))] →
          [inst_3 : MeasurableSpace.{u} X] →
            [@BorelSpace.{u} X
                  (@UniformSpace.toTopologicalSpace.{u} X
                    (@PseudoMetricSpace.toUniformSpace.{u} X (@MetricSpace.toPseudoMetricSpace.{u} X inst)))
                  inst_3] →
              @MeasureTheory.ProbabilityMeasure.{u} X inst_3 → BGW.MetricMeasure.CompactMeasuredSpace.{u} :=
  fun X [inst : MetricSpace.{u} X] [inst_1 : Nonempty.{u + 1} X]
      [inst_2 :
        @CompactSpace.{u} X
          (@UniformSpace.toTopologicalSpace.{u} X
            (@PseudoMetricSpace.toUniformSpace.{u} X (@MetricSpace.toPseudoMetricSpace.{u} X inst)))]
      [inst_3 : MeasurableSpace.{u} X]
      [inst_4 :
        @BorelSpace.{u} X
          (@UniformSpace.toTopologicalSpace.{u} X
            (@PseudoMetricSpace.toUniformSpace.{u} X (@MetricSpace.toPseudoMetricSpace.{u} X inst)))
          inst_3]
      μ =>
    BGW.MetricMeasure.CompactMeasuredSpace.mk.{u} X (@inferInstance.{u + 1} (MetricSpace.{u} X) inst)
      (@BGW.MetricMeasure.CompactMeasuredSpace.of._proof_1.{u} X inst_1)
      (@BGW.MetricMeasure.CompactMeasuredSpace.of._proof_2.{u} X inst inst_2)
      (@inferInstance.{u + 1} (MeasurableSpace.{u} X) inst_3)
      (@BGW.MetricMeasure.CompactMeasuredSpace.of._proof_3.{u} X inst inst_3 inst_4) μ

end CompactMeasuredSpace

end BGW.MetricMeasure
