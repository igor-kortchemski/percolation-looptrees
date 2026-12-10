/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.CodingQuotient
public import PercolationLooptreesChallenge.RootedCompactMeasuredSpace

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory

namespace BGW.ContinuumTrees.Coding

noncomputable instance (g : C(unitInterval, ℝ)) : MeasurableSpace (Space g) := borel (Space g)

instance instBorelSpaceSpace (g : C(unitInterval, ℝ)) : BorelSpace (Space g) := by sorry -- construction hole

/-- The distinguished point represented by time zero. -/
noncomputable def root (g : C(unitInterval, ℝ)) : Space g := projection g 0

theorem mass._proof_1 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))),
    @MeasureTheory.IsProbabilityMeasure.{0} (BGW.ContinuumTrees.Coding.Space g)
      (BGW.ContinuumTrees.Coding.instMeasurableSpaceSpace g)
      (@MeasureTheory.Measure.map.{0, 0} (@Set.Elem.{0} Real unitInterval) (BGW.ContinuumTrees.Coding.Space g)
        (@MeasureTheory.MeasureSpace.toMeasurableSpace.{0} (@Set.Elem.{0} Real unitInterval)
          unitInterval.instMeasureSpaceElemReal)
        (BGW.ContinuumTrees.Coding.instMeasurableSpaceSpace g) (BGW.ContinuumTrees.Coding.projection g)
        (@MeasureTheory.MeasureSpace.volume.{0} (@Set.Elem.{0} Real unitInterval) unitInterval.instMeasureSpaceElemReal)) := by sorry -- construction hole

/-- The pushforward of Lebesgue probability on the unit interval. -/
noncomputable def mass :
  (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))) →
    @MeasureTheory.ProbabilityMeasure.{0} (BGW.ContinuumTrees.Coding.Space g)
      (BGW.ContinuumTrees.Coding.instMeasurableSpaceSpace g) :=
  fun g =>
    @Subtype.mk.{1}
      (@MeasureTheory.Measure.{0} (BGW.ContinuumTrees.Coding.Space g)
        (BGW.ContinuumTrees.Coding.instMeasurableSpaceSpace g))
      (fun μ =>
        @MeasureTheory.IsProbabilityMeasure.{0} (BGW.ContinuumTrees.Coding.Space g)
          (BGW.ContinuumTrees.Coding.instMeasurableSpaceSpace g) μ)
      (@MeasureTheory.Measure.map.{0, 0} (@Set.Elem.{0} Real unitInterval) (BGW.ContinuumTrees.Coding.Space g)
        (@MeasureTheory.MeasureSpace.toMeasurableSpace.{0} (@Set.Elem.{0} Real unitInterval)
          unitInterval.instMeasureSpaceElemReal)
        (BGW.ContinuumTrees.Coding.instMeasurableSpaceSpace g) (BGW.ContinuumTrees.Coding.projection g)
        (@MeasureTheory.MeasureSpace.volume.{0} (@Set.Elem.{0} Real unitInterval) unitInterval.instMeasureSpaceElemReal))
      (BGW.ContinuumTrees.Coding.mass._proof_1 g)

theorem compactMeasuredSpace._proof_1 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))),
    Nonempty.{1}
      (@SeparationQuotient.{0} (BGW.ContinuumTrees.Coding.Point g)
        (@UniformSpace.toTopologicalSpace.{0} (BGW.ContinuumTrees.Coding.Point g)
          (@PseudoMetricSpace.toUniformSpace.{0} (BGW.ContinuumTrees.Coding.Point g)
            (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint g)))) := by sorry -- construction hole

/-- The coded tree with its natural probability mass measure, on the whole metric carrier. -/
noncomputable def compactMeasuredSpace :
  @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) →
    BGW.MetricMeasure.CompactMeasuredSpace.{0} :=
  fun g =>
    @BGW.MetricMeasure.CompactMeasuredSpace.of.{0} (BGW.ContinuumTrees.Coding.Space g)
      (@SeparationQuotient.instMetricSpace.{0} (BGW.ContinuumTrees.Coding.Point g)
        (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint g))
      (BGW.ContinuumTrees.Coding.compactMeasuredSpace._proof_1 g) (BGW.ContinuumTrees.Coding.instCompactSpaceSpace g)
      (BGW.ContinuumTrees.Coding.instMeasurableSpaceSpace g) (BGW.ContinuumTrees.Coding.instBorelSpaceSpace g)
      (BGW.ContinuumTrees.Coding.mass g)

/-- The coded compact measured tree rooted at the image of time zero. -/
noncomputable def rootedCompactMeasuredSpace (g : C(unitInterval, ℝ)) :
    BGW.MetricMeasure.RootedCompactMeasuredSpace where
  space := compactMeasuredSpace g
  root := root g

end BGW.ContinuumTrees.Coding
