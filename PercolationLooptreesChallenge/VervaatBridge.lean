/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.Vervaat
public import PercolationLooptreesChallenge.BrownianBridge
public import PercolationLooptreesChallenge.CodingStability

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory ProbabilityTheory BGW.MetricMeasure

open scoped NNReal

namespace BGW.ContinuumTrees.VervaatBridge

theorem path._proof_1 :
  ∀ (ω : NNReal → Real),
    @Eq.{1} Real
      (@DFunLike.coe.{1, 1, 1}
        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@Set.Elem.{0} Real unitInterval) (fun x => Real)
        (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (BGW.ContinuumTrees.BrownianBridge.path ω)
        (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
          (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
            (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass))))
      (@DFunLike.coe.{1, 1, 1}
        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@Set.Elem.{0} Real unitInterval) (fun x => Real)
        (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (BGW.ContinuumTrees.BrownianBridge.path ω)
        (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
          (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
            (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))) := by sorry -- construction hole

/-- The deterministic Vervaat transform of the anchored Brownian bridge path. -/
noncomputable def path :
  (NNReal → Real) →
    @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) :=
  fun ω =>
    BGW.ContinuumTrees.Vervaat.vervaat
      (@Subtype.mk.{1}
        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (fun g =>
          @Eq.{1} Real
            (@DFunLike.coe.{1, 1, 1}
              (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                (@instTopologicalSpaceSubtype.{0} Real
                  (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
              (@Set.Elem.{0} Real unitInterval) (fun x => Real)
              (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                (@instTopologicalSpaceSubtype.{0} Real
                  (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
              g
              (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
                (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
                  (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass))))
            (@DFunLike.coe.{1, 1, 1}
              (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                (@instTopologicalSpaceSubtype.{0} Real
                  (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
              (@Set.Elem.{0} Real unitInterval) (fun x => Real)
              (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                (@instTopologicalSpaceSubtype.{0} Real
                  (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
              g
              (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
                (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
                  (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))))
        (BGW.ContinuumTrees.BrownianBridge.path ω) (BGW.ContinuumTrees.VervaatBridge.path._proof_1 ω))

theorem tree._proof_1 :
  @ContinuousConstSMul.{0, 0} Real Real
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@instSMulOfMul.{0} Real Real.instMul) := by sorry -- construction hole

theorem tree._proof_2 :
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).AtLeastTwo := by sorry -- construction hole

/-- The rooted measured isometry class coded by twice the constructed Vervaat path. -/
noncomputable def tree :
  (NNReal → Real) → BGW.MetricMeasure.RootedMeasuredGHSpace.{0} :=
  fun ω =>
    BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace
      (@HSMul.hSMul.{0, 0, 0} Real
        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@instHSMul.{0, 0} Real
          (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
            (@instTopologicalSpaceSubtype.{0} Real
              (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@ContinuousMap.instSMul.{0, 0, 0} (@Set.Elem.{0} Real unitInterval)
            (@instTopologicalSpaceSubtype.{0} Real
              (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
            Real Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@instSMulOfMul.{0} Real Real.instMul) BGW.ContinuumTrees.VervaatBridge.tree._proof_1))
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast BGW.ContinuumTrees.VervaatBridge.tree._proof_2))
        (BGW.ContinuumTrees.VervaatBridge.path ω))

theorem treeLaw._proof_1 :
  @MeasureTheory.IsProbabilityMeasure.{1} BGW.MetricMeasure.RootedMeasuredGHSpace.{0}
    BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0}
    (@MeasureTheory.Measure.map.{0, 1} (NNReal → Real) BGW.MetricMeasure.RootedMeasuredGHSpace.{0}
      (@MeasurableSpace.pi.{0, 0} NNReal (fun a => Real) fun a => Real.measurableSpace)
      BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0} BGW.ContinuumTrees.VervaatBridge.tree
      ProbabilityTheory.gaussianLimit) := by sorry -- construction hole

/-- The genuine probability law of the rooted measured tree coded by `2 • path`. -/
noncomputable def treeLaw :
  @MeasureTheory.ProbabilityMeasure.{1} BGW.MetricMeasure.RootedMeasuredGHSpace.{0}
    BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0} :=
  @Subtype.mk.{2}
    (@MeasureTheory.Measure.{1} BGW.MetricMeasure.RootedMeasuredGHSpace.{0}
      BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0})
    (fun μ =>
      @MeasureTheory.IsProbabilityMeasure.{1} BGW.MetricMeasure.RootedMeasuredGHSpace.{0}
        BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0} μ)
    (@MeasureTheory.Measure.map.{0, 1} (NNReal → Real) BGW.MetricMeasure.RootedMeasuredGHSpace.{0}
      (@MeasurableSpace.pi.{0, 0} NNReal (fun a => Real) fun a => Real.measurableSpace)
      BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0} BGW.ContinuumTrees.VervaatBridge.tree
      ProbabilityTheory.gaussianLimit)
    BGW.ContinuumTrees.VervaatBridge.treeLaw._proof_1

end BGW.ContinuumTrees.VervaatBridge
