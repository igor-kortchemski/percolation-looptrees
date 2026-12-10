/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.BrownianMotion

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace BGW.ContinuumTrees.BrownianBridge

/-- A unit-interval time viewed as a nonnegative real Brownian time. -/
def time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩

theorem path._proof_1 :
  ∀ (ω : NNReal → Real),
    @Continuous.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      fun t =>
      @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
          (ProbabilityTheory.brownian (BGW.ContinuumTrees.BrownianBridge.time t) ω)
          (ProbabilityTheory.brownian (@OfNat.ofNat.{0} NNReal (nat_lit 0) (@Zero.toOfNat0.{0} NNReal NNReal.instZero))
            ω))
        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
          (@Subtype.val.{1} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x) t)
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
            (ProbabilityTheory.brownian (@OfNat.ofNat.{0} NNReal (nat_lit 1) (@One.toOfNat1.{0} NNReal NNReal.instOne)) ω)
            (ProbabilityTheory.brownian (@OfNat.ofNat.{0} NNReal (nat_lit 0) (@Zero.toOfNat0.{0} NNReal NNReal.instZero))
              ω))) := by sorry -- construction hole

/-- The anchored continuous path obtained from the constructed Brownian motion. -/
noncomputable def path :
  (NNReal → Real) →
    @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) :=
  fun ω =>
    @ContinuousMap.mk.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (fun t =>
        @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
            (ProbabilityTheory.brownian (BGW.ContinuumTrees.BrownianBridge.time t) ω)
            (ProbabilityTheory.brownian (@OfNat.ofNat.{0} NNReal (nat_lit 0) (@Zero.toOfNat0.{0} NNReal NNReal.instZero))
              ω))
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
            (@Subtype.val.{1} Real
              (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x) t)
            (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
              (ProbabilityTheory.brownian (@OfNat.ofNat.{0} NNReal (nat_lit 1) (@One.toOfNat1.{0} NNReal NNReal.instOne))
                ω)
              (ProbabilityTheory.brownian
                (@OfNat.ofNat.{0} NNReal (nat_lit 0) (@Zero.toOfNat0.{0} NNReal NNReal.instZero)) ω))))
      (BGW.ContinuumTrees.BrownianBridge.path._proof_1 ω)

end BGW.ContinuumTrees.BrownianBridge
