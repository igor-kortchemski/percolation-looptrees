/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.VervaatBridge
public import PercolationLooptreesChallenge.RootedScaling
public import PercolationLooptreesChallenge.RootedUnderlyingGH

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

open scoped BigOperators ENNReal Topology

open BGW.MetricMeasure

namespace BGW.Combinatorics.Dissection

/-- The Borel measurable-space structure on GH classes, kept local to this development. -/
noncomputable def ghMeasurableSpace : MeasurableSpace GromovHausdorff.GHSpace :=
  borel GromovHausdorff.GHSpace
attribute [instance_reducible, local instance] ghMeasurableSpace

theorem leafConditionedTreeScale._proof_1 :
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).AtLeastTwo := by sorry -- construction hole

theorem scaledCrtGHLaw._proof_2 :
  ∀ (c : Real),
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c →
      @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder))
        (@OfNat.ofNat.{0} Real (nat_lit 0)
          (@Zero.toOfNat0.{0} Real
            (@MulZeroClass.toZero.{0} Real
              (@MulZeroOneClass.toMulZeroClass.{0} Real
                (@MonoidWithZero.toMulZeroOneClass.{0} Real
                  (@GroupWithZero.toMonoidWithZero.{0} Real
                    (@DivisionSemiring.toGroupWithZero.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))))))
        (@HDiv.hDiv.{0, 0, 0} Real Real Real
          (@instHDiv.{0} Real
            (@DivInvMonoid.toDiv.{0} Real
              (@GroupWithZero.toDivInvMonoid.{0} Real
                (@DivisionSemiring.toGroupWithZero.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))
          c
          (@OfNat.ofNat.{0} Real (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
              BGW.Combinatorics.Dissection.leafConditionedTreeScale._proof_1))) := by sorry -- construction hole

/-- The GH law of `c · T_e`, encoded as the `c / 2` scaling of the library's `T_{2e}` law. -/
noncomputable def scaledCrtGHLaw :
  (c : Real) →
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c →
      @MeasureTheory.ProbabilityMeasure.{0} GromovHausdorff.GHSpace BGW.Combinatorics.Dissection.ghMeasurableSpace :=
  fun c hc =>
    @MeasureTheory.ProbabilityMeasure.map.{1, 0} BGW.MetricMeasure.RootedMeasuredGHSpace.{0} GromovHausdorff.GHSpace
      BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0} BGW.Combinatorics.Dissection.ghMeasurableSpace
      (@MeasureTheory.ProbabilityMeasure.map.{1, 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{0}
        BGW.MetricMeasure.RootedMeasuredGHSpace.{0} BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0}
        BGW.MetricMeasure.RootedMeasuredGHSpace.instMeasurableSpace.{0} BGW.ContinuumTrees.VervaatBridge.treeLaw
        (BGW.MetricMeasure.RootedMeasuredGHSpace.scale.{0}
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) c
            (@OfNat.ofNat.{0} Real (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                BGW.Combinatorics.Dissection.leafConditionedTreeScale._proof_1)))
          (BGW.Combinatorics.Dissection.scaledCrtGHLaw._proof_2 c hc)))
      BGW.ContinuumTrees.Coding.forgetToGH.{0}

end BGW.Combinatorics.Dissection
