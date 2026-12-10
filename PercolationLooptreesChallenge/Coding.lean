/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.StableLooptree

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open Set

namespace BGW.ContinuumTrees.Coding

/-- The minimum of the coding function on the unordered closed interval between two times. -/
noncomputable def intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)

theorem codingDist._proof_1 :
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).AtLeastTwo := by sorry -- construction hole

/-- The real-valued pseudodistance coded by `g`. -/
noncomputable def codingDist :
  @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) →
    @Set.Elem.{0} Real unitInterval → @Set.Elem.{0} Real unitInterval → Real :=
  fun g s t =>
    @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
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
          g s)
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
          g t))
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast BGW.ContinuumTrees.Coding.codingDist._proof_1))
        (BGW.ContinuumTrees.Coding.intervalMin g s t))

@[simp] theorem codingDist_self (g : C(unitInterval, ℝ)) (s : unitInterval) :
    codingDist g s s = 0 := by sorry -- construction hole

theorem codingDist_comm (g : C(unitInterval, ℝ)) (s t : unitInterval) :
    codingDist g s t = codingDist g t s := by sorry -- construction hole

theorem codingDist_triangle (g : C(unitInterval, ℝ)) (s t u : unitInterval) :
    codingDist g s u ≤ codingDist g s t + codingDist g t u := by sorry -- construction hole

end BGW.ContinuumTrees.Coding
