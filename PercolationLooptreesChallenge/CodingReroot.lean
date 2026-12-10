/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.Coding

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory Set

namespace BGW.ContinuumTrees.Coding

theorem circularShift._proof_1 :
  ∀ (r t : @Set.Elem.{0} Real unitInterval),
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval
      (@Int.fract.{0} Real Real.instRing Real.linearOrder Real.instFloorRing
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@Subtype.val.{1} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x) r)
          (@Subtype.val.{1} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x) t))) := by sorry -- construction hole

/-- Circular time shift with its value represented in `[0, 1)`. -/
noncomputable def circularShift :
  @Set.Elem.{0} Real unitInterval → @Set.Elem.{0} Real unitInterval → @Set.Elem.{0} Real unitInterval :=
  fun r t =>
    @Subtype.mk.{1} Real
      (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
      (@Int.fract.{0} Real Real.instRing Real.linearOrder Real.instFloorRing
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@Subtype.val.{1} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x) r)
          (@Subtype.val.{1} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x) t)))
      (BGW.ContinuumTrees.Coding.circularShift._proof_1 r t)

end BGW.ContinuumTrees.Coding
