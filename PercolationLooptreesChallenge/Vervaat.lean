/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.CodingReroot

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory Set

namespace BGW.ContinuumTrees.Vervaat

/-- The set of global minimizers has a least element, with both endpoint times included. -/
theorem exists_firstMinimum (g : C(unitInterval, ℝ)) :
    ∃ r, IsLeast {t : unitInterval | g t = Coding.intervalMin g 0 1} r := by sorry -- construction hole

/-- The first global minimizer, defined on all continuous real paths. -/
noncomputable def firstMinimum (g : C(unitInterval, ℝ)) : unitInterval :=
  (exists_firstMinimum g).choose

theorem rotate._proof_1 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))),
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
              (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))) →
      ∀ (r : @Set.Elem.{0} Real unitInterval),
        @Continuous.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          fun t =>
          @DFunLike.coe.{1, 1, 1}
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
            g (BGW.ContinuumTrees.Coding.circularShift r t) := by sorry -- construction hole

/-- Circular rotation of a continuous loop; the loop condition removes the jump of `fract`. -/
noncomputable def rotate :
  (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))) →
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
              (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))) →
      @Set.Elem.{0} Real unitInterval →
        @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) :=
  fun g hloop r =>
    @ContinuousMap.mk.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (fun t =>
        @DFunLike.coe.{1, 1, 1}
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
          g (BGW.ContinuumTrees.Coding.circularShift r t))
      (BGW.ContinuumTrees.Vervaat.rotate._proof_1 g hloop r)

theorem vervaat._proof_1 :
  ∀
    (g :
      @Subtype.{1}
        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        fun g =>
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
                (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass))))),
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
        (@Subtype.val.{1}
          (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
            (@instTopologicalSpaceSubtype.{0} Real
              (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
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
          g)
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
        (@Subtype.val.{1}
          (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
            (@instTopologicalSpaceSubtype.{0} Real
              (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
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
          g)
        (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
          (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
            (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))) := by sorry -- construction hole

theorem vervaat._proof_2 :
  ∀
    (g :
      @Subtype.{1}
        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
          (@instTopologicalSpaceSubtype.{0} Real
            (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        fun g =>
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
                (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass))))),
    @Continuous.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@HSub.hSub.{0, 0, 0} (@Set.Elem.{0} Real unitInterval → Real) (@Set.Elem.{0} Real unitInterval → Real)
        (@Set.Elem.{0} Real unitInterval → Real)
        (@instHSub.{0} (@Set.Elem.{0} Real unitInterval → Real)
          (@Pi.instSub.{0, 0} (@Set.Elem.{0} Real unitInterval) (fun a => Real) fun i => Real.instSub))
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
          (BGW.ContinuumTrees.Vervaat.rotate
            (@Subtype.val.{1}
              (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                (@instTopologicalSpaceSubtype.{0} Real
                  (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
              (fun g =>
                @Eq.{1} Real
                  (@DFunLike.coe.{1, 1, 1}
                    (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                      (@instTopologicalSpaceSubtype.{0} Real
                        (fun x =>
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                    (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                      (@instTopologicalSpaceSubtype.{0} Real
                        (fun x =>
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    g
                    (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
                      (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
                        (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder
                          Real.instZeroLEOneClass))))
                  (@DFunLike.coe.{1, 1, 1}
                    (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                      (@instTopologicalSpaceSubtype.{0} Real
                        (fun x =>
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                    (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                      (@instTopologicalSpaceSubtype.{0} Real
                        (fun x =>
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    g
                    (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
                      (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
                        (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder
                          Real.instZeroLEOneClass)))))
              g)
            (BGW.ContinuumTrees.Vervaat.vervaat._proof_1 g)
            (BGW.ContinuumTrees.Vervaat.firstMinimum
              (@Subtype.val.{1}
                (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                  (@instTopologicalSpaceSubtype.{0} Real
                    (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                (fun g =>
                  @Eq.{1} Real
                    (@DFunLike.coe.{1, 1, 1}
                      (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                        (@instTopologicalSpaceSubtype.{0} Real
                          (fun x =>
                            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                      (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                        (@instTopologicalSpaceSubtype.{0} Real
                          (fun x =>
                            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      g
                      (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
                        (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
                          (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder
                            Real.instZeroLEOneClass))))
                    (@DFunLike.coe.{1, 1, 1}
                      (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                        (@instTopologicalSpaceSubtype.{0} Real
                          (fun x =>
                            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                      (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                        (@instTopologicalSpaceSubtype.{0} Real
                          (fun x =>
                            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      g
                      (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
                        (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
                          (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder
                            Real.instZeroLEOneClass)))))
                g))))
        fun t =>
        BGW.ContinuumTrees.Coding.intervalMin
          (@Subtype.val.{1}
            (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
              (@instTopologicalSpaceSubtype.{0} Real
                (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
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
            g)
          (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
            (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
              (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))
          (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
            (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
              (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))) := by sorry -- construction hole

/-- Rotate a continuous loop at its first global minimum and subtract that minimum. -/
noncomputable def vervaat :
  (@Subtype.{1}
      (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      fun g =>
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
              (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass))))) →
    @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) :=
  fun g =>
    @ContinuousMap.mk.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
      (@instTopologicalSpaceSubtype.{0} Real
        (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (fun t =>
        @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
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
            (BGW.ContinuumTrees.Vervaat.rotate
              (@Subtype.val.{1}
                (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                  (@instTopologicalSpaceSubtype.{0} Real
                    (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                (fun g =>
                  @Eq.{1} Real
                    (@DFunLike.coe.{1, 1, 1}
                      (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                        (@instTopologicalSpaceSubtype.{0} Real
                          (fun x =>
                            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                      (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                        (@instTopologicalSpaceSubtype.{0} Real
                          (fun x =>
                            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      g
                      (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
                        (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
                          (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder
                            Real.instZeroLEOneClass))))
                    (@DFunLike.coe.{1, 1, 1}
                      (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                        (@instTopologicalSpaceSubtype.{0} Real
                          (fun x =>
                            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                      (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                        (@instTopologicalSpaceSubtype.{0} Real
                          (fun x =>
                            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      g
                      (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
                        (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
                          (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder
                            Real.instZeroLEOneClass)))))
                g)
              (BGW.ContinuumTrees.Vervaat.vervaat._proof_1 g)
              (BGW.ContinuumTrees.Vervaat.firstMinimum
                (@Subtype.val.{1}
                  (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                    (@instTopologicalSpaceSubtype.{0} Real
                      (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                  (fun g =>
                    @Eq.{1} Real
                      (@DFunLike.coe.{1, 1, 1}
                        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                          (@instTopologicalSpaceSubtype.{0} Real
                            (fun x =>
                              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                        (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                          (@instTopologicalSpaceSubtype.{0} Real
                            (fun x =>
                              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        g
                        (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
                          (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
                            (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder
                              Real.instZeroLEOneClass))))
                      (@DFunLike.coe.{1, 1, 1}
                        (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                          (@instTopologicalSpaceSubtype.{0} Real
                            (fun x =>
                              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                        (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                          (@instTopologicalSpaceSubtype.{0} Real
                            (fun x =>
                              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                        g
                        (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
                          (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
                            (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder
                              Real.instZeroLEOneClass)))))
                  g)))
            t)
          (BGW.ContinuumTrees.Coding.intervalMin
            (@Subtype.val.{1}
              (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                (@instTopologicalSpaceSubtype.{0} Real
                  (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
              (fun g =>
                @Eq.{1} Real
                  (@DFunLike.coe.{1, 1, 1}
                    (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                      (@instTopologicalSpaceSubtype.{0} Real
                        (fun x =>
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                    (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                      (@instTopologicalSpaceSubtype.{0} Real
                        (fun x =>
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    g
                    (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
                      (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
                        (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder
                          Real.instZeroLEOneClass))))
                  (@DFunLike.coe.{1, 1, 1}
                    (@ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                      (@instTopologicalSpaceSubtype.{0} Real
                        (fun x =>
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    (@Set.Elem.{0} Real unitInterval) (fun x => Real)
                    (@ContinuousMap.instFunLike.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
                      (@instTopologicalSpaceSubtype.{0} Real
                        (fun x =>
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
                    g
                    (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
                      (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
                        (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder
                          Real.instZeroLEOneClass)))))
              g)
            (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 0)
              (@Zero.toOfNat0.{0} (@Set.Elem.{0} Real unitInterval)
                (@Set.Icc.instZero.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))
            (@OfNat.ofNat.{0} (@Set.Elem.{0} Real unitInterval) (nat_lit 1)
              (@One.toOfNat1.{0} (@Set.Elem.{0} Real unitInterval)
                (@Set.Icc.instOne.{0} Real Real.instZero Real.instOne Real.instPreorder Real.instZeroLEOneClass)))))
      (BGW.ContinuumTrees.Vervaat.vervaat._proof_2 g)

end BGW.ContinuumTrees.Vervaat
