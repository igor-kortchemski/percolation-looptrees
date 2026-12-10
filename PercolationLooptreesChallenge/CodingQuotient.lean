/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.Coding
public meta import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section
set_option backward.privateInPublic.warn false
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace BGW.ContinuumTrees.Coding

/-- A fresh carrier for the coding pseudometric, distinct from the usual metric time interval. -/
structure Point (g : C(unitInterval, ℝ)) where
  /-- The time parameter represented by this point of the coding pseudometric. -/
  time : unitInterval

theorem instPseudoMetricSpacePoint._proof_1 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
    (x y : BGW.ContinuumTrees.Coding.Point g),
    @Eq.{1} ENNReal
      (↑(NNReal.mk
          ((fun s t =>
              BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
                (@BGW.ContinuumTrees.Coding.Point.time g t))
            x y)
          (@dist_nonneg'.{1} (BGW.ContinuumTrees.Coding.Point g) x y
            (fun s t =>
              BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
                (@BGW.ContinuumTrees.Coding.Point.time g t))
            (fun s => BGW.ContinuumTrees.Coding.codingDist_self g (@BGW.ContinuumTrees.Coding.Point.time g s))
            (fun s t =>
              BGW.ContinuumTrees.Coding.codingDist_comm g (@BGW.ContinuumTrees.Coding.Point.time g s)
                (@BGW.ContinuumTrees.Coding.Point.time g t))
            fun s t u =>
            BGW.ContinuumTrees.Coding.codingDist_triangle g (@BGW.ContinuumTrees.Coding.Point.time g s)
              (@BGW.ContinuumTrees.Coding.Point.time g t) (@BGW.ContinuumTrees.Coding.Point.time g u))))
      (ENNReal.ofReal
        (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g x)
          (@BGW.ContinuumTrees.Coding.Point.time g y))) := by sorry -- construction hole

theorem instPseudoMetricSpacePoint._proof_2 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))),
    @Eq.{1} (Filter.{0} (Prod.{0, 0} (BGW.ContinuumTrees.Coding.Point g) (BGW.ContinuumTrees.Coding.Point g)))
      (@uniformity.{0} (BGW.ContinuumTrees.Coding.Point g)
        (@UniformSpace.ofDist.{0} (BGW.ContinuumTrees.Coding.Point g)
          (fun s t =>
            BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
              (@BGW.ContinuumTrees.Coding.Point.time g t))
          (fun s => BGW.ContinuumTrees.Coding.codingDist_self g (@BGW.ContinuumTrees.Coding.Point.time g s))
          (fun s t =>
            BGW.ContinuumTrees.Coding.codingDist_comm g (@BGW.ContinuumTrees.Coding.Point.time g s)
              (@BGW.ContinuumTrees.Coding.Point.time g t))
          fun s t u =>
          BGW.ContinuumTrees.Coding.codingDist_triangle g (@BGW.ContinuumTrees.Coding.Point.time g s)
            (@BGW.ContinuumTrees.Coding.Point.time g t) (@BGW.ContinuumTrees.Coding.Point.time g u)))
      (⨅ ε,
        ⨅ (_ : @GT.gt.{0} Real Real.instLT ε (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
          @Filter.principal.{0} (Prod.{0, 0} (BGW.ContinuumTrees.Coding.Point g) (BGW.ContinuumTrees.Coding.Point g))
            (@Set.ofPred.{0} (Prod.{0, 0} (BGW.ContinuumTrees.Coding.Point g) (BGW.ContinuumTrees.Coding.Point g))
              fun p =>
              @LT.lt.{0} Real Real.instLT
                (BGW.ContinuumTrees.Coding.codingDist g
                  (@BGW.ContinuumTrees.Coding.Point.time g
                    (@Prod.fst.{0, 0} (BGW.ContinuumTrees.Coding.Point g) (BGW.ContinuumTrees.Coding.Point g) p))
                  (@BGW.ContinuumTrees.Coding.Point.time g
                    (@Prod.snd.{0, 0} (BGW.ContinuumTrees.Coding.Point g) (BGW.ContinuumTrees.Coding.Point g) p)))
                ε)) := by sorry -- construction hole

theorem instPseudoMetricSpacePoint._proof_3 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))),
    @Eq.{1} (Set.{0} (Set.{0} (BGW.ContinuumTrees.Coding.Point g)))
      (@Filter.sets.{0} (BGW.ContinuumTrees.Coding.Point g)
        (@Bornology.cobounded.{0} (BGW.ContinuumTrees.Coding.Point g)
          (@Bornology.ofDist.{0} (BGW.ContinuumTrees.Coding.Point g)
            (fun s t =>
              BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
                (@BGW.ContinuumTrees.Coding.Point.time g t))
            (fun s t =>
              BGW.ContinuumTrees.Coding.codingDist_comm g (@BGW.ContinuumTrees.Coding.Point.time g s)
                (@BGW.ContinuumTrees.Coding.Point.time g t))
            fun s t u =>
            BGW.ContinuumTrees.Coding.codingDist_triangle g (@BGW.ContinuumTrees.Coding.Point.time g s)
              (@BGW.ContinuumTrees.Coding.Point.time g t) (@BGW.ContinuumTrees.Coding.Point.time g u))))
      (@Set.ofPred.{0} (Set.{0} (BGW.ContinuumTrees.Coding.Point g)) fun s =>
        ∃ C,
          ∀ (x : BGW.ContinuumTrees.Coding.Point g),
            @Membership.mem.{0, 0} (BGW.ContinuumTrees.Coding.Point g) (Set.{0} (BGW.ContinuumTrees.Coding.Point g))
                (@Set.instMembership.{0} (BGW.ContinuumTrees.Coding.Point g))
                (@Compl.compl.{0} (Set.{0} (BGW.ContinuumTrees.Coding.Point g))
                  (@Set.instCompl.{0} (BGW.ContinuumTrees.Coding.Point g)) s)
                x →
              ∀ (y : BGW.ContinuumTrees.Coding.Point g),
                @Membership.mem.{0, 0} (BGW.ContinuumTrees.Coding.Point g) (Set.{0} (BGW.ContinuumTrees.Coding.Point g))
                    (@Set.instMembership.{0} (BGW.ContinuumTrees.Coding.Point g))
                    (@Compl.compl.{0} (Set.{0} (BGW.ContinuumTrees.Coding.Point g))
                      (@Set.instCompl.{0} (BGW.ContinuumTrees.Coding.Point g)) s)
                    y →
                  @LE.le.{0} Real Real.instLE
                    (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g x)
                      (@BGW.ContinuumTrees.Coding.Point.time g y))
                    C) := by sorry -- construction hole

theorem instPseudoMetricSpacePoint._proof_4 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
    (s : BGW.ContinuumTrees.Coding.Point g),
    @Eq.{1} Real
      (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
        (@BGW.ContinuumTrees.Coding.Point.time g s))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) := by sorry -- construction hole

theorem instPseudoMetricSpacePoint._proof_5 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
    (s t : BGW.ContinuumTrees.Coding.Point g),
    @Eq.{1} Real
      (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
        (@BGW.ContinuumTrees.Coding.Point.time g t))
      (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g t)
        (@BGW.ContinuumTrees.Coding.Point.time g s)) := by sorry -- construction hole

theorem instPseudoMetricSpacePoint._proof_6 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
    (s t u : BGW.ContinuumTrees.Coding.Point g),
    @LE.le.{0} Real Real.instLE
      (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
        (@BGW.ContinuumTrees.Coding.Point.time g u))
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
        (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
          (@BGW.ContinuumTrees.Coding.Point.time g t))
        (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g t)
          (@BGW.ContinuumTrees.Coding.Point.time g u))) := by sorry -- construction hole

theorem instPseudoMetricSpacePoint._proof_7 :
  ∀
    (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
    (x y : BGW.ContinuumTrees.Coding.Point g),
    @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g x)
        (@BGW.ContinuumTrees.Coding.Point.time g y)) := by sorry -- construction hole

noncomputable instance instPseudoMetricSpacePoint :
  (g :
      @ContinuousMap.{0, 0} (@Set.Elem.{0} Real unitInterval) Real
        (@instTopologicalSpaceSubtype.{0} Real
          (fun x => @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) unitInterval x)
          (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))) →
    PseudoMetricSpace.{0} (BGW.ContinuumTrees.Coding.Point g) :=
  fun g =>
    @PseudoMetricSpace.mk.{0} (BGW.ContinuumTrees.Coding.Point g)
      (@Dist.mk.{0} (BGW.ContinuumTrees.Coding.Point g) fun s t =>
        BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
          (@BGW.ContinuumTrees.Coding.Point.time g t))
      (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_4 g)
      (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_5 g)
      (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_6 g)
      (fun x y =>
        ↑(NNReal.mk
            ((fun s t =>
                BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
                  (@BGW.ContinuumTrees.Coding.Point.time g t))
              x y)
            (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_7 g x y)))
      (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_1 g)
      (@UniformSpace.ofDist.{0} (BGW.ContinuumTrees.Coding.Point g)
        (fun s t =>
          BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
            (@BGW.ContinuumTrees.Coding.Point.time g t))
        (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_4 g)
        (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_5 g)
        (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_6 g))
      (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_2 g)
      (@Bornology.ofDist.{0} (BGW.ContinuumTrees.Coding.Point g)
        (fun s t =>
          BGW.ContinuumTrees.Coding.codingDist g (@BGW.ContinuumTrees.Coding.Point.time g s)
            (@BGW.ContinuumTrees.Coding.Point.time g t))
        (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_5 g)
        (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_6 g))
      (BGW.ContinuumTrees.Coding.instPseudoMetricSpacePoint._proof_3 g)

/-- The standard metric quotient of the coding pseudometric. Its metric is supplied by Mathlib. -/
abbrev Space (g : C(unitInterval, ℝ)) : Type := SeparationQuotient (Point g)

/-- The canonical projection from times, using the ordinary topology on the source interval. -/
noncomputable def projection (g : C(unitInterval, ℝ)) (t : unitInterval) : Space g :=
  SeparationQuotient.mk (⟨t⟩ : Point g)

instance instCompactSpaceSpace (g : C(unitInterval, ℝ)) : CompactSpace (Space g) := by sorry -- construction hole

end BGW.ContinuumTrees.Coding
