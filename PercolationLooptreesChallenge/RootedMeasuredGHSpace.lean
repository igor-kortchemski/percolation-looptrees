/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.MeasuredGHSpace
public meta import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section
set_option backward.privateInPublic.warn false
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs

open MeasureTheory

universe u

namespace BGW.MetricMeasure

namespace RootedCompactMeasuredSpace

/-- A whole-carrier isometry preserving the measure and the distinguished point. -/
def MeasuredIsometry (X Y : RootedCompactMeasuredSpace.{u}) : Prop :=
  ∃ e : X.space ≃ᵢ Y.space,
    (X.space.law : Measure X.space).map e = (Y.space.law : Measure Y.space) ∧
      e X.root = Y.root

theorem measuredIsometrySetoid._proof_1.{u_1} :
  @Equivalence.{u_1 + 2} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
    BGW.MetricMeasure.RootedCompactMeasuredSpace.MeasuredIsometry.{u_1} := by sorry -- construction hole

/-- Root- and measure-preserving isometry is the equivalence relation used for the quotient. -/
def measuredIsometrySetoid :
  Setoid.{u + 2} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u} :=
  @Setoid.mk.{u + 2} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u}
    BGW.MetricMeasure.RootedCompactMeasuredSpace.MeasuredIsometry.{u}
    BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid._proof_1.{u}

theorem distance_congr {X Y X' Y' : RootedCompactMeasuredSpace.{u}}
    (hX : MeasuredIsometry X X') (hY : MeasuredIsometry Y Y') :
    distance X Y = distance X' Y' := by sorry -- construction hole

end RootedCompactMeasuredSpace

/-- Rooted compact metric probability spaces modulo whole-carrier measured rooted isometry. -/
def RootedMeasuredGHSpace : Type (u + 1) :=
  Quotient RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}

/-- Take the class under whole-carrier isometries preserving the root and measure. -/
def toRootedMeasuredGHSpace (X : RootedCompactMeasuredSpace.{u}) : RootedMeasuredGHSpace.{u} :=
  Quotient.mk RootedCompactMeasuredSpace.measuredIsometrySetoid X

namespace RootedMeasuredGHSpace

theorem instMetricSpace._proof_1.{u_1} :
  ∀ (X : BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}),
    @Eq.{1} Real
      (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
        (fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
        X X)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) := by sorry -- construction hole

theorem instMetricSpace._proof_2.{u_1} :
  ∀ (X Y : BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}),
    @Eq.{1} Real
      (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
        (fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
        X Y)
      (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
        (fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
        Y X) := by sorry -- construction hole

theorem instMetricSpace._proof_3.{u_1} :
  ∀ (X Y Z : BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}),
    @LE.le.{0} Real Real.instLE
      (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
        (fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
        X Z)
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
        (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
          (fun x x_1 x_2 x_3 hX hY =>
            @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
          X Y)
        (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
          (fun x x_1 x_2 x_3 hX hY =>
            @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
          Y Z)) := by sorry -- construction hole

theorem instMetricSpace._proof_4.{u_1} :
  ∀ (x y : BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}),
    @Eq.{1} ENNReal
      (↑(NNReal.mk
          (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
            BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
            BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
            BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
            BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
            (fun x x_1 x_2 x_3 hX hY =>
              @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
            x y)
          (@dist_nonneg'.{u_1 + 2} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1} x y
            (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
              BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
              BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
              BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
              BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1} fun x x_1 x_2 x_3 hX hY =>
              @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
            (fun X => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_1.{u_1} X)
            (fun X Y => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_2.{u_1} X Y) fun X Y Z =>
            BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_3.{u_1} X Y Z)))
      (ENNReal.ofReal
        (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
          (fun x x_1 x_2 x_3 hX hY =>
            @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
          x y)) := by sorry -- construction hole

theorem instMetricSpace._proof_5.{u_1} :
  @Eq.{u_1 + 2}
    (Filter.{u_1 + 1}
      (Prod.{u_1 + 1, u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
        BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}))
    (@uniformity.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
      (@UniformSpace.ofDist.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
        (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1} fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
        (fun X => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_1.{u_1} X)
        (fun X Y => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_2.{u_1} X Y) fun X Y Z =>
        BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_3.{u_1} X Y Z))
    (⨅ ε,
      ⨅ (_ : @GT.gt.{0} Real Real.instLT ε (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
        @Filter.principal.{u_1 + 1}
          (Prod.{u_1 + 1, u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
            BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1})
          (@Set.ofPred.{u_1 + 1}
            (Prod.{u_1 + 1, u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
              BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1})
            fun p =>
            @LT.lt.{0} Real Real.instLT
              (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
                BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
                BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
                BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
                BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
                (fun x x_1 x_2 x_3 hX hY =>
                  @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
                (@Prod.fst.{u_1 + 1, u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
                  BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1} p)
                (@Prod.snd.{u_1 + 1, u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
                  BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1} p))
              ε)) := by sorry -- construction hole

theorem instMetricSpace._proof_6.{u_1} :
  @Eq.{u_1 + 2} (Set.{u_1 + 1} (Set.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}))
    (@Filter.sets.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
      (@Bornology.cobounded.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
        (@Bornology.ofDist.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
          (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
            BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
            BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
            BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
            BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1} fun x x_1 x_2 x_3 hX hY =>
            @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
          (fun X Y => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_2.{u_1} X Y) fun X Y Z =>
          BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_3.{u_1} X Y Z)))
    (@Set.ofPred.{u_1 + 1} (Set.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}) fun s =>
      ∃ C,
        ∀ (x : BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}),
          @Membership.mem.{u_1 + 1, u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
              (Set.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1})
              (@Set.instMembership.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1})
              (@Compl.compl.{u_1 + 1} (Set.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1})
                (@Set.instCompl.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}) s)
              x →
            ∀ (y : BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}),
              @Membership.mem.{u_1 + 1, u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}
                  (Set.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1})
                  (@Set.instMembership.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1})
                  (@Compl.compl.{u_1 + 1} (Set.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1})
                    (@Set.instCompl.{u_1 + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}) s)
                  y →
                @LE.le.{0} Real Real.instLE
                  (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
                    BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
                    BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
                    BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
                    BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
                    (fun x x_1 x_2 x_3 hX hY =>
                      @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
                    x y)
                  C) := by sorry -- construction hole

theorem instMetricSpace._proof_7.{u_1} :
  ∀ {x y : BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}},
    @Eq.{1} Real
        (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
          (fun x x_1 x_2 x_3 hX hY =>
            @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
          x y)
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
      @Eq.{u_1 + 2} BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1} x y := by sorry -- construction hole

theorem instMetricSpace._proof_8.{u_1} :
  ∀ (x y : BGW.MetricMeasure.RootedMeasuredGHSpace.{u_1}),
    @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (@Quotient.lift₂.{u_1 + 2, u_1 + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1} Real
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1}
        BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u_1}
        (fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u_1} x x_1 x_2 x_3 hX hY)
        x y) := by sorry -- construction hole

/-- The metric is the literal rooted ambient infimum descended to isometry classes. -/
noncomputable instance instMetricSpace :
  MetricSpace.{u + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u} :=
  @MetricSpace.mk.{u + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u}
    (@PseudoMetricSpace.mk.{u + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u}
      (@Dist.mk.{u + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u}
        (@Quotient.lift₂.{u + 2, u + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.{u} Real
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u} fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u} x x_1 x_2 x_3 hX hY))
      (fun X => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_1.{u} X)
      (fun X Y => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_2.{u} X Y)
      (fun X Y Z => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_3.{u} X Y Z)
      (fun x y =>
        ↑(NNReal.mk
            (@Quotient.lift₂.{u + 2, u + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u}
              BGW.MetricMeasure.RootedCompactMeasuredSpace.{u} Real
              BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
              BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
              BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u}
              (fun x x_1 x_2 x_3 hX hY =>
                @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u} x x_1 x_2 x_3 hX hY)
              x y)
            (BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_8.{u} x y)))
      BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_4.{u}
      (@UniformSpace.ofDist.{u + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u}
        (@Quotient.lift₂.{u + 2, u + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.{u} Real
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u} fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u} x x_1 x_2 x_3 hX hY)
        (fun X => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_1.{u} X)
        (fun X Y => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_2.{u} X Y) fun X Y Z =>
        BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_3.{u} X Y Z)
      BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_5.{u}
      (@Bornology.ofDist.{u + 1} BGW.MetricMeasure.RootedMeasuredGHSpace.{u}
        (@Quotient.lift₂.{u + 2, u + 2, 1} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.{u} Real
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.distance.{u} fun x x_1 x_2 x_3 hX hY =>
          @BGW.MetricMeasure.RootedCompactMeasuredSpace.distance_congr.{u} x x_1 x_2 x_3 hX hY)
        (fun X Y => BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_2.{u} X Y) fun X Y Z =>
        BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_3.{u} X Y Z)
      BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_6.{u})
    @BGW.MetricMeasure.RootedMeasuredGHSpace.instMetricSpace._proof_7.{u}

noncomputable instance : MeasurableSpace RootedMeasuredGHSpace.{u} := borel _

theorem forgetRoot._proof_1.{u_1} :
  ∀ (a b : BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}),
    @HasEquiv.Equiv.{u_1 + 2, 0} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
        (@instHasEquivOfSetoid.{u_1 + 2} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u_1}
          BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u_1})
        a b →
      @Eq.{u_1 + 2} BGW.MetricMeasure.MeasuredGHSpace.{u_1} (BGW.MetricMeasure.toMeasuredGHSpace.{u_1} a.space)
        (BGW.MetricMeasure.toMeasuredGHSpace.{u_1} b.space) := by sorry -- construction hole

/-- Forget the root while keeping the whole compact measured space. -/
noncomputable def forgetRoot :
  BGW.MetricMeasure.RootedMeasuredGHSpace.{u} → BGW.MetricMeasure.MeasuredGHSpace.{u} :=
  @Quotient.lift.{u + 2, u + 2} BGW.MetricMeasure.RootedCompactMeasuredSpace.{u} BGW.MetricMeasure.MeasuredGHSpace.{u}
    BGW.MetricMeasure.RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
    (fun X => BGW.MetricMeasure.toMeasuredGHSpace.{u} X.space)
    BGW.MetricMeasure.RootedMeasuredGHSpace.forgetRoot._proof_1.{u}

end RootedMeasuredGHSpace

end BGW.MetricMeasure
