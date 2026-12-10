/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.CodingStability

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory Metric Set

open scoped ENNReal NNReal

universe u

namespace BGW.MetricMeasure

namespace ScaledMetric

variable (c : Set.Ioi (0 : ℝ)) {X Y : Type u}

end ScaledMetric

namespace CompactMeasuredSpace

theorem scale._proof_1.{u_1} :
  ∀ (factor : Real)
    (hfactor :
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) factor)
    (X : BGW.MetricMeasure.CompactMeasuredSpace.{u_1}),
    Nonempty.{u_1 + 1}
      (BGW.MetricMeasure.ScaledMetric.{u_1}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier) := by sorry -- construction hole

theorem scale._proof_2.{u_1} :
  ∀ (factor : Real)
    (hfactor :
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) factor)
    (X : BGW.MetricMeasure.CompactMeasuredSpace.{u_1}),
    @CompactSpace.{u_1}
      (BGW.MetricMeasure.ScaledMetric.{u_1}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier)
      (@BGW.MetricMeasure.ScaledMetric.instTopologicalSpace.{u_1}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier
        (@UniformSpace.toTopologicalSpace.{u_1} X.carrier
          (@PseudoMetricSpace.toUniformSpace.{u_1} X.carrier
            (@MetricSpace.toPseudoMetricSpace.{u_1} X.carrier X.instMetricSpaceCarrier)))) := by sorry -- construction hole

theorem scale._proof_3.{u_1} :
  ∀ (factor : Real)
    (hfactor :
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) factor)
    (X : BGW.MetricMeasure.CompactMeasuredSpace.{u_1}),
    @BorelSpace.{u_1}
      (BGW.MetricMeasure.ScaledMetric.{u_1}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier)
      (@BGW.MetricMeasure.ScaledMetric.instTopologicalSpace.{u_1}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier
        (@UniformSpace.toTopologicalSpace.{u_1} X.carrier
          (@PseudoMetricSpace.toUniformSpace.{u_1} X.carrier
            (@MetricSpace.toPseudoMetricSpace.{u_1} X.carrier X.instMetricSpaceCarrier))))
      (@BGW.MetricMeasure.ScaledMetric.instMeasurableSpace.{u_1}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier X.instMeasurableSpaceCarrier) := by sorry -- construction hole

/-- Multiply distances by `factor > 0`, transporting the unchanged probability measure. -/
noncomputable def scale :
  (factor : Real) →
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) factor →
      BGW.MetricMeasure.CompactMeasuredSpace.{u} → BGW.MetricMeasure.CompactMeasuredSpace.{u} :=
  fun factor hfactor X =>
    @BGW.MetricMeasure.CompactMeasuredSpace.of.{u}
      (BGW.MetricMeasure.ScaledMetric.{u}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier)
      (@BGW.MetricMeasure.ScaledMetric.instMetricSpace.{u}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier X.instMetricSpaceCarrier)
      (BGW.MetricMeasure.CompactMeasuredSpace.scale._proof_1.{u} factor hfactor X)
      (BGW.MetricMeasure.CompactMeasuredSpace.scale._proof_2.{u} factor hfactor X)
      (@BGW.MetricMeasure.ScaledMetric.instMeasurableSpace.{u}
        (@Subtype.mk.{1} Real
          (fun x =>
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioi.{0} Real Real.instPreorder
                (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
              x)
          factor hfactor)
        X.carrier X.instMeasurableSpaceCarrier)
      (BGW.MetricMeasure.CompactMeasuredSpace.scale._proof_3.{u} factor hfactor X)
      (@MeasureTheory.ProbabilityMeasure.map.{u, u} X.carrier
        (BGW.MetricMeasure.ScaledMetric.{u}
          (@Subtype.mk.{1} Real
            (fun x =>
              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                (@Set.Ioi.{0} Real Real.instPreorder
                  (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
                x)
            factor hfactor)
          X.carrier)
        X.measurable
        (@BGW.MetricMeasure.ScaledMetric.instMeasurableSpace.{u}
          (@Subtype.mk.{1} Real
            (fun x =>
              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                (@Set.Ioi.{0} Real Real.instPreorder
                  (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
                x)
            factor hfactor)
          X.carrier X.instMeasurableSpaceCarrier)
        X.law
        (@BGW.MetricMeasure.ScaledMetric.toScaled.{u}
          (@Subtype.mk.{1} Real
            (fun x =>
              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                (@Set.Ioi.{0} Real Real.instPreorder
                  (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
                x)
            factor hfactor)
          X.carrier))

end CompactMeasuredSpace

namespace RootedCompactMeasuredSpace

/-- Positive spatial scaling, with the distinguished point transported to the new carrier. -/
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) (X : RootedCompactMeasuredSpace.{u}) :
    RootedCompactMeasuredSpace.{u} where
  space := X.space.scale factor hfactor
  root := ScaledMetric.toScaled ⟨factor, hfactor⟩ X.root

/-- Whole-carrier measured rooted isometries remain so after positive scaling. -/
theorem measuredIsometry_scale (factor : ℝ) (hfactor : 0 < factor)
    {X Y : RootedCompactMeasuredSpace.{u}} (h : MeasuredIsometry X Y) :
    MeasuredIsometry (scale factor hfactor X) (scale factor hfactor Y) := by sorry -- construction hole

end RootedCompactMeasuredSpace

namespace GHPCoupling

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

end GHPCoupling

namespace RootedCompactMeasuredSpace

end RootedCompactMeasuredSpace

namespace RootedMeasuredGHSpace

/-- Positive spatial scaling on whole-carrier rooted measured isometry classes. -/
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) :
    RootedMeasuredGHSpace.{u} → RootedMeasuredGHSpace.{u} :=
  Quotient.map (RootedCompactMeasuredSpace.scale factor hfactor)
    (fun _ _ h => RootedCompactMeasuredSpace.measuredIsometry_scale factor hfactor h)

end RootedMeasuredGHSpace

end BGW.MetricMeasure
