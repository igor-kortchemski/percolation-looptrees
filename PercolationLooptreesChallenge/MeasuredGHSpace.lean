/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.RootedCompactMeasuredSpace

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory

universe u

namespace BGW.MetricMeasure

namespace CompactMeasuredSpace

/-- Measure-preserving isometry of the whole compact space. Null-measure
points are retained, unlike a quotient identifying only the measure supports. -/
def MeasuredIsometry (X Y : CompactMeasuredSpace.{u}) : Prop :=
  ∃ e : X ≃ᵢ Y, (X.law : Measure X).map e = (Y.law : Measure Y)

theorem measuredIsometrySetoid._proof_1.{u_1} :
  @Equivalence.{u_1 + 2} BGW.MetricMeasure.CompactMeasuredSpace.{u_1}
    BGW.MetricMeasure.CompactMeasuredSpace.MeasuredIsometry.{u_1} := by sorry -- construction hole

/-- The whole-space measured-isometry equivalence relation on compact measured spaces. -/
def measuredIsometrySetoid :
  Setoid.{u + 2} BGW.MetricMeasure.CompactMeasuredSpace.{u} :=
  @Setoid.mk.{u + 2} BGW.MetricMeasure.CompactMeasuredSpace.{u}
    BGW.MetricMeasure.CompactMeasuredSpace.MeasuredIsometry.{u}
    BGW.MetricMeasure.CompactMeasuredSpace.measuredIsometrySetoid._proof_1.{u}

end CompactMeasuredSpace

/-- Compact measured spaces modulo measure-preserving isometry of the whole
space, equipped below with the GHP topology. -/
def MeasuredGHSpace : Type (u + 1) := Quotient CompactMeasuredSpace.measuredIsometrySetoid.{u}

/-- Take the class of a compact measured space under whole-space measured isometry. -/
def toMeasuredGHSpace (X : CompactMeasuredSpace.{u}) : MeasuredGHSpace.{u} :=
  Quotient.mk CompactMeasuredSpace.measuredIsometrySetoid X

namespace MeasuredGHSpace

end MeasuredGHSpace

end BGW.MetricMeasure
