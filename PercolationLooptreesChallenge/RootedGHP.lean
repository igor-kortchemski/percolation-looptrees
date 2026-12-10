/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.GHPSeparation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory Metric Set

universe u

namespace BGW.MetricMeasure

namespace GHPCoupling

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- Root distance plus the existing summed measured GHP cost. -/
noncomputable def rootedCost (C : GHPCoupling X Y) (μ : Measure X) (ν : Measure Y)
    (x : X) (y : Y) : ℝ :=
  dist (C.left x) (C.right y) + C.cost μ ν

end GHPCoupling

variable {X Y : Type u} [MetricSpace X] [MeasurableSpace X]
  [MetricSpace Y] [MeasurableSpace Y]

/-- Costs of common ambient isometric realizations, including the distance between roots.

The compactness and Borel assumptions are not used by the formula; they fix its domain.
Compactness of both carriers, together with their nonemptiness (automatic for the carriers of
probability measures, as in `RootedCompactMeasuredSpace`), makes the Hausdorff distance between the
embedded carriers finite. Compactness alone does not exclude an empty carrier facing a nonempty
one, in which case Mathlib's real `hausdorffDist` takes its default value `0`. The Borel
assumptions make the isometric embeddings measurable, so that the pushforward measures in the
Lévy–Prokhorov term are meaningful (`Measure.map` of a non-measurable map is `0`); they play no
role in the finiteness of the Hausdorff term. -/
@[nolint unusedArguments]
def rootedGHPCosts [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (x : X) (y : Y) : Set ℝ :=
  {r | ∃ C : GHPCoupling X Y, r = C.rootedCost μ ν x y}

/-- The rooted GHP infimum on represented compact measured spaces. Its compactness and Borel
assumptions fix the domain, as explained for `rootedGHPCosts`. -/
noncomputable def rootedGHPDistance
    [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (x : X) (y : Y) : ℝ :=
  sInf (rootedGHPCosts μ ν x y)

variable [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y]

end BGW.MetricMeasure
