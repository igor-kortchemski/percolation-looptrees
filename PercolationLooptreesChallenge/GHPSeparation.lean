/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.RootedScalingBase

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open Filter MeasureTheory Metric Set

open scoped Topology Classical

universe u

namespace BGW.MetricMeasure

/-- An actual common ambient metric realization of two spaces. -/
structure GHPCoupling (X Y : Type u) [MetricSpace X] [MetricSpace Y] where
  /-- The common ambient carrier realizing both spaces. -/
  ambient : Type u
  /-- The metric on the common ambient carrier. -/
  metric : MetricSpace ambient
  /-- The isometric embedding of the whole left-hand space. -/
  left : X → ambient
  /-- The isometric embedding of the whole right-hand space. -/
  right : Y → ambient
  left_isometry : @Isometry X ambient inferInstance
    (@PseudoMetricSpace.toPseudoEMetricSpace _ metric.toPseudoMetricSpace) left
  right_isometry : @Isometry Y ambient inferInstance
    (@PseudoMetricSpace.toPseudoEMetricSpace _ metric.toPseudoMetricSpace) right

namespace GHPCoupling

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]
instance (C : GHPCoupling X Y) : MetricSpace C.ambient := C.metric
noncomputable instance (C : GHPCoupling X Y) : MeasurableSpace C.ambient := borel _

/-- The sum of the Lévy–Prokhorov cost of the pushed measures and the Hausdorff cost
of the embedded whole spaces. -/
noncomputable def cost [MeasurableSpace X] [MeasurableSpace Y]
    (C : GHPCoupling X Y) (μ : Measure X) (ν : Measure Y) : ℝ :=
  levyProkhorovDist (μ.map C.left) (ν.map C.right) +
    hausdorffDist (range C.left) (range C.right)

end GHPCoupling

variable {X Y : Type u}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]


end BGW.MetricMeasure
