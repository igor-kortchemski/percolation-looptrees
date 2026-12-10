/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.ScoopAuxSplitFill

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

/-- The simplified boundary `∂T`, equal to simplified Scoop(T): exterior vertices joined by an
external dart. Loops and multiplicities are removed. -/
@[expose] def scoopGraph : SimpleGraph R.ExteriorVertex :=
  SimpleGraph.fromRel fun x y => ∃ d : R.ExternalDart,
    orbit R.rotation.vertex d.1 = x.1 ∧ orbit R.rotation.vertex (R.rotation.edge d.1) = y.1

/-- The boundary graph is connected. -/
theorem scoopGraph_connected : R.scoopGraph.Connected := by sorry -- construction hole

end RawBoundaryMap

end BGW.RandomMaps

end
