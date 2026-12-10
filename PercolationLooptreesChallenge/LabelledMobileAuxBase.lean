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

public section

open BGW.PlaneTree

open scoped BigOperators ENNReal NNReal

noncomputable section

namespace BGW.RandomMaps

/-- Permutation orbits, quotienting by Mathlib's `SameCycle` relation. -/
abbrev OrbitClass {D : Type*} (f : Equiv.Perm D) :=
  Quotient (Equiv.Perm.SameCycle.setoid f)

/-- The orbit containing a chosen dart. -/
@[expose] def orbit {D : Type*} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d

/-- Reachability by a finite word in `α`, `σ`, and their inverses. -/
@[expose] def RotationConnected {D : Type*} (α σ : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      (gs.foldl (fun x g => g x) d = e)

namespace RootedPointedBipartiteMap

end RootedPointedBipartiteMap

namespace OrientedRootedPointedBipartiteMap

end OrientedRootedPointedBipartiteMap

namespace OrientedRootedBipartiteMap

end OrientedRootedBipartiteMap


end BGW.RandomMaps
