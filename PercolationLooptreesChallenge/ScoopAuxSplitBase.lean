/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.LabelledMobileAuxBase

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

public section

noncomputable section

open BGW.PlaneTree
open scoped Classical

namespace BGW.RandomMaps

/-- A connected genus-zero rotation system on `2m` darts: `BDGJSRotationSystem` without
the bipartiteness field. `edge` is a fixed-point-free involution, `vertex` rotates the darts
around their origin, and faces are the orbits of `edge.trans vertex`. -/
structure PlanarRotationSystem (m : ℕ) where
  /-- Pairs each dart with its opposite dart along the same edge. -/
  edge : Equiv.Perm (Fin (2 * m))
  /-- Rotates darts around their common origin vertex. -/
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2

namespace PlanarRotationSystem

variable {m : ℕ}

/-- The face permutation `d ↦ vertex (edge d)`. The face orbit of `d` lies on the left of `d`;
the face on the right of `d` is the orbit of `edge d`. -/
@[expose]
def facePerm (R : PlanarRotationSystem m) : Equiv.Perm (Fin (2 * m)) :=
  R.edge.trans R.vertex

/-- The degree of a face, counted with corner multiplicity. -/
@[expose]
def faceDegree (R : PlanarRotationSystem m) (f : OrbitClass R.facePerm) : ℕ :=
  Nat.card {d // orbit R.facePerm d = f}

end PlanarRotationSystem

/-- A raw rooted planar map with a boundary: the external face is the face on the right of the
root dart. Index zero has no rooted map because `Fin (2 * 0)` is empty. -/
structure RawBoundaryMap (m : ℕ) where
  /-- The underlying planar rotation system. -/
  rotation : PlanarRotationSystem m
  /-- The oriented root dart, with the external face on its right. -/
  rootDart : Fin (2 * m)

/-- Dart renamings preserving both rotations and the root dart. -/
@[expose] def RawBoundaryMapIso {m : ℕ} (R S : RawBoundaryMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart

/-- Rooted isomorphism of raw boundary maps is an equivalence relation. -/
theorem rawBoundaryMapIso_equivalence (m : ℕ) :
    Equivalence (@RawBoundaryMapIso m) := by sorry -- construction hole

/-- The setoid of raw boundary maps with `m` edges under rooted isomorphism. -/
@[expose] def boundaryMapSetoid (m : ℕ) : Setoid (RawBoundaryMap m) where
  r := RawBoundaryMapIso
  iseqv := rawBoundaryMapIso_equivalence m

/-- Rooted planar maps with a boundary and `m` edges, up to root-preserving isomorphism. -/
@[expose] def BoundaryMap (m : ℕ) := Quotient (boundaryMapSetoid m)

namespace BoundaryMap

/-- Include a raw boundary map in its isomorphism quotient. -/
@[expose] def ofRaw {m : ℕ} (R : RawBoundaryMap m) : BoundaryMap m := Quotient.mk _ R

/-- Every boundary map has a raw representative. -/
theorem ofRaw_surjective {m : ℕ} : Function.Surjective (@ofRaw m) := by sorry -- construction hole

/-- Eliminate a boundary map using invariance under rooted isomorphism. -/
@[expose] protected def elim {m : ℕ} {α : Sort*} (f : RawBoundaryMap m → α)
    (h : ∀ R S, RawBoundaryMapIso R S → f R = f S) : BoundaryMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

end BoundaryMap

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

/-- A dart is external when it lies in the face on the right of the root dart, the face orbit
of `edge rootDart`. -/
@[expose]
def IsExternal (d : Fin (2 * m)) : Prop :=
  R.rotation.facePerm.SameCycle (R.rotation.edge R.rootDart) d

/-- The external face, on the right of the root dart. -/
@[expose]
def externalFace : OrbitClass R.rotation.facePerm :=
  orbit R.rotation.facePerm (R.rotation.edge R.rootDart)

/-- The darts of the external face. -/
abbrev ExternalDart := {d : Fin (2 * m) // R.IsExternal d}

/-- The perimeter: the degree of the external face. An isthmus counts twice. -/
@[expose]
def perimeter : ℕ := Nat.card R.ExternalDart

/-- Exterior vertices: vertex orbits containing an external dart. -/
abbrev ExteriorVertex : Type :=
  {v : OrbitClass R.rotation.vertex // ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v}

/-- The number of inner vertices: vertex orbits containing no external dart. -/
@[expose]
def innerVertexCount : ℕ :=
  Nat.card {v : OrbitClass R.rotation.vertex //
    ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d}

/-- The boundary is simple when it has as many exterior vertices as its perimeter. -/
@[expose]
def IsSimpleBoundary : Prop := Nat.card R.ExteriorVertex = R.perimeter

/-- A triangulation with boundary holds when the external face is the only face or every other
face has degree three. -/
@[expose]
def IsTriangulation : Prop :=
  ∀ f, f ≠ R.externalFace → R.rotation.faceDegree f = 3

/-- Every dart of the walk around the external face is external. -/
theorem isExternal_externalWalk (i : ℕ) :
    R.IsExternal ((R.rotation.facePerm ^ i) (R.rotation.edge R.rootDart)) := by sorry -- construction hole

/-- The `i`th dart of the walk around the external face, starting with `edge rootDart`, whose
origin is the target of the root dart. -/
@[expose] def externalWalk (i : ℕ) : R.ExternalDart :=
  ⟨(R.rotation.facePerm ^ i) (R.rotation.edge R.rootDart), R.isExternal_externalWalk i⟩

/-- The first external dart met by turning `x` by `σ⁻¹`, at least once. The `getD x` fallback
is unreachable when the vertex orbit of `x` meets the external face, since the bounded search
covers a full vertex cycle. -/
@[expose] def prevExternal (x : Fin (2 * m)) : Fin (2 * m) :=
  (((List.range (2 * m)).map fun j => (R.rotation.vertex.symm ^ (j + 1)) x).find?
    fun y => decide (R.IsExternal y)).getD x


/-- The first external dart met by turning `x` by `σ`, at least once. The `getD x` fallback is
unreachable when the vertex orbit of `x` meets the external face, since the bounded search
covers a full vertex cycle. -/
@[expose] def nextExternal (x : Fin (2 * m)) : Fin (2 * m) :=
  (((List.range (2 * m)).map fun j => (R.rotation.vertex ^ (j + 1)) x).find?
    fun y => decide (R.IsExternal y)).getD x

/-- The underlying function of the split face permutation `scoopFacePerm`. -/
@[expose] def scoopFaceFun (d : Fin (2 * m)) : Fin (2 * m) :=
  if R.IsExternal d then R.prevExternal (R.rotation.facePerm d) else R.rotation.facePerm d


/-- The inverse function of the split face permutation `scoopFacePerm`. -/
@[expose] def scoopFaceInvFun (d : Fin (2 * m)) : Fin (2 * m) :=
  if R.IsExternal d then R.rotation.facePerm.symm (R.nextExternal d)
  else R.rotation.facePerm.symm d

/-- `scoopFaceInvFun` is a left inverse of `scoopFaceFun`. -/
theorem scoopFace_leftInverse : Function.LeftInverse R.scoopFaceInvFun R.scoopFaceFun := by sorry -- construction hole

/-- `scoopFaceInvFun` is a right inverse of `scoopFaceFun`. -/
theorem scoopFace_rightInverse :
    Function.RightInverse R.scoopFaceInvFun R.scoopFaceFun := by sorry -- construction hole

/-- The split face permutation `φ'`. It agrees with `facePerm` on internal darts. On an external
dart `d` it is the first external dart met by turning `facePerm d` by `σ⁻¹` around the target of
`d`, the next external dart of the same simple component. -/
@[expose] def scoopFacePerm : Equiv.Perm (Fin (2 * m)) where
  toFun := R.scoopFaceFun
  invFun := R.scoopFaceInvFun
  left_inv := R.scoopFace_leftInverse
  right_inv := R.scoopFace_rightInverse

/-- `φ'` preserves the external face. -/
theorem isExternal_scoopFacePerm_iff (d : Fin (2 * m)) :
    R.IsExternal (R.scoopFacePerm d) ↔ R.IsExternal d := by sorry -- construction hole

/-- The split vertex rotation `σ' = φ' ∘ α`, which cuts `σ` at every external corner. -/
@[expose] def scoopVertexPerm : Equiv.Perm (Fin (2 * m)) := R.rotation.edge.trans R.scoopFacePerm

/-- `φ'` restricted to the external face: its cycles are the boundaries of the simple
components. -/
@[expose] def scoopPerm : Equiv.Perm R.ExternalDart :=
  R.scoopFacePerm.subtypePerm R.isExternal_scoopFacePerm_iff

/-- The simple components (pinch-point blocks), as cycles of `scoopPerm`. -/
abbrev Component := OrbitClass R.scoopPerm

/-- The component traversed by the `i`th dart of the external walk. -/
@[expose]
def walkComponent (i : ℕ) : R.Component := orbit R.scoopPerm (R.externalWalk i)

/-- The first dart of a component in the external walk, i.e. its traversal dart leaving the
parent corner. The `getD 0` fallback is unreachable: `firstDart_eq_externalWalk` finds a match
below `perimeter`, hence within the bounded search. -/
@[expose] def firstDart (c : R.Component) : R.ExternalDart :=
  R.externalWalk
    (((List.range (2 * m)).find? fun i => decide (R.walkComponent i = c)).getD 0)

end RawBoundaryMap

end BGW.RandomMaps

end
