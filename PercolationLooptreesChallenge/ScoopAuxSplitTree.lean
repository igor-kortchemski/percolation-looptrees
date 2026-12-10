/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.ScoopAuxSplitBase
public import PercolationLooptreesChallenge.ContourVertices
public import PercolationLooptreesChallenge.Decode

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

/-- Contour labels: even positions are exterior corners, odd positions components. -/
@[expose] def contourLabel (j : ℕ) : OrbitClass R.rotation.vertex ⊕ R.Component :=
  if j % 2 = 0 then Sum.inl (orbit R.rotation.vertex (R.externalWalk (j / 2)).1)
  else Sum.inr (R.walkComponent (j / 2))

/-- The closed contour without its final return to the root. -/
@[expose] def scoopContour : List (OrbitClass R.rotation.vertex ⊕ R.Component) :=
  (List.range (2 * R.perimeter)).map R.contourLabel

theorem contourDegrees._proof_1.{u_1} :
  ∀ {β : Type u_1},
    @LawfulBEq.{u_1} β (@instBEqOfDecidableEq.{u_1} β fun a b => Classical.propDecidable (@Eq.{u_1 + 1} β a b)) := by sorry -- construction hole

/-- Depth-first outdegrees read from a closed contour: at a first occurrence, the root has as
many children as occurrences and any other vertex one fewer. -/
@[expose] def contourDegrees.{u_1} :
  {β : Type u_1} → List.{u_1} β → List.{0} Nat :=
  fun {β} l =>
    @List.filterMap.{u_1, 0} (Prod.{u_1, 0} β Nat) Nat
      (fun x =>
        @ite.{1} (Option.{0} Nat)
          (@Membership.mem.{u_1, u_1} β (List.{u_1} β) (@List.instMembership.{u_1} β)
            (@List.take.{u_1} β (@Prod.snd.{u_1, 0} β Nat x) l) (@Prod.fst.{u_1, 0} β Nat x))
          (@List.instDecidableMemOfLawfulBEq.{u_1} β
            (@instBEqOfDecidableEq.{u_1} β fun a b => Classical.propDecidable (@Eq.{u_1 + 1} β a b))
            (@BGW.RandomMaps.RawBoundaryMap.contourDegrees._proof_1.{u_1} β) (@Prod.fst.{u_1, 0} β Nat x)
            (@List.take.{u_1} β (@Prod.snd.{u_1, 0} β Nat x) l))
          (@Option.none.{0} Nat)
          (@Option.some.{0} Nat
            (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat)
              (@List.count.{u_1} β
                (@instBEqOfDecidableEq.{u_1} β fun a b => Classical.propDecidable (@Eq.{u_1 + 1} β a b))
                (@Prod.fst.{u_1, 0} β Nat x) l)
              (@ite.{1} Nat
                (@Eq.{1} Nat (@Prod.snd.{u_1, 0} β Nat x) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                (instDecidableEqNat (@Prod.snd.{u_1, 0} β Nat x)
                  (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
      (@List.zipIdx.{u_1} β l (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))

/-- The tree of components `Tree(T)` in [CurienKortchemski2015]: white (even-depth) vertices
are exterior vertices,
black (odd-depth) vertices are components, rooted at the corner at the target of the root dart.
Its contour is the external walk, so the root-edge component is the first child of the root.
The decoder's `getD PlaneTree.leaf` fallback is unreachable: `size_scoopTree` and
`perimeter_pos` rule it out. -/
@[expose] def scoopTree : PlaneTree :=
  (PlaneTree.ofDegrees? (contourDegrees R.scoopContour)).getD PlaneTree.leaf

/-- The component of a black vertex of the scoop tree, read at its first contour visit. -/
@[expose] def blackToComponent (b : BlackVertex R.scoopTree) : R.Component :=
  R.walkComponent ((PlaneTree.vertexContour R.scoopTree).idxOf b.1.1 / 2)

/-- Black vertices of the scoop tree correspond bijectively to the components. -/
theorem blackToComponent_bijective : Function.Bijective R.blackToComponent := by sorry -- construction hole

/-- Black vertices of the tree are the components, read at their first contour visit. -/
@[expose] def componentEquiv : BlackVertex R.scoopTree ≃ R.Component :=
  Equiv.ofBijective _ R.blackToComponent_bijective

/-- The tree of components has at least two vertices. -/
theorem two_le_size_scoopTree : 2 ≤ R.scoopTree.size := by sorry -- construction hole

end RawBoundaryMap

end BGW.RandomMaps

end
