/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.ScoopAuxSplitTree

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

/-- A dart belongs to the filling of a component when it is reachable from one of its external
darts by `α` and the split rotation `σ'`. -/
@[expose] def InFilling (c : R.Component) (d : Fin (2 * m)) : Prop :=
  ∃ e : R.ExternalDart, orbit R.scoopPerm e = c ∧
    ∃ g ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))), g e.1 = d

/-- The darts of the filling of a component. -/
abbrev FillingDart (c : R.Component) := {d : Fin (2 * m) // R.InFilling c d}

/-- The number of edges of the filling of a component. -/
@[expose] def fillingEdges (c : R.Component) : ℕ := Nat.card (R.FillingDart c) / 2

/-- A filling is closed under the edge involution. -/
theorem inFilling_edge_iff (c : R.Component) (d : Fin (2 * m)) :
    R.InFilling c (R.rotation.edge d) ↔ R.InFilling c d := by sorry -- construction hole

/-- A filling is closed under the split vertex rotation. -/
theorem inFilling_scoopVertexPerm_iff (c : R.Component) (d : Fin (2 * m)) :
    R.InFilling c (R.scoopVertexPerm d) ↔ R.InFilling c d := by sorry -- construction hole

/-- A filling has `2 * fillingEdges c` darts. -/
theorem natCard_fillingDart (c : R.Component) :
    Nat.card (R.FillingDart c) = 2 * R.fillingEdges c := by sorry -- construction hole

theorem fillingEquiv._proof_1 :
  ∀ {m : Nat} (R : BGW.RandomMaps.RawBoundaryMap m) (c : @BGW.RandomMaps.RawBoundaryMap.Component m R),
    Finite.{1}
      (@Subtype.{1}
        (Fin
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
            (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) m))
        fun x => @BGW.RandomMaps.RawBoundaryMap.InFilling m R c x) := by sorry -- construction hole

/-- A chosen numbering of the darts of a filling. -/
@[expose] def fillingEquiv :
  {m : Nat} →
    (R : BGW.RandomMaps.RawBoundaryMap m) →
      (c : @BGW.RandomMaps.RawBoundaryMap.Component m R) →
        Equiv.{1, 1} (@BGW.RandomMaps.RawBoundaryMap.FillingDart m R c)
          (Fin
            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
              (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
              (@BGW.RandomMaps.RawBoundaryMap.fillingEdges m R c))) :=
  fun {m} R c =>
    @Equiv.trans.{1, 1, 1} (@BGW.RandomMaps.RawBoundaryMap.FillingDart m R c)
      (Fin (Nat.card.{0} (@BGW.RandomMaps.RawBoundaryMap.FillingDart m R c)))
      (Fin
        (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@BGW.RandomMaps.RawBoundaryMap.fillingEdges m R c)))
      (@Finite.equivFin.{0} (@BGW.RandomMaps.RawBoundaryMap.FillingDart m R c)
        (@BGW.RandomMaps.RawBoundaryMap.fillingEquiv._proof_1 m R c))
      (@finCongr (Nat.card.{0} (@BGW.RandomMaps.RawBoundaryMap.FillingDart m R c))
        (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@BGW.RandomMaps.RawBoundaryMap.fillingEdges m R c))
        (@BGW.RandomMaps.RawBoundaryMap.natCard_fillingDart m R c))

/-- The edge involution of a filling, on its numbered darts. -/
@[expose] def fillingEdgePerm (c : R.Component) : Equiv.Perm (Fin (2 * R.fillingEdges c)) :=
  (R.fillingEquiv c).permCongr (R.rotation.edge.subtypePerm (R.inFilling_edge_iff c))

/-- The vertex rotation of a filling (the split rotation `σ'`), on its numbered darts. -/
@[expose] def fillingVertexPerm (c : R.Component) : Equiv.Perm (Fin (2 * R.fillingEdges c)) :=
  (R.fillingEquiv c).permCongr (R.scoopVertexPerm.subtypePerm (R.inFilling_scoopVertexPerm_iff c))

/-- The edge permutation of a filling is an involution. -/
theorem fillingEdgePerm_involutive (c : R.Component) (d) :
    R.fillingEdgePerm c (R.fillingEdgePerm c d) = d := by sorry -- construction hole

/-- The edge permutation of a filling has no fixed point. -/
theorem fillingEdgePerm_fixedPointFree (c : R.Component) (d) :
    R.fillingEdgePerm c d ≠ d := by sorry -- construction hole

/-- The rotation system of a filling is connected. -/
theorem fillingRotation_connected (c : R.Component) :
    RotationConnected (R.fillingEdgePerm c) (R.fillingVertexPerm c) := by sorry -- construction hole

/-- The rotation system of a filling has genus zero. -/
theorem fillingRotation_genus_zero (c : R.Component) :
    Nat.card (OrbitClass (R.fillingVertexPerm c)) +
      Nat.card (OrbitClass ((R.fillingEdgePerm c).trans (R.fillingVertexPerm c))) =
        R.fillingEdges c + 2 := by sorry -- construction hole

/-- The reversal of the first dart of a component lies in its filling. -/
theorem inFilling_edge_firstDart (c : R.Component) :
    R.InFilling c (R.rotation.edge (R.firstDart c).1) := by sorry -- construction hole

/-- The raw boundary map of the filling of a component, rooted at the reversal of its first
dart. -/
@[expose] def rawFilling (c : R.Component) : RawBoundaryMap (R.fillingEdges c) where
  rotation :=
    { edge := R.fillingEdgePerm c
      vertex := R.fillingVertexPerm c
      edge_involutive := R.fillingEdgePerm_involutive c
      edge_fixedPointFree := R.fillingEdgePerm_fixedPointFree c
      connected := R.fillingRotation_connected c
      genus_zero := R.fillingRotation_genus_zero c }
  rootDart := R.fillingEquiv c ⟨R.rotation.edge (R.firstDart c).1, R.inFilling_edge_firstDart c⟩

/-- The filling of a component: the darts reachable by `α` and `σ'`, with rotation `σ'`, rooted
at the reversal of the component's first traversal dart (also for a monogon). -/
@[expose] def filling (c : R.Component) : BoundaryMap (R.fillingEdges c) :=
  BoundaryMap.ofRaw (R.rawFilling c)

/-- Rooted-isomorphic raw maps have the same perimeter. -/
theorem perimeter_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.perimeter = S.perimeter := by sorry -- construction hole

/-- Rooted-isomorphic raw maps have simple boundaries simultaneously. -/
theorem isSimpleBoundary_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsSimpleBoundary = S.IsSimpleBoundary := by sorry -- construction hole

/-- Rooted-isomorphic raw maps have the same number of inner vertices. -/
theorem innerVertexCount_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.innerVertexCount = S.innerVertexCount := by sorry -- construction hole

/-- Rooted-isomorphic raw maps are triangulations with boundary simultaneously. -/
theorem isTriangulation_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsTriangulation = S.IsTriangulation := by sorry -- construction hole

end RawBoundaryMap

namespace BoundaryMap

variable {m : ℕ}

/-- The perimeter of a boundary map. -/
@[expose] def perimeter : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.perimeter fun R _ => R.perimeter_eq_of_iso

/-- Simplicity of the boundary of a boundary map. -/
@[expose] def IsSimpleBoundary : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsSimpleBoundary fun R _ => R.isSimpleBoundary_eq_of_iso

/-- The number of inner vertices of a boundary map. -/
@[expose] def innerVertexCount : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.innerVertexCount fun R _ => R.innerVertexCount_eq_of_iso

/-- A boundary map is a triangulation with boundary. -/
@[expose] def IsTriangulation : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsTriangulation fun R _ => R.isTriangulation_eq_of_iso

end BoundaryMap

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

end RawBoundaryMap

/-- Boundary maps with simple boundary and perimeter `p`, with any number of edges. -/
abbrev SimpleFilling (p : ℕ) : Type :=
  {M : Σ k, BoundaryMap k // M.2.IsSimpleBoundary ∧ M.2.perimeter = p}

/-- [CurienKortchemski2015]'s decomposition data: a plane tree with at least two vertices and,
for each black
vertex `u`, a simple-boundary map of perimeter `deg u = k_u + 1`. -/
abbrev ScoopData : Type :=
  Σ t : {t : PlaneTree // 2 ≤ t.size},
    ∀ b : BlackVertex t.1, SimpleFilling (childCount t.1 b.1.1 + 1)

theorem RawBoundaryMap.scoopSplit._proof_1 :
  ∀ {m : Nat} (R : BGW.RandomMaps.RawBoundaryMap m)
    (b :
      BGW.Looptrees.BlackVertex
        (@Subtype.val.{1} BGW.PlaneTree
          (fun t => @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
          (@Subtype.mk.{1} BGW.PlaneTree
            (fun t => @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
            (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R) (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R)))),
    And
      (@BGW.RandomMaps.BoundaryMap.IsSimpleBoundary
        (@Sigma.fst.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
          (@Sigma.mk.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
            (@BGW.RandomMaps.RawBoundaryMap.fillingEdges m R
              (@DFunLike.coe.{1, 1, 1}
                (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
                (@EquivLike.toFunLike.{1, 1, 1}
                  (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                  (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                  (@Equiv.instEquivLike.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
                (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b))
            (@BGW.RandomMaps.RawBoundaryMap.filling m R
              (@DFunLike.coe.{1, 1, 1}
                (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
                (@EquivLike.toFunLike.{1, 1, 1}
                  (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                  (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                  (@Equiv.instEquivLike.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
                (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b))))
        (@Sigma.snd.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
          (@Sigma.mk.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
            (@BGW.RandomMaps.RawBoundaryMap.fillingEdges m R
              (@DFunLike.coe.{1, 1, 1}
                (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
                (@EquivLike.toFunLike.{1, 1, 1}
                  (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                  (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                  (@Equiv.instEquivLike.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
                (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b))
            (@BGW.RandomMaps.RawBoundaryMap.filling m R
              (@DFunLike.coe.{1, 1, 1}
                (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
                (@EquivLike.toFunLike.{1, 1, 1}
                  (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                  (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                  (@Equiv.instEquivLike.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
                (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b)))))
      (@Eq.{1} Nat
        (@BGW.RandomMaps.BoundaryMap.perimeter
          (@Sigma.fst.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
            (@Sigma.mk.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
              (@BGW.RandomMaps.RawBoundaryMap.fillingEdges m R
                (@DFunLike.coe.{1, 1, 1}
                  (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                  (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
                  (@EquivLike.toFunLike.{1, 1, 1}
                    (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                      (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                    (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                    (@Equiv.instEquivLike.{1, 1}
                      (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                      (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
                  (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b))
              (@BGW.RandomMaps.RawBoundaryMap.filling m R
                (@DFunLike.coe.{1, 1, 1}
                  (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                  (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
                  (@EquivLike.toFunLike.{1, 1, 1}
                    (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                      (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                    (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                    (@Equiv.instEquivLike.{1, 1}
                      (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                      (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
                  (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b))))
          (@Sigma.snd.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
            (@Sigma.mk.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
              (@BGW.RandomMaps.RawBoundaryMap.fillingEdges m R
                (@DFunLike.coe.{1, 1, 1}
                  (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                  (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
                  (@EquivLike.toFunLike.{1, 1, 1}
                    (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                      (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                    (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                    (@Equiv.instEquivLike.{1, 1}
                      (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                      (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
                  (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b))
              (@BGW.RandomMaps.RawBoundaryMap.filling m R
                (@DFunLike.coe.{1, 1, 1}
                  (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                  (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
                  (@EquivLike.toFunLike.{1, 1, 1}
                    (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                      (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                    (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                    (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                    (@Equiv.instEquivLike.{1, 1}
                      (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                      (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
                  (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b)))))
        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
          (BGW.Looptrees.childCount
            (@Subtype.val.{1} BGW.PlaneTree
              (fun t => @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
              (@Subtype.mk.{1} BGW.PlaneTree
                (fun t => @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R)
                (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R)))
            (@Subtype.val.{1} (List.{0} Nat)
              (fun u =>
                (@Subtype.val.{1} BGW.PlaneTree
                      (fun t =>
                        @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                      (@Subtype.mk.{1} BGW.PlaneTree
                        (fun t =>
                          @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                        (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R)
                        (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R))).IsVertex
                  u)
              (@Subtype.val.{1}
                (@Subtype.val.{1} BGW.PlaneTree
                    (fun t =>
                      @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                    (@Subtype.mk.{1} BGW.PlaneTree
                      (fun t =>
                        @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                      (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R)
                      (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R))).Vertex
                (fun v =>
                  @Odd.{0} Nat Nat.instSemiring
                    (@List.length.{0} Nat
                      (@Subtype.val.{1} (List.{0} Nat)
                        (fun u =>
                          (@Subtype.val.{1} BGW.PlaneTree
                                (fun t =>
                                  @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                    t.size)
                                (@Subtype.mk.{1} BGW.PlaneTree
                                  (fun t =>
                                    @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                      t.size)
                                  (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R)
                                  (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R))).IsVertex
                            u)
                        v)))
                b)))
          (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) := by sorry -- construction hole

/-- The scoop decomposition of a raw boundary map. -/
@[expose] def RawBoundaryMap.scoopSplit :
  {m : Nat} → BGW.RandomMaps.RawBoundaryMap m → BGW.RandomMaps.ScoopData :=
  fun {m} R =>
    @Sigma.mk.{0, 0}
      (@Subtype.{1} BGW.PlaneTree fun t =>
        @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
      (fun t =>
        (b :
            BGW.Looptrees.BlackVertex
              (@Subtype.val.{1} BGW.PlaneTree
                (fun t => @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                t)) →
          BGW.RandomMaps.SimpleFilling
            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
              (BGW.Looptrees.childCount
                (@Subtype.val.{1} BGW.PlaneTree
                  (fun t => @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                  t)
                (@Subtype.val.{1} (List.{0} Nat)
                  (fun u =>
                    (@Subtype.val.{1} BGW.PlaneTree
                          (fun t =>
                            @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                          t).IsVertex
                      u)
                  (@Subtype.val.{1}
                    (@Subtype.val.{1} BGW.PlaneTree
                        (fun t =>
                          @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                        t).Vertex
                    (fun v =>
                      @Odd.{0} Nat Nat.instSemiring
                        (@List.length.{0} Nat
                          (@Subtype.val.{1} (List.{0} Nat)
                            (fun u =>
                              (@Subtype.val.{1} BGW.PlaneTree
                                    (fun t =>
                                      @LE.le.{0} Nat instLENat
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                                    t).IsVertex
                                u)
                            v)))
                    b)))
              (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
      (@Subtype.mk.{1} BGW.PlaneTree
        (fun t => @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
        (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R) (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R))
      fun b =>
      @Subtype.mk.{1} (@Sigma.{0, 0} Nat fun k => BGW.RandomMaps.BoundaryMap k)
        (fun M =>
          And
            (@BGW.RandomMaps.BoundaryMap.IsSimpleBoundary
              (@Sigma.fst.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k) M)
              (@Sigma.snd.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k) M))
            (@Eq.{1} Nat
              (@BGW.RandomMaps.BoundaryMap.perimeter (@Sigma.fst.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k) M)
                (@Sigma.snd.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k) M))
              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                (BGW.Looptrees.childCount
                  (@Subtype.val.{1} BGW.PlaneTree
                    (fun t =>
                      @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                    (@Subtype.mk.{1} BGW.PlaneTree
                      (fun t =>
                        @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                      (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R)
                      (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R)))
                  (@Subtype.val.{1} (List.{0} Nat)
                    (fun u =>
                      (@Subtype.val.{1} BGW.PlaneTree
                            (fun t =>
                              @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                t.size)
                            (@Subtype.mk.{1} BGW.PlaneTree
                              (fun t =>
                                @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                  t.size)
                              (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R)
                              (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R))).IsVertex
                        u)
                    (@Subtype.val.{1}
                      (@Subtype.val.{1} BGW.PlaneTree
                          (fun t =>
                            @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                          (@Subtype.mk.{1} BGW.PlaneTree
                            (fun t =>
                              @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                t.size)
                            (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R)
                            (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R))).Vertex
                      (fun v =>
                        @Odd.{0} Nat Nat.instSemiring
                          (@List.length.{0} Nat
                            (@Subtype.val.{1} (List.{0} Nat)
                              (fun u =>
                                (@Subtype.val.{1} BGW.PlaneTree
                                      (fun t =>
                                        @LE.le.{0} Nat instLENat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                                      (@Subtype.mk.{1} BGW.PlaneTree
                                        (fun t =>
                                          @LE.le.{0} Nat instLENat
                                            (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) t.size)
                                        (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R)
                                        (@BGW.RandomMaps.RawBoundaryMap.two_le_size_scoopTree m R))).IsVertex
                                  u)
                              v)))
                      b)))
                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
        (@Sigma.mk.{0, 0} Nat (fun k => BGW.RandomMaps.BoundaryMap k)
          (@BGW.RandomMaps.RawBoundaryMap.fillingEdges m R
            (@DFunLike.coe.{1, 1, 1}
              (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                (@BGW.RandomMaps.RawBoundaryMap.Component m R))
              (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
              (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
              (@EquivLike.toFunLike.{1, 1, 1}
                (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                (@Equiv.instEquivLike.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
              (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b))
          (@BGW.RandomMaps.RawBoundaryMap.filling m R
            (@DFunLike.coe.{1, 1, 1}
              (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                (@BGW.RandomMaps.RawBoundaryMap.Component m R))
              (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
              (fun x => @BGW.RandomMaps.RawBoundaryMap.Component m R)
              (@EquivLike.toFunLike.{1, 1, 1}
                (Equiv.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R))
                (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                (@BGW.RandomMaps.RawBoundaryMap.Component m R)
                (@Equiv.instEquivLike.{1, 1} (BGW.Looptrees.BlackVertex (@BGW.RandomMaps.RawBoundaryMap.scoopTree m R))
                  (@BGW.RandomMaps.RawBoundaryMap.Component m R)))
              (@BGW.RandomMaps.RawBoundaryMap.componentEquiv m R) b)))
        (@BGW.RandomMaps.RawBoundaryMap.scoopSplit._proof_1 m R b)

/-- Rooted-isomorphic raw maps have the same scoop decomposition. -/
theorem RawBoundaryMap.scoopSplit_eq_of_iso {m : ℕ} (R : RawBoundaryMap m) {S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : R.scoopSplit = S.scoopSplit := by sorry -- construction hole

/-- The scoop decomposition of a boundary map. -/
@[expose] def BoundaryMap.scoopSplit {m : ℕ} : BoundaryMap m → ScoopData :=
  BoundaryMap.elim RawBoundaryMap.scoopSplit fun R _ => R.scoopSplit_eq_of_iso

end BGW.RandomMaps

end
