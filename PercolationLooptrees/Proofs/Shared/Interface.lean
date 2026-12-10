module

public import PercolationLooptrees.Proofs.Shared.DartMapIso
public import PercolationLooptrees.Defs.Percolation
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The percolation interface and reversal of hulls

This file proves the deterministic interface-walk lemmas, the infinitude of both hulls along a
non-periodic interface, and compatibility of the hull construction with colour flip and root
reversal.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees

namespace DartMap

variable {D : Type}

/-- Well-formed, vertex-coloured triangulations all of whose balls are finite planar maps. -/
def IsColTri (X : DartMap D Colour) : Prop :=
  X.IsWellFormed ∧ X.IsVertexColouring ∧
    (∀ d ∈ X.darts, Function.minimalPeriod X.face d = 3) ∧ ∀ r, ∃ b, (X.ball r).IsIsoTo b

end DartMap

namespace Proofs.Interface

open DartMap

variable {D : Type} {X : DartMap D Colour}

private lemma edge_injOn (hX : X.IsWellFormed) : Set.InjOn X.edge X.darts := by
  intro a ha b hb hab
  rw [← hX.edge_edge a ha, ← hX.edge_edge b hb, hab]

private lemma vertex_injOn (hX : X.IsWellFormed) : Set.InjOn X.vertex X.darts := by
  intro a ha b hb hab
  obtain ⟨m, hm, hma⟩ := hX.vertex_periodic a ha
  obtain ⟨n, hn, hnb⟩ := hX.vertex_periodic b hb
  exact Function.IsPeriodicPt.eq_of_apply_eq hma hnb hm hn hab

private lemma face_mem (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) :
    X.face d ∈ X.darts :=
  hX.vertex_mem _ (hX.edge_mem _ hd)

private lemma face_iterate_mem (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) (n : ℕ) :
    X.face^[n] d ∈ X.darts := by
  induction n with
  | zero => exact hd
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact face_mem hX ih

private lemma face_injOn (hX : X.IsWellFormed) : Set.InjOn X.face X.darts := by
  intro a ha b hb hab
  apply edge_injOn hX ha hb
  apply vertex_injOn hX (hX.edge_mem a ha) (hX.edge_mem b hb)
  exact hab

private lemma deco_face (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) :
    X.deco (X.face d) = X.deco (X.edge d) :=
  hX.2.1 _ (hX.1.edge_mem _ hd)

private lemma face_three (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) :
    X.vertex (X.edge (X.face (X.face d))) = d := by
  have h := Function.iterate_minimalPeriod (f := X.face) (x := d)
  rw [hX.2.2.1 d hd] at h
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, id_eq,
    DartMap.face] using h

private lemma sameVertex_refl (d : D) : X.SameVertex d d :=
  ⟨0, rfl⟩

private lemma sameVertex_trans {a b c : D} (hab : X.SameVertex a b) (hbc : X.SameVertex b c) :
    X.SameVertex a c := by
  obtain ⟨m, rfl⟩ := hab
  obtain ⟨n, hn⟩ := hbc
  exact ⟨n + m, by rw [Function.iterate_add_apply, hn]⟩

private lemma sameVertex_symm (hX : X.IsWellFormed) {a b : D} (ha : a ∈ X.darts)
    (hab : X.SameVertex a b) : X.SameVertex b a := by
  obtain ⟨p, hp, hpa⟩ := hX.vertex_periodic a ha
  obtain ⟨k, rfl⟩ := hab
  have hk : k % p < p := Nat.mod_lt _ hp
  have hpa' : Function.IsPeriodicPt X.vertex p a := hpa
  refine ⟨p - k % p, ?_⟩
  rw [← hpa'.iterate_mod_apply k, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hk.le]
  exact hpa

private lemma sameVertex_finite (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) :
    {e | X.SameVertex d e}.Finite := by
  obtain ⟨p, hp, hpd⟩ := hX.vertex_periodic d hd
  apply (Set.finite_range fun k : Fin p => X.vertex^[k.1] d).subset
  intro e he
  obtain ⟨k, rfl⟩ := he
  refine ⟨⟨k % p, Nat.mod_lt _ hp⟩, ?_⟩
  exact (show Function.IsPeriodicPt X.vertex p d from hpd).iterate_mod_apply k

end Proofs.Interface

namespace DartMap

open Proofs.Interface

variable {D : Type} {X : DartMap D Colour}

/-- The interface walk preserves white-to-black darts. -/
theorem interfaceNext_mem (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (hb : X.deco (X.edge d) = .black) :
    X.interfaceNext d ∈ X.darts ∧ X.deco (X.interfaceNext d) = .white ∧
      X.deco (X.edge (X.interfaceNext d)) = .black := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hff : X.face (X.face d) ∈ X.darts := face_mem hX.1 hf
  have hfd : X.deco (X.face d) = .black := (deco_face hX hd).trans hb
  have hletter : X.deco (X.face (X.face d)) = X.interfaceLetter d := by
    rw [deco_face hX hf]
    rfl
  by_cases hl : X.interfaceLetter d = .white
  · simp only [DartMap.interfaceNext, hl, ↓reduceIte]
    refine ⟨hX.1.edge_mem _ hf, hl, ?_⟩
    rw [hX.1.edge_edge _ hf]
    exact hfd
  · have hl' : X.interfaceLetter d = .black := by
      cases h : X.interfaceLetter d with
      | white => exact (hl h).elim
      | black => rfl
    simp only [DartMap.interfaceNext, hl, ↓reduceIte]
    refine ⟨hX.1.edge_mem _ hff, ?_, ?_⟩
    · have ht := face_three hX hd
      have he : X.edge (X.face (X.face d)) ∈ X.darts := hX.1.edge_mem _ hff
      rw [← hX.2.1 _ he, ht]
      exact hw
    · rw [hX.1.edge_edge _ hff, hletter]
      exact hl'

/-- The interface walk is injective on white-to-black darts. -/
theorem interfaceNext_injOn (hX : X.IsColTri) :
    Set.InjOn X.interfaceNext
      {d | d ∈ X.darts ∧ X.deco d = .white ∧ X.deco (X.edge d) = .black} := by
  intro a ha b hb hab
  have hfa : X.face a ∈ X.darts := face_mem hX.1 ha.1
  have hfb : X.face b ∈ X.darts := face_mem hX.1 hb.1
  have hffa : X.face (X.face a) ∈ X.darts := face_mem hX.1 hfa
  have hffb : X.face (X.face b) ∈ X.darts := face_mem hX.1 hfb
  by_cases hla : X.interfaceLetter a = .white <;> by_cases hlb : X.interfaceLetter b = .white
  · simp only [DartMap.interfaceNext, hla, hlb, ↓reduceIte] at hab
    have hf : X.face a = X.face b := edge_injOn hX.1 hfa hfb hab
    exact face_injOn hX.1 ha.1 hb.1 hf
  · simp only [DartMap.interfaceNext, hla, hlb, ↓reduceIte] at hab
    have hf : X.face a = X.face (X.face b) := edge_injOn hX.1 hfa hffb hab
    have h'ab : a = X.face b := face_injOn hX.1 ha.1 hfb hf
    have hcol : X.deco a = X.deco (X.edge b) := by
      rw [h'ab]
      exact deco_face hX hb.1
    simp [ha.2.1, hb.2.2] at hcol
  · simp only [DartMap.interfaceNext, hla, hlb, ↓reduceIte] at hab
    have hf : X.face (X.face a) = X.face b := edge_injOn hX.1 hffa hfb hab
    have h'ab : b = X.face a := face_injOn hX.1 hb.1 hfa hf.symm
    have hcol : X.deco b = X.deco (X.edge a) := by
      rw [h'ab]
      exact deco_face hX ha.1
    simp [hb.2.1, ha.2.2] at hcol
  · simp only [DartMap.interfaceNext, hla, hlb, ↓reduceIte] at hab
    have hff : X.face (X.face a) = X.face (X.face b) := edge_injOn hX.1 hffa hffb hab
    have hf : X.face a = X.face b := face_injOn hX.1 hfa hfb hff
    exact face_injOn hX.1 ha.1 hb.1 hf

end DartMap

namespace Proofs.Interface

open DartMap

variable {D : Type} {X : DartMap D Colour}

private lemma monoStep_flip_white {d d' : D} :
    X.flip.monoStep .white d d' ↔ X.monoStep .black d d' := by
  cases hd : X.deco d <;> cases hd' : X.deco d' <;>
    simp [DartMap.monoStep, DartMap.flip, hd, hd']

private lemma monoStep_flip_black {d d' : D} :
    X.flip.monoStep .black d d' ↔ X.monoStep .white d d' := by
  cases hd : X.deco d <;> cases hd' : X.deco d' <;>
    simp [DartMap.monoStep, DartMap.flip, hd, hd']

private lemma inCluster_flip_white {t d : D} :
    X.flip.InCluster .white t d ↔ X.InCluster .black t d := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail (monoStep_flip_white.mp hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail (monoStep_flip_white.mpr hstep)

private lemma inCluster_flip_black {t d : D} :
    X.flip.InCluster .black t d ↔ X.InCluster .white t d := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail (monoStep_flip_black.mp hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail (monoStep_flip_black.mpr hstep)

private lemma isClusterDart_flip_white {t d : D} :
    X.flip.IsClusterDart .white t d ↔ X.IsClusterDart .black t d := by
  unfold DartMap.IsClusterDart
  change (X.flip.InCluster .white t d ∧ X.flip.InCluster .white t (X.edge d)) ↔ _
  rw [inCluster_flip_white, inCluster_flip_white]

private lemma isClusterDart_flip_black {t d : D} :
    X.flip.IsClusterDart .black t d ↔ X.IsClusterDart .white t d := by
  unfold DartMap.IsClusterDart
  change (X.flip.InCluster .black t d ∧ X.flip.InCluster .black t (X.edge d)) ↔ _
  rw [inCluster_flip_black, inCluster_flip_black]

private lemma exteriorStep_flip_white {t d d' : D} :
    X.flip.exteriorStep .white t d d' ↔ X.exteriorStep .black t d d' := by
  unfold DartMap.exteriorStep
  change (d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.face d = d' ∨ X.face d' = d ∨
      (X.edge d = d' ∧ ¬X.flip.IsClusterDart .white t d))) ↔ _
  rw [isClusterDart_flip_white]

private lemma exteriorStep_flip_black {t d d' : D} :
    X.flip.exteriorStep .black t d d' ↔ X.exteriorStep .white t d d' := by
  unfold DartMap.exteriorStep
  change (d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.face d = d' ∨ X.face d' = d ∨
      (X.edge d = d' ∧ ¬X.flip.IsClusterDart .black t d))) ↔ _
  rw [isClusterDart_flip_black]

private lemma isExterior_flip_white {t d : D} :
    X.flip.IsExterior .white t d ↔ X.IsExterior .black t d := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail (exteriorStep_flip_white.mp hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail (exteriorStep_flip_white.mpr hstep)

private lemma isExterior_flip_black {t d : D} :
    X.flip.IsExterior .black t d ↔ X.IsExterior .white t d := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail (exteriorStep_flip_black.mp hstep)
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail (exteriorStep_flip_black.mpr hstep)

private lemma hullDarts_flip_white (t : D) :
    X.flip.hullDarts .white t = X.hullDarts .black t := by
  ext d
  unfold DartMap.hullDarts
  change (d ∈ X.darts ∧
    (X.flip.IsClusterDart .white t d ∨ ¬X.flip.IsExterior .white t d)) ↔ _
  rw [isClusterDart_flip_white, isExterior_flip_white]
  rfl

private lemma hullDarts_flip_black (t : D) :
    X.flip.hullDarts .black t = X.hullDarts .white t := by
  ext d
  unfold DartMap.hullDarts
  change (d ∈ X.darts ∧
    (X.flip.IsClusterDart .black t d ∨ ¬X.flip.IsExterior .black t d)) ↔ _
  rw [isClusterDart_flip_black, isExterior_flip_black]
  rfl

private lemma hullRoot_flip_white (t : D) :
    X.flip.hullRoot .white t = X.hullRoot .black t := by
  unfold DartMap.hullRoot
  rw [hullDarts_flip_white]
  rfl

private lemma hullRoot_flip_black (t : D) :
    X.flip.hullRoot .black t = X.hullRoot .white t := by
  unfold DartMap.hullRoot
  rw [hullDarts_flip_black]
  rfl

private lemma hullAt_flip_white (t : D) :
    X.flip.hullAt .white t = X.hullAt .black t := by
  unfold DartMap.hullAt
  rw [hullDarts_flip_white, hullRoot_flip_white]
  rfl

private lemma hullAt_flip_black (t : D) :
    X.flip.hullAt .black t = X.hullAt .white t := by
  unfold DartMap.hullAt
  rw [hullDarts_flip_black, hullRoot_flip_black]
  rfl

private lemma hullColouredAt_flip_white (t : D) :
    X.flip.hullColouredAt .white t = (X.hullColouredAt .black t).flip := by
  unfold DartMap.hullColouredAt
  rw [hullDarts_flip_white, hullRoot_flip_white]
  rfl

private lemma hullColouredAt_flip_black (t : D) :
    X.flip.hullColouredAt .black t = (X.hullColouredAt .white t).flip := by
  unfold DartMap.hullColouredAt
  rw [hullDarts_flip_black, hullRoot_flip_black]
  rfl

private lemma hullPerimeterAt_flip_white (t : D) :
    X.flip.hullPerimeterAt .white t = X.hullPerimeterAt .black t := by
  unfold DartMap.hullPerimeterAt
  congr 1
  ext d
  change (d ∈ X.flip.hullDarts .white t ∧ X.flip.IsExterior .white t d) ↔ _
  rw [hullDarts_flip_white, isExterior_flip_white]
  rfl

private lemma hullPerimeterAt_flip_black (t : D) :
    X.flip.hullPerimeterAt .black t = X.hullPerimeterAt .white t := by
  unfold DartMap.hullPerimeterAt
  congr 1
  ext d
  change (d ∈ X.flip.hullDarts .black t ∧ X.flip.IsExterior .black t d) ↔ _
  rw [hullDarts_flip_black, isExterior_flip_black]
  rfl

end Proofs.Interface

namespace DartMap

open Proofs.Interface

variable {D : Type} {X : DartMap D Colour}

/-- Colour flip followed by root reversal interchanges the two hulls and their perimeters. -/
theorem flip_reverse_hulls (hX : X.IsWellFormed) (hn : X.IsNice) :
    X.flip.reverse.IsNice ∧ X.flip.reverse.whiteHull = X.blackHull ∧
      X.flip.reverse.blackHull = X.whiteHull ∧
      X.flip.reverse.whitePerimeter = X.blackPerimeter ∧
      X.flip.reverse.blackPerimeter = X.whitePerimeter ∧
      X.flip.reverse.whiteHullColoured = X.blackHullColoured.flip ∧
      X.flip.reverse.blackHullColoured = X.whiteHullColoured.flip := by
  obtain ⟨ρ, hρ, hd, hw, hb⟩ := hn
  have hroot : X.flip.reverse.root = some (X.edge ρ) := by
    simp [DartMap.reverse, DartMap.flip, hρ]
  have hee : X.edge (X.edge ρ) = ρ := hX.edge_edge ρ hd
  have hnice : X.flip.reverse.IsNice := by
    refine ⟨X.edge ρ, hroot, hX.edge_mem ρ hd, ?_, ?_⟩
    · change (match X.deco (X.edge ρ) with
      | Colour.white => Colour.black | Colour.black => Colour.white) = Colour.white
      rw [hb]
    · change (match X.deco (X.edge (X.edge ρ)) with
        | Colour.white => Colour.black | Colour.black => Colour.white) = Colour.black
      rw [hee, hw]
  refine ⟨hnice, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [DartMap.whiteHull, DartMap.blackHull, hroot, hρ]
    change X.flip.hullAt .white (X.edge ρ) = X.hullAt .black (X.edge ρ)
    exact hullAt_flip_white (X.edge ρ)
  · simp only [DartMap.whiteHull, DartMap.blackHull, hroot, hρ]
    change X.flip.hullAt .black (X.edge (X.edge ρ)) = X.hullAt .white ρ
    rw [hee]
    exact hullAt_flip_black ρ
  · simp only [DartMap.whitePerimeter, DartMap.blackPerimeter, hroot, hρ]
    change X.flip.hullPerimeterAt .white (X.edge ρ) =
      X.hullPerimeterAt .black (X.edge ρ)
    exact hullPerimeterAt_flip_white (X.edge ρ)
  · simp only [DartMap.whitePerimeter, DartMap.blackPerimeter, hroot, hρ]
    change X.flip.hullPerimeterAt .black (X.edge (X.edge ρ)) = X.hullPerimeterAt .white ρ
    rw [hee]
    exact hullPerimeterAt_flip_black ρ
  · simp only [DartMap.whiteHullColoured, DartMap.blackHullColoured, hroot, hρ]
    change X.flip.hullColouredAt .white (X.edge ρ) =
      (X.hullColouredAt .black (X.edge ρ)).flip
    exact hullColouredAt_flip_white (X.edge ρ)
  · simp only [DartMap.whiteHullColoured, DartMap.blackHullColoured, hroot, hρ]
    change X.flip.hullColouredAt .black (X.edge (X.edge ρ)) =
      (X.hullColouredAt .white ρ).flip
    rw [hee]
    exact hullColouredAt_flip_black ρ

end DartMap

namespace Proofs.Interface

open DartMap

variable {D : Type} {X : DartMap D Colour}

private lemma deco_of_inCluster (hX : X.IsColTri) {c : Colour} {t d : D}
    (ht : X.deco t = c) (h : X.InCluster c t d) : X.deco d = c := by
  induction h with
  | refl => exact ht
  | tail h hstep ih =>
      obtain ⟨hd, hd', hstep⟩ := hstep
      rcases hstep with hvd | hvd' | ⟨he, hdc, hd'c⟩
      · calc
          X.deco _ = X.deco (X.vertex _) := congrArg X.deco hvd.symm
          _ = X.deco _ := hX.2.1 _ hd
          _ = c := ih
      · calc
          X.deco _ = X.deco (X.vertex _) := (hX.2.1 _ hd').symm
          _ = X.deco _ := congrArg X.deco hvd'
          _ = c := ih
      · exact hd'c

private lemma nice_root {ρ : D} (hn : X.IsNice) (hρ : X.root = some ρ) :
    ρ ∈ X.darts ∧ X.deco ρ = .white ∧ X.deco (X.edge ρ) = .black := by
  obtain ⟨ρ', hρ', hd, hw, hb⟩ := hn
  rw [hρ] at hρ'
  have hrr : ρ' = ρ := (Option.some.inj hρ').symm
  subst ρ'
  exact ⟨hd, hw, hb⟩

private lemma sameVertex_next_of_black (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts)
    (hl : X.interfaceLetter d = .black) : X.SameVertex d (X.interfaceNext d) := by
  have hff : X.face (X.face d) ∈ X.darts := face_mem hX.1 (face_mem hX.1 hd)
  have he : X.edge (X.face (X.face d)) ∈ X.darts := hX.1.edge_mem _ hff
  simp only [DartMap.interfaceNext, hl]
  apply sameVertex_symm hX.1 he
  refine ⟨1, ?_⟩
  simpa only [Function.iterate_one, id_eq] using face_three hX hd

private lemma sameVertex_edge_next_of_white (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts)
    (hl : X.interfaceLetter d = .white) :
    X.SameVertex (X.edge d) (X.edge (X.interfaceNext d)) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  simp only [DartMap.interfaceNext, hl, ↓reduceIte, hX.1.edge_edge _ hf]
  exact ⟨1, rfl⟩

private lemma whiteCluster_next (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (_hb : X.deco (X.edge d) = .black)
    (hcl : X.InCluster .white ρ d) : X.InCluster .white ρ (X.interfaceNext d) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hff : X.face (X.face d) ∈ X.darts := face_mem hX.1 hf
  have he : X.edge (X.face (X.face d)) ∈ X.darts := hX.1.edge_mem _ hff
  have htri : X.vertex (X.edge (X.face (X.face d))) = d := face_three hX hd
  have hecol : X.deco (X.edge (X.face (X.face d))) = .white := by
    rw [← hX.2.1 _ he, htri]
    exact hw
  have hstep₁ : X.monoStep .white d (X.edge (X.face (X.face d))) :=
    ⟨hd, he, Or.inr (Or.inl htri)⟩
  by_cases hl : X.interfaceLetter d = .white
  · have hffcol : X.deco (X.face (X.face d)) = .white := by
      rw [deco_face hX hf]
      exact hl
    have hstep₂ : X.monoStep .white (X.edge (X.face (X.face d))) (X.face (X.face d)) :=
      ⟨he, hff, Or.inr (Or.inr ⟨hX.1.edge_edge _ hff, hecol, hffcol⟩)⟩
    have hstep₃ : X.monoStep .white (X.face (X.face d)) (X.edge (X.face d)) :=
      ⟨hff, hX.1.edge_mem _ hf, Or.inr (Or.inl rfl)⟩
    simpa only [DartMap.InCluster, DartMap.interfaceNext, hl, ↓reduceIte] using
      ((hcl.tail hstep₁).tail hstep₂).tail hstep₃
  · simpa only [DartMap.InCluster, DartMap.interfaceNext, hl, ↓reduceIte] using hcl.tail hstep₁

private lemma blackCluster_next (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (_hw : X.deco d = .white) (hb : X.deco (X.edge d) = .black)
    (hcl : X.InCluster .black (X.edge ρ) (X.edge d)) :
    X.InCluster .black (X.edge ρ) (X.edge (X.interfaceNext d)) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hstep₁ : X.monoStep .black (X.edge d) (X.face d) :=
    ⟨hX.1.edge_mem _ hd, hf, Or.inl rfl⟩
  have hfd : X.deco (X.face d) = .black := (deco_face hX hd).trans hb
  by_cases hl : X.interfaceLetter d = .white
  · simpa only [DartMap.InCluster, DartMap.interfaceNext, hl, ↓reduceIte,
      hX.1.edge_edge _ hf] using hcl.tail hstep₁
  · have hl' : X.interfaceLetter d = .black := by
      cases h : X.interfaceLetter d with
      | white => exact (hl h).elim
      | black => rfl
    have he : X.edge (X.face d) ∈ X.darts := hX.1.edge_mem _ hf
    have hecol : X.deco (X.edge (X.face d)) = .black := hl'
    have hstep₂ : X.monoStep .black (X.face d) (X.edge (X.face d)) :=
      ⟨hf, he, Or.inr (Or.inr ⟨rfl, hfd, hecol⟩)⟩
    have hstep₃ : X.monoStep .black (X.edge (X.face d)) (X.face (X.face d)) :=
      ⟨he, face_mem hX.1 hf, Or.inl rfl⟩
    simpa only [DartMap.InCluster, DartMap.interfaceNext, hl, ↓reduceIte,
      hX.1.edge_edge _ (face_mem hX.1 hf)] using
      ((hcl.tail hstep₁).tail hstep₂).tail hstep₃

private lemma exterior_face (hX : X.IsColTri) {c : Colour} {t d : D} (hd : d ∈ X.darts)
    (h : X.IsExterior c t d) : X.IsExterior c t (X.face d) :=
  h.tail ⟨hd, face_mem hX.1 hd, Or.inl rfl⟩

private lemma exterior_cross_to_d (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (hρw : X.deco (X.edge ρ) = .black)
    (h : X.IsExterior .black (X.edge ρ) (X.edge d)) : X.IsExterior .black (X.edge ρ) d := by
  have hee : X.edge (X.edge d) = d := hX.1.edge_edge d hd
  have hnc : ¬X.IsClusterDart .black (X.edge ρ) (X.edge d) := by
    intro hc
    have hcol := deco_of_inCluster hX hρw (hee ▸ hc.2)
    rw [hw] at hcol
    cases hcol
  exact h.tail ⟨hX.1.edge_mem _ hd, hd, Or.inr (Or.inr ⟨hee, hnc⟩)⟩

private lemma whiteExterior_next (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (_hw : X.deco d = .white) (hb : X.deco (X.edge d) = .black)
    (hρw : X.deco ρ = .white) (h : X.IsExterior .white ρ d) :
    X.IsExterior .white ρ (X.interfaceNext d) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hff : X.face (X.face d) ∈ X.darts := face_mem hX.1 hf
  have h₁ : X.IsExterior .white ρ (X.face d) := exterior_face hX hd h
  have h₂ : X.IsExterior .white ρ (X.face (X.face d)) := exterior_face hX hf h₁
  by_cases hl : X.interfaceLetter d = .white
  · have hnc : ¬X.IsClusterDart .white ρ (X.face d) := by
      intro hc
      have hcol := deco_of_inCluster hX hρw hc.1
      rw [deco_face hX hd, hb] at hcol
      cases hcol
    have hcross : X.IsExterior .white ρ (X.edge (X.face d)) :=
      h₁.tail ⟨hf, hX.1.edge_mem _ hf, Or.inr (Or.inr ⟨rfl, hnc⟩)⟩
    simpa only [DartMap.interfaceNext, hl, ↓reduceIte] using hcross
  · have hl' : X.interfaceLetter d = .black := by
      cases h : X.interfaceLetter d with
      | white => exact (hl h).elim
      | black => rfl
    have hnc : ¬X.IsClusterDart .white ρ (X.face (X.face d)) := by
      intro hc
      have hcol := deco_of_inCluster hX hρw hc.1
      rw [deco_face hX hf, show X.deco (X.edge (X.face d)) = .black from hl'] at hcol
      cases hcol
    have hcross : X.IsExterior .white ρ (X.edge (X.face (X.face d))) :=
      h₂.tail ⟨hff, hX.1.edge_mem _ hff, Or.inr (Or.inr ⟨rfl, hnc⟩)⟩
    simpa only [DartMap.interfaceNext, hl, ↓reduceIte] using hcross

private lemma blackExterior_next (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (_hb : X.deco (X.edge d) = .black)
    (hρb : X.deco (X.edge ρ) = .black)
    (h : X.IsExterior .black (X.edge ρ) (X.edge d)) :
    X.IsExterior .black (X.edge ρ) (X.edge (X.interfaceNext d)) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have h₀ : X.IsExterior .black (X.edge ρ) d := exterior_cross_to_d hX hd hw hρb h
  have h₁ : X.IsExterior .black (X.edge ρ) (X.face d) := exterior_face hX hd h₀
  have h₂ : X.IsExterior .black (X.edge ρ) (X.face (X.face d)) := exterior_face hX hf h₁
  by_cases hl : X.interfaceLetter d = .white
  · simpa only [DartMap.interfaceNext, hl, ↓reduceIte, hX.1.edge_edge _ hf] using h₁
  · simpa only [DartMap.interfaceNext, hl, ↓reduceIte,
      hX.1.edge_edge _ (face_mem hX.1 hf)] using h₂

private lemma interface_iterates (hX : X.IsColTri) {ρ : D} (hn : X.IsNice)
    (hρ : X.root = some ρ) (n : ℕ) :
    X.interfaceNext^[n] ρ ∈ X.darts ∧ X.deco (X.interfaceNext^[n] ρ) = .white ∧
      X.deco (X.edge (X.interfaceNext^[n] ρ)) = .black := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply, id_eq] using nice_root hn hρ
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact interfaceNext_mem hX ih.1 ih.2.1 ih.2.2

private lemma interface_iterates_injective (hX : X.IsColTri) {ρ : D} (hn : X.IsNice)
    (hρ : X.root = some ρ) (h : Function.minimalPeriod X.interfaceNext ρ = 0) :
    Function.Injective (fun n => X.interfaceNext^[n] ρ) := by
  have hS := interface_iterates hX hn hρ
  have cancel : ∀ k p q : ℕ,
      X.interfaceNext^[k] (X.interfaceNext^[p] ρ) =
        X.interfaceNext^[k] (X.interfaceNext^[q] ρ) →
      X.interfaceNext^[p] ρ = X.interfaceNext^[q] ρ := by
    intro k
    induction k with
    | zero => intro p q heq; exact heq
    | succ k ih =>
        intro p q heq
        apply ih
        apply interfaceNext_injOn hX
        · change X.interfaceNext^[k] (X.interfaceNext^[p] ρ) ∈ X.darts ∧
            X.deco (X.interfaceNext^[k] (X.interfaceNext^[p] ρ)) = .white ∧
            X.deco (X.edge (X.interfaceNext^[k] (X.interfaceNext^[p] ρ))) = .black
          simpa only [← Function.iterate_add_apply] using hS (k + p)
        · change X.interfaceNext^[k] (X.interfaceNext^[q] ρ) ∈ X.darts ∧
            X.deco (X.interfaceNext^[k] (X.interfaceNext^[q] ρ)) = .white ∧
            X.deco (X.edge (X.interfaceNext^[k] (X.interfaceNext^[q] ρ))) = .black
          simpa only [← Function.iterate_add_apply] using hS (k + q)
        · simpa only [Function.iterate_succ_apply'] using heq
  intro m n heq
  by_contra hmn
  rcases Nat.lt_or_ge m n with hlt | hge
  · have heq' : X.interfaceNext^[m] (X.interfaceNext^[0] ρ) =
        X.interfaceNext^[m] (X.interfaceNext^[n - m] ρ) := by
      calc
        X.interfaceNext^[m] (X.interfaceNext^[0] ρ) = X.interfaceNext^[m] ρ := by simp
        _ = X.interfaceNext^[n] ρ := heq
        _ = X.interfaceNext^[m + (n - m)] ρ := by rw [Nat.add_sub_of_le hlt.le]
        _ = X.interfaceNext^[m] (X.interfaceNext^[n - m] ρ) :=
          Function.iterate_add_apply X.interfaceNext m (n - m) ρ
    have hp : ρ = X.interfaceNext^[n - m] ρ := by
      simpa only [Function.iterate_zero_apply, id_eq] using cancel m 0 (n - m) heq'
    have hper : Function.IsPeriodicPt X.interfaceNext (n - m) ρ := hp.symm
    have hpos := hper.minimalPeriod_pos (Nat.sub_pos_of_lt hlt)
    omega
  · have hnm : n < m := Nat.lt_of_le_of_ne hge (Ne.symm hmn)
    have heq' : X.interfaceNext^[n] (X.interfaceNext^[0] ρ) =
        X.interfaceNext^[n] (X.interfaceNext^[m - n] ρ) := by
      calc
        X.interfaceNext^[n] (X.interfaceNext^[0] ρ) = X.interfaceNext^[n] ρ := by simp
        _ = X.interfaceNext^[m] ρ := heq.symm
        _ = X.interfaceNext^[n + (m - n)] ρ := by rw [Nat.add_sub_of_le hnm.le]
        _ = X.interfaceNext^[n] (X.interfaceNext^[m - n] ρ) :=
          Function.iterate_add_apply X.interfaceNext n (m - n) ρ
    have hp : ρ = X.interfaceNext^[m - n] ρ := by
      simpa only [Function.iterate_zero_apply, id_eq] using cancel n 0 (m - n) heq'
    have hper : Function.IsPeriodicPt X.interfaceNext (m - n) ρ := hp.symm
    have hpos := hper.minimalPeriod_pos (Nat.sub_pos_of_lt hnm)
    omega

private lemma infinite_letters (hX : X.IsColTri) {ρ : D} {a : ℕ → D}
    (ha : ∀ n, a n ∈ X.darts) (hinf : (Set.range a).Infinite) (c : Colour)
    (hstep : ∀ n, X.interfaceLetter (X.interfaceNext^[n] ρ) ≠ c → X.SameVertex (a n) (a (n + 1))) :
    {n | X.interfaceLetter (X.interfaceNext^[n] ρ) = c}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hlater : ∀ n ≥ N + 1, X.SameVertex (a (N + 1)) (a n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact sameVertex_refl _
    | succ n hn ih =>
        apply sameVertex_trans ih
        apply hstep
        intro hl
        have hnN : n ≤ N := hN hl
        omega
  have hsub : Set.range a ⊆
      Set.range (fun k : Fin (N + 1) => a k.1) ∪ {e | X.SameVertex (a (N + 1)) e} := by
    rintro d ⟨n, rfl⟩
    by_cases hn : n < N + 1
    · exact Or.inl ⟨⟨n, hn⟩, rfl⟩
    · exact Or.inr (hlater n (Nat.le_of_not_gt hn))
  exact hinf (((Set.finite_range _).union (sameVertex_finite hX.1 (ha (N + 1)))).subset hsub)

private lemma white_boundary_cluster (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (hl : X.interfaceLetter d = .white)
    (hcl : X.InCluster .white ρ d) : X.IsClusterDart .white ρ (X.face (X.face d)) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hff : X.face (X.face d) ∈ X.darts := face_mem hX.1 hf
  have he : X.edge (X.face (X.face d)) ∈ X.darts := hX.1.edge_mem _ hff
  have htri : X.vertex (X.edge (X.face (X.face d))) = d := face_three hX hd
  have hecol : X.deco (X.edge (X.face (X.face d))) = .white := by
    rw [← hX.2.1 _ he, htri]
    exact hw
  have hffcol : X.deco (X.face (X.face d)) = .white := by
    rw [deco_face hX hf]
    exact hl
  have hstep₁ : X.monoStep .white d (X.edge (X.face (X.face d))) :=
    ⟨hd, he, Or.inr (Or.inl htri)⟩
  have hstep₂ : X.monoStep .white (X.edge (X.face (X.face d))) (X.face (X.face d)) :=
    ⟨he, hff, Or.inr (Or.inr ⟨hX.1.edge_edge _ hff, hecol, hffcol⟩)⟩
  exact ⟨(hcl.tail hstep₁).tail hstep₂, hcl.tail hstep₁⟩

private lemma black_boundary_cluster (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hb : X.deco (X.edge d) = .black) (hl : X.interfaceLetter d = .black)
    (hcl : X.InCluster .black (X.edge ρ) (X.edge d)) :
    X.IsClusterDart .black (X.edge ρ) (X.face d) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have he : X.edge (X.face d) ∈ X.darts := hX.1.edge_mem _ hf
  have hfd : X.deco (X.face d) = .black := (deco_face hX hd).trans hb
  have hecol : X.deco (X.edge (X.face d)) = .black := hl
  have hstep₁ : X.monoStep .black (X.edge d) (X.face d) :=
    ⟨hX.1.edge_mem _ hd, hf, Or.inl rfl⟩
  have hstep₂ : X.monoStep .black (X.face d) (X.edge (X.face d)) :=
    ⟨hf, he, Or.inr (Or.inr ⟨rfl, hfd, hecol⟩)⟩
  exact ⟨hcl.tail hstep₁, (hcl.tail hstep₁).tail hstep₂⟩

end Proofs.Interface

namespace DartMap

open Proofs.Interface

variable {D : Type} {X : DartMap D Colour}

/-- A non-periodic interface forces both perimeters and both hulls to be infinite. -/
theorem infinite_interface (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ) (h : Function.minimalPeriod X.interfaceNext ρ = 0) :
    X.whitePerimeter = ⊤ ∧ X.blackPerimeter = ⊤ ∧ ¬X.whiteHull.darts.Finite ∧
      ¬X.blackHull.darts.Finite := by
  let a : ℕ → D := fun n => X.interfaceNext^[n] ρ
  have hroot := nice_root hn hρ
  have hS : ∀ n, a n ∈ X.darts ∧ X.deco (a n) = .white ∧ X.deco (X.edge (a n)) = .black :=
    interface_iterates hX hn hρ
  have hinj : Function.Injective a := interface_iterates_injective hX hn hρ h
  have hrange : (Set.range a).Infinite := Set.infinite_range_of_injective hinj
  have hedgeinj : Function.Injective (fun n => X.edge (a n)) := by
    intro m n heq
    apply hinj
    exact edge_injOn hX.1 (hS m).1 (hS n).1 heq
  have hedgerange : (Set.range fun n => X.edge (a n)).Infinite :=
    Set.infinite_range_of_injective hedgeinj
  have hwletters : {n | X.interfaceLetter (a n) = .white}.Infinite := by
    apply infinite_letters hX (fun n => (hS n).1) hrange .white
    intro n hl
    have hl' : X.interfaceLetter (a n) = .black := by
      cases h' : X.interfaceLetter (a n) with
      | white => exact (hl h').elim
      | black => rfl
    simpa only [a, Function.iterate_succ_apply'] using
      sameVertex_next_of_black hX (hS n).1 hl'
  have hbletters : {n | X.interfaceLetter (a n) = .black}.Infinite := by
    apply infinite_letters hX (fun n => hX.1.edge_mem _ (hS n).1) hedgerange .black
    intro n hl
    have hl' : X.interfaceLetter (a n) = .white := by
      cases h' : X.interfaceLetter (a n) with
      | white => rfl
      | black => exact (hl h').elim
    simpa only [a, Function.iterate_succ_apply'] using
      sameVertex_edge_next_of_white hX (hS n).1 hl'
  have hwcluster : ∀ n, X.InCluster .white ρ (a n) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih =>
        rw [show a (n + 1) = X.interfaceNext (a n) from Function.iterate_succ_apply' _ _ _]
        exact whiteCluster_next hX (hS n).1 (hS n).2.1 (hS n).2.2 ih
  have hbcluster : ∀ n, X.InCluster .black (X.edge ρ) (X.edge (a n)) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih =>
        rw [show a (n + 1) = X.interfaceNext (a n) from Function.iterate_succ_apply' _ _ _]
        exact blackCluster_next hX (hS n).1 (hS n).2.1 (hS n).2.2 ih
  have hwext : ∀ n, X.IsExterior .white ρ (a n) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih =>
        rw [show a (n + 1) = X.interfaceNext (a n) from Function.iterate_succ_apply' _ _ _]
        exact whiteExterior_next hX (hS n).1 (hS n).2.1 (hS n).2.2 hroot.2.1 ih
  have hbext : ∀ n, X.IsExterior .black (X.edge ρ) (X.edge (a n)) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih =>
        rw [show a (n + 1) = X.interfaceNext (a n) from Function.iterate_succ_apply' _ _ _]
        exact blackExterior_next hX (hS n).1 (hS n).2.1 (hS n).2.2 hroot.2.2 ih
  have hwmap : Set.MapsTo (fun n => X.face (X.face (a n)))
      {n | X.interfaceLetter (a n) = .white}
      {d | d ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ d} := by
    intro n hl
    have hf : X.face (a n) ∈ X.darts := face_mem hX.1 (hS n).1
    have hff : X.face (X.face (a n)) ∈ X.darts := face_mem hX.1 hf
    refine ⟨⟨hff, Or.inl (white_boundary_cluster hX (hS n).1 (hS n).2.1 hl (hwcluster n))⟩, ?_⟩
    exact exterior_face hX hf (exterior_face hX (hS n).1 (hwext n))
  have hbmap : Set.MapsTo (fun n => X.face (a n))
      {n | X.interfaceLetter (a n) = .black}
      {d | d ∈ X.hullDarts .black (X.edge ρ) ∧ X.IsExterior .black (X.edge ρ) d} := by
    intro n hl
    have hf : X.face (a n) ∈ X.darts := face_mem hX.1 (hS n).1
    refine ⟨⟨hf, Or.inl (black_boundary_cluster hX (hS n).1 (hS n).2.2 hl (hbcluster n))⟩, ?_⟩
    exact exterior_face hX (hS n).1 (exterior_cross_to_d hX (hS n).1 (hS n).2.1 hroot.2.2 (hbext n))
  have hwinj : Set.InjOn (fun n => X.face (X.face (a n)))
      {n | X.interfaceLetter (a n) = .white} := by
    intro m hm n hn heq
    apply hinj
    apply face_injOn hX.1 (hS m).1 (hS n).1
    exact face_injOn hX.1 (face_mem hX.1 (hS m).1) (face_mem hX.1 (hS n).1) heq
  have hbinj : Set.InjOn (fun n => X.face (a n))
      {n | X.interfaceLetter (a n) = .black} := by
    intro m hm n hn heq
    apply hinj
    exact face_injOn hX.1 (hS m).1 (hS n).1 heq
  have hwp : {d | d ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ d}.Infinite :=
    Set.infinite_of_injOn_mapsTo hwinj hwmap hwletters
  have hbp : {d | d ∈ X.hullDarts .black (X.edge ρ) ∧ X.IsExterior .black (X.edge ρ) d}.Infinite :=
    Set.infinite_of_injOn_mapsTo hbinj hbmap hbletters
  have hwtop : X.whitePerimeter = ⊤ := by
    simp only [DartMap.whitePerimeter, hρ, DartMap.hullPerimeterAt, Set.encard_eq_top_iff]
    exact hwp
  have hbtop : X.blackPerimeter = ⊤ := by
    simp only [DartMap.blackPerimeter, hρ, DartMap.hullPerimeterAt, Set.encard_eq_top_iff]
    exact hbp
  refine ⟨hwtop, hbtop, ?_, ?_⟩
  · simp only [DartMap.whiteHull, hρ, DartMap.hullAt]
    exact hwp.mono fun d hd => hd.1
  · simp only [DartMap.blackHull, hρ, DartMap.hullAt]
    exact hbp.mono fun d hd => hd.1

/-- If a hull or perimeter is finite, the root interface is periodic. -/
theorem interface_periodic (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ)
    (hfin : X.whiteHull.darts.Finite ∨ X.blackHull.darts.Finite ∨ X.whitePerimeter ≠ ⊤ ∨
      X.blackPerimeter ≠ ⊤) :
    0 < Function.minimalPeriod X.interfaceNext ρ := by
  by_contra hp
  have hz : Function.minimalPeriod X.interfaceNext ρ = 0 := Nat.eq_zero_of_not_pos hp
  obtain ⟨hwp, hbp, hwf, hbf⟩ := infinite_interface hX hn hρ hz
  rcases hfin with hw | hb | hwp' | hbp'
  · exact hwf hw
  · exact hbf hb
  · exact hwp' hwp
  · exact hbp' hbp

end DartMap

end PercolationLooptrees
