module

public import PercolationLooptrees.Proofs.Shared.Interface
public import PercolationLooptrees.Proofs.Shared.RealizationBasics
public import PercolationLooptrees.Proofs.Shared.Flip
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Triangulation limits and elementary perimeter facts

This module identifies finite coloured sphere triangulations with their dart-map model, proves the
corresponding property for every realization of a triangulation limit, and records the elementary
perimeter consequences used by the hull arguments.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees

namespace Proofs.TriangulationLimit

/-- The cycle through a point of a finite permutation has cardinality its minimal period. -/
private lemma minimalPeriod_eq_natCard_sameCycle {D : Type} [Finite D]
    (p : Equiv.Perm D) (d : D) :
    Function.minimalPeriod p d = Nat.card {e // p.SameCycle d e} := by
  let e : MulAction.orbit (Subgroup.zpowers p) d ≃ {x // p.SameCycle d x} :=
    Equiv.subtypeEquivRight fun x => by
      constructor
      · intro hx
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hx
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp g.2
        refine ⟨z, ?_⟩
        rw [← hg]
        change (p ^ z) d = (g : Equiv.Perm D) d
        rw [hz]
      · rintro ⟨z, hz⟩
        apply MulAction.mem_orbit_iff.mpr
        refine ⟨⟨p ^ z, Subgroup.zpow_mem_zpowers p z⟩, ?_⟩
        exact hz
  let _ : Fintype (MulAction.orbit (Subgroup.zpowers p) d) := Fintype.ofFinite _
  calc
    Function.minimalPeriod p d = Fintype.card (MulAction.orbit (Subgroup.zpowers p) d) :=
      MulAction.minimalPeriod_eq_card p d
    _ = Nat.card (MulAction.orbit (Subgroup.zpowers p) d) := Nat.card_eq_fintype_card.symm
    _ = Nat.card {x // p.SameCycle d x} := Nat.card_congr e

/-- The degree of the face containing a dart is the minimal period of the face map at that dart. -/
private lemma minimalPeriod_face_eq_faceDegree {m : ℕ} (R : RawBoundaryMap m)
    (d : Fin (2 * m)) :
    Function.minimalPeriod (DartMap.ofRawMap R (fun _ => Colour.white)).face d =
      R.rotation.faceDegree (orbit R.rotation.facePerm d) := by
  rw [show (DartMap.ofRawMap R (fun _ => Colour.white)).face = R.rotation.facePerm from rfl]
  rw [minimalPeriod_eq_natCard_sameCycle]
  let R' : RawBoundaryMap m := {R with rootDart := R.rotation.edge d}
  have he : R'.externalFace = orbit R.rotation.facePerm d := by
    change orbit R.rotation.facePerm (R.rotation.edge (R.rotation.edge d)) = _
    rw [R.rotation.edge_involutive]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun e => by
    have h := R'.orbit_eq_externalFace_iff e
    rw [he] at h
    change R.rotation.facePerm.SameCycle d e ↔ orbit R.rotation.facePerm e =
      orbit R.rotation.facePerm d
    simpa only [R', RawBoundaryMap.IsExternal, R.rotation.edge_involutive] using h.symm

/-- All face degrees of a raw sphere triangulation are three. -/
private lemma raw_all_faceDegrees_eq_three {m : ℕ} {R : RawBoundaryMap m}
    (h : IsSphereTriangulation (some ⟨m, BoundaryMap.ofRaw R⟩)) :
    ∀ f, R.rotation.faceDegree f = 3 := by
  intro f
  by_cases hf : f = R.externalFace
  · subst f
    rw [← R.perimeter_eq_faceDegree]
    exact (BoundaryMap.perimeter_ofRaw R).symm.trans
      ((ExposureBoundaryMap.perimeter_some _).symm.trans h.2)
  · exact BoundaryMap.isTriangulation_ofRaw R |>.mp h.1 f hf

private lemma ofRaw_chosenRaw {m : ℕ} (M : BoundaryMap m) :
    BoundaryMap.ofRaw (chosenRaw M) = M :=
  Function.surjInv_eq BoundaryMap.ofRaw_surjective M

private lemma face_mem {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) : X.face d ∈ X.darts :=
  hX.vertex_mem _ (hX.edge_mem _ hd)

private lemma deco_face {D : Type} {X : DartMap D Colour}
    (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) :
    X.deco (X.face d) = X.deco (X.edge d) :=
  hX.2.1 _ (hX.1.edge_mem _ hd)

private lemma face_three {D : Type} {X : DartMap D Colour}
    (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) :
    X.vertex (X.edge (X.face (X.face d))) = d := by
  have h := Function.iterate_minimalPeriod (f := X.face) (x := d)
  rw [hX.2.2.1 d hd] at h
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, id_eq,
    DartMap.face] using h

private lemma deco_of_inCluster {D : Type} {X : DartMap D Colour}
    (hX : X.IsColTri) {c : Colour} {t d : D}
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

private lemma vertex_iterate_mem {D α : Type} {X : DartMap D α}
    (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) (n : ℕ) :
    X.vertex^[n] d ∈ X.darts := by
  induction n with
  | zero => exact hd
  | succ n ih => simpa only [Function.iterate_succ_apply'] using hX.vertex_mem _ ih

private lemma deco_vertex_iterate {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) (hc : X.IsVertexColouring) {d : D} (hd : d ∈ X.darts) (n : ℕ) :
    X.deco (X.vertex^[n] d) = X.deco d := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hc _ (vertex_iterate_mem hX hd n)).trans ih

private lemma isVertexColouring_ball {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) (hc : X.IsVertexColouring) (r : ℕ) :
    (X.ball r).IsVertexColouring := by
  intro d hd
  change X.deco (firstReturn X.vertex (X.ballDarts r) d) = X.deco d
  have hex : ∃ k : ℕ, X.vertex^[k + 1] d ∈ X.ballDarts r := by
    obtain ⟨k, hk, hkeq⟩ := hX.vertex_periodic d
      ((Proofs.SubmapPlanar.mem_ballDarts X r d).mp hd).1
    refine ⟨k - 1, ?_⟩
    rw [Nat.sub_add_cancel hk, hkeq]
    exact hd
  obtain ⟨k, -, hkS, -, hfr⟩ := Proofs.SubmapPlanar.firstReturn_spec hex
  rw [hfr]
  exact deco_vertex_iterate hX hc ((Proofs.SubmapPlanar.mem_ballDarts X r d).mp hd).1 k

private lemma sameVertex_trans {D α : Type} {X : DartMap D α} {a b c : D}
    (hab : X.SameVertex a b) (hbc : X.SameVertex b c) : X.SameVertex a c := by
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  refine ⟨j + i, ?_⟩
  rw [Function.iterate_add_apply, hi, hj]

private lemma sameVertex_mem_darts {D α : Type} {X : DartMap D α}
    (hX : X.IsWellFormed) {d e : D} (hd : d ∈ X.darts) (hde : X.SameVertex d e) :
    e ∈ X.darts := by
  obtain ⟨k, hk⟩ := hde
  rw [← hk]
  exact vertex_iterate_mem hX hd k

private lemma sameVertex_mem_reach {D α : Type} {X : DartMap D α}
    (hX : X.IsWellFormed) {n : ℕ} {d e : D} (hd : d ∈ X.reach n)
    (hde : X.SameVertex d e) : e ∈ X.reach n := by
  induction n generalizing d e with
  | zero =>
      rcases hd with ⟨hd, ρ, hρ, hρd⟩
      exact ⟨sameVertex_mem_darts hX hd hde, ρ, hρ, sameVertex_trans hρd hde⟩
  | succ n ih =>
      rcases hd with hd | ⟨hd, d', hd', hd'd⟩
      · exact Or.inl (ih hd hde)
      · exact Or.inr ⟨sameVertex_mem_darts hX hd hde, d', hd', sameVertex_trans hd'd hde⟩

private lemma vertex_mem_reach {D α : Type} {X : DartMap D α}
    (hX : X.IsWellFormed) {n : ℕ} {d : D} (hd : d ∈ X.reach n) : X.vertex d ∈ X.reach n :=
  sameVertex_mem_reach hX hd ⟨1, rfl⟩

private lemma edge_mem_reach_succ {D α : Type} {X : DartMap D α}
    (hX : X.IsWellFormed) {n : ℕ} {d : D} (hd : d ∈ X.reach n) :
    X.edge d ∈ X.reach (n + 1) := by
  exact Or.inr ⟨hX.edge_mem _ (Proofs.SubmapPlanar.reach_subset_darts X n hd), d, hd, 0, rfl⟩

private lemma face_mem_reach_succ {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) {n : ℕ} {d : D} (hd : d ∈ X.reach n) :
    X.face d ∈ X.reach (n + 1) :=
  vertex_mem_reach hX (edge_mem_reach_succ hX hd)

private lemma face_iterate_mem_reach_add {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) {n : ℕ} {d : D} (hd : d ∈ X.reach n) (k : ℕ) :
    X.face^[k] d ∈ X.reach (n + k) := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      simpa only [Nat.add_succ] using face_mem_reach_succ hX ih

private lemma face_iterate_mem_ball_four {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) {n : ℕ} {d : D} (hd : d ∈ X.reach n) {k : ℕ} (hk : k ≤ 3) :
    X.face^[k] d ∈ X.ballDarts (n + 4) := by
  have hreach := face_iterate_mem_reach_add hX hd k
  exact (Proofs.SubmapPlanar.mem_ballDarts X (n + 4) _).mpr
    ⟨Proofs.SubmapPlanar.reach_subset_darts X (n + k) hreach, n + k, by omega, Or.inl hreach⟩

private lemma ball_vertex_eq_of_mem {D α : Type} {X : DartMap D α}
    {r : ℕ} {d : D} (_hd : d ∈ X.ballDarts r) (hvd : X.vertex d ∈ X.ballDarts r) :
    (X.ball r).vertex d = X.vertex d := by
  change firstReturn X.vertex (X.ballDarts r) d = X.vertex d
  apply Proofs.SubmapPlanar.firstReturn_eq_iterate (k := 1) one_pos
  · simpa only [Function.iterate_one] using hvd
  · intro j hj hj1
    omega

private lemma edge_mem_ballDarts' {D α : Type} {X : DartMap D α}
    (hX : X.IsWellFormed) {r : ℕ} {d : D} (hd : d ∈ X.ballDarts r) :
    X.edge d ∈ X.ballDarts r := by
  rcases (Proofs.SubmapPlanar.mem_ballDarts X r d).mp hd with ⟨hdD, n, hn, hdreach | hdreach⟩
  · exact (Proofs.SubmapPlanar.mem_ballDarts X r _).mpr
      ⟨hX.edge_mem _ hdD, n, hn, Or.inr (by rwa [hX.edge_edge d hdD])⟩
  · exact (Proofs.SubmapPlanar.mem_ballDarts X r _).mpr
      ⟨hX.edge_mem _ hdD, n, hn, Or.inl hdreach⟩

private lemma ball_face_eq_of_mem {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) {r : ℕ} {d : D} (hd : d ∈ X.ballDarts r)
    (hfd : X.face d ∈ X.ballDarts r) : (X.ball r).face d = X.face d := by
  exact ball_vertex_eq_of_mem (edge_mem_ballDarts' hX hd) hfd

private lemma ball_face_iterates_eq_of_forall_mem {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) {r : ℕ} {d : D} {K : ℕ}
    (hmem : ∀ k ≤ K, X.face^[k] d ∈ X.ballDarts r) :
    ∀ k ≤ K, (X.ball r).face^[k] d = X.face^[k] d := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      apply ball_face_eq_of_mem hX (hmem k (by omega))
      simpa only [Function.iterate_succ_apply'] using hmem (k + 1) hk

/-- Two dart maps representing the same ball type are isomorphic. -/
lemma isIsomorphic_of_common_isIsoTo {D D' α : Type} {A : DartMap D α} {B : DartMap D' α}
    {b : BallType α} [Nonempty D'] (ha : A.IsIsoTo b) (hb : B.IsIsoTo b) : A.IsIsomorphic B := by
  rcases b with ⟨shape, κ⟩
  cases shape with
  | none =>
      refine ⟨fun _ => Classical.arbitrary D', ?_, ?_, ?_⟩
      · rw [ha.2, hb.2]
        refine ⟨?_, ?_, ?_⟩
        · intro d hd
          exact hd.elim
        · intro a ha b hb hab
          exact ha.elim
        · intro d hd
          exact hd.elim
      · rw [ha.1, hb.1]
        rfl
      · intro d hd
        rw [ha.2] at hd
        exact hd.elim
  | some shape =>
      rcases shape with ⟨m, M⟩
      let Z := DartMap.ofRawMap (chosenRaw M) κ
      have hZA : Z.IsIsomorphic A := DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw ha
      have hZB : Z.IsIsomorphic B := DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hb
      let _ : Nonempty (Fin (2 * m)) := ⟨(chosenRaw M).rootDart⟩
      exact (hZA.symm (DartMap.ofRawMap_isWellFormed _ _).isClosed).trans hZB

private lemma vertex_iterate_mem_closed {D α : Type} {A : DartMap D α}
    (hA : A.IsClosed) {d : D} (hd : d ∈ A.darts) (n : ℕ) :
    A.vertex^[n] d ∈ A.darts := by
  induction n with
  | zero => exact hd
  | succ n ih => simpa only [Function.iterate_succ_apply'] using hA.vertex_mem _ ih

private lemma map_vertex_iterate {D D' α : Type} {A : DartMap D α} {B : DartMap D' α}
    {f : D → D'} (hfcomm : ∀ d ∈ A.darts, f (A.edge d) = B.edge (f d) ∧
      f (A.vertex d) = B.vertex (f d) ∧ B.deco (f d) = A.deco d)
    (hA : A.IsClosed) {d : D} (hd : d ∈ A.darts) (n : ℕ) :
    f (A.vertex^[n] d) = B.vertex^[n] (f d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      calc
        f (A.vertex (A.vertex^[n] d)) = B.vertex (f (A.vertex^[n] d)) :=
          (hfcomm _ (vertex_iterate_mem_closed hA hd n)).2.1
        _ = B.vertex (B.vertex^[n] (f d)) := congrArg B.vertex ih

private lemma map_sameVertex {D D' α : Type} {A : DartMap D α} {B : DartMap D' α}
    {f : D → D'} (hfcomm : ∀ d ∈ A.darts, f (A.edge d) = B.edge (f d) ∧
      f (A.vertex d) = B.vertex (f d) ∧ B.deco (f d) = A.deco d)
    (hA : A.IsClosed) {d e : D} (hd : d ∈ A.darts) (hde : A.SameVertex d e) :
    B.SameVertex (f d) (f e) := by
  obtain ⟨k, hk⟩ := hde
  exact ⟨k, by rw [← map_vertex_iterate hfcomm hA hd k, hk]⟩

private lemma reach_map_mem {D D' α : Type} {A : DartMap D α} {B : DartMap D' α}
    {f : D → D'} (hf : Set.BijOn f A.darts B.darts) (hroot : A.root.map f = B.root)
    (hfcomm : ∀ d ∈ A.darts, f (A.edge d) = B.edge (f d) ∧
      f (A.vertex d) = B.vertex (f d) ∧ B.deco (f d) = A.deco d)
    (hA : A.IsClosed) {n : ℕ} {d : D} (hd : d ∈ A.reach n) : f d ∈ B.reach n := by
  induction n generalizing d with
  | zero =>
      obtain ⟨hdD, ρ, hρ, hρd⟩ := (Proofs.SubmapPlanar.mem_reach_zero A d).mp hd
      apply (Proofs.SubmapPlanar.mem_reach_zero B (f d)).mpr
      refine ⟨hf.mapsTo hdD, f ρ, ?_, map_sameVertex hfcomm hA (hA.root_mem ρ hρ) hρd⟩
      rw [← hroot, hρ]
      rfl
  | succ n ih =>
      rcases (Proofs.SubmapPlanar.mem_reach_succ A n d).mp hd with hd' | ⟨hdD, d', hd', hd'd⟩
      · exact (Proofs.SubmapPlanar.mem_reach_succ B n (f d)).mpr (Or.inl (ih hd'))
      · apply (Proofs.SubmapPlanar.mem_reach_succ B n (f d)).mpr
        refine Or.inr ⟨hf.mapsTo hdD, f d', ih hd', ?_⟩
        have hd'D := Proofs.SubmapPlanar.reach_subset_darts A n hd'
        simpa only [(hfcomm d' hd'D).1] using
          map_sameVertex hfcomm hA (hA.edge_mem _ hd'D) hd'd

private lemma face_iterate_mem_closed {D α : Type} {A : DartMap D α}
    (hA : A.IsClosed) {d : D} (hd : d ∈ A.darts) (n : ℕ) : A.face^[n] d ∈ A.darts := by
  induction n with
  | zero => exact hd
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hA.vertex_mem _ (hA.edge_mem _ ih)

private lemma map_face_iterate {D D' α : Type} {A : DartMap D α} {B : DartMap D' α}
    {f : D → D'} (hfcomm : ∀ d ∈ A.darts, f (A.edge d) = B.edge (f d) ∧
      f (A.vertex d) = B.vertex (f d) ∧ B.deco (f d) = A.deco d)
    (hA : A.IsClosed) {d : D} (hd : d ∈ A.darts) (n : ℕ) :
    f (A.face^[n] d) = B.face^[n] (f d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc
        f (A.face (A.face^[n] d)) = B.face (f (A.face^[n] d)) := by
          have hd' := face_iterate_mem_closed hA hd n
          have he := hfcomm _ (hA.edge_mem _ hd')
          have hv := hfcomm _ hd'
          change f (A.vertex (A.edge (A.face^[n] d))) = B.vertex (B.edge (f (A.face^[n] d)))
          rw [he.2.1, hv.1]
        _ = B.face (B.face^[n] (f d)) := congrArg B.face ih

private lemma minimalPeriod_map {D D' α : Type} {A : DartMap D α} {B : DartMap D' α}
    {f : D → D'} (hf : Set.BijOn f A.darts B.darts)
    (hfcomm : ∀ d ∈ A.darts, f (A.edge d) = B.edge (f d) ∧
      f (A.vertex d) = B.vertex (f d) ∧ B.deco (f d) = A.deco d)
    (hA : A.IsClosed) {d : D} (hd : d ∈ A.darts) :
    Function.minimalPeriod A.face d = Function.minimalPeriod B.face (f d) := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change A.face^[n] d = d ↔ B.face^[n] (f d) = f d
  constructor
  · intro hn
    rw [← map_face_iterate hfcomm hA hd n, hn]
  · intro hn
    apply hf.injOn (face_iterate_mem_closed hA hd n) hd
    rw [map_face_iterate hfcomm hA hd n, hn]

private lemma isVertexColouring_of_isIsomorphic {D D' : Type} {A : DartMap D Colour}
    {B : DartMap D' Colour} (h : A.IsIsomorphic B) (hA : A.IsClosed) (hB : B.IsVertexColouring) :
    A.IsVertexColouring := by
  rcases h with ⟨f, hf, hroot, hfcomm⟩
  intro d hd
  calc
    A.deco (A.vertex d) = B.deco (B.vertex (f d)) := by
      calc
        A.deco (A.vertex d) = B.deco (f (A.vertex d)) :=
          (hfcomm _ (hA.vertex_mem d hd)).2.2.symm
        _ = B.deco (B.vertex (f d)) := congrArg B.deco (hfcomm d hd).2.1
    _ = B.deco (f d) := hB _ (hf.mapsTo hd)
    _ = A.deco d := (hfcomm d hd).2.2


end Proofs.TriangulationLimit

namespace BallType.IsColouredTriangulation

open Proofs.TriangulationLimit

/-- A finite coloured sphere triangulation is a coloured triangulation in dart-map form. -/
theorem isColTri {m : ℕ} {M : BoundaryMap m} {κ : Fin (2 * m) → Colour}
    (hb : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsColouredTriangulation) :
    (DartMap.ofRawMap (chosenRaw M) κ).IsColTri := by
  have hraw : IsSphereTriangulation (some ⟨m, BoundaryMap.ofRaw (chosenRaw M)⟩) := by
    rw [Proofs.TriangulationLimit.ofRaw_chosenRaw]
    exact hb.1
  refine ⟨DartMap.ofRawMap_isWellFormed _ _, hb.2, ?_, ?_⟩
  · intro d hd
    rw [show (DartMap.ofRawMap (chosenRaw M) κ).face =
      (DartMap.ofRawMap (chosenRaw M) (fun _ => Colour.white)).face from rfl]
    rw [minimalPeriod_face_eq_faceDegree]
    exact raw_all_faceDegrees_eq_three hraw _
  · exact fun r => Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ r

end BallType.IsColouredTriangulation

namespace Proofs.TriangulationLimit

/-- A finite sphere triangulation models a large ball around a reachable dart. -/
private lemma local_triangulation_witness {D : Type} {M : LocalMap Colour} {X : DartMap D Colour}
    (hM : M.IsTriangulationLimit) (hX : X.IsRealization M)
    {n : ℕ} {d : D} (hd : d ∈ X.reach n) :
    ∃ (m : ℕ) (N : BoundaryMap m) (κ : Fin (2 * m) → Colour) (f : D → Fin (2 * m)),
      (DartMap.ofRawMap (chosenRaw N) κ).IsColTri ∧
      Set.BijOn f (X.ball (n + 4)).darts
        ((DartMap.ofRawMap (chosenRaw N) κ).ball (n + 4)).darts ∧
      (X.ball (n + 4)).root.map f = ((DartMap.ofRawMap (chosenRaw N) κ).ball (n + 4)).root ∧
      (∀ x ∈ (X.ball (n + 4)).darts,
        f ((X.ball (n + 4)).edge x) = ((DartMap.ofRawMap (chosenRaw N) κ).ball (n + 4)).edge (f x) ∧
        f ((X.ball (n + 4)).vertex x) =
          ((DartMap.ofRawMap (chosenRaw N) κ).ball (n + 4)).vertex (f x) ∧
        ((DartMap.ofRawMap (chosenRaw N) κ).ball (n + 4)).deco (f x) =
          (X.ball (n + 4)).deco x) ∧
      f d ∈ (DartMap.ofRawMap (chosenRaw N) κ).ballDarts (n + 4) ∧
      f d ∈ (DartMap.ofRawMap (chosenRaw N) κ).reach n := by
  obtain ⟨b, hb, hbr⟩ := hM (n + 4)
  rcases b with ⟨shape, κ⟩
  cases shape with
  | none =>
      have hdBall : d ∈ X.ballDarts (n + 4) := by
        simpa only [Function.iterate_zero_apply, id_eq] using
          face_iterate_mem_ball_four hX.1 hd (k := 0) (by omega)
      have hnone := hX.2 (n + 4)
      rw [← hbr] at hnone
      change (X.ball (n + 4)).root = none ∧ (X.ball (n + 4)).darts = ∅ at hnone
      change d ∈ (X.ball (n + 4)).darts at hdBall
      rw [hnone.2] at hdBall
      exact hdBall.elim
  | some shape =>
      rcases shape with ⟨m, N⟩
      let Y := DartMap.ofRawMap (chosenRaw N) κ
      have hY : Y.IsColTri := BallType.IsColouredTriangulation.isColTri hb
      obtain ⟨c, hc⟩ := Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw N) κ (n + 4)
      have hYc : (Y.ball (n + 4)).IsIsoTo (Y.ball (n + 4)).classify := by
        rw [DartMap.classify_eq_of_isIsoTo hc]
        exact hc
      have hXc : (X.ball (n + 4)).IsIsoTo (Y.ball (n + 4)).classify := by
        have h := hX.2 (n + 4)
        rw [← hbr] at h
        exact h
      have hdBall : d ∈ X.ballDarts (n + 4) := by
        simpa only [Function.iterate_zero_apply, id_eq] using
          face_iterate_mem_ball_four hX.1 hd (k := 0) (by omega)
      let _ : Nonempty (Fin (2 * m)) := ⟨(chosenRaw N).rootDart⟩
      have hXY : (X.ball (n + 4)).IsIsomorphic (Y.ball (n + 4)) :=
        isIsomorphic_of_common_isIsoTo hXc hYc
      rcases hXY with ⟨f, hf, hroot, hfcomm⟩
      have hdReach : d ∈ (X.ball (n + 4)).reach n := by
        rw [DartMap.reach_ball_eq hX.1 (show n < n + 4 by omega)]
        exact hd
      have hfReach := reach_map_mem hf hroot hfcomm (hX.1.isClosed.ball (n + 4)) hdReach
      rw [DartMap.reach_ball_eq hY.1 (show n < n + 4 by omega)] at hfReach
      exact ⟨m, N, κ, f, hY, hf, hroot, hfcomm, hf.mapsTo hdBall, hfReach⟩


/-- Reversed balls of a map with finite planar balls are again finite planar maps. -/
private lemma exists_isIsoTo_reverse_ball {D α : Type} {X : DartMap D α}
    (hX : X.IsWellFormed) (hb : ∀ r, ∃ b, (X.ball r).IsIsoTo b) (r : ℕ) :
    ∃ b, (X.reverse.ball r).IsIsoTo b := by
  obtain ⟨b, hb⟩ := hb (r + 1)
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rcases hb with ⟨hroot, hdarts⟩
    have hempty : X.reverse.ballDarts r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hd' : d ∈ X.ballDarts (r + 1) := DartMap.reverse_ballDarts_subset hX r hd
      change X.ballDarts (r + 1) = ∅ at hdarts
      rw [hdarts] at hd'
      exact hd'
    have hroot' : (X.reverse.ball r).root = none := by
      by_cases hr : r = 0
      · simp [DartMap.ball, DartMap.restrict, hr]
      · simp only [DartMap.ball, DartMap.restrict, hr, ↓reduceIte]
        simp only [DartMap.reverse]
        by_cases hXroot : X.root = none
        · simp [hXroot]
        · exfalso
          have hrootBall : (X.ball (r + 1)).root = X.root := by
            simp [DartMap.ball, DartMap.restrict]
          rw [hrootBall] at hroot
          exact hXroot hroot
    exact ⟨default, hroot', hempty⟩
  · let Y := DartMap.ofRawMap (chosenRaw M) κ
    have hYX : Y.IsIsomorphic (X.ball (r + 1)) :=
      DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hb
    have hrev : Y.reverse.IsIsomorphic (X.ball (r + 1)).reverse :=
      hYX.reverse (DartMap.ofRawMap_isWellFormed _ _).isClosed
    have hballs : (Y.reverse.ball r).IsIsomorphic (((X.ball (r + 1)).reverse).ball r) :=
      hrev.ball (DartMap.ofRawMap_isWellFormed _ _).reverse.isClosed r
    obtain ⟨c, hcY⟩ : ∃ c, (Y.reverse.ball r).IsIsoTo c := by
      change ∃ c, ((DartMap.ofRawMap
        ⟨(chosenRaw M).rotation, (chosenRaw M).rotation.edge (chosenRaw M).rootDart⟩ κ).ball r).IsIsoTo c
      exact Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ _
    have hcX : (X.reverse.ball r).IsIsoTo c :=
      ((DartMap.reverse_ball_isIsomorphic hX r).isIsoTo_iff (hX.reverse.ball r) c).mpr
        (hballs.isIsoTo hcY)
    exact ⟨c, hcX⟩

end Proofs.TriangulationLimit

namespace LocalMap.IsTriangulationLimit

open Proofs.TriangulationLimit

/-- Every realization of a limit of finite coloured sphere triangulations is a coloured
triangulation in the dart-map sense. -/
theorem isColTri_of_isRealization {M : LocalMap Colour}
    (hM : M.IsTriangulationLimit) {D : Type} {X : DartMap D Colour} (hX : X.IsRealization M) :
    X.IsColTri := by
  refine ⟨hX.1, ?_, ?_, fun r => ⟨M.ball r, hX.2 r⟩⟩
  · intro d hd
    obtain ⟨n, hdn⟩ := Set.mem_iUnion.mp (hX.1.darts_subset_reach hd)
    obtain ⟨m, N, κ, f, hY, hf, hroot, hfcomm, hfd, hfr⟩ :=
      local_triangulation_witness hM hX hdn
    have hdBall : d ∈ X.ballDarts (n + 4) := by
      simpa only [Function.iterate_zero_apply, id_eq] using
        face_iterate_mem_ball_four hX.1 hdn (k := 0) (by omega)
    have hcolY := isVertexColouring_ball hY.1 hY.2.1 (n + 4)
    have hcolX := isVertexColouring_of_isIsomorphic (A := X.ball (n + 4))
      ⟨f, hf, hroot, hfcomm⟩ (hX.1.isClosed.ball (n + 4)) hcolY
    have hvReach : X.vertex d ∈ X.reach n := vertex_mem_reach hX.1 hdn
    have hvBall : X.vertex d ∈ X.ballDarts (n + 4) :=
      (Proofs.SubmapPlanar.mem_ballDarts X (n + 4) _).mpr
        ⟨hX.1.vertex_mem d hd, n, by omega, Or.inl hvReach⟩
    have hv := ball_vertex_eq_of_mem hdBall hvBall
    calc
      X.deco (X.vertex d) = (X.ball (n + 4)).deco ((X.ball (n + 4)).vertex d) :=
        congrArg X.deco hv.symm
      _ = (X.ball (n + 4)).deco d := hcolX d hdBall
      _ = X.deco d := rfl
  · intro d hd
    obtain ⟨n, hdn⟩ := Set.mem_iUnion.mp (hX.1.darts_subset_reach hd)
    obtain ⟨m, N, κ, f, hY, hf, hroot, hfcomm, hfd, hfr⟩ :=
      local_triangulation_witness hM hX hdn
    let Y := DartMap.ofRawMap (chosenRaw N) κ
    have hdBall : d ∈ X.ballDarts (n + 4) := by
      simpa only [Function.iterate_zero_apply, id_eq] using
        face_iterate_mem_ball_four hX.1 hdn (k := 0) (by omega)
    have hiterY := ball_face_iterates_eq_of_forall_mem hY.1 (K := 3)
      (fun k hk => face_iterate_mem_ball_four hY.1 hfr hk)
    have hYmin : Function.minimalPeriod Y.face (f d) = 3 := hY.2.2.1 _ (Set.mem_univ _)
    have hY3 : Y.face^[3] (f d) = f d := by
      have h := Function.iterate_minimalPeriod (f := Y.face) (x := f d)
      rwa [hYmin] at h
    have hY3b : (Y.ball (n + 4)).face^[3] (f d) = f d := (hiterY 3 le_rfl).trans hY3
    have hY1 : Y.face^[1] (f d) ≠ f d := by
      apply Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (n := 1) (by omega)
      rw [hYmin]
      omega
    have hY1b : (Y.ball (n + 4)).face^[1] (f d) ≠ f d := by
      rw [hiterY 1 (by omega)]
      exact hY1
    have hYminB : Function.minimalPeriod (Y.ball (n + 4)).face (f d) = 3 := by
      apply Function.minimalPeriod_eq_prime hY3b
      simpa only [Function.IsFixedPt, Function.iterate_one] using hY1b
    have hXminB : Function.minimalPeriod (X.ball (n + 4)).face d = 3 :=
      (minimalPeriod_map hf hfcomm (hX.1.isClosed.ball (n + 4)) hdBall).trans hYminB
    have hX3b : (X.ball (n + 4)).face^[3] d = d := by
      have h := Function.iterate_minimalPeriod (f := (X.ball (n + 4)).face) (x := d)
      rwa [hXminB] at h
    have hX1b : (X.ball (n + 4)).face^[1] d ≠ d := by
      apply Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (n := 1) (by omega)
      rw [hXminB]
      omega
    have hiterX := ball_face_iterates_eq_of_forall_mem hX.1 (K := 3)
      (fun k hk => face_iterate_mem_ball_four hX.1 hdn hk)
    apply Function.minimalPeriod_eq_prime
    · change X.face^[3] d = d
      rw [← hiterX 3 le_rfl]
      exact hX3b
    · simpa only [Function.IsFixedPt, Function.iterate_one, hiterX 1 (by omega)] using hX1b

end LocalMap.IsTriangulationLimit

namespace DartMap

/-- Colour flip followed by root reversal preserves the coloured-triangulation class. -/
theorem IsColTri.flip_reverse {D : Type} {X : DartMap D Colour} (hX : X.IsColTri) :
    X.flip.reverse.IsColTri := by
  refine ⟨hX.1.flip.reverse, ?_, hX.2.2.1, ?_⟩
  · intro d hd
    exact congrArg Colour.swap (hX.2.1 d hd)
  · apply Proofs.TriangulationLimit.exists_isIsoTo_reverse_ball hX.1.flip
    intro r
    obtain ⟨b, hb⟩ := hX.2.2.2 r
    refine ⟨b.flip, ?_⟩
    rw [DartMap.flip_ball, DartMap.isIsoTo_flip_iff]
    exact hb

/-- On a nicely coloured triangulation, at least one of the two hull perimeters is positive. -/
theorem whitePerimeter_add_blackPerimeter_pos {D : Type} {X : DartMap D Colour}
    (hX : X.IsColTri) (hn : X.IsNice) : 0 < X.whitePerimeter + X.blackPerimeter := by
  obtain ⟨ρ, hroot, hρ, hρw, hρb⟩ := hn
  have hfρ : X.face ρ ∈ X.darts := Proofs.TriangulationLimit.face_mem hX.1 hρ
  have hffρ : X.face (X.face ρ) ∈ X.darts := Proofs.TriangulationLimit.face_mem hX.1 hfρ
  have heffρ : X.edge (X.face (X.face ρ)) ∈ X.darts := hX.1.edge_mem _ hffρ
  have hthird : X.deco (X.face (X.face ρ)) = X.deco (X.edge (X.face ρ)) :=
    Proofs.TriangulationLimit.deco_face hX hfρ
  cases hcol : X.deco (X.face (X.face ρ)) with
  | white =>
      have hwhite : 0 < X.whitePerimeter := by
        simp only [DartMap.whitePerimeter, hroot]
        apply Set.encard_pos.mpr
        refine ⟨X.face (X.face ρ), ⟨hffρ, Or.inl ?_⟩, ?_⟩
        · have hecol : X.deco (X.edge (X.face (X.face ρ))) = .white := by
            calc
              X.deco (X.edge (X.face (X.face ρ))) = X.deco (X.vertex
                  (X.edge (X.face (X.face ρ)))) := (hX.2.1 _ heffρ).symm
              _ = X.deco ρ := congrArg X.deco (Proofs.TriangulationLimit.face_three hX hρ)
              _ = .white := hρw
          have hstep₁ : X.monoStep .white ρ (X.edge (X.face (X.face ρ))) :=
            ⟨hρ, heffρ, Or.inr (Or.inl (Proofs.TriangulationLimit.face_three hX hρ))⟩
          have hstep₂ : X.monoStep .white (X.edge (X.face (X.face ρ)))
              (X.face (X.face ρ)) := by
            refine ⟨heffρ, hffρ, Or.inr (Or.inr ⟨?_, hecol, hcol⟩)⟩
            exact hX.1.edge_edge _ hffρ
          exact ⟨(Relation.ReflTransGen.refl.tail hstep₁).tail hstep₂,
            Relation.ReflTransGen.refl.tail hstep₁⟩
        · have hstep₁ : X.exteriorStep .white ρ ρ (X.face ρ) :=
            ⟨hρ, hfρ, Or.inl rfl⟩
          have hstep₂ : X.exteriorStep .white ρ (X.face ρ) (X.face (X.face ρ)) :=
            ⟨hfρ, hffρ, Or.inl rfl⟩
          exact (Relation.ReflTransGen.refl.tail hstep₁).tail hstep₂
      exact hwhite.trans_le (le_add_right le_rfl)
  | black =>
      have hblack : 0 < X.blackPerimeter := by
        simp only [DartMap.blackPerimeter, hroot]
        apply Set.encard_pos.mpr
        refine ⟨X.face ρ, ⟨hfρ, Or.inl ?_⟩, ?_⟩
        · have hfcol : X.deco (X.face ρ) = .black :=
            (Proofs.TriangulationLimit.deco_face hX hρ).trans hρb
          have hecol : X.deco (X.edge (X.face ρ)) = .black := by
            rw [← hthird, hcol]
          have hstep₁ : X.monoStep .black (X.edge ρ) (X.face ρ) :=
            ⟨hX.1.edge_mem _ hρ, hfρ, Or.inl rfl⟩
          have hstep₂ : X.monoStep .black (X.face ρ) (X.edge (X.face ρ)) :=
            ⟨hfρ, hX.1.edge_mem _ hfρ, Or.inr (Or.inr ⟨rfl, hfcol, hecol⟩)⟩
          exact ⟨Relation.ReflTransGen.refl.tail hstep₁,
            (Relation.ReflTransGen.refl.tail hstep₁).tail hstep₂⟩
        · have hnc : ¬X.IsClusterDart .black (X.edge ρ) (X.edge ρ) := by
            intro hc
            have hcρ : X.InCluster .black (X.edge ρ) ρ := by
              simpa only [hX.1.edge_edge _ hρ] using hc.2
            have := Proofs.TriangulationLimit.deco_of_inCluster hX hρb hcρ
            rw [hρw] at this
            cases this
          have hstep₀ : X.exteriorStep .black (X.edge ρ) (X.edge ρ) ρ :=
            ⟨hX.1.edge_mem _ hρ, hρ, Or.inr (Or.inr ⟨hX.1.edge_edge _ hρ, hnc⟩)⟩
          have hstep₁ : X.exteriorStep .black (X.edge ρ) ρ (X.face ρ) :=
            ⟨hρ, hfρ, Or.inl rfl⟩
          exact (Relation.ReflTransGen.refl.tail hstep₀).tail hstep₁
      exact hblack.trans_le (le_add_left le_rfl)

/-- If the white hull is the vertex map, its perimeter is zero. -/
theorem whitePerimeter_eq_zero_of_isWhiteHull_none {D : Type} {X : DartMap D Colour}
    (h : X.IsWhiteHull none) : X.whitePerimeter = 0 := by
  cases hr : X.root with
  | none => simp [DartMap.whitePerimeter, hr]
  | some ρ =>
      have hwhite : X.whiteHull = X.hullAt .white ρ := by
        simp [DartMap.whiteHull, hr]
      change X.whiteHull.root = none ∧ X.whiteHull.darts = ∅ at h
      rw [hwhite] at h
      simp only [DartMap.whitePerimeter, hr, DartMap.hullPerimeterAt]
      have hdarts : X.hullDarts .white ρ = ∅ := h.2
      rw [hdarts]
      simp

end DartMap

end PercolationLooptrees
