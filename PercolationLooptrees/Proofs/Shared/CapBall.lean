module

public import PercolationLooptrees.Proofs.Shared.Cap
public import PercolationLooptrees.Proofs.Shared.BallIso
public import PercolationLooptrees.Proofs.Shared.PeelingHistory
public import PercolationLooptrees.Proofs.Shared.PeelingSeal
public import PercolationLooptrees.Proofs.Shared.LocalSpace
public import PercolationLooptrees.Proofs.Shared.Balls

/-!
# Transfer of balls through the cap bijection
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Equiv Equiv.Perm

namespace PercolationLooptrees.Proofs.CapBall

open PercolationLooptrees Peeling

/-- Interpret a cap rooted map as a peeling rooted map. -/
def toPeeling {D : Type} (M : Cap.AMap D) : Peeling.AMap D :=
  ⟨M.edge, M.vertex, M.root⟩

@[simp] theorem toPeeling_edge {D : Type} (M : Cap.AMap D) :
    (toPeeling M).edge = M.edge := rfl

@[simp] theorem toPeeling_vertex {D : Type} (M : Cap.AMap D) :
    (toPeeling M).vertex = M.vertex := rfl

@[simp] theorem toPeeling_root {D : Type} (M : Cap.AMap D) :
    (toPeeling M).root = M.root := rfl

/-- Transport a rooted cap isomorphism to a peeling isomorphism. -/
theorem AIso.toPeeling {D E : Type} {M : Cap.AMap D} {N : Cap.AMap E}
    (h : Cap.AIso M N) : Peeling.AIso (toPeeling M) (toPeeling N) := h

/-- Transport an isomorphism of peeling rooted maps to their dart maps. -/
theorem AIso.toDartMapIsomorphic {D E : Type} {M : Peeling.AMap D} {N : Peeling.AMap E}
    (h : Peeling.AIso M N) : M.toDartMap.IsIsomorphic N.toDartMap := by
  obtain ⟨e, he, hv, hr⟩ := h
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x _; exact Set.mem_univ _
  · intro x _ y _ hxy; exact e.injective hxy
  · intro y _; exact ⟨e.symm y, Set.mem_univ _, e.apply_symm_apply y⟩
  · change Option.map e (some M.root) = some N.root
    simp only [Option.map_some, hr]
  · intro d _
    exact ⟨he d, hv d, rfl⟩

/-- The undecorated dart map of a peeling raw representative is the canonical raw dart map. -/
theorem peeling_toA_toDartMap {m : ℕ} (R : RawBoundaryMap m) :
    (Peeling.toA R).toDartMap = DartMap.ofRawMap R (fun _ => ()) := rfl

/-- The undecorated dart map of a cap raw representative is the canonical raw dart map. -/
theorem cap_toA_toDartMap {m : ℕ} (R : RawBoundaryMap m) :
    (toPeeling (Cap.toA R)).toDartMap = DartMap.ofRawMap R (fun _ => ()) := rfl


/-- The undecorated dart map of the cap construction. -/
abbrev capDartMap {D : Type} [DecidableEq D] (X : Cap.AMap D) : DartMap (D ⊕ Fin 4) Unit :=
  (toPeeling (Cap.cap X)).toDartMap

/-- Contract the cap gadget to the two copies of the original root dart. -/
def capProj {D : Type} (X : Cap.AMap D) : D ⊕ Fin 4 → D
  | Sum.inl d => d
  | Sum.inr i => if i = 1 then X.edge X.root else X.root

private theorem cap_edge_root {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).edge (Sum.inl X.root) = Sum.inr 1 := by
  exact Cap.glueEdge_inl_root X Cap.capαG 1 hfix

private theorem cap_edge_edge_root {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).edge (Sum.inl (X.edge X.root)) = Sum.inr 0 := by
  change Cap.glueEdge X Cap.capαG 1 (Sum.inl (X.edge X.root)) = _
  rw [Cap.glueEdge_inl_edge_root X Cap.capαG 1 (Cap.capαG_ne 1)]
  exact congrArg Sum.inr (by decide)

private theorem cap_edge_other {D : Type} [DecidableEq D] (X : Cap.AMap D)
    {d : D} (h1 : d ≠ X.root) (h2 : d ≠ X.edge X.root) :
    (Cap.cap X).edge (Sum.inl d) = Sum.inl (X.edge d) := by
  exact Cap.glueEdge_inl_other X Cap.capαG 1 h1 h2

private theorem cap_edge_zero {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).edge (Sum.inr 0) = Sum.inl (X.edge X.root) := by
  have h := Cap.glueEdge_inr_αG X Cap.capαG 1 (Cap.capαG_invol 1) (Cap.capαG_ne 1)
  rwa [show Cap.capαG 1 = 0 by decide] at h

private theorem cap_edge_one {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : X.edge (X.edge X.root) = X.root) (hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).edge (Sum.inr 1) = Sum.inl X.root := by
  exact Cap.glueEdge_inr_g₀ X Cap.capαG 1 hα hfix

private theorem cap_edge_two {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).edge (Sum.inr 2) = Sum.inr 3 := by
  exact Cap.cap_edge_inr2 X

private theorem cap_edge_three {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).edge (Sum.inr 3) = Sum.inr 2 := by
  change Cap.glueEdge X Cap.capαG 1 (Sum.inr 3) = _
  rw [Cap.glueEdge_inr_other X Cap.capαG 1 Cap.capαG_invol (by decide) (by decide)]
  exact congrArg Sum.inr (by decide)

private theorem cap_vertex_root {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).vertex (Sum.inl X.root) = Sum.inr 2 := by
  rw [Cap.cap_vertex, Cap.glueEdge_inl_root X Cap.capαG 1 hfix]
  exact congrArg Sum.inr (by decide)

private theorem cap_vertex_edge_root {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).vertex (Sum.inl (X.edge X.root)) = Sum.inr 1 := by
  rw [Cap.cap_vertex, Cap.glueEdge_inl_edge_root X Cap.capαG 1 (Cap.capαG_ne 1)]
  exact congrArg Sum.inr (by decide)

private theorem cap_vertex_other {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) {d : D} (h1 : d ≠ X.root)
    (h2 : d ≠ X.edge X.root) :
    (Cap.cap X).vertex (Sum.inl d) = Sum.inl (X.vertex d) := by
  rw [Cap.cap_vertex, Cap.glueEdge_inl_other X Cap.capαG 1 h1 h2]
  exact congrArg Sum.inl (by rw [Cap.AMap.face_apply, hα])

private theorem cap_vertex_zero {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (_hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).vertex (Sum.inr 0) = Sum.inl (X.vertex X.root) := by
  have h := Cap.glueEdge_inr_αG X Cap.capαG 1 (Cap.capαG_invol 1) (Cap.capαG_ne 1)
  rw [show Cap.capαG 1 = 0 by decide] at h
  rw [Cap.cap_vertex, h]
  exact congrArg Sum.inl (by rw [Cap.AMap.face_apply, hα])

private theorem cap_vertex_one {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).vertex (Sum.inr 1) = Sum.inl (X.vertex (X.edge X.root)) := by
  rw [Cap.cap_vertex, Cap.glueEdge_inr_g₀ X Cap.capαG 1 (hα _) hfix]
  rfl

private theorem cap_vertex_two {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).vertex (Sum.inr 2) = Sum.inr 3 := by
  rw [Cap.cap_vertex, Cap.glueEdge_inr_other X Cap.capαG 1 Cap.capαG_invol
    (by decide) (by decide)]
  exact congrArg Sum.inr (by decide)

private theorem cap_vertex_three {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).vertex (Sum.inr 3) = Sum.inr 0 := by
  rw [Cap.cap_vertex, Cap.glueEdge_inr_other X Cap.capαG 1 Cap.capαG_invol
    (by decide) (by decide)]
  exact congrArg Sum.inr (by decide)

private theorem sameVertex_trans {D α : Type} {X : DartMap D α} {a b c : D}
    (hab : X.SameVertex a b) (hbc : X.SameVertex b c) : X.SameVertex a c := by
  obtain ⟨i, rfl⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  exact ⟨j + i, by rw [Function.iterate_add_apply, hj]⟩

private theorem sameVertex_of_sameCycle {D : Type} [Finite D] (C : Peeling.AMap D)
    {a b : D} (h : C.vertex.SameCycle a b) : C.toDartMap.SameVertex a b := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  change ∃ n : ℕ, (⇑C.vertex)^[n] a = b
  exact ⟨n, by simpa only [Equiv.Perm.coe_pow] using hn⟩

private theorem sameCycle_of_sameVertex {D : Type} (C : Peeling.AMap D)
    {a b : D} (h : C.toDartMap.SameVertex a b) : C.vertex.SameCycle a b := by
  obtain ⟨n, hn⟩ := h
  change (⇑C.vertex)^[n] a = b at hn
  exact ⟨n, by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hn⟩

private theorem vertex_mem_reach {D α : Type} {X : DartMap D α}
    (hv : ∀ d ∈ X.darts, X.vertex d ∈ X.darts) {n : ℕ} {d : D}
    (hd : d ∈ X.reach n) : X.vertex d ∈ X.reach n := by
  induction n with
  | zero =>
      obtain ⟨hdD, ρ, hρ, k, hk⟩ := hd
      exact ⟨hv _ hdD, ρ, hρ, k + 1, by
        rw [Function.iterate_succ_apply', hk]⟩
  | succ n ih =>
      rcases hd with hd | ⟨hdD, e, he, k, hk⟩
      · exact Or.inl (ih hd)
      · exact Or.inr ⟨hv _ hdD, e, he, k + 1, by
          rw [Function.iterate_succ_apply', hk]⟩

private theorem sameVertex_mem_reach {D α : Type} {X : DartMap D α}
    (hv : ∀ d ∈ X.darts, X.vertex d ∈ X.darts) {n : ℕ} {d e : D} (hd : d ∈ X.reach n)
    (hde : X.SameVertex d e) : e ∈ X.reach n := by
  obtain ⟨k, hk⟩ := hde
  induction k generalizing d with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      rwa [← hk]
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      exact ih (vertex_mem_reach hv hd) hk

private theorem cap_sameVertex_proj {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) {x y : D ⊕ Fin 4}
    (hxy : (capDartMap X).SameVertex x y) :
    (toPeeling X).toDartMap.SameVertex (capProj X x) (capProj X y) := by
  obtain ⟨k, hk⟩ := hxy
  induction k generalizing x with
  | zero => exact ⟨0, by simpa using congrArg (capProj X) hk⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      have hs : (toPeeling X).toDartMap.SameVertex (capProj X x)
          (capProj X ((Cap.cap X).vertex x)) := by
        rcases x with d | i
        · by_cases h1 : d = X.root
          · subst d; rw [cap_vertex_root X (hfix _)]; exact ⟨0, rfl⟩
          by_cases h2 : d = X.edge X.root
          · subst d; rw [cap_vertex_edge_root X]; exact ⟨0, rfl⟩
          · rw [cap_vertex_other X hα h1 h2]
            exact ⟨1, rfl⟩
        · rcases Cap.fin4_cases i with rfl | rfl | rfl | rfl
          · rw [cap_vertex_zero X hα (hfix _)]; exact ⟨1, rfl⟩
          · rw [cap_vertex_one X hα (hfix _)]; exact ⟨1, rfl⟩
          · rw [cap_vertex_two X]; exact ⟨0, rfl⟩
          · rw [cap_vertex_three X]; exact ⟨0, rfl⟩
      exact sameVertex_trans hs (ih hk)

private theorem cap_sameVertex_lift {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) {d e : D}
    (hde : (toPeeling X).toDartMap.SameVertex d e) :
    (capDartMap X).SameVertex (Sum.inl d) (Sum.inl e) := by
  obtain ⟨k, hk⟩ := hde
  induction k generalizing d with
  | zero =>
      obtain rfl : d = e := by simpa using hk
      exact ⟨0, rfl⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      have hs : (capDartMap X).SameVertex (Sum.inl d) (Sum.inl (X.vertex d)) := by
        by_cases h1 : d = X.root
        · subst d
          refine ⟨4, ?_⟩
          show (Cap.cap X).vertex ((Cap.cap X).vertex ((Cap.cap X).vertex
            ((Cap.cap X).vertex (Sum.inl X.root)))) = _
          rw [cap_vertex_root X (hfix _), cap_vertex_two X, cap_vertex_three X,
            cap_vertex_zero X hα (hfix _)]
        · by_cases h2 : d = X.edge X.root
          · subst d
            refine ⟨2, ?_⟩
            show (Cap.cap X).vertex ((Cap.cap X).vertex (Sum.inl (X.edge X.root))) = _
            rw [cap_vertex_edge_root X, cap_vertex_one X hα (hfix _)]
          · exact ⟨1, cap_vertex_other X hα h1 h2⟩
      exact sameVertex_trans hs (ih hk)

private theorem cap_root_sameVertex {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (_hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) :
    (capDartMap X).SameVertex (Sum.inr 2) (Sum.inl X.root) := by
  apply sameVertex_of_sameCycle
  rw [Equiv.Perm.sameCycle_comm]
  exact Cap.sameCycle_of_eq (cap_vertex_root X (hfix _))

private theorem cap_edge_proj {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) (x : D ⊕ Fin 4) :
    capProj X ((Cap.cap X).edge x) = X.edge (capProj X x) ∨
      capProj X ((Cap.cap X).edge x) = capProj X x := by
  rcases x with d | i
  · by_cases h1 : d = X.root
    · subst d
      left
      rw [cap_edge_root X (hfix _)]
      rfl
    · by_cases h2 : d = X.edge X.root
      · subst d
        left
        rw [cap_edge_edge_root X]
        simp [capProj, hα]
      · left
        rw [cap_edge_other X h1 h2]
        rfl
  · rcases Cap.fin4_cases i with rfl | rfl | rfl | rfl
    · left
      rw [cap_edge_zero X]
      rfl
    · left
      rw [cap_edge_one X (hα _) (hfix _)]
      simp [capProj, hα]
    · right
      rw [cap_edge_two X]
      simp [capProj]
    · right
      rw [cap_edge_three X]
      simp [capProj]

private theorem cap_reach_proj {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (toPeeling X).toDartMap.IsWellFormed) {n : ℕ} {x : D ⊕ Fin 4}
    (hx : x ∈ (capDartMap X).reach n) :
    capProj X x ∈ (toPeeling X).toDartMap.reach n := by
  induction n generalizing x with
  | zero =>
      obtain ⟨_, ρ, hρ, hρx⟩ := hx
      have hρ' : ρ = Sum.inr 2 := Option.some.inj hρ.symm
      subst ρ
      apply sameVertex_mem_reach hX.vertex_mem _ (cap_sameVertex_proj X hα hfix hρx)
      exact (Proofs.SubmapPlanar.mem_reach_zero _ _).mpr
        ⟨Set.mem_univ _, X.root, rfl, 0, rfl⟩
  | succ n ih =>
      rcases hx with hx | ⟨_, y, hy, hyx⟩
      · exact Or.inl (ih hx)
      · have hp := cap_sameVertex_proj X hα hfix hyx
        change (toPeeling X).toDartMap.SameVertex
          (capProj X ((Cap.cap X).edge y)) (capProj X x) at hp
        have hi := ih hy
        rcases cap_edge_proj X hα hfix y with he | he
        · rw [he] at hp
          exact Or.inr ⟨Set.mem_univ _, capProj X y, hi, hp⟩
        · rw [he] at hp
          exact Or.inl (sameVertex_mem_reach hX.vertex_mem hi hp)

private theorem cap_root_reach {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) :
    Sum.inl X.root ∈ (capDartMap X).reach 0 := by
  exact (Proofs.SubmapPlanar.mem_reach_zero _ _).mpr
    ⟨Set.mem_univ _, Sum.inr 2, rfl, cap_root_sameVertex X hα hfix⟩

private theorem cap_edge_sameCycle {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) (d : D) :
    (Cap.cap X).vertex.SameCycle ((Cap.cap X).edge (Sum.inl d)) (Sum.inl (X.edge d)) := by
  have hstep : (Cap.cap X).vertex ((Cap.cap X).edge (Sum.inl d)) =
      Sum.inl (X.vertex (X.edge d)) := by
    rw [← Cap.AMap.face_apply, Cap.cap_face X hα]
    rfl
  have hlift := sameCycle_of_sameVertex (toPeeling (Cap.cap X))
    (cap_sameVertex_lift X hα hfix
      (show (toPeeling X).toDartMap.SameVertex (X.edge d) (X.vertex (X.edge d)) from
        ⟨1, rfl⟩))
  exact (Cap.sameCycle_of_eq hstep).trans hlift.symm

private theorem cap_edge_sameVertex {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) (d : D) :
    (capDartMap X).SameVertex ((Cap.cap X).edge (Sum.inl d)) (Sum.inl (X.edge d)) := by
  exact sameVertex_of_sameCycle _ (cap_edge_sameCycle X hα hfix d)

private theorem cap_edge_inl_proj {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : X.edge (X.edge X.root) = X.root) (hfix : ∀ d, X.edge d ≠ d) (d : D) :
    capProj X ((Cap.cap X).edge (Sum.inl d)) = X.edge d := by
  by_cases h1 : d = X.root
  · subst d
    rw [cap_edge_root X (hfix _)]
    rfl
  by_cases h2 : d = X.edge X.root
  · subst d
    rw [cap_edge_edge_root X]
    simpa [capProj] using hα.symm
  calc
    capProj X ((Cap.cap X).edge (Sum.inl d)) = capProj X (Sum.inl (X.edge d)) :=
      congrArg (capProj X) (cap_edge_other X h1 h2)
    _ = X.edge d := rfl

private theorem cap_reach_lift {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) {n : ℕ} {d : D}
    (hd : d ∈ (toPeeling X).toDartMap.reach n) :
    Sum.inl d ∈ (capDartMap X).reach n := by
  induction n generalizing d with
  | zero =>
      obtain ⟨_, ρ, hρ, hρd⟩ := hd
      have hρ' : ρ = X.root := Option.some.inj hρ.symm
      subst ρ
      apply (Proofs.SubmapPlanar.mem_reach_zero _ _).mpr
      exact ⟨Set.mem_univ _, Sum.inr 2, rfl,
        sameVertex_trans (cap_root_sameVertex X hα hfix) (cap_sameVertex_lift X hα hfix hρd)⟩
  | succ n ih =>
      rcases hd with hd | ⟨_, e, he, hed⟩
      · exact Or.inl (ih hd)
      · apply (Proofs.SubmapPlanar.mem_reach_succ _ _ _).mpr
        apply Or.inr
        refine ⟨Set.mem_univ _, Sum.inl e, ih he, ?_⟩
        exact sameVertex_trans (cap_edge_sameVertex X hα hfix e)
          (cap_sameVertex_lift X hα hfix hed)

private theorem cap_mem_ballDarts_iff {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (toPeeling X).toDartMap.IsWellFormed) {r : ℕ} {d : D} :
    Sum.inl d ∈ (capDartMap X).ballDarts r ↔
      d ∈ (toPeeling X).toDartMap.ballDarts r := by
  constructor
  · intro hd
    obtain ⟨_, n, hn, hd | hd⟩ := hd
    · exact (Proofs.SubmapPlanar.mem_ballDarts _ _ _).mpr
        ⟨Set.mem_univ _, n, hn, Or.inl (cap_reach_proj X hα hfix hX hd)⟩
    · exact (Proofs.SubmapPlanar.mem_ballDarts _ _ _).mpr
        ⟨Set.mem_univ _, n, hn, Or.inr (by
          change X.edge d ∈ (toPeeling X).toDartMap.reach n
          rw [← cap_edge_inl_proj X (hα _) hfix d]
          exact cap_reach_proj X hα hfix hX hd)⟩
  · intro hd
    obtain ⟨_, n, hn, hd | hd⟩ := hd
    · exact (Proofs.SubmapPlanar.mem_ballDarts _ _ _).mpr
        ⟨Set.mem_univ _, n, hn, Or.inl (cap_reach_lift X hα hfix hd)⟩
    · exact (Proofs.SubmapPlanar.mem_ballDarts _ _ _).mpr
        ⟨Set.mem_univ _, n, hn, Or.inr (by
          apply sameVertex_mem_reach (fun _ _ => Set.mem_univ _) (cap_reach_lift X hα hfix hd)
          apply sameVertex_of_sameCycle
          rw [Equiv.Perm.sameCycle_comm]
          exact cap_edge_sameCycle X hα hfix d)⟩

private theorem cap_gadget_mem_ballDarts {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) {r : ℕ}
    (hr : 0 < r) (i : Fin 4) : Sum.inr i ∈ (capDartMap X).ballDarts r := by
  have h2 : Sum.inr (2 : Fin 4) ∈ (capDartMap X).reach 0 :=
    (Proofs.SubmapPlanar.mem_reach_zero _ _).mpr
      ⟨Set.mem_univ _, Sum.inr 2, rfl, 0, rfl⟩
  have h0 : Sum.inr (0 : Fin 4) ∈ (capDartMap X).reach 0 := by
    apply (Proofs.SubmapPlanar.mem_reach_zero _ _).mpr
    refine ⟨Set.mem_univ _, Sum.inr 2, rfl, ?_⟩
    apply sameVertex_of_sameCycle
    exact (Cap.sameCycle_of_eq (cap_vertex_two X)).trans
      (Cap.sameCycle_of_eq (cap_vertex_three X))
  have h3 : Sum.inr (3 : Fin 4) ∈ (capDartMap X).reach 0 := by
    apply (Proofs.SubmapPlanar.mem_reach_zero _ _).mpr
    refine ⟨Set.mem_univ _, Sum.inr 2, rfl, ?_⟩
    exact sameVertex_of_sameCycle _ (Cap.sameCycle_of_eq (cap_vertex_two X))
  rcases Cap.fin4_cases i with rfl | rfl | rfl | rfl
  · exact (Proofs.SubmapPlanar.mem_ballDarts _ _ _).mpr
      ⟨Set.mem_univ _, 0, hr, Or.inl h0⟩
  · apply (Proofs.SubmapPlanar.mem_ballDarts _ _ _).mpr
    refine ⟨Set.mem_univ _, 0, hr, Or.inr ?_⟩
    change (Cap.cap X).edge (Sum.inr 1) ∈ (capDartMap X).reach 0
    rw [cap_edge_one X (hα _) (hfix _)]
    exact cap_root_reach X hα hfix
  · exact (Proofs.SubmapPlanar.mem_ballDarts _ _ _).mpr
      ⟨Set.mem_univ _, 0, hr, Or.inl h2⟩
  · exact (Proofs.SubmapPlanar.mem_ballDarts _ _ _).mpr
      ⟨Set.mem_univ _, 0, hr, Or.inl h3⟩

private theorem ball_vertex_eq_of_mem {D α : Type} (Z : DartMap D α) {r : ℕ} {x y : D}
    (hxy : Z.vertex x = y) (hy : y ∈ Z.ballDarts r) : (Z.ball r).vertex x = y := by
  change firstReturn Z.vertex (Z.ballDarts r) x = y
  have h := Proofs.SubmapPlanar.firstReturn_eq_iterate (f := Z.vertex) (S := Z.ballDarts r)
    (x := x) (k := 1) Nat.zero_lt_one (by simpa only [Function.iterate_one, hxy] using hy)
    (fun j hj hj' => by omega)
  simpa only [Function.iterate_one, hxy] using h

private def capStep {D : Type} [DecidableEq D] (X : Cap.AMap D) (d : D) : ℕ :=
  if d = X.root then 4 else if d = X.edge X.root then 2 else 1

private def capSteps {D : Type} [DecidableEq D] (X : Cap.AMap D) : ℕ → D → ℕ
  | 0, _ => 0
  | k + 1, d => capSteps X k (X.vertex d) + capStep X d

private theorem capStep_pos {D : Type} [DecidableEq D] (X : Cap.AMap D) (d : D) :
    0 < capStep X d := by
  simp only [capStep]
  split_ifs <;> decide

private theorem capSteps_pos {D : Type} [DecidableEq D] (X : Cap.AMap D) {k : ℕ}
    (hk : 0 < k) (d : D) : 0 < capSteps X k d := by
  cases k with
  | zero => omega
  | succ k => simp only [capSteps]; have := capStep_pos X d; omega

private theorem capStep_iterate {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) (d : D) :
    (Cap.cap X).vertex^[capStep X d] (Sum.inl d) = Sum.inl (X.vertex d) := by
  by_cases h1 : d = X.root
  · subst d
    rw [show capStep X X.root = 4 by simp [capStep]]
    show (Cap.cap X).vertex ((Cap.cap X).vertex ((Cap.cap X).vertex
      ((Cap.cap X).vertex (Sum.inl X.root)))) = _
    rw [cap_vertex_root X (hfix _), cap_vertex_two X, cap_vertex_three X,
      cap_vertex_zero X hα (hfix _)]
  by_cases h2 : d = X.edge X.root
  · subst d
    rw [show capStep X (X.edge X.root) = 2 by simp [capStep, hfix _]]
    show (Cap.cap X).vertex ((Cap.cap X).vertex (Sum.inl (X.edge X.root))) = _
    rw [cap_vertex_edge_root X, cap_vertex_one X hα (hfix _)]
  rw [show capStep X d = 1 by simp [capStep, h1, h2], Function.iterate_one,
    cap_vertex_other X hα h1 h2]

private theorem capSteps_iterate {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) (k : ℕ) (d : D) :
    (Cap.cap X).vertex^[capSteps X k d] (Sum.inl d) = Sum.inl (X.vertex^[k] d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
      rw [capSteps, Function.iterate_add_apply, capStep_iterate X hα hfix, ih,
        Function.iterate_succ_apply]

private theorem capSteps_not_mem {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    {S : Set D} {k : ℕ} {d : D}
    (hmin : ∀ j, 0 < j → j < k → X.vertex^[j] d ∉ S) {j : ℕ}
    (hj : 0 < j) (hjk : j < capSteps X k d) :
    (Cap.cap X).vertex^[j] (Sum.inl d) ∉ Sum.inl '' S := by
  induction k generalizing d j with
  | zero => simp [capSteps] at hjk
  | succ k ih =>
      rw [capSteps] at hjk
      by_cases hjs : j < capStep X d
      · by_cases h1 : d = X.root
        · subst d
          rw [show capStep X X.root = 4 by simp [capStep]] at hjs
          interval_cases j <;>
            simp [Function.iterate_succ_apply', cap_vertex_root X (hfix _),
              cap_vertex_two X, cap_vertex_three X]
        by_cases h2 : d = X.edge X.root
        · subst d
          rw [show capStep X (X.edge X.root) = 2 by simp [capStep, hfix _]] at hjs
          interval_cases j;
            simp [cap_vertex_edge_root X]
        rw [show capStep X d = 1 by simp [capStep, h1, h2]] at hjs
        omega
      · have hle : capStep X d ≤ j := Nat.le_of_not_gt hjs
        by_cases hje : j = capStep X d
        · subst j
          have hkpos : 0 < k := by
            by_contra hk0
            have hkz : k = 0 := by omega
            subst k
            simp [capSteps] at hjk
          rw [capStep_iterate X hα hfix]
          rintro ⟨e, he, hee⟩
          have heq : e = X.vertex d := Sum.inl.inj hee
          subst e
          exact hmin 1 one_pos (by omega) he
        · have hjstep : capStep X d < j := by omega
          have hjq : j = (j - capStep X d) + capStep X d := by omega
          rw [hjq, Function.iterate_add_apply, capStep_iterate X hα hfix]
          apply ih (d := X.vertex d) (j := j - capStep X d)
          · intro i hi hik
            simpa only [Function.iterate_succ_apply] using
              hmin (i + 1) (by omega) (by omega)
          · omega
          · omega

private theorem cap_firstReturn_inl {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    {S : Set D} {d : D} (hd : d ∈ S) :
    firstReturn (Cap.cap X).vertex (Sum.inl '' S) (Sum.inl d) =
      Sum.inl (firstReturn X.vertex S d) := by
  obtain ⟨k, hk, hkS, hmin, hfr⟩ := Proofs.SubmapPlanar.firstReturn_spec
    (Proofs.SubmapPlanar.exists_iterate_succ_mem X.vertex hd)
  have hcap : (Cap.cap X).vertex^[capSteps X k d] (Sum.inl d) ∈ Sum.inl '' S := by
    rw [capSteps_iterate X hα hfix]
    exact ⟨X.vertex^[k] d, hkS, rfl⟩
  rw [Proofs.SubmapPlanar.firstReturn_eq_iterate (capSteps_pos X hk d) hcap
    (fun j hj hjk => capSteps_not_mem X hα hfix hmin hj hjk), capSteps_iterate X hα hfix, hfr]

private theorem cap_ball_firstReturn {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (toPeeling X).toDartMap.IsWellFormed) {r : ℕ} {d : D}
    (hd : d ∈ (toPeeling X).toDartMap.ballDarts r) :
    firstReturn ((capDartMap X).ball r).vertex
      (Sum.inl '' (toPeeling X).toDartMap.ballDarts r) (Sum.inl d) =
      Sum.inl (((toPeeling X).toDartMap.ball r).vertex d) := by
  have hsub : Sum.inl '' (toPeeling X).toDartMap.ballDarts r ⊆ (capDartMap X).ballDarts r :=
    by
      rintro _ ⟨e, he, rfl⟩
      exact (cap_mem_ballDarts_iff X hα hfix hX).mpr he
  have hper : ∃ k, 0 < k ∧ (Cap.cap X).vertex^[k] (Sum.inl d) = Sum.inl d := by
    obtain ⟨k, hk⟩ := Proofs.SubmapPlanar.exists_iterate_succ_mem (Cap.cap X).vertex
      (show Sum.inl d ∈ ({Sum.inl d} : Set (D ⊕ Fin 4)) from rfl)
    exact ⟨k + 1, Nat.succ_pos _, by simpa using hk⟩
  change firstReturn (firstReturn (Cap.cap X).vertex ((capDartMap X).ballDarts r))
    (Sum.inl '' (toPeeling X).toDartMap.ballDarts r) (Sum.inl d) = _
  rw [firstReturn_firstReturn hsub hper ⟨d, hd, rfl⟩]
  exact cap_firstReturn_inl X hα hfix hd

private lemma vertex_iterate_mem_closed {D α : Type} {A : DartMap D α}
    (hA : A.IsClosed) {d : D} (hd : d ∈ A.darts) (n : ℕ) : A.vertex^[n] d ∈ A.darts := by
  induction n with
  | zero => exact hd
  | succ n ih => simpa only [Function.iterate_succ_apply'] using hA.vertex_mem _ ih

private lemma map_vertex_iterate_closed {D E α : Type} {A : DartMap D α} {B : DartMap E α}
    {f : D → E}
    (hfcomm : ∀ d ∈ A.darts, f (A.edge d) = B.edge (f d) ∧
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

private lemma map_firstReturn_closed {D E α : Type} {A : DartMap D α} {B : DartMap E α}
    {f : D → E} (hf : Set.BijOn f A.darts B.darts)
    (hfcomm : ∀ d ∈ A.darts, f (A.edge d) = B.edge (f d) ∧
      f (A.vertex d) = B.vertex (f d) ∧ B.deco (f d) = A.deco d)
    (hA : A.IsClosed) {S : Set D} (hS : S ⊆ A.darts) {d : D} (hd : d ∈ A.darts) :
    f (firstReturn A.vertex S d) = firstReturn B.vertex (f '' S) (f d) := by
  classical
  by_cases hret : ∃ k : ℕ, A.vertex^[k + 1] d ∈ S
  · obtain ⟨k, hk, hkS, hmin, hfr⟩ := Proofs.SubmapPlanar.firstReturn_spec hret
    have hmap : f (A.vertex^[k] d) = B.vertex^[k] (f d) :=
      map_vertex_iterate_closed hfcomm hA hd k
    rw [hfr, hmap]
    symm
    apply Proofs.SubmapPlanar.firstReturn_eq_iterate hk
    · exact ⟨A.vertex^[k] d, hkS, hmap⟩
    · intro j hj hjk hjS
      obtain ⟨x, hxS, hxeq⟩ := hjS
      have heq : A.vertex^[j] d = x := hf.injOn (vertex_iterate_mem_closed hA hd j) (hS hxS) (by
        rw [map_vertex_iterate_closed hfcomm hA hd j]
        exact hxeq.symm)
      exact hmin j hj hjk (by rwa [heq])
  · have hnret : ¬∃ k : ℕ, B.vertex^[k + 1] (f d) ∈ f '' S := by
      rintro ⟨k, hk⟩
      obtain ⟨x, hxS, hxeq⟩ := hk
      apply hret
      refine ⟨k, ?_⟩
      have heq : A.vertex^[k + 1] d = x :=
        hf.injOn (vertex_iterate_mem_closed hA hd (k + 1)) (hS hxS) (by
          rw [map_vertex_iterate_closed hfcomm hA hd (k + 1)]
          exact hxeq.symm)
      rwa [heq]
    unfold firstReturn
    rw [dite_eq_right hret, dite_eq_right hnret]

/-- At positive radius, an isomorphism of cap balls removes the cap gadget. -/
private theorem ball_isIsomorphic_of_cap {D E : Type} [Finite D] [Finite E]
    [DecidableEq D] [DecidableEq E] (X : Cap.AMap D) (Y : Cap.AMap E)
    (hαX : ∀ d, X.edge (X.edge d) = d) (hfixX : ∀ d, X.edge d ≠ d)
    (hαY : ∀ d, Y.edge (Y.edge d) = d) (hfixY : ∀ d, Y.edge d ≠ d)
    (hX : (toPeeling X).toDartMap.IsWellFormed) (hY : (toPeeling Y).toDartMap.IsWellFormed)
    {r : ℕ} (hr : 0 < r)
    (h : ((capDartMap X).ball r).IsIsomorphic ((capDartMap Y).ball r)) :
    ((toPeeling X).toDartMap.ball r).IsIsomorphic ((toPeeling Y).toDartMap.ball r) := by
  classical
  obtain ⟨f, hf, hfroot, hfcomm⟩ := h
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  have hf2 : f (Sum.inr 2) = Sum.inr 2 := by
    have hr' : Option.map f (some (Sum.inr 2)) = some (Sum.inr 2) := by
      simpa [DartMap.ball, DartMap.restrict, hr0, Peeling.AMap.toDartMap,
        Cap.cap, Cap.glue, toPeeling] using hfroot
    exact Option.some.inj hr'
  have hgmemX (i : Fin 4) : Sum.inr i ∈ (capDartMap X).ballDarts r :=
    cap_gadget_mem_ballDarts X hαX hfixX hr i
  have hgmemY (i : Fin 4) : Sum.inr i ∈ (capDartMap Y).ballDarts r :=
    cap_gadget_mem_ballDarts Y hαY hfixY hr i
  have hf3 : f (Sum.inr 3) = Sum.inr 3 := by
    have hc := (hfcomm (Sum.inr 2) (hgmemX 2)).1
    change f ((Cap.cap X).edge (Sum.inr 2)) = (Cap.cap Y).edge (f (Sum.inr 2)) at hc
    rwa [cap_edge_two X, hf2, cap_edge_two Y] at hc
  have hf0 : f (Sum.inr 0) = Sum.inr 0 := by
    have hc := (hfcomm (Sum.inr 3) (hgmemX 3)).2.1
    rwa [ball_vertex_eq_of_mem (capDartMap X) (cap_vertex_three X) (hgmemX 0), hf3,
      ball_vertex_eq_of_mem (capDartMap Y) (cap_vertex_three Y) (hgmemY 0)] at hc
  have hfEdgeRoot : f (Sum.inl (X.edge X.root)) = Sum.inl (Y.edge Y.root) := by
    have hc := (hfcomm (Sum.inr 0) (hgmemX 0)).1
    change f ((Cap.cap X).edge (Sum.inr 0)) = (Cap.cap Y).edge (f (Sum.inr 0)) at hc
    rwa [cap_edge_zero X, hf0, cap_edge_zero Y] at hc
  have hf1 : f (Sum.inr 1) = Sum.inr 1 := by
    have hc := (hfcomm (Sum.inl (X.edge X.root))
      ((cap_mem_ballDarts_iff X hαX hfixX hX).mpr
        ((hX.ball r).edge_mem X.root (by
          apply (hX.ball r).root_mem X.root
          simp [DartMap.ball, DartMap.restrict, hr0, Peeling.AMap.toDartMap])))).2.1
    rwa [ball_vertex_eq_of_mem (capDartMap X) (cap_vertex_edge_root X) (hgmemX 1), hfEdgeRoot,
      ball_vertex_eq_of_mem (capDartMap Y) (cap_vertex_edge_root Y) (hgmemY 1)] at hc
  have hfRoot : f (Sum.inl X.root) = Sum.inl Y.root := by
    have hc := (hfcomm (Sum.inr 1) (hgmemX 1)).1
    change f ((Cap.cap X).edge (Sum.inr 1)) = (Cap.cap Y).edge (f (Sum.inr 1)) at hc
    rwa [cap_edge_one X (hαX _) (hfixX _), hf1, cap_edge_one Y (hαY _) (hfixY _)] at hc
  have hgad (i : Fin 4) : f (Sum.inr i) = Sum.inr i := by
    rcases Cap.fin4_cases i with rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
  have hrootX : X.root ∈ (toPeeling X).toDartMap.ballDarts r := by
    apply (hX.ball r).root_mem X.root
    simp [DartMap.ball, DartMap.restrict, hr0, Peeling.AMap.toDartMap]
  have hrootY : Y.root ∈ (toPeeling Y).toDartMap.ballDarts r := by
    apply (hY.ball r).root_mem Y.root
    simp [DartMap.ball, DartMap.restrict, hr0, Peeling.AMap.toDartMap]
  have hcapX {d : D} (hd : d ∈ (toPeeling X).toDartMap.ballDarts r) :
      Sum.inl d ∈ (capDartMap X).ballDarts r := (cap_mem_ballDarts_iff X hαX hfixX hX).mpr hd
  have hcapY {e : E} (he : e ∈ (toPeeling Y).toDartMap.ballDarts r) :
      Sum.inl e ∈ (capDartMap Y).ballDarts r := (cap_mem_ballDarts_iff Y hαY hfixY hY).mpr he
  have horigX {x : D ⊕ Fin 4} (hx : x ∈ (capDartMap X).ballDarts r) :
      x ∈ ((capDartMap X).ball r).darts := hx
  have horigY {x : E ⊕ Fin 4} (hx : x ∈ (capDartMap Y).ballDarts r) :
      x ∈ ((capDartMap Y).ball r).darts := hx
  have hf_inl (d : D) (hd : Sum.inl d ∈ (capDartMap X).ballDarts r) :
      ∃ e : E, f (Sum.inl d) = Sum.inl e := by
    cases he : f (Sum.inl d) with
    | inl e => exact ⟨e, rfl⟩
    | inr i =>
        have heq : (Sum.inr i : D ⊕ Fin 4) = Sum.inl d :=
          hf.injOn (horigX (hgmemX i)) (horigX hd) (by rw [hgad i, he])
        contradiction
  let g : D → E := fun d => Sum.elim id (fun _ => Y.root) (f (Sum.inl d))
  have hg (d : D) (hd : Sum.inl d ∈ (capDartMap X).ballDarts r) :
      f (Sum.inl d) = Sum.inl (g d) := by
    obtain ⟨e, he⟩ := hf_inl d hd
    change f (Sum.inl d) = Sum.inl (Sum.elim id (fun _ => Y.root) (f (Sum.inl d)))
    rw [he]
    rfl
  have hgRoot : g X.root = Y.root :=
    Sum.inl.inj ((hg X.root (hcapX hrootX)).symm.trans hfRoot)
  have hgEdgeRoot : g (X.edge X.root) = Y.edge Y.root :=
    Sum.inl.inj ((hg (X.edge X.root) (hcapX ((hX.ball r).edge_mem _ hrootX))).symm.trans hfEdgeRoot)
  have hgmaps {d : D} (hd : d ∈ (toPeeling X).toDartMap.ballDarts r) :
      g d ∈ (toPeeling Y).toDartMap.ballDarts r := by
    apply (cap_mem_ballDarts_iff Y hαY hfixY hY).mp
    rw [← hg d (hcapX hd)]
    exact hf.mapsTo (horigX (hcapX hd))
  have hginj {d e : D} (hd : d ∈ (toPeeling X).toDartMap.ballDarts r)
      (he : e ∈ (toPeeling X).toDartMap.ballDarts r) (hde : g d = g e) : d = e := by
    apply Sum.inl.inj
    apply hf.injOn (horigX (hcapX hd)) (horigX (hcapX he))
    rw [hg d (hcapX hd), hg e (hcapX he), hde]
  have hgsurj {e : E} (he : e ∈ (toPeeling Y).toDartMap.ballDarts r) :
      ∃ d ∈ (toPeeling X).toDartMap.ballDarts r, g d = e := by
    obtain ⟨x, hx, hxe⟩ := hf.surjOn (horigY (hcapY he))
    rcases x with d | i
    · have hd := (cap_mem_ballDarts_iff X hαX hfixX hX).mp hx
      refine ⟨d, hd, ?_⟩
      have hgd := hg d (hcapX hd)
      rw [hxe] at hgd
      exact Sum.inl.inj hgd.symm
    · rw [hgad i] at hxe
      contradiction
  refine ⟨g, ⟨fun _ hd => hgmaps hd, fun _ hd _ he => hginj hd he, fun _ he => hgsurj he⟩, ?_, ?_⟩
  · simp [DartMap.ball, DartMap.restrict, hr0, Peeling.AMap.toDartMap, hgRoot]
  · intro d hd
    have hdRoot (h1 : d ≠ X.root) : g d ≠ Y.root := fun hgd =>
      h1 (hginj hd hrootX (hgd.trans hgRoot.symm))
    have hdEdgeRoot (h2 : d ≠ X.edge X.root) : g d ≠ Y.edge Y.root := fun hgd =>
      h2 (hginj hd ((hX.ball r).edge_mem _ hrootX) (hgd.trans hgEdgeRoot.symm))
    have hedge : g (X.edge d) = Y.edge (g d) := by
      by_cases h1 : d = X.root
      · subst d
        rw [hgRoot, hgEdgeRoot]
      by_cases h2 : d = X.edge X.root
      · subst d
        rw [hαX, hgRoot, hgEdgeRoot, hαY]
      · have hc := (hfcomm (Sum.inl d) (horigX (hcapX hd))).1
        change f ((Cap.cap X).edge (Sum.inl d)) = (Cap.cap Y).edge (f (Sum.inl d)) at hc
        rw [cap_edge_other X h1 h2, hg d (hcapX hd),
          cap_edge_other Y (hdRoot h1) (hdEdgeRoot h2)] at hc
        exact Sum.inl.inj ((hg (X.edge d) (hcapX ((hX.ball r).edge_mem _ hd))).symm.trans hc)
    refine ⟨hedge, ?_, rfl⟩
    have hclosedX : (capDartMap X).IsClosed := by
      refine ⟨fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _, ?_, fun _ _ => Set.mem_univ _⟩
      intro x _
      exact Cap.glueEdge_involutive X Cap.capαG 1 hαX Cap.capαG_invol x
    have hsub : Sum.inl '' (toPeeling X).toDartMap.ballDarts r ⊆ ((capDartMap X).ball r).darts := by
      rintro _ ⟨e, he, rfl⟩
      exact hcapX he
    have himg : f '' (Sum.inl '' (toPeeling X).toDartMap.ballDarts r) =
        Sum.inl '' (toPeeling Y).toDartMap.ballDarts r := by
      ext y
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        exact ⟨g e, hgmaps he, (hg e (hcapX he)).symm⟩
      · rintro ⟨e, he, rfl⟩
        obtain ⟨a, ha, hga⟩ := hgsurj he
        exact ⟨Sum.inl a, ⟨a, ha, rfl⟩, by rw [hg a (hcapX ha), hga]⟩
    have ht := map_firstReturn_closed hf hfcomm (hclosedX.ball r) hsub (horigX (hcapX hd))
    rw [cap_ball_firstReturn X hαX hfixX hX hd, himg, hg d (hcapX hd),
      cap_ball_firstReturn Y hαY hfixY hY (hgmaps hd)] at ht
    exact Sum.inl.inj ((hg (((toPeeling X).toDartMap.ball r).vertex d)
      (hcapX ((hX.ball r).vertex_mem _ hd))).symm.trans ht)

private theorem aiso_rep_realize {D : Type} [Finite D] [DecidableEq D]
    (Y : Cap.AMap D) (hY : Y.Valid) :
    Peeling.AIso (Peeling.rep (Cap.realize Y hY)) (toPeeling Y) := by
  have hraw : RawBoundaryMapIso (Peeling.repRaw (Cap.realize Y hY).2)
      (Peeling.toRaw (M := toPeeling Y) hY) := by
    apply BoundaryMap.ofRaw_eq_iff.mp
    exact Peeling.ofRaw_repRaw _
  exact ((Peeling.aiso_iff_rawIso _ _).mpr hraw).trans
    (Peeling.aiso_toRaw (M := toPeeling Y) hY).symm

private theorem rep_isWellFormed (F : Σ m, BoundaryMap m) :
    (Peeling.rep F).toDartMap.IsWellFormed := by
  change (Peeling.toA (Peeling.repRaw F.2)).toDartMap.IsWellFormed
  rw [peeling_toA_toDartMap]
  exact DartMap.ofRawMap_isWellFormed _ _

private theorem rep_realize_ball_isIsomorphic {D : Type} [Finite D] [DecidableEq D]
    (Y : Cap.AMap D) (hY : Y.Valid) (r : ℕ) :
    ((Peeling.rep (Cap.realize Y hY)).toDartMap.ball r).IsIsomorphic
      ((toPeeling Y).toDartMap.ball r) :=
  (AIso.toDartMapIsomorphic (aiso_rep_realize Y hY)).ball (rep_isWellFormed _).isClosed r

private theorem realize_rep_ball_isIsomorphic {D : Type} [Finite D] [DecidableEq D]
    (Y : Cap.AMap D) (hY : Y.Valid) (r : ℕ) :
    ((toPeeling Y).toDartMap.ball r).IsIsomorphic
      ((Peeling.rep (Cap.realize Y hY)).toDartMap.ball r) := by
  let _ : Nonempty (Fin (2 * (Cap.realize Y hY).1)) :=
    ⟨(Peeling.repRaw (Cap.realize Y hY).2).rootDart⟩
  exact (rep_realize_ball_isIsomorphic Y hY r).symm ((rep_isWellFormed _).isClosed.ball r)

private theorem cap_toA_isWellFormed {m : ℕ} (M : BoundaryMap m) :
    (toPeeling (Cap.toA (chosenRaw M))).toDartMap.IsWellFormed := by
  rw [cap_toA_toDartMap]
  exact DartMap.ofRawMap_isWellFormed _ _

private theorem cap_valid_chosenRaw {m : ℕ} (M : BoundaryMap m) :
    (Cap.cap (Cap.toA (chosenRaw M))).Valid :=
  Cap.cap_valid _ (Cap.toA_valid _).1 (Cap.toA_valid _).2.1 (Cap.toA_valid _)

private theorem ball_isIsomorphic_of_capClass {m m' : ℕ} (M : BoundaryMap m) (M' : BoundaryMap m')
    {r : ℕ} (hr : 0 < r)
    (h : ((Peeling.rep (Cap.capClass ⟨m, M⟩)).toDartMap.ball r).IsIsomorphic
      ((Peeling.rep (Cap.capClass ⟨m', M'⟩)).toDartMap.ball r)) :
    ((toPeeling (Cap.toA (chosenRaw M))).toDartMap.ball r).IsIsomorphic
      ((toPeeling (Cap.toA (chosenRaw M'))).toDartMap.ball r) := by
  apply ball_isIsomorphic_of_cap (Cap.toA (chosenRaw M)) (Cap.toA (chosenRaw M'))
    (Cap.toA_valid _).1 (Cap.toA_valid _).2.1 (Cap.toA_valid _).1 (Cap.toA_valid _).2.1
    (cap_toA_isWellFormed M) (cap_toA_isWellFormed M') hr
  exact (realize_rep_ball_isIsomorphic _ (cap_valid_chosenRaw M) r).trans
    (h.trans (rep_realize_ball_isIsomorphic _ (cap_valid_chosenRaw M') r))

/-- Balls of rooted spheres are determined by the balls of their capped monogons. -/
theorem truncate_eq_of_ball_isIsomorphic {N N' : ℕ} (hN : 3 ≤ N) (hN' : 3 ≤ N')
    (T : sphereTriangulations N) (T' : sphereTriangulations N') (r : ℕ)
    (h : ((Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ball r).IsIsomorphic
      ((Peeling.rep (Cap.capEquiv hN' T').1.1).toDartMap.ball r)) :
    (ballOf T.1).truncate r = (ballOf T'.1).truncate r := by
  classical
  by_cases hr : r = 0
  · subst r
    rw [BallType.truncate_zero, BallType.truncate_zero]
  let eN := Equiv.ofBijective (Cap.toSphereSet N) (Cap.toSphereSet_bijective N)
  let eN' := Equiv.ofBijective (Cap.toSphereSet N') (Cap.toSphereSet_bijective N')
  let S : Cap.SphereRep N := eN.symm T
  let S' : Cap.SphereRep N' := eN'.symm T'
  have hS : Cap.toSphereSet N S = T := eN.apply_symm_apply T
  have hS' : Cap.toSphereSet N' S' = T' := eN'.apply_symm_apply T'
  have hcap : (Cap.capEquiv hN T).1.1 = Cap.capClass S.1 := rfl
  have hcap' : (Cap.capEquiv hN' T').1.1 = Cap.capClass S'.1 := rfl
  have hshape : T.1 = some S.1 := (congrArg Subtype.val hS).symm
  have hshape' : T'.1 = some S'.1 := (congrArg Subtype.val hS').symm
  rw [hcap, hcap'] at h
  have hi := ball_isIsomorphic_of_capClass S.1.2 S'.1.2 (Nat.pos_of_ne_zero hr) h
  rw [hshape, hshape']
  change (((toPeeling (Cap.toA (chosenRaw S.1.2))).toDartMap.ball r).classify) =
    (((toPeeling (Cap.toA (chosenRaw S'.1.2))).toDartMap.ball r).classify)
  exact hi.classify_eq ((cap_toA_isWellFormed S.1.2).ball r)

end PercolationLooptrees.Proofs.CapBall

namespace PercolationLooptrees.Proofs.CapBall.UP12b

open PercolationLooptrees Peeling

private theorem cap_sameVertex_symm {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    {a b : D ⊕ Fin 4} (h : (capDartMap X).SameVertex a b) :
    (capDartMap X).SameVertex b a := by
  exact sameVertex_of_sameCycle _ (sameCycle_of_sameVertex _ h).symm

/-- Symmetry of vertex orbits in a finite cap. -/
theorem cap_sameVertex_symm_up {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    {a b : D ⊕ Fin 4} (h : (capDartMap X).SameVertex a b) :
    (capDartMap X).SameVertex b a :=
  cap_sameVertex_symm X h

/-- Reachability in a cap is exactly reachability of its projection. -/
theorem cap_reach_iff {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (toPeeling X).toDartMap.IsWellFormed) {n : ℕ} (x : D ⊕ Fin 4) :
    x ∈ (capDartMap X).reach n ↔ capProj X x ∈ (toPeeling X).toDartMap.reach n := by
  constructor
  · exact cap_reach_proj X hα hfix hX
  · intro hx
    rcases x with d | i
    · exact cap_reach_lift X hα hfix hx
    · have hv : ∀ d ∈ (capDartMap X).darts, (capDartMap X).vertex d ∈
          (capDartMap X).darts := fun _ _ => Set.mem_univ _
      rcases Cap.fin4_cases i with rfl | rfl | rfl | rfl
      · change X.root ∈ (toPeeling X).toDartMap.reach n at hx
        have hroot := cap_reach_lift X hα hfix hx
        apply sameVertex_mem_reach hv hroot
        refine ⟨3, ?_⟩
        show (Cap.cap X).vertex ((Cap.cap X).vertex ((Cap.cap X).vertex
          (Sum.inl X.root))) = Sum.inr 0
        rw [cap_vertex_root X (hfix _), cap_vertex_two X, cap_vertex_three X]
      · change X.edge X.root ∈ (toPeeling X).toDartMap.reach n at hx
        have hroot := cap_reach_lift X hα hfix hx
        apply sameVertex_mem_reach hv hroot
        rw [← cap_edge_root X (hfix _)]
        exact cap_sameVertex_symm X (cap_edge_sameVertex X hα hfix X.root)
      · change X.root ∈ (toPeeling X).toDartMap.reach n at hx
        exact sameVertex_mem_reach hv (cap_reach_lift X hα hfix hx)
          (cap_sameVertex_symm X (cap_root_sameVertex X hα hfix))
      · change X.root ∈ (toPeeling X).toDartMap.reach n at hx
        have hroot := cap_reach_lift X hα hfix hx
        apply sameVertex_mem_reach hv hroot
        refine ⟨2, ?_⟩
        show (Cap.cap X).vertex ((Cap.cap X).vertex (Sum.inl X.root)) = Sum.inr 3
        rw [cap_vertex_root X (hfix _), cap_vertex_two X]

/-- Projection of a cap vertex orbit to the uncapped map. -/
theorem cap_sameVertex_proj_up {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    {a b : D ⊕ Fin 4} (h : (capDartMap X).SameVertex a b) :
    (toPeeling X).toDartMap.SameVertex (capProj X a) (capProj X b) :=
  cap_sameVertex_proj X hα hfix h

/-- Lift a vertex orbit from the uncapped map to the cap. -/
theorem cap_sameVertex_lift_up {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) {d e : D}
    (h : (toPeeling X).toDartMap.SameVertex d e) :
    (capDartMap X).SameVertex (Sum.inl d) (Sum.inl e) :=
  cap_sameVertex_lift X hα hfix h

/-- The cap of an edge is at the same vertex as the uncapped edge. -/
theorem cap_edge_sameVertex_up {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) (d : D) :
    (capDartMap X).SameVertex ((Cap.cap X).edge (Sum.inl d)) (Sum.inl (X.edge d)) :=
  cap_edge_sameVertex X hα hfix d

/-- Projection of a cap edge is either the uncapped edge or the same dart. -/
theorem cap_edge_proj_up {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) (x : D ⊕ Fin 4) :
    capProj X ((Cap.cap X).edge x) = X.edge (capProj X x) ∨
      capProj X ((Cap.cap X).edge x) = capProj X x :=
  cap_edge_proj X hα hfix x

/-- The representative of a realized valid map is isomorphic to the map. -/
theorem aiso_rep_realize_up {D : Type} [Finite D] [DecidableEq D]
    (Y : Cap.AMap D) (hY : Y.Valid) :
    Peeling.AIso (Peeling.rep (Cap.realize Y hY)) (toPeeling Y) :=
  aiso_rep_realize Y hY

end UP12b
