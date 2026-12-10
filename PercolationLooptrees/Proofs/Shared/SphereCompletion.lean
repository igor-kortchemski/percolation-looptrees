module

public import PercolationLooptrees.Defs.UIPT
public import PercolationLooptrees.Proofs.Shared.BallIso
public import PercolationLooptrees.Proofs.Shared.Balls
public import PercolationLooptrees.Proofs.Shared.Cap
public import PercolationLooptrees.Proofs.Shared.InterfaceCount
public import PercolationLooptrees.Proofs.Shared.SubmapPlanar

/-!
# Sphere completion of rooted balls

Every nonempty coloured triangulation with finite planar balls is a local limit of
finite coloured sphere triangulations. Take the radius-`r + 1` ball and cone each
nontriangular face from a fresh vertex. Faces incident to vertices at distance less
than `r` are already triangles, so the operation preserves the radius-`r` ball.

The root hypothesis is necessary. The empty dart map satisfies `IsColTri` and realizes
the vertex map, whereas the radius-one ball of each finite sphere triangulation has a root dart.
-/

public section

open BGW BGW.RandomMaps

namespace PercolationLooptrees.Proofs.SphereCompletion

private def emptyMap : DartMap Unit Colour :=
  ⟨∅, id, id, fun _ => .white, none⟩

private lemma emptyMap_ball_iso (r : ℕ) :
    (emptyMap.ball r).IsIsoTo (default : BallType Colour) := by
  change (emptyMap.ball r).root = none ∧ (emptyMap.ball r).darts = ∅
  constructor
  · simp [DartMap.ball, DartMap.restrict, emptyMap]
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro d hd
    exact ((SubmapPlanar.mem_ballDarts emptyMap r d).mp hd).1

private lemma emptyMap_isWellFormed : emptyMap.IsWellFormed := by
  constructor
  · intro d hd
    cases hd
  · exact Set.empty_subset _
  all_goals exact fun _ hd => False.elim hd

private lemma emptyMap_isColTri : emptyMap.IsColTri :=
  ⟨emptyMap_isWellFormed, fun _ hd => False.elim hd, fun _ hd => False.elim hd,
    fun r => ⟨default, emptyMap_ball_iso r⟩⟩

private lemma truncate_one_ne_default {b : BallType Colour} (hb : b.IsColouredTriangulation) :
    b.truncate 1 ≠ default := by
  rcases b with ⟨shape, κ⟩
  cases shape with
  | none => exact (show IsTriangulationWithBoundary none from hb.1.1).elim
  | some shape =>
    rcases shape with ⟨m, M⟩
    let X := DartMap.ofRawMap (chosenRaw M) κ
    obtain ⟨c, hc⟩ := DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw M) κ 1
    change (X.ball 1).IsIsoTo c at hc
    change (X.ball 1).classify ≠ default
    rw [DartMap.classify_eq_of_isIsoTo hc]
    rintro rfl
    have hroot : (X.ball 1).root = none :=
      (show (X.ball 1).root = none ∧ (X.ball 1).darts = ∅ from hc).1
    cases hroot

/-- At radius one the vertex map has no finite coloured sphere completion. -/
theorem exists_isColTri_without_sphere_completion :
    ∃ (X : DartMap Unit Colour), X.IsColTri ∧
      ¬ ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate 1 = (X.ball 1).classify := by
  refine ⟨emptyMap, emptyMap_isColTri, ?_⟩
  rintro ⟨b, hb, heq⟩
  rw [DartMap.classify_eq_of_isIsoTo (emptyMap_ball_iso 1)] at heq
  exact truncate_one_ne_default hb heq

/-- The vertex map admits an `IsColTri` realization and lies outside the triangulation limit class. -/
theorem vertexMap_realization_counterexample :
    (∃ (X : DartMap Unit Colour), X.IsRealization (LocalMap.vertexMap : LocalMap Colour) ∧
      X.IsColTri) ∧ ¬ (LocalMap.vertexMap : LocalMap Colour).IsTriangulationLimit := by
  refine ⟨⟨emptyMap, ⟨emptyMap_isWellFormed, emptyMap_ball_iso⟩, emptyMap_isColTri⟩, ?_⟩
  intro h
  obtain ⟨b, hb, heq⟩ := h 1
  exact truncate_one_ne_default hb heq

end PercolationLooptrees.Proofs.SphereCompletion

namespace PercolationLooptrees.Proofs.SphereCompletion

open Equiv Equiv.Perm
open Cap

noncomputable section

open scoped Classical

variable {E : Type} (M : Cap.AMap E)

private def Hole (d : E) : Prop := Function.minimalPeriod M.face d ≠ 3

private lemma hole_face [Finite E] (d : E) : Hole M (M.face d) ↔ Hole M d := by
  unfold Hole
  obtain ⟨k, hk⟩ := SubmapPlanar.exists_iterate_succ_mem M.face (S := {d}) rfl
  rw [Function.minimalPeriod_apply ⟨k + 1, Nat.succ_pos _, hk⟩]

private abbrev Rim := {d // Hole M d}
private abbrev Filled := (E ⊕ Rim M) ⊕ Rim M

variable [Finite E]

private def rimFace : Perm (Rim M) := M.face.subtypePerm (hole_face M)

private def old (d : E) : Filled M := .inl (.inl d)
private def spoke (d : Rim M) : Filled M := .inl (.inr d)
private def centre (d : Rim M) : Filled M := .inr d

/-- Swap each marked corner with its new outgoing spoke dart. -/
private def insertSpokes : Perm (E ⊕ Rim M) := by
  classical
  let f : E ⊕ Rim M → E ⊕ Rim M :=
    Sum.elim (fun d => if h : Hole M d then .inr ⟨d, h⟩ else .inl d)
      (fun d => .inl d.val)
  refine (show Function.Involutive f from ?_).toPerm f
  rintro (d | d) <;> simp [f]
  · split <;> simp_all
  · simp [d.property]

private def coneVertexLeft : Perm (E ⊕ Rim M) :=
  (Perm.sumCongr M.vertex (.refl _)).trans (insertSpokes M)

/-- At each corner of a nontriangular face, insert one outgoing spoke. The other
ends of the spokes rotate around the new vertex in reverse face order. -/
private def cone : Cap.AMap (Filled M) :=
  ⟨Perm.sumCongr (Perm.sumCongr M.edge (.refl _)) (.refl _) |>.trans
      ((Equiv.sumAssoc E (Rim M) (Rim M)).trans
        ((Equiv.sumCongr (.refl _) (Equiv.sumComm (Rim M) (Rim M))).trans
          (Equiv.sumAssoc E (Rim M) (Rim M)).symm)),
    Perm.sumCongr (coneVertexLeft M) (rimFace M).symm, old M M.root⟩

@[local simp] private lemma cone_edge_old (d : E) : (cone M).edge (old M d) = old M (M.edge d) := rfl
@[local simp] private lemma cone_edge_spoke (d : Rim M) : (cone M).edge (spoke M d) = centre M d := rfl
@[local simp] private lemma cone_edge_centre (d : Rim M) : (cone M).edge (centre M d) = spoke M d := rfl

omit [Finite E] in
@[local simp] private lemma vertexLeft_inl (d : E) :
    coneVertexLeft M (.inl d) =
      if h : Hole M (M.vertex d) then .inr ⟨M.vertex d, h⟩ else .inl (M.vertex d) := by
  classical
  rfl

omit [Finite E] in
@[local simp] private lemma vertexLeft_inr (d : Rim M) :
    coneVertexLeft M (.inr d) = .inl d.val := rfl

@[local simp] private lemma cone_vertex_old (d : E) :
    (cone M).vertex (old M d) =
      if h : Hole M (M.vertex d) then spoke M ⟨M.vertex d, h⟩ else old M (M.vertex d) := by
  classical
  change Sum.inl (coneVertexLeft M (Sum.inl d)) = _
  rw [vertexLeft_inl]
  split <;> rfl

@[local simp] private lemma cone_vertex_spoke (d : Rim M) :
    (cone M).vertex (spoke M d) = old M d.val := rfl

@[local simp] private lemma cone_vertex_centre (d : Rim M) :
    (cone M).vertex (centre M d) = centre M ((rimFace M).symm d) := rfl

@[local simp] private lemma cone_face_old (d : E) :
    (cone M).face (old M d) =
      if h : Hole M d then spoke M (rimFace M ⟨d, h⟩) else old M (M.face d) := by
  classical
  rw [AMap.face_apply, cone_edge_old, cone_vertex_old]
  by_cases h : Hole M d
  · rw [dite_eq_left h, dite_eq_left (show Hole M (M.vertex (M.edge d)) from (hole_face M d).mpr h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ Hole M (M.vertex (M.edge d)) from mt (hole_face M d).mp h)]
    rfl

@[local simp] private lemma cone_face_spoke (d : Rim M) :
    (cone M).face (spoke M d) = centre M ((rimFace M).symm d) := rfl

@[local simp] private lemma cone_face_centre (d : Rim M) :
    (cone M).face (centre M d) = old M d.val := rfl

private lemma cone_tri : (cone M).AllTri := by
  classical
  have ht (d : E) (hd : Hole M d) :
      Tri3 (cone M).face (old M d) ∧ Tri3 (cone M).face (spoke M (rimFace M ⟨d, hd⟩)) ∧
        Tri3 (cone M).face (centre M ⟨d, hd⟩) := by
    have h₀ : (cone M).face (old M d) = spoke M (rimFace M ⟨d, hd⟩) := by
      rw [cone_face_old, dite_eq_left hd]
    have h₁ : (cone M).face (spoke M (rimFace M ⟨d, hd⟩)) = centre M ⟨d, hd⟩ := by
      rw [cone_face_spoke, Equiv.symm_apply_apply]
    have h₂ : (cone M).face (centre M ⟨d, hd⟩) = old M d := rfl
    simp only [Tri3, h₀, h₁, h₂]
    simp [old, spoke, centre]
  rintro ((d | d) | d)
  · change Tri3 (cone M).face (old M d)
    by_cases hd : Hole M d
    · exact (ht d hd).1
    have hgood : Function.minimalPeriod M.face d = 3 := not_not.mp hd
    have htri := (card_sameCycle_eq_three_iff M.face d).mp
      ((minimalPeriod_eq_natCard M.face d).symm.trans hgood)
    have h₁ := mt (hole_face M d).mp hd
    have h₂ := mt (hole_face M (M.face d)).mp h₁
    unfold Tri3
    rw [cone_face_old, dite_eq_right hd, cone_face_old, dite_eq_right h₁,
      cone_face_old, dite_eq_right h₂]
    simpa [Tri3, old] using htri
  · have h := (ht ((rimFace M).symm d).val ((rimFace M).symm d).property).2.1
    change Tri3 (cone M).face (spoke M d)
    simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using h
  · exact (ht d.val d.property).2.2

private def vertexProjection : E ⊕ Rim M → E := Sum.elim id Subtype.val

omit [Finite E] in
private lemma proj_vertex (x : E ⊕ Rim M) :
    M.vertex.SameCycle (vertexProjection M (coneVertexLeft M x)) (vertexProjection M x) := by
  classical
  rcases x with d | d
  · rw [vertexLeft_inl]
    split <;> exact (sameCycle_of_eq rfl : M.vertex.SameCycle d (M.vertex d)).symm
  · exact SameCycle.refl _ _

omit [Finite E] in
private lemma incl_vertex (d : E) :
    (coneVertexLeft M).SameCycle (.inl d) (.inl (M.vertex d)) := by
  classical
  have h := sameCycle_of_eq (f := coneVertexLeft M) (x := Sum.inl d) rfl
  rw [vertexLeft_inl] at h
  split at h
  · exact h.trans (sameCycle_of_eq (vertexLeft_inr M _))
  · exact h

omit [Finite E] in
private lemma lift_vertex (x : E ⊕ Rim M) :
    (coneVertexLeft M).SameCycle x (.inl (vertexProjection M x)) := by
  rcases x with d | d
  · exact SameCycle.refl _ _
  · exact sameCycle_of_eq (vertexLeft_inr M d)

private lemma card_cone_vertex :
    Nat.card (OrbitClass (cone M).vertex) =
      Nat.card (OrbitClass M.vertex) + Nat.card (OrbitClass (rimFace M)) := by
  change Nat.card (OrbitClass (Perm.sumCongr (coneVertexLeft M) (rimFace M).symm)) = _
  rw [card_orbit_sumCongr, card_orbitClass_eq_of_proj _ M.vertex Sum.inl (vertexProjection M)
    (proj_vertex M) (incl_vertex M) (lift_vertex M) (fun d => SameCycle.refl _ _)]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := Quotient.map id (fun _ _ h => sameCycle_inv.mp h)
      invFun := Quotient.map id (fun _ _ h => sameCycle_inv.mpr h)
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }

private abbrev Kept := {d // ¬ Hole M d}

private def keptFace : Perm (Kept M) :=
  M.face.subtypePerm (fun d => not_congr (hole_face M d))

private lemma card_old_face :
    Nat.card (OrbitClass M.face) =
      Nat.card (OrbitClass (rimFace M)) + Nat.card (OrbitClass (keptFace M)) := by
  classical
  rw [← card_orbit_sumCongr]
  apply card_orbit_conj (Equiv.sumCompl (Hole M)).symm
  intro d
  by_cases hd : Hole M d
  · simp [Equiv.sumCompl, hd, (hole_face M d).mpr hd, rimFace]
  · simp [Equiv.sumCompl, hd, mt (hole_face M d).mp hd, keptFace]

private def faceProjection : Filled M → Rim M ⊕ Kept M := by
  classical
  exact Sum.elim (Sum.elim (Equiv.sumCompl (Hole M)).symm
    (fun d => .inl ((rimFace M).symm d))) Sum.inl

private def faceSection : Rim M ⊕ Kept M → Filled M := fun d =>
  old M (Equiv.sumCompl (Hole M) d)

private lemma card_cone_face :
    Nat.card (OrbitClass (cone M).face) =
      Nat.card (Rim M) + Nat.card (OrbitClass (keptFace M)) := by
  classical
  let p : Perm (Rim M ⊕ Kept M) := Perm.sumCongr (.refl _) (keptFace M)
  have oldR (d : Rim M) : faceProjection M (old M d.val) = .inl d := by
    simp [faceProjection, old, Equiv.sumCompl, d.property]
  have oldK (d : Kept M) : faceProjection M (old M d.val) = .inr d := by
    simp [faceProjection, old, Equiv.sumCompl, d.property]
  have hsR (d : Rim M) : faceSection M (.inl d) = old M d.val := rfl
  have hsK (d : Kept M) : faceSection M (.inr d) = old M d.val := rfl
  have hsp (d : Rim M) :
      faceProjection M (spoke M d) = .inl ((rimFace M).symm d) := rfl
  have hce (d : Rim M) : faceProjection M (centre M d) = .inl d := rfl
  have h₁ (x) : p.SameCycle (faceProjection M ((cone M).face x)) (faceProjection M x) := by
    rcases x with (d | d) | d
    · change p.SameCycle (faceProjection M ((cone M).face (old M d)))
        (faceProjection M (old M d))
      by_cases hd : Hole M d
      · rw [cone_face_old, dite_eq_left hd, hsp, Equiv.symm_apply_apply, oldR ⟨d, hd⟩]
      · rw [cone_face_old, dite_eq_right hd, oldK ⟨d, hd⟩]
        change p.SameCycle (faceProjection M (old M (keptFace M ⟨d, hd⟩).val)) _
        rw [oldK]
        exact (sameCycle_of_eq (f := p) (x := Sum.inr ⟨d, hd⟩) rfl).symm
    · change p.SameCycle (faceProjection M ((cone M).face (spoke M d))) _
      rw [cone_face_spoke, hce, show Sum.inl (Sum.inr d) = spoke M d from rfl, hsp]
    · change p.SameCycle (faceProjection M ((cone M).face (centre M d))) _
      rw [cone_face_centre, oldR d, show Sum.inr d = centre M d from rfl, hce]
  have h₂ (x) : (cone M).face.SameCycle (faceSection M x) (faceSection M (p x)) := by
    rcases x with d | d
    · exact SameCycle.refl _ _
    · rw [show p (.inr d) = .inr (keptFace M d) from rfl, hsK, hsK]
      exact sameCycle_of_eq (by rw [cone_face_old, dite_eq_right d.property]; rfl)
  have h₃ (x) : (cone M).face.SameCycle x (faceSection M (faceProjection M x)) := by
    rcases x with (d | d) | d
    · change (cone M).face.SameCycle (old M d) (faceSection M (faceProjection M (old M d)))
      by_cases hd : Hole M d
      · rw [oldR ⟨d, hd⟩, hsR]
      · rw [oldK ⟨d, hd⟩, hsK]
    · change (cone M).face.SameCycle (spoke M d) (faceSection M (faceProjection M (spoke M d)))
      rw [hsp, hsR]
      exact (sameCycle_of_eq (cone_face_spoke M d)).trans (sameCycle_of_eq (cone_face_centre M _))
    · change (cone M).face.SameCycle (centre M d) (faceSection M (faceProjection M (centre M d)))
      rw [hce, hsR]
      exact sameCycle_of_eq (cone_face_centre M d)
  have h₄ (x) : p.SameCycle (faceProjection M (faceSection M x)) x := by
    rcases x with d | d
    · rw [hsR, oldR]
    · rw [hsK, oldK]
  rw [card_orbitClass_eq_of_proj _ p _ _ h₁ h₂ h₃ h₄, card_orbit_sumCongr]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := Quotient.lift id (fun a b hab => by
        change (1 : Perm (Rim M)).SameCycle a b at hab
        obtain ⟨z, hz⟩ := hab
        simpa using hz)
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun _ => rfl }

/-- Each coned face of degree `k` contributes one vertex and `k` edges and is
replaced by `k` triangular faces. These changes preserve the Euler relation. -/
private lemma cone_valid (hM : M.Valid) : (cone M).Valid := by
  classical
  have hα : ∀ x, (cone M).edge ((cone M).edge x) = x := by
    rintro ((d | d) | d)
    · exact congrArg (old M) (hM.1 d)
    · rfl
    · rfl
  refine ⟨hα, ?_, ?_, ?_⟩
  · rintro ((d | d) | d)
    · intro h
      exact hM.2.1 d (Sum.inl.inj (Sum.inl.inj h))
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
  · rw [rotationConnected_iff_efConn _ _ hα]
    intro C hC x hx y
    have old_next (d : E) (hd : old M d ∈ C) : old M (M.face d) ∈ C := by
      have hf := (hC _ hd).2
      change (cone M).face (old M d) ∈ C at hf
      rw [cone_face_old] at hf
      split at hf
      · exact (hC _ (hC _ hf).1).2
      · exact hf
    let C₀ : Set E := {d | old M d ∈ C}
    have hC₀ : ∀ d ∈ C₀, M.edge d ∈ C₀ ∧ M.face d ∈ C₀ :=
      fun d hd => ⟨(hC _ hd).1, old_next d hd⟩
    have hex : ∃ d, d ∈ C₀ := by
      rcases x with (d | d) | d
      · exact ⟨d, hx⟩
      · exact ⟨d.val, (hC _ (hC _ hx).1).2⟩
      · exact ⟨d.val, (hC _ hx).2⟩
    obtain ⟨d, hd⟩ := hex
    have hall := (rotationConnected_iff_efConn _ _ hM.1).mp hM.2.2.1 C₀ hC₀ d hd
    have hsp (a : Rim M) : spoke M a ∈ C := by
      have h := (hC _ (hall ((rimFace M).symm a).val)).2
      change (cone M).face (old M ((rimFace M).symm a).val) ∈ C at h
      simpa only [cone_face_old, dite_eq_left ((rimFace M).symm a).property, Subtype.coe_eta,
        Equiv.apply_symm_apply] using h
    rcases y with (a | a) | a
    · exact hall a
    · exact hsp a
    · exact (hC _ (hsp a)).1
  · rw [card_cone_vertex, card_cone_face, Nat.card_sum, Nat.card_sum]
    have h := hM.2.2.2
    rw [card_old_face] at h
    omega

private def dartModel (κ : E → Colour) : DartMap E Colour :=
  ⟨Set.univ, M.edge, M.vertex, κ, some M.root⟩

private def coneColour (κ : E → Colour) : Filled M → Colour :=
  Sum.elim (Sum.elim κ (κ ∘ Subtype.val)) (fun _ => .white)

private lemma cone_colour (κ : E → Colour) (hκ : (dartModel M κ).IsVertexColouring) :
    (dartModel (cone M) (coneColour M κ)).IsVertexColouring := by
  intro x _
  change coneColour M κ ((cone M).vertex x) = coneColour M κ x
  rcases x with (d | d) | d
  · change coneColour M κ ((cone M).vertex (old M d)) = κ d
    rw [cone_vertex_old]
    split <;> exact hκ d (Set.mem_univ _)
  · rfl
  · rfl

private lemma firstReturn_old (d : E) :
    firstReturn (cone M).vertex (Set.range (old M)) (old M d) = old M (M.vertex d) := by
  classical
  by_cases hd : Hole M (M.vertex d)
  · have hrun : (⇑(cone M).vertex)^[2] (old M d) = old M (M.vertex d) := by
      rw [Function.iterate_succ_apply', Function.iterate_one, cone_vertex_old, dite_eq_left hd,
        cone_vertex_spoke]
    rw [← hrun]
    apply SubmapPlanar.firstReturn_eq_iterate (by omega)
    · rw [Function.iterate_succ_apply', Function.iterate_one, cone_vertex_old, dite_eq_left hd,
        cone_vertex_spoke]
      exact Set.mem_range_self _
    · intro j hj hj2
      have : j = 1 := by omega
      subst j
      rw [Function.iterate_one, cone_vertex_old, dite_eq_left hd]
      rintro ⟨a, ha⟩
      cases ha
  · have hrun : (⇑(cone M).vertex)^[1] (old M d) = old M (M.vertex d) := by
      rw [Function.iterate_one, cone_vertex_old, dite_eq_right hd]
    rw [← hrun]
    apply SubmapPlanar.firstReturn_eq_iterate one_pos
    · rw [Function.iterate_one, cone_vertex_old, dite_eq_right hd]
      exact Set.mem_range_self _
    · omega

private lemma firstReturn_embed (S : Set E) (d : E) (hd : d ∈ S) :
    firstReturn (firstReturn (cone M).vertex (Set.range (old M))) (old M '' S) (old M d) =
      old M (firstReturn M.vertex S d) := by
  have hinj : Function.Injective (old M) := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  let f := firstReturn (cone M).vertex (Set.range (old M))
  have hi (j : ℕ) : f^[j] (old M d) = old M ((⇑M.vertex)^[j] d) := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact firstReturn_old M _
  obtain ⟨k, hk, hmem, hmin, hfirst⟩ :=
    SubmapPlanar.firstReturn_spec (SubmapPlanar.exists_iterate_succ_mem M.vertex hd)
  rw [hfirst, SubmapPlanar.firstReturn_eq_iterate hk (f := f) (S := old M '' S), hi]
  · rw [hi]
    exact Set.mem_image_of_mem _ hmem
  · intro j hj hjk
    rw [hi]
    rintro ⟨a, ha, heq⟩
    exact hmin j hj hjk (hinj heq ▸ ha)

open SubmapPlanar InterfaceCount

private lemma reach_cone (κ : E → Colour) (hW : (dartModel M κ).IsWellFormed)
    (r : ℕ) (hkeep : ∀ n < r, ∀ d ∈ (dartModel M κ).reach n, ¬ Hole M d) :
    ∀ n < r, (dartModel (cone M) (coneColour M κ)).reach n =
      old M '' (dartModel M κ).reach n := by
  let X := dartModel M κ
  let Y := dartModel (cone M) (coneColour M κ)
  have hiter {n d} (hn : n < r) (hd : d ∈ X.reach n) (k : ℕ) :
      Y.vertex^[k] (old M d) = old M (X.vertex^[k] d) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change (cone M).vertex (old M (X.vertex^[k] d)) = _
      have h := hkeep n hn _ (reach_vertex hW (reach_vertex_iterate hW hd k))
      change ¬ Hole M (M.vertex (X.vertex^[k] d)) at h
      rw [cone_vertex_old, dite_eq_right h]
      rfl
  have hroot0 : M.root ∈ X.reach 0 := ⟨Set.mem_univ _, M.root, rfl, 0, rfl⟩
  intro n hn
  induction n with
  | zero =>
    ext x
    rw [mem_reach_zero]
    constructor
    · rintro ⟨_, a, ha, k, hk⟩
      change some (old M M.root) = some a at ha
      have he := Option.some.inj ha
      subst a
      rw [hiter hn hroot0 k] at hk
      exact ⟨_, reach_vertex_iterate hW hroot0 k, hk⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨_, a, ha, k, hk⟩ := (mem_reach_zero X d).mp hd
      change some M.root = some a at ha
      have he := Option.some.inj ha
      subst a
      exact ⟨Set.mem_univ _, old M M.root, rfl, k, (hiter hn hroot0 k).trans (congrArg (old M) hk)⟩
  | succ n ih =>
    have hprev := ih (by omega)
    ext x
    rw [mem_reach_succ]
    constructor
    · rintro (hx | ⟨_, y, hy, k, hk⟩)
      · rw [hprev] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        exact ⟨d, reach_mono (Nat.le_succ n) hd, rfl⟩
      · rw [hprev] at hy
        obtain ⟨d, hd, rfl⟩ := hy
        change Y.vertex^[k] (old M (X.edge d)) = x at hk
        rw [hiter hn (reach_edge hW hd) k] at hk
        exact ⟨_, reach_vertex_iterate hW (reach_edge hW hd) k, hk⟩
    · rintro ⟨d, hd, rfl⟩
      rcases (mem_reach_succ X n d).mp hd with hd | ⟨_, a, ha, k, hk⟩
      · exact Or.inl (hprev ▸ Set.mem_image_of_mem (old M) hd)
      · exact Or.inr ⟨Set.mem_univ _, old M a, hprev ▸ Set.mem_image_of_mem (old M) ha,
          k, (hiter hn (reach_edge hW ha) k).trans (congrArg (old M) hk)⟩

private lemma ball_cone (κ : E → Colour) (hW : (dartModel M κ).IsWellFormed)
    (r : ℕ) (hkeep : ∀ n < r, ∀ d ∈ (dartModel M κ).reach n, ¬ Hole M d) :
    ((dartModel M κ).ball r).IsIsomorphic ((dartModel (cone M) (coneColour M κ)).ball r) := by
  let X := dartModel M κ
  let Y := dartModel (cone M) (coneColour M κ)
  have hinj : Function.Injective (old M) := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  have hr := reach_cone M κ hW r hkeep
  have hb : Y.ballDarts r = old M '' X.ballDarts r := by
    ext x
    rw [mem_ballDarts]
    constructor
    · rintro ⟨_, n, hn, hx | hx⟩
      · rw [hr n hn] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        exact ⟨d, (mem_ballDarts X r d).mpr ⟨Set.mem_univ _, n, hn, Or.inl hd⟩, rfl⟩
      · rw [hr n hn] at hx
        obtain ⟨d, hd, hdx⟩ := hx
        have hx : old M (X.edge d) = x := by
          have hxx : Y.edge (Y.edge x) = x := by
            rcases x with (a | a) | a
            · exact congrArg (old M) (hW.edge_edge a (Set.mem_univ _))
            · rfl
            · rfl
          exact (congrArg Y.edge hdx).trans hxx
        exact ⟨X.edge d, (mem_ballDarts X r _).mpr ⟨Set.mem_univ _, n, hn,
          Or.inr (by
            have he : X.edge (X.edge d) = d := hW.edge_edge d (Set.mem_univ _)
            rwa [he])⟩, hx⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨_, n, hn, hd | hd⟩ := (mem_ballDarts X r d).mp hd
      · exact ⟨Set.mem_univ _, n, hn, Or.inl ((hr n hn).symm ▸ Set.mem_image_of_mem _ hd)⟩
      · exact ⟨Set.mem_univ _, n, hn, Or.inr ((hr n hn).symm ▸ Set.mem_image_of_mem _ hd)⟩
  refine ⟨old M, ⟨?_, hinj.injOn, ?_⟩, ?_, ?_⟩
  · intro d hd
    change old M d ∈ Y.ballDarts r
    rw [hb]
    exact Set.mem_image_of_mem _ hd
  · intro x hx
    change x ∈ Y.ballDarts r at hx
    exact hb ▸ hx
  · by_cases h : r = 0 <;> simp [DartMap.ball, DartMap.restrict, dartModel, cone, h]
  · intro d hd
    refine ⟨rfl, ?_, rfl⟩
    change old M (firstReturn M.vertex (X.ballDarts r) d) =
      firstReturn (cone M).vertex (Y.ballDarts r) (old M d)
    rw [hb, ← firstReturn_firstReturn (S := Set.range (old M))]
    · exact (firstReturn_embed M _ _ hd).symm
    · intro x hx
      obtain ⟨d, _, rfl⟩ := hx
      exact Set.mem_range_self _
    · obtain ⟨k, hk⟩ := exists_iterate_succ_mem (cone M).vertex (S := {old M d}) rfl
      exact ⟨k + 1, Nat.succ_pos _, hk⟩
    · exact Set.mem_image_of_mem _ hd

private lemma classify_cone (κ : E → Colour) (hκ : (dartModel M κ).IsVertexColouring)
    (hM : M.Valid) :
    ∃ b : BallType Colour, b.IsColouredTriangulation ∧
      ∀ r, b.truncate r = ((dartModel (cone M) (coneColour M κ)).ball r).classify := by
  let hY := cone_valid M hM
  let T := Cap.realize (cone M) hY
  let R := chosenRaw T.2
  obtain ⟨e, he, hv, hroot⟩ := Cap.aiso_chosenRaw_realize hY
  let κ' : Fin (2 * T.1) → Colour := coneColour M κ ∘ e
  let b : BallType Colour := ⟨some T, κ'⟩
  have hb : (dartModel (cone M) (coneColour M κ)).IsIsoTo b := by
    refine ⟨e, e.injective, e.surjective.range_eq, ?_, ?_⟩
    · exact congrArg some hroot.symm
    · intro i
      exact ⟨(he i).symm, (hv i).symm, rfl⟩
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · have hT : (Cap.toA R).AllTri :=
      (Cap.iso_allTri he hv).mpr (cone_tri M)
    have h := (Cap.isSphereTriangulation_ofRaw_iff R).mpr hT
    change IsSphereTriangulation b.shape
    rwa [Cap.ofRaw_chosenRaw] at h
  · change (DartMap.ofRawMap R κ').IsVertexColouring
    intro i _
    change coneColour M κ (e (R.rotation.vertex i)) = coneColour M κ (e i)
    rw [show e (R.rotation.vertex i) = (cone M).vertex (e i) from hv i]
    exact cone_colour M κ hκ _ (Set.mem_univ _)
  · intro r
    change ((DartMap.ofRawMap R κ').ball r).classify = _
    have hi := DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hb
    have hw := DartMap.ofRawMap_isWellFormed R κ'
    exact (hi.ball hw.isClosed r).classify_eq (hw.ball r)

private lemma reach_map {E D : Type} {X : DartMap E Colour} {Y : DartMap D Colour}
    {f : E → D} (hX : X.IsWellFormed) (hf : Set.MapsTo f X.darts Y.darts)
    (hroot : X.root.map f = Y.root)
    (hcomm : ∀ x ∈ X.darts, f (X.edge x) = Y.edge (f x) ∧ f (X.vertex x) = Y.vertex (f x)) :
    ∀ n, Set.MapsTo f (X.reach n) (Y.reach n) := by
  have hiter {a : E} (ha : a ∈ X.darts) (k : ℕ) :
      X.vertex^[k] a ∈ X.darts ∧ f (X.vertex^[k] a) = Y.vertex^[k] (f a) := by
    induction k with
    | zero => exact ⟨ha, rfl⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨hX.vertex_mem _ ih.1, ((hcomm _ ih.1).2).trans (congrArg Y.vertex ih.2)⟩
  intro n
  induction n with
  | zero =>
    intro d hd
    obtain ⟨hd, a, ha, k, hk⟩ := (mem_reach_zero X d).mp hd
    exact ⟨hf hd, f a, by simpa only [ha, Option.map_some] using hroot.symm,
      k, (hiter (hX.root_mem a ha) k).2.symm.trans (congrArg f hk)⟩
  | succ n ih =>
    intro d hd
    rcases (mem_reach_succ X n d).mp hd with hd | ⟨hd, a, ha, k, hk⟩
    · exact Or.inl (ih hd)
    · have ha' := reach_subset_darts X n ha
      refine Or.inr ⟨hf hd, f a, ih ha, k, ?_⟩
      rw [← (hcomm a ha').1, ← (hiter (hX.edge_mem a ha') k).2, hk]

private lemma ball_colouring {D : Type} {X : DartMap D Colour} (hX : X.IsColTri) (s : ℕ) :
    (X.ball s).IsVertexColouring := by
  intro d hd
  change X.deco (firstReturn X.vertex (X.ballDarts s) d) = X.deco d
  classical
  by_cases h : ∃ k : ℕ, X.vertex^[k + 1] d ∈ X.ballDarts s
  · obtain ⟨k, _, _, _, hk⟩ := firstReturn_spec h
    rw [hk]
    have hd' := ((mem_ballDarts X s d).mp hd).1
    have hc (j : ℕ) : X.vertex^[j] d ∈ X.darts ∧ X.deco (X.vertex^[j] d) = X.deco d := by
      induction j with
      | zero => exact ⟨hd', rfl⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨hX.1.vertex_mem _ ih.1, (hX.2.1 _ ih.1).trans ih.2⟩
    exact (hc k).2
  · simp only [firstReturn, dite_eq_right h]

private lemma triangle_on_small_reach {D : Type} {X : DartMap D Colour}
    (hX : X.IsColTri) {r n : ℕ} (hn : n < r) {d : D} (hd : d ∈ X.reach n) :
    let F := (X.ball (r + 1)).face
    F d ≠ d ∧ F (F (F d)) = d := by
  have hdD := reach_subset_darts X n hd
  have htri := hX.2.2.1 d hdD
  have h3 := Function.iterate_minimalPeriod (f := X.face) (x := d)
  rw [htri] at h3
  change X.face (X.face (X.face d)) = d at h3
  have h1 : X.face d ≠ d := by
    intro hf
    have he := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hf
    omega
  have hfd := reach_face hX.1 hd
  have hffd := reach_face hX.1 hfd
  have hback : X.edge (X.face (X.face d)) ∈ X.reach n := by
    let a := X.edge (X.face (X.face d))
    have hav : X.vertex a = d := h3
    obtain ⟨k, hk, hk'⟩ := hX.1.vertex_periodic a
      (hX.1.edge_mem _ (reach_subset_darts X _ hffd))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Function.iterate_succ_apply, hav] at hk'
    change a ∈ X.reach n
    exact hk' ▸ reach_vertex_iterate hX.1 hd j
  have hff : X.face (X.face d) ∈ X.reach (n + 1) := by
    have h := reach_edge hX.1 hback
    rwa [hX.1.edge_edge _ (reach_subset_darts X _ hffd)] at h
  have heq {a} (ha : X.face a ∈ X.ballDarts (r + 1)) :
      (X.ball (r + 1)).face a = X.face a := by
    apply firstReturn_eq_iterate (k := 1) one_pos
    · exact ha
    · omega
  have h₀ := heq (mem_ballDarts_of_reach hfd (by omega))
  have h₁ := heq (mem_ballDarts_of_reach hff (by omega))
  have h₂ : (X.ball (r + 1)).face (X.face (X.face d)) = X.face (X.face (X.face d)) :=
    heq (h3.symm ▸ mem_ballDarts_of_reach hd (by omega))
  constructor
  · rwa [h₀]
  · rw [h₀, h₁, h₂, h3]

/-- The extra layer supplies all three sides of every face incident to an interior vertex. -/
private lemma complete_raw_ball {D : Type} {X : DartMap D Colour} (hX : X.IsColTri) (r : ℕ)
    {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → Colour)
    (hi : (X.ball (r + 1)).IsIsoToRaw R κ) :
    ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate r = (X.ball r).classify := by
  let M := Cap.toA R
  let Z := DartMap.ofRawMap R κ
  have hZ := DartMap.ofRawMap_isWellFormed R κ
  have hIso := DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hi
  obtain ⟨f, hf, hroot, hcomm⟩ := hIso
  have hκ : (dartModel M κ).IsVertexColouring := by
    intro d hd
    have h := (hcomm d hd).2.2
    have hv := (hcomm d hd).2.1
    change Z.deco (Z.vertex d) = Z.deco d
    rw [← (hcomm _ (hZ.vertex_mem d hd)).2.2, hv, ball_colouring hX _ _ (hf.mapsTo hd), h]
  have hmap := reach_map hZ hf.mapsTo hroot (fun d hd => ⟨(hcomm d hd).1, (hcomm d hd).2.1⟩)
  have hface (d : Fin (2 * m)) : f (M.face d) = (X.ball (r + 1)).face (f d) := by
    change f (Z.vertex (Z.edge d)) = _
    rw [(hcomm _ (Set.mem_univ _)).2.1, (hcomm d (Set.mem_univ _)).1]
    rfl
  have hkeep (n : ℕ) (hn : n < r) (d : Fin (2 * m)) (hd : d ∈ Z.reach n) : ¬ Hole M d := by
    have hfd := hmap n hd
    rw [DartMap.reach_ball_eq hX.1 (show n < r + 1 by omega)] at hfd
    obtain ⟨hnf, hthird⟩ := triangle_on_small_reach hX hn hfd
    have hp : Function.minimalPeriod M.face d = 3 := by
      apply Function.minimalPeriod_eq_prime
      · change M.face (M.face (M.face d)) = d
        apply hf.injOn (Set.mem_univ _) (Set.mem_univ _)
        rwa [hface, hface, hface]
      · intro he
        exact hnf ((hface d).symm.trans (congrArg f he))
    exact fun h => h hp
  obtain ⟨b, hb, htr⟩ := classify_cone M κ hκ (Cap.toA_valid R)
  have hcone := ball_cone M κ hZ r hkeep
  have hsmall := (DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hi).ball hZ.isClosed r
  have hs := DartMap.ball_ball_isIsomorphic hX.1 (show r ≤ r + 1 by omega)
  refine ⟨b, hb, ?_⟩
  calc
    b.truncate r = ((dartModel (cone M) (coneColour M κ)).ball r).classify := htr r
    _ = (Z.ball r).classify := (hcone.classify_eq (hZ.ball r)).symm
    _ = ((X.ball (r + 1)).ball r).classify := hsmall.classify_eq (hZ.ball r)
    _ = (X.ball r).classify := hs.classify_eq ((hX.1.ball _).ball _)

end

end PercolationLooptrees.Proofs.SphereCompletion

namespace PercolationLooptrees

/-- Each ball of a nonempty coloured triangulation has a finite coloured sphere completion. -/
theorem DartMap.exists_sphere_completion {D : Type} {X : DartMap D Colour} (hX : X.IsColTri)
    (hρ : X.root ≠ none) (r : ℕ) :
    ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate r = (X.ball r).classify := by
  obtain ⟨⟨shape, κ⟩, hiso⟩ := hX.2.2.2 (r + 1)
  rcases shape with _ | ⟨m, R⟩
  · have he : (X.ball (r + 1)).root = none := hiso.1
    exact (hρ (by simpa [DartMap.ball, DartMap.restrict] using he)).elim
  · exact Proofs.SphereCompletion.complete_raw_ball hX r (chosenRaw R) κ hiso

/-- A nonempty coloured triangulation realizes a limit of finite coloured sphere triangulations. -/
theorem LocalMap.isTriangulationLimit_of_isColTri {M : LocalMap Colour} {D : Type}
    {X : DartMap D Colour} (hX : X.IsRealization M) (hc : X.IsColTri) (hρ : X.root ≠ none) :
    M.IsTriangulationLimit := by
  intro r
  rw [← DartMap.classify_eq_of_isIsoTo (hX.2 r)]
  exact DartMap.exists_sphere_completion hc hρ r

end PercolationLooptrees
