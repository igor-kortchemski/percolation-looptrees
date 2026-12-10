/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.Shared.PeelingCarrier
public import BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Root-edge peeling of simple-boundary triangulations
-/

public section

noncomputable section

namespace PercolationLooptrees.Peeling

open BGW BGW.RandomMaps Equiv Equiv.Perm

local notation "SBT" => SimpleBoundaryTriangulation

private theorem sbt_ext {j p : ℕ} {T U : SBT j p} (h : T.1.1 = U.1.1) : T = U :=
  Subtype.ext (Subtype.ext h)

/-! ### Representatives -/

section Rep

variable {j p : ℕ}

/-- The chosen representative map of a class. -/
private def sRep (T : SBT j p) : AMap (Fin (2 * T.1.1.1)) := rep T.1.1

private theorem sRep_valid (T : SBT j p) : (sRep T).Valid := rep_valid _

private theorem sRep_simple (T : SBT j p) : (sRep T).Simple := (rep_simple _).mpr T.1.2.1

private theorem sRep_perim (T : SBT j p) : (sRep T).perim = p := (rep_perim _).trans T.1.2.2

private theorem sRep_tri (T : SBT j p) : (sRep T).Tri := (rep_tri _).mpr T.2.1

private theorem sRep_inner (T : SBT j p) : (sRep T).inner = j := (rep_inner _).trans T.2.2

private theorem sRep_inv (T : SBT j p) : ∀ d, (sRep T).edge ((sRep T).edge d) = d :=
  (sRep_valid T).1

private theorem sRep_realize (T : SBT j p) : realize (sRep T) (sRep_valid T) = T.1.1 :=
  realize_rep _

/-- The class of a valid map with the right observables. -/
private def mkSBT {D : Type} [Finite D] (M : AMap D) (hM : M.Valid) (hS : M.Simple)
    (hp : M.perim = p) (hT : M.Tri) (hj : M.inner = j) : SBT j p :=
  ⟨⟨realize M hM, (realize_simple hM).mpr hS, (realize_perimeter hM).trans hp⟩,
    (realize_tri hM).mpr hT, (realize_inner hM).trans hj⟩

private theorem eq_mkSBT_iff {D : Type} [Finite D] (T : SBT j p) {M : AMap D}
    (hM : M.Valid) (hS : M.Simple) (hp : M.perim = p) (hT : M.Tri) (hj : M.inner = j) :
    T = mkSBT M hM hS hp hT hj ↔ AIso (sRep T) M := by
  rw [← realize_eq_iff (sRep_valid T) hM, sRep_realize]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    exact sbt_ext h

private theorem aiso_sRep_mkSBT {D : Type} [Finite D] {M : AMap D}
    (hM : M.Valid) (hS : M.Simple) (hp : M.perim = p) (hT : M.Tri) (hj : M.inner = j) :
    AIso (sRep (mkSBT M hM hS hp hT hj)) M :=
  (eq_mkSBT_iff _ hM hS hp hT hj).mp rfl

private theorem sRep_aiso_iff (T U : SBT j p) : AIso (sRep T) (sRep U) ↔ T = U := by
  rw [← realize_eq_iff (sRep_valid T) (sRep_valid U), sRep_realize, sRep_realize]
  exact ⟨fun h => sbt_ext h, fun h => by rw [h]⟩

end Rep

/-! ### The two insertions -/

private theorem AMap.perim_pos {D : Type} [Finite D] (M : AMap D) : 0 < M.perim := by
  let _ : Nonempty {d // M.IsExt d} := ⟨⟨_, M.isExt_edge_root⟩⟩
  exact Nat.card_pos

private theorem insA_props {D : Type} [Fintype D] [DecidableEq D] {M : AMap D} (hM : M.Valid)
    (hS : M.Simple) (hT : M.Tri) {p i : ℕ} (hp1 : 1 ≤ p) (hp : M.perim = p + 1)
    (hi : M.inner = i) :
    (ins M).Valid ∧ (ins M).Simple ∧ (ins M).Tri ∧ (ins M).perim = p ∧
      (ins M).inner = i + 1 := by
  have h12 := M.t12_of_perim (by omega)
  have hS' : (ins M).Simple :=
    (ins_simple_iff h12).mpr fun x y hx hy _ _ hxy => (M.simple_iff.mp hS) x y hx hy hxy
  refine ⟨ins_valid hM h12, hS', (ins_tri_iff h12).mpr hT, ?_, ?_⟩
  · have := ins_perim h12
    omega
  · have h1 := ins_card_vertex (M := M)
    have h2 := (ins M).card_vertex_eq hS'
    have h3 := M.card_vertex_eq hS
    have h4 := ins_perim h12
    omega

private theorem insB_props {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁] [Fintype D₂]
    [DecidableEq D₂] {T₁ : AMap D₁} {T₂ : AMap D₂} (h₁ : T₁.Valid) (h₂ : T₂.Valid)
    (s₁ : T₁.Simple) (s₂ : T₂.Simple) (t₁ : T₁.Tri) (t₂ : T₂.Tri) :
    (ins (glue T₁ T₂)).Valid ∧ (ins (glue T₁ T₂)).Simple ∧ (ins (glue T₁ T₂)).Tri ∧
      (ins (glue T₁ T₂)).perim + 1 = T₁.perim + T₂.perim ∧
      (ins (glue T₁ T₂)).inner = T₁.inner + T₂.inner := by
  have h12 := glue_t12 T₁ T₂
  have hS' : (ins (glue T₁ T₂)).Simple :=
    (ins_simple_iff h12).mpr (glue_simple_cond T₁ T₂ s₁ s₂)
  refine ⟨ins_valid (glue_valid T₁ T₂ h₁ h₂) h12, hS',
    (ins_tri_iff h12).mpr (glue_tri T₁ T₂ t₁ t₂), ?_, ?_⟩
  · rw [ins_perim h12, glue_perim]
  · have h1 := ins_card_vertex (M := glue T₁ T₂)
    have h2 := (ins (glue T₁ T₂)).card_vertex_eq hS'
    have h3 := glue_card_vertex T₁ T₂
    have h4 := T₁.card_vertex_eq s₁
    have h5 := T₂.card_vertex_eq s₂
    have h6 := ins_perim h12
    have h7 := glue_perim T₁ T₂
    omega

private theorem ins_vInner_of_simple {D : Type} [Fintype D] [DecidableEq D] {M : AMap D}
    (hS : M.Simple) (h12 : M.t1 ≠ M.t2) : (ins M).VInner := by
  rw [ins_vInner_iff h12]
  intro x hx hx2 hs
  exact hx2 ((M.simple_iff.mp hS) _ _ M.isExt_t2 hx hs).symm

private theorem not_ins_glue_vInner {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁] [Fintype D₂]
    [DecidableEq D₂] (T₁ : AMap D₁) (T₂ : AMap D₂) : ¬ (ins (glue T₁ T₂)).VInner := by
  rw [ins_vInner_iff (glue_t12 T₁ T₂)]
  intro h
  apply h (glueG2 (D₁ := D₁) T₂)
  · rw [glue_isExt]
    exact Or.inr ⟨_, glueG2_def T₂, (T₂.isExt_face_iff _).mpr T₂.isExt_t2⟩
  · rw [glue_t2, glueG2_def]
    simp
  · exact glue_join T₁ T₂

private theorem realize_ins_fst {D : Type} [Fintype D] [DecidableEq D] {M : AMap D}
    (hM : M.Valid) (h : (ins M).Valid) : 2 ≤ (realize (ins M) h).1 := by
  rw [realize_fst, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have h1 := card_eq_two_mul hM
  have h2 : 0 < Nat.card D := by
    let _ : Nonempty D := ⟨M.root⟩
    exact Nat.card_pos
  omega

/-! ### The bijection -/

section Bij

variable (j p : ℕ)

/-- Case (A). -/
private abbrev XA : Type := {_T : SBT (j - 1) (p + 1) // j ≠ 0}

/-- Case (B). -/
private abbrev XB : Type :=
  Σ a : Fin p, Σ x : Finset.antidiagonal j, SBT x.1.1 (a.1 + 1) × SBT x.1.2 (p - a.1)

/-- The single edge. -/
private abbrev XC : Type := {T : SBT j p // T.1.1.1 = 1}

variable {j p}

private theorem phiA_props (hp : 1 ≤ p) (T : XA j p) :
    (ins (sRep T.1)).Valid ∧ (ins (sRep T.1)).Simple ∧ (ins (sRep T.1)).Tri ∧
      (ins (sRep T.1)).perim = p ∧ (ins (sRep T.1)).inner = j := by
  have h := insA_props (sRep_valid T.1) (sRep_simple T.1) (sRep_tri T.1) hp (sRep_perim T.1)
    (sRep_inner T.1)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (by have := T.2; omega)⟩

private def phiA (hp : 1 ≤ p) (T : XA j p) : SBT j p :=
  mkSBT (ins (sRep T.1)) (phiA_props hp T).1 (phiA_props hp T).2.1 (phiA_props hp T).2.2.2.1
    (phiA_props hp T).2.2.1 (phiA_props hp T).2.2.2.2

private theorem phiB_props (y : XB j p) :
    (ins (glue (sRep y.2.2.1) (sRep y.2.2.2))).Valid ∧
      (ins (glue (sRep y.2.2.1) (sRep y.2.2.2))).Simple ∧
      (ins (glue (sRep y.2.2.1) (sRep y.2.2.2))).Tri ∧
      (ins (glue (sRep y.2.2.1) (sRep y.2.2.2))).perim = p ∧
      (ins (glue (sRep y.2.2.1) (sRep y.2.2.2))).inner = j := by
  have h := insB_props (sRep_valid y.2.2.1) (sRep_valid y.2.2.2) (sRep_simple y.2.2.1)
    (sRep_simple y.2.2.2) (sRep_tri y.2.2.1) (sRep_tri y.2.2.2)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · have h1 := h.2.2.2.1
    rw [sRep_perim, sRep_perim] at h1
    have := y.1.2
    omega
  · rw [h.2.2.2.2, sRep_inner, sRep_inner]
    exact Finset.mem_antidiagonal.mp y.2.1.2

private def phiB (y : XB j p) : SBT j p :=
  mkSBT (ins (glue (sRep y.2.2.1) (sRep y.2.2.2))) (phiB_props y).1 (phiB_props y).2.1
    (phiB_props y).2.2.2.1 (phiB_props y).2.2.1 (phiB_props y).2.2.2.2

private def phi (hp : 1 ≤ p) : XA j p ⊕ (XB j p ⊕ XC j p) → SBT j p :=
  Sum.elim (phiA hp) (Sum.elim phiB Subtype.val)

private theorem phiA_aiso (hp : 1 ≤ p) (T : XA j p) :
    AIso (sRep (phiA hp T)) (ins (sRep T.1)) :=
  aiso_sRep_mkSBT _ _ _ _ _

private theorem phiB_aiso (y : XB j p) :
    AIso (sRep (phiB y)) (ins (glue (sRep y.2.2.1) (sRep y.2.2.2))) :=
  aiso_sRep_mkSBT _ _ _ _ _

private theorem phiA_fst (hp : 1 ≤ p) (T : XA j p) : 2 ≤ (phiA hp T).1.1.1 :=
  realize_ins_fst (sRep_valid T.1) _

private theorem phiB_fst (y : XB j p) : 2 ≤ (phiB y).1.1.1 :=
  realize_ins_fst (glue_valid _ _ (sRep_valid y.2.2.1) (sRep_valid y.2.2.2)) _

private theorem phiA_injective (hp : 1 ≤ p) : Function.Injective (phiA (j := j) hp) := by
  intro T U h
  have h' := (sRep_aiso_iff _ _).mpr h
  have hi := (phiA_aiso hp T).symm.trans (h'.trans (phiA_aiso hp U))
  have hTU := ins_cancel (sRep_inv T.1) (sRep_inv U.1)
    ((sRep T.1).t12_of_perim (by rw [sRep_perim]; omega))
    ((sRep U.1).t12_of_perim (by rw [sRep_perim]; omega)) hi
  exact Subtype.ext ((sRep_aiso_iff _ _).mp hTU)

private theorem phiB_injective : Function.Injective (phiB (j := j) (p := p)) := by
  rintro ⟨a, x, T₁, T₂⟩ ⟨a', x', U₁, U₂⟩ h
  have h' := (sRep_aiso_iff _ _).mpr h
  have hi := (phiB_aiso _).symm.trans (h'.trans (phiB_aiso _))
  have hg := ins_cancel (glue_valid _ _ (sRep_valid T₁) (sRep_valid T₂)).1
    (glue_valid _ _ (sRep_valid U₁) (sRep_valid U₂)).1 (glue_t12 _ _) (glue_t12 _ _) hi
  obtain ⟨h₁, h₂⟩ := glue_cancel (sRep_valid T₁) (sRep_valid T₂) (sRep_valid U₁)
    (sRep_valid U₂) (sRep_simple U₁) (sRep_simple U₂) hg
  have ha : a = a' := by
    have := h₁.perim_eq
    rw [sRep_perim, sRep_perim] at this
    exact Fin.ext (by omega)
  subst ha
  have hx : x = x' := by
    have e₁ := h₁.inner_eq
    have e₂ := h₂.inner_eq
    rw [sRep_inner, sRep_inner] at e₁ e₂
    exact Subtype.ext (Prod.ext e₁ e₂)
  subst hx
  have hT₁ : T₁ = U₁ := (sRep_aiso_iff _ _).mp h₁
  have hT₂ : T₂ = U₂ := (sRep_aiso_iff _ _).mp h₂
  rw [hT₁, hT₂]

private theorem phi_injective (hp : 1 ≤ p) : Function.Injective (phi (j := j) hp) := by
  rintro (T | y | c) (U | z | d) h
  · exact congrArg Sum.inl (phiA_injective hp h)
  · exfalso
    have h' := (sRep_aiso_iff _ _).mpr h
    have hi := (phiA_aiso hp T).symm.trans (h'.trans (phiB_aiso z))
    exact not_ins_glue_vInner _ _ (hi.vInner_iff.mp (ins_vInner_of_simple (sRep_simple T.1)
      ((sRep T.1).t12_of_perim (by rw [sRep_perim]; omega))))
  · exfalso
    have h1 := phiA_fst hp T
    change phiA hp T = d.1 at h
    rw [h, d.2] at h1
    omega
  · exfalso
    have h' := (sRep_aiso_iff _ _).mpr h
    have hi := (phiB_aiso y).symm.trans (h'.trans (phiA_aiso hp U))
    exact not_ins_glue_vInner _ _ (hi.vInner_iff.mpr (ins_vInner_of_simple (sRep_simple U.1)
      ((sRep U.1).t12_of_perim (by rw [sRep_perim]; omega))))
  · exact congrArg (fun w => Sum.inr (Sum.inl w)) (phiB_injective h)
  · exfalso
    have h1 := phiB_fst y
    change phiB y = d.1 at h
    rw [h, d.2] at h1
    omega
  · exfalso
    have h1 := phiA_fst hp U
    change c.1 = phiA hp U at h
    rw [← h, c.2] at h1
    omega
  · exfalso
    have h1 := phiB_fst z
    change c.1 = phiB z at h
    rw [← h, c.2] at h1
    omega
  · exact congrArg (fun w => Sum.inr (Sum.inr w)) (Subtype.ext h)

private theorem phi_surjective (hp : 1 ≤ p) : Function.Surjective (phi (j := j) hp) := by
  intro T
  by_cases hm : T.1.1.1 = 1
  · exact ⟨Sum.inr (Sum.inr ⟨T, hm⟩), rfl⟩
  have hr : ¬ (sRep T).IsExt (sRep T).root := by
    intro hr
    have := (sRep T).card_eq_two_of_isExt_root (sRep_valid T) (sRep_simple T) hr
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  by_cases hV : (sRep T).VInner
  · obtain ⟨D', _, _, M', hv', hs', ht', hp', hi', hiso⟩ :=
      decomp_A (sRep_valid T) (sRep_simple T) (sRep_tri T) hr hV
    rw [sRep_perim] at hp'
    rw [sRep_inner] at hi'
    have hj : j ≠ 0 := by omega
    have hj' : M'.inner = j - 1 := by omega
    let T' : SBT (j - 1) (p + 1) := mkSBT M' hv' hs' hp' ht' hj'
    refine ⟨Sum.inl ⟨T', hj⟩, ?_⟩
    apply ((sRep_aiso_iff _ _).mp _).symm
    refine hiso.symm.trans ((ins_aiso (aiso_sRep_mkSBT hv' hs' hp' ht' hj').symm).trans ?_)
    exact (phiA_aiso hp ⟨T', hj⟩).symm
  · obtain ⟨D₁, D₂, _, _, _, _, T₁, T₂, hv₁, hv₂, hs₁, hs₂, ht₁, ht₂, hp', hi', hiso⟩ :=
      decomp_B (sRep_valid T) (sRep_simple T) (sRep_tri T) hr hV
    rw [sRep_perim] at hp'
    rw [sRep_inner] at hi'
    have hpos₁ := T₁.perim_pos
    have hpos₂ := T₂.perim_pos
    let a : Fin p := ⟨T₁.perim - 1, by omega⟩
    let x : Finset.antidiagonal j := ⟨(T₁.inner, T₂.inner), Finset.mem_antidiagonal.mpr hi'⟩
    have hp₁ : T₁.perim = a.1 + 1 := by simp only [a]; omega
    have hp₂ : T₂.perim = p - a.1 := by simp only [a]; omega
    let U₁ : SBT x.1.1 (a.1 + 1) := mkSBT T₁ hv₁ hs₁ hp₁ ht₁ rfl
    let U₂ : SBT x.1.2 (p - a.1) := mkSBT T₂ hv₂ hs₂ hp₂ ht₂ rfl
    refine ⟨Sum.inr (Sum.inl ⟨a, x, U₁, U₂⟩), ?_⟩
    apply ((sRep_aiso_iff _ _).mp _).symm
    refine hiso.symm.trans ((ins_aiso (glue_aiso (aiso_sRep_mkSBT hv₁ hs₁ hp₁ ht₁ rfl).symm
      (aiso_sRep_mkSBT hv₂ hs₂ hp₂ ht₂ rfl).symm)).trans ?_)
    exact (phiB_aiso ⟨a, x, U₁, U₂⟩).symm

end Bij

/-- Root-edge insertion in the two peeling cases, with the single edge as a separate case. -/
def rootPeelEquiv {j p : ℕ} (hp : 1 ≤ p) :
    ({_T : SimpleBoundaryTriangulation (j - 1) (p + 1) // j ≠ 0} ⊕
      ((Σ a : Fin p, Σ x : Finset.antidiagonal j,
          SimpleBoundaryTriangulation x.1.1 ((a : ℕ) + 1) ×
            SimpleBoundaryTriangulation x.1.2 (p - (a : ℕ))) ⊕
        {T : SimpleBoundaryTriangulation j p // T.1.1.1 = 1})) ≃
      SimpleBoundaryTriangulation j p :=
  Equiv.ofBijective (phi hp) ⟨phi_injective hp, phi_surjective hp⟩

theorem rootPeelEquiv_inl_aiso {j p : ℕ} (hp : 1 ≤ p) (T : {_T : SBT (j - 1) (p + 1) // j ≠ 0}) :
    AIso (rep (rootPeelEquiv hp (Sum.inl T)).1.1) (ins (rep T.1.1.1)) :=
  phiA_aiso hp T

theorem rootPeelEquiv_inr_inl_aiso {j p : ℕ} (hp : 1 ≤ p) (a : Fin p)
    (x : Finset.antidiagonal j) (U₁ : SimpleBoundaryTriangulation x.1.1 ((a : ℕ) + 1))
    (U₂ : SimpleBoundaryTriangulation x.1.2 (p - (a : ℕ))) :
    AIso (rep (rootPeelEquiv hp (Sum.inr (Sum.inl ⟨a, x, U₁, U₂⟩))).1.1)
      (ins (glue (rep U₁.1.1) (rep U₂.1.1))) :=
  phiB_aiso ⟨a, x, U₁, U₂⟩

/-- Krikun's root-edge recursion on the rooted classes, with the single edge kept separate. -/
theorem card_rec (j p : ℕ) (hp : 1 ≤ p) :
    Nat.card (SimpleBoundaryTriangulation j p) = ((if j = 0 then 0 else Nat.card (SimpleBoundaryTriangulation (j - 1) (p + 1))) +
      ∑ a ∈ Finset.range p, ∑ x ∈ Finset.antidiagonal j,
        Nat.card (SimpleBoundaryTriangulation x.1 (a + 1)) * Nat.card (SimpleBoundaryTriangulation x.2 (p - a))) +
      Nat.card {T : SimpleBoundaryTriangulation j p // T.1.1.1 = 1} := by
  let _ := finite_simpleBoundaryTriangulation
  rw [← Nat.card_congr (rootPeelEquiv hp), Nat.card_sum, Nat.card_sum]
  have hA : Nat.card (XA j p) = if j = 0 then 0 else Nat.card (SimpleBoundaryTriangulation (j - 1) (p + 1)) := by
    split_ifs with hj
    · have : IsEmpty (XA j p) := ⟨fun T => T.2 hj⟩
      exact Nat.card_of_isEmpty
    · exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => hj)
  have hB : Nat.card (XB j p) = ∑ a ∈ Finset.range p, ∑ x ∈ Finset.antidiagonal j,
      Nat.card (SimpleBoundaryTriangulation x.1 (a + 1)) * Nat.card (SimpleBoundaryTriangulation x.2 (p - a)) := by
    rw [Nat.card_sigma]
    rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ x ∈ Finset.antidiagonal j,
      Nat.card (SimpleBoundaryTriangulation x.1 (a + 1)) * Nat.card (SimpleBoundaryTriangulation x.2 (p - a)))]
    apply Finset.sum_congr rfl
    intro a _
    rw [Nat.card_sigma, ← Finset.sum_coe_sort (Finset.antidiagonal j)]
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.card_prod]
  rw [hA, hB]
  ring

/-- Move the root by (k) darts around the external face, keeping that face on the right. -/
@[expose] def rerootRaw {m : ℕ} (k : ℕ) (R : RawBoundaryMap m) : RawBoundaryMap m :=
  { R with
    rootDart := R.rotation.edge ((R.rotation.facePerm ^ k) (R.rotation.edge R.rootDart)) }

private theorem rerootRaw_isExternal {m : ℕ} (k : ℕ) (R : RawBoundaryMap m) :
    (rerootRaw k R).IsExternal = R.IsExternal := by
  funext d
  apply propext
  change R.rotation.facePerm.SameCycle
    (R.rotation.edge (R.rotation.edge
      ((R.rotation.facePerm ^ k) (R.rotation.edge R.rootDart)))) d ↔ R.IsExternal d
  rw [R.rotation.edge_involutive]
  have h := (SameCycle.refl R.rotation.facePerm (R.rotation.edge R.rootDart)).pow_right (n := k)
  exact ⟨h.trans, h.symm.trans⟩

private theorem rerootRaw_externalFace {m : ℕ} (k : ℕ) (R : RawBoundaryMap m) :
    (rerootRaw k R).externalFace = R.externalFace := by
  unfold RawBoundaryMap.externalFace
  change BGW.RandomMaps.orbit R.rotation.facePerm
    (R.rotation.edge (R.rotation.edge
      ((R.rotation.facePerm ^ k) (R.rotation.edge R.rootDart)))) = _
  rw [R.rotation.edge_involutive, orbit_eq_mk, orbit_eq_mk]
  exact Quotient.sound
    ((SameCycle.refl R.rotation.facePerm (R.rotation.edge R.rootDart)).pow_right (n := k)).symm

private theorem rerootRaw_iso {m : ℕ} (k : ℕ) {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : RawBoundaryMapIso (rerootRaw k R) (rerootRaw k S) := by
  obtain ⟨e, he, hv, hr⟩ := (BGW.RandomMaps.rawBoundaryMapIso_iff (R := R) (S := S)).mp h
  have hf : ∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d) := by
    intro d
    change e (R.rotation.vertex (R.rotation.edge d)) = S.rotation.vertex (S.rotation.edge (e d))
    rw [hv, he]
  have hk (n : ℕ) (d : Fin (2 * m)) :
      e ((R.rotation.facePerm ^ n) d) = (S.rotation.facePerm ^ n) (e d) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', mul_apply, hf, ih]
  refine BGW.RandomMaps.rawBoundaryMapIso_iff.mpr ⟨e, he, hv, ?_⟩
  simp only [rerootRaw, he, hk, hr]

private def rerootBoundary {m : ℕ} (k : ℕ) : BoundaryMap m → BoundaryMap m :=
  BoundaryMap.elim (fun R => BoundaryMap.ofRaw (rerootRaw k R))
    (fun _ _ h => BoundaryMap.ofRaw_eq_iff.mpr (rerootRaw_iso k h))

private theorem rerootBoundary_ofRaw {m : ℕ} (k : ℕ) (R : RawBoundaryMap m) :
    rerootBoundary k (BoundaryMap.ofRaw R) = BoundaryMap.ofRaw (rerootRaw k R) :=
  BoundaryMap.elim_ofRaw _ _ _

private theorem rerootBoundary_observables {m : ℕ} (k : ℕ) (M : BoundaryMap m) :
    (rerootBoundary k M).perimeter = M.perimeter ∧
    ((rerootBoundary k M).IsSimpleBoundary ↔ M.IsSimpleBoundary) ∧
    ((rerootBoundary k M).IsTriangulation ↔ M.IsTriangulation) ∧
    (rerootBoundary k M).innerVertexCount = M.innerVertexCount := by
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  simp only [rerootBoundary_ofRaw, BoundaryMap.perimeter_ofRaw, BoundaryMap.isSimpleBoundary_ofRaw,
    BoundaryMap.isTriangulation_ofRaw, BoundaryMap.innerVertexCount_ofRaw,
    RawBoundaryMap.IsSimpleBoundary, RawBoundaryMap.perimeter, RawBoundaryMap.IsTriangulation,
    RawBoundaryMap.innerVertexCount, rerootRaw_isExternal, rerootRaw_externalFace]
  refine ⟨?_, ?_, Iff.rfl, rfl⟩
  · change Nat.card {d // (rerootRaw k R).IsExternal d} = Nat.card {d // R.IsExternal d}
    rw [rerootRaw_isExternal]
  · change (Nat.card {v : OrbitClass R.rotation.vertex //
        ∃ d, (rerootRaw k R).IsExternal d ∧ BGW.RandomMaps.orbit R.rotation.vertex d = v} =
          Nat.card {d // (rerootRaw k R).IsExternal d}) ↔
      (Nat.card {v : OrbitClass R.rotation.vertex //
        ∃ d, R.IsExternal d ∧ BGW.RandomMaps.orbit R.rotation.vertex d = v} =
          Nat.card {d // R.IsExternal d})
    rw [rerootRaw_isExternal]

private theorem card_cycle_eq_minimalPeriod {D : Type*} [Finite D] (f : Perm D) (d : D) :
    Nat.card {e // f.SameCycle d e} = Function.minimalPeriod f d := by
  let r := Function.minimalPeriod f d
  have hr : 0 < r := Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts d)
  let F : Fin r → {e // f.SameCycle d e} :=
    fun i => ⟨(f ^ (i : ℕ)) d, (SameCycle.refl f d).pow_right⟩
  have hF : Function.Bijective F := by
    constructor
    · intro i j h
      apply Fin.ext
      apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
      simpa only [f.iterate_eq_pow] using congrArg Subtype.val h
    · rintro ⟨e, he⟩
      obtain ⟨n, hn⟩ := he.exists_nat_pow_eq
      refine ⟨⟨n % r, Nat.mod_lt _ hr⟩, Subtype.ext ?_⟩
      change (f ^ (n % r)) d = e
      rw [← f.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq, f.iterate_eq_pow, hn]
  simpa only [Nat.card_fin] using (Nat.card_congr (Equiv.ofBijective F hF)).symm

private theorem rerootRaw_cancel {m : ℕ} (k l : ℕ) (R : RawBoundaryMap m)
    (h : R.perimeter ∣ l + k) : rerootRaw l (rerootRaw k R) = R := by
  cases R with
  | mk rotation root =>
    have hp : (⟨rotation, root⟩ : RawBoundaryMap m).perimeter =
        Function.minimalPeriod rotation.facePerm (rotation.edge root) :=
      card_cycle_eq_minimalPeriod _ _
    rw [hp, ← Function.isPeriodicPt_iff_minimalPeriod_dvd] at h
    have hpow : (rotation.facePerm ^ (l + k)) (rotation.edge root) = rotation.edge root := by
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt, rotation.facePerm.iterate_eq_pow] using h
    unfold rerootRaw
    congr 1
    change rotation.edge ((rotation.facePerm ^ l) (rotation.edge (rotation.edge
      ((rotation.facePerm ^ k) (rotation.edge root))))) = root
    rw [rotation.edge_involutive, ← mul_apply (rotation.facePerm ^ l) (rotation.facePerm ^ k),
      ← pow_add, hpow, rotation.edge_involutive]

private def rerootFun {j p : ℕ} (k : ℕ) (T : SBT j p) : SBT j p :=
  let M := T.1.1.2
  let h := rerootBoundary_observables k M
  ⟨⟨⟨T.1.1.1, rerootBoundary k M⟩, h.2.1.mpr T.1.2.1, h.1.trans T.1.2.2⟩,
    h.2.2.1.mpr T.2.1, h.2.2.2.trans T.2.2⟩

private theorem rerootFun_cancel {j p : ℕ} (k l : ℕ) (h : p ∣ l + k) (T : SBT j p) :
    rerootFun l (rerootFun k T) = T := by
  apply sbt_ext
  obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective T.1.1.2
  have hp := T.1.2.2
  rw [← hR, BoundaryMap.perimeter_ofRaw] at hp
  change ⟨T.1.1.1, rerootBoundary l (rerootBoundary k T.1.1.2)⟩ = T.1.1
  conv_rhs => rw [← Sigma.eta T.1.1]
  have hdvd : R.perimeter ∣ l + k := by rwa [hp]
  rw [← hR, rerootBoundary_ofRaw, rerootBoundary_ofRaw, rerootRaw_cancel k l R hdvd]

private theorem sbt_perimeter_pos {j p : ℕ} (T : SBT j p) : 0 < p := by
  rw [← sRep_perim T]
  exact (sRep T).perim_pos

private theorem complementary_shift_dvd (k : ℕ) {p : ℕ} (hp : 0 < p) :
    p ∣ p - k % p + k := by
  have hk := Nat.mod_add_div k p
  have hlt := Nat.mod_lt k hp
  refine ⟨k / p + 1, ?_⟩
  rw [Nat.mul_succ]
  omega

/-- Rotate the root of a simple-boundary triangulation along its external face. -/
def reroot {j p : ℕ} (k : ℕ) : SimpleBoundaryTriangulation j p ≃
    SimpleBoundaryTriangulation j p where
  toFun := rerootFun k
  invFun := rerootFun (p - k % p)
  left_inv T := rerootFun_cancel k (p - k % p)
    (complementary_shift_dvd k (sbt_perimeter_pos T)) T
  right_inv T := rerootFun_cancel (p - k % p) k
    (by rw [Nat.add_comm]; exact complementary_shift_dvd k (sbt_perimeter_pos T)) T

theorem reroot_ofRaw {j p : ℕ} (k : ℕ) (T : SimpleBoundaryTriangulation j p)
    (R : RawBoundaryMap T.1.1.1) (hR : BoundaryMap.ofRaw R = T.1.1.2) :
    (reroot k T).1.1 = ⟨T.1.1.1, BoundaryMap.ofRaw (rerootRaw k R)⟩ := by
  change (⟨T.1.1.1, rerootBoundary k T.1.1.2⟩ : Σ m, BoundaryMap m) = _
  rw [← hR, rerootBoundary_ofRaw]

theorem reroot_symm_apply {j p : ℕ} (k : ℕ) (T : SimpleBoundaryTriangulation j p) :
    (reroot k).symm T = reroot (p - k % p) T := by
  change rerootFun (p - k % p) T = rerootFun (p - k % p) T
  rfl

end PercolationLooptrees.Peeling
