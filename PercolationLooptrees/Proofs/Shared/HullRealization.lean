module

public import PercolationLooptrees.Proofs.Shared.HullShape
public import PercolationLooptrees.Proofs.Shared.RealizationBasics
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization
public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.Shared.HullTransport
public import PercolationLooptrees.Proofs.Shared.HullPartition

/-! The induced hull maps have finite planar balls, and their local realizations
retain the exterior face and the vertex colours. -/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees

namespace Proofs.HullRealization

open HullShape (hullRoot_some hullDarts_edge hull_connected reach_eq_empty_of_root_none)
open SubmapPlanar (mem_reach_zero mem_reach_succ mem_ballDarts firstReturn_spec)

variable {D : Type} {X : DartMap D Colour}

private theorem firstReturn_closed_periodic {f : D → D} {S : Set D} {d : D}
    (hd : d ∈ S) (hper : ∃ p, 0 < p ∧ f^[p] d = d) :
    firstReturn f S d ∈ S ∧ ∃ q, 0 < q ∧ (firstReturn f S)^[q] d = d := by
  obtain ⟨p, hp, hpd⟩ := hper
  have hpS : f^[p] d ∈ S := by rwa [hpd]
  obtain ⟨k, hk, hkS, hmin, heq⟩ := firstReturn_spec
    (show ∃ j : ℕ, f^[j + 1] d ∈ S from ⟨p - 1, by rwa [Nat.sub_add_cancel hp]⟩)
  have hkp : k ≤ p := le_of_not_gt fun h => hmin p hp h hpS
  have hback : f^[p - k] (f^[k] d) = d := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkp, hpd]
  obtain ⟨q, hq⟩ := HullShape.exists_iterate_firstReturn f S (p - k) (f^[k] d)
    (by rwa [hback])
  refine ⟨heq.symm ▸ hkS, q + 1, Nat.succ_pos _, ?_⟩
  rw [Function.iterate_succ_apply, heq, hq, hback]

private theorem restrict_wellFormed (hX : X.IsWellFormed) {S : Set D} {root : Option D}
    (hS : S ⊆ X.darts) (he : ∀ d ∈ S, X.edge d ∈ S)
    (hr : ∀ ρ, root = some ρ → ρ ∈ S)
    (hc : S ⊆ ⋃ n, (X.restrict S root).reach n) :
    (X.restrict S root).IsWellFormed := by
  refine ⟨hr, hc, he, fun d hd => hX.edge_edge d (hS hd),
    fun d hd => hX.edge_ne d (hS hd), ?_, ?_⟩
  · intro d hd
    exact (firstReturn_closed_periodic hd (hX.vertex_periodic d (hS hd))).1
  · intro d hd
    exact (firstReturn_closed_periodic hd (hX.vertex_periodic d (hS hd))).2

private theorem restrict_sameVertex {S : Set D} {root : Option D} {a b : D}
    (h : (X.restrict S root).SameVertex a b) : X.SameVertex a b := by
  obtain ⟨k, hk⟩ := h
  change (firstReturn X.vertex S)^[k] a = b at hk
  suffices ∀ j, X.SameVertex a ((firstReturn X.vertex S)^[j] a) by
    rw [← hk]
    exact this k
  intro j
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨l, hl⟩ := HullShape.exists_iterate_eq_firstReturn X.vertex S
      ((firstReturn X.vertex S)^[j] a)
    exact HullPartition.sameVertex_trans ih ⟨l, hl.symm⟩

private theorem restrict_reach_subset {S : Set D} {root : Option D} {ρ : D}
    (hS : S ⊆ X.darts) (hρ : X.root = some ρ)
    (hr : ∀ a, root = some a → X.SameVertex ρ a) (n : ℕ) :
    (X.restrict S root).reach n ⊆ X.reach n := by
  induction n with
  | zero =>
    intro d hd
    obtain ⟨hdS, a, ha, had⟩ := (mem_reach_zero _ _).mp hd
    exact (mem_reach_zero _ _).mpr ⟨hS hdS, ρ, hρ,
      HullPartition.sameVertex_trans (hr a ha) (restrict_sameVertex had)⟩
  | succ n ih =>
    intro d hd
    rcases (mem_reach_succ _ _ _).mp hd with hd | ⟨hdS, a, ha, had⟩
    · exact (mem_reach_succ _ _ _).mpr (Or.inl (ih hd))
    · exact (mem_reach_succ _ _ _).mpr
        (Or.inr ⟨hS hdS, a, ih ha, restrict_sameVertex had⟩)

private theorem finite_darts_of_isIsoTo {α : Type} {Y : DartMap D α} {b : BallType α}
    (h : Y.IsIsoTo b) : Y.darts.Finite := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · obtain ⟨-, he⟩ : Y.root = none ∧ Y.darts = ∅ := h
    rw [he]
    exact Set.finite_empty
  · obtain ⟨g, -, hg, -, -⟩ : Y.IsIsoToRaw (chosenRaw M) κ := h
    rw [← hg]
    exact Set.finite_range g

private theorem white_realization (hX : X.IsColTri) (hn : X.IsNice) :
    X.whiteHullColoured.IsRealization X.whiteHullColoured.toLocal := by
  have hn' := hn
  obtain ⟨ρ, hρ, -⟩ := hn'
  let S := X.hullDarts .white ρ
  let root := X.hullRoot .white ρ
  let H := X.restrict S root
  have hH : X.whiteHullColoured = H := by simp only [DartMap.whiteHullColoured, hρ]; rfl
  have hS : S ⊆ X.darts := fun _ hd => hd.1
  have hroot := fun a (ha : root = some a) => hullRoot_some ha
  have hW : H.IsWellFormed := restrict_wellFormed hX.1 hS
    (fun _ hd => hullDarts_edge hX.1 hd) (fun a ha => (hroot a ha).choose_spec.2.2.1)
    (hull_connected hX hn hρ)
  have hreach := restrict_reach_subset hS hρ
    (fun a ha => ⟨(hroot a ha).choose, (hroot a ha).choose_spec.2.1⟩)
  rw [hH]
  apply DartMap.isRealization_toLocal hW
  intro r
  let T := H.ballDarts r
  have hTS : T ⊆ S := fun _ hd => hd.1
  have hsub : T ⊆ X.ballDarts r := by
    intro d hd
    obtain ⟨hdS, n, hnr, hn⟩ := (mem_ballDarts H r d).mp hd
    exact (mem_ballDarts X r d).mpr ⟨hS hdS, n, hnr, hn.imp (fun h => hreach n h) (fun h => hreach n h)⟩
  obtain ⟨b, hb⟩ := hX.2.2.2 r
  have hfin : T.Finite := (finite_darts_of_isIsoTo hb).subset hsub
  have hB := hW.ball r
  cases hr : (H.ball r).root with
  | none =>
    refine ⟨⟨none, ()⟩, hr, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro d hd
    obtain ⟨n, hd'⟩ := Set.mem_iUnion.mp (hB.darts_subset_reach hd)
    rwa [reach_eq_empty_of_root_none hr n] at hd'
  | some a =>
    have ha : a ∈ T := hB.root_mem a hr
    let R := X.restrict T (some a)
    have hrot (d : D) (hd : d ∈ T) : R.vertex d = (H.ball r).vertex d :=
      (firstReturn_firstReturn hTS (hX.1.vertex_periodic d (hS (hTS hd))) hd).symm
    have hr' : R.root.map id = (H.ball r).root := hr.symm
    have hedge (d : D) (hd : d ∈ T) : R.edge d ∈ T := hB.edge_mem d hd
    have hc : T ⊆ ⋃ n, R.reach n := by
      intro d hd
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hB.darts_subset_reach hd)
      refine Set.mem_iUnion.mpr ⟨n, HullShape.reach_pullback (f := id)
        (Set.injOn_id _) hr' ?_ hedge ?_ (fun _ _ => rfl) hrot ?_ n d hd hn⟩
      · intro x hx
        exact hB.root_mem x (hr.trans hx)
      · intro x hx
        rw [hrot x hx]
        exact hB.vertex_mem x hx
      · rw [Set.image_id]
        exact fun _ h => h
    obtain ⟨c, hc⟩ := HullShape.exists_isIsoTo_restrict hX hfin (hTS.trans hS) hedge ha hc
    exact ⟨c, (show R.IsIsomorphic (H.ball r) from
      ⟨id, Set.bijOn_id _, hr', fun d hd => ⟨rfl, hrot d hd, rfl⟩⟩).isIsoTo hc⟩

end Proofs.HullRealization

namespace DartMap

variable {D : Type} {X : DartMap D Colour}

theorem whiteHullColoured_isRealization (hX : X.IsColTri) (hn : X.IsNice) :
    X.whiteHullColoured.IsRealization X.whiteHullColoured.toLocal :=
  Proofs.HullRealization.white_realization hX hn

end DartMap

namespace Proofs.HullRealization

private def erase {D : Type} (Y : DartMap D Colour) : DartMap D Unit :=
  ⟨Y.darts, Y.edge, Y.vertex, fun _ => (), Y.root⟩

private theorem erase_reach {D : Type} (Y : DartMap D Colour) (n : ℕ) :
    (erase Y).reach n = Y.reach n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [DartMap.reach, ih]
    rfl

private theorem erase_ball {D : Type} (Y : DartMap D Colour) (r : ℕ) :
    (erase Y).ball r = erase (Y.ball r) := by
  have he : (erase Y).ballDarts r = Y.ballDarts r := by
    unfold DartMap.ballDarts
    simp only [erase_reach]
    rfl
  unfold DartMap.ball
  rw [he]
  rfl

private theorem erase_isIsoTo {D : Type} {Y : DartMap D Colour} {b : BallType Colour}
    (h : Y.IsIsoTo b) : (erase Y).IsIsoTo b.forget := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · exact h
  · obtain ⟨g, hi, hs, hr, hc⟩ : Y.IsIsoToRaw (chosenRaw M) κ := h
    exact ⟨g, hi, hs, hr, fun i => ⟨(hc i).1, (hc i).2.1, rfl⟩⟩

private theorem erase_realization {D : Type} {Y : DartMap D Colour}
    (h : Y.IsRealization Y.toLocal) : (erase Y).IsRealization (erase Y).toLocal := by
  refine DartMap.isRealization_toLocal ⟨h.1.root_mem, ?_, h.1.edge_mem, h.1.edge_edge,
    h.1.edge_ne, h.1.vertex_mem, h.1.vertex_periodic⟩ ?_
  · change Y.darts ⊆ ⋃ n, (erase Y).reach n
    simpa only [erase_reach] using h.1.darts_subset_reach
  · intro r
    rw [erase_ball]
    exact ⟨(Y.toLocal.ball r).forget, erase_isIsoTo (h.2 r)⟩

end Proofs.HullRealization

namespace DartMap

open Proofs.HullRealization

variable {D : Type} {X : DartMap D Colour}

theorem blackHullColoured_isRealization (hX : X.IsColTri) (hn : X.IsNice) :
    X.blackHullColoured.IsRealization X.blackHullColoured.toLocal := by
  obtain ⟨hn', -, -, -, -, he, -⟩ := flip_reverse_hulls hX.1 hn
  have h := X.flip.reverse.whiteHullColoured_isRealization hX.flip_reverse hn'
  rw [he] at h
  refine isRealization_toLocal ?_ ?_
  · have hh := h.1.flip
    have he' : X.blackHullColoured.flip.flip = X.blackHullColoured := by
      cases X.blackHullColoured with
      | mk darts edge vertex deco root =>
        have hd : (fun d => (deco d).swap.swap) = deco := by
          funext d
          cases deco d <;> rfl
        change DartMap.mk darts edge vertex (fun d => (deco d).swap.swap) root = _
        rw [hd]
    rwa [he'] at hh
  · intro r
    refine ⟨((X.blackHullColoured.flip).toLocal.ball r).flip, isIsoTo_flip_iff.mp ?_⟩
    rw [BallType.flip_flip, ← flip_ball]
    exact h.2 r

theorem whiteHull_isRealization (hX : X.IsColTri) (hn : X.IsNice) :
    X.whiteHull.IsRealization X.whiteHull.toLocal := by
  have he : erase X.whiteHullColoured = X.whiteHull := by
    cases hr : X.root <;> simp only [DartMap.whiteHullColoured, DartMap.whiteHull, hr] <;> rfl
  rw [← he]
  exact erase_realization (X.whiteHullColoured_isRealization hX hn)

theorem blackHull_isRealization (hX : X.IsColTri) (hn : X.IsNice) :
    X.blackHull.IsRealization X.blackHull.toLocal := by
  have he : erase X.blackHullColoured = X.blackHull := by
    cases hr : X.root <;> simp only [DartMap.blackHullColoured, DartMap.blackHull, hr] <;> rfl
  rw [← he]
  exact erase_realization (X.blackHullColoured_isRealization hX hn)

end DartMap

namespace Proofs.HullRealization

open PercolationLooptrees.DartMap
open HullShape
open InterfaceCount (nice_root deco_vertex_iterate deco_of_inCluster isCycle_iterate)
open HullTransport.DartMap (face_image iterate_image)

variable {D : Type} {X : DartMap D Colour}

/-- The face and colouring conditions on the darts of the hull. -/
private def HasShape {D : Type} (H : DartMap D Colour) (c : Colour) (n : ℕ) : Prop :=
  (H.root = none ∧ n = 0) ∨
    ∃ a, H.root = some a ∧ 0 < n ∧ Function.minimalPeriod H.face (H.edge a) = n ∧
      (∀ d ∈ H.darts, ¬ H.SameFace (H.edge a) d → Function.minimalPeriod H.face d = 3) ∧
      H.IsVertexColouring ∧ H.BoundaryHasColour c

private theorem root_none_darts_eq_empty {α : Type} {H : DartMap D α} (hH : H.IsWellFormed)
    (hr : H.root = none) : H.darts = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun d hd => ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hH.darts_subset_reach hd)
  rw [reach_eq_empty_of_root_none hr n] at hn
  exact hn

private theorem shape_of_iso {E : Type} {H : DartMap D Colour} {K : DartMap E Colour}
    {c : Colour} {n : ℕ} (hH : H.IsWellFormed) (h : H.IsIsomorphic K)
    (hs : HasShape H c n) : HasShape K c n := by
  have hcol := h.isVertexColouring_iff hH
  obtain ⟨f, hf, hr, hcomm⟩ := h
  rcases hs with ⟨hr', hn⟩ | ⟨a, ha, hn, hp, ht, hv, hc⟩
  · rw [hr'] at hr
    exact Or.inl ⟨hr.symm, hn⟩
  have haD := hH.root_mem a ha
  have hef := (hcomm a haD).1
  have hiter {d : D} (hd : d ∈ H.darts) (k : ℕ) :
      f (H.face^[k] d) = K.face^[k] (f d) :=
    iterate_image (fun _ hd => face_image hcomm hH hd)
      (fun x hx => hH.vertex_mem _ (hH.edge_mem x hx)) hd k
  have hperiod {d : D} (hd : d ∈ H.darts) :
      Function.minimalPeriod K.face (f d) = Function.minimalPeriod H.face d := by
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    change K.face^[k] (f d) = f d ↔ H.face^[k] d = d
    rw [← hiter hd k]
    exact ⟨hf.injOn ((show Set.MapsTo H.face H.darts H.darts from
      fun x hx => hH.vertex_mem _ (hH.edge_mem x hx)).iterate k hd) hd, congrArg f⟩
  have ha' : K.root = some (f a) := by rw [← hr, ha]; rfl
  have he := hH.edge_mem a haD
  refine Or.inr ⟨f a, ha', hn, ?_, ?_, hcol.mp hv, ?_⟩
  · rw [← hef, hperiod he, hp]
  · intro d hd hne
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hd
    rw [hperiod hx]
    apply ht x hx
    rintro ⟨k, hk⟩
    exact hne ⟨k, by rw [← hef, ← hiter he k, hk]⟩
  · intro b hb k
    obtain rfl : f a = b := Option.some.inj (ha'.symm.trans hb)
    rw [← hef, ← hiter he k, (hcomm _ ((show Set.MapsTo H.face H.darts H.darts from
      fun x hx => hH.vertex_mem _ (hH.edge_mem x hx)).iterate k he)).2.2]
    exact hc a ha k

private theorem shape_of_flip {H : DartMap D Colour} {n : ℕ}
    (h : HasShape H.flip .white n) : HasShape H .black n := by
  rcases h with hn | ⟨a, ha, hn, hp, ht, hv, hc⟩
  · exact Or.inl hn
  refine Or.inr ⟨a, ha, hn, hp, ht, ?_, ?_⟩
  · intro d hd
    have he : (H.deco (H.vertex d)).swap = (H.deco d).swap := hv d hd
    cases h₁ : H.deco (H.vertex d) <;> cases h₂ : H.deco d <;>
      simp [h₁, h₂, Colour.swap] at he ⊢
  · intro b hb k
    have he : (H.deco (H.face^[k] (H.edge b))).swap = .white := hc b hb k
    cases hh : H.deco (H.face^[k] (H.edge b)) <;> simp [hh, Colour.swap] at he ⊢

/-- A finite forward orbit of an injective map on an invariant set is a cycle. -/
private theorem period_of_orbit {f : D → D} {S : Set D} {a : D} {n : ℕ}
    (ha : a ∈ S) (hf : Set.MapsTo f S S) (hi : Set.InjOn f S)
    (ho : Set.range (fun k : ℕ => f^[k] a) = S) (hn : S.encard = (n : ℕ∞)) :
    0 < n ∧ Function.minimalPeriod f a = n := by
  have hfin : S.Finite := Set.encard_ne_top_iff.mp (hn.trans_ne (ENat.natCast_ne_top n))
  let : Finite S := hfin.to_subtype
  let g (k : ℕ) : S := ⟨f^[k] a, hf.iterate k ha⟩
  have hg := not_injective_infinite_finite g
  have hrep : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
    by_contra! h
    apply hg
    intro i j hij
    rcases lt_trichotomy i j with hij' | hij' | hij'
    · exact (h i j hij' (congrArg Subtype.val hij)).elim
    · exact hij'
    · exact (h j i hij' (congrArg Subtype.val hij.symm)).elim
  obtain ⟨i, j, hij, he⟩ := hrep
  have he' : f^[i] a = f^[i] (f^[j - i] a) := by
    rwa [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le]
  have hret := (hi.iterate hf i) ha (hf.iterate (j - i) ha) he'
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts (f := f) (x := a)
    ⟨j - i, by omega, hret.symm⟩
  let p := Function.minimalPeriod f a
  have himg : (fun k : ℕ => f^[k] a) '' {k | k < p} = S := by
    rw [← ho]
    apply Set.Subset.antisymm
    · rintro _ ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨k % p, Nat.mod_lt _ hp, Function.iterate_mod_minimalPeriod_eq⟩
  have hinj : Set.InjOn (fun k : ℕ => f^[k] a) {k | k < p} :=
    fun _ hi _ hj => (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp
  have hp' : S.encard = (p : ℕ∞) := by
    rw [← himg, hinj.encard_image, Set.Nat.encard_range]
  have heq : p = n := by exact_mod_cast hp'.symm.trans hn
  exact ⟨heq ▸ hp, heq⟩


private theorem white_shape (hX : X.IsColTri) (hn : X.IsNice) {n : ℕ}
    (hw : X.whitePerimeter = (n : ℕ∞)) : HasShape X.whiteHullColoured .white n := by
  have hn' := hn
  obtain ⟨ρ, hρ, -⟩ := hn'
  obtain ⟨hρd, hρw, hρb⟩ := nice_root hn hρ
  have hρS := root_not_mem hX hρw hρb
  have hp := X.interface_periodic hX hn hρ (Or.inr (Or.inr (Or.inl
    (hw.trans_ne (ENat.natCast_ne_top n)))))
  let H := X.hullColouredAt .white ρ
  have hH : X.whiteHullColoured = H := by simp only [DartMap.whiteHullColoured, hρ]; rfl
  have hW : H.IsWellFormed := hH ▸ (X.whiteHullColoured_isRealization hX hn).1
  let S := {y | y ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ y}
  have hw' : S.encard = (n : ℕ∞) := by
    simpa only [DartMap.whitePerimeter, hρ, DartMap.hullPerimeterAt] using hw
  rw [hH]
  cases hr : X.hullRoot .white ρ with
  | none =>
    have hd := root_none_darts_eq_empty hW hr
    have hS : S = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun d hd' =>
        (Set.eq_empty_iff_forall_notMem.mp hd) d hd'.1
    rw [hS, Set.encard_empty] at hw'
    exact Or.inl ⟨hr, by exact_mod_cast hw'.symm⟩
  | some x0 =>
    obtain ⟨j0, hj0N, hj0, hx0S, hj0max⟩ := hullRoot_some hr
    have hx0d : x0 ∈ X.darts := hx0S.1
    have hNpos : 0 < Function.minimalPeriod X.vertex ρ := by
      obtain ⟨P, hP, hPρ⟩ := hX.1.vertex_periodic ρ hρd
      exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨P, hP, hPρ⟩
    -- the reversed hull root is an exterior hull dart
    have hσx0 : X.vertex x0 ∉ X.hullDarts .white ρ := by
      rw [← hj0, ← iterate_add_one_apply' X.vertex j0 ρ]
      by_cases hlt : j0 + 1 ≤ Function.minimalPeriod X.vertex ρ - 1
      · exact hj0max (j0 + 1) (Nat.lt_succ_self j0) hlt
      · have h1 : j0 + 1 = Function.minimalPeriod X.vertex ρ := by omega
        rw [h1, Function.iterate_minimalPeriod]
        exact hρS
    have hαx0S : X.edge x0 ∈ X.hullDarts .white ρ := hullDarts_edge hX.1 hx0S
    have hαx0E : X.IsExterior .white ρ (X.edge x0) := by
      have hσE : X.IsExterior .white ρ (X.vertex x0) := by
        by_contra h
        exact hσx0 ⟨hX.1.vertex_mem _ hx0d, Or.inr h⟩
      have hfe : X.face (X.edge x0) = X.vertex x0 := by
        show X.vertex (X.edge (X.edge x0)) = X.vertex x0
        rw [hX.1.edge_edge x0 hx0d]
      exact exterior_of_face hX.1 (hX.1.edge_mem _ hx0d) (by rw [hfe]; exact hσE)
    have hOrbExt : ∀ n, (hullFace X (X.hullDarts .white ρ))^[n] (X.edge x0) ∈
        X.hullDarts .white ρ ∧
        X.IsExterior .white ρ ((hullFace X (X.hullDarts .white ρ))^[n] (X.edge x0)) := by
      intro n
      induction n with
      | zero => exact ⟨hαx0S, hαx0E⟩
      | succ n ih =>
        rw [iterate_add_one_apply']
        exact hullFace_exterior hX.1 ih.1 ih.2
    have hc := isCycle_iterate hX hn hρ hp
    have hI1 := DartMap.exteriorWhiteHullDarts_eq hX hn hρ hp
    have hExtOrb : ∀ y ∈ X.hullDarts .white ρ, X.IsExterior .white ρ y →
        ∃ n, (hullFace X (X.hullDarts .white ρ))^[n] (X.edge x0) = y := by
      intro y hyS hyE
      have hy' : y ∈ {d | d ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ d} := ⟨hyS, hyE⟩
      have hx' : X.edge x0 ∈ {d | d ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ d} :=
        ⟨hαx0S, hαx0E⟩
      rw [hI1] at hy' hx'
      obtain ⟨k, ⟨hkp, hkw⟩, rfl⟩ := hy'
      obtain ⟨ks, ⟨-, hksw⟩, hks⟩ := hx'
      have hper : X.interfaceNext^[ks + Function.minimalPeriod X.interfaceNext ρ] ρ =
          X.interfaceNext^[ks] ρ := hc.per ks
      have hKw : X.interfaceLetter
          (X.interfaceNext^[ks + Function.minimalPeriod X.interfaceNext ρ] ρ) = .white := by
        rw [hper]
        exact hksw
      obtain ⟨n, hn'⟩ := hullFace_reach hX hc _ hKw k (by omega) hkw
      refine ⟨n, ?_⟩
      rw [← hks]
      simp only [hper] at hn'
      exact hn'
    have hRange : Set.range (fun k : ℕ => H.face^[k] (H.edge x0)) = S := by
      apply Set.Subset.antisymm
      · rintro _ ⟨k, rfl⟩
        exact hOrbExt k
      · intro d hd
        exact hExtOrb d hd.1 hd.2
    have hstep : Set.MapsTo H.face S S := fun _ hd => hullFace_exterior hX.1 hd.1 hd.2
    obtain ⟨hnpos, hperiod⟩ := period_of_orbit (show H.edge x0 ∈ S from ⟨hαx0S, hαx0E⟩) hstep
      ((InterfaceCount.face_injOn hW).mono (fun _ hd => hd.1)) hRange hw'
    refine Or.inr ⟨x0, hr, hnpos, hperiod, ?_, ?_, ?_⟩
    · intro d hd hne
      have hE : ¬ X.IsExterior .white ρ d := fun he => hne (hExtOrb d hd he)
      refine (Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun k => ?_).trans
        (hX.2.2.1 d hd.1)
      change (hullFace X (X.hullDarts .white ρ))^[k] d = d ↔ X.face^[k] d = d
      rw [(hullFace_iterate_of_not_exterior hX.1 hd.1 hE k).1]
    · intro d hd
      change X.deco (firstReturn X.vertex (X.hullDarts .white ρ) d) = X.deco d
      obtain ⟨k, hk⟩ := exists_iterate_eq_firstReturn X.vertex (X.hullDarts .white ρ) d
      rw [hk]
      exact deco_vertex_iterate hX hd.1 k
    · intro a ha k
      obtain rfl : x0 = a := Option.some.inj (hr.symm.trans ha)
      obtain ⟨hd, he⟩ := hOrbExt k
      rcases hd.2 with hc | hne
      · exact deco_of_inCluster hX hρw hc.1
      · exact (hne he).elim

private theorem black_shape (hX : X.IsColTri) (hn : X.IsNice) {m : ℕ}
    (hb : X.blackPerimeter = (m : ℕ∞)) : HasShape X.blackHullColoured .black m := by
  obtain ⟨hn', -, -, hp, -, hh, -⟩ := X.flip_reverse_hulls hX.1 hn
  have h := white_shape hX.flip_reverse hn' (hp.trans hb)
  rw [hh] at h
  exact shape_of_flip h

private theorem realize_spec (M : LocalMap Colour) : M.realize.IsRealization M :=
  Classical.epsilon_spec (Proofs.LocalMapExistsIsRealization.main M)

private theorem local_shape {H : DartMap D Colour} {c : Colour} {n : ℕ}
    (hH : H.IsRealization H.toLocal) (hs : HasShape H c n) :
    H.toLocal.IsHullShaped c n := by
  rcases hs with ⟨hr, hn⟩ | hs
  · have hb : ∀ r, (H.ball r).IsIsoTo ((LocalMap.vertexMap : LocalMap Colour).ball r) := by
      intro r
      have hr' : (H.ball r).root = none := by simp [DartMap.ball, DartMap.restrict, hr]
      exact ⟨hr', root_none_darts_eq_empty (hH.1.ball r) hr'⟩
    exact Or.inl ⟨(show H.IsRealization LocalMap.vertexMap from ⟨hH.1, hb⟩).toLocal_eq, hn⟩
  · have hi := hH.isIsomorphic_of (realize_spec H.toLocal)
    rcases shape_of_iso hH.1 hi (Or.inr hs : HasShape H c n) with he | h
    · obtain ⟨a, ha, -⟩ := hs
      obtain ⟨f, -, hf, -⟩ := hi
      rw [ha, he.1] at hf
      cases hf
    · exact Or.inr h

end Proofs.HullRealization

namespace LocalMap.IsTriangulationLimit

open Proofs.HullRealization

theorem whiteHullColoured_isHullShaped {M : LocalMap Colour}
    (hM : M.IsTriangulationLimit) (hn : M.IsNice) {n : ℕ} (hw : M.whitePerimeter = (n : ℕ∞)) :
    M.whiteHullColoured.IsHullShaped .white n := by
  have hX := hM.isColTri_of_isRealization (realize_spec M)
  exact local_shape (M.realize.whiteHullColoured_isRealization hX hn) (white_shape hX hn hw)

theorem blackHullColoured_isHullShaped {M : LocalMap Colour}
    (hM : M.IsTriangulationLimit) (hn : M.IsNice) {m : ℕ} (hb : M.blackPerimeter = (m : ℕ∞)) :
    M.blackHullColoured.IsHullShaped .black m := by
  have hX := hM.isColTri_of_isRealization (realize_spec M)
  exact local_shape (M.realize.blackHullColoured_isRealization hX hn) (black_shape hX hn hb)

end LocalMap.IsTriangulationLimit

namespace Proofs.HullRealization

theorem mapsTo (n m : ℕ) :
    Set.MapsTo (fun M : LocalMap Colour => (M.whiteHullColoured, M.blackHullColoured, M.necklaceWord))
      {M | M.IsTriangulationLimit ∧ M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
        M.blackPerimeter = (m : ℕ∞)}
      {p | p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧ p.2.2 ∈ necklaceWords n m} := by
  rintro M ⟨hM, hn, hw, hb⟩
  refine ⟨hM.whiteHullColoured_isHullShaped hn hw, hM.blackHullColoured_isHullShaped hn hb, ?_⟩
  have hX := hM.isColTri_of_isRealization (realize_spec M)
  have hn' : M.realize.IsNice := hn
  obtain ⟨ρ, hρ, -⟩ := hn'
  have hw' : M.realize.whitePerimeter = (n : ℕ∞) := hw
  have hp := M.realize.interface_periodic hX hn hρ (Or.inr (Or.inr (Or.inl
    (hw'.trans_ne (ENat.natCast_ne_top n)))))
  obtain ⟨hcw, hcb⟩ := M.realize.necklaceWord_count hX hn hρ hp
  have hbw : M.realize.blackPerimeter = (m : ℕ∞) := hb
  exact ⟨by exact_mod_cast hcw.trans hw', by exact_mod_cast hcb.trans hbw⟩

end Proofs.HullRealization
end PercolationLooptrees
