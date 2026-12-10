module

public import PercolationLooptrees.Proofs.Shared.BallIso
public import PercolationLooptrees.Proofs.Shared.Balls
public import PercolationLooptrees.Proofs.Shared.OneEndCriterion
public import PercolationLooptrees.Proofs.Shared.PeelingExplore
public import PercolationLooptrees.Proofs.Shared.PeelingSeal
public import BGW.RandomMaps.ScoopAuxGlueSingle
public import Mathlib.Data.List.Rotate

/-!
# Peeling geometry and sealing

We read the boundary in the direction of the exterior face permutation, starting at
`face t2`, which is at the origin of the root. Rerooting by `k` then rotates the
list left by `k`. In the growth case the peeled edge joins the last vertex of
the rotated list to the first, so the new vertex is appended. At a split, the
left arc has `a + 1` vertices and the right arc starts at position `a`.
The two arcs share the third vertex of the peeled triangle. These conventions
come from `ins_isExt`, `ins_triangle`, `glue_t2` and `glue_face_t1`.

Vertices born after a prefix lie in the interior of its filling. Any path from the
root to one of these vertices first reaches the boundary of that filling. Iterating
this separation gives the distance bound for sealing rounds.

To compare completions, we retain every explored dart and one exterior dart at
each vertex of the filling boundary. The sewing operations preserve agreement of
the first returns to the retained darts. Once the history seals radius `r`, the
radius-`r` ball can be computed using only explored darts.
-/

@[expose] public section

namespace PercolationLooptrees.Peeling

open BGW.RandomMaps

/-- Birth labels of the hole vertices, in boundary order from the origin of the hole root. -/
def holeAges : History → List ℕ
  | [] => [0]
  | .grow k :: h => (holeAges h).rotate k ++ [h.length + 1]
  | .split k a true _ _ _ :: h => ((holeAges h).rotate k).take (a + 1)
  | .split k a false _ _ _ :: h => ((holeAges h).rotate k).drop a

/-- The round-robin rule: peel the hole edge at an oldest hole vertex, on the side of its ear. -/
def peelRule (h : History) : ℕ :=
  (holeAges h).idxOf ((holeAges h).min?.getD 0)

private theorem ages_mem_step (h : History) (s : Step) {a : ℕ}
    (ha : a ∈ holeAges (s :: h)) : a ∈ holeAges h ∨ a = h.length + 1 := by
  cases s with
  | grow k => simpa [holeAges, List.mem_rotate] using ha
  | split k i b x q W =>
    cases b
    · exact Or.inl (List.mem_rotate.mp (List.mem_of_mem_drop (by simpa [holeAges] using ha)))
    · exact Or.inl (List.mem_rotate.mp (List.mem_of_mem_take (by simpa [holeAges] using ha)))

private theorem ages_le (h : History) {a : ℕ} (ha : a ∈ holeAges h) : a ≤ h.length := by
  induction h with
  | nil => simpa [holeAges] using ha
  | cons s h ih =>
    rcases ages_mem_step h s ha with hm | rfl
    · exact Nat.le.step (ih hm)
    · rfl

private theorem ages_nodup (h : History) : (holeAges h).Nodup := by
  induction h with
  | nil => simp [holeAges]
  | cons s h ih =>
    cases s with
    | grow k =>
      have hn : h.length + 1 ∉ (holeAges h).rotate k :=
        fun hm => Nat.not_succ_le_self _ (ages_le h (List.mem_rotate.mp hm))
      simpa [holeAges, List.nodup_append', List.disjoint_singleton] using
        And.intro ih hn
    | split k a b x q W =>
      cases b
      · exact (List.nodup_rotate.mpr ih).drop
      · exact (List.nodup_rotate.mpr ih).take

private theorem ages_length {h : History} (hh : h.Follows peelRule) :
    (holeAges h).length = h.perim := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    obtain ⟨hh, hv, _⟩ := hh
    have he := ih hh
    cases s with
    | grow k => simp [holeAges, History.perim, Step.perimAfter, List.length_rotate, he]
    | split k a b x q W =>
      have ha : a < History.perim h := hv.1
      cases b
      · simp [holeAges, History.perim, Step.perimAfter, List.length_rotate, he]
      · simp [holeAges, History.perim, Step.perimAfter, List.length_rotate, he, Nat.succ_le_of_lt ha]

private def earFilling : SimpleBoundaryTriangulation 0 2 :=
  let he := (eq_singleEdge_iff singleEdge).mp rfl
  ⟨⟨⟨1, singleEdge⟩, he.1, he.2.1⟩, he.2.2.1, he.2.2.2⟩

private theorem ages_ear (h : History) (hh : h.Follows peelRule) (hp : 2 ≤ h.perim) :
    ∃ s : Step, s.ValidAt h.perim ∧ s.pos = peelRule h ∧ s.cost = 0 ∧
      s.perimAfter h.perim = h.perim - 1 ∧
      ∃ m ∈ holeAges h, (∀ a ∈ holeAges h, m ≤ a) ∧
        ∀ a ∈ holeAges (s :: h), a ∈ holeAges h ∧ a ≠ m := by
  have hl := ages_length hh
  have hn : holeAges h ≠ [] := by
    intro he
    rw [he, List.length_nil] at hl
    omega
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_ne_nil hn)
  have ⟨hmem, hmin⟩ := List.min?_eq_some_iff.mp hm
  let k := peelRule h
  have hk : k = (holeAges h).idxOf m := by simp [k, peelRule, hm]
  have hkl : k < (holeAges h).length := hk ▸ List.idxOf_lt_length_of_mem hmem
  let l := (holeAges h).rotate k
  have hpos : 0 < l.length := by simpa [l, List.length_rotate] using Nat.zero_lt_of_lt hkl
  have hhead : l.head? = some m := by
    rw [List.head?_rotate hkl, hk, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem),
      List.getElem_idxOf]
  have hnodup : l.Nodup := List.nodup_rotate.mpr (ages_nodup h)
  refine ⟨.split k 1 false 0 2 earFilling, ⟨by omega, rfl⟩, rfl, rfl, rfl, m, hmem, hmin, ?_⟩
  intro a ha
  change a ∈ l.drop 1 at ha
  refine ⟨List.mem_rotate.mp (List.mem_of_mem_drop ha), ?_⟩
  obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos)
  have hb : b = m := by simpa [he] using hhead
  subst b
  rw [he] at hnodup ha
  exact fun h => (List.nodup_cons.mp hnodup).1 (h ▸ ha)

/-- Birth labels follow the abstract laws needed for exhaustion. -/
theorem ageStructure : AgeStructure peelRule holeAges where
  le_length h _ _ ha := ages_le h ha
  mem_child h s _ _ ha := ages_mem_step h s ha
  ear := ages_ear

section ExploredDarts

open Proofs.PeelingExplore

private abbrev Step.Extra : Step → Type
  | .grow _ => Bool
  | .split _ _ _ _ _ W => Fin (2 * W.1.1.1) ⊕ Bool

private def stepView (s : Step) (D : Type) : stepDarts s D ≃ D ⊕ s.Extra :=
  match s with
  | .grow _ => Equiv.refl _
  | .split _ _ true _ _ _ => Equiv.sumAssoc _ _ _
  | .split _ _ false _ _ _ =>
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

private abbrev Explored : History → Type
  | [] => Empty
  | s :: h => s.Extra ⊕ Explored h

private def dartView (h : History) (D : Type) : h.Darts D ≃ D ⊕ Explored h :=
  match h with
  | [] => (Equiv.sumEmpty D Empty).symm
  | s :: h =>
    (dartView h (stepDarts s D)).trans
      ((Equiv.sumCongr (stepView s D) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))

private noncomputable def extraEdge (s : Step) : Equiv.Perm s.Extra :=
  match s with
  | .grow _ => Equiv.swap true false
  | .split _ _ _ _ _ W => Equiv.Perm.sumCongr (rep W.1.1).edge (Equiv.swap true false)

private theorem stepView_edge (p : ℕ) (s : Step) {D : Type} [DecidableEq D]
    (V : AMap D) (d : stepDarts s D) :
    stepView s D ((fillStep p s V).edge d) =
      Equiv.Perm.sumCongr V.edge (extraEdge s) (stepView s D d) := by
  cases s with
  | grow k => rfl
  | split k a b x q W =>
    cases b <;> rcases d with (d | d) | d <;> rfl

private noncomputable def exploredEdge : (h : History) → Equiv.Perm (Explored h)
  | [] => 1
  | s :: h => Equiv.Perm.sumCongr (extraEdge s) (exploredEdge h)

private theorem dartView_edge (h : History) {D : Type} [DecidableEq D]
    (V : AMap D) (d : h.Darts D) :
    dartView h D ((h.fill V).edge d) =
      Equiv.Perm.sumCongr V.edge (exploredEdge h) (dartView h D d) := by
  induction h generalizing D with
  | nil => rfl
  | cons s h ih =>
    let := stepDecEq s D
    change History.Darts h (stepDarts s D) at d
    let e := (Equiv.sumCongr (stepView s D) (Equiv.refl (Explored h))).trans
      (Equiv.sumAssoc D s.Extra (Explored h))
    change e (dartView h (stepDarts s D) ((History.fill h
      (fillStep (History.perim h) s V)).edge d)) =
        Equiv.Perm.sumCongr V.edge (exploredEdge (s :: h)) (e (dartView h (stepDarts s D) d))
    rw [ih]
    generalize dartView h (stepDarts s D) d = j
    rcases j with j | j
    · change Equiv.sumAssoc D s.Extra (Explored h)
          (Sum.inl (stepView s D ((fillStep (History.perim h) s V).edge j))) = _
      rw [stepView_edge]
      change _ = Equiv.Perm.sumCongr V.edge (exploredEdge (s :: h))
        (Equiv.sumAssoc D s.Extra (Explored h) (Sum.inl (stepView s D j)))
      cases stepView s D j <;> rfl
    · rfl

end ExploredDarts

section Separation

variable {D : Type}

/-- An edge-closed filling, with interior vertices closed under the vertex rotation.
A walk enters the filling through a boundary vertex. -/
private theorem reach_avoids_interior (X : DartMap D Unit) (F I : Set D)
    (hIF : I ⊆ F) (hE : ∀ d, X.edge d ∈ F → d ∈ F)
    (hV : ∀ d e, X.SameVertex d e → (d ∈ I ↔ e ∈ I))
    (hroot : ∀ d, X.root = some d → d ∉ I) (r : ℕ)
    (hboundary : ∀ n < r, ∀ d ∈ X.reach n, d ∈ F → d ∈ I)
    {d : D} (hd : d ∈ X.reach r) : d ∉ I := by
  induction r generalizing d with
  | zero =>
    rintro h
    obtain ⟨_, ρ, hρ, hv⟩ := hd
    exact hroot ρ hρ ((hV ρ d hv).mpr h)
  | succ r ih =>
    have hbr : ∀ n < r, ∀ b ∈ X.reach n, b ∈ F → b ∈ I :=
      fun n hn => hboundary n (Nat.lt_succ_of_lt hn)
    intro h
    change d ∈ X.reach r ∨
      d ∈ X.darts ∧ ∃ a ∈ X.reach r, X.SameVertex (X.edge a) d at hd
    rcases hd with hd | ⟨_, a, ha, hv⟩
    · exact ih hbr hd h
    · have he := (hV (X.edge a) d hv).mpr h
      exact ih hbr ha (hboundary r (Nat.lt_succ_self r) a ha (hE a (hIF he)))

end Separation

section Rotation

variable {D : Type}

/-- A positive segment of a vertex orbit ending at its first visit to the retained darts. -/
private inductive Hop (f : D → D) (S : Set D) : D → D → Prop
  | hit (d : D) (h : f d ∈ S) : Hop f S d (f d)
  | skip {d e : D} (h : f d ∉ S) (rest : Hop f S (f d) e) : Hop f S d e

private theorem hop_target {f : D → D} {S : Set D} {d e : D} (h : Hop f S d e) :
    e ∈ S := by
  induction h with
  | hit _ hm => exact hm
  | skip _ _ ih => exact ih

private theorem hop_swap {f : Equiv.Perm D} {S : Set D} {a b d e : D}
    [DecidableEq D] (ha : a ∈ S) (hb : b ∈ S) (h : Hop f S d e) :
    Hop (Equiv.swap a b * f : Equiv.Perm D) S d (Equiv.swap a b e) := by
  have hs : ∀ x ∈ S, Equiv.swap a b x ∈ S := by
    intro x hx
    by_cases hxa : x = a
    · simpa [hxa] using hb
    by_cases hxb : x = b
    · simpa [hxb] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  induction h with
  | hit d hd => exact .hit d (hs _ hd)
  | @skip d e hd rest ih =>
    have he : (Equiv.swap a b * f : Equiv.Perm D) d = f d :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hd (h.symm ▸ ha)) (fun h => hd (h.symm ▸ hb))
    exact .skip (by rwa [he]) (by rwa [he])

private theorem hop_swap_iff {f : Equiv.Perm D} {S : Set D} {a b d e : D}
    [DecidableEq D] (ha : a ∈ S) (hb : b ∈ S) :
    Hop (Equiv.swap a b * f : Equiv.Perm D) S d (Equiv.swap a b e) ↔ Hop f S d e := by
  constructor
  · intro h
    simpa [← mul_assoc] using hop_swap ha hb h
  · exact hop_swap ha hb

private theorem hop_iterates {f : D → D} {S : Set D} {d e : D} (h : Hop f S d e) :
    ∃ k : ℕ, f^[k + 1] d = e ∧ ∀ j < k, f^[j + 1] d ∉ S := by
  induction h with
  | hit d hd => exact ⟨0, by simp, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | @skip d e hd _ ih =>
    obtain ⟨k, hk, hmin⟩ := ih
    refine ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk, ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hd
    | succ j =>
      simpa only [Function.iterate_succ_apply] using hmin j (Nat.lt_of_succ_lt_succ hj)

private theorem firstReturn_of_hop {f : D → D} {S : Set D} {d e : D} (h : Hop f S d e) :
    firstReturn f S d = e := by
  classical
  obtain ⟨k, hk, hmin⟩ := hop_iterates h
  have hm : f^[k + 1] d ∈ S := hk ▸ hop_target h
  have hex : ∃ j : ℕ, f^[j + 1] d ∈ S := ⟨k, hm⟩
  have he : Nat.find hex = k := le_antisymm (Nat.find_min' hex hm)
    (Nat.le_of_not_gt fun hlt => hmin _ hlt (Nat.find_spec hex))
  unfold firstReturn
  rw [dite_eq_left hex, he]
  exact hk

end Rotation

section RestrictBall

open Proofs.SubmapPlanar

variable {D E : Type}

private theorem perm_sameVertex [Finite D] (M : AMap D) (a b : D) :
    M.toDartMap.SameVertex a b ↔ M.vertex.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    exact hk ▸ sameCycle_iterate M.vertex a k
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by simpa only [AMap.toDartMap, Equiv.Perm.coe_pow] using hk⟩

private theorem restrict_sameVertex [Finite D] (M : AMap D) (S : Set D)
    {a b : D} (ha : a ∈ S) (hb : b ∈ S) :
    (M.toDartMap.restrict S (some M.root)).SameVertex a b ↔ M.toDartMap.SameVertex a b := by
  let a' : S := ⟨a, ha⟩
  let b' : S := ⟨b, hb⟩
  have he (k : ℕ) :
      ((firstReturn M.vertex S)^[k] a = b) ↔ ((frPerm M.vertex S ^ k) a' = b') := by
    rw [← Subtype.coe_inj, Equiv.Perm.coe_pow, frPerm_iterate_coe]
  change (∃ k, (firstReturn M.vertex S)^[k] a = b) ↔ _
  rw [perm_sameVertex]
  simp only [he]
  constructor
  · rintro ⟨k, hk⟩
    exact (sameCycle_frPerm_iff M.vertex S a' b').mp
      ⟨k, by simpa only [zpow_natCast] using hk⟩
  · intro h
    exact ((sameCycle_frPerm_iff M.vertex S a' b').mpr h).exists_nat_pow_eq

private theorem restrict_reach [Finite D] (M : AMap D) (S : Set D)
    (hs : Set.MapsTo M.edge S S) {r : ℕ}
    (hreach : ∀ n < r, M.toDartMap.reach n ⊆ S) (n : ℕ) (hn : n < r) :
    (M.toDartMap.restrict S (some M.root)).reach n = M.toDartMap.reach n := by
  let X := M.toDartMap
  let Y := X.restrict S (some M.root)
  have hr : M.root ∈ S :=
    hreach 0 (Nat.zero_lt_of_lt hn) ⟨Set.mem_univ _, M.root, rfl, 0, rfl⟩
  induction n with
  | zero =>
    ext d
    constructor
    · rintro ⟨hd, ρ, hρ, hdv⟩
      change some M.root = some ρ at hρ
      obtain rfl := Option.some.inj hρ
      exact ⟨Set.mem_univ _, M.root, rfl, (restrict_sameVertex M S hr hd).mp hdv⟩
    · intro hd
      have hdS := hreach 0 hn hd
      obtain ⟨_, ρ, hρ, hdv⟩ := hd
      change some M.root = some ρ at hρ
      obtain rfl := Option.some.inj hρ
      exact ⟨hdS, M.root, rfl, (restrict_sameVertex M S hr hdS).mpr hdv⟩
  | succ n ih =>
    have hnr : n < r := Nat.lt_of_succ_lt hn
    ext d
    change d ∈ Y.reach (n + 1) ↔ d ∈ X.reach (n + 1)
    rw [mem_reach_succ, mem_reach_succ, show Y.reach n = X.reach n from ih hnr]
    constructor
    · rintro (hd | ⟨hd, a, ha, hv⟩)
      · exact Or.inl hd
      · exact Or.inr ⟨Set.mem_univ _, a, ha,
          (restrict_sameVertex M S (hs (hreach n hnr ha)) hd).mp hv⟩
    · intro hd
      rcases hd with hd | ⟨hda, a, ha, hv⟩
      · exact Or.inl hd
      · have hdS := hreach (n + 1) hn
          ((mem_reach_succ X n d).mpr (Or.inr ⟨hda, a, ha, hv⟩))
        exact Or.inr ⟨hdS, a, ha, (restrict_sameVertex M S (hs (hreach n hnr ha)) hdS).mpr hv⟩

private theorem restrict_ball [Finite D] (M : AMap D) (S : Set D)
    (hs : Set.MapsTo M.edge S S) (he : ∀ d, M.edge (M.edge d) = d) {r : ℕ}
    (hreach : ∀ n < r, M.toDartMap.reach n ⊆ S) :
    ((M.toDartMap.restrict S (some M.root)).ball r).IsIsomorphic (M.toDartMap.ball r) := by
  let X := M.toDartMap
  let Y := X.restrict S (some M.root)
  have hsub : X.ballDarts r ⊆ S := by
    rintro d ⟨_, n, hn, hd | hd⟩
    · exact hreach n hn hd
    · exact he d ▸ hs (hreach n hn hd)
  have hb : Y.ballDarts r = X.ballDarts r := by
    ext d
    constructor
    · rintro ⟨_, n, hn, hd⟩
      rw [show Y.reach n = X.reach n from restrict_reach M S hs hreach n hn] at hd
      exact ⟨Set.mem_univ _, n, hn, hd⟩
    · intro hd
      have hdS := hsub hd
      obtain ⟨_, n, hn, ha⟩ := hd
      refine ⟨hdS, n, hn, ?_⟩
      rw [show Y.reach n = X.reach n from restrict_reach M S hs hreach n hn]
      exact ha
  have hc : ∀ d, ∃ k, 0 < k ∧ (⇑M.vertex)^[k] d = d := by
    intro d
    obtain ⟨k, hk⟩ := exists_iterate_succ_mem M.vertex (S := {d}) (by rfl)
    exact ⟨k + 1, Nat.succ_pos _, hk⟩
  -- The identity conjugates both induced rotations on the common set of ball darts.
  refine ⟨id, ?_, ?_, ?_⟩
  · change Set.BijOn id (Y.ballDarts r) (X.ballDarts r)
    rw [hb]
    exact Set.bijOn_id _
  · change (if r = 0 then none else some M.root).map id = (if r = 0 then none else some M.root)
    simp
  · intro d hd
    change d ∈ Y.ballDarts r at hd
    rw [hb] at hd
    refine ⟨rfl, ?_, rfl⟩
    change firstReturn (firstReturn M.vertex S) (Y.ballDarts r) d =
      firstReturn M.vertex (X.ballDarts r) d
    rw [hb]
    exact firstReturn_firstReturn hsub (hc d) hd

end RestrictBall

section Interior

open Equiv Equiv.Perm

variable {D E : Type}

/-- A dart is on the boundary if its origin is incident to the exterior face. -/
private def onBoundary (M : AMap D) (d : D) : Prop :=
  ∃ e, M.IsExt e ∧ M.vertex.SameCycle d e

private theorem boundary_of_ext {M : AMap D} {d : D} (hd : M.IsExt d) :
    onBoundary M d := ⟨d, hd, SameCycle.refl _ _⟩

private theorem boundary_iff_of_sameCycle {M : AMap D} {d e : D}
    (h : M.vertex.SameCycle d e) : onBoundary M d ↔ onBoundary M e := by
  constructor
  · rintro ⟨x, hx, hdx⟩
    exact ⟨x, hx, h.symm.trans hdx⟩
  · rintro ⟨x, hx, hex⟩
    exact ⟨x, hx, h.trans hex⟩

private theorem boundary_root (M : AMap D) (he : ∀ d, M.edge (M.edge d) = d) :
    onBoundary M M.root := by
  have hh : M.IsExt (M.face M.t2) := (M.isExt_face_iff M.t2).mpr M.isExt_t2
  refine ⟨_, hh, ?_⟩
  have hface : M.face M.t2 = M.vertex M.root := congrArg M.vertex (he M.root)
  rw [hface]
  exact sc_step _ _

private theorem reroot_ext {D : Type} (M : AMap D) (k : ℕ)
    (he : ∀ d, M.edge (M.edge d) = d) (d : D) : (M.reroot k).IsExt d ↔ M.IsExt d := by
  have hf : (M.reroot k).t2 = (M.face ^ k) M.t2 := he _
  have hs : M.face.SameCycle M.t2 ((M.face ^ k) M.t2) :=
    (SameCycle.refl M.face M.t2).pow_right
  change M.face.SameCycle (M.reroot k).t2 d ↔ M.face.SameCycle M.t2 d
  rw [hf]
  exact ⟨hs.trans, hs.symm.trans⟩

private theorem reroot_boundary (M : AMap D) (k : ℕ) (he : ∀ d, M.edge (M.edge d) = d)
    (d : D) : onBoundary (M.reroot k) d ↔ onBoundary M d := by
  change (∃ e, (M.reroot k).IsExt e ∧ M.vertex.SameCycle d e) ↔ _
  simp only [onBoundary, reroot_ext M k he]

private theorem ins_inner [Fintype D] [DecidableEq D] {M : AMap D}
    (h12 : M.t1 ≠ M.t2) {d : D} (hd : ¬ onBoundary M d) :
    ¬ onBoundary (ins M) (Sum.inl d) := by
  rintro ⟨e, he, hv⟩
  rcases (ins_isExt h12 e).mp he with rfl | ⟨x, rfl, hx, _, _⟩
  · exact hd ⟨M.t1, M.isExt_t1, ((ins_vertex_aI (M := M) d).mp hv.symm).symm⟩
  · exact hd ⟨x, hx, (ins_vertex_inl (M := M) d x).mp hv⟩

private theorem ins_vertex_inner [DecidableEq D] {M : AMap D} {d : D}
    (hd : ¬ onBoundary M d) :
    (ins M).vertex (Sum.inl d) = Sum.inl (M.vertex d) := by
  have hi := fun h => hd ((boundary_iff_of_sameCycle (sc_step M.vertex d)).mpr h)
  have ht : M.vertex d ≠ M.t1 :=
    fun h => hi (h.symm ▸ boundary_of_ext M.isExt_t1)
  have hx : M.vertex d ≠ M.face M.t2 :=
    fun h => hi (h.symm ▸ boundary_of_ext ((M.isExt_face_iff _).mpr M.isExt_t2))
  have hs : swap (Sum.inr false) (Sum.inl M.t1) (Sum.inl (M.vertex d)) =
      (Sum.inl (M.vertex d) : D ⊕ Bool) :=
    swap_apply_of_ne_of_ne (by simp) (by simpa using ht)
  change swap (Sum.inr true) (insX M)
    (swap (Sum.inr false) (Sum.inl M.t1) (Sum.inl (M.vertex d))) = _
  rw [hs]
  refine swap_apply_of_ne_of_ne (by simp) ?_
  rw [insX_eq, ne_eq, ← hs, (swap (Sum.inr false) (Sum.inl M.t1)).injective.eq_iff]
  simpa using hx

private theorem glue_inner_inl [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    {M : AMap D} (N : AMap E) {d : D} (hd : ¬ onBoundary M d) :
    ¬ onBoundary (glue M N) (Sum.inl d) := by
  rintro ⟨e, he, hv⟩
  have ht : ¬ M.vertex.SameCycle M.t2 d :=
    fun h => hd ⟨M.t2, M.isExt_t2, h.symm⟩
  have hv' : ∃ x, e = Sum.inl x ∧ M.vertex.SameCycle d x := by
    simpa [glue_vertex_sameCycle, glueG2_def, sumCongr_sameCycle_inl, sumCongr_sameCycle_inr, ht]
      using hv
  obtain ⟨x, rfl, hx⟩ := hv'
  have hex : M.IsExt x := by simpa using (glue_isExt M N (Sum.inl x)).mp he
  exact hd ⟨x, hex, hx⟩

private theorem glue_inner_inr [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (M : AMap D) {N : AMap E} {d : E} (hd : ¬ onBoundary N d) :
    ¬ onBoundary (glue M N) (Sum.inr d) := by
  rintro ⟨e, he, hv⟩
  have hext : N.IsExt (N.face N.t2) := (N.isExt_face_iff _).mpr N.isExt_t2
  have ht : ¬ N.vertex.SameCycle (N.face N.t2) d :=
    fun h => hd ⟨_, hext, h.symm⟩
  have hv' : ∃ x, e = Sum.inr x ∧ N.vertex.SameCycle d x := by
    simpa [glue_vertex_sameCycle, glueG2_def, sumCongr_sameCycle_inl, sumCongr_sameCycle_inr, ht]
      using hv
  obtain ⟨x, rfl, hx⟩ := hv'
  have hex : N.IsExt x := by simpa using (glue_isExt M N (Sum.inr x)).mp he
  exact hd ⟨x, hex, hx⟩

private theorem glue_vertex_inner_inl [DecidableEq D] [DecidableEq E]
    {M : AMap D} (N : AMap E) {d : D} (hd : ¬ onBoundary M d) :
    (glue M N).vertex (Sum.inl d) = Sum.inl (M.vertex d) := by
  have ht : M.vertex d ≠ M.t2 := by
    intro he
    exact hd ⟨M.t2, M.isExt_t2, he ▸ sc_step M.vertex d⟩
  exact swap_apply_of_ne_of_ne (by simpa using ht) (by simp [glueG2_def])

private theorem glue_vertex_inner_inr [DecidableEq D] [DecidableEq E]
    (M : AMap D) {N : AMap E} {d : E} (hd : ¬ onBoundary N d) :
    (glue M N).vertex (Sum.inr d) = Sum.inr (N.vertex d) := by
  have ht : N.vertex d ≠ N.face N.t2 := by
    intro he
    exact hd ⟨_, (N.isExt_face_iff _).mpr N.isExt_t2, he ▸ sc_step N.vertex d⟩
  change swap (Sum.inl M.t2) (glueG2 (D₁ := D) N) (Sum.inr (N.vertex d)) = _
  exact swap_apply_of_ne_of_ne (by simp) (by simpa [glueG2_def] using ht)

end Interior

section BoundaryOrder

open Equiv Equiv.Perm

variable {D : Type}

private def faceDart (M : AMap D) (i : ℕ) : D := (M.face ^ i) M.t2

private theorem faceDart_zero (M : AMap D) : faceDart M 0 = M.t2 :=
  rfl

private theorem faceDart_succ (M : AMap D) (i : ℕ) :
    faceDart M (i + 1) = M.face (faceDart M i) := by
  simp only [faceDart, pow_succ', mul_apply]

private theorem faceDart_ext (M : AMap D) (i : ℕ) : M.IsExt (faceDart M i) :=
  (SameCycle.refl M.face M.t2).pow_right

private theorem perim_pos [Finite D] (M : AMap D) : 0 < M.perim := by
  let : Nonempty {d // M.IsExt d} := ⟨⟨M.t2, M.isExt_t2⟩⟩
  exact Nat.card_pos

private theorem perim_of_fixed (M : AMap D) (hx : M.face M.t2 = M.t2) : M.perim = 1 := by
  let : Nonempty {d // M.IsExt d} := ⟨⟨M.t2, M.isExt_t2⟩⟩
  let : Subsingleton {d // M.IsExt d} := ⟨fun a b =>
    Subtype.ext ((a.2.eq_of_left hx).symm.trans (b.2.eq_of_left hx))⟩
  exact Nat.card_unique

variable [Fintype D]

private theorem perim_of_moved (M : AMap D) (hx : M.face M.t2 ≠ M.t2) :
    (by classical exact (M.face.cycleOf M.t2).support.card) = M.perim := by
  classical
  let e : {d // d ∈ (M.face.cycleOf M.t2).support} ≃ {d // M.IsExt d} :=
    Equiv.subtypeEquivRight fun d => by
      exact mem_support_cycleOf_iff.trans (and_iff_left (mem_support.mpr hx))
  calc
    _ = Nat.card {d // d ∈ (M.face.cycleOf M.t2).support} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = M.perim := Nat.card_congr e

private theorem faceDart_eq_iff_mod (M : AMap D) (i j : ℕ) :
    faceDart M i = faceDart M j ↔ i % M.perim = j % M.perim := by
  classical
  by_cases hx : M.face M.t2 = M.t2
  · simp [faceDart, perim_of_fixed M hx, pow_apply_eq_self_of_apply_eq_self hx, Nat.mod_one]
  · have he := zpow_eq_zpow_on_iff M.face (m := (i : ℤ)) (n := (j : ℤ)) hx
    rw [perim_of_moved M hx] at he
    exact_mod_cast he

private theorem faceDart_perim (M : AMap D) : faceDart M M.perim = M.t2 := by
  rw [← faceDart_zero M, faceDart_eq_iff_mod]
  simp

private theorem faceDart_pred (M : AMap D) : faceDart M (M.perim - 1) = M.t1 := by
  apply M.face.injective
  rw [M.face_t1, ← faceDart_succ, Nat.sub_add_cancel (perim_pos M), faceDart_perim]

private theorem exists_faceDart (M : AMap D) {d : D} (hd : M.IsExt d) :
    ∃ i < M.perim, faceDart M i = d := by
  obtain ⟨i, hi⟩ := hd.exists_nat_pow_eq
  exact ⟨i % M.perim, Nat.mod_lt _ (perim_pos M),
    ((faceDart_eq_iff_mod M _ _).mpr (Nat.mod_mod _ _)).trans hi⟩

private theorem faceDart_inj (M : AMap D) {i j : ℕ} (hi : i < M.perim) (hj : j < M.perim)
    (he : faceDart M i = faceDart M j) : i = j := by
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
    (faceDart_eq_iff_mod M i j).mp he

private theorem ins_faceDart_of_pos [DecidableEq D] (M : AMap D)
    {i : ℕ} (hi : 0 < i) (hp : i < M.perim - 1) :
    faceDart (ins M) i = Sum.inl (faceDart M i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hne (j : ℕ) (hj : j < M.perim - 1) : faceDart M j ≠ M.t1 := by
      rw [← faceDart_pred M]
      exact fun he => (Nat.ne_of_lt hj) (faceDart_inj M (by omega) (by omega) he)
    cases i with
    | zero =>
      rw [faceDart_succ, faceDart_zero]
      change (ins M).face (Sum.inr false) = _
      rw [insFace_aI, insX_eq]
      exact swap_apply_of_ne_of_ne (by simp) (by simpa [faceDart] using hne 1 hp)
    | succ i =>
      have hold := ih (Nat.succ_pos _) (by omega)
      have hnext : faceDart M (i + 1 + 1) ≠ faceDart M 1 := by
        intro he
        have := faceDart_inj M (by omega) (by omega) he
        omega
      have hX : insX M = Sum.inl (faceDart M 1) := by
        rw [insX_eq]
        exact swap_apply_of_ne_of_ne (by simp) (by simpa [faceDart] using hne 1 (by omega))
      rw [faceDart_succ, hold, ins_face, mul_apply, psi, mul_apply]
      change swap (Sum.inr true) (insX M)
        (swap (Sum.inr false) (Sum.inl M.t1) (Sum.inl (M.face (faceDart M (i + 1))))) = _
      rw [← faceDart_succ]
      have hswap : swap (Sum.inr false) (Sum.inl M.t1) (Sum.inl (faceDart M (i + 1 + 1))) =
          (Sum.inl (faceDart M (i + 1 + 1)) : D ⊕ Bool) :=
        swap_apply_of_ne_of_ne (by simp) (by simpa using hne _ hp)
      rw [hswap, hX]
      exact swap_apply_of_ne_of_ne (by simp) (by simpa using hnext)

private theorem ins_boundary_port [DecidableEq D] (M : AMap D)
    (h12 : M.t1 ≠ M.t2) {i : ℕ} (hi : 0 < i) (hp : i < M.perim) :
    (ins M).vertex.SameCycle (Sum.inl (faceDart M i)) (faceDart (ins M) i) := by
  by_cases h : i = M.perim - 1
  · have hh : i = (ins M).perim := by have := ins_perim h12; omega
    rw [hh, faceDart_perim, ← hh, h, faceDart_pred]
    exact ((ins_vertex_aI (M := M) M.t1).mpr (SameCycle.refl _ _)).symm
  · rw [ins_faceDart_of_pos M hi (by omega)]

private theorem ins_new_inner [DecidableEq D] (M : AMap D) (hs : M.Simple)
    (h12 : M.t1 ≠ M.t2) : ¬ onBoundary (ins M) (Sum.inl M.t2) := by
  have hh : (ins M).VInner := (ins_vInner_iff h12).mpr fun d hd hne hcy =>
    hne ((M.simple_iff.mp hs) _ _ M.isExt_t2 hd hcy).symm
  unfold AMap.VInner at hh
  rw [ins_vertex_triangle h12] at hh
  rintro ⟨e, he, he'⟩
  exact hh e he he'

variable {E : Type} [Fintype E] [DecidableEq D] [DecidableEq E]

omit [Fintype E] in
private theorem glue_faceDart_left (L : AMap D) (R : AMap E)
    {i : ℕ} (hi : i < L.perim) :
    faceDart (glue L R) i = Sum.inl (faceDart L i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [faceDart_succ, ih (Nat.lt_of_succ_lt hi), glue_face, mul_apply, faceDart_succ]
    have hn : faceDart L (i + 1) ≠ L.t2 := by
      rw [← faceDart_zero L]
      exact fun he => (Nat.succ_ne_zero i) (faceDart_inj L hi (perim_pos L) he)
    change swap (Sum.inl L.t2) (glueG2 (D₁ := D) R) (Sum.inl (L.face (faceDart L i))) = _
    rw [← faceDart_succ]
    exact swap_apply_of_ne_of_ne (by simpa using hn) (by simp [glueG2_def])

private theorem glue_faceDart_right (L : AMap D) (R : AMap E)
    {i : ℕ} (hi : i < R.perim) :
    faceDart (glue L R) (L.perim + i) = Sum.inr (faceDart R (i + 1)) := by
  induction i with
  | zero =>
    have hL : faceDart (glue L R) (L.perim - 1) = Sum.inl L.t1 := by
      rw [glue_faceDart_left L R (by have := perim_pos L; omega), faceDart_pred]
    rw [Nat.add_zero, ← Nat.sub_add_cancel (perim_pos L), faceDart_succ, hL,
      glue_face, mul_apply]
    change swap (Sum.inl L.t2) (glueG2 (D₁ := D) R) (Sum.inl (L.face L.t1)) = _
    rw [L.face_t1, swap_apply_left]
    rfl
  | succ i ih =>
    rw [← Nat.add_assoc, faceDart_succ, ih (Nat.lt_of_succ_lt hi), glue_face, mul_apply]
    have hn : faceDart R (i + 1 + 1) ≠ R.face R.t2 := by
      intro he
      have he' : R.face (faceDart R (i + 1)) = R.face R.t2 := by
        simpa only [faceDart_succ] using he
      have h := faceDart_inj R hi (perim_pos R) (R.face.injective he')
      omega
    change swap (Sum.inl L.t2) (glueG2 (D₁ := D) R)
      (Sum.inr (R.face (faceDart R (i + 1)))) = _
    rw [← faceDart_succ]
    exact swap_apply_of_ne_of_ne (by simp) (by simpa [glueG2_def] using hn)

private theorem ins_glue_port_left (L : AMap D) (R : AMap E)
    {i : ℕ} (hi : i < L.perim) :
    (ins (glue L R)).vertex.SameCycle
      (Sum.inl (Sum.inl (faceDart L (i + 1)))) (faceDart (ins (glue L R)) (i + 1)) := by
  have hp : i + 1 < (glue L R).perim := by
    rw [glue_perim]
    have := perim_pos R
    omega
  have hport := ins_boundary_port (glue L R) (glue_t12 L R) (Nat.succ_pos i) hp
  by_cases h : i + 1 < L.perim
  · rw [glue_faceDart_left L R h] at hport
    exact hport
  · have he : i + 1 = L.perim := by omega
    rw [he, faceDart_perim]
    have hs : faceDart (glue L R) (i + 1) = Sum.inr (faceDart R 1) := by
      rw [he]
      exact glue_faceDart_right L R (i := 0) (perim_pos R)
    change (ins (glue L R)).vertex.SameCycle
      (Sum.inl (faceDart (glue L R) (i + 1))) (faceDart (ins (glue L R)) (i + 1)) at hport
    rw [hs, he] at hport
    have hjoin := glue_join L R
    change (glue L R).vertex.SameCycle (Sum.inl L.t2) (Sum.inr (faceDart R 1)) at hjoin
    exact ((ins_vertex_inl (M := glue L R) _ _).mpr hjoin).trans hport

private theorem ins_glue_port_right (L : AMap D) (R : AMap E)
    {i : ℕ} (hi : i < R.perim) :
    (ins (glue L R)).vertex.SameCycle
      (Sum.inl (Sum.inr (faceDart R (i + 1)))) (faceDart (ins (glue L R)) (L.perim + i)) := by
  have hp : L.perim + i < (glue L R).perim := by rw [glue_perim]; omega
  have hport := ins_boundary_port (glue L R) (glue_t12 L R) (by have := perim_pos L; omega) hp
  rw [glue_faceDart_right L R hi] at hport
  exact hport

end BoundaryOrder

section StepGeometry

open Proofs.PeelingExplore Equiv Equiv.Perm

private theorem reroot_perim {D : Type} (M : AMap D) (k : ℕ)
    (he : ∀ d, M.edge (M.edge d) = d) : (M.reroot k).perim = M.perim :=
  Nat.card_congr (Equiv.subtypeEquivRight (reroot_ext M k he))

private theorem reroot_simple {D : Type} [Finite D] (M : AMap D) (k : ℕ)
    (he : ∀ d, M.edge (M.edge d) = d) (hs : M.Simple) : (M.reroot k).Simple := by
  rw [AMap.simple_iff] at hs ⊢
  intro x y hx hy hc
  exact hs x y ((reroot_ext M k he x).mp hx) ((reroot_ext M k he y).mp hy) hc

private theorem reroot_faceDart {D : Type} (M : AMap D) (k i : ℕ)
    (he : ∀ d, M.edge (M.edge d) = d) :
    faceDart (M.reroot k) i = faceDart M (i + k) := by
  change (M.face ^ i) ((M.reroot k).t2) = _
  rw [show (M.reroot k).t2 = faceDart M k from he _]
  simp only [faceDart, pow_add, mul_apply]

private theorem faceDart_rotate_back {D : Type} [Fintype D] (M : AMap D) (k i : ℕ)
    (he : ∀ d, M.edge (M.edge d) = d) :
    faceDart (M.reroot (M.perim - k % M.perim)) (((i + k) % M.perim) + 1) =
      faceDart M (i + 1) := by
  rw [reroot_faceDart M _ _ he, faceDart_eq_iff_mod]
  let p := M.perim
  let l := p - k % p
  have hp : k % p < p := Nat.mod_lt _ (perim_pos M)
  have heq : k % p + l = p := by dsimp [l]; omega
  have hz : (k + l) % p = 0 := by
    rw [← Nat.mod_add_mod, heq, Nat.mod_self]
  change ((i + k) % p + 1 + l) % p = (i + 1) % p
  calc
    _ = (i + k + (1 + l)) % p := by rw [Nat.add_assoc, Nat.mod_add_mod]
    _ = ((i + 1) + (k + l)) % p := by congr 1; omega
    _ = _ := by rw [Nat.add_mod (i + 1), hz, Nat.add_zero, Nat.mod_mod]

private structure HoleShape {D : Type} (M : AMap D) (p : ℕ) : Prop where
  valid : M.Valid
  simple : M.Simple
  perimeter : M.perim = p

private theorem HoleShape.reroot {D : Type} [Finite D] {M : AMap D} {p : ℕ}
    (h : HoleShape M p) (k : ℕ) : HoleShape (M.reroot k) p :=
  ⟨h.valid, reroot_simple M k h.valid.1 h.simple,
    (reroot_perim M k h.valid.1).trans h.perimeter⟩

private theorem HoleShape.ins {D : Type} [Fintype D] [DecidableEq D]
    {M : AMap D} {p : ℕ} (h : HoleShape M p) (h12 : M.t1 ≠ M.t2)
    (hs : ∀ x y, M.IsExt x → M.IsExt y → x ≠ M.t2 → y ≠ M.t2 →
      M.vertex.SameCycle x y → x = y) : HoleShape (ins M) (p - 1) := by
  refine ⟨ins_valid h.valid h12, (ins_simple_iff h12).mpr hs, ?_⟩
  have hp := h.perimeter
  have hi := ins_perim h12
  omega

private theorem ins_glue_shape {D E : Type} [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] {L : AMap D} {R : AMap E}
    {l r : ℕ} (hL : HoleShape L l) (hR : HoleShape R r) :
    HoleShape (ins (glue L R)) (l + r - 1) := by
  refine ⟨ins_valid (glue_valid L R hL.valid hR.valid) (glue_t12 L R),
    (ins_simple_iff (glue_t12 L R)).mpr (glue_simple_cond L R hL.simple hR.simple), ?_⟩
  have h := ins_perim (glue_t12 L R)
  rw [glue_perim, hL.perimeter, hR.perimeter] at h
  omega

private theorem rep_shape {n p : ℕ} (U : SimpleBoundaryTriangulation n p) :
    HoleShape (rep U.1.1) p :=
  ⟨rep_valid _, (rep_simple _).mpr U.1.2.1, (rep_perim _).trans U.1.2.2⟩

private theorem fillStep_shape {D : Type} [Fintype D] [DecidableEq D] {V : AMap D}
    {p : ℕ} (hp : 0 < p) {s : Step} (hv : s.ValidAt p)
    (hV : HoleShape V (s.perimAfter p)) :
    @HoleShape (stepDarts s D) (fillStep p s V) p := by
  cases s with
  | grow k =>
    have h12 := V.t12_of_perim (show 2 ≤ V.perim from by
      have hvp : V.perim = p + 1 := hV.perimeter
      omega)
    have h := hV.ins h12 fun x y hx hy _ _ hc => (V.simple_iff.mp hV.simple) x y hx hy hc
    exact (show HoleShape (ins V) p by simpa [Step.perimAfter] using h).reroot _
  | split k a b x q W =>
    have ha : a < p := hv.1
    cases b
    · have hq : q = a + 1 := hv.2
      have h := ins_glue_shape (rep_shape W) hV
      change HoleShape (ins (glue (rep W.1.1) V)) (q + (p - a) - 1) at h
      rw [show q + (p - a) - 1 = p by omega] at h
      exact h.reroot _
    · have hq : q = p - a := hv.2
      have h := ins_glue_shape hV (rep_shape W)
      change HoleShape (ins (glue V (rep W.1.1))) (a + 1 + q - 1) at h
      rw [show a + 1 + q - 1 = p by omega] at h
      exact h.reroot _

end StepGeometry

section FillerEmbedding

open Equiv Equiv.Perm Proofs.PeelingExplore

private def stepIn (s : Step) (D : Type) (d : D) : stepDarts s D :=
  match s with
  | .grow _ => Sum.inl d
  | .split _ _ true _ _ _ => Sum.inl (Sum.inl d)
  | .split _ _ false _ _ _ => Sum.inl (Sum.inr d)

private theorem stepView_in (s : Step) (D : Type) (d : D) :
    stepView s D (stepIn s D d) = Sum.inl d := by
  cases s with
  | grow => rfl
  | split k a b x q W => cases b <;> rfl

private def fillIn (h : History) (D : Type) : D → h.Darts D :=
  match h with
  | [] => id
  | s :: h => fillIn h (stepDarts s D) ∘ stepIn s D

private theorem dartView_in (h : History) (D : Type) (d : D) :
    dartView h D (fillIn h D d) = Sum.inl d := by
  induction h generalizing D with
  | nil => rfl
  | cons s h ih =>
    change Equiv.sumAssoc D s.Extra (Explored h)
      (Equiv.sumCongr (stepView s D) (Equiv.refl (Explored h))
        (dartView h (stepDarts s D) (fillIn h (stepDarts s D) (stepIn s D d)))) = _
    rw [ih]
    change Equiv.sumAssoc D s.Extra (Explored h) (Sum.inl (stepView s D (stepIn s D d))) = _
    rw [stepView_in]
    rfl

private theorem fillIn_inj (h : History) (D : Type) : Function.Injective (fillIn h D) :=
  fun _ _ he => Sum.inl_injective (by simpa only [dartView_in] using congrArg (dartView h D) he)

private theorem fill_edge_in (h : History) {D : Type} [DecidableEq D] (V : AMap D) (d : D) :
    (h.fill V).edge (fillIn h D d) = fillIn h D (V.edge d) := by
  apply (dartView h D).injective
  rw [dartView_in, dartView_edge, dartView_in]
  rfl

private theorem history_perim_pos {h : History} (hh : h.Follows peelRule) :
    0 < h.perim := by
  cases h with
  | nil => decide
  | cons s h =>
    have hv := hh.2.1
    cases s with
    | grow => simp [History.perim, Step.perimAfter]
    | split k a b x q W =>
      have ha : a < History.perim h := hv.1
      cases b
      · change 0 < History.perim h - a
        omega
      · exact Nat.succ_pos a

private theorem fill_shape (h : History) (hh : h.Follows peelRule)
    {D : Type} [Fintype D] [DecidableEq D] (V : AMap D) (hv : HoleShape V h.perim) :
    HoleShape (h.fill V) 1 := by
  induction h generalizing D with
  | nil => exact hv
  | cons s h ih =>
    rcases hh with ⟨hh, hs, _⟩
    let := stepDecEq s D
    let := stepFintype s D
    have hp := history_perim_pos hh
    exact ih hh (fillStep (History.perim h) s V) (fillStep_shape hp hs hv)

private theorem step_sameCycle (p : ℕ) (s : Step)
    {D : Type} [Fintype D] [DecidableEq D] (V : AMap D) {d e : D} (h : V.vertex.SameCycle d e) :
    (fillStep p s V).vertex.SameCycle (stepIn s D d) (stepIn s D e) := by
  cases s with
  | grow k => exact (ins_vertex_inl d e).mpr h
  | split k a b x q W =>
    cases b
    · apply (ins_vertex_inl _ _).mpr
      exact (glue_vertex_sameCycle (rep W.1.1) V _ _).mpr
        (Or.inl ((sumCongr_sameCycle_inr _ _ _ _).mpr ⟨e, rfl, h⟩))
    · apply (ins_vertex_inl _ _).mpr
      exact (glue_vertex_sameCycle V (rep W.1.1) _ _).mpr
        (Or.inl ((sumCongr_sameCycle_inl _ _ _ _).mpr ⟨e, rfl, h⟩))

private theorem fill_sameCycle (h : History)
    {D : Type} [Fintype D] [DecidableEq D] (V : AMap D) {d e : D} (hv : V.vertex.SameCycle d e) :
    (h.fill V).vertex.SameCycle (fillIn h D d) (fillIn h D e) := by
  induction h generalizing D with
  | nil => exact hv
  | cons s h ih =>
    let := stepDecEq s D
    let := stepFintype s D
    exact ih (fillStep (History.perim h) s V) (step_sameCycle _ s V hv)

private theorem step_inner {p : ℕ} (hp : 0 < p) {s : Step} (hv : s.ValidAt p)
    {D : Type} [Fintype D] [DecidableEq D] {V : AMap D} (hV : HoleShape V (s.perimAfter p))
    {d : D} (hd : ¬ onBoundary V d) :
    ¬ onBoundary (fillStep p s V) (stepIn s D d) ∧
      (fillStep p s V).vertex (stepIn s D d) = stepIn s D (V.vertex d) := by
  have he := (fillStep_shape hp hv hV).valid.1
  cases s with
  | grow k =>
    have hvp : V.perim = p + 1 := hV.perimeter
    have h12 := V.t12_of_perim (by omega)
    exact ⟨(reroot_boundary (ins V) _ he _).not.mpr (ins_inner h12 hd), ins_vertex_inner hd⟩
  | split k a b x q W =>
    cases b
    · let A := rep W.1.1
      have hm := glue_inner_inr A hd
      exact ⟨(reroot_boundary (ins (glue A V)) _ he _).not.mpr (ins_inner (glue_t12 A V) hm),
        (ins_vertex_inner hm).trans (congrArg Sum.inl (glue_vertex_inner_inr A hd))⟩
    · let A := rep W.1.1
      have hm := glue_inner_inl A hd
      exact ⟨(reroot_boundary (ins (glue V A)) _ he _).not.mpr (ins_inner (glue_t12 V A) hm),
        (ins_vertex_inner hm).trans (congrArg Sum.inl (glue_vertex_inner_inl A hd))⟩

private theorem fill_inner (h : History) (hh : h.Follows peelRule)
    {D : Type} [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {d : D} (hd : ¬ onBoundary V d) :
    ¬ onBoundary (h.fill V) (fillIn h D d) ∧
      (h.fill V).vertex (fillIn h D d) = fillIn h D (V.vertex d) := by
  induction h generalizing D with
  | nil => exact ⟨hd, rfl⟩
  | cons s h ih =>
    rcases hh with ⟨hh, hs, _⟩
    let := stepDecEq s D
    let := stepFintype s D
    have hp := history_perim_pos hh
    have ⟨hi, hv⟩ := step_inner hp hs hV hd
    have ⟨hi', hv'⟩ := ih hh (fillStep (History.perim h) s V) (fillStep_shape hp hs hV) hi
    exact ⟨hi', hv'.trans (congrArg (fillIn h (stepDarts s D)) hv)⟩

end FillerEmbedding

section LabelGeometry

open Proofs.PeelingExplore

private theorem rotate_label {h : History} (hh : h.Follows peelRule) {k j a : ℕ}
    (hj : j < h.perim) (ha : ((holeAges h).rotate k)[j]? = some a) :
    (holeAges h)[(j + k) % h.perim]? = some a := by
  have he := ages_length hh
  have hj' : j < ((holeAges h).rotate k).length := by simpa [List.length_rotate, he] using hj
  rw [List.getElem?_eq_getElem hj', List.getElem_rotate] at ha
  have hk : (j + k) % h.perim < (holeAges h).length := by
    conv_rhs => rw [he]
    exact Nat.mod_lt _ (history_perim_pos hh)
  rw [List.getElem?_eq_getElem hk]
  have hidx : (j + k) % (holeAges h).length = (j + k) % h.perim := by rw [he]
  have hm : (j + k) % (holeAges h).length < (holeAges h).length :=
    Nat.mod_lt _ (by rw [he]; exact history_perim_pos hh)
  rw [← getElem_congr (show holeAges h = holeAges h from rfl) hidx hm]
  exact ha

private theorem rotate_port {D : Type} [Fintype D] (P : AMap D)
    {h : History} (hh : h.Follows peelRule) (hp : P.perim = h.perim)
    (he : ∀ d, P.edge (P.edge d) = d) {k j a : ℕ} (hj : j < h.perim)
    (ha : ((holeAges h).rotate k)[j]? = some a)
    {d : D} (hd : P.vertex.SameCycle d (faceDart P (j + 1))) :
    ∃ b, (holeAges h)[b]? = some a ∧
      (P.reroot (h.perim - k % h.perim)).vertex.SameCycle d
        (faceDart (P.reroot (h.perim - k % h.perim)) (b + 1)) := by
  refine ⟨(j + k) % h.perim, rotate_label hh hj ha, ?_⟩
  rw [← hp, faceDart_rotate_back P _ _ he]
  exact hd

private theorem step_age_vertex (h : History) (s : Step) (hh : History.Follows peelRule (s :: h))
    {D : Type} [Fintype D] [DecidableEq D] {V : AMap D}
    (hV : HoleShape V (s.perimAfter h.perim)) {i a : ℕ}
    (ha : (holeAges (s :: h))[i]? = some a) :
    let M := fillStep h.perim s V
    let d := stepIn s D (faceDart V (i + 1))
    (¬ onBoundary M d) ∨ ∃ b, (holeAges h)[b]? = some a ∧
      M.vertex.SameCycle d (faceDart M (b + 1)) := by
  have hi : i < s.perimAfter h.perim := by
    have hi := (List.getElem?_eq_some_iff.mp ha).1
    rw [ages_length hh] at hi
    exact hi
  have ⟨ht, hs, _⟩ := hh
  cases s with
  | grow k =>
    have hvp : V.perim = h.perim + 1 := hV.perimeter
    have h12 := V.t12_of_perim (by have := history_perim_pos ht; omega)
    have hP := hV.ins h12 fun x y hx hy _ _ hc => (V.simple_iff.mp hV.simple) x y hx hy hc
    have hP' : HoleShape (ins V) h.perim := by simpa [Step.perimAfter] using hP
    by_cases hj : i < h.perim
    · right
      have hl : i < ((holeAges h).rotate k).length := by
        simpa [List.length_rotate, ages_length ht] using hj
      simp only [holeAges, List.getElem?_append_left hl] at ha
      exact rotate_port (ins V) ht hP'.perimeter hP'.valid.1 hj ha
        (ins_boundary_port V h12 (i := i + 1) (Nat.succ_pos _) (by omega))
    · left
      change i < h.perim + 1 at hi
      have hlast : i + 1 = V.perim := by omega
      change ¬ onBoundary ((ins V).reroot _) (Sum.inl (faceDart V (i + 1)))
      rw [hlast, faceDart_perim, reroot_boundary (ins V) _ hP'.valid.1]
      exact ins_new_inner V hV.simple h12
  | split k j b x q W =>
    have hj : j < h.perim := hs.1
    cases b
    · right
      let L := rep W.1.1
      have hL := rep_shape W
      have hl : L.perim = j + 1 := hL.perimeter.trans hs.2
      have hp' : (ins (glue L V)).perim = h.perim := by
        have hg := (ins_glue_shape hL hV).perimeter
        have hq : q = j + 1 := hs.2
        change (ins (glue L V)).perim = q + (History.perim h - j) - 1 at hg
        omega
      have he := (ins_glue_shape hL hV).valid.1
      change i < h.perim - j at hi
      have ha' : ((holeAges h).rotate k)[j + i]? = some a := by
        simpa only [holeAges, List.getElem?_drop] using ha
      have hvp : V.perim = h.perim - j := hV.perimeter
      have hc := ins_glue_port_right L V (hvp.symm ▸ hi)
      rw [hl, show j + 1 + i = j + i + 1 by omega] at hc
      exact rotate_port (ins (glue L V)) ht hp' he (show j + i < h.perim by omega) ha' hc
    · right
      let R := rep W.1.1
      have hR := rep_shape W
      have hp' : (ins (glue V R)).perim = h.perim := by
        have hg := (ins_glue_shape hV hR).perimeter
        have hq : q = h.perim - j := hs.2
        change (ins (glue V R)).perim = j + 1 + q - 1 at hg
        omega
      have he := (ins_glue_shape hV hR).valid.1
      change i < j + 1 at hi
      have ha' : ((holeAges h).rotate k)[i]? = some a := by
        simpa only [holeAges, List.getElem?_take_of_lt hi] using ha
      have hvp : V.perim = j + 1 := hV.perimeter
      exact rotate_port (ins (glue V R)) ht hp' he (show i < h.perim by omega) ha'
        (ins_glue_port_left V R (hvp.symm ▸ hi))

end LabelGeometry

section SealingDistance

open Proofs.PeelingExplore

variable {D : Type}

private theorem reach_sameCycle [Finite D] (M : AMap D) (n : ℕ) {d e : D}
    (h : M.vertex.SameCycle d e) :
    d ∈ M.toDartMap.reach n ↔ e ∈ M.toDartMap.reach n := by
  have move (d e : D) (h : M.vertex.SameCycle d e) :
      ∀ n, d ∈ M.toDartMap.reach n → e ∈ M.toDartMap.reach n := by
    intro n
    induction n with
    | zero =>
      rintro ⟨_, ρ, hρ, hd⟩
      exact ⟨Set.mem_univ _, ρ, hρ,
        (perm_sameVertex M _ _).mpr (((perm_sameVertex M _ _).mp hd).trans h)⟩
    | succ n ih =>
      intro hd
      change d ∈ M.toDartMap.reach n ∨ d ∈ M.toDartMap.darts ∧
        ∃ a ∈ M.toDartMap.reach n, M.toDartMap.SameVertex (M.edge a) d at hd
      change e ∈ M.toDartMap.reach n ∨ e ∈ M.toDartMap.darts ∧
        ∃ a ∈ M.toDartMap.reach n, M.toDartMap.SameVertex (M.edge a) e
      rcases hd with hd | ⟨_, a, ha, hv⟩
      · exact Or.inl (ih hd)
      · exact Or.inr ⟨Set.mem_univ _, a, ha,
          (perm_sameVertex M _ _).mpr (((perm_sameVertex M _ _).mp hv).trans h)⟩
  exact ⟨move d e h n, move e d h.symm n⟩

private def HoleFar (h : History) {D : Type} [DecidableEq D] (V : AMap D) (r : ℕ) : Prop :=
  ∀ n < r, ∀ d, onBoundary V d → fillIn h D d ∉ (h.fill V).toDartMap.reach n

private theorem interior_unreachable (h : History) (hh : h.Follows peelRule)
    {D : Type} [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {r : ℕ} (hr : HoleFar h V r) {d : D} (hd : ¬ onBoundary V d) :
    fillIn h D d ∉ (h.fill V).toDartMap.reach r := by
  let M := h.fill V
  let F := Set.range (fillIn h D)
  let I := {e | ∃ d, ¬ onBoundary V d ∧ e = fillIn h D d}
  have hM := (fill_shape h hh V hV).valid
  have hIF : I ⊆ F := by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
  have hE : ∀ a, M.edge a ∈ F → a ∈ F := by
    intro a ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨V.edge b, by rw [← fill_edge_in, hb, hM.1]⟩
  have hclosed : ∀ a ∈ I, M.vertex a ∈ I := by
    rintro a ⟨b, hb, rfl⟩
    exact ⟨V.vertex b, fun h => hb ((boundary_iff_of_sameCycle (sc_step V.vertex b)).mpr h),
      (fill_inner h hh V hV hb).2⟩
  have hV' : ∀ a b, M.toDartMap.SameVertex a b → (a ∈ I ↔ b ∈ I) := by
    intro a b hab
    have hab := (perm_sameVertex M a b).mp hab
    exact ⟨fun ha => closed_sameCycle hclosed ha hab,
      fun hb => closed_sameCycle hclosed hb hab.symm⟩
  have hr' : ∀ a, M.toDartMap.root = some a → a ∉ I := by
    intro a ha
    change some M.root = some a at ha
    obtain rfl := Option.some.inj ha
    rintro ⟨b, hb, he⟩
    exact (fill_inner h hh V hV hb).1 (he ▸ boundary_root M hM.1)
  have hc : ∀ n < r, ∀ a ∈ M.toDartMap.reach n, a ∈ F → a ∈ I := by
    rintro n hn a ha ⟨b, rfl⟩
    exact ⟨b, fun hb => hr n hn b hb ha, rfl⟩
  exact fun ha => reach_avoids_interior M.toDartMap F I hIF hE hV' hr' r hc ha ⟨d, hd, rfl⟩

private theorem far_after_cut (i : ℕ) (h : History) (hi : i ≤ h.length)
    (hh : h.Follows peelRule) {r : ℕ}
    (hprefix : ∀ {D : Type} [Fintype D] [DecidableEq D] (V : AMap D),
      HoleShape V (History.perim (h.drop i)) → HoleFar (h.drop i) V r)
    {D : Type} [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    (d : D) (hd : ¬ onBoundary V d ∨ ∃ j a, (holeAges h)[j]? = some a ∧
      (h.drop i).length < a ∧ V.vertex.SameCycle d (faceDart V (j + 1))) :
    fillIn h D d ∉ (h.fill V).toDartMap.reach r := by
  induction i generalizing h D with
  | zero =>
    rcases hd with hd | ⟨j, a, ha, hla, _⟩
    · exact interior_unreachable h hh V hV (hprefix V hV) hd
    · have hmem : a ∈ holeAges h := List.mem_of_getElem? ha
      exact ((Nat.not_lt_of_ge (ages_le h hmem)) hla).elim
  | succ i ih =>
    cases h with
    | nil => simp at hi
    | cons s h =>
      have hh' := hh.1
      have hs := hh.2.1
      let := stepDecEq s D
      let := stepFintype s D
      let W := fillStep (History.perim h) s V
      have hW : HoleShape W (History.perim h) := fillStep_shape (history_perim_pos hh') hs hV
      have hi' : i ≤ h.length := Nat.le_of_succ_le_succ hi
      have hpre : ∀ {E : Type} [Fintype E] [DecidableEq E] (T : AMap E),
          HoleShape T (History.perim (h.drop i)) → HoleFar (h.drop i) T r := hprefix
      change fillIn h (stepDarts s D) (stepIn s D d) ∉ (History.fill h W).toDartMap.reach r
      rcases hd with hd | ⟨j, a, ha, hla, hd⟩
      · exact ih h hi' hh' hpre W hW _ (Or.inl (step_inner (history_perim_pos hh') hs hV hd).1)
      · have hv := fill_sameCycle h W (step_sameCycle (History.perim h) s V hd)
        rw [reach_sameCycle (History.fill h W) r hv]
        rcases step_age_vertex h s hh hV ha with hin | ⟨b, hb, hcy⟩
        · exact ih h hi' hh' hpre W hW _ (Or.inl hin)
        · exact ih h hi' hh' hpre W hW _ (Or.inr ⟨b, a, hb, hla, hcy⟩)

private theorem reach_mono_nat (X : DartMap D Unit) {n r : ℕ} (hn : n ≤ r) :
    X.reach n ⊆ X.reach r := by
  induction hn with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => Or.inl (ih h)

private theorem follows_drop {h : History} (hh : h.Follows peelRule) (i : ℕ) :
    History.Follows peelRule (h.drop i) := by
  induction i generalizing h with
  | zero => exact hh
  | succ i ih =>
    cases h with
    | nil => trivial
    | cons s h => exact ih hh.1

private theorem sealing_distance (r : ℕ) (h : History) (hh : h.Follows peelRule)
    (hs : History.SealsWith holeAges r h) {D : Type} [Fintype D] [DecidableEq D]
    (V : AMap D) (hV : HoleShape V h.perim) : HoleFar h V r := by
  induction r generalizing h D with
  | zero => intro n hn; omega
  | succ r ih =>
    obtain ⟨i, hi, hseal, hages⟩ := hs
    have hp := follows_drop hh i
    intro n hn d hd hdreach
    apply far_after_cut i h hi hh (fun W hW => ih (h.drop i) hp hseal W hW) V hV d
    · obtain ⟨e, he, hde⟩ := hd
      obtain ⟨j, hj, hj'⟩ := exists_faceDart V he
      let b := if j = 0 then V.perim - 1 else j - 1
      have hb : b < V.perim := by dsimp [b]; split <;> omega
      have hD : faceDart V (b + 1) = e := by
        dsimp [b]
        split
        · rename_i h
          rw [Nat.sub_add_cancel (perim_pos V), faceDart_perim, ← faceDart_zero V, ← h]
          exact hj'
        · rw [Nat.sub_add_cancel (by omega)]
          exact hj'
      have hl := ages_length hh
      have hba : b < (holeAges h).length := by rw [hl, ← hV.perimeter]; exact hb
      refine Or.inr ⟨b, (holeAges h)[b], List.getElem?_eq_getElem hba, ?_, ?_⟩
      · exact hages _ (List.getElem_mem _)
      · rwa [hD]
    · exact reach_mono_nat _ (Nat.le_of_lt_succ hn) hdreach

end SealingDistance

section Matching

open Equiv Equiv.Perm Proofs.SubmapPlanar

variable {C D E F G K : Type}

private theorem hop_of_iterates {f : D → D} {S : Set D} {d e : D} {n : ℕ}
    (hn : f^[n + 1] d = e) (he : e ∈ S) (hm : ∀ j < n, f^[j + 1] d ∉ S) :
    Hop f S d e := by
  induction n generalizing d with
  | zero =>
    have h : f d = e := by simpa only [Nat.zero_add, Function.iterate_one] using hn
    rw [← h] at he ⊢
    exact .hit d he
  | succ n ih =>
    refine .skip (by simpa only [Nat.zero_add, Function.iterate_one] using hm 0 (Nat.succ_pos n)) ?_
    apply ih
    · simpa only [Function.iterate_succ_apply] using hn
    · intro j hj
      simpa only [Function.iterate_succ_apply] using hm (j + 1) (Nat.succ_lt_succ hj)

private theorem hop_firstReturn [Finite D] (f : Perm D) (S : Set D) {d : D} (hd : d ∈ S) :
    Hop f S d (firstReturn f S d) := by
  obtain ⟨k, hk, hS, hm, he⟩ := firstReturn_spec (exists_iterate_succ_mem f hd)
  cases k with
  | zero => omega
  | succ k =>
    rw [he]
    exact hop_of_iterates rfl hS (fun j hj => hm _ (Nat.succ_pos j) (Nat.succ_lt_succ hj))

private theorem hop_embedding (i : C ↪ D) {f : C → C} {g : D → D}
    (hfg : Function.Semiconj i f g) {S : Set C} {T : Set D}
    (hST : ∀ x, i x ∈ T ↔ x ∈ S) (d e : C) :
    Hop g T (i d) (i e) ↔ Hop f S d e := by
  constructor
  · intro h
    obtain ⟨n, hn, hm⟩ := hop_iterates h
    refine hop_of_iterates (n := n) (i.injective ?_) ((hST e).mp (hop_target h)) ?_
    · rwa [hfg.iterate_right (n + 1) d]
    · intro j hj h
      exact hm _ hj (by rw [← hfg.iterate_right (j + 1) d]; exact (hST _).mpr h)
  · intro h
    obtain ⟨n, hn, hm⟩ := hop_iterates h
    refine hop_of_iterates (n := n) ?_ ((hST e).mpr (hop_target h)) ?_
    · rw [← hfg.iterate_right (n + 1) d, hn]
    · intro j hj
      rw [← hfg.iterate_right (j + 1) d, hST]
      exact hm _ hj

private def RotMatch (f : Perm D) (g : Perm E) (i : C ↪ D) (j : C ↪ E) : Prop :=
  ∀ a b, Hop f (Set.range i) (i a) (i b) ↔ Hop g (Set.range j) (j a) (j b)

private theorem rotMatch_refl (f : Perm D) : RotMatch f f (Function.Embedding.refl D)
    (Function.Embedding.refl D) := fun _ _ => Iff.rfl

private theorem hop_sum_inl (f : Perm D) (g : Perm E) (i : C ↪ D) (j : K ↪ E)
    (a b : C) :
    Hop (Perm.sumCongr f g : Perm (D ⊕ E)) (Set.range (i.sumMap j))
        (Sum.inl (i a)) (Sum.inl (i b)) ↔ Hop f (Set.range i) (i a) (i b) := by
  apply hop_embedding Function.Embedding.inl (fun _ => rfl)
  intro x
  constructor
  · rintro ⟨a | b, h⟩
    · exact ⟨a, Sum.inl_injective h⟩
    · cases h
  · rintro ⟨a, rfl⟩
    exact ⟨Sum.inl a, rfl⟩

private theorem hop_sum_inr (f : Perm D) (g : Perm E) (i : C ↪ D) (j : K ↪ E)
    (a b : K) :
    Hop (Perm.sumCongr f g : Perm (D ⊕ E)) (Set.range (i.sumMap j))
        (Sum.inr (j a)) (Sum.inr (j b)) ↔ Hop g (Set.range j) (j a) (j b) := by
  apply hop_embedding Function.Embedding.inr (fun _ => rfl)
  intro x
  constructor
  · rintro ⟨a | b, h⟩
    · cases h
    · exact ⟨b, Sum.inr_injective h⟩
  · rintro ⟨b, rfl⟩
    exact ⟨Sum.inr b, rfl⟩

private theorem no_hop_sum_inl_inr (f : Perm D) (g : Perm E)
    (S : Set (D ⊕ E)) (d : D) (e : E) :
    ¬ Hop (Perm.sumCongr f g : Perm (D ⊕ E)) S (Sum.inl d) (Sum.inr e) := by
  intro h
  obtain ⟨n, hn, _⟩ := hop_iterates h
  have he : Function.Semiconj (Sum.inl : D → D ⊕ E) f (Perm.sumCongr f g) := fun _ => rfl
  rw [← he.iterate_right (n + 1) _] at hn
  cases hn

private theorem no_hop_sum_inr_inl (f : Perm D) (g : Perm E)
    (S : Set (D ⊕ E)) (d : D) (e : E) :
    ¬ Hop (Perm.sumCongr f g : Perm (D ⊕ E)) S (Sum.inr e) (Sum.inl d) := by
  intro h
  obtain ⟨n, hn, _⟩ := hop_iterates h
  have he : Function.Semiconj (Sum.inr : E → D ⊕ E) g (Perm.sumCongr f g) := fun _ => rfl
  rw [← he.iterate_right (n + 1) _] at hn
  cases hn

private theorem rotMatch_sum {f : Perm D} {g : Perm E} {f' : Perm F} {g' : Perm G}
    {i : C ↪ D} {j : C ↪ E} {i' : K ↪ F} {j' : K ↪ G}
    (h : RotMatch f g i j) (h' : RotMatch f' g' i' j') :
    RotMatch (Perm.sumCongr f f') (Perm.sumCongr g g') (i.sumMap i') (j.sumMap j') := by
  rintro (a | a) (b | b)
  · exact (hop_sum_inl f f' i i' a b).trans ((h a b).trans (hop_sum_inl g g' j j' a b).symm)
  · exact iff_of_false (no_hop_sum_inl_inr f f' _ _ _) (no_hop_sum_inl_inr g g' _ _ _)
  · exact iff_of_false (no_hop_sum_inr_inl f f' _ _ _) (no_hop_sum_inr_inl g g' _ _ _)
  · exact (hop_sum_inr f f' i i' a b).trans ((h' a b).trans (hop_sum_inr g g' j j' a b).symm)

private theorem embedding_swap [DecidableEq C] [DecidableEq D] (i : C ↪ D) (a b x : C) :
    swap (i a) (i b) (i x) = i (swap a b x) := by
  by_cases ha : x = a
  · simp [ha]
  by_cases hb : x = b
  · simp [hb]
  rw [swap_apply_of_ne_of_ne (fun h => ha (i.injective h)) (fun h => hb (i.injective h)),
    swap_apply_of_ne_of_ne ha hb]

private theorem rotMatch_swap [DecidableEq D] [DecidableEq E] {f : Perm D} {g : Perm E}
    {i : C ↪ D} {j : C ↪ E} (h : RotMatch f g i j) (a b : C) :
    RotMatch (swap (i a) (i b) * f) (swap (j a) (j b) * g) i j := by
  let : DecidableEq C := fun x y => decidable_of_iff (i x = i y) i.injective.eq_iff
  intro d e
  have hi := hop_swap_iff (f := f) (d := i d) (e := i (swap a b e))
    (S := Set.range i) (a := i a) (b := i b) ⟨a, rfl⟩ ⟨b, rfl⟩
  have hj := hop_swap_iff (f := g) (d := j d) (e := j (swap a b e))
    (S := Set.range j) (a := j a) (b := j b) ⟨a, rfl⟩ ⟨b, rfl⟩
  rw [embedding_swap, swap_apply_self] at hi hj
  exact hi.trans ((h _ _).trans hj.symm)

end Matching

section Patch

open Equiv Equiv.Perm Proofs.SubmapPlanar

variable {C D E F G K : Type}

private structure PatchMatch (M : AMap D) (N : AMap E) (i : C ↪ D) (j : C ↪ E) : Prop where
  perim : M.perim = N.perim
  trace : ∀ k, ∃ a : C, i a = faceDart M k ∧ j a = faceDart N k
  rot : RotMatch M.vertex N.vertex i j

private theorem PatchMatch.refl (M : AMap D) :
    PatchMatch M M (Function.Embedding.refl D) (Function.Embedding.refl D) :=
  ⟨rfl, fun k => ⟨faceDart M k, rfl, rfl⟩, rotMatch_refl M.vertex⟩

private theorem PatchMatch.reroot {M : AMap D} {N : AMap E} {i : C ↪ D} {j : C ↪ E}
    (h : PatchMatch M N i j) (k : ℕ) (hM : ∀ d, M.edge (M.edge d) = d)
    (hN : ∀ d, N.edge (N.edge d) = d) : PatchMatch (M.reroot k) (N.reroot k) i j where
  perim := by rw [reroot_perim M k hM, reroot_perim N k hN, h.perim]
  trace x := by rw [reroot_faceDart M k x hM, reroot_faceDart N k x hN]; exact h.trace _
  rot := h.rot

private theorem PatchMatch.glueMaps [Fintype D] [Fintype E] [Fintype F] [Fintype G]
    [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq G]
    {M : AMap D} {N : AMap E} {P : AMap F} {Q : AMap G} {i : C ↪ D} {j : C ↪ E}
    {i' : K ↪ F} {j' : K ↪ G} (h : PatchMatch M N i j) (h' : PatchMatch P Q i' j') :
    PatchMatch (glue M P) (glue N Q) (i.sumMap i') (j.sumMap j') where
  perim := by rw [glue_perim, glue_perim, h.perim, h'.perim]
  trace k := by
    have hp : (glue M P).perim = (glue N Q).perim := by
      rw [glue_perim, glue_perim, h.perim, h'.perim]
    let l := k % (glue M P).perim
    have hml : faceDart (glue M P) l = faceDart (glue M P) k :=
      (faceDart_eq_iff_mod _ _ _).mpr (Nat.mod_mod _ _)
    have hnl : faceDart (glue N Q) l = faceDart (glue N Q) k :=
      (faceDart_eq_iff_mod _ _ _).mpr (by simpa only [← hp] using Nat.mod_mod k (glue M P).perim)
    rw [← hml, ← hnl]
    by_cases hm : l < M.perim
    · rw [glue_faceDart_left M P hm, glue_faceDart_left N Q (h.perim ▸ hm)]
      obtain ⟨a, ha, hb⟩ := h.trace l
      exact ⟨Sum.inl a, congrArg Sum.inl ha, congrArg Sum.inl hb⟩
    · have hlt : l < M.perim + P.perim := by
        rw [← glue_perim]
        exact Nat.mod_lt _ (perim_pos _)
      let x := l - M.perim
      have hx : x < P.perim := by dsimp [x]; omega
      have hl : l = M.perim + x := by dsimp [x]; omega
      rw [hl, glue_faceDart_right M P hx, h.perim, glue_faceDart_right N Q (h'.perim ▸ hx)]
      obtain ⟨a, ha, hb⟩ := h'.trace (x + 1)
      exact ⟨Sum.inr a, congrArg Sum.inr ha, congrArg Sum.inr hb⟩
  rot := by
    obtain ⟨a, ha, hb⟩ := h.trace 0
    obtain ⟨b, hc, hd⟩ := h'.trace 1
    have hh := rotMatch_swap (rotMatch_sum h.rot h'.rot) (Sum.inl a) (Sum.inr b)
    change i a = M.t2 at ha
    change j a = N.t2 at hb
    change i' b = P.face P.t2 at hc
    change j' b = Q.face Q.t2 at hd
    simpa only [glue, glueG2_def, Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr,
      ha, hb, hc, hd] using hh

private theorem PatchMatch.insertEdge [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    {M : AMap D} {N : AMap E} {i : C ↪ D} {j : C ↪ E}
    (h : PatchMatch M N i j) (hM : M.t1 ≠ M.t2) (hN : N.t1 ≠ N.t2) :
    PatchMatch (ins M) (ins N) (i.sumMap (Function.Embedding.refl Bool))
      (j.sumMap (Function.Embedding.refl Bool)) where
  perim := by have hm := ins_perim hM; have hn := ins_perim hN; have := h.perim; omega
  trace k := by
    have hm := ins_perim hM
    have hn := ins_perim hN
    have hp := h.perim
    have he : (ins M).perim = (ins N).perim := by omega
    let l := k % (ins M).perim
    have hml : faceDart (ins M) l = faceDart (ins M) k :=
      (faceDart_eq_iff_mod _ _ _).mpr (Nat.mod_mod _ _)
    have hnl : faceDart (ins N) l = faceDart (ins N) k :=
      (faceDart_eq_iff_mod _ _ _).mpr (by simpa only [← he] using Nat.mod_mod k (ins M).perim)
    rw [← hml, ← hnl]
    by_cases hl : l = 0
    · rw [hl]
      exact ⟨Sum.inr false, rfl, rfl⟩
    · have hlt : l < (ins M).perim := Nat.mod_lt _ (perim_pos _)
      rw [ins_faceDart_of_pos M (Nat.pos_of_ne_zero hl) (by omega),
        ins_faceDart_of_pos N (Nat.pos_of_ne_zero hl) (by omega)]
      obtain ⟨a, ha, hb⟩ := h.trace l
      exact ⟨Sum.inl a, congrArg Sum.inl ha, congrArg Sum.inl hb⟩
  rot := by
    classical
    let i' := i.sumMap (Function.Embedding.refl Bool)
    let j' := j.sumMap (Function.Embedding.refl Bool)
    obtain ⟨a, ha, hb⟩ := h.trace (M.perim - 1)
    rw [faceDart_pred] at ha
    rw [h.perim, faceDart_pred] at hb
    obtain ⟨b, hc, hd⟩ := h.trace 1
    change i b = M.face M.t2 at hc
    change j b = N.face N.t2 at hd
    let x := swap (Sum.inr false) (Sum.inl a) (Sum.inl b)
    have hix : i' x = insX M := by
      rw [← embedding_swap, insX_eq]
      change swap (Sum.inr false) (Sum.inl (i a)) (Sum.inl (i b)) = _
      rw [ha, hc]
    have hjx : j' x = insX N := by
      rw [← embedding_swap, insX_eq]
      change swap (Sum.inr false) (Sum.inl (j a)) (Sum.inl (j b)) = _
      rw [hb, hd]
    have h0 := rotMatch_swap (rotMatch_sum h.rot (rotMatch_refl (1 : Perm Bool)))
      (Sum.inr false) (Sum.inl a)
    have h0' : RotMatch (ins0 M) (ins0 N) i' j' := by
      simpa only [ins0, Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr,
        Function.Embedding.refl_apply, ha, hb] using h0
    have h1 := rotMatch_swap h0' (Sum.inr true) x
    change RotMatch (swap (Sum.inr true) (i' x) * ins0 M)
      (swap (Sum.inr true) (j' x) * ins0 N) i' j' at h1
    rw [hix, hjx] at h1
    exact h1

private def boundaryEmbed [Fintype D] (M : AMap D) {p : ℕ} (h : M.perim = p) : Fin p ↪ D :=
  ⟨fun i => faceDart M i, fun a b he =>
    Fin.ext (faceDart_inj M (h.symm ▸ a.isLt) (h.symm ▸ b.isLt) he)⟩

private theorem hop_boundary_iff [Fintype D] (M : AMap D) {p : ℕ} (hp : M.perim = p)
    (hs : M.Simple) (a b : Fin p) :
    Hop M.vertex (Set.range (boundaryEmbed M hp)) (boundaryEmbed M hp a) (boundaryEmbed M hp b) ↔
      a = b := by
  let i := boundaryEmbed M hp
  have he (a b : Fin p) (h : M.vertex.SameCycle (i a) (i b)) : a = b :=
    i.injective ((M.simple_iff.mp hs) _ _ (faceDart_ext M a) (faceDart_ext M b) h)
  constructor
  · intro h
    obtain ⟨n, hn, _⟩ := hop_iterates h
    exact he a b (hn ▸ sameCycle_iterate M.vertex (i a) (n + 1))
  · rintro rfl
    have h := hop_firstReturn M.vertex (Set.range i) (show i a ∈ Set.range i from ⟨a, rfl⟩)
    obtain ⟨b, hb⟩ := hop_target h
    have hab := sameCycle_firstReturn M.vertex (show i a ∈ Set.range i from ⟨a, rfl⟩)
    rw [← hb] at hab h
    obtain rfl := he a b hab
    exact h

private theorem patch_boundary [Fintype D] [Fintype E] {M : AMap D} {N : AMap E} {p : ℕ}
    (hM : HoleShape M p) (hN : HoleShape N p) :
    PatchMatch M N (boundaryEmbed M hM.perimeter) (boundaryEmbed N hN.perimeter) where
  perim := hM.perimeter.trans hN.perimeter.symm
  trace k := by
    have hp : 0 < p := hM.perimeter ▸ perim_pos M
    refine ⟨⟨k % p, Nat.mod_lt _ hp⟩, ?_, ?_⟩
    · exact (faceDart_eq_iff_mod M _ _).mpr (by rw [hM.perimeter, Nat.mod_mod])
    · exact (faceDart_eq_iff_mod N _ _).mpr (by rw [hN.perimeter, Nat.mod_mod])
  rot a b := (hop_boundary_iff M hM.perimeter hM.simple a b).trans
    (hop_boundary_iff N hN.perimeter hN.simple a b).symm

end Patch

section FillMatching

open Proofs.PeelingExplore

private def stepEmbed (s : Step) {C D : Type} (i : C ↪ D) :
    stepDarts s C ↪ stepDarts s D :=
  match s with
  | .grow _ => i.sumMap (Function.Embedding.refl _)
  | .split _ _ true _ _ _ =>
    (i.sumMap (Function.Embedding.refl _)).sumMap (Function.Embedding.refl _)
  | .split _ _ false _ _ _ =>
    ((Function.Embedding.refl _).sumMap i).sumMap (Function.Embedding.refl _)

private def fillEmbed (h : History) {C D : Type} (i : C ↪ D) : h.Darts C ↪ h.Darts D :=
  match h with
  | [] => i
  | s :: h => fillEmbed h (stepEmbed s i)

private theorem stepEmbed_view (s : Step) {C D : Type} (i : C ↪ D) (d : stepDarts s C) :
    stepView s D (stepEmbed s i d) = Sum.map i id (stepView s C d) := by
  cases s with
  | grow k => cases d <;> rfl
  | split k a b x q W => cases b <;> rcases d with (d | d) | d <;> rfl

private theorem fillEmbed_view (h : History) {C D : Type} (i : C ↪ D) (d : h.Darts C) :
    dartView h D (fillEmbed h i d) = Sum.map i id (dartView h C d) := by
  induction h generalizing C D with
  | nil => rfl
  | cons s h ih =>
    change History.Darts h (stepDarts s C) at d
    let l := fun {A} => Equiv.sumAssoc A s.Extra (Explored h)
    change l ((Equiv.sumCongr (stepView s D) (Equiv.refl _))
      (dartView h (stepDarts s D) (fillEmbed h (stepEmbed s i) d))) =
      Sum.map i id (l ((Equiv.sumCongr (stepView s C) (Equiv.refl _))
        (dartView h (stepDarts s C) d)))
    rw [ih]
    generalize dartView h (stepDarts s C) d = j
    rcases j with j | j
    · change l (Sum.inl (stepView s D (stepEmbed s i j))) =
        Sum.map i id (l (Sum.inl (stepView s C j)))
      rw [stepEmbed_view]
      cases stepView s C j <;> rfl
    · rfl

private theorem step_patch {C D E : Type} [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] {V : AMap D} {W : AMap E}
    {i : C ↪ D} {j : C ↪ E} (h : PatchMatch V W i j) {p : ℕ} (hp : 0 < p)
    {s : Step} (hV : HoleShape V (s.perimAfter p)) (hW : HoleShape W (s.perimAfter p)) :
    PatchMatch (fillStep p s V) (fillStep p s W) (stepEmbed s i) (stepEmbed s j) := by
  cases s with
  | grow k =>
    have hv : V.perim = p + 1 := hV.perimeter
    have hw : W.perim = p + 1 := hW.perimeter
    have hv' := V.t12_of_perim (by omega)
    have hw' := W.t12_of_perim (by omega)
    exact (h.insertEdge hv' hw').reroot _ (ins_valid hV.valid hv').1 (ins_valid hW.valid hw').1
  | split k a b x q U =>
    let A := rep U.1.1
    have hA := (rep_shape U).valid
    cases b
    · have h' := (PatchMatch.refl A).glueMaps h
      exact (h'.insertEdge (glue_t12 A V) (glue_t12 A W)).reroot _
        (ins_valid (glue_valid A V hA hV.valid) (glue_t12 A V)).1
        (ins_valid (glue_valid A W hA hW.valid) (glue_t12 A W)).1
    · have h' := h.glueMaps (PatchMatch.refl A)
      exact (h'.insertEdge (glue_t12 V A) (glue_t12 W A)).reroot _
        (ins_valid (glue_valid V A hV.valid hA) (glue_t12 V A)).1
        (ins_valid (glue_valid W A hW.valid hA) (glue_t12 W A)).1

private theorem fill_patch (h : History) (hh : h.Follows peelRule)
    {C D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    {V : AMap D} {W : AMap E} {i : C ↪ D} {j : C ↪ E}
    (hmatch : PatchMatch V W i j) (hV : HoleShape V h.perim) (hW : HoleShape W h.perim) :
    PatchMatch (h.fill V) (h.fill W) (fillEmbed h i) (fillEmbed h j) := by
  induction h generalizing C D E with
  | nil => exact hmatch
  | cons s h ih =>
    rcases hh with ⟨hh, hs, _⟩
    let := stepDecEq s D
    let := stepDecEq s E
    let := stepFintype s D
    let := stepFintype s E
    have hp := history_perim_pos hh
    exact ih hh (step_patch hmatch hp hV hW)
      (fillStep_shape hp hs hV) (fillStep_shape hp hs hW)

end FillMatching

section Outside

open Equiv Equiv.Perm Proofs.SubmapPlanar

variable {C D E : Type}

private noncomputable def portPerm [Finite D] (f : Perm D) (i : C ↪ D) : Perm C :=
  let e := Equiv.ofInjective i i.injective
  e.trans ((frPerm f (Set.range i)).trans e.symm)

private theorem portPerm_apply [Finite D] (f : Perm D) (i : C ↪ D) (a : C) :
    i (portPerm f i a) = firstReturn f (Set.range i) (i a) := by
  dsimp only [portPerm, Equiv.trans_apply]
  rw [apply_ofInjective_symm (f := i) i.injective, frPerm_apply]
  rfl

private theorem matching_portPerm [Finite D] [Finite E] {f : Perm D} {g : Perm E}
    {i : C ↪ D} {j : C ↪ E} (h : RotMatch f g i j) :
    portPerm f i = portPerm g j := by
  ext a
  apply j.injective
  have ha := hop_firstReturn f (Set.range i) (show i a ∈ Set.range i from ⟨a, rfl⟩)
  rw [← portPerm_apply] at ha
  exact (firstReturn_of_hop ((h _ _).mp ha)).symm.trans (portPerm_apply g j a).symm

private theorem firstReturn_image [Finite D] (f : Perm D) (i : C ↪ D)
    [Finite C] {S : Set C} {a : C} (ha : a ∈ S) :
    firstReturn f (i '' S) (i a) = i (firstReturn (portPerm f i) S a) := by
  have hs : ∀ a, i a ∈ i '' S ↔ a ∈ S := by
    intro b
    constructor
    · rintro ⟨c, hc, he⟩
      exact i.injective he ▸ hc
    · exact fun hb => ⟨b, hb, rfl⟩
  have hv : Function.Semiconj i (portPerm f i) (firstReturn f (Set.range i)) := portPerm_apply f i
  have hh := (hop_embedding i hv hs _ _).mpr (hop_firstReturn (portPerm f i) S ha)
  have he := firstReturn_of_hop hh
  have hsub : i '' S ⊆ Set.range i := by rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
  obtain ⟨k, hk⟩ := exists_iterate_succ_mem f (S := {i a}) (by rfl)
  rwa [firstReturn_firstReturn hsub ⟨k + 1, Nat.succ_pos _, hk⟩ ((hs _).mpr ha)] at he

private def outsideDart (h : History) (D : Type) (a : Explored h) : h.Darts D :=
  (dartView h D).symm (Sum.inr a)

private theorem outside_view (h : History) (D : Type) (a : Explored h) :
    dartView h D (outsideDart h D a) = Sum.inr a := Equiv.apply_symm_apply _ _

private theorem outside_inj (h : History) (D : Type) : Function.Injective (outsideDart h D) :=
  fun _ _ he => Sum.inr_injective (by simpa only [outside_view] using congrArg (dartView h D) he)

private theorem outside_or_filling (h : History) (D : Type) (d : h.Darts D) :
    d ∈ Set.range (outsideDart h D) ∨ d ∈ Set.range (fillIn h D) := by
  cases hd : dartView h D d with
  | inl a => exact Or.inr ⟨a, (dartView h D).injective ((dartView_in h D a).trans hd.symm)⟩
  | inr a => exact Or.inl ⟨a, (dartView h D).injective ((outside_view h D a).trans hd.symm)⟩

private theorem outside_edge (h : History) [DecidableEq D] (V : AMap D) (a : Explored h) :
    (h.fill V).edge (outsideDart h D a) = outsideDart h D (exploredEdge h a) := by
  apply (dartView h D).injective
  rw [outside_view, dartView_edge, outside_view]
  rfl

private theorem outside_embed (h : History) (i : C ↪ D) (a : Explored h) :
    fillEmbed h i (outsideDart h C a) = outsideDart h D a := by
  apply (dartView h D).injective
  rw [outside_view, fillEmbed_view, outside_view]
  rfl

private theorem outside_image (h : History) (i : C ↪ D) :
    fillEmbed h i '' Set.range (outsideDart h C) = Set.range (outsideDart h D) := by
  ext d
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (outside_embed h i a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨outsideDart h C a, ⟨a, rfl⟩, outside_embed h i a⟩

private theorem reach_outside (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {r : ℕ} (hr : HoleFar h V r) (n : ℕ) (hn : n < r) :
    (h.fill V).toDartMap.reach n ⊆ Set.range (outsideDart h D) := by
  intro d hd
  rcases outside_or_filling h D d with ho | ⟨a, rfl⟩
  · exact ho
  · by_cases hb : onBoundary V a
    · exact (hr n hn a hb hd).elim
    · have hsmall : HoleFar h V n := fun m hm => hr m (hm.trans hn)
      exact (interior_unreachable h hh V hV hsmall hb hd).elim

private theorem outside_rotation [DecidableEq C] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] (h : History) (V : AMap D) (W : AMap E)
    {i : C ↪ D} {j : C ↪ E}
    (hm : RotMatch (h.fill V).vertex (h.fill W).vertex (fillEmbed h i) (fillEmbed h j))
    (a : Explored h) :
    ∃ b : Explored h,
      firstReturn (h.fill V).vertex (Set.range (outsideDart h D)) (outsideDart h D a) =
        outsideDart h D b ∧
      firstReturn (h.fill W).vertex (Set.range (outsideDart h E)) (outsideDart h E a) =
        outsideDart h E b := by
  let S := Set.range (outsideDart h C)
  let d := outsideDart h C a
  have hd : d ∈ S := ⟨a, rfl⟩
  let f := (h.fill V).vertex
  let g := (h.fill W).vertex
  have he := matching_portPerm hm
  let j' := fillEmbed h j
  have hc := firstReturn_image f (fillEmbed h i) hd
  have hc' := firstReturn_image g j' hd
  rw [← he] at hc'
  obtain ⟨b, hb⟩ := firstReturn_mem (portPerm f (fillEmbed h i)) hd
  have hb' : (outsideDart h C b) = firstReturn (portPerm f (fillEmbed h i)) S d := hb
  rw [← hb', show j' = fillEmbed h j from rfl, outside_image, outside_embed, outside_embed] at hc'
  rw [← hb', outside_image, outside_embed, outside_embed] at hc
  exact ⟨b, hc, hc'⟩

end Outside

section BallComparison

open Proofs.SubmapPlanar

variable {D E : Type}

private theorem map_closed (M : AMap D) (hm : M.Valid) : M.toDartMap.IsClosed :=
  ⟨fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _, fun d _ => hm.1 d,
    fun _ _ => Set.mem_univ _⟩

private theorem outside_closed (h : History) [Finite (h.Darts D)] [DecidableEq D]
    (V : AMap D) (hm : (h.fill V).Valid)
    (hr : (h.fill V).root ∈ Set.range (outsideDart h D)) :
    ((h.fill V).toDartMap.restrict (Set.range (outsideDart h D)) (some (h.fill V).root)).IsClosed := by
  refine ⟨?_, ?_, fun d _ => hm.1 d, ?_⟩
  · intro ρ hρ
    change some (h.fill V).root = some ρ at hρ
    exact Option.some.inj hρ ▸ hr
  · rintro d ⟨b, rfl⟩
    exact ⟨exploredEdge h b, (outside_edge h V b).symm⟩
  · intro d hd
    exact firstReturn_mem (h.fill V).vertex hd

private theorem fill_outside_ball_iso (h : History) (hh : h.Follows peelRule)
    [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (V : AMap D) (W : AMap E) (hV : HoleShape V h.perim) (hW : HoleShape W h.perim)
    {r : ℕ} (hr : 0 < r) (hfV : HoleFar h V r) (hfW : HoleFar h W r) :
    ((h.fill V).toDartMap.ball r).IsIsomorphic ((h.fill W).toDartMap.ball r) := by
  let A := h.fill V
  let B := h.fill W
  let SA := Set.range (outsideDart h D)
  let SB := Set.range (outsideDart h E)
  let X := A.toDartMap.restrict SA (some A.root)
  let Y := B.toDartMap.restrict SB (some B.root)
  let i := boundaryEmbed V hV.perimeter
  let j := boundaryEmbed W hW.perimeter
  have hm := fill_patch h hh (patch_boundary hV hW) hV hW
  have hreachA := reach_outside h hh V hV hfV
  have hreachB := reach_outside h hh W hW hfW
  have ha : A.root ∈ SA :=
    hreachA 0 hr ⟨Set.mem_univ _, A.root, rfl, 0, rfl⟩
  have hb : B.root ∈ SB :=
    hreachB 0 hr ⟨Set.mem_univ _, B.root, rfl, 0, rfl⟩
  have hvA := (fill_shape h hh V hV).valid
  have hvB := (fill_shape h hh W hW).valid
  have hEA : Set.MapsTo A.edge SA SA := by
    rintro d ⟨a, rfl⟩
    exact ⟨exploredEdge h a, (outside_edge h V a).symm⟩
  have hEB : Set.MapsTo B.edge SB SB := by
    rintro d ⟨a, rfl⟩
    exact ⟨exploredEdge h a, (outside_edge h W a).symm⟩
  let f : h.Darts D → h.Darts E := fun d =>
    match dartView h D d with
    | .inl _ => B.root
    | .inr a => outsideDart h E a
  have hf (a : Explored h) : f (outsideDart h D a) = outsideDart h E a := by
    simp [f, outside_view]
  have hXY : X.IsIsomorphic Y := by
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a, (hf a).symm⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      rw [hf, hf] at hab
      rw [outside_inj h E hab]
    · rintro _ ⟨a, rfl⟩
      exact ⟨outsideDart h D a, ⟨a, rfl⟩, hf a⟩
    · have hAt : A.t2 ∈ SA := hEA ha
      obtain ⟨a, ha'⟩ := hAt
      obtain ⟨t, htA, htB⟩ := hm.trace 0
      have ht : t = outsideDart h (Fin h.perim) a := by
        apply (fillEmbed h i).injective
        rw [outside_embed]
        exact htA.trans ha'.symm
      have hb' : outsideDart h E a = B.t2 := by
        rw [ht, outside_embed] at htB
        exact htB
      have hAroot : A.root = outsideDart h D (exploredEdge h a) := by
        rw [← outside_edge h V a, ha']
        exact (hvA.1 _).symm
      have hBroot : B.root = outsideDart h E (exploredEdge h a) := by
        rw [← outside_edge h W a, hb']
        exact (hvB.1 _).symm
      change some (f A.root) = some B.root
      rw [hAroot, hBroot, hf]
    · rintro _ ⟨a, rfl⟩
      obtain ⟨b, hA, hB⟩ := outside_rotation h V W hm.rot a
      refine ⟨?_, ?_, rfl⟩
      · change f (A.edge (outsideDart h D a)) = B.edge (f (outsideDart h D a))
        rw [outside_edge h V a, hf, hf, outside_edge h W a]
      · change f (firstReturn A.vertex SA (outsideDart h D a)) =
          firstReturn B.vertex SB (f (outsideDart h D a))
        rw [hA, hf, hf, hB]
  let : Nonempty (h.Darts D) := ⟨A.root⟩
  have hclosed := outside_closed h V hvA ha
  exact ((restrict_ball A SA hEA hvA.1 hreachA).symm (hclosed.ball r)).trans
    ((hXY.ball hclosed r).trans (restrict_ball B SB hEB hvB.1 hreachB))

private theorem aiso_ball {M : AMap D} {N : AMap E} (hm : M.Valid) (h : AIso M N) (r : ℕ) :
    (M.toDartMap.ball r).IsIsomorphic (N.toDartMap.ball r) := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hiso : M.toDartMap.IsIsomorphic N.toDartMap :=
    ⟨e, e.bijective.bijOn_univ, congrArg some hr, fun d _ => ⟨he d, hv d, rfl⟩⟩
  exact hiso.ball (map_closed M hm) r

private theorem fill_of_explore_eq {h : History} {n : ℕ} (U : SimpleBoundaryTriangulation n 1)
    (hu : explore peelRule h.length U = h) :
    ∃ (k : ℕ) (W : SimpleBoundaryTriangulation k h.perim), AIso (rep U.1.1) (h.fill (rep W.1.1)) := by
  have hi := aiso_rep_fill (rule := peelRule) h.length U
  change (exploreState peelRule U h.length).1 = h at hu
  change AIso (rep U.1.1) ((exploreState peelRule U h.length).1.fill
    (rep (exploreState peelRule U h.length).2.2.1.1)) at hi
  generalize exploreState peelRule U h.length = st at hu hi
  obtain ⟨h', n', W⟩ := st
  change h' = h at hu
  subst h'
  exact ⟨n', W, hi⟩

private theorem ball_zero_iso (M : AMap D) (N : AMap E) :
    (M.toDartMap.ball 0).IsIsomorphic (N.toDartMap.ball 0) := by
  have empty (X : DartMap D Unit) : (X.ball 0).darts = ∅ := by
    ext d
    exact ⟨fun h => by obtain ⟨_, n, hn, _⟩ := h; omega, False.elim⟩
  have empty' : (N.toDartMap.ball 0).darts = ∅ := by
    ext d
    exact ⟨fun h => by obtain ⟨_, n, hn, _⟩ := h; omega, False.elim⟩
  refine ⟨fun _ => N.root, ?_, rfl, ?_⟩
  · rw [empty, empty']
    exact Set.bijOn_empty _
  · rw [empty]
    exact fun _ h => h.elim

end BallComparison

/-- All completions of a history sealing radius `r` have isomorphic radius-`r` balls. -/
theorem ball_isIsomorphic_of_sealsWith {r : ℕ} {h : History}
    (hs : History.SealsWith holeAges r h) {j j' : ℕ}
    (U : SimpleBoundaryTriangulation j 1) (U' : SimpleBoundaryTriangulation j' 1)
    (hU : explore peelRule h.length U = h) (hU' : explore peelRule h.length U' = h) :
    ((rep U.1.1).toDartMap.ball r).IsIsomorphic ((rep U'.1.1).toDartMap.ball r) := by
  by_cases hr : r = 0
  · subst r
    exact ball_zero_iso _ _
  have hh : h.Follows peelRule := hU ▸ follows_explore h.length U
  obtain ⟨_, V, hV⟩ := fill_of_explore_eq U hU
  obtain ⟨_, W, hW⟩ := fill_of_explore_eq U' hU'
  have hv := rep_shape V
  have hw := rep_shape W
  exact (aiso_ball (rep_valid _) hV r).trans
    ((fill_outside_ball_iso h hh _ _ hv hw (Nat.pos_of_ne_zero hr)
      (sealing_distance r h hh hs _ hv) (sealing_distance r h hh hs _ hw)).trans
        (aiso_ball (fill_shape h hh _ hw).valid hW.symm r))

section ShellGeometry

open Equiv Equiv.Perm Proofs.SubmapPlanar Proofs.PeelingExplore

variable {D E : Type}

private theorem rootDist_le_iff_reach (X : DartMap D Unit) (d : D) (n : ℕ) :
    X.rootDist d ≤ n ↔ d ∈ X.reach n := by
  constructor
  · intro hn
    by_contra hd
    have hl : (↑(n + 1) : ℕ∞) ≤ X.rootDist d := by
      refine le_iInf fun k => le_iInf fun hk => ?_
      exact ENat.natCast_le_natCast.mpr (by
        by_contra! h
        exact hd (reach_mono_nat X (by omega) hk))
    exact (not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))) (hl.trans hn)
  · intro hd
    exact (iInf_le _ n).trans (iInf_le _ hd)

private theorem rootDist_ge_of_not_reach (X : DartMap D Unit) (d : D) (n : ℕ)
    (h : ∀ k < n, d ∉ X.reach k) : (n : ℕ∞) ≤ X.rootDist d := by
  refine le_iInf fun k => le_iInf fun hk => ENat.natCast_le_natCast.mpr ?_
  exact Nat.le_of_not_gt fun hkn => h k hkn hk

private theorem rootDist_eq_of_reach (X : DartMap D Unit) {d : D} {n : ℕ}
    (h : d ∈ X.reach n) (hl : ∀ k < n, d ∉ X.reach k) : X.rootDist d = n :=
  le_antisymm ((rootDist_le_iff_reach X d n).mpr h) (rootDist_ge_of_not_reach X d n hl)

private theorem aiso_reach_iff {M : AMap D} {N : AMap E} (e : D ≃ E)
    (he : ∀ d, e (M.edge d) = N.edge (e d))
    (hv : ∀ d, e (M.vertex d) = N.vertex (e d)) (hr : e M.root = N.root)
    (n : ℕ) (d : D) : e d ∈ N.toDartMap.reach n ↔ d ∈ M.toDartMap.reach n := by
  have move (d d' : D) :
      N.toDartMap.SameVertex (e d) (e d') ↔ M.toDartMap.SameVertex d d' := by
    have hi (k : ℕ) :
        e (M.toDartMap.vertex^[k] d) = N.toDartMap.vertex^[k] (e d) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        exact hv _
    simp only [DartMap.SameVertex, ← hi, e.apply_eq_iff_eq]
  induction n generalizing d with
  | zero =>
    simp only [mem_reach_zero, AMap.toDartMap, Set.mem_univ, true_and, Option.some.injEq,
      exists_eq_left', ← hr]
    exact move _ _
  | succ n ih =>
    rw [mem_reach_succ, mem_reach_succ]
    simp only [ih d]
    constructor
    · rintro (hd | ⟨_, a, ha, hs⟩)
      · exact Or.inl hd
      · obtain ⟨b, rfl⟩ := e.surjective a
        exact Or.inr ⟨Set.mem_univ _, b, (ih b).mp ha, (move _ _).mp ((he b).symm ▸ hs)⟩
    · rintro (hd | ⟨_, b, hb, hs⟩)
      · exact Or.inl hd
      · refine Or.inr ⟨Set.mem_univ _, e b, (ih b).mpr hb, ?_⟩
        change N.toDartMap.SameVertex (N.edge (e b)) (e d)
        rw [← he]
        exact (move _ _).mpr hs

private theorem aiso_rootDist {M : AMap D} {N : AMap E} (e : D ≃ E)
    (he : ∀ d, e (M.edge d) = N.edge (e d))
    (hv : ∀ d, e (M.vertex d) = N.vertex (e d)) (hr : e M.root = N.root)
    (d : D) : N.toDartMap.rootDist (e d) = M.toDartMap.rootDist d := by
  unfold DartMap.rootDist
  congr 1
  funext n
  exact iInf_congr_Prop (aiso_reach_iff e he hv hr n d) fun _ => rfl

private theorem aiso_shellConnected {M : AMap D} {N : AMap E} (h : AIso M N)
    {r R : ℕ} (hN : N.toDartMap.ShellConnected r R) :
    M.toDartMap.ShellConnected r R := by
  obtain ⟨e, he, hv, hr⟩ := h
  have step (d d' : D) :
      N.toDartMap.ShellStep r R (e d) (e d') ↔ M.toDartMap.ShellStep r R d d' := by
    simp only [DartMap.ShellStep, aiso_rootDist e he hv hr]
    simp only [AMap.toDartMap, Set.mem_univ,
      true_and, ← he, ← hv, e.apply_eq_iff_eq]
  have send {d d' : D}
      (p : Relation.ReflTransGen (M.toDartMap.ShellStep r R) d d') :
      Relation.ReflTransGen (N.toDartMap.ShellStep r R) (e d) (e d') :=
    p.lift e fun _ _ hp => (step _ _).mpr hp
  have pull {d d' : E}
      (p : Relation.ReflTransGen (N.toDartMap.ShellStep r R) d d') :
      Relation.ReflTransGen (M.toDartMap.ShellStep r R) (e.symm d) (e.symm d') := by
    apply p.lift e.symm
    intro a b hab
    apply (step _ _).mp
    simpa only [e.apply_symm_apply] using hab
  intro x y z w hx hy hz hw px py
  have hdist := aiso_rootDist e he hv hr
  have p := hN (e x) (e y) (e z) (e w) ((hdist x).trans hx) ((hdist y).trans hy)
    ((hdist z).trans hz) ((hdist w).trans hw) (send px) (send py)
  simpa only [e.symm_apply_apply] using pull p

private theorem aiso_reachesDist {M : AMap D} {N : AMap E} (h : AIso M N)
    {R : ℕ} (hN : N.toDartMap.ReachesDist R) :
    M.toDartMap.ReachesDist R := by
  obtain ⟨e, he, hv, hr⟩ := h
  obtain ⟨d, _, hd⟩ := hN
  obtain ⟨a, rfl⟩ := e.surjective d
  exact ⟨a, Set.mem_univ _, (aiso_rootDist e he hv hr a).symm.trans hd⟩

private theorem map_reach_all [Finite D] (M : AMap D) (hm : M.Valid) (d : D) :
    ∃ n, d ∈ M.toDartMap.reach n := by
  apply (rc_iff M.edge M.vertex).mp hm.2.2.1
    (fun d => ∃ n, d ∈ M.toDartMap.reach n) _ M.root _ d
  · rintro x ⟨n, hn⟩
    refine ⟨⟨n + 1, (mem_reach_succ _ _ _).mpr (Or.inr ⟨Set.mem_univ _, x, hn, 0, rfl⟩)⟩,
      ⟨n, ?_⟩⟩
    induction n with
    | zero =>
      obtain ⟨_, ρ, hρ, k, hk⟩ := (mem_reach_zero _ _).mp hn
      exact (mem_reach_zero _ _).mpr ⟨Set.mem_univ _, ρ, hρ, k + 1,
        by rw [Function.iterate_succ_apply', hk]; rfl⟩
    | succ n ih =>
      apply (mem_reach_succ _ _ _).mpr
      rcases (mem_reach_succ _ _ _).mp hn with hn | ⟨_, a, ha, k, hk⟩
      · exact Or.inl (ih hn)
      · exact Or.inr ⟨Set.mem_univ _, a, ha, k + 1,
          by rw [Function.iterate_succ_apply', hk]; rfl⟩
  · exact ⟨0, Set.mem_univ _, M.root, rfl, 0, rfl⟩

private theorem map_dist_of_far [Finite D] (M : AMap D) (hm : M.Valid) {R : ℕ} {d : D}
    (h : ∀ n < R + 1, d ∉ M.toDartMap.reach n) : M.toDartMap.ReachesDist R := by
  obtain ⟨n, hn⟩ := map_reach_all M hm d
  suffices ∀ n (d : D), d ∈ M.toDartMap.reach n → d ∉ M.toDartMap.reach R →
      M.toDartMap.ReachesDist R from this n d hn (h R (Nat.lt_succ_self R))
  intro n
  induction n with
  | zero => exact fun d hd hnd => (hnd (reach_mono_nat _ (Nat.zero_le R) hd)).elim
  | succ n ih =>
    intro d hd hnd
    rcases (mem_reach_succ _ _ _).mp hd with hd | ⟨_, a, ha, hda⟩
    · exact ih d hd hnd
    · by_cases har : a ∈ M.toDartMap.reach R
      · refine ⟨a, Set.mem_univ _, rootDist_eq_of_reach _ har fun k hk hak => hnd ?_⟩
        exact reach_mono_nat _ (Nat.succ_le_of_lt hk)
          ((mem_reach_succ _ _ _).mpr (Or.inr ⟨Set.mem_univ _, a, hak, hda⟩))
      · exact ih a ha har

/-- Walks on darts whose origins satisfy a given predicate. -/
private def VertexStep (M : AMap D) (S : D → Prop) (a b : D) : Prop :=
  S a ∧ S b ∧ (M.edge a = b ∨ M.vertex a = b)

private abbrev VertexWalk (M : AMap D) (S : D → Prop) :=
  Relation.ReflTransGen (VertexStep M S)

private theorem cycle_walk [Finite D] (M : AMap D) {S : D → Prop}
    (hS : ∀ a b, M.vertex.SameCycle a b → S a → S b) {a b : D}
    (ha : S a) (hab : M.vertex.SameCycle a b) : VertexWalk M S a b := by
  obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    have hk : S ((M.vertex ^ k) a) := hS _ _ ((SameCycle.refl _ _).pow_right) ha
    exact ih.tail ⟨hk, hS _ _ (sc_step _ _) hk, Or.inr rfl⟩

private theorem walk_reverse [Finite D] (M : AMap D) (hm : M.Valid) {S : D → Prop}
    (hS : ∀ a b, M.vertex.SameCycle a b → S a → S b)
    {a b : D} (p : VertexWalk M S a b) : VertexWalk M S b a := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, he | hv⟩ := hbc
    · exact ih.head ⟨hc, hb, Or.inl (he ▸ hm.1 b)⟩
    · exact (cycle_walk M hS hc (hv ▸ (sc_step M.vertex b).symm)).trans ih

private def fillingInterior (h : History) [DecidableEq D] (V : AMap D) (a : h.Darts D) : Prop :=
  ∃ d, ¬ onBoundary V d ∧ a = fillIn h D d

private theorem fill_boundary_walk (h : History) [Fintype D] [DecidableEq D]
    (V : AMap D) {S : h.Darts D → Prop}
    (hS : ∀ a b, (h.fill V).vertex.SameCycle a b → S a → S b)
    (hb : ∀ a, onBoundary V a → S (fillIn h D a)) {d : D} (hd : onBoundary V d) :
    VertexWalk (h.fill V) S (fillIn h D V.t2) (fillIn h D d) := by
  have hf (k : ℕ) :
      VertexWalk (h.fill V) S (fillIn h D V.t2) (fillIn h D (faceDart V k)) := by
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      have hv : V.vertex.SameCycle (V.edge (faceDart V k)) (faceDart V (k + 1)) := by
        rw [faceDart_succ, V.face_apply]
        exact sc_step _ _
      have h₁ := hb _ (boundary_of_ext (faceDart_ext V k))
      have h₂ := hb _ ((boundary_iff_of_sameCycle hv).mpr
        (boundary_of_ext (faceDart_ext V (k + 1))))
      exact (ih.tail ⟨h₁, h₂, Or.inl (fill_edge_in h V _)⟩).trans
        (cycle_walk _ hS h₂ (fill_sameCycle h V hv))
  obtain ⟨e, he, hde⟩ := hd
  obtain ⟨k, _, rfl⟩ := exists_faceDart V he
  exact (hf k).trans (cycle_walk _ hS (hb _ (boundary_of_ext he))
    (fill_sameCycle h V hde.symm))

private theorem interior_cycle_iff (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {a b : h.Darts D} (hab : (h.fill V).vertex.SameCycle a b) :
    fillingInterior h V a ↔ fillingInterior h V b := by
  have hc : ∀ a, fillingInterior h V a → fillingInterior h V ((h.fill V).vertex a) := by
    rintro a ⟨d, hd, rfl⟩
    exact ⟨V.vertex d, fun h => hd ((boundary_iff_of_sameCycle (sc_step V.vertex d)).mpr h),
      (fill_inner h hh V hV hd).2⟩
  exact ⟨fun ha => closed_sameCycle hc ha hab, fun hb => closed_sameCycle hc hb hab.symm⟩

private theorem boundary_not_interior (h : History) [DecidableEq D] (V : AMap D)
    {d : D} (hd : onBoundary V d) : ¬ fillingInterior h V (fillIn h D d) := by
  rintro ⟨e, he, hde⟩
  exact he ((fillIn_inj h D hde) ▸ hd)

private theorem root_not_interior (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim) :
    ¬ fillingInterior h V (h.fill V).root := by
  rintro ⟨d, hd, hroot⟩
  exact (fill_inner h hh V hV hd).1
    (hroot ▸ boundary_root _ (fill_shape h hh V hV).valid.1)

private theorem edge_into_interior (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {a : h.Darts D} (ha : ¬ fillingInterior h V a)
    (he : fillingInterior h V ((h.fill V).edge a)) :
    ∃ d, onBoundary V d ∧ a = fillIn h D d := by
  classical
  obtain ⟨d, _, he⟩ := he
  have hd : a = fillIn h D (V.edge d) := by
    rw [← fill_edge_in, ← he, (fill_shape h hh V hV).valid.1]
  exact ⟨V.edge d, by_contra fun hd' => ha ⟨_, hd', hd⟩, hd⟩

/-- Interior excursions only matter after the root has reached the hole. Once it has, the
boundary walk supplies every point at which an excursion can return to the explored part. -/
private theorem explored_walk (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {a : h.Darts D} (ha : ¬ fillingInterior h V a) :
    VertexWalk (h.fill V) (fun d => ¬ fillingInterior h V d) (h.fill V).root a := by
  classical
  let M := h.fill V
  let I := fillingInterior h V
  let P := VertexWalk M (fun d => ¬ I d) M.root
  let b := fillIn h D V.t2
  have hm := (fill_shape h hh V hV).valid
  have hs : ∀ a b, M.vertex.SameCycle a b → ¬ I a → ¬ I b :=
    fun _ _ hab => (interior_cycle_iff h hh V hV hab).not.mp
  have hb (d : D) (hd : onBoundary V d) :
      VertexWalk M (fun d => ¬ I d) b (fillIn h D d) :=
    fill_boundary_walk h V hs (fun _ => boundary_not_interior h V) hd
  have hc : Closed M.edge M.vertex (fun d => P d ∨ I d ∧ P b) := by
    intro x hx
    rcases hx with hp | ⟨hi, hp⟩
    · have hnx : ¬ I x := by
        cases hp with
        | refl => exact root_not_interior h hh V hV
        | tail _ ht => exact ht.2.1
      refine ⟨?_, Or.inl (hp.tail ⟨hnx, hs _ _ (sc_step _ _) hnx, Or.inr rfl⟩)⟩
      by_cases he : I (M.edge x)
      · obtain ⟨d, hd, hxd⟩ := edge_into_interior h hh V hV hnx he
        exact Or.inr ⟨he, hp.trans (hxd.symm ▸ walk_reverse M hm hs (hb d hd))⟩
      · exact Or.inl (hp.tail ⟨hnx, he, Or.inl rfl⟩)
    · refine ⟨?_, Or.inr ⟨(interior_cycle_iff h hh V hV (sc_step _ _)).mp hi, hp⟩⟩
      by_cases he : I (M.edge x)
      · exact Or.inr ⟨he, hp⟩
      · have he' : I (M.edge (M.edge x)) := by
          change I ((h.fill V).edge ((h.fill V).edge x))
          rwa [hm.1]
        obtain ⟨d, hd, hxd⟩ := edge_into_interior h hh V hV he he'
        exact Or.inl (hp.trans (hxd.symm ▸ hb d hd))
  exact ((rc_iff M.edge M.vertex).mp hm.2.2.1 _ hc M.root
    (Or.inl Relation.ReflTransGen.refl) a).resolve_right (fun hi => ha hi.1)

/-- In reconstruction, insertion preserves the vertex count and gluing identifies one vertex.
The intermediate perimeters cancel, leaving one vertex in addition to the peeling cost and
the inner vertices of the final filling. -/
private theorem fill_vertex_count (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim) :
    Nat.card (OrbitClass (h.fill V).vertex) = V.inner + h.cost + 1 := by
  have count (h : History) (hh : h.Follows peelRule) {E : Type} [Fintype E] [DecidableEq E]
      (W : AMap E) (hw : HoleShape W h.perim) :
      Nat.card (OrbitClass (h.fill W).vertex) + h.perim =
        Nat.card (OrbitClass W.vertex) + h.cost + 1 := by
    induction h generalizing E with
    | nil => rfl
    | cons s h ih =>
      let := stepFintype s E
      let := stepDecEq s E
      have hw' := fillStep_shape (history_perim_pos hh.1) hh.2.1 hw
      have hc := ih hh.1 (fillStep (History.perim h) s W) hw'
      have hs : Nat.card (OrbitClass (fillStep (History.perim h) s W).vertex) + s.perimAfter (History.perim h) =
          Nat.card (OrbitClass W.vertex) + s.cost + (History.perim h) := by
        cases s with
        | grow k =>
          change Nat.card (OrbitClass (ins W).vertex) + ((History.perim h) + 1) = _
          rw [ins_card_vertex]
          change _ = Nat.card (OrbitClass W.vertex) + 1 + History.perim h
          omega
        | split k a b x q U =>
          let A := rep U.1.1
          have hA := rep_shape U
          have hAc : Nat.card (OrbitClass A.vertex) = x + q := by
            rw [A.natCard_vertex]
            have ha : A.extV = A.perim := hA.simple
            rw [ha, hA.perimeter, rep_inner, U.2.2]
          have hv := hh.2.1
          cases b
          · change Nat.card (OrbitClass (ins (glue A W)).vertex) + ((History.perim h) - a) =
              Nat.card (OrbitClass W.vertex) + x + (History.perim h)
            rw [ins_card_vertex]
            have hg := glue_card_vertex A W
            change a < (History.perim h) ∧ q = a + 1 at hv
            omega
          · change Nat.card (OrbitClass (ins (glue W A)).vertex) + (a + 1) =
              Nat.card (OrbitClass W.vertex) + x + (History.perim h)
            rw [ins_card_vertex]
            have hg := glue_card_vertex W A
            change a < (History.perim h) ∧ q = (History.perim h) - a at hv
            omega
      change Nat.card (OrbitClass (History.fill h (fillStep (History.perim h) s W)).vertex) + s.perimAfter (History.perim h) =
        Nat.card (OrbitClass W.vertex) + (History.cost h + s.cost) + 1
      omega
  have hc := count h hh V hV
  have hv : V.extV = h.perim := hV.simple.trans hV.perimeter
  rw [V.natCard_vertex, hv] at hc
  omega

private theorem rootDist_cycle [Finite D] (M : AMap D) {a b : D} (h : M.vertex.SameCycle a b) :
    M.toDartMap.rootDist a = M.toDartMap.rootDist b := by
  unfold DartMap.rootDist
  congr 1
  funext n
  exact iInf_congr_Prop (reach_sameCycle M n h) fun _ => rfl

private theorem walk_meets_dist [Finite D] (M : AMap D) {S : D → Prop} (hr : S M.root)
    {d : D} (p : VertexWalk M S M.root d) (n : ℕ) (hn : (n : ℕ∞) ≤ M.toDartMap.rootDist d) :
    ∃ a, S a ∧ M.toDartMap.rootDist a = n := by
  induction p with
  | refl =>
    have hz : M.toDartMap.rootDist M.root = (0 : ℕ) :=
      rootDist_eq_of_reach _ ⟨Set.mem_univ _, M.root, rfl, 0, rfl⟩ (by omega)
    rw [hz, ENat.natCast_le_natCast] at hn
    exact ⟨M.root, hr, by rw [hz, Nat.eq_zero_of_le_zero hn]⟩
  | @tail a b _ hab ih =>
    by_cases ha : (n : ℕ∞) ≤ M.toDartMap.rootDist a
    · exact ih ha
    · obtain ⟨_, hb, he | hv⟩ := hab
      · have hk : ∃ k < n, a ∈ M.toDartMap.reach k := by
          by_contra! h
          exact ha (rootDist_ge_of_not_reach _ _ _ h)
        obtain ⟨k, hkn, hk⟩ := hk
        have hbr : b ∈ M.toDartMap.reach n :=
          reach_mono_nat _ (Nat.succ_le_of_lt hkn)
            ((mem_reach_succ _ _ _).mpr (Or.inr ⟨Set.mem_univ _, a, hk, 0, he⟩))
        exact ⟨b, hb, le_antisymm ((rootDist_le_iff_reach _ _ _).mpr hbr) hn⟩
      · exact (ha ((rootDist_cycle M (hv ▸ sc_step M.vertex a)) ▸ hn)).elim

private abbrev InnerOrbit (V : AMap D) :=
  {v : OrbitClass V.vertex // ∀ d, orb V.vertex d = v → ¬ V.IsExt d}

private noncomputable def fillOrbit (h : History) [Fintype D] [DecidableEq D] (V : AMap D) :
    OrbitClass V.vertex → OrbitClass (h.fill V).vertex :=
  Quotient.map (fillIn h D) (fun _ _ => fill_sameCycle h V)

private theorem innerOrbit_rep (V : AMap D) (v : InnerOrbit V) :
    ∃ d, ¬ onBoundary V d ∧ orb V.vertex d = v.1 := by
  obtain ⟨d, hd⟩ := Quotient.exists_rep v.1
  exact ⟨d, fun ⟨e, he, hde⟩ => v.2 e ((Quotient.sound hde).symm.trans hd) he, hd⟩

private theorem fillOrbit_inner_injective (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim) :
    Function.Injective (fun v : InnerOrbit V => fillOrbit h V v.1) := by
  intro u v huv
  obtain ⟨a, ha, hau⟩ := innerOrbit_rep V u
  obtain ⟨b, _, hbv⟩ := innerOrbit_rep V v
  have he : orb (h.fill V).vertex (fillIn h D a) = orb (h.fill V).vertex (fillIn h D b) := by
    change fillOrbit h V (orb V.vertex a) = fillOrbit h V (orb V.vertex b)
    rwa [hau, hbv]
  have hc : (h.fill V).vertex.SameCycle (fillIn h D a) (fillIn h D b) := Quotient.exact he
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  have commute (k : ℕ) :
      ((h.fill V).vertex ^ k) (fillIn h D a) = fillIn h D ((V.vertex ^ k) a) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      exact (fill_inner h hh V hV
        (fun hb => ha ((boundary_iff_of_sameCycle ((SameCycle.refl _ _).pow_right)).mpr hb))).2
  rw [commute, (fillIn_inj h D).eq_iff] at hn
  apply Subtype.ext
  rw [← hau, ← hbv]
  exact Quotient.sound (hn ▸ (SameCycle.refl V.vertex a).pow_right (n := n))

private theorem explored_dist_bound (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {d : h.Darts D} (hd : ¬ fillingInterior h V d) :
    (h.fill V).toDartMap.rootDist d ≤ h.cost := by
  classical
  let M := h.fill V
  have hm := (fill_shape h hh V hV).valid
  have hex := map_reach_all M hm d
  let n := Nat.find hex
  have hdist : M.toDartMap.rootDist d = n :=
    rootDist_eq_of_reach _ (Nat.find_spec hex) (fun _ hk => Nat.find_min hex hk)
  have hits (k : Fin (n + 1)) :
      ∃ a, ¬ fillingInterior h V a ∧ M.toDartMap.rootDist a = (k.val : ℕ∞) :=
    walk_meets_dist M (root_not_interior h hh V hV) (explored_walk h hh V hV hd) k
      (hdist ▸ ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ k.isLt))
  -- The walk supplies a different vertex at each distance from zero to n. These vertices
  -- and all inner vertices of the filling inject together into the vertices of the full map.
  choose f hf using hits
  let F : Fin (n + 1) ⊕ InnerOrbit V → OrbitClass M.vertex :=
    Sum.elim (fun k => orb M.vertex (f k)) (fun v => fillOrbit h V v.1)
  have disjoint (k : Fin (n + 1)) (v : InnerOrbit V) :
      orb M.vertex (f k) ≠ fillOrbit h V v.1 := by
    obtain ⟨b, hb, hbv⟩ := innerOrbit_rep V v
    intro he
    rw [← hbv] at he
    have hc : M.vertex.SameCycle (f k) (fillIn h D b) := Quotient.exact he
    exact (hf k).1 ((interior_cycle_iff h hh V hV hc).mpr ⟨b, hb, rfl⟩)
  have hF : Function.Injective F := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · have hc : M.vertex.SameCycle (f a) (f b) := Quotient.exact hab
      have he := ((hf a).2.symm.trans (rootDist_cycle M hc)).trans (hf b).2
      exact congrArg Sum.inl (Fin.ext (ENat.natCast_inj.mp he))
    · exact (disjoint a b hab).elim
    · exact (disjoint b a hab.symm).elim
    · exact congrArg Sum.inr (fillOrbit_inner_injective h hh V hV hab)
  have hc := Nat.card_le_card_of_injective F hF
  rw [Nat.card_sum, Nat.card_fin] at hc
  change n + 1 + V.inner ≤ Nat.card (OrbitClass M.vertex) at hc
  have ht := fill_vertex_count h hh V hV
  change M.toDartMap.rootDist d ≤ (h.cost : ℕ∞)
  rw [hdist, ENat.natCast_le_natCast]
  change Nat.card (OrbitClass M.vertex) = V.inner + h.cost + 1 at ht
  omega

private theorem shell_first_boundary (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {S : h.Darts D → Prop} {a b : h.Darts D} (p : VertexWalk (h.fill V) S a b)
    (ha : ¬ fillingInterior h V a) (hb : fillingInterior h V b) :
    ∃ d, onBoundary V d ∧ VertexWalk (h.fill V) S a (fillIn h D d) := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact (ha hb).elim
  | @head a c hac _ ih =>
    by_cases hc : fillingInterior h V c
    · rcases hac.2.2 with he | hv
      · obtain ⟨d, hd, he'⟩ := edge_into_interior h hh V hV ha (he.symm ▸ hc)
        exact ⟨d, hd, he' ▸ Relation.ReflTransGen.refl⟩
      · exact (ha ((interior_cycle_iff h hh V hV (hv ▸ sc_step _ _)).mpr hc)).elim
    · obtain ⟨d, hd, hp⟩ := ih hc
      exact ⟨d, hd, hp.head hac⟩

private theorem fill_shellConnected (h : History) (hh : h.Follows peelRule)
    [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {r R : ℕ} (hr : HoleFar h V r) (hR : h.cost < R) :
    (h.fill V).toDartMap.ShellConnected r R := by
  let M := h.fill V
  let X := M.toDartMap
  let S := fun d => (r : ℕ∞) ≤ X.rootDist d ∧ X.rootDist d ≤ (R : ℕ∞)
  have hs : ∀ a b, M.vertex.SameCycle a b → S a → S b := by
    intro a b hab ha
    have he : X.rootDist a = X.rootDist b := rootDist_cycle M hab
    simpa only [S, he] using ha
  have shellStep (a b : h.Darts D) : X.ShellStep r R a b ↔ VertexStep M S a b := by
    constructor
    · rintro ⟨_, _, ha, ha', hb, hb', he⟩
      exact ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, he⟩
    · rintro ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, he⟩
      exact ⟨Set.mem_univ _, Set.mem_univ _, ha, ha', hb, hb', he⟩
  have hRb : ((h.cost : ℕ) : ℕ∞) < R := ENat.natCast_lt_natCast.mpr hR
  have near (a : h.Darts D) (ha : X.rootDist a = r) : ¬ fillingInterior h V a := by
    rintro ⟨d, hd, rfl⟩
    exact interior_unreachable h hh V hV hr hd
      ((rootDist_le_iff_reach X _ _).mp ha.le)
  have far (a : h.Darts D) (ha : X.rootDist a = R) : fillingInterior h V a := by
    by_contra! hi
    exact (not_le_of_gt hRb) (ha ▸ explored_dist_bound h hh V hV hi)
  have boundary (d : D) (hd : onBoundary V d) : S (fillIn h D d) :=
    ⟨rootDist_ge_of_not_reach X _ r (fun n hn => hr n hn d hd),
      (explored_dist_bound h hh V hV (boundary_not_interior h V hd)).trans hRb.le⟩
  have reverse {a b : h.Darts D} (p : VertexWalk M S a b) : VertexWalk M S b a :=
    walk_reverse M (fill_shape h hh V hV).valid hs p
  intro x y z w hx hy hz hw px py
  obtain ⟨a, ha, pa⟩ := shell_first_boundary h hh V hV
    (px.lift id fun d e he => (shellStep d e).mp he) (near x hx) (far z hz)
  obtain ⟨b, hb, pb⟩ := shell_first_boundary h hh V hV
    (py.lift id fun d e he => (shellStep d e).mp he) (near y hy) (far w hw)
  have path := pa.trans ((reverse (fill_boundary_walk h V hs boundary ha)).trans
    ((fill_boundary_walk h V hs boundary hb).trans (reverse pb)))
  exact path.lift id fun d e he => (shellStep d e).mpr he

/-- A sealed history joins every pair of shell paths that reach beyond the explored part. -/
theorem shellConnected_of_sealsWith {r : ℕ} {h : History} (hs : History.SealsWith holeAges r h)
    {j : ℕ} (U : SimpleBoundaryTriangulation j 1) (hU : explore peelRule h.length U = h)
    {R : ℕ} (hR : History.cost h + h.length < R) :
    (rep U.1.1).toDartMap.ShellConnected r R := by
  have hh : h.Follows peelRule := hU ▸ follows_explore h.length U
  obtain ⟨_, W, hW⟩ := fill_of_explore_eq U hU
  have hV := rep_shape W
  exact aiso_shellConnected hW (fill_shellConnected h hh _ hV
    (sealing_distance r h hh hs _ hV) (by omega))

/-- Sealing radius `R + 1` forces the map to contain a vertex at distance `R`. -/
theorem reachesDist_of_sealsWith {R : ℕ} {h : History} (hs : History.SealsWith holeAges (R + 1) h)
    {j : ℕ} (U : SimpleBoundaryTriangulation j 1) (hU : explore peelRule h.length U = h) :
    (rep U.1.1).toDartMap.ReachesDist R := by
  have hh : h.Follows peelRule := hU ▸ follows_explore h.length U
  obtain ⟨_, W, hW⟩ := fill_of_explore_eq U hU
  let V := rep W.1.1
  have hV := rep_shape W
  exact aiso_reachesDist hW (map_dist_of_far _ (fill_shape h hh V hV).valid
    (fun n hn => sealing_distance (R + 1) h hh hs V hV n hn V.t2
      (boundary_of_ext V.isExt_t2)))

end ShellGeometry

end PercolationLooptrees.Peeling

namespace PercolationLooptrees.Peeling

open BGW.RandomMaps Equiv Equiv.Perm Proofs.PeelingExplore

section ClosureGeometry

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem clcd_not_ext_face (V : AMap D) {d : D} (hd : ¬ V.IsExt d) :
    ¬ V.IsExt (V.face d) :=
  fun h => hd (h.trans (sc_step V.face d).symm)

omit [Fintype D] in
private theorem clcd_ins_face (V : AMap D) {d : D}
    (hd : ¬ V.IsExt d) :
    (ins V).face (Sum.inl d) = Sum.inl (V.face d) := by
  have hf := clcd_not_ext_face V hd
  have hn : V.face d ≠ V.t1 := fun h => hf (h ▸ V.isExt_t1)
  have hn' : V.face d ≠ V.face V.t2 := fun h => hd (V.face.injective h ▸ V.isExt_t2)
  rw [ins_face, mul_apply, psi, mul_apply]
  change swap (Sum.inr true) (insX V)
    (swap (Sum.inr false) (Sum.inl V.t1) (Sum.inl (V.face d))) = _
  have hswap : swap (Sum.inr false) (Sum.inl V.t1) (Sum.inl (V.face d)) =
      (Sum.inl (V.face d) : D ⊕ Bool) :=
    swap_apply_of_ne_of_ne (by simp) (by simpa using hn)
  rw [hswap, insX_eq]
  have hX : (Sum.inl (V.face d) : D ⊕ Bool) ≠
      swap (Sum.inr false) (Sum.inl V.t1) (Sum.inl (V.face V.t2)) := by
    intro h
    apply hn'
    apply Sum.inl_injective (β := Bool)
    rw [← hswap, h, Equiv.swap_apply_self]
  exact swap_apply_of_ne_of_ne (by simp) hX

private theorem clcd_ins_not_ext (V : AMap D) (h12 : V.t1 ≠ V.t2) {d : D}
    (hd : ¬ V.IsExt d) : ¬ (ins V).IsExt (Sum.inl d) := by
  simp [ins_isExt h12, hd]

private theorem clcd_perim_pos {rule : History → ℕ} {h : History} (hh : h.Follows rule) :
    0 < (History.perim h) := by
  cases h with
  | nil => decide
  | cons s h =>
    have hv := hh.2.1
    cases s with
    | grow => simp [History.perim, Step.perimAfter]
    | split k a b x q W =>
      have ha : a < (History.perim h) := hv.1
      cases b
      · change 0 < (History.perim h) - a
        omega
      · exact Nat.succ_pos a

private theorem clcd_step_face {p : ℕ} (hp : 0 < p) {s : Step} (hs : s.ValidAt p)
    (V : AMap D) (hV : HoleShape V (s.perimAfter p)) {d : D} (hd : ¬ V.IsExt d) :
    let M := fillStep p s V
    ¬ M.IsExt (stepIn s D d) ∧ M.face (stepIn s D d) = stepIn s D (V.face d) := by
  have hv := (fillStep_shape hp hs hV).valid.1
  cases s with
  | grow k =>
    have h12 := V.t12_of_perim (by have := hV.perimeter; simp [Step.perimAfter] at this; omega)
    exact ⟨(reroot_ext (ins V) _ hv _).not.mpr (clcd_ins_not_ext V h12 hd),
      clcd_ins_face V hd⟩
  | split k a b x q W =>
    cases b
    · let A := rep W.1.1
      have hn : ¬ (glue A V).IsExt (Sum.inr d) := by
        simp [glue_isExt, hd]
      have hf : (glue A V).face (Sum.inr d) = Sum.inr (V.face d) := by
        rw [glue_face, mul_apply]
        change swap (Sum.inl A.t2) (glueG2 V) (Sum.inr (V.face d)) = _
        apply swap_apply_of_ne_of_ne (by simp)
        rw [glueG2_def]
        exact fun h => hd (V.face.injective (Sum.inr_injective h) ▸ V.isExt_t2)
      exact ⟨(reroot_ext (ins (glue A V)) _ hv _).not.mpr
        (clcd_ins_not_ext _ (glue_t12 A V) hn),
        (clcd_ins_face _ hn).trans (congrArg Sum.inl hf)⟩
    · let A := rep W.1.1
      have hn : ¬ (glue V A).IsExt (Sum.inl d) := by
        simp [glue_isExt, hd]
      have hf : (glue V A).face (Sum.inl d) = Sum.inl (V.face d) := by
        rw [glue_face, mul_apply]
        change swap (Sum.inl V.t2) (glueG2 A) (Sum.inl (V.face d)) = _
        apply swap_apply_of_ne_of_ne _ (by simp [glueG2_def])
        exact fun h => clcd_not_ext_face V hd (Sum.inl_injective h ▸ V.isExt_t2)
      exact ⟨(reroot_ext (ins (glue V A)) _ hv _).not.mpr
        (clcd_ins_not_ext _ (glue_t12 V A) hn),
        (clcd_ins_face _ hn).trans (congrArg Sum.inl hf)⟩

private theorem clcd_fill_face {rule : History → ℕ} (h : History) (hh : h.Follows rule)
    (V : AMap D) (hV : HoleShape V (History.perim h)) {d : D} (hd : ¬ V.IsExt d) :
    ¬ (h.fill V).IsExt (fillIn h D d) ∧
      (h.fill V).face (fillIn h D d) = fillIn h D (V.face d) := by
  induction h generalizing D with
  | nil => exact ⟨hd, rfl⟩
  | cons s h ih =>
    let := stepDecEq s D
    let := stepFintype s D
    have hp := clcd_perim_pos hh.1
    obtain ⟨hn, hf⟩ := clcd_step_face hp hh.2.1 V hV hd
    obtain ⟨hn', hf'⟩ := ih hh.1 (fillStep (History.perim h) s V) (fillStep_shape hp hh.2.1 hV) hn
    exact ⟨hn', hf'.trans (congrArg (fillIn h _) hf)⟩

private instance clcd_explored_finite (h : History) : Finite (Explored h) := by
  induction h with
  | nil => exact inferInstanceAs (Finite Empty)
  | cons s h ih =>
    cases s <;> (change Finite (_ ⊕ Explored h); infer_instance)

private theorem clcd_explored_count {rule : History → ℕ} (h : History) (hh : h.Follows rule) :
    Nat.card (Explored h) + 4 * h.perim ≤ 6 * h.cost + 6 * h.length + 4 := by
  induction h with
  | nil => simp [History.perim, History.cost, Explored]
  | cons s h ih =>
    have hb := ih hh.1
    have hs := hh.2.1
    cases s with
    | grow k =>
      change Nat.card (Bool ⊕ Explored h) + 4 * (History.perim h + 1) ≤
        6 * (History.cost h + 1) + 6 * (h.length + 1) + 4
      rw [Nat.card_sum]
      simp only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      omega
    | split k a b x q W =>
      have he := edgeCount_simpleBoundaryTriangulation W
      have ha : a < History.perim h := hs.1
      cases b
      · have hq : q = a + 1 := hs.2
        change Nat.card ((Fin (2 * W.1.1.1) ⊕ Bool) ⊕ Explored h) +
          4 * (History.perim h - a) ≤ 6 * (History.cost h + x) + 6 * (h.length + 1) + 4
        rw [Nat.card_sum, Nat.card_sum]
        simp only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]
        omega
      · have hq : q = History.perim h - a := hs.2
        change Nat.card ((Fin (2 * W.1.1.1) ⊕ Bool) ⊕ Explored h) +
          4 * (a + 1) ≤ 6 * (History.cost h + x) + 6 * (h.length + 1) + 4
        rw [Nat.card_sum, Nat.card_sum]
        simp only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]
        omega

private def clcdExploredFaces (h : History) (V : AMap D) : Set (h.Darts D) :=
    (fillIn h D '' {d | ¬ V.IsExt d})ᶜ

private theorem clcd_explored_faces_face {rule : History → ℕ} (h : History)
    (hh : h.Follows rule) (V : AMap D) (hV : HoleShape V h.perim) :
    Set.MapsTo (h.fill V).face (clcdExploredFaces h V) (clcdExploredFaces h V) := by
  rintro a ha ⟨d, hd, he⟩
  have hn : ¬ V.IsExt (V.face.symm d) := by
    intro ht
    apply hd
    have hc := sc_step V.face (V.face.symm d)
    rw [V.face.apply_symm_apply] at hc
    exact ht.trans hc
  have hf := (clcd_fill_face h hh V hV hn).2
  rw [V.face.apply_symm_apply] at hf
  exact ha ⟨V.face.symm d, hn, (h.fill V).face.injective (hf.trans he)⟩

omit [Fintype D] in
private theorem clcd_explored_faces_cross (h : History) (V : AMap D)
    (hv : ∀ a, (h.fill V).edge ((h.fill V).edge a) = a)
    {a : h.Darts D} (ha : a ∈ clcdExploredFaces h V)
    (he : (h.fill V).edge a ∉ clcdExploredFaces h V) :
    ∃ d, V.IsExt d ∧ a = fillIn h D d := by
  classical
  obtain ⟨d, _, hd⟩ := Classical.not_not.mp he
  have hda : fillIn h D (V.edge d) = a := by rw [← fill_edge_in, hd, hv]
  exact ⟨V.edge d, by_contra fun hn => ha ⟨_, hn, hda⟩, hda.symm⟩

open scoped ENat in
omit [DecidableEq D] in
private theorem clcd_explored_faces_card {rule : History → ℕ} (h : History)
    (hh : h.Follows rule) (V : AMap D) (hV : HoleShape V h.perim) :
    (clcdExploredFaces h V).encard ≤ (6 * (h.cost + h.length + 2) : ℕ) := by
  have he : clcdExploredFaces h V =
      Set.range (outsideDart h D) ∪ fillIn h D '' {d | V.IsExt d} := by
    ext a
    constructor
    · intro ha
      rcases outside_or_filling h D a with ho | ⟨d, rfl⟩
      · exact Or.inl ho
      · exact Or.inr ⟨d, Classical.byContradiction fun hd => ha ⟨d, hd, rfl⟩, rfl⟩
    · rintro (⟨b, rfl⟩ | ⟨d, hd, rfl⟩) ⟨e, he, hj⟩
      · have hk := congrArg (dartView h D) hj
        simp only [dartView_in, outside_view] at hk
        cases hk
      · exact he ((fillIn_inj h D hj).symm ▸ hd)
  rw [he]
  refine (Set.encard_union_le _ _).trans ?_
  rw [(outside_inj h D).encard_range, (fillIn_inj h D).injOn.encard_image,
    ENat.card_eq_coe_natCard, Set.encard, ENat.card_eq_coe_natCard]
  change ((Nat.card (Explored h) : ℕ∞) + (V.perim : ℕ∞)) ≤ _
  rw [hV.perimeter, ← ENat.natCast_add]
  exact_mod_cast (show Nat.card (Explored h) + h.perim ≤ 6 * (h.cost + h.length + 2) by
    have := clcd_explored_count h hh
    omega)

private theorem clcd_fill_inner {rule : History → ℕ} (h : History) (hh : h.Follows rule)
    {D : Type} [Fintype D] [DecidableEq D] (V : AMap D) (hV : HoleShape V h.perim)
    {d : D} (hd : ¬ onBoundary V d) :
    ¬ onBoundary (h.fill V) (fillIn h D d) ∧
      (h.fill V).vertex (fillIn h D d) = fillIn h D (V.vertex d) := by
  induction h generalizing D with
  | nil => exact ⟨hd, rfl⟩
  | cons s h ih =>
    rcases hh with ⟨hh, hs, _⟩
    let := stepDecEq s D
    let := stepFintype s D
    have hp := clcd_perim_pos hh
    have ⟨hi, hv⟩ := step_inner hp hs hV hd
    have ⟨hi', hv'⟩ := ih hh (fillStep (History.perim h) s V) (fillStep_shape hp hs hV) hi
    exact ⟨hi', hv'.trans (congrArg (fillIn h (stepDarts s D)) hv)⟩

private theorem clcd_interior_cycle_iff {rule : History → ℕ} (h : History) (hh : h.Follows rule)
    (V : AMap D) (hV : HoleShape V h.perim)
    {a b : h.Darts D} (hab : (h.fill V).vertex.SameCycle a b) :
    fillingInterior h V a ↔ fillingInterior h V b := by
  have hc : ∀ a, fillingInterior h V a → fillingInterior h V ((h.fill V).vertex a) := by
    rintro a ⟨d, hd, rfl⟩
    exact ⟨V.vertex d, fun h => hd ((boundary_iff_of_sameCycle (sc_step V.vertex d)).mpr h),
      (clcd_fill_inner h hh V hV hd).2⟩
  exact ⟨fun ha => closed_sameCycle hc ha hab, fun hb => closed_sameCycle hc hb hab.symm⟩


/-- A dart at the vertex born at time `t`, when that step introduced a vertex. -/
private noncomputable def clcdBirthDart (h : History) {D : Type} [DecidableEq D]
    (V : AMap D) (t : ℕ) : Option (h.Darts D) :=
  match h with
  | [] => if t = 0 then some V.root else none
  | s :: h =>
    let _ := stepDecEq s D
    match s with
    | .grow k =>
      if t = h.length + 1 then some (fillIn h (D ⊕ Bool) (Sum.inl V.t2))
      else clcdBirthDart h (fillStep (History.perim h) (.grow k) V) t
    | .split k a b x q W =>
      let _ := stepDecEq (.split k a b x q W) D
      clcdBirthDart h (fillStep (History.perim h) (.split k a b x q W) V) t

private theorem clcd_birth_outside {rule : History → ℕ} (h : History)
    (hh : h.Follows rule) (V : AMap D) (hV : HoleShape V h.perim)
    {t : ℕ} {a : h.Darts D} (ha : clcdBirthDart h V t = some a) :
    ¬ fillingInterior h V a := by
  induction h generalizing D with
  | nil =>
    simp only [clcdBirthDart, History.Darts] at ha
    split at ha
    · obtain rfl := Option.some.inj ha
      exact boundary_not_interior [] V (boundary_root V hV.valid.1)
    · contradiction
  | cons s h ih =>
    let := stepDecEq s D
    let := stepFintype s D
    intro hi
    have hp := clcd_perim_pos hh.1
    have hv := fillStep_shape hp hh.2.1 hV
    have hi' : fillingInterior h (fillStep (History.perim h) s V) a := by
      obtain ⟨d, hd, he⟩ := hi
      exact ⟨stepIn s D d, (step_inner hp hh.2.1 hV hd).1, he⟩
    cases s with
    | grow k =>
      simp only [clcdBirthDart, History.Darts] at ha
      by_cases ht : t = h.length + 1
      · rw [ite_eq_left ht] at ha
        obtain rfl := Option.some.inj ha
        obtain ⟨d, hd, he⟩ := hi
        have hdt : Sum.inl V.t2 = (Sum.inl d : D ⊕ Bool) := fillIn_inj h _ he
        exact hd (Sum.inl_injective hdt ▸ boundary_of_ext V.isExt_t2)
      · rw [ite_eq_right ht] at ha
        exact ih hh.1 _ hv ha hi'
    | split k a b x q W =>
      exact ih hh.1 _ hv ha hi'

private theorem clcd_birth_time_le (h : History) (V : AMap D) {t : ℕ} {a : h.Darts D}
    (ha : clcdBirthDart h V t = some a) : t ≤ h.length := by
  induction h generalizing D with
  | nil =>
    simp only [clcdBirthDart, History.Darts] at ha
    split at ha
    · omega
    · contradiction
  | cons s h ih =>
    let := stepDecEq s D
    let := stepFintype s D
    cases s with
    | grow k =>
      simp only [clcdBirthDart, History.Darts] at ha
      by_cases ht : t = h.length + 1
      · exact ht.le
      · rw [ite_eq_right ht] at ha
        exact Nat.le.step (ih _ ha)
    | split k a b x q W =>
      exact Nat.le.step (ih _ ha)

private theorem clcd_birth_distinct {rule : History → ℕ} (h : History)
    (hh : h.Follows rule) (V : AMap D) (hV : HoleShape V h.perim)
    {t u : ℕ} (htu : t < u) {a b : h.Darts D}
    (ha : clcdBirthDart h V t = some a) (hb : clcdBirthDart h V u = some b) :
    ¬ (h.fill V).vertex.SameCycle a b := by
  induction h generalizing D with
  | nil =>
    have := clcd_birth_time_le [] V hb
    simp at this
    omega
  | cons s h ih =>
    let := stepDecEq s D
    let := stepFintype s D
    have hp := clcd_perim_pos hh.1
    have hs := fillStep_shape hp hh.2.1 hV
    cases s with
    | grow k =>
      have ht : t ≠ h.length + 1 := by
        have := clcd_birth_time_le (.grow k :: h) V hb
        simp only [List.length_cons] at this
        omega
      simp only [clcdBirthDart, History.Darts, ht, ↓reduceIte] at ha
      simp only [clcdBirthDart, History.Darts] at hb
      by_cases hu : u = h.length + 1
      · rw [ite_eq_left hu] at hb
        obtain rfl := Option.some.inj hb
        have h12 := V.t12_of_perim (by
          have hper := hV.perimeter
          change V.perim = History.perim h + 1 at hper
          omega)
        have hi : fillingInterior h (fillStep (History.perim h) (.grow k) V)
            (fillIn h (D ⊕ Bool) (Sum.inl V.t2)) :=
          ⟨_, (reroot_boundary (ins V) _ hs.valid.1 _).not.mpr
            (ins_new_inner V hV.simple h12), rfl⟩
        intro hab
        exact clcd_birth_outside h hh.1 _ hs ha
          ((clcd_interior_cycle_iff h hh.1 _ hs hab).mpr hi)
      · rw [ite_eq_right hu] at hb
        exact ih hh.1 _ hs ha hb
    | split k a b x q W =>
      exact ih hh.1 _ hs ha hb

private theorem clcd_ages_length {rule : History → ℕ} {h : History} (hh : h.Follows rule) :
    (holeAges h).length = h.perim := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    obtain ⟨hh, hv, _⟩ := hh
    have he := ih hh
    cases s with
    | grow k => simp [holeAges, History.perim, Step.perimAfter, List.length_rotate, he]
    | split k a b x q W =>
      have ha : a < History.perim h := hv.1
      cases b
      · simp [holeAges, History.perim, Step.perimAfter, List.length_rotate, he]
      · simp [holeAges, History.perim, Step.perimAfter, List.length_rotate, he, Nat.succ_le_of_lt ha]

private theorem clcd_rotate_label {rule : History → ℕ} {h : History} (hh : h.Follows rule) {k j a : ℕ}
    (hj : j < h.perim) (ha : ((holeAges h).rotate k)[j]? = some a) :
    (holeAges h)[(j + k) % h.perim]? = some a := by
  have he := clcd_ages_length hh
  have hj' : j < ((holeAges h).rotate k).length := by simpa [List.length_rotate, he] using hj
  rw [List.getElem?_eq_getElem hj', List.getElem_rotate] at ha
  have hk : (j + k) % h.perim < (holeAges h).length := by
    conv_rhs => rw [he]
    exact Nat.mod_lt _ (clcd_perim_pos hh)
  rw [List.getElem?_eq_getElem hk]
  have hidx : (j + k) % (holeAges h).length = (j + k) % h.perim := by rw [he]
  have hm : (j + k) % (holeAges h).length < (holeAges h).length :=
    Nat.mod_lt _ (by rw [he]; exact clcd_perim_pos hh)
  rw [← getElem_congr (show holeAges h = holeAges h from rfl) hidx hm]
  exact ha

private theorem clcd_rotate_port {D : Type} {rule : History → ℕ} [Fintype D] (P : AMap D)
    {h : History} (hh : h.Follows rule) (hp : P.perim = h.perim)
    (he : ∀ d, P.edge (P.edge d) = d) {k j a : ℕ} (hj : j < h.perim)
    (ha : ((holeAges h).rotate k)[j]? = some a)
    {d : D} (hd : P.vertex.SameCycle d (faceDart P (j + 1))) :
    ∃ b, (holeAges h)[b]? = some a ∧
      (P.reroot (h.perim - k % h.perim)).vertex.SameCycle d
        (faceDart (P.reroot (h.perim - k % h.perim)) (b + 1)) := by
  refine ⟨(j + k) % h.perim, clcd_rotate_label hh hj ha, ?_⟩
  rw [← hp, faceDart_rotate_back P _ _ he]
  exact hd

private theorem clcd_step_age_vertex {rule : History → ℕ} (h : History) (s : Step)
    (hh : History.Follows rule (s :: h))
    {D : Type} [Fintype D] [DecidableEq D] {V : AMap D}
    (hV : HoleShape V (s.perimAfter h.perim)) {i a : ℕ}
    (ha : (holeAges (s :: h))[i]? = some a) :
    let M := fillStep h.perim s V
    let d := stepIn s D (faceDart V (i + 1))
    (match s with
     | .grow _ => a = h.length + 1 ∧ i + 1 = V.perim
     | .split .. => False) ∨ ∃ b, (holeAges h)[b]? = some a ∧
      M.vertex.SameCycle d (faceDart M (b + 1)) := by
  have hi : i < s.perimAfter h.perim := by
    have hi := (List.getElem?_eq_some_iff.mp ha).1
    rw [clcd_ages_length hh] at hi
    exact hi
  have ⟨ht, hs, _⟩ := hh
  cases s with
  | grow k =>
    have hvp : V.perim = h.perim + 1 := hV.perimeter
    have h12 := V.t12_of_perim (by have := clcd_perim_pos ht; omega)
    have hP := hV.ins h12 fun x y hx hy _ _ hc => (V.simple_iff.mp hV.simple) x y hx hy hc
    have hP' : HoleShape (ins V) h.perim := by simpa [Step.perimAfter] using hP
    by_cases hj : i < h.perim
    · right
      have hl : i < ((holeAges h).rotate k).length := by
        simpa [List.length_rotate, clcd_ages_length ht] using hj
      simp only [holeAges, List.getElem?_append_left hl] at ha
      exact clcd_rotate_port (ins V) ht hP'.perimeter hP'.valid.1 hj ha
        (ins_boundary_port V h12 (i := i + 1) (Nat.succ_pos _) (by omega))
    · left
      change i < h.perim + 1 at hi
      have hi' : i = h.perim := by omega
      refine ⟨?_, by omega⟩
      rw [hi', holeAges, List.getElem?_append_right] at ha
      · simpa [List.length_rotate, clcd_ages_length ht, eq_comm] using ha
      · simp [List.length_rotate, clcd_ages_length ht]
  | split k j b x q W =>
    have hj : j < h.perim := hs.1
    cases b
    · right
      let L := rep W.1.1
      have hL := rep_shape W
      have hl : L.perim = j + 1 := hL.perimeter.trans hs.2
      have hp' : (ins (glue L V)).perim = h.perim := by
        have hg := (ins_glue_shape hL hV).perimeter
        have hq : q = j + 1 := hs.2
        change (ins (glue L V)).perim = q + (History.perim h - j) - 1 at hg
        omega
      have he := (ins_glue_shape hL hV).valid.1
      change i < h.perim - j at hi
      have ha' : ((holeAges h).rotate k)[j + i]? = some a := by
        simpa only [holeAges, List.getElem?_drop] using ha
      have hvp : V.perim = h.perim - j := hV.perimeter
      have hc := ins_glue_port_right L V (hvp.symm ▸ hi)
      rw [hl, show j + 1 + i = j + i + 1 by omega] at hc
      exact clcd_rotate_port (ins (glue L V)) ht hp' he (show j + i < h.perim by omega) ha' hc
    · right
      let R := rep W.1.1
      have hR := rep_shape W
      have hp' : (ins (glue V R)).perim = h.perim := by
        have hg := (ins_glue_shape hV hR).perimeter
        have hq : q = h.perim - j := hs.2
        change (ins (glue V R)).perim = j + 1 + q - 1 at hg
        omega
      have he := (ins_glue_shape hV hR).valid.1
      change i < j + 1 at hi
      have ha' : ((holeAges h).rotate k)[i]? = some a := by
        simpa only [holeAges, List.getElem?_take_of_lt hi] using ha
      have hvp : V.perim = j + 1 := hV.perimeter
      exact clcd_rotate_port (ins (glue V R)) ht hp' he (show i < h.perim by omega) ha'
        (ins_glue_port_left V R (hvp.symm ▸ hi))

private theorem clcd_birth_label {rule : History → ℕ} (h : History)
    (hh : h.Follows rule) (V : AMap D) (hV : HoleShape V h.perim) {i t : ℕ}
    (ht : (holeAges h)[i]? = some t) :
    ∃ d, clcdBirthDart h V t = some d ∧
      (h.fill V).vertex.SameCycle d (fillIn h D (faceDart V (i + 1))) := by
  induction h generalizing D i with
  | nil =>
    have hi := (List.getElem?_eq_some_iff.mp ht).1
    change i < 1 at hi
    have hi0 : i = 0 := by omega
    subst i
    have ht0 : t = 0 := (Option.some.inj ht).symm
    subst t
    refine ⟨V.root, rfl, ?_⟩
    change V.vertex.SameCycle V.root (faceDart V (0 + 1))
    rw [faceDart_succ, faceDart_zero, V.face_apply, show V.edge V.t2 = V.root from hV.valid.1 V.root]
    exact sc_step _ _
  | cons s h ih =>
    let := stepDecEq s D
    let := stepFintype s D
    let M := fillStep (History.perim h) s V
    have hM : HoleShape M (History.perim h) :=
      fillStep_shape (clcd_perim_pos hh.1) hh.2.1 hV
    rcases clcd_step_age_vertex h s hh hV ht with hn | ⟨b, hb, hv⟩
    · cases s with
      | grow k =>
        obtain ⟨rfl, hi⟩ := hn
        refine ⟨fillIn h (D ⊕ Bool) (Sum.inl V.t2),
          by simp only [clcdBirthDart, History.Darts, ↓reduceIte], ?_⟩
        rw [hi, faceDart_perim]
        exact SameCycle.refl _ _
      | split => exact hn.elim
    · obtain ⟨d, hd, hc⟩ := ih hh.1 M hM hb
      refine ⟨d, ?_, hc.trans (fill_sameCycle h M hv.symm)⟩
      cases s with
      | grow k =>
        have hne : t ≠ h.length + 1 := fun he =>
          Nat.not_succ_le_self _ (he ▸ ages_le h (List.mem_of_getElem? hb))
        simp only [clcdBirthDart, History.Darts, hne, ↓reduceIte]
        change clcdBirthDart h M t = some d
        exact hd
      | split => exact hd

private def clcdStepEquiv (s : Step) {D E : Type} (e : D ≃ E) :
    stepDarts s D ≃ stepDarts s E :=
  match s with
  | .grow _ => Equiv.sumCongr e (Equiv.refl Bool)
  | .split _ _ true _ _ _ => Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl _)) (Equiv.refl Bool)
  | .split _ _ false _ _ _ => Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) e) (Equiv.refl Bool)

private def clcdFillEquiv (h : History) {D E : Type} (e : D ≃ E) :
    h.Darts D ≃ h.Darts E :=
  match h with
  | [] => e
  | s :: h => clcdFillEquiv h (clcdStepEquiv s e)

private theorem clcd_fill_equiv_in (h : History) {D E : Type} (e : D ≃ E) (d : D) :
    clcdFillEquiv h e (fillIn h D d) = fillIn h E (e d) := by
  induction h generalizing D E with
  | nil => rfl
  | cons s h ih =>
    change clcdFillEquiv h (clcdStepEquiv s e) (fillIn h _ (stepIn s D d)) =
      fillIn h _ (stepIn s E (e d))
    rw [ih]
    cases s with
    | grow => rfl
    | split k a b x q W => cases b <;> rfl

private structure ClcdIso {D E : Type} (M : AMap D) (N : AMap E) (e : D ≃ E) : Prop where
  edge : ∀ d, e (M.edge d) = N.edge (e d)
  vertex : ∀ d, e (M.vertex d) = N.vertex (e d)
  root : e M.root = N.root

omit [Fintype D] [DecidableEq D] in
private theorem clcd_iso_reroot {E : Type} {M : AMap D} {N : AMap E} {e : D ≃ E}
    (h : ClcdIso M N e) (k : ℕ) : ClcdIso (M.reroot k) (N.reroot k) e := by
  have hf (n : ℕ) (d : D) : e ((M.face ^ n) d) = (N.face ^ n) (e d) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', mul_apply, iso_face h.edge h.vertex, ih]
  exact ⟨h.edge, h.vertex, by simp only [AMap.reroot, h.edge, h.root, hf]⟩

omit [Fintype D] in
private theorem clcd_iso_ins {E : Type} [DecidableEq E] {M : AMap D} {N : AMap E} {e : D ≃ E}
    (h : ClcdIso M N e) : ClcdIso (ins M) (ins N) (Equiv.sumCongr e (Equiv.refl Bool)) := by
  let e' := Equiv.sumCongr e (Equiv.refl Bool)
  have ht2 := iso_t2 h.edge h.root
  have ht1 := iso_t1 h.edge h.vertex h.root
  have hs : ∀ y, e' (Perm.sumCongr M.vertex 1 y) = Perm.sumCongr N.vertex 1 (e' y) := by
    rintro (x | b)
    · exact congrArg Sum.inl (h.vertex x)
    · rfl
  have h0 : ∀ y, e' (ins0 M y) = ins0 N (e' y) := by
    intro y
    simp only [ins0, mul_apply]
    rw [equiv_swap, hs]
    change swap (Sum.inr false) (Sum.inl (e M.t1)) _ = _
    rw [ht1]
  have hX : e' (insX M) = insX N := by
    unfold insX
    rw [h0]
    change ins0 N (Sum.inl (e (M.edge M.t2))) = _
    rw [h.edge, ht2]
  refine ⟨?_, ?_, rfl⟩
  · rintro (x | b)
    · exact congrArg Sum.inl (h.edge x)
    · rfl
  · intro y
    change e' ((ins M).vertex y) = (ins N).vertex (e' y)
    simp only [ins, mul_apply]
    rw [equiv_swap, h0, hX]
    rfl

private theorem clcd_iso_glue {D₁ D₂ E₁ E₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
    [DecidableEq E₁] [DecidableEq E₂] {T₁ : AMap D₁} {T₂ : AMap D₂} {U₁ : AMap E₁}
    {U₂ : AMap E₂} {e₁ : D₁ ≃ E₁} {e₂ : D₂ ≃ E₂}
    (h₁ : ClcdIso T₁ U₁ e₁) (h₂ : ClcdIso T₂ U₂ e₂) :
    ClcdIso (glue T₁ T₂) (glue U₁ U₂) (Equiv.sumCongr e₁ e₂) := by
  let e' := Equiv.sumCongr e₁ e₂
  have hG1 : e' (Sum.inl T₁.t2) = Sum.inl U₁.t2 := congrArg Sum.inl (iso_t2 h₁.edge h₁.root)
  have hG2 : e' (glueG2 (D₁ := D₁) T₂) = glueG2 (D₁ := E₁) U₂ := by
    rw [glueG2_def, glueG2_def]
    change Sum.inr (e₂ (T₂.face T₂.t2)) = _
    rw [iso_face h₂.edge h₂.vertex, iso_t2 h₂.edge h₂.root]
  refine ⟨?_, ?_, congrArg Sum.inl h₁.root⟩
  · rintro (x | x)
    · exact congrArg Sum.inl (h₁.edge x)
    · exact congrArg Sum.inr (h₂.edge x)
  · intro y
    change e' ((glue T₁ T₂).vertex y) = (glue U₁ U₂).vertex (e' y)
    simp only [glue, mul_apply]
    rw [equiv_swap, hG1, hG2]
    congr 1
    rcases y with x | x
    · exact congrArg Sum.inl (h₁.vertex x)
    · exact congrArg Sum.inr (h₂.vertex x)

private theorem clcd_iso_step {D E : Type} [DecidableEq D] [DecidableEq E]
    {M : AMap D} {N : AMap E} {e : D ≃ E} (h : ClcdIso M N e) (p : ℕ) (s : Step) :
    ClcdIso (fillStep p s M) (fillStep p s N) (clcdStepEquiv s e) := by
  cases s with
  | grow k => exact clcd_iso_reroot (clcd_iso_ins h) _
  | split k a b x q W =>
    have hr : ClcdIso (rep W.1.1) (rep W.1.1) (Equiv.refl _) :=
      ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    cases b
    · exact clcd_iso_reroot (clcd_iso_ins (clcd_iso_glue hr h)) _
    · exact clcd_iso_reroot (clcd_iso_ins (clcd_iso_glue h hr)) _

private theorem clcd_iso_fill {D E : Type} [DecidableEq D] [DecidableEq E]
    {M : AMap D} {N : AMap E} {e : D ≃ E} (h : ClcdIso M N e) (xs : History) :
    ClcdIso (xs.fill M) (xs.fill N) (clcdFillEquiv xs e) := by
  induction xs generalizing D E with
  | nil => exact h
  | cons s xs ih =>
    exact @ih _ _ (stepDecEq s D) (stepDecEq s E) _ _ _ (clcd_iso_step h _ s)

private theorem clcd_iso_birth {D E : Type} [DecidableEq D] [DecidableEq E]
    {M : AMap D} {N : AMap E} {e : D ≃ E} (h : ClcdIso M N e) (xs : History) (t : ℕ) :
    (clcdBirthDart xs M t).map (clcdFillEquiv xs e) = clcdBirthDart xs N t := by
  induction xs generalizing D E with
  | nil =>
    by_cases ht : t = 0
    · simp only [clcdBirthDart, History.Darts, ht, ↓reduceIte, clcdFillEquiv]
      exact congrArg some h.root
    · simp [clcdBirthDart, ht]
  | cons s xs ih =>
    let := stepDecEq s D
    let := stepDecEq s E
    have hs := clcd_iso_step h (History.perim xs) s
    cases s with
    | grow k =>
      by_cases ht : t = xs.length + 1
      · simp only [clcdBirthDart, History.Darts, ht, ↓reduceIte, Option.map_some,
          clcdFillEquiv]
        change some (clcdFillEquiv xs (Equiv.sumCongr e (Equiv.refl Bool))
          (fillIn xs (D ⊕ Bool) (Sum.inl M.t2))) = _
        rw [clcd_fill_equiv_in]
        exact congrArg (fun d => some (fillIn xs (E ⊕ Bool) (Sum.inl d))) (iso_t2 h.edge h.root)
      · simp only [clcdBirthDart, History.Darts, ht, ↓reduceIte, clcdFillEquiv]
        exact ih hs
    | split k a b x q W => exact ih hs

private theorem clcd_iso_unique {D E : Type} [Finite D] {M : AMap D} {N : AMap E}
    (hM : M.Valid) {e f : D ≃ E} (he : ClcdIso M N e) (hf : ClcdIso M N f) :
    e = f := by
  ext d
  apply (rc_iff M.edge M.vertex).mp hM.2.2.1 (fun d => e d = f d) _ M.root
    (he.root.trans hf.root.symm) d
  intro x hx
  exact ⟨(he.edge x).trans ((congrArg N.edge hx).trans (hf.edge x).symm),
    (he.vertex x).trans ((congrArg N.vertex hx).trans (hf.vertex x).symm)⟩

private noncomputable def clcdStateMap (st : State) : AMap (st.1.Darts (Fin (2 * st.2.2.1.1.1))) :=
  st.1.fill (rep st.2.2.1.1)

private noncomputable def clcdStateBirth (st : State) (t : ℕ) : Option (st.1.Darts (Fin (2 * st.2.2.1.1.1))) :=
  clcdBirthDart st.1 (rep st.2.2.1.1) t

private theorem clcd_reroot_aiso {D E : Type} {M : AMap D} {N : AMap E}
    (k : ℕ) (h : AIso M N) : AIso (M.reroot k) (N.reroot k) := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hf (d : D) : e (M.face d) = N.face (e d) := by
    rw [AMap.face_apply, AMap.face_apply, hv, he]
  have hk (n : ℕ) (d : D) : e ((M.face ^ n) d) = (N.face ^ n) (e d) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  refine ⟨e, he, hv, ?_⟩
  simp only [AMap.reroot, he, hk, hr]

private theorem clcd_rep_reroot_aiso {n p : ℕ} (k : ℕ) (T : SimpleBoundaryTriangulation n p) :
    AIso (rep (reroot k T).1.1) ((rep T.1.1).reroot k) := by
  rw [reroot_ofRaw k T _ (ofRaw_repRaw T.1.1.2)]
  change AIso (toA (repRaw (BoundaryMap.ofRaw (rerootRaw k (repRaw T.1.1.2)))))
    (toA (rerootRaw k (repRaw T.1.1.2)))
  apply (aiso_iff_rawIso _ _).mpr
  apply BoundaryMap.ofRaw_eq_iff.mp
  exact ofRaw_repRaw _

private theorem clcd_undo_reroot {n p : ℕ} (k : ℕ) (T W : SimpleBoundaryTriangulation n p) (e : reroot k T = W) :
    AIso (rep T.1.1) ((rep W.1.1).reroot (p - k % p)) := by
  have he := (reroot k).symm_apply_eq.mpr e.symm
  rw [reroot_symm_apply] at he
  rw [← he]
  exact clcd_rep_reroot_aiso _ _

private theorem clcd_advance_iso {rule : History → ℕ} (st : State) :
    ∃ e, ClcdIso (clcdStateMap st) (clcdStateMap (advance rule st)) e ∧
      ∀ t ≤ st.1.length, (clcdStateBirth st t).map e = clcdStateBirth (advance rule st) t := by
  obtain ⟨h, n, T⟩ := st
  by_cases hp : 1 ≤ History.perim h
  · have ha : advance rule ⟨h, n, T⟩ =
        observe rule h T ((rootPeelEquiv hp).symm (reroot (rule h) T)) := by
      simp only [advance, dite_eq_left hp]
    rw [ha]
    generalize he : (rootPeelEquiv hp).symm (reroot (rule h) T) = z
    have hr := clcd_undo_reroot (rule h) T _ ((rootPeelEquiv hp).symm_apply_eq.mp he)
    rcases z with A | ⟨⟨a, x, L, R⟩ | C⟩
    · obtain ⟨e, he, hv, hr⟩ :=
        hr.trans (clcd_reroot_aiso _ (rootPeelEquiv_inl_aiso hp A))
      have hi : ClcdIso (rep T.1.1) (fillStep (History.perim h) (.grow (rule h)) (rep A.1.1.1)) e :=
        ⟨he, hv, hr⟩
      refine ⟨clcdFillEquiv h e, clcd_iso_fill hi h, fun t ht => ?_⟩
      have hn : t ≠ h.length + 1 := by change t ≤ h.length at ht; omega
      change _ = clcdBirthDart (.grow (rule h) :: h) (rep A.1.1.1) t
      simp only [clcdBirthDart, History.Darts, hn, ↓reduceIte]
      exact clcd_iso_birth hi h t
    · by_cases hle : x.1.2 ≤ x.1.1
      · have hb : observe rule h T (.inr (.inl ⟨a, x, L, R⟩)) =
            ⟨Step.split (rule h) a true x.1.2 _ R :: h, x.1.1, L⟩ := by
          simp only [observe, ite_eq_left hle]
        rw [hb]
        obtain ⟨e, he, hv, hr⟩ :=
          hr.trans (clcd_reroot_aiso _ (rootPeelEquiv_inr_inl_aiso hp a x L R))
        have hi : ClcdIso (rep T.1.1)
            (fillStep (History.perim h) (.split (rule h) a true x.1.2 _ R) (rep L.1.1)) e :=
          ⟨he, hv, hr⟩
        exact ⟨clcdFillEquiv h e, clcd_iso_fill hi h, fun t _ => clcd_iso_birth hi h t⟩
      · have hb : observe rule h T (.inr (.inl ⟨a, x, L, R⟩)) =
            ⟨Step.split (rule h) a false x.1.1 _ L :: h, x.1.2, R⟩ := by
          simp only [observe, ite_eq_right hle]
        rw [hb]
        obtain ⟨e, he, hv, hr⟩ :=
          hr.trans (clcd_reroot_aiso _ (rootPeelEquiv_inr_inl_aiso hp a x L R))
        have hi : ClcdIso (rep T.1.1)
            (fillStep (History.perim h) (.split (rule h) a false x.1.1 _ L) (rep R.1.1)) e :=
          ⟨he, hv, hr⟩
        exact ⟨clcdFillEquiv h e, clcd_iso_fill hi h, fun t _ => clcd_iso_birth hi h t⟩
    · simp only [observe]
      exact ⟨Equiv.refl _, ⟨fun _ => rfl, fun _ => rfl, rfl⟩,
        fun t _ => by change (clcdStateBirth ⟨h, n, T⟩ t).map id = _; simp⟩
  · have ha : advance rule ⟨h, n, T⟩ = ⟨h, n, T⟩ := by
      simp only [advance, dite_eq_right hp]
    rw [ha]
    exact ⟨Equiv.refl _, ⟨fun _ => rfl, fun _ => rfl, rfl⟩,
      fun t _ => by change (clcdStateBirth ⟨h, n, T⟩ t).map id = _; simp⟩

private noncomputable def clcdStateIso {D : Type} (M : AMap D) (st : State)
    (h : AIso M (clcdStateMap st)) :
    {e : D ≃ st.1.Darts (Fin (2 * st.2.2.1.1.1)) // ClcdIso M (clcdStateMap st) e} :=
  ⟨h.choose, ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩⟩

private noncomputable def clcdExploreIso {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    (rule : History → ℕ) (k : ℕ) :=
  clcdStateIso (rep U.1.1) (exploreState rule U k) (aiso_rep_fill (rule := rule) k U)

private noncomputable def clcdReadBirth {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    (rule : History → ℕ) (k t : ℕ) : Option (Fin (2 * U.1.1.1)) :=
  (clcdStateBirth (exploreState rule U k) t).map (clcdExploreIso U rule k).1.symm

private theorem clcd_read_birth_succ {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    (rule : History → ℕ) (k t : ℕ) (ht : t ≤ (explore rule k U).length) :
    clcdReadBirth U rule (k + 1) t = clcdReadBirth U rule k t := by
  let st := exploreState rule U k
  let e := clcdExploreIso U rule k
  let f := clcdStateIso (rep U.1.1) (advance rule st) (aiso_rep_fill (rule := rule) (k + 1) U)
  obtain ⟨g, hg, hbirth⟩ := clcd_advance_iso (rule := rule) st
  have he := e.2
  have hcomp : e.1.trans g = f.1 :=
    clcd_iso_unique (rep_valid U.1.1) ⟨fun d => by
      change g (e.1 ((rep U.1.1).edge d)) = _
      rw [he.edge, hg.edge]
      rfl, fun d => by
      change g (e.1 ((rep U.1.1).vertex d)) = _
      rw [he.vertex, hg.vertex]
      rfl, by
      change g (e.1 (rep U.1.1).root) = _
      rw [he.root, hg.root]⟩ f.2
  change (clcdStateBirth (advance rule st) t).map f.1.symm =
    (clcdStateBirth st t).map e.1.symm
  rw [← hbirth t ht, Option.map_map]
  apply congrArg (fun q => (clcdStateBirth st t).map q)
  funext d
  change f.1.symm (g d) = e.1.symm d
  apply f.1.injective
  rw [← hcomp]
  simp

/-- The vertex born at time `t` in the capped input, represented by a dart.
A split has no birth. -/
@[no_expose] noncomputable def Proofs.ClosureGeometry.bornAt {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    (rule : History → ℕ) (t : ℕ) : Option (Fin (2 * U.1.1.1)) :=
  clcdReadBirth U rule t t

theorem Proofs.ClosureGeometry.bornAt_congr {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    {r r' : History → ℕ} {t : ℕ} (he : exploreState r U t = exploreState r' U t) :
    bornAt U r t = bornAt U r' t := by
  unfold bornAt clcdReadBirth clcdExploreIso
  have key (st st' : State) (h : st = st') (p : AIso (rep U.1.1) (clcdStateMap st))
      (q : AIso (rep U.1.1) (clcdStateMap st')) :
      (clcdStateBirth st t).map (clcdStateIso (rep U.1.1) st p).1.symm =
        (clcdStateBirth st' t).map (clcdStateIso (rep U.1.1) st' q).1.symm := by
    subst st'
    rfl
  exact key _ _ he _ _

private theorem clcd_read_birth_eq {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    (rule : History → ℕ) {k t : ℕ} (hk : (explore rule k U).length = k) (ht : t ≤ k) :
    clcdReadBirth U rule k t = Proofs.ClosureGeometry.bornAt U rule t := by
  induction k with
  | zero =>
    have : t = 0 := by omega
    subst t
    rfl
  | succ k ih =>
    by_cases htk : t = k + 1
    · subst t
      rfl
    · have hlen : (explore rule k U).length = k := by
        rw [explore_drop (rule := rule) (k + 1) U hk k (by omega), List.length_drop, hk]
        omega
      exact (clcd_read_birth_succ U rule k t (hlen.symm ▸ (show t ≤ k by omega))).trans
        (ih hlen (by omega))

theorem Proofs.ClosureGeometry.bornAt_distinct {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    (rule : History → ℕ) {k t u : ℕ} (hk : (explore rule k U).length = k)
    (htu : t < u) (hu : u ≤ k) {a b : Fin (2 * U.1.1.1)}
    (ha : bornAt U rule t = some a) (hb : bornAt U rule u = some b) :
    ¬ (rep U.1.1).vertex.SameCycle a b := by
  let st := exploreState rule U k
  let V := rep st.2.2.1.1
  let e := clcdExploreIso U rule k
  rw [← clcd_read_birth_eq U rule hk (htu.le.trans hu)] at ha
  rw [← clcd_read_birth_eq U rule hk hu] at hb
  have lookup (v : ℕ) (d : Fin (2 * U.1.1.1)) (h : clcdReadBirth U rule k v = some d) :
      clcdBirthDart st.1 V v = some (e.1 d) := by
    change (clcdStateBirth st v).map e.1.symm = some d at h
    cases hv : clcdStateBirth st v with
    | none => rw [hv] at h; contradiction
    | some dv =>
      rw [hv, Option.map_some, Option.some.injEq, e.1.symm_apply_eq] at h
      rw [← h]
      exact hv
  intro hab
  exact clcd_birth_distinct st.1 (follows_explore k U) V (rep_shape st.2.2) htu
    (lookup t a ha) (lookup u b hb) ((conj_sameCycle e.1 e.2.vertex).mpr hab)

private theorem clcd_birth_root (h : History) (V : AMap D) :
    clcdBirthDart h V 0 = some (h.fill V).root := by
  induction h generalizing D with
  | nil => rfl
  | cons s h ih =>
    let := stepDecEq s D
    let := stepFintype s D
    cases s with
    | grow k =>
      simp only [clcdBirthDart, History.Darts, Nat.zero_ne_add_one, ↓reduceIte]
      exact ih _
    | split k a b x q W => exact ih _

private theorem clcd_fill_root_grow (k : ℕ) (V : AMap D) (hV : HoleShape V 2) :
    (History.fill [.grow k] V).root = Sum.inr true := by
  have h12 := V.t12_of_perim (by rw [hV.perimeter])
  have he := (fillStep_shape (p := 1) (s := .grow k) (by decide) trivial hV).valid.1
  have hper : (ins V).perim = 1 := by
    have hp := ins_perim h12
    rw [hV.perimeter] at hp
    omega
  change (ins V).edge (faceDart (ins V) (1 - k % 1)) = Sum.inr true
  rw [Nat.mod_one, Nat.sub_zero, ← hper, faceDart_perim, show (ins V).edge (ins V).t2 =
      (ins V).root from he _]
  rfl

private theorem clcd_first_grow {rule : History → ℕ} (h : History)
    (hh : h.Follows rule) (V : AMap D) (hV : HoleShape V h.perim)
    {k : ℕ} (hg : h.drop (h.length - 1) = [.grow k]) :
    (h.fill V).root ∈ clcdExploredFaces h V ∧
      clcdBirthDart h V 1 = some ((h.fill V).face ((h.fill V).face (h.fill V).root)) := by
  induction h generalizing D with
  | nil => simp at hg
  | cons s h ih =>
    cases h with
    | nil =>
      have hs : s = .grow k := by simpa using hg
      subst s
      have hr := clcd_fill_root_grow k V hV
      change ((History.fill [.grow k] V).root ∈ clcdExploredFaces [.grow k] V) ∧ _
      refine ⟨?_, ?_⟩
      · rw [hr]
        rintro ⟨d, _, he⟩
        cases he
      · have h12 := V.t12_of_perim (by
          have hper : V.perim = 2 := hV.perimeter
          rw [hper])
        rw [hr]
        change some (Sum.inl V.t2) = some ((ins V).face ((ins V).face (Sum.inr true)))
        rw [insFace_rI, insFace_t1 h12]
    | cons s' h' =>
      let h : History := s' :: h'
      let := stepDecEq s D
      let := stepFintype s D
      let M := fillStep h.perim s V
      have hp := clcd_perim_pos hh.1
      have hM : HoleShape M h.perim := fillStep_shape hp hh.2.1 hV
      have hdrop : h.drop (h.length - 1) = [.grow k] := by
        simpa [h, List.length_cons] using hg
      obtain ⟨hr, hb⟩ := ih hh.1 M hM hdrop
      refine ⟨?_, ?_⟩
      · rintro ⟨d, hd, he⟩
        exact hr ⟨stepIn s D d, (clcd_step_face hp hh.2.1 V hV hd).1, he⟩
      · cases s with
        | grow l =>
          change clcdBirthDart h M 1 = _
          exact hb
        | split => exact hb

theorem Proofs.ClosureGeometry.bornAt_zero {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    (rule : History → ℕ) : bornAt U rule 0 = some (rep U.1.1).root := by
  change (clcdStateBirth (exploreState rule U 0) 0).map (clcdExploreIso U rule 0).1.symm = _
  rw [show clcdStateBirth (exploreState rule U 0) 0 = some
      (clcdStateMap (exploreState rule U 0)).root from clcd_birth_root [] _]
  exact congrArg some ((clcdExploreIso U rule 0).1.symm_apply_eq.mpr
    (clcdExploreIso U rule 0).2.root.symm)

theorem Proofs.ClosureGeometry.bornAt_one {j : ℕ} (U : SimpleBoundaryTriangulation j 1)
    (rule : History → ℕ) {k : ℕ} (hg : explore rule 1 U = [.grow k]) :
    bornAt U rule 1 = some ((rep U.1.1).face ((rep U.1.1).face (rep U.1.1).root)) := by
  let st := exploreState rule U 1
  let e := clcdExploreIso U rule 1
  have hg' : st.1.drop (st.1.length - 1) = [.grow k] := by
    change (explore rule 1 U).drop ((explore rule 1 U).length - 1) = _
    rw [hg]
    rfl
  have hb := (clcd_first_grow st.1 (follows_explore 1 U) _ (rep_shape st.2.2) hg').2
  change (clcdStateBirth st 1).map e.1.symm = _
  rw [show clcdStateBirth st 1 = _ from hb]
  apply congrArg some
  apply e.1.injective
  rw [iso_face e.2.edge e.2.vertex, iso_face e.2.edge e.2.vertex, e.2.root]
  exact e.1.apply_symm_apply _

open scoped ENat in
theorem Proofs.ClosureGeometry.region_of_monochromatic_hole {j : ℕ}
    (U : SimpleBoundaryTriangulation j 1) (rule : History → ℕ) {k l : ℕ}
    (hk : (explore rule k U).length = k)
    (hg : (explore rule k U).drop (k - 1) = [.grow l])
    (κ : Fin (2 * U.1.1.1) → Colour)
    (hκ : ∀ a b, (rep U.1.1).vertex.SameCycle a b → κ a = κ b)
    (ξ : ℕ → Colour) (hc : ∀ t ≤ k, ∀ d, bornAt U rule t = some d → κ d = ξ t)
    (c : Colour) (hm : ∀ t ∈ holeAges (explore rule k U), ξ t = c) :
    ∃ S : Set (Fin (2 * U.1.1.1)),
      S.encard ≤ (6 * ((explore rule k U).cost + k + 2) : ℕ) ∧
      (rep U.1.1).root ∈ S ∧ Set.MapsTo (rep U.1.1).face S S ∧
      ∀ a ∈ S, (rep U.1.1).edge a ∉ S → κ a = c ∧ κ ((rep U.1.1).edge a) = c := by
  let st := exploreState rule U k
  let V := rep st.2.2.1.1
  let e : {e // ClcdIso (rep U.1.1) (st.1.fill V) e} := clcdExploreIso U rule k
  have hh : st.1.Follows rule := follows_explore k U
  have hV : HoleShape V st.1.perim := rep_shape st.2.2
  have hlen : st.1.length = k := hk
  let S := e.1 ⁻¹' clcdExploredFaces st.1 V
  have hext (d : _) (hd : V.IsExt d) : κ (e.1.symm (fillIn st.1 _ d)) = c := by
    obtain ⟨i, hi, rfl⟩ := exists_faceDart V hd
    have hpos : 0 < V.perim := perim_pos V
    have hrep : ∃ b < V.perim, faceDart V (b + 1) = faceDart V i := by
      cases i with
      | zero => exact ⟨V.perim - 1, by omega, by rw [show V.perim - 1 + 1 = V.perim by omega,
          faceDart_perim, faceDart_zero]⟩
      | succ i => exact ⟨i, by omega, rfl⟩
    obtain ⟨b, hb, he⟩ := hrep
    have hbi : b < (holeAges st.1).length := by
      rwa [clcd_ages_length hh, ← hV.perimeter]
    let t := (holeAges st.1)[b]
    have hbt : (holeAges st.1)[b]? = some t := List.getElem?_eq_getElem hbi
    obtain ⟨x, hx, hxc⟩ := clcd_birth_label st.1 hh V hV hbt
    have ht : t ∈ holeAges st.1 := List.mem_of_getElem? hbt
    have htk : t ≤ k := hlen ▸ ages_le st.1 ht
    have hread : clcdReadBirth U rule k t = some (e.1.symm x) := by
      change (clcdStateBirth st t).map e.1.symm = _
      rw [show clcdStateBirth st t = _ from hx]
      rfl
    have hxb := hc t htk _ ((clcd_read_birth_eq U rule hk htk).symm.trans hread)
    rw [← he, ← hm t ht, ← hxb]
    apply hκ
    apply (conj_sameCycle e.1 e.2.vertex).mp
    simpa only [Equiv.apply_symm_apply] using hxc.symm
  have hg' : st.1.drop (st.1.length - 1) = [.grow l] := hlen.symm ▸ hg
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [show S = e.1 ⁻¹' clcdExploredFaces st.1 V from rfl,
      Set.encard_preimage_of_bijective e.1.bijective]
    have hbound := clcd_explored_faces_card st.1 hh V hV
    rwa [hlen] at hbound
  · change e.1 (rep U.1.1).root ∈ clcdExploredFaces st.1 V
    rw [e.2.root]
    exact (clcd_first_grow st.1 hh V hV hg').1
  · intro d hd
    change e.1 ((rep U.1.1).face d) ∈ clcdExploredFaces st.1 V
    rw [iso_face e.2.edge e.2.vertex]
    exact clcd_explored_faces_face st.1 hh V hV hd
  · intro a ha hne
    change e.1 ((rep U.1.1).edge a) ∉ clcdExploredFaces st.1 V at hne
    rw [e.2.edge] at hne
    obtain ⟨d, hd, he⟩ := clcd_explored_faces_cross st.1 V
      (fun a => by
        apply e.1.symm.injective
        obtain ⟨b, rfl⟩ := e.1.surjective a
        rw [← e.2.edge, ← e.2.edge, (rep_valid U.1.1).1]) ha hne
    have ha' : a = e.1.symm (fillIn st.1 _ d) := e.1.symm_apply_eq.mpr he.symm |>.symm
    rw [ha']
    refine ⟨hext d hd, ?_⟩
    have hcycle : V.vertex.SameCycle (V.edge d) (V.face d) := by
      rw [V.face_apply]
      exact sc_step _ _
    rw [← hext (V.face d) (hd.trans (sc_step _ _))]
    apply hκ
    apply (conj_sameCycle e.1 e.2.vertex).mp
    rw [e.2.edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply, fill_edge_in]
    exact fill_sameCycle st.1 V hcycle

end ClosureGeometry

end PercolationLooptrees.Peeling
