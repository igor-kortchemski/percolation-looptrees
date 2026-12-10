module

public import PercolationLooptrees.Proofs.Shared.InterfaceCount
public import PercolationLooptrees.Proofs.Shared.Balls
public import PercolationLooptrees.Proofs.Shared.BallIso

/-!
# Locality of the hull event (IF-9)

For a finite rooted map `h` (or `†`) and `m : ℕ`, the event
`X.IsNice ∧ X.IsWhiteHull h ∧ X.blackPerimeter = m` on coloured triangulations is determined by
the ball of radius `radius h m = 8 · |h| + 3 m + 10` (`|h|` the number of edges of `h`):
`DartMap.hullEvent_local`.

**Characterization of the white hull by the interface.** On a nicely coloured triangulation whose
root interface `d_k = interfaceNext^[k] ρ` is periodic, let `Γ` be the darts of the edges crossed by
the interface and call *white side* the darts joined to `ρ` by a walk crossing no edge of `Γ`. Then
a dart is a white hull dart iff it lies on the white side and is either off the interface
triangles or the white–white edge `φ² d_k` of a white letter (`mem_hullDarts_iff`). The proof uses
the separation lemma `sep_X` (the white side and the black side, the darts joined to `α ρ`, are
disjoint), the fact that every dart is on one of the two sides (connectivity), that the black side is
exterior (no white cluster vertex lies on it), and `exterior_inv` (an exterior dart off the interface
triangles is on the black side).

**Transport.** On the event for `X`, the hull has `2 |h|` darts and is connected through its root,
which is at the root vertex, so all hull darts are at distance `≤ 2 |h|` from the root
(`hull_bound`); the interface has period `p = n + m ≤ 2 |h| + m` and `d_k` is at distance `≤ 3k`.
A ball isomorphism `f` of radius `R` commutes with `edge`, `vertex`, `face` and the colours on the
darts at distance `< R - 1` (`LocIso`). Hence it maps the interface walk of `X` onto that of `Y`
(which is therefore periodic with the same period and the same necklace word, so
`Y.blackPerimeter = m`), the white side of `X` onto the white side of `Y` (walks are transported in
both directions, since the white side of `X` stays in the hull and the interface triangles), and
therefore the white hull of `X` onto that of `Y`, with its root and induced rotation.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees

namespace Proofs.HullLocality

open Proofs.InterfaceCount Proofs.SubmapPlanar

variable {D D' : Type}

/-! ### Elementary facts -/

/-- The number of edges of a finite rooted map (`0` for `†`). -/
def hsize (h : ExposureBoundaryMap) : ℕ := Option.elim h 0 fun M => M.1

/-- The locality radius of the hull event. -/
def radius (h : ExposureBoundaryMap) (m : ℕ) : ℕ := 8 * hsize h + 3 * m + 10

theorem sameVertex_symm' {Z : DartMap D Colour} (hZ : Z.IsWellFormed) {a b : D}
    (ha : a ∈ Z.darts) (hab : Z.SameVertex a b) : Z.SameVertex b a := by
  obtain ⟨q, hq, hqa⟩ := hZ.vertex_periodic a ha
  obtain ⟨k, rfl⟩ := hab
  have hk : k % q < q := Nat.mod_lt _ hq
  have hqa' : Function.IsPeriodicPt Z.vertex q a := hqa
  refine ⟨q - k % q, ?_⟩
  rw [← hqa'.iterate_mod_apply k, ← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
  exact hqa

theorem firstReturn_exists_iterate (g : D → D) (S : Set D) (x : D) :
    ∃ k, firstReturn g S x = g^[k] x := by
  by_cases h : ∃ k : ℕ, g^[k + 1] x ∈ S
  · obtain ⟨k, -, -, -, hk⟩ := firstReturn_spec h
    exact ⟨k, hk⟩
  · refine ⟨0, ?_⟩
    simp only [firstReturn, dite_eq_right h, Function.iterate_zero, id_eq]

theorem count_white_add_count_black (l : List Colour) :
    l.count .white + l.count .black = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp <;> omega

theorem walk_mem {Z : DartMap D Colour} {Γ : Set D} {a x : D} (ha : a ∈ Z.darts)
    (h : Relation.ReflTransGen (walkStep Z Γ) a x) : x ∈ Z.darts := by
  induction h with
  | refl => exact ha
  | tail _ hs _ => exact hs.2.1

theorem interfaceNext_mem_reach {X : DartMap D Colour} (hX : X.IsWellFormed) {n : ℕ} {x : D}
    (hx : x ∈ X.reach n) : X.interfaceNext x ∈ X.reach (n + 3) := by
  unfold DartMap.interfaceNext
  split_ifs
  · exact reach_mono (by omega) (reach_edge hX (reach_face hX hx))
  · exact reach_mono (by omega) (reach_edge hX (reach_face hX (reach_face hX hx)))

theorem iterate_interfaceNext_reach {X : DartMap D Colour} (hX : X.IsWellFormed) {ρ : D}
    (hρ : ρ ∈ X.reach 0) (k : ℕ) : X.interfaceNext^[k] ρ ∈ X.reach (3 * k) := by
  induction k with
  | zero => exact hρ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact reach_mono (by omega) (interfaceNext_mem_reach hX ih)

/-! ### The white hull through the interface -/

section Char

variable {Z : DartMap D Colour} {d : ℕ → D} {p : ℕ}

theorem sides_disjoint (hZ : Z.IsColTri) (hc : IsCycle Z d p) {x : D}
    (hW : Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (d 0) x)
    (hB : Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (Z.edge (d 0)) x) : False :=
  sep_X hZ hc (hW.trans (walk_symm hZ hc hB))

/-- Every dart is on the white side or on the black side of the interface. -/
theorem sides_cover (hZ : Z.IsColTri) (hc : IsCycle Z d p) (hρ : Z.root = some (d 0)) (n : ℕ) :
    ∀ x ∈ Z.reach n, Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (d 0) x ∨
      Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (Z.edge (d 0)) x := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨-, ρ, hρ', hρx⟩ := (mem_reach_zero Z x).mp hx
    rw [hρ] at hρ'
    obtain rfl : d 0 = ρ := Option.some.inj hρ'
    exact Or.inl (.single (walkStep_sameVertex hZ.1 (hc.mem 0) hρx).1)
  | succ n ih =>
    intro x hx
    rcases (mem_reach_succ Z n x).mp hx with hx | ⟨-, x', hx', hsv⟩
    · exact ih x hx
    · have hx'd := reach_subset_darts Z n hx'
      have hstep := (walkStep_sameVertex (Γ := gam Z.edge d) hZ.1 (hZ.1.edge_mem _ hx'd) hsv).1
      have hex : Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (d 0) (Z.edge x') ∨
          Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (Z.edge (d 0)) (Z.edge x') := by
        by_cases hΓ : x' ∈ gam Z.edge d
        · obtain ⟨k, hk | hk⟩ := hΓ
          · rw [hk]
            exact Or.inr (cycle_chain0 hZ hc k).2
          · rw [hk, hZ.1.edge_edge _ (hc.mem k)]
            exact Or.inl (cycle_chain0 hZ hc k).1
        · have hs := walkStep_edge hZ.1 hx'd hΓ
          rcases ih x' hx' with h | h
          · exact Or.inl (h.tail hs)
          · exact Or.inr (h.tail hs)
      rcases hex with h | h
      · exact Or.inl (h.tail hstep)
      · exact Or.inr (h.tail hstep)

theorem not_clusterDart_root (hZ : Z.IsColTri) (hc : IsCycle Z d p) :
    ¬ Z.IsClusterDart .white (d 0) (d 0) := fun h => by
  have := deco_of_inCluster hZ (hc.white 0) h.2
  rw [hc.black 0] at this
  cases this

theorem black_side_not_inCluster (hZ : Z.IsColTri) (hc : IsCycle Z d p) {x : D}
    (hB : Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (Z.edge (d 0)) x) :
    ¬ Z.InCluster .white (d 0) x := fun h =>
  sides_disjoint hZ hc (walk_of_inCluster hZ hc h) hB

/-- The black side of the interface is exterior for the white hull. -/
theorem black_side_exterior (hZ : Z.IsColTri) (hc : IsCycle Z d p) {x : D}
    (hB : Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (Z.edge (d 0)) x) :
    Z.IsExterior .white (d 0) x := by
  have hv : ∀ y, Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (Z.edge (d 0)) y →
      y ∈ Z.darts → Z.IsExterior .white (d 0) y → Z.IsExterior .white (d 0) (Z.vertex y) := by
    intro y hyB hy hext
    have hnc : ¬ Z.IsClusterDart .white (d 0) y := fun h =>
      black_side_not_inCluster hZ hc hyB h.1
    have hey := hZ.1.edge_mem _ hy
    have h1 : Z.IsExterior .white (d 0) (Z.edge y) :=
      hext.tail ⟨hy, hey, Or.inr (Or.inr ⟨rfl, hnc⟩)⟩
    have h2 : Z.IsExterior .white (d 0) (Z.face (Z.edge y)) :=
      h1.tail ⟨hey, face_mem hZ.1 hey, Or.inl rfl⟩
    have h3 : Z.face (Z.edge y) = Z.vertex y := by
      show Z.vertex (Z.edge (Z.edge y)) = Z.vertex y
      rw [hZ.1.edge_edge _ hy]
    rwa [h3] at h2
  have hiter : ∀ y, Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (Z.edge (d 0)) y →
      y ∈ Z.darts → Z.IsExterior .white (d 0) y →
      ∀ j, Z.IsExterior .white (d 0) (Z.vertex^[j] y) := by
    intro y hyB hy hext j
    induction j with
    | zero => exact hext
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hyj : Z.vertex^[j] y ∈ Z.darts := sameVertex_mem hZ.1 hy ⟨j, rfl⟩
      exact hv _ (hyB.tail (walkStep_sameVertex hZ.1 hy ⟨j, rfl⟩).1) hyj ih
  induction hB with
  | refl =>
    exact .single ⟨hc.mem 0, hZ.1.edge_mem _ (hc.mem 0),
      Or.inr (Or.inr ⟨rfl, not_clusterDart_root hZ hc⟩)⟩
  | @tail b c hb hbc ih =>
    obtain ⟨hbd, hcd, hs⟩ := hbc
    rcases hs with ⟨hbΓ, hcb⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · have hnc : ¬ Z.IsClusterDart .white (d 0) b := fun h =>
        black_side_not_inCluster hZ hc hb h.1
      exact ih.tail ⟨hbd, hcd, Or.inr (Or.inr ⟨hcb.symm, hnc⟩)⟩
    · rw [← hj]
      exact hiter b hb hbd ih j
    · obtain ⟨j', hj'⟩ := sameVertex_symm' hZ.1 hcd ⟨j, hj⟩
      rw [← hj']
      exact hiter b hb hbd ih j'

theorem triSet_exterior (hZ : Z.IsColTri) (hc : IsCycle Z d p) {x : D} (hx : x ∈ triSet Z d) :
    Z.IsExterior .white (d 0) x := by
  obtain ⟨k, rfl | rfl | rfl⟩ := hx
  · exact whiteExterior_cycle hZ hc k
  · exact exterior_face hZ (hc.mem k) (whiteExterior_cycle hZ hc k)
  · exact exterior_face hZ (face_mem hZ.1 (hc.mem k))
      (exterior_face hZ (hc.mem k) (whiteExterior_cycle hZ hc k))

theorem white_side_exterior (hZ : Z.IsColTri) (hc : IsCycle Z d p) {x : D}
    (hW : Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (d 0) x)
    (hext : Z.IsExterior .white (d 0) x) : x ∈ triSet Z d := by
  rcases exterior_inv hZ hc (t := d 0) ⟨0, Or.inl rfl⟩ (hcross_white hZ hc) hext with h | h
  · exact h
  · exact (sides_disjoint hZ hc hW h).elim

/-- **The white hull through the interface.** A dart is a white hull dart iff it is on the white
side of the interface and either off the interface triangles or the white–white edge of a white
letter. -/
theorem mem_hullDarts_iff (hZ : Z.IsColTri) (hc : IsCycle Z d p) (hρ : Z.root = some (d 0))
    (x : D) :
    x ∈ Z.hullDarts .white (d 0) ↔ x ∈ Z.darts ∧
      Relation.ReflTransGen (walkStep Z (gam Z.edge d)) (d 0) x ∧
      (x ∉ triSet Z d ∨ ∃ k, Z.interfaceLetter (d k) = .white ∧ x = Z.face (Z.face (d k))) := by
  constructor
  · rintro ⟨hx, hcl | hne⟩
    · refine ⟨hx, walk_of_inCluster hZ hc hcl.1, ?_⟩
      by_cases hT : x ∈ triSet Z d
      · right
        obtain ⟨k, h | h | h⟩ := hT
        · exfalso
          have := deco_of_inCluster hZ (hc.white 0) hcl.2
          rw [h, hc.black k] at this
          cases this
        · exfalso
          have := deco_of_inCluster hZ (hc.white 0) hcl.1
          rw [h, (cycle_colours hZ hc k).1] at this
          cases this
        · refine ⟨k, ?_, h⟩
          have := deco_of_inCluster hZ (hc.white 0) hcl.1
          rw [h, (cycle_colours hZ hc k).2.1] at this
          exact this
      · exact Or.inl hT
    · have hT : x ∉ triSet Z d := fun h => hne (triSet_exterior hZ hc h)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hZ.1.darts_subset_reach hx)
      rcases sides_cover hZ hc hρ n x hn with hW | hB
      · exact ⟨hx, hW, Or.inl hT⟩
      · exact (hne (black_side_exterior hZ hc hB)).elim
  · rintro ⟨hx, hW, hT | ⟨k, hl, hk⟩⟩
    · exact ⟨hx, Or.inr fun hext => hT (white_side_exterior hZ hc hW hext)⟩
    · rw [hk]
      exact ⟨face_mem hZ.1 (face_mem hZ.1 (hc.mem k)), Or.inl (white_boundary_cluster hZ
        (hc.mem k) (hc.white k) hl (whiteCluster_cycle hZ hc k))⟩

end Char

/-! ### Distance bound for the hull darts -/

theorem hull_subset_reach_raw {X : DartMap D Colour} (hX : X.IsWellFormed) {c : Colour}
    {ρ : D} (hρ : X.root = some ρ) {N : ℕ} {Rw : RawBoundaryMap N} {κ : Fin (2 * N) → Unit}
    (hiso : (X.hullAt c ρ).IsIsoToRaw Rw κ) :
    X.hullDarts c ρ ⊆ X.reach (2 * N) ∧
      (X.hullDarts c ρ).encard ≤ ((2 * N : ℕ) : ℕ∞) ∧ (X.hullDarts c ρ).Finite := by
  classical
  obtain ⟨g, hginj, hgrange, hgroot, hgcomm⟩ := hiso
  have hrange : Set.range g = X.hullDarts c ρ := hgrange
  have hgmem : ∀ i, g i ∈ X.hullDarts c ρ := fun i => by
    rw [← hrange]
    exact ⟨i, rfl⟩
  have hroot0 : g Rw.rootDart ∈ X.reach 0 := by
    have h1 : X.hullRoot c ρ = some (g Rw.rootDart) := hgroot
    unfold DartMap.hullRoot at h1
    dsimp only at h1
    split_ifs at h1 with hmem
    exact (mem_reach_zero X _).mpr ⟨(hgmem _).1, ρ, hρ, _, Option.some.inj h1⟩
  have hσ : ∀ n i, g i ∈ X.reach n → g (Rw.rotation.vertex i) ∈ X.reach n := by
    intro n i hi
    rw [← (hgcomm i).2.1]
    show firstReturn X.vertex (X.hullDarts c ρ) (g i) ∈ X.reach n
    obtain ⟨k, hk⟩ := firstReturn_exists_iterate X.vertex (X.hullDarts c ρ) (g i)
    rw [hk]
    exact reach_vertex_iterate hX hi k
  have hσiter : ∀ n i j, g i ∈ X.reach n → g ((⇑Rw.rotation.vertex)^[j] i) ∈ X.reach n := by
    intro n i j hi
    induction j with
    | zero => exact hi
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hσ n _ ih
  have hσinv : ∀ n i, g i ∈ X.reach n → g (Rw.rotation.vertex.symm i) ∈ X.reach n := by
    intro n i hi
    have hcycle : Rw.rotation.vertex.SameCycle i (Rw.rotation.vertex.symm i) := ⟨-1, by simp⟩
    obtain ⟨j, hj⟩ := hcycle.exists_nat_pow_eq
    rw [← hj, ← Equiv.Perm.iterate_eq_pow]
    exact hσiter n i j hi
  have hα : ∀ n i, g i ∈ X.reach n → g (Rw.rotation.edge i) ∈ X.reach (n + 1) := by
    intro n i hi
    rw [← (hgcomm i).1]
    exact reach_edge hX hi
  have hαsymm : ∀ i, Rw.rotation.edge.symm i = Rw.rotation.edge i := fun i =>
    (Equiv.symm_apply_eq _).mpr (Rw.rotation.edge_involutive i).symm
  have key : ∀ n, (∀ i, g i ∈ X.reach n) ∨
      n + 1 ≤ (Finset.univ.filter (fun i => g i ∈ X.reach n)).card := by
    intro n
    induction n with
    | zero =>
      right
      exact Finset.card_pos.mpr ⟨Rw.rootDart, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot0⟩⟩
    | succ n ih =>
      by_cases hall : ∀ i, g i ∈ X.reach (n + 1)
      · exact Or.inl hall
      right
      rcases ih with h | h
      · exact absurd (fun i => reach_mono (Nat.le_succ n) (h i)) hall
      · by_contra hlt
        have hsub : Finset.univ.filter (fun i => g i ∈ X.reach n) ⊆
            Finset.univ.filter (fun i => g i ∈ X.reach (n + 1)) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, reach_mono (Nat.le_succ n) hi.2⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hstay : ∀ i, g i ∈ X.reach (n + 1) → g i ∈ X.reach n := by
          intro i hi
          have hi' : i ∈ Finset.univ.filter (fun i => g i ∈ X.reach (n + 1)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          rw [← heq] at hi'
          exact (Finset.mem_filter.mp hi').2
        have hQ : ∀ w, g w ∈ X.reach n := by
          intro w
          refine forall_of_closed Rw.rotation.connected (Q := fun i => g i ∈ X.reach n) ?_
            (reach_mono (Nat.zero_le n) hroot0) w
          intro i hi
          refine ⟨hstay _ (hα n i hi), ?_, hσ n i hi, hσinv n i hi⟩
          rw [hαsymm]
          exact hstay _ (hα n i hi)
        exact hall fun i => reach_mono (Nat.le_succ n) (hQ i)
  have hle : (Finset.univ.filter (fun i => g i ∈ X.reach (2 * N))).card ≤ 2 * N := by
    calc _ ≤ (Finset.univ : Finset (Fin (2 * N))).card := Finset.card_filter_le _ _
      _ = 2 * N := by simp
  refine ⟨?_, ?_, ?_⟩
  · rcases key (2 * N) with h | h
    · intro x hx
      rw [← hrange] at hx
      obtain ⟨i, rfl⟩ := hx
      exact h i
    · omega
  · have hinj : Set.InjOn g Set.univ := fun a _ b _ hab => hginj hab
    have hcard : (X.hullDarts c ρ).encard = ((2 * N : ℕ) : ℕ∞) := by
      rw [← hrange, ← Set.image_univ, hinj.encard_image, ← Finset.coe_univ,
        Set.encard_coe_eq_coe_finsetCard, Finset.card_univ, Fintype.card_fin]
    exact hcard.le
  · rw [← hrange]
    exact Set.finite_range g

/-- On `X.IsWhiteHull h`, the white hull darts are at distance `≤ 2 |h|` from the root and there
are at most `2 |h|` of them. -/
theorem hull_bound {X : DartMap D Colour} (hX : X.IsWellFormed) {ρ : D}
    (hρ : X.root = some ρ) {h : ExposureBoundaryMap}
    (hh : (X.hullAt .white ρ).IsIsoTo (ballOf h)) :
    X.hullDarts .white ρ ⊆ X.reach (2 * hsize h) ∧
      (X.hullDarts .white ρ).encard ≤ ((2 * hsize h : ℕ) : ℕ∞) ∧
      (X.hullDarts .white ρ).Finite := by
  rcases h with _ | ⟨N, M⟩
  · obtain ⟨-, hd⟩ := hh
    have hd' : X.hullDarts .white ρ = ∅ := hd
    rw [hd']
    exact ⟨Set.empty_subset _, by simp, Set.finite_empty⟩
  · exact hull_subset_reach_raw hX hρ (c := .white) hh

/-! ### Ball isomorphisms -/

/-- A ball isomorphism of radius `R ≠ 0`, unpacked. -/
structure LocIso (X : DartMap D Colour) (Y : DartMap D' Colour) (R : ℕ) (f : D → D') :
    Prop where
  bij : Set.BijOn f (X.ballDarts R) (Y.ballDarts R)
  root : X.root.map f = Y.root
  edge : ∀ x ∈ X.ballDarts R, f (X.edge x) = Y.edge (f x)
  vertex : ∀ x ∈ X.ballDarts R,
    f (firstReturn X.vertex (X.ballDarts R) x) = firstReturn Y.vertex (Y.ballDarts R) (f x)
  deco : ∀ x ∈ X.ballDarts R, Y.deco (f x) = X.deco x

theorem locIso_of_isIsomorphic {X : DartMap D Colour} {Y : DartMap D' Colour} {R : ℕ}
    (hR : R ≠ 0) (h : (X.ball R).IsIsomorphic (Y.ball R)) : ∃ f, LocIso X Y R f := by
  obtain ⟨f, hf, hroot, hcomm⟩ := h
  refine ⟨f, hf, ?_, fun x hx => (hcomm x hx).1, fun x hx => (hcomm x hx).2.1,
    fun x hx => (hcomm x hx).2.2⟩
  simpa [DartMap.ball, DartMap.restrict, hR] using hroot

theorem ball_vertex_iterate_mem {X : DartMap D Colour} (hX : X.IsWellFormed) {R : ℕ} {x : D}
    (hx : x ∈ X.ballDarts R) (j : ℕ) : (X.ball R).vertex^[j] x ∈ X.ballDarts R := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (hX.isClosed.ball R).vertex_mem _ ih

section LocIso

variable {X : DartMap D Colour} {Y : DartMap D' Colour} {R : ℕ} {f : D → D'}

theorem LocIso.ball_iterate (hf : LocIso X Y R f) (hX : X.IsWellFormed) {x : D}
    (hx : x ∈ X.ballDarts R) (j : ℕ) :
    f ((X.ball R).vertex^[j] x) = (Y.ball R).vertex^[j] (f x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact hf.vertex _ (ball_vertex_iterate_mem hX hx j)

theorem LocIso.reach (hf : LocIso X Y R f) (hX : X.IsWellFormed) (hY : Y.IsWellFormed)
    {n : ℕ} (hn : n < R) {x : D} (hx : x ∈ X.reach n) : f x ∈ Y.reach n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨-, ρ, hρ, j, hj⟩ := (mem_reach_zero X x).mp hx
    have hρ0 : ρ ∈ X.reach 0 := (mem_reach_zero X ρ).mpr ⟨hX.root_mem ρ hρ, ρ, hρ, 0, rfl⟩
    have hYρ : Y.root = some (f ρ) := by rw [← hf.root, hρ]; rfl
    have hfρ0 : f ρ ∈ Y.reach 0 :=
      (mem_reach_zero Y _).mpr ⟨hY.root_mem _ hYρ, f ρ, hYρ, 0, rfl⟩
    refine (mem_reach_zero Y (f x)).mpr ⟨?_, f ρ, hYρ, j, ?_⟩
    · exact ((mem_ballDarts Y R _).mp (hf.bij.mapsTo (mem_ballDarts_of_reach hx hn))).1
    · rw [← hj, ← ball_vertex_iterate hX hρ0 hn j,
        hf.ball_iterate hX (mem_ballDarts_of_reach hρ0 hn) j, ball_vertex_iterate hY hfρ0 hn j]
  | succ n ih =>
    rcases (mem_reach_succ X n x).mp hx with hx' | ⟨-, x', hx', j, hj⟩
    · exact (mem_reach_succ Y n _).mpr (Or.inl (ih (by omega) hx'))
    · have hfx' := ih (by omega) hx'
      have he : X.edge x' ∈ X.reach (n + 1) := reach_edge hX hx'
      have hfe : f (X.edge x') = Y.edge (f x') :=
        hf.edge x' (mem_ballDarts_of_reach hx' (by omega))
      refine (mem_reach_succ Y n _).mpr (Or.inr ⟨?_, f x', hfx', j, ?_⟩)
      · exact ((mem_ballDarts Y R _).mp (hf.bij.mapsTo (mem_ballDarts_of_reach hx hn))).1
      · rw [← hj, ← ball_vertex_iterate hX he hn j,
          hf.ball_iterate hX (mem_ballDarts_of_reach he hn) j, hfe,
          ball_vertex_iterate hY (reach_edge hY hfx') hn j]

theorem LocIso.vertex_iterate (hf : LocIso X Y R f) (hX : X.IsWellFormed) (hY : Y.IsWellFormed)
    {n : ℕ} (hn : n < R) {x : D} (hx : x ∈ X.reach n) (j : ℕ) :
    f (X.vertex^[j] x) = Y.vertex^[j] (f x) := by
  rw [← ball_vertex_iterate hX hx hn j, hf.ball_iterate hX (mem_ballDarts_of_reach hx hn) j,
    ball_vertex_iterate hY (hf.reach hX hY hn hx) hn j]

theorem LocIso.face (hf : LocIso X Y R f) (hX : X.IsWellFormed) (hY : Y.IsWellFormed)
    {n : ℕ} (hn : n + 1 < R) {x : D} (hx : x ∈ X.reach n) : f (X.face x) = Y.face (f x) := by
  have he := reach_edge hX hx
  have h1 := hf.vertex_iterate hX hY hn he 1
  rw [hf.edge x (mem_ballDarts_of_reach hx (by omega))] at h1
  exact h1

theorem LocIso.interfaceLetter (hf : LocIso X Y R f) (hX : X.IsWellFormed)
    (hY : Y.IsWellFormed) {n : ℕ} (hn : n + 2 < R) {x : D} (hx : x ∈ X.reach n) :
    Y.interfaceLetter (f x) = X.interfaceLetter x := by
  have h1 := reach_face hX hx
  have h2 := reach_edge hX h1
  show Y.deco (Y.edge (Y.face (f x))) = X.deco (X.edge (X.face x))
  rw [← hf.face hX hY (by omega) hx, ← hf.edge _ (mem_ballDarts_of_reach h1 (by omega)),
    hf.deco _ (mem_ballDarts_of_reach h2 (by omega))]

theorem LocIso.interfaceNext (hf : LocIso X Y R f) (hX : X.IsWellFormed) (hY : Y.IsWellFormed)
    {n : ℕ} (hn : n + 3 < R) {x : D} (hx : x ∈ X.reach n) :
    f (X.interfaceNext x) = Y.interfaceNext (f x) := by
  have h1 := reach_face hX hx
  have h2 := reach_face hX h1
  have hl := hf.interfaceLetter hX hY (by omega) hx
  unfold DartMap.interfaceNext
  rw [hl]
  split_ifs
  · rw [hf.edge _ (mem_ballDarts_of_reach h1 (by omega)), hf.face hX hY (by omega) hx]
  · rw [hf.edge _ (mem_ballDarts_of_reach h2 (by omega)), hf.face hX hY (by omega) h1,
      hf.face hX hY (by omega) hx]

theorem LocIso.iterate_interfaceNext (hf : LocIso X Y R f) (hX : X.IsWellFormed)
    (hY : Y.IsWellFormed) {ρ : D} (hρ : ρ ∈ X.reach 0) {k : ℕ} (hk : 3 * k < R) :
    f (X.interfaceNext^[k] ρ) = Y.interfaceNext^[k] (f ρ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega)]
    exact hf.interfaceNext hX hY (by omega) (iterate_interfaceNext_reach hX hρ k)

end LocIso

/-! ### Transport of the white hull -/

/-- The data of the transport: a ball isomorphism `f` of radius `R` mapping the periodic interface
`dX` of `X` onto the interface `dY` of `Y`, the interface and the white hull of `X` being at
distance `≤ K` from the root, with `K + 4 < R`. -/
structure Ctx (X : DartMap D Colour) (Y : DartMap D' Colour) (R : ℕ) (f : D → D')
    (dX : ℕ → D) (dY : ℕ → D') (p p' K : ℕ) : Prop where
  hX : X.IsColTri
  hY : Y.IsColTri
  iso : LocIso X Y R f
  cX : IsCycle X dX p
  cY : IsCycle Y dY p'
  rootX : X.root = some (dX 0)
  rootY : Y.root = some (dY 0)
  hd : ∀ k, f (dX k) = dY k
  dreach : ∀ k, dX k ∈ X.reach K
  hull : X.hullDarts .white (dX 0) ⊆ X.reach K
  hK : K + 4 < R

section Ctx

variable {X : DartMap D Colour} {Y : DartMap D' Colour} {R : ℕ} {f : D → D'} {dX : ℕ → D}
  {dY : ℕ → D'} {p p' K : ℕ}

theorem Ctx.ballDarts (C : Ctx X Y R f dX dY p p' K) {n : ℕ} (hn : n ≤ K + 3) {x : D}
    (hx : x ∈ X.reach n) : x ∈ X.ballDarts R :=
  mem_ballDarts_of_reach hx (by have := C.hK; omega)

theorem Ctx.face_d (C : Ctx X Y R f dX dY p p' K) (k : ℕ) :
    f (X.face (dX k)) = Y.face (dY k) := by
  rw [C.iso.face C.hX.1 C.hY.1 (by have := C.hK; omega) (C.dreach k), C.hd k]

theorem Ctx.face2_d (C : Ctx X Y R f dX dY p p' K) (k : ℕ) :
    f (X.face (X.face (dX k))) = Y.face (Y.face (dY k)) := by
  rw [C.iso.face C.hX.1 C.hY.1 (n := K + 1) (by have := C.hK; omega)
    (reach_face C.hX.1 (C.dreach k)), C.face_d k]

theorem Ctx.edge_d (C : Ctx X Y R f dX dY p p' K) (k : ℕ) :
    f (X.edge (dX k)) = Y.edge (dY k) := by
  rw [C.iso.edge _ (C.ballDarts (by omega) (C.dreach k)), C.hd k]

theorem Ctx.letter_d (C : Ctx X Y R f dX dY p p' K) (k : ℕ) :
    Y.interfaceLetter (dY k) = X.interfaceLetter (dX k) := by
  rw [← C.hd k]
  exact C.iso.interfaceLetter C.hX.1 C.hY.1 (by have := C.hK; omega) (C.dreach k)

theorem Ctx.gam_iff (C : Ctx X Y R f dX dY p p' K) {a : D} (ha : a ∈ X.ballDarts R) :
    f a ∈ gam Y.edge dY ↔ a ∈ gam X.edge dX := by
  constructor
  · rintro ⟨k, hk | hk⟩
    · refine ⟨k, Or.inl (C.iso.bij.injOn ha (C.ballDarts (by omega) (C.dreach k)) ?_)⟩
      rw [hk, C.hd k]
    · refine ⟨k, Or.inr (C.iso.bij.injOn ha
        (C.ballDarts (n := K + 1) (by omega) (reach_edge C.hX.1 (C.dreach k))) ?_)⟩
      rw [hk, C.edge_d k]
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k, Or.inl (by rw [hk, C.hd k])⟩
    · exact ⟨k, Or.inr (by rw [hk, C.edge_d k])⟩

theorem Ctx.triSet_iff (C : Ctx X Y R f dX dY p p' K) {a : D} (ha : a ∈ X.ballDarts R) :
    f a ∈ triSet Y dY ↔ a ∈ triSet X dX := by
  have h0 : ∀ k, dX k ∈ X.ballDarts R := fun k => C.ballDarts (by omega) (C.dreach k)
  have h1 : ∀ k, X.face (dX k) ∈ X.ballDarts R := fun k =>
    C.ballDarts (n := K + 1) (by omega) (reach_face C.hX.1 (C.dreach k))
  have h2 : ∀ k, X.face (X.face (dX k)) ∈ X.ballDarts R := fun k =>
    C.ballDarts (n := K + 1 + 1) (by omega) (reach_face C.hX.1 (reach_face C.hX.1 (C.dreach k)))
  constructor
  · rintro ⟨k, hk | hk | hk⟩
    · exact ⟨k, Or.inl (C.iso.bij.injOn ha (h0 k) (by rw [hk, C.hd k]))⟩
    · exact ⟨k, Or.inr (Or.inl (C.iso.bij.injOn ha (h1 k) (by rw [hk, C.face_d k])))⟩
    · exact ⟨k, Or.inr (Or.inr (C.iso.bij.injOn ha (h2 k) (by rw [hk, C.face2_d k])))⟩
  · rintro ⟨k, hk | hk | hk⟩
    · exact ⟨k, Or.inl (by rw [hk, C.hd k])⟩
    · exact ⟨k, Or.inr (Or.inl (by rw [hk, C.face_d k]))⟩
    · exact ⟨k, Or.inr (Or.inr (by rw [hk, C.face2_d k]))⟩

theorem Ctx.third_iff (C : Ctx X Y R f dX dY p p' K) {a : D} (ha : a ∈ X.ballDarts R) :
    (∃ k, Y.interfaceLetter (dY k) = .white ∧ f a = Y.face (Y.face (dY k))) ↔
      (∃ k, X.interfaceLetter (dX k) = .white ∧ a = X.face (X.face (dX k))) := by
  have h2 : ∀ k, X.face (X.face (dX k)) ∈ X.ballDarts R := fun k =>
    C.ballDarts (n := K + 1 + 1) (by omega) (reach_face C.hX.1 (reach_face C.hX.1 (C.dreach k)))
  constructor
  · rintro ⟨k, hl, hk⟩
    refine ⟨k, by rw [← C.letter_d k]; exact hl, C.iso.bij.injOn ha (h2 k) ?_⟩
    rw [hk, C.face2_d k]
  · rintro ⟨k, hl, hk⟩
    refine ⟨k, by rw [C.letter_d k]; exact hl, ?_⟩
    rw [hk, C.face2_d k]

theorem Ctx.W_reach (C : Ctx X Y R f dX dY p p' K) {a : D}
    (ha : Relation.ReflTransGen (walkStep X (gam X.edge dX)) (dX 0) a) :
    a ∈ X.reach (K + 2) := by
  have had : a ∈ X.darts := walk_mem (C.cX.mem 0) ha
  by_cases hT : a ∈ triSet X dX
  · obtain ⟨k, hk | hk | hk⟩ := hT
    · rw [hk]
      exact reach_mono (by omega) (C.dreach k)
    · rw [hk]
      exact reach_mono (by omega) (reach_face C.hX.1 (C.dreach k))
    · rw [hk]
      exact reach_mono (by omega) (reach_face C.hX.1 (reach_face C.hX.1 (C.dreach k)))
  · have hH : a ∈ X.hullDarts .white (dX 0) :=
      (mem_hullDarts_iff C.hX C.cX C.rootX a).mpr ⟨had, ha, Or.inl hT⟩
    exact reach_mono (by omega) (C.hull hH)

theorem Ctx.W_fwd (C : Ctx X Y R f dX dY p p' K) {a : D}
    (ha : Relation.ReflTransGen (walkStep X (gam X.edge dX)) (dX 0) a) :
    Relation.ReflTransGen (walkStep Y (gam Y.edge dY)) (dY 0) (f a) := by
  induction ha with
  | refl => rw [C.hd 0]
  | @tail b c hb hbc ih =>
    have hbR := C.W_reach hb
    have hcR := C.W_reach (hb.tail hbc)
    have hbB : b ∈ X.ballDarts R := C.ballDarts (by omega) hbR
    have hfb : f b ∈ Y.darts :=
      reach_subset_darts Y _ (C.iso.reach C.hX.1 C.hY.1 (by have := C.hK; omega) hbR)
    have hfc : f c ∈ Y.darts :=
      reach_subset_darts Y _ (C.iso.reach C.hX.1 C.hY.1 (by have := C.hK; omega) hcR)
    refine ih.tail ⟨hfb, hfc, ?_⟩
    obtain ⟨-, -, hs⟩ := hbc
    rcases hs with ⟨hbΓ, hc⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨fun h => hbΓ ((C.gam_iff hbB).mp h), ?_⟩
      rw [hc]
      exact C.iso.edge b hbB
    · refine Or.inr (Or.inl ⟨j, ?_⟩)
      rw [← hj]
      exact (C.iso.vertex_iterate C.hX.1 C.hY.1 (by have := C.hK; omega) hbR j).symm
    · refine Or.inr (Or.inr ⟨j, ?_⟩)
      rw [← hj]
      exact (C.iso.vertex_iterate C.hX.1 C.hY.1 (by have := C.hK; omega) hcR j).symm

theorem Ctx.W_bwd (C : Ctx X Y R f dX dY p p' K) {y : D'}
    (hy : Relation.ReflTransGen (walkStep Y (gam Y.edge dY)) (dY 0) y) :
    ∃ a, Relation.ReflTransGen (walkStep X (gam X.edge dX)) (dX 0) a ∧ f a = y := by
  induction hy with
  | refl => exact ⟨dX 0, .refl, C.hd 0⟩
  | @tail y z _ hyz ih =>
    obtain ⟨a, ha, hay⟩ := ih
    have haR := C.W_reach ha
    have haB : a ∈ X.ballDarts R := C.ballDarts (by omega) haR
    have had : a ∈ X.darts := reach_subset_darts X _ haR
    obtain ⟨-, hz, hs⟩ := hyz
    have hsv : ∀ j, ∃ b, Relation.ReflTransGen (walkStep X (gam X.edge dX)) (dX 0) b ∧
        f b = Y.vertex^[j] y := fun j =>
      ⟨X.vertex^[j] a, ha.tail (walkStep_sameVertex C.hX.1 had ⟨j, rfl⟩).1, by
        rw [← hay]
        exact C.iso.vertex_iterate C.hX.1 C.hY.1 (by have := C.hK; omega) haR j⟩
    rcases hs with ⟨hyΓ, hz'⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · have haΓ : a ∉ gam X.edge dX := fun h =>
        hyΓ (by rw [← hay]; exact (C.gam_iff haB).mpr h)
      refine ⟨X.edge a, ha.tail (walkStep_edge C.hX.1 had haΓ), ?_⟩
      rw [hz', ← hay]
      exact C.iso.edge a haB
    · rw [← hj]
      exact hsv j
    · obtain ⟨j', hj'⟩ := sameVertex_symm' C.hY.1 hz ⟨j, hj⟩
      rw [← hj']
      exact hsv j'

theorem Ctx.hmem (C : Ctx X Y R f dX dY p p' K) {a : D} (ha : a ∈ X.ballDarts R) :
    a ∈ X.hullDarts .white (dX 0) ↔ f a ∈ Y.hullDarts .white (dY 0) := by
  rw [mem_hullDarts_iff C.hX C.cX C.rootX, mem_hullDarts_iff C.hY C.cY C.rootY,
    C.triSet_iff ha, C.third_iff ha]
  constructor
  · rintro ⟨-, hW, hT⟩
    exact ⟨((mem_ballDarts Y R _).mp (C.iso.bij.mapsTo ha)).1, C.W_fwd hW, hT⟩
  · rintro ⟨-, hW, hT⟩
    obtain ⟨a', ha', hfa'⟩ := C.W_bwd hW
    have hB' : a' ∈ X.ballDarts R := C.ballDarts (by omega) (C.W_reach ha')
    have heq : a' = a := C.iso.bij.injOn hB' ha hfa'
    rw [← heq] at hT ⊢
    exact ⟨reach_subset_darts X _ (C.W_reach ha'), ha', hT⟩

theorem Ctx.hullRoot_map (C : Ctx X Y R f dX dY p p' K) :
    (X.hullRoot .white (dX 0)).map f = Y.hullRoot .white (dY 0) := by
  classical
  have hρ0 : dX 0 ∈ X.reach 0 :=
    (mem_reach_zero X _).mpr ⟨C.cX.mem 0, dX 0, C.rootX, 0, rfl⟩
  have hiter (n : ℕ) : f (X.vertex^[n] (dX 0)) = Y.vertex^[n] (dY 0) := by
    rw [← C.hd 0]
    exact C.iso.vertex_iterate C.hX.1 C.hY.1 (by have := C.hK; omega) hρ0 n
  have hB (n : ℕ) : X.vertex^[n] (dX 0) ∈ X.ballDarts R :=
    C.ballDarts (by omega) (reach_vertex_iterate C.hX.1 hρ0 n)
  have hmem (n : ℕ) : X.vertex^[n] (dX 0) ∈ X.hullDarts .white (dX 0) ↔
      Y.vertex^[n] (dY 0) ∈ Y.hullDarts .white (dY 0) := by
    rw [← hiter n]
    exact C.hmem (hB n)
  have hp : Function.minimalPeriod X.vertex (dX 0) =
      Function.minimalPeriod Y.vertex (dY 0) := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    constructor
    · intro hn
      show Y.vertex^[n] (dY 0) = dY 0
      rw [← hiter n, hn, C.hd 0]
    · intro hn
      show X.vertex^[n] (dX 0) = dX 0
      apply C.iso.bij.injOn (hB n) (hB 0)
      rw [hiter n, hn]
      exact (C.hd 0).symm
  have hfind : Nat.findGreatest (fun j => X.vertex^[j] (dX 0) ∈ X.hullDarts .white (dX 0))
      (Function.minimalPeriod X.vertex (dX 0) - 1) =
      Nat.findGreatest (fun j => Y.vertex^[j] (dY 0) ∈ Y.hullDarts .white (dY 0))
      (Function.minimalPeriod Y.vertex (dY 0) - 1) := by
    rw [← hp]
    apply le_antisymm
    · exact Nat.findGreatest_mono_left (fun n hn => (hmem n).mp hn) _
    · exact Nat.findGreatest_mono_left (fun n hn => (hmem n).mpr hn) _
  unfold DartMap.hullRoot
  dsimp only
  rw [hfind]
  simp only [hmem]
  split_ifs with h
  · simp only [Option.map_some, hiter]
  · rfl

theorem Ctx.map_firstReturn (C : Ctx X Y R f dX dY p p' K) {a : D}
    (ha : a ∈ X.hullDarts .white (dX 0)) :
    f (firstReturn X.vertex (X.hullDarts .white (dX 0)) a) =
      firstReturn Y.vertex (Y.hullDarts .white (dY 0)) (f a) := by
  have haR : a ∈ X.reach K := C.hull ha
  obtain ⟨q, hq, hqa⟩ := C.hX.1.vertex_periodic a ha.1
  have hex : ∃ k : ℕ, X.vertex^[k + 1] a ∈ X.hullDarts .white (dX 0) :=
    ⟨q - 1, by rwa [Nat.sub_add_cancel hq, hqa]⟩
  obtain ⟨k, hk, hkS, hmin, heq⟩ := firstReturn_spec hex
  have hiter (n : ℕ) : f (X.vertex^[n] a) = Y.vertex^[n] (f a) :=
    C.iso.vertex_iterate C.hX.1 C.hY.1 (by have := C.hK; omega) haR n
  have hmem (n : ℕ) : X.vertex^[n] a ∈ X.hullDarts .white (dX 0) ↔
      Y.vertex^[n] (f a) ∈ Y.hullDarts .white (dY 0) := by
    rw [← hiter n]
    exact C.hmem (C.ballDarts (by omega) (reach_vertex_iterate C.hX.1 haR n))
  have hY' : firstReturn Y.vertex (Y.hullDarts .white (dY 0)) (f a) = Y.vertex^[k] (f a) :=
    firstReturn_eq_iterate hk ((hmem k).mp hkS) fun j hj hjk hjS =>
      hmin j hj hjk ((hmem j).mpr hjS)
  rw [heq, hY', hiter k]

/-- The ball isomorphism restricts to an isomorphism of the white hulls. -/
theorem Ctx.hull_iso (C : Ctx X Y R f dX dY p p' K) :
    (X.hullAt .white (dX 0)).IsIsomorphic (Y.hullAt .white (dY 0)) := by
  have hB : ∀ a ∈ X.hullDarts .white (dX 0), a ∈ X.ballDarts R := fun a ha =>
    C.ballDarts (by omega) (C.hull ha)
  refine ⟨f, ⟨?_, ?_, ?_⟩, C.hullRoot_map,
    fun a ha => ⟨C.iso.edge a (hB a ha), C.map_firstReturn ha, rfl⟩⟩
  · intro a ha
    exact (C.hmem (hB a ha)).mp ha
  · exact C.iso.bij.injOn.mono hB
  · intro y hy
    have hy' := (mem_hullDarts_iff C.hY C.cY C.rootY y).mp hy
    obtain ⟨a, ha, rfl⟩ := C.W_bwd hy'.2.1
    exact ⟨a, (C.hmem (C.ballDarts (by omega) (C.W_reach ha))).mpr hy, rfl⟩

end Ctx

/-! ### The event is transported by ball isomorphisms -/

/-- One direction of the locality of the hull event. -/
theorem forward {X : DartMap D Colour} {Y : DartMap D' Colour} (hX : X.IsColTri)
    (hY : Y.IsColTri) {h : ExposureBoundaryMap} {m R : ℕ} (hR : radius h m ≤ R) {f : D → D'}
    (hf : LocIso X Y R f) (hev : X.IsNice ∧ X.IsWhiteHull h ∧ X.blackPerimeter = (m : ℕ∞)) :
    Y.IsNice ∧ Y.IsWhiteHull h ∧ Y.blackPerimeter = (m : ℕ∞) := by
  have hR' : 8 * hsize h + 3 * m + 10 ≤ R := hR
  obtain ⟨hn, hh, hm⟩ := hev
  obtain ⟨ρ, hρ, hρd, hρw, hρb⟩ := hn
  have hn : X.IsNice := ⟨ρ, hρ, hρd, hρw, hρb⟩
  have hρ0 : ρ ∈ X.reach 0 := (mem_reach_zero X ρ).mpr ⟨hρd, ρ, hρ, 0, rfl⟩
  have hρB : ρ ∈ X.ballDarts R := mem_ballDarts_of_reach hρ0 (by omega)
  have hYρ : Y.root = some (f ρ) := by rw [← hf.root, hρ]; rfl
  have hnY : Y.IsNice := by
    refine ⟨f ρ, hYρ, hY.1.root_mem _ hYρ, ?_, ?_⟩
    · rw [hf.deco ρ hρB, hρw]
    · rw [← hf.edge ρ hρB, hf.deco _ (mem_ballDarts_of_reach (reach_edge hX.1 hρ0) (by omega)),
        hρb]
  -- the white hull of `X`
  have hwX : X.whiteHull = X.hullAt .white ρ := by simp [DartMap.whiteHull, hρ]
  have hwY : Y.whiteHull = Y.hullAt .white (f ρ) := by simp [DartMap.whiteHull, hYρ]
  have hhX : (X.hullAt .white ρ).IsIsoTo (ballOf h) := by rw [← hwX]; exact hh
  obtain ⟨hHreach, hHcard, hHfin⟩ := hull_bound hX.1 hρ hhX
  have hfin : 0 < Function.minimalPeriod X.interfaceNext ρ :=
    DartMap.interface_periodic hX hn hρ (Or.inl (by rw [hwX]; exact hHfin))
  obtain ⟨p, hp⟩ : ∃ p, Function.minimalPeriod X.interfaceNext ρ = p := ⟨_, rfl⟩
  have hpos : 0 < p := by rw [← hp]; exact hfin
  -- the period is bounded
  obtain ⟨hcw, hcb⟩ := DartMap.necklaceWord_count hX hn hρ hfin
  have hlen : X.necklaceWord.length = p := by
    simp only [DartMap.necklaceWord, hρ, List.length_map, List.length_range, hp]
  have hwp : X.whitePerimeter ≤ ((2 * hsize h : ℕ) : ℕ∞) := by
    simp only [DartMap.whitePerimeter, hρ, DartMap.hullPerimeterAt]
    exact (Set.encard_le_encard fun d hd => hd.1).trans hHcard
  have hcw' : X.necklaceWord.count .white ≤ 2 * hsize h := by
    have h1 : ((X.necklaceWord.count .white : ℕ) : ℕ∞) ≤ ((2 * hsize h : ℕ) : ℕ∞) := by
      rw [hcw]; exact hwp
    exact_mod_cast h1
  have hcb' : X.necklaceWord.count .black = m := by
    have h1 : ((X.necklaceWord.count .black : ℕ) : ℕ∞) = (m : ℕ∞) := by rw [hcb, hm]
    exact_mod_cast h1
  have hpb : p ≤ 2 * hsize h + m := by
    have := count_white_add_count_black X.necklaceWord
    omega
  -- the interface of `Y` is the image of the interface of `X`
  have hdR : ∀ k, X.interfaceNext^[k] ρ ∈ X.reach (3 * p) := by
    intro k
    have e : X.interfaceNext^[k % p] ρ = X.interfaceNext^[k] ρ := by
      rw [← hp]
      exact Function.iterate_mod_minimalPeriod_eq
    rw [← e]
    exact reach_mono (by have := Nat.mod_lt k hpos; omega)
      (iterate_interfaceNext_reach hX.1 hρ0 (k % p))
  have hdB : ∀ k, X.interfaceNext^[k] ρ ∈ X.ballDarts R := fun k =>
    mem_ballDarts_of_reach (hdR k) (by omega)
  have hd_le : ∀ k ≤ p, f (X.interfaceNext^[k] ρ) = Y.interfaceNext^[k] (f ρ) := fun k hk =>
    hf.iterate_interfaceNext hX.1 hY.1 hρ0 (by omega)
  have hYper : Function.IsPeriodicPt Y.interfaceNext p (f ρ) := by
    show Y.interfaceNext^[p] (f ρ) = f ρ
    rw [← hd_le p le_rfl]
    congr 1
    rw [← hp]
    exact Function.iterate_minimalPeriod
  have hd_all : ∀ k, f (X.interfaceNext^[k] ρ) = Y.interfaceNext^[k] (f ρ) := by
    intro k
    have e : X.interfaceNext^[k % p] ρ = X.interfaceNext^[k] ρ := by
      rw [← hp]
      exact Function.iterate_mod_minimalPeriod_eq
    rw [← hYper.iterate_mod_apply k, ← e]
    exact hd_le _ (Nat.mod_lt _ hpos).le
  have hpY : Function.minimalPeriod Y.interfaceNext (f ρ) = p := by
    rw [← hp, eq_comm, Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    show X.interfaceNext^[n] ρ = ρ ↔ Y.interfaceNext^[n] (f ρ) = f ρ
    rw [← hd_all n]
    exact ⟨fun h => by rw [h], fun h => hf.bij.injOn (hdB n) hρB h⟩
  have hfinY : 0 < Function.minimalPeriod Y.interfaceNext (f ρ) := by rw [hpY]; exact hpos
  have cX := isCycle_iterate hX hn hρ hfin
  rw [hp] at cX
  have cY := isCycle_iterate hY hnY hYρ hfinY
  rw [hpY] at cY
  -- the black perimeter
  have hword : Y.necklaceWord = X.necklaceWord := by
    simp only [DartMap.necklaceWord, hρ, hYρ, hp, hpY]
    apply List.map_congr_left
    intro k _
    show Y.interfaceLetter (Y.interfaceNext^[k] (f ρ)) = X.interfaceLetter (X.interfaceNext^[k] ρ)
    rw [← hd_all k]
    exact hf.interfaceLetter hX.1 hY.1 (by omega) (hdR k)
  have hbY : Y.blackPerimeter = (m : ℕ∞) := by
    rw [← (DartMap.necklaceWord_count hY hnY hYρ hfinY).2, hword, hcb, hm]
  -- the white hull
  have C : Ctx X Y R f (fun k => X.interfaceNext^[k] ρ) (fun k => Y.interfaceNext^[k] (f ρ))
      p p (2 * hsize h + 3 * p) :=
    { hX := hX, hY := hY, iso := hf, cX := cX, cY := cY, rootX := hρ, rootY := hYρ,
      hd := hd_all, dreach := fun k => reach_mono (by omega) (hdR k),
      hull := fun x hx => reach_mono (by omega) (hHreach hx),
      hK := by omega }
  have hiso : (X.hullAt .white ρ).IsIsomorphic (Y.hullAt .white (f ρ)) := C.hull_iso
  refine ⟨hnY, ?_, hbY⟩
  show Y.whiteHull.IsIsoTo (ballOf h)
  rw [hwY]
  exact hiso.isIsoTo hhX

end Proofs.HullLocality

namespace DartMap

/-- **Locality of the hull event (IF-9).** The event `{nice, H° = h, #∂H• = m}` on coloured
triangulations is determined by the ball of radius `8 |h| + 3 m + 10`. -/
theorem hullEvent_local (h : ExposureBoundaryMap) (m : ℕ) :
    ∃ R : ℕ, ∀ (D D' : Type) (X : DartMap D Colour) (Y : DartMap D' Colour),
      X.IsColTri → Y.IsColTri → (X.ball R).IsIsomorphic (Y.ball R) →
      ((X.IsNice ∧ X.IsWhiteHull h ∧ X.blackPerimeter = (m : ℕ∞)) ↔
        (Y.IsNice ∧ Y.IsWhiteHull h ∧ Y.blackPerimeter = (m : ℕ∞))) := by
  refine ⟨Proofs.HullLocality.radius h m, fun D D' X Y hX hY hiso => ?_⟩
  have hR0 : Proofs.HullLocality.radius h m ≠ 0 := by
    unfold Proofs.HullLocality.radius
    omega
  obtain ⟨f, hf⟩ := Proofs.HullLocality.locIso_of_isIsomorphic hR0 hiso
  constructor
  · exact Proofs.HullLocality.forward hX hY le_rfl hf
  · intro hev
    obtain ⟨ρ', hρ', -⟩ := hev.1
    have hne : Nonempty D := by
      cases hXr : X.root with
      | none =>
        have h0 := hf.root
        rw [hXr, hρ'] at h0
        simp at h0
      | some ρ => exact ⟨ρ⟩
    obtain ⟨g, hg⟩ := Proofs.HullLocality.locIso_of_isIsomorphic hR0
      (hiso.symm (hX.1.isClosed.ball _))
    exact Proofs.HullLocality.forward hY hX le_rfl hg hev

end DartMap

end PercolationLooptrees
