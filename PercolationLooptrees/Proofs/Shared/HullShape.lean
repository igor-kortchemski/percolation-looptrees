module

public import PercolationLooptrees.Proofs.Shared.InterfaceCount
public import PercolationLooptrees.Proofs.Shared.TriangulationLimit
public import PercolationLooptrees.Proofs.Shared.LibraryBridge
public import PercolationLooptrees.Defs.UIPT
public import BGW.RandomMaps.Scoop

/-!
# Finite hulls are hull-shaped (IF-5)

Let `X` be a nicely percolated coloured triangulation (`DartMap.IsColTri`, `DartMap.IsNice`) whose
white hull is finite. Then the coloured white hull is a finite coloured triangulation with
boundary (or the vertex map `†`), whose boundary vertices are white and whose perimeter is the
white perimeter of `X` (`DartMap.whiteHull_isHullShaped`); the black version follows by colour
flip and root reversal (`DartMap.blackHull_isHullShaped`). For finite coloured triangulations of
the sphere this identifies `IsWhiteHull` with the shape of the classified coloured hull
(`BallType.isWhiteHull_iff_whiteHullColoured_shape`, `BallType.isWhiteHull_imp`).

Proof. Write `S` for the hull darts, `σ_S` for the first return of the rotation to `S` and
`ψ = σ_S ∘ α` for the face map of the hull.

* *Connectivity.* Every hull dart is reached from the hull root in the induced map: darts at
  cluster vertices by induction along cluster paths, and the other hull darts (whose faces are not
  exterior) by following a path of `X` from the root dart, along which non-exterior darts are
  joined to each other or to cluster darts (`hull_connected`). If the hull root is `none`, the
  hull is therefore empty.
* *Planarity.* A large ball of `X` is a library map, so the submap planarity theorem (DM-3)
  applies to the hull after transport (`exists_isIsoTo_restrict`).
* *Faces.* On a dart with non-exterior face, `ψ` is the face map of `X`: these faces are the
  triangles of `X`. On exterior hull darts, `ψ` preserves exteriority (`hullFace_exterior`), and
  the reversed edge of the hull root is exterior. By IF-3 (`DartMap.exteriorWhiteHullDarts_eq`)
  the exterior hull darts are the darts `φ² d_k` of the white letters of the interface walk
  `d_k`, and `ψ (φ² d_K) = φ² d_J` for the previous white letter `J` (`hullFace_cycle`): all of
  them lie in one `ψ`-orbit, the external face, whose degree is the perimeter.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees.Proofs.HullShape

open SubmapPlanar (firstReturn_spec firstReturn_eq_iterate exists_iterate_succ_mem firstReturn_mem
  mem_reach_zero mem_reach_succ reach_subset_darts sameCycle_iterate)
open InterfaceCount (face_mem deco_of_inCluster nice_root vertex_edge_ff deco_vertex_iterate
  reach_mono mem_ballDarts_of_reach IsCycle isCycle_iterate cycle_edge_next white_boundary_cluster
  whiteCluster_cycle whiteExterior_cycle)

/-! ### Iterates and first returns -/

section FirstReturn

variable {D : Type}

theorem iterate_add_one_apply (f : D → D) (n : ℕ) (x : D) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem iterate_add_one_apply' (f : D → D) (n : ℕ) (x : D) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem iterate_semiconj {E : Type} {f : E → E} {g : D → D} {h : E → D}
    (hc : ∀ x, h (f x) = g (h x)) (n : ℕ) (x : E) : h (f^[n] x) = g^[n] (h x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_add_one_apply', iterate_add_one_apply', hc, ih]

/-- The first return is an iterate. -/
theorem exists_iterate_eq_firstReturn (f : D → D) (S : Set D) (x : D) :
    ∃ k, firstReturn f S x = f^[k] x := by
  classical
  unfold firstReturn
  split
  · exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩

/-- An iterate of `f` landing in `S` is an iterate of the first return to `S`. -/
theorem exists_iterate_firstReturn (f : D → D) (S : Set D) :
    ∀ (k : ℕ) (y : D), f^[k] y ∈ S → ∃ j, (firstReturn f S)^[j] y = f^[k] y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact ⟨0, rfl⟩
    · obtain ⟨k1, hk1, -, hmin, heq⟩ := firstReturn_spec (f := f) (S := S) (x := y)
        ⟨k - 1, by rwa [Nat.sub_add_cancel hpos]⟩
      have hle : k1 ≤ k := by
        by_contra hlt
        exact hmin k hpos (not_le.mp hlt) hk
      have hk' : f^[k - k1] (f^[k1] y) ∈ S := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        exact hk
      obtain ⟨j, hj⟩ := ih (k - k1) (by omega) (f^[k1] y) hk'
      refine ⟨j + 1, ?_⟩
      rw [iterate_add_one_apply, heq, hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]

/-- The cycle through a point of a finite permutation has cardinality its minimal period. -/
theorem minimalPeriod_eq_natCard_sameCycle {E : Type} [Finite E] (p : Equiv.Perm E) (d : E) :
    Function.minimalPeriod p d = Nat.card {e // p.SameCycle d e} := by
  let e : MulAction.orbit (Subgroup.zpowers p) d ≃ {x // p.SameCycle d x} :=
    Equiv.subtypeEquivRight fun x => by
      constructor
      · intro hx
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hx
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp g.2
        refine ⟨z, ?_⟩
        rw [← hg]
        change (p ^ z) d = (g : Equiv.Perm E) d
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

theorem orbit_eq_orbit_iff' {E : Type} {f : Equiv.Perm E} {x y : E} :
    orbit f x = orbit f y ↔ f.SameCycle x y := by
  rw [orbit_eq_mk, orbit_eq_mk, Quotient.eq]
  exact Iff.rfl

end FirstReturn

/-! ### Reach sets -/

section Reach

variable {D β : Type}

theorem vertex_iterate_mem {Y : DartMap D β} (hY : Y.IsWellFormed) {d : D} (hd : d ∈ Y.darts)
    (n : ℕ) : Y.vertex^[n] d ∈ Y.darts := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [iterate_add_one_apply']
    exact hY.vertex_mem _ ih

theorem reach_iterate {Y : DartMap D β} {n : ℕ} {y : D} (hy : y ∈ Y.reach n) (j : ℕ)
    (hj : Y.vertex^[j] y ∈ Y.darts) : Y.vertex^[j] y ∈ Y.reach n := by
  induction n generalizing y with
  | zero =>
    obtain ⟨-, r, hr, k, hk⟩ := (mem_reach_zero Y y).mp hy
    exact (mem_reach_zero Y _).mpr ⟨hj, r, hr, j + k, by rw [Function.iterate_add_apply, hk]⟩
  | succ n ih =>
    rcases (mem_reach_succ Y n y).mp hy with hy | ⟨-, d', hd', k, hk⟩
    · exact (mem_reach_succ Y n _).mpr (Or.inl (ih hy hj))
    · exact (mem_reach_succ Y n _).mpr
        (Or.inr ⟨hj, d', hd', j + k, by rw [Function.iterate_add_apply, hk]⟩)

theorem reach_edge_succ {Y : DartMap D β} {n : ℕ} {y : D} (hy : y ∈ Y.reach n)
    (he : Y.edge y ∈ Y.darts) : Y.edge y ∈ Y.reach (n + 1) :=
  (mem_reach_succ Y n _).mpr (Or.inr ⟨he, y, hy, 0, rfl⟩)

theorem reach_eq_empty_of_root_none {Y : DartMap D β} (h : Y.root = none) (n : ℕ) :
    Y.reach n = ∅ := by
  induction n with
  | zero =>
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    obtain ⟨-, r, hr, -⟩ := (mem_reach_zero Y y).mp hy
    rw [h] at hr
    cases hr
  | succ n ih =>
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    rcases (mem_reach_succ Y n y).mp hy with hy | ⟨-, d', hd', -⟩
    · rw [ih] at hy
      exact (Set.mem_empty_iff_false y).mp hy
    · rw [ih] at hd'
      exact (Set.mem_empty_iff_false d').mp hd'

/-- Reach sets pull back along a root-preserving injective semi-conjugacy onto the darts. -/
theorem reach_pullback {E : Type} {A : DartMap E β} {B : DartMap D β} {f : E → D}
    (hinj : Set.InjOn f A.darts) (hroot : A.root.map f = B.root)
    (hrootA : ∀ r, A.root = some r → r ∈ A.darts)
    (hedgeA : ∀ i ∈ A.darts, A.edge i ∈ A.darts) (hvertA : ∀ i ∈ A.darts, A.vertex i ∈ A.darts)
    (hedge : ∀ i ∈ A.darts, f (A.edge i) = B.edge (f i))
    (hvert : ∀ i ∈ A.darts, f (A.vertex i) = B.vertex (f i))
    (hsurj : B.darts ⊆ f '' A.darts) :
    ∀ n, ∀ i ∈ A.darts, f i ∈ B.reach n → i ∈ A.reach n := by
  have hiter : ∀ k, ∀ i ∈ A.darts, A.vertex^[k] i ∈ A.darts ∧
      f (A.vertex^[k] i) = B.vertex^[k] (f i) := by
    intro k
    induction k with
    | zero => intro i hi; exact ⟨hi, rfl⟩
    | succ k ih =>
      intro i hi
      obtain ⟨h1, h2⟩ := ih i hi
      refine ⟨?_, ?_⟩
      · rw [iterate_add_one_apply']
        exact hvertA _ h1
      · rw [iterate_add_one_apply', iterate_add_one_apply', hvert _ h1, h2]
  intro n
  induction n with
  | zero =>
    intro i hi hfi
    obtain ⟨-, r, hr, k, hk⟩ := (mem_reach_zero B (f i)).mp hfi
    cases hA : A.root with
    | none =>
      rw [hA] at hroot
      exact absurd (hroot.trans hr) (by simp)
    | some a =>
      rw [hA] at hroot
      have hfa : f a = r := by
        have h' : some (f a) = some r := hroot.trans hr
        exact Option.some.inj h'
      have ha := hrootA a hA
      obtain ⟨h1, h2⟩ := hiter k a ha
      have hki : A.vertex^[k] a = i := hinj h1 hi (by rw [h2, hfa, hk])
      exact (mem_reach_zero A i).mpr ⟨hi, a, hA, k, hki⟩
  | succ n ih =>
    intro i hi hfi
    rcases (mem_reach_succ B n (f i)).mp hfi with h | ⟨-, d', hd', k, hk⟩
    · exact (mem_reach_succ A n i).mpr (Or.inl (ih i hi h))
    · obtain ⟨j, hj, rfl⟩ := hsurj (reach_subset_darts B n hd')
      have hjr := ih j hj hd'
      obtain ⟨h1, h2⟩ := hiter k (A.edge j) (hedgeA j hj)
      have hki : A.vertex^[k] (A.edge j) = i := hinj h1 hi (by rw [h2, hedge j hj, hk])
      exact (mem_reach_succ A n i).mpr (Or.inr ⟨hi, j, hjr, k, hki⟩)

end Reach

/-! ### Hull darts and the hull face map -/

section Hull

variable {D : Type} {X : DartMap D Colour}

/-- The face map of the submap induced on `S`: `firstReturn σ S ∘ α`. -/
def hullFace (X : DartMap D Colour) (S : Set D) (y : D) : D := firstReturn X.vertex S (X.edge y)

theorem isClusterDart_edge (hX : X.IsWellFormed) {c : Colour} {t y : D} (hy : y ∈ X.darts)
    (h : X.IsClusterDart c t y) : X.IsClusterDart c t (X.edge y) :=
  ⟨h.2, by rw [hX.edge_edge y hy]; exact h.1⟩

theorem exterior_edge (hX : X.IsWellFormed) {c : Colour} {t y : D} (hy : y ∈ X.darts)
    (hnc : ¬ X.IsClusterDart c t y) (h : X.IsExterior c t y) : X.IsExterior c t (X.edge y) :=
  h.tail ⟨hy, hX.edge_mem _ hy, Or.inr (Or.inr ⟨rfl, hnc⟩)⟩

theorem exterior_of_face (hX : X.IsWellFormed) {c : Colour} {t y : D} (hy : y ∈ X.darts)
    (h : X.IsExterior c t (X.face y)) : X.IsExterior c t y :=
  h.tail ⟨face_mem hX hy, hy, Or.inr (Or.inl rfl)⟩

theorem exterior_face' (hX : X.IsWellFormed) {c : Colour} {t y : D} (hy : y ∈ X.darts)
    (h : X.IsExterior c t y) : X.IsExterior c t (X.face y) :=
  h.tail ⟨hy, face_mem hX hy, Or.inl rfl⟩

theorem hullDarts_edge (hX : X.IsWellFormed) {c : Colour} {t y : D}
    (hy : y ∈ X.hullDarts c t) : X.edge y ∈ X.hullDarts c t := by
  obtain ⟨hyd, h⟩ := hy
  refine ⟨hX.edge_mem _ hyd, ?_⟩
  rcases h with h | h
  · exact Or.inl (isClusterDart_edge hX hyd h)
  · by_cases hc : X.IsClusterDart c t (X.edge y)
    · exact Or.inl hc
    · right
      intro hext
      apply h
      have h2 := exterior_edge hX (hX.edge_mem _ hyd) hc hext
      rwa [hX.edge_edge y hyd] at h2

theorem root_not_mem (hX : X.IsColTri) {ρ : D} (hρw : X.deco ρ = .white)
    (hρb : X.deco (X.edge ρ) = .black) : ρ ∉ X.hullDarts .white ρ := by
  rintro ⟨-, h | h⟩
  · have h2 := deco_of_inCluster hX hρw h.2
    rw [hρb] at h2
    cases h2
  · exact h Relation.ReflTransGen.refl

theorem hullFace_of_not_exterior (hX : X.IsWellFormed) {c : Colour} {t y : D}
    (hy : y ∈ X.darts) (hne : ¬ X.IsExterior c t y) :
    hullFace X (X.hullDarts c t) y = X.face y := by
  have hf : X.face y ∈ X.hullDarts c t :=
    ⟨face_mem hX hy, Or.inr fun h => hne (exterior_of_face hX hy h)⟩
  exact firstReturn_eq_iterate (k := 1) one_pos hf (fun j hj hj1 => absurd hj1 (by omega))

theorem hullFace_iterate_of_not_exterior (hX : X.IsWellFormed) {c : Colour} {t y : D}
    (hy : y ∈ X.darts) (hne : ¬ X.IsExterior c t y) (n : ℕ) :
    (hullFace X (X.hullDarts c t))^[n] y = X.face^[n] y ∧ X.face^[n] y ∈ X.darts ∧
      ¬ X.IsExterior c t (X.face^[n] y) := by
  induction n with
  | zero => exact ⟨rfl, hy, hne⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [iterate_add_one_apply', iterate_add_one_apply', h1]
    exact ⟨hullFace_of_not_exterior hX h2 h3, face_mem hX h2,
      fun h => h3 (exterior_of_face hX h2 h)⟩

/-- The hull face map preserves the exterior hull darts. -/
theorem hullFace_exterior (hX : X.IsWellFormed) {c : Colour} {t e : D}
    (he : e ∈ X.hullDarts c t) (hext : X.IsExterior c t e) :
    hullFace X (X.hullDarts c t) e ∈ X.hullDarts c t ∧
      X.IsExterior c t (hullFace X (X.hullDarts c t) e) := by
  have hed : X.edge e ∈ X.darts := hX.edge_mem _ he.1
  have heS : X.edge e ∈ X.hullDarts c t := hullDarts_edge hX he
  obtain ⟨P, hP, hPe⟩ := hX.vertex_periodic _ hed
  obtain ⟨k, hk, hkS, hmin, heq⟩ := firstReturn_spec (f := X.vertex) (S := X.hullDarts c t)
    (x := X.edge e) ⟨P - 1, by rw [Nat.sub_add_cancel hP, hPe]; exact heS⟩
  unfold hullFace
  rw [heq]
  refine ⟨hkS, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact exterior_face' hX he.1 hext
  · have hw : X.vertex^[j] (X.edge e) ∉ X.hullDarts c t := hmin j hj (by omega)
    have hwd : X.vertex^[j] (X.edge e) ∈ X.darts := vertex_iterate_mem hX hed j
    have hwnc : ¬ X.IsClusterDart c t (X.vertex^[j] (X.edge e)) := fun h => hw ⟨hwd, Or.inl h⟩
    have hwext : X.IsExterior c t (X.vertex^[j] (X.edge e)) := by
      by_contra h
      exact hw ⟨hwd, Or.inr h⟩
    have h2 := exterior_face' hX (hX.edge_mem _ hwd) (exterior_edge hX hwd hwnc hwext)
    have hfw : X.face (X.edge (X.vertex^[j] (X.edge e))) = X.vertex^[j + 1] (X.edge e) := by
      rw [iterate_add_one_apply']
      show X.vertex (X.edge (X.edge _)) = _
      rw [hX.edge_edge _ hwd]
    rwa [hfw] at h2

/-- The hull root: the last hull dart around the root vertex. -/
theorem hullRoot_some {c : Colour} {t x : D} (h : X.hullRoot c t = some x) :
    ∃ j, j ≤ Function.minimalPeriod X.vertex t - 1 ∧ X.vertex^[j] t = x ∧
      x ∈ X.hullDarts c t ∧
      ∀ i, j < i → i ≤ Function.minimalPeriod X.vertex t - 1 →
        X.vertex^[i] t ∉ X.hullDarts c t := by
  classical
  simp only [DartMap.hullRoot] at h
  split at h
  next hJ =>
    obtain rfl := Option.some.inj h
    exact ⟨_, Nat.findGreatest_le _, rfl, hJ,
      fun i hi hiN => Nat.findGreatest_is_greatest hi hiN⟩
  next => cases h

theorem hullRoot_none {c : Colour} {t : D} (h : X.hullRoot c t = none) :
    ∀ j ≤ Function.minimalPeriod X.vertex t - 1, X.vertex^[j] t ∉ X.hullDarts c t := by
  classical
  intro j hj hjS
  simp only [DartMap.hullRoot] at h
  split at h
  next => cases h
  next hJ =>
    exact hJ (Nat.findGreatest_spec (P := fun j => X.vertex^[j] t ∈ X.hullDarts c t) hj hjS)

/-- **Connectivity.** Every white hull dart is reached from the hull root in the hull. -/
theorem hull_connected (hX : X.IsColTri) (hn : X.IsNice) {ρ : D} (hρ : X.root = some ρ) :
    X.hullDarts .white ρ ⊆ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
  classical
  obtain ⟨hρd, hρw, hρb⟩ := nice_root hn hρ
  have hρS : ρ ∉ X.hullDarts .white ρ := root_not_mem hX hρw hρb
  have hNpos : 0 < Function.minimalPeriod X.vertex ρ := by
    obtain ⟨P, hP, hPρ⟩ := hX.1.vertex_periodic ρ hρd
    exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨P, hP, hPρ⟩
  have hV : ∀ y ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n, ∀ k,
      X.vertex^[k] y ∈ X.hullDarts .white ρ →
      X.vertex^[k] y ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
    intro y hy k hk
    obtain ⟨n, hn'⟩ := Set.mem_iUnion.mp hy
    obtain ⟨j, hj⟩ := exists_iterate_firstReturn X.vertex (X.hullDarts .white ρ) k y hk
    have h1 : (X.hullColouredAt .white ρ).vertex^[j] y ∈ (X.hullColouredAt .white ρ).reach n :=
      reach_iterate hn' j (show (firstReturn X.vertex (X.hullDarts .white ρ))^[j] y ∈
        X.hullDarts .white ρ by rw [hj]; exact hk)
    have h2 : (X.hullColouredAt .white ρ).vertex^[j] y = X.vertex^[k] y := hj
    rw [h2] at h1
    exact Set.mem_iUnion.mpr ⟨n, h1⟩
  have hE : ∀ y ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n,
      X.edge y ∈ X.hullDarts .white ρ →
      X.edge y ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
    intro y hy he
    obtain ⟨n, hn'⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨n + 1, reach_edge_succ hn' he⟩
  -- the darts at the vertices of the cluster
  have hA : ∀ a, X.InCluster .white ρ a → ∀ z ∈ X.hullDarts .white ρ, X.SameVertex a z →
      z ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
    intro a ha
    induction ha with
    | refl =>
      rintro z hz ⟨k, rfl⟩
      cases hr : X.hullRoot .white ρ with
      | none =>
        exfalso
        have hk' := hullRoot_none hr (k % Function.minimalPeriod X.vertex ρ)
          (by have := Nat.mod_lt k hNpos; omega)
        rw [Function.iterate_mod_minimalPeriod_eq] at hk'
        exact hk' hz
      | some x0 =>
        obtain ⟨j, hjN, hj, hx0S, -⟩ := hullRoot_some hr
        have hx0R : x0 ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n :=
          Set.mem_iUnion.mpr ⟨0, (mem_reach_zero _ _).mpr ⟨hx0S, x0, hr, 0, rfl⟩⟩
        have heq : X.vertex^[k + (Function.minimalPeriod X.vertex ρ - j)] x0 =
            X.vertex^[k] ρ := by
          rw [← hj, ← Function.iterate_add_apply,
            show k + (Function.minimalPeriod X.vertex ρ - j) + j =
              k + Function.minimalPeriod X.vertex ρ by omega,
            Function.iterate_add_apply, Function.iterate_minimalPeriod]
        rw [← heq]
        exact hV x0 hx0R _ (by rw [heq]; exact hz)
    | @tail a b hab hstep ih =>
      rintro z hz ⟨k, rfl⟩
      obtain ⟨ha, hb, hs⟩ := hstep
      rcases hs with hs | hs | ⟨hs, haw, hbw⟩
      · exact ih _ hz ⟨k + 1, by rw [iterate_add_one_apply, hs]⟩
      · obtain ⟨P, hP, hPb⟩ := hX.1.vertex_periodic b hb
        refine ih _ hz ⟨k + (P - 1), ?_⟩
        have e2 : X.vertex^[k] b = X.vertex^[k + (P - 1) + 1] b := by
          rw [show k + (P - 1) + 1 = k + P by omega, Function.iterate_add_apply, hPb]
        rw [e2, iterate_add_one_apply, hs]
      · have hbcl : X.InCluster .white ρ b :=
          hab.tail ⟨ha, hb, Or.inr (Or.inr ⟨hs, haw, hbw⟩)⟩
        have hcl : X.IsClusterDart .white ρ a := ⟨hab, by rw [hs]; exact hbcl⟩
        have haS : a ∈ X.hullDarts .white ρ := ⟨ha, Or.inl hcl⟩
        have haR := ih a haS ⟨0, rfl⟩
        have hbR := hE a haR (hullDarts_edge hX.1 haS)
        rw [hs] at hbR
        exact hV b hbR k hz
  have hclR : ∀ y, y ∈ X.darts → X.IsClusterDart .white ρ y →
      y ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n :=
    fun y hyd hy => hA y hy.1 y ⟨hyd, Or.inl hy⟩ ⟨0, rfl⟩
  -- propagation along the edges and rotations of `X`
  have hQe : ∀ a ∈ X.darts,
      (a ∈ X.hullDarts .white ρ → a ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n) →
      X.edge a ∈ X.hullDarts .white ρ →
      X.edge a ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
    intro a ha hQ hea
    by_cases hc : X.IsClusterDart .white ρ (X.edge a)
    · exact hclR _ (hX.1.edge_mem _ ha) hc
    · have hne : ¬ X.IsExterior .white ρ (X.edge a) := hea.2.resolve_left hc
      have hnca : ¬ X.IsClusterDart .white ρ a := fun h => hc (isClusterDart_edge hX.1 ha h)
      have haS : a ∈ X.hullDarts .white ρ :=
        ⟨ha, Or.inr fun h => hne (exterior_edge hX.1 ha hnca h)⟩
      exact hE a (hQ haS) hea
  have hQv : ∀ a ∈ X.darts,
      (a ∈ X.hullDarts .white ρ → a ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n) →
      X.vertex a ∈ X.hullDarts .white ρ →
      X.vertex a ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
    intro a ha hQ hva
    by_cases hc : X.IsClusterDart .white ρ (X.vertex a)
    · exact hclR _ (hX.1.vertex_mem _ ha) hc
    · have hne : ¬ X.IsExterior .white ρ (X.vertex a) := hva.2.resolve_left hc
      have haR : a ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
        by_cases hca : X.IsClusterDart .white ρ a
        · exact hclR a ha hca
        · refine hQ ⟨ha, Or.inr fun h => hne ?_⟩
          have h2 := exterior_face' hX.1 (hX.1.edge_mem _ ha) (exterior_edge hX.1 ha hca h)
          have hfa : X.face (X.edge a) = X.vertex a := by
            show X.vertex (X.edge (X.edge a)) = X.vertex a
            rw [hX.1.edge_edge a ha]
          rwa [hfa] at h2
      exact hV a haR 1 hva
  have hQiter : ∀ a ∈ X.darts,
      (a ∈ X.hullDarts .white ρ → a ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n) →
      ∀ k, X.vertex^[k] a ∈ X.hullDarts .white ρ →
        X.vertex^[k] a ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
    intro a ha hQ k
    induction k with
    | zero => exact hQ
    | succ k ih =>
      rw [iterate_add_one_apply']
      exact hQv _ (vertex_iterate_mem hX.1 ha k) ih
  have hQall : ∀ n, ∀ a ∈ X.reach n, a ∈ X.hullDarts .white ρ →
      a ∈ ⋃ n, (X.hullColouredAt .white ρ).reach n := by
    intro n
    induction n with
    | zero =>
      intro a ha
      obtain ⟨-, r, hr, k, rfl⟩ := (mem_reach_zero X a).mp ha
      rw [hρ] at hr
      cases hr
      exact hQiter _ hρd (fun h => absurd h hρS) k
    | succ n ih =>
      intro a ha
      rcases (mem_reach_succ X n a).mp ha with ha | ⟨-, d', hd', k, rfl⟩
      · exact ih a ha
      · have hd'd := reach_subset_darts X n hd'
        exact hQiter _ (hX.1.edge_mem _ hd'd) (hQe d' hd'd (ih d' hd')) k
  intro y hy
  obtain ⟨n, hn'⟩ := Set.mem_iUnion.mp (hX.1.darts_subset_reach hy.1)
  exact hQall n y hn' hy

/-- **Planarity (DM-3 in a ball).** A finite edge-closed set of darts of a coloured triangulation,
connected in the induced map from `x0`, carries a decorated library map. -/
theorem exists_isIsoTo_restrict (hX : X.IsColTri) {S : Set D} (hfin : S.Finite)
    (hSd : S ⊆ X.darts) (hSe : ∀ y ∈ S, X.edge y ∈ S) {x0 : D} (hx0 : x0 ∈ S)
    (hconn : S ⊆ ⋃ n, (X.restrict S (some x0)).reach n) :
    ∃ b : BallType Colour, (X.restrict S (some x0)).IsIsoTo b := by
  classical
  obtain ⟨n0, hn0⟩ : ∃ n0, ∀ y ∈ S, y ∈ X.reach n0 := by
    have : Finite S := hfin.to_subtype
    choose g hg using fun y : S => Set.mem_iUnion.mp (hX.1.darts_subset_reach (hSd y.2))
    obtain ⟨n0, hn0⟩ := (Set.finite_range g).bddAbove
    exact ⟨n0, fun y hy => reach_mono (hn0 ⟨⟨y, hy⟩, rfl⟩) (hg ⟨y, hy⟩)⟩
  have hSB : S ⊆ X.ballDarts (n0 + 1) := fun y hy =>
    mem_ballDarts_of_reach (hn0 y hy) (Nat.lt_succ_self n0)
  obtain ⟨b0, hb0⟩ := hX.2.2.2 (n0 + 1)
  rcases b0 with ⟨_ | ⟨m, M⟩, κ⟩
  · exfalso
    obtain ⟨-, hempty⟩ : (X.ball (n0 + 1)).root = none ∧ (X.ball (n0 + 1)).darts = ∅ := hb0
    have h0 : x0 ∈ (X.ball (n0 + 1)).darts := hSB hx0
    rw [hempty] at h0
    exact (Set.mem_empty_iff_false x0).mp h0
  · have hraw : (X.ball (n0 + 1)).IsIsoToRaw (chosenRaw M) κ := hb0
    obtain ⟨g, hginj, hgrange, -, hgc⟩ := hraw
    have hge : ∀ i, X.edge (g i) = g ((chosenRaw M).rotation.edge i) := fun i => (hgc i).1
    have hgv : ∀ i, firstReturn X.vertex (X.ballDarts (n0 + 1)) (g i) =
        g ((chosenRaw M).rotation.vertex i) := fun i => (hgc i).2.1
    have hgd : ∀ i, X.deco (g i) = κ i := fun i => (hgc i).2.2
    have hiterg : ∀ k i, g ((⇑(chosenRaw M).rotation.vertex)^[k] i) =
        (firstReturn X.vertex (X.ballDarts (n0 + 1)))^[k] (g i) :=
      fun k i => iterate_semiconj (fun i => (hgv i).symm) k i
    have hfrg : ∀ i ∈ g ⁻¹' S, g (firstReturn (⇑(chosenRaw M).rotation.vertex) (g ⁻¹' S) i) =
        firstReturn X.vertex S (g i) := by
      intro i hi
      obtain ⟨k, hk, hkS, hmin, heq⟩ :=
        firstReturn_spec (exists_iterate_succ_mem (chosenRaw M).rotation.vertex hi)
      rw [heq, hiterg]
      have h1 : firstReturn (firstReturn X.vertex (X.ballDarts (n0 + 1))) S (g i) =
          (firstReturn X.vertex (X.ballDarts (n0 + 1)))^[k] (g i) := by
        apply firstReturn_eq_iterate hk
        · rw [← hiterg]
          exact hkS
        · intro j hj hjk h
          rw [← hiterg] at h
          exact hmin j hj hjk h
      rw [← h1]
      exact firstReturn_firstReturn hSB (hX.1.vertex_periodic _ (hSd hi)) hi
    obtain ⟨ρ', hρ'⟩ : ∃ ρ', g ρ' = x0 := by
      have h1 : x0 ∈ Set.range g := by
        rw [hgrange]
        exact hSB hx0
      exact h1
    have hρ'S : ρ' ∈ g ⁻¹' S := by
      show g ρ' ∈ S
      rw [hρ']
      exact hx0
    have hedge' : ∀ i ∈ g ⁻¹' S, (chosenRaw M).rotation.edge i ∈ g ⁻¹' S := by
      intro i hi
      show g ((chosenRaw M).rotation.edge i) ∈ S
      rw [← hge]
      exact hSe _ hi
    have hsurj : S ⊆ g '' (g ⁻¹' S) := by
      intro y hy
      have h1 : y ∈ Set.range g := by
        rw [hgrange]
        exact hSB hy
      obtain ⟨i, hi⟩ := h1
      exact ⟨i, show g i ∈ S by rw [hi]; exact hy, hi⟩
    have hconn' : g ⁻¹' S ⊆
        ⋃ n, ((DartMap.ofRawMap (chosenRaw M) κ).restrict (g ⁻¹' S) (some ρ')).reach n := by
      intro i hi
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hconn hi)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      refine reach_pullback
        (A := (DartMap.ofRawMap (chosenRaw M) κ).restrict (g ⁻¹' S) (some ρ'))
        (B := X.restrict S (some x0)) (f := g) (fun a _ b _ hab => hginj hab) ?_ ?_ hedge'
        (fun i hi => firstReturn_mem (chosenRaw M).rotation.vertex hi)
        (fun i _ => (hge i).symm) hfrg hsurj n i hi hn
      · show some (g ρ') = some x0
        rw [hρ']
      · intro r hr
        obtain rfl : ρ' = r := Option.some.inj hr
        exact hρ'S
    obtain ⟨b, hb⟩ := PercolationLooptrees.Proofs.DartMap.exists_isIsoTo_restrict_ofRawMap
      (chosenRaw M) κ (g ⁻¹' S) ρ' hρ'S hedge' hconn'
    refine ⟨b, ?_⟩
    have hiso : ((DartMap.ofRawMap (chosenRaw M) κ).restrict (g ⁻¹' S) (some ρ')).IsIsomorphic
        (X.restrict S (some x0)) := by
      refine ⟨g, ⟨fun i hi => hi, fun a _ b _ hab => hginj hab, hsurj⟩, ?_, ?_⟩
      · show some (g ρ') = some x0
        rw [hρ']
      · intro i hi
        exact ⟨(hge i).symm, hfrg i hi, hgd i⟩
    exact hiso.isIsoTo hb

end Hull

/-! ### The boundary of the white hull along the interface -/

section Interface

variable {D : Type} {X : DartMap D Colour} {d : ℕ → D} {p : ℕ}

theorem cycle_not_mem (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    d k ∉ X.hullDarts .white (d 0) := by
  rintro ⟨-, h | h⟩
  · have h2 := deco_of_inCluster hX (hc.white 0) h.2
    rw [hc.black k] at h2
    cases h2
  · exact h (whiteExterior_cycle hX hc k)

theorem cycle_e_mem (hX : X.IsColTri) (hc : IsCycle X d p) {k : ℕ}
    (hl : X.interfaceLetter (d k) = .white) :
    X.face (X.face (d k)) ∈ X.hullDarts .white (d 0) :=
  ⟨face_mem hX.1 (face_mem hX.1 (hc.mem k)),
    Or.inl (white_boundary_cluster hX (hc.mem k) (hc.white k) hl (whiteCluster_cycle hX hc k))⟩

theorem cycle_vertex_black (hX : X.IsColTri) (hc : IsCycle X d p) {k : ℕ}
    (hl : X.interfaceLetter (d k) = .black) : X.vertex (d (k + 1)) = d k := by
  rcases cycle_edge_next hX hc k with ⟨hl', -⟩ | ⟨-, h⟩
  · rw [hl] at hl'
    cases hl'
  · have h1 : d (k + 1) = X.edge (X.face (X.face (d k))) := by
      rw [← h, hX.1.edge_edge _ (hc.mem (k + 1))]
    rw [h1]
    exact vertex_edge_ff hX (hc.mem k)

theorem cycle_vertex_white (hX : X.IsColTri) (hc : IsCycle X d p) {k : ℕ}
    (hl : X.interfaceLetter (d k) = .white) :
    X.vertex (d (k + 1)) = X.face (X.face (d k)) := by
  rcases cycle_edge_next hX hc k with ⟨-, h⟩ | ⟨hl', -⟩
  · have h1 : d (k + 1) = X.edge (X.face (d k)) := by
      rw [← h, hX.1.edge_edge _ (hc.mem (k + 1))]
    have h2 : X.vertex (d (k + 1)) = X.vertex (X.edge (X.face (d k))) := by rw [h1]
    exact h2
  · rw [hl] at hl'
    cases hl'

/-- From the exterior dart `φ² d_K` of a white letter, the hull face map turns around the white
vertex through the black letters to the previous white letter `J`. -/
theorem hullFace_cycle (hX : X.IsColTri) (hc : IsCycle X d p) {J K : ℕ} (hJK : J < K)
    (hJ : X.interfaceLetter (d J) = .white)
    (hbl : ∀ i, J < i → i < K → X.interfaceLetter (d i) = .black) :
    hullFace X (X.hullDarts .white (d 0)) (X.face (X.face (d K))) = X.face (X.face (d J)) := by
  have hit : ∀ t, t < K - J →
      X.vertex^[t + 1] (X.edge (X.face (X.face (d K)))) = d (K - t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using vertex_edge_ff hX (hc.mem K)
    | succ t ih =>
      intro ht
      rw [iterate_add_one_apply', ih (by omega)]
      have hK : K - t = K - (t + 1) + 1 := by omega
      rw [hK]
      exact cycle_vertex_black hX hc (hbl _ (by omega) (by omega))
  have hlast : X.vertex^[K - J + 1] (X.edge (X.face (X.face (d K)))) =
      X.face (X.face (d J)) := by
    obtain ⟨u, hu⟩ : ∃ u, K - J = u + 1 := ⟨K - J - 1, by omega⟩
    rw [hu, iterate_add_one_apply', hit u (by omega)]
    have hK : K - u = J + 1 := by omega
    rw [hK]
    exact cycle_vertex_white hX hc hJ
  have hmin : ∀ j, 0 < j → j < K - J + 1 →
      X.vertex^[j] (X.edge (X.face (X.face (d K)))) ∉ X.hullDarts .white (d 0) := by
    intro j hj hjK
    obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
    rw [hit u (by omega)]
    exact cycle_not_mem hX hc _
  have hmem : X.vertex^[K - J + 1] (X.edge (X.face (X.face (d K)))) ∈
      X.hullDarts .white (d 0) := by
    rw [hlast]
    exact cycle_e_mem hX hc hJ
  unfold hullFace
  rw [firstReturn_eq_iterate (by omega) hmem hmin, hlast]

/-- Iterating the hull face map from the dart of a white letter reaches the darts of all the
earlier white letters. -/
theorem hullFace_reach (hX : X.IsColTri) (hc : IsCycle X d p) :
    ∀ K, X.interfaceLetter (d K) = .white → ∀ k ≤ K, X.interfaceLetter (d k) = .white →
      ∃ n, (hullFace X (X.hullDarts .white (d 0)))^[n] (X.face (X.face (d K))) =
        X.face (X.face (d k)) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro _ k hkK hk
    rcases Nat.lt_or_ge k K with hlt | hge
    · obtain ⟨J, hJw, hkJ, hJK, hbl⟩ : ∃ J, X.interfaceLetter (d J) = .white ∧ k ≤ J ∧ J < K ∧
          ∀ i, J < i → i < K → X.interfaceLetter (d i) = .black := by
        refine ⟨Nat.findGreatest (fun i => X.interfaceLetter (d i) = .white) (K - 1),
          Nat.findGreatest_spec (P := fun i => X.interfaceLetter (d i) = .white)
            (by omega : k ≤ K - 1) hk,
          Nat.le_findGreatest (by omega : k ≤ K - 1) hk,
          lt_of_le_of_lt (Nat.findGreatest_le _) (by omega), ?_⟩
        intro i hJi hiK
        have h := Nat.findGreatest_is_greatest hJi (by omega : i ≤ K - 1)
        cases hi : X.interfaceLetter (d i) with
        | white => exact absurd hi h
        | black => rfl
      obtain ⟨n, hn⟩ := ih J hJK hJw k hkJ hk
      refine ⟨n + 1, ?_⟩
      rw [iterate_add_one_apply, hullFace_cycle hX hc hJK hJw hbl]
      exact hn
    · obtain rfl : k = K := le_antisymm hkK hge
      exact ⟨0, rfl⟩

end Interface

/-! ### The white hull -/

section White

variable {D : Type} {X : DartMap D Colour}

/-- **IF-5, white hull, at the root.** -/
theorem white_core (hX : X.IsColTri) (hn : X.IsNice) {ρ : D} (hρ : X.root = some ρ)
    (hfin : (X.hullDarts .white ρ).Finite) :
    ∃ b : BallType Colour, (X.hullColouredAt .white ρ).IsIsoTo b ∧
      (X.hullAt .white ρ).IsIsoTo (ballOf b.shape) ∧ IsHullMap b.shape ∧
      (b.shape.perimeter : ℕ∞) = X.hullPerimeterAt .white ρ ∧
      b.IsHullShaped .white b.shape.perimeter := by
  classical
  obtain ⟨hρd, hρw, hρb⟩ := nice_root hn hρ
  have hρS : ρ ∉ X.hullDarts .white ρ := root_not_mem hX hρw hρb
  have hconn := hull_connected hX hn hρ
  cases hr : X.hullRoot .white ρ with
  | none =>
    have hS : X.hullDarts .white ρ = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      obtain ⟨n, hn'⟩ := Set.mem_iUnion.mp (hconn hy)
      have h0 := reach_eq_empty_of_root_none (Y := X.hullColouredAt .white ρ) hr n
      rw [h0] at hn'
      exact (Set.mem_empty_iff_false y).mp hn'
    have hE0 : {d | d ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ d} = ∅ := by
      rw [hS]
      ext y
      simp
    refine ⟨⟨none, ()⟩, ?_, ?_, Or.inl rfl, ?_, Or.inl ⟨rfl, LibraryBridge.perimeter_none⟩⟩
    · exact (show (X.hullColouredAt .white ρ).root = none ∧
        (X.hullColouredAt .white ρ).darts = ∅ from ⟨hr, hS⟩)
    · exact (show (X.hullAt .white ρ).root = none ∧ (X.hullAt .white ρ).darts = ∅ from ⟨hr, hS⟩)
    · show ((ExposureBoundaryMap.perimeter none : ℕ) : ℕ∞) =
        Set.encard {d | d ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ d}
      rw [hE0, Set.encard_empty, LibraryBridge.perimeter_none, Nat.cast_zero]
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
    -- planarity
    have hHeq : X.hullColouredAt .white ρ = X.restrict (X.hullDarts .white ρ) (some x0) := by
      rw [← hr]
      rfl
    obtain ⟨b, hb⟩ := exists_isIsoTo_restrict hX hfin (fun y hy => hy.1)
      (fun y hy => hullDarts_edge hX.1 hy) hx0S (by rw [← hHeq]; exact hconn)
    rw [← hHeq] at hb
    rcases b with ⟨_ | ⟨m, M⟩, κ⟩
    · exfalso
      obtain ⟨-, h0⟩ : (X.hullColouredAt .white ρ).root = none ∧
          (X.hullColouredAt .white ρ).darts = ∅ := hb
      have h1 : x0 ∈ (X.hullColouredAt .white ρ).darts := hx0S
      rw [h0] at h1
      exact (Set.mem_empty_iff_false x0).mp h1
    · have hraw : (X.hullColouredAt .white ρ).IsIsoToRaw (chosenRaw M) κ := hb
      obtain ⟨g, hginj, hgrange, hgroot, hgc⟩ := hraw
      have hge : ∀ i, X.edge (g i) = g ((chosenRaw M).rotation.edge i) := fun i => (hgc i).1
      have hgv : ∀ i, firstReturn X.vertex (X.hullDarts .white ρ) (g i) =
          g ((chosenRaw M).rotation.vertex i) := fun i => (hgc i).2.1
      have hgd : ∀ i, X.deco (g i) = κ i := fun i => (hgc i).2.2
      have hgS : ∀ i, g i ∈ X.hullDarts .white ρ := by
        intro i
        have h1 : g i ∈ Set.range g := ⟨i, rfl⟩
        rw [hgrange] at h1
        exact h1
      have hSg : ∀ y ∈ X.hullDarts .white ρ, ∃ i, g i = y := by
        intro y hy
        have h1 : y ∈ Set.range g := by
          rw [hgrange]
          exact hy
        exact h1
      have hg0 : g (chosenRaw M).rootDart = x0 := by
        have h1 : X.hullRoot .white ρ = some (g (chosenRaw M).rootDart) := hgroot
        rw [hr] at h1
        exact (Option.some.inj h1).symm
      have hgf : ∀ i, g ((chosenRaw M).rotation.facePerm i) =
          hullFace X (X.hullDarts .white ρ) (g i) := by
        intro i
        show g ((chosenRaw M).rotation.vertex ((chosenRaw M).rotation.edge i)) =
          firstReturn X.vertex (X.hullDarts .white ρ) (X.edge (g i))
        rw [← hgv, ← hge]
      have hgfi : ∀ n i, g ((⇑(chosenRaw M).rotation.facePerm)^[n] i) =
          (hullFace X (X.hullDarts .white ρ))^[n] (g i) :=
        fun n i => iterate_semiconj hgf n i
      have hgf' : ∀ i, g ((DartMap.ofRawMap (chosenRaw M) κ).face i) =
          hullFace X (X.hullDarts .white ρ) (g i) := fun i => hgf i
      have hgfi' : ∀ n i, g ((DartMap.ofRawMap (chosenRaw M) κ).face^[n] i) =
          (hullFace X (X.hullDarts .white ρ))^[n] (g i) :=
        fun n i => iterate_semiconj hgf' n i
      have hroot' : g ((chosenRaw M).rotation.edge (chosenRaw M).rootDart) = X.edge x0 := by
        rw [← hge, hg0]
      -- the external face of the hull is the set of exterior hull darts
      have hOrbExt : ∀ n, (hullFace X (X.hullDarts .white ρ))^[n] (X.edge x0) ∈
          X.hullDarts .white ρ ∧
          X.IsExterior .white ρ ((hullFace X (X.hullDarts .white ρ))^[n] (X.edge x0)) := by
        intro n
        induction n with
        | zero => exact ⟨hαx0S, hαx0E⟩
        | succ n ih =>
          rw [iterate_add_one_apply']
          exact hullFace_exterior hX.1 ih.1 ih.2
      have hfinW : X.whiteHull.darts.Finite := by
        simp only [DartMap.whiteHull, hρ]
        exact hfin
      have hp := DartMap.interface_periodic hX hn hρ (Or.inl hfinW)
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
      have hext_iff : ∀ i, (chosenRaw M).IsExternal i ↔
          g i ∈ {y | y ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ y} := by
        intro i
        constructor
        · intro h
          obtain ⟨n, hn'⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
          rw [Equiv.Perm.coe_pow] at hn'
          rw [← hn', hgfi, hroot']
          exact hOrbExt n
        · rintro ⟨hS', hE'⟩
          obtain ⟨n, hn'⟩ := hExtOrb _ hS' hE'
          have h1 : g ((⇑(chosenRaw M).rotation.facePerm)^[n]
              ((chosenRaw M).rotation.edge (chosenRaw M).rootDart)) = g i := by
            rw [hgfi, hroot', hn']
          rw [← hginj h1]
          exact sameCycle_iterate _ _ n
      -- perimeter
      have hExtfin : {y | y ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ y}.Finite :=
        hfin.subset fun y hy => hy.1
      have hperim : (chosenRaw M).perimeter =
          {y | y ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ y}.ncard := by
        have e1 : Nat.card (chosenRaw M).ExternalDart =
            Nat.card ↥(g ⁻¹' {y | y ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ y}) :=
          Nat.card_congr (Equiv.subtypeEquivRight hext_iff)
        show Nat.card (chosenRaw M).ExternalDart = _
        rw [e1, Nat.card_coe_set_eq, Set.ncard_preimage_of_injective_subset_range hginj]
        intro y hy
        exact hSg y hy.1
      have hofRaw : BoundaryMap.ofRaw (chosenRaw M) = M :=
        Function.surjInv_eq BoundaryMap.ofRaw_surjective M
      have hshape_perim : ExposureBoundaryMap.perimeter (some ⟨m, M⟩) =
          (chosenRaw M).perimeter := by
        have h1 := BoundaryMap.perimeter_ofRaw (chosenRaw M)
        rw [hofRaw] at h1
        rw [ExposureBoundaryMap.perimeter_some]
        exact h1
      -- the other faces are triangles
      have htri : (chosenRaw M).IsTriangulation := by
        intro f hf
        obtain ⟨i, rfl⟩ := Quotient.exists_rep f
        rw [← orbit_eq_mk] at hf ⊢
        have hnE : ¬ (chosenRaw M).IsExternal i := fun h =>
          hf (((chosenRaw M).orbit_eq_externalFace_iff i).mpr h)
        have hne : ¬ X.IsExterior .white ρ (g i) := fun h => hnE ((hext_iff i).mpr ⟨hgS i, h⟩)
        have hdeg : (chosenRaw M).rotation.faceDegree (orbit (chosenRaw M).rotation.facePerm i) =
            Nat.card {j // (chosenRaw M).rotation.facePerm.SameCycle i j} := by
          apply Nat.card_congr
          apply Equiv.subtypeEquivRight
          intro j
          exact orbit_eq_orbit_iff'.trans ⟨fun h => h.symm, fun h => h.symm⟩
        have hmp1 : Function.minimalPeriod (⇑(chosenRaw M).rotation.facePerm) i =
            Function.minimalPeriod (hullFace X (X.hullDarts .white ρ)) (g i) := by
          apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
          intro n
          show (⇑(chosenRaw M).rotation.facePerm)^[n] i = i ↔
            (hullFace X (X.hullDarts .white ρ))^[n] (g i) = g i
          rw [← hgfi]
          exact ⟨fun h => by rw [h], fun h => hginj h⟩
        have hmp2 : Function.minimalPeriod (hullFace X (X.hullDarts .white ρ)) (g i) =
            Function.minimalPeriod X.face (g i) := by
          apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
          intro n
          show (hullFace X (X.hullDarts .white ρ))^[n] (g i) = g i ↔ X.face^[n] (g i) = g i
          rw [(hullFace_iterate_of_not_exterior hX.1 (hgS i).1 hne n).1]
        rw [hdeg, ← minimalPeriod_eq_natCard_sameCycle, hmp1, hmp2]
        exact hX.2.2.1 _ (hgS i).1
      have htri' : IsTriangulationWithBoundary (some ⟨m, M⟩) := by
        show M.IsTriangulation
        rw [← hofRaw, BoundaryMap.isTriangulation_ofRaw]
        exact htri
      -- colours
      have hvc : (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring := by
        intro i _
        show κ ((chosenRaw M).rotation.vertex i) = κ i
        rw [← hgd, ← hgd, ← hgv]
        obtain ⟨k, hk⟩ := exists_iterate_eq_firstReturn X.vertex (X.hullDarts .white ρ) (g i)
        rw [hk]
        exact deco_vertex_iterate hX (hgS i).1 k
      have hbc : (DartMap.ofRawMap (chosenRaw M) κ).BoundaryHasColour .white := by
        intro r hr' k
        have hr'' : (chosenRaw M).rootDart = r := Option.some.inj hr'
        subst hr''
        show κ ((DartMap.ofRawMap (chosenRaw M) κ).face^[k]
          ((chosenRaw M).rotation.edge (chosenRaw M).rootDart)) = .white
        rw [← hgd, hgfi', hroot']
        obtain ⟨hS', hE'⟩ := hOrbExt k
        rcases hS'.2 with hcl | hne
        · exact deco_of_inCluster hX hρw hcl.1
        · exact absurd hE' hne
      refine ⟨⟨some ⟨m, M⟩, κ⟩, hb, ?_, Or.inr htri', ?_, Or.inr ⟨htri', rfl, hvc, hbc⟩⟩
      · show (X.hullAt .white ρ).IsIsoToRaw (chosenRaw M) (fun _ => ())
        exact ⟨g, hginj, hgrange, hgroot, fun i => ⟨(hgc i).1, (hgc i).2.1, rfl⟩⟩
      · show ((ExposureBoundaryMap.perimeter (some ⟨m, M⟩) : ℕ) : ℕ∞) =
          Set.encard {d | d ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ d}
        rw [hshape_perim, hperim, hExtfin.cast_ncard_eq]

end White

/-! ### Colour flip of hull shapes -/

theorem flip_shape (b : BallType Colour) : b.flip.shape = b.shape := by
  rcases b with ⟨_ | M, κ⟩ <;> rfl

theorem isHullShaped_flip {n : ℕ} {b : BallType Colour} (h : b.IsHullShaped .white n) :
    b.flip.IsHullShaped .black n := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rcases h with h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, ?_, ?_⟩
      · intro i hi
        exact congrArg Colour.swap (h3 i hi)
      · intro r hr k
        exact congrArg Colour.swap (h4 r hr k)

end PercolationLooptrees.Proofs.HullShape

namespace PercolationLooptrees

namespace DartMap

variable {D : Type} {X : DartMap D Colour}

/-- **IF-5 (white).** A finite white hull is a finite triangulation with boundary (or `†`) with
white boundary vertices and perimeter the white perimeter. -/
theorem whiteHull_isHullShaped (hX : X.IsColTri) (hn : X.IsNice)
    (hfin : X.whiteHull.darts.Finite) :
    ∃ b : BallType Colour, X.whiteHullColoured.IsIsoTo b ∧ X.IsWhiteHull b.shape ∧
      IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.whitePerimeter ∧
      b.IsHullShaped .white b.shape.perimeter := by
  have hn0 := hn
  obtain ⟨ρ, hρ, -⟩ := hn0
  have hfin' : (X.hullDarts .white ρ).Finite := by
    simp only [DartMap.whiteHull, hρ] at hfin
    exact hfin
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := Proofs.HullShape.white_core hX hn hρ hfin'
  refine ⟨b, ?_, ?_, h3, ?_, h5⟩
  · simp only [DartMap.whiteHullColoured, hρ]
    exact h1
  · show X.whiteHull.IsIsoTo (ballOf b.shape)
    simp only [DartMap.whiteHull, hρ]
    exact h2
  · simp only [DartMap.whitePerimeter, hρ]
    exact h4

/-- **IF-5 (black).** A finite black hull is a finite triangulation with boundary (or `†`) with
black boundary vertices and perimeter the black perimeter (colour flip and root reversal). -/
theorem blackHull_isHullShaped (hX : X.IsColTri) (hn : X.IsNice)
    (hfin : X.blackHull.darts.Finite) :
    ∃ b : BallType Colour, X.blackHullColoured.IsIsoTo b ∧ X.IsBlackHull b.shape ∧
      IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.blackPerimeter ∧
      b.IsHullShaped .black b.shape.perimeter := by
  obtain ⟨hnY, hwh, -, hwp, -, hwc, -⟩ := flip_reverse_hulls hX.1 hn
  have hfinY : X.flip.reverse.whiteHull.darts.Finite := by
    rw [hwh]
    exact hfin
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := whiteHull_isHullShaped hX.flip_reverse hnY hfinY
  have hshape : b.flip.shape = b.shape := Proofs.HullShape.flip_shape b
  refine ⟨b.flip, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwc] at h1
    exact isIsoTo_flip_iff.mp (by rwa [BallType.flip_flip])
  · rw [hshape]
    have h2' : X.flip.reverse.whiteHull.IsIsoTo (ballOf b.shape) := h2
    rw [hwh] at h2'
    exact h2'
  · rw [hshape]
    exact h3
  · rw [hshape, h4, hwp]
  · rw [hshape]
    exact Proofs.HullShape.isHullShaped_flip h5

end DartMap

namespace BallType

/-- In a nicely coloured finite triangulation, `H° = h` iff `h` is the shape of the coloured
white hull. -/
theorem isWhiteHull_iff_whiteHullColoured_shape {b : BallType Colour}
    (hb : b.IsColouredTriangulation) (hn : b.IsNice) (h : ExposureBoundaryMap) :
    b.IsWhiteHull h ↔ b.whiteHullColoured.shape = h := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · exact (show False from hn).elim
  · have hX := hb.isColTri
    have hn' : (DartMap.ofRawMap (chosenRaw M) κ).IsNice := hn
    obtain ⟨b', h1, h2, -⟩ := DartMap.whiteHull_isHullShaped hX hn' (Set.toFinite _)
    show (DartMap.ofRawMap (chosenRaw M) κ).IsWhiteHull h ↔
      (DartMap.ofRawMap (chosenRaw M) κ).whiteHullColoured.classify.shape = h
    rw [DartMap.classify_eq_of_isIsoTo h1]
    constructor
    · intro hh
      exact congrArg BallType.shape (DartMap.isIsoTo_unique h2 hh)
    · rintro rfl
      exact h2

/-- In a nicely coloured finite triangulation, the white hull is a possible hull and its perimeter
is the white perimeter. -/
theorem isWhiteHull_imp {b : BallType Colour} (hb : b.IsColouredTriangulation)
    (hn : b.IsNice) {h : ExposureBoundaryMap} (hh : b.IsWhiteHull h) :
    IsHullMap h ∧ b.whitePerimeter = (h.perimeter : ℕ∞) := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · exact (show False from hn).elim
  · have hX := hb.isColTri
    have hn' : (DartMap.ofRawMap (chosenRaw M) κ).IsNice := hn
    obtain ⟨b', -, h2, h3, h4, -⟩ := DartMap.whiteHull_isHullShaped hX hn' (Set.toFinite _)
    have hh' : (DartMap.ofRawMap (chosenRaw M) κ).IsWhiteHull h := hh
    have heq : b'.shape = h := congrArg BallType.shape (DartMap.isIsoTo_unique h2 hh')
    subst heq
    exact ⟨h3, h4.symm⟩

end BallType

end PercolationLooptrees
