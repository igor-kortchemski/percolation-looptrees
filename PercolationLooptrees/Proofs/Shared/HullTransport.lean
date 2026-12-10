module

public import PercolationLooptrees.Defs.Percolation

/-!
# Isomorphism invariance of hull data

Transport of clusters, exterior faces, hulls, perimeters and interface words along an
isomorphism of well-formed dart maps.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees.Proofs.HullTransport

open PercolationLooptrees

namespace DartMap

variable {D D' α : Type}

lemma edge_image {X : DartMap D α} {Y : DartMap D' α} {f : D → D'}
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {d : D} (hd : d ∈ X.darts) : f (X.edge d) = Y.edge (f d) :=
  (hfcomm d hd).1

lemma vertex_image {X : DartMap D α} {Y : DartMap D' α} {f : D → D'}
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {d : D} (hd : d ∈ X.darts) : f (X.vertex d) = Y.vertex (f d) :=
  (hfcomm d hd).2.1

lemma face_image {X : DartMap D α} {Y : DartMap D' α} {f : D → D'}
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) :
    f (X.face d) = Y.face (f d) := by
  calc
    f (X.face d) = f (X.vertex (X.edge d)) := rfl
    _ = Y.vertex (f (X.edge d)) := vertex_image hfcomm (hX.edge_mem d hd)
    _ = Y.vertex (Y.edge (f d)) := congrArg Y.vertex (edge_image hfcomm hd)
    _ = Y.face (f d) := rfl

lemma iterate_mem {g : D → D} {S : Set D} (hg : Set.MapsTo g S S)
    {d : D} (hd : d ∈ S) (n : ℕ) : g^[n] d ∈ S :=
  (hg.iterate n) hd

lemma iterate_image {X : DartMap D α} {f : D → D'}
    {g : D → D} {g' : D' → D'}
    (hstep : ∀ d ∈ X.darts, f (g d) = g' (f d))
    (hg : Set.MapsTo g X.darts X.darts) {t : D} (ht : t ∈ X.darts) (n : ℕ) :
    f (g^[n] t) = g'^[n] (f t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact hstep _ (iterate_mem hg ht n)

lemma monoStep_image {X : DartMap D Colour} {Y : DartMap D' Colour} {f : D → D'}
    (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {c : Colour} {d d' : D} (h : X.monoStep c d d') :
    Y.monoStep c (f d) (f d') := by
  rcases h with ⟨hd, hd', hstep⟩
  refine ⟨hf.mapsTo hd, hf.mapsTo hd', ?_⟩
  rcases hstep with h | h | h
  · exact Or.inl ((vertex_image hfcomm hd).symm.trans (congrArg f h))
  · exact Or.inr (Or.inl ((vertex_image hfcomm hd').symm.trans (congrArg f h)))
  · exact Or.inr (Or.inr ⟨(edge_image hfcomm hd).symm.trans (congrArg f h.1),
      (hfcomm d hd).2.2.trans h.2.1, (hfcomm d' hd').2.2.trans h.2.2⟩)

lemma inCluster_image {X : DartMap D Colour} {Y : DartMap D' Colour} {f : D → D'}
    (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {c : Colour} {t d : D} (h : X.InCluster c t d) : Y.InCluster c (f t) (f d) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (monoStep_image hf hfcomm hstep)

lemma inCluster_preimage {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts)
    {y : D'} (hy : y ∈ Y.darts) (h : Y.InCluster c (f t) y) :
    ∃ d ∈ X.darts, f d = y ∧ X.InCluster c t d := by
  revert hy
  induction h with
  | refl => exact fun _ => ⟨t, ht, rfl, .refl⟩
  | @tail y z _ hstep ih =>
      intro hz
      have hy := hstep.1
      obtain ⟨d, hd, hfd, hpath⟩ := ih hy
      obtain ⟨d', hd', hfd'⟩ := hf.surjOn hz
      refine ⟨d', hd', hfd', hpath.tail ?_⟩
      refine ⟨hd, hd', ?_⟩
      rcases hstep.2.2 with h | h | h
      · left
        apply hf.injOn (hX.vertex_mem d hd) hd'
        calc
          f (X.vertex d) = Y.vertex (f d) := vertex_image hfcomm hd
          _ = Y.vertex y := congrArg Y.vertex hfd
          _ = z := h
          _ = f d' := hfd'.symm
      · right; left
        apply hf.injOn (hX.vertex_mem d' hd') hd
        calc
          f (X.vertex d') = Y.vertex (f d') := vertex_image hfcomm hd'
          _ = Y.vertex z := congrArg Y.vertex hfd'
          _ = y := h
          _ = f d := hfd.symm
      · right; right
        refine ⟨?_, ?_, ?_⟩
        · apply hf.injOn (hX.edge_mem d hd) hd'
          calc
            f (X.edge d) = Y.edge (f d) := edge_image hfcomm hd
            _ = Y.edge y := congrArg Y.edge hfd
            _ = z := h.1
            _ = f d' := hfd'.symm
        · exact (hfcomm d hd).2.2.symm.trans ((congrArg Y.deco hfd).trans h.2.1)
        · exact (hfcomm d' hd').2.2.symm.trans ((congrArg Y.deco hfd').trans h.2.2)

lemma inCluster_image_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t d : D} (ht : t ∈ X.darts) (hd : d ∈ X.darts) :
    X.InCluster c t d ↔ Y.InCluster c (f t) (f d) := by
  refine ⟨inCluster_image hf hfcomm, fun h => ?_⟩
  obtain ⟨d', hd', hfd', hpath⟩ := inCluster_preimage hf hfcomm hX ht (hf.mapsTo hd) h
  have heq : d' = d := hf.injOn hd' hd hfd'
  simpa [heq] using hpath

lemma isClusterDart_image_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t d : D} (ht : t ∈ X.darts) (hd : d ∈ X.darts) :
    X.IsClusterDart c t d ↔ Y.IsClusterDart c (f t) (f d) := by
  rw [DartMap.IsClusterDart, DartMap.IsClusterDart, inCluster_image_iff hf hfcomm hX ht hd,
    inCluster_image_iff hf hfcomm hX ht (hX.edge_mem d hd), edge_image hfcomm hd]

lemma exteriorStep_image {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t d d' : D} (ht : t ∈ X.darts)
    (h : X.exteriorStep c t d d') : Y.exteriorStep c (f t) (f d) (f d') := by
  rcases h with ⟨hd, hd', hstep⟩
  refine ⟨hf.mapsTo hd, hf.mapsTo hd', ?_⟩
  rcases hstep with h | h | h
  · exact Or.inl ((face_image hfcomm hX hd).symm.trans (congrArg f h))
  · exact Or.inr (Or.inl ((face_image hfcomm hX hd').symm.trans (congrArg f h)))
  · exact Or.inr (Or.inr ⟨(edge_image hfcomm hd).symm.trans (congrArg f h.1), fun hc =>
      h.2 ((isClusterDart_image_iff hf hfcomm hX ht hd).mpr hc)⟩)

lemma isExterior_image {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t d : D} (ht : t ∈ X.darts)
    (h : X.IsExterior c t d) : Y.IsExterior c (f t) (f d) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (exteriorStep_image hf hfcomm hX ht hstep)

lemma isExterior_preimage {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts)
    {y : D'} (hy : y ∈ Y.darts) (h : Y.IsExterior c (f t) y) :
    ∃ d ∈ X.darts, f d = y ∧ X.IsExterior c t d := by
  revert hy
  induction h with
  | refl => exact fun _ => ⟨t, ht, rfl, .refl⟩
  | @tail y z _ hstep ih =>
      intro hz
      have hy := hstep.1
      obtain ⟨d, hd, hfd, hpath⟩ := ih hy
      obtain ⟨d', hd', hfd'⟩ := hf.surjOn hz
      refine ⟨d', hd', hfd', hpath.tail ?_⟩
      refine ⟨hd, hd', ?_⟩
      rcases hstep.2.2 with h | h | h
      · left
        apply hf.injOn (hX.vertex_mem _ (hX.edge_mem _ hd)) hd'
        calc
          f (X.face d) = Y.face (f d) := face_image hfcomm hX hd
          _ = Y.face y := congrArg Y.face hfd
          _ = z := h
          _ = f d' := hfd'.symm
      · right; left
        apply hf.injOn (hX.vertex_mem _ (hX.edge_mem _ hd')) hd
        calc
          f (X.face d') = Y.face (f d') := face_image hfcomm hX hd'
          _ = Y.face z := congrArg Y.face hfd'
          _ = y := h
          _ = f d := hfd.symm
      · right; right
        refine ⟨?_, ?_⟩
        · apply hf.injOn (hX.edge_mem d hd) hd'
          calc
            f (X.edge d) = Y.edge (f d) := edge_image hfcomm hd
            _ = Y.edge y := congrArg Y.edge hfd
            _ = z := h.1
            _ = f d' := hfd'.symm
        · intro hc
          apply h.2
          have hc' := (isClusterDart_image_iff hf hfcomm hX ht hd).mp hc
          simpa only [hfd] using hc'

lemma isExterior_image_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t d : D} (ht : t ∈ X.darts) (hd : d ∈ X.darts) :
    X.IsExterior c t d ↔ Y.IsExterior c (f t) (f d) := by
  refine ⟨isExterior_image hf hfcomm hX ht, fun h => ?_⟩
  obtain ⟨d', hd', hfd', hpath⟩ := isExterior_preimage hf hfcomm hX ht (hf.mapsTo hd) h
  have heq : d' = d := hf.injOn hd' hd hfd'
  simpa [heq] using hpath

lemma hullDarts_mem_image_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t d : D} (ht : t ∈ X.darts) (hd : d ∈ X.darts) :
    d ∈ X.hullDarts c t ↔ f d ∈ Y.hullDarts c (f t) := by
  change (d ∈ X.darts ∧ (X.IsClusterDart c t d ∨ ¬ X.IsExterior c t d)) ↔
    (f d ∈ Y.darts ∧ (Y.IsClusterDart c (f t) (f d) ∨ ¬ Y.IsExterior c (f t) (f d)))
  rw [isClusterDart_image_iff hf hfcomm hX ht hd, isExterior_image_iff hf hfcomm hX ht hd]
  simp only [hd, hf.mapsTo hd, true_and]

lemma hullDarts_image {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts) :
    f '' X.hullDarts c t = Y.hullDarts c (f t) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨d, hd, rfl⟩
    exact (hullDarts_mem_image_iff hf hfcomm hX ht hd.1).mp hd
  · intro y hy
    obtain ⟨d, hd, hfd⟩ := hf.surjOn hy.1
    refine ⟨d, ?_, hfd⟩
    exact (hullDarts_mem_image_iff hf hfcomm hX ht hd).mpr (hfd ▸ hy)

lemma hullDarts_finite_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts) :
    (X.hullDarts c t).Finite ↔ (Y.hullDarts c (f t)).Finite := by
  rw [← hullDarts_image hf hfcomm hX ht]
  exact (Set.finite_image_iff (hf.injOn.mono fun _ hd => hd.1)).symm

lemma hullPerimeterAt_image {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts) :
    X.hullPerimeterAt c t = Y.hullPerimeterAt c (f t) := by
  have himage : f '' {d | d ∈ X.hullDarts c t ∧ X.IsExterior c t d} =
      {d | d ∈ Y.hullDarts c (f t) ∧ Y.IsExterior c (f t) d} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨d, ⟨hd, he⟩, rfl⟩
      exact ⟨(hullDarts_mem_image_iff hf hfcomm hX ht hd.1).mp hd,
        (isExterior_image_iff hf hfcomm hX ht hd.1).mp he⟩
    · rintro y ⟨hy, he⟩
      obtain ⟨d, hd, hfd⟩ := hf.surjOn hy.1
      have hd' : d ∈ X.hullDarts c t :=
        (hullDarts_mem_image_iff hf hfcomm hX ht hd).mpr (hfd ▸ hy)
      refine ⟨d, ⟨hd', ?_⟩, hfd⟩
      exact (isExterior_image_iff hf hfcomm hX ht hd).mpr (hfd ▸ he)
  rw [DartMap.hullPerimeterAt, DartMap.hullPerimeterAt, ← himage]
  exact (hf.injOn.mono fun _ hd => hd.1.1).encard_image.symm

lemma firstReturn_spec {g : D → D} {S : Set D} {x : D}
    (h : ∃ k : ℕ, g^[k + 1] x ∈ S) :
    ∃ k, 0 < k ∧ g^[k] x ∈ S ∧ (∀ j, 0 < j → j < k → g^[j] x ∉ S) ∧
      firstReturn g S x = g^[k] x := by
  classical
  unfold firstReturn
  rw [dite_eq_left h]
  refine ⟨Nat.find h + 1, Nat.succ_pos _, Nat.find_spec h, fun j hj hjk hjS => ?_, rfl⟩
  have hlt : j - 1 < Nat.find h := by omega
  have hmin := Nat.find_min h hlt
  rw [Nat.sub_add_cancel hj] at hmin
  exact hmin hjS

lemma firstReturn_eq_iterate {g : D → D} {S : Set D} {x : D} {k : ℕ}
    (hk : 0 < k) (hS : g^[k] x ∈ S) (hmin : ∀ j, 0 < j → j < k → g^[j] x ∉ S) :
    firstReturn g S x = g^[k] x := by
  obtain ⟨k', hk', hS', hmin', heq⟩ := firstReturn_spec (g := g) (S := S) (x := x)
    ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩
  rw [heq]
  rcases lt_trichotomy k' k with h | h | h
  · exact absurd hS' (hmin k' hk' h)
  · rw [h]
  · exact absurd hS (hmin' k hk h)

lemma firstReturn_vertex_image {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t d : D} (ht : t ∈ X.darts)
    (hd : d ∈ X.hullDarts c t) :
    f (firstReturn X.vertex (X.hullDarts c t) d) =
      firstReturn Y.vertex (Y.hullDarts c (f t)) (f d) := by
  obtain ⟨p, hp, hpd⟩ := hX.vertex_periodic d hd.1
  have hex : ∃ k : ℕ, X.vertex^[k + 1] d ∈ X.hullDarts c t :=
    ⟨p - 1, by rwa [Nat.sub_add_cancel hp, hpd]⟩
  obtain ⟨k, hk, hkS, hmin, heq⟩ := firstReturn_spec hex
  have hiter (n : ℕ) : f (X.vertex^[n] d) = Y.vertex^[n] (f d) :=
    iterate_image (fun x hx => vertex_image hfcomm hx) (fun x hx => hX.vertex_mem x hx) hd.1 n
  have hmem (n : ℕ) : X.vertex^[n] d ∈ X.hullDarts c t ↔
      Y.vertex^[n] (f d) ∈ Y.hullDarts c (f t) := by
    rw [← hiter n]
    exact hullDarts_mem_image_iff hf hfcomm hX ht (iterate_mem (fun x hx => hX.vertex_mem x hx) hd.1 n)
  have hY : firstReturn Y.vertex (Y.hullDarts c (f t)) (f d) = Y.vertex^[k] (f d) :=
    firstReturn_eq_iterate hk ((hmem k).mp hkS) fun j hj hjk hjS => hmin j hj hjk ((hmem j).mpr hjS)
  rw [heq, hY, hiter k]

lemma minimalPeriod_vertex_eq {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {t : D} (ht : t ∈ X.darts) :
    Function.minimalPeriod X.vertex t = Function.minimalPeriod Y.vertex (f t) := by
  have hiter (n : ℕ) : f (X.vertex^[n] t) = Y.vertex^[n] (f t) :=
    iterate_image (fun x hx => vertex_image hfcomm hx) (fun x hx => hX.vertex_mem x hx) ht n
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  constructor
  · intro hn
    show Y.vertex^[n] (f t) = f t
    rw [← hiter n, hn]
  · intro hn
    show X.vertex^[n] t = t
    apply hf.injOn (iterate_mem (fun x hx => hX.vertex_mem x hx) ht n) ht
    rw [hiter n]
    exact hn

lemma hullRoot_image {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts) :
    (X.hullRoot c t).map f = Y.hullRoot c (f t) := by
  classical
  have hiter (n : ℕ) : f (X.vertex^[n] t) = Y.vertex^[n] (f t) :=
    iterate_image (fun x hx => vertex_image hfcomm hx) (fun x hx => hX.vertex_mem x hx) ht n
  have hmem (n : ℕ) : X.vertex^[n] t ∈ X.hullDarts c t ↔
      Y.vertex^[n] (f t) ∈ Y.hullDarts c (f t) := by
    rw [← hiter n]
    exact hullDarts_mem_image_iff hf hfcomm hX ht (iterate_mem (fun x hx => hX.vertex_mem x hx) ht n)
  have hp := minimalPeriod_vertex_eq hf hfcomm hX ht
  have hfind : Nat.findGreatest (fun j => X.vertex^[j] t ∈ X.hullDarts c t)
      (Function.minimalPeriod X.vertex t - 1) =
      Nat.findGreatest (fun j => Y.vertex^[j] (f t) ∈ Y.hullDarts c (f t))
      (Function.minimalPeriod Y.vertex (f t) - 1) := by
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

lemma hullAt_isIsomorphic {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts) (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts) :
    (X.hullAt c t).IsIsomorphic (Y.hullAt c (f t)) := by
  refine ⟨f, ?_, hullRoot_image hf hfcomm hX ht, ?_⟩
  · have hInj : Set.InjOn f (X.hullDarts c t) := hf.injOn.mono fun _ hd => hd.1
    have hbij := hInj.bijOn_image
    rwa [hullDarts_image hf hfcomm hX ht] at hbij
  · intro d hd
    refine ⟨edge_image hfcomm hd.1, firstReturn_vertex_image hf hfcomm hX ht hd, rfl⟩

lemma hullColouredAt_isIsomorphic {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts) (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts) :
    (X.hullColouredAt c t).IsIsomorphic (Y.hullColouredAt c (f t)) := by
  refine ⟨f, ?_, hullRoot_image hf hfcomm hX ht, ?_⟩
  · have hInj : Set.InjOn f (X.hullDarts c t) := hf.injOn.mono fun _ hd => hd.1
    have hbij := hInj.bijOn_image
    rwa [hullDarts_image hf hfcomm hX ht] at hbij
  · intro d hd
    exact ⟨edge_image hfcomm hd.1, firstReturn_vertex_image hf hfcomm hX ht hd,
      (hfcomm d hd.1).2.2⟩

lemma hullAt_closed {X : DartMap D Colour} (hX : X.IsWellFormed)
    (c : Colour) (t : D) :
    (∀ ρ, (X.hullAt c t).root = some ρ → ρ ∈ (X.hullAt c t).darts) ∧
      (∀ d ∈ (X.hullAt c t).darts, (X.hullAt c t).edge d ∈ (X.hullAt c t).darts) ∧
      (∀ d ∈ (X.hullAt c t).darts, (X.hullAt c t).edge ((X.hullAt c t).edge d) = d) ∧
      (∀ d ∈ (X.hullAt c t).darts, (X.hullAt c t).vertex d ∈ (X.hullAt c t).darts) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    unfold DartMap.hullAt at hρ
    dsimp only at hρ
    unfold DartMap.hullRoot at hρ
    dsimp only at hρ
    split_ifs at hρ with h
    · exact Option.some.inj hρ ▸ h
  · intro d hd
    refine ⟨hX.edge_mem d hd.1, ?_⟩
    by_cases hc : X.IsClusterDart c t (X.edge d)
    · exact Or.inl hc
    · right
      intro he
      have hstep : X.exteriorStep c t (X.edge d) d := by
        refine ⟨hX.edge_mem d hd.1, hd.1, Or.inr (Or.inr ⟨hX.edge_edge d hd.1, hc⟩)⟩
      have hdext : X.IsExterior c t d := he.tail hstep
      rcases hd.2 with hcluster | hnext
      · exact hc ⟨hcluster.2, by simpa only [hX.edge_edge d hd.1] using hcluster.1⟩
      · exact hnext hdext
  · intro d hd
    exact hX.edge_edge d hd.1
  · intro d hd
    obtain ⟨p, hp, hpd⟩ := hX.vertex_periodic d hd.1
    obtain ⟨k, _, hkS, _, heq⟩ := firstReturn_spec (g := X.vertex) (S := X.hullDarts c t)
      (x := d) ⟨p - 1, by rwa [Nat.sub_add_cancel hp, hpd]⟩
    change firstReturn X.vertex (X.hullDarts c t) d ∈ X.hullDarts c t
    rw [heq]
    exact hkS


/-- Transport an isomorphism to a raw map along an isomorphism of dart maps. -/
lemma isIsoToRaw_of_iso {X : DartMap D α} {Y : DartMap D' α}
    (hXY : X.IsIsomorphic Y) {m : ℕ} {R : RawBoundaryMap m} {κ : Fin (2 * m) → α}
    (hR : X.IsIsoToRaw R κ) : Y.IsIsoToRaw R κ := by
  rcases hXY with ⟨f, hf, hfroot, hfcomm⟩
  rcases hR with ⟨g, hg, hgrange, hgroot, hgcomm⟩
  refine ⟨f ∘ g, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply hg
    apply hf.injOn
    · rw [← hgrange]
      exact ⟨i, rfl⟩
    · rw [← hgrange]
      exact ⟨j, rfl⟩
    · exact hij
  · rw [Set.range_comp, hgrange, hf.image_eq]
  · rw [← hfroot, hgroot]
    rfl
  · intro i
    have hgi : g i ∈ X.darts := by rw [← hgrange]; exact ⟨i, rfl⟩
    rcases hfcomm (g i) hgi with ⟨hfe, hfv, hfdeco⟩
    rcases hgcomm i with ⟨hge, hgv, hgdeco⟩
    refine ⟨?_, ?_, ?_⟩
    · calc
        Y.edge (f (g i)) = f (X.edge (g i)) := hfe.symm
        _ = f (g (R.rotation.edge i)) := congrArg f hge
    · calc
        Y.vertex (f (g i)) = f (X.vertex (g i)) := hfv.symm
        _ = f (g (R.rotation.vertex i)) := congrArg f hgv
    · exact hfdeco.trans hgdeco

/-- Forward transport of an isomorphism to a finite ball type. -/
lemma isIsoTo_of_iso {X : DartMap D α} {Y : DartMap D' α}
    (hXY : X.IsIsomorphic Y) {b : BallType α} (hb : X.IsIsoTo b) : Y.IsIsoTo b := by
  rcases hXY with ⟨f, hf, hfroot, hfcomm⟩
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rcases hb with ⟨hXroot, hXdarts⟩
    refine ⟨?_, ?_⟩
    · rw [← hfroot, hXroot]
      rfl
    · rw [← hf.image_eq, hXdarts]
      exact Set.image_empty f
  · exact isIsoToRaw_of_iso ⟨f, hf, hfroot, hfcomm⟩ hb

/-- Backward transport of an isomorphism to a finite ball type, using closure of the source. -/
lemma isIsoTo_of_iso_reverse {X : DartMap D α} {Y : DartMap D' α}
    (hXY : X.IsIsomorphic Y)
    (hXrootmem : ∀ ρ, X.root = some ρ → ρ ∈ X.darts)
    (hXedgemem : ∀ d ∈ X.darts, X.edge d ∈ X.darts)
    (hXvertexmem : ∀ d ∈ X.darts, X.vertex d ∈ X.darts)
    {b : BallType α} (hb : Y.IsIsoTo b) : X.IsIsoTo b := by
  classical
  rcases hXY with ⟨f, hf, hfroot, hfcomm⟩
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rcases hb with ⟨hYroot, hYdarts⟩
    refine ⟨?_, ?_⟩
    · cases hr : X.root with
      | none => rfl
      | some ρ =>
        rw [hr] at hfroot
        simp only [Option.map_some, hYroot] at hfroot
        contradiction
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hfd : f d ∈ Y.darts := hf.mapsTo hd
      rw [hYdarts] at hfd
      exact hfd
  · rcases hb with ⟨g, hg, hgrange, hgroot, hgcomm⟩
    have hgmem (i : Fin (2 * m)) : g i ∈ Y.darts := by
      rw [← hgrange]
      exact ⟨i, rfl⟩
    choose g₀ hg₀mem hg₀ using fun i => hf.surjOn (hgmem i)
    refine ⟨g₀, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      apply hg
      rw [← hg₀ i, ← hg₀ j, hij]
    · apply Set.Subset.antisymm
      · intro d hd
        obtain ⟨i, rfl⟩ := hd
        exact hg₀mem i
      · intro d hd
        have hfd : f d ∈ Y.darts := hf.mapsTo hd
        rw [← hgrange] at hfd
        obtain ⟨i, hi⟩ := hfd
        refine ⟨i, hf.injOn (hg₀mem i) hd ?_⟩
        rw [hg₀, hi]
    · cases hr : X.root with
      | none =>
        rw [hr] at hfroot
        simp only [Option.map_none, hgroot] at hfroot
        contradiction
      | some ρ =>
        have hρ : ρ ∈ X.darts := hXrootmem ρ hr
        have hroots : f ρ = g (chosenRaw M).rootDart := by
          rw [hr] at hfroot
          exact Option.some.inj (hfroot.trans hgroot)
        have heq : g₀ (chosenRaw M).rootDart = ρ := by
          apply hf.injOn (hg₀mem _) hρ
          rw [hg₀, hroots]
        exact congrArg some heq.symm
    · intro i
      have hcomm := hfcomm (g₀ i) (hg₀mem i)
      have hraw := hgcomm i
      refine ⟨?_, ?_, ?_⟩
      · apply hf.injOn (hXedgemem _ (hg₀mem i)) (hg₀mem _)
        calc
          f (X.edge (g₀ i)) = Y.edge (f (g₀ i)) := hcomm.1
          _ = Y.edge (g i) := congrArg Y.edge (hg₀ i)
          _ = g ((chosenRaw M).rotation.edge i) := hraw.1
          _ = f (g₀ ((chosenRaw M).rotation.edge i)) := (hg₀ _).symm
      · apply hf.injOn (hXvertexmem _ (hg₀mem i)) (hg₀mem _)
        calc
          f (X.vertex (g₀ i)) = Y.vertex (f (g₀ i)) := hcomm.2.1
          _ = Y.vertex (g i) := congrArg Y.vertex (hg₀ i)
          _ = g ((chosenRaw M).rotation.vertex i) := hraw.2.1
          _ = f (g₀ ((chosenRaw M).rotation.vertex i)) := (hg₀ _).symm
      · calc
          X.deco (g₀ i) = Y.deco (f (g₀ i)) := hcomm.2.2.symm
          _ = Y.deco (g i) := congrArg Y.deco (hg₀ i)
          _ = κ i := hraw.2.2

lemma face_mem {X : DartMap D Colour} (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) :
    X.face d ∈ X.darts :=
  hX.vertex_mem _ (hX.edge_mem _ hd)

lemma interfaceLetter_image {X : DartMap D Colour} {Y : DartMap D' Colour} {f : D → D'}
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) :
    Y.interfaceLetter (f d) = X.interfaceLetter d := by
  change Y.deco (Y.edge (Y.face (f d))) = X.deco (X.edge (X.face d))
  rw [← face_image hfcomm hX hd, ← edge_image hfcomm (face_mem hX hd)]
  exact (hfcomm _ (hX.edge_mem _ (face_mem hX hd))).2.2

lemma interfaceNext_mem {X : DartMap D Colour} (hX : X.IsWellFormed)
    {d : D} (hd : d ∈ X.darts) : X.interfaceNext d ∈ X.darts := by
  by_cases h : X.interfaceLetter d = .white
  · simp only [DartMap.interfaceNext, h, ite_true]
    exact hX.edge_mem _ (face_mem hX hd)
  · simp only [DartMap.interfaceNext, h, ite_false]
    exact hX.edge_mem _ (face_mem hX (face_mem hX hd))

lemma interfaceNext_image {X : DartMap D Colour} {Y : DartMap D' Colour} {f : D → D'}
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) :
    f (X.interfaceNext d) = Y.interfaceNext (f d) := by
  unfold DartMap.interfaceNext
  rw [← interfaceLetter_image hfcomm hX hd]
  split_ifs with h
  · calc
      f (X.edge (X.face d)) = Y.edge (f (X.face d)) := edge_image hfcomm (face_mem hX hd)
      _ = Y.edge (Y.face (f d)) := congrArg Y.edge (face_image hfcomm hX hd)
  · calc
      f (X.edge (X.face (X.face d))) = Y.edge (f (X.face (X.face d))) :=
        edge_image hfcomm (face_mem hX (face_mem hX hd))
      _ = Y.edge (Y.face (f (X.face d))) :=
        congrArg Y.edge (face_image hfcomm hX (face_mem hX hd))
      _ = Y.edge (Y.face (Y.face (f d))) :=
        congrArg (fun x => Y.edge (Y.face x)) (face_image hfcomm hX hd)

lemma minimalPeriod_interfaceNext_eq {X : DartMap D Colour} {Y : DartMap D' Colour}
    {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) {t : D} (ht : t ∈ X.darts) :
    Function.minimalPeriod X.interfaceNext t = Function.minimalPeriod Y.interfaceNext (f t) := by
  have hiter (n : ℕ) : f (X.interfaceNext^[n] t) = Y.interfaceNext^[n] (f t) :=
    iterate_image (fun x hx => interfaceNext_image hfcomm hX hx)
      (fun x hx => interfaceNext_mem hX hx) ht n
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  constructor
  · intro hn
    show Y.interfaceNext^[n] (f t) = f t
    rw [← hiter n, hn]
  · intro hn
    show X.interfaceNext^[n] t = t
    apply hf.injOn (iterate_mem (fun x hx => interfaceNext_mem hX hx) ht n) ht
    rw [hiter n]
    exact hn


end DartMap

end PercolationLooptrees.Proofs.HullTransport

namespace PercolationLooptrees.DartMap

open Proofs.HullTransport.DartMap

variable {D D' : Type}

/-- A vertex colouring is preserved in both directions by a dart-map isomorphism. -/
theorem IsIsomorphic.isVertexColouring_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) : X.IsVertexColouring ↔ Y.IsVertexColouring := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  clear hfroot
  constructor
  · intro hc d hd
    obtain ⟨x, hx, hfx⟩ := hf.surjOn hd
    rw [← hfx]
    calc
      Y.deco (Y.vertex (f x)) = Y.deco (f (X.vertex x)) :=
        congrArg Y.deco (vertex_image hfcomm hx).symm
      _ = X.deco (X.vertex x) := (hfcomm _ (hX.vertex_mem x hx)).2.2
      _ = X.deco x := hc x hx
      _ = Y.deco (f x) := (hfcomm x hx).2.2.symm
  · intro hc d hd
    calc
      X.deco (X.vertex d) = Y.deco (f (X.vertex d)) :=
        (hfcomm _ (hX.vertex_mem d hd)).2.2.symm
      _ = Y.deco (Y.vertex (f d)) := congrArg Y.deco (vertex_image hfcomm hd)
      _ = Y.deco (f d) := hc (f d) (hf.mapsTo hd)
      _ = X.deco d := (hfcomm d hd).2.2

/-- Niceness is preserved in both directions by a dart-map isomorphism. -/
theorem IsIsomorphic.isNice_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) : X.IsNice ↔ Y.IsNice := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  constructor
  · rintro ⟨ρ, hr, hρ, hw, hb⟩
    have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
    refine ⟨f ρ, hrY, hf.mapsTo hρ, (hfcomm ρ hρ).2.2.trans hw, ?_⟩
    rw [← edge_image hfcomm hρ]
    exact (hfcomm _ (hX.edge_mem ρ hρ)).2.2.trans hb
  · rintro ⟨ρ, hr, hρ, hw, hb⟩
    have hrmap : X.root.map f = some ρ := hfroot.trans hr
    cases hrX : X.root with
    | none => rw [hrX] at hrmap; contradiction
    | some ρX =>
        have hρX : ρX ∈ X.darts := hX.root_mem ρX hrX
        have hfd : f ρX = ρ := by
          rw [hrX] at hrmap
          exact Option.some.inj hrmap
        refine ⟨ρX, hrX, hρX, ?_, ?_⟩
        · exact (hfcomm ρX hρX).2.2.symm.trans ((congrArg Y.deco hfd).trans hw)
        · calc
            X.deco (X.edge ρX) = Y.deco (f (X.edge ρX)) :=
              (hfcomm _ (hX.edge_mem ρX hρX)).2.2.symm
            _ = Y.deco (Y.edge (f ρX)) := congrArg Y.deco (edge_image hfcomm hρX)
            _ = Y.deco (Y.edge ρ) := congrArg (fun x => Y.deco (Y.edge x)) hfd
            _ = .black := hb

/-- The white hull is invariant under isomorphism. -/
theorem IsIsomorphic.whiteHull {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) : X.whiteHull.IsIsomorphic Y.whiteHull := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      refine ⟨f, ?_, ?_, ?_⟩
      · simp only [DartMap.whiteHull, hr, hrY, DartMap.empty]
        exact Set.bijOn_empty f
      · simp only [DartMap.whiteHull, hr, hrY]
        rfl
      · simp only [DartMap.whiteHull, hr, hrY]
        exact fun d hd => hd.elim
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      simp only [DartMap.whiteHull, hr, hrY]
      exact hullAt_isIsomorphic hf hfcomm hX (hX.root_mem ρ hr)

/-- The black hull is invariant under isomorphism. -/
theorem IsIsomorphic.blackHull {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) : X.blackHull.IsIsomorphic Y.blackHull := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      refine ⟨f, ?_, ?_, ?_⟩
      · simp only [DartMap.blackHull, hr, hrY, DartMap.empty]
        exact Set.bijOn_empty f
      · simp only [DartMap.blackHull, hr, hrY]
        rfl
      · simp only [DartMap.blackHull, hr, hrY]
        exact fun d hd => hd.elim
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
      simp only [DartMap.blackHull, hr, hrY]
      rw [← edge_image hfcomm hρ]
      exact hullAt_isIsomorphic hf hfcomm hX (hX.edge_mem ρ hρ)

/-- The coloured white hull is invariant under isomorphism. -/
theorem IsIsomorphic.whiteHullColoured {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) :
    X.whiteHullColoured.IsIsomorphic Y.whiteHullColoured := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      refine ⟨f, ?_, ?_, ?_⟩
      · simp only [DartMap.whiteHullColoured, hr, hrY]
        exact Set.bijOn_empty f
      · simp only [DartMap.whiteHullColoured, hr, hrY]
        rfl
      · simp only [DartMap.whiteHullColoured, hr, hrY]
        exact fun d hd => hd.elim
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      simp only [DartMap.whiteHullColoured, hr, hrY]
      exact hullColouredAt_isIsomorphic hf hfcomm hX (hX.root_mem ρ hr)

/-- The coloured black hull is invariant under isomorphism. -/
theorem IsIsomorphic.blackHullColoured {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) :
    X.blackHullColoured.IsIsomorphic Y.blackHullColoured := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      refine ⟨f, ?_, ?_, ?_⟩
      · simp only [DartMap.blackHullColoured, hr, hrY]
        exact Set.bijOn_empty f
      · simp only [DartMap.blackHullColoured, hr, hrY]
        rfl
      · simp only [DartMap.blackHullColoured, hr, hrY]
        exact fun d hd => hd.elim
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
      simp only [DartMap.blackHullColoured, hr, hrY]
      rw [← edge_image hfcomm hρ]
      exact hullColouredAt_isIsomorphic hf hfcomm hX (hX.edge_mem ρ hρ)

/-- The white perimeter is invariant under isomorphism. -/
theorem IsIsomorphic.whitePerimeter_eq {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) : X.whitePerimeter = Y.whitePerimeter := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      simp [DartMap.whitePerimeter, hr, hrY]
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      simp only [DartMap.whitePerimeter, hr, hrY]
      exact hullPerimeterAt_image hf hfcomm hX (hX.root_mem ρ hr)

/-- The black perimeter is invariant under isomorphism. -/
theorem IsIsomorphic.blackPerimeter_eq {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) : X.blackPerimeter = Y.blackPerimeter := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      simp [DartMap.blackPerimeter, hr, hrY]
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
      simp only [DartMap.blackPerimeter, hr, hrY]
      rw [← edge_image hfcomm hρ]
      exact hullPerimeterAt_image hf hfcomm hX (hX.edge_mem ρ hρ)

/-- Finiteness of the white hull is invariant under isomorphism. -/
theorem IsIsomorphic.whiteHull_finite_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) :
    X.whiteHull.darts.Finite ↔ Y.whiteHull.darts.Finite := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      simp [DartMap.whiteHull, hr, hrY, DartMap.empty]
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      simp only [DartMap.whiteHull, hr, hrY, DartMap.hullAt]
      exact hullDarts_finite_iff hf hfcomm hX (hX.root_mem ρ hr)

/-- Finiteness of the black hull is invariant under isomorphism. -/
theorem IsIsomorphic.blackHull_finite_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) :
    X.blackHull.darts.Finite ↔ Y.blackHull.darts.Finite := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      simp [DartMap.blackHull, hr, hrY, DartMap.empty]
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
      simp only [DartMap.blackHull, hr, hrY, DartMap.hullAt]
      rw [← edge_image hfcomm hρ]
      exact hullDarts_finite_iff hf hfcomm hX (hX.edge_mem ρ hρ)

/-- Closure of the white hull under its root, edges and induced rotation. -/
theorem IsWellFormed.whiteHull_closed {X : DartMap D Colour} (hX : X.IsWellFormed) :
    (∀ ρ, X.whiteHull.root = some ρ → ρ ∈ X.whiteHull.darts) ∧
      (∀ d ∈ X.whiteHull.darts, X.whiteHull.edge d ∈ X.whiteHull.darts) ∧
      (∀ d ∈ X.whiteHull.darts, X.whiteHull.edge (X.whiteHull.edge d) = d) ∧
      (∀ d ∈ X.whiteHull.darts, X.whiteHull.vertex d ∈ X.whiteHull.darts) := by
  cases hr : X.root with
  | none => simp [DartMap.whiteHull, hr, DartMap.empty]
  | some ρ =>
      simp only [DartMap.whiteHull, hr]
      exact hullAt_closed hX .white ρ

/-- Closure of the black hull under its root, edges and induced rotation. -/
theorem IsWellFormed.blackHull_closed {X : DartMap D Colour} (hX : X.IsWellFormed) :
    (∀ ρ, X.blackHull.root = some ρ → ρ ∈ X.blackHull.darts) ∧
      (∀ d ∈ X.blackHull.darts, X.blackHull.edge d ∈ X.blackHull.darts) ∧
      (∀ d ∈ X.blackHull.darts, X.blackHull.edge (X.blackHull.edge d) = d) ∧
      (∀ d ∈ X.blackHull.darts, X.blackHull.vertex d ∈ X.blackHull.darts) := by
  cases hr : X.root with
  | none => simp [DartMap.blackHull, hr, DartMap.empty]
  | some ρ =>
      simp only [DartMap.blackHull, hr]
      exact hullAt_closed hX .black (X.edge ρ)

/-- Closure of the coloured white hull under its root, edges and induced rotation. -/
theorem IsWellFormed.whiteHullColoured_closed {X : DartMap D Colour} (hX : X.IsWellFormed) :
    (∀ ρ, X.whiteHullColoured.root = some ρ → ρ ∈ X.whiteHullColoured.darts) ∧
      (∀ d ∈ X.whiteHullColoured.darts, X.whiteHullColoured.edge d ∈ X.whiteHullColoured.darts) ∧
      (∀ d ∈ X.whiteHullColoured.darts,
        X.whiteHullColoured.edge (X.whiteHullColoured.edge d) = d) ∧
      (∀ d ∈ X.whiteHullColoured.darts,
        X.whiteHullColoured.vertex d ∈ X.whiteHullColoured.darts) := by
  cases hr : X.root with
  | none => simp [DartMap.whiteHullColoured, hr]
  | some ρ =>
      simp only [DartMap.whiteHullColoured, hr]
      exact hullAt_closed hX .white ρ

/-- Closure of the coloured black hull under its root, edges and induced rotation. -/
theorem IsWellFormed.blackHullColoured_closed {X : DartMap D Colour} (hX : X.IsWellFormed) :
    (∀ ρ, X.blackHullColoured.root = some ρ → ρ ∈ X.blackHullColoured.darts) ∧
      (∀ d ∈ X.blackHullColoured.darts, X.blackHullColoured.edge d ∈ X.blackHullColoured.darts) ∧
      (∀ d ∈ X.blackHullColoured.darts,
        X.blackHullColoured.edge (X.blackHullColoured.edge d) = d) ∧
      (∀ d ∈ X.blackHullColoured.darts,
        X.blackHullColoured.vertex d ∈ X.blackHullColoured.darts) := by
  cases hr : X.root with
  | none => simp [DartMap.blackHullColoured, hr]
  | some ρ =>
      simp only [DartMap.blackHullColoured, hr]
      exact hullAt_closed hX .black (X.edge ρ)

/-- The finite white hull boundary is invariant under isomorphism. -/
theorem IsIsomorphic.isWhiteHull_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) (t : ExposureBoundaryMap) :
    X.IsWhiteHull t ↔ Y.IsWhiteHull t := by
  change X.whiteHull.IsIsoTo (ballOf t) ↔ Y.whiteHull.IsIsoTo (ballOf t)
  have hh := h.whiteHull hX
  refine ⟨isIsoTo_of_iso hh, fun hb => ?_⟩
  obtain ⟨hroot, hedge, _, hvertex⟩ := hX.whiteHull_closed
  exact isIsoTo_of_iso_reverse hh hroot hedge hvertex hb

/-- The finite black hull boundary is invariant under isomorphism. -/
theorem IsIsomorphic.isBlackHull_iff {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) (t : ExposureBoundaryMap) :
    X.IsBlackHull t ↔ Y.IsBlackHull t := by
  change X.blackHull.IsIsoTo (ballOf t) ↔ Y.blackHull.IsIsoTo (ballOf t)
  have hh := h.blackHull hX
  refine ⟨isIsoTo_of_iso hh, fun hb => ?_⟩
  obtain ⟨hroot, hedge, _, hvertex⟩ := hX.blackHull_closed
  exact isIsoTo_of_iso_reverse hh hroot hedge hvertex hb

/-- The necklace word is invariant under isomorphism. -/
theorem IsIsomorphic.necklaceWord_eq {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) : X.necklaceWord = Y.necklaceWord := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  cases hr : X.root with
  | none =>
      have hrY : Y.root = none := by rw [← hfroot, hr]; rfl
      simp [DartMap.necklaceWord, hr, hrY]
  | some ρ =>
      have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
      have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
      have hp := minimalPeriod_interfaceNext_eq hf hfcomm hX hρ
      have hiter (n : ℕ) : f (X.interfaceNext^[n] ρ) = Y.interfaceNext^[n] (f ρ) :=
        iterate_image (fun x hx => interfaceNext_image hfcomm hX hx)
          (fun x hx => interfaceNext_mem hX hx) hρ n
      simp only [DartMap.necklaceWord, hr, hrY, hp]
      apply List.map_congr_left
      intro k _
      calc
        X.interfaceLetter (X.interfaceNext^[k] ρ) =
            Y.interfaceLetter (f (X.interfaceNext^[k] ρ)) :=
          (interfaceLetter_image hfcomm hX
            (iterate_mem (fun x hx => interfaceNext_mem hX hx) hρ k)).symm
        _ = Y.interfaceLetter (Y.interfaceNext^[k] (f ρ)) :=
          congrArg Y.interfaceLetter (hiter k)

/-- Colour reversal commutes with isomorphism. -/
theorem IsIsomorphic.flip {X : DartMap D Colour} {Y : DartMap D' Colour}
    (h : X.IsIsomorphic Y) : X.flip.IsIsomorphic Y.flip := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  refine ⟨f, hf, hfroot, ?_⟩
  intro d hd
  refine ⟨hfcomm d hd |>.1, hfcomm d hd |>.2.1, ?_⟩
  change (match Y.deco (f d) with | .white => Colour.black | .black => Colour.white) =
    (match X.deco d with | .white => Colour.black | .black => Colour.white)
  rw [(hfcomm d hd).2.2]

end PercolationLooptrees.DartMap
