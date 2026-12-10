module

public import PercolationLooptrees.Proofs.Shared.DartMapIso
public import PercolationLooptrees.Proofs.Shared.SubmapPlanar

/-!
# Closed balls and transport along dart-map isomorphisms

Closedness is inherited by balls, and an isomorphism of closed dart maps induces an isomorphism on
every ball. The proof transports vertex orbits, reachability sets, and first-return maps.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees

namespace DartMap

variable {D D' α : Type}

/-- Balls of closed dart maps are closed. -/
theorem IsClosed.ball {X : DartMap D α} (hX : X.IsClosed) (r : ℕ) : (X.ball r).IsClosed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    by_cases hr : r = 0
    · simp [DartMap.ball, DartMap.restrict, hr] at hρ
    · have hroot : X.root = some ρ := by
        simpa [DartMap.ball, DartMap.restrict, hr] using hρ
      apply (Proofs.SubmapPlanar.mem_ballDarts X r ρ).mpr
      refine ⟨hX.root_mem ρ hroot, 0, Nat.pos_of_ne_zero hr, Or.inl ?_⟩
      exact (Proofs.SubmapPlanar.mem_reach_zero X ρ).mpr
        ⟨hX.root_mem ρ hroot, ρ, hroot, 0, rfl⟩
  · intro d hd
    rcases (Proofs.SubmapPlanar.mem_ballDarts X r d).mp hd with ⟨hdD, n, hn, hdreach | hdreach⟩
    · apply (Proofs.SubmapPlanar.mem_ballDarts X r (X.edge d)).mpr
      exact ⟨hX.edge_mem d hdD, n, hn, Or.inr (by rwa [hX.edge_edge d hdD])⟩
    · apply (Proofs.SubmapPlanar.mem_ballDarts X r (X.edge d)).mpr
      exact ⟨hX.edge_mem d hdD, n, hn, Or.inl hdreach⟩
  · intro d hd
    exact hX.edge_edge d ((Proofs.SubmapPlanar.mem_ballDarts X r d).mp hd).1
  · intro d hd
    change firstReturn X.vertex (X.ballDarts r) d ∈ X.ballDarts r
    by_cases hret : ∃ k : ℕ, X.vertex^[k + 1] d ∈ X.ballDarts r
    · obtain ⟨k, hk, hkS, hmin, hfr⟩ := Proofs.SubmapPlanar.firstReturn_spec hret
      rw [hfr]
      exact hkS
    · unfold firstReturn
      rw [dite_eq_right hret]
      exact hd

end DartMap

namespace Proofs.BallIso

open Proofs.SubmapPlanar


variable {D D' α : Type} {X : DartMap D α} {Y : DartMap D' α}

/-- All iterates of the vertex map of a closed dart map remain on its darts. -/
private lemma vertex_iterate_mem (hX : X.IsClosed) {d : D} (hd : d ∈ X.darts) (n : ℕ) :
    X.vertex^[n] d ∈ X.darts := by
  induction n with
  | zero => exact hd
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using hX.vertex_mem (X.vertex^[n] d) ih

/-- An isomorphism conjugates every finite vertex orbit. -/
private lemma map_vertex_iterate {f : D → D'}
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsClosed) {d : D} (hd : d ∈ X.darts) (n : ℕ) :
    f (X.vertex^[n] d) = Y.vertex^[n] (f d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      calc
        f (X.vertex (X.vertex^[n] d)) = Y.vertex (f (X.vertex^[n] d)) :=
          (hfcomm (X.vertex^[n] d) (vertex_iterate_mem hX hd n)).2.1
        _ = Y.vertex (Y.vertex^[n] (f d)) := congrArg Y.vertex ih

/-- Forward transport of the same-vertex relation. -/
private lemma map_sameVertex {f : D → D'}
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsClosed) {d e : D} (hd : d ∈ X.darts) (hde : X.SameVertex d e) :
    Y.SameVertex (f d) (f e) := by
  obtain ⟨k, hk⟩ := hde
  refine ⟨k, ?_⟩
  rw [← map_vertex_iterate hfcomm hX hd k, hk]

/-- Backward transport of the same-vertex relation along a dart bijection. -/
private lemma sameVertex_of_map {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsClosed) {d e : D} (hd : d ∈ X.darts) (he : e ∈ X.darts)
    (hde : Y.SameVertex (f d) (f e)) : X.SameVertex d e := by
  obtain ⟨k, hk⟩ := hde
  refine ⟨k, hf.injOn (vertex_iterate_mem hX hd k) he ?_⟩
  rw [map_vertex_iterate hfcomm hX hd k, hk]

/-- Reachability sets are transported by an isomorphism of closed dart maps. -/
private lemma reach_image {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsClosed) (n : ℕ) : f '' X.reach n = Y.reach n := by
  induction n with
  | zero =>
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases (mem_reach_zero X x).mp hx with ⟨hxD, ρ, hρ, hρx⟩
        apply (mem_reach_zero Y (f x)).mpr
        refine ⟨hf.mapsTo hxD, f ρ, ?_, map_sameVertex hfcomm hX (hX.root_mem ρ hρ) hρx⟩
        rw [← hfroot, hρ]
        rfl
      · intro hy
        have hyD : y ∈ Y.darts := (mem_reach_zero Y y).mp hy |>.1
        obtain ⟨x, hx, rfl⟩ := hf.surjOn hyD
        refine ⟨x, ?_, rfl⟩
        rcases (mem_reach_zero Y (f x)).mp hy with ⟨hyD, ρ', hρ', hρ'x⟩
        apply (mem_reach_zero X x).mpr
        cases hr : X.root with
        | none => simp [hr, hρ'] at hfroot
        | some ρ =>
            have hρD : ρ ∈ X.darts := hX.root_mem ρ hr
            have hrY : Y.root = some (f ρ) := by rw [← hfroot, hr]; rfl
            have hρeq : ρ' = f ρ := Option.some.inj (hρ'.symm.trans hrY)
            rw [hρeq] at hρ'x
            exact ⟨hx, ρ, rfl, sameVertex_of_map hf hfcomm hX hρD hx hρ'x⟩
  | succ n ih =>
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        apply (mem_reach_succ Y n (f x)).mpr
        rcases (mem_reach_succ X n x).mp hx with hx | ⟨hxD, d', hd', hd'x⟩
        · exact Or.inl (by rw [← ih]; exact ⟨x, hx, rfl⟩)
        · refine Or.inr ⟨hf.mapsTo hxD, f d', ?_, ?_⟩
          · rw [← ih]
            exact ⟨d', hd', rfl⟩
          · have hd'D : d' ∈ X.darts := reach_subset_darts X n hd'
            have hm := map_sameVertex hfcomm hX (hX.edge_mem d' hd'D) hd'x
            rwa [(hfcomm d' hd'D).1] at hm
      · intro hy
        have hyD : y ∈ Y.darts := reach_subset_darts Y (n + 1) hy
        obtain ⟨x, hx, rfl⟩ := hf.surjOn hyD
        have hback {d : D} (hd : d ∈ X.darts) (hfd : f d ∈ Y.reach n) : d ∈ X.reach n := by
          rw [← ih] at hfd
          obtain ⟨e, he, hef⟩ := hfd
          have hed : e = d := hf.injOn (reach_subset_darts X n he) hd hef
          rwa [hed] at he
        refine ⟨x, ?_, rfl⟩
        apply (mem_reach_succ X n x).mpr
        rcases (mem_reach_succ Y n (f x)).mp hy with hy | ⟨hyD, d', hd', hd'x⟩
        · exact Or.inl (hback hx hy)
        · obtain ⟨d₀, hd₀, rfl⟩ := hf.surjOn (reach_subset_darts Y n hd')
          have hd₀reach : d₀ ∈ X.reach n := hback hd₀ hd'
          have hd₀D : d₀ ∈ X.darts := reach_subset_darts X n hd₀reach
          refine Or.inr ⟨hx, d₀, hd₀reach, ?_⟩
          rw [← (hfcomm d₀ hd₀D).1] at hd'x
          exact sameVertex_of_map hf hfcomm hX (hX.edge_mem d₀ hd₀D) hx hd'x

/-- Membership in a reachability set can be tested after applying the isomorphism. -/
private lemma mem_reach_of_map {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsClosed) {d : D} (hd : d ∈ X.darts)
    (n : ℕ) (hfd : f d ∈ Y.reach n) : d ∈ X.reach n := by
  rw [← reach_image hf hfroot hfcomm hX n] at hfd
  obtain ⟨e, he, hef⟩ := hfd
  have hed : e = d := hf.injOn (reach_subset_darts X n he) hd hef
  rwa [hed] at he

/-- Ball dart sets are transported by an isomorphism of closed dart maps. -/
private lemma ballDarts_image {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsClosed) (r : ℕ) : f '' X.ballDarts r = Y.ballDarts r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_ballDarts X r x).mp hx with ⟨hxD, n, hn, hxreach | hxreach⟩
    · apply (mem_ballDarts Y r (f x)).mpr
      refine ⟨hf.mapsTo hxD, n, hn, Or.inl ?_⟩
      rw [← reach_image hf hfroot hfcomm hX n]
      exact ⟨x, hxreach, rfl⟩
    · apply (mem_ballDarts Y r (f x)).mpr
      refine ⟨hf.mapsTo hxD, n, hn, Or.inr ?_⟩
      rw [← (hfcomm x hxD).1, ← reach_image hf hfroot hfcomm hX n]
      exact ⟨X.edge x, hxreach, rfl⟩
  · intro hy
    have hyD : y ∈ Y.darts := (mem_ballDarts Y r y).mp hy |>.1
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hyD
    refine ⟨x, ?_, rfl⟩
    rcases (mem_ballDarts Y r (f x)).mp hy with ⟨hyD, n, hn, hxreach | hxreach⟩
    · apply (mem_ballDarts X r x).mpr
      exact ⟨hx, n, hn, Or.inl (mem_reach_of_map hf hfroot hfcomm hX hx n hxreach)⟩
    · apply (mem_ballDarts X r x).mpr
      refine ⟨hx, n, hn, Or.inr ?_⟩
      rw [← (hfcomm x hx).1] at hxreach
      exact mem_reach_of_map hf hfroot hfcomm hX (hX.edge_mem x hx) n hxreach

/-- First returns to a dart set are transported by an isomorphism of closed dart maps. -/
private lemma map_firstReturn {f : D → D'} (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsClosed) {S : Set D} (hS : S ⊆ X.darts) {d : D} (hd : d ∈ X.darts) :
    f (firstReturn X.vertex S d) = firstReturn Y.vertex (f '' S) (f d) := by
  classical
  by_cases hret : ∃ k : ℕ, X.vertex^[k + 1] d ∈ S
  · obtain ⟨k, hk, hkS, hmin, hfr⟩ := firstReturn_spec hret
    have hmap : f (X.vertex^[k] d) = Y.vertex^[k] (f d) :=
      map_vertex_iterate hfcomm hX hd k
    rw [hfr, hmap]
    symm
    apply firstReturn_eq_iterate hk
    · exact ⟨X.vertex^[k] d, hkS, hmap⟩
    · intro j hj hjk hjS
      obtain ⟨x, hxS, hxeq⟩ := hjS
      have heq : X.vertex^[j] d = x := hf.injOn (vertex_iterate_mem hX hd j) (hS hxS) (by
        rw [map_vertex_iterate hfcomm hX hd j]
        exact hxeq.symm)
      exact hmin j hj hjk (by rwa [heq])
  · have hnret : ¬∃ k : ℕ, Y.vertex^[k + 1] (f d) ∈ f '' S := by
      rintro ⟨k, hk⟩
      obtain ⟨x, hxS, hxeq⟩ := hk
      apply hret
      refine ⟨k, ?_⟩
      have heq : X.vertex^[k + 1] d = x :=
        hf.injOn (vertex_iterate_mem hX hd (k + 1)) (hS hxS) (by
          rw [map_vertex_iterate hfcomm hX hd (k + 1)]
          exact hxeq.symm)
      rwa [heq]
    unfold firstReturn
    rw [dite_eq_right hret, dite_eq_right hnret]

end Proofs.BallIso

namespace DartMap

variable {D D' α : Type}

/-- Isomorphisms of closed dart maps induce isomorphisms of all their balls. -/
theorem IsIsomorphic.ball {X : DartMap D α} {Y : DartMap D' α} (h : X.IsIsomorphic Y)
    (hX : X.IsClosed) (r : ℕ) : (X.ball r).IsIsomorphic (Y.ball r) := by
  classical
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  have himg : f '' X.ballDarts r = Y.ballDarts r :=
    Proofs.BallIso.ballDarts_image hf hfroot hfcomm hX r
  have hsub : X.ballDarts r ⊆ X.darts := fun d hd => (Proofs.SubmapPlanar.mem_ballDarts X r d).mp hd |>.1
  have hbij : Set.BijOn f (X.ball r).darts (Y.ball r).darts := by
    change Set.BijOn f (X.ballDarts r) (Y.ballDarts r)
    refine ⟨?_, hf.injOn.mono hsub, ?_⟩
    · intro d hd
      rw [← himg]
      exact ⟨d, hd, rfl⟩
    · intro y hy
      rw [← himg] at hy
      obtain ⟨d, hd, hdy⟩ := hy
      exact ⟨d, hd, hdy⟩
  refine ⟨f, hbij, ?_, ?_⟩
  · by_cases hr : r = 0
    · simp [DartMap.ball, DartMap.restrict, hr]
    · simpa [DartMap.ball, DartMap.restrict, hr] using hfroot
  · intro d hd
    have hdD : d ∈ X.darts := hsub hd
    refine ⟨(hfcomm d hdD).1, ?_, (hfcomm d hdD).2.2⟩
    change f (firstReturn X.vertex (X.ballDarts r) d) =
      firstReturn Y.vertex (Y.ballDarts r) (f d)
    rw [Proofs.BallIso.map_firstReturn hf hfcomm hX hsub hdD, himg]

/-- Root reversal preserves isomorphism of closed dart maps. -/
theorem IsIsomorphic.reverse {X : DartMap D α} {Y : DartMap D' α} (h : X.IsIsomorphic Y)
    (hX : X.IsClosed) : X.reverse.IsIsomorphic Y.reverse := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  refine ⟨f, hf, ?_, ?_⟩
  · cases hr : X.root with
    | none => simpa [DartMap.reverse, hr] using hfroot.symm
    | some ρ =>
        have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
        rw [hr] at hfroot
        simp only [Option.map_some] at hfroot
        simp only [DartMap.reverse, hr, Option.map_some]
        rw [← hfroot]
        simp only [Option.map_some, Option.some.injEq]
        exact (hfcomm ρ hρ).1
  · intro d hd
    exact hfcomm d hd

/-- Isomorphic closed dart maps determine the same local map. -/
theorem IsIsomorphic.toLocal_eq {X : DartMap D α} {Y : DartMap D' α} (h : X.IsIsomorphic Y)
    (hX : X.IsClosed) : X.toLocal = Y.toLocal := by
  classical
  have hc' (r : ℕ) : (X.ball r).classify = (Y.ball r).classify :=
    (h.ball hX r).classify_eq_of_isClosed (hX.ball r)
  have hc : (fun r => (X.ball r).classify) = (fun r => (Y.ball r).classify) := funext hc'
  unfold DartMap.toLocal
  by_cases hXc : ∀ r, ((X.ball (r + 1)).classify).truncate r = (X.ball r).classify
  · have hYc : ∀ r, ((Y.ball (r + 1)).classify).truncate r = (Y.ball r).classify := by
      intro r
      rw [← hc' (r + 1), ← hc' r]
      exact hXc r
    rw [dite_eq_left hXc, dite_eq_left hYc]
    congr
  · have hnYc : ¬∀ r, ((Y.ball (r + 1)).classify).truncate r = (Y.ball r).classify := by
      intro hYc
      apply hXc
      intro r
      rw [hc' (r + 1), hc' r]
      exact hYc r
    rw [dite_eq_right hXc, dite_eq_right hnYc]

end DartMap

end PercolationLooptrees
