module

public import PercolationLooptrees.Proofs.Shared.BallIso
public import PercolationLooptrees.Proofs.Shared.Balls
public import PercolationLooptrees.Proofs.Shared.LibraryBridge
public import Mathlib.Data.Nat.Pairing

/-!
# Canonical realization of a local map

A dart receives its label at the first ball in which it appears. Edges and decorations
are read in that ball. Rotations are read two stages later, when the full vertex is
visible. These rules also apply to the empty presentations of the vertex map.
-/

noncomputable section

open BGW.RandomMaps Function

namespace PercolationLooptrees.Proofs.Realization

open SubmapPlanar

section Transport

variable {D D' α : Type} {X : DartMap D α} {Y : DartMap D' α}

-- The transport arguments from BallIso, keeping the specified dart bijection.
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

private lemma ball_with_witness {X : DartMap D α} {Y : DartMap D' α} {f : D → D'}
    (hf : Set.BijOn f X.darts Y.darts) (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsClosed) (r : ℕ) :
    Set.BijOn f (X.ball r).darts (Y.ball r).darts ∧
      (X.ball r).root.map f = (Y.ball r).root ∧
      ∀ d ∈ (X.ball r).darts, f ((X.ball r).edge d) = (Y.ball r).edge (f d) ∧
        f ((X.ball r).vertex d) = (Y.ball r).vertex (f d) ∧
        (Y.ball r).deco (f d) = (X.ball r).deco d := by
  classical
  have himg : f '' X.ballDarts r = Y.ballDarts r :=
    ballDarts_image hf hfroot hfcomm hX r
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
  refine ⟨hbij, ?_, ?_⟩
  · by_cases hr : r = 0
    · simp [DartMap.ball, DartMap.restrict, hr]
    · simpa [DartMap.ball, DartMap.restrict, hr] using hfroot
  · intro d hd
    have hdD : d ∈ X.darts := hsub hd
    refine ⟨(hfcomm d hdD).1, ?_, (hfcomm d hdD).2.2⟩
    change f (firstReturn X.vertex (X.ballDarts r) d) =
      firstReturn Y.vertex (Y.ballDarts r) (f d)
    rw [map_firstReturn hf hfcomm hX hsub hdD, himg]

private lemma wellFormed_of_witness {f : D → D'}
    (hf : Set.BijOn f X.darts Y.darts) (hroot : X.root.map f = Y.root)
    (hcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    (hX : X.IsWellFormed) : Y.IsWellFormed := by
  have hc := (show X.IsIsomorphic Y from ⟨f, hf, hroot, hcomm⟩).isClosed hX.isClosed
  refine ⟨hc.root_mem, ?_, hc.edge_mem, hc.edge_edge, ?_, hc.vertex_mem, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach hx)
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    rw [← reach_image hf hroot hcomm hX.isClosed n]
    exact ⟨x, hn, rfl⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    rw [← (hcomm x hx).1]
    exact fun h => hX.edge_ne x hx (hf.injOn (hX.edge_mem x hx) hx h)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    obtain ⟨n, hn, hp⟩ := hX.vertex_periodic x hx
    refine ⟨n, hn, ?_⟩
    rw [← map_vertex_iterate hcomm hX.isClosed hx, hp]

end Transport

section Construction

variable {D α : Type} [Inhabited α]

/-- Relabel the darts by a function into the natural numbers. -/
private def relabel (X : DartMap D α) (f : D → ℕ) : DartMap ℕ α := by
  classical
  exact
    { darts := f '' X.darts
      edge := fun n => if h : n ∈ f '' X.darts then f (X.edge h.choose) else n
      vertex := fun n => if h : n ∈ f '' X.darts then f (X.vertex h.choose) else n
      deco := fun n => if h : n ∈ f '' X.darts then X.deco h.choose else default
      root := X.root.map f }

private lemma relabel_witness (X : DartMap D α) {f : D → ℕ}
    (hf : Set.InjOn f X.darts) :
    Set.BijOn f X.darts (relabel X f).darts ∧
      X.root.map f = (relabel X f).root ∧
      ∀ d ∈ X.darts, f (X.edge d) = (relabel X f).edge (f d) ∧
        f (X.vertex d) = (relabel X f).vertex (f d) ∧
        (relabel X f).deco (f d) = X.deco d := by
  classical
  refine ⟨⟨fun d hd => ⟨d, hd, rfl⟩, hf, fun _ h => h⟩, rfl, ?_⟩
  intro d hd
  have h : f d ∈ f '' X.darts := ⟨d, hd, rfl⟩
  have hd' : h.choose = d := hf h.choose_spec.1 hd h.choose_spec.2
  simp only [relabel, dite_eq_left h, hd', and_self]

private def presentation : BallType α → DartMap ℕ α
  | ⟨none, _⟩ => default
  | ⟨some ⟨_, M⟩, κ⟩ => relabel (DartMap.ofRawMap (chosenRaw M) κ) Fin.val

private lemma empty_wellFormed : (default : DartMap ℕ α).IsWellFormed := by
  constructor <;> simp [Inhabited.default]

private lemma presentation_wellFormed (b : BallType α) : (presentation b).IsWellFormed := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · exact empty_wellFormed
  · obtain ⟨hbij, hroot, hcomm⟩ := relabel_witness (DartMap.ofRawMap (chosenRaw M) κ)
      Fin.val_injective.injOn
    exact wellFormed_of_witness hbij hroot hcomm (DartMap.ofRawMap_isWellFormed _ _)

private lemma presentation_isIsoTo (b : BallType α) : (presentation b).IsIsoTo b := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · exact ⟨rfl, rfl⟩
  · apply (show (DartMap.ofRawMap (chosenRaw M) κ).IsIsomorphic
        (presentation ⟨some ⟨m, M⟩, κ⟩) from
      ⟨Fin.val, relabel_witness _ Fin.val_injective.injOn⟩).isIsoTo
    exact ⟨id, injective_id, Set.range_id, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

private lemma presentation_truncate (a b : BallType α) (r : ℕ) (h : b.truncate r = a) :
    (presentation a).IsIsomorphic ((presentation b).ball r) := by
  subst a
  have hb : ((presentation b).ball r).IsIsoTo (b.truncate r) := by
    rcases b with ⟨_ | ⟨m, M⟩, κ⟩
    · refine ⟨?_, ?_⟩
      · change (if r = 0 then none else none) = none
        split <;> rfl
      · exact Set.eq_empty_iff_forall_notMem.mpr fun _ hd => hd.1
    · obtain ⟨c, hc⟩ := Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw M) κ r
      change ((presentation ⟨some ⟨m, M⟩, κ⟩).ball r).IsIsoTo
        ((DartMap.ofRawMap (chosenRaw M) κ).ball r).classify
      rw [DartMap.classify_eq_of_isIsoTo hc]
      exact ((show (DartMap.ofRawMap (chosenRaw M) κ).IsIsomorphic
          (presentation ⟨some ⟨m, M⟩, κ⟩) from
        ⟨Fin.val, relabel_witness _ Fin.val_injective.injOn⟩).ball
          (DartMap.ofRawMap_isWellFormed _ _).isClosed r).isIsoTo hc
  -- Both maps represent the same raw map, or have empty dart sets.
  generalize he : b.truncate r = c at hb ⊢
  have ha := presentation_isIsoTo c
  rcases c with ⟨_ | ⟨m, M⟩, κ⟩
  · rcases ha with ⟨haroot, haempty⟩
    rcases hb with ⟨hbroot, hbempty⟩
    refine ⟨id, ?_, ?_, ?_⟩
    · rw [haempty, hbempty]
      exact Set.bijOn_id _
    · rw [haroot, hbroot]
      rfl
    · intro d hd
      rw [haempty] at hd
      exact hd.elim
  · let : Nonempty (Fin (2 * m)) := ⟨(chosenRaw M).rootDart⟩
    exact ((DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw ha).symm
      (DartMap.ofRawMap_isWellFormed _ _).isClosed).trans
      (DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hb)

end Construction

section Labels

variable {α : Type} [Inhabited α]

/-- Pick the embedding using the two ball types. The fallback handles incompatible inputs. -/
private def step (r : ℕ) (a b : BallType α) : ℕ → ℕ := by
  classical
  exact if h : (presentation a).IsIsomorphic ((presentation b).ball r) then h.choose else id

private abbrev rawStage (M : LocalMap α) (r : ℕ) := presentation (M.ball r)

private abbrev inclusion (M : LocalMap α) (r : ℕ) := step r (M.ball r) (M.ball (r + 1))

private lemma inclusion_spec (M : LocalMap α) (r : ℕ) :
    Set.BijOn (inclusion M r) (rawStage M r).darts ((rawStage M (r + 1)).ball r).darts ∧
      (rawStage M r).root.map (inclusion M r) = ((rawStage M (r + 1)).ball r).root ∧
      ∀ d ∈ (rawStage M r).darts,
        inclusion M r ((rawStage M r).edge d) = ((rawStage M (r + 1)).ball r).edge (inclusion M r d) ∧
        inclusion M r ((rawStage M r).vertex d) =
          ((rawStage M (r + 1)).ball r).vertex (inclusion M r d) ∧
        ((rawStage M (r + 1)).ball r).deco (inclusion M r d) = (rawStage M r).deco d := by
  classical
  have h := presentation_truncate (M.ball r) (M.ball (r + 1)) r (M.coherent r)
  simpa only [step, dite_eq_left h] using h.choose_spec

/-- At each stage propagate the old labels along the chosen embedding and assign a pair
of the stage and raw index to each new dart. -/
private def label (M : LocalMap α) : ℕ → ℕ → ℕ
  | 0, i => Nat.pair 0 i
  | r + 1, i => by
      classical
      exact if h : i ∈ inclusion M r '' (rawStage M r).darts
        then label M r h.choose else Nat.pair (r + 1) i

private lemma label_inclusion (M : LocalMap α) {r i : ℕ} (hi : i ∈ (rawStage M r).darts) :
    label M (r + 1) (inclusion M r i) = label M r i := by
  classical
  have h : inclusion M r i ∈ inclusion M r '' (rawStage M r).darts := ⟨i, hi, rfl⟩
  have hpre : h.choose = i :=
    (inclusion_spec M r).1.injOn h.choose_spec.1 hi h.choose_spec.2
  simp only [label, dite_eq_left h, hpre]

private lemma label_birth (M : LocalMap α) (r : ℕ) {i : ℕ} (hi : i ∈ (rawStage M r).darts) :
    ∃ t ≤ r, ∃ j ∈ (rawStage M t).darts,
      label M t j = Nat.pair t j ∧ label M r i = Nat.pair t j := by
  classical
  induction r generalizing i with
  | zero => exact ⟨0, le_rfl, i, hi, rfl, rfl⟩
  | succ r ih =>
      by_cases h : i ∈ inclusion M r '' (rawStage M r).darts
      · obtain ⟨t, ht, j, hj, hjbirth, hjlabel⟩ := ih h.choose_spec.1
        exact ⟨t, ht.step, j, hj, hjbirth, by simpa only [label, dite_eq_left h] using hjlabel⟩
      · have heq : label M (r + 1) i = Nat.pair (r + 1) i := by simp only [label, dite_eq_right h]
        exact ⟨r + 1, le_rfl, i, hi, heq, heq⟩

private lemma label_injOn (M : LocalMap α) (r : ℕ) :
    Set.InjOn (label M r) (rawStage M r).darts := by
  classical
  induction r with
  | zero =>
      intro i _ j _ hij
      exact (Nat.pair_eq_pair.mp hij).2
  | succ r ih =>
      intro i hi j hj hij
      by_cases h₁ : i ∈ inclusion M r '' (rawStage M r).darts <;>
        by_cases h₂ : j ∈ inclusion M r '' (rawStage M r).darts
      · have heq := ih h₁.choose_spec.1 h₂.choose_spec.1
          (by simpa only [label, dite_eq_left h₁, dite_eq_left h₂] using hij)
        rw [← h₁.choose_spec.2, ← h₂.choose_spec.2, heq]
      · obtain ⟨t, ht, k, _, _, hk⟩ := label_birth M r h₁.choose_spec.1
        simp only [label, dite_eq_left h₁, dite_eq_right h₂, hk] at hij
        have := (Nat.pair_eq_pair.mp hij).1
        omega
      · obtain ⟨t, ht, k, _, _, hk⟩ := label_birth M r h₂.choose_spec.1
        simp only [label, dite_eq_right h₁, dite_eq_left h₂, hk] at hij
        have := (Nat.pair_eq_pair.mp hij).1
        omega
      · simp only [label, dite_eq_right h₁, dite_eq_right h₂] at hij
        exact (Nat.pair_eq_pair.mp hij).2

private abbrev stage (M : LocalMap α) (r : ℕ) : DartMap ℕ α :=
  relabel (rawStage M r) (label M r)

private lemma stage_wellFormed (M : LocalMap α) (r : ℕ) : (stage M r).IsWellFormed := by
  obtain ⟨hf, hr, hc⟩ := relabel_witness (rawStage M r) (label_injOn M r)
  exact wellFormed_of_witness hf hr hc (presentation_wellFormed _)

private lemma stage_isIsoTo (M : LocalMap α) (r : ℕ) : (stage M r).IsIsoTo (M.ball r) :=
  (show (rawStage M r).IsIsomorphic (stage M r) from
    ⟨label M r, relabel_witness _ (label_injOn M r)⟩).isIsoTo (presentation_isIsoTo _)

/-- The labels identify each stage with the induced ball of the next stage. -/
private lemma stage_succ (M : LocalMap α) (r : ℕ) :
    (stage M r).darts = (stage M (r + 1)).ballDarts r ∧
      (stage M r).root = ((stage M (r + 1)).ball r).root ∧
      ∀ d ∈ (stage M r).darts,
        (stage M r).edge d = (stage M (r + 1)).edge d ∧
        (stage M r).vertex d = ((stage M (r + 1)).ball r).vertex d ∧
        (stage M r).deco d = (stage M (r + 1)).deco d := by
  obtain ⟨hi, hiroot, hic⟩ := inclusion_spec M r
  obtain ⟨hf, hfroot, hfc⟩ := relabel_witness (rawStage M r) (label_injOn M r)
  obtain ⟨hg', hgroot', hgc'⟩ := relabel_witness (rawStage M (r + 1)) (label_injOn M (r + 1))
  obtain ⟨hg, hgroot, hgc⟩ :=
    ball_with_witness hg' hgroot' hgc' (presentation_wellFormed _).isClosed r
  have hlabel {d : ℕ} (hd : d ∈ (rawStage M r).darts) := label_inclusion M hd
  refine ⟨?_, ?_, ?_⟩
  · ext d
    constructor
    · intro hd
      obtain ⟨i, hi', rfl⟩ := hf.surjOn hd
      rw [← hlabel hi']
      exact hg.mapsTo (hi.mapsTo hi')
    · intro hd
      obtain ⟨j, hj, rfl⟩ := hg.surjOn hd
      obtain ⟨i, hi', rfl⟩ := hi.surjOn hj
      rw [hlabel hi']
      exact hf.mapsTo hi'
  · rw [← hfroot, ← hgroot, ← hiroot]
    cases hr : (rawStage M r).root with
    | none => rfl
    | some d =>
        simp only [Option.map_some, hlabel ((presentation_wellFormed _).root_mem d hr)]
  · intro d hd
    obtain ⟨i, hi', rfl⟩ := hf.surjOn hd
    have hc := (presentation_wellFormed (M.ball r)).isClosed
    have hgci := hgc (inclusion M r i) (hi.mapsTo hi')
    refine ⟨?_, ?_, ?_⟩
    · rw [← (hfc i hi').1, ← hlabel (hc.edge_mem i hi'), (hic i hi').1,
        hgci.1, hlabel hi']
      rfl
    · rw [← (hfc i hi').2.1, ← hlabel (hc.vertex_mem i hi'), (hic i hi').2.1,
        hgci.2.1, hlabel hi']
    · calc
        _ = (rawStage M r).deco i := (hfc i hi').2.2
        _ = _ := ((hic i hi').2.2).symm
        _ = (stage M (r + 1)).deco (label M (r + 1) (inclusion M r i)) := hgci.2.2.symm
        _ = _ := congrArg (stage M (r + 1)).deco (hlabel hi')

private def born (M : LocalMap α) (d : ℕ) : Prop :=
  (Nat.unpair d).2 ∈ (rawStage M (Nat.unpair d).1).darts ∧
    label M (Nat.unpair d).1 (Nat.unpair d).2 = d

private def limit (M : LocalMap α) : DartMap ℕ α where
  darts := {d | born M d}
  edge d := (stage M (Nat.unpair d).1).edge d
  vertex d := (stage M ((Nat.unpair d).1 + 2)).vertex d
  deco d := (stage M (Nat.unpair d).1).deco d
  root := (stage M 1).root

end Labels

section Stabilization

variable {α : Type} [Inhabited α] (M : LocalMap α)

private lemma darts_mono {r s : ℕ} (hrs : r ≤ s) : (stage M r).darts ⊆ (stage M s).darts := by
  induction s, hrs using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ s hrs ih =>
      intro d hd
      have hd' := ih hd
      rw [(stage_succ M s).1] at hd'
      exact hd'.1

private lemma root_stable {s : ℕ} (hs : 1 ≤ s) : (limit M).root = (stage M s).root := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
      rw [ih, (stage_succ M s).2.1]
      change (if s = 0 then none else (stage M (s + 1)).root) = _
      exact ite_eq_right (by omega)

private lemma edge_deco_stable {r s d : ℕ} (hrs : r ≤ s) (hd : d ∈ (stage M r).darts) :
    (stage M r).edge d = (stage M s).edge d ∧ (stage M r).deco d = (stage M s).deco d := by
  induction s, hrs using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ s hrs ih =>
      have h := (stage_succ M s).2.2 d (darts_mono M hrs hd)
      exact ⟨ih.1.trans h.1, ih.2.trans h.2.2⟩

omit [Inhabited α] in
private lemma reach_mono (X : DartMap ℕ α) {n m : ℕ} (hnm : n ≤ m) : X.reach n ⊆ X.reach m := by
  induction m, hnm using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m hnm ih => exact fun d hd => (mem_reach_succ X m d).mpr (Or.inl (ih hd))

omit [Inhabited α] in
private lemma vertex_mem_reach {X : DartMap ℕ α} (hX : X.IsClosed) {n d : ℕ}
    (hd : d ∈ X.reach n) : X.vertex d ∈ X.reach n := by
  have hdD := reach_subset_darts X n hd
  induction n with
  | zero =>
      obtain ⟨_, ρ, hρ, k, hk⟩ := (mem_reach_zero X d).mp hd
      exact (mem_reach_zero X _).mpr ⟨hX.vertex_mem _ hdD, ρ, hρ, k + 1, by
        rw [iterate_succ_apply', hk]⟩
  | succ n ih =>
      rcases (mem_reach_succ X n d).mp hd with hd' | ⟨_, e, he, k, hk⟩
      · exact (mem_reach_succ X n _).mpr (Or.inl (ih hd'))
      · exact (mem_reach_succ X n _).mpr (Or.inr ⟨hX.vertex_mem _ hdD, e, he, k + 1, by
          rw [iterate_succ_apply', hk]⟩)

omit [Inhabited α] in
private lemma edge_mem_reach_succ {X : DartMap ℕ α} (hX : X.IsClosed) {n d : ℕ}
    (hd : d ∈ X.reach n) : X.edge d ∈ X.reach (n + 1) :=
  (mem_reach_succ X n _).mpr (Or.inr ⟨hX.edge_mem _ (reach_subset_darts X n hd), d, hd, 0, rfl⟩)

private lemma reach_succ_stage {n r : ℕ} (hn : n < r) :
    (stage M r).reach n = (stage M (r + 1)).reach n := by
  obtain ⟨hD, hroot, hc⟩ := stage_succ M r
  have hbij : Set.BijOn id (stage M r).darts ((stage M (r + 1)).ball r).darts := by
    change Set.BijOn id (stage M r).darts ((stage M (r + 1)).ballDarts r)
    rw [← hD]
    exact Set.bijOn_id _
  have hr : (stage M r).root.map id = ((stage M (r + 1)).ball r).root := by
    simpa only [Option.map_id, id_eq] using hroot
  have hcomm d (hd : d ∈ (stage M r).darts) :
      id ((stage M r).edge d) = ((stage M (r + 1)).ball r).edge (id d) ∧
      id ((stage M r).vertex d) = ((stage M (r + 1)).ball r).vertex (id d) ∧
      ((stage M (r + 1)).ball r).deco (id d) = (stage M r).deco d :=
    ⟨(hc d hd).1, (hc d hd).2.1, (hc d hd).2.2.symm⟩
  simpa only [Set.image_id, DartMap.reach_ball_eq (stage_wellFormed M (r + 1)) hn] using
    reach_image hbij hr hcomm (stage_wellFormed M r).isClosed n

private lemma reach_stable {n r s : ℕ} (hn : n < r) (hrs : r ≤ s) :
    (stage M r).reach n = (stage M s).reach n := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih => exact ih.trans (reach_succ_stage M (hn.trans_le hrs))

/-- Each endpoint of an edge visible at stage `r` is at distance at most `r`. -/
private lemma darts_reach_next {r : ℕ} : (stage M r).darts ⊆ (stage M (r + 1)).reach r := by
  intro d hd
  rw [(stage_succ M r).1] at hd
  obtain ⟨hdD, n, hn, hd | hd⟩ := (mem_ballDarts _ _ _).mp hd
  · exact reach_mono _ hn.le hd
  · have hX := (stage_wellFormed M (r + 1)).isClosed
    have he := edge_mem_reach_succ hX hd
    rw [hX.edge_edge d hdD] at he
    exact reach_mono _ hn he

private lemma vertex_succ_stage {n r d : ℕ} (hn : n < r) (hd : d ∈ (stage M r).reach n) :
    (stage M r).vertex d = (stage M (r + 1)).vertex d := by
  have hd' : d ∈ (stage M (r + 1)).reach n := by rwa [← reach_succ_stage M hn]
  have hv := vertex_mem_reach (stage_wellFormed M (r + 1)).isClosed hd'
  have hv' : (stage M (r + 1)).vertex d ∈ (stage M (r + 1)).ballDarts r :=
    (mem_ballDarts _ _ _).mpr ⟨reach_subset_darts _ n hv, n, hn, Or.inl hv⟩
  calc
    (stage M r).vertex d = ((stage M (r + 1)).ball r).vertex d :=
      ((stage_succ M r).2.2 d (reach_subset_darts _ n hd)).2.1
    _ = (stage M (r + 1)).vertex d := by
      change firstReturn _ _ _ = _
      simpa only [Function.iterate_one] using
        firstReturn_eq_iterate (k := 1) one_pos (by simpa only [Function.iterate_one] using hv')
          (fun j hj hj1 => by omega)

private lemma vertex_stable {n r s d : ℕ} (hn : n < r) (hrs : r ≤ s)
    (hd : d ∈ (stage M r).reach n) : (stage M r).vertex d = (stage M s).vertex d := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
      have hd' : d ∈ (stage M s).reach n := by rwa [← reach_stable M hn hrs]
      exact ih.trans (vertex_succ_stage M (hn.trans_le hrs) hd')

private lemma birth_mem {d : ℕ} (hd : d ∈ (limit M).darts) :
    d ∈ (stage M (Nat.unpair d).1).darts := by
  change born M d at hd
  exact ⟨(Nat.unpair d).2, hd.1, hd.2⟩

private lemma birth_of_mem {r d : ℕ} (hd : d ∈ (stage M r).darts) :
    (Nat.unpair d).1 ≤ r ∧ d ∈ (limit M).darts := by
  obtain ⟨i, hi, rfl⟩ := hd
  obtain ⟨t, ht, j, hj, hjbirth, hjlabel⟩ := label_birth M r hi
  rw [hjlabel, Nat.unpair_pair]
  exact ⟨ht, by simpa only [limit, Set.mem_ofPred_eq, born, Nat.unpair_pair] using ⟨hj, hjbirth⟩⟩

private lemma limit_edge_deco {r d : ℕ} (hd : d ∈ (stage M r).darts) :
    (limit M).edge d = (stage M r).edge d ∧ (limit M).deco d = (stage M r).deco d :=
  edge_deco_stable M (birth_of_mem M hd).1 (birth_mem M (birth_of_mem M hd).2)

private lemma limit_vertex {n r d : ℕ} (hn : n < r) (hd : d ∈ (stage M r).reach n) :
    (limit M).vertex d = (stage M r).vertex d := by
  let t := (Nat.unpair d).1
  have hbirth := birth_mem M (birth_of_mem M (reach_subset_darts _ n hd)).2
  have hreach : d ∈ (stage M (t + 1)).reach t := darts_reach_next M hbirth
  have ht : d ∈ (stage M (t + 2)).reach t := by
    rwa [← reach_succ_stage M (Nat.lt_succ_self t)]
  change (stage M (t + 2)).vertex d = (stage M r).vertex d
  exact (vertex_stable M (show t < t + 2 by omega) (le_max_left (t + 2) r) ht).trans
    (vertex_stable M hn (le_max_right (t + 2) r) hd).symm

private lemma limit_iterate {n r d : ℕ} (hn : n < r) (hd : d ∈ (stage M r).reach n) (k : ℕ) :
    (stage M r).vertex^[k] d ∈ (stage M r).reach n ∧
      (limit M).vertex^[k] d = (stage M r).vertex^[k] d := by
  induction k with
  | zero => exact ⟨hd, rfl⟩
  | succ k ih =>
      simp only [iterate_succ_apply']
      rw [ih.2, limit_vertex M hn ih.1]
      exact ⟨vertex_mem_reach (stage_wellFormed M r).isClosed ih.1, rfl⟩

private lemma limit_reach {n r : ℕ} (hn : n < r) :
    (limit M).reach n = (stage M r).reach n := by
  induction n with
  | zero =>
      have hr := root_stable M (show 1 ≤ r by omega)
      have h ρ (hρ : (stage M r).root = some ρ) : ρ ∈ (stage M r).reach 0 :=
        (mem_reach_zero _ _).mpr ⟨(stage_wellFormed M r).root_mem _ hρ, ρ, hρ, 0, rfl⟩
      ext d
      constructor
      · intro hd
        obtain ⟨_, ρ, hρ, k, hk⟩ := (mem_reach_zero _ _).mp hd
        have hiter := limit_iterate M hn (h ρ (hr.symm.trans hρ)) k
        rw [hiter.2] at hk
        exact hk ▸ hiter.1
      · intro hd
        obtain ⟨hdD, ρ, hρ, k, hk⟩ := (mem_reach_zero _ _).mp hd
        refine (mem_reach_zero _ _).mpr ⟨(birth_of_mem M hdD).2, ρ, hr.trans hρ, k, ?_⟩
        rwa [(limit_iterate M hn (h ρ hρ) k).2]
  | succ n ih =>
      have heq := ih (Nat.lt_of_succ_lt hn)
      have he d (hd : d ∈ (stage M r).reach n) :=
        limit_edge_deco M (reach_subset_darts _ n hd)
      have hh d (hd : d ∈ (stage M r).reach n) :=
        edge_mem_reach_succ (stage_wellFormed M r).isClosed hd
      ext d
      constructor
      · intro hd
        rcases (mem_reach_succ _ _ _).mp hd with hd | ⟨_, e, he', k, hk⟩
        · exact (mem_reach_succ _ _ _).mpr (Or.inl (by rwa [← heq]))
        · rw [heq] at he'
          have hiter := limit_iterate M hn (hh e he') k
          rw [(he e he').1, hiter.2] at hk
          exact hk ▸ hiter.1
      · intro hd
        rcases (mem_reach_succ _ _ _).mp hd with hd | ⟨hdD, e, he', k, hk⟩
        · exact (mem_reach_succ _ _ _).mpr (Or.inl (by rwa [heq]))
        · refine (mem_reach_succ _ _ _).mpr (Or.inr ⟨(birth_of_mem M hdD).2, e,
            by rwa [heq], k, ?_⟩)
          rwa [(he e he').1, (limit_iterate M hn (hh e he') k).2]

private lemma limit_wellFormed : (limit M).IsWellFormed := by
  have href {d : ℕ} (hd : d ∈ (limit M).darts) :
      d ∈ (stage M ((Nat.unpair d).1 + 1)).reach (Nat.unpair d).1 :=
    darts_reach_next M (birth_mem M hd)
  have he {d : ℕ} (hd : d ∈ (limit M).darts) : (limit M).edge d ∈ (limit M).darts := by
    have hb := birth_mem M hd
    exact (birth_of_mem M ((stage_wellFormed M _).edge_mem _ hb)).2
  refine ⟨?_, ?_, fun _ hd => he hd, ?_, ?_, ?_, ?_⟩
  · intro d hd
    exact (birth_of_mem M ((stage_wellFormed M 1).root_mem d hd)).2
  · intro d hd
    exact Set.mem_iUnion.mpr ⟨(Nat.unpair d).1, by
      rw [limit_reach M (Nat.lt_succ_self (Nat.unpair d).1)]
      exact href hd⟩
  · intro d hd
    let r := (Nat.unpair d).1
    have hD : d ∈ (stage M r).darts := birth_mem M hd
    have h := (stage_wellFormed M r).edge_mem d hD
    change (limit M).edge ((stage M r).edge d) = d
    rw [(limit_edge_deco M h).1, (stage_wellFormed M r).edge_edge d hD]
  · intro d hd
    exact (stage_wellFormed M _).edge_ne d (birth_mem M hd)
  · intro d hd
    obtain ⟨hmem, heq⟩ := limit_iterate M (Nat.lt_succ_self _) (href hd) 1
    simp only [Function.iterate_one] at hmem heq
    rw [heq]
    exact (birth_of_mem M (reach_subset_darts _ _ hmem)).2
  · intro d hd
    let r := (Nat.unpair d).1
    obtain ⟨k, hk, hp⟩ := (stage_wellFormed M (r + 1)).vertex_periodic d
      (reach_subset_darts _ r (href hd))
    exact ⟨k, hk, (limit_iterate M (Nat.lt_succ_self r) (href hd) k).2.trans hp⟩

end Stabilization

section Balls

variable {α : Type} [Inhabited α] (M : LocalMap α)

private lemma limit_ball_darts (r : ℕ) :
    (limit M).ballDarts r = (stage M r).darts := by
  rw [(stage_succ M r).1]
  ext d
  constructor
  · intro hd
    obtain ⟨hdD, n, hn, hd | hd⟩ := (mem_ballDarts _ _ _).mp hd
    · rw [limit_reach M (show n < r + 1 by omega)] at hd
      exact ⟨reach_subset_darts _ n hd, n, hn, Or.inl hd⟩
    · rw [limit_reach M (show n < r + 1 by omega)] at hd
      have he := reach_subset_darts _ n hd
      have heq : (stage M (r + 1)).edge ((limit M).edge d) = d := by
        rw [← (limit_edge_deco M he).1, (limit_wellFormed M).edge_edge d hdD]
      have hmem := (stage_wellFormed M (r + 1)).edge_mem _ he
      rw [heq] at hmem
      rw [(limit_edge_deco M hmem).1] at hd
      exact ⟨hmem, n, hn, Or.inr hd⟩
  · intro hd
    obtain ⟨hdD, n, hn, hd | hd⟩ := (mem_ballDarts _ _ _).mp hd
    · exact ⟨(birth_of_mem M hdD).2, n, hn,
        Or.inl (by rwa [limit_reach M (show n < r + 1 by omega)])⟩
    · exact ⟨(birth_of_mem M hdD).2, n, hn, Or.inr (by
        rwa [limit_reach M (show n < r + 1 by omega), (limit_edge_deco M hdD).1])⟩

private lemma limit_ball_iso (r : ℕ) : (stage M r).IsIsomorphic ((limit M).ball r) := by
  have hdarts := limit_ball_darts M r
  refine ⟨id, ?_, ?_, ?_⟩
  · change Set.BijOn id (stage M r).darts ((limit M).ballDarts r)
    rw [hdarts]
    exact Set.bijOn_id _
  · rw [Option.map_id, (stage_succ M r).2.1]
    change (if r = 0 then none else (stage M (r + 1)).root) =
      (if r = 0 then none else (limit M).root)
    rw [root_stable M (show 1 ≤ r + 1 by omega)]
  · intro d hd
    have hc := (stage_succ M r).2.2 d hd
    have he := limit_edge_deco M hd
    refine ⟨he.1.symm, ?_, he.2⟩
    have hiter k := (limit_iterate M (Nat.lt_succ_self r) (darts_reach_next M hd) k).2
    have hperiod := (stage_wellFormed M (r + 1)).vertex_periodic d (darts_mono M r.le_succ hd)
    have hret : ∃ k : ℕ, (stage M (r + 1)).vertex^[k + 1] d ∈ (stage M r).darts := by
      obtain ⟨k, hk, hp⟩ := hperiod
      cases k with
      | zero => omega
      | succ k => exact ⟨k, by rwa [hp]⟩
    obtain ⟨k, hk, hmem, hmin, hfirst⟩ := firstReturn_spec hret
    change (stage M r).vertex d = firstReturn (limit M).vertex ((limit M).ballDarts r) d
    rw [hdarts, hc.2.1]
    change firstReturn (stage M (r + 1)).vertex ((stage M (r + 1)).ballDarts r) d = _
    rw [← (stage_succ M r).1, hfirst, ← hiter k]
    symm
    exact firstReturn_eq_iterate hk (by rwa [hiter k]) (fun j hj hjk => by
      rw [hiter j]
      exact hmin j hj hjk)

end Balls

section Locality

variable {α : Type} [Inhabited α] {M N : LocalMap α}

private lemma label_congr (r : ℕ) (h : ∀ s ≤ r, M.ball s = N.ball s) :
    label M r = label N r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have hr : M.ball r = N.ball r := h r r.le_succ
      have hs : M.ball (r + 1) = N.ball (r + 1) := h _ le_rfl
      have hi := ih fun s hsr => h s (hsr.trans r.le_succ)
      classical
      funext i
      let update (a b : BallType α) (previous : ℕ → ℕ) :=
        if h : i ∈ step r a b '' (presentation a).darts then previous h.choose
        else Nat.pair (r + 1) i
      change update (M.ball r) (M.ball (r + 1)) (label M r) =
        update (N.ball r) (N.ball (r + 1)) (label N r)
      rw [hr, hs, hi]

private lemma stage_congr (r : ℕ) (h : ∀ s ≤ r, M.ball s = N.ball s) :
    stage M r = stage N r := by
  change relabel (presentation (M.ball r)) (label M r) =
    relabel (presentation (N.ball r)) (label N r)
  rw [h r le_rfl, label_congr r h]

end Locality

/-- The rooted dart map on birth-stage labels induced by the compatible finite balls. -/
public def _root_.PercolationLooptrees.LocalMap.canonicalRealization
    {α : Type} [Inhabited α] (M : LocalMap α) : DartMap ℕ α := limit M

/-- The dart coordinates at `d` only use balls through two stages after its decoded birth stage. -/
public theorem _root_.PercolationLooptrees.LocalMap.canonicalRealization_dart_congr
    {α : Type} [Inhabited α] {M N : LocalMap α} (d : ℕ)
    (h : ∀ r ≤ (Nat.unpair d).1 + 2, M.ball r = N.ball r) :
    (d ∈ M.canonicalRealization.darts ↔ d ∈ N.canonicalRealization.darts) ∧
      M.canonicalRealization.edge d = N.canonicalRealization.edge d ∧
      M.canonicalRealization.vertex d = N.canonicalRealization.vertex d ∧
      M.canonicalRealization.deco d = N.canonicalRealization.deco d := by
  let t := (Nat.unpair d).1
  have ht : ∀ s ≤ t, M.ball s = N.ball s := fun s hs => h s (by omega)
  have he := stage_congr t ht
  have hv := stage_congr (t + 2) h
  refine ⟨?_, congrArg (fun X => X.edge d) he, congrArg (fun X => X.vertex d) hv,
    congrArg (fun X => X.deco d) he⟩
  change born M d ↔ born N d
  change (Nat.unpair d).2 ∈ (presentation (M.ball t)).darts ∧ label M t (Nat.unpair d).2 = d ↔
    (Nat.unpair d).2 ∈ (presentation (N.ball t)).darts ∧ label N t (Nat.unpair d).2 = d
  rw [ht t le_rfl, label_congr t ht]

/-- The root is determined by the balls of radii zero and one. -/
public theorem _root_.PercolationLooptrees.LocalMap.canonicalRealization_root_congr
    {α : Type} [Inhabited α] {M N : LocalMap α}
    (h : ∀ r ≤ 1, M.ball r = N.ball r) :
    M.canonicalRealization.root = N.canonicalRealization.root := by
  change (stage M 1).root = (stage N 1).root
  exact congrArg DartMap.root (stage_congr 1 h)

/-- The birth-stage construction realizes every compatible sequence of balls. -/
public theorem _root_.PercolationLooptrees.LocalMap.canonicalRealization_isRealization
    {α : Type} [Inhabited α] (M : LocalMap α) :
    M.canonicalRealization.IsRealization M :=
  ⟨limit_wellFormed M, fun r => (limit_ball_iso M r).isIsoTo (stage_isIsoTo M r)⟩

/-- The choice of realization in the local-map API is well formed and has the prescribed balls. -/
public theorem _root_.PercolationLooptrees.LocalMap.realize_isRealization
    {α : Type} [Inhabited α] (M : LocalMap α) :
    M.realize.IsRealization M :=
  Classical.epsilon_spec (p := fun X : DartMap ℕ α => X.IsRealization M)
    ⟨M.canonicalRealization, M.canonicalRealization_isRealization⟩

end PercolationLooptrees.Proofs.Realization
