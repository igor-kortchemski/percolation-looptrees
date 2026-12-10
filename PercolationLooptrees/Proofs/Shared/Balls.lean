module

public import PercolationLooptrees.Proofs.Shared.DartMapIso
public import PercolationLooptrees.Proofs.Shared.SubmapPlanar
public import PercolationLooptrees.Defs.Percolation

/-!
# Balls, first returns, and reversal

Elementary properties of iterated balls of a well-formed dart map.  The main technical point is
that iterating a first-return map visits precisely the returns of the original map to the larger
set.
-/

@[expose] public section

noncomputable section

namespace PercolationLooptrees

open Proofs.SubmapPlanar

private theorem exists_iterate_succ_mem_of_periodic {D : Type} {f : D → D} {S : Set D} {d : D}
    (hper : ∃ k, 0 < k ∧ f^[k] d = d) (hd : d ∈ S) : ∃ k : ℕ, f^[k + 1] d ∈ S := by
  obtain ⟨k, hk, hk_eq⟩ := hper
  refine ⟨k - 1, ?_⟩
  rw [Nat.sub_add_cancel hk, hk_eq]
  exact hd

private theorem exists_iterate_firstReturn {D : Type} {f : D → D} {S : Set D} (d : D) :
    ∃ k, f^[k] d = firstReturn f S d := by
  classical
  by_cases h : ∃ k : ℕ, f^[k + 1] d ∈ S
  · obtain ⟨k, -, -, -, hk⟩ := firstReturn_spec h
    exact ⟨k, hk.symm⟩
  · refine ⟨0, ?_⟩
    unfold firstReturn
    split
    · rename_i h'
      exact (h h').elim
    · rfl

private theorem exists_iterate_iterate_firstReturn {D : Type} {f : D → D} {S : Set D} (d : D)
    (k : ℕ) : ∃ m, f^[m] d = (firstReturn f S)^[k] d := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨l, hl⟩ := exists_iterate_firstReturn (f := f) (S := S) ((firstReturn f S)^[k] d)
    refine ⟨l + m, ?_⟩
    rw [Function.iterate_add_apply, hm, hl, Function.iterate_succ_apply']

private theorem periodic_iterate {D : Type} {f : D → D} {d : D} {p i : ℕ}
    (hp : f^[p] d = d) : f^[p] (f^[i] d) = f^[i] d := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]

/-- The positive iterates of a first-return map up to a specified return to a smaller set. -/
private theorem exists_firstReturn_iterate {D : Type} {f : D → D} {S T : Set D}
    (hT : T ⊆ S) : ∀ (k : ℕ) {d : D}, (∃ p, 0 < p ∧ f^[p] d = d) → d ∈ S →
      0 < k → f^[k] d ∈ T → (∀ j, 0 < j → j < k → f^[j] d ∉ T) →
      ∃ m, 0 < m ∧ (firstReturn f S)^[m] d = f^[k] d ∧
        ∀ j, 0 < j → j < m → (firstReturn f S)^[j] d ∉ T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hper hdS hk hkT hmin
    obtain ⟨i, hi, hiS, himin, hi_eq⟩ :=
      firstReturn_spec (exists_iterate_succ_mem_of_periodic hper hdS)
    have hik : i ≤ k := by
      by_contra hki
      exact himin k hk (by omega) (hT hkT)
    rcases eq_or_lt_of_le hik with hik_eq | hik_lt
    · subst i
      refine ⟨1, one_pos, ?_, ?_⟩
      · simpa using hi_eq
      · intro j hj hj1
        omega
    · have hper' : ∃ p, 0 < p ∧ f^[p] (f^[i] d) = f^[i] d := by
        obtain ⟨p, hp, hp_eq⟩ := hper
        exact ⟨p, hp, periodic_iterate hp_eq⟩
      have hk' : f^[k - i] (f^[i] d) ∈ T := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hik]
        exact hkT
      have hmin' : ∀ j, 0 < j → j < k - i → f^[j] (f^[i] d) ∉ T := by
        intro j hj hjk
        rw [← Function.iterate_add_apply]
        exact hmin (j + i) (by omega) (by omega)
      obtain ⟨m, hm, hm_eq, hm_min⟩ :=
        ih (k - i) (by omega) hper' hiS (by omega) hk' hmin'
      refine ⟨m + 1, Nat.succ_pos _, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, hi_eq, hm_eq, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hik]
      · intro j hj hjm
        cases j with
        | zero => omega
        | succ j =>
          rw [Function.iterate_succ_apply, hi_eq]
          cases j with
          | zero => exact hmin i hi hik_lt
          | succ j => exact hm_min (j + 1) (by omega) (by omega)

private theorem periodic_firstReturn {D : Type} {f : D → D} {S : Set D} {d : D}
    (hper : ∃ k, 0 < k ∧ f^[k] d = d) (hd : d ∈ S) :
    ∃ m, 0 < m ∧ (firstReturn f S)^[m] d = d := by
  obtain ⟨k, hk, hk_eq, hmin, -⟩ := firstReturn_spec (S := {d})
    (exists_iterate_succ_mem_of_periodic hper (show d ∈ {d} from rfl))
  have hk_eq' : f^[k] d = d := by simpa only [Set.mem_singleton_iff] using hk_eq
  obtain ⟨m, hm, hm_eq, -⟩ := exists_firstReturn_iterate
    (by simpa only [Set.singleton_subset_iff] using hd : ({d} : Set D) ⊆ S) k hper hd hk hk_eq hmin
  exact ⟨m, hm, by rw [hm_eq, hk_eq']⟩

theorem _root_.PercolationLooptrees.firstReturn_firstReturn {D : Type} {f : D → D}
    {S S' : Set D} (hS' : S' ⊆ S) {d : D} (hper : ∃ k, 0 < k ∧ f^[k] d = d) (hd : d ∈ S') :
    firstReturn (firstReturn f S) S' d = firstReturn f S' d := by
  obtain ⟨k, hk, hkS', hmin, hk_eq⟩ :=
    firstReturn_spec (S := S') (exists_iterate_succ_mem_of_periodic hper hd)
  obtain ⟨m, hm, hm_eq, hm_min⟩ := exists_firstReturn_iterate hS' k hper (hS' hd) hk hkS' hmin
  calc
    firstReturn (firstReturn f S) S' d = (firstReturn f S)^[m] d :=
      firstReturn_eq_iterate hm (by rw [hm_eq]; exact hkS') hm_min
    _ = f^[k] d := hm_eq
    _ = firstReturn f S' d := hk_eq.symm

namespace DartMap

variable {D α : Type}

private theorem sameVertex_of_restrict_sameVertex {X : DartMap D α} {S : Set D} {root : Option D}
    {d d' : D} (h : (X.restrict S root).SameVertex d d') : X.SameVertex d d' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm⟩ := exists_iterate_iterate_firstReturn (f := X.vertex) (S := S) d k
  exact ⟨m, by rw [hm]; exact hk⟩

private theorem reach_restrict_subset {X : DartMap D α} {S : Set D} {root : Option D}
    (hS : S ⊆ X.darts) (hroot : root = X.root) (n : ℕ) :
    (X.restrict S root).reach n ⊆ X.reach n := by
  induction n with
  | zero =>
    intro d hd
    obtain ⟨hdS, ρ, hρ, k, hk⟩ := (mem_reach_zero _ _).mp hd
    refine (mem_reach_zero _ _).mpr ⟨hS hdS, ρ, ?_, ?_⟩
    · rw [← hroot]; exact hρ
    · exact sameVertex_of_restrict_sameVertex ⟨k, hk⟩
  | succ n ih =>
    intro d hd
    rcases (mem_reach_succ _ _ _).mp hd with hd | ⟨hdS, d', hd', k, hk⟩
    · exact (mem_reach_succ _ _ _).mpr (Or.inl (ih hd))
    · refine (mem_reach_succ _ _ _).mpr (Or.inr ⟨hS hdS, d', ih hd', ?_⟩)
      exact sameVertex_of_restrict_sameVertex ⟨k, hk⟩

private theorem vertex_iterate_mem {X : DartMap D α} (hX : X.IsWellFormed) {d : D}
    (hd : d ∈ X.darts) (j : ℕ) : X.vertex^[j] d ∈ X.darts := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hX.vertex_mem _ ih

private theorem reach_subset_reach_ball {X : DartMap D α} (hX : X.IsWellFormed) {s : ℕ} :
    ∀ n, n < s → X.reach n ⊆ (X.ball s).reach n := by
  intro n
  induction n with
  | zero =>
    intro hs d hd
    obtain ⟨-, ρ, hρ, k, hk⟩ := (mem_reach_zero _ _).mp hd
    have hs0 : s ≠ 0 := by omega
    have hρD := hX.root_mem ρ hρ
    have hmem : ∀ j, X.vertex^[j] ρ ∈ X.ballDarts s := fun j => by
      have hrj : X.vertex^[j] ρ ∈ X.reach 0 := (mem_reach_zero _ _).mpr
        ⟨vertex_iterate_mem hX hρD j, ρ, hρ, j, rfl⟩
      exact (mem_ballDarts _ _ _).mpr ⟨reach_subset_darts X 0 hrj, 0, hs, Or.inl hrj⟩
    refine (mem_reach_zero _ _).mpr ⟨?_, ρ, ?_, k, ?_⟩
    · rw [← hk]
      exact hmem k
    · change (if s = 0 then none else X.root) = some ρ
      simp [hs0, hρ]
    · show (firstReturn X.vertex (X.ballDarts s))^[k] ρ = d
      rw [iterate_firstReturn_eq_of_forall_mem k (fun j _ => hmem j)]
      exact hk
  | succ n ih =>
    intro hs d hd
    rcases (mem_reach_succ _ _ _).mp hd with hd' | ⟨hdD, d', hd', k, hk⟩
    · exact (mem_reach_succ _ _ _).mpr (Or.inl (ih (by omega) hd'))
    · have hd'D := reach_subset_darts X n hd'
      have hmem : ∀ j, X.vertex^[j] (X.edge d') ∈ X.ballDarts s := fun j => by
        have hrj : X.vertex^[j] (X.edge d') ∈ X.reach (n + 1) :=
          (mem_reach_succ _ _ _).mpr (Or.inr
            ⟨vertex_iterate_mem hX (hX.edge_mem d' hd'D) j, d', hd', j, rfl⟩)
        exact (mem_ballDarts _ _ _).mpr
          ⟨reach_subset_darts X (n + 1) hrj, n + 1, hs, Or.inl hrj⟩
      refine (mem_reach_succ _ _ _).mpr (Or.inr ⟨?_, d', ih (by omega) hd', k, ?_⟩)
      · rw [← hk]
        exact hmem k
      · show (firstReturn X.vertex (X.ballDarts s))^[k] (X.edge d') = d
        rw [iterate_firstReturn_eq_of_forall_mem k (fun j _ => hmem j)]
        exact hk

private theorem ballDarts_mono (X : DartMap D α) {r s : ℕ} (h : r ≤ s) :
    X.ballDarts r ⊆ X.ballDarts s := by
  intro d hd
  obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts _ _ _).mp hd
  exact (mem_ballDarts _ _ _).mpr ⟨hdD, n, by omega, hreach⟩

private theorem edge_mem_ballDarts {X : DartMap D α} (hX : X.IsWellFormed) {r : ℕ} {d : D}
    (hd : d ∈ X.ballDarts r) : X.edge d ∈ X.ballDarts r := by
  obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts _ _ _).mp hd
  refine (mem_ballDarts _ _ _).mpr ⟨hX.edge_mem d hdD, n, hn, ?_⟩
  rcases hreach with hreach | hreach
  · exact Or.inr (by rwa [hX.edge_edge d hdD])
  · exact Or.inl hreach

private theorem root_mem_ballDarts {X : DartMap D α} (hX : X.IsWellFormed) {r : ℕ} {ρ : D}
    (hr : 0 < r) (hρ : X.root = some ρ) : ρ ∈ X.ballDarts r := by
  have hρD := hX.root_mem ρ hρ
  exact (mem_ballDarts _ _ _).mpr ⟨hρD, 0, hr, Or.inl ((mem_reach_zero _ _).mpr
    ⟨hρD, ρ, hρ, 0, rfl⟩)⟩

/-- Balls of well-formed dart maps are well formed. -/
theorem IsWellFormed.ball {X : DartMap D α} (hX : X.IsWellFormed) (r : ℕ) :
    (X.ball r).IsWellFormed := by
  have hreach : ∀ n, n < r → X.reach n ⊆ (X.ball r).reach n := reach_subset_reach_ball hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    by_cases hr : r = 0
    · subst r
      change (none : Option D) = some ρ at hρ
      cases hρ
    · change (if r = 0 then none else X.root) = some ρ at hρ
      have hroot : X.root = some ρ := by simpa [hr] using hρ
      exact root_mem_ballDarts hX (Nat.pos_of_ne_zero hr) hroot
  · intro d hd
    obtain ⟨-, n, hn, hreach'⟩ := (mem_ballDarts _ _ _).mp hd
    rcases hreach' with hreach' | hreach'
    · exact Set.mem_iUnion.mpr ⟨n, hreach n hn hreach'⟩
    · refine Set.mem_iUnion.mpr ⟨n + 1, (mem_reach_succ _ _ _).mpr
        (Or.inr ⟨hd, X.edge d, hreach n hn hreach', 0, ?_⟩)⟩
      change X.edge (X.edge d) = d
      exact hX.edge_edge d ((mem_ballDarts _ _ _).mp hd).1
  · intro d hd
    exact edge_mem_ballDarts hX hd
  · intro d hd
    exact hX.edge_edge d ((mem_ballDarts _ _ _).mp hd).1
  · intro d hd
    exact hX.edge_ne d ((mem_ballDarts _ _ _).mp hd).1
  · intro d hd
    obtain ⟨k, -, hkS, -, hk_eq⟩ := firstReturn_spec
      (exists_iterate_succ_mem_of_periodic
        (hX.vertex_periodic d ((mem_ballDarts _ _ _).mp hd).1) hd)
    change firstReturn X.vertex (X.ballDarts r) d ∈ X.ballDarts r
    change firstReturn X.vertex (X.ballDarts r) d = X.vertex^[k] d at hk_eq
    change X.vertex^[k] d ∈ X.ballDarts r at hkS
    rw [hk_eq]
    exact hkS
  · intro d hd
    exact periodic_firstReturn (hX.vertex_periodic d ((mem_ballDarts _ _ _).mp hd).1) hd

/-- Reach sets below the radius of a ball agree with those of the ambient map. -/
theorem reach_ball_eq {X : DartMap D α} (hX : X.IsWellFormed) {n s : ℕ} (h : n < s) :
    (X.ball s).reach n = X.reach n := by
  apply Set.Subset.antisymm
  · exact reach_restrict_subset (fun d hd => ((mem_ballDarts _ _ _).mp hd).1)
      (by simp only [show s ≠ 0 by omega, ↓reduceIte]) n
  · exact reach_subset_reach_ball hX n h

/-- Ball-dart sets are independent of the ambient ball once its radius is large enough. -/
theorem ballDarts_ball_eq {X : DartMap D α} (hX : X.IsWellFormed) {r s : ℕ} (h : r ≤ s) :
    (X.ball s).ballDarts r = X.ballDarts r := by
  ext d
  constructor
  · intro hd
    obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts _ _ _).mp hd
    refine (mem_ballDarts _ _ _).mpr ⟨((mem_ballDarts _ _ _).mp hdD).1, n, hn, ?_⟩
    rcases hreach with hreach | hreach
    · exact Or.inl (by rwa [reach_ball_eq hX (show n < s by omega)] at hreach)
    · exact Or.inr (by rwa [reach_ball_eq hX (show n < s by omega)] at hreach)
  · intro hd
    obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts _ _ _).mp hd
    refine (mem_ballDarts _ _ _).mpr ⟨ballDarts_mono X h hd, n, hn, ?_⟩
    have heq := reach_ball_eq hX (show n < s by omega)
    rcases hreach with hreach | hreach
    · exact Or.inl (by rwa [heq])
    · exact Or.inr (by rwa [heq])

/-- Iterating the ball operation gives an isomorphic map, by the identity on darts. -/
theorem ball_ball_isIsomorphic {X : DartMap D α} (hX : X.IsWellFormed) {r s : ℕ} (h : r ≤ s) :
    ((X.ball s).ball r).IsIsomorphic (X.ball r) := by
  have hdarts : ((X.ball s).ball r).darts = (X.ball r).darts := ballDarts_ball_eq hX h
  refine ⟨id, ?_, ?_, ?_⟩
  · rw [hdarts]
    exact Set.bijOn_id _
  · simp only [Option.map_id]
    by_cases hr : r = 0
    · subst r
      rfl
    · have hs : s ≠ 0 := by omega
      change (if r = 0 then none else (if s = 0 then none else X.root)) =
        (if r = 0 then none else X.root)
      simp [hr, hs]
  · intro d hd
    rw [hdarts] at hd
    refine ⟨rfl, ?_, rfl⟩
    have hd' : d ∈ X.ballDarts r := hd
    change firstReturn (firstReturn X.vertex (X.ballDarts s)) ((X.ball s).ballDarts r) d =
      firstReturn X.vertex (X.ballDarts r) d
    rw [ballDarts_ball_eq hX h]
    exact firstReturn_firstReturn (ballDarts_mono X h)
      (hX.vertex_periodic d ((mem_ballDarts _ _ _).mp hd').1) hd'

private theorem reach_subset_reverse_reach {X : DartMap D α} (hX : X.IsWellFormed) (n : ℕ) :
    X.reach n ⊆ X.reverse.reach (n + 1) := by
  induction n with
  | zero =>
    intro d hd
    obtain ⟨hdD, ρ, hρ, k, hk⟩ := (mem_reach_zero _ _).mp hd
    have hρD := hX.root_mem ρ hρ
    refine (mem_reach_succ _ _ _).mpr (Or.inr ⟨hdD, X.edge ρ, ?_, k, ?_⟩)
    · exact (mem_reach_zero _ _).mpr ⟨hX.edge_mem ρ hρD, X.edge ρ, by simp [reverse, hρ], 0, rfl⟩
    · change X.vertex^[k] (X.edge (X.edge ρ)) = d
      rw [hX.edge_edge ρ hρD]
      exact hk
  | succ n ih =>
    intro d hd
    rcases (mem_reach_succ _ _ _).mp hd with hd' | ⟨hdD, d', hd', k, hk⟩
    · exact (mem_reach_succ _ _ _).mpr (Or.inl (ih hd'))
    · exact (mem_reach_succ _ _ _).mpr (Or.inr ⟨hdD, d', ih hd', k, hk⟩)

private theorem reverse_reach_subset_reach {X : DartMap D α} (hX : X.IsWellFormed) (n : ℕ) :
    X.reverse.reach n ⊆ X.reach (n + 1) := by
  induction n with
  | zero =>
    intro d hd
    obtain ⟨hdD, ρ', hρ', k, hk⟩ := (mem_reach_zero _ _).mp hd
    change X.root.map X.edge = some ρ' at hρ'
    cases hroot : X.root with
    | none => simp [hroot] at hρ'
    | some ρ =>
      rw [hroot] at hρ'
      simp only [Option.map_some, Option.some.injEq] at hρ'
      have hρeq : X.edge ρ = ρ' := hρ'
      rw [← hρeq] at hk
      refine (mem_reach_succ _ _ _).mpr (Or.inr ⟨hdD, ρ, ?_, k, hk⟩)
      exact (mem_reach_zero _ _).mpr ⟨hX.root_mem ρ hroot, ρ, hroot, 0, rfl⟩
  | succ n ih =>
    intro d hd
    rcases (mem_reach_succ _ _ _).mp hd with hd' | ⟨hdD, d', hd', k, hk⟩
    · exact (mem_reach_succ _ _ _).mpr (Or.inl (ih hd'))
    · exact (mem_reach_succ _ _ _).mpr (Or.inr ⟨hdD, d', ih hd', k, hk⟩)

/-- Reversal preserves well-formedness. -/
theorem IsWellFormed.reverse {X : DartMap D α} (hX : X.IsWellFormed) : X.reverse.IsWellFormed := by
  refine ⟨?_, ?_, hX.edge_mem, hX.edge_edge, hX.edge_ne, hX.vertex_mem, hX.vertex_periodic⟩
  · intro ρ hρ
    change X.root.map X.edge = some ρ at hρ
    cases hroot : X.root with
    | none => simp [hroot] at hρ
    | some ρ' =>
      rw [hroot] at hρ
      simp only [Option.map_some, Option.some.injEq] at hρ
      have hρeq : X.edge ρ' = ρ := hρ
      rw [← hρeq]
      exact hX.edge_mem ρ' (hX.root_mem ρ' hroot)
  · intro d hd
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach hd)
    exact Set.mem_iUnion.mpr ⟨n + 1, reach_subset_reverse_reach hX n hn⟩

/-- Colour flipping preserves well-formedness. -/
theorem IsWellFormed.flip {X : DartMap D Colour} (hX : X.IsWellFormed) : X.flip.IsWellFormed := by
  have hreach : ∀ n, X.flip.reach n = X.reach n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [DartMap.reach]
      rw [ih]
      simp only [DartMap.flip, DartMap.SameVertex]
  refine ⟨hX.root_mem, ?_, hX.edge_mem, hX.edge_edge, hX.edge_ne,
    hX.vertex_mem, hX.vertex_periodic⟩
  intro d hd
  have hd' : d ∈ X.darts := hd
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach hd')
  exact Set.mem_iUnion.mpr ⟨n, by rwa [hreach n]⟩

/-- Reversing a ball increases its ambient radius by at most one. -/
theorem reverse_ballDarts_subset {X : DartMap D α} (hX : X.IsWellFormed) (r : ℕ) :
    X.reverse.ballDarts r ⊆ X.ballDarts (r + 1) := by
  intro d hd
  obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts _ _ _).mp hd
  refine (mem_ballDarts _ _ _).mpr ⟨hdD, n + 1, by omega, ?_⟩
  rcases hreach with hreach | hreach
  · exact Or.inl (reverse_reach_subset_reach hX n hreach)
  · exact Or.inr (reverse_reach_subset_reach hX n hreach)

private theorem reach_reverse_ball_eq {X : DartMap D α} (hX : X.IsWellFormed) {n r : ℕ}
    (h : n < r) : ((X.ball (r + 1)).reverse).reach n = X.reverse.reach n := by
  have hroot : (X.ball (r + 1)).root = X.root := by
    change (if r + 1 = 0 then none else X.root) = X.root
    simp
  induction n with
  | zero =>
    ext d
    constructor
    · intro hd
      obtain ⟨hdD, ρ, hρ, k, hk⟩ := (mem_reach_zero _ _).mp hd
      change (X.ball (r + 1)).root.map X.edge = some ρ at hρ
      obtain ⟨m, hm⟩ := exists_iterate_iterate_firstReturn
        (f := X.vertex) (S := X.ballDarts (r + 1)) ρ k
      refine (mem_reach_zero _ _).mpr
        ⟨((mem_ballDarts _ _ _).mp hdD).1, ρ, ?_, m, ?_⟩
      · change X.root.map X.edge = some ρ
        rwa [hroot] at hρ
      · simp only [reverse]
        exact hm.trans hk
    · intro hd
      obtain ⟨-, ρ, hρ, k, hk⟩ := (mem_reach_zero _ _).mp hd
      change X.root.map X.edge = some ρ at hρ
      have hρD : ρ ∈ X.darts := by
        cases hroot' : X.root with
        | none => simp [hroot'] at hρ
        | some ρ' =>
          rw [hroot'] at hρ
          simp only [Option.map_some, Option.some.injEq] at hρ
          rw [← hρ]
          exact hX.edge_mem ρ' (hX.root_mem ρ' hroot')
      have hmem : ∀ j, X.vertex^[j] ρ ∈ X.ballDarts (r + 1) := fun j => by
        have hrj : X.vertex^[j] ρ ∈ X.reverse.reach 0 := (mem_reach_zero _ _).mpr
          ⟨vertex_iterate_mem hX hρD j, ρ, hρ, j, rfl⟩
        have hrj' := reverse_reach_subset_reach hX 0 hrj
        exact (mem_ballDarts _ _ _).mpr
          ⟨reach_subset_darts X 1 hrj', 1, by omega, Or.inl hrj'⟩
      refine (mem_reach_zero _ _).mpr ⟨by rw [← hk]; exact hmem k, ρ, ?_, k, ?_⟩
      · change (X.ball (r + 1)).root.map X.edge = some ρ
        rwa [hroot]
      · show (firstReturn X.vertex (X.ballDarts (r + 1)))^[k] ρ = d
        rw [iterate_firstReturn_eq_of_forall_mem k (fun j _ => hmem j)]
        exact hk
  | succ n ih =>
    ext d
    constructor
    · intro hd
      rcases (mem_reach_succ _ _ _).mp hd with hd' | ⟨hdD, d', hd', k, hk⟩
      · exact (mem_reach_succ _ _ _).mpr (Or.inl (by rwa [← ih (by omega)]))
      · obtain ⟨m, hm⟩ := exists_iterate_iterate_firstReturn
          (f := X.vertex) (S := X.ballDarts (r + 1)) (X.edge d') k
        refine (mem_reach_succ _ _ _).mpr (Or.inr
          ⟨((mem_ballDarts _ _ _).mp hdD).1, d', by rwa [← ih (by omega)], m, ?_⟩)
        simp only [reverse]
        exact hm.trans hk
    · intro hd
      rcases (mem_reach_succ _ _ _).mp hd with hd' | ⟨hdD, d', hd', k, hk⟩
      · exact (mem_reach_succ _ _ _).mpr (Or.inl (by rwa [ih (by omega)]))
      · have hd'D : d' ∈ X.darts := reach_subset_darts X.reverse n hd'
        have hmem : ∀ j, X.vertex^[j] (X.edge d') ∈ X.ballDarts (r + 1) := fun j => by
          have hrj : X.vertex^[j] (X.edge d') ∈ X.reverse.reach (n + 1) :=
            (mem_reach_succ _ _ _).mpr (Or.inr
              ⟨vertex_iterate_mem hX (hX.edge_mem d' hd'D) j, d', hd', j, rfl⟩)
          have hrj' := reverse_reach_subset_reach hX (n + 1) hrj
          exact (mem_ballDarts _ _ _).mpr
            ⟨reach_subset_darts X (n + 2) hrj', n + 2, by omega, Or.inl hrj'⟩
        refine (mem_reach_succ _ _ _).mpr
          (Or.inr ⟨by rw [← hk]; exact hmem k, d', by rwa [ih (by omega)], k, ?_⟩)
        show (firstReturn X.vertex (X.ballDarts (r + 1)))^[k] (X.edge d') = d
        rw [iterate_firstReturn_eq_of_forall_mem k (fun j _ => hmem j)]
        exact hk

/-- Reversal commutes with taking balls, up to enlarging the intermediate ball by one. -/
theorem reverse_ball_isIsomorphic {X : DartMap D α} (hX : X.IsWellFormed) (r : ℕ) :
    (X.reverse.ball r).IsIsomorphic (((X.ball (r + 1)).reverse).ball r) := by
  have hdarts : (X.reverse.ball r).darts = (((X.ball (r + 1)).reverse).ball r).darts := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts _ _ _).mp hd
      refine (mem_ballDarts _ _ _).mpr ⟨reverse_ballDarts_subset hX r hd, n, hn, ?_⟩
      have heq := reach_reverse_ball_eq hX (show n < r from hn)
      rcases hreach with hreach | hreach
      · exact Or.inl (by rwa [heq])
      · exact Or.inr (by rwa [heq])
    · intro hd
      obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts _ _ _).mp hd
      have hdD' : d ∈ X.darts := ((mem_ballDarts _ _ _).mp hdD).1
      refine (mem_ballDarts _ _ _).mpr ⟨hdD', n, hn, ?_⟩
      have heq := reach_reverse_ball_eq hX (show n < r from hn)
      rcases hreach with hreach | hreach
      · exact Or.inl (by rwa [← heq])
      · exact Or.inr (by rwa [← heq])
  refine ⟨id, ?_, ?_, ?_⟩
  · rw [hdarts]
    exact Set.bijOn_id _
  · simp only [Option.map_id]
    by_cases hr : r = 0
    · subst r
      rfl
    · change (if r = 0 then none else X.root.map X.edge) =
        (if r = 0 then none else (X.ball (r + 1)).root.map X.edge)
      have hroot : (X.ball (r + 1)).root = X.root := by
        change (if r + 1 = 0 then none else X.root) = X.root
        simp
      simp [hr, hroot]
  · intro d hd
    have hdX : d ∈ X.reverse.ballDarts r := hd
    refine ⟨rfl, ?_, rfl⟩
    change firstReturn X.vertex (X.reverse.ballDarts r) d =
      firstReturn (firstReturn X.vertex (X.ballDarts (r + 1)))
        (((X.ball (r + 1)).reverse).ballDarts r) d
    have hdarts' : X.reverse.ballDarts r = ((X.ball (r + 1)).reverse).ballDarts r := hdarts
    rw [← hdarts']
    exact (firstReturn_firstReturn (reverse_ballDarts_subset hX r)
      (hX.vertex_periodic d ((mem_ballDarts _ _ _).mp
        (reverse_ballDarts_subset hX r hdX)).1) hdX).symm

end DartMap

end PercolationLooptrees
