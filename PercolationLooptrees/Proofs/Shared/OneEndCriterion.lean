module

public import PercolationLooptrees.Defs.LocalMaps
public import PercolationLooptrees.Proofs.Shared.CapBall
public import PercolationLooptrees.Proofs.Shared.OneEnded
public import PercolationLooptrees.Proofs.Shared.TriangulationLimit
public import PercolationLooptrees.Proofs.Shared.ReversalColour
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization

/-!
# A ball-checkable criterion for one end

`ShellConnected r R`: two darts at distance `r` from the root vertex which are joined, inside the shell of
distances `[r, R]`, to darts at distance `R` are joined to each other inside the shell. It is decided by the ball
of radius `R + 1`. Together with `ReachesDist R` for every `R`, it gives infinitely many darts and one end.
-/

@[expose] public section

namespace PercolationLooptrees

namespace DartMap

variable {D α : Type} (X : DartMap D α)

/-- One step (cross an edge, turn around a vertex) between darts whose origins are at distance in `[r, R]`. -/
def ShellStep (r R : ℕ) (d d' : D) : Prop :=
  d ∈ X.darts ∧ d' ∈ X.darts ∧ (r : ℕ∞) ≤ X.rootDist d ∧ X.rootDist d ≤ R ∧
    (r : ℕ∞) ≤ X.rootDist d' ∧ X.rootDist d' ≤ R ∧ (X.edge d = d' ∨ X.vertex d = d')

/-- Separation at scale `(r, R)`. -/
def ShellConnected (r R : ℕ) : Prop :=
  ∀ x y z w : D, X.rootDist x = r → X.rootDist y = r → X.rootDist z = R → X.rootDist w = R →
    Relation.ReflTransGen (X.ShellStep r R) x z → Relation.ReflTransGen (X.ShellStep r R) y w →
    Relation.ReflTransGen (X.ShellStep r R) x y

/-- Some dart has its origin at distance exactly `R`. -/
def ReachesDist (R : ℕ) : Prop := ∃ d ∈ X.darts, X.rootDist d = R

end DartMap

end PercolationLooptrees

namespace PercolationLooptrees.Proofs.OneEndCriterion

open BGW BGW.RandomMaps PercolationLooptrees Peeling
open Proofs.SubmapPlanar

private theorem reach_mono {D α : Type} {X : DartMap D α} {m n : ℕ} (h : m ≤ n) :
    X.reach m ⊆ X.reach n := by
  induction h with
  | refl => exact fun _ hd => hd
  | step _ ih => exact fun _ hd => Or.inl (ih hd)

private theorem rootDist_le_of_reach {D α : Type} {X : DartMap D α} {d : D} {n : ℕ}
    (hd : d ∈ X.reach n) : X.rootDist d ≤ n := by
  exact iInf_le_of_le n (iInf_le_of_le hd le_rfl)

private theorem rootDist_eq_top_of_unreachable {D α : Type} {X : DartMap D α} {d : D}
    (hd : ∀ n, d ∉ X.reach n) : X.rootDist d = ⊤ := by
  simp [DartMap.rootDist, hd]

private theorem rootDist_spec {D α : Type} {X : DartMap D α} {d : D}
    (hd : ∃ n, d ∈ X.reach n) :
    ∃ m : ℕ, X.rootDist d = m ∧ d ∈ X.reach m ∧ ∀ n, d ∈ X.reach n → m ≤ n := by
  classical
  let m := Nat.find hd
  have hm : d ∈ X.reach m := Nat.find_spec hd
  refine ⟨m, ?_, hm, fun n hn => Nat.find_min' hd hn⟩
  apply le_antisymm (rootDist_le_of_reach hm)
  refine le_iInf fun n => le_iInf fun hn => ?_
  exact_mod_cast Nat.find_min' hd hn

private theorem rootDist_spec_of_ne_top {D α : Type} {X : DartMap D α} {d : D}
    (hd : X.rootDist d ≠ ⊤) :
    ∃ m : ℕ, X.rootDist d = m ∧ d ∈ X.reach m ∧ ∀ n, d ∈ X.reach n → m ≤ n := by
  apply rootDist_spec
  by_contra h
  simp only [not_exists] at h
  exact hd (rootDist_eq_top_of_unreachable h)

private theorem mem_reach_of_rootDist_eq {D α : Type} {X : DartMap D α} {d : D} {n : ℕ}
    (hd : X.rootDist d = n) : d ∈ X.reach n := by
  obtain ⟨m, hm, hmem, -⟩ := rootDist_spec_of_ne_top (by rw [hd]; exact WithTop.natCast_ne_top n)
  have hmn : m = n := by
    exact_mod_cast hm.symm.trans hd
  rwa [← hmn]

private theorem rootDist_le_iff {D α : Type} {X : DartMap D α} {d : D} {n : ℕ} :
    X.rootDist d ≤ n ↔ d ∈ X.reach n := by
  constructor
  · intro hd
    obtain ⟨m, hm, hmem, -⟩ := rootDist_spec_of_ne_top (by
      intro htop
      rw [htop] at hd
      exact (WithTop.not_top_le_coe n hd))
    have hmn : m ≤ n := by
      exact_mod_cast hm ▸ hd
    exact reach_mono hmn hmem
  · exact rootDist_le_of_reach

private theorem darts_of_rootDist_eq {D α : Type} {X : DartMap D α} {d : D} {n : ℕ}
    (hd : X.rootDist d = n) : d ∈ X.darts :=
  reach_subset_darts X n (mem_reach_of_rootDist_eq hd)

private theorem rootDist_lt_iff {D α : Type} {X : DartMap D α} {d : D} {n : ℕ} :
    X.rootDist d < n ↔ ∃ m < n, d ∈ X.reach m := by
  constructor
  · intro hd
    obtain ⟨m, hm, hmem, -⟩ := rootDist_spec_of_ne_top (ne_top_of_lt hd)
    refine ⟨m, ?_, hmem⟩
    exact_mod_cast hm ▸ hd
  · rintro ⟨m, hmn, hmem⟩
    exact (rootDist_le_of_reach hmem).trans_lt (by exact_mod_cast hmn)

private theorem sameVertex_symm {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {a b : D} (ha : a ∈ X.darts) (hab : X.SameVertex a b) : X.SameVertex b a := by
  obtain ⟨p, hp, hpa⟩ := hX.vertex_periodic a ha
  obtain ⟨k, rfl⟩ := hab
  have hk : k % p < p := Nat.mod_lt _ hp
  have hpa' : Function.IsPeriodicPt X.vertex p a := hpa
  refine ⟨p - k % p, ?_⟩
  rw [← hpa'.iterate_mod_apply k, ← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
  exact hpa

private theorem vertex_mem_reach {D α : Type} {X : DartMap D α}
    (hv : ∀ d ∈ X.darts, X.vertex d ∈ X.darts) {n : ℕ} {d : D}
    (hd : d ∈ X.reach n) : X.vertex d ∈ X.reach n := by
  induction n with
  | zero =>
      obtain ⟨hdD, ρ, hρ, k, hk⟩ := hd
      exact ⟨hv _ hdD, ρ, hρ, k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  | succ n ih =>
      rcases hd with hd | ⟨hdD, e, he, k, hk⟩
      · exact Or.inl (ih hd)
      · exact Or.inr ⟨hv _ hdD, e, he, k + 1, by rw [Function.iterate_succ_apply', hk]⟩

private theorem sameVertex_mem_reach {D α : Type} {X : DartMap D α}
    (hv : ∀ d ∈ X.darts, X.vertex d ∈ X.darts) {n : ℕ} {d e : D}
    (hd : d ∈ X.reach n) (hde : X.SameVertex d e) : e ∈ X.reach n := by
  obtain ⟨k, hk⟩ := hde
  induction k generalizing d with
  | zero => simpa only [Function.iterate_zero, id_eq] using hk ▸ hd
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      exact ih (vertex_mem_reach hv hd) hk

private theorem sameVertex_reach_iff {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {a b : D} (ha : a ∈ X.darts) (hab : X.SameVertex a b) {n : ℕ} :
    a ∈ X.reach n ↔ b ∈ X.reach n := by
  constructor
  · intro h
    exact sameVertex_mem_reach hX.vertex_mem h hab
  · intro h
    exact sameVertex_mem_reach hX.vertex_mem h (sameVertex_symm hX ha hab)

private theorem rootDist_sameVertex {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {a b : D} (ha : a ∈ X.darts) (hab : X.SameVertex a b) :
    X.rootDist a = X.rootDist b := by
  have haR : ∃ n, a ∈ X.reach n := by
    simpa only [Set.mem_iUnion] using hX.darts_subset_reach ha
  obtain ⟨m, hm, hmem, -⟩ := rootDist_spec haR
  have hmb : b ∈ X.reach m := (sameVertex_reach_iff hX ha hab).mp hmem
  obtain ⟨k, hk, hkmem, -⟩ := rootDist_spec ⟨m, hmb⟩
  have hka : a ∈ X.reach k := (sameVertex_reach_iff hX ha hab).mpr hkmem
  apply le_antisymm
  · calc
      X.rootDist a ≤ (k : ℕ∞) := rootDist_le_of_reach hka
      _ = X.rootDist b := hk.symm
  · calc
      X.rootDist b ≤ (m : ℕ∞) := rootDist_le_of_reach hmb
      _ = X.rootDist a := hm.symm

private theorem shellPath_sameVertex {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {r R : ℕ} {a b : D} (ha : a ∈ X.darts) (hab : X.SameVertex a b)
    (har : (r : ℕ∞) ≤ X.rootDist a) (haR : X.rootDist a ≤ R) :
    Relation.ReflTransGen (X.ShellStep r R) a b := by
  obtain ⟨k, hk⟩ := hab
  induction k generalizing a with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst b
      exact .refl
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      have hav : X.SameVertex a (X.vertex a) := ⟨1, rfl⟩
      have hdist := rootDist_sameVertex hX ha hav
      have hv : X.vertex a ∈ X.darts := hX.vertex_mem a ha
      have hstep : X.ShellStep r R a (X.vertex a) := by
        refine ⟨ha, hv, har, haR, ?_, ?_, Or.inr rfl⟩ <;> rw [← hdist] <;> assumption
      exact (Relation.ReflTransGen.single hstep).trans
        (ih hv (by rw [← hdist]; exact har) (by rw [← hdist]; exact haR) hk)

private theorem rootDist_eq_of_reach_iff {D E α β : Type} {X : DartMap D α} {Y : DartMap E β}
    {d : D} {e : E} (h : ∀ n, d ∈ X.reach n ↔ e ∈ Y.reach n) :
    X.rootDist d = Y.rootDist e := by
  by_cases hd : ∃ n, d ∈ X.reach n
  · have he : ∃ n, e ∈ Y.reach n := by
      obtain ⟨n, hn⟩ := hd
      exact ⟨n, (h n).mp hn⟩
    obtain ⟨m, hm, hxm, -⟩ := rootDist_spec hd
    obtain ⟨k, hk, hyk, -⟩ := rootDist_spec he
    apply le_antisymm
    · calc
      X.rootDist d ≤ (k : ℕ∞) := rootDist_le_of_reach ((h k).mpr hyk)
      _ = Y.rootDist e := hk.symm
    · calc
      Y.rootDist e ≤ (m : ℕ∞) := rootDist_le_of_reach ((h m).mp hxm)
      _ = X.rootDist d := hm.symm
  · have he : ¬∃ n, e ∈ Y.reach n := by
      rintro ⟨n, hn⟩
      exact hd ⟨n, (h n).mpr hn⟩
    simp only [not_exists] at hd he
    rw [rootDist_eq_top_of_unreachable hd, rootDist_eq_top_of_unreachable he]

private theorem cap_rootDist {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (CapBall.toPeeling X).toDartMap.IsWellFormed) (x : D ⊕ Fin 4) :
    (CapBall.capDartMap X).rootDist x = (CapBall.toPeeling X).toDartMap.rootDist (CapBall.capProj X x) := by
  exact rootDist_eq_of_reach_iff (fun n => CapBall.UP12b.cap_reach_iff X hα hfix hX (n := n) x)

private theorem cap_shellPath_sameVertex {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (CapBall.toPeeling X).toDartMap.IsWellFormed) {r R : ℕ} {a b : D ⊕ Fin 4}
    (hab : (CapBall.capDartMap X).SameVertex a b)
    (har : (r : ℕ∞) ≤ (CapBall.capDartMap X).rootDist a)
    (haR : (CapBall.capDartMap X).rootDist a ≤ R) :
    Relation.ReflTransGen ((CapBall.capDartMap X).ShellStep r R) a b := by
  let C := CapBall.capDartMap X
  obtain ⟨k, hk⟩ := hab
  induction k generalizing a with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst b
      exact .refl
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      have hav : C.SameVertex a (C.vertex a) := ⟨1, rfl⟩
      have haReach : a ∈ C.reach R := rootDist_le_iff.mp haR
      have hpReach := (CapBall.UP12b.cap_reach_iff X hα hfix hX (n := R) a).mp haReach
      have hpDarts := reach_subset_darts _ R hpReach
      have hd : C.rootDist a = C.rootDist (C.vertex a) := by
        rw [cap_rootDist X hα hfix hX, cap_rootDist X hα hfix hX]
        exact rootDist_sameVertex hX hpDarts
          (CapBall.UP12b.cap_sameVertex_proj_up X hα hfix hav)
      have hstep : C.ShellStep r R a (C.vertex a) := by
        refine ⟨Set.mem_univ _, Set.mem_univ _, har, haR, ?_, ?_, Or.inr rfl⟩ <;>
          rw [← hd] <;> assumption
      exact (Relation.ReflTransGen.single hstep).trans
        (ih (by rw [← hd]; exact har) (by rw [← hd]; exact haR) hk)


private theorem rtg_map {D E : Type} {q : D → D → Prop} {s : E → E → Prop} {f : D → E}
    (h : ∀ a b, q a b → Relation.ReflTransGen s (f a) (f b)) {a b : D}
    (hab : Relation.ReflTransGen q a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hab ih => exact ih.trans (h _ _ hab)

private theorem cap_rootDist_sameVertex_of_right {D : Type} [Finite D] [DecidableEq D]
    (X : Cap.AMap D) (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (CapBall.toPeeling X).toDartMap.IsWellFormed) {a b : D ⊕ Fin 4}
    (hab : (CapBall.capDartMap X).SameVertex a b) {n : ℕ}
    (hb : b ∈ (CapBall.capDartMap X).reach n) :
    (CapBall.capDartMap X).rootDist a = (CapBall.capDartMap X).rootDist b := by
  have hpReach := (CapBall.UP12b.cap_reach_iff X hα hfix hX (n := n) b).mp hb
  have hpDarts := reach_subset_darts _ n hpReach
  have hp := CapBall.UP12b.cap_sameVertex_proj_up X hα hfix hab
  have hp' := CapBall.UP12b.cap_sameVertex_proj_up X hα hfix
    (CapBall.UP12b.cap_sameVertex_symm_up X hab)
  have heq := rootDist_sameVertex hX hpDarts hp'
  rw [cap_rootDist X hα hfix hX, cap_rootDist X hα hfix hX]
  exact heq.symm

private theorem cap_shellStep_lift {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (CapBall.toPeeling X).toDartMap.IsWellFormed) {r R : ℕ} {d e : D}
    (h : (CapBall.toPeeling X).toDartMap.ShellStep r R d e) :
    Relation.ReflTransGen ((CapBall.capDartMap X).ShellStep r R) (Sum.inl d) (Sum.inl e) := by
  let U := (CapBall.toPeeling X).toDartMap
  let C := CapBall.capDartMap X
  obtain ⟨hd, he, hdr, hdR, her, heR, hstep⟩ := h
  have hd' : (r : ℕ∞) ≤ C.rootDist (Sum.inl d) ∧ C.rootDist (Sum.inl d) ≤ R := by
    rw [cap_rootDist X hα hfix hX]
    exact ⟨hdr, hdR⟩
  have he' : (r : ℕ∞) ≤ C.rootDist (Sum.inl e) ∧ C.rootDist (Sum.inl e) ≤ R := by
    rw [cap_rootDist X hα hfix hX]
    exact ⟨her, heR⟩
  rcases hstep with heq | heq
  · subst e
    have hav := CapBall.UP12b.cap_edge_sameVertex_up X hα hfix d
    have hedge : C.rootDist (C.edge (Sum.inl d)) = C.rootDist (Sum.inl (X.edge d)) :=
      cap_rootDist_sameVertex_of_right X hα hfix hX hav (rootDist_le_iff.mp he'.2)
    have hse : C.ShellStep r R (Sum.inl d) (C.edge (Sum.inl d)) := by
      exact ⟨Set.mem_univ _, Set.mem_univ _, hd'.1, hd'.2,
        by rw [hedge]; exact he'.1, by rw [hedge]; exact he'.2, Or.inl rfl⟩
    exact (Relation.ReflTransGen.single hse).trans
      (cap_shellPath_sameVertex X hα hfix hX hav (by rw [hedge]; exact he'.1)
        (by rw [hedge]; exact he'.2))
  · subst e
    exact cap_shellPath_sameVertex X hα hfix hX
      (CapBall.UP12b.cap_sameVertex_lift_up X hα hfix (show U.SameVertex d (U.vertex d) from ⟨1, rfl⟩))
      hd'.1 hd'.2

private theorem cap_shellStep_proj {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (CapBall.toPeeling X).toDartMap.IsWellFormed) {r R : ℕ} {a b : D ⊕ Fin 4}
    (h : (CapBall.capDartMap X).ShellStep r R a b) :
    Relation.ReflTransGen ((CapBall.toPeeling X).toDartMap.ShellStep r R)
      (CapBall.capProj X a) (CapBall.capProj X b) := by
  let U := (CapBall.toPeeling X).toDartMap
  let C := CapBall.capDartMap X
  obtain ⟨-, -, har, haR, hbr, hbR, hstep⟩ := h
  have ha : (r : ℕ∞) ≤ U.rootDist (CapBall.capProj X a) ∧ U.rootDist (CapBall.capProj X a) ≤ R := by
    rw [← cap_rootDist X hα hfix hX]
    exact ⟨har, haR⟩
  have hb : (r : ℕ∞) ≤ U.rootDist (CapBall.capProj X b) ∧ U.rootDist (CapBall.capProj X b) ≤ R := by
    rw [← cap_rootDist X hα hfix hX]
    exact ⟨hbr, hbR⟩
  rcases hstep with heq | heq
  · subst b
    rcases CapBall.UP12b.cap_edge_proj_up X hα hfix a with he | he
    · change CapBall.capProj X (C.edge a) = X.edge (CapBall.capProj X a) at he
      exact Relation.ReflTransGen.single
        ⟨Set.mem_univ _, Set.mem_univ _, ha.1, ha.2, he ▸ hb.1, he ▸ hb.2, Or.inl he.symm⟩
    · change CapBall.capProj X (C.edge a) = CapBall.capProj X a at he
      rw [he]
  · subst b
    exact shellPath_sameVertex hX (Set.mem_univ _)
      (CapBall.UP12b.cap_sameVertex_proj_up X hα hfix
        (show C.SameVertex a (C.vertex a) from ⟨1, rfl⟩)) ha.1 ha.2

private theorem shellConnected_cap {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (CapBall.toPeeling X).toDartMap.IsWellFormed) {r R : ℕ}
    (hC : (CapBall.capDartMap X).ShellConnected r R) :
    (CapBall.toPeeling X).toDartMap.ShellConnected r R := by
  intro x y z w hx hy hz hw hxz hyw
  let C := CapBall.capDartMap X
  have hd : ∀ d : D, C.rootDist (Sum.inl d) = (CapBall.toPeeling X).toDartMap.rootDist d :=
    fun d => cap_rootDist X hα hfix hX (Sum.inl d)
  have hCxy : Relation.ReflTransGen (C.ShellStep r R) (Sum.inl x) (Sum.inl y) := by
    apply hC (Sum.inl x) (Sum.inl y) (Sum.inl z) (Sum.inl w)
    · rw [hd]; exact hx
    · rw [hd]; exact hy
    · rw [hd]; exact hz
    · rw [hd]; exact hw
    · exact rtg_map (f := Sum.inl) (fun _ _ => cap_shellStep_lift X hα hfix hX) hxz
    · exact rtg_map (f := Sum.inl) (fun _ _ => cap_shellStep_lift X hα hfix hX) hyw
  simpa [CapBall.capProj] using
    (rtg_map (f := CapBall.capProj X) (fun _ _ => cap_shellStep_proj X hα hfix hX) hCxy)

private theorem reachesDist_cap {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hX : (CapBall.toPeeling X).toDartMap.IsWellFormed) {R : ℕ}
    (hC : (CapBall.capDartMap X).ReachesDist R) :
    (CapBall.toPeeling X).toDartMap.ReachesDist R := by
  obtain ⟨x, -, hx⟩ := hC
  exact ⟨CapBall.capProj X x, Set.mem_univ _, by rwa [← cap_rootDist X hα hfix hX]⟩


private theorem vertex_iterate_mem {D α : Type} {X : DartMap D α} (hX : X.IsClosed)
    {d : D} (hd : d ∈ X.darts) (n : ℕ) : X.vertex^[n] d ∈ X.darts := by
  induction n with
  | zero => exact hd
  | succ n ih => simpa only [Function.iterate_succ_apply'] using hX.vertex_mem _ ih

private theorem map_vertex_iterate {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {d : D} (hd : d ∈ X.darts) (n : ℕ) :
    f (X.vertex^[n] d) = Y.vertex^[n] (f d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [(hfcomm _ (vertex_iterate_mem hX hd n)).2.1, ih]

private theorem sameVertex_map {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {a b : D} (ha : a ∈ X.darts) (hab : X.SameVertex a b) : Y.SameVertex (f a) (f b) := by
  obtain ⟨k, hk⟩ := hab
  exact ⟨k, by rw [← map_vertex_iterate hX hfcomm ha k, hk]⟩

private theorem sameVertex_reflect {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed) (hf : Set.BijOn f X.darts Y.darts)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {a b : D} (ha : a ∈ X.darts) (hb : b ∈ X.darts)
    (hab : Y.SameVertex (f a) (f b)) : X.SameVertex a b := by
  obtain ⟨k, hk⟩ := hab
  refine ⟨k, hf.injOn (vertex_iterate_mem hX ha k) hb ?_⟩
  rw [map_vertex_iterate hX hfcomm ha k]
  exact hk

private theorem reach_map {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed) (hf : Set.BijOn f X.darts Y.darts) (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {n : ℕ} {d : D} (hd : d ∈ X.reach n) : f d ∈ Y.reach n := by
  induction n generalizing d with
  | zero =>
      obtain ⟨hdD, ρ, hρ, hp⟩ := hd
      refine ⟨hf.mapsTo hdD, f ρ, ?_, sameVertex_map hX hfcomm (hX.root_mem ρ hρ) hp⟩
      calc
        Y.root = X.root.map f := hfroot.symm
        _ = some (f ρ) := by rw [hρ]; rfl
  | succ n ih =>
      rcases hd with hd | ⟨hdD, e, he, hp⟩
      · exact Or.inl (ih hd)
      · refine Or.inr ⟨hf.mapsTo hdD, f e, ih he, ?_⟩
        have hp' := sameVertex_map hX hfcomm (hX.edge_mem e (reach_subset_darts X n he)) hp
        rwa [(hfcomm e (reach_subset_darts X n he)).1] at hp'

private theorem reach_reflect {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed) (hf : Set.BijOn f X.darts Y.darts) (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {n : ℕ} {d : D} (hd : d ∈ X.darts) (hfd : f d ∈ Y.reach n) : d ∈ X.reach n := by
  induction n generalizing d with
  | zero =>
      obtain ⟨-, ρ, hρ, hp⟩ := hfd
      cases hr : X.root with
      | none =>
          rw [hr] at hfroot
          simp only [Option.map_none] at hfroot
          rw [← hfroot] at hρ
          contradiction
      | some ρ₀ =>
          have heq : f ρ₀ = ρ := by
            apply Option.some.inj
            calc
              some (f ρ₀) = X.root.map f := by rw [hr]; rfl
              _ = Y.root := hfroot
              _ = some ρ := hρ
          subst ρ
          have hρD : ρ₀ ∈ X.darts := hX.root_mem ρ₀ hr
          exact ⟨hd, ρ₀, hr, sameVertex_reflect hX hf hfcomm hρD hd hp⟩
  | succ n ih =>
      rcases hfd with hfd | ⟨hfdD, e, he, hp⟩
      · exact Or.inl (ih hd hfd)
      · have heD : e ∈ Y.darts := reach_subset_darts Y n he
        obtain ⟨e', he'D, rfl⟩ := hf.surjOn heD
        have he'reach : e' ∈ X.reach n := ih he'D he
        refine Or.inr ⟨hd, e', he'reach, ?_⟩
        have hcomm := (hfcomm e' he'D).1
        rw [← hcomm] at hp
        exact sameVertex_reflect hX hf hfcomm (hX.edge_mem e' he'D) hd hp

private theorem rootDist_iso {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed) (hf : Set.BijOn f X.darts Y.darts) (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {d : D} (hd : d ∈ X.darts) : X.rootDist d = Y.rootDist (f d) := by
  apply rootDist_eq_of_reach_iff
  intro n
  exact ⟨reach_map hX hf hfroot hfcomm, reach_reflect hX hf hfroot hfcomm hd⟩

private theorem shellStep_map {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed) (hf : Set.BijOn f X.darts Y.darts) (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {r R : ℕ} {a b : D} (h : X.ShellStep r R a b) : Y.ShellStep r R (f a) (f b) := by
  obtain ⟨ha, hb, har, haR, hbr, hbR, hstep⟩ := h
  have hda := rootDist_iso hX hf hfroot hfcomm ha
  have hdb := rootDist_iso hX hf hfroot hfcomm hb
  refine ⟨hf.mapsTo ha, hf.mapsTo hb, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hda]
  · rwa [← hda]
  · rwa [← hdb]
  · rwa [← hdb]
  · rcases hstep with he | hv
    · exact Or.inl (by rw [← (hfcomm a ha).1, he])
    · exact Or.inr (by rw [← (hfcomm a ha).2.1, hv])

private theorem shellStep_reflect {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed) (hf : Set.BijOn f X.darts Y.darts) (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {r R : ℕ} {a b : D} (ha : a ∈ X.darts) (hb : b ∈ X.darts)
    (h : Y.ShellStep r R (f a) (f b)) : X.ShellStep r R a b := by
  obtain ⟨-, -, har, haR, hbr, hbR, hstep⟩ := h
  have hda := rootDist_iso hX hf hfroot hfcomm ha
  have hdb := rootDist_iso hX hf hfroot hfcomm hb
  refine ⟨ha, hb, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hda]
  · rwa [hda]
  · rwa [hdb]
  · rwa [hdb]
  · rcases hstep with he | hv
    · left
      apply hf.injOn (hX.edge_mem a ha) hb
      rw [(hfcomm a ha).1, he]
    · right
      apply hf.injOn (hX.vertex_mem a ha) hb
      rw [(hfcomm a ha).2.1, hv]

private theorem shellPath_reflect {D E α : Type} {X : DartMap D α} {Y : DartMap E α} {f : D → E}
    (hX : X.IsClosed) (hf : Set.BijOn f X.darts Y.darts) (hfroot : X.root.map f = Y.root)
    (hfcomm : ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧
      f (X.vertex d) = Y.vertex (f d) ∧ Y.deco (f d) = X.deco d)
    {r R : ℕ} {b : D} (hb : b ∈ X.darts) {z : E}
    (h : Relation.ReflTransGen (Y.ShellStep r R) z (f b)) {a : D} (ha : a ∈ X.darts)
    (hfa : f a = z) : Relation.ReflTransGen (X.ShellStep r R) a b := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing a with
  | refl =>
      have hab : a = b := hf.injOn ha hb hfa
      subst a
      exact .refl
  | @head y c hstep hpath ih =>
      obtain ⟨e, heD, hfe⟩ := hf.surjOn hstep.2.1
      have hse : X.ShellStep r R a e := by
        apply shellStep_reflect hX hf hfroot hfcomm ha heD
        rw [hfa, hfe]
        exact hstep
      exact Relation.ReflTransGen.head hse (ih heD hfe)

private theorem shellConnected_iso {D E α : Type} {X : DartMap D α} {Y : DartMap E α}
    (hXY : X.IsIsomorphic Y) (hX : X.IsWellFormed) {r R : ℕ}
    (h : X.ShellConnected r R) : Y.ShellConnected r R := by
  obtain ⟨f, hf, hfroot, hfcomm⟩ := hXY
  intro x y z w hx hy hz hw hxz hyw
  obtain ⟨x', hxD, rfl⟩ := hf.surjOn (darts_of_rootDist_eq hx)
  obtain ⟨y', hyD, rfl⟩ := hf.surjOn (darts_of_rootDist_eq hy)
  obtain ⟨z', hzD, rfl⟩ := hf.surjOn (darts_of_rootDist_eq hz)
  obtain ⟨w', hwD, rfl⟩ := hf.surjOn (darts_of_rootDist_eq hw)
  have hdx := rootDist_iso hX.isClosed hf hfroot hfcomm hxD
  have hdy := rootDist_iso hX.isClosed hf hfroot hfcomm hyD
  have hdz := rootDist_iso hX.isClosed hf hfroot hfcomm hzD
  have hdw := rootDist_iso hX.isClosed hf hfroot hfcomm hwD
  have hxy := h x' y' z' w' (by rwa [hdx]) (by rwa [hdy]) (by rwa [hdz]) (by rwa [hdw])
    (shellPath_reflect hX.isClosed hf hfroot hfcomm hzD hxz hxD rfl)
    (shellPath_reflect hX.isClosed hf hfroot hfcomm hwD hyw hyD rfl)
  exact rtg_map (f := f) (fun _ _ hs => Relation.ReflTransGen.single
    (shellStep_map hX.isClosed hf hfroot hfcomm hs)) hxy

private theorem reachesDist_iso {D E α : Type} {X : DartMap D α} {Y : DartMap E α}
    (hXY : X.IsIsomorphic Y) (hX : X.IsWellFormed) {R : ℕ}
    (h : X.ReachesDist R) : Y.ReachesDist R := by
  obtain ⟨f, hf, hfroot, hfcomm⟩ := hXY
  obtain ⟨d, hd, hdR⟩ := h
  exact ⟨f d, hf.mapsTo hd, by rwa [← rootDist_iso hX.isClosed hf hfroot hfcomm hd]⟩


private theorem rootDist_ball_eq_of_le {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {R : ℕ} {d : D} (hd : X.rootDist d ≤ R) :
    X.rootDist d = (X.ball (R + 1)).rootDist d := by
  have hxR : d ∈ X.reach R := rootDist_le_iff.mp hd
  have hbR : d ∈ (X.ball (R + 1)).reach R := by
    rw [DartMap.reach_ball_eq hX (Nat.lt_succ_self R)]
    exact hxR
  obtain ⟨m, hm, hxm, -⟩ := rootDist_spec ⟨R, hxR⟩
  obtain ⟨k, hk, hxk, -⟩ := rootDist_spec ⟨R, hbR⟩
  have hb_le : (X.ball (R + 1)).rootDist d ≤ R := rootDist_le_of_reach hbR
  have hmR : m ≤ R := by exact_mod_cast hm ▸ hd
  have hkR : k ≤ R := by exact_mod_cast hk ▸ hb_le
  apply le_antisymm
  · calc
      X.rootDist d ≤ (k : ℕ∞) := rootDist_le_of_reach (by
        rw [← DartMap.reach_ball_eq hX (show k < R + 1 by omega)]
        exact hxk)
      _ = (X.ball (R + 1)).rootDist d := hk.symm
  · calc
      (X.ball (R + 1)).rootDist d ≤ (m : ℕ∞) := rootDist_le_of_reach (by
        rw [DartMap.reach_ball_eq hX (show m < R + 1 by omega)]
        exact hxm)
      _ = X.rootDist d := hm.symm

private theorem rootDist_ball_eq_of_ball_le {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {R : ℕ} {d : D} (hd : (X.ball (R + 1)).rootDist d ≤ R) :
    X.rootDist d = (X.ball (R + 1)).rootDist d := by
  apply rootDist_ball_eq_of_le hX
  apply rootDist_le_iff.mpr
  rw [← DartMap.reach_ball_eq hX (Nat.lt_succ_self R)]
  exact rootDist_le_iff.mp hd

private theorem mem_ball_of_rootDist_le {D α : Type} {X : DartMap D α} {R : ℕ} {d : D}
    (hd : X.rootDist d ≤ R) : d ∈ (X.ball (R + 1)).darts := by
  have hR : d ∈ X.reach R := rootDist_le_iff.mp hd
  exact (mem_ballDarts X (R + 1) d).mpr
    ⟨reach_subset_darts X R hR, R, Nat.lt_succ_self R, Or.inl hR⟩

private theorem ball_vertex_eq {D α : Type} {X : DartMap D α} {R : ℕ} {d : D}
    (hd : X.vertex d ∈ (X.ball (R + 1)).darts) :
    (X.ball (R + 1)).vertex d = X.vertex d := by
  change X.vertex d ∈ X.ballDarts (R + 1) at hd
  change firstReturn X.vertex (X.ballDarts (R + 1)) d = X.vertex d
  have h := firstReturn_eq_iterate (f := X.vertex) (S := X.ballDarts (R + 1))
    (x := d) (k := 1) Nat.zero_lt_one (by simpa only [Function.iterate_one] using hd)
    (fun j hj hj' => by omega)
  simpa only [Function.iterate_one] using h

private theorem shellStep_ball_iff {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {r R : ℕ} {a b : D} :
    X.ShellStep r R a b ↔ (X.ball (R + 1)).ShellStep r R a b := by
  constructor
  · intro h
    obtain ⟨ha, hb, har, haR, hbr, hbR, hstep⟩ := h
    have hda := rootDist_ball_eq_of_le hX haR
    have hdb := rootDist_ball_eq_of_le hX hbR
    have haBall := mem_ball_of_rootDist_le haR
    have hbBall := mem_ball_of_rootDist_le hbR
    refine ⟨haBall, hbBall, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← hda]
    · rwa [← hda]
    · rwa [← hdb]
    · rwa [← hdb]
    · rcases hstep with he | hv
      · exact Or.inl he
      · right
        rw [← hv] at hbBall
        rw [ball_vertex_eq hbBall]
        exact hv
  · intro h
    obtain ⟨ha, hb, har, haR, hbr, hbR, hstep⟩ := h
    have hda := rootDist_ball_eq_of_ball_le hX haR
    have hdb := rootDist_ball_eq_of_ball_le hX hbR
    have haU := ((mem_ballDarts X (R + 1) a).mp ha).1
    have hbU := ((mem_ballDarts X (R + 1) b).mp hb).1
    refine ⟨haU, hbU, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [hda]
    · rwa [hda]
    · rwa [hdb]
    · rwa [hdb]
    · rcases hstep with he | hv
      · exact Or.inl he
      · right
        have hav : X.SameVertex a (X.vertex a) := ⟨1, rfl⟩
        have hdist := rootDist_sameVertex hX haU hav
        have hvR : X.rootDist (X.vertex a) ≤ R := by
          rw [← hdist, hda]
          exact haR
        have heq := ball_vertex_eq (X := X) (d := a) (R := R) (mem_ball_of_rootDist_le hvR)
        exact heq.symm.trans hv

private theorem shell_le_of_path {D α : Type} {X : DartMap D α} {r R : ℕ} {x z : D}
    (hx : X.rootDist x = r) (hz : X.rootDist z = R)
    (h : Relation.ReflTransGen (X.ShellStep r R) x z) : r ≤ R := by
  rcases h.cases_tail with heq | ⟨u, -, hstep⟩
  · subst z
    have heq : r = R := by exact_mod_cast hx.symm.trans hz
    exact heq.le
  · obtain ⟨-, -, hur, huR, -⟩ := hstep
    exact_mod_cast hur.trans huR

private theorem shellConnected_ball_iff {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {r R : ℕ} : X.ShellConnected r R ↔ (X.ball (R + 1)).ShellConnected r R := by
  constructor
  · intro h x y z w hx hy hz hw hxz hyw
    have hrR := shell_le_of_path hx hz hxz
    have hrR' := shell_le_of_path hy hw hyw
    have hdx := rootDist_ball_eq_of_ball_le hX (R := R) (d := x) (by rw [hx]; exact_mod_cast hrR)
    have hdy := rootDist_ball_eq_of_ball_le hX (R := R) (d := y) (by rw [hy]; exact_mod_cast hrR')
    have hdz := rootDist_ball_eq_of_ball_le hX (R := R) (d := z) (le_of_eq hz)
    have hdw := rootDist_ball_eq_of_ball_le hX (R := R) (d := w) (le_of_eq hw)
    have hxz' : Relation.ReflTransGen (X.ShellStep r R) x z :=
      rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
        ((shellStep_ball_iff hX).mpr hs)) hxz
    have hyw' : Relation.ReflTransGen (X.ShellStep r R) y w :=
      rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
        ((shellStep_ball_iff hX).mpr hs)) hyw
    have hxy := h x y z w (by rw [hdx]; exact hx) (by rw [hdy]; exact hy)
      (by rw [hdz]; exact hz) (by rw [hdw]; exact hw) hxz' hyw'
    exact rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
      ((shellStep_ball_iff hX).mp hs)) hxy
  · intro h x y z w hx hy hz hw hxz hyw
    have hrR := shell_le_of_path hx hz hxz
    have hrR' := shell_le_of_path hy hw hyw
    have hdx := rootDist_ball_eq_of_le hX (R := R) (d := x) (by rw [hx]; exact_mod_cast hrR)
    have hdy := rootDist_ball_eq_of_le hX (R := R) (d := y) (by rw [hy]; exact_mod_cast hrR')
    have hdz := rootDist_ball_eq_of_le hX (R := R) (d := z) (le_of_eq hz)
    have hdw := rootDist_ball_eq_of_le hX (R := R) (d := w) (le_of_eq hw)
    have hxz' : Relation.ReflTransGen ((X.ball (R + 1)).ShellStep r R) x z :=
      rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
        ((shellStep_ball_iff hX).mp hs)) hxz
    have hyw' : Relation.ReflTransGen ((X.ball (R + 1)).ShellStep r R) y w :=
      rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
        ((shellStep_ball_iff hX).mp hs)) hyw
    have hxy := h x y z w (by rw [← hdx]; exact hx) (by rw [← hdy]; exact hy)
      (by rw [← hdz]; exact hz) (by rw [← hdw]; exact hw) hxz' hyw'
    exact rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
      ((shellStep_ball_iff hX).mpr hs)) hxy

private theorem reachesDist_ball_iff {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {R : ℕ} : X.ReachesDist R ↔ (X.ball (R + 1)).ReachesDist R := by
  constructor
  · rintro ⟨d, hd, hdR⟩
    exact ⟨d, mem_ball_of_rootDist_le (le_of_eq hdR), by
      rwa [← rootDist_ball_eq_of_le hX (le_of_eq hdR)]⟩
  · rintro ⟨d, hd, hdR⟩
    exact ⟨d, ((mem_ballDarts X (R + 1) d).mp hd).1, by
      rwa [rootDist_ball_eq_of_ball_le hX (le_of_eq hdR)]⟩


private def erase {D α : Type} (Y : DartMap D α) : DartMap D Unit :=
  ⟨Y.darts, Y.edge, Y.vertex, fun _ => (), Y.root⟩

private theorem erase_reach {D α : Type} (Y : DartMap D α) (n : ℕ) :
    (erase Y).reach n = Y.reach n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [DartMap.reach, ih]; rfl

private theorem erase_rootDist {D α : Type} (Y : DartMap D α) (d : D) :
    (erase Y).rootDist d = Y.rootDist d := by
  apply rootDist_eq_of_reach_iff
  intro n
  rw [erase_reach]

private theorem erase_ball {D α : Type} (Y : DartMap D α) (r : ℕ) :
    (erase Y).ball r = erase (Y.ball r) := by
  have hd : (erase Y).ballDarts r = Y.ballDarts r := by
    ext d
    simp only [DartMap.ballDarts, erase_reach]
    rfl
  unfold DartMap.ball
  rw [hd]
  rfl

private theorem erase_isWellFormed {D α : Type} {Y : DartMap D α} (hY : Y.IsWellFormed) :
    (erase Y).IsWellFormed := by
  refine ⟨hY.root_mem, ?_, hY.edge_mem, hY.edge_edge, hY.edge_ne, hY.vertex_mem, hY.vertex_periodic⟩
  intro d hd
  simpa only [erase_reach] using hY.darts_subset_reach hd

private theorem erase_isIsoTo {D : Type} {Y : DartMap D Colour} {b : BallType Colour}
    (h : Y.IsIsoTo b) : (erase Y).IsIsoTo b.forget := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · exact h
  · obtain ⟨g, hi, hs, hr, hc⟩ : Y.IsIsoToRaw (chosenRaw M) κ := h
    exact ⟨g, hi, hs, hr, fun i => ⟨(hc i).1, (hc i).2.1, rfl⟩⟩

private theorem shellConnected_erase {D : Type} (Y : DartMap D Colour) {r R : ℕ} :
    (erase Y).ShellConnected r R ↔ Y.ShellConnected r R := by
  unfold DartMap.ShellConnected DartMap.ShellStep
  simp only [erase_rootDist]
  rfl

private theorem reachesDist_erase {D : Type} (Y : DartMap D Colour) {R : ℕ} :
    (erase Y).ReachesDist R ↔ Y.ReachesDist R := by
  unfold DartMap.ReachesDist
  simp only [erase_rootDist]
  rfl

private theorem rep_isWellFormed_up (F : Σ m, BoundaryMap m) :
    (Peeling.rep F).toDartMap.IsWellFormed := by
  change (Peeling.toA (Peeling.repRaw F.2)).toDartMap.IsWellFormed
  rw [CapBall.peeling_toA_toDartMap]
  exact DartMap.ofRawMap_isWellFormed _ _

private theorem cap_toA_isWellFormed_up {m : ℕ} (M : BoundaryMap m) :
    (CapBall.toPeeling (Cap.toA (chosenRaw M))).toDartMap.IsWellFormed := by
  rw [CapBall.cap_toA_toDartMap]
  exact DartMap.ofRawMap_isWellFormed _ _

private theorem shellConnected_uncapped {N : ℕ} (S : Cap.SphereRep N) {r R : ℕ}
    (hU : (Peeling.rep (Cap.capClass S.1)).toDartMap.ShellConnected r R) :
    (CapBall.toPeeling (Cap.toA (chosenRaw S.1.2))).toDartMap.ShellConnected r R := by
  classical
  let X := Cap.toA (chosenRaw S.1.2)
  have hXv : X.Valid := Cap.toA_valid _
  have hCv : (Cap.cap X).Valid := Cap.cap_valid _ hXv.1 hXv.2.1 hXv
  have hi : (Peeling.rep (Cap.realize (Cap.cap X) hCv)).toDartMap.IsIsomorphic
      (CapBall.capDartMap X) := CapBall.AIso.toDartMapIsomorphic
    (CapBall.UP12b.aiso_rep_realize_up (Cap.cap X) hCv)
  exact shellConnected_cap X hXv.1 hXv.2.1 (cap_toA_isWellFormed_up S.1.2)
    (shellConnected_iso hi (rep_isWellFormed_up _) hU)

private theorem reachesDist_uncapped {N : ℕ} (S : Cap.SphereRep N) {R : ℕ}
    (hU : (Peeling.rep (Cap.capClass S.1)).toDartMap.ReachesDist R) :
    (CapBall.toPeeling (Cap.toA (chosenRaw S.1.2))).toDartMap.ReachesDist R := by
  classical
  let X := Cap.toA (chosenRaw S.1.2)
  have hXv : X.Valid := Cap.toA_valid _
  have hCv : (Cap.cap X).Valid := Cap.cap_valid _ hXv.1 hXv.2.1 hXv
  have hi : (Peeling.rep (Cap.realize (Cap.cap X) hCv)).toDartMap.IsIsomorphic
      (CapBall.capDartMap X) := CapBall.AIso.toDartMapIsomorphic
    (CapBall.UP12b.aiso_rep_realize_up (Cap.cap X) hCv)
  exact reachesDist_cap X hXv.1 hXv.2.1 (cap_toA_isWellFormed_up S.1.2)
    (reachesDist_iso hi (rep_isWellFormed_up _) hU)

private theorem ball_iso_of_cap {N : ℕ} (S : Cap.SphereRep N) (T : sphereTriangulations N)
    (hS : Cap.toSphereSet N S = T) {R : ℕ}
    (M : LocalMap Colour) (hM : (M.ball (R + 1)).forget = (ballOf T.1).truncate (R + 1)) :
    let U := (CapBall.toPeeling (Cap.toA (chosenRaw S.1.2))).toDartMap
    (U.ball (R + 1)).IsIsomorphic ((erase M.realize).ball (R + 1)) := by
  classical
  have hshape : T.1 = some S.1 := (congrArg Subtype.val hS).symm
  let U := (CapBall.toPeeling (Cap.toA (chosenRaw S.1.2))).toDartMap
  have hM' : (M.ball (R + 1)).forget = (U.ball (R + 1)).classify := by
    rw [hM, hshape]
    rfl
  have hR1 : M.realize.IsRealization M :=
    M.realize_isRealization_of (Proofs.LocalMapExistsIsRealization.main M)
  have he : (erase (M.realize.ball (R + 1))).IsIsoTo (U.ball (R + 1)).classify := by
    rw [← hM']
    exact erase_isIsoTo (hR1.2 (R + 1))
  have hUex : ∃ b, (U.ball (R + 1)).IsIsoTo b := by
    change ∃ b, ((DartMap.ofRawMap (chosenRaw S.1.2) (fun _ => ())).ball (R + 1)).IsIsoTo b
    exact Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ _
  obtain ⟨b, hb⟩ := hUex
  rw [DartMap.classify_eq_of_isIsoTo hb] at he
  have hi : (U.ball (R + 1)).IsIsomorphic (erase (M.realize.ball (R + 1))) :=
    Proofs.TriangulationLimit.isIsomorphic_of_common_isIsoTo hb he
  rw [← erase_ball] at hi
  exact hi

 theorem shellConnected_of_cap {N : ℕ} (hN : 3 ≤ N) (T : sphereTriangulations N) {r R : ℕ}
    (hr : 1 ≤ r) (hrR : r ≤ R)
    (hU : (Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ShellConnected r R)
    (M : LocalMap Colour) (hM : (M.ball (R + 1)).forget = (ballOf T.1).truncate (R + 1)) :
    M.realize.ShellConnected r R := by
  classical
  have _hr : 1 ≤ r := hr
  have _hrR : r ≤ R := hrR
  let eN := Equiv.ofBijective (Cap.toSphereSet N) (Cap.toSphereSet_bijective N)
  let S : Cap.SphereRep N := eN.symm T
  have hS : Cap.toSphereSet N S = T := eN.apply_symm_apply T
  have hcap : (Cap.capEquiv hN T).1.1 = Cap.capClass S.1 := rfl
  rw [hcap] at hU
  let U := (CapBall.toPeeling (Cap.toA (chosenRaw S.1.2))).toDartMap
  have hUwf : U.IsWellFormed := cap_toA_isWellFormed_up _
  have hU' : U.ShellConnected r R := shellConnected_uncapped S hU
  have hUB : (U.ball (R + 1)).ShellConnected r R := (shellConnected_ball_iff hUwf).mp hU'
  have hi := ball_iso_of_cap S T hS M hM
  have hEB : ((erase M.realize).ball (R + 1)).ShellConnected r R :=
    shellConnected_iso hi (hUwf.ball (R + 1)) hUB
  have hR1 : M.realize.IsRealization M :=
    M.realize_isRealization_of (Proofs.LocalMapExistsIsRealization.main M)
  exact (shellConnected_erase M.realize).mp
    ((shellConnected_ball_iff (erase_isWellFormed hR1.1)).mpr hEB)

 theorem reachesDist_of_cap {N : ℕ} (hN : 3 ≤ N) (T : sphereTriangulations N) {R : ℕ} (hR : 1 ≤ R)
    (hU : (Peeling.rep (Cap.capEquiv hN T).1.1).toDartMap.ReachesDist R)
    (M : LocalMap Colour) (hM : (M.ball (R + 1)).forget = (ballOf T.1).truncate (R + 1)) :
    M.realize.ReachesDist R := by
  classical
  have _hR : 1 ≤ R := hR
  let eN := Equiv.ofBijective (Cap.toSphereSet N) (Cap.toSphereSet_bijective N)
  let S : Cap.SphereRep N := eN.symm T
  have hS : Cap.toSphereSet N S = T := eN.apply_symm_apply T
  have hcap : (Cap.capEquiv hN T).1.1 = Cap.capClass S.1 := rfl
  rw [hcap] at hU
  let U := (CapBall.toPeeling (Cap.toA (chosenRaw S.1.2))).toDartMap
  have hUwf : U.IsWellFormed := cap_toA_isWellFormed_up _
  have hU' : U.ReachesDist R := reachesDist_uncapped S hU
  have hUB : (U.ball (R + 1)).ReachesDist R := (reachesDist_ball_iff hUwf).mp hU'
  have hi := ball_iso_of_cap S T hS M hM
  have hEB : ((erase M.realize).ball (R + 1)).ReachesDist R :=
    reachesDist_iso hi (hUwf.ball (R + 1)) hUB
  have hR1 : M.realize.IsRealization M :=
    M.realize_isRealization_of (Proofs.LocalMapExistsIsRealization.main M)
  exact (reachesDist_erase M.realize).mp
    ((reachesDist_ball_iff (erase_isWellFormed hR1.1)).mpr hEB)


private theorem sameVertex_finite_darts {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {d : D} (hd : d ∈ X.darts) : {e | X.SameVertex d e}.Finite := by
  obtain ⟨p, hp, hpd⟩ := hX.vertex_periodic d hd
  apply (Set.finite_range fun k : Fin p => X.vertex^[k.1] d).subset
  intro e he
  obtain ⟨k, rfl⟩ := he
  refine ⟨⟨k % p, Nat.mod_lt _ hp⟩, ?_⟩
  exact (show Function.IsPeriodicPt X.vertex p d from hpd).iterate_mod_apply k

private theorem sameVertex_darts_finite_left {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    (k : D) : {d | d ∈ X.darts ∧ X.SameVertex k d}.Finite := by
  classical
  by_cases hk : ∃ n, X.vertex^[n] k ∈ X.darts
  · let n := Nat.find hk
    let d := X.vertex^[n] k
    have hd : d ∈ X.darts := Nat.find_spec hk
    apply (sameVertex_finite_darts hX hd).subset
    intro e he
    obtain ⟨heD, m, hm⟩ := he
    have hnm : n ≤ m := Nat.find_min' hk (by rw [hm]; exact heD)
    refine ⟨m - n, ?_⟩
    dsimp [d]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnm, hm]
  · simp only [not_exists] at hk
    have he : {d | d ∈ X.darts ∧ X.SameVertex k d} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hd, n, hn⟩
      exact hk n (by rw [hn]; exact hd)
    rw [he]
    exact Set.finite_empty

private theorem vertexRemoval_inter_finite {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {K : Set D} (hK : K.Finite) :
    {d | d ∈ X.darts ∧ ∃ k ∈ K, X.SameVertex k d}.Finite := by
  rw [show {d | d ∈ X.darts ∧ ∃ k ∈ K, X.SameVertex k d} =
    ⋃ k ∈ K, {d | d ∈ X.darts ∧ X.SameVertex k d} by
      ext d
      constructor
      · rintro ⟨hd, k, hk, hkd⟩
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hd, hkd⟩⟩
      · intro hd
        obtain ⟨k, hd⟩ := Set.mem_iUnion.mp hd
        obtain ⟨hk, hdD, hkd⟩ := Set.mem_iUnion.mp hd
        exact ⟨hdD, k, hk, hkd⟩]
  exact hK.biUnion fun k _ => sameVertex_darts_finite_left hX k

private theorem finite_darts_rootDist_bound {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {S : Set D} (hS : S.Finite) (hSd : S ⊆ X.darts) :
    ∃ q : ℕ, ∀ d ∈ S, X.rootDist d ≤ q := by
  classical
  let _ := hS.fintype
  have hreach (d : S) : ∃ n, d.val ∈ X.reach n := by
    simpa only [Set.mem_iUnion] using hX.darts_subset_reach (hSd d.property)
  let f : S → ℕ := fun d => Nat.find (hreach d)
  obtain ⟨q, hq⟩ := Finite.exists_le f
  refine ⟨q, fun d hd => ?_⟩
  let d' : S := ⟨d, hd⟩
  calc
    X.rootDist d ≤ (f d' : ℕ) := rootDist_le_of_reach (Nat.find_spec (hreach d'))
    _ ≤ q := by exact_mod_cast hq d'

private theorem not_sameVertex_of_rootDist_lt {D α : Type} {X : DartMap D α} {K : Set D}
    {q : ℕ} (hK : ∀ d ∈ {d | d ∈ X.darts ∧ ∃ k ∈ K, X.SameVertex k d}, X.rootDist d ≤ q)
    {r : ℕ} (hr : r = q + 1) {d : D} (hd : d ∈ X.darts) (hdr : (r : ℕ∞) ≤ X.rootDist d)
    {k : D} (hk : k ∈ K) : ¬X.SameVertex k d := by
  intro hkd
  have hle := hK d ⟨hd, k, hk, hkd⟩
  rw [hr] at hdr
  have hlt : (q : ℕ∞) < X.rootDist d := calc
    (q : ℕ∞) < (q + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self q
    _ ≤ X.rootDist d := hdr
  exact (not_lt_of_ge hle) hlt

private theorem offStep_of_shellStep {D : Type} {X : DartMap D Colour} {K : Set D} {q r R : ℕ}
    (hK : ∀ d ∈ {d | d ∈ X.darts ∧ ∃ k ∈ K, X.SameVertex k d}, X.rootDist d ≤ q)
    (hr : r = q + 1) {a b : D} (h : X.ShellStep r R a b) : X.offStep K a b := by
  obtain ⟨ha, hb, har, haR, hbr, hbR, hstep⟩ := h
  refine ⟨ha, hb, ?_, ?_⟩
  · intro k hk
    exact ⟨not_sameVertex_of_rootDist_lt hK hr ha har hk,
      not_sameVertex_of_rootDist_lt hK hr hb hbr hk⟩
  · rcases hstep with he | hv
    · exact Or.inl he
    · exact Or.inr (Or.inl hv)

private theorem offPath_of_shellPath {D : Type} {X : DartMap D Colour} {K : Set D} {q r R : ℕ}
    (hK : ∀ d ∈ {d | d ∈ X.darts ∧ ∃ k ∈ K, X.SameVertex k d}, X.rootDist d ≤ q)
    (hr : r = q + 1) {a b : D} (h : Relation.ReflTransGen (X.ShellStep r R) a b) :
    Relation.ReflTransGen (X.offStep K) a b := by
  exact rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
    (offStep_of_shellStep hK hr hs)) h

private theorem darts_of_offPath_left {D : Type} {X : DartMap D Colour} {K : Set D} {a : D}
    (ha : {d | Relation.ReflTransGen (X.offStep K) a d}.Infinite) : a ∈ X.darts := by
  by_contra haD
  have hsub : {d | Relation.ReflTransGen (X.offStep K) a d} ⊆ {a} := by
    intro d hd
    rcases hd.cases_head with had | ⟨u, hstep, -⟩
    · exact had.symm
    · exact (haD hstep.1).elim
  exact ha (Set.finite_singleton a |>.subset hsub)

private theorem darts_of_offPath_right {D : Type} {X : DartMap D Colour} {K : Set D} {a b : D}
    (ha : a ∈ X.darts) (h : Relation.ReflTransGen (X.offStep K) a b) : b ∈ X.darts := by
  rcases h.cases_tail with hba | ⟨u, -, hstep⟩
  · rwa [hba]
  · exact hstep.2.1

private theorem finite_ballDarts_of_isIsoTo {D α : Type} {X : DartMap D α} {r : ℕ} {b : BallType α}
    (hb : (X.ball r).IsIsoTo b) : (X.ball r).darts.Finite := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · obtain ⟨-, he⟩ : (X.ball r).root = none ∧ (X.ball r).darts = ∅ := hb
    rw [he]
    exact Set.finite_empty
  · obtain ⟨g, -, hg, -, -⟩ : (X.ball r).IsIsoToRaw (chosenRaw M) κ := hb
    rw [← hg]
    exact Set.finite_range g


private theorem shellStep_mono_upper {D α : Type} {X : DartMap D α} {q n n' : ℕ}
    (hn : n ≤ n') {a b : D} (h : X.ShellStep q n a b) : X.ShellStep q n' a b := by
  obtain ⟨ha, hb, har, haR, hbr, hbR, hstep⟩ := h
  have hn' : (n : ℕ∞) ≤ n' := by exact_mod_cast hn
  exact ⟨ha, hb, har, haR.trans hn', hbr, hbR.trans hn', hstep⟩

private theorem exists_shell_checkpoint {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    {n : ℕ} {z : D} (hz : X.rootDist z = n) {q : ℕ} (hq : q ≤ n) :
    ∃ d : D, X.rootDist d = q ∧ Relation.ReflTransGen (X.ShellStep q n) d z := by
  induction n generalizing z q with
  | zero =>
      have hq0 : q = 0 := by omega
      subst q
      exact ⟨z, hz, .refl⟩
  | succ n ih =>
      by_cases hqz : q = n + 1
      · subst q
        exact ⟨z, hz, .refl⟩
      have hqn : q ≤ n := by omega
      have hzR := mem_reach_of_rootDist_eq hz
      rcases hzR with hzprev | ⟨hzD, z₀, hz₀, hsv⟩
      · have hle := rootDist_le_of_reach hzprev
        rw [hz] at hle
        have hfalse : n + 1 ≤ n := by exact_mod_cast hle
        omega
      · have hz₀D := reach_subset_darts X n hz₀
        have hz₀le := rootDist_le_of_reach hz₀
        obtain ⟨m, hm, hz₀m, -⟩ := rootDist_spec ⟨n, hz₀⟩
        have hmn : m ≤ n := by exact_mod_cast hm ▸ hz₀le
        have hmen : m = n := by
          by_contra hne
          have hmlt : m < n := by omega
          have he : X.edge z₀ ∈ X.reach (m + 1) := by
            apply Or.inr
            exact ⟨hX.edge_mem z₀ hz₀D, z₀, hz₀m, ⟨0, rfl⟩⟩
          have hzr : z ∈ X.reach (m + 1) := sameVertex_mem_reach hX.vertex_mem he hsv
          have hle := rootDist_le_of_reach hzr
          rw [hz] at hle
          have hle' : n + 1 ≤ m + 1 := by exact_mod_cast hle
          omega
        have hz₀dist : X.rootDist z₀ = n := hm.trans (by exact_mod_cast hmen)
        obtain ⟨d, hdq, hpath⟩ := ih hz₀dist hqn
        have hedge : X.rootDist (X.edge z₀) = n + 1 := by
          rw [rootDist_sameVertex hX (hX.edge_mem z₀ hz₀D) hsv, hz]
          norm_num
        have hp' : Relation.ReflTransGen (X.ShellStep q (n + 1)) d z₀ :=
          rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
            (shellStep_mono_upper (Nat.le_succ n) hs)) hpath
        have hstep : X.ShellStep q (n + 1) z₀ (X.edge z₀) := by
          refine ⟨hz₀D, hX.edge_mem z₀ hz₀D, ?_, ?_, ?_, le_of_eq hedge, Or.inl rfl⟩
          · rw [hz₀dist]
            exact_mod_cast hqn
          · rw [hz₀dist]
            exact_mod_cast Nat.le_succ n
          · rw [hedge]
            exact_mod_cast show q ≤ n + 1 by omega
        have hvpath := shellPath_sameVertex hX (hX.edge_mem z₀ hz₀D) hsv
          (show (q : ℕ∞) ≤ X.rootDist (X.edge z₀) by rw [hedge]; exact_mod_cast show q ≤ n + 1 by omega)
          (show X.rootDist (X.edge z₀) ≤ n + 1 from le_of_eq hedge)
        exact ⟨d, hdq, hp'.trans ((Relation.ReflTransGen.single hstep).trans hvpath)⟩


private theorem shellStep_mono_lower {D α : Type} {X : DartMap D α} {q q' n : ℕ}
    (hq : q ≤ q') {a b : D} (h : X.ShellStep q' n a b) : X.ShellStep q n a b := by
  obtain ⟨ha, hb, har, haR, hbr, hbR, hstep⟩ := h
  have hq' : (q : ℕ∞) ≤ q' := by exact_mod_cast hq
  exact ⟨ha, hb, hq'.trans har, haR, hq'.trans hbr, hbR, hstep⟩

 theorem _root_.PercolationLooptrees.DartMap.oneEnded_of_shell {D : Type} {X : DartMap D Colour}
    (hX : X.IsWellFormed) (hb : ∀ r, ∃ b, (X.ball r).IsIsoTo b)
    (hsep : ∀ r, 1 ≤ r → ∃ R, r ≤ R ∧ X.ShellConnected r R) (hfar : ∀ R, 1 ≤ R → X.ReachesDist R) :
    X.darts.Infinite ∧ X.IsOneEnded := by
  classical
  have hInf : X.darts.Infinite := by
    intro hfin
    obtain ⟨q, hq⟩ := finite_darts_rootDist_bound hX hfin (fun _ hd => hd)
    obtain ⟨d, hd, hdq⟩ := hfar (q + 1) (by omega)
    have hle := hq d hd
    rw [hdq] at hle
    have hle' : q + 1 ≤ q := by exact_mod_cast hle
    omega
  refine ⟨hInf, ?_⟩
  intro K hK a b ha hbi
  let B := {d | d ∈ X.darts ∧ ∃ k ∈ K, X.SameVertex k d}
  have hBfin : B.Finite := vertexRemoval_inter_finite hX hK
  have hBd : B ⊆ X.darts := fun _ hd => hd.1
  obtain ⟨q, hq⟩ := finite_darts_rootDist_bound hX hBfin hBd
  let r := q + 1
  have hr : 1 ≤ r := by dsimp [r]; omega
  obtain ⟨R, hrR, hsepR⟩ := hsep r hr
  obtain ⟨ball, hball⟩ := hb R
  have hfin : (X.ball R).darts.Finite := finite_ballDarts_of_isIsoTo hball
  obtain ⟨za, haza, hza⟩ := ha.exists_notMem_finite hfin
  obtain ⟨zb, hzb, hzb'⟩ := hbi.exists_notMem_finite hfin
  have haD := darts_of_offPath_left ha
  have hbD := darts_of_offPath_left hbi
  have hzaD := darts_of_offPath_right haD haza
  have hzbD := darts_of_offPath_right hbD hzb
  have hra : ∃ n, za ∈ X.reach n := by
    simpa only [Set.mem_iUnion] using hX.darts_subset_reach hzaD
  have hrb : ∃ n, zb ∈ X.reach n := by
    simpa only [Set.mem_iUnion] using hX.darts_subset_reach hzbD
  obtain ⟨na, hna, hzar, -⟩ := rootDist_spec hra
  obtain ⟨nb, hnb, hzbr, -⟩ := rootDist_spec hrb
  have hRna : R ≤ na := by
    by_contra hnot
    have hlt : na < R := by omega
    exact hza ((mem_ballDarts X R za).mpr ⟨hzaD, na, hlt, Or.inl hzar⟩)
  have hRnb : R ≤ nb := by
    by_contra hnot
    have hlt : nb < R := by omega
    exact hzb' ((mem_ballDarts X R zb).mpr ⟨hzbD, nb, hlt, Or.inl hzbr⟩)
  obtain ⟨zRa, hzRa, hpRa⟩ := exists_shell_checkpoint hX hna hRna
  obtain ⟨zRb, hzRb, hpRb⟩ := exists_shell_checkpoint hX hnb hRnb
  obtain ⟨zra, hzra, hpra⟩ := exists_shell_checkpoint hX hzRa hrR
  obtain ⟨zrb, hzrb, hprb⟩ := exists_shell_checkpoint hX hzRb hrR
  have hpRa' : Relation.ReflTransGen (X.ShellStep r na) zRa za :=
    rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
      (shellStep_mono_lower hrR hs)) hpRa
  have hpRb' : Relation.ReflTransGen (X.ShellStep r nb) zRb zb :=
    rtg_map (f := id) (fun _ _ hs => Relation.ReflTransGen.single
      (shellStep_mono_lower hrR hs)) hpRb
  have hReq : r = q + 1 := rfl
  have hoffRa := offPath_of_shellPath hq hReq hpRa'
  have hoffRb := offPath_of_shellPath hq hReq hpRb'
  have hoffra := offPath_of_shellPath hq hReq hpra
  have hoffrb := offPath_of_shellPath hq hReq hprb
  have hinner : Relation.ReflTransGen (X.ShellStep r R) zra zrb :=
    hsepR zra zrb zRa zRb hzra hzrb hzRa hzRb hpra hprb
  have hoffinner := offPath_of_shellPath hq hReq hinner
  exact haza.trans ((Proofs.OneEnded.offPath_symm hX hoffRa).trans
    ((Proofs.OneEnded.offPath_symm hX hoffra).trans (hoffinner.trans
      (hoffrb.trans (hoffRb.trans (Proofs.OneEnded.offPath_symm hX hzb))))))

end PercolationLooptrees.Proofs.OneEndCriterion
