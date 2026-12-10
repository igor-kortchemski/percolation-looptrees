/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.Shared.PeelingCarrier
public import PercolationLooptrees.Proofs.Shared.InterfaceCount
public import PercolationLooptrees.Proofs.Shared.HullPartition
public import PercolationLooptrees.Proofs.Shared.Colouring
public import PercolationLooptrees.Proofs.Shared.HullShape
public import PercolationLooptrees.Proofs.Shared.Realization
public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.Shared.HullTransport
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Infinite necklace gluing

The interface contributes finitely many darts. On each side the marked strip
corners insert those darts into the rotations of the hull's external face.
-/

noncomputable section

open BGW BGW.RandomMaps Equiv Equiv.Perm
open scoped ENat

namespace PercolationLooptrees.Proofs.GlueInfinite

open Peeling SubmapPlanar

/-- Identify the marked strip corners with the external face of a hull. -/
structure Attachment {D I : Type} [Finite I] (M : AMap D) (p : Perm I) (S : Set I) where
  base : S ≃ {d // M.IsExt d}
  advance : ∀ i : S, (base (frPerm p S i) : D) = M.face (base i)

namespace Attachment

variable {D I : Type} [Finite I] {M : AMap D} {p : Perm I} {S : Set I}
variable (A : Attachment M p S)

def corner : {d // M.IsExt d} ≃ S := A.base.symm.trans (frPerm p S).symm

private def attachFun : D ⊕ I → D ⊕ I := by
  classical
  exact Sum.elim (fun d =>
    if h : M.IsExt (M.vertex d) then Sum.inr (p (A.corner ⟨M.vertex d, h⟩))
    else Sum.inl (M.vertex d)) (fun i => if h : i ∈ S then Sum.inl (A.base ⟨i, h⟩)
    else Sum.inr (p i))

private theorem attachFun_bijective : Function.Bijective A.attachFun := by
  classical
  unfold attachFun
  constructor
  · intro x y he
    cases x <;> cases y <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at he
    · rename_i x y
      by_cases hx : M.IsExt (M.vertex x) <;> by_cases hy : M.IsExt (M.vertex y)
      · rw [dite_eq_left hx, dite_eq_left hy] at he
        exact congrArg Sum.inl (M.vertex.injective (congrArg Subtype.val
          (A.corner.injective (Subtype.ext (p.injective (Sum.inr.inj he))))))
      · rw [dite_eq_left hx, dite_eq_right hy] at he
        cases he
      · rw [dite_eq_right hx, dite_eq_left hy] at he
        cases he
      · rw [dite_eq_right hx, dite_eq_right hy] at he
        exact congrArg Sum.inl (M.vertex.injective (Sum.inl.inj he))
    · rename_i x y
      by_cases hx : M.IsExt (M.vertex x) <;> by_cases hy : y ∈ S
      · rw [dite_eq_left hx, dite_eq_left hy] at he
        cases he
      · rw [dite_eq_left hx, dite_eq_right hy] at he
        exact (hy ((p.injective (Sum.inr.inj he)) ▸
          (A.corner ⟨M.vertex x, hx⟩).2)).elim
      · rw [dite_eq_right hx, dite_eq_left hy] at he
        exact (hx ((Sum.inl.inj he).symm ▸ (A.base ⟨y, hy⟩).2)).elim
      · rw [dite_eq_right hx, dite_eq_right hy] at he
        cases he
    · rename_i x y
      by_cases hx : x ∈ S <;> by_cases hy : M.IsExt (M.vertex y)
      · rw [dite_eq_left hx, dite_eq_left hy] at he
        cases he
      · rw [dite_eq_left hx, dite_eq_right hy] at he
        exact (hy ((Sum.inl.inj he) ▸ (A.base ⟨x, hx⟩).2)).elim
      · rw [dite_eq_right hx, dite_eq_left hy] at he
        exact (hx ((p.injective (Sum.inr.inj he)).symm ▸
          (A.corner ⟨M.vertex y, hy⟩).2)).elim
      · rw [dite_eq_right hx, dite_eq_right hy] at he
        cases he
    · rename_i x y
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · rw [dite_eq_left hx, dite_eq_left hy] at he
        exact congrArg Sum.inr (congrArg Subtype.val
          (A.base.injective (Subtype.ext (Sum.inl.inj he))))
      · rw [dite_eq_left hx, dite_eq_right hy] at he
        cases he
      · rw [dite_eq_right hx, dite_eq_left hy] at he
        cases he
      · rw [dite_eq_right hx, dite_eq_right hy] at he
        exact congrArg Sum.inr (p.injective (Sum.inr.inj he))

  · rintro (d | i)
    · by_cases hd : M.IsExt d
      · let j := A.base.symm ⟨d, hd⟩
        refine ⟨Sum.inr j.val, ?_⟩
        simp [j.2, j]
      · refine ⟨Sum.inl (M.vertex.symm d), ?_⟩
        simp [hd]
    · by_cases hi : p.symm i ∈ S
      · let d := A.corner.symm ⟨p.symm i, hi⟩
        refine ⟨Sum.inl (M.vertex.symm d.val), ?_⟩
        dsimp only [Sum.elim_inl]
        simp only [Equiv.apply_symm_apply]
        rw [dite_eq_left d.2, A.corner.apply_symm_apply, p.apply_symm_apply]
      · refine ⟨Sum.inr (p.symm i), ?_⟩
        simp [hi]

/-- Insert the interface runs in the boundary corners of one hull. -/
def attach : Perm (D ⊕ I) := Equiv.ofBijective A.attachFun A.attachFun_bijective

theorem attach_unmarked (i : I) (hi : i ∉ S) :
    A.attach (Sum.inr i) = Sum.inr (p i) := by
  classical
  simp only [attach, Equiv.ofBijective_apply, attachFun, Sum.elim_inr, dite_eq_right hi]

theorem attach_marked (i : S) :
    A.attach (Sum.inr i.val) = Sum.inl (A.base i : D) := by
  classical
  simp only [attach, Equiv.ofBijective_apply, attachFun, Sum.elim_inr, dite_eq_left i.2]

theorem attach_inside (d : D) (hd : ¬ M.IsExt (M.vertex d)) :
    A.attach (Sum.inl d) = Sum.inl (M.vertex d) := by
  classical
  simp only [attach, Equiv.ofBijective_apply, attachFun, Sum.elim_inl, dite_eq_right hd]

theorem attach_boundary (d : D) (h : M.IsExt (M.vertex d)) :
    A.attach (Sum.inl d) = Sum.inr (p (A.corner ⟨M.vertex d, h⟩)) := by
  classical
  simp only [attach, Equiv.ofBijective_apply, attachFun, Sum.elim_inl, dite_eq_left h]

theorem attach_base (i : S) :
    A.attach (Sum.inl (M.edge (A.base i))) = Sum.inr (p i) := by
  have he : M.IsExt (M.vertex (M.edge (A.base i))) :=
    (M.isExt_face_iff _).mpr (A.base i).2
  rw [A.attach_boundary _ he]
  have hs : (⟨M.vertex (M.edge (A.base i)), he⟩ : {d // M.IsExt d}) =
      A.base (frPerm p S i) := Subtype.ext (A.advance i).symm
  rw [hs]
  simp [corner]

theorem attach_run (i : I) (k : ℕ)
    (h : ∀ j < k, (⇑p)^[j] i ∉ S) :
    (⇑A.attach)^[k] (Sum.inr i) = Sum.inr ((⇑p)^[k] i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega)),
      A.attach_unmarked _ (h k (by omega)), Function.iterate_succ_apply']

private theorem attach_return (d : D) :
    (∃ k : ℕ, 0 < k ∧ (⇑A.attach)^[k] (Sum.inl d) = Sum.inl (M.vertex d)) ∧
      firstReturn A.attach (Set.range (Sum.inl : D → D ⊕ I)) (Sum.inl d) =
        Sum.inl (M.vertex d) := by
  by_cases hd : M.IsExt (M.vertex d)
  · let i := A.corner ⟨M.vertex d, hd⟩
    obtain ⟨k, hk, hkS, hmin, hfr⟩ := firstReturn_spec (exists_iterate_succ_mem p i.2)
    have hrun (j : ℕ) (hj : j ≤ k - 1) :
        (⇑A.attach)^[j + 1] (Sum.inl d) = Sum.inr ((⇑p)^[j + 1] i.val) := by
      rw [Function.iterate_succ_apply, A.attach_boundary d hd]
      change (⇑A.attach)^[j] (Sum.inr (p i.val)) = _
      rw [A.attach_run _ _ (fun n hn => ?_), Function.iterate_succ_apply]
      rw [← Function.iterate_succ_apply]
      exact hmin (n + 1) (by omega) (by omega)
    have hend : (⇑A.attach)^[k + 1] (Sum.inl d) = Sum.inl (M.vertex d) := by
      have h := hrun (k - 1) le_rfl
      rw [Nat.sub_add_cancel hk] at h
      rw [Function.iterate_succ_apply', h, A.attach_marked ⟨_, hkS⟩]
      congr 1
      have he : (⟨(⇑p)^[k] i.val, hkS⟩ : S) = frPerm p S i := Subtype.ext hfr.symm
      rw [he]
      have hb : A.base (frPerm p S i) = ⟨M.vertex d, hd⟩ := by simp [i, corner]
      exact congrArg Subtype.val hb
    have hm : (⇑A.attach)^[k + 1] (Sum.inl d) ∈ Set.range (Sum.inl : D → D ⊕ I) := by
      rw [hend]
      exact Set.mem_range_self _
    refine ⟨⟨k + 1, Nat.succ_pos _, hend⟩, ?_⟩
    rw [firstReturn_eq_iterate (k := k + 1) (by omega) hm (fun j hj hjk => ?_), hend]
    have h := hrun (j - 1) (by omega)
    rw [Nat.sub_add_cancel hj] at h
    rw [h]
    rintro ⟨z, hz⟩
    cases hz
  · have hm : (⇑A.attach)^[1] (Sum.inl d) ∈ Set.range (Sum.inl : D → D ⊕ I) := by
      rw [Function.iterate_one, A.attach_inside d hd]
      exact Set.mem_range_self _
    refine ⟨⟨1, one_pos, by rw [Function.iterate_one, A.attach_inside d hd]⟩, ?_⟩
    rw [firstReturn_eq_iterate (k := 1) (by omega) hm (fun j hj hjk => by omega),
      Function.iterate_one, A.attach_inside d hd]

theorem attach_firstReturn (d : D) :
    firstReturn A.attach (Set.range (Sum.inl : D → D ⊕ I)) (Sum.inl d) =
      Sum.inl (M.vertex d) :=
  (A.attach_return d).2

end Attachment

theorem turn_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  let _ : NeZero n := ⟨i.pos.ne'⟩
  rw [finRotate_apply, Fin.add_def, Fin.val_one']
  change (i.val + 1 % n) % n = _
  rw [Nat.add_mod_mod]

theorem turn_iterate_val {n : ℕ} (i : Fin n) (k : ℕ) :
    (((finRotate n : Fin n → Fin n)^[k]) i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', turn_val, ih, Nat.mod_add_mod]
    rfl

theorem turn_transitive {n : ℕ} (i j : Fin n) : (finRotate n).SameCycle i j := by
  refine ⟨(n + j.val - i.val : ℕ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  apply Fin.ext
  rw [turn_iterate_val]
  have h : i.val + (n + j.val - i.val) = n + j.val := by omega
  rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

/-- Index the cycle through a dart by the iterates up to its minimal period. -/
def cycleIndex {D : Type} [Finite D] (p : Perm D) (x : D) :
    Fin (Function.minimalPeriod p x) ≃ {y // p.SameCycle x y} := by
  apply Equiv.ofBijective (fun i => ⟨(⇑p)^[i.val] x, sameCycle_iterate p x i.val⟩)
  constructor
  · intro i j h
    apply Fin.ext
    have hh := congrArg Subtype.val h
    rcases le_total i.val j.val with hle | hle
    · have hp : Function.IsPeriodicPt p (j.val - i.val) x := by
        change (⇑p)^[j.val - i.val] x = x
        apply p.injective.iterate i.val
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
        exact hh.symm
      have hz := Nat.eq_zero_of_dvd_of_lt hp.minimalPeriod_dvd
        (show j.val - i.val < Function.minimalPeriod p x from
          (Nat.sub_le _ _).trans_lt j.isLt)
      omega
    · have hp : Function.IsPeriodicPt p (i.val - j.val) x := by
        change (⇑p)^[i.val - j.val] x = x
        apply p.injective.iterate j.val
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
        exact hh
      have hz := Nat.eq_zero_of_dvd_of_lt hp.minimalPeriod_dvd
        (show i.val - j.val < Function.minimalPeriod p x from
          (Nat.sub_le _ _).trans_lt i.isLt)
      omega
  · intro ⟨y, hy⟩
    obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
    obtain ⟨k, hk⟩ := exists_iterate_succ_mem p (S := {x}) (Set.mem_singleton x)
    have hp : 0 < Function.minimalPeriod p x :=
      Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos k) hk
    refine ⟨⟨n % _, Nat.mod_lt n hp⟩, Subtype.ext ?_⟩
    change (⇑p)^[n % Function.minimalPeriod p x] x = y
    rwa [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]

theorem cycleIndex_step {D : Type} [Finite D] (p : Perm D) (x : D)
    (i : Fin (Function.minimalPeriod p x)) :
    (cycleIndex p x (finRotate _ i)).val = p (cycleIndex p x i).val := by
  change (⇑p)^[((finRotate _ i).val)] x = p ((⇑p)^[i.val] x)
  rw [turn_val, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

def cyclePeriodEquiv {D : Type} [Finite D] (p : Perm D) (x : D) {n : ℕ}
    (h : Function.minimalPeriod p x = n) :
    Fin n ≃ {y // p.SameCycle x y} := (finCongr h.symm).trans (cycleIndex p x)

theorem cyclePeriodEquiv_step {D : Type} [Finite D] (p : Perm D) (x : D) {n : ℕ}
    (h : Function.minimalPeriod p x = n) (i : Fin n) :
    (cyclePeriodEquiv p x h (finRotate n i)).val = p (cyclePeriodEquiv p x h i).val := by
  subst n
  exact cycleIndex_step p x i

theorem cyclePeriod_card {D : Type} [Finite D] (p : Perm D) (x : D) :
    Function.minimalPeriod p x = Nat.card {y // p.SameCycle x y} := by
  simpa using Nat.card_congr (cycleIndex p x)

theorem exists_future {I : Type} [Finite I] (p : Perm I) (h : ∀ i j, p.SameCycle i j)
    (i j : I) : ∃ k : ℕ, (⇑p)^[k + 1] i = j := by
  obtain ⟨k, hk⟩ := (h (p i) j).exists_nat_pow_eq
  exact ⟨k, by rwa [Function.iterate_succ_apply, ← Equiv.Perm.coe_pow]⟩

/-- A positive period makes every member of an integer orbit a forward iterate. -/
private theorem sameCycle_iff_iterate {D : Type} (p : Perm D) {x y : D}
    {n : ℕ} (hn : 0 < n) (hp : Function.IsPeriodicPt p n x) :
    p.SameCycle x y ↔ ∃ k : ℕ, (⇑p)^[k] x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
    have hm := Int.emod_nonneg k hn'.ne'
    refine ⟨(k % n).toNat, ?_⟩
    have hk : k = (k % n) + (n : ℤ) * (k / n) := (Int.emod_add_mul_ediv k n).symm
    have hfix : (p ^ n) x = x := by rwa [Perm.coe_pow]
    rw [← Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hm]
    conv_rhs => rw [hk, zpow_add, zpow_mul, zpow_natCast, Perm.mul_apply,
      zpow_apply_eq_self_of_apply_eq_self hfix]
  · rintro ⟨k, rfl⟩
    exact sameCycle_iterate p x k

private def boundaryIndex {D : Type} (p : Perm D) (x : D) {n : ℕ}
    (hn : 0 < n) (hp : Function.minimalPeriod p x = n) :
    Fin n ≃ {y // p.SameCycle x y} := by
  have hper : Function.IsPeriodicPt p n x := hp ▸ Function.isPeriodicPt_minimalPeriod p x
  apply Equiv.ofBijective (fun i => ⟨(⇑p)^[i.val] x, sameCycle_iterate p x i.val⟩)
  constructor
  · intro i j h
    apply Fin.ext
    have hh := congrArg Subtype.val h
    rcases le_total i.val j.val with hle | hle
    · have hfix : Function.IsPeriodicPt p (j.val - i.val) x := by
        apply p.injective.iterate i.val
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
        exact hh.symm
      have hdvd := hfix.minimalPeriod_dvd
      rw [hp] at hdvd
      have hz := Nat.eq_zero_of_dvd_of_lt hdvd ((Nat.sub_le _ _).trans_lt j.isLt)
      omega
    · have hfix : Function.IsPeriodicPt p (i.val - j.val) x := by
        apply p.injective.iterate j.val
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
        exact hh
      have hdvd := hfix.minimalPeriod_dvd
      rw [hp] at hdvd
      have hz := Nat.eq_zero_of_dvd_of_lt hdvd ((Nat.sub_le _ _).trans_lt i.isLt)
      omega
  · rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (sameCycle_iff_iterate p hn hper).mp hy
    refine ⟨⟨k % n, Nat.mod_lt _ hn⟩, Subtype.ext ?_⟩
    exact hper.iterate_mod_apply k

private theorem boundaryIndex_step {D : Type} (p : Perm D) (x : D) {n : ℕ}
    (hn : 0 < n) (hp : Function.minimalPeriod p x = n) (i : Fin n) :
    (boundaryIndex p x hn hp (finRotate n i)).val = p (boundaryIndex p x hn hp i).val := by
  change (⇑p)^[((finRotate n i).val)] x = p ((⇑p)^[i.val] x)
  have hper : Function.IsPeriodicPt p n x := hp ▸ Function.isPeriodicPt_minimalPeriod p x
  rw [turn_val, hper.iterate_mod_apply, Function.iterate_succ_apply']

/-- Match the marked strip indices and the external face, starting at the marked
corner just before the root. Only the marked indices and the external face need
to be finite. -/
private def attachmentOfCycle {D I : Type} [Finite I] (M : AMap D)
    (p : Perm I) (S : Set I) (i : S) (hp : ∀ x y, p.SameCycle x y)
    (hc : Function.minimalPeriod M.face (M.edge M.root) = Nat.card S) :
    Attachment M p S := by
  let q := frPerm p S
  have hall (j : S) : q.SameCycle i j := (sameCycle_frPerm_iff p S i j).mpr (hp i j)
  let e : {j // q.SameCycle i j} ≃ S :=
    ⟨Subtype.val, fun j => ⟨j, hall j⟩, fun _ => rfl, fun _ => rfl⟩
  have hq : Function.minimalPeriod q i = Nat.card S :=
    (cyclePeriod_card q i).trans (Nat.card_congr e)
  let _ : Nonempty S := ⟨i⟩
  let f := (cyclePeriodEquiv q i hq).trans e
  let g := boundaryIndex M.face (M.edge M.root) Nat.card_pos hc
  refine ⟨f.symm.trans g, ?_⟩
  intro j
  obtain ⟨k, rfl⟩ := f.surjective j
  change (g (f.symm (q (f k)))).val = M.face (g (f.symm (f k))).val
  have hf : q (f k) = f (finRotate _ k) := (cyclePeriodEquiv_step q i hq k).symm
  simpa only [hf, Equiv.symm_apply_apply] using
    boundaryIndex_step M.face (M.edge M.root) Nat.card_pos hc k

private theorem attachment_root {D I : Type} [Finite I] (M : AMap D)
    (p : Perm I) (S : Set I) (i : S) (hp : ∀ x y, p.SameCycle x y)
    (hc : Function.minimalPeriod M.face (M.edge M.root) = Nat.card S) :
    ((attachmentOfCycle M p S i hp hc).base i : D) = M.edge M.root := by
  let q := frPerm p S
  have hall (j : S) : q.SameCycle i j := (sameCycle_frPerm_iff p S i j).mpr (hp i j)
  let e : {j // q.SameCycle i j} ≃ S :=
    ⟨Subtype.val, fun j => ⟨j, hall j⟩, fun _ => rfl, fun _ => rfl⟩
  have hq : Function.minimalPeriod q i = Nat.card S :=
    (cyclePeriod_card q i).trans (Nat.card_congr e)
  let _ : Nonempty S := ⟨i⟩
  let z : Fin (Nat.card S) := ⟨0, Nat.card_pos⟩
  let f := (cyclePeriodEquiv q i hq).trans e
  have hzero : f z = i := rfl
  change (boundaryIndex M.face (M.edge M.root) Nat.card_pos hc (f.symm i)).val = _
  rw [(f.symm_apply_eq).mpr hzero.symm]
  rfl

section LocalFiniteness

variable {D I : Type} [Finite I] {M : AMap D} {p : Perm I} {S : Set I}
  (A : Attachment M p S)

private theorem Attachment.old_iterate (d : D) (n : ℕ) :
    ∃ k : ℕ, n ≤ k ∧ (⇑A.attach)^[k] (Sum.inl d) = Sum.inl ((⇑M.vertex)^[n] d) := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk, he⟩ := ih
    obtain ⟨j, hj, hj'⟩ := (A.attach_return ((⇑M.vertex)^[n] d)).1
    refine ⟨j + k, by omega, ?_⟩
    rw [Function.iterate_add_apply, he, hj', Function.iterate_succ_apply']

private theorem Attachment.periodic (hp : ∀ i j, p.SameCycle i j)
    (hv : ∀ d, ∃ n : ℕ, 0 < n ∧ Function.IsPeriodicPt M.vertex n d) :
    ∀ x, ∃ n : ℕ, 0 < n ∧ Function.IsPeriodicPt A.attach n x := by
  classical
  have hold (d : D) : ∃ n : ℕ, 0 < n ∧ Function.IsPeriodicPt A.attach n (Sum.inl d) := by
    obtain ⟨n, hn, hfix⟩ := hv d
    obtain ⟨k, hk, he⟩ := A.old_iterate d n
    exact ⟨k, hn.trans_le hk, he.trans (congrArg Sum.inl hfix)⟩
  rintro (d | i)
  · exact hold d
  · obtain ⟨k, hk⟩ := exists_future p hp i (A.base.symm ⟨M.edge M.root, M.isExt_edge_root⟩)
    have hex : ∃ n, (⇑p)^[n] i ∈ S := ⟨k + 1, hk ▸ Subtype.property _⟩
    let j := Nat.find hex
    have hj : (⇑p)^[j] i ∈ S := Nat.find_spec hex
    have he : (⇑A.attach)^[j + 1] (Sum.inr i) = Sum.inl (A.base ⟨_, hj⟩ : D) := by
      rw [Function.iterate_succ_apply', A.attach_run _ _ (fun n hn => Nat.find_min hex hn),
        A.attach_marked ⟨_, hj⟩]
    obtain ⟨n, hn, hfix⟩ := hold (A.base ⟨_, hj⟩)
    refine ⟨n, hn, A.attach.injective.iterate (j + 1) ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, he]
    exact hfix

private theorem Attachment.closedHull
    (hedge : Function.Involutive M.edge)
    (hconn : ∀ C : D → Prop, Peeling.Closed M.edge M.vertex C → C M.root → ∀ d, C d)
    (C : D ⊕ I → Prop) (he : ∀ d, C (Sum.inl d) → C (Sum.inl (M.edge d)))
    (hv : ∀ d, C d → C (A.attach d)) (hi : ∀ i, C (Sum.inr i)) :
    ∀ d, C (Sum.inl d) := by
  have hiter (n : ℕ) (d : D ⊕ I) (hd : C d) : C ((⇑A.attach)^[n] d) := by
    induction n with
    | zero => exact hd
    | succ n ih => rw [Function.iterate_succ_apply']; exact hv _ ih
  apply hconn (C ∘ Sum.inl)
  · intro d hd
    obtain ⟨k, _, hk⟩ := (A.attach_return d).1
    refine ⟨he d hd, ?_⟩
    change C (Sum.inl (M.vertex d))
    rw [← hk]
    exact hiter k _ hd
  · let j := A.base.symm ⟨M.edge M.root, M.isExt_edge_root⟩
    have hb := hv _ (hi j)
    rw [A.attach_marked j] at hb
    have hj : (A.base j : D) = M.edge M.root := by simp [j]
    rw [hj] at hb
    change C (Sum.inl M.root)
    simpa only [hedge M.root] using he _ hb

end LocalFiniteness

/-- The rotation data on a side of the strip. A side with no marked steps can
have an empty hull dart type, with the entire interface run on one vertex. -/
structure StripSide {I : Type} (p : Perm I) (S : Set I) where
  D : Type
  edge : Perm D
  vertex : Perm (D ⊕ I)
  κ : D → Colour
  base : S → D
  marked : ∀ i : S, vertex (Sum.inr i.val) = Sum.inl (base i)
  unmarked : ∀ i ∉ S, vertex (Sum.inr i) = Sum.inr (p i)
  afterBase : ∀ i : S, vertex (Sum.inl (edge (base i))) = Sum.inr (p i)

namespace StripSide

/-- A side with a nontrivial hull. -/
def ofAttachment {D I : Type} [Finite I] {M : AMap D} {p : Perm I} {S : Set I}
    (A : Attachment M p S) (κ : D → Colour) : StripSide p S :=
  ⟨D, M.edge, A.attach, κ, fun i => (A.base i).val,
    A.attach_marked, A.attach_unmarked, A.attach_base⟩

/-- The vertex hull has an uninterrupted rotation of interface darts. -/
def ofVertex {I : Type} (p : Perm I) (S : Set I) (hS : ∀ i, i ∉ S) : StripSide p S where
  D := Empty
  edge := Equiv.refl _
  vertex := Equiv.sumCongr (Equiv.refl _) p
  κ := Empty.elim
  base := fun i => (hS i i.2).elim
  marked := fun i => (hS i i.2).elim
  unmarked := fun _ _ => rfl
  afterBase := fun i => (hS i i.2).elim

end StripSide

section Strip

variable {I : Type} (s : Perm I) (letter : I → Colour)

def whiteCuts : Set I := {i | letter (s.symm i) = .white}
def blackCuts : Set I := {i | letter i = .black}

variable (W : StripSide s.symm (whiteCuts s letter)) (B : StripSide s (blackCuts letter))

abbrev StripDart := (W.D ⊕ I) ⊕ (B.D ⊕ I)

def whiteDart (i : I) : StripDart s letter W B := Sum.inl (Sum.inr i)
def blackDart (i : I) : StripDart s letter W B := Sum.inr (Sum.inr i)
def whiteBase (i : I) (hi : letter i = .white) : StripDart s letter W B :=
  Sum.inl (Sum.inl (W.base ⟨s i, by simpa [whiteCuts] using hi⟩))
def blackBase (i : I) (hi : letter i = .black) : StripDart s letter W B :=
  Sum.inr (Sum.inl (B.base ⟨i, hi⟩))

variable {s letter W B} in
/-- The edge map keeps the hull edges and reverses the two interface darts at
each index. -/
def stripEdge : Perm (StripDart s letter W B) where
  toFun
    | .inl (.inl d) => .inl (.inl (W.edge d))
    | .inl (.inr i) => .inr (.inr i)
    | .inr (.inl d) => .inr (.inl (B.edge d))
    | .inr (.inr i) => .inl (.inr i)
  invFun
    | .inl (.inl d) => .inl (.inl (W.edge.symm d))
    | .inl (.inr i) => .inr (.inr i)
    | .inr (.inl d) => .inr (.inl (B.edge.symm d))
    | .inr (.inr i) => .inl (.inr i)
  left_inv := by
    rintro ((d | i) | (d | i))
    · exact congrArg (Sum.inl ∘ Sum.inl) (W.edge.symm_apply_apply d)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (B.edge.symm_apply_apply d)
    · rfl
  right_inv := by
    rintro ((d | i) | (d | i))
    · exact congrArg (Sum.inl ∘ Sum.inl) (W.edge.apply_symm_apply d)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (B.edge.apply_symm_apply d)
    · rfl

def stripMap (i : I) : AMap (StripDart s letter W B) :=
  ⟨stripEdge, Equiv.sumCongr W.vertex B.vertex, whiteDart s letter W B i⟩

def stripColour : StripDart s letter W B → Colour
  | .inl (.inl d) => W.κ d
  | .inl (.inr _) => .white
  | .inr (.inl d) => B.κ d
  | .inr (.inr _) => .black

def stripDartMap (i : I) : DartMap (StripDart s letter W B) Colour :=
  ⟨Set.univ, (stripMap s letter W B i).edge, (stripMap s letter W B i).vertex,
    stripColour s letter W B, some (whiteDart s letter W B i)⟩

variable (i₀ : I)

theorem white_triangle (i : I) (hi : letter i = .white) :
    let X := stripDartMap s letter W B i₀
    X.face (whiteDart s letter W B i) = blackDart s letter W B (s i) ∧
    X.face (blackDart s letter W B (s i)) = whiteBase s letter W B i hi ∧
    X.face (whiteBase s letter W B i hi) = whiteDart s letter W B i := by
  let j : whiteCuts s letter := ⟨s i, by simpa [whiteCuts] using hi⟩
  have hn : i ∉ blackCuts letter := by simp [blackCuts, hi]
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg Sum.inr (B.unmarked i hn)
  · exact congrArg Sum.inl (W.marked j)
  · exact congrArg Sum.inl ((W.afterBase j).trans (congrArg Sum.inr (s.symm_apply_apply i)))

theorem black_triangle (i : I) (hi : letter i = .black) :
    let X := stripDartMap s letter W B i₀
    X.face (whiteDart s letter W B i) = blackBase s letter W B i hi ∧
    X.face (blackBase s letter W B i hi) = blackDart s letter W B (s i) ∧
    X.face (blackDart s letter W B (s i)) = whiteDart s letter W B i := by
  let j : blackCuts letter := ⟨i, hi⟩
  have hn : s i ∉ whiteCuts s letter := by simp [whiteCuts, hi]
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg Sum.inr (B.marked j)
  · exact congrArg Sum.inr (B.afterBase j)
  · exact congrArg Sum.inl ((W.unmarked (s i) hn).trans (congrArg Sum.inr (s.symm_apply_apply i)))

theorem interface_step (hblack : ∀ j : blackCuts letter, B.κ (B.edge (B.base j)) = .black)
    (i : I) :
    let X := stripDartMap s letter W B i₀
    X.interfaceLetter (whiteDart s letter W B i) = letter i ∧
    X.interfaceNext (whiteDart s letter W B i) = whiteDart s letter W B (s i) := by
  let X := stripDartMap s letter W B i₀
  change X.interfaceLetter _ = _ ∧ X.interfaceNext _ = _
  cases hi : letter i with
  | white =>
    have hf := (white_triangle s letter W B i₀ i hi).1
    have hl : X.interfaceLetter (whiteDart s letter W B i) = .white := by
      unfold DartMap.interfaceLetter
      rw [hf]
      rfl
    exact ⟨hl, by rw [DartMap.interfaceNext, hl, ite_eq_left rfl, hf]; rfl⟩
  | black =>
    obtain ⟨hf, hf', _⟩ := black_triangle s letter W B i₀ i hi
    have hl : X.interfaceLetter (whiteDart s letter W B i) = .black := by
      unfold DartMap.interfaceLetter
      rw [hf]
      exact hblack ⟨i, hi⟩
    exact ⟨hl, by rw [DartMap.interfaceNext, hl, ite_eq_right (by decide), hf, hf']; rfl⟩

end Strip

section Word

variable (w : List Colour)

abbrev wordTurn : Perm (Fin w.length) := finRotate _
abbrev wordLetter (i : Fin w.length) : Colour := w[i.val]

variable (W : StripSide (wordTurn w).symm (whiteCuts (wordTurn w) (wordLetter w)))
variable (B : StripSide (wordTurn w) (blackCuts (wordLetter w)))
variable (hn : 0 < w.length)

theorem word_iterate (hblack : ∀ j : blackCuts (wordLetter w), B.κ (B.edge (B.base j)) = .black)
    (k : ℕ) :
    let i₀ : Fin w.length := ⟨0, hn⟩
    let X := stripDartMap (wordTurn w) (wordLetter w) W B i₀
    X.interfaceNext^[k] (whiteDart (wordTurn w) (wordLetter w) W B i₀) =
      whiteDart (wordTurn w) (wordLetter w) W B ((wordTurn w : Fin w.length → Fin w.length)^[k] i₀) := by
  let i₀ : Fin w.length := ⟨0, hn⟩
  let X := stripDartMap (wordTurn w) (wordLetter w) W B i₀
  change X.interfaceNext^[k] _ = _
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (interface_step (wordTurn w) (wordLetter w) W B i₀ hblack _).2

theorem word_period (hblack : ∀ j : blackCuts (wordLetter w), B.κ (B.edge (B.base j)) = .black) :
    let i₀ : Fin w.length := ⟨0, hn⟩
    let X := stripDartMap (wordTurn w) (wordLetter w) W B i₀
    Function.minimalPeriod X.interfaceNext (whiteDart (wordTurn w) (wordLetter w) W B i₀) =
      w.length := by
  let i₀ : Fin w.length := ⟨0, hn⟩
  let X := stripDartMap (wordTurn w) (wordLetter w) W B i₀
  let d := whiteDart (wordTurn w) (wordLetter w) W B i₀
  change Function.minimalPeriod X.interfaceNext d = _
  have h (k : ℕ) : Function.IsPeriodicPt X.interfaceNext k d ↔ w.length ∣ k := by
    change X.interfaceNext^[k] d = d ↔ _
    rw [word_iterate w W B hn hblack k]
    change Sum.inl (Sum.inr (((wordTurn w : Fin w.length → Fin w.length)^[k]) i₀)) =
      Sum.inl (Sum.inr i₀) ↔ _
    rw [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, turn_iterate_val]
    change (0 + k) % w.length = 0 ↔ _
    rw [Nat.zero_add]
    exact Nat.dvd_iff_mod_eq_zero.symm
  apply Nat.dvd_antisymm
  · exact ((h w.length).mpr dvd_rfl).minimalPeriod_dvd
  · exact (h _).mp (Function.isPeriodicPt_minimalPeriod X.interfaceNext d)

theorem strip_necklaceWord
    (hblack : ∀ j : blackCuts (wordLetter w), B.κ (B.edge (B.base j)) = .black) :
    (stripDartMap (wordTurn w) (wordLetter w) W B ⟨0, hn⟩).necklaceWord = w := by
  let i₀ : Fin w.length := ⟨0, hn⟩
  let X := stripDartMap (wordTurn w) (wordLetter w) W B i₀
  let d := whiteDart (wordTurn w) (wordLetter w) W B i₀
  show X.necklaceWord = w
  have hr : X.root = some d := rfl
  rw [DartMap.necklaceWord, hr]
  change (List.range (Function.minimalPeriod X.interfaceNext d)).map
    (fun k => X.interfaceLetter (X.interfaceNext^[k] d)) = w
  have hp : Function.minimalPeriod X.interfaceNext d = w.length := word_period w W B hn hblack
  rw [hp]
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp only [List.getElem_map, List.getElem_range]
  have hit := word_iterate w W B hn hblack k
  change X.interfaceNext^[k] d = _ at hit
  rw [hit]
  have hl := (interface_step (wordTurn w) (wordLetter w) W B i₀ hblack
    (((wordTurn w : Fin w.length → Fin w.length)^[k]) i₀)).1
  change X.interfaceLetter _ = _
  rw [hl]
  have hi : ((wordTurn w : Fin w.length → Fin w.length)^[k]) i₀ = ⟨k, hk'⟩ := by
    apply Fin.ext
    rw [turn_iterate_val]
    change (0 + k) % w.length = k
    simpa using Nat.mod_eq_of_lt hk'
  rw [hi]

end Word

theorem count_marks (w : List Colour) (c : Colour) :
    Nat.card {i : Fin w.length // wordLetter w i = c} = w.count c := by
  induction w with
  | nil => simp
  | cons a w ih =>
    let e := (optionEquivSumPUnit.{0} (Fin w.length)).symm.trans (finSuccEquiv w.length).symm
    let P (i : Fin (w.length + 1)) := wordLetter (a :: w) i = c
    have hh : Nat.card {i // P i} =
        Nat.card {i : Fin w.length // P (e (Sum.inl i))} +
        Nat.card {i : PUnit // P (e (Sum.inr i))} := by
      rw [← Nat.card_sum]
      exact Nat.card_congr ((Equiv.subtypeEquiv e (fun _ => Iff.rfl)).symm.trans
        Equiv.subtypeSum)
    have htail : Nat.card {i : Fin w.length // P (e (Sum.inl i))} = w.count c := by
      rw [← ih]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => by
        simp [e, P, wordLetter]))
    have hhead : Nat.card {i : PUnit // P (e (Sum.inr i))} = if a = c then 1 else 0 := by
      by_cases h : a = c
      · rw [ite_eq_left h]
        simp [e, P, wordLetter, h]
      · rw [ite_eq_right h]
        simp [e, P, wordLetter, h]
    rw [show Nat.card {i : Fin (a :: w).length // wordLetter (a :: w) i = c} =
      Nat.card {i // P i} from rfl, hh, htail, hhead]
    by_cases h : a = c <;> simp [h]

/-- The last marked corner in the rotation before the interface root. -/
def previousCorner {I : Type} [Finite I] (p : Perm I) (S : Set I) (i₀ : I)
    (hp : ∀ i j, p.SameCycle i j) (hS : S.Nonempty) : S := by
  refine ⟨firstReturn p.symm S i₀, ?_⟩
  obtain ⟨j, hj⟩ := hS
  have he : ∃ k : ℕ, (⇑p.symm)^[k + 1] i₀ ∈ S := by
    obtain ⟨k, hk⟩ := exists_future p.symm (fun i j => (hp i j).inv) i₀ j
    exact ⟨k, hk ▸ hj⟩
  obtain ⟨k, _, hk, _, hk'⟩ := firstReturn_spec he
  rw [hk']
  exact hk

section StripProperties

variable {I : Type} [Finite I] (s : Perm I) (letter : I → Colour)
variable (W : StripSide s.symm (whiteCuts s letter)) (B : StripSide s (blackCuts letter))
variable (i₀ : I)

omit [Finite I] in
theorem strip_nice : (stripDartMap s letter W B i₀).IsNice :=
  ⟨whiteDart s letter W B i₀, rfl, Set.mem_univ _, rfl, rfl⟩

omit [Finite I] in
theorem strip_vertexColour
    (hw : ∀ d : W.D ⊕ I, Sum.elim W.κ (fun _ => Colour.white) (W.vertex d) =
      Sum.elim W.κ (fun _ => Colour.white) d)
    (hb : ∀ d : B.D ⊕ I, Sum.elim B.κ (fun _ => Colour.black) (B.vertex d) =
      Sum.elim B.κ (fun _ => Colour.black) d) :
    (stripDartMap s letter W B i₀).IsVertexColouring := by
  rintro (d | d) _
  · have eq (z : W.D ⊕ I) : stripColour s letter W B (Sum.inl z) =
        Sum.elim W.κ (fun _ => Colour.white) z := by cases z <;> rfl
    change stripColour s letter W B (Sum.inl (W.vertex d)) = stripColour s letter W B (Sum.inl d)
    rw [eq, eq]
    exact hw d
  · have eq (z : B.D ⊕ I) : stripColour s letter W B (Sum.inr z) =
        Sum.elim B.κ (fun _ => Colour.black) z := by cases z <;> rfl
    change stripColour s letter W B (Sum.inr (B.vertex d)) = stripColour s letter W B (Sum.inr d)
    rw [eq, eq]
    exact hb d

/-- Connectivity of the strip uses only cyclic order and the fact that the
interface runs meet the connected hull on each nonempty side. -/
theorem strip_closed
    (hs : ∀ i j, s.SameCycle i j)
    (hw : ∀ C : W.D ⊕ I → Prop,
      (∀ d, C (Sum.inl d) → C (Sum.inl (W.edge d))) →
      (∀ d, C d → C (W.vertex d)) → (∀ i, C (Sum.inr i)) → ∀ d, C (Sum.inl d))
    (hb : ∀ C : B.D ⊕ I → Prop,
      (∀ d, C (Sum.inl d) → C (Sum.inl (B.edge d))) →
      (∀ d, C d → C (B.vertex d)) → (∀ i, C (Sum.inr i)) → ∀ d, C (Sum.inl d)) :
    ∀ C, Peeling.Closed (stripMap s letter W B i₀).edge (stripMap s letter W B i₀).vertex C →
      C (whiteDart s letter W B i₀) → ∀ d, C d := by
  let M := stripMap s letter W B i₀
  let wd := whiteDart s letter W B
  let bd := blackDart s letter W B
  have hall (C : StripDart s letter W B → Prop) (hC : Peeling.Closed M.edge M.vertex C)
      (h0 : C (wd i₀)) (d : StripDart s letter W B) : C d := by
    have hcface : ∀ e, C e → C (M.face e) := fun e he =>
      (hC _ (hC _ he).1).2
    have hstep (i : I) (hi : C (wd i)) : C (wd (s i)) := by
      have hfi := hcface _ hi
      change C ((stripDartMap s letter W B i₀).face (wd i)) at hfi
      cases hl : letter i with
      | white =>
        rw [(white_triangle s letter W B i₀ i hl).1] at hfi
        exact (hC _ hfi).1
      | black =>
        rw [(black_triangle s letter W B i₀ i hl).1] at hfi
        have hfb := hcface _ hfi
        change C ((stripDartMap s letter W B i₀).face (blackBase s letter W B i hl)) at hfb
        rw [(black_triangle s letter W B i₀ i hl).2.1] at hfb
        exact (hC _ hfb).1
    have hwhite (i : I) : C (wd i) := closed_sameCycle hstep h0 (hs i₀ i)
    have hblack (i : I) : C (bd i) := (hC _ (hwhite i)).1
    rcases d with (d | i) | (d | i)
    · exact hw (C ∘ Sum.inl) (fun d hd => (hC (Sum.inl (Sum.inl d)) hd).1)
        (fun d hd => (hC (Sum.inl d) hd).2) hwhite d
    · exact hwhite i
    · exact hb (C ∘ Sum.inr) (fun d hd => (hC (Sum.inr (Sum.inl d)) hd).1)
        (fun d hd => (hC (Sum.inr d) hd).2) hblack d
    · exact hblack i
  exact hall
end StripProperties

theorem count_whiteCuts (w : List Colour) :
    Nat.card (whiteCuts (wordTurn w) (wordLetter w)) = w.count .white := by
  have e : whiteCuts (wordTurn w) (wordLetter w) ≃ {i : Fin w.length // wordLetter w i = .white} :=
    Equiv.subtypeEquiv (wordTurn w).symm (fun _ => Iff.rfl)
  exact (Nat.card_congr e).trans (count_marks w .white)

theorem count_blackCuts (w : List Colour) :
    Nat.card (blackCuts (wordLetter w)) = w.count .black :=
  count_marks w .black


namespace Attachment

variable {D I : Type} [Finite I] {M : AMap D} {p : Perm I} {S : Set I}
variable (A : Attachment M p S)

theorem colours (κ : D → Colour) (c : Colour) (hκ : ∀ d, κ (M.vertex d) = κ d)
    (hboundary : ∀ d, M.IsExt d → κ d = c) (d : D ⊕ I) :
    Sum.elim κ (fun _ => c) (A.attach d) = Sum.elim κ (fun _ => c) d := by
  cases d with
  | inl d =>
    by_cases hd : M.IsExt (M.vertex d)
    · rw [A.attach_boundary _ hd, Sum.elim_inr, Sum.elim_inl, ← hκ d]
      exact (hboundary _ hd).symm
    · rw [A.attach_inside _ hd]
      exact hκ d
  | inr i =>
    by_cases hi : i ∈ S
    · rw [A.attach_marked ⟨i, hi⟩]
      exact hboundary _ (A.base ⟨i, hi⟩).2
    · rw [A.attach_unmarked _ hi]
      rfl

end Attachment

theorem triangle_period {D : Type} {f : D → D} {a b c : D} (hab : f a = b)
    (hbc : f b = c) (hca : f c = a) (hne : a ≠ b) : Function.minimalPeriod f a = 3 := by
  have hp : Function.IsPeriodicPt f 3 a := by
    change f (f (f a)) = a
    rwa [hab, hbc]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp.minimalPeriod_dvd with h | h
  · have hf := Function.isPeriodicPt_minimalPeriod f a
    rw [h] at hf
    exact (hne (hf.eq.symm.trans hab)).elim
  · exact h

/-- Local rotation and triangle conditions carried by a side of the strip. -/
structure SideLaws {I : Type} {p : Perm I} {S : Set I}
    (T : StripSide p S) (c : Colour) : Prop where
  edge_involutive : Function.Involutive T.edge
  edge_fixedPointFree : ∀ d, T.edge d ≠ d
  periodic : ∀ d, ∃ n : ℕ, 0 < n ∧ Function.IsPeriodicPt T.vertex n d
  closedHull : ∀ C : T.D ⊕ I → Prop,
    (∀ d, C (Sum.inl d) → C (Sum.inl (T.edge d))) →
    (∀ d, C d → C (T.vertex d)) → (∀ i, C (Sum.inr i)) → ∀ d, C (Sum.inl d)
  colours : ∀ d : T.D ⊕ I, Sum.elim T.κ (fun _ => c) (T.vertex d) = Sum.elim T.κ (fun _ => c) d
  baseColour : ∀ i : S, T.κ (T.edge (T.base i)) = c
  innerTriangle : ∀ d, (∀ i : S, T.base i ≠ d) →
    ∃ e f : T.D, T.vertex (Sum.inl (T.edge d)) = Sum.inl e ∧
      T.vertex (Sum.inl (T.edge e)) = Sum.inl f ∧
      T.vertex (Sum.inl (T.edge f)) = Sum.inl d ∧ d ≠ e

private theorem sideLaws_ofAttachment {D I : Type} [Finite I]
    {M : AMap D} {p : Perm I} {S : Set I} (A : Attachment M p S)
    (κ : D → Colour) (c : Colour) (hedge : Function.Involutive M.edge)
    (hne : ∀ d, M.edge d ≠ d)
    (hv : ∀ d, ∃ n : ℕ, 0 < n ∧ Function.IsPeriodicPt M.vertex n d)
    (hconn : ∀ C : D → Prop, Peeling.Closed M.edge M.vertex C → C M.root → ∀ d, C d)
    (hT : ∀ d, ¬ M.IsExt d → Function.minimalPeriod M.face d = 3)
    (hp : ∀ i j, p.SameCycle i j)
    (hc : ∀ d, κ (M.vertex d) = κ d) (hb : ∀ d, M.IsExt d → κ d = c) :
    SideLaws (StripSide.ofAttachment A κ) c := by
  refine ⟨hedge, hne, A.periodic hp hv, A.closedHull hedge hconn, A.colours κ c hc hb, ?_, ?_⟩
  · intro j
    change κ (M.edge (A.base j)) = c
    rw [← hc, ← M.face_apply]
    exact hb _ ((M.isExt_face_iff _).mpr (A.base j).2)
  · intro d hd
    change ∀ i : S, (A.base i : D) ≠ d at hd
    have hne : ¬ M.IsExt d := fun he =>
      hd (A.base.symm ⟨d, he⟩) (congrArg Subtype.val (A.base.apply_symm_apply ⟨d, he⟩))
    have hperiod := hT d hne
    have hcycle := Function.isPeriodicPt_minimalPeriod M.face d
    rw [hperiod] at hcycle
    change M.face (M.face (M.face d)) = d at hcycle
    have heq : d ≠ M.face d := by
      intro heq
      have h := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr heq.symm
      exact (by decide : (3 : ℕ) ≠ 1) (hperiod.symm.trans h)
    have h₁ : ¬ M.IsExt (M.face d) := fun h => hne ((M.isExt_face_iff d).mp h)
    have h₂ : ¬ M.IsExt (M.face (M.face d)) := fun h =>
      h₁ ((M.isExt_face_iff (M.face d)).mp h)
    refine ⟨M.face d, M.face (M.face d), A.attach_inside _ h₁,
      A.attach_inside _ h₂, ?_, heq⟩
    change A.attach (Sum.inl (M.edge (M.face (M.face d)))) = Sum.inl d
    have hn' : ¬ M.IsExt (M.face (M.face (M.face d))) := by rwa [hcycle]
    exact (A.attach_inside _ hn').trans (congrArg Sum.inl hcycle)

private theorem sideLaws_ofVertex {I : Type} [Finite I] (p : Perm I) (S : Set I)
    (hS : ∀ i, i ∉ S) (c : Colour) : SideLaws (StripSide.ofVertex p S hS) c := by
  refine ⟨fun d => d.elim, fun d => d.elim, ?_, fun _ _ _ _ d => d.elim, ?_,
    fun i => (hS i i.2).elim, fun d => d.elim⟩
  · rintro (d | i)
    · exact d.elim
    · obtain ⟨k, hk⟩ := exists_iterate_succ_mem p (S := {i}) (Set.mem_singleton i)
      have hiter (n : ℕ) :
          (⇑(StripSide.ofVertex p S hS).vertex)^[n] (Sum.inr i) = Sum.inr ((⇑p)^[n] i) := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          rfl
      exact ⟨k + 1, Nat.succ_pos _, (hiter (k + 1)).trans (congrArg Sum.inr hk)⟩
  · rintro (d | i)
    · exact d.elim
    · rfl

section Valid

variable {I : Type} [Finite I] (s : Perm I) (letter : I → Colour)
variable (W : StripSide s.symm (whiteCuts s letter)) (B : StripSide s (blackCuts letter))
variable (i₀ : I)

omit [Finite I] in
theorem strip_face_periods (hW : SideLaws W .white) (hB : SideLaws B .black) :
    ∀ d, Function.minimalPeriod (stripMap s letter W B i₀).face d = 3 := by
  let X := stripDartMap s letter W B i₀
  let wd := whiteDart s letter W B
  let bd := blackDart s letter W B
  have hw (i : I) (hi : letter i = .white) :
      Function.minimalPeriod X.face (wd i) = 3 ∧
      Function.minimalPeriod X.face (bd (s i)) = 3 ∧
      Function.minimalPeriod X.face (whiteBase s letter W B i hi) = 3 := by
    obtain ⟨h₁, h₂, h₃⟩ := white_triangle s letter W B i₀ i hi
    exact ⟨triangle_period h₁ h₂ h₃ (by simp [wd, whiteDart, blackDart]),
      triangle_period h₂ h₃ h₁ (by simp [bd, blackDart, whiteBase]),
      triangle_period h₃ h₁ h₂ (by simp [whiteDart, whiteBase])⟩
  have hb (i : I) (hi : letter i = .black) :
      Function.minimalPeriod X.face (wd i) = 3 ∧
      Function.minimalPeriod X.face (bd (s i)) = 3 ∧
      Function.minimalPeriod X.face (blackBase s letter W B i hi) = 3 := by
    obtain ⟨h₁, h₂, h₃⟩ := black_triangle s letter W B i₀ i hi
    exact ⟨triangle_period h₁ h₂ h₃ (by simp [wd, whiteDart, blackBase]),
      triangle_period h₃ h₁ h₂ (by simp [bd, whiteDart, blackDart]),
      triangle_period h₂ h₃ h₁ (by simp [blackDart, blackBase])⟩
  intro d
  change Function.minimalPeriod X.face d = 3
  rcases d with (d | i) | (d | i)
  · by_cases he : ∃ t : whiteCuts s letter, W.base t = d
    · obtain ⟨t, rfl⟩ := he
      let i := s.symm t.val
      have hi : letter i = .white := t.2
      have hbase : whiteBase s letter W B i hi = Sum.inl (Sum.inl (W.base t)) := by
        unfold whiteBase
        have h : (⟨s i, by simpa [whiteCuts] using hi⟩ : whiteCuts s letter) = t :=
          Subtype.ext (s.apply_symm_apply t.val)
        rw [h]
      rw [← hbase]
      exact (hw i hi).2.2
    · obtain ⟨e, f, hd, he, hf, hne⟩ := hW.innerTriangle d (fun i h => he ⟨i, h⟩)
      exact triangle_period (congrArg Sum.inl hd) (congrArg Sum.inl he) (congrArg Sum.inl hf)
        (fun h => hne (Sum.inl.inj (Sum.inl.inj h)))
  · cases h : letter i with
    | white => exact (hw i h).1
    | black => exact (hb i h).1
  · by_cases he : ∃ t : blackCuts letter, B.base t = d
    · obtain ⟨t, rfl⟩ := he
      exact (hb t t.2).2.2
    · obtain ⟨e, f, hd, he, hf, hne⟩ := hB.innerTriangle d (fun i h => he ⟨i, h⟩)
      exact triangle_period (congrArg Sum.inr hd) (congrArg Sum.inr he) (congrArg Sum.inr hf)
        (fun h => hne (Sum.inl.inj (Sum.inr.inj h)))
  · let j := s.symm i
    have hj : s j = i := s.apply_symm_apply i
    change Function.minimalPeriod X.face (bd i) = _
    rw [← hj]
    cases h : letter j with
    | white => exact (hw j h).2.1
    | black => exact (hb j h).2.1


theorem strip_wellFormed (hs : ∀ i j, s.SameCycle i j)
    (hW : SideLaws W .white) (hB : SideLaws B .black) :
    (stripDartMap s letter W B i₀).IsWellFormed := by
  let X := stripDartMap s letter W B i₀
  refine ⟨fun _ _ => Set.mem_univ _, ?_, fun _ _ => Set.mem_univ _, ?_, ?_,
    fun _ _ => Set.mem_univ _, ?_⟩
  · exact fun d _ => strip_closed s letter W B i₀ hs hW.closedHull hB.closedHull
      (fun x => x ∈ ⋃ n, X.reach n) (by
        intro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact ⟨Set.mem_iUnion.mpr ⟨n + 1, Or.inr
          ⟨Set.mem_univ _, x, hn, 0, rfl⟩⟩, Set.mem_iUnion.mpr ⟨n, by
          induction n with
          | zero =>
            obtain ⟨_, a, ha, k, hk⟩ := hn
            exact ⟨Set.mem_univ _, a, ha, k + 1, by rw [Function.iterate_succ_apply', hk]; rfl⟩
          | succ n ih =>
            rcases hn with hn | ⟨_, a, ha, k, hk⟩
            · exact Or.inl (ih hn)
            · exact Or.inr ⟨Set.mem_univ _, a, ha, k + 1,
                by rw [Function.iterate_succ_apply', hk]; rfl⟩⟩⟩)
      (Set.mem_iUnion.mpr ⟨0, Set.mem_univ _, _, rfl, 0, rfl⟩) d
  · rintro ((d | i) | (d | i)) _
    · exact congrArg (Sum.inl ∘ Sum.inl) (hW.edge_involutive d)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (hB.edge_involutive d)
    · rfl
  · rintro ((d | i) | (d | i)) _ h
    · exact hW.edge_fixedPointFree d (Sum.inl.inj (Sum.inl.inj h))
    · exact Sum.inr_ne_inl h
    · exact hB.edge_fixedPointFree d (Sum.inl.inj (Sum.inr.inj h))
    · exact Sum.inl_ne_inr h
  · have hleft (n : ℕ) (d : W.D ⊕ I) :
        X.vertex^[n] (Sum.inl d) = Sum.inl ((⇑W.vertex)^[n] d) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
    have hright (n : ℕ) (d : B.D ⊕ I) :
        X.vertex^[n] (Sum.inr d) = Sum.inr ((⇑B.vertex)^[n] d) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
    rintro (d | d) _
    · obtain ⟨n, hn, hf⟩ := hW.periodic d
      exact ⟨n, hn, (hleft n d).trans (congrArg Sum.inl hf)⟩
    · obtain ⟨n, hn, hf⟩ := hB.periodic d
      exact ⟨n, hn, (hright n d).trans (congrArg Sum.inr hf)⟩

end Valid

section HullDarts

open InterfaceCount HullShape

variable {w : List Colour} (hpos : 0 < w.length)
variable (W : StripSide (wordTurn w).symm (whiteCuts (wordTurn w) (wordLetter w)))
variable (B : StripSide (wordTurn w) (blackCuts (wordLetter w)))
variable (hB : SideLaws B .black)

local notation "s" => wordTurn w
local notation "L" => wordLetter w
local notation "i₀" => (Fin.mk 0 hpos : Fin w.length)
local notation "X" => stripDartMap s L W B i₀
local notation "ιw" => whiteDart s L W B
local notation "ιb" => blackDart s L W B

private abbrev stripIndex (k : ℕ) : Fin w.length := (⇑s)^[k] i₀

private abbrev stripCycle (k : ℕ) : StripDart s L W B := (X).interfaceNext^[k] (ιw i₀)

include hB in
private theorem stripCycle_eq (k : ℕ) : stripCycle hpos W B k = ιw (stripIndex hpos k) :=
  word_iterate w W B hpos hB.baseColour k

private theorem stripCycle_hits (i : Fin w.length) : ∃ k, stripIndex hpos k = i := by
  obtain ⟨k, hk⟩ := (turn_transitive i₀ i).exists_nat_pow_eq
  exact ⟨k, by simpa only [stripIndex, Equiv.Perm.coe_pow] using hk⟩

private def stripSide : StripDart s L W B → Colour
  | .inl _ => .white
  | .inr _ => .black

include hB in
private theorem strip_walk_side {d e : StripDart s L W B}
    (hw : Relation.ReflTransGen (walkStep X (gam (X).edge (stripCycle hpos W B))) d e) :
    stripSide (W := W) (B := B) e = stripSide (W := W) (B := B) d := by
  have hv (x : StripDart s L W B) : stripSide (W := W) (B := B) ((X).vertex x) = stripSide (W := W) (B := B) x := by
    cases x <;> rfl
  have hiter (n : ℕ) (x : StripDart s L W B) :
      stripSide (W := W) (B := B) ((X).vertex^[n] x) = stripSide (W := W) (B := B) x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hv, ih]
  induction hw with
  | refl => rfl
  | @tail x y _ hs ih =>
    obtain ⟨_, _, hs⟩ := hs
    rcases hs with ⟨hn, rfl⟩ | ⟨k, rfl⟩ | ⟨k, hk⟩
    · refine (show stripSide (W := W) (B := B) ((X).edge x) = stripSide (W := W) (B := B) x from ?_).trans ih
      rcases x with (d | i) | (d | i)
      · rfl
      · obtain ⟨k, hk⟩ := stripCycle_hits hpos i
        exact (hn ⟨k, Or.inl (by rw [stripCycle_eq hpos W B hB, hk]; rfl)⟩).elim
      · rfl
      · obtain ⟨k, hk⟩ := stripCycle_hits hpos i
        exact (hn ⟨k, Or.inr (by rw [stripCycle_eq hpos W B hB, hk]; rfl)⟩).elim
    · exact (hiter k x).trans ih
    · exact ((congrArg (stripSide (W := W) (B := B)) hk).symm.trans (hiter k y)).symm.trans ih

include hB in
private theorem strip_hull_subsets (ht : (X).IsColTri) :
    Set.range (Sum.inl ∘ Sum.inl : (W).D → StripDart s L W B) ⊆ (X).hullDarts .white (ιw i₀) ∧
    Set.range (Sum.inr ∘ Sum.inl : (B).D → StripDart s L W B) ⊆ (X).hullDarts .black (ιb i₀) := by
  have hn := strip_nice s L W B i₀
  have hp := word_period w W B hpos hB.baseColour
  have hc := isCycle_iterate ht hn (ρ := ιw i₀) rfl (hp.symm ▸ hpos)
  have hl (k : ℕ) : (X).interfaceLetter (stripCycle hpos W B k) = L (stripIndex hpos k) := by
    rw [stripCycle_eq hpos W B hB]
    exact (interface_step s L W B i₀ hB.baseColour _).1
  constructor
  · rintro _ ⟨d, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [Function.comp_apply]
    by_cases htri : Sum.inl (Sum.inl d) ∈ triSet X (stripCycle hpos W B)
    · obtain ⟨k, hk | hk | hk⟩ := htri
      · rw [stripCycle_eq hpos W B hB] at hk
        cases hk
      · rw [stripCycle_eq hpos W B hB] at hk
        cases hi : L (stripIndex hpos k) with
        | white => rw [(white_triangle s L W B i₀ _ hi).1] at hk; cases hk
        | black => rw [(black_triangle s L W B i₀ _ hi).1] at hk; cases hk
      · cases hi : L (stripIndex hpos k) with
        | white =>
          rw [hk]
          exact Or.inl (white_boundary_cluster ht (hc.mem k) (hc.white k)
            ((hl k).trans hi) (whiteCluster_cycle ht hc k))
        | black =>
          rw [stripCycle_eq hpos W B hB, (black_triangle s L W B i₀ _ hi).1,
            (black_triangle s L W B i₀ _ hi).2.1] at hk
          cases hk
    · right
      intro he
      have hw := (exterior_inv ht hc (gam_subset_triSet ht hc ⟨0, Or.inl rfl⟩)
        (hcross_white ht hc) he).resolve_left htri
      cases strip_walk_side hpos W B hB hw
  · rintro _ ⟨d, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [Function.comp_apply]
    by_cases htri : Sum.inr (Sum.inl d) ∈ triSet X (stripCycle hpos W B)
    · obtain ⟨k, hk | hk | hk⟩ := htri
      · rw [stripCycle_eq hpos W B hB] at hk
        cases hk
      · cases hi : L (stripIndex hpos k) with
        | white =>
          rw [stripCycle_eq hpos W B hB, (white_triangle s L W B i₀ _ hi).1] at hk
          cases hk
        | black =>
          rw [hk]
          exact Or.inl (black_boundary_cluster ht (hc.mem k) (hc.black k)
            ((hl k).trans hi) (blackCluster_cycle ht hc k))
      · rw [stripCycle_eq hpos W B hB] at hk
        cases hi : L (stripIndex hpos k) with
        | white =>
          rw [(white_triangle s L W B i₀ _ hi).1, (white_triangle s L W B i₀ _ hi).2.1] at hk
          cases hk
        | black =>
          rw [(black_triangle s L W B i₀ _ hi).1, (black_triangle s L W B i₀ _ hi).2.1] at hk
          cases hk
    · right
      intro he
      have hw := (exterior_inv ht hc (gam_subset_triSet ht hc ⟨0, Or.inr rfl⟩)
        (hcross_black ht hc) he).resolve_left htri
      cases strip_walk_side hpos W B hB hw

include hB in
private theorem strip_hull_darts (ht : (X).IsColTri) :
    (X).hullDarts .white (ιw i₀) = Set.range (Sum.inl ∘ Sum.inl : (W).D → _) ∧
    (X).hullDarts .black (ιb i₀) = Set.range (Sum.inr ∘ Sum.inl : (B).D → _) := by
  have hn := strip_nice s L W B i₀
  have hp := word_period w W B hpos hB.baseColour
  have hc := isCycle_iterate ht hn (ρ := ιw i₀) rfl (hp.symm ▸ hpos)
  have hd := (X).hullDarts_disjoint ht hn (ρ := ιw i₀) rfl hc.pos
  obtain ⟨hw, hb⟩ := strip_hull_subsets hpos W B hB ht
  have hW (k : ℕ) : stripCycle hpos W B k ∉ (X).hullDarts .white (ιw i₀) := by
    rintro ⟨_, hcl | he⟩
    · have hcol := deco_of_inCluster ht (hc.white 0) hcl.2
      rw [hc.black k] at hcol
      cases hcol
    · exact he (whiteExterior_cycle ht hc k)
  have hblack (k : ℕ) : (X).edge (stripCycle hpos W B k) ∉ (X).hullDarts .black (ιb i₀) := by
    rintro ⟨_, hcl | he⟩
    · have hcol := deco_of_inCluster ht (hc.black 0) hcl.2
      rw [ht.1.edge_edge _ (hc.mem k), hc.white k] at hcol
      cases hcol
    · exact he (blackExterior_cycle ht hc k)
  have hwi (i : Fin w.length) : ιw i ∉ (X).hullDarts .white (ιw i₀) := by
    obtain ⟨k, hk⟩ := stripCycle_hits hpos i
    simpa only [stripCycle_eq hpos W B hB, hk] using hW k
  have hbi (i : Fin w.length) : ιb i ∉ (X).hullDarts .black (ιb i₀) := by
    obtain ⟨k, hk⟩ := stripCycle_hits hpos i
    have hh := hblack k
    rw [stripCycle_eq hpos W B hB, hk] at hh
    exact hh
  constructor
  · refine Set.Subset.antisymm ?_ hw
    rintro ((d | i) | (d | i)) hx
    · exact ⟨d, rfl⟩
    · exact (hwi i hx).elim
    · exact (Set.disjoint_left.mp hd hx (hb ⟨d, rfl⟩)).elim
    · exact (hwi i (hullDarts_edge ht.1 hx)).elim
  · refine Set.Subset.antisymm ?_ hb
    rintro ((d | i) | (d | i)) hx
    · exact (Set.disjoint_left.mp hd (hw ⟨d, rfl⟩) hx).elim
    · exact (hbi i (hullDarts_edge ht.1 hx)).elim
    · exact ⟨d, rfl⟩
    · exact (hbi i hx).elim

end HullDarts

private theorem hullRoot_eq_of_backwards {D : Type} {X : DartMap D Colour}
    {p : Equiv.Perm D} (hp : X.vertex = p) {c : Colour} {t d : D} {k : ℕ} (hk : 0 < k)
    (hperiod : 0 < Function.minimalPeriod (⇑p) t)
    (hd : (⇑p.symm)^[k] t = d) (hm : d ∈ X.hullDarts c t)
    (hmin : ∀ j < k, (⇑p.symm)^[j] t ∉ X.hullDarts c t) :
    X.hullRoot c t = some d := by
  classical
  let N := Function.minimalPeriod (⇑p) t
  have hf : (⇑p)^[N] t = t := Function.iterate_minimalPeriod
  have hl := (show Function.LeftInverse (⇑p.symm) (⇑p) from p.symm_apply_apply)
  have hb : (⇑p.symm)^[N] t = t := by
    conv_lhs => rw [← hf]
    exact hl.iterate N t
  have hkN : k < N := by
    by_contra! hle
    have hred : (⇑p.symm)^[k - N] t = d := by
      rw [← hb, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hd]
    exact hmin _ (Nat.sub_lt hk hperiod) (hred.symm ▸ hm)
  have hback (j : ℕ) (hj : j ≤ N) : (⇑p)^[j] t = (⇑p.symm)^[N - j] t := by
    calc
      (⇑p)^[j] t = (⇑p.symm)^[N - j] ((⇑p)^[N - j] ((⇑p)^[j] t)) :=
        (hl.iterate _ _).symm
      _ = (⇑p.symm)^[N - j] t := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, hf]
  have he : (⇑p)^[N - k] t = d := by
    rw [hback _ (Nat.sub_le _ _), show N - (N - k) = k by omega, hd]
  have hgreatest : Nat.findGreatest (fun j => X.vertex^[j] t ∈ X.hullDarts c t)
      (Function.minimalPeriod X.vertex t - 1) = N - k := by
    rw [hp]
    apply Nat.findGreatest_eq_iff.mpr
    change N - k ≤ N - 1 ∧ _ ∧ _
    refine ⟨by omega, fun _ => he.symm ▸ hm, ?_⟩
    intro j hj hjN
    rw [hback j (by omega)]
    exact hmin _ (by omega)
  unfold DartMap.hullRoot
  dsimp only
  rw [hgreatest, hp, he, ite_eq_left hm]


open InterfaceCount HullShape

section Corners

variable {E I : Type} [Finite I] {p : Equiv.Perm I} {S : Set I}
variable {X : DartMap E Colour} {P : Equiv.Perm E} {c : Colour} {u : I → E} {i₀ : I}

/-- The rotation at the corners of one side of the interface in the original map. -/
private structure SideCorners (X : DartMap E Colour) (P : Equiv.Perm E) (p : Equiv.Perm I)
    (S : Set I) (c : Colour) (u : I → E) (i₀ : I) where
  base : S → E
  base_mem : ∀ i, base i ∈ X.hullDarts c (u i₀)
  interface_out : ∀ i, u i ∉ X.hullDarts c (u i₀)
  marked : ∀ i : S, P (u i) = base i
  unmarked : ∀ i ∉ S, P (u i) = u (p i)
  afterBase : ∀ i : S, P (X.edge (base i)) = u (p i)

omit [Finite I] in
private theorem corner_backwards (C : SideCorners X P p S c u i₀) (j : ℕ)
    (hj : ∀ k, 0 < k → k ≤ j → (⇑p.symm)^[k] i₀ ∉ S) :
    (⇑P.symm)^[j] (u i₀) = u ((⇑p.symm)^[j] i₀) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (fun k hk hkj => hj k hk (by omega))]
    apply P.injective
    rw [P.apply_symm_apply, C.unmarked ((⇑p.symm)^[j + 1] i₀) (hj (j + 1) (by omega) le_rfl),
      Function.iterate_succ_apply', p.apply_symm_apply]

private theorem corner_root (C : SideCorners X P p S c u i₀) (hP : X.vertex = P) (hX : X.IsWellFormed)
    (hr : u i₀ ∈ X.darts) (hp : ∀ i j, p.SameCycle i j) (hn : S.Nonempty) :
    X.hullRoot c (u i₀) = some (X.edge (C.base (previousCorner p S i₀ hp hn))) := by
  have hnonempty := hn
  obtain ⟨i, hi⟩ := hnonempty
  obtain ⟨k, hk⟩ := exists_future p.symm (fun i j => (hp i j).inv) i₀ i
  obtain ⟨j, hj, hjS, hmin, hret⟩ := firstReturn_spec ⟨k, hk ▸ hi⟩
  have he : previousCorner p S i₀ hp hn = ⟨_, hjS⟩ := Subtype.ext hret
  have hback : (⇑P.symm)^[j] (u i₀) = X.edge (C.base ⟨_, hjS⟩) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Function.iterate_succ_apply', corner_backwards C j (fun k hk hle => hmin k hk (by omega))]
    apply P.injective
    rw [P.apply_symm_apply, C.afterBase ⟨_, hjS⟩]
    apply congrArg u
    change _ = p ((⇑p.symm)^[j + 1] i₀)
    rw [Function.iterate_succ_apply', p.apply_symm_apply]
  obtain ⟨n, hn', hper⟩ := hX.vertex_periodic _ hr
  rw [hP] at hper
  rw [he]
  refine hullRoot_eq_of_backwards hP hj (Function.IsPeriodicPt.minimalPeriod_pos hn' hper)
    hback (hullDarts_edge hX (C.base_mem _)) ?_
  intro k hk
  rw [corner_backwards C k (fun l hl hle => hmin l hl (by omega))]
  exact C.interface_out _

end Corners


section Models

open PercolationLooptrees.DartMap

private def model {D : Type} (M : AMap D) (κ : D → Colour) : DartMap D Colour :=
  ⟨Set.univ, M.edge, M.vertex, κ, some M.root⟩

private def edgeOnDarts {D : Type} {H : DartMap D Colour} (hH : H.IsWellFormed) : Perm H.darts where
  toFun d := ⟨H.edge d, hH.edge_mem d d.2⟩
  invFun d := ⟨H.edge d, hH.edge_mem d d.2⟩
  left_inv d := Subtype.ext (hH.edge_edge d d.2)
  right_inv d := Subtype.ext (hH.edge_edge d d.2)

private def vertexOnDarts {D : Type} {H : DartMap D Colour} (hH : H.IsWellFormed) : Perm H.darts := by
  refine Equiv.ofBijective (fun d => ⟨H.vertex d, hH.vertex_mem d d.2⟩) ?_
  constructor
  · intro a b hab
    obtain ⟨m, hm, ha⟩ := hH.vertex_periodic a a.2
    obtain ⟨n, hn, hb⟩ := hH.vertex_periodic b b.2
    exact Subtype.ext (Function.IsPeriodicPt.eq_of_apply_eq ha hb hm hn (congrArg Subtype.val hab))
  · intro d
    obtain ⟨k, hk, hfix⟩ := hH.vertex_periodic d d.2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hmem : H.vertex^[j] d ∈ H.darts :=
      (show Set.MapsTo H.vertex H.darts H.darts from hH.vertex_mem).iterate j d.2
    refine ⟨⟨H.vertex^[j] d, hmem⟩, Subtype.ext ?_⟩
    rwa [Function.iterate_succ_apply'] at hfix

private def hullModel {D : Type} {H : DartMap D Colour} (hH : H.IsWellFormed)
    {ρ : D} (hρ : H.root = some ρ) : AMap H.darts :=
  ⟨edgeOnDarts hH, vertexOnDarts hH, ⟨ρ, hH.root_mem ρ hρ⟩⟩

private theorem hullModel_iso {D : Type} {H : DartMap D Colour} (hH : H.IsWellFormed)
    {ρ : D} (hρ : H.root = some ρ) :
    (model (hullModel hH hρ) (H.deco ∘ Subtype.val)).IsIsomorphic H := by
  refine ⟨Subtype.val, ⟨fun d _ => d.2, Subtype.val_injective.injOn, ?_⟩, hρ.symm, ?_⟩
  · exact fun d hd => ⟨⟨d, hd⟩, Set.mem_univ _, rfl⟩
  · exact fun d _ => ⟨rfl, rfl, rfl⟩

private theorem hullModel_wellFormed {D : Type} {H : DartMap D Colour} (hH : H.IsWellFormed)
    {ρ : D} (hρ : H.root = some ρ) :
    (model (hullModel hH hρ) (H.deco ∘ Subtype.val)).IsWellFormed := by
  let M := hullModel hH hρ
  let T := model M (H.deco ∘ Subtype.val)
  refine ⟨fun _ _ => Set.mem_univ _, ?_, fun _ _ => Set.mem_univ _, ?_, ?_,
    fun _ _ => Set.mem_univ _, ?_⟩
  · intro d hd
    have hroot : T.root.map (Subtype.val : H.darts → D) = H.root := hρ.symm
    have hcomm : Function.Semiconj (Subtype.val : H.darts → D) T.vertex H.vertex := fun _ => rfl
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hH.darts_subset_reach d.2)
    exact Set.mem_iUnion.mpr ⟨n, reach_pullback Subtype.val_injective.injOn hroot
      (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
      (fun _ _ => rfl) (fun d _ => hcomm d) (fun x hx => ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩)
      n d hd hn⟩
  · exact fun d _ => Subtype.ext (hH.edge_edge d d.2)
  · exact fun d _ h => hH.edge_ne d d.2 (congrArg Subtype.val h)
  · intro d _
    obtain ⟨k, hk, hfix⟩ := hH.vertex_periodic d d.2
    have hv (x : H.darts) : (T.vertex x).val = H.vertex x := rfl
    exact ⟨k, hk, Subtype.ext ((iterate_semiconj hv k d).trans hfix)⟩

private theorem model_closed {D : Type} {M : AMap D} (κ : D → Colour)
    (hM : (model M κ).IsWellFormed) (C : D → Prop)
    (hc : Peeling.Closed M.edge M.vertex C) (hroot : C M.root) : ∀ d, C d := by
  have hv (d : D) (hd : C d) (k : ℕ) : C ((⇑M.vertex)^[k] d) := by
    induction k with
    | zero => exact hd
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hc _ ih).2
  have hr (n : ℕ) : ∀ d ∈ (model M κ).reach n, C d := by
    induction n with
    | zero =>
      rintro d ⟨_, a, ha, k, hk⟩
      change some M.root = some a at ha
      obtain rfl : M.root = a := Option.some.inj ha
      exact hk ▸ hv _ hroot k
    | succ n ih =>
      rintro d (hd | ⟨_, a, ha, k, hk⟩)
      · exact ih _ hd
      · exact hk ▸ hv _ (hc _ (ih _ ha)).1 k
  intro d
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hM.darts_subset_reach (Set.mem_univ d))
  exact hr n d hn

private theorem hullModel_period {D : Type} {H : DartMap D Colour} {ρ : D}
    (hH : H.IsWellFormed) (hρ : H.root = some ρ) (d : H.darts) :
    Function.minimalPeriod (hullModel hH hρ).face d = Function.minimalPeriod H.face d := by
  let M := hullModel hH hρ
  have hf : Function.Semiconj (Subtype.val : H.darts → D) M.face H.face := fun _ => rfl
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  change M.face^[k] d = d ↔ H.face^[k] d = d.val
  rw [← iterate_semiconj hf k d]
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

end Models

section Prepared

open PercolationLooptrees.DartMap

/-- A side of the strip together with the original rooted hull realization. -/
private inductive PreparedSide {I : Type} [Finite I] (p : Perm I) (S : Set I)
    (i₀ : I) (hp : ∀ i j, p.SameCycle i j) (c : Colour) (H : LocalMap Colour) : Type 1
  | vertex (hS : ∀ i, i ∉ S) (hH : H = LocalMap.vertexMap)
  | attached {D : Type} (M : AMap D) (κ : D → Colour) (hM : (model M κ).IsRealization H)
      (A : Attachment M p S) (hS : S.Nonempty)
      (hr : (A.base (previousCorner p S i₀ hp hS) : D) = M.edge M.root)
      (hlaw : SideLaws (StripSide.ofAttachment A κ) c)

variable {I : Type} [Finite I] {p : Perm I} {S : Set I} {i₀ : I}
  {hp : ∀ i j, p.SameCycle i j} {c : Colour} {H : LocalMap Colour}

private def PreparedSide.strip : PreparedSide p S i₀ hp c H → StripSide p S
  | .vertex hS _ => StripSide.ofVertex p S hS
  | .attached _ κ _ A _ _ _ => StripSide.ofAttachment A κ

private theorem PreparedSide.laws (T : PreparedSide p S i₀ hp c H) : SideLaws T.strip c := by
  cases T with
  | vertex hS _ => exact sideLaws_ofVertex p S hS c
  | attached _ _ _ _ _ _ h => exact h

private theorem exists_preparedSide {n : ℕ} (h : H.IsHullShaped c n) (hcard : Nat.card S = n) :
    Nonempty (PreparedSide p S i₀ hp c H) := by
  classical
  rcases h with ⟨hH, rfl⟩ | ⟨ρ, hρ, hn, hper, ht, hκ, hb⟩
  · exact ⟨.vertex (fun i hi => by
      let _ : Nonempty S := ⟨⟨i, hi⟩⟩
      exact Nat.card_pos.ne' hcard) hH⟩
  let hH := H.realize_isRealization
  let M := hullModel hH.1 hρ
  let κ : H.realize.darts → Colour := H.realize.deco ∘ Subtype.val
  have hw := hullModel_wellFormed hH.1 hρ
  let _ : Nonempty H.realize.darts := ⟨M.root⟩
  have hrw : (model M κ).IsRealization H := hH.of_isIsomorphic
    ((hullModel_iso hH.1 hρ).symm hw.isClosed) hw
  have hperiod : Function.minimalPeriod M.face (M.edge M.root) = n :=
    (hullModel_period hH.1 hρ _).trans hper
  have hS : S.Nonempty := by
    obtain ⟨j⟩ := (Nat.card_pos_iff.mp (hcard.symm ▸ hn)).1
    exact ⟨j, j.2⟩
  let i := previousCorner p S i₀ hp hS
  let A := attachmentOfCycle M p S i hp (hperiod.trans hcard.symm)
  refine ⟨.attached M κ hrw A hS (attachment_root _ _ _ _ _ _) ?_⟩
  have hface : Function.Semiconj (Subtype.val : H.realize.darts → ℕ) M.face H.realize.face :=
    fun _ => rfl
  have hext (d : H.realize.darts) :
      M.IsExt d ↔ H.realize.SameFace (H.realize.edge ρ) d.val := by
    rw [AMap.IsExt, sameCycle_iff_iterate M.face hn (hperiod ▸
      Function.isPeriodicPt_minimalPeriod M.face (M.edge M.root))]
    exact exists_congr fun k => by
      have hh := iterate_semiconj hface k (M.edge M.root)
      change ((⇑M.face)^[k] (M.edge M.root)).val =
        H.realize.face^[k] (H.realize.edge ρ) at hh
      rw [← hh]
      exact ⟨congrArg Subtype.val, Subtype.ext⟩
  refine sideLaws_ofAttachment A κ c (fun d => hw.edge_edge d (Set.mem_univ _))
    (fun d => hw.edge_ne d (Set.mem_univ _)) (fun d => hw.vertex_periodic d (Set.mem_univ _))
    (model_closed κ hw) ?_ hp (fun d => hκ d d.2) ?_
  · intro d hd
    exact (hullModel_period hH.1 hρ _).trans (ht d d.2 (fun h => hd ((hext d).mpr h)))
  · intro d hd
    obtain ⟨k, hk⟩ := (hext d).mp hd
    change H.realize.deco d.val = c
    rw [← hk]
    exact hb ρ hρ k

private theorem firstReturn_embed_periodic {D E : Type} {p : Perm D} {f : E → E}
    {g : D → E} (hg : Function.Injective g) (h : Function.Semiconj g p f)
    {S : Set D} {x : D} (hreturn : ∃ k : ℕ, (⇑p)^[k + 1] x ∈ S) :
    firstReturn f (g '' S) (g x) = g (firstReturn p S x) := by
  obtain ⟨k, hk, hS, hmin, hret⟩ := firstReturn_spec hreturn
  rw [hret, firstReturn_eq_iterate hk]
  · exact (iterate_semiconj h k x).symm
  · rw [← iterate_semiconj h k x]
    exact ⟨_, hS, rfl⟩
  · intro j hj hjk hmem
    rw [← iterate_semiconj h j x] at hmem
    obtain ⟨y, hy, he⟩ := hmem
    exact hmin j hj hjk (hg he ▸ hy)

private theorem PreparedSide.hull_eq (T : PreparedSide p S i₀ hp c H)
    {E : Type} {X : DartMap E Colour} {P : Perm E} (hP : X.vertex = P) (hX : X.IsWellFormed)
    {g : T.strip.D ⊕ I → E} (hg : Function.Injective g)
    (hv : Function.Semiconj g T.strip.vertex P)
    (he : ∀ d, X.edge (g (Sum.inl d)) = g (Sum.inl (T.strip.edge d)))
    (hκ : ∀ d, X.deco (g (Sum.inl d)) = T.strip.κ d)
    (hr : g (Sum.inr i₀) ∈ X.darts)
    (hd : X.hullDarts c (g (Sum.inr i₀)) = Set.range (g ∘ Sum.inl))
    (hR : (X.hullColouredAt c (g (Sum.inr i₀))).IsRealization
      (X.hullColouredAt c (g (Sum.inr i₀))).toLocal) :
    (X.hullColouredAt c (g (Sum.inr i₀))).toLocal = H := by
  cases T with
  | vertex hS hH =>
    have hEmpty : X.hullDarts c (g (Sum.inr i₀)) = ∅ := by
      rw [hd]
      exact Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨d, _⟩; exact d.elim)
    have hroot : X.hullRoot c (g (Sum.inr i₀)) = none := by
      cases h' : X.hullRoot c (g (Sum.inr i₀)) with
      | none => rfl
      | some x =>
        obtain ⟨_, _, _, hx, _⟩ := hullRoot_some h'
        rw [hEmpty] at hx
        exact hx.elim
    have hh : (X.hullColouredAt c (g (Sum.inr i₀))).IsRealization LocalMap.vertexMap := by
      refine ⟨hR.1, fun r => ⟨?_, ?_⟩⟩
      · change (if r = 0 then none else X.hullRoot c (g (Sum.inr i₀))) = none
        simp [hroot]
      · apply Set.eq_empty_iff_forall_notMem.mpr
        intro d hx
        have hmem : d ∈ X.hullDarts c (g (Sum.inr i₀)) := ((mem_ballDarts _ _ _).mp hx).1
        exact (hEmpty ▸ hmem : d ∈ (∅ : Set E)).elim
    exact hh.toLocal_eq.trans hH.symm
  | @attached D M κ hM A hS hroot hL =>
    change D ⊕ I → E at g
    change Function.Semiconj g A.attach P at hv
    change ∀ d : D, X.edge (g (Sum.inl d)) = g (Sum.inl (M.edge d)) at he
    change ∀ d : D, X.deco (g (Sum.inl d)) = κ d at hκ
    change X.hullDarts c (g (Sum.inr i₀)) = Set.range (g ∘ Sum.inl) at hd
    let C : SideCorners X P p S c (g ∘ Sum.inr) i₀ :=
      { base := fun j => g (Sum.inl (A.base j : D))
        base_mem := fun j => hd.symm ▸ Set.mem_range_self (A.base j : D)
        interface_out := by
          intro j
          change g (Sum.inr j) ∉ X.hullDarts c (g (Sum.inr i₀))
          rw [hd]
          rintro ⟨d, heq⟩
          cases hg heq
        marked := fun j => (hv _).symm.trans (congrArg g (A.attach_marked j))
        unmarked := fun j hj => (hv _).symm.trans (congrArg g (A.attach_unmarked j hj))
        afterBase := by
          intro j
          rw [he]
          exact (hv _).symm.trans (congrArg g (A.attach_base j)) }
    have hroot' := corner_root C hP hX hr hp hS
    change X.hullRoot c (g (Sum.inr i₀)) =
      some (X.edge (g (Sum.inl (A.base (previousCorner p S i₀ hp hS))))) at hroot'
    have hedge : M.edge (M.edge M.root) = M.root := hL.edge_involutive M.root
    rw [he, hroot, hedge] at hroot'
    have hIso : (model M κ).IsIsomorphic (X.hullColouredAt c (g (Sum.inr i₀))) := by
      refine ⟨g ∘ Sum.inl, ⟨?_, (hg.comp Sum.inl_injective).injOn, ?_⟩, hroot'.symm, ?_⟩
      · intro d _
        change (g ∘ Sum.inl) d ∈ X.hullDarts c (g (Sum.inr i₀))
        rw [hd]
        exact Set.mem_range_self d
      · intro d hh
        change d ∈ X.hullDarts c (g (Sum.inr i₀)) at hh
        rw [hd] at hh
        obtain ⟨x, hx⟩ := hh
        exact ⟨x, Set.mem_univ _, hx⟩
      · intro d _
        refine ⟨(he d).symm, ?_, hκ d⟩
        change g (Sum.inl (M.vertex d)) =
          firstReturn X.vertex (X.hullDarts c (g (Sum.inr i₀))) (g (Sum.inl d))
        obtain ⟨k, hk, hfix⟩ := (A.attach_return d).1
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have hret : ∃ k : ℕ, (⇑A.attach)^[k + 1] (Sum.inl d) ∈ Set.range (Sum.inl : D → D ⊕ I) :=
          ⟨j, by rw [show (⇑A.attach)^[j + 1] (Sum.inl d) = _ from hfix]
                 exact Set.mem_range_self (M.vertex d)⟩
        rw [hd, hP, Set.range_comp]
        exact ((firstReturn_embed_periodic hg hv hret).trans
          (congrArg g (A.attach_firstReturn d))).symm
    exact (hM.of_isIsomorphic hIso hR.1).toLocal_eq

end Prepared

section LocalGluing

open PercolationLooptrees.DartMap

private abbrev WhiteSide (w : List Colour) (hn : 0 < w.length) (H : LocalMap Colour) :=
  PreparedSide (wordTurn w).symm (whiteCuts (wordTurn w) (wordLetter w)) (Fin.mk 0 hn)
    (fun i j => (turn_transitive i j).inv) .white H

private abbrev BlackSide (w : List Colour) (hn : 0 < w.length) (H : LocalMap Colour) :=
  PreparedSide (wordTurn w) (blackCuts (wordLetter w)) (Fin.mk 0 hn)
    turn_transitive .black H

private abbrev glued {w : List Colour} {hn : 0 < w.length} {H K : LocalMap Colour}
    (W : WhiteSide w hn H) (B : BlackSide w hn K) :=
  stripDartMap (wordTurn w) (wordLetter w) W.strip B.strip (Fin.mk 0 hn)

private theorem local_gluing
    (hFS7 : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.root ≠ none → ∀ r : ℕ,
      ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate r = (X.ball r).classify)
    (hH2 : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.whiteHullColoured.IsRealization X.whiteHullColoured.toLocal ∧
        X.blackHullColoured.IsRealization X.blackHullColoured.toLocal)
    {w : List Colour} {hn : 0 < w.length} {H K : LocalMap Colour}
    (W : WhiteSide w hn H) (B : BlackSide w hn K)
    (hplanar : ∀ r, ∃ b, ((glued W B).ball r).IsIsoTo b) :
    ∃ M : LocalMap Colour, M.IsTriangulationLimit ∧ M.IsNice ∧
      M.whitePerimeter = (w.count .white : ℕ∞) ∧ M.blackPerimeter = (w.count .black : ℕ∞) ∧
      M.whiteHullColoured = H ∧ M.blackHullColoured = K ∧ M.necklaceWord = w := by
  let s := wordTurn w
  let L := wordLetter w
  let i₀ : Fin w.length := ⟨0, hn⟩
  let X := glued W B
  let wd := whiteDart s L W.strip B.strip
  have ht : X.IsColTri := ⟨strip_wellFormed s L W.strip B.strip i₀ turn_transitive W.laws B.laws,
    strip_vertexColour s L W.strip B.strip i₀ W.laws.colours B.laws.colours,
    fun d _ => strip_face_periods s L W.strip B.strip i₀ W.laws B.laws d, hplanar⟩
  have hnice : X.IsNice := strip_nice s L W.strip B.strip i₀
  have hroot : X.root = some (wd i₀) := rfl
  have hword : X.necklaceWord = w := strip_necklaceWord w W.strip B.strip hn B.laws.baseColour
  have hp := word_period w W.strip B.strip hn B.laws.baseColour
  obtain ⟨hwhite, hblack⟩ := X.necklaceWord_count ht hnice hroot (hp.symm ▸ hn)
  rw [hword] at hwhite hblack
  obtain ⟨hWR, hBR⟩ := hH2 ht hnice
  obtain ⟨hWdarts, hBdarts⟩ := strip_hull_darts hn W.strip B.strip B.laws ht
  have hW : X.whiteHullColoured.toLocal = H :=
    W.hull_eq (P := (stripMap s L W.strip B.strip i₀).vertex) rfl ht.1
      (g := Sum.inl) Sum.inl_injective (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (Set.mem_univ _) hWdarts hWR
  have hB : X.blackHullColoured.toLocal = K :=
    B.hull_eq (P := (stripMap s L W.strip B.strip i₀).vertex) rfl ht.1
      (g := Sum.inr) Sum.inr_injective (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (Set.mem_univ _) hBdarts hBR
  let M := X.toLocal
  have hXM : X.IsRealization M := isRealization_toLocal ht.1 hplanar
  have hIso := hXM.isIsomorphic_of M.realize_isRealization
  refine ⟨M, ?_, (hIso.isNice_iff ht.1).mp hnice, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [← hXM.ball_classify r]
    exact hFS7 ht (by rw [hroot]; exact Option.some_ne_none _) r
  · exact (hIso.whitePerimeter_eq ht.1).symm.trans hwhite.symm
  · exact (hIso.blackPerimeter_eq ht.1).symm.trans hblack.symm
  · exact ((hIso.whiteHullColoured ht.1).toLocal_eq hWR.1.isClosed).symm.trans hW
  · exact ((hIso.blackHullColoured ht.1).toLocal_eq hBR.1.isClosed).symm.trans hB
  · exact (hIso.necklaceWord_eq ht.1).symm.trans hword

end LocalGluing

section RestrictAttachment

variable {D E I : Type} [Finite I] {M : AMap D} {N : AMap E} {p : Perm I} {S : Set I}
  (A : Attachment M p S) (B : Attachment N p S) (g : E → D)

private def sideEmbedding (g : E → D) : E ⊕ I → D ⊕ I := Sum.map g id

omit [Finite I] in
private theorem sideEmbedding_injective {g : E → D} (hg : Function.Injective g) :
    Function.Injective (sideEmbedding (I := I) g) := by
  rintro (a | a) (b | b) hh
  · exact congrArg Sum.inl (hg (Sum.inl.inj hh))
  · cases hh
  · cases hh
  · exact congrArg Sum.inr (Sum.inr.inj hh)

private theorem Attachment.restrict_comm
    (hperiodic : ∀ d, ∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt M.vertex k d)
    (hbase : ∀ i : S, g (B.base i) = A.base i)
    (hpred : ∀ d, M.IsExt (M.vertex d) → d ∈ Set.range g)
    (hg : Function.Injective g)
    (hv : ∀ d, g (N.vertex d) = firstReturn M.vertex (Set.range g) (g d)) :
    ∀ x, firstReturn A.attach (Set.range (sideEmbedding g)) (sideEmbedding g x) =
      sideEmbedding g (B.attach x) := by
  have hins (i : I) : Sum.inr i ∈ Set.range (sideEmbedding g) := ⟨Sum.inr i, rfl⟩
  have hleft (d : D) : Sum.inl d ∈ Set.range (sideEmbedding (I := I) g) ↔ d ∈ Set.range g := by
    constructor
    · rintro ⟨x, hx⟩
      cases x with
      | inl x => exact ⟨x, Sum.inl.inj hx⟩
      | inr x => cases hx
    · rintro ⟨x, rfl⟩
      exact ⟨Sum.inl x, rfl⟩
  have hext (e : E) : N.IsExt e ↔ M.IsExt (g e) := by
    constructor
    · intro he
      let i := B.base.symm ⟨e, he⟩
      have hh : (B.base i).val = e := congrArg Subtype.val (B.base.apply_symm_apply ⟨e, he⟩)
      rw [← hh, hbase]
      exact (A.base i).2
    · intro he
      let i := A.base.symm ⟨g e, he⟩
      have hh : (A.base i).val = g e := congrArg Subtype.val (A.base.apply_symm_apply ⟨g e, he⟩)
      have hi := hg ((hbase i).trans hh)
      exact hi ▸ (B.base i).2
  have hone (x : E ⊕ I)
      (hx : A.attach (sideEmbedding g x) = sideEmbedding g (B.attach x)) :
      firstReturn A.attach (Set.range (sideEmbedding g)) (sideEmbedding g x) =
        sideEmbedding g (B.attach x) := by
    have hh : (⇑A.attach)^[1] (sideEmbedding g x) ∈ Set.range (sideEmbedding g) := by
      rw [Function.iterate_one, hx]
      exact Set.mem_range_self _
    rw [firstReturn_eq_iterate one_pos hh (fun j hj hj' => by omega), Function.iterate_one, hx]
  rintro (d | i)
  · obtain ⟨k, hk, hkeep, hmin, hret⟩ := firstReturn_spec (show
        ∃ j : ℕ, (⇑M.vertex)^[j + 1] (g d) ∈ Set.range g from by
          obtain ⟨n, hn, hfix⟩ := hperiodic (g d)
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          exact ⟨j, by rw [show (⇑M.vertex)^[j + 1] (g d) = g d from hfix]
                       exact Set.mem_range_self d⟩)
    have hvr : g (N.vertex d) = (⇑M.vertex)^[k] (g d) := (hv d).trans hret
    by_cases hcut : M.IsExt (M.vertex (g d))
    · have hkeep₁ : M.vertex (g d) ∈ Set.range g := by
        let a := A.base.symm ⟨M.vertex (g d), hcut⟩
        exact ⟨B.base a, (hbase a).trans
          (congrArg Subtype.val (A.base.apply_symm_apply ⟨M.vertex (g d), hcut⟩))⟩
      have hk₁ : k = 1 := by
        by_contra hne
        exact hmin 1 one_pos (by omega) (by rwa [Function.iterate_one])
      have hve : g (N.vertex d) = M.vertex (g d) := by simpa [hk₁] using hvr
      have hn : N.IsExt (N.vertex d) := (hext _).mpr (hve.symm ▸ hcut)
      apply hone
      change A.attach (Sum.inl (g d)) = sideEmbedding g (B.attach (Sum.inl d))
      rw [A.attach_boundary _ hcut, B.attach_boundary _ hn]
      have hbe : A.base.symm ⟨M.vertex (g d), hcut⟩ = B.base.symm ⟨N.vertex d, hn⟩ := by
        apply A.base.injective
        apply Subtype.ext
        rw [A.base.apply_symm_apply, ← hbase, B.base.apply_symm_apply]
        exact hve.symm
      change Sum.inr (p (A.corner ⟨M.vertex (g d), hcut⟩)) =
        Sum.inr (p (B.corner ⟨N.vertex d, hn⟩))
      simp only [Attachment.corner, Equiv.trans_apply, hbe]
    · have hrun (j : ℕ) (hj : j ≤ k) :
          (⇑A.attach)^[j] (Sum.inl (g d)) = Sum.inl ((⇑M.vertex)^[j] (g d)) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
          apply A.attach_inside
          cases j with
          | zero => exact hcut
          | succ j =>
            intro he
            exact hmin (j + 1) (by omega) (by omega) (hpred _ he)
      have hn : ¬ N.IsExt (N.vertex d) := by
        intro he
        have h := (hext _).mp he
        rw [hvr] at h
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [Function.iterate_succ_apply'] at h
        cases j with
        | zero => exact hcut h
        | succ j => exact hmin (j + 1) (by omega) (by omega) (hpred _ h)
      have hfin : (⇑A.attach)^[k] (Sum.inl (g d)) ∈ Set.range (sideEmbedding g) := by
        rw [hrun k le_rfl]
        exact (hleft _).mpr hkeep
      change firstReturn A.attach (Set.range (sideEmbedding g)) (Sum.inl (g d)) = _
      rw [firstReturn_eq_iterate hk hfin, hrun k le_rfl, B.attach_inside _ hn]
      · exact congrArg Sum.inl hvr.symm
      · intro j hj hjk
        rw [hrun j hjk.le, hleft]
        exact hmin j hj hjk
  · apply hone
    change A.attach (Sum.inr i) = sideEmbedding g (B.attach (Sum.inr i))
    by_cases hi : i ∈ S
    · rw [A.attach_marked ⟨i, hi⟩, B.attach_marked ⟨i, hi⟩]
      exact congrArg Sum.inl (hbase ⟨i, hi⟩).symm
    · rw [A.attach_unmarked i hi, B.attach_unmarked i hi]
      rfl

end RestrictAttachment

section FiniteEuler

open Classical
open scoped BigOperators

private theorem cycle_card_orbit_fibre {D : Type} (f : Perm D) (d : D) :
    Nat.card {e // Peeling.orb f e = Peeling.orb f d} = Nat.card {e // f.SameCycle d e} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩)

private theorem perm_periodic {D : Type} [Finite D] (f : Perm D) (d : D) :
    d ∈ Function.periodicPts f := by
  obtain ⟨k, hk⟩ := exists_iterate_succ_mem f (S := {d}) (Set.mem_singleton d)
  exact Function.mem_periodicPts.mpr ⟨k + 1, Nat.succ_pos k, hk⟩

private def faceWeight {D : Type} (f : Perm D) (d : D) : ℚ :=
  (Function.minimalPeriod f d : ℚ)⁻¹

private theorem faceWeight_sum {D : Type} [Fintype D] (f : Perm D) :
    ∑ d, faceWeight f d = (Nat.card (OrbitClass f) : ℚ) := by
  classical
  let _ := Fintype.ofFinite (OrbitClass f)
  let _ (o : OrbitClass f) := Fintype.ofFinite {d // Peeling.orb f d = o}
  let e := Equiv.sigmaFiberEquiv (Peeling.orb f)
  rw [← e.sum_comp (faceWeight f), Fintype.sum_sigma]
  have h (o : OrbitClass f) : ∑ d : {d // Peeling.orb f d = o}, faceWeight f d.val = 1 := by
    induction o using Quotient.inductionOn with
    | _ d =>
      have hsize : Fintype.card {e // Peeling.orb f e = Peeling.orb f d} =
          Function.minimalPeriod f d := by
        rw [← Nat.card_eq_fintype_card, cycle_card_orbit_fibre, ← cyclePeriod_card]
      have hweight (a : {e // Peeling.orb f e = Peeling.orb f d}) :
          faceWeight f a.val = faceWeight f d := by
        obtain ⟨k, hk⟩ := (Quotient.exact a.2).symm.exists_nat_pow_eq
        have hmin : Function.minimalPeriod f a.val = Function.minimalPeriod f d := by
          rw [← hk, Perm.coe_pow, Function.minimalPeriod_apply_iterate (perm_periodic f d)]
        rw [faceWeight, faceWeight, hmin]
      simp only [hweight, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hsize]
      unfold faceWeight
      have hn : 0 < Function.minimalPeriod f d :=
        Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos _) (exists_iterate_succ_mem f
          (S := {d}) (Set.mem_singleton d)).choose_spec
      exact mul_inv_cancel₀ (by exact_mod_cast hn.ne' :
        (Function.minimalPeriod f d : ℚ) ≠ 0)
  change ∑ x, ∑ y : {d // Peeling.orb f d = x}, faceWeight f y.val = _
  simp [h, Nat.card_eq_fintype_card]

private theorem faceWeight_external {D : Type} [Fintype D] (M : AMap D) :
    (let _ := Fintype.ofFinite {d // M.IsExt d}
     ∑ d : {d // M.IsExt d}, faceWeight M.face d.val) = 1 := by
  classical
  let F : Perm D := M.face
  let r := M.edge M.root
  let _ := Fintype.ofFinite {d // M.IsExt d}
  have hw (d : {d // M.IsExt d}) : faceWeight F d = faceWeight F r := by
    obtain ⟨k, hk⟩ := d.2.exists_nat_pow_eq
    have hh : Function.minimalPeriod F d.val = Function.minimalPeriod F r := by
      rw [← hk, Perm.coe_pow, Function.minimalPeriod_apply_iterate (perm_periodic F r)]
    rw [faceWeight, faceWeight, hh]
  have hc : Fintype.card {d // M.IsExt d} = Function.minimalPeriod F r := by
    rw [← Nat.card_eq_fintype_card, cyclePeriod_card F r]
    rfl
  change ∑ d : {d // M.IsExt d}, faceWeight F d.val = 1
  simp only [hw, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  unfold faceWeight
  have hn : 0 < Function.minimalPeriod F r :=
    Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos _) (exists_iterate_succ_mem F
      (S := {r}) (Set.mem_singleton r)).choose_spec
  exact mul_inv_cancel₀ (by exact_mod_cast hn.ne' : (Function.minimalPeriod F r : ℚ) ≠ 0)

/-- For the finite Euler calculation a side can have other nontriangular faces.
Those face cycles are retained by the gluing. -/
private structure FiniteSide {I : Type} {p : Perm I} {S : Set I} (T : StripSide p S) where
  oldFace : Perm T.D
  baseInj : Function.Injective T.base
  oldFaceInner : ∀ d, (∀ i : S, T.base i ≠ d) →
    (∀ i : S, T.base i ≠ oldFace d) ∧
      T.vertex (Sum.inl (T.edge d)) = Sum.inl (oldFace d)
  involutive : Function.Involutive T.edge
  noFixed : ∀ d, T.edge d ≠ d
  closedHull : ∀ C : T.D ⊕ I → Prop,
    (∀ d, C (Sum.inl d) → C (Sum.inl (T.edge d))) →
    (∀ d, C d → C (T.vertex d)) → (∀ i, C (Sum.inr i)) → ∀ d, C (Sum.inl d)
  euler [Finite T.D] :
    let _ := Fintype.ofFinite {d // ∀ i : S, T.base i ≠ d}
    2 * ((Nat.card (OrbitClass T.vertex) : ℚ) +
      ∑ d : {d // ∀ i : S, T.base i ≠ d}, faceWeight oldFace d.val) = (Nat.card T.D : ℚ) + 2

private theorem FiniteSide.weight_sum {I D : Type} [Fintype D] {S : Set I} (base : S → D)
    (hinj : Function.Injective base) (f : D → ℚ) :
    ∑ d, f d =
      (let _ := Fintype.ofFinite {d // ∀ i : S, base i ≠ d}
       ∑ d : {d // ∀ i : S, base i ≠ d}, f d.val) +
      (let _ : Finite S := Finite.of_injective base hinj
       let _ := Fintype.ofFinite S
       ∑ i : S, f (base i)) := by
  classical
  let e := Equiv.ofInjective base hinj
  let _ : Finite S := Finite.of_injective base hinj
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite {d // ∀ i : S, base i ≠ d}
  let es : S ⊕ {d // ∀ i : S, base i ≠ d} ≃ D := by
    refine (Equiv.sumCongr e (Equiv.subtypeEquivRight ?_)).trans (Equiv.sumCompl _)
    intro d
    exact ⟨fun h ⟨i, hi⟩ => h i hi, fun h i hi => h ⟨i, hi⟩⟩
  rw [← es.sum_comp f, Fintype.sum_sum_type, add_comm]
  rfl

private theorem FiniteSide.period_inner {D I : Type} {p : Perm I} {S : Set I}
    {T : StripSide p S} (L : FiniteSide T)
    {g : T.D → D} (hg : Function.Injective g) {f : Perm D}
    (h : ∀ d, (∀ i : S, T.base i ≠ d) → f (g d) = g (L.oldFace d))
    (d : T.D) (hd : ∀ i : S, T.base i ≠ d) :
    faceWeight f (g d) = faceWeight L.oldFace d := by
  have hi (k : ℕ) :
      (∀ i : S, T.base i ≠ (⇑L.oldFace)^[k] d) ∧
        (⇑f)^[k] (g d) = g ((⇑L.oldFace)^[k] d) := by
    induction k with
    | zero => exact ⟨hd, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
      exact ⟨(L.oldFaceInner _ ih.1).1, h _ ih.1⟩
  have hp : Function.minimalPeriod f (g d) = Function.minimalPeriod L.oldFace d := by
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    change (⇑f)^[k] (g d) = g d ↔ (⇑L.oldFace)^[k] d = d
    rw [(hi k).2]
    exact ⟨fun h => hg h, congrArg g⟩
  simp only [faceWeight, hp]

namespace Attachment

variable {D I : Type} [Finite D] [Finite I] {M : AMap D} {p : Perm I} {S : Set I}
variable (A : Attachment M p S)

theorem old_sameCycle (d e : D) :
    M.vertex.SameCycle d e ↔ A.attach.SameCycle (Sum.inl d) (Sum.inl e) :=
  Colouring.sameCycle_iff_of_firstReturn Sum.inl_injective (fun _ => Set.mem_range_self _)
    A.attach_firstReturn d e

omit [Finite D] in
theorem reaches_hull (hp : ∀ i j, p.SameCycle i j) (hS : S.Nonempty) (i : I) :
    ∃ d : D, A.attach.SameCycle (Sum.inr i) (Sum.inl d) := by
  classical
  obtain ⟨j, hj⟩ := hS
  have he : ∃ k : ℕ, (⇑p)^[k] i ∈ S := by
    obtain ⟨k, hk⟩ := (hp i j).exists_nat_pow_eq
    exact ⟨k, by rwa [← Equiv.Perm.coe_pow, hk]⟩
  let k := Nat.find he
  let t : S := ⟨(⇑p)^[k] i, Nat.find_spec he⟩
  have hr := A.attach_run i k (fun n hn => Nat.find_min he hn)
  refine ⟨A.base t, ?_⟩
  have hc := sameCycle_iterate A.attach (Sum.inr i) (k + 1)
  rwa [Function.iterate_succ_apply', hr, A.attach_marked t] at hc

theorem card_vertices (hp : ∀ i j, p.SameCycle i j) (hS : S.Nonempty) :
    Nat.card (OrbitClass A.attach) = Nat.card (OrbitClass M.vertex) := by
  let f : OrbitClass M.vertex → OrbitClass A.attach :=
    Quotient.map Sum.inl (fun x y h => (A.old_sameCycle x y).mp h)
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro x y he
    induction x using Quotient.inductionOn with
    | _ d =>
      induction y using Quotient.inductionOn with
      | _ e =>
        exact Quotient.sound ((A.old_sameCycle d e).mpr (Quotient.exact he))
  · intro x
    induction x using Quotient.inductionOn with
    | _ d =>
      cases d with
      | inl d => exact ⟨Peeling.orb _ d, rfl⟩
      | inr i =>
        obtain ⟨d, hd⟩ := A.reaches_hull hp hS i
        exact ⟨Peeling.orb _ d, Quotient.sound hd.symm⟩

end Attachment

theorem card_orbit_transitive {I : Type} (p : Perm I) (i₀ : I) (hs : ∀ i j, p.SameCycle i j) :
    Nat.card (OrbitClass p) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨Peeling.orb p i₀⟩⟩
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact Quotient.sound (hs x y)

theorem cuts_count {I : Type} [Finite I] (s : Perm I) (letter : I → Colour) :
    Nat.card (whiteCuts s letter) + Nat.card (blackCuts letter) = Nat.card I := by
  classical
  let e : whiteCuts s letter ≃ {i : I // letter i = .white} :=
    Equiv.subtypeEquiv s.symm (fun _ => Iff.rfl)
  let e' : blackCuts letter ≃ {i : I // ¬ letter i = .white} :=
    Equiv.subtypeEquivRight (fun i => by cases h : letter i <;> simp [blackCuts, h])
  rw [Nat.card_congr e, Nat.card_congr e', ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

private def finiteSideOfAttachment {I D : Type} [Finite I] [Finite D]
    {M : AMap D} {p : Perm I} {S : Set I} (A : Attachment M p S) (κ : D → Colour)
    (hp : ∀ i j, p.SameCycle i j) (hM : M.Valid) :
    FiniteSide (StripSide.ofAttachment A κ) := by
  classical
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite S
  let i := A.base.symm ⟨M.edge M.root, M.isExt_edge_root⟩
  have hn : S.Nonempty := ⟨i, i.2⟩
  have hconn : ∀ C : D → Prop, Peeling.Closed M.edge M.vertex C → C M.root → ∀ d, C d :=
    fun C hC hroot => (Peeling.rc_iff _ _).mp hM.2.2.1 C hC _ hroot
  have hv := A.card_vertices hp hn
  refine ⟨M.face, fun a b h => A.base.injective (Subtype.ext h), ?_, hM.1, hM.2.1,
    A.closedHull hM.1 hconn, ?_⟩
  · intro d hd
    have hne : ¬ M.IsExt d := fun he =>
      hd (A.base.symm ⟨d, he⟩) (congrArg Subtype.val (A.base.apply_symm_apply ⟨d, he⟩))
    have hne' : ¬ M.IsExt (M.face d) := fun h => hne ((M.isExt_face_iff d).mp h)
    exact ⟨fun i h => hne' (h ▸ (A.base i).2), A.attach_inside _ hne'⟩
  · intro _
    let _ := Fintype.ofFinite {d : D // ∀ i : S, (A.base i : D) ≠ d}
    have hsum := FiniteSide.weight_sum (fun i : S => (A.base i : D))
      (fun a b h => A.base.injective (Subtype.ext h)) (faceWeight M.face)
    have hExt : (∑ i : S, faceWeight M.face (A.base i)) = 1 := by
      let _ := Fintype.ofFinite {d // M.IsExt d}
      exact (A.base.sum_comp (fun d => faceWeight M.face d.val)).trans (faceWeight_external M)
    have hF := faceWeight_sum M.face
    have hu := hM.2.2.2
    have hu' : 2 * ((Nat.card (OrbitClass M.vertex) : ℚ) +
        Nat.card (OrbitClass M.face)) = (Nat.card D : ℚ) + 4 := by exact_mod_cast hu
    change 2 * ((Nat.card (OrbitClass A.attach) : ℚ) +
      ∑ d : {d : D // ∀ i : S, (A.base i : D) ≠ d}, faceWeight M.face d.val) =
        (Nat.card D : ℚ) + 2
    rw [hF, hExt] at hsum
    rw [hv]
    linarith

private def finiteSideOfVertex {I : Type} [Finite I] (p : Perm I) (S : Set I)
    (i₀ : I) (hS : ∀ i, i ∉ S) (hp : ∀ i j, p.SameCycle i j) :
    FiniteSide (StripSide.ofVertex p S hS) := by
  refine ⟨Equiv.refl _, fun a => (hS a a.2).elim, fun d => d.elim, fun d => d.elim,
    fun d => d.elim, fun _ _ _ _ d => d.elim, ?_⟩
  intro _
  have hcard : Nat.card (OrbitClass (Equiv.sumCongr (Equiv.refl Empty) p)) =
      Nat.card (OrbitClass p) := by
    apply Peeling.card_orbit_conj (Equiv.emptySum Empty I)
    intro x
    cases x with
    | inl x => exact x.elim
    | inr x => rfl
  dsimp only [StripSide.ofVertex]
  rw [hcard, card_orbit_transitive p i₀ hp]
  simp

section FiniteStrip

variable {I : Type} [Finite I] (s : Perm I) (letter : I → Colour)
variable (W : StripSide s.symm (whiteCuts s letter)) (B : StripSide s (blackCuts letter))
variable (i₀ : I) [Finite W.D] [Finite B.D]
variable (hW : FiniteSide W) (hB : FiniteSide B)

include hW hB in
private theorem finiteStrip_valid (hs : ∀ i j, s.SameCycle i j) :
    (stripMap s letter W B i₀).Valid := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite W.D
  let _ := Fintype.ofFinite B.D
  let _ := Fintype.ofFinite (whiteCuts s letter)
  let _ := Fintype.ofFinite (blackCuts letter)
  let _ := Fintype.ofFinite {d : W.D // ∀ i, W.base i ≠ d}
  let _ := Fintype.ofFinite {d : B.D // ∀ i, B.base i ≠ d}
  let M := stripMap s letter W B i₀
  let X := stripDartMap s letter W B i₀
  let wd := whiteDart s letter W B
  let bd := blackDart s letter W B
  have hw (i : I) (hi : letter i = .white) :
      faceWeight M.face (wd i) = (3 : ℚ)⁻¹ ∧
      faceWeight M.face (bd (s i)) = (3 : ℚ)⁻¹ ∧
      faceWeight M.face (whiteBase s letter W B i hi) = (3 : ℚ)⁻¹ := by
    obtain ⟨h₁, h₂, h₃⟩ := white_triangle s letter W B i₀ i hi
    have q₁ := triangle_period h₁ h₂ h₃ (by simp [whiteDart, blackDart])
    have q₂ := triangle_period h₂ h₃ h₁ (by simp [blackDart, whiteBase])
    have q₃ := triangle_period h₃ h₁ h₂ (by simp [whiteDart, whiteBase])
    change Function.minimalPeriod M.face (wd i) = 3 at q₁
    change Function.minimalPeriod M.face (bd (s i)) = 3 at q₂
    change Function.minimalPeriod M.face (whiteBase s letter W B i hi) = 3 at q₃
    simp [faceWeight, q₁, q₂, q₃]
  have hb (i : I) (hi : letter i = .black) :
      faceWeight M.face (wd i) = (3 : ℚ)⁻¹ ∧
      faceWeight M.face (bd (s i)) = (3 : ℚ)⁻¹ ∧
      faceWeight M.face (blackBase s letter W B i hi) = (3 : ℚ)⁻¹ := by
    obtain ⟨h₁, h₂, h₃⟩ := black_triangle s letter W B i₀ i hi
    have q₁ := triangle_period h₁ h₂ h₃ (by simp [whiteDart, blackBase])
    have q₂ := triangle_period h₃ h₁ h₂ (by simp [whiteDart, blackDart])
    have q₃ := triangle_period h₂ h₃ h₁ (by simp [blackDart, blackBase])
    change Function.minimalPeriod M.face (wd i) = 3 at q₁
    change Function.minimalPeriod M.face (bd (s i)) = 3 at q₂
    change Function.minimalPeriod M.face (blackBase s letter W B i hi) = 3 at q₃
    simp [faceWeight, q₁, q₂, q₃]
  have hwstrip (i : I) : faceWeight M.face (wd i) = (3 : ℚ)⁻¹ := by
    cases h : letter i
    · exact (hw i h).1
    · exact (hb i h).1
  have hbstrip (i : I) : faceWeight M.face (bd i) = (3 : ℚ)⁻¹ := by
    obtain ⟨j, rfl⟩ := s.surjective i
    cases h : letter j
    · exact (hw j h).2.1
    · exact (hb j h).2.1
  have hwbase (t : whiteCuts s letter) :
      faceWeight M.face (Sum.inl (Sum.inl (W.base t))) = (3 : ℚ)⁻¹ := by
    let j := s.symm t.val
    have hj : letter j = .white := t.2
    have ht : (⟨s j, by simpa [whiteCuts] using hj⟩ : whiteCuts s letter) = t :=
      Subtype.ext (s.apply_symm_apply t.val)
    have h := (hw j hj).2.2
    unfold whiteBase at h
    rwa [ht] at h
  have hbbase (t : blackCuts letter) :
      faceWeight M.face (Sum.inr (Sum.inl (B.base t))) = (3 : ℚ)⁻¹ :=
    (hb t t.2).2.2
  have hwinner (d : {d : W.D // ∀ i, W.base i ≠ d}) :
      faceWeight M.face (Sum.inl (Sum.inl d.val)) = faceWeight hW.oldFace d.val :=
    hW.period_inner (Sum.inl_injective.comp Sum.inl_injective)
      (fun e he => congrArg Sum.inl (hW.oldFaceInner e he).2) d d.2
  have hbinner (d : {d : B.D // ∀ i, B.base i ≠ d}) :
      faceWeight M.face (Sum.inr (Sum.inl d.val)) = faceWeight hB.oldFace d.val :=
    hB.period_inner (Sum.inr_injective.comp Sum.inl_injective)
      (fun e he => congrArg Sum.inr (hB.oldFaceInner e he).2) d d.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ((d | i) | (d | i))
    · exact congrArg (Sum.inl ∘ Sum.inl) (hW.involutive d)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (hB.involutive d)
    · rfl
  · rintro ((d | i) | (d | i)) h
    · exact hW.noFixed d (Sum.inl.inj (Sum.inl.inj h))
    · exact Sum.inr_ne_inl h
    · exact hB.noFixed d (Sum.inl.inj (Sum.inr.inj h))
    · exact Sum.inl_ne_inr h
  · apply (Peeling.rc_iff M.edge M.vertex).mpr
    intro C hC x hx y
    by_cases h0 : C (wd i₀)
    · exact strip_closed s letter W B i₀ hs hW.closedHull hB.closedHull C hC h0 y
    · exact False.elim (strip_closed s letter W B i₀ hs hW.closedHull hB.closedHull
        (fun d => ¬ C d) (closed_compl hC) h0 x hx)
  · have hface := faceWeight_sum M.face
    simp only [Fintype.sum_sum_type] at hface
    rw [FiniteSide.weight_sum W.base hW.baseInj, FiniteSide.weight_sum B.base hB.baseInj] at hface
    change ((∑ d : {d : W.D // ∀ i, W.base i ≠ d}, faceWeight M.face (Sum.inl (Sum.inl d.val))) +
        (∑ i : whiteCuts s letter, faceWeight M.face (Sum.inl (Sum.inl (W.base i)))) +
        ∑ i, faceWeight M.face (wd i)) +
      ((∑ d : {d : B.D // ∀ i, B.base i ≠ d}, faceWeight M.face (Sum.inr (Sum.inl d.val))) +
        (∑ i : blackCuts letter, faceWeight M.face (Sum.inr (Sum.inl (B.base i)))) +
        ∑ i, faceWeight M.face (bd i)) = _ at hface
    simp only [hwinner, hbinner, hwbase, hbbase, hwstrip, hbstrip, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hface
    have hW' := hW.euler
    have hB' := hB.euler
    have hverts : Nat.card (OrbitClass M.vertex) =
        Nat.card (OrbitClass W.vertex) + Nat.card (OrbitClass B.vertex) :=
      Peeling.card_orbit_sumCongr _ _
    have hdarts : Nat.card (StripDart s letter W B) = Nat.card W.D + Nat.card B.D + 2 * Nat.card I := by
      change Nat.card ((W.D ⊕ I) ⊕ (B.D ⊕ I)) = _
      simp only [Nat.card_sum]
      omega
    have hcuts : (Nat.card (whiteCuts s letter) : ℚ) + Nat.card (blackCuts letter) = Nat.card I := by
      exact_mod_cast cuts_count s letter
    change 2 * (Nat.card (OrbitClass M.vertex) + Nat.card (OrbitClass M.face)) = _
    rw [hverts, hdarts]
    have hEuler : (2 : ℚ) * (Nat.card (OrbitClass W.vertex) + Nat.card (OrbitClass B.vertex) +
        Nat.card (OrbitClass M.face)) = Nat.card W.D + Nat.card B.D + 2 * Nat.card I + 4 := by
      have hthird : (3 : ℚ)⁻¹ = 1 / 3 := by norm_num
      rw [hthird] at hface
      linarith
    exact_mod_cast hEuler

end FiniteStrip

end FiniteEuler

section Approximations

open PercolationLooptrees.DartMap

private theorem finite_in_ball {D : Type} {X : DartMap D Colour} (hX : X.IsWellFormed)
    {F : Set D} (hF : F.Finite) (hd : F ⊆ X.darts) :
    ∃ r : ℕ, 0 < r ∧ F ⊆ X.ballDarts r := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, Set.empty_subset _⟩
  | @insert a F _ hF ih =>
    obtain ⟨s, hs, hFs⟩ := ih (Set.subset_insert a F |>.trans hd)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach (hd (Set.mem_insert a F)))
    refine ⟨max s (n + 1), hs.trans_le (le_max_left _ _), ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨hd (Set.mem_insert x F), n, by omega, Or.inl hn⟩
    · obtain ⟨hx', k, hk, hr⟩ := hFs hx
      exact ⟨hx', k, by omega, hr⟩

private structure SideApprox {I : Type} {p : Perm I} {S : Set I} (T : StripSide p S)
    (F : Set T.D) where
  side : StripSide p S
  finiteD : Finite side.D
  laws : FiniteSide side
  g : side.D → T.D
  injective : Function.Injective g
  covers : F ⊆ Set.range g
  edge : Function.Semiconj g side.edge T.edge
  deco : ∀ d, side.κ d = T.κ (g d)
  rotation : ∀ d, firstReturn T.vertex (Set.range (sideEmbedding g)) (sideEmbedding g d) =
    sideEmbedding g (side.vertex d)

variable {I : Type} [Finite I] {p : Perm I} {S : Set I} {i₀ : I}
  {hp : ∀ i j, p.SameCycle i j} {c : Colour} {H : LocalMap Colour}

private theorem PreparedSide.approx (T : PreparedSide p S i₀ hp c H)
    {F : Set T.strip.D} (hF : F.Finite) : Nonempty (SideApprox T.strip F) := by
  classical
  cases T with
  | vertex hS hH =>
    refine ⟨⟨StripSide.ofVertex p S hS, (show Finite Empty from inferInstance), finiteSideOfVertex p S i₀ hS hp,
      id, Function.injective_id, fun x _ => x.elim, fun x => x.elim, fun x => x.elim, ?_⟩⟩
    rintro (d | i)
    · exact d.elim
    · apply firstReturn_eq_iterate (k := 1) one_pos
      · exact ⟨Sum.inr (p i), rfl⟩
      · omega
  | @attached D M κ hM A hS hroot hL =>
    let X := model M κ
    let P : Set D := F ∪ Set.range (fun j : S => (A.base j : D)) ∪
      Set.range (fun j : S => M.edge (A.base j))
    have hP : P.Finite := (hF.union (Set.finite_range _)).union (Set.finite_range _)
    obtain ⟨r, hr, hkeep⟩ := finite_in_ball hM.1 hP (Set.subset_univ _)
    obtain ⟨b, hb⟩ : ∃ b, (X.ball r).IsIsoTo b := ⟨H.ball r, hM.2 r⟩
    rcases b with ⟨_ | ⟨m, R⟩, κ'⟩
    · have hnone : (X.ball r).root = none := hb.1
      simp [DartMap.ball, DartMap.restrict, X, model, hr.ne'] at hnone
    let N := toA (chosenRaw R)
    obtain ⟨g, hg, grange, groot, hcomm⟩ := hb
    change Set.range g = X.ballDarts r at grange
    have root_eq : g N.root = M.root := by
      change (if r = 0 then none else some M.root) = some (g N.root) at groot
      exact (Option.some.inj (by simpa only [hr.ne', ite_false] using groot)).symm
    have he (d : Fin (2 * m)) : g (N.edge d) = M.edge (g d) := (hcomm d).1.symm
    have hv (d : Fin (2 * m)) :
        g (N.vertex d) = firstReturn M.vertex (Set.range g) (g d) := by
      rw [grange]
      exact (hcomm d).2.1.symm
    have hboundary (d : D) (hd : M.IsExt d) : d ∈ Set.range g := by
      rw [grange]
      apply hkeep
      exact Or.inl (Or.inr ⟨A.base.symm ⟨d, hd⟩,
        congrArg Subtype.val (A.base.apply_symm_apply ⟨d, hd⟩)⟩)
    have hboundary_edge (d : D) (hd : M.IsExt d) : M.edge d ∈ Set.range g := by
      rw [grange]
      apply hkeep
      exact Or.inr ⟨A.base.symm ⟨d, hd⟩,
        congrArg (M.edge ∘ Subtype.val) (A.base.apply_symm_apply ⟨d, hd⟩)⟩
    have hface (d : Fin (2 * m)) (hd : M.IsExt (g d)) :
        g (N.face d) = M.face (g d) := by
      rw [N.face_apply, hv, he]
      have hnext := hboundary _ ((M.isExt_face_iff _).mpr hd)
      exact firstReturn_eq_iterate (k := 1) one_pos
        (by rwa [Function.iterate_one]) (by omega)
    have hi (k : ℕ) :
        g ((⇑N.face)^[k] (N.edge N.root)) = (⇑M.face)^[k] (M.edge M.root) := by
      induction k with
      | zero => exact (he N.root).trans (congrArg M.edge root_eq)
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hface _ (by
          rw [ih]
          exact sameCycle_iterate M.face (M.edge M.root) k), ih]
    have hper : 0 < Function.minimalPeriod M.face (M.edge M.root) := by
      obtain ⟨k, hk⟩ := exists_iterate_succ_mem N.face (S := {N.edge N.root}) (Set.mem_singleton _)
      refine Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos k) ?_
      change (⇑M.face)^[k + 1] (M.edge M.root) = M.edge M.root
      change (⇑N.face)^[k + 1] (N.edge N.root) = N.edge N.root at hk
      rw [← hi, hk]
      exact hi 0
    have hext (d : Fin (2 * m)) : N.IsExt d ↔ M.IsExt (g d) := by
      constructor
      · intro hd
        obtain ⟨k, hk⟩ := hd.exists_nat_pow_eq
        rw [← hk, Perm.coe_pow, hi]
        exact sameCycle_iterate M.face (M.edge M.root) k
      · intro hd
        obtain ⟨k, hk⟩ := (sameCycle_iff_iterate M.face hper
          (Function.isPeriodicPt_minimalPeriod M.face (M.edge M.root))).mp hd
        exact ⟨k, by rw [zpow_natCast, Perm.coe_pow]; exact hg ((hi k).trans hk)⟩
    let e : {d // N.IsExt d} ≃ {d // M.IsExt d} :=
      Equiv.ofBijective (fun d => ⟨g d, (hext d).mp d.2⟩)
        ⟨fun a b hab => Subtype.ext (hg (congrArg Subtype.val hab)), fun d => by
          obtain ⟨q, hq⟩ := hboundary d d.2
          exact ⟨⟨q, (hext q).mpr (hq.symm ▸ d.2)⟩, Subtype.ext hq⟩⟩
    let A' : Attachment N p S := ⟨A.base.trans e.symm, by
      intro i
      apply hg
      have hh (j : S) : g ((A.base.trans e.symm) j).val = (A.base j).val :=
        congrArg Subtype.val (e.apply_symm_apply (A.base j))
      change g ((A.base.trans e.symm) (frPerm p S i)).val =
        g (N.face ((A.base.trans e.symm) i).val)
      rw [hface _ (by rw [hh]; exact (A.base i).2), hh, hh, A.advance]⟩
    have hbase (j : S) : g (A'.base j) = A.base j :=
      congrArg Subtype.val (e.apply_symm_apply (A.base j))
    have hpred (d : D) (hd : M.IsExt (M.vertex d)) : d ∈ Set.range g := by
      have hee : M.edge (M.edge d) = d := hM.1.edge_edge _ (Set.mem_univ _)
      have hd' : M.IsExt (M.edge d) :=
        (M.isExt_face_iff _).mp (by rwa [M.face_apply, hee])
      rw [← hee]
      exact hboundary_edge _ hd'
    change Fin (2 * m) → Colour at κ'
    change Set D at F
    refine ⟨⟨StripSide.ofAttachment A' κ', (show Finite (Fin (2 * m)) from inferInstance),
      finiteSideOfAttachment A' κ' hp (toA_valid (chosenRaw R)), g, hg, ?_, he,
      fun d => (hcomm d).2.2.symm, ?_⟩⟩
    · intro d hd
      change d ∈ Set.range (g : Fin (2 * m) → D)
      exact grange.symm ▸ hkeep (Or.inl (Or.inl hd))
    · exact A.restrict_comm A' g (fun d => hM.1.vertex_periodic d (Set.mem_univ _))
        hbase hpred hg hv

end Approximations

section PlanarBalls

open PercolationLooptrees.DartMap

private theorem finite_ballDarts {D : Type} {X : DartMap D Colour} (hX : X.IsWellFormed) (r : ℕ) :
    (X.ballDarts r).Finite := by
  have horbit (d : D) (hd : d ∈ X.darts) : (Set.range fun k : ℕ => X.vertex^[k] d).Finite := by
    obtain ⟨p, hp, he⟩ := hX.vertex_periodic d hd
    apply (Set.finite_range (fun k : Fin p => X.vertex^[k.val] d)).subset
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨k % p, Nat.mod_lt _ hp⟩, (show Function.IsPeriodicPt X.vertex p d from he).iterate_mod_apply k⟩
  have hreach (n : ℕ) : (X.reach n).Finite := by
    induction n with
    | zero =>
      cases hr : X.root with
      | none => rw [reach_eq_empty_of_root_none hr]; exact Set.finite_empty
      | some a =>
        apply (horbit a (hX.root_mem a hr)).subset
        rintro d ⟨_, b, hb, k, hk⟩
        obtain rfl : a = b := Option.some.inj (hr.symm.trans hb)
        exact ⟨k, hk⟩
    | succ n ih =>
      apply (ih.union (ih.biUnion (t := fun d => Set.range fun k : ℕ => X.vertex^[k] (X.edge d))
        (fun d hd => horbit _ (hX.edge_mem _ (reach_subset_darts X n hd))))).subset
      rintro d (hd | ⟨_, a, ha, k, hk⟩)
      · exact Or.inl hd
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, k, hk⟩)
  apply ((hreach r).union ((hreach r).image X.edge)).subset
  rintro d ⟨hd, n, hn, h | h⟩
  · exact Or.inl (reach_mono hn.le h)
  · exact Or.inr ⟨X.edge d, reach_mono hn.le h, hX.edge_edge d hd⟩

private theorem firstReturn_congr_orbit {D E : Type} {p : Perm D} {f : E → E}
    {g : D → E} (hv : Function.Semiconj g p f)
    {S : Set D} {T : Set E} (hS : ∀ d, g d ∈ T ↔ d ∈ S)
    {x : D} (hreturn : ∃ k : ℕ, (⇑p)^[k + 1] x ∈ S) :
    firstReturn f T (g x) = g (firstReturn p S x) := by
  obtain ⟨k, hk, hmem, hmin, hret⟩ := firstReturn_spec hreturn
  rw [hret, firstReturn_eq_iterate hk]
  · exact (iterate_semiconj hv k x).symm
  · rw [← iterate_semiconj hv k x]
    exact (hS _).mpr hmem
  · intro j hj hjk hh
    rw [← iterate_semiconj hv j x] at hh
    exact hmin j hj hjk ((hS _).mp hh)

private theorem planar_ball_of_embedding {D : Type} {X : DartMap D Colour} (hX : X.IsWellFormed)
    {x₀ : D} (hroot : X.root = some x₀) {r : ℕ} (hr : 0 < r)
    {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → Colour)
    (g : Fin (2 * m) → D) (hg : Function.Injective g)
    (hcover : X.ballDarts r ⊆ Set.range g) (hρ : g R.rootDart = x₀)
    (he : Function.Semiconj g R.rotation.edge X.edge)
    (hv : ∀ x, firstReturn X.vertex (Set.range g) (g x) = g (R.rotation.vertex x))
    (hκ : ∀ x, κ x = X.deco (g x)) :
    ∃ b, (X.ball r).IsIsoTo b := by
  let S := g ⁻¹' X.ballDarts r
  let Z := (DartMap.ofRawMap R κ).restrict S (some R.rootDart)
  have hρ' : R.rootDart ∈ S := by
    change g R.rootDart ∈ X.ballDarts r
    rw [hρ]
    exact mem_ballDarts_of_reach (n := 0) ⟨hX.root_mem x₀ hroot, x₀, hroot, 0, rfl⟩ hr
  have he' (x : Fin (2 * m)) (hx : x ∈ S) : R.rotation.edge x ∈ S := by
    change g (R.rotation.edge x) ∈ X.ballDarts r
    rw [he x]
    obtain ⟨hd, n, hn, hh⟩ := (mem_ballDarts _ _ _).mp hx
    refine ⟨hX.edge_mem _ hd, n, hn, ?_⟩
    rwa [hX.edge_edge _ hd, or_comm]
  have hcomm : ∀ x ∈ S, g (Z.edge x) = (X.ball r).edge (g x) ∧
      g (Z.vertex x) = (X.ball r).vertex (g x) ∧ (X.ball r).deco (g x) = Z.deco x := by
    intro x hx
    refine ⟨he x, ?_, (hκ x).symm⟩
    change g (firstReturn R.rotation.vertex S x) = firstReturn X.vertex (X.ballDarts r) (g x)
    exact (firstReturn_congr_orbit (fun x => (hv x).symm) (fun _ => Iff.rfl)
      (exists_iterate_succ_mem R.rotation.vertex hx)).symm.trans
      (firstReturn_firstReturn hcover (hX.vertex_periodic _ ((mem_ballDarts _ _ _).mp hx).1) hx)
  have hr' : Z.root.map g = (X.ball r).root := by
    change some (g R.rootDart) = if r = 0 then none else X.root
    rw [hρ, ite_eq_right hr.ne', hroot]
  have hsurj : Set.SurjOn g S (X.ballDarts r) := fun x hx => by
    obtain ⟨y, rfl⟩ := hcover hx
    exact ⟨y, hx, rfl⟩
  have hconn : S ⊆ ⋃ n, Z.reach n := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ((hX.ball r).darts_subset_reach hx)
    exact Set.mem_iUnion.mpr ⟨n, reach_pullback hg.injOn hr'
      (fun a ha => (Option.some.inj ha) ▸ hρ') he'
      (fun a ha => firstReturn_mem R.rotation.vertex ha)
      (fun a ha => (hcomm a ha).1) (fun a ha => (hcomm a ha).2.1) hsurj n x hx hn⟩
  obtain ⟨b, hb⟩ := Proofs.DartMap.exists_isIsoTo_restrict_ofRawMap R κ S R.rootDart hρ' he' hconn
  exact ⟨b, (show Z.IsIsomorphic (X.ball r) from
    ⟨g, ⟨fun _ h => h, hg.injOn, hsurj⟩, hr', hcomm⟩).isIsoTo hb⟩

private theorem strip_planar {w : List Colour} {hn : 0 < w.length} {H K : LocalMap Colour}
    (W : WhiteSide w hn H) (B : BlackSide w hn K) (r : ℕ) :
    ∃ b, ((glued W B).ball r).IsIsoTo b := by
  classical
  let s := wordTurn w
  let L := wordLetter w
  let i₀ : Fin w.length := ⟨0, hn⟩
  let X := glued W B
  have hX : X.IsWellFormed :=
    strip_wellFormed s L W.strip B.strip i₀ turn_transitive W.laws B.laws
  by_cases hr : r = 0
  · subst r
    refine ⟨default, ?_, ?_⟩
    · simp [DartMap.ball, DartMap.restrict]
    · ext d
      simp only [DartMap.ball, DartMap.restrict, mem_ballDarts, Set.mem_empty_iff_false]
      exact ⟨fun ⟨_, n, hn, _⟩ => (Nat.not_lt_zero n hn).elim, False.elim⟩
  have hfin := finite_ballDarts hX r
  let FW : Set W.strip.D := (Sum.inl ∘ Sum.inl) ⁻¹' X.ballDarts r
  let FB : Set B.strip.D := (Sum.inr ∘ Sum.inl) ⁻¹' X.ballDarts r
  obtain ⟨W'⟩ := W.approx (F := FW) (hfin.preimage (Sum.inl_injective.comp Sum.inl_injective).injOn)
  obtain ⟨B'⟩ := B.approx (F := FB) (hfin.preimage (Sum.inr_injective.comp Sum.inl_injective).injOn)
  let _ := W'.finiteD
  let _ := B'.finiteD
  let M := stripMap s L W'.side B'.side i₀
  let κ := stripColour s L W'.side B'.side
  have hM : M.Valid := finiteStrip_valid s L W'.side B'.side i₀ W'.laws B'.laws turn_transitive
  let g : StripDart s L W'.side B'.side → StripDart s L W.strip B.strip :=
    Sum.map (sideEmbedding W'.g) (sideEmbedding B'.g)
  have hg : Function.Injective g := Sum.map_injective.mpr
    ⟨sideEmbedding_injective W'.injective, sideEmbedding_injective B'.injective⟩
  have hcover : X.ballDarts r ⊆ Set.range g := by
    rintro ((d | i) | (d | i)) hx
    · obtain ⟨d', he⟩ := W'.covers hx
      exact ⟨Sum.inl (Sum.inl d'), congrArg (Sum.inl ∘ Sum.inl) he⟩
    · exact ⟨Sum.inl (Sum.inr i), rfl⟩
    · obtain ⟨d', he⟩ := B'.covers hx
      exact ⟨Sum.inr (Sum.inl d'), congrArg (Sum.inr ∘ Sum.inl) he⟩
    · exact ⟨Sum.inr (Sum.inr i), rfl⟩
  have he : Function.Semiconj g M.edge X.edge := by
    rintro ((d | i) | (d | i))
    · exact congrArg (Sum.inl ∘ Sum.inl) (W'.edge d)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (B'.edge d)
    · rfl
  have hc : ∀ d, κ d = X.deco (g d) := by
    rintro ((d | i) | (d | i))
    · exact W'.deco d
    · rfl
    · exact B'.deco d
    · rfl
  have hv : ∀ d, firstReturn X.vertex (Set.range g) (g d) = g (M.vertex d) := by
    rintro (d | d)
    · have hmem (x : W.strip.D ⊕ Fin w.length) :
          Sum.inl x ∈ Set.range g ↔ x ∈ Set.range (sideEmbedding W'.g) := by
        constructor
        · rintro ⟨y | y, hy⟩
          · exact ⟨y, Sum.inl.inj hy⟩
          · cases hy
        · rintro ⟨y, rfl⟩
          exact ⟨Sum.inl y, rfl⟩
      obtain ⟨k, hk, hfix⟩ := W.laws.periodic (sideEmbedding W'.g d)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hret : ∃ k : ℕ, (⇑W.strip.vertex)^[k + 1] (sideEmbedding W'.g d) ∈
          Set.range (sideEmbedding W'.g) :=
        ⟨j, by rw [show (⇑W.strip.vertex)^[j + 1] (sideEmbedding W'.g d) = _ from hfix]
               exact Set.mem_range_self d⟩
      exact (firstReturn_congr_orbit (f := X.vertex) (g := Sum.inl)
        (fun _ => rfl) hmem hret).trans
        (congrArg Sum.inl (W'.rotation d))
    · have hmem (x : B.strip.D ⊕ Fin w.length) :
          Sum.inr x ∈ Set.range g ↔ x ∈ Set.range (sideEmbedding B'.g) := by
        constructor
        · rintro ⟨y | y, hy⟩
          · cases hy
          · exact ⟨y, Sum.inr.inj hy⟩
        · rintro ⟨y, rfl⟩
          exact ⟨Sum.inr y, rfl⟩
      obtain ⟨k, hk, hfix⟩ := B.laws.periodic (sideEmbedding B'.g d)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hret : ∃ k : ℕ, (⇑B.strip.vertex)^[k + 1] (sideEmbedding B'.g d) ∈
          Set.range (sideEmbedding B'.g) :=
        ⟨j, by rw [show (⇑B.strip.vertex)^[j + 1] (sideEmbedding B'.g d) = _ from hfix]
               exact Set.mem_range_self d⟩
      exact (firstReturn_congr_orbit (f := X.vertex) (g := Sum.inr)
        (fun _ => rfl) hmem hret).trans
        (congrArg Sum.inr (B'.rotation d))
  let T := Peeling.realize M hM
  let R := chosenRaw T.2
  obtain ⟨e, he', hv', hρ⟩ : AIso M (toA R) := by
    apply (realize_eq_mk_iff hM _).mp
    have hh := Function.surjInv_eq BoundaryMap.ofRaw_surjective T.2
    change T = ⟨T.1, BoundaryMap.ofRaw R⟩
    rw [show BoundaryMap.ofRaw R = T.2 from hh]
  let f := g ∘ e.symm
  have hfg : Set.range f = Set.range g := by
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  refine planar_ball_of_embedding hX rfl (Nat.pos_of_ne_zero hr) R (κ ∘ e.symm) f
    (hg.comp e.symm.injective) (hfg.symm ▸ hcover) ?_ ?_ ?_ (fun d => hc (e.symm d))
  · exact congrArg g (e.symm_apply_eq.mpr hρ.symm)
  · intro d
    change g (e.symm (R.rotation.edge d)) = X.edge (g (e.symm d))
    rw [← he (e.symm d)]
    apply congrArg g
    apply e.injective
    rw [e.apply_symm_apply, he', e.apply_symm_apply]
    rfl
  · intro d
    change firstReturn X.vertex (Set.range f) (g (e.symm d)) =
      g (e.symm (R.rotation.vertex d))
    rw [hfg, hv]
    apply congrArg g
    apply e.injective
    rw [e.apply_symm_apply, hv', e.apply_symm_apply]
    rfl

end PlanarBalls

/-- Glue two possibly infinite coloured hulls along their finite necklace. -/
public theorem exists_glue
    (hFS7 : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.root ≠ none → ∀ r : ℕ,
      ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate r = (X.ball r).classify)
    (hH2 : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.whiteHullColoured.IsRealization X.whiteHullColoured.toLocal ∧
        X.blackHullColoured.IsRealization X.blackHullColoured.toLocal)
    {n m : ℕ} (hnm : 0 < n + m) {H K : LocalMap Colour} {w : List Colour}
    (hH : H.IsHullShaped .white n) (hK : K.IsHullShaped .black m)
    (hw : w ∈ necklaceWords n m) :
    ∃ M : LocalMap Colour, M.IsTriangulationLimit ∧ M.IsNice ∧
      M.whitePerimeter = (n : ℕ∞) ∧ M.blackPerimeter = (m : ℕ∞) ∧
      M.whiteHullColoured = H ∧ M.blackHullColoured = K ∧ M.necklaceWord = w := by
  change w.count .white = n ∧ w.count .black = m at hw
  have hn : 0 < w.length := by
    have hc := cuts_count (wordTurn w) (wordLetter w)
    rw [count_whiteCuts, count_blackCuts, hw.1, hw.2] at hc
    simpa [hc] using hnm
  obtain ⟨W⟩ : Nonempty (WhiteSide w hn H) :=
    exists_preparedSide hH ((count_whiteCuts w).trans hw.1)
  obtain ⟨B⟩ : Nonempty (BlackSide w hn K) :=
    exists_preparedSide hK ((count_blackCuts w).trans hw.2)
  simpa only [hw.1, hw.2] using local_gluing hFS7 hH2 W B (strip_planar W B)

end PercolationLooptrees.Proofs.GlueInfinite
