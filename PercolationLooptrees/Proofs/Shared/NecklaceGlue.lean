/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptrees.Proofs.Shared.PeelingCarrier
public import PercolationLooptrees.Proofs.Shared.Colouring
public import PercolationLooptrees.Proofs.Shared.InterfaceCount
public import PercolationLooptrees.Proofs.Shared.LibraryBridge
public import PercolationLooptrees.Proofs.Shared.TriangulationLimit
public import PercolationLooptrees.Proofs.Shared.HullTransport
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Sewing a necklace between two hulls

At a white step the base is the third dart of the triangle, and at a black step
it is the second. The first white base and the last black base are the reverses
of their respective hull roots. The rotation immediately after each hull root
enters the run of interface darts containing the initial interface edge.

The degree sum and Euler equation for a hull give
`6 * vertices = darts + 2 * perimeter + 6`. At a vertex hull this identity uses
one vertex and zero darts. After sewing, every face has degree three, so the two
hull identities give the genus-zero Euler equation for the sewn map.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Equiv Equiv.Perm
open scoped ENat

namespace PercolationLooptrees.Proofs.NecklaceGlue

open Peeling SubmapPlanar

/-- Identify the marked strip corners with the external face of a hull. -/
structure Attachment {D I : Type} [Finite I] (M : AMap D) (p : Perm I) (S : Set I) where
  base : S ≃ {d // M.IsExt d}
  advance : ∀ i : S, (base (frPerm p S i) : D) = M.face (base i)

namespace Attachment

variable {D I : Type} [Finite D] [Finite I] {M : AMap D} {p : Perm I} {S : Set I}
variable (A : Attachment M p S)

def corner : {d // M.IsExt d} ≃ S := A.base.symm.trans (frPerm p S).symm

/-- Insert the interface runs in the boundary corners of one hull. -/
def attach : Perm (D ⊕ I) := by
  classical
  refine Equiv.ofBijective (Sum.elim (fun d =>
    if h : M.IsExt (M.vertex d) then Sum.inr (p (A.corner ⟨M.vertex d, h⟩))
    else Sum.inl (M.vertex d)) (fun i => if h : i ∈ S then Sum.inl (A.base ⟨i, h⟩)
    else Sum.inr (p i))) (Finite.injective_iff_bijective.mp ?_)
  intro x y he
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

theorem attach_unmarked (i : I) (hi : i ∉ S) :
    A.attach (Sum.inr i) = Sum.inr (p i) := by
  classical
  simp [attach, hi]

theorem attach_marked (i : S) :
    A.attach (Sum.inr i.val) = Sum.inl (A.base i : D) := by
  classical
  simp [attach, i.2]

theorem attach_inside (d : D) (hd : ¬ M.IsExt (M.vertex d)) :
    A.attach (Sum.inl d) = Sum.inl (M.vertex d) := by
  classical
  simp [attach, hd]

theorem attach_boundary (d : D) (h : M.IsExt (M.vertex d)) :
    A.attach (Sum.inl d) = Sum.inr (p (A.corner ⟨M.vertex d, h⟩)) := by
  classical
  simp [attach, h]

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

theorem attach_firstReturn (d : D) :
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
    rw [firstReturn_eq_iterate (k := k + 1) (by omega) hm (fun j hj hjk => ?_), hend]
    have h := hrun (j - 1) (by omega)
    rw [Nat.sub_add_cancel hj] at h
    rw [h]
    rintro ⟨z, hz⟩
    cases hz
  · have hm : (⇑A.attach)^[1] (Sum.inl d) ∈ Set.range (Sum.inl : D → D ⊕ I) := by
      rw [Function.iterate_one, A.attach_inside d hd]
      exact Set.mem_range_self _
    rw [firstReturn_eq_iterate (k := 1) (by omega) hm (fun j hj hjk => by omega),
      Function.iterate_one, A.attach_inside d hd]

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

/-- Attach the external face to a cyclic sequence of marked corners. The chosen
corner is attached to the reverse of the hull root. -/
def attachmentOfCycle {D I : Type} [Finite D] [Finite I] (M : AMap D)
    (p : Perm I) (S : Set I) (i : S)
    (hp : ∀ x y, p.SameCycle x y) (hc : Nat.card S = M.perim) : Attachment M p S := by
  let q := frPerm p S
  have hall (j : S) : q.SameCycle i j := (sameCycle_frPerm_iff p S i j).mpr (hp i j)
  let e : {j // q.SameCycle i j} ≃ S :=
    ⟨Subtype.val, fun j => ⟨j, hall j⟩, fun _ => rfl, fun _ => rfl⟩
  have hq : Function.minimalPeriod q i = Nat.card S :=
    (cyclePeriod_card q i).trans (Nat.card_congr e)
  have ht : Function.minimalPeriod M.face (M.edge M.root) = Nat.card S :=
    (cyclePeriod_card M.face (M.edge M.root)).trans hc.symm
  let f := (cyclePeriodEquiv q i hq).trans e
  let g := cyclePeriodEquiv M.face (M.edge M.root) ht
  refine ⟨f.symm.trans g, ?_⟩
  intro j
  obtain ⟨k, rfl⟩ := f.surjective j
  change (g (f.symm (q (f k)))).val = M.face (g (f.symm (f k))).val
  have hf : q (f k) = f (finRotate _ k) := (cyclePeriodEquiv_step q i hq k).symm
  simpa only [hf, Equiv.symm_apply_apply] using cyclePeriodEquiv_step M.face (M.edge M.root) ht k

/-- The rotation data on a side of the strip. A side with no marked steps can
have an empty hull dart type, with the entire interface run on one vertex. -/
structure StripSide {I : Type} (p : Perm I) (S : Set I) where
  D : Type
  finiteD : Finite D
  edge : Perm D
  vertex : Perm (D ⊕ I)
  κ : D → Colour
  base : S → D
  marked : ∀ i : S, vertex (Sum.inr i.val) = Sum.inl (base i)
  unmarked : ∀ i ∉ S, vertex (Sum.inr i) = Sum.inr (p i)
  afterBase : ∀ i : S, vertex (Sum.inl (edge (base i))) = Sum.inr (p i)

attribute [local instance] StripSide.finiteD

namespace StripSide

/-- A side with a nontrivial hull. -/
def ofAttachment {D I : Type} [Finite D] [Finite I] {M : AMap D} {p : Perm I} {S : Set I}
    (A : Attachment M p S) (κ : D → Colour) : StripSide p S :=
  ⟨D, inferInstance, M.edge, A.attach, κ, fun i => (A.base i).val,
    A.attach_marked, A.attach_unmarked, A.attach_base⟩

/-- The vertex hull has an uninterrupted rotation of interface darts. -/
def ofVertex {I : Type} (p : Perm I) (S : Set I) (hS : ∀ i, i ∉ S) : StripSide p S where
  D := Empty
  finiteD := inferInstance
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

namespace Attachment

variable {D I : Type} [Finite D] [Finite I] {M : AMap D} {p : Perm I} {S : Set I}
variable (A : Attachment M p S)

theorem old_sameCycle (d e : D) :
    M.vertex.SameCycle d e ↔ A.attach.SameCycle (Sum.inl d) (Sum.inl e) :=
  Colouring.sameCycle_iff_of_firstReturn Sum.inl_injective (fun _ => Set.mem_range_self _)
    A.attach_firstReturn d e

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

theorem closed_hull (hM : RotationConnected M.edge M.vertex) (hS : S.Nonempty)
    {C : D ⊕ I → Prop} (hedge : ∀ d, C (Sum.inl d) → C (Sum.inl (M.edge d)))
    (hvertex : ∀ d, C d → C (A.attach d))
    (hstrip : ∀ i, C (Sum.inr i)) (d : D) : C (Sum.inl d) := by
  obtain ⟨i, hi⟩ := hS
  let j : S := ⟨i, hi⟩
  apply (rc_iff M.edge M.vertex).mp hM (fun d => C (Sum.inl d)) _
    (A.base j).val _ d
  · intro e he
    exact ⟨hedge e he, closed_sameCycle hvertex he
      ((A.old_sameCycle e (M.vertex e)).mp
        (sameCycle_apply_right.mpr (SameCycle.refl _ _)))⟩
  · rw [← A.attach_marked j]
    exact hvertex _ (hstrip i)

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

/-- Build one side from a finite coloured hull and the matching marked corners. -/
def sideOfHull {I : Type} [Finite I] (p : Perm I) (S : Set I) (i₀ : I)
    (hp : ∀ i j, p.SameCycle i j) (h : BallType Colour) (hc : Nat.card S = h.shape.perimeter) :
    StripSide p S := by
  rcases h with ⟨shape, κ⟩
  cases shape with
  | none =>
    apply StripSide.ofVertex p S
    intro i hi
    have : Nonempty S := ⟨⟨i, hi⟩⟩
    have hpos : 0 < Nat.card S := Nat.card_pos
    exact (hpos.ne' (hc.trans LibraryBridge.perimeter_none)).elim
  | some T =>
    let M := toA (chosenRaw T.2)
    have hh : M.perim = ExposureBoundaryMap.perimeter (some T) := by
      rw [LibraryBridge.perimeter_some, ← Function.surjInv_eq BoundaryMap.ofRaw_surjective T.2,
        BoundaryMap.perimeter_ofRaw]
      rfl
    have hpos : 0 < M.perim := by
      let _ : Nonempty {d // M.IsExt d} := ⟨⟨M.edge M.root, M.isExt_edge_root⟩⟩
      exact Nat.card_pos
    have hS : S.Nonempty := by
      have hSC : 0 < Nat.card S := (hc.trans hh.symm) ▸ hpos
      obtain ⟨i⟩ := Nat.card_pos_iff.mp hSC |>.1
      exact ⟨i, i.2⟩
    exact StripSide.ofAttachment
      (attachmentOfCycle M p S (previousCorner p S i₀ hp hS) hp (hc.trans hh.symm)) κ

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
theorem strip_connected
    (hs : ∀ i j, s.SameCycle i j)
    (hw : ∀ C : W.D ⊕ I → Prop,
      (∀ d, C (Sum.inl d) → C (Sum.inl (W.edge d))) →
      (∀ d, C d → C (W.vertex d)) → (∀ i, C (Sum.inr i)) → ∀ d, C (Sum.inl d))
    (hb : ∀ C : B.D ⊕ I → Prop,
      (∀ d, C (Sum.inl d) → C (Sum.inl (B.edge d))) →
      (∀ d, C d → C (B.vertex d)) → (∀ i, C (Sum.inr i)) → ∀ d, C (Sum.inl d)) :
    RotationConnected (stripMap s letter W B i₀).edge (stripMap s letter W B i₀).vertex := by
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
  apply (Peeling.rc_iff M.edge M.vertex).mpr
  intro C hC x hx y
  by_cases h0 : C (wd i₀)
  · exact hall C hC h0 y
  · exact False.elim (hall (fun d => ¬ C d) (closed_compl hC) h0 x hx)

end StripProperties

theorem count_whiteCuts (w : List Colour) :
    Nat.card (whiteCuts (wordTurn w) (wordLetter w)) = w.count .white := by
  have e : whiteCuts (wordTurn w) (wordLetter w) ≃ {i : Fin w.length // wordLetter w i = .white} :=
    Equiv.subtypeEquiv (wordTurn w).symm (fun _ => Iff.rfl)
  exact (Nat.card_congr e).trans (count_marks w .white)

theorem count_blackCuts (w : List Colour) :
    Nat.card (blackCuts (wordLetter w)) = w.count .black :=
  count_marks w .black

def wordWhiteSide (h : BallType Colour) (w : List Colour) (hn : 0 < w.length)
    (hh : w.count .white = h.shape.perimeter) :
    StripSide (wordTurn w).symm (whiteCuts (wordTurn w) (wordLetter w)) :=
  sideOfHull (wordTurn w).symm _ ⟨0, hn⟩ (fun i j => (turn_transitive i j).inv)
    h ((count_whiteCuts w).trans hh)

def wordBlackSide (h : BallType Colour) (w : List Colour) (hn : 0 < w.length)
    (hh : w.count .black = h.shape.perimeter) :
    StripSide (wordTurn w) (blackCuts (wordLetter w)) :=
  sideOfHull (wordTurn w) _ ⟨0, hn⟩ turn_transitive h ((count_blackCuts w).trans hh)

section Counts

open scoped BigOperators

theorem card_eq_sum_faceDegree {D : Type} [Fintype D] (f : Perm D)
    [Fintype (OrbitClass f)] [∀ o : OrbitClass f, Fintype {d // Peeling.orb f d = o}] :
    Fintype.card D = ∑ o : OrbitClass f, Nat.card {d // Peeling.orb f d = o} := by
  simpa only [Fintype.card_sigma, Nat.card_eq_fintype_card] using
    (Fintype.card_congr (Equiv.sigmaFiberEquiv (Peeling.orb f))).symm

theorem cycle_card_orbit_fibre {D : Type} (f : Perm D) (d : D) :
    Nat.card {e // Peeling.orb f e = Peeling.orb f d} = Nat.card {e // f.SameCycle d e} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩)

theorem vertex_count_formula {D : Type} [Finite D] (M : AMap D)
    (hM : M.Valid) (hT : M.Tri) :
    6 * Nat.card (OrbitClass M.vertex) = Nat.card D + 2 * M.perim + 6 := by
  classical
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite (OrbitClass M.face)
  let _ (o : OrbitClass M.face) := Fintype.ofFinite {d // Peeling.orb M.face d = o}
  let o := Peeling.orb M.face (M.edge M.root)
  have he : Nat.card {d // Peeling.orb M.face d = o} = M.perim :=
    cycle_card_orbit_fibre _ _
  have hf := card_eq_sum_faceDegree M.face
  have hs : (∑ f ∈ (Finset.univ.erase o), Nat.card {d // Peeling.orb M.face d = f}) =
      ∑ _f ∈ (Finset.univ.erase o), (3 : ℕ) := by
    apply Finset.sum_congr rfl
    intro f h
    exact hT f (Finset.ne_of_mem_erase h)
  have hconst : (∑ _f ∈ (Finset.univ.erase o), (3 : ℕ)) =
      (Nat.card (OrbitClass M.face) - 1) * 3 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ o),
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    simp
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o), hs, hconst, he,
    ← Nat.card_eq_fintype_card] at hf
  have hp : 0 < Nat.card (OrbitClass M.face) := by
    let _ : Nonempty (OrbitClass M.face) := ⟨o⟩
    exact Nat.card_pos
  have hv := hM.2.2.2
  omega

theorem face_count_formula {D : Type} [Finite D] (f : Perm D)
    (h : ∀ d, Function.minimalPeriod f d = 3) :
    Nat.card D = 3 * Nat.card (OrbitClass f) := by
  classical
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite (OrbitClass f)
  let _ (o : OrbitClass f) := Fintype.ofFinite {d // Peeling.orb f d = o}
  calc
    Nat.card D = ∑ o : OrbitClass f, Nat.card {d // Peeling.orb f d = o} :=
      Nat.card_eq_fintype_card.trans (card_eq_sum_faceDegree f)
    _ = _ := ?_
  have hs (o : OrbitClass f) : Nat.card {d // Peeling.orb f d = o} = 3 := by
    induction o using Quotient.inductionOn with
    | _ d => exact (cycle_card_orbit_fibre f d).trans ((cyclePeriod_card f d).symm.trans (h d))
  simp only [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [Nat.card_eq_fintype_card, Nat.mul_comm]
  simp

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

end Counts

/-- The properties of a side used to certify the resulting sphere map. -/
structure SideLaws {I : Type} {p : Perm I} {S : Set I}
    (T : StripSide p S) (c : Colour) (vertices : ℕ) : Prop where
  edge_involutive : ∀ d, T.edge (T.edge d) = d
  edge_fixedPointFree : ∀ d, T.edge d ≠ d
  closedHull : ∀ C : T.D ⊕ I → Prop,
    (∀ d, C (Sum.inl d) → C (Sum.inl (T.edge d))) →
    (∀ d, C d → C (T.vertex d)) → (∀ i, C (Sum.inr i)) → ∀ d, C (Sum.inl d)
  colours : ∀ d : T.D ⊕ I, Sum.elim T.κ (fun _ => c) (T.vertex d) = Sum.elim T.κ (fun _ => c) d
  baseColour : ∀ i : S, T.κ (T.edge (T.base i)) = c
  vertexCount : Nat.card (OrbitClass T.vertex) = vertices
  vertexFormula : 6 * vertices = Nat.card T.D + 2 * Nat.card S + 6
  innerTriangle : ∀ d, (∀ i : S, T.base i ≠ d) →
    ∃ e f : T.D, T.vertex (Sum.inl (T.edge d)) = Sum.inl e ∧
      T.vertex (Sum.inl (T.edge e)) = Sum.inl f ∧
      T.vertex (Sum.inl (T.edge f)) = Sum.inl d ∧ d ≠ e

theorem sideLaws_ofAttachment {D I : Type} [Finite D] [Finite I]
    {M : AMap D} {p : Perm I} {S : Set I} (A : Attachment M p S)
    (κ : D → Colour) (c : Colour) (hM : M.Valid) (hT : M.Tri)
    (hp : ∀ i j, p.SameCycle i j)
    (hc : ∀ d, κ (M.vertex d) = κ d) (hb : ∀ d, M.IsExt d → κ d = c) :
    SideLaws (StripSide.ofAttachment A κ) c (Nat.card (OrbitClass M.vertex)) := by
  let i := A.base.symm ⟨M.edge M.root, M.isExt_edge_root⟩
  have hn : S.Nonempty := ⟨i, i.2⟩
  refine ⟨hM.1, hM.2.1, fun _ => A.closed_hull hM.2.2.1 hn, A.colours κ c hc hb,
    ?_, A.card_vertices hp hn, ?_, ?_⟩
  · intro j
    change κ (M.edge (A.base j)) = c
    rw [← hc, ← M.face_apply]
    exact hb _ ((M.isExt_face_iff _).mpr (A.base j).2)
  · rw [Nat.card_congr A.base]
    exact vertex_count_formula M hM hT
  · intro d hd
    change ∀ i : S, (A.base i : D) ≠ d at hd
    have hne : ¬ M.IsExt d := fun he =>
      hd (A.base.symm ⟨d, he⟩) (congrArg Subtype.val (A.base.apply_symm_apply ⟨d, he⟩))
    obtain ⟨hcycle, heq, _, _⟩ := Peeling.deg_three M.face d (M.tri_iff.mp hT d hne)
    have h₁ : ¬ M.IsExt (M.face d) := fun h => hne ((M.isExt_face_iff d).mp h)
    have h₂ : ¬ M.IsExt (M.face (M.face d)) := fun h =>
      h₁ ((M.isExt_face_iff (M.face d)).mp h)
    refine ⟨M.face d, M.face (M.face d), A.attach_inside _ h₁,
      A.attach_inside _ h₂, ?_, heq.symm⟩
    change A.attach (Sum.inl (M.edge (M.face (M.face d)))) = Sum.inl d
    have hn' : ¬ M.IsExt (M.face (M.face (M.face d))) := by rwa [hcycle]
    exact (A.attach_inside _ hn').trans (congrArg Sum.inl hcycle)

theorem card_orbit_transitive {I : Type} (p : Perm I) (i₀ : I) (hs : ∀ i j, p.SameCycle i j) :
    Nat.card (OrbitClass p) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨Peeling.orb p i₀⟩⟩
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact Quotient.sound (hs x y)

theorem sideLaws_ofVertex {I : Type} [Finite I] (p : Perm I) (S : Set I) (i₀ : I)
    (hS : ∀ i, i ∉ S) (hp : ∀ i j, p.SameCycle i j) (c : Colour) :
    SideLaws (StripSide.ofVertex p S hS) c 1 := by
  refine ⟨fun d => d.elim, fun d => d.elim, fun _ _ _ _ d => d.elim, ?_,
    fun i => (hS i i.2).elim, ?_, ?_, fun d => d.elim⟩
  · rintro (d | i)
    · exact d.elim
    · rfl
  · have hcard : Nat.card (OrbitClass (Equiv.sumCongr (Equiv.refl Empty) p)) =
        Nat.card (OrbitClass p) := by
      apply Peeling.card_orbit_conj (Equiv.emptySum Empty I)
      intro x
      cases x with
      | inl x => exact x.elim
      | inr x => rfl
    exact hcard.trans (card_orbit_transitive p i₀ hp)
  · let _ : IsEmpty S := ⟨fun i => hS i i.2⟩
    change 6 * 1 = Nat.card Empty + 2 * Nat.card S + 6
    simp

theorem sideOfHull_laws {I : Type} [Finite I] (p : Perm I) (S : Set I) (i₀ : I)
    (hp : ∀ i j, p.SameCycle i j) (h : BallType Colour) (hc : Nat.card S = h.shape.perimeter)
    (c : Colour) (hh : h.IsHullShaped c h.shape.perimeter) :
    SideLaws (sideOfHull p S i₀ hp h hc) c h.shape.totalVertexCount := by
  rcases h with ⟨shape, κ⟩
  cases shape with
  | none =>
    rw [show (⟨none, κ⟩ : BallType Colour).shape = none from rfl, LibraryBridge.totalVertexCount_none]
    have hS (i : I) (hi : i ∈ S) : False := by
      let _ : Nonempty S := ⟨⟨i, hi⟩⟩
      exact Nat.card_pos.ne' (hc.trans LibraryBridge.perimeter_none)
    exact sideLaws_ofVertex p S i₀ hS hp c
  | some T =>
    rcases T with ⟨m, M⟩
    let R := chosenRaw M
    have hR : BoundaryMap.ofRaw R = M := Function.surjInv_eq _ _
    have ht : ExposureBoundaryMap.totalVertexCount (some ⟨m, M⟩) =
        Nat.card (OrbitClass (toA R).vertex) := by
      rw [← hR, ExposureBoundaryMap.totalVertexCount_some_ofRaw]
      rfl
    change SideLaws _ c (ExposureBoundaryMap.totalVertexCount (some ⟨m, M⟩))
    rw [ht]
    rcases hh with hh | hh
    · cases hh.1
    have htri : R.IsTriangulation := by
      rw [← BoundaryMap.isTriangulation_ofRaw, hR]
      exact hh.1
    have hκ (d : Fin (2 * m)) : κ (R.rotation.vertex d) = κ d :=
      hh.2.2.1 d (Set.mem_univ _)
    have hbd (d : Fin (2 * m)) (hd : (toA R).IsExt d) : κ d = c := by
      obtain ⟨k, hk⟩ := hd.exists_nat_pow_eq
      rw [← hk, Equiv.Perm.coe_pow]
      exact hh.2.2.2 R.rootDart rfl k
    exact sideLaws_ofAttachment _ κ c (toA_valid R) ((toA_tri R).mp htri) hp hκ hbd

section Valid

variable {I : Type} [Finite I] (s : Perm I) (letter : I → Colour)
variable (W : StripSide s.symm (whiteCuts s letter)) (B : StripSide s (blackCuts letter))
variable (i₀ : I) {vW vB : ℕ}

omit [Finite I] in
theorem strip_face_periods (hW : SideLaws W .white vW) (hB : SideLaws B .black vB) :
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

theorem cuts_count :
    Nat.card (whiteCuts s letter) + Nat.card (blackCuts letter) = Nat.card I := by
  classical
  let e : whiteCuts s letter ≃ {i : I // letter i = .white} :=
    Equiv.subtypeEquiv s.symm (fun _ => Iff.rfl)
  let e' : blackCuts letter ≃ {i : I // ¬ letter i = .white} :=
    Equiv.subtypeEquivRight (fun i => by cases h : letter i <;> simp [blackCuts, h])
  rw [Nat.card_congr e, Nat.card_congr e', ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

/-- The glued rotation is connected and satisfies the genus-zero Euler equation. -/
theorem strip_valid (hs : ∀ i j, s.SameCycle i j)
    (hW : SideLaws W .white vW) (hB : SideLaws B .black vB) :
    (stripMap s letter W B i₀).Valid := by
  let M := stripMap s letter W B i₀
  refine ⟨?_, ?_, strip_connected s letter W B i₀ hs hW.closedHull hB.closedHull, ?_⟩
  · rintro ((d | i) | (d | i))
    · exact congrArg (Sum.inl ∘ Sum.inl) (hW.edge_involutive d)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (hB.edge_involutive d)
    · rfl
  · rintro ((d | i) | (d | i)) h
    · exact hW.edge_fixedPointFree d (Sum.inl.inj (Sum.inl.inj h))
    · exact Sum.inr_ne_inl h
    · exact hB.edge_fixedPointFree d (Sum.inl.inj (Sum.inr.inj h))
    · exact Sum.inl_ne_inr h
  · have hface := face_count_formula M.face (strip_face_periods s letter W B i₀ hW hB)
    have hvertex : Nat.card (OrbitClass M.vertex) = vW + vB :=
      (Peeling.card_orbit_sumCongr _ _).trans (congrArg₂ (· + ·) hW.vertexCount hB.vertexCount)
    have hd : Nat.card (StripDart s letter W B) = Nat.card W.D + Nat.card B.D + 2 * Nat.card I := by
      change Nat.card ((W.D ⊕ I) ⊕ (B.D ⊕ I)) = _
      repeat rw [Nat.card_sum]
      omega
    have hn := cuts_count s letter
    have ha := hW.vertexFormula
    have hb := hB.vertexFormula
    change 2 * (Nat.card (OrbitClass M.vertex) + Nat.card (OrbitClass M.face)) = _
    rw [hvertex]
    omega

end Valid

section Output

variable {D : Type} [Finite D] (M : AMap D) (hv : M.Valid) (κ : D → Colour)

def outputMap : DartMap D Colour := ⟨Set.univ, M.edge, M.vertex, κ, some M.root⟩

theorem chosen_iso : AIso M (toA (chosenRaw (realize M hv).2)) := by
  apply (realize_eq_mk_iff hv _).mp
  have h := Function.surjInv_eq BoundaryMap.ofRaw_surjective (realize M hv).2
  change realize M hv = ⟨(realize M hv).1, BoundaryMap.ofRaw (chosenRaw (realize M hv).2)⟩
  rw [show BoundaryMap.ofRaw (chosenRaw (realize M hv).2) = (realize M hv).2 from h]

def outputNumbering : D ≃ Fin (2 * (realize M hv).1) := (chosen_iso M hv).choose

def outputColour : Fin (2 * (realize M hv).1) → Colour := κ ∘ (outputNumbering M hv).symm

/-- Transport the decorations to the chosen representative of the quotient map. -/
def toBall : BallType Colour := ⟨some (realize M hv), outputColour M hv κ⟩

theorem toBall_iso :
    (DartMap.ofRawMap (chosenRaw (realize M hv).2) (outputColour M hv κ)).IsIsomorphic
      (outputMap M κ) := by
  let e := outputNumbering M hv
  obtain ⟨he, hvertex, hroot⟩ := (chosen_iso M hv).choose_spec
  change (DartMap.ofRawMap (chosenRaw (realize M hv).2) (κ ∘ e.symm)).IsIsomorphic
    (outputMap M κ)
  refine ⟨e.symm, ⟨fun _ _ => Set.mem_univ _, e.symm.injective.injOn, ?_⟩, ?_, ?_⟩
  · intro d _
    exact ⟨e d, Set.mem_univ _, e.symm_apply_apply d⟩
  · change some (e.symm (chosenRaw (realize M hv).2).rootDart) = some M.root
    exact congrArg some (e.symm_apply_eq.mpr hroot.symm)
  · intro d _
    refine ⟨?_, ?_, rfl⟩
    · change e.symm ((chosenRaw (realize M hv).2).rotation.edge d) = M.edge (e.symm d)
      apply e.injective
      rw [e.apply_symm_apply]
      exact ((he (e.symm d)).trans (congrArg (chosenRaw (realize M hv).2).rotation.edge
        (e.apply_symm_apply d))).symm
    · change e.symm ((chosenRaw (realize M hv).2).rotation.vertex d) = M.vertex (e.symm d)
      apply e.injective
      rw [e.apply_symm_apply]
      exact ((hvertex (e.symm d)).trans (congrArg (chosenRaw (realize M hv).2).rotation.vertex
        (e.apply_symm_apply d))).symm

theorem toBall_sphere (hface : ∀ d, Function.minimalPeriod M.face d = 3) :
    IsSphereTriangulation (toBall M hv κ).shape := by
  have hd (d : D) : Nat.card {e // M.face.SameCycle d e} = 3 :=
    (cyclePeriod_card M.face d).symm.trans (hface d)
  refine ⟨(realize_tri hv).mpr (M.tri_iff.mpr (fun d _ => hd d)), ?_⟩
  change ExposureBoundaryMap.perimeter (some (realize M hv)) = 3
  exact (LibraryBridge.perimeter_some _).trans ((realize_perimeter hv).trans (hd (M.edge M.root)))

theorem toBall_vertexCount :
    (toBall M hv κ).shape.totalVertexCount = Nat.card (OrbitClass M.vertex) := by
  change ExposureBoundaryMap.totalVertexCount (some ⟨_, BoundaryMap.ofRaw (toRaw hv)⟩) = _
  rw [ExposureBoundaryMap.totalVertexCount_some_ofRaw]
  exact ((aiso_toRaw hv).card_vertex).symm

end Output

theorem hull_perimeter {h : BallType Colour} {c : Colour} {n : ℕ}
    (hh : h.IsHullShaped c n) : h.shape.perimeter = n := by
  rcases hh with ⟨he, rfl⟩ | ⟨_, hp, _, _⟩
  · rw [he, LibraryBridge.perimeter_none]
  · exact hp

/-- The nonempty words for which necklace gluing is defined. -/
structure Compatible (h₁ h₂ : BallType Colour) (w : List Colour) : Prop where
  positive : 0 < w.length
  whiteHull : h₁.IsHullShaped .white h₁.shape.perimeter
  blackHull : h₂.IsHullShaped .black h₂.shape.perimeter
  whiteCount : w.count .white = h₁.shape.perimeter
  blackCount : w.count .black = h₂.shape.perimeter

section Assemble

variable {h₁ h₂ : BallType Colour} {w : List Colour} (h : Compatible h₁ h₂ w)

abbrev leftSide := wordWhiteSide h₁ w h.positive h.whiteCount
abbrev rightSide := wordBlackSide h₂ w h.positive h.blackCount
abbrev startIndex : Fin w.length := ⟨0, h.positive⟩

theorem left_laws : SideLaws (leftSide h) .white h₁.shape.totalVertexCount :=
  sideOfHull_laws _ _ _ _ _ _ _ h.whiteHull

theorem right_laws : SideLaws (rightSide h) .black h₂.shape.totalVertexCount :=
  sideOfHull_laws _ _ _ _ _ _ _ h.blackHull

abbrev assembledMap := stripMap (wordTurn w) (wordLetter w) (leftSide h) (rightSide h) (startIndex h)
abbrev assembledColour := stripColour (wordTurn w) (wordLetter w) (leftSide h) (rightSide h)
abbrev assembledDartMap := stripDartMap (wordTurn w) (wordLetter w) (leftSide h) (rightSide h) (startIndex h)

theorem assembled_valid : (assembledMap h).Valid :=
  strip_valid _ _ _ _ _ turn_transitive (left_laws h) (right_laws h)

def assemble : BallType Colour :=
  toBall (assembledMap h) (assembled_valid h) (assembledColour h)

theorem assemble_spec :
    (assemble h).IsColouredTriangulation ∧ (assemble h).IsNice ∧
      (assemble h).necklaceWord = w ∧
      (assemble h).whitePerimeter = (w.count .white : ℕ∞) ∧
      (assemble h).blackPerimeter = (w.count .black : ℕ∞) ∧
      (assemble h).shape.totalVertexCount = h₁.shape.totalVertexCount + h₂.shape.totalVertexCount := by
  let F := realize (assembledMap h) (assembled_valid h)
  let κ := outputColour (assembledMap h) (assembled_valid h) (assembledColour h)
  let R := chosenRaw F.2
  let X := DartMap.ofRawMap R κ
  have hiso : X.IsIsomorphic (assembledDartMap h) := toBall_iso _ _ _
  have hX := DartMap.ofRawMap_isWellFormed R κ
  have hvc : X.IsVertexColouring := (hiso.isVertexColouring_iff hX).mpr
    (strip_vertexColour _ _ _ _ _ (left_laws h).colours (right_laws h).colours)
  have hn : X.IsNice := (hiso.isNice_iff hX).mpr (strip_nice _ _ _ _ _)
  have hw : X.necklaceWord = w := (hiso.necklaceWord_eq hX).trans
    (strip_necklaceWord _ _ _ _ (right_laws h).baseColour)
  have ht : (assemble h).IsColouredTriangulation := ⟨
    toBall_sphere _ _ _ (strip_face_periods _ _ _ _ _ (left_laws h) (right_laws h)), hvc⟩
  have hct : X.IsColTri :=
    BallType.IsColouredTriangulation.isColTri (M := F.2) (κ := κ) ht
  have hr : X.root = some R.rootDart := rfl
  have hp : Function.minimalPeriod X.interfaceNext R.rootDart = w.length := by
    simpa [DartMap.necklaceWord, hr] using congrArg List.length hw
  obtain ⟨hwhite, hblack⟩ := X.necklaceWord_count hct hn hr (hp ▸ h.positive)
  rw [hw] at hwhite hblack
  refine ⟨ht, hn, hw, hwhite.symm, hblack.symm, ?_⟩
  exact (toBall_vertexCount _ _ _).trans ((Peeling.card_orbit_sumCongr _ _).trans
    (congrArg₂ (· + ·) (left_laws h).vertexCount (right_laws h).vertexCount))

end Assemble

/-- Glue the hulls to the necklace. The root is the first white-to-black interface
dart. For data outside the domain of compatible nonempty words and hulls the
function returns the vertex map. -/
def glueNecklace (h₁ h₂ : BallType Colour) (w : List Colour) : BallType Colour := by
  classical
  exact if h : Compatible h₁ h₂ w then assemble h else ⟨none, ()⟩

/-- Hull shapes and letter counts give compatible gluing data. -/
theorem compatible_of_words {n m : ℕ} (hnm : 0 < n + m) {h₁ h₂ : BallType Colour}
    {w : List Colour} (h1 : h₁.IsHullShaped .white n) (h2 : h₂.IsHullShaped .black m)
    (hw : w ∈ necklaceWords n m) : Compatible h₁ h₂ w := by
  change w.count .white = n ∧ w.count .black = m at hw
  have hn : w.length = n + m := by
    have hk := cuts_count (wordTurn w) (wordLetter w)
    rw [count_whiteCuts, count_blackCuts, hw.1, hw.2] at hk
    simpa using hk.symm
  have h1p := hull_perimeter h1
  have h2p := hull_perimeter h2
  exact
    ⟨hn.symm ▸ hnm, by simpa [h1p] using h1, by simpa [h2p] using h2,
      hw.1.trans h1p.symm, hw.2.trans h2p.symm⟩

theorem glueNecklace_spec {n m : ℕ} (hnm : 0 < n + m) {h₁ h₂ : BallType Colour}
    {w : List Colour} (h1 : h₁.IsHullShaped .white n) (h2 : h₂.IsHullShaped .black m)
    (hw : w ∈ necklaceWords n m) :
    (glueNecklace h₁ h₂ w).IsColouredTriangulation ∧ (glueNecklace h₁ h₂ w).IsNice ∧
      (glueNecklace h₁ h₂ w).necklaceWord = w ∧
      (glueNecklace h₁ h₂ w).whitePerimeter = (n : ℕ∞) ∧
      (glueNecklace h₁ h₂ w).blackPerimeter = (m : ℕ∞) ∧
      (glueNecklace h₁ h₂ w).shape.totalVertexCount =
        h₁.shape.totalVertexCount + h₂.shape.totalVertexCount := by
  have hc := compatible_of_words hnm h1 h2 hw
  change w.count .white = n ∧ w.count .black = m at hw
  simpa only [glueNecklace, dite_eq_left hc, hw.1, hw.2] using assemble_spec hc

end PercolationLooptrees.Proofs.NecklaceGlue
