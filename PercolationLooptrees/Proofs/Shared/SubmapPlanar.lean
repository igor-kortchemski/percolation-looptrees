module

public import PercolationLooptrees.Defs.LocalMaps
public import BGW.RandomMaps.Scoop
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Set.Card

/-!
# Submap planarity (DM-3)

An edge-closed set `S` of darts of a library map (a connected genus-zero rotation system) which is
connected in the induced map (rotation = first return of the rotation to `S`) carries again a
library map: `DartMap.exists_isIsoTo_restrict_ofRawMap`. Corollary: the balls of a library map are
library maps (`DartMap.exists_isIsoTo_ball_ofRawMap`).

Proof. The induced map is connected by hypothesis, so it satisfies Euler's inequality
`2 (V + F) ≤ #darts + 4` (library). For the converse inequality, let `σ` be the rotation and `α` the
edge involution, and for an edge-closed set `T` let `α̂_T` be `α` on `T` and the identity elsewhere,
`ψ_T = σ ∘ α̂_T`. The induced rotation on `T` is the first return of `σ` to `T`, and the induced
face permutation is the first return of `ψ_T` to `T` (`firstReturn_face`), so the numbers of
vertices and faces of the submap on `T` are the numbers of orbits of `σ` and of `ψ_T` meeting `T`.
Adding to `T` an edge `{a, α a}` with `a` at a vertex of `T` multiplies `ψ_T` by the transposition
`(a α a)`, which changes its number of orbits by exactly one, and a case analysis shows that
`2 (V + F) - #T` does not increase (`eulerQ_insert_le`). Starting from `T = S` and adding edges up to
all darts (connectedness of the ambient map) gives `2 (V_S + F_S) - #S ≥ 2 (V + F) - 2m = 4`.

The orbit-counting lemmas for transpositions are copied from the private part of the library
module `BGW.RandomMaps.ScoopAuxEulerOrbits`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Equiv Equiv.Perm

namespace PercolationLooptrees.Proofs

namespace SubmapPlanar

/-! ### Orbit classes -/

section OrbitClassBasics

variable {D : Type*}

/-- The orbit class of `x` under the permutation `f`. -/
def orb (f : Perm D) (x : D) : OrbitClass f := Quotient.mk _ x

theorem orb_eq {f : Perm D} {x y : D} (h : f.SameCycle x y) : orb f x = orb f y :=
  Quotient.sound h

theorem sameCycle_of_orb_eq {f : Perm D} {x y : D} (h : orb f x = orb f y) :
    f.SameCycle x y :=
  Quotient.exact h

theorem orb_surjective (f : Perm D) : Function.Surjective (orb f) := by
  intro o
  induction o using Quotient.inductionOn with
  | _ x => exact ⟨x, rfl⟩

/-- Permutations conjugate through an equivalence have the same number of orbits. -/
theorem card_orbitClass_congr {E : Type*} [Finite D] (e : D ≃ E) {f : Perm D} {g : Perm E}
    (h : ∀ d, e (f d) = g (e d)) : Nat.card (OrbitClass f) = Nat.card (OrbitClass g) := by
  have : Finite E := Finite.of_equiv D e
  have hpow : ∀ (n : ℕ) (d : D), e ((f ^ n) d) = (g ^ n) (e d) := by
    intro n
    induction n with
    | zero => intro d; simp
    | succ n ih => intro d; rw [pow_succ', mul_apply, h, ih, pow_succ', mul_apply]
  have key : ∀ a b, f.SameCycle a b ↔ g.SameCycle (e a) (e b) := by
    intro a b
    constructor
    · intro hab
      obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
      exact ⟨n, by rw [zpow_natCast, hpow]⟩
    · intro hab
      obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
      refine ⟨n, ?_⟩
      apply e.injective
      rw [zpow_natCast, hpow, hn]
  exact Nat.card_congr (Quotient.congr e key)

end OrbitClassBasics

/-! ### Orbit counts and transpositions (copied from `BGW.RandomMaps.ScoopAuxEulerOrbits`) -/

section SwapCount

variable {D : Type*} [Fintype D] [DecidableEq D]

private def cyclePoint (f : Perm D) (c : f.cycleFactorsFinset) : D :=
  (mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support.choose

private theorem cyclePoint_mem (f : Perm D) (c : f.cycleFactorsFinset) :
    cyclePoint f c ∈ (c : Perm D).support :=
  (mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support.choose_spec

private noncomputable def orbitClassCycleEquiv (f : Perm D) :
    OrbitClass f ≃ f.cycleFactorsFinset ⊕ Function.fixedPoints f := by
  let toFun : OrbitClass f → f.cycleFactorsFinset ⊕ Function.fixedPoints f :=
    Quotient.lift (fun d => if hd : f d = d then Sum.inr ⟨d, hd⟩ else
      Sum.inl ⟨f.cycleOf d, cycleOf_mem_cycleFactorsFinset_iff.mpr
        (mem_support.mpr hd)⟩) (by
        intro a b hab
        have hfix : f a = a ↔ f b = b := hab.apply_eq_self_iff
        by_cases ha : f a = a
        · have hb : f b = b := hfix.mp ha
          simp only [ha, hb, dite_true]
          exact congrArg Sum.inr (Subtype.ext (hab.eq_of_left ha))
        · have hb : f b ≠ b := fun h => ha (hfix.mpr h)
          simp only [ha, hb, dite_false]
          exact congrArg Sum.inl (Subtype.ext hab.cycleOf_eq))
  let fromFun : f.cycleFactorsFinset ⊕ Function.fixedPoints f → OrbitClass f
    | Sum.inl c => orb f (cyclePoint f c)
    | Sum.inr d => orb f d.1
  refine ⟨toFun, fromFun, ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ d =>
      by_cases hd : f d = d
      · simp only [fromFun, toFun, orb, Quotient.lift_mk, hd, dite_true]
      · have hmem : f.cycleOf d ∈ f.cycleFactorsFinset :=
          cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hd)
        simp only [fromFun, toFun, orb, Quotient.lift_mk, hd, dite_false]
        have hp := cyclePoint_mem f ⟨f.cycleOf d, hmem⟩
        change Quotient.mk _ (cyclePoint f _) = Quotient.mk _ d
        apply Quotient.sound
        exact (mem_support_cycleOf_iff.mp hp).1.symm
  · intro x
    cases x with
    | inl c =>
      have hc := (mem_support.mp (cyclePoint_mem f c))
      have heq : f.cycleOf (cyclePoint f c) = c :=
        (cycle_is_cycleOf (cyclePoint_mem f c) c.2).symm
      have hnon : f (cyclePoint f c) ≠ cyclePoint f c := by
        rw [← cycleOf_apply_self f (cyclePoint f c), heq]
        exact hc
      simp only [fromFun, toFun, orb, Quotient.lift_mk, hnon, dite_false, heq]
    | inr d =>
      have hd : f d.1 = d.1 := d.2
      simp only [fromFun, toFun, orb, Quotient.lift_mk, hd, dite_true]

private theorem card_orbitClass (f : Perm D) :
    Nat.card (OrbitClass f) = f.cycleType.card + Fintype.card (Function.fixedPoints f) := by
  rw [Nat.card_congr (orbitClassCycleEquiv f), Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, cycleType,
    Multiset.card_map, Finset.card]

private theorem card_fixedPoints_add_cycleType_sum (f : Perm D) :
    Fintype.card (Function.fixedPoints f) + f.cycleType.sum = Fintype.card D := by
  have h := card_fixedPoints f
  have hs := sum_cycleType_le f
  omega

variable [Finite D]

omit [Fintype D] [Finite D] in
private theorem swapMul_apply (f : Perm D) (a b x : D) :
    (Equiv.swap a b * f) x = if f x = a then b else if f x = b then a else f x := by
  simp only [mul_apply, Equiv.swap_apply_def]

omit [Fintype D] [Finite D] in
private theorem sameCycle_step_swapMul_same {f : Perm D} {a b : D}
    (hab : f.SameCycle a b) (x : D) : f.SameCycle x ((Equiv.swap a b * f) x) := by
  by_cases hxa : f x = a
  · simp only [swapMul_apply, hxa, ite_true]
    exact ((sameCycle_apply_right.mpr (SameCycle.refl f x)).trans (hxa.sameCycle f)).trans hab
  · by_cases hxb : f x = b
    · have hba : b ≠ a := fun h => hxa (hxb.trans h)
      simp only [swapMul_apply, hxb, hba, ite_false, ite_true]
      exact ((sameCycle_apply_right.mpr (SameCycle.refl f x)).trans
        (hxb.sameCycle f)).trans hab.symm
    · simp only [swapMul_apply, hxa, hxb, ite_false]
      exact sameCycle_apply_right.mpr (SameCycle.refl f x)

omit [Fintype D] in
private theorem sameCycle_swapMul_imp_sameCycle {f : Perm D} {a b : D}
    (hab : f.SameCycle a b) {x y : D} (hxy : (Equiv.swap a b * f).SameCycle x y) :
    f.SameCycle x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n generalizing x with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    exact ih.trans (sameCycle_step_swapMul_same hab _)

omit [Fintype D] in
private theorem sameCycle_swapMul_of_outside {f : Perm D} {a b x y : D}
    (hxa : ¬f.SameCycle x a) (hxb : ¬f.SameCycle x b) (hxy : f.SameCycle x y) :
    (Equiv.swap a b * f).SameCycle x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n generalizing x with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    have hzs : f.SameCycle x ((f ^ n) x) := (SameCycle.refl f x).pow_left.symm
    have hzn : (Equiv.swap a b * f) ((f ^ n) x) = f ((f ^ n) x) := by
      by_cases ha : f ((f ^ n) x) = a
      · exfalso
        exact hxa (hzs.trans
          ((sameCycle_apply_right.mpr (SameCycle.refl f _)).trans (ha.sameCycle f)))
      · by_cases hb : f ((f ^ n) x) = b
        · exfalso
          exact hxb (hzs.trans
            ((sameCycle_apply_right.mpr (SameCycle.refl f _)).trans (hb.sameCycle f)))
        · simp [swapMul_apply, ha, hb]
    exact (ih hxa hxb).trans <| by
      rw [← hzn]
      exact sameCycle_apply_right.mpr (SameCycle.refl _ _)

omit [Fintype D] in
private theorem sameCycle_swapMul_same_endpoints {f : Perm D} {a b x : D}
    (hax : f.SameCycle a x) :
    (Equiv.swap a b * f).SameCycle a x ∨ (Equiv.swap a b * f).SameCycle b x := by
  obtain ⟨n, rfl⟩ := hax.exists_nat_pow_eq
  clear hax
  induction n with
  | zero => exact Or.inl (SameCycle.refl _ _)
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    have hstep : (Equiv.swap a b * f) ((f ^ n) a) = f ((f ^ n) a) ∨
        f ((f ^ n) a) = a ∨ f ((f ^ n) a) = b := by
      by_cases hza : f ((f ^ n) a) = a
      · exact Or.inr (Or.inl hza)
      · by_cases hzb : f ((f ^ n) a) = b
        · exact Or.inr (Or.inr hzb)
        · exact Or.inl (by simp [swapMul_apply, hza, hzb])
    rcases ih with ih | ih <;> rcases hstep with heq | ha | hb
    · exact Or.inl (by simpa only [heq] using sameCycle_apply_right.mpr ih)
    · exact Or.inl (Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle a y) ha.symm)
        (SameCycle.refl _ _))
    · exact Or.inr (Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle b y) hb.symm)
        (SameCycle.refl _ _))
    · exact Or.inr (by simpa only [heq] using sameCycle_apply_right.mpr ih)
    · exact Or.inl (Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle a y) ha.symm)
        (SameCycle.refl _ _))
    · exact Or.inr (Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle b y) hb.symm)
        (SameCycle.refl _ _))

omit [Fintype D] in
private theorem sameCycle_swapMul_forward_first {f : Perm D} {a b x : D}
    (hab : ¬f.SameCycle a b) (hax : f.SameCycle a x) :
    (Equiv.swap a b * f).SameCycle a x := by
  obtain ⟨n, rfl⟩ := hax.exists_nat_pow_eq
  clear hax
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    have hzs : f.SameCycle a ((f ^ n) a) := (SameCycle.refl f a).pow_left.symm
    have hstep : (Equiv.swap a b * f) ((f ^ n) a) = f ((f ^ n) a) ∨
        f ((f ^ n) a) = a := by
      rw [swapMul_apply]
      by_cases hza : f ((f ^ n) a) = a
      · exact Or.inr hza
      · by_cases hzb : f ((f ^ n) a) = b
        · exact (hab (hzs.trans
            ((sameCycle_apply_right.mpr (SameCycle.refl f _)).trans (hzb.sameCycle f)))).elim
        · exact Or.inl (by simp [hza, hzb])
    rcases hstep with heq | ha
    · exact by simpa only [heq] using sameCycle_apply_right.mpr ih
    · exact Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle a y) ha.symm)
        (SameCycle.refl _ _)

omit [Fintype D] in
private theorem sameCycle_swapMul_join {f : Perm D} {a b : D} (hab : ¬f.SameCycle a b) :
    (Equiv.swap a b * f).SameCycle a b := by
  have hpa : (Equiv.swap a b * f) (f.symm a) = b := by simp [swapMul_apply]
  have hpa' : (Equiv.swap a b * f).SameCycle (f.symm a) b := by
    exact ((sameCycle_apply_right.mpr (SameCycle.refl (Equiv.swap a b * f) _)).trans
      (hpa.sameCycle (Equiv.swap a b * f)))
  have hpre : f.SameCycle a (f.symm a) :=
    sameCycle_symm_apply_right.mpr (SameCycle.refl _ _)
  exact (sameCycle_swapMul_forward_first hab hpre).trans hpa'

omit [Fintype D] in
private theorem sameCycle_swapMul_forward_second {f : Perm D} {a b x : D}
    (hab : ¬f.SameCycle a b) (hbx : f.SameCycle b x) :
    (Equiv.swap a b * f).SameCycle a x := by
  have hjoin := sameCycle_swapMul_join hab
  obtain ⟨n, rfl⟩ := hbx.exists_nat_pow_eq
  clear hbx
  induction n with
  | zero => exact hjoin
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    have hzs : f.SameCycle b ((f ^ n) b) := (SameCycle.refl f b).pow_left.symm
    have hstep : (Equiv.swap a b * f) ((f ^ n) b) = f ((f ^ n) b) ∨
        f ((f ^ n) b) = b := by
      rw [swapMul_apply]
      by_cases hzb : f ((f ^ n) b) = b
      · exact Or.inr hzb
      · by_cases hza : f ((f ^ n) b) = a
        · have hba : f.SameCycle b a := hzs.trans
            ((sameCycle_apply_right.mpr (SameCycle.refl f _)).trans (hza.sameCycle f))
          exact (hab hba.symm).elim
        · exact Or.inl (by simp [hza, hzb])
    rcases hstep with heq | hb
    · exact by simpa only [heq] using sameCycle_apply_right.mpr ih
    · exact Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle a y) hb.symm) hjoin

private theorem card_orbitClass_swapMul_le_of_sameCycle {f : Perm D} {a b : D}
    (hab : f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) ≤ Nat.card (OrbitClass f) + 1 := by
  let g := Equiv.swap a b * f
  let F : OrbitClass g → Option (OrbitClass f) := Quotient.lift
    (fun x => if g.SameCycle a x then some (orb f a) else
      if f.SameCycle a x then none else some (orb f x)) (by
      intro x y hxy
      change g.SameCycle x y at hxy
      have hf : f.SameCycle x y := sameCycle_swapMul_imp_sameCycle hab hxy
      have hg : g.SameCycle a x ↔ g.SameCycle a y :=
        ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
      have hf' : f.SameCycle a x ↔ f.SameCycle a y :=
        ⟨fun h => h.trans hf, fun h => h.trans hf.symm⟩
      simp only [hg, hf', orb_eq hf])
  have hF : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro heq
        by_cases hax : g.SameCycle a x
        · by_cases hay : g.SameCycle a y
          · exact orb_eq (hax.symm.trans hay)
          · by_cases hfy : f.SameCycle a y
            · simp [F, hax, hay, hfy] at heq
            · have hfa : f.SameCycle a y := sameCycle_of_orb_eq (by
                simpa [F, hax, hay, hfy] using heq)
              exact (hfy hfa).elim
        · by_cases hay : g.SameCycle a y
          · by_cases hfx : f.SameCycle a x
            · simp [F, hax, hay, hfx] at heq
            · have hfa : f.SameCycle a x := sameCycle_of_orb_eq (by
                simpa [F, hax, hay, hfx] using heq.symm)
              exact (hfx hfa).elim
          · by_cases hfx : f.SameCycle a x
            · have hbx := (sameCycle_swapMul_same_endpoints hfx).resolve_left hax
              by_cases hfy : f.SameCycle a y
              · have hby := (sameCycle_swapMul_same_endpoints hfy).resolve_left hay
                exact orb_eq (hbx.symm.trans hby)
              · simp [F, hax, hay, hfx, hfy] at heq
            · by_cases hfy : f.SameCycle a y
              · simp [F, hax, hay, hfx, hfy] at heq
              · have hxy : f.SameCycle x y := sameCycle_of_orb_eq (by
                  simpa [F, hax, hay, hfx, hfy] using heq)
                apply orb_eq
                apply sameCycle_swapMul_of_outside
                · exact fun h => hfx h.symm
                · exact fun h => hfx (hab.trans h.symm)
                · exact hxy
  calc
    Nat.card (OrbitClass g) ≤ Nat.card (Option (OrbitClass f)) :=
      Nat.card_le_card_of_injective F hF
    _ = Nat.card (OrbitClass f) + 1 := by simp

omit [Fintype D] [Finite D] in
private theorem sameCycle_swapMul_special_step {f : Perm D} {a b x : D} :
    (f.SameCycle a x ∨ f.SameCycle b x) ↔
      f.SameCycle a ((Equiv.swap a b * f) x) ∨
        f.SameCycle b ((Equiv.swap a b * f) x) := by
  rw [swapMul_apply]
  by_cases hxa : f x = a
  · have hx : f.SameCycle a x := by
      rw [← hxa]
      exact sameCycle_apply_left.mpr (SameCycle.refl f x)
    simp only [hxa, ite_true]
    exact ⟨fun _ => Or.inr (SameCycle.refl _ _), fun _ => Or.inl hx⟩
  · by_cases hxb : f x = b
    · have hx : f.SameCycle b x := by
        rw [← hxb]
        exact sameCycle_apply_left.mpr (SameCycle.refl f x)
      have hba : b ≠ a := fun h => hxa (hxb.trans h)
      simp only [hxb, hba, ite_false, ite_true]
      exact ⟨fun _ => Or.inl (SameCycle.refl _ _), fun _ => Or.inr hx⟩
    · simp only [hxa, hxb, ite_false]
      constructor <;> intro h
      · exact h.imp (fun hx => sameCycle_apply_right.mpr hx)
          (fun hx => sameCycle_apply_right.mpr hx)
      · exact h.imp (fun hx => sameCycle_apply_right.mp hx)
          (fun hx => sameCycle_apply_right.mp hx)

omit [Fintype D] [Finite D] in
private theorem sameCycle_swapMul_special_power {f : Perm D} {a b : D} (n : ℕ) (x : D) :
    (f.SameCycle a (((Equiv.swap a b * f) ^ n) x) ∨
      f.SameCycle b (((Equiv.swap a b * f) ^ n) x)) ↔
        (f.SameCycle a x ∨ f.SameCycle b x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hp : ((Equiv.swap a b * f) ^ (n + 1)) x =
        (Equiv.swap a b * f) (((Equiv.swap a b * f) ^ n) x) := by
      simp only [pow_succ', mul_apply]
    rw [hp]
    exact (sameCycle_swapMul_special_step (f := f) (a := a) (b := b)
      (x := ((Equiv.swap a b * f) ^ n) x)).symm.trans (ih x)

omit [Fintype D] [Finite D] in
private theorem sameCycle_swapMul_step_outside {f : Perm D} {a b x : D}
    (hx : ¬(f.SameCycle a x ∨ f.SameCycle b x)) :
    f.SameCycle x ((Equiv.swap a b * f) x) := by
  by_cases ha : f x = a
  · exfalso
    exact hx (Or.inl (((sameCycle_apply_right.mpr (SameCycle.refl f x)).trans
      (ha.sameCycle f)).symm))
  · by_cases hb : f x = b
    · exfalso
      exact hx (Or.inr (((sameCycle_apply_right.mpr (SameCycle.refl f x)).trans
        (hb.sameCycle f)).symm))
    · simp only [swapMul_apply, ha, hb, ite_false]
      exact sameCycle_apply_right.mpr (SameCycle.refl f x)

omit [Fintype D] in
private theorem sameCycle_swapMul_outside_iff {f : Perm D} {a b x y : D}
    (hx : ¬(f.SameCycle a x ∨ f.SameCycle b x)) :
    (Equiv.swap a b * f).SameCycle x y ↔ f.SameCycle x y := by
  constructor
  · intro hxy
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction n generalizing x with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ']
      rw [mul_apply]
      have hz : ¬(f.SameCycle a (((Equiv.swap a b * f) ^ n) x) ∨
          f.SameCycle b (((Equiv.swap a b * f) ^ n) x)) := by
        simpa only [sameCycle_swapMul_special_power] using hx
      exact (ih hx).trans (sameCycle_swapMul_step_outside hz)
  · exact sameCycle_swapMul_of_outside
      (fun h => hx (Or.inl h.symm)) (fun h => hx (Or.inr h.symm))

private theorem card_orbitClass_swapMul_le_of_not_sameCycle {f : Perm D} {a b : D}
    (hab : ¬f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) ≤ Nat.card (OrbitClass f) := by
  let g := Equiv.swap a b * f
  let Q : D → Prop := fun x => f.SameCycle a x ∨ f.SameCycle b x
  have hQpow (n : ℕ) (x : D) : Q ((g ^ n) x) ↔ Q x :=
    sameCycle_swapMul_special_power n x
  let F : OrbitClass g → OrbitClass f := Quotient.lift
    (fun x => if Q x then orb f a else orb f x) (by
      intro x y hxy
      change g.SameCycle x y at hxy
      obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
      have hq : Q ((g ^ n) x) ↔ Q y := by rw [hn]
      have hqxy : Q x ↔ Q y := (hQpow n x).symm.trans hq
      by_cases hx : Q x
      · have hy : Q y := hqxy.mp hx
        simp [hx, hy]
      · have hy : ¬Q y := fun h => hx (hqxy.mpr h)
        have hf : f.SameCycle x y :=
          (sameCycle_swapMul_outside_iff hx).mp hxy
        simp [hx, hy, orb_eq hf])
  have hF : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro heq
        by_cases hx : Q x
        · by_cases hy : Q y
          · have hgx : g.SameCycle a x := hx.elim
              (sameCycle_swapMul_forward_first hab)
              (sameCycle_swapMul_forward_second hab)
            have hgy : g.SameCycle a y := hy.elim
              (sameCycle_swapMul_forward_first hab)
              (sameCycle_swapMul_forward_second hab)
            exact orb_eq (hgx.symm.trans hgy)
          · exfalso
            apply hy
            left
            exact sameCycle_of_orb_eq (by simpa [F, hx, hy] using heq)
        · by_cases hy : Q y
          · exfalso
            apply hx
            left
            exact sameCycle_of_orb_eq (by simpa [F, hx, hy] using heq.symm)
          · apply orb_eq
            apply (sameCycle_swapMul_outside_iff hx).mpr
            exact sameCycle_of_orb_eq (by simpa [F, hx, hy] using heq)
  exact Nat.card_le_card_of_injective F hF

private theorem card_orbitClass_swapMul_le (f : Perm D) (a b : D) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) ≤ Nat.card (OrbitClass f) + 1 := by
  by_cases hab : f.SameCycle a b
  · exact card_orbitClass_swapMul_le_of_sameCycle hab
  · exact (card_orbitClass_swapMul_le_of_not_sameCycle hab).trans (Nat.le_add_right _ _)

private theorem card_orbitClass_le_swapMul_of_sameCycle {f : Perm D} {a b : D}
    (hab : f.SameCycle a b) : Nat.card (OrbitClass f) ≤
      Nat.card (OrbitClass (Equiv.swap a b * f)) := by
  let g := Equiv.swap a b * f
  let F : OrbitClass f → OrbitClass g := Quotient.lift
    (fun x => if f.SameCycle a x then orb g a else orb g x) (by
      intro x y hxy
      change f.SameCycle x y at hxy
      have hx : f.SameCycle a x ↔ f.SameCycle a y :=
        ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
      by_cases hax : f.SameCycle a x
      · have hay : f.SameCycle a y := hx.mp hax
        simp [hax, hay]
      · have hay : ¬f.SameCycle a y := fun h => hax (hx.mpr h)
        have hyx : g.SameCycle y x := sameCycle_swapMul_of_outside
          (fun h => hay h.symm) (fun h => hay (hab.trans h.symm)) hxy.symm
        simp [hax, hay, orb_eq hyx.symm])
  have hF : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro heq
        by_cases hax : f.SameCycle a x
        · by_cases hay : f.SameCycle a y
          · exact orb_eq (hax.symm.trans hay)
          · exfalso
            apply hay
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_of_orb_eq (by simpa [F, hax, hay] using heq)
        · by_cases hay : f.SameCycle a y
          · exfalso
            apply hax
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_of_orb_eq (by simpa [F, hax, hay] using heq.symm)
          · apply orb_eq
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_of_orb_eq (by simpa [F, hax, hay] using heq)
  exact Nat.card_le_card_of_injective F hF

omit [Finite D] in
private theorem sign_orbitClass (f : Perm D) :
    sign f = (-1 : ℤˣ) ^ (Fintype.card D + Nat.card (OrbitClass f)) := by
  have h := card_fixedPoints_add_cycleType_sum f
  have hexp : Fintype.card D + Nat.card (OrbitClass f) =
      f.cycleType.sum + f.cycleType.card + 2 * Fintype.card (Function.fixedPoints f) := by
    rw [card_orbitClass]
    omega
  rw [sign_of_cycleType, hexp]
  simp only [pow_add,
    (show Even (2 * Fintype.card (Function.fixedPoints f)) from
      ⟨Fintype.card (Function.fixedPoints f), by omega⟩).neg_one_pow, mul_one]

omit [Finite D] in
private theorem card_orbitClass_swapMul_ne {f : Perm D} {a b : D} (hab : a ≠ b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) ≠ Nat.card (OrbitClass f) := by
  intro hc
  have hs : sign (Equiv.swap a b * f) = -sign f := by simp [Perm.sign_mul, sign_swap hab]
  rw [sign_orbitClass, sign_orbitClass, hc] at hs
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (Fintype.card D + Nat.card (OrbitClass f))) with h | h
  · rw [h] at hs
    exact (show (1 : ℤˣ) ≠ -1 by decide) hs
  · rw [h] at hs
    exact (show (-1 : ℤˣ) ≠ 1 by decide) hs

omit [Fintype D] in
/-- Right multiplication by a transposition: same number of orbits as left multiplication. -/
theorem card_orbitClass_mul_swap (f : Perm D) (a b : D) :
    Nat.card (OrbitClass (f * swap a b)) = Nat.card (OrbitClass (swap a b * f)) :=
  card_orbitClass_congr (swap a b) (fun d => by simp only [mul_apply])

/-- Multiplying by a transposition adds at most one orbit. -/
theorem card_orbitClass_mul_swap_le (f : Perm D) (a b : D) :
    Nat.card (OrbitClass (f * swap a b)) ≤ Nat.card (OrbitClass f) + 1 := by
  rw [card_orbitClass_mul_swap]
  exact card_orbitClass_swapMul_le f a b

/-- Multiplying by the transposition of two distinct points of the same orbit splits the orbit. -/
theorem card_orbitClass_mul_swap_of_sameCycle {f : Perm D} {a b : D} (hab : a ≠ b)
    (h : f.SameCycle a b) :
    Nat.card (OrbitClass f) + 1 ≤ Nat.card (OrbitClass (f * swap a b)) := by
  rw [card_orbitClass_mul_swap]
  have h1 := card_orbitClass_le_swapMul_of_sameCycle h
  have h2 := card_orbitClass_swapMul_ne (f := f) hab
  omega

end SwapCount

/-! ### First returns -/

section FirstReturn

variable {D : Type}

theorem firstReturn_spec {f : D → D} {S : Set D} {x : D} (h : ∃ k : ℕ, f^[k + 1] x ∈ S) :
    ∃ k, 0 < k ∧ f^[k] x ∈ S ∧ (∀ j, 0 < j → j < k → f^[j] x ∉ S) ∧
      firstReturn f S x = f^[k] x := by
  classical
  unfold firstReturn
  rw [dite_eq_left h]
  refine ⟨Nat.find h + 1, Nat.succ_pos _, Nat.find_spec h, fun j hj hjk hjS => ?_, rfl⟩
  have hlt : j - 1 < Nat.find h := by omega
  have := Nat.find_min h hlt
  rw [Nat.sub_add_cancel hj] at this
  exact this hjS

theorem firstReturn_eq_iterate {f : D → D} {S : Set D} {x : D} {k : ℕ} (hk : 0 < k)
    (hS : f^[k] x ∈ S) (hmin : ∀ j, 0 < j → j < k → f^[j] x ∉ S) :
    firstReturn f S x = f^[k] x := by
  obtain ⟨k', hk', hS', hmin', heq⟩ := firstReturn_spec (f := f) (S := S) (x := x)
    ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩
  rw [heq]
  rcases lt_trichotomy k' k with h | h | h
  · exact absurd hS' (hmin k' hk' h)
  · rw [h]
  · exact absurd hS (hmin' k hk h)

theorem sameCycle_iterate (π : Perm D) (x : D) (k : ℕ) : π.SameCycle x ((⇑π)^[k] x) :=
  ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

theorem exists_iterate_succ_mem [Finite D] (π : Perm D) {S : Set D} {x : D} (hx : x ∈ S) :
    ∃ k : ℕ, (⇑π)^[k + 1] x ∈ S := by
  have : Fintype D := Fintype.ofFinite D
  classical
  refine ⟨orderOf π - 1, ?_⟩
  rw [Nat.sub_add_cancel (orderOf_pos π), ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  exact hx

theorem firstReturn_mem [Finite D] (π : Perm D) {S : Set D} {x : D} (hx : x ∈ S) :
    firstReturn π S x ∈ S := by
  obtain ⟨k, -, hkS, -, hk⟩ := firstReturn_spec (exists_iterate_succ_mem π hx)
  rw [hk]
  exact hkS

theorem sameCycle_firstReturn [Finite D] (π : Perm D) {S : Set D} {x : D} (hx : x ∈ S) :
    π.SameCycle x (firstReturn π S x) := by
  obtain ⟨k, -, -, -, hk⟩ := firstReturn_spec (exists_iterate_succ_mem π hx)
  rw [hk]
  exact sameCycle_iterate π x k

theorem firstReturn_injOn [Finite D] (π : Perm D) (S : Set D) :
    Set.InjOn (firstReturn π S) S := by
  intro x hx y hy hxy
  obtain ⟨i, hi, hiS, himin, hxi⟩ := firstReturn_spec (exists_iterate_succ_mem π hx)
  obtain ⟨j, hj, hjS, hjmin, hyj⟩ := firstReturn_spec (exists_iterate_succ_mem π hy)
  rw [hxi, hyj] at hxy
  rcases lt_trichotomy i j with h | h | h
  · have hx' : x = (⇑π)^[j - i] y := by
      apply π.injective.iterate i
      rw [hxy, ← Function.iterate_add_apply, Nat.add_sub_of_le h.le]
    exact absurd (hx' ▸ hx) (hjmin (j - i) (by omega) (by omega))
  · subst h
    exact π.injective.iterate i hxy
  · have hy' : y = (⇑π)^[i - j] x := by
      apply π.injective.iterate j
      rw [← hxy, ← Function.iterate_add_apply, Nat.add_sub_of_le h.le]
    exact absurd (hy' ▸ hy) (himin (i - j) (by omega) (by omega))

/-- The first-return permutation of `π` on `S` (the rotation induced on `S`). -/
def frPerm [Finite D] (π : Perm D) (S : Set D) : Perm S :=
  Equiv.ofBijective (fun x : S => (⟨firstReturn π S x, firstReturn_mem π x.2⟩ : S))
    (Finite.injective_iff_bijective.mp (fun x y hxy =>
      Subtype.ext (firstReturn_injOn π S x.2 y.2 (congrArg Subtype.val hxy))))

@[simp] theorem frPerm_apply [Finite D] (π : Perm D) (S : Set D) (x : S) :
    (frPerm π S x : D) = firstReturn π S x := rfl

theorem frPerm_iterate_coe [Finite D] (π : Perm D) (S : Set D) (k : ℕ) (x : S) :
    (((⇑(frPerm π S))^[k] x : S) : D) = (firstReturn π S)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', frPerm_apply, ih]

theorem sameCycle_frPerm_iff [Finite D] (π : Perm D) (S : Set D) (x y : S) :
    (frPerm π S).SameCycle x y ↔ π.SameCycle x y := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', mul_apply]
      refine ih.trans ?_
      rw [frPerm_apply]
      exact sameCycle_firstReturn π (((frPerm π S) ^ n) x).2
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    clear h
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have : x = y := Subtype.ext (by simpa using hn)
        rw [this]
      · obtain ⟨k, hk, -, hkmin, hfr⟩ := firstReturn_spec (exists_iterate_succ_mem π x.2)
        by_cases hkn : k ≤ n
        · have h1 : (π ^ (n - k)) (frPerm π S x : D) = y := by
            rw [frPerm_apply, hfr, ← Equiv.Perm.coe_pow, ← mul_apply, ← pow_add,
              Nat.sub_add_cancel hkn, hn]
          exact (sameCycle_apply_right.mpr (SameCycle.refl _ x)).trans
            (ih (n - k) (by omega) _ h1)
        · exfalso
          refine hkmin n hpos (by omega) ?_
          rw [← Equiv.Perm.coe_pow, hn]
          exact y.2

/-- The orbits of `π` meeting `S`. -/
def meetSet (π : Perm D) (S : Set D) : Set (OrbitClass π) := {o | ∃ x ∈ S, orb π x = o}

theorem mem_meetSet {π : Perm D} {S : Set D} {o : OrbitClass π} :
    o ∈ meetSet π S ↔ ∃ x ∈ S, orb π x = o := Iff.rfl

/-- The orbits of the first-return permutation are the orbits of `π` meeting `S`. -/
theorem card_orbitClass_frPerm [Finite D] (π : Perm D) (S : Set D) :
    Nat.card (OrbitClass (frPerm π S)) = (meetSet π S).ncard := by
  rw [← Nat.card_coe_set_eq]
  let F : OrbitClass (frPerm π S) → meetSet π S :=
    Quotient.lift (fun x : S => (⟨orb π x, mem_meetSet.mpr ⟨x, x.2, rfl⟩⟩ : meetSet π S)) (by
      intro x y hxy
      change (frPerm π S).SameCycle x y at hxy
      exact Subtype.ext (orb_eq ((sameCycle_frPerm_iff π S x y).mp hxy)))
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro o o'
    induction o using Quotient.inductionOn with
    | _ x =>
      induction o' using Quotient.inductionOn with
      | _ y =>
        intro h
        apply Quotient.sound
        exact (sameCycle_frPerm_iff π S x y).mpr (sameCycle_of_orb_eq (congrArg Subtype.val h))
  · rintro ⟨o, ho⟩
    obtain ⟨x, hx, rfl⟩ := mem_meetSet.mp ho
    exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩

theorem meetSet_univ (π : Perm D) : meetSet π Set.univ = Set.univ := by
  ext o
  obtain ⟨x, rfl⟩ := orb_surjective π o
  exact ⟨fun _ => trivial, fun _ => mem_meetSet.mpr ⟨x, trivial, rfl⟩⟩

/-- The darts whose `π`-orbit avoids `T`. -/
def avoidSet (π : Perm D) (T : Set D) : Set D := {x | ∀ n : ℕ, (π ^ n) x ∉ T}

theorem mem_avoidSet {π : Perm D} {T : Set D} {x : D} :
    x ∈ avoidSet π T ↔ ∀ n : ℕ, (π ^ n) x ∉ T := Iff.rfl

theorem compl_meetSet [Finite D] (π : Perm D) (T : Set D) :
    (meetSet π T)ᶜ = meetSet π (avoidSet π T) := by
  ext o
  obtain ⟨x, rfl⟩ := orb_surjective π o
  rw [Set.mem_compl_iff, mem_meetSet, mem_meetSet]
  constructor
  · intro h
    exact ⟨x, mem_avoidSet.mpr fun n hn =>
      h ⟨(π ^ n) x, hn, orb_eq (SameCycle.refl π x).pow_left⟩, rfl⟩
  · rintro ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    obtain ⟨n, hn⟩ := (sameCycle_of_orb_eq (hyx.trans hzx.symm)).exists_nat_pow_eq
    exact mem_avoidSet.mp hy n (hn ▸ hz)

theorem avoidSet_subset {π π' : Perm D} {T : Set D} (h : ∀ x ∉ T, π x = π' x) :
    avoidSet π T ⊆ avoidSet π' T := by
  intro x hx
  have hpow : ∀ n : ℕ, (π' ^ n) x = (π ^ n) x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', mul_apply]
      rw [ih, h _ (mem_avoidSet.mp hx n)]
  exact mem_avoidSet.mpr fun n => by rw [hpow]; exact mem_avoidSet.mp hx n

/-- Two permutations which agree off `T` have the same number of orbits avoiding `T`. -/
theorem ncard_compl_meetSet_eq [Finite D] {π π' : Perm D} {T : Set D}
    (h : ∀ x ∉ T, π x = π' x) : (meetSet π T)ᶜ.ncard = (meetSet π' T)ᶜ.ncard := by
  have hA : avoidSet π T = avoidSet π' T :=
    (avoidSet_subset h).antisymm (avoidSet_subset (fun x hx => (h x hx).symm))
  have hfr : frPerm π (avoidSet π' T) = frPerm π' (avoidSet π' T) := by
    ext x
    simp only [frPerm_apply]
    have hx := mem_avoidSet.mp x.2
    have hxT : (x : D) ∉ T := by simpa using hx 0
    have hmem : π' x ∈ avoidSet π' T := mem_avoidSet.mpr fun n => by
      rw [← mul_apply, ← pow_succ]
      exact hx (n + 1)
    have hmem' : π x ∈ avoidSet π' T := by rw [h _ hxT]; exact hmem
    rw [firstReturn_eq_iterate (k := 1) one_pos (by simpa using hmem')
        (fun j hj hj1 => absurd hj1 (by omega)),
      firstReturn_eq_iterate (k := 1) one_pos (by simpa using hmem)
        (fun j hj hj1 => absurd hj1 (by omega))]
    simp [h _ hxT]
  rw [compl_meetSet, compl_meetSet, ← card_orbitClass_frPerm, ← card_orbitClass_frPerm, hA, hfr]

theorem iterate_firstReturn_eq_of_forall_mem {f : D → D} {S : Set D} {x : D} (k : ℕ)
    (h : ∀ j ≤ k, f^[j] x ∈ S) : (firstReturn f S)^[k] x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega)),
      Function.iterate_succ_apply']
    have hk1 : f^[1] (f^[k] x) ∈ S := by
      have := h (k + 1) le_rfl
      rw [Function.iterate_succ_apply'] at this
      rwa [Function.iterate_one]
    rw [firstReturn_eq_iterate (k := 1) one_pos hk1 (fun j hj hj1 => absurd hj1 (by omega))]
    rfl

end FirstReturn

/-! ### Connectivity -/

section Connectivity

variable {E : Type*}

/-- One step along `α`, `σ` or their inverses. -/
def PermAdj (α σ : Perm E) (x y : E) : Prop :=
  y = α x ∨ y = α.symm x ∨ y = σ x ∨ y = σ.symm x

theorem permAdj_symm (α σ : Perm E) (x y : E) (h : PermAdj α σ x y) : PermAdj α σ y x := by
  unfold PermAdj at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · right; left; simp
  · left; simp
  · right; right; right; simp
  · right; right; left; simp

theorem reflTransGen_symm_of {r : E → E → Prop} (h : ∀ x y, r x y → r y x) {x y : E}
    (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (h _ _ hbc) ih

theorem reflTransGen_iterate (α σ : Perm E) (x : E) (k : ℕ) :
    Relation.ReflTransGen (PermAdj α σ) x ((⇑σ)^[k] x) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (Or.inr (Or.inr (Or.inl rfl)))

theorem rotationConnected_of_reflTransGen (α σ : Perm E)
    (h : ∀ x y, Relation.ReflTransGen (PermAdj α σ) x y) : RotationConnected α σ := by
  rw [rotationConnected_iff]
  intro d e
  have hde := h d e
  induction hde with
  | refl => exact ⟨[], by simp, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨gs, hgs, hfold⟩ := ih
    have key : ∀ g : Perm E, (g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) → c = g b →
        ∃ gs : List (Perm E), (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
          gs.foldl (fun x g => g x) d = c := by
      intro g hg hc
      refine ⟨gs ++ [g], fun g' hg' => ?_, ?_⟩
      · rcases List.mem_append.mp hg' with h' | h'
        · exact hgs g' h'
        · rw [List.mem_singleton.mp h']
          exact hg
      · rw [List.foldl_append, hfold, hc]
        rfl
    unfold PermAdj at hbc
    rcases hbc with h' | h' | h' | h'
    · exact key α (Or.inl rfl) h'
    · exact key α.symm (Or.inr (Or.inl rfl)) h'
    · exact key σ (Or.inr (Or.inr (Or.inl rfl))) h'
    · exact key σ.symm (Or.inr (Or.inr (Or.inr rfl))) h'

theorem exists_step_out {T : Set E} (gs : List (Perm E)) :
    ∀ d, d ∈ T → gs.foldl (fun x g => g x) d ∉ T → ∃ g ∈ gs, ∃ y ∈ T, g y ∉ T := by
  induction gs with
  | nil => intro d hd h; exact absurd hd h
  | cons g gs ih =>
    intro d hd h
    by_cases hg : g d ∈ T
    · obtain ⟨g', hg', y, hy, hy'⟩ := ih (g d) hg h
      exact ⟨g', by simp [hg'], y, hy, hy'⟩
    · exact ⟨g, by simp, d, hd, hg⟩

end Connectivity

/-! ### Euler monotonicity -/

section Euler

variable {D : Type}

open scoped Classical in
/-- `α̂_T` as a function: `α x` when `x` and `α x` lie in `T`, `x` otherwise. -/
def hatFun (α : Perm D) (T : Set D) (x : D) : D := if x ∈ T ∧ α x ∈ T then α x else x

theorem hatFun_of_mem {α : Perm D} {T : Set D} {x : D} (hx : x ∈ T) (hαx : α x ∈ T) :
    hatFun α T x = α x := by
  unfold hatFun
  rw [ite_eq_left ⟨hx, hαx⟩]

theorem hatFun_of_not_mem {α : Perm D} {T : Set D} {x : D} (hx : x ∉ T) :
    hatFun α T x = x := by
  unfold hatFun
  rw [ite_eq_right (fun h => hx h.1)]

theorem hatFun_hatFun {α : Perm D} (hα : ∀ x, α (α x) = x) (T : Set D) (x : D) :
    hatFun α T (hatFun α T x) = x := by
  by_cases hx : x ∈ T ∧ α x ∈ T
  · rw [hatFun_of_mem hx.1 hx.2, hatFun_of_mem hx.2 (by rw [hα]; exact hx.1), hα]
  · have hx' : hatFun α T x = x := by
      unfold hatFun
      rw [ite_eq_right hx]
    rw [hx', hx']

/-- `α̂_T`: the involution `α` on `T`, the identity off `T` (for `T` closed under `α`). -/
def hatPerm (α : Perm D) (hα : ∀ x, α (α x) = x) (T : Set D) : Perm D :=
  Function.Involutive.toPerm (hatFun α T) (hatFun_hatFun hα T)

/-- `ψ_T = σ ∘ α̂_T`; its first return to `T` is the face permutation of the submap on `T`. -/
def psi (σ α : Perm D) (hα : ∀ x, α (α x) = x) (T : Set D) : Perm D := σ * hatPerm α hα T

theorem psi_apply (σ α : Perm D) (hα : ∀ x, α (α x) = x) (T : Set D) (x : D) :
    psi σ α hα T x = σ (hatFun α T x) := rfl

/-- The faces of the submap on `T`: first returns of `ψ_T`. -/
theorem firstReturn_face [Finite D] (σ α : Perm D) (hα : ∀ x, α (α x) = x) {T : Set D}
    (hT : ∀ x ∈ T, α x ∈ T) {x : D} (hx : x ∈ T) :
    firstReturn σ T (α x) = firstReturn (psi σ α hα T) T x := by
  obtain ⟨k, hk, hkS, hkmin, hfr⟩ := firstReturn_spec (exists_iterate_succ_mem σ (hT x hx))
  have hiter : ∀ j, 0 < j → j ≤ k → (⇑(psi σ α hα T))^[j] x = (⇑σ)^[j] (α x) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjk
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp only [zero_add, Function.iterate_one, psi_apply, hatFun_of_mem hx (hT x hx)]
      · rw [Function.iterate_succ_apply', ih hpos (by omega),
          Function.iterate_succ_apply' (f := ⇑σ), psi_apply,
          hatFun_of_not_mem (hkmin j hpos (by omega))]
  rw [hfr, firstReturn_eq_iterate hk (by rw [hiter k hk le_rfl]; exact hkS)
    (fun j hj hjk => by rw [hiter j hj hjk.le]; exact hkmin j hj hjk), hiter k hk le_rfl]

/-- `2 (V_T + F_T) - #T`, with `V_T` and `F_T` the numbers of orbits of `σ` and of `ψ_T` meeting
`T` (the vertices and faces of the submap on `T`). -/
def eulerQ (σ α : Perm D) (hα : ∀ x, α (α x) = x) (T : Set D) : ℤ :=
  2 * (((meetSet σ T).ncard : ℤ) + (meetSet (psi σ α hα T) T).ncard) - T.ncard

variable [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem hatFun_insert (α : Perm D) (hα : ∀ x, α (α x) = x)
    {T : Set D} (hT : ∀ x ∈ T, α x ∈ T) {a : D} (ha : a ∉ T) (x : D) :
    hatFun α (insert a (insert (α a) T)) x = hatFun α T (swap a (α a) x) := by
  have hb : α a ∉ T := fun h => ha (by rw [← hα a]; exact hT _ h)
  by_cases hxa : x = a
  · rw [hxa, swap_apply_left, hatFun_of_not_mem hb,
      hatFun_of_mem (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))]
  · by_cases hxb : x = α a
    · rw [hxb, swap_apply_right, hatFun_of_not_mem ha,
        hatFun_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          (by rw [hα]; exact Set.mem_insert _ _), hα]
    · rw [swap_apply_of_ne_of_ne hxa hxb]
      by_cases hxT : x ∈ T
      · rw [hatFun_of_mem hxT (hT x hxT),
          hatFun_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxT))
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hT x hxT)))]
      · rw [hatFun_of_not_mem hxT, hatFun_of_not_mem (by simp [hxa, hxb, hxT])]

omit [Fintype D] in
theorem psi_insert (σ α : Perm D) (hα : ∀ x, α (α x) = x)
    {T : Set D} (hT : ∀ x ∈ T, α x ∈ T) {a : D} (ha : a ∉ T) :
    psi σ α hα (insert a (insert (α a) T)) = psi σ α hα T * swap a (α a) := by
  ext x
  rw [mul_apply, psi_apply, psi_apply, hatFun_insert α hα hT ha]

/-- **Euler monotonicity.** Adding an edge `{a, α a}` at a vertex of `T` does not increase
`2 (V + F) - #darts`. -/
theorem eulerQ_insert_le (σ α : Perm D) (hα : ∀ x, α (α x) = x) (hfix : ∀ x, α x ≠ x)
    {T : Set D} (hT : ∀ x ∈ T, α x ∈ T) {a : D} (ha : a ∉ T)
    (haT : ∃ y ∈ T, σ.SameCycle a y) :
    eulerQ σ α hα (insert a (insert (α a) T)) ≤ eulerQ σ α hα T := by
  have hb : α a ∉ T := fun h => ha (by rw [← hα a]; exact hT _ h)
  have hab : a ≠ α a := (hfix a).symm
  have hT' : ∀ x ∈ insert a (insert (α a) T), α x ∈ insert a (insert (α a) T) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | hx
    · rw [h]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rcases Set.mem_insert_iff.mp hx with h | hx
      · rw [h, hα]
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hT x hx))
  have hcard : (insert a (insert (α a) T)).ncard = T.ncard + 2 := by
    have h1 : (insert a (insert (α a) T)).ncard = (insert (α a) T).ncard + 1 :=
      Set.ncard_insert_of_notMem (by simp [hab, ha])
    have h2 : (insert (α a) T).ncard = T.ncard + 1 := Set.ncard_insert_of_notMem hb
    omega
  have hpsi := psi_insert σ α hα hT ha
  have hσT := Set.ncard_add_ncard_compl (meetSet σ T)
  have hσT' := Set.ncard_add_ncard_compl (meetSet σ (insert a (insert (α a) T)))
  have hψT := Set.ncard_add_ncard_compl (meetSet (psi σ α hα T) T)
  have hψT' := Set.ncard_add_ncard_compl
    (meetSet (psi σ α hα (insert a (insert (α a) T))) (insert a (insert (α a) T)))
  have hZT : (meetSet (psi σ α hα T) T)ᶜ.ncard = (meetSet σ T)ᶜ.ncard :=
    ncard_compl_meetSet_eq (fun x hx => by rw [psi_apply, hatFun_of_not_mem hx])
  have hZT' : (meetSet (psi σ α hα (insert a (insert (α a) T))) (insert a (insert (α a) T)))ᶜ.ncard
      = (meetSet σ (insert a (insert (α a) T)))ᶜ.ncard :=
    ncard_compl_meetSet_eq (fun x hx => by rw [psi_apply, hatFun_of_not_mem hx])
  have hc1 : Nat.card (OrbitClass (psi σ α hα (insert a (insert (α a) T)))) ≤
      Nat.card (OrbitClass (psi σ α hα T)) + 1 := by
    rw [hpsi]
    exact card_orbitClass_mul_swap_le _ _ _
  unfold eulerQ
  rw [hcard]
  by_cases hbT : ∃ y ∈ T, σ.SameCycle (α a) y
  · have hsub : (meetSet σ T)ᶜ ⊆ (meetSet σ (insert a (insert (α a) T)))ᶜ := by
      intro o ho
      rw [Set.mem_compl_iff] at ho ⊢
      intro ho'
      apply ho
      obtain ⟨y, hy, hyo⟩ := mem_meetSet.mp ho'
      rcases Set.mem_insert_iff.mp hy with h | hy
      · obtain ⟨y', hy', hay'⟩ := haT
        exact mem_meetSet.mpr ⟨y', hy', by rw [← hyo, h]; exact (orb_eq hay').symm⟩
      · rcases Set.mem_insert_iff.mp hy with h | hy
        · obtain ⟨y', hy', hby'⟩ := hbT
          exact mem_meetSet.mpr ⟨y', hy', by rw [← hyo, h]; exact (orb_eq hby').symm⟩
        · exact mem_meetSet.mpr ⟨y, hy, hyo⟩
    have hZ := Set.ncard_le_ncard hsub
    push_cast
    omega
  · have hsub : (meetSet σ T)ᶜ ⊆ (meetSet σ (insert a (insert (α a) T)))ᶜ ∪ {orb σ (α a)} := by
      intro o ho
      rw [Set.mem_compl_iff] at ho
      by_cases ho' : o ∈ meetSet σ (insert a (insert (α a) T))
      · right
        obtain ⟨y, hy, hyo⟩ := mem_meetSet.mp ho'
        rcases Set.mem_insert_iff.mp hy with h | hy
        · exfalso
          obtain ⟨y', hy', hay'⟩ := haT
          exact ho (mem_meetSet.mpr ⟨y', hy', by rw [← hyo, h]; exact (orb_eq hay').symm⟩)
        · rcases Set.mem_insert_iff.mp hy with h | hy
          · rw [Set.mem_singleton_iff, ← hyo, h]
          · exact absurd (mem_meetSet.mpr ⟨y, hy, hyo⟩) ho
      · left
        exact ho'
    have hZ : (meetSet σ T)ᶜ.ncard ≤ (meetSet σ (insert a (insert (α a) T)))ᶜ.ncard + 1 :=
      calc (meetSet σ T)ᶜ.ncard
          ≤ ((meetSet σ (insert a (insert (α a) T)))ᶜ ∪ {orb σ (α a)}).ncard :=
            Set.ncard_le_ncard hsub
        _ ≤ (meetSet σ (insert a (insert (α a) T)))ᶜ.ncard + ({orb σ (α a)} : Set _).ncard :=
            Set.ncard_union_le _ _
        _ = (meetSet σ (insert a (insert (α a) T)))ᶜ.ncard + 1 := by rw [Set.ncard_singleton]
    have haT' : a ∈ insert a (insert (α a) T) := Set.mem_insert _ _
    have hfr : firstReturn σ (insert a (insert (α a) T)) (α a) = α a := by
      obtain ⟨k, -, hkS, -, hfr⟩ := firstReturn_spec
        (exists_iterate_succ_mem σ (hT' a haT'))
      rw [hfr]
      rcases Set.mem_insert_iff.mp hkS with h | h
      · exfalso
        obtain ⟨y', hy', hay'⟩ := haT
        have h' : σ.SameCycle (α a) a := by
          have := sameCycle_iterate σ (α a) k
          rwa [h] at this
        exact hbT ⟨y', hy', h'.trans hay'⟩
      · rcases Set.mem_insert_iff.mp h with h | h
        · exact h
        · exact absurd ⟨_, h, sameCycle_iterate σ (α a) k⟩ hbT
    have hsc : (psi σ α hα (insert a (insert (α a) T))).SameCycle a (α a) := by
      have h1 : firstReturn (psi σ α hα (insert a (insert (α a) T)))
          (insert a (insert (α a) T)) a = α a := by
        rw [← firstReturn_face σ α hα hT' haT', hfr]
      have h2 := sameCycle_firstReturn (psi σ α hα (insert a (insert (α a) T))) haT'
      rwa [h1] at h2
    have hc2 : Nat.card (OrbitClass (psi σ α hα (insert a (insert (α a) T)))) + 1 ≤
        Nat.card (OrbitClass (psi σ α hα T)) := by
      have h := card_orbitClass_mul_swap_of_sameCycle hab hsc
      rw [hpsi, mul_assoc, swap_mul_self, mul_one] at h
      rw [hpsi]
      exact h
    push_cast
    omega

/-- **Euler monotonicity, iterated**: every edge-closed set of darts containing `ρ` has
`2 (V + F) - #darts` at least the value for all darts. -/
theorem eulerQ_univ_le (σ α : Perm D) (hα : ∀ x, α (α x) = x) (hfix : ∀ x, α x ≠ x)
    (hconn : RotationConnected α σ) (ρ : D) :
    ∀ T : Set D, (∀ x ∈ T, α x ∈ T) → ρ ∈ T → eulerQ σ α hα Set.univ ≤ eulerQ σ α hα T := by
  suffices H : ∀ n, ∀ T : Set D, Tᶜ.ncard = n → (∀ x ∈ T, α x ∈ T) → ρ ∈ T →
      eulerQ σ α hα Set.univ ≤ eulerQ σ α hα T from fun T => H _ T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hT hρ
    by_cases hTu : T = Set.univ
    · subst hTu
      exact le_rfl
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ T := by
        by_contra hcon
        exact hTu (Set.eq_univ_of_forall fun z => by_contra fun hz => hcon ⟨z, hz⟩)
      obtain ⟨gs, hgs, hfold⟩ := (rotationConnected_iff α σ).mp hconn ρ x
      obtain ⟨g, hg, y, hy, hgy⟩ := exists_step_out gs ρ hρ (by rw [hfold]; exact hx)
      have key : ∃ a, a ∉ T ∧ ∃ y ∈ T, σ.SameCycle a y := by
        rcases hgs g hg with h | h | h | h
        · rw [h] at hgy
          exact absurd (hT y hy) hgy
        · have hsy : α.symm y = α y := by rw [Equiv.symm_apply_eq, hα]
          rw [h, hsy] at hgy
          exact absurd (hT y hy) hgy
        · rw [h] at hgy
          exact ⟨σ y, hgy, y, hy, sameCycle_apply_left.mpr (SameCycle.refl _ _)⟩
        · rw [h] at hgy
          exact ⟨σ.symm y, hgy, y, hy, (sameCycle_symm_apply_right.mpr (SameCycle.refl _ _)).symm⟩
      obtain ⟨a, ha, haT⟩ := key
      have hT' : ∀ x ∈ insert a (insert (α a) T), α x ∈ insert a (insert (α a) T) := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with h | hx
        · rw [h]
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · rcases Set.mem_insert_iff.mp hx with h | hx
          · rw [h, hα]
            exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hT x hx))
      have hlt : (insert a (insert (α a) T))ᶜ.ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        refine (Set.ssubset_iff_of_subset ?_).2 ⟨a, ha, by simp⟩
        intro z hz
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hz ⊢
        exact hz.2.2
      exact (ih _ hlt _ rfl hT' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hρ))).trans
        (eulerQ_insert_le σ α hα hfix hT ha haT)

end Euler

/-! ### The induced map on a subset -/

section Restrict

variable {D : Type}

/-- The edge involution restricted to an edge-closed set of darts. -/
def restrictPerm (α : Perm D) (S : Set D) (hα : ∀ x, α (α x) = x) (hS : ∀ x ∈ S, α x ∈ S) :
    Perm S where
  toFun x := ⟨α x, hS x x.2⟩
  invFun x := ⟨α x, hS x x.2⟩
  left_inv x := Subtype.ext (hα x)
  right_inv x := Subtype.ext (hα x)

@[simp] theorem restrictPerm_apply (α : Perm D) (S : Set D) (hα : ∀ x, α (α x) = x)
    (hS : ∀ x ∈ S, α x ∈ S) (x : S) : (restrictPerm α S hα hS x : D) = α x := rfl

theorem restrictPerm_trans_frPerm [Finite D] (σ α : Perm D) (hα : ∀ x, α (α x) = x)
    {S : Set D} (hS : ∀ x ∈ S, α x ∈ S) :
    (restrictPerm α S hα hS).trans (frPerm σ S) = frPerm (psi σ α hα S) S := by
  ext x
  simp only [Equiv.trans_apply, frPerm_apply, restrictPerm_apply]
  exact firstReturn_face σ α hα hS x.2

/-- **Genus of a submap.** For a connected genus-zero rotation system and an edge-closed set `S`
of darts whose induced map is connected, the induced map has genus zero. -/
theorem two_mul_card_add_card_restrict [Fintype D] [DecidableEq D] (σ α : Perm D)
    (hα : ∀ x, α (α x) = x) (hfix : ∀ x, α x ≠ x) (hconn : RotationConnected α σ)
    (hgenus : 2 * (Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ))) =
      Nat.card D + 4)
    {S : Set D} (hS : ∀ x ∈ S, α x ∈ S) {ρ : D} (hρ : ρ ∈ S)
    (hconnS : RotationConnected (restrictPerm α S hα hS) (frPerm σ S)) :
    2 * (Nat.card (OrbitClass (frPerm σ S)) +
      Nat.card (OrbitClass ((restrictPerm α S hα hS).trans (frPerm σ S)))) =
      Nat.card S + 4 := by
  apply le_antisymm
  · exact card_orbitClass_add_card_orbitClass_le _ _ (fun x => Subtype.ext (hα x))
      (fun x h => hfix x (congrArg Subtype.val h)) hconnS
  · have h2 : eulerQ σ α hα Set.univ = 4 := by
      have hm1 : (meetSet σ Set.univ).ncard = Nat.card (OrbitClass σ) := by
        rw [meetSet_univ, Set.ncard_univ]
      have hpsi : psi σ α hα Set.univ = α.trans σ := by
        ext x
        rw [psi_apply, hatFun_of_mem (Set.mem_univ x) (Set.mem_univ _)]
        rfl
      have hm2 : (meetSet (psi σ α hα Set.univ) Set.univ).ncard =
          Nat.card (OrbitClass (α.trans σ)) := by
        rw [meetSet_univ, Set.ncard_univ, hpsi]
      unfold eulerQ
      rw [hm1, hm2, Set.ncard_univ]
      omega
    have h1 := eulerQ_univ_le σ α hα hfix hconn ρ S hS hρ
    rw [h2] at h1
    unfold eulerQ at h1
    rw [restrictPerm_trans_frPerm, card_orbitClass_frPerm, card_orbitClass_frPerm,
      Nat.card_coe_set_eq]
    omega

/-- A connected genus-zero rotation system on a finite type is a library raw map. -/
theorem exists_rawBoundaryMap {S : Type} [Finite S] (α σ : Perm S) (hα : ∀ x, α (α x) = x)
    (hfix : ∀ x, α x ≠ x) (hconn : ∀ x y, Relation.ReflTransGen (PermAdj α σ) x y)
    (hgenus : 2 * (Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ))) =
      Nat.card S + 4)
    (ρ : S) :
    ∃ (k : ℕ) (R' : RawBoundaryMap k) (e : S ≃ Fin (2 * k)),
      (∀ x, e (α x) = R'.rotation.edge (e x)) ∧ (∀ x, e (σ x) = R'.rotation.vertex (e x)) ∧
        e ρ = R'.rootDart := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k, Nat.card S = 2 * k ∧
      Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ)) = k + 2 :=
    ⟨Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ)) - 2, by omega, by omega⟩
  obtain ⟨e⟩ : Nonempty (S ≃ Fin (2 * k)) := ⟨(Finite.equivFin S).trans (finCongr hk1)⟩
  have hα' : ∀ d, e.permCongr α (e.permCongr α d) = d := by
    intro d
    simp [Equiv.permCongr_apply, hα]
  have hfix' : ∀ d, e.permCongr α d ≠ d := by
    intro d h
    apply hfix (e.symm d)
    apply e.injective
    simpa [Equiv.permCongr_apply] using h
  have hstep : ∀ u v, PermAdj α σ u v → PermAdj (e.permCongr α) (e.permCongr σ) (e u) (e v) := by
    intro u v huv
    unfold PermAdj at huv ⊢
    rcases huv with h | h | h | h <;> subst h
    · left
      simp [Equiv.permCongr_apply]
    · right; left
      rw [eq_comm, Equiv.symm_apply_eq]
      simp [Equiv.permCongr_apply]
    · right; right; left
      simp [Equiv.permCongr_apply]
    · right; right; right
      rw [eq_comm, Equiv.symm_apply_eq]
      simp [Equiv.permCongr_apply]
  have hlift : ∀ {u v : S}, Relation.ReflTransGen (PermAdj α σ) u v →
      Relation.ReflTransGen (PermAdj (e.permCongr α) (e.permCongr σ)) (e u) (e v) := by
    intro u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (hstep _ _ hbc)
  have hconn' : RotationConnected (e.permCongr α) (e.permCongr σ) := by
    apply rotationConnected_of_reflTransGen
    intro x y
    have := hlift (hconn (e.symm x) (e.symm y))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this
  have hV : Nat.card (OrbitClass σ) = Nat.card (OrbitClass (e.permCongr σ)) :=
    card_orbitClass_congr e (fun d => by simp [Equiv.permCongr_apply])
  have hF : Nat.card (OrbitClass (α.trans σ)) =
      Nat.card (OrbitClass ((e.permCongr α).trans (e.permCongr σ))) :=
    card_orbitClass_congr e (fun d => by simp [Equiv.permCongr_apply])
  have hgenus' : Nat.card (OrbitClass (e.permCongr σ)) +
      Nat.card (OrbitClass ((e.permCongr α).trans (e.permCongr σ))) = k + 2 := by
    rw [← hV, ← hF]
    exact hk2
  refine ⟨k, ⟨⟨e.permCongr α, e.permCongr σ, hα', hfix', hconn', hgenus'⟩, e ρ⟩, e,
    fun x => ?_, fun x => ?_, rfl⟩
  · simp [Equiv.permCongr_apply]
  · simp [Equiv.permCongr_apply]

end Restrict

/-! ### Reachability in dart maps -/

section Reach

theorem mem_reach_zero {E β : Type} (X : DartMap E β) (d : E) :
    d ∈ X.reach 0 ↔ d ∈ X.darts ∧ ∃ ρ, X.root = some ρ ∧ X.SameVertex ρ d := Iff.rfl

theorem mem_reach_succ {E β : Type} (X : DartMap E β) (n : ℕ) (d : E) :
    d ∈ X.reach (n + 1) ↔ d ∈ X.reach n ∨
      (d ∈ X.darts ∧ ∃ d' ∈ X.reach n, X.SameVertex (X.edge d') d) := Iff.rfl

theorem mem_ballDarts {E β : Type} (X : DartMap E β) (r : ℕ) (d : E) :
    d ∈ X.ballDarts r ↔ d ∈ X.darts ∧ ∃ n < r, d ∈ X.reach n ∨ X.edge d ∈ X.reach n :=
  Iff.rfl

theorem reach_subset_darts {E β : Type} (X : DartMap E β) (n : ℕ) : X.reach n ⊆ X.darts := by
  induction n with
  | zero => intro d hd; exact ((mem_reach_zero X d).mp hd).1
  | succ n ih =>
    intro d hd
    rcases (mem_reach_succ X n d).mp hd with hd | hd
    · exact ih hd
    · exact hd.1

variable {β : Type} {m : ℕ}

/-- In the induced map on `S`, the darts reachable from the root are joined to it by steps along
the restricted edge involution and the first-return rotation. -/
theorem reflTransGen_restrict_of_mem_reach (R : RawBoundaryMap m) (κ : Fin (2 * m) → β)
    (S : Set (Fin (2 * m))) (ρ : Fin (2 * m)) (hρ : ρ ∈ S)
    (hS : ∀ d ∈ S, R.rotation.edge d ∈ S) (n : ℕ) :
    ∀ u : S, (u : Fin (2 * m)) ∈ ((DartMap.ofRawMap R κ).restrict S (some ρ)).reach n →
      Relation.ReflTransGen
        (PermAdj (restrictPerm R.rotation.edge S R.rotation.edge_involutive hS)
          (frPerm R.rotation.vertex S)) ⟨ρ, hρ⟩ u := by
  induction n with
  | zero =>
    intro u hu
    obtain ⟨-, ρ', hρ', k, hk⟩ := (mem_reach_zero _ _).mp hu
    have hρρ : ρ' = ρ := (Option.some.inj hρ').symm
    rw [hρρ] at hk
    have hu' : u = (⇑(frPerm R.rotation.vertex S))^[k] ⟨ρ, hρ⟩ := by
      apply Subtype.ext
      rw [frPerm_iterate_coe]
      exact hk.symm
    rw [hu']
    exact reflTransGen_iterate _ _ _ k
  | succ n ih =>
    intro u hu
    rcases (mem_reach_succ _ _ _).mp hu with hu | ⟨-, d', hd', k, hk⟩
    · exact ih u hu
    · have hd'S : d' ∈ S := reach_subset_darts _ n hd'
      have h1 := ih ⟨d', hd'S⟩ hd'
      have h2 : Relation.ReflTransGen
          (PermAdj (restrictPerm R.rotation.edge S R.rotation.edge_involutive hS)
            (frPerm R.rotation.vertex S)) ⟨ρ, hρ⟩
          (restrictPerm R.rotation.edge S R.rotation.edge_involutive hS ⟨d', hd'S⟩) :=
        h1.tail (Or.inl rfl)
      have hu' : u = (⇑(frPerm R.rotation.vertex S))^[k]
          (restrictPerm R.rotation.edge S R.rotation.edge_involutive hS ⟨d', hd'S⟩) := by
        apply Subtype.ext
        rw [frPerm_iterate_coe]
        exact hk.symm
      rw [hu']
      exact h2.trans (reflTransGen_iterate _ _ _ k)

theorem reflTransGen_restrict (R : RawBoundaryMap m) (κ : Fin (2 * m) → β)
    (S : Set (Fin (2 * m))) (ρ : Fin (2 * m)) (hρ : ρ ∈ S)
    (hS : ∀ d ∈ S, R.rotation.edge d ∈ S)
    (hconn : S ⊆ ⋃ n, ((DartMap.ofRawMap R κ).restrict S (some ρ)).reach n) (x y : S) :
    Relation.ReflTransGen
      (PermAdj (restrictPerm R.rotation.edge S R.rotation.edge_involutive hS)
        (frPerm R.rotation.vertex S)) x y := by
  have hx : ∀ u : S, Relation.ReflTransGen
      (PermAdj (restrictPerm R.rotation.edge S R.rotation.edge_involutive hS)
        (frPerm R.rotation.vertex S)) ⟨ρ, hρ⟩ u := by
    intro u
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hconn u.2)
    exact reflTransGen_restrict_of_mem_reach R κ S ρ hρ hS n u hn
  exact (reflTransGen_symm_of (permAdj_symm _ _) (hx x)).trans (hx y)

/-- Below the radius, the reach sets of a library map are reach sets of its ball. -/
theorem reach_subset_reach_restrict_ball (R : RawBoundaryMap m) (κ : Fin (2 * m) → β) {r : ℕ} :
    ∀ n, n < r → (DartMap.ofRawMap R κ).reach n ⊆
      ((DartMap.ofRawMap R κ).restrict ((DartMap.ofRawMap R κ).ballDarts r)
        (some R.rootDart)).reach n := by
  intro n
  induction n with
  | zero =>
    intro hr d hd
    obtain ⟨-, ρ', hρ', k, hk⟩ := (mem_reach_zero _ _).mp hd
    have hmem : ∀ j, (⇑R.rotation.vertex)^[j] ρ' ∈ (DartMap.ofRawMap R κ).ballDarts r :=
      fun j => (mem_ballDarts _ _ _).mpr ⟨Set.mem_univ _, 0, hr,
        Or.inl ((mem_reach_zero _ _).mpr ⟨Set.mem_univ _, ρ', hρ', j, rfl⟩)⟩
    refine (mem_reach_zero _ _).mpr ⟨?_, ρ', hρ', k, ?_⟩
    · rw [← hk]
      exact hmem k
    · show (firstReturn (⇑R.rotation.vertex) _)^[k] ρ' = d
      rw [iterate_firstReturn_eq_of_forall_mem k (fun j _ => hmem j)]
      exact hk
  | succ n ih =>
    intro hr d hd
    rcases (mem_reach_succ _ _ _).mp hd with hd' | ⟨-, d', hd', k, hk⟩
    · exact (mem_reach_succ _ _ _).mpr (Or.inl (ih (by omega) hd'))
    · have hmem : ∀ j, (⇑R.rotation.vertex)^[j] (R.rotation.edge d') ∈
          (DartMap.ofRawMap R κ).ballDarts r :=
        fun j => (mem_ballDarts _ _ _).mpr ⟨Set.mem_univ _, n + 1, hr,
          Or.inl ((mem_reach_succ _ _ _).mpr (Or.inr ⟨Set.mem_univ _, d', hd', j, rfl⟩))⟩
      refine (mem_reach_succ _ _ _).mpr (Or.inr ⟨?_, d', ih (by omega) hd', k, ?_⟩)
      · rw [← hk]
        exact hmem k
      · show (firstReturn (⇑R.rotation.vertex) _)^[k] (R.rotation.edge d') = d
        rw [iterate_firstReturn_eq_of_forall_mem k (fun j _ => hmem j)]
        exact hk

end Reach

end SubmapPlanar

open SubmapPlanar

/-- **Submap planarity (DM-3).** An edge-closed set `S` of darts of a library map, containing `ρ`
and connected in the induced map rooted at `ρ`, carries a library map: the induced dart map is
isomorphic to a decorated finite rooted map. -/
theorem DartMap.exists_isIsoTo_restrict_ofRawMap {α : Type} {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → α) (S : Set (Fin (2 * m))) (ρ : Fin (2 * m)) (hρ : ρ ∈ S)
    (hedge : ∀ d ∈ S, R.rotation.edge d ∈ S)
    (hconn : S ⊆ ⋃ n, ((DartMap.ofRawMap R κ).restrict S (some ρ)).reach n) :
    ∃ b : BallType α, ((DartMap.ofRawMap R κ).restrict S (some ρ)).IsIsoTo b := by
  classical
  have hconnS := reflTransGen_restrict R κ S ρ hρ hedge hconn
  have hgenusD : 2 * (Nat.card (OrbitClass R.rotation.vertex) +
      Nat.card (OrbitClass (R.rotation.edge.trans R.rotation.vertex))) =
      Nat.card (Fin (2 * m)) + 4 := by
    rw [R.rotation.genus_zero, Nat.card_eq_fintype_card, Fintype.card_fin]
    ring
  have hgenusS := two_mul_card_add_card_restrict R.rotation.vertex R.rotation.edge
    R.rotation.edge_involutive R.rotation.edge_fixedPointFree R.rotation.connected hgenusD
    hedge hρ (rotationConnected_of_reflTransGen _ _ hconnS)
  obtain ⟨k, R', e, he_edge, he_vertex, he_root⟩ := exists_rawBoundaryMap
    (restrictPerm R.rotation.edge S R.rotation.edge_involutive hedge)
    (frPerm R.rotation.vertex S) (fun x => Subtype.ext (R.rotation.edge_involutive x))
    (fun x h => R.rotation.edge_fixedPointFree x (congrArg Subtype.val h)) hconnS hgenusS
    ⟨ρ, hρ⟩
  have hch : BoundaryMap.ofRaw (chosenRaw (BoundaryMap.ofRaw R')) = BoundaryMap.ofRaw R' :=
    Function.surjInv_eq _ _
  obtain ⟨f, hfα, hfσ, hfr⟩ := rawBoundaryMapIso_iff.mp (BoundaryMap.ofRaw_eq_iff.mp hch)
  refine ⟨⟨some ⟨k, BoundaryMap.ofRaw R'⟩, fun i => κ (e.symm (f i))⟩, ?_⟩
  show DartMap.IsIsoToRaw _ (chosenRaw (BoundaryMap.ofRaw R')) _
  unfold DartMap.IsIsoToRaw
  refine ⟨fun i => (e.symm (f i) : Fin (2 * m)), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact f.injective (e.symm.injective (Subtype.ext hij))
  · ext d
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm (f i)).2
    · intro hd
      refine ⟨f.symm (e ⟨d, hd⟩), ?_⟩
      simp
  · show some ρ = some ((e.symm (f (chosenRaw (BoundaryMap.ofRaw R')).rootDart) : Fin (2 * m)))
    rw [hfr, ← he_root]
    simp
  · intro i
    have h1 : e.symm (R'.rotation.edge (f i)) =
        restrictPerm R.rotation.edge S R.rotation.edge_involutive hedge (e.symm (f i)) := by
      rw [Equiv.symm_apply_eq, he_edge, Equiv.apply_symm_apply]
    have h2 : e.symm (R'.rotation.vertex (f i)) =
        frPerm R.rotation.vertex S (e.symm (f i)) := by
      rw [Equiv.symm_apply_eq, he_vertex, Equiv.apply_symm_apply]
    refine ⟨?_, ?_, rfl⟩
    · show R.rotation.edge (e.symm (f i) : Fin (2 * m)) =
        (e.symm (f ((chosenRaw (BoundaryMap.ofRaw R')).rotation.edge i)) : Fin (2 * m))
      rw [hfα, h1]
      rfl
    · show firstReturn (⇑R.rotation.vertex) S (e.symm (f i) : Fin (2 * m)) =
        (e.symm (f ((chosenRaw (BoundaryMap.ofRaw R')).rotation.vertex i)) : Fin (2 * m))
      rw [hfσ, h2]
      rfl

/-- **Balls of library maps are library maps** (corollary of DM-3). -/
theorem DartMap.exists_isIsoTo_ball_ofRawMap {α : Type} {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → α) (r : ℕ) :
    ∃ b : BallType α, ((DartMap.ofRawMap R κ).ball r).IsIsoTo b := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    refine ⟨⟨none, ()⟩, ?_⟩
    show _ ∧ _
    refine ⟨rfl, ?_⟩
    ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hd
    obtain ⟨-, n, hn, -⟩ := (mem_ballDarts _ _ _).mp hd
    omega
  · have hball : (DartMap.ofRawMap R κ).ball r = (DartMap.ofRawMap R κ).restrict
        ((DartMap.ofRawMap R κ).ballDarts r) (some R.rootDart) := by
      show (DartMap.ofRawMap R κ).restrict _ (if r = 0 then none else some R.rootDart) = _
      simp only [hr.ne', ↓reduceIte]
    rw [hball]
    apply DartMap.exists_isIsoTo_restrict_ofRawMap
    · exact (mem_ballDarts _ _ _).mpr ⟨Set.mem_univ _, 0, hr,
        Or.inl ((mem_reach_zero _ _).mpr ⟨Set.mem_univ _, R.rootDart, rfl, 0, rfl⟩)⟩
    · intro d hd
      obtain ⟨-, n, hn, h⟩ := (mem_ballDarts _ _ _).mp hd
      refine (mem_ballDarts _ _ _).mpr ⟨Set.mem_univ _, n, hn, ?_⟩
      rcases h with h | h
      · right
        show R.rotation.edge (R.rotation.edge d) ∈ _
        rw [R.rotation.edge_involutive]
        exact h
      · left
        exact h
    · intro d hd
      obtain ⟨-, n, hn, h⟩ := (mem_ballDarts _ _ _).mp hd
      rcases h with h | h
      · exact Set.mem_iUnion.mpr ⟨n, reach_subset_reach_restrict_ball R κ n hn h⟩
      · refine Set.mem_iUnion.mpr ⟨n + 1, (mem_reach_succ _ _ _).mpr
          (Or.inr ⟨hd, R.rotation.edge d, reach_subset_reach_restrict_ball R κ n hn h, 0, ?_⟩)⟩
        show R.rotation.edge (R.rotation.edge d) = d
        exact R.rotation.edge_involutive d

end PercolationLooptrees.Proofs
