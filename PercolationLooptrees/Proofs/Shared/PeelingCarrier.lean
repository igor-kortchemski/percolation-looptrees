/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.Scoop
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Dart maps for root-edge peeling

The carrier, insertion, gluing and deletion proofs follow BGW's Krikun decomposition.
The transposition lemmas are adapted from `BGW.RandomMaps.ScoopAuxEulerOrbits`.
The raw-map comparison uses BGW's public equations for permutation orbits and connectivity.
-/

@[expose] public section

noncomputable section

namespace PercolationLooptrees.Peeling

open BGW BGW.RandomMaps Equiv Equiv.Perm

/-- Quotient constructor for a permutation orbit. -/
abbrev orb {D : Type*} (f : Perm D) (d : D) : OrbitClass f := Quotient.mk _ d

namespace SwapOrbit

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

omit [Fintype D] [DecidableEq D] [Finite D] in
private theorem orbit_eq {f : Perm D} {x y : D} (h : f.SameCycle x y) :
    orb f x = orb f y := Quotient.sound h

omit [Fintype D] [DecidableEq D] [Finite D] in
private theorem sameCycle_orbit {f : Perm D} {x y : D} (h : orb f x = orb f y) :
    f.SameCycle x y := Quotient.exact h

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
      simp only [hg, hf', orbit_eq hf])
  have hF : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro heq
        by_cases hax : g.SameCycle a x
        · by_cases hay : g.SameCycle a y
          · exact orbit_eq (hax.symm.trans hay)
          · by_cases hfy : f.SameCycle a y
            · simp [F, hax, hay, hfy] at heq
            · have hfa : f.SameCycle a y := sameCycle_orbit (by
                simpa [F, hax, hay, hfy] using heq)
              exact (hfy hfa).elim
        · by_cases hay : g.SameCycle a y
          · by_cases hfx : f.SameCycle a x
            · simp [F, hax, hay, hfx] at heq
            · have hfa : f.SameCycle a x := sameCycle_orbit (by
                simpa [F, hax, hay, hfx] using heq.symm)
              exact (hfx hfa).elim
          · by_cases hfx : f.SameCycle a x
            · have hbx := (sameCycle_swapMul_same_endpoints hfx).resolve_left hax
              by_cases hfy : f.SameCycle a y
              · have hby := (sameCycle_swapMul_same_endpoints hfy).resolve_left hay
                exact orbit_eq (hbx.symm.trans hby)
              · simp [F, hax, hay, hfx, hfy] at heq
            · by_cases hfy : f.SameCycle a y
              · simp [F, hax, hay, hfx, hfy] at heq
              · have hxy : f.SameCycle x y := sameCycle_orbit (by
                  simpa [F, hax, hay, hfx, hfy] using heq)
                apply orbit_eq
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
        simp [hx, hy, orbit_eq hf])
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
            exact orbit_eq (hgx.symm.trans hgy)
          · exfalso
            apply hy
            left
            exact sameCycle_orbit (by simpa [F, hx, hy] using heq)
        · by_cases hy : Q y
          · exfalso
            apply hx
            left
            exact sameCycle_orbit (by simpa [F, hx, hy] using heq.symm)
          · apply orbit_eq
            apply (sameCycle_swapMul_outside_iff hx).mpr
            exact sameCycle_orbit (by simpa [F, hx, hy] using heq)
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
        simp [hax, hay, orbit_eq hyx.symm])
  have hF : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro heq
        by_cases hax : f.SameCycle a x
        · by_cases hay : f.SameCycle a y
          · exact orbit_eq (hax.symm.trans hay)
          · exfalso
            apply hay
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_orbit (by simpa [F, hax, hay] using heq)
        · by_cases hay : f.SameCycle a y
          · exfalso
            apply hax
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_orbit (by simpa [F, hax, hay] using heq.symm)
          · apply orbit_eq
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_orbit (by simpa [F, hax, hay] using heq)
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

private theorem card_orbitClass_swapMul_eq_add_one {f : Perm D} {a b : D} (hab : a ≠ b)
    (hsame : f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) = Nat.card (OrbitClass f) + 1 := by
  have hle := card_orbitClass_swapMul_le f a b
  have hback : Nat.card (OrbitClass f) ≤ Nat.card (OrbitClass (Equiv.swap a b * f)) + 1 := by
    have h := card_orbitClass_swapMul_le (Equiv.swap a b * f) a b
    simpa [mul_assoc] using h
  have hne := card_orbitClass_swapMul_ne (f := f) hab
  have hsplit := card_orbitClass_le_swapMul_of_sameCycle hsame
  omega

private theorem card_orbitClass_swapMul_eq_add_one_rev {f : Perm D} {a b : D} (hab : a ≠ b)
    (hsame : ¬f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) + 1 = Nat.card (OrbitClass f) := by
  have hle := card_orbitClass_swapMul_le f a b
  have hback : Nat.card (OrbitClass f) ≤ Nat.card (OrbitClass (Equiv.swap a b * f)) + 1 := by
    have h := card_orbitClass_swapMul_le (Equiv.swap a b * f) a b
    simpa [mul_assoc] using h
  have hne := card_orbitClass_swapMul_ne (f := f) hab
  have hmerge := card_orbitClass_swapMul_le_of_not_sameCycle hsame
  omega

end SwapOrbit

/-! ### Closed sets and connectivity -/

section Closed

variable {D : Type}

/-- A set closed under two permutations. -/
def Closed (f g : Perm D) (C : D → Prop) : Prop := ∀ x, C x → C (f x) ∧ C (g x)

theorem closed_symm [Finite D] {f : Perm D} {C : D → Prop}
    (h : ∀ x, C x → C (f x)) : ∀ x, C x → C (f.symm x) := by
  let F : {x // C x} → {x // C x} := fun x => ⟨f x.1, h x.1 x.2⟩
  have hinj : Function.Injective F := by
    intro x y hxy
    exact Subtype.ext (f.injective (congrArg Subtype.val hxy))
  have hsurj := Finite.injective_iff_surjective.mp hinj
  intro y hy
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  have hfx : f x.1 = y := congrArg Subtype.val hx
  have : f.symm y = x.1 := by rw [← hfx, Equiv.symm_apply_apply]
  rw [this]
  exact x.2

theorem closed_compl [Finite D] {f g : Perm D} {C : D → Prop}
    (h : Closed f g C) : Closed f g (fun x => ¬ C x) := by
  intro x hx
  constructor
  · intro hfx
    apply hx
    have := closed_symm (fun y hy => (h y hy).1) _ hfx
    simpa using this
  · intro hgx
    apply hx
    have := closed_symm (fun y hy => (h y hy).2) _ hgx
    simpa using this

theorem closed_sameCycle [Finite D] {f : Perm D} {C : D → Prop}
    (h : ∀ x, C x → C (f x)) {x y : D} (hx : C x) (hxy : f.SameCycle x y) : C y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact h _ ih

/-- Connectivity is the absence of proper nonempty closed sets. -/
theorem rc_iff [Finite D] (f g : Perm D) :
    RotationConnected f g ↔ ∀ C, Closed f g C → ∀ x, C x → ∀ y, C y := by
  rw [rotationConnected_iff]
  constructor
  · intro hc C hC x hx y
    obtain ⟨gs, hgs, hfold⟩ := hc x y
    rw [← hfold]
    have key : ∀ (l : List (Perm D)) (z : D),
        (∀ a ∈ l, a = f ∨ a = f.symm ∨ a = g ∨ a = g.symm) → C z →
          C (l.foldl (fun x a => a x) z) := by
      intro l
      induction l with
      | nil => exact fun z _ hz => hz
      | cons a l ih =>
        intro z hl hz
        apply ih (a z) (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        rcases hl a List.mem_cons_self with rfl | rfl | rfl | rfl
        · exact (hC z hz).1
        · exact closed_symm (fun y hy => (hC y hy).1) z hz
        · exact (hC z hz).2
        · exact closed_symm (fun y hy => (hC y hy).2) z hz
    exact key gs x hgs hx
  · intro h d e
    let C : D → Prop := fun y => ∃ gs : List (Perm D),
      (∀ a ∈ gs, a = f ∨ a = f.symm ∨ a = g ∨ a = g.symm) ∧ gs.foldl (fun x a => a x) d = y
    have hC : Closed f g C := by
      rintro y ⟨gs, hgs, rfl⟩
      constructor
      · refine ⟨gs ++ [f], ?_, by simp⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hgs a ha
        · simp only [List.mem_singleton] at ha
          exact Or.inl ha
      · refine ⟨gs ++ [g], ?_, by simp⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hgs a ha
        · simp only [List.mem_singleton] at ha
          exact Or.inr (Or.inr (Or.inl ha))
    exact h C hC d ⟨[], by simp, rfl⟩ e

/-- The closed class generated by a dart. -/
def Cls (f g : Perm D) (x : D) (d : D) : Prop := ∀ C, Closed f g C → C x → C d

theorem cls_self (f g : Perm D) (x : D) : Cls f g x x := fun _ _ hx => hx

theorem cls_closed (f g : Perm D) (x : D) : Closed f g (Cls f g x) := by
  intro d hd
  exact ⟨fun C hC hx => (hC d (hd C hC hx)).1, fun C hC hx => (hC d (hd C hC hx)).2⟩

theorem cls_sub {f g : Perm D} {x : D} {C : D → Prop} (hC : Closed f g C) (hx : C x)
    {d : D} (hd : Cls f g x d) : C d := hd C hC hx

theorem cls_symm [Finite D] {f g : Perm D} {x d : D} (hd : Cls f g x d) :
    Cls f g d x := by
  by_contra h
  have hC : Closed f g (fun y => ¬ Cls f g d y) := closed_compl (cls_closed f g d)
  exact cls_sub hC h hd (cls_self f g d)

end Closed

/-! ### Conjugate permutations and orbit counts -/

section Orbits

variable {D E : Type}

theorem conj_symm {f : Perm D} {g : Perm E} (e : D ≃ E) (h : ∀ d, e (f d) = g (e d))
    (y : E) : e (f.symm (e.symm y)) = g.symm y := by
  apply g.injective
  rw [← h]
  simp

theorem conj_zpow {f : Perm D} {g : Perm E} (e : D ≃ E) (h : ∀ d, e (f d) = g (e d))
    (z : ℤ) (d : D) : e ((f ^ z) d) = (g ^ z) (e d) := by
  induction z using Int.induction_on generalizing d with
  | zero => rfl
  | succ z ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih, h]
  | pred z ih =>
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih]
    congr 1
    have := conj_symm e h (e d)
    simpa only [Perm.inv_def, Equiv.symm_apply_apply] using this

theorem conj_sameCycle {f : Perm D} {g : Perm E} (e : D ≃ E)
    (h : ∀ d, e (f d) = g (e d)) {x y : D} : g.SameCycle (e x) (e y) ↔ f.SameCycle x y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, e.injective ?_⟩
    rw [conj_zpow e h, hz]
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← conj_zpow e h, hz]

/-- Orbits of conjugate permutations. -/
def orbitEquiv {f : Perm D} {g : Perm E} (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) :
    OrbitClass f ≃ OrbitClass g :=
  Quotient.congr e (fun _ _ => (conj_sameCycle e h).symm)

theorem orbitEquiv_orbit {f : Perm D} {g : Perm E} (e : D ≃ E)
    (h : ∀ d, e (f d) = g (e d)) (d : D) : orbitEquiv e h (orb f d) = orb g (e d) := rfl

theorem card_orbit_conj {f : Perm D} {g : Perm E} (e : D ≃ E)
    (h : ∀ d, e (f d) = g (e d)) : Nat.card (OrbitClass f) = Nat.card (OrbitClass g) :=
  Nat.card_congr (orbitEquiv e h)

theorem sumCongr_zpow (f : Perm D) (g : Perm E) (z : ℤ) :
    Perm.sumCongr f g ^ z = Perm.sumCongr (f ^ z) (g ^ z) := by
  have := map_zpow (sumCongrHom D E) (f, g) z
  simpa [sumCongrHom] using this.symm

theorem sumCongr_zpow_inl (f : Perm D) (g : Perm E) (z : ℤ) (x : D) :
    (Perm.sumCongr f g ^ z) (Sum.inl x) = Sum.inl ((f ^ z) x) := by
  rw [sumCongr_zpow]
  rfl

theorem sumCongr_zpow_inr (f : Perm D) (g : Perm E) (z : ℤ) (x : E) :
    (Perm.sumCongr f g ^ z) (Sum.inr x) = Sum.inr ((g ^ z) x) := by
  rw [sumCongr_zpow]
  rfl

theorem sumCongr_sameCycle_inl (f : Perm D) (g : Perm E) (x : D) (y : D ⊕ E) :
    (Perm.sumCongr f g).SameCycle (Sum.inl x) y ↔ ∃ x', y = Sum.inl x' ∧ f.SameCycle x x' := by
  constructor
  · rintro ⟨z, hz⟩
    rw [sumCongr_zpow_inl] at hz
    exact ⟨_, hz.symm, z, rfl⟩
  · rintro ⟨x', rfl, z, hz⟩
    exact ⟨z, by rw [sumCongr_zpow_inl, hz]⟩

theorem sumCongr_sameCycle_inr (f : Perm D) (g : Perm E) (x : E) (y : D ⊕ E) :
    (Perm.sumCongr f g).SameCycle (Sum.inr x) y ↔ ∃ x', y = Sum.inr x' ∧ g.SameCycle x x' := by
  constructor
  · rintro ⟨z, hz⟩
    rw [sumCongr_zpow_inr] at hz
    exact ⟨_, hz.symm, z, rfl⟩
  · rintro ⟨x', rfl, z, hz⟩
    exact ⟨z, by rw [sumCongr_zpow_inr, hz]⟩

theorem card_orbit_sumCongr [Finite D] [Finite E] (f : Perm D) (g : Perm E) :
    Nat.card (OrbitClass (Perm.sumCongr f g)) =
      Nat.card (OrbitClass f) + Nat.card (OrbitClass g) := by
  let F : OrbitClass f ⊕ OrbitClass g → OrbitClass (Perm.sumCongr f g) :=
    Sum.elim
      (Quotient.lift (fun x => orb (Perm.sumCongr f g) (Sum.inl x)) (fun a b hab =>
        Quotient.sound ((sumCongr_sameCycle_inl f g a _).mpr ⟨b, rfl, hab⟩)))
      (Quotient.lift (fun x => orb (Perm.sumCongr f g) (Sum.inr x)) (fun a b hab =>
        Quotient.sound ((sumCongr_sameCycle_inr f g a _).mpr ⟨b, rfl, hab⟩)))
  have hF : Function.Bijective F := by
    constructor
    · rintro (a | a) (b | b) hab
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        have h : (Perm.sumCongr f g).SameCycle (Sum.inl a) (Sum.inl b) := Quotient.exact hab
        obtain ⟨x', hx', hs⟩ := (sumCongr_sameCycle_inl f g _ _).mp h
        rw [Sum.inl.injEq] at hx'
        subst hx'
        exact congrArg Sum.inl (Quotient.sound hs)
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        have h : (Perm.sumCongr f g).SameCycle (Sum.inl a) (Sum.inr b) := Quotient.exact hab
        obtain ⟨x', hx', _⟩ := (sumCongr_sameCycle_inl f g _ _).mp h
        exact absurd hx' Sum.inr_ne_inl
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        have h : (Perm.sumCongr f g).SameCycle (Sum.inr a) (Sum.inl b) := Quotient.exact hab
        obtain ⟨x', hx', _⟩ := (sumCongr_sameCycle_inr f g _ _).mp h
        exact absurd hx' Sum.inl_ne_inr
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        have h : (Perm.sumCongr f g).SameCycle (Sum.inr a) (Sum.inr b) := Quotient.exact hab
        obtain ⟨x', hx', hs⟩ := (sumCongr_sameCycle_inr f g _ _).mp h
        rw [Sum.inr.injEq] at hx'
        subst hx'
        exact congrArg Sum.inr (Quotient.sound hs)
    · intro q
      induction q using Quotient.inductionOn with
      | _ y =>
        rcases y with x | x
        · exact ⟨Sum.inl (orb f x), rfl⟩
        · exact ⟨Sum.inr (orb g x), rfl⟩
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_sum]

theorem card_orbit_one_bool : Nat.card (OrbitClass (1 : Perm Bool)) = 2 := by
  let F : Bool → OrbitClass (1 : Perm Bool) := fun b => orb 1 b
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      exact sameCycle_one.mp (Quotient.exact hab)
    · intro q
      induction q using Quotient.inductionOn with
      | _ b => exact ⟨b, rfl⟩
  rw [← Nat.card_eq_of_bijective F hF]
  simp

theorem card_orbit_swap_bool :
    Nat.card (OrbitClass (Equiv.swap true false : Perm Bool)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun a b => ?_⟩, ⟨orb _ true⟩⟩
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      have hall : ∀ c : Bool, (Equiv.swap true false : Perm Bool).SameCycle true c := by
        intro c
        cases c
        · exact ⟨1, by simp⟩
        · exact SameCycle.refl _ _
      exact (hall a).symm.trans (hall b)

/-- Orbits of a permutation preserving a predicate split into its two parts. -/
theorem card_orbit_split [Finite D] (f : Perm D) (P : D → Prop) [DecidablePred P]
    (hP : ∀ d, P (f d) ↔ P d) :
    Nat.card (OrbitClass f) = Nat.card (OrbitClass (f.subtypePerm hP)) +
      Nat.card (OrbitClass (f.subtypePerm (p := fun d => ¬ P d) (fun d => (hP d).not))) := by
  rw [← card_orbit_sumCongr]
  apply card_orbit_conj (Equiv.sumCompl P).symm
  intro d
  by_cases hd : P d
  · have hfd : P (f d) := (hP d).mpr hd
    rw [Equiv.sumCompl_symm_apply_of_pos hfd, Equiv.sumCompl_symm_apply_of_pos hd]
    rfl
  · have hfd : ¬ P (f d) := fun h => hd ((hP d).mp h)
    rw [Equiv.sumCompl_symm_apply_of_neg hfd, Equiv.sumCompl_symm_apply_of_neg hd]
    rfl

end Orbits

/-! ### Swap surgery -/

section Swap

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Merging two cycles by a swap. -/
theorem merge_sameCycle {f : Perm D} {a b : D} (hab : ¬ f.SameCycle a b) (x y : D) :
    (Equiv.swap a b * f).SameCycle x y ↔ f.SameCycle x y ∨
      ((f.SameCycle a x ∨ f.SameCycle b x) ∧ (f.SameCycle a y ∨ f.SameCycle b y)) := by
  by_cases hx : f.SameCycle a x ∨ f.SameCycle b x
  · have hQ : ∀ z, (f.SameCycle a z ∨ f.SameCycle b z) →
        (Equiv.swap a b * f).SameCycle a z := by
      rintro z (hz | hz)
      · exact SwapOrbit.sameCycle_swapMul_forward_first hab hz
      · exact SwapOrbit.sameCycle_swapMul_forward_second hab hz
    constructor
    · intro hxy
      right
      refine ⟨hx, ?_⟩
      obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
      exact (SwapOrbit.sameCycle_swapMul_special_power n x).mpr hx
    · intro h
      have hy : f.SameCycle a y ∨ f.SameCycle b y := by
        rcases h with h | h
        · rcases hx with hx | hx
          · exact Or.inl (hx.trans h)
          · exact Or.inr (hx.trans h)
        · exact h.2
      exact (hQ x hx).symm.trans (hQ y hy)
  · rw [SwapOrbit.sameCycle_swapMul_outside_iff hx]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact absurd h.1 hx

/-- Merging a fixed point into another cycle keeps the other relations. -/
theorem insert_sameCycle {f : Perm D} {a b : D} (ha : f a = a) (hba : b ≠ a)
    {x y : D} (hx : x ≠ a) (hy : y ≠ a) :
    (Equiv.swap a b * f).SameCycle x y ↔ f.SameCycle x y := by
  have hab : ¬ f.SameCycle a b := fun h => hba (h.eq_of_left ha).symm
  rw [merge_sameCycle hab]
  constructor
  · rintro (h | ⟨hx', hy'⟩)
    · exact h
    · have hx'' : f.SameCycle b x := hx'.resolve_left fun h => hx (h.eq_of_left ha).symm
      have hy'' : f.SameCycle b y := hy'.resolve_left fun h => hy (h.eq_of_left ha).symm
      exact hx''.symm.trans hy''
  · exact Or.inl

theorem insert_sameCycle_self {f : Perm D} {a b : D} (ha : f a = a) (hba : b ≠ a)
    {y : D} (hy : y ≠ a) :
    (Equiv.swap a b * f).SameCycle a y ↔ f.SameCycle b y := by
  have hab : ¬ f.SameCycle a b := fun h => hba (h.eq_of_left ha).symm
  rw [merge_sameCycle hab]
  constructor
  · rintro (h | ⟨_, hy'⟩)
    · exact absurd (h.eq_of_left ha).symm hy
    · exact hy'.resolve_left fun h => hy (h.eq_of_left ha).symm
  · intro h
    exact Or.inr ⟨Or.inl (SameCycle.refl _ _), Or.inr h⟩

theorem card_merge {f : Perm D} {a b : D} (hne : a ≠ b) (hab : ¬ f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) + 1 = Nat.card (OrbitClass f) :=
  SwapOrbit.card_orbitClass_swapMul_eq_add_one_rev hne hab

theorem card_split {f : Perm D} {a b : D} (hne : a ≠ b) (hab : f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) = Nat.card (OrbitClass f) + 1 :=
  SwapOrbit.card_orbitClass_swapMul_eq_add_one hne hab

theorem split_imp {f : Perm D} {a b : D} (hab : f.SameCycle a b) {x y : D}
    (h : (Equiv.swap a b * f).SameCycle x y) : f.SameCycle x y :=
  SwapOrbit.sameCycle_swapMul_imp_sameCycle hab h

theorem split_endpoints {f : Perm D} {a b x : D} (hax : f.SameCycle a x) :
    (Equiv.swap a b * f).SameCycle a x ∨ (Equiv.swap a b * f).SameCycle b x :=
  SwapOrbit.sameCycle_swapMul_same_endpoints hax

theorem split_outside {f : Perm D} {a b x y : D}
    (hx : ¬ (f.SameCycle a x ∨ f.SameCycle b x)) :
    (Equiv.swap a b * f).SameCycle x y ↔ f.SameCycle x y :=
  SwapOrbit.sameCycle_swapMul_outside_iff hx

end Swap

/-! ### Rooted maps on a dart type -/

/-- A rooted map: edge involution, vertex rotation and root dart on a dart type. -/
structure AMap (D : Type) where
  edge : Perm D
  vertex : Perm D
  root : D

namespace AMap

variable {D : Type} (M : AMap D)

/-- Faces apply the edge involution first. -/
def face : Perm D := M.edge.trans M.vertex

theorem face_apply (d : D) : M.face d = M.vertex (M.edge d) := rfl

/-- External darts: the face on the right of the root. -/
def IsExt (d : D) : Prop := M.face.SameCycle (M.edge M.root) d

/-- The perimeter. -/
def perim : ℕ := Nat.card {d // M.IsExt d}

/-- The number of exterior vertices. -/
def extV : ℕ :=
  Nat.card {v : OrbitClass M.vertex // ∃ d, M.IsExt d ∧ orb M.vertex d = v}

/-- The number of inner vertices. -/
def inner : ℕ :=
  Nat.card {v : OrbitClass M.vertex // ∀ d, orb M.vertex d = v → ¬ M.IsExt d}

/-- Simple boundary. -/
def Simple : Prop := M.extV = M.perim

/-- Triangulation with boundary. -/
def Tri : Prop :=
  ∀ f : OrbitClass M.face, f ≠ orb M.face (M.edge M.root) →
    Nat.card {d // orb M.face d = f} = 3

/-- A connected genus-zero rotation system. -/
def Valid : Prop :=
  (∀ d, M.edge (M.edge d) = d) ∧ (∀ d, M.edge d ≠ d) ∧ RotationConnected M.edge M.vertex ∧
    2 * (Nat.card (OrbitClass M.vertex) + Nat.card (OrbitClass M.face)) = Nat.card D + 4

/-- The third vertex of the root face, as the third dart of that face, is inner. -/
def VInner : Prop :=
  ∀ d, M.IsExt d → ¬ M.vertex.SameCycle (M.face (M.face M.root)) d

theorem isExt_face_iff (d : D) : M.IsExt (M.face d) ↔ M.IsExt d := by
  unfold IsExt
  exact ⟨fun h => h.trans (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _)).symm,
    fun h => h.trans (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _))⟩

theorem isExt_edge_root : M.IsExt (M.edge M.root) := SameCycle.refl _ _

theorem simple_iff [Finite D] : M.Simple ↔
    ∀ d d', M.IsExt d → M.IsExt d' → M.vertex.SameCycle d d' → d = d' := by
  let F : {d // M.IsExt d} →
      {v : OrbitClass M.vertex // ∃ d, M.IsExt d ∧ orb M.vertex d = v} :=
    fun d => ⟨orb M.vertex d.1, d.1, d.2, rfl⟩
  have hF : Function.Surjective F := by
    rintro ⟨v, d, hd, rfl⟩
    exact ⟨⟨d, hd⟩, rfl⟩
  have hinj : Function.Injective F ↔
      ∀ d d', M.IsExt d → M.IsExt d' → M.vertex.SameCycle d d' → d = d' := by
    constructor
    · intro h d d' hd hd' hs
      have := @h ⟨d, hd⟩ ⟨d', hd'⟩ (Subtype.ext (Quotient.sound hs))
      exact congrArg Subtype.val this
    · intro h a b hab
      exact Subtype.ext (h a.1 b.1 a.2 b.2 (Quotient.exact (congrArg Subtype.val hab)))
  rw [← hinj]
  unfold Simple extV perim
  constructor
  · intro hc
    exact (hF.bijective_of_nat_card_le hc.ge).1
  · intro hi
    exact (Nat.card_eq_of_bijective F ⟨hi, hF⟩).symm

theorem natCard_vertex [Finite D] :
    Nat.card (OrbitClass M.vertex) = M.inner + M.extV := by
  classical
  let P : OrbitClass M.vertex → Prop := fun v => ∃ d, M.IsExt d ∧ orb M.vertex d = v
  rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum, add_comm]
  unfold inner extV
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  simp only [P, not_exists, not_and]
  exact ⟨fun h d hd hv => h d hv hd, fun h d hv hd => h d hd hv⟩

theorem tri_iff : M.Tri ↔
    ∀ d, ¬ M.IsExt d → Nat.card {d' // M.face.SameCycle d d'} = 3 := by
  have hcard (d : D) : Nat.card {d' // orb M.face d' = orb M.face d} =
      Nat.card {d' // M.face.SameCycle d d'} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro d'
    exact ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
  have hne (d : D) : orb M.face d ≠ orb M.face (M.edge M.root) ↔ ¬ M.IsExt d :=
    not_congr ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
  constructor
  · intro h d hd
    rw [← hcard]
    exact h _ ((hne d).mpr hd)
  · intro h f hf
    induction f using Quotient.inductionOn with
    | _ d =>
      change Nat.card {d' // orb M.face d' = orb M.face d} = 3
      rw [hcard]
      exact h d ((hne d).mp hf)

end AMap

/-! ### Isomorphism -/

/-- Rooted isomorphism of maps on two dart types. -/
def AIso {D E : Type} (M : AMap D) (N : AMap E) : Prop :=
  ∃ e : D ≃ E, (∀ d, e (M.edge d) = N.edge (e d)) ∧ (∀ d, e (M.vertex d) = N.vertex (e d)) ∧
    e M.root = N.root

namespace AIso

variable {D E F : Type} {M : AMap D} {N : AMap E} {P : AMap F}

theorem refl (M : AMap D) : AIso M M :=
  ⟨Equiv.refl D, fun _ => rfl, fun _ => rfl, rfl⟩

theorem symm (h : AIso M N) : AIso N M := by
  obtain ⟨e, he, hv, hr⟩ := h
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · intro d
    apply e.injective
    simp [he]
  · intro d
    apply e.injective
    simp [hv]
  · rw [← hr]
    simp

theorem trans (h : AIso M N) (h' : AIso N P) : AIso M P := by
  obtain ⟨e, he, hv, hr⟩ := h
  obtain ⟨e', he', hv', hr'⟩ := h'
  exact ⟨e.trans e', fun d => by simp [he, he'], fun d => by simp [hv, hv'],
    by simp [hr, hr']⟩

end AIso

section Invariance

variable {D E : Type} {M : AMap D} {N : AMap E} {e : D ≃ E}
  (he : ∀ d, e (M.edge d) = N.edge (e d)) (hv : ∀ d, e (M.vertex d) = N.vertex (e d))
  (hr : e M.root = N.root)
include he hv

theorem iso_face (d : D) : e (M.face d) = N.face (e d) := by
  rw [AMap.face_apply, AMap.face_apply, hv, he]

include hr

theorem iso_isExt (d : D) : N.IsExt (e d) ↔ M.IsExt d := by
  unfold AMap.IsExt
  rw [← hr, ← he]
  exact conj_sameCycle e (iso_face he hv)

theorem iso_perim : M.perim = N.perim :=
  Nat.card_congr (e.subtypeEquiv fun d => (iso_isExt he hv hr d).symm)

theorem iso_inner : M.inner = N.inner := by
  apply Nat.card_congr
  refine (orbitEquiv e hv).subtypeEquiv ?_
  intro v
  constructor
  · intro h d' hd'
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [iso_isExt he hv hr]
    apply h d
    apply (orbitEquiv e hv).injective
    rw [orbitEquiv_orbit, hd']
  · intro h d hd
    rw [← iso_isExt he hv hr]
    apply h
    rw [← orbitEquiv_orbit, hd]

theorem iso_extV : M.extV = N.extV := by
  apply Nat.card_congr
  refine (orbitEquiv e hv).subtypeEquiv ?_
  intro v
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨e d, (iso_isExt he hv hr d).mpr hd, rfl⟩
  · rintro ⟨d', hd', hv'⟩
    obtain ⟨d, rfl⟩ := e.surjective d'
    refine ⟨d, (iso_isExt he hv hr d).mp hd', ?_⟩
    apply (orbitEquiv e hv).injective
    rw [orbitEquiv_orbit, hv']

theorem iso_simple : M.Simple ↔ N.Simple := by
  unfold AMap.Simple
  rw [iso_extV he hv hr, iso_perim he hv hr]

theorem iso_tri : M.Tri ↔ N.Tri := by
  rw [AMap.tri_iff, AMap.tri_iff]
  have hcard (d : D) : Nat.card {d' // M.face.SameCycle d d'} =
      Nat.card {d' // N.face.SameCycle (e d) d'} :=
    Nat.card_congr (e.subtypeEquiv fun d' => (conj_sameCycle e (iso_face he hv)).symm)
  constructor
  · intro h d' hd'
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [← hcard]
    exact h d (fun hx => hd' ((iso_isExt he hv hr d).mpr hx))
  · intro h d hd
    rw [hcard]
    exact h (e d) (fun hx => hd ((iso_isExt he hv hr d).mp hx))

theorem iso_vInner : M.VInner ↔ N.VInner := by
  unfold AMap.VInner
  rw [← hr, ← iso_face he hv, ← iso_face he hv]
  constructor
  · intro h d' hd' hs
    obtain ⟨d, rfl⟩ := e.surjective d'
    exact h d ((iso_isExt he hv hr d).mp hd') ((conj_sameCycle e hv).mp hs)
  · intro h d hd hs
    exact h (e d) ((iso_isExt he hv hr d).mpr hd) ((conj_sameCycle e hv).mpr hs)

omit hr in
theorem iso_rc [Finite D] [Finite E] (h : RotationConnected M.edge M.vertex) :
    RotationConnected N.edge N.vertex := by
  rw [rc_iff] at h ⊢
  intro C hC x hx y
  have hC' : Closed M.edge M.vertex (fun d => C (e d)) := by
    intro d hd
    show C (e (M.edge d)) ∧ C (e (M.vertex d))
    rw [he, hv]
    exact hC _ hd
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  exact h _ hC' x' hx y'

omit hr in
theorem iso_valid [Finite D] [Finite E] (h : M.Valid) : N.Valid := by
  obtain ⟨hi, hf, hc, hg⟩ := h
  refine ⟨?_, ?_, iso_rc he hv hc, ?_⟩
  · intro d'
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [← he, ← he, hi]
  · intro d' hd
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [← he] at hd
    exact hf d (e.injective hd)
  · rw [← card_orbit_conj e hv, ← card_orbit_conj e (iso_face he hv), ← Nat.card_congr e]
    exact hg

end Invariance

namespace AIso

variable {D E : Type} {M : AMap D} {N : AMap E}

theorem perim_eq (h : AIso M N) : M.perim = N.perim := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_perim he hv hr

theorem inner_eq (h : AIso M N) : M.inner = N.inner := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_inner he hv hr

theorem simple_iff (h : AIso M N) : M.Simple ↔ N.Simple := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_simple he hv hr

theorem tri_iff (h : AIso M N) : M.Tri ↔ N.Tri := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_tri he hv hr

theorem vInner_iff (h : AIso M N) : M.VInner ↔ N.VInner := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_vInner he hv hr

theorem valid [Finite D] [Finite E] (h : AIso M N) (hM : M.Valid) : N.Valid := by
  obtain ⟨e, he, hv, _⟩ := h
  exact iso_valid he hv hM

theorem card_eq (h : AIso M N) : Nat.card D = Nat.card E := by
  obtain ⟨e, _, _, _⟩ := h
  exact Nat.card_congr e

end AIso

/-! ### Raw maps and quotient classes -/

/-- A raw boundary map as a rooted map on its darts. -/
def toA {m : ℕ} (R : RawBoundaryMap m) : AMap (Fin (2 * m)) :=
  ⟨R.rotation.edge, R.rotation.vertex, R.rootDart⟩

theorem toA_inner {m : ℕ} (R : RawBoundaryMap m) :
    R.innerVertexCount = (toA R).inner := by
  simp only [AMap.inner, toA, RawBoundaryMap.innerVertexCount,
    RawBoundaryMap.IsExternal, AMap.IsExt, AMap.face, PlanarRotationSystem.facePerm, orbit_eq_mk]

theorem toA_simple {m : ℕ} (R : RawBoundaryMap m) :
    R.IsSimpleBoundary ↔ (toA R).Simple := by
  change (Nat.card {v : OrbitClass R.rotation.vertex //
      ∃ d, R.IsExternal d ∧ BGW.RandomMaps.orbit R.rotation.vertex d = v} = R.perimeter) ↔ _
  simp only [AMap.Simple, AMap.extV, AMap.perim, toA, RawBoundaryMap.perimeter,
    AMap.IsExt, AMap.face, orbit_eq_mk]
  rfl

theorem toA_tri {m : ℕ} (R : RawBoundaryMap m) :
    R.IsTriangulation ↔ (toA R).Tri := by
  simp only [AMap.Tri, AMap.face, toA, RawBoundaryMap.IsTriangulation,
    RawBoundaryMap.externalFace, PlanarRotationSystem.faceDegree,
    PlanarRotationSystem.facePerm, orbit_eq_mk]

theorem toA_valid {m : ℕ} (R : RawBoundaryMap m) : (toA R).Valid := by
  refine ⟨R.rotation.edge_involutive, R.rotation.edge_fixedPointFree, R.rotation.connected, ?_⟩
  have h := R.rotation.genus_zero
  rw [show Nat.card (Fin (2 * m)) = 2 * m by simp]
  change 2 * (Nat.card (OrbitClass R.rotation.vertex) +
    Nat.card (OrbitClass (R.rotation.edge.trans R.rotation.vertex))) = 2 * m + 4
  omega

theorem aiso_iff_rawIso {m : ℕ} (R S : RawBoundaryMap m) :
    AIso (toA R) (toA S) ↔ RawBoundaryMapIso R S := by
  rw [rawBoundaryMapIso_iff]
  constructor
  · rintro ⟨e, he, hv, hr⟩
    exact ⟨e, he, hv, hr⟩
  · rintro ⟨e, he, hv, hr⟩
    exact ⟨e, he, hv, hr⟩

theorem sigma_eq_iff {k k' : ℕ} (R : RawBoundaryMap k) (S : RawBoundaryMap k') :
    (⟨k, BoundaryMap.ofRaw R⟩ : Σ m, BoundaryMap m) = ⟨k', BoundaryMap.ofRaw S⟩ ↔
      AIso (toA R) (toA S) := by
  constructor
  · intro h
    have hk : k = k' := congrArg Sigma.fst h
    subst hk
    have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact (aiso_iff_rawIso R S).mpr (BoundaryMap.ofRaw_eq_iff.mp h')
  · intro h
    have hc := h.card_eq
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
    have hk : k = k' := by omega
    subst hk
    rw [BoundaryMap.ofRaw_eq_iff.mpr ((aiso_iff_rawIso R S).mp h)]

section Realize

variable {D : Type}

theorem card_eq_two_mul {M : AMap D} (hM : M.Valid) :
    Nat.card D = 2 * (Nat.card D / 2) := by
  have := hM.2.2.2
  omega

/-- The dart numbering of a valid map. -/
def finEquiv [Finite D] {M : AMap D} (hM : M.Valid) : D ≃ Fin (2 * (Nat.card D / 2)) :=
  (Finite.equivFin D).trans (finCongr (card_eq_two_mul hM))

/-- The renumbered map on `Fin (2 * m)`. -/
def renum [Finite D] {M : AMap D} (hM : M.Valid) : AMap (Fin (2 * (Nat.card D / 2))) :=
  ⟨(finEquiv hM).permCongr M.edge, (finEquiv hM).permCongr M.vertex, finEquiv hM M.root⟩

theorem aiso_renum [Finite D] {M : AMap D} (hM : M.Valid) : AIso M (renum hM) :=
  ⟨finEquiv hM, fun d => by simp [renum, Equiv.permCongr_apply],
    fun d => by simp [renum, Equiv.permCongr_apply], rfl⟩

theorem renum_valid [Finite D] {M : AMap D} (hM : M.Valid) : (renum hM).Valid :=
  (aiso_renum hM).valid hM

/-- The raw boundary map of a valid map. -/
def toRaw [Finite D] {M : AMap D} (hM : M.Valid) : RawBoundaryMap (Nat.card D / 2) where
  rotation :=
    { edge := (renum hM).edge
      vertex := (renum hM).vertex
      edge_involutive := (renum_valid hM).1
      edge_fixedPointFree := (renum_valid hM).2.1
      connected := (renum_valid hM).2.2.1
      genus_zero := by
        have h := (renum_valid hM).2.2.2
        rw [show Nat.card (Fin (2 * (Nat.card D / 2))) = 2 * (Nat.card D / 2) by simp] at h
        change Nat.card (OrbitClass (renum hM).vertex) +
          Nat.card (OrbitClass (renum hM).face) = _
        omega }
  rootDart := (renum hM).root

theorem aiso_toRaw [Finite D] {M : AMap D} (hM : M.Valid) : AIso M (toA (toRaw hM)) :=
  aiso_renum hM

/-- The rooted quotient class of a valid map. -/
def realize [Finite D] (M : AMap D) (hM : M.Valid) : Σ m, BoundaryMap m :=
  ⟨Nat.card D / 2, BoundaryMap.ofRaw (toRaw hM)⟩

theorem realize_eq_iff [Finite D] {E : Type} [Finite E] {M : AMap D} {N : AMap E}
    (hM : M.Valid) (hN : N.Valid) : realize M hM = realize N hN ↔ AIso M N := by
  unfold realize
  rw [sigma_eq_iff]
  constructor
  · intro h
    exact (aiso_toRaw hM).trans (h.trans (aiso_toRaw hN).symm)
  · intro h
    exact (aiso_toRaw hM).symm.trans (h.trans (aiso_toRaw hN))

theorem realize_eq_mk_iff [Finite D] {M : AMap D} (hM : M.Valid) {k : ℕ}
    (R : RawBoundaryMap k) :
    realize M hM = ⟨k, BoundaryMap.ofRaw R⟩ ↔ AIso M (toA R) := by
  unfold realize
  rw [sigma_eq_iff]
  constructor
  · intro h
    exact (aiso_toRaw hM).trans h
  · intro h
    exact (aiso_toRaw hM).symm.trans h

theorem realize_perimeter [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).2.perimeter = M.perim := by
  show (BoundaryMap.ofRaw (toRaw hM)).perimeter = _
  rw [BoundaryMap.perimeter_ofRaw]
  exact ((aiso_toRaw hM).perim_eq).symm

theorem realize_inner [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).2.innerVertexCount = M.inner := by
  show (BoundaryMap.ofRaw (toRaw hM)).innerVertexCount = _
  rw [BoundaryMap.innerVertexCount_ofRaw]
  exact (toA_inner _).trans (aiso_toRaw hM).inner_eq.symm

theorem realize_simple [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).2.IsSimpleBoundary ↔ M.Simple := by
  show (BoundaryMap.ofRaw (toRaw hM)).IsSimpleBoundary ↔ _
  rw [BoundaryMap.isSimpleBoundary_ofRaw]
  exact (toA_simple _).trans (aiso_toRaw hM).simple_iff.symm

theorem realize_tri [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).2.IsTriangulation ↔ M.Tri := by
  show (BoundaryMap.ofRaw (toRaw hM)).IsTriangulation ↔ _
  rw [BoundaryMap.isTriangulation_ofRaw]
  exact (toA_tri _).trans (aiso_toRaw hM).tri_iff.symm

theorem realize_fst [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).1 = Nat.card D / 2 := rfl

end Realize

/-- A chosen raw representative. -/
def repRaw {m : ℕ} (M : BoundaryMap m) : RawBoundaryMap m :=
  (BoundaryMap.ofRaw_surjective M).choose

theorem ofRaw_repRaw {m : ℕ} (M : BoundaryMap m) : BoundaryMap.ofRaw (repRaw M) = M :=
  (BoundaryMap.ofRaw_surjective M).choose_spec

/-- A chosen representative map of a quotient class. -/
def rep (F : Σ m, BoundaryMap m) : AMap (Fin (2 * F.1)) := toA (repRaw F.2)

theorem rep_valid (F : Σ m, BoundaryMap m) : (rep F).Valid := toA_valid _

theorem realize_rep (F : Σ m, BoundaryMap m) : realize (rep F) (rep_valid F) = F := by
  obtain ⟨k, M⟩ := F
  have h := (realize_eq_mk_iff (rep_valid ⟨k, M⟩) (repRaw M)).mpr (AIso.refl _)
  rw [h, ofRaw_repRaw]

theorem rep_perim (F : Σ m, BoundaryMap m) : (rep F).perim = F.2.perimeter := by
  conv_rhs => rw [← ofRaw_repRaw F.2]
  rw [BoundaryMap.perimeter_ofRaw]
  rfl

theorem rep_inner (F : Σ m, BoundaryMap m) : (rep F).inner = F.2.innerVertexCount := by
  conv_rhs => rw [← ofRaw_repRaw F.2]
  rw [BoundaryMap.innerVertexCount_ofRaw]
  exact (toA_inner _).symm

theorem rep_simple (F : Σ m, BoundaryMap m) : (rep F).Simple ↔ F.2.IsSimpleBoundary := by
  conv_rhs => rw [← ofRaw_repRaw F.2]
  rw [BoundaryMap.isSimpleBoundary_ofRaw]
  exact (toA_simple _).symm

theorem rep_tri (F : Σ m, BoundaryMap m) : (rep F).Tri ↔ F.2.IsTriangulation := by
  conv_rhs => rw [← ofRaw_repRaw F.2]
  rw [BoundaryMap.isTriangulation_ofRaw]
  exact (toA_tri _).symm

/-! ### Small facts -/

theorem sc_step {α : Type} (f : Perm α) (x : α) : f.SameCycle x (f x) :=
  Perm.sameCycle_apply_right.mpr (SameCycle.refl f x)

theorem bool_sameCycle (a b : Bool) :
    (Equiv.swap true false : Perm Bool).SameCycle a b := by
  have h : ∀ c : Bool, (Equiv.swap true false : Perm Bool).SameCycle true c := by
    intro c
    cases c
    · exact ⟨1, by simp⟩
    · exact SameCycle.refl _ _
  exact (h a).symm.trans (h b)

theorem card_three {α : Type} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Nat.card {z // z = a ∨ z = b ∨ z = c} = 3 := by
  have h : Nat.card {z // z = a ∨ z = b ∨ z = c} = Nat.card ({a, b, c} : Set α) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => by simp)
  rw [h, Nat.card_coe_set_eq]
  exact Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩

theorem card_class_congr {α : Type} {f : Perm α} {y y' : α} (h : f.SameCycle y y') :
    Nat.card {z // f.SameCycle y z} = Nat.card {z // f.SameCycle y' z} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun hz => h.symm.trans hz,
    fun hz => h.trans hz⟩)

theorem card_inl_class {α β : Type} (P : α → Prop) :
    Nat.card {z : α ⊕ β // ∃ x, z = Sum.inl x ∧ P x} = Nat.card {x // P x} := by
  symm
  apply Nat.card_eq_of_bijective (fun x : {x // P x} => (⟨Sum.inl x.1, x.1, rfl, x.2⟩ :
    {z : α ⊕ β // ∃ x, z = Sum.inl x ∧ P x}))
  constructor
  · intro a b h
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
  · rintro ⟨z, x, rfl, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem card_inr_class {α β : Type} (P : β → Prop) :
    Nat.card {z : α ⊕ β // ∃ x, z = Sum.inr x ∧ P x} = Nat.card {x // P x} := by
  symm
  apply Nat.card_eq_of_bijective (fun x : {x // P x} => (⟨Sum.inr x.1, x.1, rfl, x.2⟩ :
    {z : α ⊕ β // ∃ x, z = Sum.inr x ∧ P x}))
  constructor
  · intro a b h
    exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))
  · rintro ⟨z, x, rfl, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-! ### Root data -/

namespace AMap

variable {D : Type} (M : AMap D)

/-- The first external dart, `edge root`. -/
def t2 : D := M.edge M.root

/-- The external dart before `t2`. -/
def t1 : D := M.face.symm M.t2

theorem face_t1 : M.face M.t1 = M.t2 := by simp [t1]

theorem isExt_t2 : M.IsExt M.t2 := SameCycle.refl _ _

theorem isExt_t1 : M.IsExt M.t1 := by
  have h := (M.isExt_face_iff M.t1).mp
  rw [face_t1] at h
  exact h M.isExt_t2

theorem isExt_iff_t1 (x : D) : M.face.SameCycle M.t1 x ↔ M.IsExt x := by
  have h : M.face.SameCycle M.t2 M.t1 := by
    rw [← face_t1]
    exact (sc_step M.face M.t1).symm
  exact ⟨fun hx => h.trans hx, fun hx => h.symm.trans hx⟩

end AMap

/-! ### Root-edge insertion -/

section Ins

variable {D : Type} [DecidableEq D] (M : AMap D)

/-- The vertex rotation after inserting the reverse root dart before `t1`. -/
def ins0 : Perm (D ⊕ Bool) :=
  Equiv.swap (Sum.inr false) (Sum.inl M.t1) * Perm.sumCongr M.vertex 1

/-- The dart after the new root dart around its origin. -/
def insX : D ⊕ Bool := ins0 M (Sum.inl (M.edge M.t2))

/-- Insert a root edge from the target of `t2` to the origin of `t1`, cutting off the triangle
`(root, t1, t2)`. -/
def ins : AMap (D ⊕ Bool) where
  edge := Perm.sumCongr M.edge (Equiv.swap true false)
  vertex := Equiv.swap (Sum.inr true) (insX M) * ins0 M
  root := Sum.inr true

/-- The face permutation before splitting off the triangle. -/
def psi : Perm (D ⊕ Bool) :=
  Equiv.swap (Sum.inr false) (Sum.inl M.t1) * Perm.sumCongr M.face (Equiv.swap true false)

theorem ins_face : (ins M).face = Equiv.swap (Sum.inr true) (insX M) * psi M := by
  ext y
  rcases y with x | b <;> rfl

theorem insX_eq :
    insX M = Equiv.swap (Sum.inr false) (Sum.inl M.t1) (Sum.inl (M.face M.t2)) := rfl

theorem insX_ne_rI : insX M ≠ Sum.inr true := by
  rw [insX_eq]
  intro h
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h
  cases h

theorem insX_ne_t1 : insX M ≠ Sum.inl M.t1 := by
  rw [insX_eq]
  intro h
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
  cases h

variable {M}

theorem insX_ne_t2 (h12 : M.t1 ≠ M.t2) : insX M ≠ Sum.inl M.t2 := by
  rw [insX_eq]
  intro h
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (by simp)
    (by simpa using h12.symm)] at h
  have h' : M.face M.t2 = M.t2 := Sum.inl_injective h
  apply h12
  show M.face.symm M.t2 = M.t2
  rw [Equiv.symm_apply_eq]
  exact h'.symm

variable (M)

theorem psi_rI : psi M (Sum.inr true) = Sum.inl M.t1 := by
  simp [psi]

theorem psi_aI : psi M (Sum.inr false) = Sum.inr true := by
  show Equiv.swap (Sum.inr false) (Sum.inl M.t1) (Sum.inr (Equiv.swap true false false)) = _
  rw [Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

variable {M}

theorem psi_t1 (h12 : M.t1 ≠ M.t2) : psi M (Sum.inl M.t1) = Sum.inl M.t2 := by
  simp only [psi, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, AMap.face_t1]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h12.symm)

variable (M)

theorem psi_t2 : psi M (Sum.inl M.t2) = insX M := rfl

variable {M}

variable (M) in
theorem insFace_rI : (ins M).face (Sum.inr true) = Sum.inl M.t1 := by
  rw [ins_face, Perm.mul_apply, psi_rI]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (insX_ne_t1 M).symm

theorem insFace_t1 (h12 : M.t1 ≠ M.t2) :
    (ins M).face (Sum.inl M.t1) = Sum.inl M.t2 := by
  rw [ins_face, Perm.mul_apply, psi_t1 h12]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (insX_ne_t2 h12).symm

variable (M)

theorem insFace_t2 : (ins M).face (Sum.inl M.t2) = Sum.inr true := by
  rw [ins_face, Perm.mul_apply, psi_t2, Equiv.swap_apply_right]

theorem insFace_aI : (ins M).face (Sum.inr false) = insX M := by
  rw [ins_face, Perm.mul_apply, psi_aI, Equiv.swap_apply_left]

theorem ins_edge_rI : (ins M).edge (ins M).root = Sum.inr false := rfl

variable {M}

theorem psi_sameCycle_rI_X (h12 : M.t1 ≠ M.t2) :
    (psi M).SameCycle (Sum.inr true) (insX M) := by
  have h1 := sc_step (psi M) (Sum.inr true)
  rw [psi_rI] at h1
  have h2 := sc_step (psi M) (Sum.inl M.t1)
  rw [psi_t1 h12] at h2
  have h3 := sc_step (psi M) (Sum.inl M.t2)
  rw [psi_t2] at h3
  exact h1.trans (h2.trans h3)

section Fintype

variable [Fintype D]

/-- The triangle cut off by the new root edge. -/
theorem ins_triangle (h12 : M.t1 ≠ M.t2) (y : D ⊕ Bool) :
    (ins M).face.SameCycle (Sum.inr true) y ↔
      y = Sum.inr true ∨ y = Sum.inl M.t1 ∨ y = Sum.inl M.t2 := by
  constructor
  · intro h
    apply closed_sameCycle (C := fun z => z = Sum.inr true ∨ z = Sum.inl M.t1 ∨
      z = Sum.inl M.t2) _ (Or.inl rfl) h
    rintro z (rfl | rfl | rfl)
    · exact Or.inr (Or.inl (insFace_rI M))
    · exact Or.inr (Or.inr (insFace_t1 h12))
    · exact Or.inl (insFace_t2 M)
  · rintro (rfl | rfl | rfl)
    · exact SameCycle.refl _ _
    · rw [← insFace_rI M]
      exact sc_step _ _
    · have h := (sc_step (ins M).face (Sum.inr true)).trans (sc_step (ins M).face _)
      rwa [insFace_rI M, insFace_t1 h12] at h

omit [DecidableEq D] [Fintype D] in
theorem psi_merge_not :
    ¬ (Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inr false)
      (Sum.inl M.t1) := by
  intro h
  obtain ⟨x, hx, _⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp h
  cases hx

omit [DecidableEq D] [Fintype D] in
theorem psi0_sameCycle_inr (b : Bool) (z : D ⊕ Bool) :
    (Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inr b) z ↔
      ∃ b', z = Sum.inr b' := by
  rw [sumCongr_sameCycle_inr]
  exact ⟨fun ⟨b', h, _⟩ => ⟨b', h⟩, fun ⟨b', h⟩ => ⟨b', h, bool_sameCycle _ _⟩⟩

omit [DecidableEq D] [Fintype D] in
theorem psi0_sameCycle_t1 (z : D ⊕ Bool) :
    (Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inl M.t1) z ↔
      ∃ x, z = Sum.inl x ∧ M.IsExt x := by
  rw [sumCongr_sameCycle_inl]
  simp only [M.isExt_iff_t1]

/-- The merged cycle: the external face of `M` together with the two new darts. -/
theorem psi_sameCycle (y : D ⊕ Bool) :
    (psi M).SameCycle (Sum.inr true) y ↔
      y = Sum.inr true ∨ y = Sum.inr false ∨ ∃ x, y = Sum.inl x ∧ M.IsExt x := by
  unfold psi
  rw [merge_sameCycle psi_merge_not, psi0_sameCycle_inr, psi0_sameCycle_inr,
    psi0_sameCycle_inr, psi0_sameCycle_t1, psi0_sameCycle_t1]
  constructor
  · rintro (⟨b, rfl⟩ | ⟨_, ⟨b, rfl⟩ | h⟩)
    · cases b <;> simp
    · cases b <;> simp
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | h)
    · exact Or.inl ⟨true, rfl⟩
    · exact Or.inl ⟨false, rfl⟩
    · exact Or.inr ⟨Or.inl ⟨true, rfl⟩, Or.inr h⟩

/-- External darts after the insertion. -/
theorem ins_isExt (h12 : M.t1 ≠ M.t2) (y : D ⊕ Bool) :
    (ins M).IsExt y ↔ y = Sum.inr false ∨
      ∃ x, y = Sum.inl x ∧ M.IsExt x ∧ x ≠ M.t1 ∧ x ≠ M.t2 := by
  have hX : (ins M).face.SameCycle (Sum.inr false) (insX M) := by
    have := sc_step (ins M).face (Sum.inr false)
    rwa [insFace_aI] at this
  have hRX := psi_sameCycle_rI_X h12
  unfold AMap.IsExt
  rw [ins_edge_rI]
  constructor
  · intro h
    have hXy : (ins M).face.SameCycle (insX M) y := hX.symm.trans h
    rw [ins_face] at hXy
    have hψ : (psi M).SameCycle (Sum.inr true) y := hRX.trans (split_imp hRX hXy)
    have hnot : ¬ (ins M).face.SameCycle (Sum.inr true) y := by
      intro hr
      have := (ins_triangle h12 _).mp (hr.trans h.symm)
      rcases this with h' | h' | h' <;> cases h'
    rw [ins_triangle h12] at hnot
    rcases (psi_sameCycle y).mp hψ with rfl | rfl | ⟨x, rfl, hx⟩
    · exact absurd (Or.inl rfl) hnot
    · exact Or.inl rfl
    · refine Or.inr ⟨x, rfl, hx, fun h => hnot (Or.inr (Or.inl (by rw [h]))),
        fun h => hnot (Or.inr (Or.inr (by rw [h])))⟩
  · rintro (rfl | ⟨x, rfl, hx, h1, h2⟩)
    · exact SameCycle.refl _ _
    · have hψ := (psi_sameCycle (Sum.inl x)).mpr (Or.inr (Or.inr ⟨x, rfl, hx⟩))
      rcases split_endpoints (b := insX M) hψ with h | h
      · rw [← ins_face, ins_triangle h12] at h
        rcases h with h | h | h
        · cases h
        · exact absurd (Sum.inl_injective h) h1
        · exact absurd (Sum.inl_injective h) h2
      · rw [← ins_face] at h
        exact hX.trans h

theorem ins_perim (h12 : M.t1 ≠ M.t2) : (ins M).perim + 1 = M.perim := by
  unfold AMap.perim
  change Nat.card ({y | (ins M).IsExt y} : Set _) + 1 = Nat.card ({x | M.IsExt x} : Set _)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hset : {y | (ins M).IsExt y} =
      insert (Sum.inr false) (Sum.inl '' ({x | M.IsExt x} \ {M.t1, M.t2})) := by
    ext y
    rw [Set.mem_ofPred_eq, ins_isExt h12]
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (h | ⟨x, rfl, hx, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    · rintro (h | ⟨x, ⟨hx, h1, h2⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, rfl, hx, h1, h2⟩
  rw [hset, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _
    Sum.inl_injective]
  have hsub : ({M.t1, M.t2} : Set D) ⊆ {x | M.IsExt x} := by
    intro x hx
    rcases hx with rfl | rfl
    · exact M.isExt_t1
    · exact M.isExt_t2
  have h := Set.ncard_sdiff_add_ncard_of_subset hsub
  rw [Set.ncard_pair h12] at h
  omega

omit [Fintype D] in
theorem ins0_fix_rI : ins0 M (Sum.inr true) = Sum.inr true := by
  show Equiv.swap (Sum.inr false) (Sum.inl M.t1) (Sum.inr true) = _
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

theorem ins_card_vertex :
    Nat.card (OrbitClass (ins M).vertex) = Nat.card (OrbitClass M.vertex) := by
  have h0 : Nat.card (OrbitClass (Perm.sumCongr M.vertex (1 : Perm Bool))) =
      Nat.card (OrbitClass M.vertex) + 2 := by
    rw [card_orbit_sumCongr, card_orbit_one_bool]
  have h1 : Nat.card (OrbitClass (ins0 M)) + 1 =
      Nat.card (OrbitClass (Perm.sumCongr M.vertex (1 : Perm Bool))) := by
    apply card_merge (by simp)
    intro h
    obtain ⟨x, hx, _⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp h
    cases hx
  have h2 : Nat.card (OrbitClass (ins M).vertex) + 1 = Nat.card (OrbitClass (ins0 M)) := by
    apply card_merge (insX_ne_rI M).symm
    intro h
    exact insX_ne_rI M (h.eq_of_left ins0_fix_rI).symm
  omega

theorem ins_card_face (h12 : M.t1 ≠ M.t2) :
    Nat.card (OrbitClass (ins M).face) = Nat.card (OrbitClass M.face) + 1 := by
  have h0 : Nat.card (OrbitClass (Perm.sumCongr M.face (Equiv.swap true false))) =
      Nat.card (OrbitClass M.face) + 1 := by
    rw [card_orbit_sumCongr, card_orbit_swap_bool]
  have h1 : Nat.card (OrbitClass (psi M)) + 1 =
      Nat.card (OrbitClass (Perm.sumCongr M.face (Equiv.swap true false))) :=
    card_merge (by simp) psi_merge_not
  have h2 : Nat.card (OrbitClass (ins M).face) = Nat.card (OrbitClass (psi M)) + 1 := by
    rw [ins_face]
    exact card_split (insX_ne_rI M).symm (psi_sameCycle_rI_X h12)
  omega

theorem ins_vertex_inl (x y : D) :
    (ins M).vertex.SameCycle (Sum.inl x) (Sum.inl y) ↔ M.vertex.SameCycle x y := by
  change (Equiv.swap (Sum.inr true) (insX M) * ins0 M).SameCycle _ _ ↔ _
  rw [insert_sameCycle ins0_fix_rI (insX_ne_rI M) (by simp) (by simp)]
  unfold ins0
  rw [insert_sameCycle (by simp) (by simp) (by simp) (by simp), sumCongr_sameCycle_inl]
  simp

theorem ins_vertex_aI (y : D) :
    (ins M).vertex.SameCycle (Sum.inr false) (Sum.inl y) ↔ M.vertex.SameCycle M.t1 y := by
  change (Equiv.swap (Sum.inr true) (insX M) * ins0 M).SameCycle _ _ ↔ _
  rw [insert_sameCycle ins0_fix_rI (insX_ne_rI M) (by simp) (by simp)]
  unfold ins0
  rw [insert_sameCycle_self (by simp) (by simp) (by simp), sumCongr_sameCycle_inl]
  simp

theorem ins_valid (hM : M.Valid) (h12 : M.t1 ≠ M.t2) : (ins M).Valid := by
  obtain ⟨hi, hf, hc, hg⟩ := hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | b)
    · simp [ins, hi]
    · cases b <;> rfl
  · rintro (x | b)
    · simpa [ins] using hf x
    · cases b <;> simp [ins]
  · rw [rc_iff] at hc ⊢
    intro C hC y0 hy0 y
    have hvert : ∀ a b, C a → (ins M).vertex.SameCycle a b → C b :=
      fun a b ha hab => closed_sameCycle (fun z hz => (hC z hz).2) ha hab
    have hC' : Closed M.edge M.vertex (fun x => C (Sum.inl x)) := by
      intro x hx
      refine ⟨(hC _ hx).1, hvert _ _ hx ((ins_vertex_inl x _).mpr (sc_step _ _))⟩
    have ht1 : C (Sum.inl M.t1) := by
      have hb : ∀ b, C (Sum.inr b) → C (Sum.inl M.t1) := by
        intro b hb
        have ha : C (Sum.inr false) := by
          cases b
          · exact hb
          · exact (hC _ hb).1
        have := (hC _ ha).2
        change C ((Equiv.swap (Sum.inr true) (insX M) * ins0 M) (Sum.inr false)) at this
        rwa [Perm.mul_apply, show ins0 M (Sum.inr false) = Sum.inl M.t1 by
          exact Equiv.swap_apply_left (Sum.inr false) (Sum.inl M.t1),
          Equiv.swap_apply_of_ne_of_ne (by simp) (insX_ne_t1 M).symm] at this
      rcases y0 with x | b
      · exact hc _ hC' x hy0 M.t1
      · exact hb b hy0
    have hall : ∀ x, C (Sum.inl x) := fun x => hc _ hC' M.t1 ht1 x
    have hR : C (Sum.inr true) := by
      have h := (hC _ ((hC _ (hall M.t2)).1)).2
      have : (ins M).vertex ((ins M).edge (Sum.inl M.t2)) = Sum.inr true := insFace_t2 M
      rwa [this] at h
    rcases y with x | b
    · exact hall x
    · cases b
      · exact (hC _ hR).1
      · exact hR
  · rw [ins_card_vertex, ins_card_face h12, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
    omega

omit [Fintype D] in
theorem ins_vertex_triangle (h12 : M.t1 ≠ M.t2) :
    (ins M).face ((ins M).face (ins M).root) = Sum.inl M.t2 := by
  change (ins M).face ((ins M).face (Sum.inr true)) = _
  rw [insFace_rI M, insFace_t1 h12]

theorem ins_simple_iff (h12 : M.t1 ≠ M.t2) : (ins M).Simple ↔
    ∀ x y, M.IsExt x → M.IsExt y → x ≠ M.t2 → y ≠ M.t2 → M.vertex.SameCycle x y → x = y := by
  rw [AMap.simple_iff]
  constructor
  · intro h x y hx hy hx2 hy2 hxy
    let ι : D → D ⊕ Bool := fun z => if z = M.t1 then Sum.inr false else Sum.inl z
    have hext : ∀ z, M.IsExt z → z ≠ M.t2 → (ins M).IsExt (ι z) := by
      intro z hz hz2
      rw [ins_isExt h12]
      by_cases h1 : z = M.t1
      · simp [ι, h1]
      · simp only [ι, h1, ite_false]
        exact Or.inr ⟨z, rfl, hz, h1, hz2⟩
    have hsc : (ins M).vertex.SameCycle (ι x) (ι y) := by
      by_cases h1 : x = M.t1 <;> by_cases h2 : y = M.t1 <;> simp only [ι, h1, h2, ite_true,
        ite_false]
      · exact SameCycle.refl _ _
      · exact (ins_vertex_aI y).mpr (h1 ▸ hxy)
      · exact ((ins_vertex_aI x).mpr (h2 ▸ hxy.symm)).symm
      · exact (ins_vertex_inl x y).mpr hxy
    have heq := h _ _ (hext x hx hx2) (hext y hy hy2) hsc
    by_cases h1 : x = M.t1 <;> by_cases h2 : y = M.t1 <;> simp only [ι, h1, h2, ite_true,
      ite_false] at heq
    · rw [h1, h2]
    · cases heq
    · cases heq
    · exact Sum.inl_injective heq
  · intro h d d' hd hd' hdd
    rw [ins_isExt h12] at hd hd'
    rcases hd with rfl | ⟨x, rfl, hx, hx1, hx2⟩ <;>
      rcases hd' with rfl | ⟨y, rfl, hy, hy1, hy2⟩
    · rfl
    · exact absurd (h _ _ M.isExt_t1 hy h12 hy2 ((ins_vertex_aI y).mp hdd)).symm hy1
    · exact absurd (h _ _ M.isExt_t1 hx h12 hx2 ((ins_vertex_aI x).mp hdd.symm)).symm hx1
    · rw [h x y hx hy hx2 hy2 ((ins_vertex_inl x y).mp hdd)]

theorem ins_vInner_iff (h12 : M.t1 ≠ M.t2) : (ins M).VInner ↔
    ∀ x, M.IsExt x → x ≠ M.t2 → ¬ M.vertex.SameCycle M.t2 x := by
  unfold AMap.VInner
  rw [ins_vertex_triangle h12]
  constructor
  · intro h x hx hx2 hs
    by_cases h1 : x = M.t1
    · subst h1
      exact h (Sum.inr false) ((ins_isExt h12 _).mpr (Or.inl rfl))
        ((ins_vertex_aI M.t2).mpr hs.symm).symm
    · exact h (Sum.inl x) ((ins_isExt h12 _).mpr (Or.inr ⟨x, rfl, hx, h1, hx2⟩))
        ((ins_vertex_inl _ _).mpr hs)
  · intro h d hd hs
    rw [ins_isExt h12] at hd
    rcases hd with rfl | ⟨x, rfl, hx, hx1, hx2⟩
    · exact h M.t1 M.isExt_t1 h12 ((ins_vertex_aI M.t2).mp hs.symm).symm
    · exact h x hx hx2 ((ins_vertex_inl _ _).mp hs)

theorem ins_face_inl (h12 : M.t1 ≠ M.t2) {x : D} (hx : ¬ M.IsExt x) (z : D ⊕ Bool) :
    (ins M).face.SameCycle (Sum.inl x) z ↔ ∃ x', z = Sum.inl x' ∧ M.face.SameCycle x x' := by
  have hRX := psi_sameCycle_rI_X h12
  have hout1 : ¬ ((psi M).SameCycle (Sum.inr true) (Sum.inl x) ∨
      (psi M).SameCycle (insX M) (Sum.inl x)) := by
    have hR : ¬ (psi M).SameCycle (Sum.inr true) (Sum.inl x) := by
      rw [psi_sameCycle]
      rintro (h | h | ⟨x', h, hx'⟩)
      · cases h
      · cases h
      · exact hx (Sum.inl_injective h ▸ hx')
    exact fun h => h.elim hR fun h' => hR (hRX.trans h')
  rw [ins_face, split_outside hout1]
  unfold psi
  have hout2 : ¬ ((Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inr false)
      (Sum.inl x) ∨ (Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inl M.t1)
      (Sum.inl x)) := by
    rw [psi0_sameCycle_inr, psi0_sameCycle_t1]
    rintro (⟨b, h⟩ | ⟨x', h, hx'⟩)
    · cases h
    · exact hx (Sum.inl_injective h ▸ hx')
  rw [split_outside hout2, sumCongr_sameCycle_inl]

theorem ins_tri_iff (h12 : M.t1 ≠ M.t2) : (ins M).Tri ↔ M.Tri := by
  rw [AMap.tri_iff, AMap.tri_iff]
  have hinl : ∀ x, ¬ M.IsExt x → Nat.card {z // (ins M).face.SameCycle (Sum.inl x) z} =
      Nat.card {x' // M.face.SameCycle x x'} := by
    intro x hx
    exact (Nat.card_congr (Equiv.subtypeEquivRight (ins_face_inl h12 hx))).trans
      (card_inl_class _)
  have htri : Nat.card {z // (ins M).face.SameCycle (Sum.inr true) z} = 3 := by
    rw [← card_three (show (Sum.inr true : D ⊕ Bool) ≠ Sum.inl M.t1 by simp)
      (show (Sum.inr true : D ⊕ Bool) ≠ Sum.inl M.t2 by simp)
      (show (Sum.inl M.t1 : D ⊕ Bool) ≠ Sum.inl M.t2 by simpa using h12)]
    exact Nat.card_congr (Equiv.subtypeEquivRight (ins_triangle h12))
  constructor
  · intro h x hx
    rw [← hinl x hx]
    apply h
    rw [ins_isExt h12]
    rintro (h' | ⟨x', h', hx', _⟩)
    · cases h'
    · exact hx (Sum.inl_injective h' ▸ hx')
  · intro h y hy
    rcases y with x | b
    · by_cases h1 : x = M.t1
      · subst h1
        rw [← card_class_congr ((ins_triangle h12 _).mpr (Or.inr (Or.inl rfl)))]
        exact htri
      by_cases h2 : x = M.t2
      · subst h2
        rw [← card_class_congr ((ins_triangle h12 _).mpr (Or.inr (Or.inr rfl)))]
        exact htri
      have hx : ¬ M.IsExt x := fun hx =>
        hy ((ins_isExt h12 _).mpr (Or.inr ⟨x, rfl, hx, h1, h2⟩))
      rw [hinl x hx]
      exact h x hx
    · cases b
      · exact absurd ((ins_isExt h12 _).mpr (Or.inl rfl)) hy
      · exact htri

end Fintype

end Ins

/-! ### Vertex gluing -/

section Glue

variable {D₁ D₂ : Type} [DecidableEq D₁] [DecidableEq D₂] (T₁ : AMap D₁) (T₂ : AMap D₂)

/-- The second external dart at the pinch vertex. -/
def glueG2 : D₁ ⊕ D₂ := Sum.inr (T₂.face T₂.t2)

omit [DecidableEq D₁] [DecidableEq D₂] in
theorem glueG2_def : (glueG2 (D₁ := D₁) T₂) = Sum.inr (T₂.face T₂.t2) := rfl

/-- Identify the origin of `t2` in `T₁` with the target of `t2` in `T₂`. -/
def glue : AMap (D₁ ⊕ D₂) where
  edge := Perm.sumCongr T₁.edge T₂.edge
  vertex := Equiv.swap (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) * Perm.sumCongr T₁.vertex T₂.vertex
  root := Sum.inl T₁.root

theorem glue_face : (glue T₁ T₂).face =
    Equiv.swap (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) * Perm.sumCongr T₁.face T₂.face := by
  ext y
  rcases y with x | x <;> rfl

theorem glue_t2 : (glue T₁ T₂).t2 = Sum.inl T₁.t2 := rfl

theorem glue_face_t1 : (glue T₁ T₂).face (Sum.inr T₂.t2) = Sum.inl T₁.t2 := by
  rw [glue_face, Perm.mul_apply]
  exact Equiv.swap_apply_right _ _

theorem glue_t1 : (glue T₁ T₂).t1 = Sum.inr T₂.t2 := by
  show (glue T₁ T₂).face.symm (Sum.inl T₁.t2) = _
  rw [Equiv.symm_apply_eq, glue_face_t1]

theorem glue_t12 : (glue T₁ T₂).t1 ≠ (glue T₁ T₂).t2 := by
  rw [glue_t1, glue_t2]
  simp

section Fintype

variable [Fintype D₁] [Fintype D₂]

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype D₁] [Fintype D₂] in
theorem glue_merge_not (f₁ : Perm D₁) (f₂ : Perm D₂) :
    ¬ (Perm.sumCongr f₁ f₂).SameCycle (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) := by
  intro h
  obtain ⟨x, hx, _⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp h
  cases hx

theorem glue_isExt (y : D₁ ⊕ D₂) : (glue T₁ T₂).IsExt y ↔
    (∃ x, y = Sum.inl x ∧ T₁.IsExt x) ∨ (∃ x, y = Sum.inr x ∧ T₂.IsExt x) := by
  unfold AMap.IsExt
  change (glue T₁ T₂).face.SameCycle (Sum.inl T₁.t2) y ↔ _
  rw [glue_face, merge_sameCycle (glue_merge_not T₁ T₂ _ _)]
  have hG2 : ∀ z, (Perm.sumCongr T₁.face T₂.face).SameCycle (glueG2 (D₁ := D₁) T₂) z ↔
      ∃ x, z = Sum.inr x ∧ T₂.IsExt x := by
    intro z
    rw [glueG2_def, sumCongr_sameCycle_inr]
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, (sc_step _ _).trans hx⟩
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, (sc_step _ _).symm.trans hx⟩
  have hG1 : ∀ z, (Perm.sumCongr T₁.face T₂.face).SameCycle (Sum.inl T₁.t2) z ↔
      ∃ x, z = Sum.inl x ∧ T₁.IsExt x := by
    intro z
    rw [sumCongr_sameCycle_inl]
    rfl
  rw [hG1, hG1, hG2, hG2]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact h
  · intro h
    exact Or.inr ⟨Or.inl ⟨T₁.t2, rfl, T₁.isExt_t2⟩, h⟩

theorem glue_perim : (glue T₁ T₂).perim = T₁.perim + T₂.perim := by
  unfold AMap.perim
  change Nat.card ({y | (glue T₁ T₂).IsExt y} : Set _) =
    Nat.card ({x | T₁.IsExt x} : Set _) + Nat.card ({x | T₂.IsExt x} : Set _)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hset : {y | (glue T₁ T₂).IsExt y} =
      Sum.inl '' {x | T₁.IsExt x} ∪ Sum.inr '' {x | T₂.IsExt x} := by
    ext y
    rw [Set.mem_ofPred_eq, glue_isExt]
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨x, rfl, hx⟩
      · exact Or.inr ⟨x, rfl, hx⟩
  rw [hset, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
  cases h

theorem glue_card_vertex : Nat.card (OrbitClass (glue T₁ T₂).vertex) + 1 =
    Nat.card (OrbitClass T₁.vertex) + Nat.card (OrbitClass T₂.vertex) := by
  rw [← card_orbit_sumCongr]
  exact card_merge (by simp [glueG2_def]) (glue_merge_not T₁ T₂ _ _)

theorem glue_card_face : Nat.card (OrbitClass (glue T₁ T₂).face) + 1 =
    Nat.card (OrbitClass T₁.face) + Nat.card (OrbitClass T₂.face) := by
  rw [← card_orbit_sumCongr, glue_face]
  exact card_merge (by simp [glueG2_def]) (glue_merge_not T₁ T₂ _ _)

theorem glue_vertex_sameCycle (y z : D₁ ⊕ D₂) :
    (glue T₁ T₂).vertex.SameCycle y z ↔ (Perm.sumCongr T₁.vertex T₂.vertex).SameCycle y z ∨
      (((Perm.sumCongr T₁.vertex T₂.vertex).SameCycle (Sum.inl T₁.t2) y ∨
        (Perm.sumCongr T₁.vertex T₂.vertex).SameCycle (glueG2 (D₁ := D₁) T₂) y) ∧
      ((Perm.sumCongr T₁.vertex T₂.vertex).SameCycle (Sum.inl T₁.t2) z ∨
        (Perm.sumCongr T₁.vertex T₂.vertex).SameCycle (glueG2 (D₁ := D₁) T₂) z)) :=
  merge_sameCycle (glue_merge_not T₁ T₂ _ _) y z

theorem glue_join : (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) :=
  (glue_vertex_sameCycle T₁ T₂ _ _).mpr (Or.inr ⟨Or.inl (SameCycle.refl _ _),
    Or.inr (SameCycle.refl _ _)⟩)

theorem glue_valid (h₁ : T₁.Valid) (h₂ : T₂.Valid) : (glue T₁ T₂).Valid := by
  obtain ⟨hi₁, hf₁, hc₁, hg₁⟩ := h₁
  obtain ⟨hi₂, hf₂, hc₂, hg₂⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | x)
    · simp [glue, hi₁]
    · simp [glue, hi₂]
  · rintro (x | x)
    · simpa [glue] using hf₁ x
    · simpa [glue] using hf₂ x
  · rw [rc_iff] at hc₁ hc₂ ⊢
    intro C hC y0 hy0 y
    have hvert : ∀ a b, C a → (glue T₁ T₂).vertex.SameCycle a b → C b :=
      fun a b ha hab => closed_sameCycle (fun z hz => (hC z hz).2) ha hab
    have hstep : ∀ a, C a → C (Perm.sumCongr T₁.vertex T₂.vertex a) := by
      intro a ha
      have hva := (hC a ha).2
      change C ((Equiv.swap (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) *
        Perm.sumCongr T₁.vertex T₂.vertex) a) at hva
      rw [Perm.mul_apply] at hva
      by_cases h1 : Perm.sumCongr T₁.vertex T₂.vertex a = Sum.inl T₁.t2
      · rw [h1, Equiv.swap_apply_left] at hva
        rw [h1]
        exact hvert _ _ hva (glue_join T₁ T₂).symm
      by_cases h2 : Perm.sumCongr T₁.vertex T₂.vertex a = glueG2 (D₁ := D₁) T₂
      · rw [h2, Equiv.swap_apply_right] at hva
        rw [h2]
        exact hvert _ _ hva (glue_join T₁ T₂)
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2] at hva
    have hC₁ : Closed T₁.edge T₁.vertex (fun x => C (Sum.inl x)) :=
      fun x hx => ⟨(hC _ hx).1, hstep _ hx⟩
    have hC₂ : Closed T₂.edge T₂.vertex (fun x => C (Sum.inr x)) :=
      fun x hx => ⟨(hC _ hx).1, hstep _ hx⟩
    have hG : C (Sum.inl T₁.t2) ↔ C (glueG2 (D₁ := D₁) T₂) :=
      ⟨fun h => hvert _ _ h (glue_join T₁ T₂), fun h => hvert _ _ h (glue_join T₁ T₂).symm⟩
    have hall₁ : C (Sum.inl T₁.t2) → ∀ x, C (Sum.inl x) := fun h x => hc₁ _ hC₁ _ h x
    have hall₂ : C (glueG2 (D₁ := D₁) T₂) → ∀ x, C (Sum.inr x) := fun h x => hc₂ _ hC₂ _ h x
    have hstart : C (Sum.inl T₁.t2) := by
      rcases y0 with x | x
      · exact hc₁ _ hC₁ x hy0 _
      · exact hG.mpr (hc₂ _ hC₂ x hy0 _)
    rcases y with x | x
    · exact hall₁ hstart x
    · exact hall₂ (hG.mp hstart) x
  · have hv := glue_card_vertex T₁ T₂
    have hf := glue_card_face T₁ T₂
    rw [Nat.card_sum]
    omega

theorem glue_tri (h₁ : T₁.Tri) (h₂ : T₂.Tri) : (glue T₁ T₂).Tri := by
  rw [AMap.tri_iff] at h₁ h₂ ⊢
  intro y hy
  rw [glue_face]
  have hG1 : ∀ z, (Perm.sumCongr T₁.face T₂.face).SameCycle (Sum.inl T₁.t2) z ↔
      ∃ x, z = Sum.inl x ∧ T₁.IsExt x := by
    intro z
    rw [sumCongr_sameCycle_inl]
    rfl
  have hG2 : ∀ z, (Perm.sumCongr T₁.face T₂.face).SameCycle (glueG2 (D₁ := D₁) T₂) z ↔
      ∃ x, z = Sum.inr x ∧ T₂.face.SameCycle (T₂.face T₂.t2) x := by
    intro z
    rw [glueG2_def, sumCongr_sameCycle_inr]
  rcases y with x | x
  · have hx : ¬ T₁.IsExt x := fun h => hy ((glue_isExt T₁ T₂ _).mpr (Or.inl ⟨x, rfl, h⟩))
    have hout : ¬ ((Perm.sumCongr T₁.face T₂.face).SameCycle (Sum.inl T₁.t2) (Sum.inl x) ∨
        (Perm.sumCongr T₁.face T₂.face).SameCycle (glueG2 (D₁ := D₁) T₂) (Sum.inl x)) := by
      rw [hG1, hG2]
      rintro (⟨x', h, hx'⟩ | ⟨x', h, _⟩)
      · exact hx (Sum.inl_injective h ▸ hx')
      · cases h
    rw [← h₁ x hx]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      rw [split_outside hout, sumCongr_sameCycle_inl])).trans (card_inl_class _)
  · have hx : ¬ T₂.IsExt x := fun h => hy ((glue_isExt T₁ T₂ _).mpr (Or.inr ⟨x, rfl, h⟩))
    have hout : ¬ ((Perm.sumCongr T₁.face T₂.face).SameCycle (Sum.inl T₁.t2) (Sum.inr x) ∨
        (Perm.sumCongr T₁.face T₂.face).SameCycle (glueG2 (D₁ := D₁) T₂) (Sum.inr x)) := by
      rw [hG1, hG2]
      rintro (⟨x', h, _⟩ | ⟨x', h, hx'⟩)
      · cases h
      · apply hx
        rw [Sum.inr_injective h]
        exact (sc_step _ _).trans hx'
    rw [← h₂ x hx]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      rw [split_outside hout, sumCongr_sameCycle_inr])).trans (card_inr_class _)

/-- The pinch vertex carries exactly two external darts when both parts are simple. -/
theorem glue_pinch (h₁ : T₁.Simple) (h₂ : T₂.Simple) (d : D₁ ⊕ D₂)
    (hd : (glue T₁ T₂).IsExt d) (hs : (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) d) :
    d = Sum.inl T₁.t2 ∨ d = glueG2 (D₁ := D₁) T₂ := by
  rw [AMap.simple_iff] at h₁ h₂
  rw [glue_vertex_sameCycle] at hs
  rw [glue_isExt] at hd
  have hG2ext : T₂.IsExt (T₂.face T₂.t2) := (T₂.isExt_face_iff _).mpr T₂.isExt_t2
  rcases hd with ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩
  · left
    have h : T₁.vertex.SameCycle T₁.t2 x := by
      rcases hs with hs | ⟨_, hs | hs⟩
      · obtain ⟨x', h, h'⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hs
        exact Sum.inl_injective h ▸ h'
      · obtain ⟨x', h, h'⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hs
        exact Sum.inl_injective h ▸ h'
      · obtain ⟨x', h, _⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp hs
        cases h
    rw [h₁ _ _ T₁.isExt_t2 hx h]
  · right
    have h : T₂.vertex.SameCycle (T₂.face T₂.t2) x := by
      rcases hs with hs | ⟨_, hs | hs⟩
      · obtain ⟨x', h, _⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hs
        cases h
      · obtain ⟨x', h, _⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hs
        cases h
      · obtain ⟨x', h, h'⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp hs
        exact Sum.inr_injective h ▸ h'
    rw [glueG2_def, h₂ _ _ hG2ext hx h]

/-- The boundary condition making `ins (glue T₁ T₂)` simple. -/
theorem glue_simple_cond (h₁ : T₁.Simple) (h₂ : T₂.Simple) :
    ∀ x y, (glue T₁ T₂).IsExt x → (glue T₁ T₂).IsExt y → x ≠ (glue T₁ T₂).t2 →
      y ≠ (glue T₁ T₂).t2 → (glue T₁ T₂).vertex.SameCycle x y → x = y := by
  have hG2ext : T₂.IsExt (T₂.face T₂.t2) := (T₂.isExt_face_iff _).mpr T₂.isExt_t2
  have key : ∀ x y, (glue T₁ T₂).IsExt x → (glue T₁ T₂).IsExt y → x ≠ (glue T₁ T₂).t2 →
      (glue T₁ T₂).vertex.SameCycle x y → ¬ (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) x →
      x = y := by
    intro x y hx hy hx2 hxy hn
    rw [AMap.simple_iff] at h₁ h₂
    rw [glue_vertex_sameCycle] at hxy
    rcases hxy with hxy | ⟨hqx, _⟩
    · rw [glue_isExt] at hx hy
      rcases hx with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
      · obtain ⟨b, rfl, hab⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hxy
        rcases hy with ⟨b', hb', hb⟩ | ⟨b', hb', _⟩
        · rw [← Sum.inl_injective hb'] at hb
          rw [h₁ _ _ ha hb hab]
        · cases hb'
      · obtain ⟨b, rfl, hab⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp hxy
        rcases hy with ⟨b', hb', _⟩ | ⟨b', hb', hb⟩
        · cases hb'
        · rw [← Sum.inr_injective hb'] at hb
          rw [h₂ _ _ ha hb hab]
    · exfalso
      apply hn
      rw [glue_vertex_sameCycle]
      exact Or.inr ⟨Or.inl (SameCycle.refl _ _), hqx⟩
  intro x y hx hy hx2 hy2 hxy
  by_cases hn : (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) x
  · have hn' : (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) y := hn.trans hxy
    rcases glue_pinch T₁ T₂ h₁ h₂ x hx hn with h | h
    · exact absurd h hx2
    rcases glue_pinch T₁ T₂ h₁ h₂ y hy hn' with h' | h'
    · exact absurd h' hy2
    rw [h, h']
  · exact key x y hx hy hx2 hxy hn

end Fintype

end Glue

theorem equiv_swap {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (a b x : α) : e (Equiv.swap a b x) = Equiv.swap (e a) (e b) (e x) := by
  by_cases ha : x = a
  · subst ha
    simp
  by_cases hb : x = b
  · subst hb
    simp
  rw [Equiv.swap_apply_of_ne_of_ne ha hb,
    Equiv.swap_apply_of_ne_of_ne (e.injective.ne ha) (e.injective.ne hb)]

theorem iso_t2 {D E : Type} {M : AMap D} {N : AMap E} {e : D ≃ E}
    (he : ∀ d, e (M.edge d) = N.edge (e d)) (hr : e M.root = N.root) : e M.t2 = N.t2 := by
  unfold AMap.t2
  rw [he, hr]

theorem iso_t1 {D E : Type} {M : AMap D} {N : AMap E} {e : D ≃ E}
    (he : ∀ d, e (M.edge d) = N.edge (e d)) (hv : ∀ d, e (M.vertex d) = N.vertex (e d))
    (hr : e M.root = N.root) : e M.t1 = N.t1 := by
  unfold AMap.t1
  rw [← iso_t2 he hr]
  have := conj_symm e (iso_face he hv) (e M.t2)
  simpa using this

/-! ### Respecting isomorphism -/

theorem ins_aiso {D E : Type} [DecidableEq D] [DecidableEq E] {M : AMap D}
    {N : AMap E} (h : AIso M N) : AIso (ins M) (ins N) := by
  obtain ⟨e, he, hv, hr⟩ := h
  have ht2 := iso_t2 he hr
  have ht1 := iso_t1 he hv hr
  let e' : D ⊕ Bool ≃ E ⊕ Bool := Equiv.sumCongr e (Equiv.refl Bool)
  have hs : ∀ y, e' (Perm.sumCongr M.vertex 1 y) = Perm.sumCongr N.vertex 1 (e' y) := by
    rintro (x | b)
    · exact congrArg Sum.inl (hv x)
    · rfl
  have h0 : ∀ y, e' (ins0 M y) = ins0 N (e' y) := by
    intro y
    simp only [ins0, Perm.mul_apply]
    rw [equiv_swap, hs]
    change Equiv.swap (Sum.inr false) (Sum.inl (e M.t1)) _ = _
    rw [ht1]
  have hX : e' (insX M) = insX N := by
    unfold insX
    rw [h0]
    change ins0 N (Sum.inl (e (M.edge M.t2))) = _
    rw [he, ht2]
  refine ⟨e', ?_, ?_, rfl⟩
  · rintro (x | b)
    · exact congrArg Sum.inl (he x)
    · rfl
  · intro y
    simp only [ins, Perm.mul_apply]
    rw [equiv_swap, h0, hX]
    rfl

theorem glue_aiso {D₁ D₂ E₁ E₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
    [DecidableEq E₁] [DecidableEq E₂] {T₁ : AMap D₁} {T₂ : AMap D₂} {U₁ : AMap E₁}
    {U₂ : AMap E₂} (h₁ : AIso T₁ U₁) (h₂ : AIso T₂ U₂) : AIso (glue T₁ T₂) (glue U₁ U₂) := by
  obtain ⟨e₁, he₁, hv₁, hr₁⟩ := h₁
  obtain ⟨e₂, he₂, hv₂, hr₂⟩ := h₂
  let e' : D₁ ⊕ D₂ ≃ E₁ ⊕ E₂ := Equiv.sumCongr e₁ e₂
  have hG1 : e' (Sum.inl T₁.t2) = Sum.inl U₁.t2 := congrArg Sum.inl (iso_t2 he₁ hr₁)
  have hG2 : e' (glueG2 (D₁ := D₁) T₂) = glueG2 (D₁ := E₁) U₂ := by
    rw [glueG2_def, glueG2_def]
    change Sum.inr (e₂ (T₂.face T₂.t2)) = _
    rw [iso_face he₂ hv₂, iso_t2 he₂ hr₂]
  refine ⟨e', ?_, ?_, ?_⟩
  · rintro (x | x)
    · exact congrArg Sum.inl (he₁ x)
    · exact congrArg Sum.inr (he₂ x)
  · intro y
    simp only [glue, Perm.mul_apply]
    rw [equiv_swap, hG1, hG2]
    congr 1
    rcases y with x | x
    · exact congrArg Sum.inl (hv₁ x)
    · exact congrArg Sum.inr (hv₂ x)
  · exact congrArg Sum.inl hr₁

/-! ### Restricting equivalences of sums -/

def sumLeftEquiv {α β γ δ : Type} (e : α ⊕ γ ≃ β ⊕ δ)
    (h : ∀ x, (e (Sum.inl x)).isLeft) (h' : ∀ y, (e.symm (Sum.inl y)).isLeft) : α ≃ β where
  toFun x := (e (Sum.inl x)).getLeft (h x)
  invFun y := (e.symm (Sum.inl y)).getLeft (h' y)
  left_inv x := by
    have h2 : ∀ (z : α ⊕ γ) (hz : z.isLeft), z = Sum.inl x → z.getLeft hz = x := by
      rintro z hz rfl
      rfl
    apply h2
    rw [Sum.inl_getLeft, Equiv.symm_apply_apply]
  right_inv y := by
    have h2 : ∀ (z : β ⊕ δ) (hz : z.isLeft), z = Sum.inl y → z.getLeft hz = y := by
      rintro z hz rfl
      rfl
    apply h2
    rw [Sum.inl_getLeft, Equiv.apply_symm_apply]

theorem sumLeftEquiv_spec {α β γ δ : Type} (e : α ⊕ γ ≃ β ⊕ δ)
    (h : ∀ x, (e (Sum.inl x)).isLeft) (h' : ∀ y, (e.symm (Sum.inl y)).isLeft) (x : α) :
    Sum.inl (sumLeftEquiv e h h' x) = e (Sum.inl x) :=
  Sum.inl_getLeft _ _

def sumRightEquiv {α β γ δ : Type} (e : α ⊕ γ ≃ β ⊕ δ)
    (h : ∀ x, (e (Sum.inr x)).isRight) (h' : ∀ y, (e.symm (Sum.inr y)).isRight) : γ ≃ δ where
  toFun x := (e (Sum.inr x)).getRight (h x)
  invFun y := (e.symm (Sum.inr y)).getRight (h' y)
  left_inv x := by
    have h2 : ∀ (z : α ⊕ γ) (hz : z.isRight), z = Sum.inr x → z.getRight hz = x := by
      rintro z hz rfl
      rfl
    apply h2
    rw [Sum.inr_getRight, Equiv.symm_apply_apply]
  right_inv y := by
    have h2 : ∀ (z : β ⊕ δ) (hz : z.isRight), z = Sum.inr y → z.getRight hz = y := by
      rintro z hz rfl
      rfl
    apply h2
    rw [Sum.inr_getRight, Equiv.apply_symm_apply]

theorem sumRightEquiv_spec {α β γ δ : Type} (e : α ⊕ γ ≃ β ⊕ δ)
    (h : ∀ x, (e (Sum.inr x)).isRight) (h' : ∀ y, (e.symm (Sum.inr y)).isRight) (x : γ) :
    Sum.inr (sumRightEquiv e h h' x) = e (Sum.inr x) :=
  Sum.inr_getRight _ _

theorem isLeft_of_ne {α β : Type} {e : α ⊕ Bool ≃ β ⊕ Bool}
    (hR : e (Sum.inr true) = Sum.inr true) (hA : e (Sum.inr false) = Sum.inr false)
    (x : α) : (e (Sum.inl x)).isLeft := by
  rcases hex : e (Sum.inl x) with z | b
  · rfl
  · exfalso
    cases b
    · rw [← hA] at hex
      exact absurd (e.injective hex) (by simp)
    · rw [← hR] at hex
      exact absurd (e.injective hex) (by simp)

/-! ### Cancellation -/

theorem ins_cancel {D E : Type} [DecidableEq D] [DecidableEq E] {M : AMap D}
    {N : AMap E} (hM : ∀ d, M.edge (M.edge d) = d) (hN : ∀ d, N.edge (N.edge d) = d)
    (h12M : M.t1 ≠ M.t2) (h12N : N.t1 ≠ N.t2) (h : AIso (ins M) (ins N)) : AIso M N := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hR : e (Sum.inr true) = Sum.inr true := hr
  have hA : e (Sum.inr false) = Sum.inr false := by
    have := he (Sum.inr true)
    rw [hR] at this
    exact this
  have hface := iso_face he hv
  have hT1 : e (Sum.inl M.t1) = Sum.inl N.t1 := by
    rw [← insFace_rI M, hface, hR, insFace_rI N]
  have hX : e (insX M) = insX N := by
    have hvX : ∀ {F : Type} [DecidableEq F] (K : AMap F),
        (ins K).vertex (Sum.inr true) = insX K := by
      intro F _ K
      change Equiv.swap (Sum.inr true) (insX K) (ins0 K (Sum.inr true)) = _
      rw [ins0_fix_rI, Equiv.swap_apply_left]
    rw [← hvX M, hv, hR, hvX N]
  have hsum : ∀ {F : Type} [DecidableEq F] (K : AMap F) (y : F ⊕ Bool),
      Perm.sumCongr K.vertex 1 y = Equiv.swap (Sum.inr false) (Sum.inl K.t1)
        (Equiv.swap (Sum.inr true) (insX K) ((ins K).vertex y)) := by
    intro F _ K y
    simp only [ins, ins0, Perm.mul_apply, Equiv.swap_apply_self]
  have h0 : ∀ y, e (Perm.sumCongr M.vertex 1 y) = Perm.sumCongr N.vertex 1 (e y) := by
    intro y
    rw [hsum M, equiv_swap, equiv_swap, hv, hA, hT1, hR, hX, ← hsum N]
  have hl := isLeft_of_ne hR hA
  have hR' : e.symm (Sum.inr true) = Sum.inr true := by rw [← hR, Equiv.symm_apply_apply]
  have hA' : e.symm (Sum.inr false) = Sum.inr false := by rw [← hA, Equiv.symm_apply_apply]
  have hl' := isLeft_of_ne hR' hA'
  refine ⟨sumLeftEquiv e hl hl', ?_, ?_, ?_⟩
  · intro x
    apply Sum.inl_injective
    rw [sumLeftEquiv_spec]
    have := he (Sum.inl x)
    rw [← sumLeftEquiv_spec e hl hl' x] at this
    exact this
  · intro x
    apply Sum.inl_injective
    rw [sumLeftEquiv_spec]
    have := h0 (Sum.inl x)
    rw [← sumLeftEquiv_spec e hl hl' x] at this
    exact this
  · apply Sum.inl_injective
    rw [sumLeftEquiv_spec]
    have hroot : ∀ {F : Type} [DecidableEq F] (K : AMap F), (∀ d, K.edge (K.edge d) = d) →
        K.t1 ≠ K.t2 → Sum.inl K.root =
          (ins K).edge ((ins K).face ((ins K).face (Sum.inr true))) := by
      intro F _ K hK h12
      rw [insFace_rI K, insFace_t1 h12]
      exact congrArg Sum.inl (hK K.root).symm
    rw [hroot M hM h12M, he, hface, hface, hR, ← hroot N hN h12N]

theorem glue_cancel {D₁ D₂ E₁ E₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
    [DecidableEq E₁] [DecidableEq E₂] [Fintype D₁] [Fintype D₂] [Fintype E₁] [Fintype E₂]
    {T₁ : AMap D₁} {T₂ : AMap D₂} {U₁ : AMap E₁} {U₂ : AMap E₂}
    (hT₁ : T₁.Valid) (hT₂ : T₂.Valid) (hU₁ : U₁.Valid) (hU₂ : U₂.Valid)
    (sU₁ : U₁.Simple) (sU₂ : U₂.Simple)
    (h : AIso (glue T₁ T₂) (glue U₁ U₂)) : AIso T₁ U₁ ∧ AIso T₂ U₂ := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hG1 : e (Sum.inl T₁.t2) = Sum.inl U₁.t2 := iso_t2 he hr
  have hG2 : e (glueG2 (D₁ := D₁) T₂) = glueG2 (D₁ := E₁) U₂ := by
    have hext : (glue U₁ U₂).IsExt (e (glueG2 (D₁ := D₁) T₂)) := by
      rw [iso_isExt he hv hr, glue_isExt]
      refine Or.inr ⟨_, glueG2_def T₂, (T₂.isExt_face_iff _).mpr T₂.isExt_t2⟩
    have hsc : (glue U₁ U₂).vertex.SameCycle (Sum.inl U₁.t2) (e (glueG2 (D₁ := D₁) T₂)) := by
      rw [← hG1, conj_sameCycle e hv]
      exact glue_join T₁ T₂
    rcases glue_pinch U₁ U₂ sU₁ sU₂ _ hext hsc with h | h
    · exfalso
      rw [← hG1] at h
      have := e.injective h
      rw [glueG2_def] at this
      cases this
    · exact h
  have hsum : ∀ {F₁ F₂ : Type} [DecidableEq F₁] [DecidableEq F₂] (K₁ : AMap F₁)
      (K₂ : AMap F₂) (y : F₁ ⊕ F₂), Perm.sumCongr K₁.vertex K₂.vertex y =
        Equiv.swap (Sum.inl K₁.t2) (glueG2 (D₁ := F₁) K₂) ((glue K₁ K₂).vertex y) := by
    intro F₁ F₂ _ _ K₁ K₂ y
    simp only [glue, Perm.mul_apply, Equiv.swap_apply_self]
  have h0 : ∀ y, e (Perm.sumCongr T₁.vertex T₂.vertex y) =
      Perm.sumCongr U₁.vertex U₂.vertex (e y) := by
    intro y
    rw [hsum T₁ T₂, equiv_swap, hv, hG1, hG2, ← hsum U₁ U₂]
  have he' : ∀ y, e (Perm.sumCongr T₁.edge T₂.edge y) = Perm.sumCongr U₁.edge U₂.edge (e y) :=
    he
  -- the left part is the class of `t2`
  have hleft : ∀ {A₁ A₂ B₁ B₂ : Type} [Fintype A₁] [Fintype A₂]
      (f : A₁ ⊕ A₂ ≃ B₁ ⊕ B₂) (a₁ : Perm A₁) (a₂ : Perm A₂) (s₁ : Perm A₁) (s₂ : Perm A₂)
      (b₁ : Perm B₁) (b₂ : Perm B₂) (r₁ : Perm B₁) (r₂ : Perm B₂) (x₀ : A₁),
      RotationConnected a₁ s₁ →
      (∀ y, f (Perm.sumCongr a₁ a₂ y) = Perm.sumCongr b₁ b₂ (f y)) →
      (∀ y, f (Perm.sumCongr s₁ s₂ y) = Perm.sumCongr r₁ r₂ (f y)) →
      (f (Sum.inl x₀)).isLeft → ∀ x, (f (Sum.inl x)).isLeft := by
    intro A₁ A₂ B₁ B₂ _ _ f a₁ a₂ s₁ s₂ b₁ b₂ r₁ r₂ x₀ hc ha hs h₀
    rw [rc_iff] at hc
    have hC : Closed a₁ s₁ (fun x => (f (Sum.inl x)).isLeft) := by
      intro x hx
      constructor
      · change (f (Perm.sumCongr a₁ a₂ (Sum.inl x))).isLeft
        rw [ha]
        rcases hfx : f (Sum.inl x) with z | z
        · rfl
        · rw [hfx] at hx
          cases hx
      · change (f (Perm.sumCongr s₁ s₂ (Sum.inl x))).isLeft
        rw [hs]
        rcases hfx : f (Sum.inl x) with z | z
        · rfl
        · rw [hfx] at hx
          cases hx
    exact hc _ hC x₀ h₀
  have hsymm_conj : ∀ {A B : Type} (f : A ≃ B) (g : Perm A) (k : Perm B),
      (∀ y, f (g y) = k (f y)) → ∀ y, f.symm (k y) = g (f.symm y) := by
    intro A B f g k hfk y
    apply f.injective
    rw [hfk]
    simp
  have hl : ∀ x, (e (Sum.inl x)).isLeft := hleft e _ _ _ _ _ _ _ _ T₁.t2 hT₁.2.2.1 he' h0
    (by rw [hG1]; rfl)
  have hl' : ∀ y, (e.symm (Sum.inl y)).isLeft := hleft e.symm _ _ _ _ _ _ _ _ U₁.t2
    hU₁.2.2.1 (hsymm_conj e _ _ he') (hsymm_conj e _ _ h0)
    (by rw [← hG1, Equiv.symm_apply_apply]; rfl)
  have hr' : ∀ x, (e (Sum.inr x)).isRight := by
    intro x
    rcases hex : e (Sum.inr x) with z | z
    · exfalso
      have := hl' z
      rw [← hex, Equiv.symm_apply_apply] at this
      cases this
    · rfl
  have hr'' : ∀ y, (e.symm (Sum.inr y)).isRight := by
    intro y
    rcases hex : e.symm (Sum.inr y) with z | z
    · exfalso
      have := hl z
      rw [← hex, Equiv.apply_symm_apply] at this
      cases this
    · rfl
  constructor
  · refine ⟨sumLeftEquiv e hl hl', ?_, ?_, ?_⟩
    · intro x
      apply Sum.inl_injective
      rw [sumLeftEquiv_spec]
      have := he' (Sum.inl x)
      rw [← sumLeftEquiv_spec e hl hl' x] at this
      exact this
    · intro x
      apply Sum.inl_injective
      rw [sumLeftEquiv_spec]
      have := h0 (Sum.inl x)
      rw [← sumLeftEquiv_spec e hl hl' x] at this
      exact this
    · apply Sum.inl_injective
      rw [sumLeftEquiv_spec]
      exact hr
  · refine ⟨sumRightEquiv e hr' hr'', ?_, ?_, ?_⟩
    · intro x
      apply Sum.inr_injective
      rw [sumRightEquiv_spec]
      have := he' (Sum.inr x)
      rw [← sumRightEquiv_spec e hr' hr'' x] at this
      exact this
    · intro x
      apply Sum.inr_injective
      rw [sumRightEquiv_spec]
      have := h0 (Sum.inr x)
      rw [← sumRightEquiv_spec e hr' hr'' x] at this
      exact this
    · have ht1 := iso_t1 he hv hr
      rw [glue_t1, glue_t1, ← sumRightEquiv_spec e hr' hr''] at ht1
      have ht : sumRightEquiv e hr' hr'' T₂.t2 = U₂.t2 := Sum.inr_injective ht1
      have hedge : ∀ x, sumRightEquiv e hr' hr'' (T₂.edge x) =
          U₂.edge (sumRightEquiv e hr' hr'' x) := by
        intro x
        apply Sum.inr_injective
        rw [sumRightEquiv_spec]
        have := he' (Sum.inr x)
        rw [← sumRightEquiv_spec e hr' hr'' x] at this
        exact this
      have h1 : T₂.root = T₂.edge T₂.t2 := (hT₂.1 T₂.root).symm
      have h2 : U₂.root = U₂.edge U₂.t2 := (hU₂.1 U₂.root).symm
      rw [h1, h2, hedge, ht]

/-! ### Generic facts -/

theorem deg_three {α : Type} [Finite α] (f : Perm α) (x : α)
    (h : Nat.card {y // f.SameCycle x y} = 3) :
    f (f (f x)) = x ∧ f x ≠ x ∧ f (f x) ≠ x ∧ f (f x) ≠ f x := by
  let S : Set α := {y | f.SameCycle x y}
  have hS : S.ncard = 3 := h
  have hclosed : ∀ y, f.SameCycle x y → f.SameCycle x (f y) :=
    fun y hy => hy.trans (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _))
  have h1 : f x ≠ x := by
    intro hx
    have hsub : S ⊆ {x} := fun y hy => (hy.eq_of_left hx).symm
    have := Set.ncard_le_ncard hsub
    rw [Set.ncard_singleton] at this
    omega
  have h2 : f (f x) ≠ x := by
    intro hx
    have hsub : S ⊆ {x, f x} := by
      intro y hy
      apply closed_sameCycle (C := fun z => z = x ∨ z = f x) _ (Or.inl rfl) hy
      rintro z (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl hx
    have := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_singleton] at this
    omega
  have h3 : f (f x) ≠ f x := fun h => h1 (f.injective h)
  refine ⟨?_, h1, h2, h3⟩
  by_contra h4
  have h5 : f (f (f x)) ≠ f x := fun h => h2 (f.injective h)
  have h6 : f (f (f x)) ≠ f (f x) := fun h => h3 (f.injective h)
  have hsub : ({x, f x, f (f x), f (f (f x))} : Set α) ⊆ S := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact hclosed _ (SameCycle.refl _ _)
    · exact hclosed _ (hclosed _ (SameCycle.refl _ _))
    · exact hclosed _ (hclosed _ (hclosed _ (SameCycle.refl _ _)))
  have hcard : ({x, f x, f (f x), f (f (f x))} : Set α).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair h6.symm]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h3.symm, h5.symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h1.symm, h2.symm, fun h => h4 h.symm⟩
  have := Set.ncard_le_ncard hsub
  omega

theorem card_split_pred {D : Type} [Finite D] (Q P : D → Prop) [DecidablePred P] :
    Nat.card {d // Q d} = Nat.card {d // Q d ∧ P d} + Nat.card {d // Q d ∧ ¬ P d} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Q P),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Q (fun d => ¬ P d)),
    ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun x : {d // Q d} => P x.1)).symm

theorem card_subtype_sub {D : Type} (P Q : D → Prop) (h : ∀ d, Q d → P d) :
    Nat.card {d : {d // P d} // Q d.1} = Nat.card {d // Q d} := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun d => ⟨fun h' => h'.2, fun h' => ⟨h d h', h'⟩⟩)

/-- A closed class is connected for the restricted permutations. -/
theorem rc_subtype_cls {D : Type} [Finite D] {f g : Perm D} {Q : D → Prop} {x : D}
    (hQ : ∀ d, Q d ↔ Cls f g x d) (hf : ∀ d, Q (f d) ↔ Q d) (hg : ∀ d, Q (g d) ↔ Q d) :
    RotationConnected (f.subtypePerm hf) (g.subtypePerm hg) := by
  rw [rc_iff]
  intro C hC c₀ hc₀ y
  let C' : D → Prop := fun d => ∃ h : Q d, C ⟨d, h⟩
  have hC' : Closed f g C' := by
    rintro d ⟨hd, hCd⟩
    exact ⟨⟨(hf d).mpr hd, (hC _ hCd).1⟩, ⟨(hg d).mpr hd, (hC _ hCd).2⟩⟩
  have hx : C' x := cls_sub hC' ⟨c₀.2, hc₀⟩ (cls_symm ((hQ c₀.1).mp c₀.2))
  obtain ⟨_, hy⟩ := cls_sub hC' hx ((hQ y.1).mp y.2)
  exact hy

theorem closed_iff {D : Type} [Finite D] {f g : Perm D} {C : D → Prop}
    (hC : Closed f g C) : (∀ d, C (f d) ↔ C d) ∧ (∀ d, C (g d) ↔ C d) := by
  constructor
  · intro d
    exact ⟨fun h => by simpa using closed_symm (fun y hy => (hC y hy).1) _ h,
      fun h => (hC d h).1⟩
  · intro d
    exact ⟨fun h => by simpa using closed_symm (fun y hy => (hC y hy).2) _ h,
      fun h => (hC d h).2⟩

namespace AMap

variable {D : Type} (M : AMap D)

theorem card_vertex_eq [Finite D] (hS : M.Simple) :
    Nat.card (OrbitClass M.vertex) = M.inner + M.perim := by
  rw [M.natCard_vertex, hS]

theorem t12_of_perim (h : 2 ≤ M.perim) : M.t1 ≠ M.t2 := by
  intro h12
  have hfix : M.face M.t2 = M.t2 := by
    have := M.face_t1
    rwa [h12] at this
  have hone : M.perim = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨M.t2, M.isExt_t2⟩⟩⟩
    have ha : M.t2 = a.1 := a.2.eq_of_left hfix
    have hb : M.t2 = b.1 := b.2.eq_of_left hfix
    rw [← ha, ← hb]
  omega

/-- A simple boundary through an external root edge is the single edge. -/
theorem card_eq_two_of_isExt_root [Finite D] (hM : M.Valid) (hS : M.Simple)
    (h : M.IsExt M.root) : Nat.card D = 2 := by
  obtain ⟨hi, hf, hc, _⟩ := hM
  rw [simple_iff] at hS
  have hA : M.IsExt (M.edge M.root) := M.isExt_edge_root
  have hσR : M.vertex M.root = M.root := by
    have hext : M.IsExt (M.vertex M.root) := by
      have := (M.isExt_face_iff (M.edge M.root)).mpr hA
      rwa [face_apply, hi] at this
    exact (hS _ _ h hext (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _))).symm
  have hσA : M.vertex (M.edge M.root) = M.edge M.root := by
    have hext : M.IsExt (M.vertex (M.edge M.root)) := (M.isExt_face_iff M.root).mpr h
    exact (hS _ _ hA hext (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _))).symm
  rw [rc_iff] at hc
  have hall := hc (fun d => d = M.root ∨ d = M.edge M.root) (by
    rintro d (rfl | rfl)
    · exact ⟨Or.inr rfl, Or.inl hσR⟩
    · exact ⟨Or.inl (hi _), Or.inr hσA⟩) M.root (Or.inl rfl)
  apply Nat.card_eq_two_iff.mpr
  refine ⟨M.root, M.edge M.root, (hf M.root).symm, ?_⟩
  ext d
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact hall d

end AMap

/-- The rotation-system connectivity of a map follows from that of its insertion. -/
theorem ins_rc {D : Type} [Fintype D] [DecidableEq D] {M : AMap D}
    (h : RotationConnected (ins M).edge (ins M).vertex) : RotationConnected M.edge M.vertex := by
  let K := Cls M.edge M.vertex M.t1
  have hK := cls_closed M.edge M.vertex M.t1
  have hKv : ∀ a b, K a → M.vertex.SameCycle a b → K b :=
    fun a b ha hab => closed_sameCycle (fun z hz => (hK z hz).2) ha hab
  have hKface : ∀ a, K a → K (M.face a) := fun a ha => (hK _ (hK a ha).1).2
  have hKt1 : K M.t1 := cls_self _ _ _
  have hKt2 : K M.t2 := by
    have := hKface _ hKt1
    rwa [M.face_t1] at this
  let C : D ⊕ Bool → Prop := fun y => Sum.elim K (fun _ => True) y
  have hC : Closed (ins M).edge (ins M).vertex C := by
    intro y hy
    constructor
    · rcases y with x | b
      · exact (hK x hy).1
      · trivial
    · rcases y with x | b
      · rcases hz : (ins M).vertex (Sum.inl x) with w | b
        · have hs : (ins M).vertex.SameCycle (Sum.inl x) (Sum.inl w) := by
            rw [← hz]
            exact Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _)
          exact hKv _ _ hy ((ins_vertex_inl x w).mp hs)
        · trivial
      · cases b
        · have hv : (ins M).vertex (Sum.inr false) = Sum.inl M.t1 := by
            change Equiv.swap (Sum.inr true) (insX M) (ins0 M (Sum.inr false)) = _
            rw [show ins0 M (Sum.inr false) = Sum.inl M.t1 by
              exact Equiv.swap_apply_left (Sum.inr false) (Sum.inl M.t1)]
            exact Equiv.swap_apply_of_ne_of_ne (by simp) (insX_ne_t1 M).symm
          change C ((ins M).vertex (Sum.inr false))
          rw [hv]
          exact hKt1
        · have hv : (ins M).vertex (Sum.inr true) = insX M := by
            change Equiv.swap (Sum.inr true) (insX M) (ins0 M (Sum.inr true)) = _
            rw [ins0_fix_rI, Equiv.swap_apply_left]
          change C ((ins M).vertex (Sum.inr true))
          rw [hv, insX_eq]
          by_cases h1 : M.face M.t2 = M.t1
          · rw [h1, Equiv.swap_apply_right]
            trivial
          · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h1)]
            exact hKface _ hKt2
  rw [rc_iff] at h ⊢
  have hall : ∀ x, K x := fun x => h C hC (Sum.inr true) trivial (Sum.inl x)
  intro C' hC' c₀ hc₀ y
  exact cls_sub hC' (cls_sub hC' hc₀ (cls_symm (hall c₀))) (hall y)

namespace AIso

theorem card_vertex {D E : Type} {M : AMap D} {N : AMap E} (h : AIso M N) :
    Nat.card (OrbitClass M.vertex) = Nat.card (OrbitClass N.vertex) := by
  obtain ⟨e, _, hv, _⟩ := h
  exact card_orbit_conj e hv

theorem card_face {D E : Type} {M : AMap D} {N : AMap E} (h : AIso M N) :
    Nat.card (OrbitClass M.face) = Nat.card (OrbitClass N.face) := by
  obtain ⟨e, he, hv, _⟩ := h
  exact card_orbit_conj e (iso_face he hv)

end AIso

/-! ### Deleting the root edge -/

section Del

variable {D : Type} (M : AMap D)

/-- The darts other than those of the root edge. -/
def dP (d : D) : Prop := d ≠ M.root ∧ d ≠ M.edge M.root

/-- The vertex rotation with both root darts removed. -/
def delV [DecidableEq D] : Perm D :=
  Equiv.swap (M.edge M.root) (M.face M.root) * (Equiv.swap M.root (M.vertex M.root) * M.vertex)

/-- Hypotheses under which the root edge can be deleted. -/
structure DelHyp : Prop where
  inv : ∀ d, M.edge (M.edge d) = d
  fpf : ∀ d, M.edge d ≠ d
  notExt : ¬ M.IsExt M.root
  face3 : M.face (M.face (M.face M.root)) = M.root
  ne1 : M.face M.root ≠ M.root
  ne2 : M.face (M.face M.root) ≠ M.root
  ne12 : M.face (M.face M.root) ≠ M.face M.root

variable {M}

theorem DelHyp.of [Finite D] (hM : M.Valid) (hT : M.Tri) (hr : ¬ M.IsExt M.root) :
    DelHyp M := by
  have h3 := (M.tri_iff.mp hT) M.root hr
  obtain ⟨h1, h2, h4, h5⟩ := deg_three M.face M.root h3
  exact ⟨hM.1, hM.2.1, hr, h1, h2, h4, h5⟩

theorem dh_ne {a b : D} (ha : M.IsExt a) (hb : ¬ M.IsExt b) : b ≠ a :=
  fun hab => hb (hab ▸ ha)

theorem dh_notExt_t1 (h : DelHyp M) : ¬ M.IsExt (M.face M.root) :=
  fun hx => h.notExt ((M.isExt_face_iff _).mp hx)

theorem dh_notExt_t2 (h : DelHyp M) : ¬ M.IsExt (M.face (M.face M.root)) :=
  fun hx => dh_notExt_t1 h ((M.isExt_face_iff _).mp hx)

theorem dh_isExt_X (h : DelHyp M) : M.IsExt (M.vertex M.root) := by
  have := (M.isExt_face_iff (M.edge M.root)).mpr M.isExt_edge_root
  rwa [AMap.face_apply, h.inv] at this

theorem delV_R [DecidableEq D] (h : DelHyp M) : delV M M.root = M.root := by
  simp only [delV, Perm.mul_apply, Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne (fun h' => h.fpf _ h'.symm) h.ne1.symm

theorem delV_A [DecidableEq D] (h : DelHyp M) :
    delV M (M.edge M.root) = M.edge M.root := by
  simp only [delV, Perm.mul_apply]
  change Equiv.swap _ _ (Equiv.swap _ _ (M.face M.root)) = _
  rw [Equiv.swap_apply_of_ne_of_ne h.ne1 (dh_ne (dh_isExt_X h) (dh_notExt_t1 h)),
    Equiv.swap_apply_right]

theorem dP_delV [DecidableEq D] (h : DelHyp M) (d : D) :
    dP M (delV M d) ↔ dP M d := by
  unfold dP
  have hR := delV_R h
  have hA := delV_A h
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h' => h1 (by rw [h', hR]), fun h' => h2 (by rw [h', hA])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h' => h1 ((delV M).injective (h'.trans hR.symm)),
      fun h' => h2 ((delV M).injective (h'.trans hA.symm))⟩

theorem dP_edge (h : DelHyp M) (d : D) : dP M (M.edge d) ↔ dP M d := by
  unfold dP
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h' => h2 (by rw [h']), fun h' => h1 (by rw [h', h.inv])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h' => h2 (by rw [← h', h.inv]), fun h' => h1 (M.edge.injective h')⟩

theorem dP_root' (h : DelHyp M) : dP M (M.edge (M.face (M.face M.root))) := by
  constructor
  · intro h'
    have h2 : M.face (M.face M.root) = M.edge M.root := by
      rw [← h.inv (M.face (M.face M.root)), h']
    exact dh_ne M.isExt_edge_root (dh_notExt_t2 h) h2
  · intro h'
    exact h.ne2 (M.edge.injective h')

local instance [DecidableEq D] : DecidablePred (dP M) :=
  fun d => inferInstanceAs (Decidable (d ≠ M.root ∧ d ≠ M.edge M.root))

/-- The map with its root edge deleted, rooted at the reverse of the third root-face dart. -/
def del [DecidableEq D] (h : DelHyp M) : AMap {d // dP M d} where
  edge := M.edge.subtypePerm (dP_edge h)
  vertex := (delV M).subtypePerm (dP_delV h)
  root := ⟨M.edge (M.face (M.face M.root)), dP_root' h⟩

theorem dP_t1 (h : DelHyp M) : dP M (M.face M.root) :=
  ⟨h.ne1, dh_ne M.isExt_edge_root (dh_notExt_t1 h)⟩

theorem dP_t2 (h : DelHyp M) : dP M (M.face (M.face M.root)) :=
  ⟨h.ne2, dh_ne M.isExt_edge_root (dh_notExt_t2 h)⟩

section DelFacts

variable [DecidableEq D]

theorem del_t2 (h : DelHyp M) : (del h).t2 = ⟨M.face (M.face M.root), dP_t2 h⟩ :=
  Subtype.ext (h.inv _)

omit [DecidableEq D] in
theorem del_face_val [DecidableEq D] (h : DelHyp M) (d : {d // dP M d}) :
    ((del h).face d).1 = delV M (M.edge d.1) := rfl

theorem del_face_t1 (h : DelHyp M) : (del h).face ⟨M.face M.root, dP_t1 h⟩ =
    ⟨M.face (M.face M.root), dP_t2 h⟩ := by
  apply Subtype.ext
  rw [del_face_val]
  simp only [delV, Perm.mul_apply]
  change Equiv.swap _ _ (Equiv.swap _ _ (M.face (M.face M.root))) = _
  rw [Equiv.swap_apply_of_ne_of_ne h.ne2 (dh_ne (dh_isExt_X h) (dh_notExt_t2 h)),
    Equiv.swap_apply_of_ne_of_ne (dh_ne M.isExt_edge_root (dh_notExt_t2 h)) h.ne12]

theorem del_t1 (h : DelHyp M) : (del h).t1 = ⟨M.face M.root, dP_t1 h⟩ := by
  show (del h).face.symm (del h).t2 = _
  rw [Equiv.symm_apply_eq, del_t2, del_face_t1]

theorem del_t12 (h : DelHyp M) : (del h).t1 ≠ (del h).t2 := by
  rw [del_t1, del_t2]
  intro h'
  exact h.ne12 (congrArg Subtype.val h').symm

theorem del_face_t2_val (h : DelHyp M) : ((del h).face (del h).t2).1 =
    Equiv.swap (M.edge M.root) (M.face M.root) (M.vertex M.root) := by
  rw [del_face_val, del_t2]
  simp only [delV, Perm.mul_apply]
  change Equiv.swap _ _ (Equiv.swap _ _ (M.face (M.face (M.face M.root)))) = _
  rw [h.face3, Equiv.swap_apply_left]

/-- Darts of the insertion of the deleted map. -/
def delE (h : DelHyp M) : {d // dP M d} ⊕ Bool ≃ D where
  toFun := Sum.elim Subtype.val (fun b => if b then M.root else M.edge M.root)
  invFun d := if h1 : d = M.root then Sum.inr true else
    if h2 : d = M.edge M.root then Sum.inr false else Sum.inl ⟨d, h1, h2⟩
  left_inv y := by
    rcases y with ⟨d, h1, h2⟩ | b
    · simp [h1, h2]
    · cases b
      · simp [(h.fpf M.root)]
      · simp
  right_inv d := by
    by_cases h1 : d = M.root
    · subst h1
      simp
    by_cases h2 : d = M.edge M.root
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem ins_del_aiso (h : DelHyp M) : AIso (ins (del h)) M := by
  have hE : ∀ y, delE h (Perm.sumCongr (del h).vertex 1 y) = delV M (delE h y) := by
    rintro (d | b)
    · rfl
    · cases b
      · exact (delV_A h).symm
      · exact (delV_R h).symm
  have hR : delE h (Sum.inr true) = M.root := rfl
  have hA : delE h (Sum.inr false) = M.edge M.root := rfl
  have hT1 : delE h (Sum.inl (del h).t1) = M.face M.root := by rw [del_t1]; rfl
  have hX : delE h (insX (del h)) = M.vertex M.root := by
    rw [insX_eq, equiv_swap, hA, hT1]
    change Equiv.swap _ _ ((del h).face (del h).t2).1 = _
    rw [del_face_t2_val, Equiv.swap_apply_self]
  refine ⟨delE h, ?_, ?_, rfl⟩
  · rintro (d | b)
    · rfl
    · cases b
      · exact (h.inv M.root).symm
      · rfl
  · intro y
    simp only [ins, ins0, Perm.mul_apply]
    rw [equiv_swap, equiv_swap, hE, hR, hX, hA, hT1]
    simp only [delV, Perm.mul_apply, Equiv.swap_apply_self]

variable [Fintype D]

theorem del_valid (h : DelHyp M) (hM : M.Valid) : (del h).Valid := by
  have hiso := ins_del_aiso h
  have hins : (ins (del h)).Valid := hiso.symm.valid hM
  refine ⟨fun d => Subtype.ext (h.inv d.1), fun d hd => h.fpf d.1 (congrArg Subtype.val hd),
    ins_rc hins.2.2.1, ?_⟩
  have hg := hM.2.2.2
  have hc := hiso.card_eq
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc
  rw [← hiso.card_vertex, ← hiso.card_face, ins_card_vertex, ins_card_face (del_t12 h)] at hg
  omega

theorem del_perim (h : DelHyp M) : (del h).perim = M.perim + 1 := by
  have := ins_perim (del_t12 h)
  rw [(ins_del_aiso h).perim_eq] at this
  omega

theorem del_tri (h : DelHyp M) (hT : M.Tri) : (del h).Tri :=
  (ins_tri_iff (del_t12 h)).mp ((ins_del_aiso h).tri_iff.mpr hT)

theorem del_inj (h : DelHyp M) (hS : M.Simple) : ∀ x y, (del h).IsExt x →
    (del h).IsExt y → x ≠ (del h).t2 → y ≠ (del h).t2 → (del h).vertex.SameCycle x y →
      x = y :=
  (ins_simple_iff (del_t12 h)).mp ((ins_del_aiso h).simple_iff.mpr hS)

theorem del_vInner_iff (h : DelHyp M) : M.VInner ↔ ∀ x, (del h).IsExt x →
    x ≠ (del h).t2 → ¬ (del h).vertex.SameCycle (del h).t2 x := by
  rw [← (ins_del_aiso h).vInner_iff, ins_vInner_iff (del_t12 h)]

theorem del_card_vertex (h : DelHyp M) :
    Nat.card (OrbitClass (del h).vertex) = Nat.card (OrbitClass M.vertex) := by
  rw [← ins_card_vertex, (ins_del_aiso h).card_vertex]

end DelFacts

end Del

/-! ### Case (A): the third vertex is inner -/

theorem decomp_A {D : Type} [Fintype D] [DecidableEq D] {M : AMap D} (hM : M.Valid)
    (hS : M.Simple) (hT : M.Tri) (hr : ¬ M.IsExt M.root) (hV : M.VInner) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : AMap D'), M'.Valid ∧
      M'.Simple ∧ M'.Tri ∧ M'.perim = M.perim + 1 ∧ M'.inner + 1 = M.inner ∧
      AIso (ins M') M := by
  classical
  have h := DelHyp.of hM hT hr
  refine ⟨_, inferInstance, inferInstance, del h, del_valid h hM, ?_, del_tri h hT,
    del_perim h, ?_, ins_del_aiso h⟩
  · rw [AMap.simple_iff]
    intro x y hx hy hxy
    have hinj := del_inj h hS
    have hv := (del_vInner_iff h).mp hV
    by_cases hx2 : x = (del h).t2
    · by_cases hy2 : y = (del h).t2
      · rw [hx2, hy2]
      · subst hx2
        exact absurd hxy (hv y hy hy2)
    · by_cases hy2 : y = (del h).t2
      · subst hy2
        exact absurd hxy.symm (hv x hx hx2)
      · exact hinj x y hx hy hx2 hy2 hxy
  · have hS' : (del h).Simple := by
      rw [AMap.simple_iff]
      intro x y hx hy hxy
      have hinj := del_inj h hS
      have hv := (del_vInner_iff h).mp hV
      by_cases hx2 : x = (del h).t2
      · by_cases hy2 : y = (del h).t2
        · rw [hx2, hy2]
        · subst hx2
          exact absurd hxy (hv y hy hy2)
      · by_cases hy2 : y = (del h).t2
        · subst hy2
          exact absurd hxy.symm (hv x hx hx2)
        · exact hinj x y hx hy hx2 hy2 hxy
    have h1 := M.card_vertex_eq hS
    have h2 := (del h).card_vertex_eq hS'
    rw [del_card_vertex, del_perim] at h2
    omega

/-! ### Splitting at a pinch vertex -/

section Split

variable {D : Type} [DecidableEq D] {M : AMap D} {g : D}

/-- The unglued vertex rotation. -/
def splitV (M : AMap D) (g : D) : Perm D := Equiv.swap M.t2 g * M.vertex

/-- The unglued map. -/
def splitM (M : AMap D) (g : D) : AMap D := ⟨M.edge, splitV M g, M.root⟩

theorem splitM_face (M : AMap D) (g : D) :
    (splitM M g).face = Equiv.swap M.t2 g * M.face := by
  ext d
  rfl

/-- The predicate of the part containing `t2`. -/
def sP (M : AMap D) (g : D) : D → Prop := Cls M.edge (splitV M g) M.t2

theorem sP_closed (M : AMap D) (g : D) : Closed M.edge (splitV M g) (sP M g) :=
  cls_closed _ _ _

section Finite

variable [Finite D]

theorem sP_edge (M : AMap D) (g : D) (d : D) : sP M g (M.edge d) ↔ sP M g d :=
  (closed_iff (sP_closed M g)).1 d

theorem sP_vertex (M : AMap D) (g : D) (d : D) :
    sP M g (splitV M g d) ↔ sP M g d :=
  (closed_iff (sP_closed M g)).2 d

theorem sP_face (M : AMap D) (g : D) (d : D) :
    sP M g ((splitM M g).face d) ↔ sP M g d := by
  change sP M g (splitV M g (M.edge d)) ↔ _
  rw [sP_vertex, sP_edge]

theorem sP_sameCycle (M : AMap D) (g : D) {a b : D} (ha : sP M g a)
    (hab : (splitM M g).face.SameCycle a b) : sP M g b :=
  closed_sameCycle (fun z hz => (sP_face M g z).mpr hz) ha hab

end Finite

/-- Data of a split at the pinch vertex. -/
structure SplitHyp (M : AMap D) (g : D) : Prop where
  valid : M.Valid
  tri : M.Tri
  t12 : M.t1 ≠ M.t2
  inj : ∀ x y, M.IsExt x → M.IsExt y → x ≠ M.t2 → y ≠ M.t2 → M.vertex.SameCycle x y → x = y
  ext : M.IsExt g
  ne : g ≠ M.t2
  sc : M.vertex.SameCycle M.t2 g

theorem split_face_t1 (M : AMap D) (g : D) : (splitM M g).face M.t1 = g := by
  rw [splitM_face, Perm.mul_apply, M.face_t1, Equiv.swap_apply_left]

section Fintype

variable [Fintype D]

theorem split_cover (h : SplitHyp M g) (d : D) :
    sP M g d ∨ Cls M.edge (splitV M g) g d := by
  have hc := h.valid.2.2.1
  rw [rc_iff] at hc
  have hcl : Closed M.edge (splitV M g) (fun d => sP M g d ∨ Cls M.edge (splitV M g) g d) := by
    intro y hy
    rcases hy with hy | hy
    · exact ⟨Or.inl (sP_closed M g y hy).1, Or.inl (sP_closed M g y hy).2⟩
    · exact ⟨Or.inr (cls_closed _ _ _ y hy).1, Or.inr (cls_closed _ _ _ y hy).2⟩
  apply hc (fun d => sP M g d ∨ Cls M.edge (splitV M g) g d) _ M.t2 (Or.inl (cls_self _ _ _))
  intro x hx
  refine ⟨(hcl x hx).1, ?_⟩
  have hv : M.vertex x = Equiv.swap M.t2 g (splitV M g x) := by
    simp only [splitV, Perm.mul_apply, Equiv.swap_apply_self]
  rw [hv]
  have hs := (hcl x hx).2
  by_cases h1 : splitV M g x = M.t2
  · rw [h1, Equiv.swap_apply_left]
    exact Or.inr (cls_self _ _ _)
  by_cases h2 : splitV M g x = g
  · rw [h2, Equiv.swap_apply_right]
    exact Or.inl (cls_self _ _ _)
  rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem split_card_vertex (h : SplitHyp M g) :
    Nat.card (OrbitClass (splitV M g)) = Nat.card (OrbitClass M.vertex) + 1 :=
  card_split h.ne.symm h.sc

theorem split_card_face (h : SplitHyp M g) :
    Nat.card (OrbitClass (splitM M g).face) = Nat.card (OrbitClass M.face) + 1 := by
  rw [splitM_face]
  exact card_split h.ne.symm h.ext

theorem split_not_g (h : SplitHyp M g) : ¬ sP M g g := by
  intro hg
  have hall : ∀ d, sP M g d := by
    intro d
    rcases split_cover h d with hd | hd
    · exact hd
    · exact cls_sub (sP_closed M g) hg hd
  have hc : RotationConnected M.edge (splitV M g) := by
    rw [rc_iff]
    intro C hC c₀ hc₀ y
    exact cls_sub hC (cls_sub hC hc₀ (cls_symm (hall c₀))) (hall y)
  have he := card_orbitClass_add_card_orbitClass_le M.edge (splitV M g) h.valid.1
    h.valid.2.1 hc
  have hg := h.valid.2.2.2
  have h1 := split_card_vertex h
  have h2 := split_card_face h
  change 2 * (Nat.card (OrbitClass (splitV M g)) +
    Nat.card (OrbitClass (splitM M g).face)) ≤ _ at he
  omega

theorem split_compl_iff (h : SplitHyp M g) (d : D) :
    ¬ sP M g d ↔ Cls M.edge (splitV M g) g d := by
  constructor
  · intro hd
    exact (split_cover h d).resolve_left hd
  · intro hd hP
    exact split_not_g h (cls_sub (sP_closed M g) hP (cls_symm hd))

theorem split_not_t1 (h : SplitHyp M g) : ¬ sP M g M.t1 := by
  intro ht
  apply split_not_g h
  have := (sP_face M g M.t1).mpr ht
  rwa [split_face_t1] at this

theorem split_isExt (h : SplitHyp M g) (d : D) : M.IsExt d ↔
    (splitM M g).face.SameCycle M.t2 d ∨ (splitM M g).face.SameCycle M.t1 d := by
  have hab : M.face.SameCycle M.t2 g := h.ext
  have hgt1 : (splitM M g).face.SameCycle M.t1 g := by
    have := Perm.sameCycle_apply_right.mpr (SameCycle.refl (splitM M g).face M.t1)
    rwa [split_face_t1] at this
  constructor
  · intro hd
    have hd' : M.face.SameCycle M.t2 d := hd
    rcases split_endpoints (b := g) hd' with h' | h'
    · left
      rw [splitM_face]
      exact h'
    · right
      exact hgt1.trans (by rw [splitM_face]; exact h')
  · rintro (h' | h')
    · rw [splitM_face] at h'
      exact split_imp hab h'
    · rw [splitM_face] at h'
      exact (M.isExt_iff_t1 _).mp (split_imp hab h')

/-- The part containing `t2`. -/
def sT₁ (M : AMap D) (g : D) : AMap {d // sP M g d} where
  edge := M.edge.subtypePerm (sP_edge M g)
  vertex := (splitV M g).subtypePerm (sP_vertex M g)
  root := ⟨M.edge M.t2, (sP_edge M g _).mpr (cls_self _ _ _)⟩

/-- The part containing `t1`. -/
def sT₂ (h : SplitHyp M g) : AMap {d // ¬ sP M g d} where
  edge := M.edge.subtypePerm (fun d => (sP_edge M g d).not)
  vertex := (splitV M g).subtypePerm (fun d => (sP_vertex M g d).not)
  root := ⟨M.edge M.t1, (sP_edge M g _).not.mpr (split_not_t1 h)⟩

theorem sT₁_face (M : AMap D) (g : D) :
    (sT₁ M g).face = (splitM M g).face.subtypePerm (sP_face M g) :=
  Equiv.ext fun _ => Subtype.ext rfl

theorem sT₂_face (h : SplitHyp M g) :
    (sT₂ h).face = (splitM M g).face.subtypePerm (fun d => (sP_face M g d).not) :=
  Equiv.ext fun _ => Subtype.ext rfl

theorem sT₁_isExt (h : SplitHyp M g) (d : {d // sP M g d}) :
    (sT₁ M g).IsExt d ↔ (splitM M g).face.SameCycle M.t2 d.1 := by
  unfold AMap.IsExt
  rw [sT₁_face, Perm.sameCycle_subtypePerm]
  change (splitM M g).face.SameCycle (M.edge (M.edge M.t2)) d.1 ↔ _
  rw [h.valid.1]

theorem sT₂_isExt (h : SplitHyp M g) (d : {d // ¬ sP M g d}) :
    (sT₂ h).IsExt d ↔ (splitM M g).face.SameCycle M.t1 d.1 := by
  unfold AMap.IsExt
  rw [sT₂_face, Perm.sameCycle_subtypePerm]
  change (splitM M g).face.SameCycle (M.edge (M.edge M.t1)) d.1 ↔ _
  rw [h.valid.1]

theorem sT₁_valid (h : SplitHyp M g) : (sT₁ M g).Valid ∧ (sT₂ h).Valid := by
  classical
  have hc₁ : RotationConnected (sT₁ M g).edge (sT₁ M g).vertex :=
    rc_subtype_cls (fun _ => Iff.rfl) (sP_edge M g) (sP_vertex M g)
  have hc₂ : RotationConnected (sT₂ h).edge (sT₂ h).vertex :=
    rc_subtype_cls (split_compl_iff h) (fun d => (sP_edge M g d).not)
      (fun d => (sP_vertex M g d).not)
  have hi₁ : ∀ d, (sT₁ M g).edge ((sT₁ M g).edge d) = d :=
    fun d => Subtype.ext (h.valid.1 d.1)
  have hi₂ : ∀ d, (sT₂ h).edge ((sT₂ h).edge d) = d := fun d => Subtype.ext (h.valid.1 d.1)
  have hf₁ : ∀ d, (sT₁ M g).edge d ≠ d :=
    fun d hd => h.valid.2.1 d.1 (congrArg Subtype.val hd)
  have hf₂ : ∀ d, (sT₂ h).edge d ≠ d := fun d hd => h.valid.2.1 d.1 (congrArg Subtype.val hd)
  have e₁ := card_orbitClass_add_card_orbitClass_le _ _ hi₁ hf₁ hc₁
  have e₂ := card_orbitClass_add_card_orbitClass_le _ _ hi₂ hf₂ hc₂
  change 2 * (Nat.card (OrbitClass (sT₁ M g).vertex) +
    Nat.card (OrbitClass (sT₁ M g).face)) ≤ _ at e₁
  change 2 * (Nat.card (OrbitClass (sT₂ h).vertex) +
    Nat.card (OrbitClass (sT₂ h).face)) ≤ _ at e₂
  have hv := card_orbit_split (splitV M g) (sP M g) (sP_vertex M g)
  have hf := card_orbit_split (splitM M g).face (sP M g) (sP_face M g)
  rw [← sT₁_face, ← sT₂_face h] at hf
  change _ = Nat.card (OrbitClass (sT₁ M g).vertex) +
    Nat.card (OrbitClass (sT₂ h).vertex) at hv
  have hcard : Nat.card D = Nat.card {d // sP M g d} + Nat.card {d // ¬ sP M g d} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (sP M g))).symm
  have hg := h.valid.2.2.2
  have h1 := split_card_vertex h
  have h2 := split_card_face h
  exact ⟨⟨hi₁, hf₁, hc₁, by omega⟩, ⟨hi₂, hf₂, hc₂, by omega⟩⟩

theorem split_perim (h : SplitHyp M g) :
    (sT₁ M g).perim + (sT₂ h).perim = M.perim := by
  classical
  unfold AMap.perim
  rw [card_split_pred (fun d => M.IsExt d) (sP M g)]
  congr 1
  · rw [← card_subtype_sub (sP M g) (fun d => M.IsExt d ∧ sP M g d) (fun _ h' => h'.2)]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun d => ?_
    rw [sT₁_isExt h]
    constructor
    · intro hd
      exact ⟨(split_isExt h _).mpr (Or.inl hd), d.2⟩
    · rintro ⟨hd, _⟩
      rcases (split_isExt h _).mp hd with hd' | hd'
      · exact hd'
      · exact absurd (sP_sameCycle M g d.2 hd'.symm) (split_not_t1 h)
  · rw [← card_subtype_sub (fun d => ¬ sP M g d) (fun d => M.IsExt d ∧ ¬ sP M g d)
      (fun _ h' => h'.2)]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun d => ?_
    rw [sT₂_isExt h]
    constructor
    · intro hd
      exact ⟨(split_isExt h _).mpr (Or.inr hd), d.2⟩
    · rintro ⟨hd, _⟩
      rcases (split_isExt h _).mp hd with hd' | hd'
      · exact absurd (sP_sameCycle M g (cls_self _ _ _) hd') d.2
      · exact hd'

end Fintype

end Split

section Pieces

variable {D : Type} [DecidableEq D] [Fintype D] {M : AMap D} {g : D}

theorem split_vertex_imp (h : SplitHyp M g) {x y : D}
    (hxy : (splitV M g).SameCycle x y) : M.vertex.SameCycle x y :=
  split_imp h.sc hxy

theorem split_face_outside (h : SplitHyp M g) {x : D} (hx : ¬ M.IsExt x) (z : D) :
    (splitM M g).face.SameCycle x z ↔ M.face.SameCycle x z := by
  rw [splitM_face]
  apply split_outside
  rintro (h' | h')
  · exact hx h'
  · exact hx ((h.ext : M.face.SameCycle M.t2 g).trans h')

theorem sT₁_simple (h : SplitHyp M g) : (sT₁ M g).Simple := by
  rw [AMap.simple_iff]
  intro d d' hd hd' hdd
  apply Subtype.ext
  rw [sT₁_isExt h] at hd hd'
  have hxe : M.IsExt d.1 := (split_isExt h _).mpr (Or.inl hd)
  have hye : M.IsExt d'.1 := (split_isExt h _).mpr (Or.inl hd')
  have hs : M.vertex.SameCycle d.1 d'.1 :=
    split_vertex_imp h ((Perm.sameCycle_subtypePerm (h := sP_vertex M g)).mp hdd)
  have key : ∀ x : D, sP M g x → M.IsExt x → x ≠ M.t2 → ¬ M.vertex.SameCycle M.t2 x := by
    intro x hx hxe' hx2 hs'
    have := h.inj g x h.ext hxe' h.ne hx2 (h.sc.symm.trans hs')
    exact split_not_g h (this ▸ hx)
  by_cases h1 : d.1 = M.t2
  · by_cases h2 : d'.1 = M.t2
    · rw [h1, h2]
    · rw [h1] at hs
      exact absurd hs (key d'.1 d'.2 hye h2)
  · by_cases h2 : d'.1 = M.t2
    · rw [h2] at hs
      exact absurd hs.symm (key d.1 d.2 hxe h1)
    · exact h.inj _ _ hxe hye h1 h2 hs

theorem sT₂_simple (h : SplitHyp M g) : (sT₂ h).Simple := by
  rw [AMap.simple_iff]
  intro d d' hd hd' hdd
  apply Subtype.ext
  rw [sT₂_isExt h] at hd hd'
  have hxe : M.IsExt d.1 := (split_isExt h _).mpr (Or.inr hd)
  have hye : M.IsExt d'.1 := (split_isExt h _).mpr (Or.inr hd')
  have hs : M.vertex.SameCycle d.1 d'.1 :=
    split_vertex_imp h
      ((Perm.sameCycle_subtypePerm (h := fun x => (sP_vertex M g x).not)).mp hdd)
  have ht2 : ∀ x : {d // ¬ sP M g d}, x.1 ≠ M.t2 := fun x hx => x.2 (hx ▸ cls_self _ _ _)
  exact h.inj _ _ hxe hye (ht2 d) (ht2 d') hs

theorem sT₁_tri (h : SplitHyp M g) : (sT₁ M g).Tri := by
  have hT := h.tri
  rw [AMap.tri_iff] at hT ⊢
  intro d hd
  have hx : ¬ M.IsExt d.1 := by
    intro hx
    rcases (split_isExt h _).mp hx with h' | h'
    · exact hd ((sT₁_isExt h d).mpr h')
    · exact split_not_t1 h (sP_sameCycle M g d.2 h'.symm)
  rw [← hT d.1 hx]
  have h1 : Nat.card {d' : {d // sP M g d} // (sT₁ M g).face.SameCycle d d'} =
      Nat.card {d' : {d // sP M g d} // (splitM M g).face.SameCycle d.1 d'.1} := by
    rw [sT₁_face]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Perm.sameCycle_subtypePerm)
  rw [h1, card_subtype_sub (sP M g) (fun z => (splitM M g).face.SameCycle d.1 z)
    (fun _ hz => sP_sameCycle M g d.2 hz)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (split_face_outside h hx))

theorem sT₂_tri (h : SplitHyp M g) : (sT₂ h).Tri := by
  have hT := h.tri
  rw [AMap.tri_iff] at hT ⊢
  intro d hd
  have hx : ¬ M.IsExt d.1 := by
    intro hx
    rcases (split_isExt h _).mp hx with h' | h'
    · exact d.2 (sP_sameCycle M g (cls_self _ _ _) h')
    · exact hd ((sT₂_isExt h d).mpr h')
  rw [← hT d.1 hx]
  have h1 : Nat.card {d' : {d // ¬ sP M g d} // (sT₂ h).face.SameCycle d d'} =
      Nat.card {d' : {d // ¬ sP M g d} // (splitM M g).face.SameCycle d.1 d'.1} := by
    rw [sT₂_face]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Perm.sameCycle_subtypePerm)
  rw [h1, card_subtype_sub (fun z => ¬ sP M g z) (fun z => (splitM M g).face.SameCycle d.1 z)
    (fun _ hz hP => d.2 (sP_sameCycle M g hP hz.symm))]
  exact Nat.card_congr (Equiv.subtypeEquivRight (split_face_outside h hx))

theorem split_glue_aiso (h : SplitHyp M g) : AIso (glue (sT₁ M g) (sT₂ h)) M := by
  classical
  let E := Equiv.sumCompl (sP M g)
  have hG1 : E (Sum.inl (sT₁ M g).t2) = M.t2 := h.valid.1 M.t2
  have hG2 : E (glueG2 (D₁ := {d // sP M g d}) (sT₂ h)) = g := by
    rw [glueG2_def]
    change (splitM M g).face (M.edge (M.edge M.t1)) = g
    rw [h.valid.1, split_face_t1]
  have hσ : ∀ y, E (Perm.sumCongr (sT₁ M g).vertex (sT₂ h).vertex y) = splitV M g (E y) := by
    rintro (x | x) <;> rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · rintro (x | x) <;> rfl
  · intro y
    simp only [glue, Perm.mul_apply]
    rw [equiv_swap, hG1, hG2, hσ]
    simp only [splitV, Perm.mul_apply, Equiv.swap_apply_self]
  · exact h.valid.1 M.root

end Pieces

/-! ### Case (B): the third vertex is on the boundary -/

theorem decomp_B {D : Type} [Fintype D] [DecidableEq D] {M : AMap D} (hM : M.Valid)
    (hS : M.Simple) (hT : M.Tri) (hr : ¬ M.IsExt M.root) (hV : ¬ M.VInner) :
    ∃ (D₁ D₂ : Type) (_ : Fintype D₁) (_ : DecidableEq D₁) (_ : Fintype D₂)
      (_ : DecidableEq D₂) (T₁ : AMap D₁) (T₂ : AMap D₂), T₁.Valid ∧ T₂.Valid ∧
      T₁.Simple ∧ T₂.Simple ∧ T₁.Tri ∧ T₂.Tri ∧ T₁.perim + T₂.perim = M.perim + 1 ∧
      T₁.inner + T₂.inner = M.inner ∧ AIso (ins (glue T₁ T₂)) M := by
  classical
  have h := DelHyp.of hM hT hr
  have hv := (del_vInner_iff h).not.mp hV
  push Not at hv
  obtain ⟨g, hg, hg2, hgs⟩ := hv
  have hsplit : SplitHyp (del h) g :=
    ⟨del_valid h hM, del_tri h hT, del_t12 h, del_inj h hS, hg, hg2, hgs⟩
  obtain ⟨hv₁, hv₂⟩ := sT₁_valid hsplit
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, sT₁ (del h) g,
    sT₂ hsplit, hv₁, hv₂, sT₁_simple hsplit, sT₂_simple hsplit, sT₁_tri hsplit,
    sT₂_tri hsplit, ?_, ?_, ?_⟩
  · rw [split_perim hsplit, del_perim h]
  · have h1 := (sT₁ (del h) g).card_vertex_eq (sT₁_simple hsplit)
    have h2 := (sT₂ hsplit).card_vertex_eq (sT₂_simple hsplit)
    have h3 := card_orbit_split (splitV (del h) g) (sP (del h) g) (sP_vertex (del h) g)
    have h4 := split_card_vertex hsplit
    have h5 := del_card_vertex h
    have h6 := M.card_vertex_eq hS
    have h7 := split_perim hsplit
    have h8 := del_perim h
    change _ = Nat.card (OrbitClass (sT₁ (del h) g).vertex) +
      Nat.card (OrbitClass (sT₂ hsplit).vertex) at h3
    omega
  · exact (ins_aiso (split_glue_aiso hsplit)).trans (ins_del_aiso h)

end PercolationLooptrees.Peeling
