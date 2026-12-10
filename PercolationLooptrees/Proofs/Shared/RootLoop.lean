module

public import PercolationLooptrees.Defs.UIPT
public import PercolationLooptrees.Proofs.Shared.Colouring
public import Mathlib.Tactic.FinCases

/-!
# Root loops

Whether the root edge of a finite rooted map is a loop (used in the cap and digon counts of
`Shared/Cap.lean`).
-/

@[expose] public section

noncomputable section

open BGW.RandomMaps

namespace PercolationLooptrees

/-- The root edge of a finite rooted map is a loop (its two darts have the same origin). -/
def IsRootLoop : ExposureBoundaryMap → Prop
  | none => False
  | some ⟨_, M⟩ => ∃ k : ℕ, (⇑(chosenRaw M).rotation.vertex)^[k] (chosenRaw M).rootDart =
      (chosenRaw M).rotation.edge (chosenRaw M).rootDart


namespace Proofs.RootLoop

open Equiv Equiv.Perm
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

local instance : Fintype Colour := Colouring.colourFintype

private theorem rootLoop_some_iff_sameCycle {m : ℕ} (M : BoundaryMap m) :
    IsRootLoop (some ⟨m, M⟩) ↔ (chosenRaw M).rotation.vertex.SameCycle
      (chosenRaw M).rootDart ((chosenRaw M).rotation.edge (chosenRaw M).rootDart) := by
  change (∃ k : ℕ, (⇑(chosenRaw M).rotation.vertex)^[k] (chosenRaw M).rootDart =
      (chosenRaw M).rotation.edge (chosenRaw M).rootDart) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by simpa only [Equiv.Perm.coe_pow] using hk⟩

private theorem nice_ofRawMap_iff {m : ℕ} (M : BoundaryMap m)
    (κ : Fin (2 * m) → Colour) :
    (DartMap.ofRawMap (chosenRaw M) κ).IsNice ↔
      κ (chosenRaw M).rootDart = .white ∧
        κ ((chosenRaw M).rotation.edge (chosenRaw M).rootDart) = .black := by
  constructor
  · rintro ⟨ρ, hρ, -, hw, hb⟩
    have h : ρ = (chosenRaw M).rootDart := Option.some.inj hρ.symm
    subst ρ
    exact ⟨hw, hb⟩
  · rintro ⟨hw, hb⟩
    exact ⟨(chosenRaw M).rootDart, rfl, Set.mem_univ _, hw, hb⟩

private theorem cycleMins_one_fin_two :
    Colouring.cycleMins (1 : Perm (Fin 2)) = Finset.univ := by
  ext i
  simp only [Colouring.mem_cycleMins, Finset.mem_univ, iff_true]
  intro k
  simp

open scoped Classical in
/-- The total Bernoulli weight of the nice colourings of a finite map. -/
theorem sum_colourWeight_isNice {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (T : ExposureBoundaryMap) (hT : T ≠ none) :
    ∑' κ : Decoration Colour T,
        (if (⟨T, κ⟩ : BallType Colour).IsNice then colourWeight a ⟨T, κ⟩ else 0) =
      if IsRootLoop T then 0 else ENNReal.ofReal (a * (1 - a)) := by
  obtain ⟨⟨m, M⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hT
  change (∑' κ : Fin (2 * m) → Colour,
    (if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsNice then
      colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) = _)
  by_cases hloop : IsRootLoop (some ⟨m, M⟩)
  · rw [ite_eq_left hloop]
    have hsc : (chosenRaw M).rotation.vertex.SameCycle (chosenRaw M).rootDart ((chosenRaw M).rotation.edge (chosenRaw M).rootDart) := (rootLoop_some_iff_sameCycle M).mp hloop
    rw [tsum_fintype]
    apply Finset.sum_eq_zero
    intro κ _
    change (if (DartMap.ofRawMap (chosenRaw M) κ).IsNice then
      colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) = 0
    by_cases hκ : Colouring.IsCycleConst (chosenRaw M).rotation.vertex κ
    · have heq : κ ((chosenRaw M).rotation.edge (chosenRaw M).rootDart) = κ (chosenRaw M).rootDart := hκ.eq_of_sameCycle hsc.symm
      have hn : ¬(DartMap.ofRawMap (chosenRaw M) κ).IsNice := by
        rw [nice_ofRawMap_iff]
        rintro ⟨hw, hb⟩
        rw [heq, hw] at hb
        cases hb
      rw [ite_eq_right hn]
    · rw [Colouring.colourWeight_some, ite_eq_right hκ]
      simp
  · rw [ite_eq_right hloop]
    have hnsc : ¬(chosenRaw M).rotation.vertex.SameCycle (chosenRaw M).rootDart ((chosenRaw M).rotation.edge (chosenRaw M).rootDart) :=
      mt (rootLoop_some_iff_sameCycle M).mpr hloop
    have hnscRev : ¬(chosenRaw M).rotation.vertex.SameCycle
        (((chosenRaw M).rotation.edge (chosenRaw M).rootDart)) (chosenRaw M).rootDart :=
      fun h => hnsc h.symm
    let g : Fin 2 → Fin (2 * m) := ![(chosenRaw M).rootDart, (chosenRaw M).rotation.edge (chosenRaw M).rootDart]
    let β : Fin 2 → Colour := ![.white, .black]
    have hg : ∀ i j : Fin 2, (1 : Perm (Fin 2)).SameCycle i j ↔
        (chosenRaw M).rotation.vertex.SameCycle (g i) (g j) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [g, hnsc, hnscRev, SameCycle.refl]
    have hsum := Colouring.sum_cycleConst_weight (chosenRaw M).rotation.vertex (1 : Perm (Fin 2)) g hg
      (Colouring.colourProb a) (Colouring.colourProb_add ha0 ha1) β
    have hβ : Colouring.IsCycleConst (1 : Perm (Fin 2)) β := by
      intro i
      rfl
    rw [ite_eq_left hβ, cycleMins_one_fin_two] at hsum
    have hprod : (∏ i : Fin 2, Colouring.colourProb a (β i)) =
        ENNReal.ofReal (a * (1 - a)) := by
      rw [Fin.prod_univ_two]
      simp [β, Colouring.colourProb, ENNReal.ofReal_mul ha0]
    rw [hprod] at hsum
    rw [tsum_fintype]
    calc
      ∑ κ : Fin (2 * m) → Colour,
          (if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsNice then
            colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) =
        ∑ κ : Fin (2 * m) → Colour, (if κ ∘ g = β then
          (if Colouring.IsCycleConst (chosenRaw M).rotation.vertex κ then
            ∏ d ∈ Colouring.cycleMins (chosenRaw M).rotation.vertex, Colouring.colourProb a (κ d) else 0) else 0) := by
          apply Finset.sum_congr rfl
          intro κ _
          rw [Colouring.colourWeight_some]
          by_cases hκ : Colouring.IsCycleConst (chosenRaw M).rotation.vertex κ
          · simp only [hκ, ite_true]
            have hnice : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsNice ↔ κ ∘ g = β := by
              change (DartMap.ofRawMap (chosenRaw M) κ).IsNice ↔ κ ∘ g = β
              rw [nice_ofRawMap_iff]
              constructor
              · intro h
                funext i
                fin_cases i
                · exact h.1
                · exact h.2
              · intro h
                have h0 := congrFun h 0
                have h1 := congrFun h 1
                exact ⟨h0, h1⟩
            rw [hnice]
            split_ifs <;> rfl
          · simp only [ite_eq_right hκ, ite_self]
      _ = ENNReal.ofReal (a * (1 - a)) := hsum

open scoped Classical in
private theorem percolate_apply_eq_tsum (a : ℝ) (P : MeasureTheory.Measure ExposureBoundaryMap)
    (E : Set (BallType Colour)) :
    percolate a P E = ∑' b : BallType Colour,
      if b ∈ E then P {b.shape} * colourWeight a b else 0 := by
  classical
  simp only [percolate, MeasureTheory.Measure.sum_apply _ MeasurableSet.of_discrete,
    MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]

private theorem tsum_ballType (F : BallType Colour → ℝ≥0∞) :
    ∑' b, F b = ∑' T : ExposureBoundaryMap, ∑' κ : Decoration Colour T, F ⟨T, κ⟩ := by
  let e : BallType Colour ≃ Σ T : ExposureBoundaryMap, Decoration Colour T :=
    { toFun := fun b => ⟨b.shape, b.deco⟩
      invFun := fun b => ⟨b.1, b.2⟩
      left_inv := fun b => by cases b; rfl
      right_inv := fun b => by cases b; rfl }
  exact (e.tsum_eq (fun b => F ⟨b.1, b.2⟩)).trans
    (ENNReal.tsum_sigma' (fun b => F ⟨b.1, b.2⟩))

open scoped Classical in
/-- Percolated mass of the nice event, summed over shapes. -/
theorem percolate_isNice_apply {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (P : MeasureTheory.Measure ExposureBoundaryMap) :
    percolate a P {b | b.IsNice} = ∑' T : ExposureBoundaryMap,
      if T = none then 0 else P {T} *
        (if IsRootLoop T then 0 else ENNReal.ofReal (a * (1 - a))) := by
  classical
  rw [percolate_apply_eq_tsum, tsum_ballType]
  apply tsum_congr
  intro T
  by_cases hT : T = none
  · subst T
    simp [BallType.IsNice]
  · rw [ite_eq_right hT, ← sum_colourWeight_isNice ha0 ha1 T hT,
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro κ
    by_cases hnice : (⟨T, κ⟩ : BallType Colour).IsNice
    · simp [hnice]
    · simp [hnice]


end Proofs.RootLoop

end PercolationLooptrees
