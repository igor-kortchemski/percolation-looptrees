module

public import PercolationLooptrees.Defs.Percolation
public import PercolationLooptrees.Proofs.Shared.DartMapIso
public import PercolationLooptrees.Proofs.Shared.SubmapPlanar
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Colour marginals of truncations (PC-1, PC-5)

For a finite rooted map `T` and a coloured ball type `B`, the total `colourWeight` of the colourings
`κ` of `T` whose truncation at radius `r` is `B` is `colourWeight a B` when the uncoloured truncation
of `T` is the shape of `B`, and `0` otherwise (`sum_colourWeight_truncate`). Consequently every
vertex colouring of a truncation lifts to a vertex colouring of the map
(`exists_coloured_lift`).

Proof. The ball of `T` does not depend on the decoration, and its embedding `g` into `T` (DM-3) is
the same for every colouring, so the truncation of `⟨T, κ⟩` is `⟨shape, κ ∘ g⟩`. A vertex
colouring is a function on the cycles of the rotation `σ`, which we index by their least darts
(`cycleMins`, as in `vertexCountOfColour`); its weight is the product of the colour probabilities
over these least darts. Two darts of the ball are in the same cycle of the ball's rotation iff
their images are in the same cycle of `σ` (the ball's rotation is the first return of `σ`), so the
constraint `κ ∘ g = β` fixes the colours of the cycles meeting the ball, one for each cycle of the
ball, and leaves the other cycles free; each free cycle contributes `a + (1 - a) = 1`
(`sum_cycleConst_weight`).
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Equiv Equiv.Perm
open scoped ENNReal

namespace PercolationLooptrees

namespace Proofs.Colouring

/-! ### The two colours as a finite type -/

/-- `Colour` is finite. Used as a local instance only: the global instance belongs to another
module. -/
@[instance_reducible]
def colourFintype : Fintype Colour := ⟨{.white, .black}, fun c => by cases c <;> simp⟩

attribute [local instance] colourFintype

theorem sum_colour (f : Colour → ℝ≥0∞) : ∑ c, f c = f .white + f .black := by
  have hne : Colour.white ≠ Colour.black := by decide
  show ∑ c ∈ ({.white, .black} : Finset Colour), f c = _
  rw [Finset.sum_pair hne]

/-- The probability of a colour under Bernoulli site percolation of parameter `a`. -/
def colourProb (a : ℝ) : Colour → ℝ≥0∞
  | .white => ENNReal.ofReal a
  | .black => ENNReal.ofReal (1 - a)

theorem colourProb_white (a : ℝ) : colourProb a .white = ENNReal.ofReal a := rfl

theorem colourProb_black (a : ℝ) : colourProb a .black = ENNReal.ofReal (1 - a) := rfl

theorem colourProb_add {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    colourProb a .white + colourProb a .black = 1 := by
  rw [colourProb_white, colourProb_black, ← ENNReal.ofReal_add ha0 (sub_nonneg.mpr ha1)]
  have h : a + (1 - a) = 1 := by ring
  rw [h, ENNReal.ofReal_one]

theorem eq_black_of_ne_white {c : Colour} (h : ¬ c = .white) : c = .black := by
  cases c
  · exact absurd rfl h
  · rfl

/-! ### Decorations constant on cycles -/

section CycleConst

variable {E : Type}

/-- The decoration `κ` is constant on the cycles of `π`. -/
def IsCycleConst {β : Type} (π : Perm E) (κ : E → β) : Prop := ∀ d, κ (π d) = κ d

theorem IsCycleConst.apply_pow {β : Type} {π : Perm E} {κ : E → β} (h : IsCycleConst π κ)
    (n : ℕ) (d : E) : κ ((π ^ n) d) = κ d := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]
  | succ n ih => rw [pow_succ', Perm.mul_apply, h ((π ^ n) d), ih]

theorem IsCycleConst.eq_of_sameCycle [Finite E] {β : Type} {π : Perm E} {κ : E → β}
    (h : IsCycleConst π κ) {d e : E} (hde : π.SameCycle d e) : κ d = κ e := by
  obtain ⟨n, hn⟩ := hde.exists_nat_pow_eq
  rw [← hn, h.apply_pow]

end CycleConst

/-! ### Least darts of the cycles of a permutation of a finite ordered type -/

section Cycles

variable {E : Type} [Fintype E] [LinearOrder E]

/-- `d` is the least dart of its cycle under `π`. -/
def IsCycleMin (π : Perm E) (d : E) : Prop := ∀ k : ℕ, d ≤ (⇑π)^[k] d

theorem isCycleMin_iff {π : Perm E} {d : E} :
    IsCycleMin π d ↔ ∀ e, π.SameCycle d e → d ≤ e := by
  constructor
  · intro h e hde
    obtain ⟨n, hn⟩ := hde.exists_nat_pow_eq
    rw [← hn, Equiv.Perm.coe_pow]
    exact h n
  · intro h k
    exact h _ (SubmapPlanar.sameCycle_iterate π d k)

/-- The darts of the cycle of `d`. -/
def cycleSet (π : Perm E) (d : E) : Finset E := by
  classical
  exact Finset.univ.filter fun e => π.SameCycle d e

theorem mem_cycleSet {π : Perm E} {d e : E} : e ∈ cycleSet π d ↔ π.SameCycle d e := by
  unfold cycleSet
  simp

theorem cycleSet_nonempty (π : Perm E) (d : E) : (cycleSet π d).Nonempty :=
  ⟨d, mem_cycleSet.mpr (SameCycle.refl π d)⟩

/-- The least dart of the cycle of `d`. -/
def cycleMin (π : Perm E) (d : E) : E := (cycleSet π d).min' (cycleSet_nonempty π d)

theorem sameCycle_cycleMin (π : Perm E) (d : E) : π.SameCycle d (cycleMin π d) :=
  mem_cycleSet.mp (Finset.min'_mem _ _)

theorem cycleMin_le {π : Perm E} {d e : E} (h : π.SameCycle d e) : cycleMin π d ≤ e :=
  Finset.min'_le _ _ (mem_cycleSet.mpr h)

theorem cycleMin_eq_of_sameCycle {π : Perm E} {d e : E} (h : π.SameCycle d e) :
    cycleMin π d = cycleMin π e :=
  le_antisymm (cycleMin_le (h.trans (sameCycle_cycleMin π e)))
    (cycleMin_le (h.symm.trans (sameCycle_cycleMin π d)))

theorem cycleMin_eq_iff {π : Perm E} {d e : E} :
    cycleMin π d = cycleMin π e ↔ π.SameCycle d e := by
  refine ⟨fun h => ?_, cycleMin_eq_of_sameCycle⟩
  have h1 := sameCycle_cycleMin π d
  rw [h] at h1
  exact h1.trans (sameCycle_cycleMin π e).symm

theorem isCycleMin_cycleMin (π : Perm E) (d : E) : IsCycleMin π (cycleMin π d) :=
  isCycleMin_iff.mpr fun _ he => cycleMin_le ((sameCycle_cycleMin π d).trans he)

theorem cycleMin_eq_self {π : Perm E} {d : E} (hd : IsCycleMin π d) : cycleMin π d = d :=
  le_antisymm (cycleMin_le (SameCycle.refl π d))
    (isCycleMin_iff.mp hd _ (sameCycle_cycleMin π d))

theorem eq_of_isCycleMin {π : Perm E} {d e : E} (hd : IsCycleMin π d) (he : IsCycleMin π e)
    (h : π.SameCycle d e) : d = e :=
  calc d = cycleMin π d := (cycleMin_eq_self hd).symm
    _ = cycleMin π e := cycleMin_eq_of_sameCycle h
    _ = e := cycleMin_eq_self he

/-- The least darts of the cycles: one dart for each cycle. -/
def cycleMins (π : Perm E) : Finset E := by
  classical
  exact Finset.univ.filter (IsCycleMin π)

theorem mem_cycleMins {π : Perm E} {d : E} : d ∈ cycleMins π ↔ IsCycleMin π d := by
  unfold cycleMins
  simp

/-- The least dart of the cycle of `d`, as an element of `cycleMins π`. -/
def cycleMinSub (π : Perm E) (d : E) : cycleMins π :=
  ⟨cycleMin π d, mem_cycleMins.mpr (isCycleMin_cycleMin π d)⟩

theorem cycleMinSub_coe (π : Perm E) (x : cycleMins π) : cycleMinSub π x = x :=
  Subtype.ext (cycleMin_eq_self (mem_cycleMins.mp x.2))

theorem cycleMinSub_eq_iff (π : Perm E) (d e : E) :
    cycleMinSub π d = cycleMinSub π e ↔ π.SameCycle d e :=
  Subtype.ext_iff.trans cycleMin_eq_iff

theorem IsCycleConst.apply_cycleMin {β : Type} {π : Perm E} {κ : E → β}
    (h : IsCycleConst π κ) (d : E) : κ (cycleMin π d) = κ d :=
  (h.eq_of_sameCycle (sameCycle_cycleMin π d)).symm

theorem isCycleConst_comp_cycleMinSub {β : Type} (π : Perm E) (c : cycleMins π → β) :
    IsCycleConst π (fun d => c (cycleMinSub π d)) := by
  intro d
  show c (cycleMinSub π (π d)) = c (cycleMinSub π d)
  rw [(cycleMinSub_eq_iff π (π d) d).mpr (sameCycle_apply_left.mpr (SameCycle.refl π d))]

end Cycles

/-! ### Counting cycle-constant colourings -/

section Counting

open scoped Classical

variable {E E' : Type} [Fintype E] [LinearOrder E] [Fintype E'] [LinearOrder E']

/-- Cycle-constant colourings are the functions on the least darts of the cycles. -/
theorem sum_isCycleConst_eq (π : Perm E) (F : (E → Colour) → ℝ≥0∞) :
    ∑ κ : E → Colour, (if IsCycleConst π κ then F κ else 0) =
      ∑ c : cycleMins π → Colour, F (fun d => c (cycleMinSub π d)) := by
  have himage : Finset.univ.image
      (fun (c : cycleMins π → Colour) (d : E) => c (cycleMinSub π d)) =
      Finset.univ.filter (IsCycleConst π) := by
    ext κ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨c, rfl⟩
      exact isCycleConst_comp_cycleMinSub π c
    · intro hκ
      exact ⟨fun x => κ x, funext fun d => hκ.apply_cycleMin d⟩
  have hinj : Function.Injective
      (fun (c : cycleMins π → Colour) (d : E) => c (cycleMinSub π d)) := by
    intro c c' h
    funext x
    have hx := congrFun h (x : E)
    simp only [cycleMinSub_coe] at hx
    exact hx
  rw [← Finset.sum_filter, ← himage, Finset.sum_image fun c _ c' _ h => hinj h]

/-- Sum over the colourings of a finite set `O` constrained along a map `Ψ` whose fibres are the
cycles of `π'`: the constrained points carry the colours of `β`, the other ones are free. -/
theorem sum_constrained {O : Type} [Fintype O] [DecidableEq O] (π' : Perm E') (Ψ : E' → O)
    (hΨ : ∀ i j, Ψ i = Ψ j ↔ π'.SameCycle i j) (p : Colour → ℝ≥0∞)
    (hp : p .white + p .black = 1) (β : E' → Colour) :
    ∑ c : O → Colour, (if ∀ i, c (Ψ i) = β i then ∏ x, p (c x) else 0) =
      if IsCycleConst π' β then ∏ i ∈ cycleMins π', p (β i) else 0 := by
  by_cases hβ : IsCycleConst π' β
  · rw [ite_eq_left hβ]
    have hcons : ∀ i j, Ψ i = Ψ j → β i = β j := fun i j h =>
      hβ.eq_of_sameCycle ((hΨ i j).mp h)
    have hterm : ∀ c : O → Colour,
        (if ∀ i, c (Ψ i) = β i then ∏ x, p (c x) else 0) =
          ∏ x, (if ∀ i, Ψ i = x → c x = β i then p (c x) else 0) := by
      intro c
      by_cases hc : ∀ i, c (Ψ i) = β i
      · rw [ite_eq_left hc]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hx : ∀ i, Ψ i = x → c x = β i := by
          intro i hi
          rw [← hi]
          exact hc i
        exact (ite_eq_left hx).symm
      · rw [ite_eq_right hc]
        obtain ⟨i, hi⟩ := not_forall.mp hc
        have hz : (if ∀ j, Ψ j = Ψ i → c (Ψ i) = β j then p (c (Ψ i)) else 0) = 0 :=
          ite_eq_right fun h => hi (h i rfl)
        exact (Finset.prod_eq_zero (Finset.mem_univ (Ψ i)) hz).symm
    have hswap : ∏ x, ∑ y, (if ∀ i, Ψ i = x → y = β i then p y else 0) =
        ∑ c : O → Colour, ∏ x, (if ∀ i, Ψ i = x → c x = β i then p (c x) else 0) :=
      (Finset.prod_univ_sum (fun _ => Finset.univ)
          (fun x y => if ∀ i, Ψ i = x → y = β i then p y else 0)).trans
        (Finset.sum_congr Fintype.piFinset_univ fun _ _ => rfl)
    rw [Finset.sum_congr rfl fun c _ => hterm c, ← hswap]
    have hoff : ∀ x ∈ (Finset.univ : Finset O), x ∉ (cycleMins π').image Ψ →
        ∑ y, (if ∀ i, Ψ i = x → y = β i then p y else 0) = 1 := by
      intro x _ hx
      have hx' : ∀ i, Ψ i ≠ x := by
        intro i hi
        apply hx
        rw [Finset.mem_image]
        refine ⟨cycleMin π' i, mem_cycleMins.mpr (isCycleMin_cycleMin π' i), ?_⟩
        rw [← hi]
        exact (hΨ _ _).mpr (sameCycle_cycleMin π' i).symm
      have hc : ∀ y : Colour, ∀ i, Ψ i = x → y = β i := fun y i hi => absurd hi (hx' i)
      rw [sum_colour, ite_eq_left (hc .white), ite_eq_left (hc .black)]
      exact hp
    have hon : ∀ i, ∑ y, (if ∀ j, Ψ j = Ψ i → y = β j then p y else 0) = p (β i) := by
      intro i
      have key : ∀ y, (if ∀ j, Ψ j = Ψ i → y = β j then p y else 0) =
          if y = β i then p y else 0 := fun y =>
        if_congr ⟨fun h => h i rfl, fun h j hj => h.trans (hcons i j hj.symm)⟩ rfl rfl
      rw [Finset.sum_congr rfl fun y _ => key y, sum_colour]
      cases β i <;> simp
    have hinj : Set.InjOn Ψ (cycleMins π' : Set E') := by
      intro i hi j hj h
      rw [Finset.mem_coe] at hi hj
      exact eq_of_isCycleMin (mem_cycleMins.mp hi) (mem_cycleMins.mp hj) ((hΨ i j).mp h)
    rw [← Finset.prod_subset (Finset.subset_univ _) hoff, Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun i _ => hon i
  · rw [ite_eq_right hβ]
    refine Finset.sum_eq_zero fun c _ => ite_eq_right fun hc => hβ fun i => ?_
    rw [← hc i, ← hc (π' i), (hΨ (π' i) i).mpr (sameCycle_apply_left.mpr (SameCycle.refl π' i))]

/-- **Colourings with a prescribed restriction.** If `g : E' → E` induces an injection of the
cycles of `π'` into those of `π`, the total weight of the cycle-constant colourings `κ` of `E`
with `κ ∘ g = β` is the weight of `β` (zero if `β` is not cycle-constant). -/
theorem sum_cycleConst_weight (π : Perm E) (π' : Perm E') (g : E' → E)
    (hg : ∀ i j, π'.SameCycle i j ↔ π.SameCycle (g i) (g j))
    (p : Colour → ℝ≥0∞) (hp : p .white + p .black = 1) (β : E' → Colour) :
    ∑ κ : E → Colour, (if κ ∘ g = β then
        (if IsCycleConst π κ then ∏ d ∈ cycleMins π, p (κ d) else 0) else 0) =
      if IsCycleConst π' β then ∏ i ∈ cycleMins π', p (β i) else 0 := by
  have h1 : ∀ κ : E → Colour, (if κ ∘ g = β then
      (if IsCycleConst π κ then ∏ d ∈ cycleMins π, p (κ d) else 0) else 0) =
      if IsCycleConst π κ then (if κ ∘ g = β then ∏ d ∈ cycleMins π, p (κ d) else 0) else 0 := by
    intro κ
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun κ _ => h1 κ, sum_isCycleConst_eq,
    ← sum_constrained π' (fun i => cycleMinSub π (g i))
      (fun i j => (cycleMinSub_eq_iff π (g i) (g j)).trans (hg i j).symm) p hp β]
  refine Finset.sum_congr rfl fun c _ => ?_
  show (if (fun d => c (cycleMinSub π d)) ∘ g = β then
      ∏ d ∈ cycleMins π, p (c (cycleMinSub π d)) else 0) =
    (if ∀ i, c (cycleMinSub π (g i)) = β i then ∏ x, p (c x) else 0)
  have hc1 : ((fun d => c (cycleMinSub π d)) ∘ g = β) ↔ ∀ i, c (cycleMinSub π (g i)) = β i :=
    funext_iff
  have hc2 : ∏ d ∈ cycleMins π, p (c (cycleMinSub π d)) = ∏ x, p (c x) := by
    rw [← Finset.prod_coe_sort (cycleMins π)]
    exact Finset.prod_congr rfl fun x _ => by rw [cycleMinSub_coe]
  rw [hc2]
  by_cases h : ∀ i, c (cycleMinSub π (g i)) = β i
  · rw [ite_eq_left (hc1.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hc1.mp h), ite_eq_right h]

/-- The cycle-constant colourings have total weight one. -/
theorem sum_cycleConst_total (π : Perm E) (p : Colour → ℝ≥0∞)
    (hp : p .white + p .black = 1) :
    ∑ κ : E → Colour, (if IsCycleConst π κ then ∏ d ∈ cycleMins π, p (κ d) else 0) = 1 := by
  have h1 : ∀ κ : E → Colour, κ ∘ (Fin.elim0 : Fin 0 → E) = (Fin.elim0 : Fin 0 → Colour) :=
    fun κ => funext fun i => Fin.elim0 i
  have h2 : IsCycleConst (1 : Perm (Fin 0)) (Fin.elim0 : Fin 0 → Colour) := fun i => Fin.elim0 i
  calc ∑ κ : E → Colour, (if IsCycleConst π κ then ∏ d ∈ cycleMins π, p (κ d) else 0)
      = ∑ κ : E → Colour, (if κ ∘ (Fin.elim0 : Fin 0 → E) = (Fin.elim0 : Fin 0 → Colour) then
          (if IsCycleConst π κ then ∏ d ∈ cycleMins π, p (κ d) else 0) else 0) :=
        Finset.sum_congr rfl fun κ _ => (ite_eq_left (h1 κ)).symm
    _ = if IsCycleConst (1 : Perm (Fin 0)) (Fin.elim0 : Fin 0 → Colour) then
          ∏ i ∈ cycleMins (1 : Perm (Fin 0)), p ((Fin.elim0 : Fin 0 → Colour) i) else 0 :=
        sum_cycleConst_weight π 1 Fin.elim0 (fun i => Fin.elim0 i) p hp Fin.elim0
    _ = 1 := by
        rw [ite_eq_left h2]
        exact Finset.prod_eq_one fun i _ => Fin.elim0 i

end Counting

/-! ### Maps: colour weights, balls and their embeddings -/

section Maps

open scoped Classical

theorem isVertexColouring_ofRawMap_iff {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → Colour) :
    (DartMap.ofRawMap R κ).IsVertexColouring ↔ IsCycleConst R.rotation.vertex κ :=
  ⟨fun h d => h d (Set.mem_univ d), fun h d _ => h d⟩

/-- `vertexCountOfColour` counts the least darts of the cycles. -/
theorem card_filter_cycleMins {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → Colour)
    (c : Colour) :
    ((cycleMins R.rotation.vertex).filter (fun d => κ d = c)).card =
      vertexCountOfColour R κ c := by
  unfold vertexCountOfColour
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun d => by
    rw [Finset.mem_filter, mem_cycleMins]
    exact and_comm)

theorem pow_mul_pow_eq_prod (a : ℝ) {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → Colour) :
    ENNReal.ofReal a ^ vertexCountOfColour R κ .white *
        ENNReal.ofReal (1 - a) ^ vertexCountOfColour R κ .black =
      ∏ d ∈ cycleMins R.rotation.vertex, colourProb a (κ d) := by
  have hw : ∏ d ∈ (cycleMins R.rotation.vertex).filter (fun d => κ d = .white),
      colourProb a (κ d) =
      ∏ _d ∈ (cycleMins R.rotation.vertex).filter (fun d => κ d = .white), ENNReal.ofReal a :=
    Finset.prod_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2, colourProb_white]
  have hb : ∏ d ∈ (cycleMins R.rotation.vertex).filter (fun d => ¬ κ d = .white),
      colourProb a (κ d) =
      ∏ _d ∈ (cycleMins R.rotation.vertex).filter (fun d => ¬ κ d = .white),
        ENNReal.ofReal (1 - a) :=
    Finset.prod_congr rfl fun d hd => by
      rw [eq_black_of_ne_white (Finset.mem_filter.mp hd).2, colourProb_black]
  have hcb : ((cycleMins R.rotation.vertex).filter (fun d => ¬ κ d = .white)).card =
      vertexCountOfColour R κ .black := by
    rw [← card_filter_cycleMins]
    congr 1
    refine Finset.filter_congr fun d _ => ⟨eq_black_of_ne_white, fun h h' => ?_⟩
    rw [h] at h'
    cases h'
  rw [← Finset.prod_filter_mul_prod_filter_not (cycleMins R.rotation.vertex)
      (fun d => κ d = .white), hw, hb, Finset.prod_const, Finset.prod_const,
    card_filter_cycleMins, hcb]

theorem colourWeight_some (a : ℝ) {m : ℕ} (M : BoundaryMap m) (κ : Fin (2 * m) → Colour) :
    colourWeight a ⟨some ⟨m, M⟩, κ⟩ =
      if IsCycleConst (chosenRaw M).rotation.vertex κ then
        ∏ d ∈ cycleMins (chosenRaw M).rotation.vertex, colourProb a (κ d) else 0 := by
  simp only [colourWeight]
  by_cases h : IsCycleConst (chosenRaw M).rotation.vertex κ
  · rw [ite_eq_left ((isVertexColouring_ofRawMap_iff _ κ).mpr h), ite_eq_left h,
      pow_mul_pow_eq_prod]
  · rw [ite_eq_right (mt (isVertexColouring_ofRawMap_iff _ κ).mp h), ite_eq_right h]

theorem colourWeight_none (a : ℝ) (β : Decoration Colour none) :
    colourWeight a ⟨none, β⟩ = 1 := rfl

/-- The colourings of a finite map have total weight one. -/
theorem tsum_colourWeight_some {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m : ℕ}
    (M : BoundaryMap m) :
    ∑' κ : Fin (2 * m) → Colour, colourWeight a ⟨some ⟨m, M⟩, κ⟩ = 1 := by
  rw [tsum_fintype, Finset.sum_congr rfl fun κ _ => colourWeight_some a M κ]
  exact sum_cycleConst_total _ (colourProb a) (colourProb_add ha0 ha1)

theorem reach_ofRawMap_eq {α β : Type} {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → α)
    (κ' : Fin (2 * m) → β) (n : ℕ) :
    (DartMap.ofRawMap R κ).reach n = (DartMap.ofRawMap R κ').reach n := by
  induction n with
  | zero =>
    ext d
    rw [SubmapPlanar.mem_reach_zero, SubmapPlanar.mem_reach_zero]
    rfl
  | succ n ih =>
    ext d
    rw [SubmapPlanar.mem_reach_succ, SubmapPlanar.mem_reach_succ, ih]
    rfl

/-- The darts of the balls of a library map do not depend on the decoration. -/
theorem ballDarts_ofRawMap_eq {α β : Type} {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → α) (κ' : Fin (2 * m) → β) (r : ℕ) :
    (DartMap.ofRawMap R κ).ballDarts r = (DartMap.ofRawMap R κ').ballDarts r := by
  ext d
  rw [SubmapPlanar.mem_ballDarts, SubmapPlanar.mem_ballDarts]
  simp only [reach_ofRawMap_eq R κ κ']
  rfl

/-- An embedding of a raw map onto the ball of a library map, for one decoration, is an
embedding for every decoration `κ`, with the decoration `κ ∘ g`. -/
theorem isIsoToRaw_ball_ofRawMap_comp {α β : Type} {m k : ℕ} {R : RawBoundaryMap m}
    {R' : RawBoundaryMap k} {r : ℕ} {g : Fin (2 * k) → Fin (2 * m)} {κ₀ : Fin (2 * m) → α}
    (hg : Function.Injective g)
    (hrange : Set.range g = ((DartMap.ofRawMap R κ₀).ball r).darts)
    (hroot : ((DartMap.ofRawMap R κ₀).ball r).root = some (g R'.rootDart))
    (hcomm : ∀ i, ((DartMap.ofRawMap R κ₀).ball r).edge (g i) = g (R'.rotation.edge i) ∧
      ((DartMap.ofRawMap R κ₀).ball r).vertex (g i) = g (R'.rotation.vertex i))
    (κ : Fin (2 * m) → β) : ((DartMap.ofRawMap R κ).ball r).IsIsoToRaw R' (κ ∘ g) := by
  have hS : (DartMap.ofRawMap R κ).ballDarts r = (DartMap.ofRawMap R κ₀).ballDarts r :=
    ballDarts_ofRawMap_eq R κ κ₀ r
  refine ⟨g, hg, hrange.trans hS.symm, hroot, fun i => ⟨(hcomm i).1, ?_, rfl⟩⟩
  have h2 : firstReturn (⇑R.rotation.vertex) ((DartMap.ofRawMap R κ₀).ballDarts r) (g i) =
      g (R'.rotation.vertex i) := (hcomm i).2
  show firstReturn (⇑R.rotation.vertex) ((DartMap.ofRawMap R κ).ballDarts r) (g i) = _
  rw [hS]
  exact h2

/-- If the first return of `π` to `S` is conjugate along an injection `g` to `π'`, then `g`
preserves and reflects the cycles. -/
theorem sameCycle_iff_of_firstReturn {D D' : Type} [Finite D] [Finite D'] {π : Perm D}
    {π' : Perm D'} {S : Set D} {g : D' → D} (hg : Function.Injective g) (hS : ∀ i, g i ∈ S)
    (hcomm : ∀ i, firstReturn π S (g i) = g (π' i)) (i j : D') :
    π'.SameCycle i j ↔ π.SameCycle (g i) (g j) := by
  have hit : ∀ (n : ℕ) (i : D'), (firstReturn π S)^[n] (g i) = g ((⇑π')^[n] i) := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', ih, hcomm, Function.iterate_succ_apply']
  have hfr : ∀ (n : ℕ) (i : D'),
      (((SubmapPlanar.frPerm π S ^ n) ⟨g i, hS i⟩ : S) : D) = g ((⇑π')^[n] i) := by
    intro n i
    rw [Equiv.Perm.coe_pow, SubmapPlanar.frPerm_iterate_coe]
    exact hit n i
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have h1 := (SubmapPlanar.sameCycle_frPerm_iff π S ⟨g i, hS i⟩
      ((SubmapPlanar.frPerm π S ^ n) ⟨g i, hS i⟩)).mp ⟨n, by rw [zpow_natCast]⟩
    rw [hfr, ← Equiv.Perm.coe_pow, hn] at h1
    exact h1
  · intro h
    have h1 := (SubmapPlanar.sameCycle_frPerm_iff π S ⟨g i, hS i⟩ ⟨g j, hS j⟩).mpr h
    obtain ⟨n, hn⟩ := h1.exists_nat_pow_eq
    have h2 := congrArg Subtype.val hn
    rw [hfr] at h2
    exact ⟨n, by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hg h2⟩

/-- The value of `ite` does not depend on the decidability instance. -/
theorem ite_inst_congr {α : Sort*} {c : Prop} (i₁ i₂ : Decidable c) (a b : α) :
    @ite α c i₁ a b = @ite α c i₂ a b := by
  rw [Subsingleton.elim i₁ i₂]

theorem tsum_ite_const_cond {ι : Type*} (c : Prop) [Decidable c] (f : ι → ℝ≥0∞) :
    ∑' i, (if c then f i else 0) = if c then ∑' i, f i else 0 := by
  by_cases h : c
  · rw [ite_eq_left h]
    exact tsum_congr fun i => ite_eq_left h
  · rw [ite_eq_right h]
    exact ENNReal.tsum_eq_zero.mpr fun i => ite_eq_right h

/-- The case where the truncation is the vertex map. -/
theorem final_default (a : ℝ) (B : BallType Colour) :
    (if (default : BallType Colour) = B then (1 : ℝ≥0∞) else 0) =
      if (default : BallType Unit) = B.forget then colourWeight a B else 0 := by
  rcases B with ⟨_ | ⟨k, M'⟩, β⟩
  · cases β
    have h1 : (default : BallType Colour) = ⟨none, ()⟩ := rfl
    have h2 : (default : BallType Unit) = (⟨none, ()⟩ : BallType Colour).forget := rfl
    rw [ite_eq_left h1, ite_eq_left h2]
    exact (colourWeight_none a _).symm
  · have h1 : ¬ (default : BallType Colour) = ⟨some ⟨k, M'⟩, β⟩ := fun h =>
      Option.some_ne_none _ (congrArg BallType.shape h).symm
    have h2 : ¬ (default : BallType Unit) = (⟨some ⟨k, M'⟩, β⟩ : BallType Colour).forget :=
      fun h => Option.some_ne_none _ (congrArg BallType.shape h).symm
    rw [ite_eq_right h1, ite_eq_right h2]

/-- PC-1 for the vertex map `†`. -/
theorem sum_none (a : ℝ) (r : ℕ) (B : BallType Colour) :
    ∑' κ : Decoration Colour none,
        (if (⟨none, κ⟩ : BallType Colour).truncate r = B then colourWeight a ⟨none, κ⟩ else 0) =
      if (ballOf none).truncate r = B.forget then colourWeight a B else 0 := by
  rw [tsum_eq_single (@id (Decoration Colour none) ())
    fun κ hκ => absurd (Subsingleton.elim (α := Unit) κ ()) hκ]
  exact final_default a B

/-- PC-1 for a finite map `⟨m, M⟩`. -/
theorem sum_some {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m : ℕ} (M : BoundaryMap m) (r : ℕ)
    (B : BallType Colour) :
    ∑' κ : Decoration Colour (some ⟨m, M⟩),
        (if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).truncate r = B then
          colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) =
      if (ballOf (some ⟨m, M⟩)).truncate r = B.forget then colourWeight a B else 0 := by
  have hp := colourProb_add ha0 ha1
  obtain ⟨b₀, hb₀⟩ := PercolationLooptrees.Proofs.DartMap.exists_isIsoTo_ball_ofRawMap
    (chosenRaw M) (fun _ : Fin (2 * m) => ()) r
  have htu : (ballOf (some ⟨m, M⟩)).truncate r = b₀ :=
    PercolationLooptrees.DartMap.classify_eq_of_isIsoTo hb₀
  rw [htu]
  rcases b₀ with ⟨_ | ⟨k, M'⟩, u⟩
  · -- the ball is the vertex map
    have htr : ∀ κ : Fin (2 * m) → Colour,
        (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).truncate r = default := by
      intro κ
      obtain ⟨h1, h2⟩ := hb₀
      have hiso : ((DartMap.ofRawMap (chosenRaw M) κ).ball r).IsIsoTo
          (⟨none, ()⟩ : BallType Colour) :=
        ⟨h1, (ballDarts_ofRawMap_eq (chosenRaw M) κ (fun _ => ()) r).trans h2⟩
      exact PercolationLooptrees.DartMap.classify_eq_of_isIsoTo hiso
    calc ∑' κ : Fin (2 * m) → Colour,
          (if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).truncate r = B then
            colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0)
        = ∑' κ : Fin (2 * m) → Colour,
          (if (default : BallType Colour) = B then colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) :=
          tsum_congr fun κ => by rw [htr κ]
      _ = if (default : BallType Colour) = B then
            ∑' κ : Fin (2 * m) → Colour, colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0 :=
          tsum_ite_const_cond _ _
      _ = if (default : BallType Colour) = B then (1 : ℝ≥0∞) else 0 := by
          rw [tsum_colourWeight_some ha0 ha1 M]
      _ = _ := final_default a B
  · -- the ball is a map `⟨k, M'⟩`, embedded by `g`
    obtain ⟨g, hg, hrange, hroot, hcomm⟩ := hb₀
    have htr : ∀ κ : Fin (2 * m) → Colour,
        (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).truncate r = ⟨some ⟨k, M'⟩, κ ∘ g⟩ := by
      intro κ
      have hiso : ((DartMap.ofRawMap (chosenRaw M) κ).ball r).IsIsoTo
          (⟨some ⟨k, M'⟩, κ ∘ g⟩ : BallType Colour) :=
        isIsoToRaw_ball_ofRawMap_comp hg hrange hroot
          (fun i => ⟨(hcomm i).1, (hcomm i).2.1⟩) κ
      exact PercolationLooptrees.DartMap.classify_eq_of_isIsoTo hiso
    have hS : ∀ i, g i ∈ (DartMap.ofRawMap (chosenRaw M) fun _ : Fin (2 * m) => ()).ballDarts r := by
      intro i
      have hi : g i ∈ Set.range g := Set.mem_range_self i
      rw [hrange] at hi
      exact hi
    have hgc : ∀ i j, (chosenRaw M').rotation.vertex.SameCycle i j ↔
        (chosenRaw M).rotation.vertex.SameCycle (g i) (g j) :=
      sameCycle_iff_of_firstReturn hg hS fun i => (hcomm i).2.1
    rcases B with ⟨Bs, β⟩
    by_cases hs : Bs = some ⟨k, M'⟩
    · subst hs
      have hr : (⟨some ⟨k, M'⟩, u⟩ : BallType Unit) =
          (⟨some ⟨k, M'⟩, β⟩ : BallType Colour).forget := rfl
      rw [ite_eq_left hr]
      have hl : ∀ κ : Fin (2 * m) → Colour,
          (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).truncate r = ⟨some ⟨k, M'⟩, β⟩ ↔ κ ∘ g = β := by
        intro κ
        rw [htr κ]
        constructor
        · intro h
          exact eq_of_heq (BallType.mk.inj h).2
        · intro h
          rw [h]
      calc ∑' κ : Fin (2 * m) → Colour,
            (if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).truncate r = ⟨some ⟨k, M'⟩, β⟩ then
              colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0)
          = ∑ κ : Fin (2 * m) → Colour, (if @Eq (Fin (2 * k) → Colour) (κ ∘ g) β then
              (if IsCycleConst (chosenRaw M).rotation.vertex κ then
                ∏ d ∈ cycleMins (chosenRaw M).rotation.vertex, colourProb a (κ d) else 0)
              else 0) := by
            rw [tsum_fintype]
            refine Finset.sum_congr rfl fun κ _ => ?_
            rw [colourWeight_some]
            by_cases h : @Eq (Fin (2 * k) → Colour) (κ ∘ g) β
            · rw [ite_eq_left ((hl κ).mpr h), ite_eq_left h]
            · rw [ite_eq_right (mt (hl κ).mp h), ite_eq_right h]
        _ = if IsCycleConst (chosenRaw M').rotation.vertex β then
              ∏ i ∈ cycleMins (chosenRaw M').rotation.vertex, colourProb a (β i) else 0 := by
            rw [← sum_cycleConst_weight _ _ g hgc (colourProb a) hp β]
            exact Finset.sum_congr rfl fun κ _ => ite_inst_congr _ _ _ _
        _ = colourWeight a ⟨some ⟨k, M'⟩, β⟩ := (colourWeight_some a M' β).symm
    · have hl : ∀ κ : Fin (2 * m) → Colour,
          ¬ (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).truncate r = ⟨Bs, β⟩ := by
        intro κ h
        rw [htr κ] at h
        exact hs (congrArg BallType.shape h).symm
      have hr : ¬ (⟨some ⟨k, M'⟩, u⟩ : BallType Unit) = (⟨Bs, β⟩ : BallType Colour).forget := by
        intro h
        exact hs (congrArg BallType.shape h).symm
      rw [ite_eq_right hr]
      exact ENNReal.tsum_eq_zero.mpr fun κ => ite_eq_right (hl κ)

theorem colourWeight_ne_zero_of_isVertexColouring {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {B : BallType Colour} (hB : B.IsVertexColouring) : colourWeight a B ≠ 0 := by
  rcases B with ⟨_ | ⟨k, M'⟩, β⟩
  · rw [colourWeight_none]
    exact one_ne_zero
  · have hB' : (DartMap.ofRawMap (chosenRaw M') β).IsVertexColouring := hB
    simp only [colourWeight]
    rw [ite_eq_left hB']
    exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ha0).ne')
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha1)).ne')

theorem isVertexColouring_of_colourWeight_ne_zero {a : ℝ} {b : BallType Colour}
    (h : colourWeight a b ≠ 0) : b.IsVertexColouring := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · trivial
  · by_contra hv
    have hv' : ¬ (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring := hv
    apply h
    simp only [colourWeight]
    exact ite_eq_right hv'

end Maps

end Proofs.Colouring

open scoped Classical in
/-- **PC-1 (colour marginal of a truncation).** Summing the colour weights of the colourings of a
finite map `T` whose truncation at radius `r` is `B` gives the colour weight of `B` if the
uncoloured truncation of `T` is the shape of `B`, and `0` otherwise. -/
theorem sum_colourWeight_truncate {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (T : ExposureBoundaryMap)
    (r : ℕ) (B : BallType Colour) :
    ∑' κ : Decoration Colour T,
        (if (⟨T, κ⟩ : BallType Colour).truncate r = B then colourWeight a ⟨T, κ⟩ else 0) =
      if (ballOf T).truncate r = B.forget then colourWeight a B else 0 := by
  rcases T with _ | ⟨m, M⟩
  · exact Proofs.Colouring.sum_none a r B
  · exact Proofs.Colouring.sum_some ha0 ha1 M r B

/-- **PC-5 (colour lift).** A vertex colouring of the truncation of a finite map lifts to a vertex
colouring of the map with that truncation. -/
theorem exists_coloured_lift (T : ExposureBoundaryMap) (r : ℕ) (B : BallType Colour)
    (hB : B.IsVertexColouring) (h : (ballOf T).truncate r = B.forget) :
    ∃ κ : Decoration Colour T, (⟨T, κ⟩ : BallType Colour).IsVertexColouring ∧
      (⟨T, κ⟩ : BallType Colour).truncate r = B := by
  classical
  have hsum := sum_colourWeight_truncate (a := 1 / 2) (by norm_num) (by norm_num) T r B
  rw [ite_eq_left h] at hsum
  have hpos : colourWeight (1 / 2) B ≠ 0 :=
    Proofs.Colouring.colourWeight_ne_zero_of_isVertexColouring (by norm_num) (by norm_num) hB
  rw [← hsum] at hpos
  obtain ⟨κ, hκ⟩ : ∃ κ : Decoration Colour T,
      (if (⟨T, κ⟩ : BallType Colour).truncate r = B then
        colourWeight (1 / 2) ⟨T, κ⟩ else 0) ≠ 0 := by
    by_contra hcon
    exact hpos (ENNReal.tsum_eq_zero.mpr fun κ =>
      Classical.byContradiction fun hne => hcon ⟨κ, hne⟩)
  by_cases ht : (⟨T, κ⟩ : BallType Colour).truncate r = B
  · rw [ite_eq_left ht] at hκ
    exact ⟨κ, Proofs.Colouring.isVertexColouring_of_colourWeight_ne_zero hκ, ht⟩
  · exact absurd (ite_eq_right ht) hκ

end PercolationLooptrees
