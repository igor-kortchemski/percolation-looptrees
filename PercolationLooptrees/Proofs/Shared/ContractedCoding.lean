module

public import BGW.Looptrees.LoopCodingGH
public import BGW.Looptrees.Contracted
public import BGW.Spine.Trunk
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# Heights and coding in the contracted discrete looptree

The quotient identifies the two ends `0` and `k` of the linear chain of cycle positions at a
vertex of degree `k`.  The corresponding sum of cycle potentials descends to the contracted
graph and computes its distance exactly.
-/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.Looptrees BGW.Spine
open scoped BigOperators Classical

namespace PercolationLooptrees.Proofs.ContractedCoding

private def qCycleDist (k a b : ℕ) : ℕ := cycleDist k (a % k) (b % k)

private theorem qCycleDist_comm (k a b : ℕ) : qCycleDist k a b = qCycleDist k b a := by
  simp only [qCycleDist, cycleDist_comm]

private theorem qCycleDist_self (k a : ℕ) : qCycleDist k a a = 0 := by
  simp [qCycleDist, cycleDist_self]

private theorem qCycleDist_triangle {k a b c : ℕ} :
    qCycleDist k a c ≤ qCycleDist k a b + qCycleDist k b c := by
  by_cases hk : k = 0
  · simp [qCycleDist, hk, cycleDist]
  · exact cycleDist_triangle
      ⟨a % k, Nat.mod_lt _ (Nat.zero_lt_of_ne_zero hk)⟩
      ⟨b % k, Nat.mod_lt _ (Nat.zero_lt_of_ne_zero hk)⟩
      ⟨c % k, Nat.mod_lt _ (Nat.zero_lt_of_ne_zero hk)⟩

private theorem qCycleDist_le_cycleDist {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    qCycleDist k a b ≤ cycleDist (k + 1) a b := by
  by_cases hak : a = k
  · subst a
    by_cases hbk : b = k
    · subst b
      simp [qCycleDist, cycleDist]
    · have hb' : b < k := by omega
      rw [qCycleDist, Nat.mod_self, Nat.mod_eq_of_lt hb']
      simp only [cycleDist, Nat.dist]
      omega
  · have ha' : a < k := by omega
    by_cases hbk : b = k
    · subst b
      rw [qCycleDist, Nat.mod_self, Nat.mod_eq_of_lt ha']
      simp only [cycleDist, Nat.dist]
      omega
    · have hb' : b < k := by omega
      rw [qCycleDist, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
      simp only [cycleDist, Nat.dist]
      omega

private theorem qCycleDist_from_zero_last (k : ℕ) : qCycleDist k 0 k = 0 := by
  simp [qCycleDist, cycleDist]

private theorem qCycleDist_eq_raw {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    qCycleDist k a b = min (Nat.dist a b) (k - Nat.dist a b) := by
  by_cases hak : a = k
  · subst a
    by_cases hbk : b = k
    · subst b
      simp [qCycleDist, cycleDist]
    · have hb' : b < k := by omega
      rw [qCycleDist, Nat.mod_self, Nat.mod_eq_of_lt hb']
      simp only [cycleDist, Nat.dist]
      omega
  · have ha' : a < k := by omega
    by_cases hbk : b = k
    · subst b
      rw [qCycleDist, Nat.mod_self, Nat.mod_eq_of_lt ha']
      simp only [cycleDist, Nat.dist]
      omega
    · have hb' : b < k := by omega
      rw [qCycleDist, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
      simp only [cycleDist, Nat.dist]

private theorem position_nil_nil : cyclePosition [] [] = 0 := by
  simp [cyclePosition]

@[simp] private theorem position_nil_cons (a : ℕ) (u : List ℕ) :
    cyclePosition [] (a :: u) = a + 1 := by
  simp [cyclePosition]

@[simp] private theorem position_cons_nil (a : ℕ) (w : List ℕ) :
    cyclePosition (a :: w) [] = 0 := by
  simp [cyclePosition]

@[simp] private theorem position_cons_cons (a b : ℕ) (w u : List ℕ) :
    cyclePosition (a :: w) (b :: u) = if a = b then cyclePosition w u else 0 := by
  by_cases h : a = b
  · subst b
    simp [cyclePosition, List.cons_prefix_cons]
  · simp [cyclePosition, List.cons_prefix_cons, h]

@[simp] private theorem position_self (w : List ℕ) : cyclePosition w w = 0 := by
  induction w with
  | nil => exact position_nil_nil
  | cons a w ih => simp [ih]

private theorem position_child (p : List ℕ) (a : ℕ) :
    cyclePosition p (p ++ [a]) = a + 1 := by
  induction p with
  | nil => simp
  | cons b p ih => simp [ih]

private theorem position_child_off (w p : List ℕ) (a : ℕ) (h : w ≠ p) :
    cyclePosition w (p ++ [a]) = cyclePosition w p := by
  induction p generalizing w with
  | nil =>
    cases w with
    | nil => exact False.elim (h rfl)
    | cons b w => cases w <;> simp
  | cons b p ih =>
    cases w with
    | nil => simp
    | cons c w =>
      by_cases hc : c = b
      · subst c
        simp only [List.cons_append, position_cons_cons, ↓reduceIte]
        exact ih w (by intro hw; exact h (congrArg (List.cons b) hw))
      · simp [hc]

private theorem child_lt {τ : PlaneTree} {p : List ℕ} {a : ℕ}
    (h : τ.IsVertex (p ++ [a])) : a < childCount τ p := by
  obtain ⟨t, ht⟩ := h.prefix
  have ha := (isVertex_append_singleton_iff ht a).mp h
  simpa [childCount, ht] using ha

private theorem child_present {τ : PlaneTree} (w : τ.Vertex) {a : ℕ}
    (ha : a < childCount τ w.1) : τ.IsVertex (w.1 ++ [a]) := by
  obtain ⟨t, ht⟩ := w.2
  apply (isVertex_append_singleton_iff ht a).mpr
  simpa [childCount, ht] using ha

private theorem edge_locality_rel (τ : PlaneTree) (x y : LoopPrimePoint τ)
    (h : (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1])) :
    ∃ p : τ.Vertex,
      (∀ w : List ℕ, w ≠ p.1 → cyclePosition w x.val.1 = cyclePosition w y.val.1) ∧
      cycleDist (childCount τ p.1 + 1) (cyclePosition p.1 x.val.1)
        (cyclePosition p.1 y.val.1) ≤ 1 := by
  rcases h with ⟨p, a, hx, hy⟩ | hy | ⟨hk, hy⟩
  · have hp : τ.IsVertex p := (hx ▸ x.val.2).prefix
    refine ⟨⟨p, hp⟩, ?_, ?_⟩
    · intro w hw
      rw [hx, hy, position_child_off w p a hw, position_child_off w p (a + 1) hw]
    · rw [hx, hy, position_child, position_child]
      simp only [cycleDist, Nat.dist]
      omega
  · refine ⟨x.val, ?_, ?_⟩
    · intro w hw
      rw [hy, position_child_off w x.val.1 0 hw]
    · rw [hy, position_self, position_child]
      simp [cycleDist, Nat.dist]
  · refine ⟨x.val, ?_, ?_⟩
    · intro w hw
      rw [hy, position_child_off w x.val.1 (childCount τ x.val.1 - 1) hw]
    · rw [hy, position_self, position_child]
      have hlast : childCount τ x.val.1 - 1 + 1 = childCount τ x.val.1 := by omega
      rw [hlast]
      simp only [cycleDist, Nat.dist]
      omega

private theorem edge_locality (τ : PlaneTree) (x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) :
    ∃ p : τ.Vertex,
      (∀ w : List ℕ, w ≠ p.1 → cyclePosition w x.val.1 = cyclePosition w y.val.1) ∧
      cycleDist (childCount τ p.1 + 1) (cyclePosition p.1 x.val.1)
        (cyclePosition p.1 y.val.1) ≤ 1 := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact edge_locality_rel τ x y h
  · obtain ⟨p, hp, hd⟩ := edge_locality_rel τ y x h
    exact ⟨p, fun w hw => (hp w hw).symm, by rwa [cycleDist_comm]⟩

/-- The quotient-cycle potential, before descent to last-child classes. -/
private noncomputable def potential (τ : PlaneTree) (u x : LoopPrimePoint τ) : ℕ :=
  ∑ w : τ.Vertex, qCycleDist (childCount τ w.1)
    (cyclePosition w.1 u.val.1) (cyclePosition w.1 x.val.1)

@[simp] private theorem potential_self (τ : PlaneTree) (u : LoopPrimePoint τ) :
    potential τ u u = 0 := by
  simp [potential, qCycleDist_self]

private theorem potential_comm (τ : PlaneTree) (u x : LoopPrimePoint τ) :
    potential τ u x = potential τ x u := by
  unfold potential
  apply Finset.sum_congr rfl
  intro w _
  exact qCycleDist_comm _ _ _

private theorem potential_edge_le (τ : PlaneTree) (u x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) : potential τ u x ≤ potential τ u y + 1 := by
  classical
  obtain ⟨p, hp, hd⟩ := edge_locality τ x y h
  let f := fun (z : LoopPrimePoint τ) (w : τ.Vertex) =>
    qCycleDist (childCount τ w.1) (cyclePosition w.1 u.val.1) (cyclePosition w.1 z.val.1)
  have he : ∑ w ∈ Finset.univ.erase p, f x w = ∑ w ∈ Finset.univ.erase p, f y w := by
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w.1 ≠ p.1 := by
      intro heq
      exact (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
    simp only [f, hp w.1 hw']
  have ht : f x p ≤ f y p + 1 := by
    have htriangle := qCycleDist_triangle
      (k := childCount τ p.1) (a := cyclePosition p.1 u.val.1)
      (b := cyclePosition p.1 y.val.1) (c := cyclePosition p.1 x.val.1)
    have hd' : cycleDist (childCount τ p.1 + 1) (cyclePosition p.1 y.val.1)
        (cyclePosition p.1 x.val.1) ≤ 1 := by rwa [cycleDist_comm]
    have hle : qCycleDist (childCount τ p.1) (cyclePosition p.1 y.val.1)
        (cyclePosition p.1 x.val.1) ≤ 1 :=
      (qCycleDist_le_cycleDist (k := childCount τ p.1)
        (by have := cyclePosition_lt_childCount_add_one p.1 y.val.2; omega)
        (by have := cyclePosition_lt_childCount_add_one p.1 x.val.2; omega)).trans hd'
    simpa only [f] using htriangle.trans (Nat.add_le_add_left hle _)
  have hx := Finset.sum_erase_add Finset.univ (f x) (Finset.mem_univ p)
  have hy := Finset.sum_erase_add Finset.univ (f y) (Finset.mem_univ p)
  change (∑ w, f x w) ≤ (∑ w, f y w) + 1
  omega

private theorem potential_edge_abs (τ : PlaneTree) (u x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) :
    |(potential τ u x : ℝ) - (potential τ u y : ℝ)| ≤ 1 := by
  have hxy : (potential τ u x : ℝ) ≤ (potential τ u y : ℝ) + 1 := by
    exact_mod_cast potential_edge_le τ u x y h
  have hyx : (potential τ u y : ℝ) ≤ (potential τ u x : ℝ) + 1 := by
    exact_mod_cast potential_edge_le τ u y x h.symm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem potential_eq_of_lastChildRel {τ : PlaneTree} (u x y : LoopPrimePoint τ)
    (h : BGW.Looptrees.lastChildRel τ x y) : potential τ u x = potential τ u y := by
  classical
  let f := fun (z : LoopPrimePoint τ) (w : τ.Vertex) =>
    qCycleDist (childCount τ w.1) (cyclePosition w.1 u.val.1) (cyclePosition w.1 z.val.1)
  have he : ∑ w ∈ Finset.univ.erase x.val, f x w = ∑ w ∈ Finset.univ.erase x.val, f y w := by
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w.1 ≠ x.val.1 := by
      intro heq
      exact (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
    simp only [f, h.2, position_child_off w.1 x.val.1 (childCount τ x.val.1 - 1) hw']
  have ht : f x x.val = f y x.val := by
    dsimp only [f]
    rw [h.2, position_self, position_child]
    have hk := h.1
    have hlast : childCount τ x.val.1 - 1 + 1 = childCount τ x.val.1 := by omega
    rw [hlast]
    simp only [qCycleDist, Nat.zero_mod, Nat.mod_self]
  have hx := Finset.sum_erase_add Finset.univ (f x) (Finset.mem_univ x.val)
  have hy := Finset.sum_erase_add Finset.univ (f y) (Finset.mem_univ x.val)
  change (∑ w, f x w) = ∑ w, f y w
  rw [← hx, ← hy, he, ht]

private theorem potential_eq_of_eqvGen {τ : PlaneTree} (u x y : LoopPrimePoint τ)
    (h : Relation.EqvGen (lastChildRel τ) x y) : potential τ u x = potential τ u y := by
  induction h with
  | rel x y h => exact potential_eq_of_lastChildRel u x y h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ihx ihy => exact ihx.trans ihy

private theorem potential_eq_of_toContracted_eq {τ : PlaneTree} (u x y : LoopPrimePoint τ)
    (h : toContracted τ x = toContracted τ y) : potential τ u x = potential τ u y :=
  potential_eq_of_eqvGen u x y ((toContracted_eq_iff τ x y).mp h)

/-- The potential descended to both contracted arguments. -/
private noncomputable def qPotential (τ : PlaneTree) :
    ContractedLoopPoint τ → ContractedLoopPoint τ → ℕ :=
  Quotient.lift₂ (potential τ) (by
    intro u₁ x₁ u₂ x₂ hu hx
    calc
      potential τ u₁ x₁ = potential τ u₁ x₂ :=
        potential_eq_of_eqvGen u₁ x₁ x₂ hx
      _ = potential τ x₂ u₁ := potential_comm τ u₁ x₂
      _ = potential τ x₂ u₂ := potential_eq_of_eqvGen x₂ u₁ u₂ hu
      _ = potential τ u₂ x₂ := potential_comm τ x₂ u₂)

@[simp] private theorem qPotential_toContracted (τ : PlaneTree) (u x : LoopPrimePoint τ) :
    qPotential τ (toContracted τ u) (toContracted τ x) = potential τ u x := rfl

@[simp] private theorem qPotential_self (τ : PlaneTree) (u : ContractedLoopPoint τ) :
    qPotential τ u u = 0 := by
  obtain ⟨u, rfl⟩ := toContracted_surjective τ u
  simp only [qPotential_toContracted, potential_self]

private theorem qPotential_edge_abs (τ : PlaneTree) (u : LoopPrimePoint τ)
    (x y : ContractedLoopPoint τ) (h : (contractedGraph τ).Adj x y) :
    |(qPotential τ (toContracted τ u) x : ℝ) -
      (qPotential τ (toContracted τ u) y : ℝ)| ≤ 1 := by
  obtain ⟨_, a, b, hab, rfl, rfl⟩ := (contractedGraph_adj_iff τ x y).mp h
  exact potential_edge_abs τ u a b hab

private theorem potential_le_dist (τ : PlaneTree) (u v : LoopPrimePoint τ) :
    potential τ u v ≤ (contractedGraph τ).dist (toContracted τ u) (toContracted τ v) := by
  have h := SimpleGraph.Reachable.abs_sub_le_dist
    (f := fun x : ContractedLoopPoint τ => (qPotential τ (toContracted τ u) x : ℝ))
    (qPotential_edge_abs τ u) ((contractedGraph_connected τ).preconnected
      (toContracted τ u) (toContracted τ v))
  have h' : (potential τ u v : ℝ) ≤
      ((contractedGraph τ).dist (toContracted τ u) (toContracted τ v) : ℝ) := by
    simpa only [qPotential_toContracted, potential_self, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ (potential τ u v : ℝ) from Nat.cast_nonneg _)] using h
  exact_mod_cast h'


private theorem vertexCyclePoint_zero (τ : PlaneTree) (w : τ.Vertex) :
    vertexCyclePoint τ w ⟨0, by omega⟩ = ⟨w⟩ := by
  apply LoopPrimePoint.ext
  apply Subtype.ext
  simp [cycleVertex]

private theorem vertexCyclePoint_last (τ : PlaneTree) (w : τ.Vertex)
    (hk : 0 < childCount τ w.1) :
    vertexCyclePoint τ w ⟨childCount τ w.1, by omega⟩ =
      ⟨⟨w.1 ++ [childCount τ w.1 - 1], child_present w (by omega)⟩⟩ := by
  apply LoopPrimePoint.ext
  apply Subtype.ext
  simp [cycleVertex, Nat.ne_of_gt hk]

private theorem toContracted_cycle_zero_eq_last (τ : PlaneTree) (w : τ.Vertex) :
    toContracted τ (vertexCyclePoint τ w ⟨0, by omega⟩) =
      toContracted τ (vertexCyclePoint τ w ⟨childCount τ w.1, by omega⟩) := by
  by_cases hk : childCount τ w.1 = 0
  · have he : (⟨0, by omega⟩ : Fin (childCount τ w.1 + 1)) =
        ⟨childCount τ w.1, by omega⟩ := Fin.ext (by simp [hk])
    rw [he]
  · rw [vertexCyclePoint_zero, vertexCyclePoint_last τ w (Nat.zero_lt_of_ne_zero hk)]
    exact (toContracted_eq_iff _ _ _).mpr (.rel _ _ ⟨Nat.zero_lt_of_ne_zero hk, rfl⟩)

private theorem dist_cyclePoint_line (τ : PlaneTree) (w : τ.Vertex)
    (a b : Fin (childCount τ w.1 + 1)) :
    (contractedGraph τ).dist (toContracted τ (vertexCyclePoint τ w a))
      (toContracted τ (vertexCyclePoint τ w b)) ≤ Nat.dist a.1 b.1 := by
  have hreal : dist (toContracted τ (vertexCyclePoint τ w a))
      (toContracted τ (vertexCyclePoint τ w b)) ≤ (cycleDist (childCount τ w.1 + 1) a b : ℝ) := by
    calc
      _ ≤ dist (vertexCyclePoint τ w a) (vertexCyclePoint τ w b) :=
        dist_toContracted_le _ _ _
      _ = _ := dist_vertexCyclePoint τ w a b
  rw [dist_contracted_eq] at hreal
  have hc : (contractedGraph τ).dist (toContracted τ (vertexCyclePoint τ w a))
      (toContracted τ (vertexCyclePoint τ w b)) ≤ cycleDist (childCount τ w.1 + 1) a b := by
    exact_mod_cast hreal
  exact hc.trans (min_le_left _ _)

private theorem dist_cyclePoint_wrap (τ : PlaneTree) (w : τ.Vertex)
    (a b : Fin (childCount τ w.1 + 1)) :
    (contractedGraph τ).dist (toContracted τ (vertexCyclePoint τ w a))
      (toContracted τ (vertexCyclePoint τ w b)) ≤ childCount τ w.1 - Nat.dist a.1 b.1 := by
  let z : Fin (childCount τ w.1 + 1) := ⟨0, by omega⟩
  let l : Fin (childCount τ w.1 + 1) := ⟨childCount τ w.1, by omega⟩
  have hzl : toContracted τ (vertexCyclePoint τ w z) =
      toContracted τ (vertexCyclePoint τ w l) := toContracted_cycle_zero_eq_last τ w
  rcases le_total a.1 b.1 with hab | hba
  · have ht := (contractedGraph_connected τ).dist_triangle (u := toContracted τ (vertexCyclePoint τ w a))
      (v := toContracted τ (vertexCyclePoint τ w z))
      (w := toContracted τ (vertexCyclePoint τ w b))
    have ha := dist_cyclePoint_line τ w a z
    have hb := dist_cyclePoint_line τ w l b
    have hzlb : (contractedGraph τ).dist (toContracted τ (vertexCyclePoint τ w z))
        (toContracted τ (vertexCyclePoint τ w b)) =
        (contractedGraph τ).dist (toContracted τ (vertexCyclePoint τ w l))
          (toContracted τ (vertexCyclePoint τ w b)) := congrArg (fun x =>
        (contractedGraph τ).dist x (toContracted τ (vertexCyclePoint τ w b))) hzl
    rw [hzlb] at ht
    dsimp only [z, l] at ht ha hb
    simp only [Nat.dist] at ha hb ⊢
    omega
  · have ht := (contractedGraph_connected τ).dist_triangle (u := toContracted τ (vertexCyclePoint τ w a))
      (v := toContracted τ (vertexCyclePoint τ w l))
      (w := toContracted τ (vertexCyclePoint τ w b))
    have ha := dist_cyclePoint_line τ w a l
    have hb := dist_cyclePoint_line τ w z b
    have hlb : (contractedGraph τ).dist (toContracted τ (vertexCyclePoint τ w l))
        (toContracted τ (vertexCyclePoint τ w b)) =
        (contractedGraph τ).dist (toContracted τ (vertexCyclePoint τ w z))
          (toContracted τ (vertexCyclePoint τ w b)) := congrArg (fun x =>
        (contractedGraph τ).dist x (toContracted τ (vertexCyclePoint τ w b))) hzl.symm
    rw [hlb] at ht
    dsimp only [z, l] at ht ha hb
    simp only [Nat.dist] at ha hb ⊢
    omega

/-- The quotient of a vertex's cycle by its closing edge is isometrically embedded. -/
private theorem dist_cyclePoint_le (τ : PlaneTree) (w : τ.Vertex)
    (a b : Fin (childCount τ w.1 + 1)) :
    (contractedGraph τ).dist (toContracted τ (vertexCyclePoint τ w a))
      (toContracted τ (vertexCyclePoint τ w b)) ≤
        qCycleDist (childCount τ w.1) a.1 b.1 := by
  rw [qCycleDist_eq_raw (k := childCount τ w.1) (a := a.1) (b := b.1)
    (by have := a.isLt; omega) (by have := b.isLt; omega)]
  exact le_min (dist_cyclePoint_line τ w a b) (dist_cyclePoint_wrap τ w a b)


/-- Cost of an ancestral arm, including its initial cycle. -/
private noncomputable def armCost (τ : PlaneTree) (w x : List ℕ) : ℕ :=
  ∑ p : τ.Vertex, if w <+: p.1 then
    qCycleDist (childCount τ p.1) 0 (cyclePosition p.1 x) else 0

@[simp] private theorem position_append_cons (w : List ℕ) (a : ℕ) (s : List ℕ) :
    cyclePosition w (w ++ a :: s) = a + 1 := by
  induction w with
  | nil => simp
  | cons b w ih => simp [ih]

private theorem armCost_step (τ : PlaneTree) (w : τ.Vertex) (a : ℕ) (x : List ℕ)
    (hc : w.1 ++ [a] <+: x) :
    armCost τ w.1 x = qCycleDist (childCount τ w.1) 0 (a + 1) +
      armCost τ (w.1 ++ [a]) x := by
  classical
  let c := w.1 ++ [a]
  let f := fun p : τ.Vertex => qCycleDist (childCount τ p.1) 0 (cyclePosition p.1 x)
  have hcw : ¬ c <+: w.1 := by
    intro h
    have hl := h.length_le
    simp only [c, List.length_append, List.length_singleton] at hl
    omega
  have hterm (p : τ.Vertex) :
      (if w.1 <+: p.1 then f p else 0) =
        (if p = w then f w else 0) + (if c <+: p.1 then f p else 0) := by
    by_cases hp : p = w
    · subst p; simp [hcw]
    by_cases hcp : c <+: p.1
    · have hwp : w.1 <+: p.1 := (List.prefix_append w.1 [a]).trans hcp
      simp [hp, hcp, hwp]
    by_cases hwp : w.1 <+: p.1
    · have hpx : ¬ p.1 <+: x := by
        intro hpx
        have hlen : w.1.length < p.1.length := by
          have hl := hwp.length_le
          by_contra hn
          exact hp (Subtype.ext (hwp.eq_of_length (by omega)).symm)
        apply hcp
        exact List.prefix_of_prefix_length_le hc hpx (by simpa [c] using hlen)
      have hf : f p = 0 := by simp [f, cyclePosition, hpx, qCycleDist_self]
      simp [hp, hcp, hwp, hf]
    · simp [hp, hcp, hwp]
  have hfw : f w = qCycleDist (childCount τ w.1) 0 (a + 1) := by
    obtain ⟨s, hs⟩ := hc
    dsimp only [f]
    rw [← hs]
    simp [List.append_assoc]
  unfold armCost
  change (∑ p, if w.1 <+: p.1 then f p else 0) =
    qCycleDist (childCount τ w.1) 0 (a + 1) + ∑ p, if c <+: p.1 then f p else 0
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp [hfw]

private theorem vertexCyclePoint_child (τ : PlaneTree) (w : τ.Vertex) (a : ℕ)
    (ha : a < childCount τ w.1) :
    vertexCyclePoint τ w ⟨a + 1, by omega⟩ = ⟨⟨w.1 ++ [a], child_present w ha⟩⟩ := by
  apply LoopPrimePoint.ext
  apply Subtype.ext
  simp [cycleVertex]

private theorem dist_parent_child_le (τ : PlaneTree) (w : τ.Vertex) (a : ℕ)
    (ha : a < childCount τ w.1) :
    (contractedGraph τ).dist (toContracted τ ⟨w⟩)
      (toContracted τ ⟨⟨w.1 ++ [a], child_present w ha⟩⟩) ≤
        qCycleDist (childCount τ w.1) 0 (a + 1) := by
  have h := dist_cyclePoint_le τ w ⟨0, by omega⟩ ⟨a + 1, by omega⟩
  simpa only [vertexCyclePoint_zero, vertexCyclePoint_child τ w a ha, Nat.zero_mod] using h

private theorem arm_bound_aux (τ : PlaneTree) (s : List ℕ) (w : τ.Vertex)
    (hx : τ.IsVertex (w.1 ++ s)) :
    (contractedGraph τ).dist (toContracted τ ⟨w⟩)
      (toContracted τ ⟨⟨w.1 ++ s, hx⟩⟩) ≤ armCost τ w.1 (w.1 ++ s) := by
  induction s generalizing w with
  | nil =>
    have he : (LoopPrimePoint.mk ⟨w.1 ++ [], hx⟩) = ⟨w⟩ := by
      apply LoopPrimePoint.ext; apply Subtype.ext; simp
    rw [he, SimpleGraph.dist_self]
    exact Nat.zero_le _
  | cons a s ih =>
    have hx' : τ.IsVertex ((w.1 ++ [a]) ++ s) := by
      simpa only [List.append_assoc, List.singleton_append] using hx
    have hc : τ.IsVertex (w.1 ++ [a]) := hx'.prefix
    let c : τ.Vertex := ⟨w.1 ++ [a], hc⟩
    have ha : a < childCount τ w.1 := child_lt hc
    have ht := (contractedGraph_connected τ).dist_triangle
      (u := toContracted τ (⟨w⟩ : LoopPrimePoint τ)) (v := toContracted τ ⟨c⟩)
      (w := toContracted τ ⟨⟨w.1 ++ a :: s, hx⟩⟩)
    have hi := ih c hx'
    have hd := dist_parent_child_le τ w a ha
    have hs : w.1 ++ [a] <+: w.1 ++ a :: s := ⟨s, by simp⟩
    rw [armCost_step τ w a _ hs]
    have haddr : c.1 ++ s = w.1 ++ a :: s := by simp [c]
    have hpoint : (LoopPrimePoint.mk ⟨c.1 ++ s, hx'⟩) = ⟨⟨w.1 ++ a :: s, hx⟩⟩ := by
      apply LoopPrimePoint.ext; exact Subtype.ext haddr
    rw [hpoint, haddr] at hi
    exact le_trans ht (Nat.add_le_add hd hi)

private theorem arm_bound (τ : PlaneTree) (w x : τ.Vertex) (h : w.1 <+: x.1) :
    (contractedGraph τ).dist (toContracted τ ⟨w⟩) (toContracted τ ⟨x⟩) ≤
      armCost τ w.1 x.1 := by
  obtain ⟨s, hs⟩ := h
  have hx : τ.IsVertex (w.1 ++ s) := hs.symm ▸ x.2
  have hb := arm_bound_aux τ s w hx
  have he : (LoopPrimePoint.mk ⟨w.1 ++ s, hx⟩) = ⟨x⟩ := by
    apply LoopPrimePoint.ext; exact Subtype.ext hs
  rwa [he, hs] at hb

private theorem attachment_prefix (τ : PlaneTree) (w x : τ.Vertex) (h : w.1 <+: x.1) :
    (cycleAttachment τ w ⟨x⟩).val.1 <+: x.1 := by
  change cycleVertex w.1 (cyclePosition w.1 x.1) <+: x.1
  obtain ⟨s, hs⟩ := h
  rw [← hs]
  cases s with
  | nil => simp [cycleVertex]
  | cons a s =>
    simp only [position_append_cons, cycleVertex, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨s, by simp⟩

private def commonAncestor (τ : PlaneTree) (u v : LoopPrimePoint τ) : τ.Vertex :=
  ⟨lca u.val.1 v.val.1, isVertex_lca u.val.2 v.val.2⟩

private theorem position_strict_prefix {p a x : List ℕ}
    (hpa : p <+: a) (hne : p ≠ a) (hax : a <+: x) :
    cyclePosition p x = cyclePosition p a := by
  obtain ⟨s, rfl⟩ := hax
  induction a generalizing p with
  | nil =>
    have := List.prefix_nil.mp hpa
    exact False.elim (hne this)
  | cons b a ih =>
    cases p with
    | nil => simp
    | cons c p =>
      obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.mp hpa
      simp only [List.cons_append, position_cons_cons, ↓reduceIte]
      exact ih hp (by intro h; exact hne (congrArg (List.cons c) h))

private theorem prefix_cycleVertex (a : List ℕ) (r : ℕ) : a <+: cycleVertex a r := by
  unfold cycleVertex
  split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

private theorem cycleVertex_length_le (a : List ℕ) (r : ℕ) :
    (cycleVertex a r).length ≤ a.length + 1 := by
  unfold cycleVertex
  split <;> simp

private theorem position_attachment_prefix {a u : List ℕ} (hau : a <+: u) :
    cycleVertex a (cyclePosition a u) <+: u := by
  obtain ⟨s, rfl⟩ := hau
  cases s with
  | nil => simp [cycleVertex]
  | cons b s =>
    simp only [position_append_cons, cycleVertex, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨s, by simp⟩

private theorem attachment_term (m : ℕ) {a u p : List ℕ} (hau : a <+: u) :
    (if cycleVertex a (cyclePosition a u) <+: p then
      qCycleDist m 0 (cyclePosition p u) else 0) =
    if a <+: p ∧ a ≠ p then qCycleDist m 0 (cyclePosition p u) else 0 := by
  by_cases hpu : p <+: u
  · by_cases hap : a <+: p ∧ a ≠ p
    · have hlen : a.length + 1 ≤ p.length := by
        have := hap.1.length_le
        by_contra hn
        exact hap.2 (hap.1.eq_of_length (by omega))
      have hc := List.prefix_of_prefix_length_le (position_attachment_prefix hau) hpu
        ((cycleVertex_length_le a _).trans hlen)
      simp [hap, hc]
    · by_cases hc : cycleVertex a (cyclePosition a u) <+: p
      · have hap' : a <+: p := (prefix_cycleVertex _ _).trans hc
        have he : a = p := by tauto
        subst p
        have hz : cyclePosition a u = 0 := by
          by_contra hn
          have hl := hc.length_le
          simp only [cycleVertex, ite_eq_right hn, List.length_append, List.length_singleton] at hl
          omega
        simp [hz, qCycleDist_self]
      · simp [hap, hc]
  · simp [cyclePosition, hpu, qCycleDist_self]

private theorem lca_term (τ : PlaneTree) (u v : LoopPrimePoint τ) (p : τ.Vertex) :
    let a := commonAncestor τ u v
    qCycleDist (childCount τ p.1) (cyclePosition p.1 u.val.1)
        (cyclePosition p.1 v.val.1) =
      (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
        qCycleDist (childCount τ p.1) 0 (cyclePosition p.1 u.val.1) else 0) +
      (if p = a then
        qCycleDist (childCount τ a.1) (cyclePosition a.1 u.val.1)
          (cyclePosition a.1 v.val.1) else 0) +
      (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
        qCycleDist (childCount τ p.1) 0 (cyclePosition p.1 v.val.1) else 0) := by
  let a := commonAncestor τ u v
  change qCycleDist (childCount τ p.1) (cyclePosition p.1 u.val.1)
      (cyclePosition p.1 v.val.1) =
    (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
      qCycleDist (childCount τ p.1) 0 (cyclePosition p.1 u.val.1) else 0) +
    (if p = a then
      qCycleDist (childCount τ a.1) (cyclePosition a.1 u.val.1)
        (cyclePosition a.1 v.val.1) else 0) +
    (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
      qCycleDist (childCount τ p.1) 0 (cyclePosition p.1 v.val.1) else 0)
  have hau : a.1 <+: u.val.1 := lca_prefix_left _ _
  have hav : a.1 <+: v.val.1 := lca_prefix_right _ _
  by_cases hpa : p = a
  · subst p
    simp [a]
  have hne : p.1 ≠ a.1 := by intro h; exact hpa (Subtype.ext h)
  by_cases hpre : p.1 <+: a.1
  · have hu := position_strict_prefix hpre hne hau
    have hv := position_strict_prefix hpre hne hav
    have hn : ¬ (a.1 <+: p.1 ∧ a.1 ≠ p.1) := by
      rintro ⟨h, hn⟩
      exact hn (h.eq_of_length_le hpre.length_le)
    simp only [hpa, ↓reduceIte, hn, hu, hv, qCycleDist_self, add_zero]
  · have hnotboth : ¬ (p.1 <+: u.val.1 ∧ p.1 <+: v.val.1) := by
      exact fun h => hpre ((prefix_lca_iff _ _ _).mpr h)
    by_cases hpu : p.1 <+: u.val.1
    · have hpv : ¬ p.1 <+: v.val.1 := fun h => hnotboth ⟨hpu, h⟩
      have hap : a.1 <+: p.1 := List.prefix_of_prefix_length_le hau hpu (by
        by_contra h
        exact hpre (List.prefix_of_prefix_length_le hpu hau (by omega)))
      simp [hpa, hap, Ne.symm hne, cyclePosition, hpv, qCycleDist_comm, qCycleDist_self]
    · by_cases hpv : p.1 <+: v.val.1
      · have hap : a.1 <+: p.1 := List.prefix_of_prefix_length_le hav hpv (by
          by_contra h
          exact hpre (List.prefix_of_prefix_length_le hpv hav (by omega)))
        simp [hpa, hap, Ne.symm hne, cyclePosition, hpu, qCycleDist_self]
      · simp [hpa, cyclePosition, hpu, hpv, qCycleDist_self]

private def LcaSplit (τ : PlaneTree) (u v : LoopPrimePoint τ) : Prop :=
  let a := commonAncestor τ u v
  let c := cycleAttachment τ a u
  let d := cycleAttachment τ a v
  potential τ u v = armCost τ c.val.1 u.val.1 +
    qCycleDist (childCount τ a.1) (cyclePosition a.1 u.val.1) (cyclePosition a.1 v.val.1) +
    armCost τ d.val.1 v.val.1

private theorem lca_split (τ : PlaneTree) (u v : LoopPrimePoint τ) : LcaSplit τ u v := by
  classical
  let a := commonAncestor τ u v
  have hau : a.1 <+: u.val.1 := lca_prefix_left _ _
  have hav : a.1 <+: v.val.1 := lca_prefix_right _ _
  change potential τ u v =
    armCost τ (cycleVertex a.1 (cyclePosition a.1 u.val.1)) u.val.1 +
    qCycleDist (childCount τ a.1) (cyclePosition a.1 u.val.1) (cyclePosition a.1 v.val.1) +
    armCost τ (cycleVertex a.1 (cyclePosition a.1 v.val.1)) v.val.1
  unfold potential armCost
  simp_rw [attachment_term _ hau, attachment_term _ hav]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset τ.Vertex)) rfl
    (fun p _ => lca_term τ u v p)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using h

private theorem upper_of_lca_split (τ : PlaneTree) (u v : LoopPrimePoint τ) (hs : LcaSplit τ u v) :
    (contractedGraph τ).dist (toContracted τ u) (toContracted τ v) ≤ potential τ u v := by
  let a := commonAncestor τ u v
  let c := cycleAttachment τ a u
  let d := cycleAttachment τ a v
  have hc : c.val.1 <+: u.val.1 :=
    attachment_prefix τ a u.val (lca_prefix_left u.val.1 v.val.1)
  have hd : d.val.1 <+: v.val.1 :=
    attachment_prefix τ a v.val (lca_prefix_right u.val.1 v.val.1)
  have hu := arm_bound τ c.val u.val hc
  have hv := arm_bound τ d.val v.val hd
  have hm := dist_cyclePoint_le τ a
    ⟨cyclePosition a.1 u.val.1, cyclePosition_lt_childCount_add_one a.1 u.val.2⟩
    ⟨cyclePosition a.1 v.val.1, cyclePosition_lt_childCount_add_one a.1 v.val.2⟩
  have huc : (contractedGraph τ).dist (toContracted τ u) (toContracted τ c) ≤
      armCost τ c.val.1 u.val.1 := by
    rw [SimpleGraph.dist_comm]
    exact hu
  have hdv : (contractedGraph τ).dist (toContracted τ d) (toContracted τ v) ≤
      armCost τ d.val.1 v.val.1 := hv
  have hcd : (contractedGraph τ).dist (toContracted τ c) (toContracted τ d) ≤
      qCycleDist (childCount τ a.1) (cyclePosition a.1 u.val.1) (cyclePosition a.1 v.val.1) := hm
  have ht1 := (contractedGraph_connected τ).dist_triangle (u := toContracted τ u)
    (v := toContracted τ c) (w := toContracted τ v)
  have ht2 := (contractedGraph_connected τ).dist_triangle (u := toContracted τ c)
    (v := toContracted τ d) (w := toContracted τ v)
  change potential τ u v = armCost τ c.val.1 u.val.1 +
    qCycleDist (childCount τ a.1) (cyclePosition a.1 u.val.1) (cyclePosition a.1 v.val.1) +
    armCost τ d.val.1 v.val.1 at hs
  omega

/-- Exact contracted distance as a sum over the quotient cycles. -/
private theorem dist_contracted_eq_sum (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    (contractedGraph τ).dist (toContracted τ x) (toContracted τ y) =
      ∑ w : τ.Vertex, qCycleDist (childCount τ w.1)
        (cyclePosition w.1 x.val.1) (cyclePosition w.1 y.val.1) := by
  exact le_antisymm (upper_of_lca_split τ x y (lca_split τ x y)) (potential_le_dist τ x y)


private theorem pos_of_not_prefix {w u : List ℕ} (h : ¬ w <+: u) : cyclePosition w u = 0 := by
  simp [cyclePosition, h]

private theorem pos_of_prefix_of_prefix {w u v : List ℕ}
    (hwu : w <+: u) (hwv : w <+: v) (huv : u <+: v) (hne : w ≠ u) :
    cyclePosition w u = cyclePosition w v := by
  obtain ⟨s, rfl⟩ := huv
  have hlt : w.length < u.length := by
    have hle := hwu.length_le
    by_contra h
    have heq : w = u := hwu.eq_of_length (by omega)
    exact hne heq
  simp only [cyclePosition, hwu, hwv, ↓reduceIte]
  rw [List.getElem?_append_left hlt]

private theorem index_eq_of_prefix_of_prefix {τ : PlaneTree} {i j : Fin τ.size}
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1)
    (hji : (τ.dfsEquiv j).1 <+: (τ.dfsEquiv i).1) : i = j := by
  apply τ.dfsEquiv.injective
  apply Subtype.ext
  exact hij.eq_of_length (hij.length_le.antisymm hji.length_le)

private theorem coded_term_left (τ : PlaneTree) (i j l : Fin τ.size)
    (hlj : ¬ (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1) :
    qCycleDist (childCount τ (τ.dfsEquiv l).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) =
      qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1) := by
  rw [pos_of_not_prefix hlj, qCycleDist_comm]

private theorem coded_term_right (τ : PlaneTree) (i j l : Fin τ.size)
    (hli : ¬ (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1) :
    qCycleDist (childCount τ (τ.dfsEquiv l).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) =
      qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) := by
  rw [pos_of_not_prefix hli]

private theorem addr_ne_of_ne {τ : PlaneTree} {i j : Fin τ.size} (h : i ≠ j) :
    (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := by
  intro heq
  exact h (τ.dfsEquiv.injective (Subtype.ext heq))

private theorem coded_term (τ : PlaneTree) (i j m l : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    qCycleDist (childCount τ (τ.dfsEquiv l).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) =
      (if l = m then qCycleDist (childCount τ (τ.dfsEquiv m).1)
          (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1)
          (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1) else 0) +
      (if (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
          (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i then
        qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
          (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1) else 0) +
      if (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
          (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j then
        qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
          (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) else 0 := by
  have hmi : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv i).1 := by rw [hm]; exact lca_prefix_left _ _
  have hmj : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv j).1 := by rw [hm]; exact lca_prefix_right _ _
  by_cases hlm : l = m
  · subst l
    simp
  have hlmaddr := addr_ne_of_ne hlm
  by_cases hli : l = i
  · subst l
    have hij : ¬ (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 := by
      intro h
      apply hlm
      apply τ.dfsEquiv.injective
      apply Subtype.ext
      rw [hm, (lca_eq_left_iff _ _).mpr h]
    simp [hlm, hij, position_self, pos_of_not_prefix, qCycleDist_self]
  by_cases hlj : l = j
  · subst l
    have hji : ¬ (τ.dfsEquiv j).1 <+: (τ.dfsEquiv i).1 := by
      intro h
      apply hlm
      apply τ.dfsEquiv.injective
      apply Subtype.ext
      rw [hm, lca_comm, (lca_eq_left_iff _ _).mpr h]
    simp [hlm, hli, hji, position_self, pos_of_not_prefix, qCycleDist_self]
  have hliaddr := addr_ne_of_ne hli
  have hljaddr := addr_ne_of_ne hlj
  by_cases hlip : (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1
  · rcases List.prefix_or_prefix_of_prefix hlip hmi with hlm' | hml
    · have hli_eq : cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1 =
          cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv m).1 :=
        (pos_of_prefix_of_prefix hlm' hlip hmi hlmaddr).symm
      have hlj_eq : cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1 =
          cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv m).1 :=
        (pos_of_prefix_of_prefix hlm' (hlm'.trans hmj) hmj hlmaddr).symm
      have hnot : ¬ (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 := by
        intro h
        exact hlmaddr (h.eq_of_length (h.length_le.antisymm hlm'.length_le)).symm
      simp [hlm, hli, hlj, hnot, hli_eq, hlj_eq, qCycleDist_self]
    · have hljp : ¬ (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 := by
        intro h
        have hback : (τ.dfsEquiv l).1 <+: (τ.dfsEquiv m).1 := by
          rw [hm]
          exact (prefix_lca_iff _ _ _).mpr ⟨hlip, h⟩
        exact hlmaddr (hml.eq_of_length (hml.length_le.antisymm hback.length_le)).symm
      simp [hlm, hli, hlj, hml, hlip, hljp, coded_term_left τ i j l hljp]
  · by_cases hljp : (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1
    · rcases List.prefix_or_prefix_of_prefix hljp hmj with hlm' | hml
      · exact (hlip (hlm'.trans hmi)).elim
      · simp [hlm, hli, hlj, hml, hlip, hljp, coded_term_right τ i j l hlip]
    · simp [hlm, hli, hlj, hlip, hljp, pos_of_not_prefix, qCycleDist_self]

private theorem dist_contracted_eq_lca (τ : PlaneTree) (i j m : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    (contractedGraph τ).dist (toContracted τ ⟨τ.dfsEquiv i⟩) (toContracted τ ⟨τ.dfsEquiv j⟩) =
      qCycleDist (childCount τ (τ.dfsEquiv m).1)
          (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1)
          (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1) +
        (∑ l : Fin τ.size with (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
            (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
          qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
            (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)) +
        ∑ l : Fin τ.size with (τ.dfsEquiv m).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ m ∧
            (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
          qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
            (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) := by
  rw [dist_contracted_eq_sum, ← τ.dfsEquiv.sum_comp]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin τ.size))) rfl
    (fun l _ => coded_term τ i j m l hm)
  rw [h]
  simp only [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem dist_contracted_eq_lca_of_prefix (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    (contractedGraph τ).dist (toContracted τ ⟨τ.dfsEquiv i⟩) (toContracted τ ⟨τ.dfsEquiv j⟩) =
      qCycleDist (childCount τ (τ.dfsEquiv i).1) 0
          (cyclePosition (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) +
        ∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
          (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
          (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) := by
  have hm : (τ.dfsEquiv i).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 :=
    (lca_eq_left_iff _ _).mpr hij |>.symm
  rw [dist_contracted_eq_lca τ i j i hm]
  have hzero : (∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
      l ≠ i ∧ (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
      qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact (hl.2.1 (τ.dfsEquiv.injective (Subtype.ext
      (hl.1.eq_of_length (hl.1.length_le.antisymm hl.2.2.1.length_le)).symm))).elim
  rw [hzero, add_zero]
  rw [position_self]

private theorem dist_contracted_eq_of_prefix (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    (contractedGraph τ).dist (toContracted τ ⟨τ.dfsEquiv i⟩) (toContracted τ ⟨τ.dfsEquiv j⟩) =
      ∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
          (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
          (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) := by
  by_cases hne : i = j
  · subst j
    rw [SimpleGraph.dist_self]
    symm
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact (hl.2.2 (index_eq_of_prefix_of_prefix hl.2.1 hl.1)).elim
  have hm : (τ.dfsEquiv i).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 :=
    (lca_eq_left_iff _ _).mpr hij |>.symm
  rw [dist_contracted_eq_lca τ i j i hm]
  have hleft : (∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
      qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1)) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact (hl.2.1 (τ.dfsEquiv.injective (Subtype.ext
      (hl.1.eq_of_length (hl.1.length_le.antisymm hl.2.2.1.length_le)).symm))).elim
  rw [hleft, add_zero]
  let S := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  let T := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  have hiS : i ∉ S := by simp [S]
  have hT : T = insert i S := by
    ext l
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hil, hlj, hne⟩
      by_cases hli : l = i
      · exact Or.inl hli
      · exact Or.inr ⟨hil, hli, hlj, hne⟩
    · rintro (rfl | ⟨hil, hli, hlj, hne⟩)
      · refine ⟨List.prefix_rfl, hij, ?_⟩
        intro hij'
        subst j
        exact hne rfl
      · exact ⟨hil, hlj, hne⟩
  change _ + ∑ l ∈ S, _ = ∑ l ∈ T, _
  rw [hT, Finset.sum_insert hiS, position_self]

/-- Contribution of one trunk step in the contracted looptree. -/
def spineContractedHeight (st : SpineStep) : ℕ := min st.1.2 (st.1.1 - st.1.2)

/-- Distance from the root in the contracted discrete looptree. -/
def contractedHeight (τ : PlaneTree) (i : ℕ) : ℕ :=
  if h : i < τ.size then
    (BGW.Looptrees.contractedGraph τ).dist
      (BGW.Looptrees.toContracted τ ⟨⟨[], BGW.PlaneTree.isVertex_nil τ⟩⟩)
      (BGW.Looptrees.toContracted τ ⟨τ.dfsEquiv ⟨i, h⟩⟩)
  else 0

private theorem contractedHeight_eq_dist (τ : PlaneTree) (i : Fin τ.size) :
    contractedHeight τ i =
      (contractedGraph τ).dist (toContracted τ ⟨⟨[], isVertex_nil τ⟩⟩)
        (toContracted τ ⟨τ.dfsEquiv i⟩) := by
  simp only [contractedHeight, i.2, ↓reduceDIte]

private def rootIndex (τ : PlaneTree) : Fin τ.size := ⟨0, τ.size_pos⟩

private theorem rootIndex_val (τ : PlaneTree) : (τ.dfsEquiv (rootIndex τ)).1 = [] :=
  dfsEquiv_zero_val τ

private theorem root_prefix (τ : PlaneTree) (j : Fin τ.size) :
    (τ.dfsEquiv (rootIndex τ)).1 <+: (τ.dfsEquiv j).1 := by
  rw [rootIndex_val]
  exact List.nil_prefix

private theorem root_point (τ : PlaneTree) :
    (⟨⟨[], isVertex_nil τ⟩⟩ : LoopPrimePoint τ) = ⟨τ.dfsEquiv (rootIndex τ)⟩ := by
  apply LoopPrimePoint.ext
  exact Subtype.ext (rootIndex_val τ).symm

private theorem contractedHeight_eq_sum (τ : PlaneTree) (j : Fin τ.size) :
    contractedHeight τ j =
      ∑ l : Fin τ.size with (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
          (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1) := by
  rw [contractedHeight_eq_dist, root_point, dist_contracted_eq_of_prefix τ (rootIndex τ) j
    (root_prefix τ j)]
  have hset : (Finset.univ.filter (fun l : Fin τ.size =>
      (τ.dfsEquiv (rootIndex τ)).1 <+: (τ.dfsEquiv l).1 ∧
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)) =
      Finset.univ.filter (fun l : Fin τ.size =>
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j) := by
    ext l
    simp [rootIndex_val]
  rw [hset]

private theorem contractedHeight_eq_add_dist_of_prefix (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    contractedHeight τ j = contractedHeight τ i +
      (contractedGraph τ).dist (toContracted τ ⟨τ.dfsEquiv i⟩) (toContracted τ ⟨τ.dfsEquiv j⟩) := by
  rw [contractedHeight_eq_sum, contractedHeight_eq_sum, dist_contracted_eq_of_prefix τ i j hij]
  let A := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  let B := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i)
  let C := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  let f : Fin τ.size → ℕ := fun l => qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
    (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv j).1)
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro l hlB hlC
    rw [Finset.mem_filter] at hlB hlC
    apply hlB.2.2
    apply τ.dfsEquiv.injective
    exact Subtype.ext (hlB.2.1.eq_of_length
      (hlB.2.1.length_le.antisymm hlC.2.1.length_le))
  have hunion : B ∪ C = A := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C]
    constructor
    · rintro (⟨hpre, hne⟩ | ⟨hip, hjp, hne⟩)
      · refine ⟨hpre.trans hij, ?_⟩
        intro heq
        subst l
        apply hne
        apply τ.dfsEquiv.injective
        apply Subtype.ext
        exact hpre.eq_of_length (hpre.length_le.antisymm hij.length_le)
      · exact ⟨hjp, hne⟩
    · intro hl
      by_cases hlen : (τ.dfsEquiv l).1.length < (τ.dfsEquiv i).1.length
      · left
        have hpre := List.prefix_of_prefix_length_le hl.1 hij hlen.le
        refine ⟨hpre, ?_⟩
        intro heq
        have haddreq := congrArg (fun k => (τ.dfsEquiv k).1) heq
        have hleneq := congrArg List.length haddreq
        exact hlen.ne hleneq
      · right
        exact ⟨List.prefix_of_prefix_length_le hij hl.1 (by omega), hl.1, hl.2⟩
  have hB : (∑ l ∈ B, f l) = ∑ l ∈ B,
      qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
        (cyclePosition (τ.dfsEquiv l).1 (τ.dfsEquiv i).1) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_filter] at hl
    dsimp only [f]
    have hneaddr : (τ.dfsEquiv l).1 ≠ (τ.dfsEquiv i).1 := by
      intro h
      exact hl.2.2 (τ.dfsEquiv.injective (Subtype.ext h))
    rw [← pos_of_prefix_of_prefix hl.2.1 (hl.2.1.trans hij) hij hneaddr]
  have hsum := Finset.sum_union hdisj (f := f)
  rw [hunion] at hsum
  change (∑ l ∈ A, f l) = (∑ l ∈ B, _) + ∑ l ∈ C, f l
  rw [← hB, ← hsum]


private theorem strict_prefix_address_length {τ : PlaneTree} {i j : Fin τ.size}
    (hpre : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    (τ.dfsEquiv i).1.length < (τ.dfsEquiv j).1.length := by
  have hlen := hpre.length_le
  have haddr : (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := by
    intro heq
    exact hne (τ.dfsEquiv.injective (Subtype.ext heq))
  by_contra hnlt
  have heq : (τ.dfsEquiv i).1.length = (τ.dfsEquiv j).1.length := by omega
  exact haddr (hpre.eq_of_length heq)

private theorem sum_strict_ancestors (τ : PlaneTree) (j : Fin τ.size)
    (F : List ℕ → ℕ) :
    ∑ i : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j,
        F (τ.dfsEquiv i).1 =
      ∑ l ∈ Finset.range (τ.dfsEquiv j).1.length, F ((τ.dfsEquiv j).1.take l) := by
  let u := (τ.dfsEquiv j).1
  let S := Finset.univ.filter (fun i : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j)
  change ∑ i ∈ S, F (τ.dfsEquiv i).1 = ∑ l ∈ Finset.range u.length, F (u.take l)
  have huvert : τ.IsVertex u := (τ.dfsEquiv j).2
  apply Finset.sum_bij (fun i hi => (τ.dfsEquiv i).1.length)
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_range.mpr (strict_prefix_address_length hi.2.1 hi.2.2)
  · intro i hi k hk heq
    rw [Finset.mem_filter] at hi hk
    apply τ.dfsEquiv.injective
    apply Subtype.ext
    calc
      (τ.dfsEquiv i).1 = ((τ.dfsEquiv j).1).take (τ.dfsEquiv i).1.length :=
        List.prefix_iff_eq_take.mp hi.2.1
      _ = ((τ.dfsEquiv j).1).take (τ.dfsEquiv k).1.length := by rw [heq]
      _ = (τ.dfsEquiv k).1 := (List.prefix_iff_eq_take.mp hk.2.1).symm
  · intro l hl
    rw [Finset.mem_range] at hl
    have hpre : τ.IsVertex (u.take l) := by
      apply PlaneTree.IsVertex.prefix (t := τ) (u := u.take l) (v := u.drop l)
      simpa only [List.take_append_drop] using huvert
    let i : Fin τ.size := τ.dfsEquiv.symm ⟨u.take l, hpre⟩
    have hiv : (τ.dfsEquiv i).1 = u.take l := by
      exact congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply ⟨u.take l, hpre⟩)
    have hipref : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 := by
      rw [hiv]
      exact List.take_prefix _ _
    have hine : i ≠ j := by
      intro heq
      have hlen : l = u.length := by
        calc
          l = (u.take l).length := (List.length_take_of_le hl.le).symm
          _ = (τ.dfsEquiv i).1.length := (congrArg List.length hiv).symm
          _ = (τ.dfsEquiv j).1.length := congrArg (fun x =>
            (τ.dfsEquiv x).1.length) heq
          _ = u.length := rfl
      exact hl.ne hlen
    refine ⟨i, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨hipref, hine⟩⟩
    · rw [hiv, List.length_take_of_le hl.le]
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hl := strict_prefix_address_length hi.2.1 hi.2.2
    have haddr : (τ.dfsEquiv i).1 = u.take (τ.dfsEquiv i).1.length :=
      List.prefix_iff_eq_take.mp hi.2.1
    rw [haddr, List.length_take_of_le hl.le]

private def nextEntry (u : List ℕ) (l : ℕ) : ℕ := u[l]?.getD 0

private theorem qCycleDist_zero_eq_min {k a : ℕ} (ha : a ≤ k) :
    qCycleDist k 0 a = min a (k - a) := by
  rw [qCycleDist_eq_raw (Nat.zero_le k) ha, Nat.dist_zero_left]

private theorem range_contractedHeight_eq_trunkSteps (τ : PlaneTree) (u : List ℕ)
    (hu : τ.IsVertex u) :
    (∑ l ∈ Finset.range u.length,
      qCycleDist (childCount τ (u.take l)) 0 (nextEntry u l + 1)) =
      ((trunkSteps τ u).map spineContractedHeight).sum := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [trunkSteps]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, hj] using hu
            rw [List.length_cons, Finset.sum_range_succ']
            have htail : (∑ l ∈ Finset.range v.length,
                qCycleDist (childCount (PlaneTree.node ts) ((j :: v).take (l + 1))) 0
                  (nextEntry (j :: v) (l + 1) + 1)) =
                ((trunkSteps ts[j] v).map spineContractedHeight).sum := by
              have hcc (l : ℕ) : childCount (PlaneTree.node ts) ((j :: v).take (l + 1)) =
                  childCount ts[j] (v.take l) := by
                simp [childCount, hj]
              simp_rw [hcc]
              simpa [nextEntry] using ih _ (List.getElem_mem hj) v hv
            rw [htail]
            simp only [trunkSteps, PlaneTree.children_node, hj, ↓reduceDIte,
              List.map_cons, List.sum_cons, List.take_zero, nextEntry,
              List.getElem?_cons_zero, Option.getD_some, spineContractedHeight]
            have hroot : childCount (PlaneTree.node ts) [] = ts.length := by
              simp [childCount]
            rw [hroot, qCycleDist_zero_eq_min (by omega : j + 1 ≤ ts.length),
              Nat.add_comm]
          · simp [PlaneTree.IsVertex, hj] at hu

/-- Contracted height as the sum of quotient-cycle contributions along the trunk. -/
theorem contractedHeight_eq_sum_trunkSteps (τ : PlaneTree) (i : Fin τ.size) :
    contractedHeight τ i = ((trunkSteps τ (τ.dfsEquiv i).1).map spineContractedHeight).sum := by
  rw [contractedHeight_eq_sum]
  let u := (τ.dfsEquiv i).1
  let S := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i)
  have hu : τ.IsVertex u := (τ.dfsEquiv i).2
  calc
    _ = ∑ l ∈ S, qCycleDist (childCount τ (τ.dfsEquiv l).1) 0
        (cyclePosition (τ.dfsEquiv l).1 u) := by
      apply Finset.sum_congr rfl
      intro l hl
      simp only [u]
    _ = ∑ l ∈ Finset.range u.length, qCycleDist (childCount τ (u.take l)) 0
        (cyclePosition (u.take l) u) := by
      change ∑ l: Fin τ.size with (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
        (fun w => qCycleDist (childCount τ w) 0 (cyclePosition w u))
          (τ.dfsEquiv l).1 = _
      simpa only [u] using sum_strict_ancestors τ i
        (fun w => qCycleDist (childCount τ w) 0 (cyclePosition w u))
    _ = ∑ l ∈ Finset.range u.length,
        qCycleDist (childCount τ (u.take l)) 0 (nextEntry u l + 1) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      have hdecomp : u.take l ++ nextEntry u l :: u.drop (l + 1) = u := by
        unfold nextEntry
        rw [List.getElem?_eq_getElem hl, Option.getD_some]
        calc
          u.take l ++ u[l] :: u.drop (l + 1) = u.take (l + 1) ++ u.drop (l + 1) := by
            rw [← List.singleton_append, ← List.append_assoc]
            exact congrArg (fun x => x ++ u.drop (l + 1))
              (List.take_succ_eq_append_getElem hl).symm
          _ = u := List.take_append_drop (l + 1) u
      congr 2
      calc
        cyclePosition (u.take l) u = cyclePosition (u.take l)
            (u.take l ++ nextEntry u l :: u.drop (l + 1)) := by rw [hdecomp]
        _ = nextEntry u l + 1 := position_append_cons _ _ _
    _ = _ := range_contractedHeight_eq_trunkSteps τ u hu

private theorem qCycleDist_zero_add_zero_le {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    qCycleDist k 0 a + qCycleDist k 0 b ≤ k := by
  rw [qCycleDist_zero_eq_min ha, qCycleDist_zero_eq_min hb]
  omega

private theorem qCycleDist_le {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    qCycleDist k a b ≤ k := by
  rw [qCycleDist_eq_raw ha hb]
  omega

/-- LCA coding bound for the contracted graph distance. -/
theorem abs_dist_contracted_sub_contractedHeight_lca_le_maxDegree (τ : PlaneTree)
    (i j m : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    |((BGW.Looptrees.contractedGraph τ).dist
        (BGW.Looptrees.toContracted τ ⟨τ.dfsEquiv i⟩)
        (BGW.Looptrees.toContracted τ ⟨τ.dfsEquiv j⟩) : ℝ) -
      ((contractedHeight τ i : ℝ) + contractedHeight τ j - 2 * contractedHeight τ m)| ≤
      (τ.maxDegree : ℝ) := by
  have hmi : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv i).1 := by
    rw [hm]
    exact lca_prefix_left _ _
  have hmj : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv j).1 := by
    rw [hm]
    exact lca_prefix_right _ _
  have hdeg : childCount τ (τ.dfsEquiv m).1 ≤ τ.maxDegree := by
    rw [childCount_dfsEquiv]
    exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.getElem_mem _))
  by_cases hmi_eq : m = i
  · subst i
    rw [contractedHeight_eq_add_dist_of_prefix τ m j hmj]
    push_cast
    ring_nf
    simp
  by_cases hmj_eq : m = j
  · subst j
    rw [SimpleGraph.dist_comm]
    rw [contractedHeight_eq_add_dist_of_prefix τ m i hmi]
    push_cast
    ring_nf
    simp
  have hi := contractedHeight_eq_add_dist_of_prefix τ m i hmi
  have hj := contractedHeight_eq_add_dist_of_prefix τ m j hmj
  have hdi := dist_contracted_eq_lca_of_prefix τ m i hmi
  have hdj := dist_contracted_eq_lca_of_prefix τ m j hmj
  have hdij := dist_contracted_eq_lca τ i j m hm
  have ha : cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1 ≤ childCount τ (τ.dfsEquiv m).1 := by
    have := cyclePosition_lt_childCount_add_one (τ.dfsEquiv m).1 (τ.dfsEquiv i).2
    omega
  have hb : cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1 ≤ childCount τ (τ.dfsEquiv m).1 := by
    have := cyclePosition_lt_childCount_add_one (τ.dfsEquiv m).1 (τ.dfsEquiv j).2
    omega
  have hsum : qCycleDist (childCount τ (τ.dfsEquiv m).1) 0
        (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1) +
      qCycleDist (childCount τ (τ.dfsEquiv m).1) 0
        (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1) ≤ τ.maxDegree :=
    (qCycleDist_zero_add_zero_le ha hb).trans hdeg
  have hdist : qCycleDist (childCount τ (τ.dfsEquiv m).1)
      (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1)
      (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1) ≤ τ.maxDegree :=
    (qCycleDist_le ha hb).trans hdeg
  have hsum' : ((qCycleDist (childCount τ (τ.dfsEquiv m).1) 0
        (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1) : ℝ) +
      (qCycleDist (childCount τ (τ.dfsEquiv m).1) 0
        (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1) : ℝ)) ≤ (τ.maxDegree : ℝ) := by
    exact_mod_cast hsum
  have hdist' : (qCycleDist (childCount τ (τ.dfsEquiv m).1)
      (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv i).1)
      (cyclePosition (τ.dfsEquiv m).1 (τ.dfsEquiv j).1) : ℝ) ≤ (τ.maxDegree : ℝ) := by
    exact_mod_cast hdist
  rw [hdij, hi, hj, hdi, hdj]
  push_cast
  ring_nf
  rw [abs_le]
  constructor <;> linarith

end PercolationLooptrees.Proofs.ContractedCoding
