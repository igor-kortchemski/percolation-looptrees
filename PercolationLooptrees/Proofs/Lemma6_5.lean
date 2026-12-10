module

public import PercolationLooptrees.Defs.Appendix
public import BGW.Tree.CycleLemma
public import BGW.LocallyFinite.WalkLaw
public import Mathlib.Data.Fintype.Pi

/-!
# Helpers for Lemma 6.5

Auxiliary lemmas for the proof of `PercolationLooptrees.lemma_6_5`.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees

namespace PercolationLooptrees.Proofs.Lemma6_5

private def degreeOfStep (a : ℤ) : ℕ := (a + 1).toNat

private def realWalkWeight (ρ : ℕ → ℝ) (x : List ℤ) : ℝ :=
  (x.map fun a => ρ (degreeOfStep a)).prod

private def wordAdditive (F : ℕ → ℝ) (x : List ℤ) : ℝ :=
  (x.map fun a => F (degreeOfStep a)).sum

private theorem realWalkWeight_rotate (ρ : ℕ → ℝ) (x : List ℤ) (i : ℕ) :
    realWalkWeight ρ (x.rotate i) = realWalkWeight ρ x := by
  unfold realWalkWeight
  rw [List.map_rotate]
  exact (List.rotate_perm _ _).prod_eq

private theorem wordAdditive_rotate (F : ℕ → ℝ) (x : List ℤ) (i : ℕ) :
    wordAdditive F (x.rotate i) = wordAdditive F x := by
  unfold wordAdditive
  rw [List.map_rotate]
  exact (List.rotate_perm _ _).sum_eq

private theorem gwWeight_eq_degrees (ρ : ℕ → ℝ) (t : PlaneTree) :
    gwWeight ρ t = (t.degrees.map ρ).prod := by
  rw [gwWeight, ← t.dfsEquiv.prod_comp]
  simp_rw [childCount_dfsEquiv]
  rw [← List.prod_ofFn]
  simpa using congrArg List.prod (List.ofFn_get (t.degrees.map ρ))

private theorem treeAdditive_eq_degrees (F : ℕ → ℝ) (t : PlaneTree) :
    (∑ u : t.Vertex, F (childCount t u.1)) = (t.degrees.map F).sum := by
  rw [← t.dfsEquiv.sum_comp]
  simp_rw [childCount_dfsEquiv]
  rw [← List.sum_ofFn]
  simpa using congrArg List.sum (List.ofFn_get (t.degrees.map F))

private theorem gwWeight_eq_realWalkWeight (ρ : ℕ → ℝ) (t : PlaneTree) :
    gwWeight ρ t = realWalkWeight ρ t.increments := by
  rw [gwWeight_eq_degrees, realWalkWeight, PlaneTree.increments, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro d _
  simp [degreeOfStep]

private theorem treeAdditive_eq_wordAdditive (F : ℕ → ℝ) (t : PlaneTree) :
    (∑ u : t.Vertex, F (childCount t u.1)) = wordAdditive F t.increments := by
  rw [treeAdditive_eq_degrees, wordAdditive, PlaneTree.increments, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  simp [degreeOfStep]

private def countSet (n k : ℕ) : Set (Fin n → ℕ) := {ω | ∑ i, ω i = k}

private theorem finite_countSet (n k : ℕ) : (countSet n k).Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.Iic k)
    (fun _ => Set.finite_Iic k)).subset ?_
  intro ω hω
  simp only [countSet, Set.mem_ofPred_eq] at hω
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic]
  intro i
  rw [← hω]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (ω j)) (Finset.mem_univ i)

private theorem summable_countSet (ρ : ℕ → ℝ) (n k : ℕ) :
    Summable ((countSet n k).indicator (fun ω => ∏ i, ρ (ω i))) := by
  apply summable_of_hasFiniteSupport
  refine (finite_countSet n k).subset ?_
  intro ω hω
  by_contra h
  exact hω (Set.indicator_of_notMem h _)

private theorem countSet_snoc_indicator (ρ : ℕ → ℝ) (n k j : ℕ) (η : Fin n → ℕ) :
    (countSet (n + 1) k).indicator (fun ω => ∏ i, ρ (ω i)) (Fin.snoc η j) =
      if j ≤ k then
        (countSet n (k - j)).indicator (fun η => ∏ i, ρ (η i)) η * ρ j
      else 0 := by
  classical
  have hmem : Fin.snoc η j ∈ countSet (n + 1) k ↔ j ≤ k ∧ η ∈ countSet n (k - j) := by
    simp only [countSet, Set.mem_ofPred_eq, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    omega
  by_cases hj : j ≤ k
  · by_cases hη : η ∈ countSet n (k - j)
    · rw [Set.indicator_of_mem (hmem.mpr ⟨hj, hη⟩), Set.indicator_of_mem hη,
        ite_eq_left hj, Fin.prod_univ_castSucc]
      simp
    · rw [Set.indicator_of_notMem (fun h => hη ((hmem.mp h).2)),
        Set.indicator_of_notMem hη, ite_eq_left hj, zero_mul]
  · rw [Set.indicator_of_notMem (fun h => hj ((hmem.mp h).1)), ite_eq_right hj]

private theorem walkProb_eq_tsum_countSet (ρ : ℕ → ℝ) (n k : ℕ) :
    walkProb ρ n k =
      ∑' ω : Fin n → ℕ, (countSet n k).indicator (fun ω => ∏ i, ρ (ω i)) ω := by
  induction n generalizing k with
  | zero =>
    classical
    simp [walkProb, countSet, Set.indicator, eq_comm]
  | succ n ih =>
    classical
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)
    have hs : Summable (fun p : ℕ × (Fin n → ℕ) =>
        (countSet (n + 1) k).indicator (fun ω => ∏ i, ρ (ω i)) (e p)) := by
      exact e.summable_iff.mpr (summable_countSet ρ (n + 1) k)
    change (∑ j ∈ Finset.range (k + 1), walkProb ρ n j * ρ (k - j)) = _
    calc
      (∑ j ∈ Finset.range (k + 1), walkProb ρ n j * ρ (k - j)) =
          ∑ j ∈ Finset.range (k + 1), walkProb ρ n (k - j) * ρ j := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have h₁ : k + 1 - 1 - j = k - j := by omega
        rw [h₁, Nat.sub_sub_self (by omega)]
      _ =
          ∑ j ∈ Finset.range (k + 1),
            (∑' η : Fin n → ℕ,
              (countSet n (k - j)).indicator (fun η => ∏ i, ρ (η i)) η) * ρ j := by
        simp_rw [ih]
      _ = ∑' j : ℕ, if j ≤ k then
            (∑' η : Fin n → ℕ,
              (countSet n (k - j)).indicator (fun η => ∏ i, ρ (η i)) η) * ρ j
          else 0 := by
        rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun j hj => by
          rw [ite_eq_right]
          intro hjk
          exact absurd (Finset.mem_range.mpr (by omega)) hj)]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ite_eq_left (by omega)]
      _ = ∑' j : ℕ, ∑' η : Fin n → ℕ,
            (countSet (n + 1) k).indicator (fun ω => ∏ i, ρ (ω i)) (e (j, η)) := by
        apply tsum_congr
        intro j
        by_cases hj : j ≤ k
        · simp only [hj, ite_true]
          change _ = ∑' η : Fin n → ℕ,
            (countSet (n + 1) k).indicator (fun ω => ∏ i, ρ (ω i)) (Fin.snoc η j)
          simp_rw [countSet_snoc_indicator, hj, ite_true]
          rw [tsum_mul_right]
        · simp only [hj, ite_false]
          change 0 = ∑' η : Fin n → ℕ,
            (countSet (n + 1) k).indicator (fun ω => ∏ i, ρ (ω i)) (Fin.snoc η j)
          simp [hj, countSet_snoc_indicator]
      _ = ∑' p : ℕ × (Fin n → ℕ),
            (countSet (n + 1) k).indicator (fun ω => ∏ i, ρ (ω i)) (e p) :=
        hs.tsum_prod.symm
      _ = ∑' ω : Fin (n + 1) → ℕ,
            (countSet (n + 1) k).indicator (fun ω => ∏ i, ρ (ω i)) ω :=
        e.tsum_eq (fun ω => (countSet (n + 1) k).indicator (fun ω => ∏ i, ρ (ω i)) ω)

private theorem tsum_shift_weight_mul (ρ : ℕ → ℝ) (n : ℕ) (g : List ℤ → ℝ) :
    ∑' q : {t : PlaneTree // t.size = n} × Fin n,
        gwWeight ρ q.1.1 * g (q.1.1.increments.rotate q.2) =
      ∑' x : List ℤ, Set.indicator (bridgeWords n)
        (fun x => realWalkWeight ρ x * g x) x := by
  rw [← tsum_subtype (bridgeWords n) (fun x => realWalkWeight ρ x * g x),
    ← (PlaneTree.shiftEquiv n).tsum_eq]
  refine tsum_congr fun q => ?_
  have h : (PlaneTree.shiftEquiv n q).1 = q.1.1.increments.rotate q.2 := rfl
  change gwWeight ρ q.1.1 * g _ =
    realWalkWeight ρ (PlaneTree.shiftEquiv n q).1 * g (PlaneTree.shiftEquiv n q).1
  rw [h, realWalkWeight_rotate, ← gwWeight_eq_realWalkWeight]

private theorem realWalkWeight_stepWord (ρ : ℕ → ℝ) {n : ℕ} (ω : Fin n → ℕ) :
    realWalkWeight ρ (stepWord ω) = ∏ i, ρ (ω i) := by
  rw [realWalkWeight, stepWord, List.map_ofFn, List.prod_ofFn]
  simp [degreeOfStep]

private theorem stepWord_mem_bridgeWords_iff_countSet {n : ℕ} (hn : 1 ≤ n)
    (ω : Fin n → ℕ) : stepWord ω ∈ bridgeWords n ↔ ω ∈ countSet n (n - 1) := by
  rw [stepWord_mem_bridgeWords_iff]
  change (∑ i, ω i + 1 = n) ↔ ∑ i, ω i = n - 1
  omega

private theorem tsum_bridgeWords_realWalkWeight_mul (ρ : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (g : List ℤ → ℝ) :
    ∑' x : List ℤ, Set.indicator (bridgeWords n)
        (fun x => realWalkWeight ρ x * g x) x =
      ∑' ω : Fin n → ℕ, (countSet n (n - 1)).indicator
        (fun ω => (∏ i, ρ (ω i)) * g (stepWord ω)) ω := by
  have hrange : Function.support
      (Set.indicator (bridgeWords n) (fun x => realWalkWeight ρ x * g x)) ⊆
        Set.range (stepWord (n := n)) := by
    intro x hx
    by_contra hrange
    apply hx
    have hx' : x ∉ bridgeWords n := fun h => hrange (exists_stepWord_eq h)
    exact Set.indicator_of_notMem hx' _
  rw [← stepWord_injective.tsum_eq hrange]
  refine tsum_congr fun ω => ?_
  by_cases h : ω ∈ countSet n (n - 1)
  · rw [Set.indicator_of_mem ((stepWord_mem_bridgeWords_iff_countSet hn ω).mpr h),
      Set.indicator_of_mem h, realWalkWeight_stepWord]
  · rw [Set.indicator_of_notMem
      (mt (stepWord_mem_bridgeWords_iff_countSet hn ω).mp h),
      Set.indicator_of_notMem h]

private theorem nat_mul_gwSizeProb (ρ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * gwSizeProb ρ n = walkProb ρ n (n - 1) := by
  calc
    (n : ℝ) * gwSizeProb ρ n =
        ∑' q : {t : PlaneTree // t.size = n} × Fin n, gwWeight ρ q.1.1 := by
      simp [gwSizeProb, tsum_fintype, Finset.mul_sum, Fintype.sum_prod_type]
    _ = ∑' x : List ℤ, Set.indicator (bridgeWords n) (realWalkWeight ρ) x := by
      simpa using tsum_shift_weight_mul ρ n (fun _ => 1)
    _ = ∑' ω : Fin n → ℕ,
        (countSet n (n - 1)).indicator (fun ω => ∏ i, ρ (ω i)) ω := by
      simpa using tsum_bridgeWords_realWalkWeight_mul ρ hn (fun _ => 1)
    _ = walkProb ρ n (n - 1) := (walkProb_eq_tsum_countSet ρ n (n - 1)).symm

private def wordFirst (F : ℕ → ℝ) (x : List ℤ) : ℝ :=
  (x.head?.map fun a => F (degreeOfStep a)).getD 0

private theorem wordFirst_rotate (F : ℕ → ℝ) (x : List ℤ) (i : Fin x.length) :
    wordFirst F (x.rotate i) = F (degreeOfStep (x.get i)) := by
  simp [wordFirst, List.head?_rotate i.isLt]

private theorem wordAdditive_eq_sum_rotate (F : ℕ → ℝ) (x : List ℤ) :
    wordAdditive F x = ∑ i : Fin x.length, wordFirst F (x.rotate i) := by
  simp_rw [wordFirst_rotate]
  rw [← List.sum_ofFn]
  simpa [wordAdditive] using
    (congrArg List.sum (List.ofFn_get (x.map fun a => F (degreeOfStep a)))).symm

private theorem bridgeWords_eq_image_countSet {n : ℕ} (hn : 1 ≤ n) :
    bridgeWords n = stepWord '' countSet n (n - 1) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ω, rfl⟩ := exists_stepWord_eq hx
    exact ⟨ω, (stepWord_mem_bridgeWords_iff_countSet hn ω).mp hx, rfl⟩
  · rintro ⟨ω, hω, rfl⟩
    exact (stepWord_mem_bridgeWords_iff_countSet hn ω).mpr hω

private theorem finite_bridgeWords {n : ℕ} (hn : 1 ≤ n) : (bridgeWords n).Finite := by
  rw [bridgeWords_eq_image_countSet hn]
  exact (finite_countSet n (n - 1)).image _

private theorem rotate_mem_bridgeWords' {x : List ℤ} {n : ℕ}
    (hx : x ∈ bridgeWords n) (i : ℕ) : x.rotate i ∈ bridgeWords n := by
  obtain ⟨hlen, hge, hsum⟩ := hx
  exact ⟨by simp [hlen], fun a ha => hge a (List.mem_rotate.mp ha),
    by rw [(List.rotate_perm x i).sum_eq]; exact hsum⟩

private def bridgeRotateEquiv {n : ℕ} (_hn : 1 ≤ n) (i : Fin n) :
    bridgeWords n ≃ bridgeWords n where
  toFun x := ⟨x.1.rotate i, rotate_mem_bridgeWords' x.2 i⟩
  invFun x := ⟨x.1.rotate (n - i), rotate_mem_bridgeWords' x.2 (n - i)⟩
  left_inv x := by
    apply Subtype.ext
    change (x.1.rotate (i : ℕ)).rotate (n - (i : ℕ)) = x.1
    rw [List.rotate_rotate, show (i : ℕ) + (n - (i : ℕ)) = n by omega]
    calc
      x.1.rotate n = x.1.rotate x.1.length := congrArg (List.rotate x.1) x.2.1.symm
      _ = x.1 := List.rotate_length x.1
  right_inv x := by
    apply Subtype.ext
    change (x.1.rotate (n - (i : ℕ))).rotate (i : ℕ) = x.1
    rw [List.rotate_rotate, show n - (i : ℕ) + (i : ℕ) = n by omega]
    calc
      x.1.rotate n = x.1.rotate x.1.length := congrArg (List.rotate x.1) x.2.1.symm
      _ = x.1 := List.rotate_length x.1

private theorem summable_of_finite_index {α : Type*} [Finite α] (f : α → ℝ) :
    Summable f := by
  apply summable_of_hasFiniteSupport
  exact Set.finite_univ.subset (Set.subset_univ _)

private theorem bridge_first_rotate (ρ : ℕ → ℝ) (F : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (i : Fin n) :
    (∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordFirst F (x.1.rotate i)) =
      ∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordFirst F x.1 := by
  let e := bridgeRotateEquiv hn i
  calc
    (∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordFirst F (x.1.rotate i)) =
        ∑' x : bridgeWords n, realWalkWeight ρ (e x).1 * wordFirst F (e x).1 := by
      apply tsum_congr
      intro x
      change realWalkWeight ρ x.1 * wordFirst F (x.1.rotate i) =
        realWalkWeight ρ (x.1.rotate i) * wordFirst F (x.1.rotate i)
      rw [realWalkWeight_rotate]
    _ = _ := e.tsum_eq
      (fun x : bridgeWords n => realWalkWeight ρ x.1 * wordFirst F x.1)

private theorem bridge_additive_eq_nat_mul_first (ρ : ℕ → ℝ) (F : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordAdditive F x.1) =
      (n : ℝ) * (∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordFirst F x.1) := by
  let : Fintype (bridgeWords n) := (finite_bridgeWords hn).fintype
  calc
    (∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordAdditive F x.1) =
        ∑' x : bridgeWords n, ∑ i : Fin n,
          realWalkWeight ρ x.1 * wordFirst F (x.1.rotate i) := by
      apply tsum_congr
      intro x
      have h := wordAdditive_eq_sum_rotate F x.1
      rw [x.2.1] at h
      rw [h, Finset.mul_sum]
    _ = ∑ i : Fin n, ∑' x : bridgeWords n,
          realWalkWeight ρ x.1 * wordFirst F (x.1.rotate i) := by
      rw [Summable.tsum_finsetSum (fun _ _ => summable_of_finite_index _)]
    _ = ∑ _i : Fin n,
          ∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordFirst F x.1 := by
      apply Finset.sum_congr rfl
      intro i _
      exact bridge_first_rotate ρ F hn i
    _ = _ := by simp

private theorem gwAdditive_eq_bridge_first (ρ : ℕ → ℝ) (F : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    gwAdditive ρ F n =
      ∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordFirst F x.1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply mul_left_cancel₀ hn0
  calc
    (n : ℝ) * gwAdditive ρ F n =
        ∑' q : {t : PlaneTree // t.size = n} × Fin n,
          gwWeight ρ q.1.1 * wordAdditive F (q.1.1.increments.rotate q.2) := by
      simp [gwAdditive, tsum_fintype, Finset.mul_sum, Fintype.sum_prod_type,
        treeAdditive_eq_wordAdditive, wordAdditive_rotate]
    _ = ∑' x : List ℤ, Set.indicator (bridgeWords n)
        (fun x => realWalkWeight ρ x * wordAdditive F x) x :=
      tsum_shift_weight_mul ρ n (wordAdditive F)
    _ = ∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordAdditive F x.1 :=
      (tsum_subtype (bridgeWords n) (fun x => realWalkWeight ρ x * wordAdditive F x)).symm
    _ = (n : ℝ) * (∑' x : bridgeWords n,
        realWalkWeight ρ x.1 * wordFirst F x.1) := bridge_additive_eq_nat_mul_first ρ F hn

private theorem summable_countSet_any (n k : ℕ) (G : (Fin n → ℕ) → ℝ) :
    Summable ((countSet n k).indicator G) := by
  apply summable_of_hasFiniteSupport
  refine (finite_countSet n k).subset ?_
  intro ω hω
  by_contra h
  exact hω (Set.indicator_of_notMem h _)

private theorem wordFirst_stepWord (F : ℕ → ℝ) {m : ℕ} (ω : Fin (m + 1) → ℕ) :
    wordFirst F (stepWord ω) = F (ω 0) := by
  simp [wordFirst, stepWord, List.ofFn_succ, degreeOfStep]

private theorem countSet_cons_indicator_first (ρ : ℕ → ℝ) (F : ℕ → ℝ)
    (n k j : ℕ) (η : Fin n → ℕ) :
    (countSet (n + 1) k).indicator (fun ω => (∏ i, ρ (ω i)) * F (ω 0))
        (Fin.cons j η) =
      if j ≤ k then
        F j * ρ j * (countSet n (k - j)).indicator (fun η => ∏ i, ρ (η i)) η
      else 0 := by
  classical
  have hmem : Fin.cons j η ∈ countSet (n + 1) k ↔ j ≤ k ∧ η ∈ countSet n (k - j) := by
    simp only [countSet, Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    omega
  by_cases hj : j ≤ k
  · by_cases hη : η ∈ countSet n (k - j)
    · rw [Set.indicator_of_mem (hmem.mpr ⟨hj, hη⟩), Set.indicator_of_mem hη,
        ite_eq_left hj, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · rw [Set.indicator_of_notMem (fun h => hη ((hmem.mp h).2)),
        Set.indicator_of_notMem hη, ite_eq_left hj, mul_zero]
  · rw [Set.indicator_of_notMem (fun h => hj ((hmem.mp h).1)), ite_eq_right hj]

private theorem bridge_first_eq_sum (ρ : ℕ → ℝ) (F : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (∑' x : bridgeWords n, realWalkWeight ρ x.1 * wordFirst F x.1) =
      ∑ k ∈ Finset.range n, F k * ρ k * walkProb ρ (n - 1) (n - 1 - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one]
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
  have hs : Summable (fun p : ℕ × (Fin m → ℕ) =>
      (countSet (m + 1) m).indicator (fun ω => (∏ i, ρ (ω i)) * F (ω 0)) (e p)) := by
    exact e.summable_iff.mpr
      (summable_countSet_any (m + 1) m (fun ω => (∏ i, ρ (ω i)) * F (ω 0)))
  calc
    (∑' x : bridgeWords (m + 1), realWalkWeight ρ x.1 * wordFirst F x.1) =
        ∑' x : List ℤ, Set.indicator (bridgeWords (m + 1))
          (fun x => realWalkWeight ρ x * wordFirst F x) x :=
      tsum_subtype (bridgeWords (m + 1)) (fun x => realWalkWeight ρ x * wordFirst F x)
    _ = ∑' ω : Fin (m + 1) → ℕ, (countSet (m + 1) m).indicator
        (fun ω => (∏ i, ρ (ω i)) * wordFirst F (stepWord ω)) ω := by
      simpa using tsum_bridgeWords_realWalkWeight_mul ρ hn (wordFirst F)
    _ = ∑' ω : Fin (m + 1) → ℕ, (countSet (m + 1) m).indicator
        (fun ω => (∏ i, ρ (ω i)) * F (ω 0)) ω := by
      apply tsum_congr
      intro ω
      by_cases hω : ω ∈ countSet (m + 1) m
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, wordFirst_stepWord]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    _ = ∑' p : ℕ × (Fin m → ℕ), (countSet (m + 1) m).indicator
        (fun ω => (∏ i, ρ (ω i)) * F (ω 0)) (e p) :=
      (e.tsum_eq (fun ω => (countSet (m + 1) m).indicator
        (fun ω => (∏ i, ρ (ω i)) * F (ω 0)) ω)).symm
    _ = ∑' j : ℕ, ∑' η : Fin m → ℕ, (countSet (m + 1) m).indicator
        (fun ω => (∏ i, ρ (ω i)) * F (ω 0)) (Fin.cons j η) := hs.tsum_prod
    _ = ∑' j : ℕ, if j ≤ m then F j * ρ j * walkProb ρ m (m - j) else 0 := by
      apply tsum_congr
      intro j
      by_cases hj : j ≤ m
      · simp only [hj, ite_true]
        simp_rw [countSet_cons_indicator_first, hj, ite_true]
        rw [tsum_mul_left, ← walkProb_eq_tsum_countSet]
      · simp [hj, countSet_cons_indicator_first]
    _ = ∑ j ∈ Finset.range (m + 1), F j * ρ j * walkProb ρ m (m - j) := by
      rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun j hj => by
        rw [ite_eq_right]
        intro hjm
        exact absurd (Finset.mem_range.mpr (by omega)) hj)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (by simpa using Finset.mem_range.mp hj)]

/-- Both identities in Lemma 6.5, in the real-valued conventions of the project. -/
theorem main (ρ : ℕ → ℝ) :
    (∀ n : ℕ, 1 ≤ n → gwSizeProb ρ n = walkProb ρ n (n - 1) / n) ∧
    (∀ (F : ℕ → ℝ), (∀ k, 0 ≤ F k) → ∀ n : ℕ, 1 ≤ n → 0 < gwSizeProb ρ n →
      gwAdditive ρ F n / gwSizeProb ρ n =
        n * ((∑ k ∈ Finset.range n, F k * ρ k * walkProb ρ (n - 1) (n - 1 - k)) /
          walkProb ρ n (n - 1))) := by
  constructor
  · intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    apply (eq_div_iff hn0).2
    simpa [mul_comm] using nat_mul_gwSizeProb ρ hn
  · intro F _ n hn hpos
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hgw : gwSizeProb ρ n ≠ 0 := ne_of_gt hpos
    rw [gwAdditive_eq_bridge_first ρ F hn, bridge_first_eq_sum ρ F hn,
      ← nat_mul_gwSizeProb ρ hn]
    field_simp [hn0, hgw]

end PercolationLooptrees.Proofs.Lemma6_5
