module

public import PercolationLooptrees.Proofs.Shared.PeelingChain

/-!
# Strong Markov properties of harmonic-tree chains

This file restricts a harmonic tree to the descendants of a reachable state and proves the
corresponding shift formula for its Markov chain.  States outside the root component are inert:
they are excluded from `Below`, and the defensive rerooting in `subtree` is used only there.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Preorder ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory Topology

namespace PercolationLooptrees.Proofs.PeelingChain

variable {E : Type} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

namespace HarmonicTree

def descX3 (S : HarmonicTree E) (e : E) : ℕ → Set E
  | 0 => {e}
  | n + 1 => ⋃ x ∈ descX3 S e n, S.children x

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma mem_descX3_zero {S : HarmonicTree E} {e x : E} :
    x ∈ descX3 S e 0 ↔ x = e := by simp [descX3]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma mem_descX3_succ {S : HarmonicTree E} {e x : E} {n : ℕ} :
    x ∈ descX3 S e (n + 1) ↔ ∃ y ∈ descX3 S e n, x ∈ S.children y := by simp [descX3]

/-- The descendants of `e` (including `e`). -/
def Below (S : HarmonicTree E) (e : E) : Set E :=
  if ∃ k, e ∈ S.reach k then ⋃ n, descX3 S e n else ∅

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma mem_below_of_desc {S : HarmonicTree E} {e x : E} {n : ℕ}
    (he : ∃ k, e ∈ S.reach k) (hx : x ∈ descX3 S e n) : x ∈ S.Below e := by
  rw [Below, ite_eq_left he]
  exact Set.mem_iUnion.mpr ⟨n, hx⟩

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma exists_desc_of_mem_below {S : HarmonicTree E} {e x : E}
    (hx : x ∈ S.Below e) : ∃ n, x ∈ descX3 S e n := by
  by_cases he : ∃ k, e ∈ S.reach k
  · rw [Below, ite_eq_left he] at hx
    exact Set.mem_iUnion.mp hx
  · rw [Below, ite_eq_right he] at hx
    exact hx.elim

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma exists_reach_of_mem_below {S : HarmonicTree E} {e x : E}
    (hx : x ∈ S.Below e) : ∃ k, e ∈ S.reach k := by
  by_cases he : ∃ k, e ∈ S.reach k
  · exact he
  · rw [Below, ite_eq_right he] at hx
    exact hx.elim

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma self_mem_below {S : HarmonicTree E} {e : E} {k : ℕ}
    (he : e ∈ S.reach k) : e ∈ S.Below e :=
  mem_below_of_desc ⟨k, he⟩ (mem_descX3_zero.mpr rfl)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma children_subset_below {S : HarmonicTree E} {e x y : E}
    (hx : x ∈ S.Below e) (hy : y ∈ S.children x) : y ∈ S.Below e := by
  obtain ⟨n, hn⟩ := exists_desc_of_mem_below hx
  exact mem_below_of_desc (exists_reach_of_mem_below hx) (mem_descX3_succ.mpr ⟨x, hn, hy⟩)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma descX3_reach {S : HarmonicTree E} {e x : E} {k n : ℕ}
    (he : e ∈ S.reach k) (hx : x ∈ descX3 S e n) : x ∈ S.reach (k + n) := by
  induction n generalizing x with
  | zero => simpa [mem_descX3_zero.mp hx] using he
  | succ n ih =>
      obtain ⟨y, hy, hxy⟩ := mem_descX3_succ.mp hx
      have hy' := ih hy
      have : x ∈ S.reach ((k + n) + 1) := mem_reach_succ.mpr ⟨y, hy', hxy⟩
      simpa [Nat.add_assoc] using this

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma not_mem_descX3_succ_self {S : HarmonicTree E} {e : E} {k n : ℕ}
    (he : e ∈ S.reach k) (hn : e ∈ descX3 S e (n + 1)) : False := by
  have h := reach_unique (descX3_reach he hn) he
  omega

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma not_mem_children_of_below {S : HarmonicTree E} {e x : E} {k : ℕ}
    (hk : e ∈ S.reach k) (hx : x ∈ S.Below e) : e ∉ S.children x := by
  intro he
  obtain ⟨n, hn⟩ := exists_desc_of_mem_below hx
  have hd : e ∈ descX3 S e (n + 1) := mem_descX3_succ.mpr ⟨x, hn, he⟩
  exact not_mem_descX3_succ_self hk hd


omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma below_of_child_below {S : HarmonicTree E} {e x y : E}
    (hy : y ∈ S.Below e) (hne : y ≠ e) (hchild : y ∈ S.children x) : x ∈ S.Below e := by
  obtain ⟨n, hn⟩ := exists_desc_of_mem_below hy
  cases n with
  | zero => exact (hne (mem_descX3_zero.mp hn)).elim
  | succ n =>
      obtain ⟨z, hz, hzy⟩ := mem_descX3_succ.mp hn
      have hzx : z = x := parent_unique hzy hchild
      subst z
      exact mem_below_of_desc (exists_reach_of_mem_below hy) hz

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
def subtreeCoreX3 (S : HarmonicTree E) (e : E) (he : S.weight e ≠ 0)
    (hr : ∃ k, e ∈ S.reach k) : HarmonicTree E where
  root := e
  children x := S.children x \ {e}
  weight x := if x ∈ S.Below e then S.weight x / S.weight e else 0
  weight_root := by
    obtain ⟨k, hk⟩ := hr
    simp only [ite_eq_left (self_mem_below hk)]
    exact ENNReal.div_self he (S.weight_ne_top e)
  weight_ne_top x := by
    by_cases hx : x ∈ S.Below e
    · simp only [ite_eq_left hx]
      exact ENNReal.div_ne_top (S.weight_ne_top x) he
    · simp [hx]
  harmonic x := by
    by_cases hx : x ∈ S.Below e
    · have hdiff : S.children x \ {e} = S.children x := by
        obtain ⟨k, hk⟩ := hr
        exact Set.sdiff_singleton_eq_self (not_mem_children_of_below hk hx)
      have hsum : (∑' y : S.children x, S.weight y / S.weight e) =
          S.weight x / S.weight e := by
        simp only [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, S.harmonic]
      rw [hdiff]
      calc
        (∑' y : ↥(S.children x), if y.1 ∈ S.Below e then S.weight y / S.weight e else 0) =
            ∑' y : S.children x, S.weight y / S.weight e := by
          apply tsum_congr
          intro y
          rw [ite_eq_left (children_subset_below hx y.2)]
        _ = S.weight x / S.weight e := hsum
        _ = if x ∈ S.Below e then S.weight x / S.weight e else 0 := by rw [ite_eq_left hx]
    · have hsum : ∑' y : ↥(S.children x \ {e}),
          (if y.1 ∈ S.Below e then S.weight y.1 / S.weight e else 0) = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro y
        have hy : y.1 ∉ S.Below e := by
          intro hye
          exact hx (below_of_child_below hye y.2.2 y.2.1)
        rw [ite_eq_right hy]
      rw [hsum, ite_eq_right hx]
  disjoint x₁ x₂ hne := (S.disjoint x₁ x₂ hne).mono Set.sdiff_subset Set.sdiff_subset
  root_not_mem x := by simp


omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
def rerootChildrenX3 (S : HarmonicTree E) (e x : E) : Set E :=
  if x = e then S.children S.root else if ∃ k, x ∈ S.reach (k + 1) then S.children x else ∅

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
def rerootWeightX3 (S : HarmonicTree E) (e x : E) : ℝ≥0∞ :=
  if x = e then 1 else if ∃ k, x ∈ S.reach (k + 1) then S.weight x else 0

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma rerootWeight_of_mem_children {S : HarmonicTree E} {e x y : E}
    (hr : ∀ k, e ∉ S.reach k) (hy : y ∈ rerootChildrenX3 S e x) :
    rerootWeightX3 S e y = S.weight y := by
  by_cases hx : x = e
  · subst x
    rw [rerootChildrenX3, ite_eq_left rfl] at hy
    have hy' : y ∈ S.reach 1 := mem_reach_succ.mpr ⟨S.root, mem_reach_zero.mpr rfl, hy⟩
    have hyr : ∃ k, y ∈ S.reach (k + 1) := ⟨0, hy'⟩
    have hye : y ≠ e := fun h => hr 1 (h ▸ hy')
    simp [rerootWeightX3, hye, hyr]
  · rw [rerootChildrenX3, ite_eq_right hx] at hy
    by_cases hxr : ∃ k, x ∈ S.reach (k + 1)
    · rw [ite_eq_left hxr] at hy
      obtain ⟨k, hk⟩ := hxr
      have hyr : ∃ l, y ∈ S.reach (l + 1) := ⟨k + 1, by
        simpa [Nat.add_assoc] using mem_reach_succ.mpr ⟨x, hk, hy⟩⟩
      have hye : y ≠ e := by
        rintro rfl
        obtain ⟨l, hl⟩ := hyr
        exact hr (l + 1) hl
      simp [rerootWeightX3, hye, hyr]
    · rw [ite_eq_right hxr] at hy
      exact hy.elim

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma mem_children_rerootParent {S : HarmonicTree E} {e x y : E}
    (hy : y ∈ rerootChildrenX3 S e x) : y ∈ S.children (if x = e then S.root else x) := by
  by_cases hx : x = e
  · simpa [rerootChildrenX3, hx] using hy
  · by_cases hxr : ∃ k, x ∈ S.reach (k + 1)
    · simpa [rerootChildrenX3, hx, hxr] using hy
    · simp [rerootChildrenX3, hx, hxr] at hy

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma reach_succ_of_ne_of_mem_rerootChildren {S : HarmonicTree E} {e x y : E}
    (hx : x ≠ e) (hy : y ∈ rerootChildrenX3 S e x) : ∃ k, x ∈ S.reach (k + 1) := by
  by_contra hxr
  simp [rerootChildrenX3, hx, hxr] at hy

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma ne_root_of_mem_rerootChildren {S : HarmonicTree E} {e x y : E}
    (hx : x ≠ e) (hy : y ∈ rerootChildrenX3 S e x) : x ≠ S.root := by
  obtain ⟨k, hk⟩ := reach_succ_of_ne_of_mem_rerootChildren hx hy
  rintro rfl
  obtain ⟨z, _, hz⟩ := mem_reach_succ.mp hk
  exact S.root_not_mem z hz

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
def rerootCoreX3 (S : HarmonicTree E) (e : E) (hr : ∀ k, e ∉ S.reach k) :
    HarmonicTree E where
  root := e
  children := rerootChildrenX3 S e
  weight := rerootWeightX3 S e
  weight_root := by simp [rerootWeightX3]
  weight_ne_top x := by
    by_cases hx : x = e
    · simp [rerootWeightX3, hx]
    · by_cases hxr : ∃ k, x ∈ S.reach (k + 1)
      · simp [rerootWeightX3, hx, hxr, S.weight_ne_top]
      · simp [rerootWeightX3, hx, hxr]
  harmonic x := by
    by_cases hx : x = e
    · subst x
      have hc : rerootChildrenX3 S e e = S.children S.root := by simp [rerootChildrenX3]
      rw [hc, rerootWeightX3, ite_eq_left rfl]
      calc
        (∑' y : ↥(S.children S.root), rerootWeightX3 S e y.1) =
            ∑' y : ↥(S.children S.root), S.weight y.1 := by
          apply tsum_congr
          intro y
          apply rerootWeight_of_mem_children hr
          rw [hc]
          exact y.2
        _ = 1 := (S.harmonic S.root).trans S.weight_root
    · by_cases hxr : ∃ k, x ∈ S.reach (k + 1)
      · have hc : rerootChildrenX3 S e x = S.children x := by simp [rerootChildrenX3, hx, hxr]
        rw [hc, rerootWeightX3, ite_eq_right hx, ite_eq_left hxr]
        calc
          (∑' y : ↥(S.children x), rerootWeightX3 S e y.1) =
              ∑' y : ↥(S.children x), S.weight y.1 := by
            apply tsum_congr
            intro y
            apply rerootWeight_of_mem_children hr
            rw [hc]
            exact y.2
          _ = S.weight x := S.harmonic x
      · simp [rerootChildrenX3, rerootWeightX3, hx, hxr]
  disjoint x₁ x₂ hne := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    have hp := parent_unique (mem_children_rerootParent hy₁) (mem_children_rerootParent hy₂)
    by_cases hx₁ : x₁ = e <;> by_cases hx₂ : x₂ = e
    · exact hx₁.trans hx₂.symm
    · subst x₁
      simp only [ite_eq_right hx₂] at hp
      exact (ne_root_of_mem_rerootChildren hx₂ hy₂ hp.symm).elim
    · subst x₂
      simp only [ite_eq_right hx₁] at hp
      exact (ne_root_of_mem_rerootChildren hx₁ hy₁ hp).elim
    · simpa [hx₁, hx₂] using hp
  root_not_mem x hx := by
    have hy := mem_children_rerootParent hx
    split_ifs at hy with h
    · exact hr 1 (mem_reach_succ.mpr ⟨S.root, mem_reach_zero.mpr rfl, hy⟩)
    · obtain ⟨k, hk⟩ := reach_succ_of_ne_of_mem_rerootChildren h hx
      exact hr (k + 2) (by simpa [Nat.add_assoc] using mem_reach_succ.mpr ⟨x, hk, hy⟩)

/-- The chain started at `e`: weights `weight / weight e` below `e`, `0` elsewhere. -/
def subtree (S : HarmonicTree E) (e : E) (_he : S.weight e ≠ 0) : HarmonicTree E := by
  classical
  by_cases hr : ∃ k, e ∈ S.reach k
  · exact subtreeCoreX3 S e _he hr
  · exact rerootCoreX3 S e (fun k hk => hr ⟨k, hk⟩)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem subtree_root (S : HarmonicTree E) (e : E) (he : S.weight e ≠ 0) :
    (S.subtree e he).root = e := by
  classical
  by_cases hr : ∃ k, e ∈ S.reach k <;> simp [subtree, hr, subtreeCoreX3, rerootCoreX3]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem subtree_children (S : HarmonicTree E) (e : E) (he : S.weight e ≠ 0)
    {e' : E} (h' : e' ∈ S.Below e) : (S.subtree e he).children e' = S.children e' := by
  classical
  obtain ⟨k, hk⟩ := exists_reach_of_mem_below h'
  have hr : ∃ k, e ∈ S.reach k := ⟨k, hk⟩
  simp only [subtree, dite_eq_left hr, subtreeCoreX3]
  exact Set.sdiff_singleton_eq_self (not_mem_children_of_below hk h')


omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma reach_subtreeX3 {S : HarmonicTree E} {e : E} (he : S.weight e ≠ 0) {k n : ℕ}
    (hk : e ∈ S.reach k) {x : E} (hx : x ∈ (S.subtree e he).reach n) :
    x ∈ S.Below e ∧ x ∈ S.reach (k + n) := by
  induction n generalizing x with
  | zero =>
      have hxe : x = e := (mem_reach_zero.mp hx).trans (subtree_root S e he)
      subst x
      rw [subtree_root S e he]
      simp only [Nat.add_zero]
      exact ⟨self_mem_below hk, hk⟩
  | succ n ih =>
      obtain ⟨y, hy, hxy⟩ := mem_reach_succ.mp hx
      obtain ⟨hyB, hyR⟩ := ih hy
      rw [subtree_children S e he hyB] at hxy
      constructor
      · exact children_subset_below hyB hxy
      · have : x ∈ S.reach ((k + n) + 1) := mem_reach_succ.mpr ⟨y, hyR, hxy⟩
        simpa [Nat.add_assoc] using this

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma subtree_weight_of_belowX3 {S : HarmonicTree E} {e x : E} (he : S.weight e ≠ 0)
    (hx : x ∈ S.Below e) : (S.subtree e he).weight x = S.weight x / S.weight e := by
  obtain ⟨k, hk⟩ := exists_reach_of_mem_below hx
  simp [subtree, show ∃ k, e ∈ S.reach k from ⟨k, hk⟩, subtreeCoreX3, hx]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma shift_goodX3 {S : HarmonicTree E} {e : E} (he : S.weight e ≠ 0) {k : ℕ}
    (hk : e ∈ S.reach k) {ω : ℕ → E}
    (hω : ∀ j, ω j ∈ S.reach j ∧ ω (j + 1) ∈ S.children (ω j)) (hωe : ω k = e) :
    (fun j => ω (k + j)) 0 = (S.subtree e he).root ∧
      ∀ j, (fun j => ω (k + j)) j ∈ (S.subtree e he).reach j ∧
        (fun j => ω (k + j)) (j + 1) ∈
          (S.subtree e he).children ((fun j => ω (k + j)) j) := by
  have haux : ∀ j, ω (k + j) ∈ S.Below e ∧ ω (k + j) ∈ (S.subtree e he).reach j := by
    intro j
    induction j with
    | zero =>
        have hbe : e ∈ S.Below e := self_mem_below hk
        simpa [hωe, subtree_root S e he] using And.intro hbe (mem_reach_zero.mpr (subtree_root S e he).symm)
    | succ j ih =>
        have hsc : ω (k + (j + 1)) ∈ S.children (ω (k + j)) := by
          simpa [Nat.add_assoc] using (hω (k + j)).2
        have htc : ω (k + (j + 1)) ∈ (S.subtree e he).children (ω (k + j)) := by
          rw [subtree_children S e he ih.1]
          exact hsc
        exact ⟨children_subset_below ih.1 hsc, mem_reach_succ.mpr ⟨ω (k + j), ih.2, htc⟩⟩
  constructor
  · simpa [hωe] using (subtree_root S e he).symm
  · intro j
    refine ⟨(haux j).2, ?_⟩
    rw [subtree_children S e he (haux j).1]
    simpa [Nat.add_assoc] using (hω (k + j)).2

/-- A finite path cylinder on infinite state sequences. -/
def pathCylinderX3 (n : ℕ) (x : ℕ → E) : Set (ℕ → E) := {ω | ∀ j ≤ n, ω j = x j}

omit [Countable E] in
lemma measurableSet_pathCylinderX3 (n : ℕ) (x : ℕ → E) :
    MeasurableSet (pathCylinderX3 n x) := by
  rw [show pathCylinderX3 n x = ⋂ j : Finset.Iic n, {ω : ℕ → E | ω j.1 = x j.1} by
    ext ω
    simp [pathCylinderX3]]
  apply MeasurableSet.iInter
  intro j
  change MeasurableSet ((fun ω : ℕ → E => ω j.1) ⁻¹' {x j.1})
  exact (measurable_pi_apply j.1) (measurableSet_singleton (x j.1))

lemma chain_pathCylinderX3 (S : HarmonicTree E) (n : ℕ) (x : ℕ → E) :
    S.chain (pathCylinderX3 n x) = if x 0 = S.root ∧ ∀ j < n, x (j + 1) ∈ S.children (x j) then
      S.weight (x n) else 0 := by
  by_cases hp : x 0 = S.root ∧ ∀ j < n, x (j + 1) ∈ S.children (x j)
  · rw [ite_eq_left hp]
    have hxreach : x n ∈ S.reach n := by
      induction n with
      | zero => exact mem_reach_zero.mpr hp.1
      | succ n ih =>
          apply mem_reach_succ.mpr ⟨x n, ?_, hp.2 n (Nat.lt_succ_self n)⟩
          exact ih ⟨hp.1, fun j hj => hp.2 j (hj.trans (Nat.lt_succ_self n))⟩
    calc
      S.chain (pathCylinderX3 n x) = S.chain {ω | ω n = x n} := by
        apply measure_congr
        filter_upwards [ae_children S] with ω hω
        apply propext
        constructor
        · intro h
          exact h n le_rfl
        · intro h j hj
          have hpre : ∀ j ≤ n, x j = ω j := path_prefix_eq hω.1 (fun l => (hω.2 l).2)
            hp.1 h.symm (fun l hl => hp.2 l hl)
          exact (hpre j hj).symm
      _ = S.weight (x n) := chain_apply S hxreach
  · rw [ite_eq_right hp]
    apply measure_mono_null (show pathCylinderX3 n x ⊆
        {ω | ω 0 = S.root ∧ ∀ k, ω k ∈ S.reach k ∧ ω (k + 1) ∈ S.children (ω k)}ᶜ from ?_)
      (ae_iff.mp (ae_children S))
    intro ω hω hgood
    apply hp
    constructor
    · exact (hω 0 (Nat.zero_le n)).symm.trans hgood.1
    · intro j hj
      rw [← hω j hj.le, ← hω (j + 1) (Nat.succ_le_of_lt hj)]
      exact (hgood.2 j).2

/-- The cylinders used for finite-measure extensionality. -/
def pathCylindersX3 (_S : HarmonicTree E) : Set (Set (ℕ → E)) :=
  {A | A = ∅ ∨ ∃ (n : ℕ) (x : ℕ → E), A = pathCylinderX3 n x}

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma isPiSystem_pathCylindersX3 (S : HarmonicTree E) : IsPiSystem (pathCylindersX3 S) := by
  rintro A hA B hB hAB
  rcases hA with rfl | ⟨n, x, rfl⟩ <;> rcases hB with rfl | ⟨m, y, rfl⟩
  · simp at hAB
  · simp at hAB
  · simp at hAB
  · obtain ⟨ω, hωx, hωy⟩ := hAB
    by_cases hnm : n ≤ m
    · right
      refine ⟨m, y, ?_⟩
      have hxy : ∀ j ≤ n, x j = y j := fun j hj => (hωx j hj).symm.trans (hωy j (hj.trans hnm))
      ext ν
      simp only [pathCylinderX3, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨fun j hj => (h j (hj.trans hnm)).trans (hxy j hj).symm, h⟩
    · right
      refine ⟨n, x, ?_⟩
      have hmn : m ≤ n := Nat.le_of_not_ge hnm
      have hxy : ∀ j ≤ m, y j = x j := fun j hj => (hωy j hj).symm.trans (hωx j (hj.trans hmn))
      ext ν
      simp only [pathCylinderX3, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, fun j hj => (h j (hj.trans hmn)).trans (hxy j hj).symm⟩

lemma generateFrom_pathCylindersX3 (S : HarmonicTree E) :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → E)) =
      MeasurableSpace.generateFrom (pathCylindersX3 S) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_eq_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have heq : (fun ω : ℕ → E => ω i) ⁻¹' s = ⋃ a : s, {ω : ℕ → E | ω i = a.1} := by
      ext ω
      simp
    rw [heq]
    apply MeasurableSet.iUnion
    intro a
    let P := {x : (Π _ : Finset.Iic i, E) // x ⟨i, Finset.mem_Iic.mpr le_rfl⟩ = a.1}
    let extend (x : Π _ : Finset.Iic i, E) : ℕ → E := fun j =>
      if hj : j ≤ i then x ⟨j, Finset.mem_Iic.mpr hj⟩ else S.root
    have hc : {ω : ℕ → E | ω i = a.1} = ⋃ x : P, pathCylinderX3 i (extend x.1) := by
      ext ω
      simp only [pathCylinderX3, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro h
        let x : Π _ : Finset.Iic i, E := fun j => ω j.1
        have hx : x ⟨i, Finset.mem_Iic.mpr le_rfl⟩ = a.1 := h
        refine ⟨⟨x, hx⟩, ?_⟩
        intro j hj
        simp [extend, x, hj]
      · rintro ⟨x, hx⟩
        have hi := hx i le_rfl
        simp only [extend, dite_eq_left le_rfl] at hi
        exact hi.trans x.2
    rw [hc]
    apply MeasurableSet.iUnion
    intro x
    exact MeasurableSpace.GenerateMeasurable.basic _ (Or.inr ⟨i, extend x.1, rfl⟩)
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro A (rfl | ⟨n, x, rfl⟩)
    · change MeasurableSet[MeasurableSpace.pi] ∅
      exact MeasurableSet.empty
    · change MeasurableSet[MeasurableSpace.pi] (pathCylinderX3 n x)
      exact measurableSet_pathCylinderX3 n x

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
lemma eq_time_of_descX3 {S : HarmonicTree E} {e x : E} {k n : ℕ}
    {ω : ℕ → E} (hx : x ∈ descX3 S e n)
    (hω : ∀ j, ω (j + 1) ∈ S.children (ω j)) (hend : ω (k + n) = x) : ω k = e := by
  induction n generalizing x with
  | zero => simpa using hend.trans (mem_descX3_zero.mp hx)
  | succ n ih =>
      obtain ⟨y, hy, hxy⟩ := mem_descX3_succ.mp hx
      have hnext : ω ((k + n) + 1) ∈ S.children y := by
        rw [show k + (n + 1) = (k + n) + 1 by omega] at hend
        rw [hend]
        exact hxy
      have hprev : ω (k + n) = y := parent_unique (by simpa [Nat.add_assoc] using hω (k + n)) hnext
      exact ih hy hprev

lemma chain_shift_pathCylinderX3 (S : HarmonicTree E) {k : ℕ} {e : E} (hk : e ∈ S.reach k)
    (he : S.weight e ≠ 0) (n : ℕ) (x : ℕ → E) :
    S.chain ({ω | ω k = e} ∩ (fun ω j => ω (k + j)) ⁻¹' pathCylinderX3 n x) =
      S.weight e * (S.subtree e he).chain (pathCylinderX3 n x) := by
  by_cases hp : x 0 = (S.subtree e he).root ∧ ∀ j < n, x (j + 1) ∈ (S.subtree e he).children (x j)
  · have hxT : x n ∈ (S.subtree e he).reach n := by
      induction n with
      | zero => exact mem_reach_zero.mpr hp.1
      | succ n ih =>
          exact mem_reach_succ.mpr ⟨x n,
            ih ⟨hp.1, fun j hj => hp.2 j (hj.trans (Nat.lt_succ_self n))⟩,
            hp.2 n (Nat.lt_succ_self n)⟩
    obtain ⟨hxB, hxS⟩ := reach_subtreeX3 he hk hxT
    have hleft : S.chain ({ω | ω k = e} ∩ (fun ω j => ω (k + j)) ⁻¹' pathCylinderX3 n x) =
        S.chain {ω | ω (k + n) = x n} := by
      apply measure_congr
      filter_upwards [ae_children S] with ω hω
      apply propext
      constructor
      · rintro ⟨hωe, hxc⟩
        exact hxc n le_rfl
      · intro hend
        obtain ⟨l, hl⟩ := exists_desc_of_mem_below hxB
        have hkx := descX3_reach hk hl
        have hlk : k + l = k + n := reach_unique hkx (hend ▸ hxS)
        have hln : l = n := Nat.add_left_cancel hlk
        subst l
        have hωe : ω k = e := eq_time_of_descX3 hl (fun j => (hω.2 j).2) hend
        have hgood := shift_goodX3 he hk (fun l => hω.2 l) hωe
        have hpre : ∀ j ≤ n, x j = ω (k + j) := path_prefix_eq hgood.1 (fun j => (hgood.2 j).2) hp.1 hend.symm
          (fun l hl => hp.2 l hl)
        exact ⟨hωe, fun j hj => (hpre j hj).symm⟩
    rw [hleft, chain_apply S hxS, chain_pathCylinderX3, ite_eq_left hp,
      subtree_weight_of_belowX3 he hxB, ENNReal.mul_div_cancel he (S.weight_ne_top e)]
  · have hzero : S.chain ({ω | ω k = e} ∩ (fun ω j => ω (k + j)) ⁻¹' pathCylinderX3 n x) = 0 := by
      apply measure_mono_null (show ({ω : ℕ → E | ω k = e} ∩
          (fun ω j => ω (k + j)) ⁻¹' pathCylinderX3 n x) ⊆
          {ω | ω 0 = S.root ∧ ∀ k, ω k ∈ S.reach k ∧ ω (k + 1) ∈ S.children (ω k)}ᶜ from ?_)
        (ae_iff.mp (ae_children S))
      rintro ω ⟨hωe, hxc⟩ hω
      apply hp
      have hgood := shift_goodX3 he hk (fun l => hω.2 l) hωe
      have hstart : ω (k + 0) = (S.subtree e he).root := hgood.1
      refine ⟨(hxc 0 (Nat.zero_le n)).symm.trans hstart, ?_⟩
      intro j hj
      rw [← hxc j hj.le, ← hxc (j + 1) hj]
      exact (hgood.2 j).2
    rw [hzero, chain_pathCylinderX3, ite_eq_right hp, mul_zero]

theorem chain_shift (S : HarmonicTree E) {k : ℕ} {e : E} (hk : e ∈ S.reach k)
    (he : S.weight e ≠ 0) (A : Set (ℕ → E)) (hA : MeasurableSet A) :
    S.chain ({ω | ω k = e} ∩ (fun ω n => ω (k + n)) ⁻¹' A) =
      S.weight e * (S.subtree e he).chain A := by
  let _ := isProbabilityMeasure_chain S
  let _ := isProbabilityMeasure_chain (S.subtree e he)
  have hshift : Measurable (fun (ω : ℕ → E) n => ω (k + n)) := by
    exact Measurable.of_eval fun n => measurable_pi_apply (k + n)
  let μ := (S.chain.restrict {ω | ω k = e}).map (fun ω n => ω (k + n))
  let ν := S.weight e • (S.subtree e he).chain
  have happly (B : Set (ℕ → E)) (hB : MeasurableSet B) : μ B =
      S.chain ({ω | ω k = e} ∩ (fun ω n => ω (k + n)) ⁻¹' B) := by
    rw [show μ B = (S.chain.restrict {ω | ω k = e}) ((fun ω n => ω (k + n)) ⁻¹' B) from
      Measure.map_apply hshift hB]
    rw [Measure.restrict_apply (hshift hB)]
    congr 1
    exact Set.inter_comm _ _
  have hμν : μ = ν := by
    apply MeasureTheory.ext_of_generate_finite (pathCylindersX3 S)
      (generateFrom_pathCylindersX3 S) (isPiSystem_pathCylindersX3 S)
    · intro B hB
      rcases hB with rfl | ⟨n, x, rfl⟩
      · simp
      · calc
          μ (pathCylinderX3 n x) = S.chain ({ω | ω k = e} ∩
              (fun ω j => ω (k + j)) ⁻¹' pathCylinderX3 n x) :=
            happly _ (measurableSet_pathCylinderX3 n x)
          _ = S.weight e * (S.subtree e he).chain (pathCylinderX3 n x) :=
            chain_shift_pathCylinderX3 S hk he n x
          _ = ν (pathCylinderX3 n x) := by simp [ν]
    · calc
        μ Set.univ = S.chain {ω | ω k = e} := by rw [happly Set.univ MeasurableSet.univ]; simp
        _ = S.weight e * (S.subtree e he).chain Set.univ := by rw [chain_apply S hk, measure_univ, mul_one]
        _ = ν Set.univ := by simp [ν]
  calc
    _ = μ A := (happly A hA).symm
    _ = ν A := congrArg (fun ρ : Measure (ℕ → E) => ρ A) hμν
    _ = _ := by simp [ν]


lemma measurableSet_exists_memX3 (G : Set E) : MeasurableSet {ω : ℕ → E | ∃ n, ω n ∈ G} := by
  rw [show {ω : ℕ → E | ∃ n, ω n ∈ G} = ⋃ n, (fun ω : ℕ → E => ω n) ⁻¹' G by ext; simp]
  exact MeasurableSet.iUnion fun n => (measurable_pi_apply n) MeasurableSet.of_discrete

theorem ae_exists_mem_of_firstHit (S : HarmonicTree E) (G H : Set E)
    (hG : ∀ᵐ ω ∂S.chain, ∃ k, ω k ∈ G)
    (hGH : ∀ k (e : E), e ∈ S.firstHit G k → ∀ he : S.weight e ≠ 0,
      ∀ᵐ ω ∂(S.subtree e he).chain, ∃ n, ω n ∈ H) :
    ∀ᵐ ω ∂S.chain, ∃ k, ω k ∈ H := by
  let A : Set (ℕ → E) := {ω | ∃ n, ω n ∈ H}
  have hA : MeasurableSet A := measurableSet_exists_memX3 H
  rw [ae_iff]
  change S.chain Aᶜ = 0
  have hzero (e : S.FirstHitState G) : S.chain (S.hitCylinder G e ∩
      (fun ω n => ω (S.hitTime G e + n)) ⁻¹' Aᶜ) = 0 := by
    by_cases he : S.weight e.1 = 0
    · have hbad : S.chain {ω | S.weight (ω (S.hitTime G e)) = 0} = 0 := by
        simpa only [Set.compl_ofPred, not_not] using
          ae_iff.mp (ae_weight_ne_zero S (S.hitTime G e))
      apply measure_mono_null (show S.hitCylinder G e ∩
          (fun ω n => ω (S.hitTime G e + n)) ⁻¹' Aᶜ ⊆
          {ω | S.weight (ω (S.hitTime G e)) = 0} from ?_) hbad
      intro ω hω
      have hcur : ω (S.hitTime G e) = e.1 := hω.1
      change S.weight (ω (S.hitTime G e)) = 0
      rw [hcur]
      exact he
    · have hfuture : (S.subtree e.1 he).chain Aᶜ = 0 :=
        ae_iff.mp (hGH (S.hitTime G e) e.1 (hitTime_spec S G e) he)
      change S.chain ({ω | ω (S.hitTime G e) = e.1} ∩
        (fun ω n => ω (S.hitTime G e + n)) ⁻¹' Aᶜ) = 0
      rw [chain_shift S (hitTime_spec S G e).1 he Aᶜ hA.compl, hfuture, mul_zero]
  have hle : Aᶜ ≤ᵐ[S.chain] ⋃ e : S.FirstHitState G, S.hitCylinder G e ∩
      (fun ω n => ω (S.hitTime G e + n)) ⁻¹' Aᶜ := by
    filter_upwards [hG, exists_mem_ae_iUnion_hitCylinder S G] with ω hωG hhit
    intro hωA
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp (hhit.mp hωG)
    refine Set.mem_iUnion.mpr ⟨e, he, ?_⟩
    change ¬∃ n, ω (S.hitTime G e + n) ∈ H
    intro hh
    change ¬∃ n, ω n ∈ H at hωA
    obtain ⟨n, hn⟩ := hh
    exact hωA ⟨S.hitTime G e + n, hn⟩
  apply le_antisymm ?_ bot_le
  calc
    S.chain Aᶜ ≤ S.chain (⋃ e : S.FirstHitState G, S.hitCylinder G e ∩
        (fun ω n => ω (S.hitTime G e + n)) ⁻¹' Aᶜ) := measure_mono_ae hle
    _ = 0 := measure_iUnion_null hzero


/-- Uniform entrance below a reachable state, in the form used by the peeling exhaustion. -/
theorem ae_exists_mem_of_uniform_below_of_reach (S : HarmonicTree E) {k : ℕ} {e : E}
    (hk : e ∈ S.reach k) (he : S.weight e ≠ 0) (G : Set E) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hG : ∀ e' ∈ S.Below e, e' ∉ G →
      c * S.weight e' ≤ ∑' e'' : ↥(S.children e' ∩ G), S.weight e'') :
    ∀ᵐ ω ∂(S.subtree e he).chain, ∃ n, ω n ∈ G := by
  apply ae_exists_mem_of_uniform (S.subtree e he) G hc
  intro n x hx hxG
  obtain ⟨hxB, _⟩ := reach_subtreeX3 he hk hx
  rw [subtree_children S e he hxB, subtree_weight_of_belowX3 he hxB]
  have hsum : (∑' y : ↥(S.children x ∩ G), (S.subtree e he).weight y.1) =
      (∑' y : ↥(S.children x ∩ G), S.weight y.1) / S.weight e := by
    calc
      (∑' y : ↥(S.children x ∩ G), (S.subtree e he).weight y.1) =
          ∑' y : ↥(S.children x ∩ G), S.weight y.1 / S.weight e := by
        apply tsum_congr
        intro y
        exact subtree_weight_of_belowX3 he (children_subset_below hxB y.2.1)
      _ = (∑' y : ↥(S.children x ∩ G), S.weight y.1) / S.weight e := by
        simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [hsum]
  simpa only [div_eq_mul_inv, mul_assoc] using
    mul_le_mul_left (hG x hxB hxG) (S.weight e)⁻¹

end HarmonicTree
end PercolationLooptrees.Proofs.PeelingChain
