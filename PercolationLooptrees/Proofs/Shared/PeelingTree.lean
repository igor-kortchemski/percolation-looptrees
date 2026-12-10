module

public import PercolationLooptrees.Proofs.Shared.PeelingHistory
public import PercolationLooptrees.Proofs.Shared.PeelingChain
public import PercolationLooptrees.Proofs.Shared.Harmonic
public import PercolationLooptrees.Proofs.Shared.Enumeration
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# The harmonic tree of peeling histories

This module assembles the peeling history into a harmonic tree, using the harmonic identity for
`Cp` and the critical simple-boundary filling partition.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter Set Topology
open scoped BigOperators ENNReal

namespace PercolationLooptrees.Peeling

open PercolationLooptrees

local notation "SBT" => SimpleBoundaryTriangulation

private abbrev StepEncoding : Type :=
  ℕ ⊕ (ℕ × ℕ × Bool × (Σ x q : ℕ, SBT x q))

private def stepEquiv : Step ≃ StepEncoding where
  toFun
    | .grow k => .inl k
    | .split k a b x q V => .inr (k, a, b, ⟨x, q, V⟩)
  invFun
    | .inl k => .grow k
    | .inr (k, a, b, ⟨x, q, V⟩) => .split k a b x q V
  left_inv s := by cases s <;> rfl
  right_inv
    | .inl k => rfl
    | .inr (k, a, b, ⟨x, q, V⟩) => rfl

private lemma stepEquiv_symm_inl (k : ℕ) :
    stepEquiv.symm (.inl k) = Step.grow k := rfl

private lemma stepEquiv_symm_inr (k a : ℕ) (b : Bool) (x q : ℕ) (V : SBT x q) :
    stepEquiv.symm (.inr (k, a, b, ⟨x, q, V⟩)) = Step.split k a b x q V := rfl

instance : Countable Step := by
  let _ (x q : ℕ) : Finite (SBT x q) := finite_simpleBoundaryTriangulation x q
  let _ : Countable StepEncoding := by
      infer_instance
  exact Countable.of_equiv StepEncoding stepEquiv.symm

instance : MeasurableSpace History := ⊤

instance : DiscreteMeasurableSpace History := inferInstance

/-- `π h = r_c^{cost} C_{perim} / C_1` on histories following the rule, `0` otherwise. -/
def peelWeight (rule : History → ℕ) (h : History) : ℝ≥0∞ := by
  classical
  exact if History.Follows rule h then
    ENNReal.ofReal (rc ^ History.cost h * Cp (History.perim h) / Cp 1) else 0

def peelChildren (rule : History → ℕ) (h : History) : Set History :=
  {h' | History.Follows rule h ∧ ∃ s : Step, h' = s :: h ∧ s.ValidAt (History.perim h) ∧
    s.pos = rule h}

private lemma rc_pos : 0 < rc := by
  rw [rc]
  positivity

private lemma rc_nonneg : 0 ≤ rc := rc_pos.le

private lemma historyChildFollows {rule : History → ℕ} {h h' : History}
    (hh' : h' ∈ peelChildren rule h) : History.Follows rule h' := by
  rcases hh'.2 with ⟨s, rfl, hs, hpos⟩
  exact ⟨hh'.1, hs, hpos⟩

private def stepMass (p : ℕ) (s : Step) : ℝ≥0∞ :=
  ENNReal.ofReal (rc ^ s.cost * Cp (s.perimAfter p))

private lemma split_data_sum (p a : ℕ) (b : Bool) :
    (∑' x : ℕ, ∑' q : ℕ, ∑' _V : SBT x q,
      if q = (if b then p - a else a + 1) then
        ENNReal.ofReal (rc ^ x * Cp (if b then a + 1 else p - a)) else 0) =
      criticalFillingPartition (if b then p - a else a + 1) *
        ENNReal.ofReal (Cp (if b then a + 1 else p - a)) := by
  classical
  have hrc : ENNReal.ofReal rc = (criticalExposureRadius : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_criticalExposureRadius, rc]
  have hfill (q : ℕ) :
      (∑' x : ℕ, (w x q : ℝ≥0∞) * ENNReal.ofReal rc ^ x) =
        criticalFillingPartition q := by
    rw [criticalFillingPartition_eq_tsum_count]
    apply tsum_congr
    intro x
    rw [simpleBoundaryTriangulationCount_def, hrc]
    rfl
  calc
    _ = ∑' x : ℕ, ∑' q : ℕ,
        if q = (if b then p - a else a + 1) then
          ∑' _V : SBT x q,
            ENNReal.ofReal (rc ^ x * Cp (if b then a + 1 else p - a)) else 0 := by
      apply tsum_congr
      intro x
      apply tsum_congr
      intro q
      by_cases hq : q = (if b then p - a else a + 1) <;> simp [hq]
    _ = ∑' x : ℕ, ∑' _V : SBT x (if b then p - a else a + 1),
        ENNReal.ofReal (rc ^ x * Cp (if b then a + 1 else p - a)) := by
      apply tsum_congr
      intro x
      exact tsum_ite_eq _ _
    _ = _ := by
      let _ (x q : ℕ) : Finite (SBT x q) := finite_simpleBoundaryTriangulation x q
      simp_rw [ENNReal.ofReal_mul (pow_nonneg rc_nonneg _), ENNReal.ofReal_pow rc_nonneg]
      calc
        _ = (∑' x : ℕ, (w x (if b then p - a else a + 1) : ℝ≥0∞) *
              ENNReal.ofReal rc ^ x) *
            ENNReal.ofReal (Cp (if b then a + 1 else p - a)) := by
          simp_rw [ENNReal.tsum_mul_right]
          congr 1
          apply tsum_congr
          intro x
          rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard]
          simp [w, ENat.toENNReal_coe]
        _ = _ := by rw [hfill]


private lemma split_card_data_sum (p a : ℕ) (b : Bool) :
    (∑' x : ℕ, ∑' q : ℕ,
      if q = (if b then p - a else a + 1) then
        (ENat.card (SBT x q) : ℝ≥0∞) *
          ENNReal.ofReal (rc ^ x * Cp (if b then a + 1 else p - a)) else 0) =
      criticalFillingPartition (if b then p - a else a + 1) *
        ENNReal.ofReal (Cp (if b then a + 1 else p - a)) := by
  classical
  calc
    _ = ∑' x : ℕ, ∑' q : ℕ, ∑' _V : SBT x q,
        if q = (if b then p - a else a + 1) then
          ENNReal.ofReal (rc ^ x * Cp (if b then a + 1 else p - a)) else 0 := by
      apply tsum_congr
      intro x
      apply tsum_congr
      intro q
      by_cases hq : q = (if b then p - a else a + 1)
      · subst q
        simp only [↓reduceIte]
        rw [ENNReal.tsum_const]
      · simp [hq]
    _ = _ := split_data_sum p a b

private lemma split_valid_card_data_sum (p a : ℕ) (b : Bool) :
    (∑' x : ℕ, ∑' q : ℕ,
      if a < p ∧ q = (if b then p - a else a + 1) then
        (ENat.card (SBT x q) : ℝ≥0∞) *
          ENNReal.ofReal (rc ^ x * Cp (if b then a + 1 else p - a)) else 0) =
      if a < p then criticalFillingPartition (if b then p - a else a + 1) *
        ENNReal.ofReal (Cp (if b then a + 1 else p - a)) else 0 := by
  classical
  by_cases ha : a < p
  · simp only [ha, true_and, ↓reduceIte]
    exact split_card_data_sum p a b
  · simp [ha]

private lemma split_valid_card_data_sum_true (p : ℕ) :
    (∑' a : ℕ, ∑' x : ℕ, ∑' q : ℕ,
      if a < p ∧ q = p - a then (ENat.card (SBT x q) : ℝ≥0∞) *
        ENNReal.ofReal (rc ^ x * Cp (a + 1)) else 0) =
      ∑' a : ℕ, if a < p then criticalFillingPartition (p - a) *
        ENNReal.ofReal (Cp (a + 1)) else 0 := by
  apply tsum_congr
  intro a
  simpa using split_valid_card_data_sum p a true

private lemma split_valid_card_data_sum_false (p : ℕ) :
    (∑' a : ℕ, ∑' x : ℕ, ∑' q : ℕ,
      if a < p ∧ q = a + 1 then (ENat.card (SBT x q) : ℝ≥0∞) *
        ENNReal.ofReal (rc ^ x * Cp (p - a)) else 0) =
      ∑' a : ℕ, if a < p then criticalFillingPartition (a + 1) *
        ENNReal.ofReal (Cp (p - a)) else 0 := by
  apply tsum_congr
  intro a
  simpa using split_valid_card_data_sum p a false

private lemma tsum_nat_and_eq_right (P : Prop) [Decidable P] (f : ℝ≥0∞) (k : ℕ) :
    (∑' a : ℕ, if P ∧ a = k then f else 0) = if P then f else 0 := by
  classical
  by_cases hP : P
  · simp only [hP, true_and, ↓reduceIte]
    exact tsum_ite_eq k (fun _ => f)
  · simp [hP]

private lemma tsum_nat_and_eq_right₃ {ι κ ρ : Type*} (P : ι → κ → ρ → Prop)
    [∀ i j r, Decidable (P i j r)] (f : ι → κ → ρ → ℝ≥0∞) (k : ℕ) :
    (∑' a : ℕ, ∑' i : ι, ∑' j : κ, ∑' r : ρ, if P i j r ∧ a = k then f i j r else 0) =
      ∑' i : ι, ∑' j : κ, ∑' r : ρ, if P i j r then f i j r else 0 := by
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro j
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro r
  exact tsum_nat_and_eq_right (P i j r) (f i j r) k

private lemma tsum_nat_ite_lt (f : ℕ → ℝ≥0∞) (p : ℕ) :
    (∑' a : ℕ, if a < p then f a else 0) = ∑ a ∈ Finset.range p, f a := by
  calc
    _ = ∑ a ∈ Finset.range p, (if a < p then f a else 0) := by
      apply tsum_eq_sum
      intro a ha
      have hna : ¬a < p := by simpa using ha
      simp [hna]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [Finset.mem_range.mp ha, ↓reduceIte]

private lemma stepMass_tsum (p k : ℕ) (hp : 1 ≤ p) :
    (∑' s : {s : Step // s.ValidAt p ∧ s.pos = k}, stepMass p s.1) =
      ENNReal.ofReal (Cp p) := by
  classical
  change (∑' s : ↥{s : Step | s.ValidAt p ∧ s.pos = k}, stepMass p s.1) = _
  rw [tsum_subtype]
  simp only [Set.indicator, Set.mem_ofPred_eq]
  convert (stepEquiv.symm.tsum_eq
    (fun s : Step => @ite ℝ≥0∞ (s.ValidAt p ∧ s.pos = k) (Classical.propDecidable _)
      (stepMass p s) 0)).symm using 1
  symm
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [ENNReal.tsum_prod', ENNReal.tsum_sigma']
  simp only [stepEquiv_symm_inl, stepEquiv_symm_inr]
  simp [Step.ValidAt, Step.pos, Step.cost, Step.perimAfter, stepMass, tsum_ite_eq]
  simp_rw [ENNReal.tsum_add]
  rw [tsum_nat_and_eq_right₃, tsum_nat_and_eq_right₃]
  rw [split_valid_card_data_sum_true, split_valid_card_data_sum_false]
  rw [tsum_nat_ite_lt, tsum_nat_ite_lt]
  have hCp (i : ℕ) : 0 ≤ Cp i := by
    unfold Cp
    positivity
  have hterm (i : ℕ) :
      0 ≤ Cp i * (criticalFillingPartition (p + 1 - i)).toReal +
        (criticalFillingPartition i).toReal * Cp (p + 1 - i) :=
    add_nonneg (mul_nonneg (hCp _) ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg (hCp _))
  have hR : 0 ≤ rc * Cp (p + 1) := mul_nonneg rc_nonneg (hCp _)
  have hS : 0 ≤ ∑ i ∈ Finset.Icc 1 p,
      (Cp i * (criticalFillingPartition (p + 1 - i)).toReal +
        (criticalFillingPartition i).toReal * Cp (p + 1 - i)) :=
    Finset.sum_nonneg fun i _ => hterm i
  have hnorm : ENNReal.ofReal (Cp p) =
      ENNReal.ofReal (rc * Cp (p + 1)) + ∑ i ∈ Finset.Icc 1 p,
        (ENNReal.ofReal (Cp i) * criticalFillingPartition (p + 1 - i) +
          criticalFillingPartition i * ENNReal.ofReal (Cp (p + 1 - i))) := by
    rw [Proofs.Harmonic.Cp_harmonic p hp, ENNReal.ofReal_add hR hS,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hterm i)]
    simp_rw [ENNReal.ofReal_add (mul_nonneg (hCp _) ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg (hCp _))]
    simp_rw [ENNReal.ofReal_mul (hCp _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (criticalFillingPartition_ne_top _)]
  calc
    ENNReal.ofReal (rc * Cp (p + 1)) +
        ((∑ a ∈ Finset.range p, criticalFillingPartition (p - a) *
          ENNReal.ofReal (Cp (a + 1))) +
        ∑ a ∈ Finset.range p, criticalFillingPartition (a + 1) *
          ENNReal.ofReal (Cp (p - a))) =
      ENNReal.ofReal (rc * Cp (p + 1)) + ∑ a ∈ Finset.range p,
        ((criticalFillingPartition (p - a) * ENNReal.ofReal (Cp (a + 1))) +
          criticalFillingPartition (a + 1) * ENNReal.ofReal (Cp (p - a))) := by
        rw [Finset.sum_add_distrib]
    _ = ENNReal.ofReal (rc * Cp (p + 1)) + ∑ i ∈ Finset.Icc 1 p,
        (ENNReal.ofReal (Cp i) * criticalFillingPartition (p + 1 - i) +
          criticalFillingPartition i * ENNReal.ofReal (Cp (p + 1 - i))) := by
      apply congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (rc * Cp (p + 1)) + z) ?_
      apply Finset.sum_bij (fun a _ => a + 1)
      · intro a ha
        simp only [Finset.mem_range] at ha
        simp only [Finset.mem_Icc]
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        refine ⟨i - 1, ?_, by omega⟩
        simp only [Finset.mem_range]
        omega
      · intro a ha
        simp only [Finset.mem_range] at ha
        rw [show p + 1 - (a + 1) = p - a by omega]
        ac_rfl
    _ = ENNReal.ofReal (Cp p) := hnorm.symm

/-- The peeling history tree with its harmonic weight. -/
def peelTree (rule : History → ℕ) : Proofs.PeelingChain.HarmonicTree History := by
  classical
  refine
    { root := []
      children := peelChildren rule
      weight := peelWeight rule
      weight_root := ?_
      weight_ne_top := ?_
      harmonic := ?_
      disjoint := ?_
      root_not_mem := ?_ }
  · simp only [peelWeight, History.Follows, ↓reduceIte, History.cost, History.perim, pow_zero,
      one_mul]
    rw [div_self (Proofs.PeelingChain.Cp_pos (p := 1) (by omega)).ne', ENNReal.ofReal_one]
  · intro h
    by_cases hh : History.Follows rule h <;> simp [peelWeight, hh]
  · intro h
    by_cases hh : History.Follows rule h
    · have hp : 1 ≤ History.perim h := by
        induction h with
        | nil => simp [History.perim]
        | cons s h ih =>
          rw [History.Follows] at hh
          have hp' := ih hh.1
          cases s with
          | grow k => simp [History.perim, Step.perimAfter]
          | split k a b x q V =>
            cases b <;> simp [Step.ValidAt] at hh <;> simp [History.perim, Step.perimAfter] ; omega
      let e : peelChildren rule h ≃ {s : Step // s.ValidAt (History.perim h) ∧ s.pos = rule h} :=
        { toFun := fun h' => ⟨h'.2.2.choose, h'.2.2.choose_spec.2⟩
          invFun := fun s => ⟨s.1 :: h, hh, s.1, rfl, s.2.1, s.2.2⟩
          left_inv := by
            intro h'
            apply Subtype.ext
            exact h'.2.2.choose_spec.1.symm
          right_inv := by
            intro s
            apply Subtype.ext
            have heq := (show s.1 :: h ∈ peelChildren rule h from
              ⟨hh, s.1, rfl, s.2.1, s.2.2⟩).2.choose_spec.1
            exact (List.cons.inj heq).1.symm }
      calc
        (∑' h' : peelChildren rule h, peelWeight rule h'.1) =
            ∑' s : {s : Step // s.ValidAt (History.perim h) ∧ s.pos = rule h},
              peelWeight rule (s.1 :: h) :=
          (e.symm.tsum_eq (fun h' => peelWeight rule h'.1)).symm
        _ = ∑' s : {s : Step // s.ValidAt (History.perim h) ∧ s.pos = rule h},
              ENNReal.ofReal (rc ^ History.cost h) *
                ENNReal.ofReal (rc ^ s.1.cost * Cp (s.1.perimAfter (History.perim h))) /
                  ENNReal.ofReal (Cp 1) := by
          apply tsum_congr
          intro s
          have hf : History.Follows rule (s.1 :: h) := ⟨hh, s.2.1, s.2.2⟩
          simp only [peelWeight, hf, ↓reduceIte]
          simp only [History.cost, History.perim, pow_add]
          rw [ENNReal.ofReal_div_of_pos (Proofs.PeelingChain.Cp_pos (p := 1) (by omega))]
          rw [ENNReal.ofReal_mul
            (mul_nonneg (pow_nonneg rc_nonneg _) (pow_nonneg rc_nonneg _))]
          rw [ENNReal.ofReal_mul (pow_nonneg rc_nonneg _)]
          rw [ENNReal.ofReal_mul (pow_nonneg rc_nonneg _)]
          rw [mul_assoc]
        _ = ENNReal.ofReal (rc ^ History.cost h) * ENNReal.ofReal (Cp (History.perim h)) /
              ENNReal.ofReal (Cp 1) := by
          simp only [div_eq_mul_inv]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
          exact congrArg (fun z => ENNReal.ofReal (rc ^ History.cost h) * z *
            (ENNReal.ofReal (Cp 1))⁻¹) (stepMass_tsum _ _ hp)
        _ = peelWeight rule h := by
          simp only [peelWeight, hh, ↓reduceIte]
          rw [ENNReal.ofReal_div_of_pos (Proofs.PeelingChain.Cp_pos (p := 1) (by omega)),
            ENNReal.ofReal_mul (pow_nonneg rc_nonneg _)]
    · have hempty : peelChildren rule h = ∅ := by
        ext h'
        simp [peelChildren, hh]
      simp [peelWeight, hh, hempty]
  · intro h₁ h₂ hne
    rw [Set.disjoint_left]
    intro h' hh₁ hh₂
    rcases hh₁.2 with ⟨s₁, hs₁, -, -⟩
    rcases hh₂.2 with ⟨s₂, hs₂, -, -⟩
    apply hne
    have ht := congrArg List.tail (hs₁.symm.trans hs₂)
    simpa using ht
  · intro h hh
    rcases hh.2 with ⟨s, hs, -, -⟩
    simp at hs

theorem peelTree_root (rule : History → ℕ) : (peelTree rule).root = [] := rfl

theorem peelTree_children (rule : History → ℕ) : (peelTree rule).children = peelChildren rule := rfl

theorem peelTree_weight (rule : History → ℕ) : (peelTree rule).weight = peelWeight rule := rfl

theorem peelTree_reach (rule : History → ℕ) (k : ℕ) :
    (peelTree rule).reach k = {h | History.Follows rule h ∧ h.length = k} := by
  induction k with
  | zero =>
    ext h
    rw [Proofs.PeelingChain.HarmonicTree.mem_reach_zero, peelTree_root]
    constructor
    · intro heq
      subst h
      exact ⟨trivial, rfl⟩
    · intro hh
      simpa using hh.2
  | succ k ih =>
    ext h'
    rw [Proofs.PeelingChain.HarmonicTree.mem_reach_succ]
    simp only [peelTree_children, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hh, hhc⟩
      rw [ih] at hh
      have hf := historyChildFollows hhc
      refine ⟨hf, ?_⟩
      rcases hhc.2 with ⟨s, rfl, -, -⟩
      simp [hh.2]
    · rintro ⟨hf, hlen⟩
      cases h' with
      | nil => simp at hlen
      | cons s h =>
        refine ⟨h, ?_, hf.1, s, rfl, hf.2.1, hf.2.2⟩
        rw [ih]
        exact ⟨hf.1, by simpa using hlen⟩

theorem one_le_perim {rule : History → ℕ} {h : History} (hh : History.Follows rule h) :
    1 ≤ History.perim h := by
  induction h with
  | nil => simp [History.perim]
  | cons s h ih =>
    rw [History.Follows] at hh
    have hp := ih hh.1
    cases s with
    | grow k => simp [History.perim, Step.perimAfter]
    | split k a b x q V =>
      cases b <;> simp [Step.ValidAt] at hh <;> simp [History.perim, Step.perimAfter] ; omega

theorem tendsto_w_ratio_history {rule : History → ℕ} {h : History} (hh : History.Follows rule h) :
    Filter.Tendsto (fun j : ℕ => (w (j - History.cost h) (History.perim h) : ℝ) / w j 1)
      Filter.atTop (nhds (peelWeight rule h).toReal) := by
  have hp := one_le_perim hh
  have hnonneg : 0 ≤ rc ^ History.cost h * Cp (History.perim h) / Cp 1 :=
    div_nonneg (mul_nonneg (pow_nonneg rc_nonneg _) (Proofs.PeelingChain.Cp_pos hp).le)
      (Proofs.PeelingChain.Cp_pos (p := 1) (by omega)).le
  simp only [peelWeight, hh, ↓reduceIte]
  rw [ENNReal.toReal_ofReal hnonneg]
  exact Proofs.Enumeration.tendsto_w_ratio _ _ hp

/-- Exhaustion analytics: the ear that swallows a boundary vertex has probability ≥ 1/18 · Z₂. -/
theorem Cp_pred_div_Cp_ge (p : ℕ) (hp : 2 ≤ p) :
    (1 / 18 : ℝ) ≤ Cp (p - 1) / Cp p := by
  have h := Proofs.PeelingChain.Cp_succ (p := p - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hCpPrev : Cp (p - 1) ≠ 0 := (Proofs.PeelingChain.Cp_pos (p := p - 1) (by omega)).ne'
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hprevR : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by omega)
  calc
    Cp (p - 1) / Cp p = ((p : ℝ) - 1) / (6 * (2 * (p : ℝ) - 1)) := by
      rw [h, hcast]
      field_simp [hCpPrev, hprevR]
      ring
    _ ≥ 1 / 18 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 18)
        (by linarith : (0 : ℝ) < 6 * (2 * (p : ℝ) - 1))]
      nlinarith

end PercolationLooptrees.Peeling
