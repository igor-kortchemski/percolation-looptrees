module

public import PercolationLooptrees.Proofs.Shared.PeelingArcs
public import PercolationLooptrees.Proofs.Shared.PeelingTree
public import PercolationLooptrees.Proofs.Shared.PeelingChain
public import PercolationLooptrees.Proofs.Shared.Harmonic
public import PercolationLooptrees.Proofs.Shared.QExplicit
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Killing of the interface peeling

The mass of a nice start is preserved by the harmonic peeling tree. For surviving histories,
removing the perimeter factor from the weight gives a kernel on the two arc lengths. At
criticality its product potential controls large arcs and a uniformly positive killing
probability controls small arcs. Away from criticality the filling generating function gives
a geometric bound for the arc with the smaller growth probability.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter Set
open scoped BigOperators Classical ENNReal Topology

namespace PercolationLooptrees.Peeling

open Proofs.PeelingChain (Cp_pos Cp_succ)

local notation "SBT" => SimpleBoundaryTriangulation

private abbrev Level (r : History → ℕ) (n : ℕ) :=
  {h : History // h.length = n ∧ History.Follows r h}

private abbrev Next (r : History → ℕ) (h : History) :=
  {s : Step // s.ValidAt (History.perim h) ∧ s.pos = r h}

private lemma colourExtend_snoc {n : ℕ} (c : Fin (n + 1) → Colour) (b : Colour)
    {t : ℕ} (ht : t ≤ n) : colourExtend (Fin.snoc c b) t = colourExtend c t := by
  simp only [colourExtend, dite_eq_left (show t < n + 1 + 1 by omega),
    dite_eq_left (show t < n + 1 by omega)]
  change (@Fin.snoc _ (fun _ => Colour) c b) (Fin.castSucc (⟨t, by omega⟩ : Fin (n + 1))) = _
  exact Fin.snoc_castSucc (α := fun _ => Colour) b c _

private lemma colourExtend_snoc_last {n : ℕ} (c : Fin (n + 1) → Colour) (b : Colour) :
    colourExtend (Fin.snoc c b) (n + 1) = b := by
  simp only [colourExtend, dite_eq_left (show n + 1 < n + 1 + 1 by omega)]
  change (@Fin.snoc _ (fun _ => Colour) c b) (Fin.last (n + 1)) = b
  simp

private def colourWeight (a : ℝ) (b : Colour) : ℝ≥0∞ :=
  if b = .white then ENNReal.ofReal a else ENNReal.ofReal (1 - a)

private lemma tsum_colour (f : Colour → ℝ≥0∞) :
    ∑' b, f b = f .white + f .black := by
  classical
  let e : Bool ≃ Colour :=
    ⟨fun b => if b then .white else .black,
      fun c => match c with | .white => true | .black => false,
      by intro b; cases b <;> rfl, by intro c; cases c <;> rfl⟩
  rw [← e.tsum_eq]
  simp [tsum_fintype, e, add_comm]

private lemma colourWeight_sum {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑' b, colourWeight a b = 1 := by
  rw [tsum_colour]
  simp only [colourWeight, ↓reduceIte, reduceCtorEq]
  rw [← ENNReal.ofReal_add ha0 (sub_nonneg.mpr ha1)]
  simp

private lemma prefixWeight_snoc (a : ℝ) {n : ℕ} (c : Fin n → Colour) (b : Colour) :
    prefixWeight a (Fin.snoc c b) = prefixWeight a c * colourWeight a b := by
  simp [prefixWeight, Fin.prod_univ_castSucc, colourWeight]

private lemma follows_congr {r r' : History → ℕ} {h : History}
    (hr : ∀ g : History, g.length ≤ h.length → r g = r' g) :
    History.Follows r h ↔ History.Follows r' h := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    rw [History.Follows, History.Follows, ih (fun g hg => hr g (by simp; omega)),
      hr h (by simp)]

private def levelSucc {rule : (ℕ → Colour) → History → ℕ}
    {W B : (ℕ → Colour) → History → ℕ} (hA : ArcStructure rule W B) {n : ℕ}
    (c : Fin (n + 1) → Colour) (b : Colour) :
    (Σ h : Level (rule (colourExtend c)) n, Next (rule (colourExtend c)) h.1) ≃
      Level (rule (colourExtend (Fin.snoc c b))) (n + 1) := by
  have hr (h : History) (hh : h.length ≤ n) :
      rule (colourExtend c) h = rule (colourExtend (Fin.snoc c b)) h :=
    hA.local_rule _ _ _ fun t ht => (colourExtend_snoc c b (ht.trans hh)).symm
  have hf (h : History) (hh : h.length ≤ n) :=
    follows_congr (h := h) fun g hg => hr g (hg.trans hh)
  refine ⟨fun ⟨h, s⟩ => ⟨s.1 :: h.1, by simp [h.2.1], ?_⟩, ?_, ?_, ?_⟩
  · exact ⟨(hf h.1 h.2.1.le).mp h.2.2, s.2.1, s.2.2.trans (hr h.1 h.2.1.le)⟩
  · rintro ⟨h, hlen, hs⟩
    cases h with
    | nil => simp at hlen
    | cons s h =>
      have hlen' : h.length = n := by simpa using hlen
      exact ⟨⟨h, hlen', (hf h hlen'.le).mpr hs.1⟩,
        ⟨s, hs.2.1, hs.2.2.trans (hr h hlen'.le).symm⟩⟩
  · rintro ⟨⟨h, hlen, hh⟩, ⟨s, hs⟩⟩
    rfl
  · rintro ⟨h, hlen, hs⟩
    cases h with
    | nil => simp at hlen
    | cons s h => rfl

private def levelSum (a : ℝ) (rule : (ℕ → Colour) → History → ℕ) (n : ℕ)
    (F : (ℕ → Colour) → History → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' c : Fin (n + 1) → Colour, prefixWeight a c *
    ∑' h : Level (rule (colourExtend c)) n, F (colourExtend c) h.1

private lemma levelSum_succ {a : ℝ} {rule : (ℕ → Colour) → History → ℕ}
    {W B : (ℕ → Colour) → History → ℕ} (hA : ArcStructure rule W B) (n : ℕ)
    (F : (ℕ → Colour) → History → ℝ≥0∞) :
    levelSum a rule (n + 1) F = ∑' c : Fin (n + 1) → Colour, prefixWeight a c *
      ∑' h : Level (rule (colourExtend c)) n, ∑' b : Colour, colourWeight a b *
        ∑' s : Next (rule (colourExtend c)) h.1, F (colourExtend (Fin.snoc c b)) (s.1 :: h.1) := by
  unfold levelSum
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1 + 1) => Colour)).tsum_eq, ENNReal.tsum_prod']
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, prefixWeight_snoc]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro c
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  apply congrArg (fun z : ℝ≥0∞ => prefixWeight a c * z)
  calc
    _ = ∑' b : Colour, ∑' h : Level (rule (colourExtend c)) n, colourWeight a b *
          ∑' s : Next (rule (colourExtend c)) h.1, F (colourExtend (Fin.snoc c b)) (s.1 :: h.1) := by
      apply tsum_congr
      intro b
      rw [ENNReal.tsum_mul_left]
      apply congrArg (fun z : ℝ≥0∞ => colourWeight a b * z)
      rw [← (levelSucc hA c b).tsum_eq, ENNReal.tsum_sigma']
      rfl
    _ = _ := ENNReal.tsum_comm

private lemma levelSum_indicator {a : ℝ} {rule : (ℕ → Colour) → History → ℕ} {n : ℕ}
    (P : (ℕ → Colour) → History → Prop) (F : (ℕ → Colour) → History → ℝ≥0∞) :
    (∑' c : Fin (n + 1) → Colour, prefixWeight a c *
      ∑' h : {h : History // h.length = n ∧ History.Follows (rule (colourExtend c)) h ∧
        P (colourExtend c) h}, F (colourExtend c) h.1) =
      levelSum a rule n (fun ξ h => if P ξ h then F ξ h else 0) := by
  classical
  apply tsum_congr
  intro c
  congr 1
  let e : {h : History // h.length = n ∧ History.Follows (rule (colourExtend c)) h ∧
      P (colourExtend c) h} ≃ {h : Level (rule (colourExtend c)) n // P (colourExtend c) h.1} :=
    ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩,
      fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← e.symm.tsum_eq]
  exact tsum_subtype (s := {h : Level (rule (colourExtend c)) n | P (colourExtend c) h.1})
    (f := fun h => F (colourExtend c) h.1)

private lemma rc_positive : 0 < rc := by
  unfold rc
  positivity

private lemma cp_nonneg (p : ℕ) : 0 ≤ Cp p := by
  unfold Cp
  positivity

private lemma rc_eq : rc = 1 / (12 * Real.sqrt 3) := by
  rw [rc, show (432 : ℝ) = 12 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

private lemma peelWeight_follow {r : History → ℕ} {h : History} (hh : History.Follows r h) :
    peelWeight r h = ENNReal.ofReal (rc ^ History.cost h * Cp (History.perim h) / Cp 1) := by
  simp [peelWeight, hh]

private lemma next_harmonic {r : History → ℕ} {h : History} (hh : History.Follows r h) :
    (∑' s : Next r h, peelWeight r (s.1 :: h)) = peelWeight r h := by
  let e : Next r h ≃ peelChildren r h :=
    ⟨fun s => ⟨s.1 :: h, hh, s.1, rfl, s.2⟩,
      fun g => ⟨g.2.2.choose, g.2.2.choose_spec.2⟩,
      fun s => Subtype.ext (List.cons.inj
        ((show s.1 :: h ∈ peelChildren r h from ⟨hh, s.1, rfl, s.2⟩).2.choose_spec.1)).1.symm,
      fun g => Subtype.ext g.2.2.choose_spec.1.symm⟩
  exact (e.tsum_eq (fun g => peelWeight r g.1)).trans ((peelTree r).harmonic h)

private lemma niceStart_cons {W B : (ℕ → Colour) → History → ℕ} {ξ : ℕ → Colour}
    {h : History} (hh : 1 ≤ h.length) (s : Step) :
    NiceStart W B ξ (s :: h) ↔ NiceStart W B ξ h := by
  have he : (s :: h).length - 1 = (h.length - 1) + 1 := by simp; omega
  unfold NiceStart
  rw [he, List.drop_succ_cons]
  simp [hh]

private lemma niceStart_snoc {rule W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) {n : ℕ} (c : Fin (n + 1) → Colour)
    (b : Colour) (h : History) (hh : h.length = n) :
    NiceStart W B (colourExtend (Fin.snoc c b)) h ↔ NiceStart W B (colourExtend c) h := by
  have ha := hA.local_arcs (colourExtend (Fin.snoc c b)) (colourExtend c)
    (h.drop (h.length - 1)) (fun t ht =>
      colourExtend_snoc c b (ht.trans (by rw [← hh, List.length_drop]; omega)))
  simp [NiceStart, ha.1, ha.2]

private lemma startMass_succ {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {rule W B : (ℕ → Colour) → History → ℕ} (hA : ArcStructure rule W B)
    {n : ℕ} (hn : 1 ≤ n) :
    startMass a rule W B (n + 1) = startMass a rule W B n := by
  unfold startMass
  rw [levelSum_indicator (NiceStart W B) (fun ξ h => peelWeight (rule ξ) h),
    levelSum_indicator (NiceStart W B) (fun ξ h => peelWeight (rule ξ) h), levelSum_succ hA]
  apply tsum_congr
  intro c
  congr 1
  apply tsum_congr
  intro h
  have hh : 1 ≤ h.1.length := by simpa only [h.2.1] using hn
  simp only [niceStart_cons hh, niceStart_snoc hA c _ _ h.2.1]
  by_cases hs : NiceStart W B (colourExtend c) h.1
  · simp only [hs, ↓reduceIte]
    have hw (b : Colour) (s : Next (rule (colourExtend c)) h.1) :
        peelWeight (rule (colourExtend (Fin.snoc c b))) (s.1 :: h.1) =
          peelWeight (rule (colourExtend c)) (s.1 :: h.1) :=
      (peelWeight_follow ((levelSucc hA c b ⟨h, s⟩).2.2)).trans
        (peelWeight_follow (r := rule (colourExtend c)) (h := s.1 :: h.1) ⟨h.2.2, s.2⟩).symm
    simp_rw [hw, next_harmonic h.2.2]
    rw [ENNReal.tsum_mul_right, colourWeight_sum ha0 ha1, one_mul]
  · simp [hs]

private def initialColours : Fin 2 → Colour := Fin.snoc (fun _ : Fin 1 => .white) .black

private lemma initialColours_zero : colourExtend initialColours 0 = .white := by decide

private lemma initialColours_one : colourExtend initialColours 1 = .black := by decide

private lemma eq_initialColours {c : Fin 2 → Colour}
    (h₀ : colourExtend c 0 = .white) (h₁ : colourExtend c 1 = .black) : c = initialColours := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h₀.trans initialColours_zero.symm
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact h₁.trans initialColours_one.symm

private lemma niceStart_one {rule W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) {ξ : ℕ → Colour} {s : Step}
    (hs : History.Follows (rule ξ) [s]) :
    NiceStart W B ξ [s] ↔ s = .grow (rule ξ []) ∧ ξ 0 = .white ∧ ξ 1 = .black := by
  simpa [NiceStart] using hA.start ξ s hs

private lemma startMass_one {a : ℝ} (ha0 : 0 ≤ a)
    {rule W B : (ℕ → Colour) → History → ℕ} (hA : ArcStructure rule W B) :
    startMass a rule W B 1 = ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)) := by
  unfold startMass
  rw [tsum_eq_single initialColours]
  · let h : {e : History // e.length = 1 ∧ History.Follows (rule (colourExtend initialColours)) e ∧
        NiceStart W B (colourExtend initialColours) e} :=
      ⟨[.grow (rule (colourExtend initialColours) [])], rfl, ⟨trivial, trivial, rfl⟩,
        (niceStart_one hA (s := .grow (rule (colourExtend initialColours) []))
          ⟨trivial, trivial, rfl⟩).2
          ⟨rfl, initialColours_zero, initialColours_one⟩⟩
    rw [tsum_eq_single h]
    · have hcp : Cp 2 = 18 * Cp 1 := by rw [Cp_succ (p := 1) le_rfl]; norm_num
      have hratio : rc ^ History.cost h.1 * Cp (History.perim h.1) / Cp 1 =
          Real.sqrt 3 / 2 := by
        change rc ^ (0 + 1) * Cp (1 + 1) / Cp 1 = _
        norm_num only [zero_add, pow_one]
        rw [hcp, rc_eq]
        have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        field_simp [ne_of_gt (Cp_pos (p := 1) le_rfl), ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
        nlinarith
      rw [peelWeight_follow h.2.2.1, hratio]
      have hp : prefixWeight a initialColours = ENNReal.ofReal a * ENNReal.ofReal (1 - a) := by
        have h₀ : initialColours 0 = .white := initialColours_zero
        have h₁ : initialColours 1 = .black := initialColours_one
        simp [prefixWeight, Fin.prod_univ_two, h₀, h₁]
      rw [hp, mul_comm, ← ENNReal.ofReal_mul ha0,
        ← ENNReal.ofReal_mul (show 0 ≤ Real.sqrt 3 / 2 by positivity)]
      ring_nf
    · intro e he
      exfalso
      apply he
      apply Subtype.ext
      obtain ⟨e, hep⟩ := e
      obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hep.1
      exact congrArg (fun s : Step => [s]) ((niceStart_one hA hep.2.1).mp hep.2.2).1
  · intro c hc
    have hempty : IsEmpty {e : History // e.length = 1 ∧
        History.Follows (rule (colourExtend c)) e ∧ NiceStart W B (colourExtend c) e} := by
      constructor
      intro e
      obtain ⟨e, hep⟩ := e
      obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hep.1
      have hn := (niceStart_one hA hep.2.1).mp hep.2.2
      exact hc (eq_initialColours hn.2.1 hn.2.2)
    simp

/-- The probability of a nice first step, summed over all extensions of a given length. -/
theorem startMass_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {rule : (ℕ → Colour) → History → ℕ} {W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) {n : ℕ} (hn : 1 ≤ n) :
    startMass a rule W B n = ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact startMass_one ha0 hA
    | succ n =>
      rw [startMass_succ ha0 ha1 hA (by omega)]
      exact ih (by omega)

/-! The free weights remove the perimeter factor from the peeling law. -/

private def H (p : ℕ) : ℝ := Cp p / 12 ^ p

private def height (p : ℕ) : ℝ≥0∞ := ENNReal.ofReal (H p)

private def growWeight : ℝ≥0∞ := ENNReal.ofReal (12 * rc)

private def fillWeight (d : ℕ) : ℝ≥0∞ :=
  criticalFillingPartition (d + 1) * ENNReal.ofReal (1 / (12 : ℝ) ^ d)

private def freeWeight (h : History) : ℝ≥0∞ :=
  ENNReal.ofReal (rc ^ History.cost h * 12 ^ History.perim h / Cp 1)

private lemma H_nonneg (p : ℕ) : 0 ≤ H p :=
  div_nonneg (cp_nonneg _) (by positivity)

private lemma H_pos {p : ℕ} (hp : 1 ≤ p) : 0 < H p :=
  div_pos (Cp_pos hp) (by positivity)

private lemma H_zero : H 0 = 0 := by simp [H, Cp]

private lemma H_succ {p : ℕ} (hp : 1 ≤ p) :
    H (p + 1) = ((p : ℝ) + 1 / 2) / p * H p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [H, H, Cp_succ hp, pow_succ]
  field_simp
  ring

private lemma peelWeight_free {r : History → ℕ} {h : History} (hh : History.Follows r h) :
    peelWeight r h = freeWeight h * height (History.perim h) := by
  rw [peelWeight_follow hh, freeWeight, height, ← ENNReal.ofReal_mul
    (by positivity [rc_positive, Cp_pos (p := 1) le_rfl])]
  congr 1
  unfold H
  field_simp

private lemma freeWeight_grow (k : ℕ) (h : History) :
    freeWeight (.grow k :: h) = freeWeight h * growWeight := by
  unfold freeWeight growWeight
  rw [← ENNReal.ofReal_mul (by positivity [rc_positive, Cp_pos (p := 1) le_rfl])]
  congr 1
  simp only [History.cost, Step.cost, History.perim, Step.perimAfter, pow_succ]
  ring

private lemma freeWeight_split {h : History} {k a x d : ℕ} {b : Bool} (V : SBT x (d + 1))
    (hp : (Step.split k a b x (d + 1) V).perimAfter (History.perim h) + d = History.perim h) :
    freeWeight (.split k a b x (d + 1) V :: h) =
      freeWeight h * ENNReal.ofReal (rc ^ x / (12 : ℝ) ^ d) := by
  unfold freeWeight
  rw [← ENNReal.ofReal_mul (by positivity [rc_positive, Cp_pos (p := 1) le_rfl])]
  congr 1
  simp only [History.cost, Step.cost, History.perim, pow_add]
  nth_rw 2 [← hp]
  rw [pow_add]
  field_simp

private lemma tsum_fill (d : ℕ) :
    (∑' x : ℕ, ∑' _ : SBT x (d + 1), ENNReal.ofReal (rc ^ x / (12 : ℝ) ^ d)) =
      fillWeight d := by
  let _ (x : ℕ) : Finite (SBT x (d + 1)) := finite_simpleBoundaryTriangulation x (d + 1)
  have hrc : ENNReal.ofReal rc = (criticalExposureRadius : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_criticalExposureRadius, rc]
  have hw (x : ℕ) : ENNReal.ofReal (rc ^ x / (12 : ℝ) ^ d) =
      (criticalExposureRadius : ℝ≥0∞) ^ x * ENNReal.ofReal (1 / (12 : ℝ) ^ d) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg rc_positive.le _),
      ENNReal.ofReal_pow rc_positive.le, hrc, one_div]
  simp_rw [hw, ENNReal.tsum_mul_right]
  rw [fillWeight, criticalFillingPartition_eq_tsum_count]
  apply congrArg (fun z : ℝ≥0∞ => z * ENNReal.ofReal (1 / (12 : ℝ) ^ d))
  apply tsum_congr
  intro x
  rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard]
  simp [simpleBoundaryTriangulationCount_def, ENat.toENNReal_coe]

private abbrev StepData (p : ℕ) :=
  Unit ⊕ (Bool × (Σ d : Fin p, Σ x : ℕ, SBT x (d.1 + 1)))

private def nextStep (p k : ℕ) : StepData p → {s : Step // s.ValidAt p ∧ s.pos = k}
  | .inl _ => ⟨.grow k, trivial, rfl⟩
  | .inr ⟨true, d, x, V⟩ =>
    ⟨.split k (p - (d.1 + 1)) true x (d.1 + 1) V, by
      have hd := d.isLt
      simp only [Step.ValidAt, Step.pos, ↓reduceIte, and_true]
      omega⟩
  | .inr ⟨false, d, x, V⟩ =>
    ⟨.split k d.1 false x (d.1 + 1) V, ⟨d.isLt, rfl⟩, rfl⟩

private def nextEquiv (p k : ℕ) :
    StepData p ≃ {s : Step // s.ValidAt p ∧ s.pos = k} := by
  refine Equiv.ofBijective (nextStep p k) ⟨?_, ?_⟩
  · intro s t he
    have he' := congrArg Subtype.val he
    rcases s with u | ⟨b, d, x, V⟩ <;> rcases t with v | ⟨b', d', x', V'⟩
    · congr 1
    · cases b' <;> cases he'
    · cases b <;> cases he'
    · cases b <;> cases b' <;> simp only [nextStep, Step.split.injEq] at he'
      all_goals
        rcases he' with ⟨_, _, hb, hx, hd, hV⟩
        first
        | contradiction
        | have hdd : d = d' := Fin.ext (by omega)
          subst d'
          subst x'
          have heV := eq_of_heq hV
          subst V'
          rfl
  · rintro ⟨s, hs, hk⟩
    cases s with
    | grow k' =>
      have : k' = k := hk
      subst k'
      exact ⟨.inl (), rfl⟩
    | split k' j b x q V =>
      have : k' = k := hk
      subst k'
      cases b
      · change j < p ∧ q = j + 1 at hs
        obtain ⟨hj, rfl⟩ := hs
        exact ⟨.inr ⟨false, ⟨j, hj⟩, x, V⟩, rfl⟩
      · change j < p ∧ q = p - j at hs
        obtain ⟨hj, rfl⟩ := hs
        have he : p - j = (p - j - 1) + 1 := by omega
        refine ⟨.inr ⟨true, ⟨p - j - 1, by omega⟩, x, he ▸ V⟩, ?_⟩
        apply Subtype.ext
        simp only [nextStep]
        congr 3 <;> try omega
        exact eqRec_heq he V

private lemma alive_cons {W B : (ℕ → Colour) → History → ℕ} {ξ : ℕ → Colour}
    (h : History) (s : Step) :
    ArcAlive W B ξ (s :: h) ↔
      (1 ≤ W ξ (s :: h) ∧ 1 ≤ B ξ (s :: h)) ∧ ArcAlive W B ξ h := by
  constructor
  · intro ha
    refine ⟨ha 0 (by simp), fun i hi => ?_⟩
    simpa only [List.drop_succ_cons] using ha (i + 1) (by simpa using hi)
  · rintro ⟨hnow, hpast⟩ (i | i) hi
    · exact hnow
    · simpa only [List.drop_succ_cons] using hpast i (by simpa using hi)

private lemma alive_snoc {rule W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) {n : ℕ} (c : Fin (n + 1) → Colour)
    (b : Colour) (h : History) (hh : h.length = n) :
    ArcAlive W B (colourExtend (Fin.snoc c b)) h ↔ ArcAlive W B (colourExtend c) h := by
  unfold ArcAlive
  apply forall_congr'
  intro i
  have ha := hA.local_arcs (colourExtend (Fin.snoc c b)) (colourExtend c) (h.drop i)
    (fun t ht => colourExtend_snoc c b (ht.trans (by rw [← hh, List.length_drop]; omega)))
  rw [ha.1, ha.2]

private lemma alive_pos {W B : (ℕ → Colour) → History → ℕ} {ξ : ℕ → Colour}
    {h : History} (hh : 1 ≤ h.length) (ha : ArcAlive W B ξ h) :
    1 ≤ W ξ h ∧ 1 ≤ B ξ h := ha 0 (by omega)

private def arcMass (a : ℝ) (rule W B : (ℕ → Colour) → History → ℕ) (n : ℕ)
    (U : ℕ → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  levelSum a rule n fun ξ h => if ArcAlive W B ξ h then
    freeWeight h * U (W ξ h) (B ξ h) else 0

private def leftValue (U : ℕ → ℕ → ℝ≥0∞) (w b d : ℕ) : ℝ≥0∞ :=
  if d < w then U (w - d) b else 0

private def rightValue (U : ℕ → ℕ → ℝ≥0∞) (w b d : ℕ) : ℝ≥0∞ :=
  if d < b then U w (b - d) else 0

private def arcKernel (a : ℝ) (U : ℕ → ℕ → ℝ≥0∞) (w b : ℕ) : ℝ≥0∞ :=
  growWeight *
      (colourWeight a .white * U (w + 1) b + colourWeight a .black * U w (b + 1)) +
    ∑ d ∈ Finset.range (w + b), fillWeight d * (leftValue U w b d + rightValue U w b d)

private lemma alive_obs_split_left {rule W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) {ξ : ℕ → Colour} {h : History}
    (hh : History.Follows (rule ξ) h) (ha : ArcAlive W B ξ h)
    (hw : 1 ≤ W ξ h) (hb : 1 ≤ B ξ h) {j x d : ℕ} (V : SBT x (d + 1))
    (hv : (Step.split (rule ξ h) j true x (d + 1) V).ValidAt (History.perim h))
    (U : ℕ → ℕ → ℝ≥0∞) :
    (let g := Step.split (rule ξ h) j true x (d + 1) V :: h
     if ArcAlive W B ξ g then U (W ξ g) (B ξ g) else 0) =
      leftValue U (W ξ h) (B ξ h) d := by
  dsimp only
  rw [alive_cons, leftValue]
  have hs := hA.split_left ξ h j x (d + 1) V hh hw hb hv
  simp only [Nat.add_sub_cancel] at hs
  by_cases hd : d < W ξ h
  · obtain ⟨hw', hb'⟩ := hs.1 hd
    simp [hd, hw', hb', ha, hb, show 1 ≤ W ξ h - d by omega]
  · have hw' := hs.2 (by omega)
    simp [hd, hw']

private lemma alive_obs_split_right {rule W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) {ξ : ℕ → Colour} {h : History}
    (hh : History.Follows (rule ξ) h) (ha : ArcAlive W B ξ h)
    (hw : 1 ≤ W ξ h) (hb : 1 ≤ B ξ h) {j x d : ℕ} (V : SBT x (d + 1))
    (hv : (Step.split (rule ξ h) j false x (d + 1) V).ValidAt (History.perim h))
    (U : ℕ → ℕ → ℝ≥0∞) :
    (let g := Step.split (rule ξ h) j false x (d + 1) V :: h
     if ArcAlive W B ξ g then U (W ξ g) (B ξ g) else 0) =
      rightValue U (W ξ h) (B ξ h) d := by
  dsimp only
  rw [alive_cons, rightValue]
  have hs := hA.split_right ξ h j x (d + 1) V hh hw hb hv
  simp only [Nat.add_sub_cancel] at hs
  by_cases hd : d < B ξ h
  · obtain ⟨hb', hw'⟩ := hs.1 hd
    simp [hd, hw', hb', ha, hw, show 1 ≤ B ξ h - d by omega]
  · have hb' := hs.2 (by omega)
    simp [hd, hb']

private lemma child_sum {a : ℝ} {rule W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → Colour)
    (h : Level (rule (colourExtend c)) n) (U : ℕ → ℕ → ℝ≥0∞)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∑' b : Colour, colourWeight a b * ∑' s : Next (rule (colourExtend c)) h.1,
      let ξ := colourExtend (Fin.snoc c b)
      let g := s.1 :: h.1
      if ArcAlive W B ξ g then freeWeight g * U (W ξ g) (B ξ g) else 0) =
    if ArcAlive W B (colourExtend c) h.1 then
      freeWeight h.1 * arcKernel a U (W (colourExtend c) h.1) (B (colourExtend c) h.1)
    else 0 := by
  by_cases ha : ArcAlive W B (colourExtend c) h.1
  · simp only [ha, ↓reduceIte]
    let w := W (colourExtend c) h.1
    let b := B (colourExtend c) h.1
    let p := History.perim h.1
    let k := rule (colourExtend c) h.1
    have hh : 1 ≤ h.1.length := by simpa only [h.2.1] using hn
    obtain ⟨hw, hb⟩ := alive_pos hh ha
    have hp : w + b = p := hA.sum _ _ h.2.2 hw hb
    have stepSum (j : Colour) :
        (∑' s : Next (rule (colourExtend c)) h.1,
          let ξ := colourExtend (Fin.snoc c j)
          let g := s.1 :: h.1
          if ArcAlive W B ξ g then freeWeight g * U (W ξ g) (B ξ g) else 0) =
        freeWeight h.1 * (growWeight * (if j = .white then U (w + 1) b else U w (b + 1)) +
          ∑ d ∈ Finset.range p, fillWeight d * (leftValue U w b d + rightValue U w b d)) := by
      let ξ := colourExtend (Fin.snoc c j)
      have hr : rule ξ h.1 = k :=
        hA.local_rule _ _ _ fun t ht => colourExtend_snoc c j (ht.trans h.2.1.le)
      have harc : W ξ h.1 = w ∧ B ξ h.1 = b :=
        hA.local_arcs _ _ _ fun t ht => colourExtend_snoc c j (ht.trans h.2.1.le)
      have hξ : History.Follows (rule ξ) h.1 := by
        apply (follows_congr (r := rule (colourExtend c)) (r' := rule ξ) (h := h.1) ?_).mp h.2.2
        intro g hg
        apply hA.local_rule
        intro t ht
        exact (colourExtend_snoc c j (ht.trans (hg.trans h.2.1.le))).symm
      have haξ : ArcAlive W B ξ h.1 := (alive_snoc hA c j h.1 h.2.1).2 ha
      have hwξ : 1 ≤ W ξ h.1 := harc.1.symm ▸ hw
      have hbξ : 1 ≤ B ξ h.1 := harc.2.symm ▸ hb
      have hj : ξ (h.1.length + 1) = j := by rw [h.2.1]; exact colourExtend_snoc_last c j
      have hg :
          (if ArcAlive W B ξ (.grow k :: h.1) then
            freeWeight (.grow k :: h.1) * U (W ξ (.grow k :: h.1)) (B ξ (.grow k :: h.1))
          else 0) =
          freeWeight h.1 * (growWeight * (if j = .white then U (w + 1) b else U w (b + 1))) := by
        have hgo := hA.grow ξ h.1 hξ hwξ hbξ
        rw [hr, harc.1, harc.2, hj] at hgo
        rw [alive_cons, hgo.1, hgo.2]
        have hw' : w ≠ 0 := by change 1 ≤ w at hw; omega
        have hb' : b ≠ 0 := by change 1 ≤ b at hb; omega
        cases j
        · simp [hb', haξ, freeWeight_grow, mul_assoc]
        · simp [hw', haξ, freeWeight_grow, mul_assoc]
      have hs (side : Bool) (d : Fin p) (x : ℕ) (V : SBT x (d.1 + 1)) :
          (let s := (nextStep p k (.inr ⟨side, d, x, V⟩)).1
           let g := s :: h.1
           if ArcAlive W B ξ g then freeWeight g * U (W ξ g) (B ξ g) else 0) =
          freeWeight h.1 * (ENNReal.ofReal (rc ^ x / (12 : ℝ) ^ d.1) *
            (if side then leftValue U w b d.1 else rightValue U w b d.1)) := by
        dsimp only
        have hd := d.isLt
        cases side
        · change (if ArcAlive W B ξ (.split k d.1 false x (d.1 + 1) V :: h.1) then _ else 0) = _
          have hv : (Step.split (rule ξ h.1) d.1 false x (d.1 + 1) V).ValidAt p := ⟨hd, rfl⟩
          have he := alive_obs_split_right hA hξ haξ hwξ hbξ V hv U
          rw [hr, harc.1, harc.2] at he
          have hper : (Step.split k d.1 false x (d.1 + 1) V).perimAfter (History.perim h.1) + d.1 = History.perim h.1 := by
            change p - d.1 + d.1 = p
            omega
          rw [← he]
          simp only [nextStep, Bool.false_eq_true, ite_false, freeWeight_split V hper]
          split <;> simp [mul_assoc]
        · let i := p - (d.1 + 1)
          change (if ArcAlive W B ξ (.split k i true x (d.1 + 1) V :: h.1) then _ else 0) = _
          have hv : (Step.split (rule ξ h.1) i true x (d.1 + 1) V).ValidAt p := by
            change i < p ∧ d.1 + 1 = p - i
            dsimp [i]
            omega
          have he := alive_obs_split_left hA hξ haξ hwξ hbξ V hv U
          rw [hr, harc.1, harc.2] at he
          have hper : (Step.split k i true x (d.1 + 1) V).perimAfter (History.perim h.1) + d.1 = History.perim h.1 := by
            change i + 1 + d.1 = p
            dsimp [i]
            omega
          rw [← he]
          change (if ArcAlive W B ξ (.split k i true x (d.1 + 1) V :: h.1) then
            freeWeight (.split k i true x (d.1 + 1) V :: h.1) * _ else 0) = _
          rw [freeWeight_split V hper]
          simp only [ite_true]
          split <;> simp [mul_assoc, nextStep, i]
      change (∑' s : {s : Step // s.ValidAt p ∧ s.pos = k}, _) = _
      rw [← (nextEquiv p k).tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
      rw [tsum_eq_single () (fun i hi => (hi (Subsingleton.elim _ _)).elim)]
      simp only [ENNReal.tsum_prod', ENNReal.tsum_sigma']
      change (if ArcAlive W B ξ (.grow k :: h.1) then
        freeWeight (.grow k :: h.1) * U (W ξ (.grow k :: h.1)) (B ξ (.grow k :: h.1)) else 0) +
        (∑' side : Bool, ∑' d : Fin p, ∑' x : ℕ, ∑' V : SBT x (d.1 + 1),
          (let s := (nextStep p k (.inr ⟨side, d, x, V⟩)).1
           let g := s :: h.1
           if ArcAlive W B ξ g then freeWeight g * U (W ξ g) (B ξ g) else 0)) = _
      rw [hg]
      have hsplit :
          (∑' side : Bool, ∑' d : Fin p, ∑' x : ℕ, ∑' V : SBT x (d.1 + 1),
            (let s := (nextStep p k (.inr ⟨side, d, x, V⟩)).1
             let g := s :: h.1
             if ArcAlive W B ξ g then freeWeight g * U (W ξ g) (B ξ g) else 0)) =
          freeWeight h.1 * (∑' side : Bool, ∑' d : Fin p, fillWeight d.1 *
            (if side then leftValue U w b d.1 else rightValue U w b d.1)) := by
        simp_rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun side => tsum_congr fun d => ?_
        calc
          _ = ∑' x : ℕ, ∑' _ : SBT x (d.1 + 1),
              freeWeight h.1 * (ENNReal.ofReal (rc ^ x / (12 : ℝ) ^ d.1) *
                (if side then leftValue U w b d.1 else rightValue U w b d.1)) :=
            tsum_congr fun x => tsum_congr fun V => hs side d x V
          _ = _ := by
            let v := if side then leftValue U w b d.1 else rightValue U w b d.1
            have hx (x : ℕ) :
                (∑' _ : SBT x (d.1 + 1), freeWeight h.1 *
                  (ENNReal.ofReal (rc ^ x / (12 : ℝ) ^ d.1) * v)) =
                freeWeight h.1 * ((∑' _ : SBT x (d.1 + 1),
                  ENNReal.ofReal (rc ^ x / (12 : ℝ) ^ d.1)) * v) := by
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
            change (∑' x : ℕ, ∑' _ : SBT x (d.1 + 1), freeWeight h.1 *
                  (ENNReal.ofReal (rc ^ x / (12 : ℝ) ^ d.1) * v)) = _
            simp_rw [hx]
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_fill]
      rw [hsplit, ← mul_add, tsum_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
      simp_rw [← mul_add]
      rw [Fin.sum_univ_eq_sum_range (fun d => fillWeight d * (leftValue U w b d + rightValue U w b d))]
    calc
      _ = ∑' j : Colour, colourWeight a j * (freeWeight h.1 *
          (growWeight * (if j = .white then U (w + 1) b else U w (b + 1)) +
            ∑ d ∈ Finset.range p, fillWeight d * (leftValue U w b d + rightValue U w b d))) :=
        tsum_congr fun j => congrArg (fun z => colourWeight a j * z) (stepSum j)
      _ = _ := by
        simp_rw [mul_left_comm (colourWeight a _) (freeWeight h.1), ENNReal.tsum_mul_left]
        change _ = freeWeight h.1 * arcKernel a U w b
        rw [arcKernel, hp]
        apply congrArg (fun z => freeWeight h.1 * z)
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, colourWeight_sum ha0 ha1, one_mul, tsum_colour]
        simp only [reduceCtorEq, ↓reduceIte]
        ring
  · simp only [ha, ↓reduceIte]
    have hn' (b : Colour) (s : Next (rule (colourExtend c)) h.1) :
        ¬ ArcAlive W B (colourExtend (Fin.snoc c b)) (s.1 :: h.1) := by
      rw [alive_cons, alive_snoc hA c b h.1 h.2.1]
      simp [ha]
    simp [hn']

private lemma arcMass_succ {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {rule W B : (ℕ → Colour) → History → ℕ} (hA : ArcStructure rule W B)
    {n : ℕ} (hn : 1 ≤ n) (U : ℕ → ℕ → ℝ≥0∞) :
    arcMass a rule W B (n + 1) U = arcMass a rule W B n (arcKernel a U) := by
  unfold arcMass
  rw [levelSum_succ hA]
  apply tsum_congr
  intro c
  apply congrArg (fun z : ℝ≥0∞ => prefixWeight a c * z)
  exact tsum_congr fun h => child_sum hA hn c h U ha0 ha1

private lemma arcMass_mono {a : ℝ} {rule W B : (ℕ → Colour) → History → ℕ}
    {n : ℕ} (hn : 1 ≤ n) {U V : ℕ → ℕ → ℝ≥0∞}
    (hUV : ∀ w b, 1 ≤ w → 1 ≤ b → w + b ≤ n + 1 → U w b ≤ V w b)
    (hA : ArcStructure rule W B) :
    arcMass a rule W B n U ≤ arcMass a rule W B n V := by
  have perim_le {r : History → ℕ} {h : History} (hh : History.Follows r h) :
      History.perim h ≤ h.length + 1 := by
    induction h with
    | nil => rfl
    | cons s h ih =>
      have hprev := ih hh.1
      cases s with
      | grow k => simpa [History.perim, Step.perimAfter] using Nat.add_le_add_right hprev 1
      | split k j side x q V =>
        have hv := hh.2.1
        cases side <;> simp [History.perim, Step.perimAfter] <;> simp [Step.ValidAt] at hv <;> omega
  apply ENNReal.tsum_le_tsum
  intro c
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro h
  dsimp only
  by_cases ha : ArcAlive W B (colourExtend c) h.1
  · have hh : 1 ≤ h.1.length := by simpa only [h.2.1] using hn
    obtain ⟨hw, hb⟩ := alive_pos hh ha
    simp only [ha, ↓reduceIte]
    apply mul_le_mul_right
    apply hUV _ _ hw hb
    rw [hA.sum _ _ h.2.2 hw hb]
    simpa only [h.2.1] using perim_le h.2.2
  · simp [ha]

private lemma arcMass_add (a : ℝ) (rule W B : (ℕ → Colour) → History → ℕ) (n : ℕ)
    (U V : ℕ → ℕ → ℝ≥0∞) :
    arcMass a rule W B n (fun w b => U w b + V w b) =
      arcMass a rule W B n U + arcMass a rule W B n V := by
  unfold arcMass levelSum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro c
  rw [← mul_add, ← ENNReal.tsum_add]
  apply congrArg (fun z => prefixWeight a c * z)
  apply tsum_congr
  intro h
  dsimp only
  by_cases hh : ArcAlive W B (colourExtend c) h.1 <;> simp [hh, mul_add]

private lemma arcMass_mul (a : ℝ) (rule W B : (ℕ → Colour) → History → ℕ) (n : ℕ)
    (U : ℕ → ℕ → ℝ≥0∞) (r : ℝ≥0∞) :
    arcMass a rule W B n (fun w b => r * U w b) = r * arcMass a rule W B n U := by
  unfold arcMass levelSum
  simp_rw [← ENNReal.tsum_mul_left, mul_left_comm r (prefixWeight a _)]
  apply tsum_congr
  intro c
  apply tsum_congr
  intro h
  by_cases hh : ArcAlive W B (colourExtend c) h.1 <;> simp [hh, mul_left_comm]

private lemma aliveMass_arcMass {a : ℝ} {rule W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) {n : ℕ} (hn : 1 ≤ n) :
    aliveMass a rule W B n = arcMass a rule W B n (fun w b => height (w + b)) := by
  unfold aliveMass
  rw [levelSum_indicator (ArcAlive W B) (fun ξ h => peelWeight (rule ξ) h), arcMass, levelSum]
  apply tsum_congr
  intro c
  apply congrArg (fun z => prefixWeight a c * z)
  apply tsum_congr
  intro h
  dsimp only
  by_cases ha : ArcAlive W B (colourExtend c) h.1
  · have hh : 1 ≤ h.1.length := by simpa only [h.2.1] using hn
    obtain ⟨hw, hb⟩ := alive_pos hh ha
    simp only [ha, ↓reduceIte, hA.sum _ _ h.2.2 hw hb, peelWeight_free h.2.2]
  · simp [ha]

private lemma aliveMass_le_startMass {a : ℝ} {rule W B : (ℕ → Colour) → History → ℕ}
    (n : ℕ) (hn : 1 ≤ n) : aliveMass a rule W B n ≤ startMass a rule W B n := by
  unfold aliveMass startMass
  rw [levelSum_indicator (ArcAlive W B) (fun ξ h => peelWeight (rule ξ) h),
    levelSum_indicator (NiceStart W B) (fun ξ h => peelWeight (rule ξ) h)]
  apply ENNReal.tsum_le_tsum
  intro c
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro h
  dsimp only
  by_cases ha : ArcAlive W B (colourExtend c) h.1
  · have hh : 1 ≤ h.1.length := by simpa only [h.2.1] using hn
    have hs : NiceStart W B (colourExtend c) h.1 := ⟨hh, ha _ (by omega)⟩
    simp [ha, hs]
  · simp [ha]

private lemma arcMass_one_bound {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {rule W B : (ℕ → Colour) → History → ℕ} (hA : ArcStructure rule W B)
    (U : ℕ → ℕ → ℝ≥0∞) (hU : U 1 1 ≠ ⊤) :
    arcMass a rule W B 1 U ≠ ⊤ := by
  have hheight : 0 < height 2 := ENNReal.ofReal_pos.mpr (H_pos (by decide))
  have h : arcMass a rule W B 1 U ≤
      (U 1 1 * (height 2)⁻¹) * aliveMass a rule W B 1 := by
    rw [aliveMass_arcMass hA le_rfl, ← arcMass_mul]
    apply arcMass_mono le_rfl _ hA
    intro w b hw hb hp
    have hw' : w = 1 := by omega
    have hb' : b = 1 := by omega
    subst w
    subst b
    rw [mul_assoc, ENNReal.inv_mul_cancel hheight.ne' (by simp [height]), mul_one]
  refine ne_top_of_le_ne_top ?_ h
  apply ENNReal.mul_ne_top (ENNReal.mul_ne_top hU (by simp [hheight.ne']))
  exact ne_top_of_le_ne_top (by rw [startMass_eq ha0 ha1 hA le_rfl]; simp)
    (aliveMass_le_startMass 1 le_rfl)

private lemma H_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro p
  by_cases hp : p = 0
  · subst p
    rw [H_zero]
    exact H_nonneg _
  · have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    rw [H_succ (p := p) (by omega)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hp']
    nlinarith [H_nonneg p]

private lemma H_div_antitone : AntitoneOn (fun p : ℕ => H p / p) {p | 1 ≤ p} := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro p hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [Nat.cast_add, Nat.cast_one]
  rw [H_succ hp]
  apply (div_le_div_iff₀ (by positivity) hp').2
  field_simp
  nlinarith [H_nonneg p]

private lemma H_linear {p : ℕ} (hp : 1 ≤ p) : H p ≤ p * H 1 := by
  have hh := H_div_antitone (show 1 ≤ (1 : ℕ) by rfl) hp hp
  simp only [Nat.cast_one, div_one] at hh
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  simpa [mul_comm] using (div_le_iff₀ hp').1 hh

private lemma H_sq_lower (p : ℕ) : (p : ℝ) * H 1 ^ 2 ≤ H p ^ 2 := by
  induction p with
  | zero => simpa only [Nat.cast_zero, zero_mul] using sq_nonneg (H 0)
  | succ p ih =>
    by_cases hp : p = 0
    · subst p
      simp
    · have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      have hr : ((p : ℝ) + 1 / 2) ^ 2 / p ^ 2 ≥ ((p : ℝ) + 1) / p := by
        rw [ge_iff_le, div_le_div_iff₀ hp' (by positivity)]
        nlinarith
      rw [H_succ (p := p) (by omega), mul_pow, div_pow]
      calc
        _ = (((p : ℝ) + 1) / p) * ((p : ℝ) * H 1 ^ 2) := by
          push_cast
          field_simp
        _ ≤ _ := mul_le_mul hr ih (by positivity) (by positivity)

private lemma H_unbounded (M : ℝ) : ∃ K : ℕ, 1 ≤ K ∧ M < H K := by
  have h₁ : 0 < H 1 := H_pos le_rfl
  obtain ⟨K, hK⟩ := exists_nat_gt (M ^ 2 / H 1 ^ 2)
  have hk : 1 ≤ K := by
    by_contra! h
    have hz : K = 0 := by omega
    subst K
    exact (not_lt_of_ge (show (0 : ℝ) ≤ M ^ 2 / H 1 ^ 2 by positivity)) (by simpa only [Nat.cast_zero] using hK)
  refine ⟨K, hk, ?_⟩
  have hs := (div_lt_iff₀ (sq_pos_of_pos h₁)).1 hK
  have hh := hs.trans_le (H_sq_lower K)
  nlinarith [H_nonneg K, sq_nonneg (H K - M)]

private lemma height_zero : height 0 = 0 := by simp [height, H_zero]

private lemma height_mono : Monotone height := fun _ _ h => ENNReal.ofReal_le_ofReal (H_mono h)

private lemma H_harmonic (p : ℕ) (hp : 1 ≤ p) :
    height p = growWeight * height (p + 1) +
      2 * ∑ d ∈ Finset.range p, fillWeight d * height (p - d) := by
  have swap :
      (∑ i ∈ Finset.Icc 1 p, Cp i * (criticalFillingPartition (p + 1 - i)).toReal) =
        ∑ i ∈ Finset.Icc 1 p, (criticalFillingPartition i).toReal * Cp (p + 1 - i) := by
    apply Finset.sum_bij (fun i _ => p + 1 - i)
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro i hi j hj he
      simp only [Finset.mem_Icc] at hi hj
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨p + 1 - i, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [show p + 1 - (p + 1 - i) = i by omega, mul_comm]
  have hs :
      (∑ i ∈ Finset.Icc 1 p, (criticalFillingPartition i).toReal * Cp (p + 1 - i)) =
        ∑ d ∈ Finset.range p, (criticalFillingPartition (d + 1)).toReal * Cp (p - d) := by
    symm
    apply Finset.sum_bij (fun d _ => d + 1)
    · intro d hd
      simp only [Finset.mem_range] at hd
      simp only [Finset.mem_Icc]
      omega
    · intro d hd e he h
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨i - 1, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro d hd
      rw [Nat.add_sub_add_right]
  have hc := Proofs.Harmonic.Cp_harmonic p hp
  rw [Finset.sum_add_distrib, swap, hs, ← two_mul] at hc
  have hnorm :
      H p = 12 * rc * H (p + 1) +
        2 * ∑ d ∈ Finset.range p, ((criticalFillingPartition (d + 1)).toReal /
          (12 : ℝ) ^ d) * H (p - d) := by
    unfold H
    rw [hc, add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
    congr 1
    · rw [pow_succ]
      field_simp
    · congr 1
      apply Finset.sum_congr rfl
      intro d hd
      have h := Finset.mem_range.mp hd
      have hpow : (12 : ℝ) ^ p = 12 ^ d * 12 ^ (p - d) := by rw [← pow_add]; congr 1; omega
      rw [hpow]
      ring
  have hterm (d : ℕ) :
      0 ≤ ((criticalFillingPartition (d + 1)).toReal / (12 : ℝ) ^ d) * H (p - d) :=
    mul_nonneg (by positivity) (H_nonneg _)
  have hsum : 0 ≤ ∑ d ∈ Finset.range p,
      ((criticalFillingPartition (d + 1)).toReal / (12 : ℝ) ^ d) * H (p - d) :=
    Finset.sum_nonneg fun d _ => hterm d
  unfold height growWeight
  rw [hnorm, ENNReal.ofReal_add (mul_nonneg (by positivity [rc_positive]) (H_nonneg _))
    (mul_nonneg (by norm_num) hsum), ENNReal.ofReal_mul (by positivity [rc_positive]),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_sum_of_nonneg (fun d _ => hterm d)]
  norm_num only [ENNReal.ofReal_ofNat]
  congr 2
  apply Finset.sum_congr rfl
  intro d hd
  rw [fillWeight, ENNReal.ofReal_mul (by positivity), div_eq_mul_one_div,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (criticalFillingPartition_ne_top (d + 1))]

private lemma range_cut (f : ℕ → ℝ≥0∞) {m p : ℕ} (hm : m ≤ p) :
    (∑ d ∈ Finset.range p, if d < m then f d else 0) = ∑ d ∈ Finset.range m, f d := by
  calc
    _ = ∑ d ∈ Finset.range m, if d < m then f d else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hm)
      intro d _ hd
      simp [Finset.mem_range.not.mp hd]
    _ = _ := Finset.sum_congr rfl fun d hd => ite_eq_left (Finset.mem_range.mp hd)

private def productHeight (w b : ℕ) : ℝ≥0∞ := height w * height b

private def half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)

private lemma half_two : half * 2 = 1 := by
  rw [half, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma half_height {p : ℕ} (hp : 1 ≤ p) :
    half * height p = half * growWeight * height (p + 1) +
      ∑ d ∈ Finset.range p, fillWeight d * height (p - d) := by
  conv_lhs => rw [H_harmonic p hp, mul_add, ← mul_assoc, ← mul_assoc, half_two, one_mul]

private lemma critical_kernel {w b : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b) :
    arcKernel (1 / 2) productHeight w b = productHeight w b := by
  have hwcut :
      (∑ d ∈ Finset.range (w + b), fillWeight d * leftValue productHeight w b d) =
        (∑ d ∈ Finset.range w, fillWeight d * height (w - d)) * height b := by
    rw [Finset.sum_mul, ← range_cut _ (show w ≤ w + b by omega)]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d < w <;> simp [leftValue, productHeight, h, mul_assoc]
  have hbcut :
      (∑ d ∈ Finset.range (w + b), fillWeight d * rightValue productHeight w b d) =
        height w * (∑ d ∈ Finset.range b, fillWeight d * height (b - d)) := by
    rw [Finset.mul_sum, ← range_cut _ (show b ≤ w + b by omega)]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d < b <;> simp [rightValue, productHeight, h, mul_left_comm]
  have hcolour : colourWeight (1 / 2) .black = half := by
    unfold colourWeight half
    rw [ite_eq_right (by decide : Colour.black ≠ Colour.white)]
    congr 1
    norm_num
  rw [arcKernel, hcolour]
  change growWeight * (half * (height (w + 1) * height b) +
    half * (height w * height (b + 1))) + _ = height w * height b
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, hwcut, hbcut]
  calc
    _ = (half * growWeight * height (w + 1) + ∑ d ∈ Finset.range w, fillWeight d * height (w - d)) *
          height b + height w *
        (half * growWeight * height (b + 1) + ∑ d ∈ Finset.range b, fillWeight d * height (b - d)) := by ring
    _ = _ := by
      rw [← half_height hw, ← half_height hb]
      calc
        _ = (half * 2) * (height w * height b) := by ring
        _ = _ := by rw [half_two, one_mul]

private def totalHeight (w b : ℕ) : ℝ≥0∞ := height (w + b)

private def lostHeight (w b : ℕ) : ℝ≥0∞ :=
  ∑ d ∈ Finset.range (w + b), fillWeight d *
    ((if w ≤ d then height (w + b - d) else 0) +
      (if b ≤ d then height (w + b - d) else 0))

private lemma height_balance {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {w b : ℕ} (hw : 1 ≤ w) :
    arcKernel a totalHeight w b + lostHeight w b = totalHeight w b := by
  have hc := colourWeight_sum ha0 ha1
  rw [tsum_colour] at hc
  unfold arcKernel lostHeight
  simp only [totalHeight, show w + 1 + b = w + b + 1 by omega, Nat.add_assoc]
  rw [← add_mul, hc, one_mul, add_assoc, ← Finset.sum_add_distrib]
  rw [H_harmonic (w + b) (by omega), two_mul, ← Finset.sum_add_distrib]
  apply congrArg (fun z => growWeight * height (w + (b + 1)) + z)
  apply Finset.sum_congr rfl
  intro d hd
  rw [← mul_add]
  unfold leftValue rightValue totalHeight
  by_cases h₁ : d < w <;> by_cases h₂ : d < b
  all_goals
    simp [h₁, h₂, show w ≤ d ↔ ¬d < w by omega, show b ≤ d ↔ ¬d < b by omega]
  all_goals
    try rw [show w - d + b = w + b - d by omega]
    try rw [show w + (b - d) = w + b - d by omega]
    ring

private lemma fillWeight_pos {d : ℕ} (hd : 1 ≤ d) : 0 < fillWeight d := by
  have hq : 0 < q (d + 1) := by
    have hg₁ := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
    have hg₂ := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    norm_num at hg₁ hg₂
    have hpos := Real.Gamma_pos_of_pos (s := (1 / 2 : ℝ)) (by norm_num)
    have hg₃ : 0 < Real.Gamma (-(3 / 2 : ℝ)) := by nlinarith
    rw [Proofs.QExplicit.q_eq_gamma _ (by omega)]
    have hd' : (2 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 2 ≤ d + 1 by omega)
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (by positivity)
  have he (k : ℕ) : q k = (criticalFillingPartition k).toReal * (1 / 12 : ℝ) ^ k := by
    rw [q, criticalFillingPartition_eq_tsum_count, ENNReal.tsum_toReal_eq]
    · simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.coe_toReal, coe_criticalExposureRadius, simpleBoundaryTriangulationCount_def, rc, one_div]
      exact mul_comm _ _
    · intro n
      exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))
  have hz : criticalFillingPartition (d + 1) ≠ 0 := by
    intro h
    rw [he, h, ENNReal.toReal_zero, zero_mul] at hq
    exact (lt_irrefl _) hq
  exact ENNReal.mul_pos hz (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private def smallHeight (K w b : ℕ) : ℝ≥0∞ :=
  if min w b < K then totalHeight w b else 0

private lemma height_swallow_lower {r d : ℕ} (hr : 1 ≤ r) :
    ENNReal.ofReal (1 / ((d : ℝ) + 1)) * height (r + d) ≤ height r := by
  have hq := H_div_antitone (a := r) (b := r + d) hr (show 1 ≤ r + d by omega) (by omega)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hx : (r : ℝ) + d ≤ r * ((d : ℝ) + 1) := by nlinarith
  simp only [Nat.cast_add] at hq
  have h := (div_le_div_iff₀ (by positivity : 0 < (r : ℝ) + d)
    (by positivity : 0 < (r : ℝ))).1 hq
  have hh : H (r + d) ≤ H r * ((d : ℝ) + 1) := by
    have hrp : (0 : ℝ) < r := by positivity
    have hh : H (r + d) * r ≤ (H r * ((d : ℝ) + 1)) * r := by
      calc
        _ ≤ H r * ((r : ℝ) + d) := h
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left hx (H_nonneg r) using 1
          ring
    simpa only [mul_div_cancel_right₀ _ hrp.ne'] using (div_le_div_iff_of_pos_right hrp).2 hh
  unfold height
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  exact hh

private lemma hazard_exists (K : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≠ ⊤ ∧ ∀ d, 1 ≤ d → d < K →
      δ ≤ fillWeight d * ENNReal.ofReal (1 / ((d : ℝ) + 1)) := by
  induction K with
  | zero => exact ⟨1, by simp, by simp, by omega⟩
  | succ K ih =>
    obtain ⟨δ, hδ, ht, h⟩ := ih
    by_cases hK : 1 ≤ K
    · let c := fillWeight K * ENNReal.ofReal (1 / ((K : ℝ) + 1))
      have hc : 0 < c := ENNReal.mul_pos (fillWeight_pos hK).ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      refine ⟨min δ c, lt_min hδ hc, ne_top_of_le_ne_top ht (min_le_left ..), ?_⟩
      intro d hd hdK
      by_cases he : d = K
      · subst d
        exact min_le_right ..
      · exact (min_le_left ..).trans (h d hd (by omega))
    · exact ⟨δ, hδ, ht, by omega⟩

private lemma hazard {K w b : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b) {δ : ℝ≥0∞}
    (hδ : ∀ d, 1 ≤ d → d < K → δ ≤ fillWeight d * ENNReal.ofReal (1 / ((d : ℝ) + 1))) :
    δ * smallHeight K w b ≤ lostHeight w b := by
  by_cases hs : min w b < K
  · rw [smallHeight, ite_eq_left hs, totalHeight]
    rcases min_choice w b with he | he
    · have hkw : w < K := he ▸ hs
      calc
        _ ≤ fillWeight w * height b := by
          calc
            _ ≤ (fillWeight w * ENNReal.ofReal (1 / ((w : ℝ) + 1))) * height (w + b) :=
              mul_le_mul_left (hδ w hw hkw) _
            _ ≤ _ := by
              rw [mul_assoc, add_comm w b]
              exact mul_le_mul_right (height_swallow_lower hb) _
        _ ≤ _ := by
          apply le_trans _ (Finset.single_le_sum (f := fun d =>
            fillWeight d * ((if w ≤ d then height (w + b - d) else 0) +
              (if b ≤ d then height (w + b - d) else 0))) (fun _ _ => zero_le)
                (Finset.mem_range.mpr (show w < w + b by omega)))
          simp only [le_rfl, ↓reduceIte, Nat.add_sub_cancel_left]
          exact mul_le_mul_right le_self_add _
    · have hkb : b < K := he ▸ hs
      calc
        _ ≤ fillWeight b * height w := by
          calc
            _ ≤ (fillWeight b * ENNReal.ofReal (1 / ((b : ℝ) + 1))) * height (w + b) :=
              mul_le_mul_left (hδ b hb hkb) _
            _ ≤ _ := by
              rw [mul_assoc]
              exact mul_le_mul_right (height_swallow_lower hw) _
        _ ≤ _ := by
          apply le_trans _ (Finset.single_le_sum (f := fun d =>
            fillWeight d * ((if w ≤ d then height (w + b - d) else 0) +
              (if b ≤ d then height (w + b - d) else 0))) (fun _ _ => zero_le)
                (Finset.mem_range.mpr (show b < w + b by omega)))
          simp only [le_rfl, ↓reduceIte, Nat.add_sub_cancel]
          exact mul_le_mul_right le_add_self _
  · simp [smallHeight, hs]

private lemma largeHeight_bound {K w b : ℕ} (hK : 1 ≤ K) :
    totalHeight w b ≤ smallHeight K w b +
      (2 / height K) * productHeight w b := by
  by_cases hs : min w b < K
  · rw [smallHeight, ite_eq_left hs]
    exact le_self_add
  · have hkw : K ≤ w := by omega
    have hkb : K ≤ b := by omega
    let m := max w b
    have hm : 1 ≤ m := le_trans hK (le_trans hkw (le_max_left ..))
    have hr : H (w + b) ≤ 2 * H m := by
      have hw : w ≤ m := le_max_left ..
      have hb : b ≤ m := le_max_right ..
      have h := H_div_antitone (a := m) (b := 2 * m) hm (show 1 ≤ 2 * m by omega) (by omega)
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      apply (H_mono (show w + b ≤ 2 * m by omega)).trans
      simp only [Nat.cast_mul, Nat.cast_ofNat] at h
      rw [div_le_div_iff₀ (by positivity) hm'] at h
      nlinarith
    have ht : height (w + b) ≤ 2 * height m := by
      have h := ENNReal.ofReal_le_ofReal hr
      rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
    have hpos : height K ≠ 0 := (ENNReal.ofReal_pos.mpr (H_pos hK)).ne'
    have htop : height K ≠ ⊤ := by simp [height]
    have hprod : height K * height m ≤ productHeight w b := by
      rcases max_choice w b with he | he
      · change m = w at he
        rw [he, productHeight, mul_comm (height K)]
        exact mul_le_mul_right (height_mono hkb) _
      · change m = b at he
        rw [he, productHeight]
        exact mul_le_mul_left (height_mono hkw) _
    rw [smallHeight, ite_eq_right hs, zero_add]
    apply ht.trans
    calc
      _ = (2 / height K) * (height K * height m) := by
        rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel_left hpos htop]
      _ ≤ _ := mul_le_mul_right hprod _

private lemma tendsto_critical {rule W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) :
    Tendsto (aliveMass (1 / 2) rule W B) atTop (𝓝 0) := by
  let A (n : ℕ) := arcMass (1 / 2) rule W B (n + 1) totalHeight
  let P (n : ℕ) := arcMass (1 / 2) rule W B (n + 1) productHeight
  have he (n : ℕ) : aliveMass (1 / 2) rule W B (n + 1) = A n :=
    aliveMass_arcMass hA (by omega)
  have hP (n : ℕ) : P n ≤ P 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply le_trans _ ih
      change arcMass (1 / 2) rule W B (n + 1 + 1) productHeight ≤ P n
      rw [arcMass_succ (by norm_num) (by norm_num) hA (by omega)]
      apply arcMass_mono (by omega) _ hA
      intro w b hw hb _
      exact (critical_kernel hw hb).le
  have hPtop : P 0 ≠ ⊤ :=
    arcMass_one_bound (by norm_num) (by norm_num) hA productHeight
      (ENNReal.mul_ne_top (by simp [height]) (by simp [height]))
  have hAtop : A 0 ≠ ⊤ := by
    rw [← he]
    exact ne_top_of_le_ne_top (by rw [startMass_eq (by norm_num) (by norm_num) hA le_rfl]; simp)
      (aliveMass_le_startMass 1 le_rfl)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine Tendsto.congr (fun n => (he n).symm) ?_
  refine tendsto_order.2 ⟨fun _ h => (not_lt_of_ge zero_le h).elim, fun ε hε => ?_⟩
  obtain ⟨η, hη, hηε⟩ := exists_between hε
  have hηtop : η ≠ ⊤ := ne_top_of_lt hηε
  have hηpos := ENNReal.toReal_pos hη.ne' hηtop
  obtain ⟨K, hK, hHK⟩ := H_unbounded ((2 * P 0).toReal / η.toReal)
  have hlarge : (2 / height K) * P 0 < η := by
    rw [show (2 / height K) * P 0 = (2 * P 0) / height K by
      simp only [div_eq_mul_inv]; ac_rfl]
    apply ENNReal.div_lt_of_lt_mul
    have ht : η * height K ≠ ⊤ := ENNReal.mul_ne_top hηtop (by simp [height])
    apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by simp) hPtop) ht).1
    rw [ENNReal.toReal_mul (a := η), height, ENNReal.toReal_ofReal (H_nonneg _)]
    simpa only [mul_comm η.toReal] using (div_lt_iff₀ hηpos).1 hHK
  obtain ⟨δ, hδ, hδtop, hδbound⟩ := hazard_exists K
  let D (n : ℕ) := arcMass (1 / 2) rule W B (n + 1) (smallHeight K)
  have hstep (n : ℕ) : A (n + 1) + δ * D n ≤ A n := by
    change arcMass (1 / 2) rule W B (n + 1 + 1) totalHeight + δ * D n ≤ A n
    rw [arcMass_succ (by norm_num) (by norm_num) hA (by omega)]
    change _ + δ * arcMass _ _ _ _ _ _ ≤ _
    rw [← arcMass_mul, ← arcMass_add]
    apply arcMass_mono (by omega) _ hA
    intro w b hw hb _
    rw [← height_balance (a := 1 / 2) (by norm_num) (by norm_num) hw]
    exact add_le_add_right (hazard hw hb hδbound) _
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, δ * D i) + A n ≤ A 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, add_comm (δ * D n)]
      exact (add_le_add_right (hstep n) _).trans ih
  have hfin : (∑' n, δ * D n) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hAtop
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun n => le_self_add.trans (hsum n)
  have hlimD : Tendsto D atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin)
      (a := δ⁻¹) (Or.inr (by simp [hδ.ne']))
    simpa only [mul_zero, ENNReal.mul_inv_cancel_left hδ.ne' hδtop,
      ← mul_assoc, ENNReal.inv_mul_cancel hδ.ne' hδtop, one_mul] using hh
  have hbound (n : ℕ) : A n ≤ D n + (2 / height K) * P 0 := by
    apply le_trans _ (add_le_add_right (mul_le_mul_right (hP n) _) _)
    change _ ≤ arcMass _ _ _ _ _ _ + _ * arcMass _ _ _ _ _ _
    rw [← arcMass_mul, ← arcMass_add]
    exact arcMass_mono (by omega) (fun w b _ _ _ => largeHeight_bound hK) hA
  have hlim := hlimD.add tendsto_const_nhds (b := (2 / height K) * P 0)
  have hlt : 0 + (2 / height K) * P 0 < ε := by simpa using hlarge.trans hηε
  exact ((tendsto_order.1 hlim).2 ε hlt).mono fun n hn => (hbound n).trans_lt hn

/-! Off criticality the arc with the smaller growth probability admits a geometric tilt. -/

private def fillSeries (z : ℝ) : ℝ :=
  1 / 2 + ((1 - z) ^ (3 / 2 : ℝ) - 1) / (2 * Real.sqrt 3 * z)

private lemma fill_series {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) :
    (∑' d, fillWeight d * ENNReal.ofReal z ^ d) = ENNReal.ofReal (fillSeries z) := by
  let f (p : ℕ) := (criticalFillingPartition p).toReal * (z / 12) ^ p
  have hf : HasSum f (z / 12 / 2 +
      ((1 - 12 * (z / 12)) ^ (3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) :=
    hasSum_criticalFillingPartition_mul_pow (by positivity) (by linarith)
  have ht := (hasSum_nat_add_iff' 1).mpr hf
  have h (d : ℕ) :
      f (d + 1) * (12 / z) = (criticalFillingPartition (d + 1)).toReal / (12 : ℝ) ^ d * z ^ d := by
    dsimp [f]
    rw [pow_succ, div_pow]
    field_simp
  have hs : HasSum (fun d => (criticalFillingPartition (d + 1)).toReal / (12 : ℝ) ^ d * z ^ d)
      (fillSeries z) := by
    convert ht.mul_right (12 / z) using 1
    · ext d
      exact (h d).symm
    · simp only [Finset.sum_range_one, f, criticalFillingPartition_zero, ENNReal.toReal_zero, zero_mul,
        sub_zero]
      unfold fillSeries
      rw [show 1 - 12 * (z / 12) = 1 - z by ring]
      field_simp
      ring
  have hn (d : ℕ) :
      0 ≤ (criticalFillingPartition (d + 1)).toReal / (12 : ℝ) ^ d * z ^ d := by positivity
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn hs.summable]
  apply tsum_congr
  intro d
  rw [fillWeight, ENNReal.ofReal_mul (by positivity),
    show (criticalFillingPartition (d + 1)).toReal / (12 : ℝ) ^ d =
      (criticalFillingPartition (d + 1)).toReal * (1 / (12 : ℝ) ^ d) by ring,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (criticalFillingPartition_ne_top (d + 1)), ENNReal.ofReal_pow hz.le]

private lemma fillSeries_nonneg {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) :
    0 ≤ fillSeries z := by
  have h : 0 < ENNReal.ofReal (fillSeries z) := by
    rw [← fill_series hz hz₁]
    apply lt_of_lt_of_le _ (ENNReal.le_tsum (a := 1))
    exact ENNReal.mul_pos (fillWeight_pos le_rfl).ne'
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hz).ne')
  exact (ENNReal.ofReal_pos.mp h).le

private def tiltedRate (a z : ℝ) : ℝ :=
  12 * rc * (a / z + (1 - a)) + fillSeries z + fillSeries 1

private lemma tiltedRate_nonneg {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hz : 0 < z) (hz₁ : z ≤ 1) : 0 ≤ tiltedRate a z := by
  unfold tiltedRate
  exact add_nonneg (add_nonneg
    (mul_nonneg (by positivity [rc_positive]) (add_nonneg (div_nonneg ha0 hz.le) (sub_nonneg.mpr ha1)))
    (fillSeries_nonneg hz hz₁)) (fillSeries_nonneg zero_lt_one le_rfl)

private lemma tiltedRate_lt {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ tiltedRate a z < 1 := by
  let t := (1 - 2 * a) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : t < 1 := by dsimp [t]; linarith
  let z := 1 - t ^ 2
  have hz : 0 < z := by dsimp [z]; nlinarith
  have hz₁ : z < 1 := by dsimp [z]; nlinarith
  refine ⟨z, hz, hz₁, ?_⟩
  have hrpow : (1 - z) ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [show 1 - z = t ^ 2 by dsimp [z]; ring,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq ht.le]
    ring
  have hs : 0 < Real.sqrt 3 := by positivity
  have hr :
      tiltedRate a z = 1 + t ^ 2 * (2 * a - 1 + t) / (2 * Real.sqrt 3 * z) := by
    unfold tiltedRate fillSeries
    rw [rc_eq, hrpow]
    norm_num
    field_simp
    dsimp [z]
    ring
  rw [hr]
  have hneg : 2 * a - 1 + t < 0 := by dsimp [t]; linarith
  have h := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hneg)
    (show 0 < 2 * Real.sqrt 3 * z by positivity)
  linarith

private def tilt (z : ℝ) (w : ℕ) : ℝ≥0∞ := (ENNReal.ofReal z⁻¹) ^ w

private lemma tilt_ge_one {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (w : ℕ) :
    1 ≤ tilt z w := by
  apply one_le_pow₀
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_inv₀ hz |>.2 hz₁)

private lemma tilt_swallow {z : ℝ} (hz : 0 < z) {w d : ℕ} (hd : d ≤ w) :
    tilt z (w - d) = tilt z w * ENNReal.ofReal z ^ d := by
  have hmul : ENNReal.ofReal z⁻¹ * ENNReal.ofReal z = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hz.ne', ENNReal.ofReal_one]
  unfold tilt
  nth_rw 2 [← Nat.sub_add_cancel hd]
  rw [pow_add, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]

private lemma tilt_rate_apply {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hz : 0 < z) (hz₁ : z ≤ 1) :
    growWeight * (colourWeight a .white * ENNReal.ofReal z⁻¹ + colourWeight a .black) +
        ∑' d, fillWeight d * (ENNReal.ofReal z ^ d + 1) =
      ENNReal.ofReal (tiltedRate a z) := by
  simp_rw [mul_add]
  rw [ENNReal.tsum_add]
  simp only [mul_one]
  have h1 := fill_series (z := 1) zero_lt_one le_rfl
  simp only [ENNReal.ofReal_one, one_pow, mul_one] at h1
  rw [fill_series hz hz₁, h1, tiltedRate, ENNReal.ofReal_add
    (add_nonneg (by positivity [rc_positive]) (fillSeries_nonneg hz hz₁)) (fillSeries_nonneg zero_lt_one le_rfl),
    ENNReal.ofReal_add (by positivity [rc_positive]) (fillSeries_nonneg hz hz₁)]
  unfold growWeight colourWeight
  rw [ENNReal.ofReal_mul (show 0 ≤ 12 * rc by positivity [rc_positive]), ENNReal.ofReal_add
    (div_nonneg ha0 hz.le) (sub_nonneg.mpr ha1)]
  simp only [reduceCtorEq, ↓reduceIte]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul ha0]
  ring

private lemma tilted_kernel {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hz : 0 < z) (hz₁ : z ≤ 1) (w b : ℕ) :
    arcKernel a (fun w _ => tilt z w) w b ≤ ENNReal.ofReal (tiltedRate a z) * tilt z w := by
  rw [← tilt_rate_apply ha0 ha1 hz hz₁]
  unfold arcKernel
  rw [add_mul]
  apply add_le_add
  · dsimp only
    rw [show tilt z (w + 1) = tilt z w * ENNReal.ofReal z⁻¹ by exact pow_succ _ _]
    ring_nf
    exact le_rfl
  · rw [← ENNReal.tsum_mul_right]
    apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (w + b)))
    apply Finset.sum_le_sum
    intro d hd
    rw [mul_assoc, add_mul]
    apply mul_le_mul_right
    apply add_le_add
    · unfold leftValue
      by_cases hh : d < w
      · rw [ite_eq_left hh]
        change tilt z (w - d) ≤ _
        rw [tilt_swallow hz hh.le, mul_comm]
      · simp [hh]
    · unfold rightValue
      split <;> simp

private lemma arcKernel_swap (a : ℝ) (U : ℕ → ℕ → ℝ≥0∞) (w b : ℕ) :
    arcKernel a (fun w b => U b w) w b = arcKernel (1 - a) U b w := by
  unfold arcKernel colourWeight leftValue rightValue
  simp only [reduceCtorEq, ↓reduceIte, sub_sub_cancel]
  rw [show w + b = b + w by omega, add_comm (ENNReal.ofReal a * U b (w + 1))]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [add_comm]

private lemma tendsto_of_tilt {a g : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hg0 : 0 ≤ g) (hg1 : g < 1)
    {rule W B : (ℕ → Colour) → History → ℕ} (hA : ArcStructure rule W B)
    (U : ℕ → ℕ → ℝ≥0∞) (hU : ∀ w b, 1 ≤ U w b) (hUtop : U 1 1 ≠ ⊤)
    (hstep : ∀ w b, arcKernel a U w b ≤ ENNReal.ofReal g * U w b) :
    Tendsto (aliveMass a rule W B) atTop (𝓝 0) := by
  let P (n : ℕ) := arcMass a rule W B (n + 1) U
  have hPtop : P 0 ≠ ⊤ := arcMass_one_bound ha0 ha1 hA U hUtop
  have hP (n : ℕ) : P n ≤ ENNReal.ofReal g ^ n * P 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      change arcMass a rule W B (n + 1 + 1) U ≤ _
      rw [arcMass_succ ha0 ha1 hA (by omega)]
      calc
        _ ≤ ENNReal.ofReal g * P n := by
          change _ ≤ ENNReal.ofReal g * arcMass a rule W B (n + 1) U
          rw [← arcMass_mul]
          exact arcMass_mono (by omega) (fun w b _ _ _ => hstep w b) hA
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_right ih _
  have hbound (n : ℕ) : aliveMass a rule W B (n + 1) ≤
      ENNReal.ofReal (H 1 * ((n : ℝ) + 2)) * (ENNReal.ofReal g ^ n * P 0) := by
    rw [aliveMass_arcMass hA (by omega)]
    apply le_trans _ (mul_le_mul_right (hP n) _)
    change _ ≤ _ * arcMass a rule W B (n + 1) U
    rw [← arcMass_mul]
    apply arcMass_mono (by omega) _ hA
    intro w b hw hb hp
    have hc : ((w + b : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
      exact_mod_cast (show w + b ≤ n + 2 by omega)
    have h : H (w + b) ≤ H 1 * ((n : ℝ) + 2) := calc
      _ ≤ H 1 * (w + b : ℕ) := by simpa [mul_comm] using H_linear (p := w + b) (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (H_nonneg _)
    apply (ENNReal.ofReal_le_ofReal h).trans
    simpa only [mul_one] using mul_le_mul_right (hU w b) (ENNReal.ofReal (H 1 * ((n : ℝ) + 2)))
  have ht : Tendsto (fun n : ℕ => H 1 * ((n : ℝ) + 2) * (g ^ n * (P 0).toReal))
      atTop (𝓝 0) := by
    have hlin := tendsto_self_mul_const_pow_of_lt_one hg0 hg1
    have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg1
    have h := (hlin.add (hgeom.const_mul 2)).const_mul (H 1 * (P 0).toReal)
    simp only [mul_zero, add_zero] at h
    exact h.congr (fun n => by ring)
  have ht' : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (H 1 * ((n : ℝ) + 2)) * (ENNReal.ofReal g ^ n * P 0)) atTop (𝓝 0) := by
    have ht'' := (ENNReal.continuous_ofReal.tendsto 0).comp ht
    simp only [ENNReal.ofReal_zero, Function.comp_def] at ht''
    apply ht''.congr
    intro n
    rw [ENNReal.ofReal_mul (by positivity [H_nonneg 1]), ENNReal.ofReal_mul (pow_nonneg hg0 _),
      ENNReal.ofReal_pow hg0, ENNReal.ofReal_toReal hPtop]
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => zero_le) hbound

/-- At every density strictly between zero and one, the mass still carrying both arcs tends to zero. -/
theorem tendsto_aliveMass {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {rule : (ℕ → Colour) → History → ℕ} {W B : (ℕ → Colour) → History → ℕ}
    (hA : ArcStructure rule W B) :
    Tendsto (aliveMass a rule W B) atTop (𝓝 0) := by
  rcases lt_trichotomy a (1 / 2) with ha | rfl | ha
  · obtain ⟨z, hz, hz₁, hg⟩ := tiltedRate_lt ha0 ha
    apply tendsto_of_tilt ha0.le ha1.le (tiltedRate_nonneg ha0.le ha1.le hz hz₁.le) hg hA
      (fun w _ => tilt z w) (fun w _ => tilt_ge_one hz hz₁.le w)
    · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    · exact tilted_kernel ha0.le ha1.le hz hz₁.le
  · exact tendsto_critical hA
  · have hb0 : 0 < 1 - a := sub_pos.mpr ha1
    have hb1 : 1 - a ≤ 1 := by linarith
    obtain ⟨z, hz, hz₁, hg⟩ := tiltedRate_lt hb0 (by linarith)
    apply tendsto_of_tilt ha0.le ha1.le (tiltedRate_nonneg hb0.le hb1 hz hz₁.le) hg hA
      (fun _ b => tilt z b) (fun _ b => tilt_ge_one hz hz₁.le b)
    · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    · intro w b
      rw [arcKernel_swap a (fun w _ => tilt z w)]
      exact tilted_kernel hb0.le hb1 hz hz₁.le b w

end PercolationLooptrees.Peeling
