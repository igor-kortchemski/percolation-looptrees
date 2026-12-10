module

public import PercolationLooptrees.Defs.Appendix
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.Compact
public import Mathlib.GroupTheory.OrderOfElement
public import BGW.StableTrees.Scalar.WalkCF
public import BGW.StableTrees.Scalar.Analytic

/-!
# Helpers for Lemma 6.6

Proof of the corrected Lemma 6.6: under `F(z) = z + c (1 − z)^α + o(|1 − z|^α)` (`c > 0`), with
`S_N` the walk with step law `ξ`, `P(S_N = N − k) ≤ c₁ N^{−1/α} exp(−c₂ k^α/N)`.

Route (instead of the contour integral on a circle of radius `< 1`):
* the atom bound `sup_l P(S_n = l) ≤ A n^{−1/α}`, by Fourier inversion on the unit circle with
  `|F(e^{it})| ≤ exp(−a |t|^α)` on `[−π, π]` (expansion near `0`, span one away from `0`);
* the deficit tail `P(S_n ≤ n − m) ≤ B exp(−c₀ m^α/n)`, by a Chernoff bound with the real Laplace
  bound `e^t F(e^{−t}) ≤ exp(K t^α)`;
* the split `S_N = S_{N₁} + S'_{N₂}` (`N₁ = ⌊N/2⌋`): one of the two halves has deficit `≥ k/2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace PercolationLooptrees.Proofs.Lemma6_6

/-! ### The walk law -/

private theorem walkProb_zero (ξ : ℕ → ℝ) (k : ℕ) :
    walkProb ξ 0 k = if k = 0 then 1 else 0 := rfl

private theorem walkProb_succ (ξ : ℕ → ℝ) (n k : ℕ) :
    walkProb ξ (n + 1) k = ∑ j ∈ Finset.range (k + 1), walkProb ξ n j * ξ (k - j) := rfl

private theorem walkProb_nonneg {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (n k : ℕ) :
    0 ≤ walkProb ξ n k := by
  induction n generalizing k with
  | zero => rw [walkProb_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [walkProb_succ]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (hξ0 _)

private theorem hasSum_walkProb {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1) (n : ℕ) :
    HasSum (walkProb ξ n) 1 := by
  induction n with
  | zero =>
    have h : walkProb ξ 0 = fun k => if k = 0 then (1 : ℝ) else 0 :=
      funext fun k => walkProb_zero ξ k
    rw [h]; exact hasSum_ite_eq 0 1
  | succ n ih =>
    have hf : Summable fun j => ‖walkProb ξ n j‖ :=
      ih.summable.congr fun j => (Real.norm_of_nonneg (walkProb_nonneg hξ0 n j)).symm
    have hg : Summable fun j => ‖ξ j‖ :=
      hξ1.summable.congr fun j => (Real.norm_of_nonneg (hξ0 j)).symm
    have hs : Summable (walkProb ξ (n + 1)) :=
      (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm
    rw [hs.hasSum_iff]
    calc ∑' m, walkProb ξ (n + 1) m
        = ∑' m, ∑ j ∈ Finset.range (m + 1), walkProb ξ n j * ξ (m - j) := rfl
      _ = (∑' j, walkProb ξ n j) * ∑' j, ξ j :=
          (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg).symm
      _ = 1 := by rw [ih.tsum_eq, hξ1.tsum_eq, one_mul]

private theorem summable_norm_mul_pow {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Summable f)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable fun j => ‖(f j : ℂ) * z ^ j‖ := by
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hf
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hf0 j)]
  exact mul_le_of_le_one_right (hf0 j) (pow_le_one₀ (norm_nonneg _) hz)

/-- The generating function of `S_n` is `F^n` on the closed unit disc. -/
private theorem hasSum_walkProb_pow {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    HasSum (fun j => (walkProb ξ n j : ℂ) * z ^ j) (pgf ξ z ^ n) := by
  induction n with
  | zero =>
    have h : (fun j => (walkProb ξ 0 j : ℂ) * z ^ j) = fun j => if j = 0 then (1 : ℂ) else 0 := by
      funext j
      by_cases hj : j = 0
      · subst hj; simp [walkProb_zero]
      · simp [walkProb_zero, hj]
    rw [h, pow_zero]; exact hasSum_ite_eq 0 1
  | succ n ih =>
    have hf := summable_norm_mul_pow (walkProb_nonneg hξ0 n) (hasSum_walkProb hξ0 hξ1 n).summable hz
    have hg := summable_norm_mul_pow hξ0 hξ1.summable hz
    have hs := (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm
    have heq : ∀ m, ∑ j ∈ Finset.range (m + 1),
        (walkProb ξ n j : ℂ) * z ^ j * ((ξ (m - j) : ℂ) * z ^ (m - j)) =
        (walkProb ξ (n + 1) m : ℂ) * z ^ m := by
      intro m
      rw [walkProb_succ, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Complex.ofReal_mul,
        show z ^ m = z ^ j * z ^ (m - j) by rw [← pow_add, Nat.add_sub_of_le hjm]]
      ring
    have h2 := hs.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg, ih.tsum_eq] at h2
    rw [pow_succ]
    show HasSum _ (pgf ξ z ^ n * ∑' j, (ξ j : ℂ) * z ^ j)
    convert h2 using 1
    funext m
    exact (heq m).symm

/-- `P(S_{a+b} = m) = Σ_j P(S_a = j) P(S_b = m − j)`. -/
private theorem walkProb_add (ξ : ℕ → ℝ) (a b m : ℕ) :
    walkProb ξ (a + b) m =
      ∑ j ∈ Finset.range (m + 1), walkProb ξ a j * walkProb ξ b (m - j) := by
  induction b generalizing m with
  | zero =>
    rw [Nat.add_zero, Finset.sum_eq_single m]
    · rw [Nat.sub_self, walkProb_zero, ite_eq_left rfl, mul_one]
    · intro j hj hjm
      have : m - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      rw [walkProb_zero, ite_eq_right this, mul_zero]
    · intro h; exact absurd (Finset.self_mem_range_succ m) h
  | succ b ih =>
    rw [← add_assoc, walkProb_succ]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm' (t' := Finset.range (m + 1)) (s' := fun j => Finset.Ico j (m + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [walkProb_succ, Finset.mul_sum, Finset.sum_Ico_eq_sum_range,
        show m + 1 - j = m - j + 1 by omega]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [show j + i - j = i by omega, show m - (j + i) = m - j - i by omega]
      ring
    · intro i j
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega

/-! ### The generating function -/

private theorem pgf_ofReal (ξ : ℕ → ℝ) (x : ℝ) :
    pgf ξ (x : ℂ) = ((∑' k, ξ k * x ^ k : ℝ) : ℂ) := by
  simp only [pgf, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem pgf_conj (ξ : ℕ → ℝ) (z : ℂ) :
    pgf ξ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (pgf ξ z) := by
  simp only [pgf, Complex.conj_tsum, map_mul, map_pow, Complex.conj_ofReal]

private theorem norm_pgf_exp_neg (ξ : ℕ → ℝ) (t : ℝ) :
    ‖pgf ξ (Complex.exp ((-t : ℝ) * Complex.I))‖ = ‖pgf ξ (Complex.exp (t * Complex.I))‖ := by
  have h : Complex.exp ((-t : ℝ) * Complex.I) = (starRingEnd ℂ) (Complex.exp (t * Complex.I)) := by
    rw [← Complex.exp_conj]; congr 1; simp
  rw [h, pgf_conj, Complex.norm_conj]

private theorem norm_pgf_le_one {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖pgf ξ z‖ ≤ 1 := by
  have hs := summable_norm_mul_pow hξ0 hξ1.summable hz
  calc ‖pgf ξ z‖ ≤ ∑' k, ‖(ξ k : ℂ) * z ^ k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, ξ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) hs hξ1.summable
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hξ0 k)]
        exact mul_le_of_le_one_right (hξ0 k) (pow_le_one₀ (norm_nonneg _) hz)
    _ = 1 := hξ1.tsum_eq

private theorem continuous_pgf_circle {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1) :
    Continuous fun θ : ℝ => pgf ξ (Complex.exp (θ * Complex.I)) := by
  have hf : ∀ k : ℕ, Continuous fun θ : ℝ => (ξ k : ℂ) * Complex.exp (θ * Complex.I) ^ k :=
    fun k => by fun_prop
  exact continuous_tsum hf hξ1.summable (fun k θ => le_of_eq (by
    rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hξ0 k)]))

/-- The expansion forces `ξ(0) > 0` (otherwise `F(x) ≤ x` on `[0, 1]`). -/
private theorem xi_zero_pos {α c : ℝ} (hc : 0 < c) {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k)
    (hξ1 : HasSum ξ 1)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - 1‖ < δ →
      ‖pgf ξ z - z - (c : ℂ) * (1 - z) ^ (α : ℂ)‖ ≤ ε * ‖z - 1‖ ^ α) : 0 < ξ 0 := by
  rcases (hξ0 0).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨δ, hδ, hδ'⟩ := hexp (c / 2) (by positivity)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (δ / 2) (1 / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsδ : s < δ := by rw [hs]; have := min_le_left (δ / 2) (1 / 2); linarith
  have hs1 : s ≤ 1 / 2 := by rw [hs]; exact min_le_right _ _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 - s := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hx1 : x ≤ 1 := by rw [hx]; linarith
  have hsum : Summable fun k => ξ k * x ^ k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hξ0 k) (pow_nonneg hx0 k))
      (fun k => mul_le_of_le_one_right (hξ0 k) (pow_le_one₀ hx0 hx1)) hξ1.summable
  have hP : ∑' k, ξ k * x ^ k ≤ x := by
    have h1 : HasSum (fun k => ξ k * x) x := by simpa using hξ1.mul_right x
    refine hasSum_le (fun k => ?_) hsum.hasSum h1
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, ← h]; simp
    · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hx0 hx1 hk.ne') (hξ0 k)
  have hz1 : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have hzs : ‖(x : ℂ) - 1‖ = s := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), hx]
    ring
  have hb := hδ' x hz1 (by rw [hzs]; exact hsδ)
  have hcp : ((1 : ℂ) - x) ^ (α : ℂ) = ((s ^ α : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hs0.le, hx, Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel]
  rw [hzs, hcp, pgf_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hb
  have habs := neg_abs_le (∑' k, ξ k * x ^ k - x - c * s ^ α)
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs0 α
  have := mul_pos hc hsα
  linarith

/-! ### Characteristic function on the unit circle -/

private theorem one_sub_exp_polar {t : ℝ} (ht0 : 0 < t) (htπ : t ≤ Real.pi) :
    1 - Complex.exp (t * Complex.I) =
      Complex.exp ((Real.log (2 * Real.sin (t / 2)) : ℂ) +
        ((t / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hs : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (t / 2)
    have h2 := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    linarith
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h1 := Real.sin_two_mul (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at h1
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity), Complex.exp_mul_I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hcos, hsin]
  push_cast
  ring

private theorem cos_arg_le {α t : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ht0 : 0 < t)
    (htπ : t ≤ Real.pi) :
    Real.cos ((t / 2 - Real.pi / 2) * α - t) ≤ Real.cos (α * Real.pi / 2) := by
  rw [← Real.cos_neg ((t / 2 - Real.pi / 2) * α - t)]
  have hπ := Real.pi_pos
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact div_nonneg (mul_nonneg (by linarith) hπ.le) zero_le_two
  · have h := mul_nonneg (sub_nonneg.mpr htπ) (by linarith : (0 : ℝ) ≤ 2 - α)
    linarith
  · have h := mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ 2 - α)
    linarith

private theorem cos_eq_one_sub_two_sin_sq (t : ℝ) :
    Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (t / 2)
  have h2 := Real.sin_sq_add_cos_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h1
  linarith

/-- Geometry of `1 − e^{it}` for `0 < t ≤ π`, with `r = 2 sin(t/2) = |1 − e^{it}|`. -/
private theorem circle_geom {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {t : ℝ} (ht0 : 0 < t)
    (htπ : t ≤ Real.pi) :
    ‖Complex.exp (t * Complex.I) - 1‖ = 2 * Real.sin (t / 2) ∧
    ‖Complex.exp (-(t * Complex.I)) * (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ)‖ =
      (2 * Real.sin (t / 2)) ^ α ∧
    (Complex.exp (-(t * Complex.I)) * (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ)).re ≤
      (2 * Real.sin (t / 2)) ^ α * Real.cos (α * Real.pi / 2) ∧
    2 / Real.pi * t ≤ 2 * Real.sin (t / 2) := by
  have hs2 : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos2 := cos_eq_one_sub_two_sin_sq t
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * Real.sin (t / 2) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = t / 2 - Real.pi / 2 := ⟨_, rfl⟩
  have hw : 1 - Complex.exp (t * Complex.I) =
      Complex.exp ((Real.log r : ℂ) + (φ : ℂ) * Complex.I) := by
    rw [hr, hφ]; exact one_sub_exp_polar ht0 htπ
  have hLre : ((Real.log r : ℂ) + (φ : ℂ) * Complex.I).re = Real.log r := by simp
  have hLim : ((Real.log r : ℂ) + (φ : ℂ) * Complex.I).im = φ := by simp
  have hnw : ‖1 - Complex.exp (t * Complex.I)‖ = r := by
    rw [hw, Complex.norm_exp, hLre, Real.exp_log hr0]
  have hpow : (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ) =
      Complex.exp (((Real.log r : ℂ) + (φ : ℂ) * Complex.I) * α) := by
    rw [hw, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
    · rw [hLim, hφ]; linarith [Real.pi_pos]
    · rw [hLim, hφ]; linarith [Real.pi_pos]
  have hU : Complex.exp (-(t * Complex.I)) * (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ) =
      Complex.exp ((Real.log r * α : ℝ) + ((φ * α - t : ℝ) : ℂ) * Complex.I) := by
    rw [hpow, ← Complex.exp_add]; congr 1; push_cast; ring
  have hre : ((Real.log r * α : ℝ) + ((φ * α - t : ℝ) : ℂ) * Complex.I : ℂ).re =
      Real.log r * α := by simp
  have him : ((Real.log r * α : ℝ) + ((φ * α - t : ℝ) : ℂ) * Complex.I : ℂ).im =
      φ * α - t := by simp
  have hRr : r ^ α = Real.exp (Real.log r * α) := Real.rpow_def_of_pos hr0 α
  refine ⟨by rw [norm_sub_rev, hnw], ?_, ?_, ?_⟩
  · rw [hU, Complex.norm_exp, hre, hRr]
  · rw [hU, Complex.exp_re, hre, him, hRr]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [hφ]; exact cos_arg_le hα1 hα2 ht0 htπ
  · have hcb := Real.cos_le_one_sub_mul_cos_sq (x := t) (by rw [abs_of_pos ht0]; exact htπ)
    have e1 : 2 / Real.pi ^ 2 * t ^ 2 = 2 * (t ^ 2 / Real.pi ^ 2) := by ring
    have e2 : (2 / Real.pi * t) ^ 2 = 4 * (t ^ 2 / Real.pi ^ 2) := by ring
    have e3 : r ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by rw [hr]; ring
    rw [e1] at hcb
    have hsq : (2 / Real.pi * t) ^ 2 ≤ r ^ 2 := by rw [e2, e3]; linarith
    have hpos : 0 ≤ 2 / Real.pi * t := mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) ht0.le
    nlinarith

private theorem norm_one_add_le {c κ R : ℝ} {V : ℂ} (hc : 0 < c) (hR : 0 < R) (hκ1 : κ ≤ 1)
    (hVn : ‖V‖ = R) (hVre : V.re ≤ -κ * R) (hcR : c * R ≤ κ) :
    ‖1 + (c : ℂ) * V‖ ≤ 1 - c * κ * R / 2 := by
  have hsq : ‖1 + (c : ℂ) * V‖ ^ 2 = 1 + 2 * c * V.re + c ^ 2 * ‖V‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    ring
  rw [hVn] at hsq
  have hcR0 : 0 ≤ c * R := (mul_pos hc hR).le
  have hA : 2 * c * V.re ≤ 2 * c * (-κ * R) := mul_le_mul_of_nonneg_left hVre (by positivity)
  have hB : (c * R) * (c * R) ≤ (c * R) * κ := mul_le_mul_of_nonneg_left hcR hcR0
  have hC := sq_nonneg (c * κ * R)
  have h1 : ‖1 + (c : ℂ) * V‖ ^ 2 ≤ (1 - c * κ * R / 2) ^ 2 := by
    rw [hsq]; linarith
  have hκ0 : 0 ≤ κ := le_trans hcR0 hcR
  have hκR : c * κ * R ≤ 1 := by
    have h3 : c * R * κ ≤ κ * κ := mul_le_mul_of_nonneg_right hcR hκ0
    have h4 : κ * κ ≤ 1 * 1 := mul_le_mul hκ1 hκ1 hκ0 zero_le_one
    linarith
  have h2 : 0 ≤ 1 - c * κ * R / 2 := by linarith
  have hX := norm_nonneg (1 + (c : ℂ) * V)
  calc ‖1 + (c : ℂ) * V‖ = Real.sqrt (‖1 + (c : ℂ) * V‖ ^ 2) := (Real.sqrt_sq hX).symm
    _ ≤ Real.sqrt ((1 - c * κ * R / 2) ^ 2) := Real.sqrt_le_sqrt h1
    _ = 1 - c * κ * R / 2 := Real.sqrt_sq h2

/-- Near `t = 0`: `|F(e^{it})| ≤ exp(−a t^α)` for `0 < t ≤ t₁`. -/
private theorem norm_pgf_circle_small {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c)
    {ξ : ℕ → ℝ}
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - 1‖ < δ →
      ‖pgf ξ z - z - (c : ℂ) * (1 - z) ^ (α : ℂ)‖ ≤ ε * ‖z - 1‖ ^ α) :
    ∃ t₁ > 0, ∃ a > 0, ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖pgf ξ (Complex.exp (t * Complex.I))‖ ≤ Real.exp (-a * t ^ α) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = -Real.cos (α * Real.pi / 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    have : Real.cos (α * Real.pi / 2) < 0 := by
      have hπ := Real.pi_pos
      apply Real.cos_neg_of_pi_div_two_lt_of_lt
      · have : Real.pi / 2 * 1 < Real.pi / 2 * α := mul_lt_mul_of_pos_left hα1 (by positivity)
        linarith
      · have : Real.pi / 2 * α < Real.pi / 2 * 2 := mul_lt_mul_of_pos_left hα2 (by positivity)
        linarith
    rw [hκ]; linarith
  have hκ1 : κ ≤ 1 := by rw [hκ]; linarith [Real.neg_one_le_cos (α * Real.pi / 2)]
  obtain ⟨δ, hδ, hδ'⟩ := hexp (c * κ / 4) (by positivity)
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ, δ' = min δ (min 1 (κ / c)) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ'def]; positivity
  have hδ'δ : δ' ≤ δ := by rw [hδ'def]; exact min_le_left _ _
  have hδ'1 : δ' ≤ 1 := by rw [hδ'def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ'κ : δ' ≤ κ / c := by rw [hδ'def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hcont : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := by fun_prop
  obtain ⟨t₂, ht₂, ht₂'⟩ := Metric.continuous_iff.mp hcont 0 δ' hδ'0
  refine ⟨min (t₂ / 2) Real.pi, by positivity, c * κ / 4 * (2 / Real.pi) ^ α, by positivity,
    fun t ht0 ht => ?_⟩
  have htπ : t ≤ Real.pi := ht.trans (min_le_right _ _)
  have htt₂ : t < t₂ := by have := ht.trans (min_le_left _ _); linarith
  have hsmall : ‖Complex.exp (t * Complex.I) - 1‖ < δ' := by
    have := ht₂' t (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htt₂)
    simpa [dist_eq_norm] using this
  have hs2 : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨hz1, hUn, hUre, hrl⟩ := circle_geom hα1 hα2 ht0 htπ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * Real.sin (t / 2) := ⟨_, rfl⟩
  rw [← hr] at hz1 hUn hUre hrl
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨V, hV⟩ : ∃ V : ℂ,
      V = Complex.exp (-(t * Complex.I)) * (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ) :=
    ⟨_, rfl⟩
  rw [← hV] at hUn hUre
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r ^ α := ⟨_, rfl⟩
  rw [← hR] at hUn hUre
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hr0 α
  have hVre' : V.re ≤ -κ * R := by
    have : -κ * R = R * Real.cos (α * Real.pi / 2) := by rw [hκ]; ring
    rw [this]; exact hUre
  -- size of `r`
  have hr_small : r < δ' := by rw [← hz1]; exact hsmall
  have hr1 : r < 1 := lt_of_lt_of_le hr_small hδ'1
  have hrδ : r < δ := lt_of_lt_of_le hr_small hδ'δ
  have hRle : R ≤ r := by
    rw [hR, Real.rpow_def_of_pos hr0]
    have hl : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1.le
    have h1 : Real.log r * α ≤ Real.log r * 1 := mul_le_mul_of_nonpos_left hα1.le hl
    calc Real.exp (Real.log r * α) ≤ Real.exp (Real.log r) := by
          rw [mul_one] at h1; exact Real.exp_le_exp.mpr h1
      _ = r := Real.exp_log hr0
  have hcR : c * R ≤ κ := by
    have h1 := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hr_small hδ'κ)
    have h2 : c * R ≤ c * r := mul_le_mul_of_nonneg_left hRle hc.le
    linarith
  have hR_lower : (2 / Real.pi) ^ α * t ^ α ≤ R := by
    rw [hR, ← Real.mul_rpow (div_nonneg zero_le_two Real.pi_pos.le) ht0.le]
    exact Real.rpow_le_rpow (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) ht0.le)
      hrl (by linarith)
  -- the error term
  have hzn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hE := hδ' (Complex.exp (t * Complex.I)) hzn.le (by rw [hz1]; exact hrδ)
  rw [hz1, ← hR] at hE
  have hen : ‖Complex.exp (-(t * Complex.I))‖ = 1 := by
    rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-t)
  have hez : Complex.exp (-(t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hdec : Complex.exp (-(t * Complex.I)) * pgf ξ (Complex.exp (t * Complex.I)) =
      1 + (c : ℂ) * V + Complex.exp (-(t * Complex.I)) *
        (pgf ξ (Complex.exp (t * Complex.I)) - Complex.exp (t * Complex.I) -
          (c : ℂ) * (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ)) := by
    rw [hV]; linear_combination hez
  have hnorm1 : ‖1 + (c : ℂ) * V‖ ≤ 1 - c * κ * R / 2 :=
    norm_one_add_le hc hR0 hκ1 hUn hVre' hcR
  calc ‖pgf ξ (Complex.exp (t * Complex.I))‖
      = ‖Complex.exp (-(t * Complex.I)) * pgf ξ (Complex.exp (t * Complex.I))‖ := by
        rw [norm_mul, hen, one_mul]
    _ ≤ ‖1 + (c : ℂ) * V‖ + ‖Complex.exp (-(t * Complex.I)) *
          (pgf ξ (Complex.exp (t * Complex.I)) - Complex.exp (t * Complex.I) -
            (c : ℂ) * (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ))‖ := by
        rw [hdec]; exact norm_add_le _ _
    _ ≤ (1 - c * κ * R / 2) + c * κ / 4 * R := by
        rw [norm_mul, hen, one_mul]; exact add_le_add hnorm1 hE
    _ = -(c * κ / 4 * R) + 1 := by ring
    _ ≤ Real.exp (-(c * κ / 4 * R)) := Real.add_one_le_exp _
    _ ≤ Real.exp (-(c * κ / 4 * (2 / Real.pi) ^ α) * t ^ α) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hR_lower (show 0 ≤ c * κ / 4 by positivity)
        rw [show -(c * κ / 4 * (2 / Real.pi) ^ α) * t ^ α =
          -(c * κ / 4 * ((2 / Real.pi) ^ α * t ^ α)) by ring]
        exact neg_le_neg this

private theorem pow_eq_one_of_norm_pgf {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1)
    (hξ00 : 0 < ξ 0) {z : ℂ} (hz : ‖z‖ = 1) (hp : 1 ≤ ‖pgf ξ z‖) :
    ∀ k, ξ k ≠ 0 → z ^ k = 1 := by
  have hp1 : ‖pgf ξ z‖ = 1 := le_antisymm (norm_pgf_le_one hξ0 hξ1 hz.le) hp
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = (starRingEnd ℂ) (pgf ξ z) := ⟨_, rfl⟩
  have hun : ‖u‖ = 1 := by rw [hu, Complex.norm_conj, hp1]
  have hup : u * pgf ξ z = 1 := by
    rw [hu, mul_comm, Complex.mul_conj', hp1]; simp
  have hs : HasSum (fun k => (ξ k : ℂ) * z ^ k) (pgf ξ z) :=
    (summable_norm_mul_pow hξ0 hξ1.summable hz.le).of_norm.hasSum
  have hs2 : HasSum (fun k => ξ k * (u * z ^ k).re) 1 := by
    have h1 := Complex.hasSum_re (hs.mul_left u)
    rw [hup, Complex.one_re] at h1
    convert h1 using 1
    funext k
    rw [show u * ((ξ k : ℂ) * z ^ k) = (ξ k : ℂ) * (u * z ^ k) by ring, Complex.re_ofReal_mul]
  have hs3 : HasSum (fun k => ξ k * (1 - (u * z ^ k).re)) 0 := by
    have h1 := hξ1.sub hs2
    rw [sub_self] at h1
    convert h1 using 1
    funext k; ring
  have hnorm : ∀ k : ℕ, ‖u * z ^ k‖ = 1 := fun k => by
    rw [norm_mul, norm_pow, hz, one_pow, mul_one, hun]
  have hnn : ∀ k, 0 ≤ ξ k * (1 - (u * z ^ k).re) := by
    intro k
    apply mul_nonneg (hξ0 k)
    have := (le_abs_self _).trans (Complex.abs_re_le_norm (u * z ^ k))
    rw [hnorm k] at this
    linarith
  have hk1 : ∀ k, ξ k ≠ 0 → u * z ^ k = 1 := by
    intro k hk
    have h0 : ξ k * (1 - (u * z ^ k).re) ≤ 0 := le_hasSum hs3 k (fun j _ => hnn j)
    have hre : (u * z ^ k).re = 1 := by
      have hpos : 0 < ξ k := lt_of_le_of_ne (hξ0 k) (Ne.symm hk)
      have h2 : 1 - (u * z ^ k).re ≤ 0 := by
        by_contra hcon
        have := mul_pos hpos (not_le.mp hcon)
        linarith
      have h3 := (le_abs_self _).trans (Complex.abs_re_le_norm (u * z ^ k))
      rw [hnorm k] at h3
      linarith
    have him : (u * z ^ k).im = 0 := by
      have h4 := Complex.normSq_eq_norm_sq (u * z ^ k)
      rw [hnorm k, Complex.normSq_apply, hre] at h4
      have h5 : (u * z ^ k).im * (u * z ^ k).im = 0 := by linarith
      exact mul_self_eq_zero.mp h5
    exact Complex.ext (by rw [hre, Complex.one_re]) (by rw [him, Complex.one_im])
  have hu1 : u = 1 := by
    have := hk1 0 hξ00.ne'
    rwa [pow_zero, mul_one] at this
  intro k hk
  have := hk1 k hk
  rwa [hu1, one_mul] at this

/-- Span one: `|F(z)| < 1` on the unit circle away from `1`. -/
private theorem norm_pgf_lt_one {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1)
    (hξ00 : 0 < ξ 0) (hspan : HasSpanOne ξ) {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ‖pgf ξ z‖ < 1 := by
  by_contra hcon
  have hpow := pow_eq_one_of_norm_pgf hξ0 hξ1 hξ00 hz (not_lt.mp hcon)
  have hd : orderOf z = 1 :=
    hspan (orderOf z) fun k hk => orderOf_dvd_iff_pow_eq_one.mpr (hpow k hk)
  exact hz1 (orderOf_eq_one_iff.mp hd)

private theorem exists_gap {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1)
    (hξ00 : 0 < ξ 0) (hspan : HasSpanOne ξ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ q < 1, ∀ t : ℝ, t₁ ≤ |t| → |t| ≤ Real.pi →
      ‖pgf ξ (Complex.exp (t * Complex.I))‖ ≤ q := by
  set K : Set ℝ := {t | t₁ ≤ |t|} ∩ {t | |t| ≤ Real.pi} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Real.pi)).subset ?_
      intro θ hθ
      simpa [Metric.mem_closedBall, Real.dist_eq] using hθ.2
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨0, one_pos, fun t h1 h2 => ?_⟩
    have : t ∈ K := ⟨h1, h2⟩
    rw [hKe] at this
    exact absurd this (Set.notMem_empty t)
  · obtain ⟨θ₀, hθ₀, hmax⟩ := hKc.exists_isMaxOn hKne
      (continuous_norm.comp (continuous_pgf_circle hξ0 hξ1)).continuousOn
    refine ⟨‖pgf ξ (Complex.exp (θ₀ * Complex.I))‖, ?_, fun t h1 h2 => hmax ⟨h1, h2⟩⟩
    apply norm_pgf_lt_one hξ0 hξ1 hξ00 hspan (Complex.norm_exp_ofReal_mul_I θ₀)
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have him := congrArg Complex.im hn
    simp at him
    have hθn : θ₀ = n * (2 * Real.pi) := by linear_combination him
    have h1 : t₁ ≤ |θ₀| := hθ₀.1
    have h2 : |θ₀| ≤ Real.pi := hθ₀.2
    have h2' := abs_le.mp h2
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have := mul_le_mul_of_nonneg_right hn1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith [Real.pi_pos]
    · have : θ₀ = 0 := by rw [hθn, hn0]; simp
      rw [this, abs_zero] at h1
      linarith
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have := mul_le_mul_of_nonneg_right hn1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith [Real.pi_pos]

/-- `|F(e^{it})| ≤ exp(−a |t|^α)` on `[−π, π]`. -/
private theorem cf_bound {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c) {ξ : ℕ → ℝ}
    (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1) (hspan : HasSpanOne ξ)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - 1‖ < δ →
      ‖pgf ξ z - z - (c : ℂ) * (1 - z) ^ (α : ℂ)‖ ≤ ε * ‖z - 1‖ ^ α) :
    ∃ a > 0, ∀ t : ℝ, |t| ≤ Real.pi →
      ‖pgf ξ (Complex.exp (t * Complex.I))‖ ≤ Real.exp (-a * |t| ^ α) := by
  obtain ⟨t₁, ht₁, a₁, ha₁, hsmall⟩ := norm_pgf_circle_small hα1 hα2 hc hexp
  have hξ00 := xi_zero_pos hc hξ0 hξ1 hexp
  obtain ⟨q, hq1, hq⟩ := exists_gap hξ0 hξ1 hξ00 hspan ht₁
  have hπα : 0 < Real.pi ^ α := Real.rpow_pos_of_pos Real.pi_pos α
  have ha₂ : 0 < (1 - q) / Real.pi ^ α := div_pos (by linarith) hπα
  refine ⟨min a₁ ((1 - q) / Real.pi ^ α), lt_min ha₁ ha₂, fun t ht => ?_⟩
  have htα : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) α
  have hmin1 : min a₁ ((1 - q) / Real.pi ^ α) ≤ a₁ := min_le_left _ _
  have hmin2 : min a₁ ((1 - q) / Real.pi ^ α) ≤ (1 - q) / Real.pi ^ α := min_le_right _ _
  have hmono : ∀ b X : ℝ, min a₁ ((1 - q) / Real.pi ^ α) ≤ b → 0 ≤ X →
      Real.exp (-b * X) ≤ Real.exp (-(min a₁ ((1 - q) / Real.pi ^ α)) * X) := by
    intro b X hb hX
    apply Real.exp_le_exp.mpr
    nlinarith
  rcases le_or_gt |t| t₁ with hsm | hbig
  · rcases lt_trichotomy t 0 with hneg | hzero | hpos
    · have hsm' : -t ≤ t₁ := by rw [abs_of_neg hneg] at hsm; exact hsm
      have h := hsmall (-t) (by linarith) hsm'
      rw [norm_pgf_exp_neg] at h
      rw [abs_of_neg hneg]
      exact h.trans (hmono a₁ _ hmin1 (Real.rpow_nonneg (by linarith) α))
    · subst hzero
      have h1 : ‖pgf ξ (Complex.exp (((0 : ℝ) : ℂ) * Complex.I))‖ ≤ 1 :=
        norm_pgf_le_one hξ0 hξ1 (by simp)
      have h2 : Real.exp (-(min a₁ ((1 - q) / Real.pi ^ α)) * |(0 : ℝ)| ^ α) = 1 := by
        rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, Real.exp_zero]
      rw [h2]; exact h1
    · rw [abs_of_pos hpos] at hsm ⊢
      exact (hsmall t hpos hsm).trans (hmono a₁ _ hmin1 (Real.rpow_nonneg hpos.le α))
  · have h := hq t hbig.le ht
    have hπ : |t| ^ α ≤ Real.pi ^ α := Real.rpow_le_rpow (abs_nonneg t) ht (by linarith)
    calc ‖pgf ξ (Complex.exp (t * Complex.I))‖ ≤ q := h
      _ ≤ Real.exp (-(1 - q)) := by linarith [Real.add_one_le_exp (-(1 - q))]
      _ ≤ Real.exp (-((1 - q) / Real.pi ^ α) * |t| ^ α) := by
          apply Real.exp_le_exp.mpr
          have : (1 - q) / Real.pi ^ α * |t| ^ α ≤ 1 - q := by
            calc (1 - q) / Real.pi ^ α * |t| ^ α ≤ (1 - q) / Real.pi ^ α * Real.pi ^ α :=
                  mul_le_mul_of_nonneg_left hπ ha₂.le
              _ = 1 - q := div_mul_cancel₀ _ hπα.ne'
          linarith
      _ ≤ _ := hmono _ _ hmin2 htα

/-! ### Fourier inversion and the atom bound -/

private theorem walkProb_fourier {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1)
    (n l : ℕ) :
    ∫ θ in Set.Ioc (-Real.pi) Real.pi,
        pgf ξ (Complex.exp (θ * Complex.I)) ^ n * Complex.exp (-(θ * l * Complex.I)) =
      ((2 * Real.pi * walkProb ξ n l : ℝ) : ℂ) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hterm : ∀ θ : ℝ, pgf ξ (Complex.exp (θ * Complex.I)) ^ n *
      Complex.exp (-(θ * l * Complex.I)) =
      ∑' j : ℕ, (walkProb ξ n j : ℂ) * Complex.exp (θ * (((j : ℤ) - l : ℤ) : ℂ) * Complex.I) := by
    intro θ
    rw [← (hasSum_walkProb_pow hξ0 hξ1 (Complex.norm_exp_ofReal_mul_I θ).le n).tsum_eq,
      ← tsum_mul_right]
    congr 1; funext j
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hterm]
  have hint : ∀ j : ℕ, Integrable (fun θ : ℝ => (walkProb ξ n j : ℂ) *
      Complex.exp (θ * (((j : ℤ) - l : ℤ) : ℂ) * Complex.I))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun j =>
    (Continuous.integrableOn_Icc (μ := volume) (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have hnorm : ∀ j : ℕ, ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖(walkProb ξ n j : ℂ) *
      Complex.exp (θ * (((j : ℤ) - l : ℤ) : ℂ) * Complex.I)‖ = 2 * Real.pi * walkProb ξ n j := by
    intro j
    have hpt : ∀ θ : ℝ, ‖(walkProb ξ n j : ℂ) *
        Complex.exp (θ * (((j : ℤ) - l : ℤ) : ℂ) * Complex.I)‖ = walkProb ξ n j := by
      intro θ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (walkProb_nonneg hξ0 n j)]
      simp [Complex.norm_exp]
    simp_rw [hpt]
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← integral_tsum_of_summable_integral_norm hint (by
    simp_rw [hnorm]; exact (hasSum_walkProb hξ0 hξ1 n).summable.mul_left (2 * Real.pi))]
  have hj : ∀ j : ℕ, ∫ θ in Set.Ioc (-Real.pi) Real.pi, (walkProb ξ n j : ℂ) *
      Complex.exp (θ * (((j : ℤ) - l : ℤ) : ℂ) * Complex.I) =
      if j = l then ((2 * Real.pi * walkProb ξ n j : ℝ) : ℂ) else 0 := by
    intro j
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
      BGW.StableTrees.Scalar.intervalIntegral_cexp_int_mul_I]
    by_cases hjl : j = l
    · subst hjl
      rw [ite_eq_left (sub_self _), ite_eq_left rfl]; push_cast; ring
    · have hne : ((j : ℤ) - l) ≠ 0 := by omega
      rw [ite_eq_right hne, ite_eq_right hjl, mul_zero]
  simp_rw [hj]
  rw [tsum_eq_single l (fun j hj => ite_eq_right hj), ite_eq_left rfl]

private theorem two_pi_mul_walkProb_le {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1)
    (n l : ℕ) :
    2 * Real.pi * walkProb ξ n l ≤
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖pgf ξ (Complex.exp (θ * Complex.I))‖ ^ n := by
  have h := walkProb_fourier hξ0 hξ1 n l
  have hpos : 0 ≤ 2 * Real.pi * walkProb ξ n l :=
    mul_nonneg (by positivity) (walkProb_nonneg hξ0 n l)
  calc 2 * Real.pi * walkProb ξ n l = ‖((2 * Real.pi * walkProb ξ n l : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    _ = ‖∫ θ in Set.Ioc (-Real.pi) Real.pi,
          pgf ξ (Complex.exp (θ * Complex.I)) ^ n * Complex.exp (-(θ * l * Complex.I))‖ := by
        rw [h]
    _ ≤ ∫ θ in Set.Ioc (-Real.pi) Real.pi,
          ‖pgf ξ (Complex.exp (θ * Complex.I)) ^ n * Complex.exp (-(θ * l * Complex.I))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖pgf ξ (Complex.exp (θ * Complex.I))‖ ^ n := by
        congr 1; funext θ
        rw [norm_mul, norm_pow]
        have : ‖Complex.exp (-(θ * l * Complex.I))‖ = 1 := by simp [Complex.norm_exp]
        rw [this, mul_one]

/-- The atom bound `P(S_n = l) ≤ A n^{−1/α}`. -/
private theorem atom_bound {α : ℝ} (hα1 : 1 < α) {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k)
    (hξ1 : HasSum ξ 1) {a : ℝ} (ha : 0 < a)
    (hcf : ∀ t : ℝ, |t| ≤ Real.pi →
      ‖pgf ξ (Complex.exp (t * Complex.I))‖ ≤ Real.exp (-a * |t| ^ α)) :
    ∃ A > 0, ∀ n : ℕ, 1 ≤ n → ∀ l : ℕ, walkProb ξ n l ≤ A * (n : ℝ) ^ (-1 / α) := by
  have hα0 : 0 < α := by linarith
  set g : ℝ → ℝ := fun s => |s| ^ (0 : ℝ) * Real.exp (-1 * |s| ^ α) with hg
  have hgi : Integrable g :=
    BGW.StableTrees.Scalar.integrable_rpow_abs_mul_exp_neg (by norm_num) hα0 one_pos
  have hg0 : ∀ s, 0 ≤ g s := fun s => by
    simp only [hg]; exact mul_nonneg (Real.rpow_nonneg (abs_nonneg s) _) (Real.exp_pos _).le
  set K₀ := ∫ s, g s with hK₀
  refine ⟨(2 * Real.pi)⁻¹ * (|K₀| + 1) * (a ^ (1 / α))⁻¹, by positivity, fun n hn l => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set b : ℝ := a * n with hb
  have hb0 : 0 < b := by positivity
  set β : ℝ := b ^ (1 / α) with hβ
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hb0 _
  have h1 := two_pi_mul_walkProb_le hξ0 hξ1 n l
  have hcontF : Continuous fun θ : ℝ => ‖pgf ξ (Complex.exp (θ * Complex.I))‖ ^ n :=
    (continuous_norm.comp (continuous_pgf_circle hξ0 hξ1)).pow n
  have hgb : Integrable fun θ : ℝ => |θ| ^ (0 : ℝ) * Real.exp (-b * |θ| ^ α) :=
    BGW.StableTrees.Scalar.integrable_rpow_abs_mul_exp_neg (by norm_num) hα0 hb0
  have h2 : ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖pgf ξ (Complex.exp (θ * Complex.I))‖ ^ n ≤
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, |θ| ^ (0 : ℝ) * Real.exp (-b * |θ| ^ α) := by
    apply setIntegral_mono_on
    · exact (hcontF.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
    · exact hgb.integrableOn
    · exact measurableSet_Ioc
    · intro θ hθ
      have habs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      rw [Real.rpow_zero, one_mul]
      calc ‖pgf ξ (Complex.exp (θ * Complex.I))‖ ^ n ≤ Real.exp (-a * |θ| ^ α) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) (hcf θ habs) n
        _ = Real.exp (-b * |θ| ^ α) := by
            rw [← Real.exp_nat_mul, hb]; congr 1; ring
  have h3 : ∫ θ in Set.Ioc (-Real.pi) Real.pi, |θ| ^ (0 : ℝ) * Real.exp (-b * |θ| ^ α) ≤
      β⁻¹ * K₀ := by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hcongr : ∫ θ in (-Real.pi)..Real.pi, |θ| ^ (0 : ℝ) * Real.exp (-b * |θ| ^ α) =
        ∫ θ in (-Real.pi)..Real.pi, g (β * θ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hg]
      rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, abs_mul, abs_of_pos hβ0,
        Real.mul_rpow hβ0.le (abs_nonneg θ), hβ, ← Real.rpow_mul hb0.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one]
      congr 1; ring
    rw [hcongr, intervalIntegral.integral_comp_mul_left g hβ0.ne', smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hβ0.le)
    rw [intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos])]
    exact setIntegral_le_integral hgi (Eventually.of_forall hg0)
  have hβeq : β⁻¹ = (a ^ (1 / α))⁻¹ * (n : ℝ) ^ (-1 / α) := by
    rw [hβ, hb, Real.mul_rpow ha.le hn0.le, mul_inv, neg_div, Real.rpow_neg hn0.le]
  have hw : 2 * Real.pi * walkProb ξ n l ≤ β⁻¹ * K₀ := h1.trans (h2.trans h3)
  have hK : K₀ ≤ |K₀| + 1 := by linarith [le_abs_self K₀]
  have hfac : 0 ≤ (2 * Real.pi)⁻¹ * ((a ^ (1 / α))⁻¹ * (n : ℝ) ^ (-1 / α)) := by positivity
  calc walkProb ξ n l = (2 * Real.pi)⁻¹ * (2 * Real.pi * walkProb ξ n l) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ (2 * Real.pi)⁻¹ * (β⁻¹ * K₀) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (2 * Real.pi)⁻¹ * ((a ^ (1 / α))⁻¹ * (n : ℝ) ^ (-1 / α)) * K₀ := by rw [hβeq]; ring
    _ ≤ (2 * Real.pi)⁻¹ * ((a ^ (1 / α))⁻¹ * (n : ℝ) ^ (-1 / α)) * (|K₀| + 1) :=
        mul_le_mul_of_nonneg_left hK hfac
    _ = (2 * Real.pi)⁻¹ * (|K₀| + 1) * (a ^ (1 / α))⁻¹ * (n : ℝ) ^ (-1 / α) := by ring

/-! ### Laplace bound and the deficit tail -/

/-- `e^t F(e^{−t}) ≤ exp(K t^α)` for `0 < t ≤ t₀`. -/
private theorem laplace_bound {α c : ℝ} (hα1 : 1 < α) (hc : 0 < c) {ξ : ℕ → ℝ}
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - 1‖ < δ →
      ‖pgf ξ z - z - (c : ℂ) * (1 - z) ^ (α : ℂ)‖ ≤ ε * ‖z - 1‖ ^ α) :
    ∃ t₀ > 0, ∃ K > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      Real.exp t * ‖pgf ξ (Real.exp (-t))‖ ≤ Real.exp (K * t ^ α) := by
  obtain ⟨δ, hδ, hδ'⟩ := hexp 1 one_pos
  refine ⟨min 1 (δ / 2), by positivity, Real.exp 1 * (c + 1), by positivity,
    fun t ht0 ht => ?_⟩
  have ht1 : t ≤ 1 := ht.trans (min_le_left _ _)
  have htδ : t < δ := by have := ht.trans (min_le_right _ _); linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-t) := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 < x := by rw [hx]; exact Real.exp_pos _
  have hx1 : x ≤ 1 := by
    rw [hx]
    have := Real.exp_le_exp.mpr (show -t ≤ 0 by linarith)
    rwa [Real.exp_zero] at this
  have h1x : 1 - x ≤ t := by have := Real.add_one_le_exp (-t); rw [← hx] at this; linarith
  have hzn : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
  have hzd : ‖(x : ℂ) - 1‖ = 1 - x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  have hb := hδ' x hzn (by rw [hzd]; linarith)
  have hcp : ((1 : ℂ) - x) ^ (α : ℂ) = (((1 - x) ^ α : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
  rw [hzd, hcp, pgf_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hb
  rw [pgf_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hq0 : 0 ≤ (1 - x) ^ α := Real.rpow_nonneg (by linarith) α
  have hPabs : |∑' k, ξ k * x ^ k| ≤ x + (c + 1) * (1 - x) ^ α := by
    have h1 := abs_sub_abs_le_abs_sub (∑' k, ξ k * x ^ k) (x + c * (1 - x) ^ α)
    have h2 : |x + c * (1 - x) ^ α| = x + c * (1 - x) ^ α :=
      abs_of_nonneg (add_nonneg hx0.le (mul_nonneg hc.le hq0))
    have h3 : ∑' k, ξ k * x ^ k - (x + c * (1 - x) ^ α) =
        ∑' k, ξ k * x ^ k - x - c * (1 - x) ^ α := by ring
    rw [h2, h3] at h1
    linarith
  have hpow : (1 - x) ^ α ≤ t ^ α := Real.rpow_le_rpow (by linarith) h1x (by linarith)
  have het : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
  have hext : Real.exp t * x = 1 := by
    rw [hx, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht0.le α
  calc Real.exp t * |∑' k, ξ k * x ^ k| ≤ Real.exp t * (x + (c + 1) * t ^ α) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
        have := mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ c + 1)
        linarith
    _ = 1 + Real.exp t * ((c + 1) * t ^ α) := by rw [mul_add, hext]
    _ ≤ 1 + Real.exp 1 * ((c + 1) * t ^ α) := by
        have : 0 ≤ (c + 1) * t ^ α := mul_nonneg (by linarith) htα
        have := mul_le_mul_of_nonneg_right het this
        linarith
    _ = Real.exp 1 * (c + 1) * t ^ α + 1 := by ring
    _ ≤ Real.exp (Real.exp 1 * (c + 1) * t ^ α) := Real.add_one_le_exp _

/-- Chernoff: `Σ_{j ∈ S} P(S_n = j) ≤ e^{tM} |F(e^{−t})|^n` when `S ⊆ [0, M]`. -/
private theorem chernoff {ξ : ℕ → ℝ} (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1) (n : ℕ)
    (S : Finset ℕ) (M t : ℝ) (ht : 0 ≤ t) (hS : ∀ j ∈ S, (j : ℝ) ≤ M) :
    ∑ j ∈ S, walkProb ξ n j ≤ Real.exp (t * M) * ‖pgf ξ (Real.exp (-t))‖ ^ n := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-t) := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 < x := by rw [hx]; exact Real.exp_pos _
  have hx1 : x ≤ 1 := by
    rw [hx]
    have := Real.exp_le_exp.mpr (show -t ≤ 0 by linarith)
    rwa [Real.exp_zero] at this
  have hzn : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
  have hH := hasSum_walkProb_pow hξ0 hξ1 hzn n
  have hR : HasSum (fun j => walkProb ξ n j * x ^ j) ((pgf ξ x ^ n).re) := by
    have := Complex.hasSum_re hH
    convert this using 1
    funext j
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hle : ∑ j ∈ S, walkProb ξ n j * x ^ j ≤ (pgf ξ x ^ n).re :=
    sum_le_hasSum S (fun j _ => mul_nonneg (walkProb_nonneg hξ0 n j) (pow_nonneg hx0.le j)) hR
  have hre : (pgf ξ x ^ n).re ≤ ‖pgf ξ x‖ ^ n := by
    rw [← norm_pow]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hterm : ∀ j ∈ S, walkProb ξ n j ≤ Real.exp (t * M) * (walkProb ξ n j * x ^ j) := by
    intro j hj
    have hxj : x ^ j = Real.exp (-(t * j)) := by
      rw [hx, ← Real.exp_nat_mul]; congr 1; ring
    rw [hxj]
    have h1 : 1 ≤ Real.exp (t * M) * Real.exp (-(t * j)) := by
      rw [← Real.exp_add]
      have h2 : 0 ≤ t * M + -(t * j) := by nlinarith [hS j hj]
      linarith [Real.add_one_le_exp (t * M + -(t * j))]
    have h3 := walkProb_nonneg hξ0 n j
    nlinarith
  calc ∑ j ∈ S, walkProb ξ n j ≤ ∑ j ∈ S, Real.exp (t * M) * (walkProb ξ n j * x ^ j) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (t * M) * ∑ j ∈ S, walkProb ξ n j * x ^ j := by rw [Finset.mul_sum]
    _ ≤ Real.exp (t * M) * ‖pgf ξ x‖ ^ n :=
        mul_le_mul_of_nonneg_left (hle.trans hre) (Real.exp_pos _).le

/-- The deficit tail `P(S_n ≤ n − m) ≤ B exp(−c₀ m^α/n)`. -/
private theorem tail_bound {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c) {ξ : ℕ → ℝ}
    (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - 1‖ < δ →
      ‖pgf ξ z - z - (c : ℂ) * (1 - z) ^ (α : ℂ)‖ ≤ ε * ‖z - 1‖ ^ α) :
    ∃ B > 0, ∃ c₀ > 0, ∀ n : ℕ, 1 ≤ n → ∀ m : ℝ, 0 < m → ∀ S : Finset ℕ,
      (∀ j ∈ S, (j : ℝ) + m ≤ n) → ∑ j ∈ S, walkProb ξ n j ≤ B * Real.exp (-c₀ * m ^ α / n) := by
  obtain ⟨t₀, ht₀, K, hK, hLB⟩ := laplace_bound hα1 hc hexp
  have hα0 : 0 < α - 1 := by linarith
  obtain ⟨θ, hθ0, hθt₀, hθK⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ t₀ ∧ K * θ ^ (α - 1) ≤ 1 / 2 := by
    have hX : 0 < (2 * K)⁻¹ ^ (1 / (α - 1)) := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨min t₀ ((2 * K)⁻¹ ^ (1 / (α - 1))), lt_min ht₀ hX, min_le_left _ _, ?_⟩
    have h1 : (min t₀ ((2 * K)⁻¹ ^ (1 / (α - 1)))) ^ (α - 1) ≤
        ((2 * K)⁻¹ ^ (1 / (α - 1))) ^ (α - 1) :=
      Real.rpow_le_rpow (lt_min ht₀ hX).le (min_le_right _ _) hα0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
    calc K * (min t₀ ((2 * K)⁻¹ ^ (1 / (α - 1)))) ^ (α - 1) ≤ K * (2 * K)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 hK.le
      _ = 1 / 2 := by field_simp
  refine ⟨Real.exp (θ / 2), Real.exp_pos _, θ / 2, by positivity, fun n hn m hm S hS => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge (n : ℝ) m with hmn | hmn
  · rw [Finset.sum_eq_zero (fun j hj => absurd (hS j hj) (by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith))]
    positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = m ^ α / n := ⟨_, rfl⟩
  have hmα : 0 < m ^ α := Real.rpow_pos_of_pos hm α
  have hy0 : 0 < y := by rw [hy]; exact div_pos hmα hn0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = θ * y / m := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hm1 : m ^ (α - 1) ≤ n := by
    rcases le_or_gt m 1 with h | h
    · calc m ^ (α - 1) ≤ 1 := Real.rpow_le_one hm.le h hα0.le
        _ ≤ n := by exact_mod_cast hn
    · calc m ^ (α - 1) ≤ m ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
        _ = m := Real.rpow_one m
        _ ≤ n := hmn
  have hmα' : m ^ α = m ^ (α - 1) * m := by
    rw [Real.rpow_sub_one hm.ne']; field_simp
  have hym : y / m ≤ 1 := by
    rw [hy, div_div, div_le_one (by positivity), hmα']
    exact mul_le_mul_of_nonneg_right hm1 hm.le
  have htθ : t ≤ θ := by
    rw [ht, mul_div_assoc]; exact mul_le_of_le_one_right hθ0.le hym
  have hch := chernoff hξ0 hξ1 n S (n - m) t ht0.le (fun j hj => by linarith [hS j hj])
  have hpgf : ‖pgf ξ (Real.exp (-t))‖ ≤ Real.exp (K * t ^ α - t) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos t), mul_comm]
    exact hLB t ht0 (htθ.trans hθt₀)
  have hpow : ‖pgf ξ (Real.exp (-t))‖ ^ n ≤ Real.exp (n * (K * t ^ α - t)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hpgf n
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hy0' : y ≠ 0 := hy0.ne'
  have hm0' : m ≠ 0 := hm.ne'
  have htm : t * m = θ * y := by rw [ht]; field_simp
  have hyn : (n : ℝ) * y = m ^ α := by rw [hy]; field_simp
  have hnt : (n : ℝ) * t ^ α = θ ^ α * y ^ (α - 1) := by
    rw [ht, Real.div_rpow (by positivity) hm.le, Real.mul_rpow hθ0.le hy0.le,
      Real.rpow_sub_one hy0', ← hyn]
    field_simp
  have hyα : y ^ (α - 1) ≤ 1 + y := by
    rcases le_or_gt y 1 with h | h
    · have := Real.rpow_le_one hy0.le h hα0.le; linarith
    · have : y ^ (α - 1) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
      rw [Real.rpow_one] at this; linarith
  have hθα : θ ^ α = θ ^ (α - 1) * θ := by
    rw [Real.rpow_sub_one hθ0.ne']; field_simp
  have hP0 : 0 ≤ θ ^ (α - 1) := Real.rpow_nonneg hθ0.le _
  have hexpo : t * (n - m) + n * (K * t ^ α - t) ≤ θ / 2 + -(θ / 2) * y := by
    have e1 : t * (n - m) + n * (K * t ^ α - t) = -(t * m) + K * (n * t ^ α) := by ring
    rw [e1, htm, hnt, hθα]
    have h1 := mul_le_mul hθK (mul_le_mul_of_nonneg_left hyα hθ0.le)
      (mul_nonneg hθ0.le (Real.rpow_nonneg hy0.le _)) (by norm_num)
    nlinarith [h1]
  calc ∑ j ∈ S, walkProb ξ n j ≤ Real.exp (t * (n - m)) * ‖pgf ξ (Real.exp (-t))‖ ^ n := hch
    _ ≤ Real.exp (t * (n - m)) * Real.exp (n * (K * t ^ α - t)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (t * (n - m) + n * (K * t ^ α - t)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (θ / 2 + -(θ / 2) * y) := Real.exp_le_exp.mpr hexpo
    _ = Real.exp (θ / 2) * Real.exp (-(θ / 2) * m ^ α / n) := by
        rw [Real.exp_add, hy, mul_div_assoc]

/-! ### Splitting the walk in two halves -/

private theorem rpow_neg_le_three {α : ℝ} (hα1 : 1 < α) {N Ni : ℕ} (hNi : 1 ≤ Ni)
    (h3 : N ≤ 3 * Ni) (hN : 1 ≤ N) :
    (Ni : ℝ) ^ (-1 / α) ≤ 3 * (N : ℝ) ^ (-1 / α) := by
  have hα0 : 0 < α := by linarith
  have hNi0 : (0 : ℝ) < Ni := by exact_mod_cast hNi
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [neg_div, Real.rpow_neg hNi0.le, Real.rpow_neg hN0.le]
  have h3' : (3 : ℝ) ^ (1 / α) ≤ 3 := by
    calc (3 : ℝ) ^ (1 / α) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hα0]; linarith)
      _ = 3 := Real.rpow_one 3
  have h1 : (N : ℝ) ^ (1 / α) ≤ 3 * (Ni : ℝ) ^ (1 / α) := by
    calc (N : ℝ) ^ (1 / α) ≤ (3 * (Ni : ℝ)) ^ (1 / α) :=
          Real.rpow_le_rpow hN0.le (by exact_mod_cast h3) (div_pos one_pos hα0).le
      _ = (3 : ℝ) ^ (1 / α) * (Ni : ℝ) ^ (1 / α) := Real.mul_rpow (by norm_num) hNi0.le
      _ ≤ 3 * (Ni : ℝ) ^ (1 / α) :=
          mul_le_mul_of_nonneg_right h3' (Real.rpow_nonneg hNi0.le _)
  have h2 := inv_anti₀ (Real.rpow_pos_of_pos hN0 _) h1
  rw [mul_inv] at h2
  linarith

private theorem exp_half_le {α c₀ : ℝ} (hα2 : α < 2) (hc₀ : 0 < c₀) {N Ni k : ℕ}
    (hNi : 1 ≤ Ni) (hNiN : Ni ≤ N) :
    Real.exp (-c₀ * ((k : ℝ) / 2) ^ α / Ni) ≤ Real.exp (-(c₀ / 4) * (k : ℝ) ^ α / N) := by
  have hNi0 : (0 : ℝ) < Ni := by exact_mod_cast hNi
  have hN0 : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans hNi hNiN
    exact_mod_cast this
  have hNiN' : (Ni : ℝ) ≤ N := by exact_mod_cast hNiN
  have h2α : (2 : ℝ) ^ α ≤ 4 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα2.le
      _ = 4 := by rw [Real.rpow_two]; norm_num
  have hkα : 0 ≤ (k : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg k) α
  have hk2 : 0 ≤ ((k : ℝ) / 2) ^ α := Real.rpow_nonneg (by positivity) α
  have h1 : (k : ℝ) ^ α / 4 ≤ ((k : ℝ) / 2) ^ α := by
    rw [Real.div_rpow (Nat.cast_nonneg k) (by norm_num), div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos two_pos α) h2α) hkα
  apply Real.exp_le_exp.mpr
  have h3 : c₀ / 4 * (k : ℝ) ^ α / N ≤ c₀ * ((k : ℝ) / 2) ^ α / Ni := by
    calc c₀ / 4 * (k : ℝ) ^ α / N = c₀ * ((k : ℝ) ^ α / 4) * (N : ℝ)⁻¹ := by ring
      _ ≤ c₀ * ((k : ℝ) / 2) ^ α * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc₀.le)
            (inv_nonneg.mpr hN0.le)
      _ ≤ c₀ * ((k : ℝ) / 2) ^ α * (Ni : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hNi0 hNiN') (mul_nonneg hc₀.le hk2)
      _ = c₀ * ((k : ℝ) / 2) ^ α / Ni := by ring
  simp only [neg_mul, neg_div]
  exact neg_le_neg h3

private theorem split_bound {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ξ : ℕ → ℝ}
    (hξ0 : ∀ k, 0 ≤ ξ k) {A₀ B c₀ : ℝ} (hA₀ : 0 < A₀) (hB : 0 < B) (hc₀ : 0 < c₀)
    (hatom : ∀ n : ℕ, 1 ≤ n → ∀ l : ℕ, walkProb ξ n l ≤ A₀ * (n : ℝ) ^ (-1 / α))
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ m : ℝ, 0 < m → ∀ S : Finset ℕ, (∀ j ∈ S, (j : ℝ) + m ≤ n) →
      ∑ j ∈ S, walkProb ξ n j ≤ B * Real.exp (-c₀ * m ^ α / n))
    (N k : ℕ) (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    walkProb ξ N (N - k) ≤
      6 * A₀ * B * (N : ℝ) ^ (-1 / α) * Real.exp (-(c₀ / 4) * (k : ℝ) ^ α / N) := by
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = N / 2 := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = N - N / 2 := ⟨_, rfl⟩
  have hN₁1 : 1 ≤ N₁ := by omega
  have hN₂1 : 1 ≤ N₂ := by omega
  have hsum : N₁ + N₂ = N := by omega
  have h3N₁ : N ≤ 3 * N₁ := by omega
  have h3N₂ : N ≤ 3 * N₂ := by omega
  have hN₁N : N₁ ≤ N := by omega
  have hN₂N : N₂ ≤ N := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = N - k := ⟨_, rfl⟩
  have hconv : walkProb ξ N M =
      ∑ j ∈ Finset.range (M + 1), walkProb ξ N₁ j * walkProb ξ N₂ (M - j) := by
    rw [← walkProb_add, hsum]
  rw [← hM, hconv]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1))
    (fun j => 2 * j + k ≤ 2 * N₁) (fun j => walkProb ξ N₁ j * walkProb ξ N₂ (M - j))
  rw [← hsplit]
  -- notation
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = A₀ * (N₁ : ℝ) ^ (-1 / α) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = A₀ * (N₂ : ℝ) ^ (-1 / α) := ⟨_, rfl⟩
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  -- first half has the large deficit
  have hS₁ : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => 2 * j + k ≤ 2 * N₁),
      walkProb ξ N₁ j ≤ B * Real.exp (-c₀ * ((k : ℝ) / 2) ^ α / N₁) := by
    apply htail N₁ hN₁1 ((k : ℝ) / 2) (by positivity)
    intro j hj
    rw [Finset.mem_filter] at hj
    have h1 : 2 * j + k ≤ 2 * N₁ := hj.2
    have h2 : (2 * (j : ℝ) + k) ≤ 2 * N₁ := by exact_mod_cast h1
    linarith
  have hA : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => 2 * j + k ≤ 2 * N₁),
      walkProb ξ N₁ j * walkProb ξ N₂ (M - j) ≤
      (∑ j ∈ (Finset.range (M + 1)).filter (fun j => 2 * j + k ≤ 2 * N₁),
        walkProb ξ N₁ j) * a₂ := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [ha₂]
    exact mul_le_mul_of_nonneg_left (hatom N₂ hN₂1 _) (walkProb_nonneg hξ0 _ _)
  -- second half has the large deficit
  have hS₂ : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬(2 * j + k ≤ 2 * N₁)),
      walkProb ξ N₂ (M - j) ≤ B * Real.exp (-c₀ * ((k : ℝ) / 2) ^ α / N₂) := by
    have himg : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬(2 * j + k ≤ 2 * N₁)),
        walkProb ξ N₂ (M - j) =
        ∑ i ∈ ((Finset.range (M + 1)).filter (fun j => ¬(2 * j + k ≤ 2 * N₁))).image
          (fun j => M - j), walkProb ξ N₂ i := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
      simp only at hxy
      omega
    rw [himg]
    apply htail N₂ hN₂1 ((k : ℝ) / 2) (by positivity)
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have h1 : 2 * (M - j) + k ≤ 2 * N₂ := by omega
    have h2 : (2 * ((M - j : ℕ) : ℝ) + k) ≤ 2 * N₂ := by exact_mod_cast h1
    linarith
  have hB' : ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬(2 * j + k ≤ 2 * N₁)),
      walkProb ξ N₁ j * walkProb ξ N₂ (M - j) ≤
      a₁ * ∑ j ∈ (Finset.range (M + 1)).filter (fun j => ¬(2 * j + k ≤ 2 * N₁)),
        walkProb ξ N₂ (M - j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [ha₁]
    exact mul_le_mul_of_nonneg_right (hatom N₁ hN₁1 _) (walkProb_nonneg hξ0 _ _)
  -- constants
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 3 * A₀ * (N : ℝ) ^ (-1 / α) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(c₀ / 4) * (k : ℝ) ^ α / N) := ⟨_, rfl⟩
  have hD₁ : a₁ ≤ D := by
    rw [ha₁, hD]
    have := rpow_neg_le_three hα1 hN₁1 h3N₁ (by omega)
    calc A₀ * (N₁ : ℝ) ^ (-1 / α) ≤ A₀ * (3 * (N : ℝ) ^ (-1 / α)) :=
          mul_le_mul_of_nonneg_left this hA₀.le
      _ = 3 * A₀ * (N : ℝ) ^ (-1 / α) := by ring
  have hD₂ : a₂ ≤ D := by
    rw [ha₂, hD]
    have := rpow_neg_le_three hα1 hN₂1 h3N₂ (by omega)
    calc A₀ * (N₂ : ℝ) ^ (-1 / α) ≤ A₀ * (3 * (N : ℝ) ^ (-1 / α)) :=
          mul_le_mul_of_nonneg_left this hA₀.le
      _ = 3 * A₀ * (N : ℝ) ^ (-1 / α) := by ring
  have hE₁ : B * Real.exp (-c₀ * ((k : ℝ) / 2) ^ α / N₁) ≤ B * E := by
    rw [hE]; exact mul_le_mul_of_nonneg_left (exp_half_le hα2 hc₀ hN₁1 hN₁N) hB.le
  have hE₂ : B * Real.exp (-c₀ * ((k : ℝ) / 2) ^ α / N₂) ≤ B * E := by
    rw [hE]; exact mul_le_mul_of_nonneg_left (exp_half_le hα2 hc₀ hN₂1 hN₂N) hB.le
  have hBE0 : 0 ≤ B * E := by rw [hE]; positivity
  have hD0 : 0 ≤ D := ha₁0.trans hD₁
  have hT₁ := mul_le_mul (hS₁.trans hE₁) hD₂ ha₂0 hBE0
  have hT₂ := mul_le_mul hD₁ (hS₂.trans hE₂)
    (Finset.sum_nonneg fun j _ => walkProb_nonneg hξ0 _ _) hD0
  have hfinal : 6 * A₀ * B * (N : ℝ) ^ (-1 / α) * Real.exp (-(c₀ / 4) * (k : ℝ) ^ α / N) =
      B * E * D + D * (B * E) := by rw [hD, hE]; ring
  rw [hfinal]
  linarith [add_le_add hA hB']

/-! ### Lemma 6.6 -/

/-- **Lemma 6.6** (corrected): `P(S_N = N − k) ≤ c₁ N^{−1/α} exp(−c₂ k^α/N)` for `1 ≤ k ≤ N`. -/
theorem main {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c) (ξ : ℕ → ℝ)
    (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1) (hspan : HasSpanOne ξ)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - 1‖ < δ →
      ‖pgf ξ z - z - (c : ℂ) * (1 - z) ^ (α : ℂ)‖ ≤ ε * ‖z - 1‖ ^ α) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k N : ℕ, 1 ≤ k → 1 ≤ N → k ≤ N →
      walkProb ξ N (N - k) ≤ c₁ * (N : ℝ) ^ (-1 / α) * Real.exp (-c₂ * (k : ℝ) ^ α / N) := by
  obtain ⟨a, ha, hcf⟩ := cf_bound hα1 hα2 hc hξ0 hξ1 hspan hexp
  obtain ⟨A₀, hA₀, hatom⟩ := atom_bound hα1 hξ0 hξ1 ha hcf
  obtain ⟨B, hB, c₀, hc₀, htail⟩ := tail_bound hα1 hα2 hc hξ0 hξ1 hexp
  refine ⟨6 * A₀ * B + A₀ * Real.exp (c₀ / 4), by positivity, c₀ / 4, by positivity,
    fun k N hk hN hkN => ?_⟩
  rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | hN2
  · have hk1 : k = 1 := by omega
    subst hk1
    have h := hatom 1 le_rfl 0
    simp only [Nat.cast_one, Real.one_rpow, mul_one, div_one, Nat.sub_self] at h ⊢
    have he : Real.exp (c₀ / 4) * Real.exp (-(c₀ / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrhs : (6 * A₀ * B + A₀ * Real.exp (c₀ / 4)) * Real.exp (-(c₀ / 4)) =
        6 * A₀ * B * Real.exp (-(c₀ / 4)) + A₀ := by
      rw [add_mul, mul_assoc A₀, he, mul_one]
    rw [hrhs]
    have : 0 ≤ 6 * A₀ * B * Real.exp (-(c₀ / 4)) := by positivity
    linarith
  · have h := split_bound hα1 hα2 hξ0 hA₀ hB hc₀ hatom htail N k hN2 hk hkN
    refine h.trans ?_
    have hfac : 0 ≤ (N : ℝ) ^ (-1 / α) * Real.exp (-(c₀ / 4) * (k : ℝ) ^ α / N) := by positivity
    have hle : 6 * A₀ * B ≤ 6 * A₀ * B + A₀ * Real.exp (c₀ / 4) := by
      have : 0 ≤ A₀ * Real.exp (c₀ / 4) := by positivity
      linarith
    calc 6 * A₀ * B * (N : ℝ) ^ (-1 / α) * Real.exp (-(c₀ / 4) * (k : ℝ) ^ α / N)
        = 6 * A₀ * B * ((N : ℝ) ^ (-1 / α) * Real.exp (-(c₀ / 4) * (k : ℝ) ^ α / N)) := by ring
      _ ≤ (6 * A₀ * B + A₀ * Real.exp (c₀ / 4)) *
            ((N : ℝ) ^ (-1 / α) * Real.exp (-(c₀ / 4) * (k : ℝ) ^ α / N)) :=
          mul_le_mul_of_nonneg_right hle hfac
      _ = _ := by ring

end PercolationLooptrees.Proofs.Lemma6_6
