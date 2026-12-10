module

public import PercolationLooptrees.Defs.Appendix
public import BGW.StableTrees.StableKendall
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Helpers for Lemma 6.2

Proof of `∫_0^∞ x^β p_1(−x) dx = Γ(β)/Γ(β/α)` avoiding the
series expansion of `p_1`:

* Kendall's identity (library `kendall`) gives the density `s ↦ (1/s) p_s(−1)` of the first
  passage time `T_1` of `X` below `−1`, whose Laplace transform is `exp(−q^{1/α})`
  (library `integral_exp_neg_passageLaw`);
* integrating `q^{γ−1}` (`γ = β/α`) against both sides and swapping integrals (Tonelli) gives
  `Γ(γ) ∫_0^∞ s^{−γ} (1/s) p_s(−1) ds = ∫_0^∞ q^{γ−1} e^{−q^{1/α}} dq = α Γ(β)`;
* the substitution `u = s^{−1/α}` (scaling `p_s(x) = s^{−1/α} p_1(x s^{−1/α})`) turns the left
  integral into `α ∫_0^∞ u^β p_1(−u) du`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PercolationLooptrees.Proofs.Lemma6_2

open BGW.StableTrees

/-- The unit Kendall kernel `s ↦ (1/s) p_s(−1)` is measurable. -/
private lemma measurable_kendallKernel_one {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    Measurable (kendallKernel θ 1) := by
  have hp : Measurable (Scalar.stableDensity θ) :=
    (Scalar.continuous_stableDensity hθ).measurable
  change Measurable
    (fun s : ℝ => 1 / s * (s ^ (-1 / θ) * Scalar.stableDensity θ (s ^ (-1 / θ) * -1)))
  fun_prop

/-- Laplace transform of the Kendall density: `∫_0^∞ e^{−qs} (1/s) p_s(−1) ds = e^{−q^{1/θ}}`. -/
private lemma lintegral_kendall_laplace {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s) *
        ENNReal.ofReal (Real.exp (-q * s)) =
      ENNReal.ofReal (Real.exp (-(q ^ (1 / θ)))) := by
  have hk : passageLaw θ 1 = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun s => ENNReal.ofReal (kendallKernel θ 1 s)) := by
    rw [kendall hθ (x := 1) one_pos]
    simp only [NNReal.coe_one, kendallKernel]
  have hL := integral_exp_neg_passageLaw hθ 1 hq
  have hint : Integrable (fun t : ℝ => Real.exp (-q * t)) (passageLaw θ 1) := by
    apply Integrable.of_integral_ne_zero
    rw [hL]
    exact (Real.exp_pos _).ne'
  have hg : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-q * t))) := by fun_prop
  calc
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-q * t)) ∂passageLaw θ 1 := by
      rw [hk, lintegral_withDensity_eq_lintegral_mul _
        (measurable_kendallKernel_one hθ).ennreal_ofReal hg]
      try rfl
    _ = ENNReal.ofReal (∫ t, Real.exp (-q * t) ∂passageLaw θ 1) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
    _ = _ := by
      rw [hL, NNReal.coe_one, neg_one_mul]

/-- `∫_0^∞ q^{γ−1} e^{−qs} dq = s^{−γ} Γ(γ)` (lower integral form). -/
private lemma lintegral_rpow_mul_exp {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (γ - 1)) * ENNReal.ofReal (Real.exp (-q * s)) =
      ENNReal.ofReal (s ^ (-γ) * Real.Gamma γ) := by
  have hI : ∫ q in Ioi (0 : ℝ), q ^ (γ - 1) * Real.exp (-q * s) = s ^ (-γ) * Real.Gamma γ := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hs
    have hfun : (fun q : ℝ => q ^ (γ - 1) * Real.exp (-q * s)) =
        fun q => q ^ (γ - 1) * Real.exp (-(s * q)) := by
      funext q
      rw [show -q * s = -(s * q) by ring]
    rw [hfun, h, one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  have hint : Integrable (fun q : ℝ => q ^ (γ - 1) * Real.exp (-q * s))
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply Integrable.of_integral_ne_zero
    rw [hI]
    exact (mul_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos hγ)).ne'
  calc
    _ = ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (γ - 1) * Real.exp (-q * s)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hq) _)]
    _ = ENNReal.ofReal (∫ q in Ioi (0 : ℝ), q ^ (γ - 1) * Real.exp (-q * s)) :=
      (ofReal_integral_eq_lintegral_ofReal hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hq) _) (Real.exp_pos _).le)).symm
    _ = _ := by rw [hI]

/-- `∫_0^∞ q^{β/θ−1} e^{−q^{1/θ}} dq = θ Γ(β)`, by the substitution `q = v^θ`. -/
private lemma integral_rpow_mul_exp_neg_rpow_aux {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    ∫ q in Ioi (0 : ℝ), q ^ (β / θ - 1) * Real.exp (-(q ^ (1 / θ))) = θ * Real.Gamma β := by
  have h := integral_comp_rpow_Ioi
    (fun q : ℝ => q ^ (β / θ - 1) * Real.exp (-(q ^ (1 / θ)))) hθ.ne'
  rw [← h, Real.Gamma_eq_integral hβ, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  have h1 : (x ^ θ) ^ (1 / θ) = x := by
    rw [one_div, Real.rpow_rpow_inv hx'.le hθ.ne']
  have hβθ : θ * (β / θ) = β := by
    field_simp
  have h2 : x ^ (θ - 1) * (x ^ θ) ^ (β / θ - 1) = x ^ (β - 1) := by
    rw [← Real.rpow_mul hx'.le, ← Real.rpow_add hx']
    congr 1
    linear_combination hβθ
  simp only [smul_eq_mul]
  rw [h1, abs_of_pos hθ, ← h2]
  ring

/-- Lower integral form of `integral_rpow_mul_exp_neg_rpow_aux`. -/
private lemma lintegral_rpow_mul_exp_neg_rpow {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (β / θ - 1)) *
        ENNReal.ofReal (Real.exp (-(q ^ (1 / θ)))) =
      ENNReal.ofReal (θ * Real.Gamma β) := by
  have hI := integral_rpow_mul_exp_neg_rpow_aux hθ hβ
  have hint : Integrable (fun q : ℝ => q ^ (β / θ - 1) * Real.exp (-(q ^ (1 / θ))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply Integrable.of_integral_ne_zero
    rw [hI]
    exact (mul_pos hθ (Real.Gamma_pos_of_pos hβ)).ne'
  calc
    _ = ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (β / θ - 1) * Real.exp (-(q ^ (1 / θ)))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hq) _)]
    _ = ENNReal.ofReal (∫ q in Ioi (0 : ℝ), q ^ (β / θ - 1) * Real.exp (-(q ^ (1 / θ)))) :=
      (ofReal_integral_eq_lintegral_ofReal hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hq) _) (Real.exp_pos _).le)).symm
    _ = _ := by rw [hI]

/-- Negative moment of the passage time: `Γ(β/θ) ∫_0^∞ s^{−β/θ} (1/s) p_s(−1) ds = θ Γ(β)`. -/
private lemma lintegral_kendall_rpow {θ β : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (hβ : 0 < β) :
    ENNReal.ofReal (Real.Gamma (β / θ)) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s * s ^ (-(β / θ))) =
      ENNReal.ofReal (θ * Real.Gamma β) := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hγ : 0 < β / θ := div_pos hβ hθ0
  have hK := measurable_kendallKernel_one hθ
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (β / θ - 1)) *
      (ENNReal.ofReal (kendallKernel θ 1 p.1) * ENNReal.ofReal (Real.exp (-p.2 * p.1)))) := by
    fun_prop
  calc
    ENNReal.ofReal (Real.Gamma (β / θ)) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s * s ^ (-(β / θ)))
        = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (kendallKernel θ 1 s) *
            ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (β / θ - 1)) *
              ENNReal.ofReal (Real.exp (-q * s)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [lintegral_rpow_mul_exp hγ hs,
        ENNReal.ofReal_mul (kendallKernel_nonneg hθ zero_le_one hs),
        ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hs) _)]
      ring
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (β / θ - 1)) *
          (ENNReal.ofReal (kendallKernel θ 1 s) * ENNReal.ofReal (Real.exp (-q * s))) := by
      apply lintegral_congr
      intro s
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro q
      ring
    _ = ∫⁻ q in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (β / θ - 1)) *
          (ENNReal.ofReal (kendallKernel θ 1 s) * ENNReal.ofReal (Real.exp (-q * s))) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (β / θ - 1)) *
          ENNReal.ofReal (Real.exp (-(q ^ (1 / θ)))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_kendall_laplace hθ (le_of_lt hq)]
    _ = ENNReal.ofReal (θ * Real.Gamma β) := lintegral_rpow_mul_exp_neg_rpow hθ0 hβ

/-- **Lemma 6.2** (helper form). For `α ∈ (1,2)` and `β > 0`,
`∫_0^∞ x^β p_1(−x) dx = Γ(β)/Γ(β/α)`. -/
theorem integral_rpow_mul_stableDensity_neg {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x ^ β * Scalar.stableDensity α (-x) =
      Real.Gamma β / Real.Gamma (β / α) := by
  have hθ : 1 < α ∧ α ≤ 2 := ⟨hα1, hα2.le⟩
  have hα0 : 0 < α := by linarith
  have hp : -1 / α < 0 := div_neg_of_neg_of_pos (by norm_num) hα0
  have hG : 0 < Real.Gamma (β / α) := Real.Gamma_pos_of_pos (div_pos hβ hα0)
  have hJ : (∫ s in Ioi (0 : ℝ), kendallKernel α 1 s * s ^ (-(β / α))) =
      α * Real.Gamma β / Real.Gamma (β / α) := by
    have hm : AEStronglyMeasurable (fun s : ℝ => kendallKernel α 1 s * s ^ (-(β / α)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((measurable_kendallKernel_one hθ).mul (measurable_id.pow_const _)).aestronglyMeasurable
    have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun s : ℝ => kendallKernel α 1 s * s ^ (-(β / α))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (kendallKernel_nonneg hθ zero_le_one hs)
        (Real.rpow_nonneg (le_of_lt hs) _)
    rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
    have h := congrArg ENNReal.toReal (lintegral_kendall_rpow hθ hβ)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hG.le,
      ENNReal.toReal_ofReal (mul_pos hα0 (Real.Gamma_pos_of_pos hβ)).le] at h
    rw [eq_div_iff hG.ne']
    linear_combination h
  have hsub := integral_comp_rpow_Ioi
    (fun u : ℝ => u ^ β * Scalar.stableDensity α (-u)) hp.ne
  have heq : (∫ s in Ioi (0 : ℝ), (|-1 / α| * s ^ (-1 / α - 1)) •
      ((s ^ (-1 / α)) ^ β * Scalar.stableDensity α (-(s ^ (-1 / α))))) =
      (1 / α) * ∫ s in Ioi (0 : ℝ), kendallKernel α 1 s * s ^ (-(β / α)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs' : 0 < s := hs
    have hA : (s ^ (-1 / α)) ^ β = s ^ (-(β / α)) := by
      rw [← Real.rpow_mul hs'.le]
      congr 1
      ring
    have hB : s ^ (-1 / α - 1) = s ^ (-1 / α) / s := by
      rw [Real.rpow_sub hs', Real.rpow_one]
    have hC : |-1 / α| = 1 / α := by
      rw [abs_of_neg hp]
      ring
    simp only [smul_eq_mul, kendallKernel, stableDensityAt, mul_neg_one]
    rw [hA, hB, hC]
    ring
  rw [← hsub, heq, hJ]
  field_simp

end PercolationLooptrees.Proofs.Lemma6_2
