module

public import PercolationLooptrees.Defs.UIPT
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability

/-!
# Helpers for `PercolationLooptrees.theorem_1_1`

The conditioned asymptotic is the joint asymptotic divided by the mass of the nice event.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Asymptotics
open scoped ENNReal

namespace PercolationLooptrees.Proofs.Theorem11

private lemma gamma_ne_zero : Real.Gamma (-2 / 3 : ℝ) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro m h
  have hm : (3 : ℝ) * (m : ℝ) = 2 := by linarith
  have hm' : 3 * m = 2 := by exact_mod_cast hm
  omega

private lemma three_rpow_two_thirds :
    (3 : ℝ) ^ (2 / 3 : ℝ) = Real.sqrt 3 * (3 : ℝ) ^ (1 / 6 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  norm_num

private lemma normalized_constant :
    (Real.sqrt 3 / 8)⁻¹ * ((3 : ℝ) ^ (2 / 3 : ℝ) /
      (2 * Real.Gamma (-2 / 3 : ℝ) ^ 2)) =
      4 * (3 : ℝ) ^ (1 / 6 : ℝ) / Real.Gamma (-2 / 3 : ℝ) ^ 2 := by
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  rw [three_rpow_two_thirds]
  field_simp [hsqrt, gamma_ne_zero]
  ring

/-- Theorem 1.1 in conditioned form, from its joint form. -/
theorem of_joint {ν : Measure (LocalMap Colour)}
    (hmeas : MeasurableSet {M : LocalMap Colour | M.IsNice})
    (hnice : ν {M | M.IsNice} = ENNReal.ofReal (Real.sqrt 3 / 8))
    (hjoint : IsEquivalent atTop (fun n : ℕ => (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal)
      (fun n : ℕ => (3 : ℝ) ^ (2 / 3 : ℝ) / (2 * Real.Gamma (-2 / 3) ^ 2) *
        (n : ℝ) ^ (-4 / 3 : ℝ))) :
    IsEquivalent atTop
      (fun n : ℕ => (ProbabilityTheory.cond ν {M | M.IsNice} {M | M.whitePerimeter = n}).toReal)
      (fun n : ℕ => 4 * (3 : ℝ) ^ (1 / 6 : ℝ) / Real.Gamma (-2 / 3) ^ 2 * (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  have hcond (n : ℕ) :
      (ProbabilityTheory.cond ν {M | M.IsNice} {M | M.whitePerimeter = n}).toReal =
        (Real.sqrt 3 / 8)⁻¹ * (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal := by
    have hset : {M : LocalMap Colour | M.IsNice} ∩ {M | M.whitePerimeter = n} =
        {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞)} := by
      ext M
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [ProbabilityTheory.cond_apply hmeas, hnice, hset, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt 3 / 8)]
  have hscaled := (IsEquivalent.refl (u := fun _ : ℕ => (Real.sqrt 3 / 8)⁻¹)).mul hjoint
  have hleft : (fun n : ℕ => (Real.sqrt 3 / 8)⁻¹ *
      (ν {M | M.IsNice ∧ M.whitePerimeter = n}).toReal) =ᶠ[atTop]
      (fun n : ℕ => (ProbabilityTheory.cond ν {M | M.IsNice}
        {M | M.whitePerimeter = n}).toReal) :=
    Filter.Eventually.of_forall fun n => (hcond n).symm
  apply (hscaled.congr_left hleft).congr_right
  filter_upwards [] with n
  simp only [Pi.mul_apply]
  rw [← mul_assoc, normalized_constant]

end PercolationLooptrees.Proofs.Theorem11
