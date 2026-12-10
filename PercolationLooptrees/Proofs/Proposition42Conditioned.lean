module

public import PercolationLooptrees.Defs.UIPT
public import Mathlib.Probability.ConditionalProbability

/-!
# Helpers for `PercolationLooptrees.proposition_4_2_conditioned`

The conditioned form of Proposition 4.2 is obtained by dividing its joint form by the
probability of the nice event.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory
open scoped ENNReal

namespace PercolationLooptrees.Proofs.Proposition42Conditioned

/-- Proposition 4.2 conditioned on the nice event, from its joint form. -/
theorem of_joint {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {ν : Measure (LocalMap Colour)} (hmeas : MeasurableSet {M : LocalMap Colour | M.IsNice})
    (hnice : ν {M | M.IsNice} = ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)))
    (h : ExposureBoundaryMap) (m : ℕ)
    (h42 : ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
        ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m) * Q a {h}) :
    ProbabilityTheory.cond ν {M | M.IsNice}
        {M | M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) / (Real.sqrt 3 / 2 * a * (1 - a)) *
        12 ^ h.perimeter * ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m *
        Ka (1 - a) m) * Q a {h} := by
  have hden : 0 < Real.sqrt 3 / 2 * a * (1 - a) := by
    have hsqrt : 0 < Real.sqrt 3 := by positivity
    positivity
  rw [ProbabilityTheory.cond_apply hmeas, hnice]
  change (ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)))⁻¹ *
      ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} = _
  rw [h42, show 72 * Real.sqrt (6 * Real.pi) / (Real.sqrt 3 / 2 * a * (1 - a)) *
      12 ^ h.perimeter * ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m *
      Ka (1 - a) m =
      (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
        ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m) /
        (Real.sqrt 3 / 2 * a * (1 - a)) by ring,
    ENNReal.ofReal_div_of_pos hden]
  simp only [div_eq_mul_inv]
  ac_rfl

end PercolationLooptrees.Proofs.Proposition42Conditioned
