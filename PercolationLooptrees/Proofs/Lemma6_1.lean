module

public import PercolationLooptrees.Defs.Appendix
public import BGW.StableTrees.ExcursionLifetime

/-!
# Helpers for Lemma 6.1

Auxiliary lemmas for the proof of `PercolationLooptrees.lemma_6_1`.
-/

@[expose] public section

namespace PercolationLooptrees.Proofs.Lemma6_1

/-- The stable-density normalization in the form used by Lemma 6.1. -/
theorem stableDensity_zero_eq_inv_abs_gamma {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    BGW.StableTrees.Scalar.stableDensity α 0 = 1 / |Real.Gamma (-1 / α)| := by
  rw [BGW.StableTrees.stableDensity_zero_eq_inv_theta_gamma ⟨hα1, hα2⟩]
  have hα0 : 0 < α := by linarith
  have ha : 0 < 1 / α := one_div_pos.mpr hα0
  have ha1 : 1 / α < 1 := (div_lt_one hα0).mpr hα1
  have hneg : -1 / α < 0 := by simpa only [neg_div] using neg_lt_zero.mpr ha
  have hrec : Real.Gamma (1 - 1 / α) = (-1 / α) * Real.Gamma (-1 / α) := by
    calc
      Real.Gamma (1 - 1 / α) = Real.Gamma (-1 / α + 1) := by congr 1; ring
      _ = (-1 / α) * Real.Gamma (-1 / α) := Real.Gamma_add_one hneg.ne
  have hGamma : Real.Gamma (-1 / α) < 0 := by
    have hpos : 0 < Real.Gamma (1 - 1 / α) := Real.Gamma_pos_of_pos (sub_pos.mpr ha1)
    rw [hrec] at hpos
    exact neg_of_mul_pos_right hpos hneg.le
  rw [hrec, abs_of_neg hGamma]
  field_simp

end PercolationLooptrees.Proofs.Lemma6_1
