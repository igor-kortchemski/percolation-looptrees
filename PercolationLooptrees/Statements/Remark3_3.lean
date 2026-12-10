module

public import PercolationLooptrees.Defs.Exposure
public import PercolationLooptrees.Proofs.Remark3_3

/-!
# Remark 3.3: the means of the offspring laws and criticality

The offspring laws of the two-type Galton–Watson tree of Section 3.1: `μ•(j) = q_{j+1}/Z•` for black
vertices and `μ∘_a(j) = (1 − ξ) ξ^j`, `ξ = γ/(γ + 2a)`, for white vertices, with `γ = √3 − 1`. The mean
of `μ•` is `1/γ`, the mean of `μ∘_a` is `γ/(2a)`, so the product of the two means is `1/(2a)` and the
two-type tree is critical (product of the means equal to `1`) if and only if `a = 1/2`.
-/

@[expose] public section

noncomputable section

namespace PercolationLooptrees

/-- **Remark 3.3.** For `a ∈ (0,1)`: the mean of `μ•` is `m• = 1/γ`, the mean of `μ∘_a` is
`m∘_a = γ/(2a)` (both series converge), and `m• m∘_a = 1` if and only if `a = 1/2` (criticality of
the two-type Galton–Watson tree). -/
theorem remark_3_3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasSum (fun j : ℕ => (j : ℝ) * muBlack j) (1 / gammaC) ∧
      HasSum (fun j : ℕ => (j : ℝ) * muWhite a j) (gammaC / (2 * a)) ∧
      ((∑' j : ℕ, (j : ℝ) * muBlack j) * (∑' j : ℕ, (j : ℝ) * muWhite a j) = 1 ↔ a = 1 / 2) := by
  exact Proofs.Remark3_3.main ha0 ha1

end PercolationLooptrees
