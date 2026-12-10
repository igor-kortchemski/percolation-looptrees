module

public import PercolationLooptrees.Defs.Exposure
public import BGW.StableTrees.Scalar.Density

/-!
# Definitions for the appendix (Section 6)

The density `p_1` of the spectrally positive `α`-stable law normalized by
`E[exp(−λ X_1)] = exp(λ^α)`, the law of a random walk with nonnegative integer steps, and the
Galton–Watson quantities `GW_ρ(|τ| = n)` and `GW_ρ[Σ_{u ∈ τ} φ(k_u) 1_{|τ| = n}]`.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees

namespace PercolationLooptrees

/-- The density `p_1` of `X_1`, for the spectrally positive `α`-stable Lévy process `X` normalized
by `E[exp(−λ X_t)] = exp(t λ^α)` (Section 6). It is the library's `stableDensity α`, defined by
Fourier inversion of the characteristic function `θ ↦ exp((−iθ)^α)` of `X_1`. -/
abbrev p1 (α x : ℝ) : ℝ := BGW.StableTrees.Scalar.stableDensity α x

/-- `P(S_n = k)` for the random walk `S_n = ξ_1 + ⋯ + ξ_n` (`S_0 = 0`) whose i.i.d. steps have law
`ρ` on `ℕ`, given by the `n`-fold convolution of `ρ`. -/
def walkProb (ρ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑ j ∈ Finset.range (k + 1), walkProb ρ n j * ρ (k - j)

/-- `GW_ρ(|τ| = n) = Σ_{|t| = n} GW_ρ(t)`. -/
def gwSizeProb (ρ : ℕ → ℝ) (n : ℕ) : ℝ := ∑' t : {t : PlaneTree // t.size = n}, gwWeight ρ t.1

/-- `GW_ρ[Σ_{u ∈ τ} F(k_u) 1_{|τ| = n}]`. -/
def gwAdditive (ρ : ℕ → ℝ) (F : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' t : {t : PlaneTree // t.size = n}, gwWeight ρ t.1 * ∑ u : t.1.Vertex, F (childCount t.1 u.1)

/-- The probability generating function `F(z) = Σ_k ξ(k) z^k` of a law `ξ` on `ℕ`, for `|z| ≤ 1`. -/
def pgf (ξ : ℕ → ℝ) (z : ℂ) : ℂ := ∑' k : ℕ, (ξ k : ℂ) * z ^ k

/-- The span of a law on `ℕ`: the greatest common divisor of its support (span `1` means aperiodic). -/
def HasSpanOne (ξ : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, (∀ k, ξ k ≠ 0 → d ∣ k) → d = 1

/-- The offspring law `ν = ν_{1/2}` of the paper (eq:nu): the image of `GW_{μ∘_{1/2}, μ•}` by `𝒢`,
`ν(0) = 1 − ξ`, `ν(k) = ξ μ•(k − 1)` with `ξ = ξ(1/2)` (Proposition 3.6 with `λ = ξ`). -/
def nuCrit : ℕ → ℝ := nuJS (xi (1 / 2)) muBlack

end PercolationLooptrees
