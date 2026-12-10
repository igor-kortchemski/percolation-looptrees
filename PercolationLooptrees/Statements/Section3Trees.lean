module

public import PercolationLooptrees.Defs.Exposure
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Algebra.Order.Antidiag.Pi
public import PercolationLooptrees.Proofs.Lemma3_5
public import PercolationLooptrees.Proofs.Proposition3_6

/-!
# Section 3: Lemma 3.5 and Proposition 3.6

The convolution lemma for power-law sequences and the Janson–Stefánsson reduction of a two-type
Galton–Watson tree to a one-type one.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees Filter Topology Asymptotics

namespace PercolationLooptrees

/-- **Lemma 3.5.** Fix `k ≥ 0` and `β > 1`. For `i = 1, …, k` let `(a^{(i)}_n)` be positive with
`a^{(i)}_n ∼ C_i n^{−β}`. Then
`n^β Σ_{n_1 + ⋯ + n_k = n} ∏_i a^{(i)}_{n_i} → Σ_i C_i ∏_{j ≠ i} Σ_n a^{(j)}_n`. -/
theorem lemma_3_5 (k : ℕ) {β : ℝ} (hβ : 1 < β) (A : Fin k → ℕ → ℝ) (C : Fin k → ℝ)
    (hpos : ∀ i n, 0 < A i n)
    (hasymp : ∀ i, IsEquivalent atTop (A i) (fun n : ℕ => C i * (n : ℝ) ^ (-β))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β * ∑ x ∈ Finset.piAntidiag Finset.univ n, ∏ i, A i (x i))
      atTop (𝓝 (∑ i, C i * ∏ j ∈ Finset.univ.erase i, ∑' m : ℕ, A j m)) := by
  exact Proofs.Lemma3_5.lemma_3_5_aux k hβ A C hpos hasymp

/-- **Proposition 3.6** (Janson–Stefánsson). Let `μ` be a probability measure on `ℕ` and
`ρ(i) = (1 − λ) λ^i` with `λ ∈ (0,1)`. Then the image of `GW_{ρ,μ}` under `𝒢` is `GW_ν`, with
`ν_0 = 1 − λ` and `ν_k = λ μ_{k−1}`: for every plane tree `τ`, `GW_{ρ,μ}(𝒢^{−1}(τ)) = GW_ν(τ)`. -/
theorem proposition_3_6 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (μ : ℕ → ℝ)
    (hμ0 : ∀ k, 0 ≤ μ k) (hμ1 : HasSum μ 1) (τ : PlaneTree) :
    twoTypeGW (fun i => (1 - lam) * lam ^ i) μ (jsBijection.symm τ) = gwWeight (nuJS lam μ) τ := by
  exact Proofs.Proposition3_6.main hlam0 hlam1 μ hμ0 hμ1 τ

end PercolationLooptrees
