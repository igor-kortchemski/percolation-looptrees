module

public import PercolationLooptrees.Defs.Appendix
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import PercolationLooptrees.Proofs.Lemma6_1
public import PercolationLooptrees.Proofs.Lemma6_2
public import PercolationLooptrees.Proofs.Theorem6_4
public import PercolationLooptrees.Proofs.Lemma6_5
public import PercolationLooptrees.Proofs.Lemma6_6
public import PercolationLooptrees.Proofs.Proposition6_3
public import PercolationLooptrees.Proofs.Corollary6_7

/-!
# Section 6: technical lemmas (appendix)

Statements of Lemmas 6.1, 6.2, 6.5, 6.6, Proposition 6.3, Theorem 6.4 and Corollary 6.7. The numbering is
that of the published version (PTRF 163 (2015)); in arXiv:1307.6818v3 the same results form the appendix and are
numbered A.1–A.7 (`6.k` is `A.k`).
Proposition 6.3 (ii), (iii), Lemma 6.6 and the second estimate of Corollary 6.7 are stated in
corrected form; each docstring says what changed.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees MeasureTheory Filter Topology Asymptotics

namespace PercolationLooptrees

/-- **Lemma 6.1** (arXiv v3: Lemma A.1). For `α ∈ (1,2]`, `p_1(0) = 1/|Γ(−1/α)|`. (The paper states no restriction on
`α` here; the standing assumption of Section 6 covers `α ∈ (1,2)`, and the formula also holds at
`α = 2`, where `X_1` is Gaussian.) -/
theorem lemma_6_1 {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    p1 α 0 = 1 / |Real.Gamma (-1 / α)| := by
  exact Proofs.Lemma6_1.stableDensity_zero_eq_inv_abs_gamma hα1 hα2

/-- **Lemma 6.2** (arXiv v3: Lemma A.2). For every `β > 0` and `α ∈ (1,2)`, `∫_0^∞ x^β p_1(−x) dx = Γ(β)/Γ(β/α)`. -/
theorem lemma_6_2 {α β : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ β * p1 α (-x) = Real.Gamma β / Real.Gamma (β / α) := by
  exact Proofs.Lemma6_2.integral_rpow_mul_stableDensity_neg hα1 hα2 hβ

/-- **Theorem 6.4** (arXiv v3: Theorem A.4; local limit theorem). Let `W` be a random walk on `ℤ` started from `0` with
`P[W_1 < 0] = 0` (steps of law `ρ` on `ℕ`), and assume `P[W_1 = k] ∼ C k^{−1−α}` with `α ∈ (1,2)`,
`C > 0`. With `a_n = (Γ(−α) C)^{1/α} n^{1/α}`,
`sup_{k ∈ ℤ} |a_n P[W_n = k] − p_1((k − n E[W_1])/a_n)| → 0`. (Values `k < 0`, where `P[W_n = k] = 0`,
are included.) -/
theorem theorem_6_4 {α C : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hC : 0 < C) (ρ : ℕ → ℝ)
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |(Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α) *
          (if 0 ≤ k then walkProb ρ n k.toNat else 0) -
        p1 α ((k - n * ∑' j : ℕ, (j : ℝ) * ρ j) /
          ((Real.Gamma (-α) * C) ^ (1 / α) * (n : ℝ) ^ (1 / α)))| ≤ ε := by
  exact Proofs.Theorem6_4.main hα1 hα2 hC ρ hρ0 hρ1 htail

/-- **Lemma 6.5** (arXiv v3: Lemma A.5). Let `S` be the random walk with step law `ρ` (a probability on `ℕ`).
(i) For `n ≥ 1`, `GW_ρ(|τ| = n) = P(S_n = n − 1)/n`.
(ii) For every `F : ℕ → ℝ_+` and `n ≥ 1` with `GW_ρ(|τ| = n) > 0`,
`GW_ρ[Σ_{u ∈ τ} F(k_u) | |τ| = n] = n E[F(S_1) | S_n = n − 1]`, where
`E[F(S_1) | S_n = n − 1] = Σ_k F(k) ρ(k) P(S_{n−1} = n − 1 − k)/P(S_n = n − 1)`. The sum runs over
`0 ≤ k < n`: given `S_n = n − 1`, the first step (steps are nonnegative) is at most `n − 1`, so this is the
exact support of `S_1` on that event, not a restriction. -/
theorem lemma_6_5 (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1) :
    (∀ n : ℕ, 1 ≤ n → gwSizeProb ρ n = walkProb ρ n (n - 1) / n) ∧
    (∀ (F : ℕ → ℝ), (∀ k, 0 ≤ F k) → ∀ n : ℕ, 1 ≤ n → 0 < gwSizeProb ρ n →
      gwAdditive ρ F n / gwSizeProb ρ n =
        n * ((∑ k ∈ Finset.range n, F k * ρ k * walkProb ρ (n - 1) (n - 1 - k)) /
          walkProb ρ n (n - 1))) := by
  exact (fun _ _ => Proofs.Lemma6_5.main ρ) hρ0 hρ1

/-- **Lemma 6.6** (arXiv v3: Lemma A.6; corrected). Let `ξ` be a critical probability law on `ℕ` of span `1` with
generating function `F`, and assume that for some `c > 0`,
`F(z) = z + c (1 − z)^α + o(|1 − z|^α)` as `z → 1` with `|z| ≤ 1` (principal branch). Let `S_N` be the
sum of `N` i.i.d. copies of `ξ`. Then there exist `c_1, c_2 > 0` such that for `1 ≤ k ≤ N`,
`P(S_N = N − k) ≤ c_1 N^{−1/α} exp(−c_2 k^α/N)`. (For `k > N` the paper's event `S_N = N − k < 0` is empty,
whereas `N − k` in `ℕ` would be `0`; hence the hypothesis `k ≤ N`.)

Correction: the paper writes the expansion as `1 + (z − 1) + c (z − 1)^α + o(|z − 1|^α)` with any
`c ∈ ℝ`; for `c = 0` the conclusion fails (`ξ` binomial `(2, 1/2)` gives `P(S_N = N − 1) ≍ N^{−1/2}`),
and `(z − 1)^α` is not real for real `z < 1`.

The criticality hypothesis `hcrit` (explicit in the paper) is kept, although it follows from the
others: for real `r ↑ 1` the expansion with `α > 1` gives `(1 − F(r))/(1 − r) → 1`, and since the
coefficients of `F` are nonnegative, monotone convergence identifies this limit with `∑ k ξ_k`. The
proof does not use it. -/
theorem lemma_6_6 {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c) (ξ : ℕ → ℝ)
    (hξ0 : ∀ k, 0 ≤ ξ k) (hξ1 : HasSum ξ 1) (hcrit : HasSum (fun k : ℕ => (k : ℝ) * ξ k) 1)
    (hspan : HasSpanOne ξ)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - 1‖ < δ →
      ‖pgf ξ z - z - (c : ℂ) * (1 - z) ^ (α : ℂ)‖ ≤ ε * ‖z - 1‖ ^ α) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k N : ℕ, 1 ≤ k → 1 ≤ N → k ≤ N →
      walkProb ξ N (N - k) ≤ c₁ * (N : ℝ) ^ (-1 / α) * Real.exp (-c₂ * (k : ℝ) ^ α / N) := by
  exact (fun _ => Proofs.Lemma6_6.main hα1 hα2 hc ξ hξ0 hξ1 hspan hexp) hcrit

/-- **Proposition 6.3** (arXiv v3: Proposition A.3; corrected in (ii), (iii)). Fix `α ∈ (1,2)` and `β > α`. Let `ρ` be a
critical offspring law with `ρ_k ∼ C k^{−1−α}` (`C > 0`), and `φ : ℕ → ℝ_+` with `φ(x) ∼ κ x^β`
(`κ > 0`). Write `D = (Γ(−α) C)^{1/α}`, `s = β − α − 1` and `M = Γ(1 + s)/(α Γ(1 + s/α))`
(`= Γ(s)/Γ(s/α)` when `s ≠ 0`, the value of `∫_0^∞ x^s p_1(−x) dx`). Then
(i) `GW_ρ(|τ| = n) ∼ n^{−1−1/α}/(|Γ(−1/α)| D)`;
(ii) `GW_ρ[Σ_u φ(k_u) | |τ| = n] ∼ κ C D^{s+1} M |Γ(−1/α)| n^{β/α}`;
(iii) `GW_ρ[Σ_u φ(k_u) 1_{|τ| = n}] ∼ κ C D^s M n^{s/α}`.

Correction: the paper's constants in (ii) and (iii) are `κ C D^s M` and `κ C D^{s−1} M/|Γ(−1/α)|`;
in its proof the ratio of local probabilities tends to `p_1(−x/D)/p_1(0)` (the factor `1/p_1(0)` is
missing) and the change of variables `x = D y` gives `D^{s+1}`, not `D^s`. -/
theorem proposition_6_3 {α β C κ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hβ : α < β) (hC : 0 < C)
    (hκ : 0 < κ) (ρ : ℕ → ℝ) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (hcrit : HasSum (fun k : ℕ => (k : ℝ) * ρ k) 1)
    (htail : IsEquivalent atTop ρ (fun k : ℕ => C * (k : ℝ) ^ (-1 - α)))
    (φ : ℕ → ℝ) (hφ0 : ∀ k, 0 ≤ φ k) (hφ : IsEquivalent atTop φ (fun k : ℕ => κ * (k : ℝ) ^ β)) :
    let D := (Real.Gamma (-α) * C) ^ (1 / α)
    let s := β - α - 1
    let M := Real.Gamma (1 + s) / (α * Real.Gamma (1 + s / α))
    IsEquivalent atTop (gwSizeProb ρ)
        (fun n : ℕ => 1 / (|Real.Gamma (-1 / α)| * D) * (n : ℝ) ^ (-1 - 1 / α)) ∧
      IsEquivalent atTop (fun n : ℕ => gwAdditive ρ φ n / gwSizeProb ρ n)
        (fun n : ℕ => κ * C * D ^ (s + 1) * M * |Real.Gamma (-1 / α)| * (n : ℝ) ^ (β / α)) ∧
      IsEquivalent atTop (gwAdditive ρ φ)
        (fun n : ℕ => κ * C * D ^ s * M * (n : ℝ) ^ (s / α)) := by
  exact Proofs.Proposition6_3.main hα1 hα2 hβ hC hκ ρ hρ0 hρ1 hcrit htail φ hφ0 hφ
    (theorem_6_4 hα1 hα2 hC ρ hρ0 hρ1 htail) (lemma_6_5 ρ hρ0 hρ1) (lemma_6_1 hα1 hα2.le)
    (fun b hb => lemma_6_2 hα1 hα2 hb)

/-- **Corollary 6.7** (arXiv v3: Corollary A.7; second estimate corrected). With `a = 1/2`, `μ∘ = μ∘_{1/2}`, `ν = ν_{1/2}` and
`φ` as in Proposition 3.4:
`GW_{μ∘,μ•}(|τ| = n) = GW_ν(|τ| = n) ∼ 3^{1/3} |Γ(−2/3)|^{−1} n^{−5/3}`, and
`GW_{μ∘,μ•}[Σ_{u ∈ •(τ)} φ(k_u) 1_{|τ| = n}] ∼ 3^{−1/6} (√(2π) |Γ(−2/3)|)^{−1} n^{1/3}`.

Correction: the paper's second constant is `3^{1/6}/(Γ(−2/3)² √(2π))`; it inherits the error of
Proposition 6.3 (iii) (factor `|Γ(−2/3)| 3^{−1/3}`). -/
theorem corollary_6_7 :
    (∀ n : ℕ, ∑' t : {t : PlaneTree // t.size = n}, twoTypeGW (muWhite (1 / 2)) muBlack t.1 =
        gwSizeProb nuCrit n) ∧
      IsEquivalent atTop (gwSizeProb nuCrit)
        (fun n : ℕ => (3 : ℝ) ^ (1 / 3 : ℝ) / |Real.Gamma (-2 / 3)| * (n : ℝ) ^ (-5 / 3 : ℝ)) ∧
      IsEquivalent atTop
        (fun n : ℕ => ∑' t : {t : PlaneTree // t.size = n},
          twoTypeGW (muWhite (1 / 2)) muBlack t.1 * ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1))
        (fun n : ℕ => (3 : ℝ) ^ (-1 / 6 : ℝ) / (Real.sqrt (2 * Real.pi) * |Real.Gamma (-2 / 3)|) *
          (n : ℝ) ^ (1 / 3 : ℝ)) := by
  exact Proofs.Corollary6_7.main

end PercolationLooptrees
