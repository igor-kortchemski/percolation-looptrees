# Formalization report

Lean 4 formalization of *Percolation on random triangulations and stable looptrees* by Nicolas
Curien and Igor Kortchemski.

## Purpose and scope

This report records the coverage of the numbered results of the paper and the substantive
differences between the written and the formal statements and arguments. It is the coverage and
correspondence record of the formalization, not a log of Lean edits.

- **Paper and version:** N. Curien and I. Kortchemski, *Percolation on random triangulations and
  stable looptrees*, arXiv:1307.6818v3 (the reference version). The statements were written from
  the arXiv e-print (main file `loop-perco-final.tex`; e-print archive SHA-256
  `7c5b49d06cdfa5d9792024df218ae882b86e8781ec3a2927db6dd5ab3275c96b`) and checked against arXiv's
  PDF (SHA-256 `fada2a3807d5dd9f250d522966ed9abefa971e349b405f01aabe4c7be19c296a`) and the published
  version.
- **Publication status:** published, Probab. Theory Related Fields 163 (2015), no. 1–2, 303–337,
  DOI 10.1007/s00440-014-0593-5.
- **Numbering:** Sections 1–5 are numbered identically in arXiv v3 and in the published version.
  The appendix of arXiv v3 (Lemmas A.1, A.2, A.5, A.6, Proposition A.3, Theorem A.4,
  Corollary A.7) is Section 6 of the published version (6.1–6.7, same order). Results are cited by
  their published numbers; the Lean names follow them (`lemma_6_1`, …), and each docstring of
  Section 6 gives both.

  | Published | arXiv v3 | Lean |
  | --- | --- | --- |
  | Lemma 6.1 | Lemma A.1 | `lemma_6_1` |
  | Lemma 6.2 | Lemma A.2 | `lemma_6_2` |
  | Proposition 6.3 | Proposition A.3 | `proposition_6_3` |
  | Theorem 6.4 | Theorem A.4 | `theorem_6_4` |
  | Lemma 6.5 | Lemma A.5 | `lemma_6_5` |
  | Lemma 6.6 | Lemma A.6 | `lemma_6_6` |
  | Corollary 6.7 | Corollary A.7 | `corollary_6_7` |

- **Declared formalization scope:** every numbered statement of the paper: Theorems 1.1, 1.2,
  1.3, 6.4; Propositions 2.1, 3.2, 3.4, 3.6, 4.1, 4.2, 5.1, 6.3; Lemmas 3.5, 4.3, 6.1, 6.2, 6.5,
  6.6; Corollary 6.7; and Definition 3.1 (19 statements and one definition). The remarks (3.3,
  3.7, 5.2), the open questions and the heuristics of Section 5 are outside the scope.
- **Self-containment:** no result cited by the paper is taken as a hypothesis. The type I UIPT is
  constructed as the local limit of uniform triangulations of the sphere; the facts the paper
  quotes from Angel (finiteness of the interface, exactly one finite hull) are proved, as is the
  root-reversal invariance of the UIPT; Krikun's enumeration of triangulations with simple
  boundary is proved (in the random-trees library) and its asymptotics here.
- **Lean repository and revision:** `igor-kortchemski/percolation-looptrees`, library and namespace
  `PercolationLooptrees`; revision: the commit that contains this report.
- **Lean/Mathlib versions:** Lean `v4.35.0`; Mathlib tag `v4.35.0`; random-trees library
  `igor-kortchemski/random-trees-lean` (Lake package `bgw`, namespace `BGW`) at tag `v1.1.0`;
  random-stable-looptrees (Lake package `looptrees`) at tag `v1.0.2`; all dependencies locked in
  `lake-manifest.json`.

Every in-scope result is covered by a proved Lean declaration (table below); the 55 declarations
of `PercolationLooptrees/Statements/` (the numbered results, their joint and boundary-case
companions, and the supporting statements listed below) are all proved. Eight statements are
proved in corrected form because they are false as printed (D1–D8); Lemma 4.3 is proved in a
vertex-metric form (D9).

### Layout

- `PercolationLooptrees/Statements/`: the statements, by section: `Section1.lean` (Theorems 1.2,
  1.3), `Section3.lean` (Propositions 3.2, 3.4), `Section3Trees.lean` (Lemma 3.5, Proposition
  3.6), `Section4.lean` (Propositions 2.1, 4.1, 4.2, 5.1, Theorem 1.1, the UIPT and its
  percolation), `Lemma4_3.lean`, `Section6.lean` (Section 6).
- `PercolationLooptrees/Defs/`: the definitions (local maps, percolation and hulls, the UIPT and
  Boltzmann laws, `Q_a` and the objects of Section 3, scaling limits, the appendix).
- `PercolationLooptrees/Proofs/<Result>.lean`: the proof of each statement, called by the
  statement's body; `Proofs/Shared/`: developments shared by several proofs (peeling construction
  of the UIPT, realizations, hulls, interfaces and necklaces, enumeration, tilting).
- `PercolationLooptreesChallenge.lean` with `PercolationLooptreesChallenge/` (Mathlib only) and
  `PercolationLooptreesSolution.lean`: the Comparator pair (see "Comparator targets and
  Challenge").

## Result correspondence

"Library" means the random-trees library at `v1.1.0`; library names are given without their
namespace. "New here" means the proof was written for this formalization (possibly calling
library results, which are named). Lean declarations are in the namespace `PercolationLooptrees`.
The proof modules are under `PercolationLooptrees/Proofs/`.

| ID | Paper result | Source location | Lean declaration | Coverage | Proof | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Th 1.1 | `P(#∂H°_{1/2} = n) ∼ c n^{−4/3}` | §1; proof §4.2 | `theorem_1_1` (given nice); `theorem_1_1_joint` | Complete, corrected constant | New here (`Theorem11Joint`, `Theorem11`): Proposition 4.2 summed over the finite white hulls of perimeter `n` (with `H° = †`), Proposition 3.2, Corollary 6.7, the hull dichotomy | Constant `4·3^{1/6}/Γ(−2/3)²` (D1); Comparator target |
| Th 1.2 (i) | `n^{−1}·∂H°_a(n) → C_a·𝒞₁`, `1/2 < a < 1` | §1; proof §4.3.3 | `theorem_1_2_supercritical` | Complete | New here (`Theorem12Supercritical`): deterministic bound `d_GH(c·Loop̄(τ), circle) ≤ c(2H + A + 1/2) + |c(Δ+1) − γ|` with library condensation estimates (`nongeneric_maxDegree_div_tendsto`), Lemma 4.3, `whiteHullLawGivenPerimeter_eq` | Also asserts `C_a > 0`; Comparator target |
| Th 1.2 (ii) | `n^{−2/3}·∂H°_{1/2}(n) → 3^{1/3}·𝓛_{3/2}` | §1; proof §4.3.3 | `theorem_1_2_critical` | Complete, corrected constant | New here (`Theorem12Critical`): explicit stable norming from the library's attraction theorem, `Loop′` approximation transported to `Loop̄` through the height estimate, Lemma 4.3 | Constant `3^{−1/3}` (D2); Comparator target |
| Th 1.2 (iii) | `n^{−1/2}·∂H°_a(n) → C_a·𝒯_𝐞`, `0 < a < 1/2` | §1; proof §4.3.3 | `theorem_1_2_subcritical` | Complete | New here (`Theorem12Subcritical`, `Shared/Tilting`, `Shared/ContractedGaussian`): exponential tilting to a critical finite-variance law, library contracted-looptree limit, Lemma 4.3 | Also asserts `C_a > 0`; `C_a` explicit (E7); Comparator target |
| Th 1.3 | near-critical asymptotics of `C_a` | §1; proof §4.3.3 | `theorem_1_3` | Complete | New here (`Theorem13`): from the explicit `C_a`, the generating function of `ν_a` derived from Krikun's generating function | Comparator target |
| Prop 2.1 | necklace surgery | §2.2 | `proposition_2_1` (finite or infinite maps); `proposition_2_1_finite`; `proposition_2_1_weighted`; `card_necklace` | Complete | New here (`Proposition21*`, `Shared/NecklaceDecompose`, `Shared/NecklaceGlue`, `Shared/Interface*`, `Shared/Hull*`) | Bijection stated with `Set.BijOn` (E4); the weighted form is the first display of the proof of Proposition 4.2 |
| Def 3.1 | `Q_a` | §3.1 | `Q` (`Defs/Exposure.lean`) | Definition | — | `Qhull a = Q a + r_c a·δ_†` for hulls that may be `†` (E5) |
| Prop 3.2 | law of `Tree(T)` under `Q_a` | §3.1 | `proposition_3_2` | Complete, corrected range | Library `scoopTree_gwQ`, with the identification of the weights (`Proposition3_2`) | `|t| ≥ 2` (D3) |
| Prop 3.4 | `Q_a(𝕋_{n,p}) ∼ K_a(p) n^{−5/2}`; `φ(k) ∼ (4/9)√(6/π) k³` | §3.1 | `proposition_3_4` | Complete | New here (`Proposition3_4`, `Shared/Enumeration`): scoop decomposition, Lemma 3.5, enumeration asymptotics from Stirling's formula | |
| Lem 3.5 | convolution of power-law sequences | §3.1 | `lemma_3_5` | Complete | New here: induction on `k`, Tannery's theorem for two factors | |
| Prop 3.6 | Janson–Stefánsson: `GW_{ρ,μ} ∘ 𝒢^{−1} = GW_ν` | §3.2 | `proposition_3_6` | Complete | Library weight transport under `jsCollapseEquiv` | Stated pointwise on plane trees |
| Prop 4.1 | `(H°_a, H•_a) = (H•_{1−a}, H°_{1−a})` in law | §4.1 | `proposition_4_1` | Complete | New here (`Proposition41`): colour flip and root reversal, root-reversal invariance of the UIPT | On measurable sets of pairs of hulls (E4) |
| Prop 4.2 | law of `(H°, #∂H•)` | §4.1 | `proposition_4_2_conditioned` (given nice); `proposition_4_2` (joint); `proposition_4_2_vertexMap` (`h = †`); `proposition_4_2_zero` (`m = 0`) | Complete, corrected normalisation | New here (`Proposition42*`): finite weighted count (Prop 2.1), locality of the hull event, passage to the limit under the UIPT, enumeration asymptotics | Factor `1/P_a(nice)` (D4); conditioned form is a Comparator target |
| Lem 4.3 | `Loop̄(𝒢(Tree(T))) = Scoop(T)` | §4.3.2 | `lemma_4_3`, `lemma_4_3_ghSpace`, `lemma_4_3_simpleGraph` | Vertex-metric form; multigraph equality not formalized | Library `scoopGraphIsoContracted`, `dist_scoopGraphIsoContracted`, `scoopLaw_jsCollapse` | D9 |
| Prop 5.1 | hull law under the critical Boltzmann law | §5.1 | `proposition_5_1` (joint); `proposition_5_1_conditioned` (given nice); `boltzmannPartition_eq` | Complete, corrected constant | New here (`Proposition51*`, `BoltzmannPartitionEq`, `Shared/Cap`): weighted count (Prop 2.1), cap and digon bijections for the partition function | D5 |
| Lem 6.1 | `p_1(0) = 1/|Γ(−1/α)|` | §6.1 | `lemma_6_1` | Complete, `α ∈ (1,2]` | Library `stableDensity_zero_eq_inv_theta_gamma` and `Γ(1−1/α) = (−1/α)Γ(−1/α)` | D10 |
| Lem 6.2 | `∫₀^∞ x^β p_1(−x) dx = Γ(β)/Γ(β/α)` | §6.1 | `lemma_6_2` | Complete | New here (`Lemma6_2`): Kendall's identity and the Laplace transform of the first passage time (library), instead of the series expansion of `p_1` | D11 |
| Prop 6.3 | asymptotics for GW trees with `ρ_k ∼ C k^{−1−α}` | §6.2 | `proposition_6_3` | Complete, corrected constants in (ii), (iii) | New here (`Proposition6_3`), along the paper's proof: Lemma 6.5, Theorem 6.4, Lemmas 6.1, 6.2, and dominated convergence with the domination from the library's exponential bound `Scalar.exists_walkProb_neg_le_exp` (the role of Lemma 6.6 in the paper) | D7; `M = Γ(1+s)/(αΓ(1+s/α))` covers `s ∈ (−1,0]` (D11) |
| Th 6.4 | local limit theorem | §6.2 | `theorem_6_4` | Complete | New here (`Theorem6_4`), from the library's abstract local limit theorem and stable attraction results, and the tail-to-attraction step of random-stable-looptrees | Paper cites Ibragimov–Linnik; `c > 0` read as `C > 0` (D12) |
| Lem 6.5 | (i) `GW_ρ(|τ| = n) = P(S_n = n−1)/n`; (ii) additive functionals | §6.2 | `lemma_6_5` | Complete | New here (`Lemma6_5`), with the library's cyclic-lemma identity | |
| Lem 6.6 | `P(S_N = N−k) ≤ c₁ N^{−1/α} e^{−c₂k^α/N}` | §6.2 | `lemma_6_6` | Complete, corrected hypothesis | New here (`Lemma6_6`): Fourier inversion on the unit circle and a Chernoff bound, instead of the contour integral | D6; stated for `k ≤ N` (for `k > N` the probability is `0`) |
| Cor 6.7 | asymptotics for the two-type tree at `a = 1/2` | §6.2 | `corollary_6_7` | Complete, corrected second constant | New here (`Corollary6_7`): explicit `q_k` and `φ`, Proposition 3.6, Proposition 6.3 with `α = 3/2`, `β = 3` | D8 |

### Supporting statements

These are not numbered in the paper; they make the development self-contained or record facts
the paper uses implicitly. All are proved.

| Lean declaration | Content |
| --- | --- |
| `LocalMap.exists_isRealization`, `DartMap.IsRealization.isIsomorphic`, `DartMap.ofRawMap_isRealization`, `LocalMap.hullData_of_isRealization` | every local map has a realization as a rooted map on the darts `ℕ`, unique up to root-preserving isomorphism, and hull data do not depend on the realization (R1–R3) |
| `exists_uipt`, `IsUIPT.unique` | existence of the type I UIPT as the local limit of uniform triangulations of the sphere (`eq:charT`), and uniqueness of its law; Comparator targets |
| `exists_isBernoulliPercolation`, `IsBernoulliPercolation.unique` | existence and uniqueness of the law of Bernoulli site percolation on a random map; existence is a Comparator target |
| `IsBernoulliPercolation.ae_isTriangulationLimit`, `IsUIPT.reverse_invariant` | the percolated UIPT is a limit of finite coloured triangulations; root-reversal invariance |
| `uipt_prob_isNice` | `P_a(nice) = (√3/2) a (1 − a)` |
| `uipt_hull_dichotomy` | almost surely, if the percolation is nice, both hull perimeters are finite and exactly one hull is finite (the facts quoted from Angel at the start of §4.1) |
| `percolate_truncate`, `hullEvent_determined_by_ball`, `measurableSet_isNice`, `measurableSet_hullEvent`, `measurableSet_whitePerimeter_eq`, `measurable_hulls` | colour law of balls of percolated finite maps, locality and measurability of the hull events |
| `whiteHullLawGivenPerimeter_eq` | the law of `H°_a(n)` is `Q_a(· | #∂T = n)` (§4.3, first paragraph) |
| `genFunA_eq`, `tiltParam_spec`, `Ca_eq_one_sub_mean`, `continuous_ghScale` | eq. `eq:nua`; existence of `λ_a` and criticality of the tilted law; closed form of `C_a` for `a > 1/2`; continuity of scaling on the Gromov–Hausdorff space |

## Definitions and encoding

The definitions below are those the statements rest on. Those reached by the Comparator targets
are restated, with Mathlib imports only, in the Challenge.

- **E1 — Maps.** Maps are the library's rooted planar maps with boundary (`BoundaryMap`): every
  face other than the external face (on the right of the root edge) is a triangle; loops and
  multiple edges are allowed (type I). `ExposureBoundaryMap` is `Option (Σ m, BoundaryMap m)`,
  where `none` is the vertex map `†` (one vertex, no edge, perimeter `0`). The paper's `𝕋^B` is
  `IsTriangulationWithBoundary`; triangulations of the sphere are those of perimeter `3`
  (`sphereTriangulations N`, `N` vertices).
- **E2 — Local space.** `LocalMap α` is a compatible sequence of balls (`BallType α`, countable
  and discrete), decorated by `α` (`Unit` or `Colour`). The ball is Curien's `[m]_r` (edges with
  an endpoint at distance `< r` from the root vertex), not the paper's `B_r(m)` (distance `≤ r`);
  since `[m]_r ⊆ B_r(m) ⊆ [m]_{r+1}` and each is a function of the next, the two notions of local
  convergence agree. Hulls of local maps are computed on a realization (`LocalMap.realize`, a
  well-formed rooted map on the darts `ℕ`), which exists and is unique up to isomorphism (R1–R3).
- **E3 — The UIPT.** `IsUIPT μ`: `μ` is a probability measure on `LocalMap Unit` and, for every
  `r`, the law of the ball of radius `r` of the uniform triangulation with `N` vertices converges
  to that under `μ` (`eq:charT`). Results on the UIPT are stated for every `μ` with `IsUIPT μ`;
  such a `μ` exists and is unique (`exists_uipt`, `IsUIPT.unique`).
- **E4 — Percolation and hulls.** `IsBernoulliPercolation a μ ν`: given the ball, its vertex
  colours are i.i.d. white with probability `a`. The paper's laws are conditioned on the
  percolation being nice, written `ProbabilityTheory.cond ν {M | M.IsNice}`. Hulls may be infinite
  or `†`; perimeters take values in `ℕ∞`; the event `H° = h` is an isomorphism of uncoloured maps.
  Proposition 4.1 is stated on measurable sets of pairs of hulls, with preimages evaluated by the
  outer measure. Proposition 2.1 is a bijection (`Set.BijOn`) from the nicely percolated
  triangulation limits with given perimeters onto the triples (white hull, black hull,
  necklace word).
- **E5 — Section 3.** `Q a` is Definition 3.1 (`Q_a(T) = r_c^{#V(T)} 12^{−#∂T} a^{#𝓔(T)}`, carried
  by `𝕋^B`); `Qhull a = Q a + r_c a·δ_†` evaluates the same formula at `†`, which is needed
  wherever a hull may be `†` (Propositions 4.2, 5.1, Theorem 1.1). `twoTypeGW`, `muWhite`,
  `muBlack`, `phi`, `Ka`, `nuJS` are the objects of §3.1–3.2; `jsBijection` is the library's
  Janson–Stefánsson bijection `jsCollapseEquiv`.
- **E6 — The hull boundary.** `whiteHullLawGivenPerimeter ν n` is the law of `H°_a(n)` (the white
  hull given nice, `#∂H° = n` and `|H°| < ∞`), defined through its masses `P(H° = h | ·)`. Its
  boundary `∂H` is the set of exterior vertices of `H` with the graph distance of its boundary
  graph (the library's `scoopGH`), which is the metric space `Scoop(H)` of §2.3; `†` is the
  one-point space. `scaledBoundaryLaw P s` is the law of the Gromov–Hausdorff class of `s·∂H`.
  `GHSpace` (Mathlib) carries its Borel σ-algebra, and `ConvergesInDistribution` is convergence
  of the integrals of bounded continuous functions.
- **E7 — Limits and constants.** `circleGH C` is the circle of length `C`; `looptreeLaw (3/2)` is
  the law of the stable looptree `𝓛_{3/2}` with Laplace exponent `λ^{3/2}` (the normalization of
  *Random stable looptrees*); `scaledCrtGHLaw C` is the law of `C·𝒯_𝐞`, `𝒯_𝐞` the tree coded by
  the normalized Brownian excursion (half of Aldous' CRT). The paper's Theorem 1.2 asserts the
  existence of positive constants `C_a`; the Lean statements use the explicit `Ca a` of eq.
  `eq:Ca` (the constants the paper's proof produces) and assert `0 < Ca a`.
- **E8 — Section 6.** `p1 α` is the library's density of `X_1` for the spectrally positive
  `α`-stable process with `E[exp(−λX_t)] = exp(tλ^α)`; `walkProb`, `gwSizeProb`, `gwAdditive`,
  `pgf`, `HasSpanOne` encode `P(S_n = k)`, `GW_ρ(|τ| = n)`, `GW_ρ[Σ_u F(k_u) 1_{|τ|=n}]`, the
  generating function and the span condition.

## Substantive differences

### D1 — Theorem 1.1: the constant

- **Paper:** `P(#∂H°_{1/2} = n) ∼ 3/(2|Γ(−2/3)|³) · n^{−4/3}`.
- **Formalization:** given nice, `∼ 4·3^{1/6}/Γ(−2/3)² · n^{−4/3}` (`theorem_1_1`); jointly with
  nice, `∼ 3^{2/3}/(2Γ(−2/3)²) · n^{−4/3}` (`theorem_1_1_joint`).
- **Reason:** the printed constant inherits the normalisation error of Proposition 4.2 (D4) and
  the second constant of Corollary 6.7 (D8).
- **Classification:** error in the paper (statement: wrong constant; exponent unchanged).

### D2 — Theorem 1.2 (ii): the scaling constant

- **Paper:** `n^{−2/3}·∂H°_{1/2}(n) → 3^{1/3}·𝓛_{3/2}`.
- **Formalization:** the limit is `3^{−1/3}·𝓛_{3/2}`.
- **Reason:** the constant comes from eq. `eq:invprinc`, whose norming should be
  `(c|Γ(−α)| n)^{1/α}` for a tree with `μ_k ∼ c k^{−1−α}`, not `^{−1/α}`. Here
  `ν(k) ∼ (√3/(4√π)) k^{−5/2}` and `|Γ(−3/2)| = 4√π/3`, so `c|Γ(−3/2)| = 3^{−1/2}` and the
  constant is `(3^{−1/2})^{2/3} = 3^{−1/3}`. The same inversion occurs in Corollary 1.3 of
  *Random stable looptrees*.
- **Classification:** error in the paper (statement and eq. `eq:invprinc`).

### D3 — Proposition 3.2: the range of `t`

- **Paper:** for every plane tree `t` with `|t| ≥ 1`.
- **Formalization:** `|t| ≥ 2`.
- **Reason:** every `T ∈ 𝕋^B` has `#∂T ≥ 1`, so `|Tree(T)| = #∂T + 1 ≥ 2`; for the one-vertex
  tree the left side is `0` and the right side is `(r_c(2a+γ)/2)(1−ξ) = a r_c > 0`.
- **Classification:** error in the paper (statement, minor).

### D4 — Proposition 4.2: normalisation

- **Paper:** the formula `72√(6π) 12^n Q_a(h) binom(n+m,n) 12^m K_{1−a}(m)` for the law
  conditioned on nice.
- **Formalization:** the formula holds for the joint probability `P_a(nice, H° = h, #∂H• = m)`
  (`proposition_4_2`); conditioned on nice, it is divided by `P_a(nice) = (√3/2) a (1 − a)`
  (`proposition_4_2_conditioned`). The cases `h = †` and `m = 0`, which the proof of Theorem 1.1
  needs and the paper does not state, are `proposition_4_2_vertexMap` and `proposition_4_2_zero`.
- **Reason:** the paper's proof computes the joint probability; the total mass of the right side
  is `√3/8`, not `1` (checked numerically).
- **Classification:** error in the paper (statement: normalisation).

### D5 — Proposition 5.1: the constant

- **Paper:** `P_b(H°_a = h) = 192√3 · 12^n Q_a(h) Σ_{m≥0} 12^m binom(n+m,n) Q_{1−a}(#∂T = m)`.
- **Formalization:** the constant is `(r_c(2−√3)/4 − r_c²)^{−1}` for the joint law with nice
  (`proposition_5_1`) and `(a(1−a) r_c² (Z_2 − 1))^{−1}` given nice
  (`proposition_5_1_conditioned`), with `Z_2 = 3√3/4`; `Q` is extended to `†` (E5) and the term
  `n = m = 0` is excluded (no triangulation of the sphere has two isolated origins).
- **Reason:** the paper uses `(192√3)^{−1} = r_c² Z_2`, the Boltzmann mass of the triangulations of
  the 2-gon (including the single edge), not of the triangulations of the sphere, whose mass is
  `r_c Z_1 − r_c²` with `Z_1 = (2−√3)/4` (`boltzmannPartition_eq`).
- **Classification:** error in the paper (statement: wrong constant).

### D6 — Lemma 6.6: the hypothesis

- **Paper:** `F(z) = 1 + (z−1) + c(z−1)^α + o(|z−1|^α)` for `|z| ≤ 1`, with some `c ∈ ℝ`.
- **Formalization:** `F(z) = z + c(1−z)^α + o(|1−z|^α)` with `c > 0` (principal branch).
- **Reason:** for `c = 0` the conclusion fails (`ξ` binomial `(2, 1/2)` gives
  `P(S_N = N−1) ≍ N^{−1/2}`), and `(z−1)^α` is not real for real `z < 1`.
- **Other encodings:** the bound is stated for `1 ≤ k ≤ N` (for `k > N` the probability is `0`).
  The criticality hypothesis is kept, as in the paper, although it follows from the expansion
  (for real `r ↑ 1`, `(1 − F(r))/(1 − r) → 1`); the proof does not use it.
- **Classification:** error in the paper (statement: hypothesis).

### D7 — Proposition 6.3 (ii), (iii): the constants

- **Paper:** with `D = (Γ(−α)C)^{1/α}`, `s = β − α − 1`, `M = Γ(s)/Γ(s/α)`: (ii)
  `κ C D^s M n^{β/α}`, (iii) `κ C D^{s−1} M/|Γ(−1/α)| n^{s/α}`.
- **Formalization:** (ii) `κ C D^{s+1} M |Γ(−1/α)| n^{β/α}`, (iii) `κ C D^s M n^{s/α}`; part (i)
  is as printed.
- **Reason:** in the proof the ratio of local probabilities tends to `p_1(−x/D)/p_1(0)` (the
  factor `1/p_1(0) = |Γ(−1/α)|` is missing), and the change of variables `x = Dy` gives
  `D^{s+1}`, not `D^s`.
- **Classification:** error in the paper (statement and proof: constants).

### D8 — Corollary 6.7: the second constant

- **Paper:** `GW_{μ∘,μ•}[Σ_{u∈•(τ)} φ(k_u) 1_{|τ|=n}] ∼ 3^{1/6}/(Γ(−2/3)²√(2π)) · n^{1/3}`.
- **Formalization:** `∼ 3^{−1/6}/(√(2π)|Γ(−2/3)|) · n^{1/3}`; the first estimate is as printed.
- **Reason:** inherits the error of Proposition 6.3 (iii) (a factor `|Γ(−2/3)| 3^{−1/3}`).
- **Classification:** error in the paper (statement: wrong constant).

### D9 — Lemma 4.3: vertex-metric form

- **Paper:** the multigraphs `Loop̄(𝒢(Tree(T)))` and `Scoop(T)` are equal.
- **Formalization:** a bijection between the vertices of `Scoop(T)` (the exterior vertices of
  `T`) and those of `Loop̄(𝒢(Tree(T)))` (`ContractedLoopPoint`) preserving graph distances
  (`lemma_4_3`), hence equal Gromov–Hausdorff classes (`lemma_4_3_ghSpace`), and an isomorphism of
  the underlying simple graphs (`lemma_4_3_simpleGraph`).
- **Reason:** the proof of Theorem 1.2 uses only the identification of the metric spaces; edge
  multiplicities (doubled exterior edges, loops) do not change graph distances.
- **Classification:** formalization choice (weaker statement). **Equality of the multigraphs is
  not formalized.**

### D10 — Lemma 6.1: range of `α`

- **Paper:** no restriction on `α` in the statement; Section 6 assumes `α ∈ (1,2)`.
- **Formalization:** `α ∈ (1,2]` (the formula also holds at `α = 2`, where `X_1` is Gaussian).
- **Classification:** formalization choice (slightly stronger statement).

### D11 — Lemma 6.2 and its use in Proposition 6.3

- **Paper:** Lemma 6.2 is stated for `β > 0`, and is used in the proof of Proposition 6.3 with
  exponent `s = β − α − 1`, which can lie in `(−1, 0]`.
- **Formalization:** Lemma 6.2 is proved for `β > 0` as printed. Proposition 6.3 writes the
  constant as `M = Γ(1+s)/(αΓ(1+s/α))`, which equals `Γ(s)/Γ(s/α)` for `s ≠ 0` and is the value
  of `∫₀^∞ x^s p_1(−x) dx` for every `s > −1`.
- **Classification:** gap in the paper (the formula is still true in the range used).

### D12 — Theorem 6.4: typographical

- **Paper:** "there exists `α ∈ (1,2)` and `c > 0` such that `P[W_1 = k] ∼ C k^{−1−α}`".
- **Formalization:** `C > 0`. No aperiodicity hypothesis is needed: `C > 0` forces it.
- **Classification:** typographical.

### D13 — Proof of Theorem 1.2: the constant `C_a`

- **Paper:** the end of the proof of Theorem 1.2 for `a < 1/2` gives
  `C_a = (2/σ̃)·(1/4)(σ̃_a + ν̃_a(2ℤ₊))`.
- **Formalization:** `C_a = (2/σ̃_a)·(1/4)(σ̃_a² + ν̃_a(2ℤ₊))`, as in eq. `eq:Ca` and in the
  convergence displayed just before.
- **Classification:** typographical (proof).

### Proof routes

The Lean proofs were written for this formalization, often through the random-trees library;
they were not compared step by step with the paper's arguments. Notable differences of route:
the existence of the type I UIPT is proved by a peeling exploration rather than taken from the
literature, and its one-endedness, which gives the hull dichotomy, comes from the construction;
Lemma 6.2 goes through Kendall's identity instead of the series expansion of `p_1`; Lemma 6.6
goes through Fourier inversion and a Chernoff bound instead of a contour integral; Theorem 1.3
derives the generating function of `ν_a` from Krikun's generating function. A different Lean
proof verifies a result without verifying the written argument it bypasses.

## Corrections to the paper

The items below are corrections to the printed paper (arXiv v3, and the published version with
Section 6 for the appendix). By class:

- **Corrections to statements** (the corrected forms are proved in Lean; exponents unchanged):
  - Theorem 1.1: the constant is `4·3^{1/6}/Γ(−2/3)²` given nice (D1).
  - Theorem 1.2 (ii): the limit is `3^{−1/3}·𝓛_{3/2}`, and the norming constant of eq.
    `eq:invprinc` is `(c|Γ(−α)|)^{1/α}` (D2).
  - Proposition 3.2: `|t| ≥ 2` (D3).
  - Proposition 4.2: the formula is the joint probability with the event nice; the conditioned
    law is divided by `(√3/2) a (1 − a)` (D4).
  - Proposition 5.1: the constant `192√3` is replaced by `(r_c(2−√3)/4 − r_c²)^{−1}` (joint) or
    `(a(1−a) r_c²(Z_2 − 1))^{−1}` (given nice) (D5).
  - Lemma 6.6: the expansion is `z + c(1−z)^α + o(|1−z|^α)` with `c > 0` (D6).
  - Proposition 6.3 (ii), (iii): constants `κCD^{s+1}M|Γ(−1/α)|` and `κCD^sM` (D7).
  - Corollary 6.7: second constant `3^{−1/6}/(√(2π)|Γ(−2/3)|)` (D8).
- **Gap:** Lemma 6.2 is used outside its stated range `β > 0` (the formula holds there) (D11).
- **Typographical:** `c > 0` for `C > 0` in Theorem 6.4 (D12); `σ̃_a` for `σ̃_a²` at the end of the
  proof of Theorem 1.2 (D13).

Theorems 1.2 (i), (iii), 1.3, Propositions 2.1, 3.4, 3.6, 4.1, Lemmas 3.5, 6.1, 6.2, 6.5,
Theorem 6.4 and part (i) of Proposition 6.3 and the first estimate of Corollary 6.7 hold as
printed. Lemma 4.3 is proved in the weaker vertex-metric form (D9), which is what the paper uses.

## Verification and assumptions

- **Checked revision:** the Lean sources, `comparator.json`, `lakefile.toml`, `lake-manifest.json`
  and `lean-toolchain` of the first commit of this repository, unchanged since (later commits
  change documentation only). Lean `v4.35.0`, Mathlib `v4.35.0`, random-trees `v1.1.0`,
  random-stable-looptrees `v1.0.2`, as pinned.
- **Build:** passed (10 December 2026): `PercolationLooptrees`, `PercolationLooptreesChallenge`
  and `PercolationLooptreesSolution` build with no warnings (5837 jobs). The repository's CI
  workflow (build with warnings as errors, Challenge elaboration, axiom check of the 55 statement
  declarations) has not run yet.
- **Axioms:** the nine Comparator targets and their whole dependency closure use only
  `propext`, `Classical.choice` and `Quot.sound` (checked by the Comparator run below). Every
  statement declaration had the same axiom check during development; on this repository the
  check of all 55 is the CI step, which has not run yet.
- **Semantic dependencies:** E1–E8 above.
- **Statement preservation:** the statements were approved by I. Kortchemski, then fixed; every
  proof was checked against the fixed statements. Comments in proof files were edited for
  publication; no declaration changed.
- **Comparator:** passed (local run, 10 December 2026: statement comparison, axiom check,
  `leanchecker` and NanoDa replay). The Mathlib-only Challenge was compared with
  `PercolationLooptreesSolution.lean` under `comparator.json`: the nine statements, the theorem
  `BGW.Skorokhod.dist_eq_j1Dist`, the 175 construction holes and the definition hole. The
  statements and all reachable constants match, and only permitted axioms are used. This is a
  local run of the same tools, without the Linux sandbox of `lake comparator`, not the official
  Palomar report.
- **Kernel replay:** passed: the local Comparator run replayed the Solution's declarations in
  the kernel with `leanchecker` and with NanoDa, both without error.

Building and kernel checking show that the Lean statements are proved from the listed axioms;
they do not show that the statements say what the paper says, and a Challenge and a Solution can
share a misreading of the paper.

## Comparator targets and Challenge

The Comparator targets are nine declarations:

| Paper | Declaration |
| --- | --- |
| Theorem 1.1 (corrected, given nice) | `PercolationLooptrees.theorem_1_1` |
| Theorem 1.2 (i) | `PercolationLooptrees.theorem_1_2_supercritical` |
| Theorem 1.2 (ii) (corrected) | `PercolationLooptrees.theorem_1_2_critical` |
| Theorem 1.2 (iii) | `PercolationLooptrees.theorem_1_2_subcritical` |
| Theorem 1.3 | `PercolationLooptrees.theorem_1_3` |
| Proposition 4.2 (corrected, given nice) | `PercolationLooptrees.proposition_4_2_conditioned` |
| existence of the UIPT | `PercolationLooptrees.exists_uipt` |
| uniqueness of the UIPT | `PercolationLooptrees.IsUIPT.unique` |
| existence of Bernoulli percolation | `PercolationLooptrees.exists_isBernoulliPercolation` |

The last three show that the hypotheses `IsUIPT μ` and `IsBernoulliPercolation a μ ν` of the
first six are satisfiable and determine the laws. `PercolationLooptreesChallenge.lean` and its 35
modules in `PercolationLooptreesChallenge/` import Mathlib only. They restate every definition
reached by the nine statements, under the names and with the bodies of the formalization and its
libraries: maps with boundary, scooping and the tree of components, local maps, percolation,
hulls and the UIPT, `Q_a` and `K_a`, the Gromov–Hausdorff and Gromov–Hausdorff–Prokhorov spaces,
the Skorokhod space, stable processes and the stable looptree, the Brownian excursion and the
coded trees. The statements are at the end of `PercolationLooptreesChallenge/Percolation.lean`.
Its holes are the nine statements; 175 construction holes (well-definedness facts used inside
definitions, not part of the claims); and one definition hole, the metric space structure of the
Skorokhod space `D 1 ℝ` (`BGW.Skorokhod.instMetricSpace`), whose value is not compared and which
the extra compared theorem `BGW.Skorokhod.dist_eq_j1Dist` pins down (its distance is the J1
distance). `comparator.json` lists the nine statements, `dist_eq_j1Dist` and the 175 construction
holes as compared theorems, and the definition hole. `PercolationLooptreesSolution.lean` imports
`PercolationLooptrees.Statements.Section1` and `PercolationLooptrees.Statements.Section4`; it does
not import the Challenge. The other results are proved in the library `PercolationLooptrees` and
mapped in the tables above; they are not Comparator targets.

## How the formalization was produced

The author, I. Kortchemski, made the human decisions: the scope (every numbered result), the
requirement of self-containment (the UIPT constructed, cited facts proved), the use of the
random-trees library, the rule that a statement false as printed is proved in corrected form and
recorded, the conditioned forms as headline statements with the joint forms beside them, the
vertex-metric form of Lemma 4.3, keeping the unused criticality hypothesis of Lemma 6.6, and the
approval of every statement, including the corrected ones. The statements and proofs were
written with AI assistance: AI systems of several families drafted statements, wrote proofs and
served as reviewers, under a coordinating agent. Each statement was reviewed, blind and
separately, by GPT-6.2 Astra and Gemini 4 Carbon before the author's approval; every proof was
re-audited by an independent reviewer. The errors of the paper were found by an audit of the
paper by GPT-6.2 Astra and checked by a second model, numerically where possible (for example the
total mass `√3/8` in D4 and the constants of D1, D5, D7, D8).

## Unresolved coverage or correspondence obligations

No coverage obligation remains: every in-scope result has a proved declaration. Remaining items:

1. **Lemma 4.3:** equality of the multigraphs (edge multiplicities) is not formalized (D9).
2. **Comparator:** the official Palomar verification has not been run.
3. **Paper arguments:** the Lean proofs were not compared step by step with the paper's
   arguments; the routes that differ notably are listed under "Proof routes".
4. **Remarks** 3.3, 3.7 and 5.2, the open questions and the heuristics of Section 5 are outside
   the scope.
