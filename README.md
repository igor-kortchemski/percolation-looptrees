# Percolation on random triangulations and stable looptrees

[![CI](https://github.com/igor-kortchemski/percolation-looptrees/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/percolation-looptrees/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

**All 19 numbered statements of the paper are proved (8 in corrected form) and Definition 3.1 is
formalized; Lemma 4.3 is proved in vertex-metric form (equality of multigraphs is not
formalized), and Remark 3.3 is also proved. No result of the cited literature is assumed: the
UIPT is constructed, and Angel's facts on the percolation interface and Krikun's enumeration are
proved.**

Lean 4 formalization of *Percolation on random triangulations and stable looptrees* by Nicolas
Curien and Igor Kortchemski ([arXiv:1307.6818v3](https://arxiv.org/abs/1307.6818v3)), published in
*Probab. Theory Related Fields* 163 (2015), no. 1–2, 303–337,
[doi:10.1007/s00440-014-0593-5](https://doi.org/10.1007/s00440-014-0593-5). The 19 statements are
4 theorems, 8 propositions, 6 lemmas and 1 corollary. The proofs use only the axioms `propext`,
`Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenges. MSC2020: 60K35
(primary), 05C80, 60J80, 60D05, 05C10; arXiv: math.PR.
Links: [statements](PercolationLooptrees/Statements) · [correspondence record](FORMALIZATION_REPORT.md) ·
[Palomar entries](#palomar) · [verification](#verify).

December 2026: a local run of the Comparator tools (statement comparison, axiom check,
`leanchecker` and NanoDa replay) on the repository's full local Challenge passed; the official
Palomar preflight has not been run. The CI badge above shows the build of the current `main`.

## Main results

Let $T_\infty$ be the type I UIPT (loops and multiple edges allowed) with Bernoulli site
percolation of parameter $a\in(0,1)$, conditioned on the percolation being *nice* (the root edge
goes from a white vertex to a black vertex). $\mathcal H^\circ_a$ is the hull of the white cluster of the
origin and $\partial\mathcal H^\circ_a(n)$ its boundary, as a metric space, conditionally on
$\sharp\partial\mathcal H^\circ_a=n$ and $\sharp\mathcal H^\circ_a<\infty$. Convergence of random spaces is
in distribution for the Gromov–Hausdorff topology.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1, corrected | [`theorem_1_1`](PercolationLooptrees/Statements/Section4.lean#L332) | for $a=1/2$, $P(\sharp\partial\mathcal H^\circ=n)\sim 4\cdot3^{1/6}\,\Gamma(-2/3)^{-2}\,n^{-4/3}$ |
| Theorem 1.2 (i) | [`theorem_1_2_supercritical`](PercolationLooptrees/Statements/Section1.lean#L78) | $1/2<a<1$: $n^{-1}\cdot\partial\mathcal H^\circ_a(n)\to C_a\cdot\mathcal C_1$, the circle of length $C_a>0$ |
| Theorem 1.2 (ii), corrected | [`theorem_1_2_critical`](PercolationLooptrees/Statements/Section1.lean#L97) | $a=1/2$: $n^{-2/3}\cdot\partial\mathcal H^\circ_{1/2}(n)\to 3^{-1/3}\cdot\mathcal L_{3/2}$, the stable looptree of index $3/2$ |
| Theorem 1.2 (iii) | [`theorem_1_2_subcritical`](PercolationLooptrees/Statements/Section1.lean#L110) | $0<a<1/2$: $n^{-1/2}\cdot\partial\mathcal H^\circ_a(n)\to C_a\cdot\mathcal T_{\mathbf e}$, the tree coded by the Brownian excursion |
| Theorem 1.3 | [`theorem_1_3`](PercolationLooptrees/Statements/Section1.lean#L125) | $C_a\sim\frac{2}{\sqrt3}(a-\frac12)$ as $a\downarrow\frac12$ and $C_a\sim\frac{3^{3/4}}{8}(\frac12-a)^{-1/2}$ as $a\uparrow\frac12$ |
| Proposition 2.1 | [`proposition_2_1`](PercolationLooptrees/Statements/Section4.lean#L211) | necklace surgery: a nicely percolated triangulation with finite root interface is the gluing of its two hulls along an $(n,m)$-necklace, bijectively |
| Proposition 3.2, corrected | [`proposition_3_2`](PercolationLooptrees/Statements/Section3.lean#L30) | $Q_a$ gives each tree its two-type Galton–Watson weight times a factor depending only on its size, so that at fixed size $\mathsf{Tree}(T)$ has the Galton–Watson law: $Q_a(\mathsf{Tree}(T)=t)=(r_c(2a+\gamma)/2)^{\lvert t\rvert}\,\mathrm{GW}_{\mu^\circ_a,\mu^\bullet}(t)$ for $\lvert t\rvert\ge2$ |
| Remark 3.3 | [`remark_3_3`](PercolationLooptrees/Statements/Remark3_3.lean#L24) | the means of $\mu^\bullet$ and $\mu^\circ_a$ are $1/\gamma$ and $\gamma/(2a)$; the two-type tree is critical if and only if $a=1/2$ |
| Proposition 4.2, corrected | [`proposition_4_2_conditioned`](PercolationLooptrees/Statements/Section4.lean#L292) | law of $(\mathcal H^\circ_a,\sharp\partial\mathcal H^\bullet_a)$ given nice, with the factor $1/P_a(\text{nice})=2/(\sqrt3\,a(1-a))$ |
| Lemma 4.3, vertex-metric form | [`lemma_4_3`](PercolationLooptrees/Statements/Lemma4_3.lean#L36) | $\mathsf{Scoop}(T)$ and $\overline{\mathsf{Loop}}(\mathcal G(\mathsf{Tree}(T)))$ have the same vertex set up to a distance-preserving bijection |
| Proposition 6.3, corrected | [`proposition_6_3`](PercolationLooptrees/Statements/Section6.lean#L111) | asymptotics of $\mathrm{GW}_\rho(\lvert\tau\rvert=n)$ and of additive functionals for $\rho_k\sim Ck^{-1-\alpha}$, $\alpha\in(1,2)$ |

The other nine numbered results (Propositions 3.4, 3.6, 4.1, 5.1; Lemmas 3.5, 6.1, 6.2, 6.5,
6.6; Theorem 6.4; Corollary 6.7) and Definition 3.1 are in the
[correspondence record](FORMALIZATION_REPORT.md#result-correspondence).

**Which declaration is the paper's statement.** The paper states Theorem 1.1 and Propositions
4.2 and 5.1 for the laws conditioned on nice. `theorem_1_1` is the conditioned form (the paper's
statement) and `theorem_1_1_joint` the joint one. For the two propositions the unsuffixed names
are the joint forms: `proposition_4_2` and `proposition_5_1` give $P(\text{nice},\cdot)$, and the
paper's statements are `proposition_4_2_conditioned` and `proposition_5_1_conditioned`.

Sections 1–5 are numbered identically in arXiv v3 and in the published version; the appendix of
arXiv v3 is Section 6 of the published version, whose numbers the Lean names follow (each
docstring of Section 6 gives both):

| Published | arXiv v3 | Lean |
| --- | --- | --- |
| Lemma 6.1 | Lemma A.1 | [`lemma_6_1`](PercolationLooptrees/Statements/Section6.lean#L37) |
| Lemma 6.2 | Lemma A.2 | [`lemma_6_2`](PercolationLooptrees/Statements/Section6.lean#L42) |
| Proposition 6.3 | Proposition A.3 | [`proposition_6_3`](PercolationLooptrees/Statements/Section6.lean#L111) |
| Theorem 6.4 | Theorem A.4 | [`theorem_6_4`](PercolationLooptrees/Statements/Section6.lean#L51) |
| Lemma 6.5 | Lemma A.5 | [`lemma_6_5`](PercolationLooptrees/Statements/Section6.lean#L68) |
| Lemma 6.6 | Lemma A.6 | [`lemma_6_6`](PercolationLooptrees/Statements/Section6.lean#L91) |
| Corollary 6.7 | Corollary A.7 | [`corollary_6_7`](PercolationLooptrees/Statements/Section6.lean#L136) |

## Corrections

Eight statements are false as printed and are proved in corrected form; in every case the
exponents are unchanged:

| Result | Printed | Proved | Reason |
| --- | --- | --- | --- |
| Theorem 1.1 | $\frac{3}{2\lvert\Gamma(-2/3)\rvert^3}\approx0.0231$ | $\frac{4\cdot3^{1/6}}{\Gamma(-2/3)^2}\approx0.2975$ given nice; $\frac{3^{2/3}}{2\Gamma(-2/3)^2}$ jointly with nice | inherits the errors of Proposition 4.2 and Corollary 6.7 |
| Theorem 1.2 (ii) | $3^{1/3}\cdot\mathcal L_{3/2}$ | $3^{-1/3}\cdot\mathcal L_{3/2}$ | the norming constant in eq. (invprinc) is $(c\lvert\Gamma(-\alpha)\rvert)^{1/\alpha}$, not $(c\lvert\Gamma(-\alpha)\rvert)^{-1/\alpha}$ |
| Proposition 3.2 | $\lvert t\rvert\ge1$ | $\lvert t\rvert\ge2$ | for the one-vertex tree the left side is $0$ and the right side $ar_c$ |
| Proposition 4.2 | law given nice | the printed formula is the joint law with nice; the conditioned law is divided by $\frac{\sqrt3}{2}a(1-a)$ | the proof normalises by $\sharp\mathbb T_{N,1}$, not by $P_a(\text{nice})$ |
| Proposition 5.1 | constant $192\sqrt3$ | $(r_c\frac{2-\sqrt3}{4}-r_c^2)^{-1}$ (joint law), $(a(1-a)r_c^2(Z_2-1))^{-1}$ (given nice); the term $n=m=0$ excluded | $(192\sqrt3)^{-1}=r_c^2Z_2$ sums over triangulations of the 2-gon, not of the sphere |
| Lemma 6.6 | $F(z)=1+(z-1)+c(z-1)^\alpha+o(\cdot)$, $c\in\mathbb R$ | $F(z)=z+c(1-z)^\alpha+o(\cdot)$, $c>0$ | false for $c=0$ (binomial$(2,\frac12)$); $(z-1)^\alpha$ is not real for $z<1$ |
| Proposition 6.3 (ii), (iii) | $\kappa CD^sM$, $\kappa CD^{s-1}M/\lvert\Gamma(-1/\alpha)\rvert$ | $\kappa CD^{s+1}M\lvert\Gamma(-1/\alpha)\rvert$, $\kappa CD^sM$ | a factor $1/p_1(0)$ is missing and the change of variables gives $D^{s+1}$ |
| Corollary 6.7 (2nd estimate) | $\frac{3^{1/6}}{\Gamma(-2/3)^2\sqrt{2\pi}}\approx0.0297$ | $\frac{3^{-1/6}}{\sqrt{2\pi}\,\lvert\Gamma(-2/3)\rvert}\approx0.0827$ | inherits the error of Proposition 6.3 (iii) |

Theorems 1.2 (i), (iii) and 1.3 hold as printed. Minor items: Lemma 6.2 is used in the proof of
Proposition 6.3 outside its stated range (the formula still holds there); $c>0$ should read $C>0$
in Theorem 6.4; and the end of the proof of Theorem 1.2 prints $\tilde\sigma_a$ for
$\tilde\sigma_a^2$ in $C_a$. Lemma 4.3 states equality of multigraphs; what is proved is the
identification the proof of Theorem 1.2 uses (a distance-preserving bijection of vertex sets,
hence equal Gromov–Hausdorff classes, and an isomorphism of the underlying simple graphs);
**equality of the multigraphs (edge multiplicities) is not formalized**. See the report's
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper) and its encodings.

## Not formalized

- **Remark 3.7**: an attribution, with no mathematical content to state.
- **Remark 5.2**: the arithmetic $2(1+1/(3/2))=10/3$ on the exponent of the Boltzmann analogue of
  Theorem 1.1 in §5.1, which is not formalized. That analogue's constant
  $2\cdot3^{1/6}/\Gamma(-2/3)^2$ inherits the $192\sqrt3$ error corrected in Proposition 5.1; the
  exponent $-10/3$ is unaffected.
- **The Boltzmann analogues of §5.1** (of Theorem 1.1, and the claim that Theorems 1.2 and 1.3
  hold for Boltzmann triangulations); Proposition 5.1 itself is proved.
- **The type II results of §5.2** and **the conjecture of §5.3**.

## Palomar

The repository has four Palomar entries, each a single Mathlib-only Challenge file compared with
a Solution that imports the formalization. Each folder holds the Challenge, the Solution,
`comparator.json` and `formalization.yaml`; the libraries `PalomarE1`, `PalomarE2a`,
`PalomarE2b`, `PalomarE3` of [lakefile.toml](lakefile.toml) build them. Theorem 1.2 is split in
two because one Challenge for it would exceed the 1,000-line limit.

| Entry | Compares | Challenge | Compared theorems | Definition holes, and the compared theorems that pin them |
| --- | --- | --- | ---: | --- |
| [E1](palomar/E1) | Theorem 1.1 (`theorem_1_1`, `theorem_1_1_joint`), existence and uniqueness of the UIPT, existence of percolation | 508 lines, 25.0 KiB | 12 | `exposedVertexCount` (exposed vertices of a map) ← `exposedVertexCount_some_ofRaw` with `BoundaryMap.ofRaw_surjective` |
| [E2a](palomar/E2a) | Theorem 1.2 (i), (iii), existence of the UIPT and of percolation | 976 lines, 54.6 KiB | 62 | `exposedVertexCount` as in E1; `ScaledMetric.instMetricSpace` ← `ScaledMetric.dist_toScaled`; `SimpleGraph.Connected.metricSpace` ← `Palomar.dist_connectedMetricSpace`; `scaledCrtGHLaw` (law of $c\cdot\mathcal T_{\mathbf e}$) ← `clockwiseDissection_gh_tendsto` (Curien–Haas–Kortchemski) and `Palomar.scaledCrtGHLaw_eq_map_ghScale`; satisfiability: `Palomar.exists_admissible_offspring_crt` |
| [E2b](palomar/E2b) | Theorem 1.2 (ii), existence of the UIPT and of percolation | 808 lines, 43.2 KiB | 38 | `exposedVertexCount`, `ScaledMetric.instMetricSpace`, `SimpleGraph.Connected.metricSpace` as in E2a; `looptreeLaw` (law of $\mathcal L_\alpha$) ← `Corollary1_3.tendsto_dissectionGHLaw_seq` (*Random stable looptrees*, Corollary 1.3); satisfiability at $\alpha=3/2$: `Palomar.exists_admissible_offspring_looptree` |
| [E3](palomar/E3) | Theorem 1.3 | 403 lines, 16.3 KiB | 13 | none |

The other compared theorems are construction facts used inside definitions (well-definedness on
isomorphism classes, `_proof_n` auxiliaries, `Nat.AtLeastTwo` proofs of numerals). A pin fixes a
hole's value: by value on every map (`exposedVertexCount`), by the distance (the two metric
instances; a metric space is determined by its distance), or as the limit of Boltzmann
dissections, whose hypotheses are shown satisfiable. The Solutions of E2a and E2b prove the pins
and satisfiability facts named `PercolationLooptrees.Palomar.*`. The limit laws are therefore
identified independently of Theorem 1.2. Each `formalization.yaml` explains every hole, its
intended value and its pins.

To compare one entry locally, from the clone:

```bash
python3 -I palomar/local_compare.py --config palomar/E1/comparator.json ../compare-E1
```

The output folder must lie outside the checkout and be new or empty. The script builds the two
modules named in the configuration, exports both with the toolchain's `leanexport`, checks that
the selected declarations match and use only the permitted axioms, replays the Solution in
`leanchecker` and NanoDa, and writes logs and `result.json` there. It runs without the Linux
sandbox of `lake comparator` and is not an official Palomar report. In December 2026 the local runs
of the four entries and of the full local Challenge passed on these sources (statement comparison,
axiom check, `leanchecker` and NanoDa replay), and every name each entry selects has a declaration
line of its own in its Challenge. The manual workflow
[palomar.yml](.github/workflows/palomar.yml) runs Palomar's official verifier on one entry
(its `comparator.json` path is an input); it has not been run.

**The full local Challenge.** [PercolationLooptreesChallenge.lean](PercolationLooptreesChallenge.lean)
with its 35 modules in [PercolationLooptreesChallenge/](PercolationLooptreesChallenge) (36 files),
compared with [PercolationLooptreesSolution.lean](PercolationLooptreesSolution.lean) under the root
[comparator.json](comparator.json), is the repository's full local check. **It is not a Palomar
entry** (it exceeds the size limit of a Palomar Challenge). It restates every definition reached
by nine statements (Theorems 1.1, 1.2 (i)–(iii), 1.3, Proposition 4.2 in conditioned form,
existence and uniqueness of the UIPT, existence of Bernoulli percolation), with a single
definition hole, the Skorokhod metric, pinned by `BGW.Skorokhod.dist_eq_j1Dist`; in particular
it restates the CRT and stable looptree laws instead of pinning them. The statements are at the
end of [Percolation.lean](PercolationLooptreesChallenge/Percolation.lean#L556). Run it with
`python3 -I scripts/local_compare.py ../compare-out`.

## Where to start

- [Statements/](PercolationLooptrees/Statements): every numbered result, by section
  (`Section1.lean`, `Section3.lean`, `Section3Trees.lean`, `Remark3_3.lean`, `Section4.lean`,
  `Lemma4_3.lean`, `Section6.lean`), each with its docstring and, where applicable, its
  correction.
- [Defs/](PercolationLooptrees/Defs): local maps and the local topology (`LocalMaps.lean`), site
  percolation, hulls and necklaces (`Percolation.lean`), the UIPT and Boltzmann laws (`UIPT.lean`),
  $Q_a$ and Section 3 (`Exposure.lean`), scaling limits and $C_a$ (`ScalingLimits.lean`), the
  appendix (`Appendix.lean`).
- [Proofs/](PercolationLooptrees/Proofs): one module per statement, and shared developments in
  `Proofs/Shared/` (the peeling construction of the UIPT, hulls and interfaces, enumeration).
- [palomar/](palomar): the four Palomar entries.
- Lake dependencies: [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean)
  v1.1.0 (maps with boundary, scooping, Janson–Stefánsson bijection, looptrees, stable processes,
  Gromov–Hausdorff laws) and [random-stable-looptrees](https://github.com/igor-kortchemski/random-stable-looptrees)
  v1.0.2.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`),
random-trees-lean `v1.1.0` (commit `099711584b85c3fbd80ed0601fe9f370fe074f5f`) and
random-stable-looptrees `v1.0.2` (commit `2a463e3e244c8fd31676d6b6dbb7047bdf497ab2`); all
dependencies are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/percolation-looptrees.git
cd percolation-looptrees
lake exe cache get
lake build --wfail PercolationLooptrees PercolationLooptreesSolution
```

Do not run `lake update`. To print the axioms of the main results (each should list only
`propext`, `Classical.choice` and `Quot.sound`):

```bash
{ echo 'import PercolationLooptrees'
  printf '#print axioms PercolationLooptrees.%s\n' theorem_1_1 theorem_1_2_supercritical \
    theorem_1_2_critical theorem_1_2_subcritical theorem_1_3 proposition_4_2_conditioned; } > ../axioms.lean
lake env lean ../axioms.lean
```

The [CI workflow](.github/workflows/lean_action_ci.yml) runs the build above, builds the four
Palomar entries (Solutions with warnings as errors), elaborates the full Challenge and checks the
axioms of the 56 declarations that state the numbered results and their companions; it does not
run Comparator. Comparisons are run as described under [Palomar](#palomar). To browse the code,
open the cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, a
coauthor of the paper: Claude Code with Claude Opus 5.5 as coordinator, and workers from several
model families that wrote and audited proofs: Claude (Opus 5.5, Sonnet 5.5), Kimi K3.1 Pro
through Open Math OS, and GPT-6.2 Sol through Codex; GPT-6.2 Astra and Gemini 4 Carbon
reviewed the statements, blind and separately. The author reviewed and approved the statements,
including every corrected one, before they were fixed; every proof was then checked against them
and re-audited by an independent reviewer. The errors in the paper were found by an audit of the
paper by GPT-6.2 Astra and checked by a second model, numerically where possible. The Lean kernel
checks the proofs; no human line-by-line review of the proofs is claimed. The single-file
Palomar Challenges, with their holes and pins, were designed by an agent; the author chose the
split into four entries.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/percolation-looptrees/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
