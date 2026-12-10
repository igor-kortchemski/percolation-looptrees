# Percolation on random triangulations and stable looptrees

[![CI](https://github.com/igor-kortchemski/percolation-looptrees/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/percolation-looptrees/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

December 2026: a local run of the Comparator tools (statement comparison, axiom check,
`leanchecker` and NanoDa replay) on the Lean sources of this repository passed; the official
Palomar preflight has not been run. The CI badge above shows the build of the current `main`.

Lean 4 formalization of *Percolation on random triangulations and stable looptrees* by Nicolas
Curien and Igor Kortchemski ([arXiv:1307.6818v3](https://arxiv.org/abs/1307.6818v3)), published in
*Probab. Theory Related Fields* 163 (2015), no. 1–2, 303–337,
[doi:10.1007/s00440-014-0593-5](https://doi.org/10.1007/s00440-014-0593-5). **All 19 numbered
statements of the paper (4 theorems, 8 propositions, 6 lemmas, 1 corollary) are proved and
Definition 3.1 is formalized; eight of them are proved in corrected form, and Lemma 4.3 in a
vertex-metric form. The development is self-contained: the uniform infinite planar triangulation
is constructed, and the facts the paper quotes from Angel and from Krikun's enumeration are
proved, not assumed. The proofs use only the axioms `propext`, `Classical.choice` and
`Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](PercolationLooptrees/Statements) · [correspondence record](FORMALIZATION_REPORT.md) ·
[verification](#verify).

## Main results

Let $T_\infty$ be the type I UIPT (loops and multiple edges allowed) with Bernoulli site
percolation of parameter $a\in(0,1)$, conditioned on the percolation being *nice* (the root edge
joins a white and a black vertex). $\mathcal H^\circ_a$ is the hull of the white cluster of the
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
| Proposition 3.2, corrected | [`proposition_3_2`](PercolationLooptrees/Statements/Section3.lean#L30) | under $Q_a$, $\mathsf{Tree}(T)$ is a two-type Galton–Watson tree: $Q_a(\mathsf{Tree}(T)=t)=(r_c(2a+\gamma)/2)^{\lvert t\rvert}\,\mathrm{GW}_{\mu^\circ_a,\mu^\bullet}(t)$ for $\lvert t\rvert\ge2$ |
| Proposition 4.2, corrected | [`proposition_4_2_conditioned`](PercolationLooptrees/Statements/Section4.lean#L292) | law of $(\mathcal H^\circ_a,\sharp\partial\mathcal H^\bullet_a)$ given nice, with the factor $1/P_a(\text{nice})=2/(\sqrt3\,a(1-a))$ |
| Lemma 4.3, vertex-metric form | [`lemma_4_3`](PercolationLooptrees/Statements/Lemma4_3.lean#L36) | $\mathsf{Scoop}(T)$ and $\overline{\mathsf{Loop}}(\mathcal G(\mathsf{Tree}(T)))$ have the same vertex set up to a distance-preserving bijection |
| Proposition 6.3, corrected | [`proposition_6_3`](PercolationLooptrees/Statements/Section6.lean#L108) | asymptotics of $\mathrm{GW}_\rho(\lvert\tau\rvert=n)$ and of additive functionals for $\rho_k\sim Ck^{-1-\alpha}$, $\alpha\in(1,2)$ |

The other nine numbered results (Propositions 3.4, 3.6, 4.1, 5.1; Lemmas 3.5, 6.1, 6.2, 6.5,
6.6; Theorem 6.4; Corollary 6.7) and Definition 3.1 are in the
[correspondence record](FORMALIZATION_REPORT.md#result-correspondence). Sections 1–5 are numbered
identically in arXiv v3 and in the published version; the appendix of arXiv v3 is Section 6 of
the published version, whose numbers the Lean names follow:

| Published | arXiv v3 | Lean |
| --- | --- | --- |
| Lemma 6.1 | Lemma A.1 | [`lemma_6_1`](PercolationLooptrees/Statements/Section6.lean#L37) |
| Lemma 6.2 | Lemma A.2 | [`lemma_6_2`](PercolationLooptrees/Statements/Section6.lean#L42) |
| Proposition 6.3 | Proposition A.3 | [`proposition_6_3`](PercolationLooptrees/Statements/Section6.lean#L108) |
| Theorem 6.4 | Theorem A.4 | [`theorem_6_4`](PercolationLooptrees/Statements/Section6.lean#L51) |
| Lemma 6.5 | Lemma A.5 | [`lemma_6_5`](PercolationLooptrees/Statements/Section6.lean#L66) |
| Lemma 6.6 | Lemma A.6 | [`lemma_6_6`](PercolationLooptrees/Statements/Section6.lean#L88) |
| Corollary 6.7 | Corollary A.7 | [`corollary_6_7`](PercolationLooptrees/Statements/Section6.lean#L133) |

**Corrections.** Eight statements are false as printed and are proved in corrected form; in
every case the exponents are unchanged:

| Result | Printed | Proved | Reason |
| --- | --- | --- | --- |
| Theorem 1.1 | $\frac{3}{2\lvert\Gamma(-2/3)\rvert^3}$ | $\frac{4\cdot3^{1/6}}{\Gamma(-2/3)^2}$ | inherits the errors of Proposition 4.2 and Corollary 6.7 |
| Theorem 1.2 (ii) | $3^{1/3}\cdot\mathcal L_{3/2}$ | $3^{-1/3}\cdot\mathcal L_{3/2}$ | the norming constant in eq. (invprinc) is $(c\lvert\Gamma(-\alpha)\rvert)^{1/\alpha}$, not $(c\lvert\Gamma(-\alpha)\rvert)^{-1/\alpha}$ |
| Proposition 3.2 | $\lvert t\rvert\ge1$ | $\lvert t\rvert\ge2$ | for the one-vertex tree the left side is $0$ and the right side $ar_c$ |
| Proposition 4.2 | law given nice | joint law with nice; conditioned law divided by $\frac{\sqrt3}{2}a(1-a)$ | the proof computes $P_a(\text{nice},\cdot)$ |
| Proposition 5.1 | constant $192\sqrt3$ | $(r_c\frac{2-\sqrt3}{4}-r_c^2)^{-1}$ (joint law), $(a(1-a)r_c^2(Z_2-1))^{-1}$ (given nice) | $(192\sqrt3)^{-1}=r_c^2Z_2$ sums over triangulations of the 2-gon, not of the sphere |
| Lemma 6.6 | $F(z)=z+c(z-1)^\alpha+o(\cdot)$, $c\in\mathbb R$ | $c>0$ and $(1-z)^\alpha$ | false for $c=0$ (binomial$(2,\frac12)$); $(z-1)^\alpha$ is not real for $z<1$ |
| Proposition 6.3 (ii), (iii) | $\kappa CD^sM$, $\kappa CD^{s-1}M/\lvert\Gamma(-1/\alpha)\rvert$ | $\kappa CD^{s+1}M\lvert\Gamma(-1/\alpha)\rvert$, $\kappa CD^sM$ | a factor $1/p_1(0)$ is missing and the change of variables gives $D^{s+1}$ |
| Corollary 6.7 (2nd estimate) | $\frac{3^{1/6}}{\Gamma(-2/3)^2\sqrt{2\pi}}$ | $\frac{3^{-1/6}}{\sqrt{2\pi}\,\lvert\Gamma(-2/3)\rvert}$ | inherits the error of Proposition 6.3 (iii) |

Theorems 1.2 (i), (iii) and 1.3 hold as printed. Lemma 4.3 states equality of multigraphs; what
is proved is the identification the proof of Theorem 1.2 uses (a distance-preserving bijection of
vertex sets, hence equal Gromov–Hausdorff classes, and an isomorphism of the underlying simple
graphs); **equality of the multigraphs (edge multiplicities) is not formalized**. The remarks are
not formalized. See the report's [Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper)
for minor misprints and the full list of encodings.

## Where to start

- [PercolationLooptreesChallenge.lean](PercolationLooptreesChallenge.lean) and its modules
  [PercolationLooptreesChallenge/](PercolationLooptreesChallenge): nine compared statements
  (Theorems 1.1, 1.2 (i)–(iii), 1.3, Proposition 4.2 in conditioned form, existence and
  uniqueness of the UIPT, existence of Bernoulli percolation) with every definition they reach,
  importing only Mathlib. The statements are at the end of
  [Percolation.lean](PercolationLooptreesChallenge/Percolation.lean#L556). Its `sorry`s are
  deliberate holes, filled by [PercolationLooptreesSolution.lean](PercolationLooptreesSolution.lean).
- [Statements/](PercolationLooptrees/Statements): every numbered result, by section
  (`Section1.lean`, `Section3.lean`, `Section3Trees.lean`, `Section4.lean`, `Lemma4_3.lean`,
  `Section6.lean`), each with its docstring and, where applicable, its correction.
- [Defs/](PercolationLooptrees/Defs): local maps and the local topology (`LocalMaps.lean`), site
  percolation, hulls and necklaces (`Percolation.lean`), the UIPT and Boltzmann laws (`UIPT.lean`),
  $Q_a$ and Section 3 (`Exposure.lean`), scaling limits and $C_a$ (`ScalingLimits.lean`), the
  appendix (`Appendix.lean`).
- [Proofs/](PercolationLooptrees/Proofs): one module per statement, and shared developments in
  `Proofs/Shared/` (the peeling construction of the UIPT, hulls and interfaces, enumeration).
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

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
from the clone. The output folder (a relative path is taken from the current directory) must lie
outside the checkout and be new or empty. The script builds the two libraries named in
[comparator.json](comparator.json), exports both with the toolchain's `leanexport`, checks that the
selected declarations match and use only the permitted axioms, replays the Solution in
`leanchecker` and NanoDa, and writes logs and `result.json` there. It runs without the Linux
sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the build above, elaborates the
Challenge and checks the axioms of the declarations that state the numbered results; it does not
run Comparator. To browse the code, open the cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, a
coauthor of the paper: Claude Code with Claude Opus 5.5 as coordinator, and workers from several
model families that wrote and audited proofs: Claude (Opus 5.5, Sonnet 5.5), Kimi K3.1 Pro
through Open Math OS, and OpenAI models through Codex; GPT-6.2 Astra and Gemini 4 Carbon
reviewed the statements, blind and separately. The author reviewed and approved the statements,
including every corrected one, before they were fixed; every proof was then checked against them
and re-audited by an independent reviewer. The errors in the paper were found by an audit of the
paper by GPT-6.2 Astra and checked by a second model, numerically where possible. The Lean kernel
checks the proofs; no human line-by-line review of the proofs is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/percolation-looptrees/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
