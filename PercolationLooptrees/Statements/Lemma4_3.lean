module

public import PercolationLooptrees.Defs.Exposure
public import BGW.RandomMaps.ScoopLaw
public import PercolationLooptrees.Proofs.Lemma4_3

/-!
# Lemma 4.3: the scooped-out triangulation is a contracted looptree (vertex-metric form)

`Scoop(T)` is the boundary of `T` with the simple-boundary components scooped out; its vertices are
the exterior vertices of `T` (`RawBoundaryMap.ExteriorVertex`), and its graph distance is that of
the library's simple graph `scoopGraph` (edge multiplicities do not change graph distances).
`\overline{Loop}(τ)` is `Loop(τ)` with each vertex identified with its last child: the library's
`ContractedLoopPoint τ` with its graph metric, and `contractedGraph τ` as a simple graph. `𝒢` is
the Janson–Stefánsson bijection `jsBijection`, and `Tree(T)` is `RawBoundaryMap.scoopTree`.

The paper states that the multigraphs `\overline{Loop}(𝒢(Tree(T)))` and `Scoop(T)` are equal. This
file states what the paper uses (the identification of metric spaces in the proof of Theorem 1.2):
a bijection of the vertex sets preserving graph distances (`lemma_4_3`), hence equal
Gromov–Hausdorff classes (`lemma_4_3_ghSpace`), and, as a supporting statement, the isomorphism of
the simple graphs (`lemma_4_3_simpleGraph`). Equality of the multigraphs (edge multiplicities,
including doubled exterior edges and loops) is not formalized.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees

namespace PercolationLooptrees

/-- **Lemma 4.3** (vertex-metric form). Let `T` be a finite triangulation with boundary. There is a
bijection between the vertices of `Scoop(T)` and those of `\overline{Loop}(𝒢(Tree(T)))` that
preserves graph distances. -/
theorem lemma_4_3 {m : ℕ} (R : RawBoundaryMap m) (hR : R.IsTriangulation) :
    ∃ e : R.ExteriorVertex ≃ ContractedLoopPoint (jsBijection R.scoopTree),
      ∀ x y : R.ExteriorVertex, dist (e x) (e y) = (R.scoopGraph.dist x y : ℝ) := by
  have _hR := hR
  exact Proofs.Lemma4_3.main R

/-- **Lemma 4.3**, Gromov–Hausdorff form: `Scoop(T)` and `\overline{Loop}(𝒢(Tree(T)))`, with their
graph metrics, are isometric, so they have the same Gromov–Hausdorff class. -/
theorem lemma_4_3_ghSpace {m : ℕ} (R : RawBoundaryMap m) (hR : R.IsTriangulation) :
    rawScoopGH R = contractedGH (jsBijection R.scoopTree) := by
  have _hR := hR
  exact Proofs.Lemma4_3.ghSpace R

/-- **Lemma 4.3**, simple-graph form (supporting statement): the simple graphs underlying
`Scoop(T)` and `\overline{Loop}(𝒢(Tree(T)))` are isomorphic. -/
theorem lemma_4_3_simpleGraph {m : ℕ} (R : RawBoundaryMap m) (hR : R.IsTriangulation) :
    Nonempty (R.scoopGraph ≃g contractedGraph (jsBijection R.scoopTree)) := by
  have _hR := hR
  exact Proofs.Lemma4_3.simpleGraph R

end PercolationLooptrees
