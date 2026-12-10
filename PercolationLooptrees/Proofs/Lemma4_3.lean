module

public import PercolationLooptrees.Defs.Exposure
public import BGW.RandomMaps.ScoopLaw

/-!
# Proof of Lemma 4.3 (vertex-metric form)

The library proves the identification for every raw boundary map: the simple-graph isomorphism
`RawBoundaryMap.scoopGraphIsoContracted`, its distance preservation
`RawBoundaryMap.dist_scoopGraphIsoContracted`, and the Gromov–Hausdorff form `scoopLaw_jsCollapse`.
`jsBijection` is `jsCollapseEquiv`, whose forward map is `jsCollapseEven`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees

namespace PercolationLooptrees.Proofs.Lemma4_3

theorem main {m : ℕ} (R : RawBoundaryMap m) :
    ∃ e : R.ExteriorVertex ≃ ContractedLoopPoint (jsBijection R.scoopTree),
      ∀ x y : R.ExteriorVertex, dist (e x) (e y) = (R.scoopGraph.dist x y : ℝ) :=
  ⟨R.scoopGraphIsoContracted.toEquiv, R.dist_scoopGraphIsoContracted⟩

theorem ghSpace {m : ℕ} (R : RawBoundaryMap m) :
    rawScoopGH R = contractedGH (jsBijection R.scoopTree) :=
  scoopLaw_jsCollapse R

theorem simpleGraph {m : ℕ} (R : RawBoundaryMap m) :
    Nonempty (R.scoopGraph ≃g contractedGraph (jsBijection R.scoopTree)) :=
  ⟨R.scoopGraphIsoContracted⟩

end PercolationLooptrees.Proofs.Lemma4_3
