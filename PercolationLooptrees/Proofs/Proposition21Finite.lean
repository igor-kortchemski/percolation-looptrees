module

public import PercolationLooptrees.Proofs.Shared.NecklaceDecompose

@[expose] public section

open scoped ENat

namespace PercolationLooptrees.Proofs.Proposition21Finite

open NecklaceDecompose NecklaceGlue

/-- The finite necklace bijection and vertex additivity in Proposition 2.1. -/
theorem main (n m : ℕ) (hnm : 0 < n + m) :
    Set.BijOn
      (fun b : BallType Colour => (b.whiteHullColoured, b.blackHullColoured, b.necklaceWord))
      {b | b.IsColouredTriangulation ∧ b.IsNice ∧ b.whitePerimeter = (n : ℕ∞) ∧
        b.blackPerimeter = (m : ℕ∞)}
      {p | p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧ p.2.2 ∈ necklaceWords n m} ∧
    ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice → b.whitePerimeter = (n : ℕ∞) →
      b.blackPerimeter = (m : ℕ∞) →
      b.shape.totalVertexCount =
        b.whiteHullColoured.shape.totalVertexCount + b.blackHullColoured.shape.totalVertexCount := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro b hb
    exact admissible hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  · intro b hb c hc he
    have hg := congrArg (fun p : BallType Colour × BallType Colour × List Colour =>
      glueNecklace p.1 p.2.1 p.2.2) he
    exact (glueNecklace_hulls hnm hb.1 hb.2.1 hb.2.2.1 hb.2.2.2).symm.trans
      (hg.trans (glueNecklace_hulls hnm hc.1 hc.2.1 hc.2.2.1 hc.2.2.2))
  · rintro ⟨w₁, w₂, w⟩ ⟨h₁, h₂, hw⟩
    obtain ⟨ht, hn, he, hp, hq, -⟩ := glueNecklace_spec hnm h₁ h₂ hw
    obtain ⟨hW, hB⟩ := hulls_glueNecklace hnm h₁ h₂ hw
    exact ⟨glueNecklace w₁ w₂ w, ⟨ht, hn, hp, hq⟩, Prod.ext hW (Prod.ext hB he)⟩
  · intro b hb hn _ _
    exact BallType.totalVertexCount_eq_hulls
      DartMap.whiteHull_isHullShaped DartMap.blackHull_isHullShaped hb hn

end PercolationLooptrees.Proofs.Proposition21Finite
