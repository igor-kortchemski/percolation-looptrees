module

public import PercolationLooptrees.Proofs.Shared.GlueInfinite
public import PercolationLooptrees.Proofs.Shared.HullDetermine
public import PercolationLooptrees.Proofs.Shared.HullRealization
public import PercolationLooptrees.Proofs.Shared.SphereCompletion

/-!
# Proposition 2.1

The two hulls and the necklace determine the original local map, and gluing
the hulls along the necklace realizes every admissible triple.
-/

public section

open scoped ENat

namespace PercolationLooptrees.Proofs.Proposition21

/-- Surjectivity of the hull and necklace decomposition. -/
theorem surjOn_of
    (hFS7 : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.root ≠ none → ∀ r : ℕ,
      ∃ b : BallType Colour, b.IsColouredTriangulation ∧ b.truncate r = (X.ball r).classify)
    (hH2 : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.whiteHullColoured.IsRealization X.whiteHullColoured.toLocal ∧
        X.blackHullColoured.IsRealization X.blackHullColoured.toLocal)
    (n m : ℕ) (hnm : 0 < n + m) :
    Set.SurjOn (fun M : LocalMap Colour => (M.whiteHullColoured, M.blackHullColoured, M.necklaceWord))
      {M | M.IsTriangulationLimit ∧ M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
        M.blackPerimeter = (m : ℕ∞)}
      {p | p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧ p.2.2 ∈ necklaceWords n m} := by
  rintro ⟨H, K, w⟩ ⟨hH, hK, hw⟩
  obtain ⟨M, hM, hn, hW, hB, h₁, h₂, h₃⟩ := GlueInfinite.exists_glue hFS7 hH2 hnm hH hK hw
  exact ⟨M, ⟨hM, hn, hW, hB⟩, Prod.ext h₁ (Prod.ext h₂ h₃)⟩

/-- Proposition 2.1, for local maps with finite root interface. -/
theorem main (n m : ℕ) (hnm : 0 < n + m) :
    Set.BijOn
      (fun M : LocalMap Colour => (M.whiteHullColoured, M.blackHullColoured, M.necklaceWord))
      {M | M.IsTriangulationLimit ∧ M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
        M.blackPerimeter = (m : ℕ∞)}
      {p | p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧ p.2.2 ∈ necklaceWords n m} :=
  let hulls := fun {D : Type} {X : DartMap D Colour} (hX : X.IsColTri) (hn : X.IsNice) =>
    And.intro (X.whiteHullColoured_isRealization hX hn) (X.blackHullColoured_isRealization hX hn)
  ⟨HullRealization.mapsTo n m, HullDetermine.injOn_of hulls n m,
    surjOn_of DartMap.exists_sphere_completion hulls n m hnm⟩

end PercolationLooptrees.Proofs.Proposition21
