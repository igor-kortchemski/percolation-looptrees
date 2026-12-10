module

public import PercolationLooptrees.Proofs.Shared.RealizationBasics

/-!
# Transport of local-map hull data along an isomorphism

An isomorphism to the canonical realization transports all hull data.  Consequently the statement
`PercolationLooptrees.LocalMap.hullData_of_isRealization` (R3) follows by applying this helper to the isomorphism between two realizations.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees.Proofs.LocalMapHullDataOfIsRealization

open PercolationLooptrees

/-- All local-map hull data agree with those of an isomorphic well-formed dart map. -/
theorem of_isIsomorphic {M : LocalMap Colour} {D : Type}
    {X : DartMap D Colour} (hX : X.IsWellFormed) (h : X.IsIsomorphic M.realize) :
    (M.IsNice ↔ X.IsNice) ∧ M.whitePerimeter = X.whitePerimeter ∧
      M.blackPerimeter = X.blackPerimeter ∧
      M.whiteHull = X.whiteHull.toLocal ∧ M.blackHull = X.blackHull.toLocal ∧
      M.whiteHullColoured = X.whiteHullColoured.toLocal ∧
      M.blackHullColoured = X.blackHullColoured.toLocal ∧
      (M.IsWhiteHullFinite ↔ X.whiteHull.darts.Finite) ∧
      (M.IsBlackHullFinite ↔ X.blackHull.darts.Finite) ∧
      (∀ h, M.IsWhiteHull h ↔ X.IsWhiteHull h) ∧ (∀ h, M.IsBlackHull h ↔ X.IsBlackHull h) ∧
      M.necklaceWord = X.necklaceWord ∧ M.flipReverse = X.flip.reverse.toLocal := by
  have hwc : X.whiteHull.IsClosed := by
    obtain ⟨a, b, c, d⟩ := hX.whiteHull_closed
    exact ⟨a, b, c, d⟩
  have hbc : X.blackHull.IsClosed := by
    obtain ⟨a, b, c, d⟩ := hX.blackHull_closed
    exact ⟨a, b, c, d⟩
  have hwcc : X.whiteHullColoured.IsClosed := by
    obtain ⟨a, b, c, d⟩ := hX.whiteHullColoured_closed
    exact ⟨a, b, c, d⟩
  have hbcc : X.blackHullColoured.IsClosed := by
    obtain ⟨a, b, c, d⟩ := hX.blackHullColoured_closed
    exact ⟨a, b, c, d⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h.isNice_iff hX).symm
  · exact (h.whitePerimeter_eq hX).symm
  · exact (h.blackPerimeter_eq hX).symm
  · exact ((h.whiteHull hX).toLocal_eq hwc).symm
  · exact ((h.blackHull hX).toLocal_eq hbc).symm
  · exact ((h.whiteHullColoured hX).toLocal_eq hwcc).symm
  · exact ((h.blackHullColoured hX).toLocal_eq hbcc).symm
  · exact (h.whiteHull_finite_iff hX).symm
  · exact (h.blackHull_finite_iff hX).symm
  · intro t
    exact (h.isWhiteHull_iff hX t).symm
  · intro t
    exact (h.isBlackHull_iff hX t).symm
  · exact (h.necklaceWord_eq hX).symm
  · exact (((h.flip).reverse hX.flip.isClosed).toLocal_eq hX.flip.isClosed.reverse).symm

end PercolationLooptrees.Proofs.LocalMapHullDataOfIsRealization
