module

public import PercolationLooptrees.Proofs.Shared.RealizationBasics

/-!
# Realization by the dart map of a raw boundary map

The canonical local map of a finite raw map is realized by that map.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees.Proofs.DartMapOfRawMapIsRealization

open PercolationLooptrees

/-- A raw boundary map realizes its canonical local map. -/
theorem main {α : Type} {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → α) :
    (DartMap.ofRawMap R κ).IsRealization (DartMap.ofRawMap R κ).toLocal := by
  exact DartMap.isRealization_toLocal (DartMap.ofRawMap_isWellFormed R κ)
    (Proofs.DartMap.exists_isIsoTo_ball_ofRawMap R κ)

end PercolationLooptrees.Proofs.DartMapOfRawMapIsRealization
