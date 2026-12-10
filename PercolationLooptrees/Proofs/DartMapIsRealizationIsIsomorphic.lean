module

public import PercolationLooptrees.Proofs.Shared.Rigidity

/-!
# Uniqueness of realizations on the natural numbers
-/

public section

namespace PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic

theorem main {α : Type} {M : LocalMap α} {X Y : DartMap ℕ α}
    (hX : X.IsRealization M) (hY : Y.IsRealization M) : X.IsIsomorphic Y :=
  hX.isIsomorphic_of hY

end PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
