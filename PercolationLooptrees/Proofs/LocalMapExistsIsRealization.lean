module

public import PercolationLooptrees.Proofs.Shared.Realization

namespace PercolationLooptrees.Proofs.LocalMapExistsIsRealization

/-- A nonempty decoration type suffices to realize a local map on the natural numbers. -/
public theorem main {α : Type} [Nonempty α] (M : LocalMap α) :
    ∃ X : DartMap ℕ α, X.IsRealization M := by
  let : Inhabited α := Classical.inhabited_of_nonempty (inferInstance : Nonempty α)
  exact ⟨M.canonicalRealization, M.canonicalRealization_isRealization⟩

end PercolationLooptrees.Proofs.LocalMapExistsIsRealization
