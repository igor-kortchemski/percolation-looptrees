module

public import PercolationLooptrees.Proofs.Shared.LocalSpace

/-!
# Helpers for `PercolationLooptrees.IsBernoulliPercolation.unique`
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace PercolationLooptrees

/-- Uniqueness of the Bernoulli colouring law on the local space. -/
theorem IsBernoulliPercolation.unique_aux {a : ℝ} {μ : Measure (LocalMap Unit)}
    [IsFiniteMeasure μ] {ν ν' : Measure (LocalMap Colour)}
    (hν : IsBernoulliPercolation a μ ν) (hν' : IsBernoulliPercolation a μ ν') : ν = ν' := by
  let _ : Countable Colour := Countable.of_equiv Bool ⟨
    fun b => cond b Colour.white Colour.black,
    fun c => match c with | .white => true | .black => false,
    by intro b; cases b <;> rfl,
    by intro c; cases c <;> rfl⟩
  let _ : IsFiniteMeasure ν := ⟨by rw [hν.measure_univ]; exact measure_lt_top μ Set.univ⟩
  apply LocalMap.measure_ext_of_ball
  intro r b
  rw [hν r b, hν' r b]

end PercolationLooptrees
