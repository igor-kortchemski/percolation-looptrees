module

public import PercolationLooptrees.Proofs.IsBernoulliPercolationAeIsTriangulationLimit
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization
public import PercolationLooptrees.Proofs.Shared.HullPartition
public import PercolationLooptrees.Proofs.Shared.OneEnded
public import PercolationLooptrees.Proofs.Shared.ReversalColour
public import PercolationLooptrees.Proofs.Shared.TriangulationLimit
public import PercolationLooptrees.Proofs.Shared.UiptOneEnded
public import PercolationLooptrees.Proofs.Shared.Closure
public import PercolationLooptrees.Proofs.Shared.ClosureFinite
public import PercolationLooptrees.Proofs.Shared.PeelingKill
public import PercolationLooptrees.Proofs.Shared.PeelingInterface
public import PercolationLooptrees.Proofs.Shared.InterfaceLocality

/-!
# The hull dichotomy from one-endedness and interface closure

On the almost-sure event that the coloured map is a triangulation limit, one finite interface
perimeter makes the root interface periodic and both perimeters finite.  If the map is also
infinite and one-ended, the hull partition and interface count imply that exactly one hull is
finite.  The one-endedness input `hend` is proved in `Shared/UiptOneEnded.lean` (`UiptOneEnded.hend`);
`hdich_of` and `main_of` keep it, and the closure input of `main_of`, as hypotheses; `hclosure` and `main`
discharge both.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Filter MeasureTheory
open scoped ENNReal

namespace PercolationLooptrees.Proofs.UiptHullDichotomy

open PercolationLooptrees

/-- The finite-interface hull dichotomy, assuming almost-sure infiniteness and one-endedness. -/
theorem hdich_of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    (hend : ∀ᵐ M ∂ν, M.realize.darts.Infinite ∧ M.realize.IsOneEnded) :
    ∀ᵐ M ∂ν, M.IsNice → M.whitePerimeter ≠ ⊤ ∨ M.blackPerimeter ≠ ⊤ →
      M.whitePerimeter ≠ ⊤ ∧ M.blackPerimeter ≠ ⊤ ∧ Xor M.IsWhiteHullFinite M.IsBlackHullFinite := by
  filter_upwards [
    Proofs.IsBernoulliPercolationAeIsTriangulationLimit.main ha0.le ha1.le hμ hν,
    hend] with M hM hendM
  intro hnice hper
  let X : DartMap ℕ Colour := M.realize
  have hX : X.IsRealization M :=
    M.realize_isRealization_of (Proofs.LocalMapExistsIsRealization.main M)
  have hcol : X.IsColTri := hM.isColTri_of_isRealization hX
  have hnX : X.IsNice := hnice
  have hnX0 := hnX
  obtain ⟨ρ, hρ, -⟩ := hnX0
  have hperX : X.whitePerimeter ≠ ⊤ ∨ X.blackPerimeter ≠ ⊤ := hper
  have hfin : X.whiteHull.darts.Finite ∨ X.blackHull.darts.Finite ∨
      X.whitePerimeter ≠ ⊤ ∨ X.blackPerimeter ≠ ⊤ := Or.inr (Or.inr hperX)
  have hperiod : 0 < Function.minimalPeriod X.interfaceNext ρ :=
    DartMap.interface_periodic hcol hnX hρ hfin
  have hperimeters : X.whitePerimeter ≠ ⊤ ∧ X.blackPerimeter ≠ ⊤ :=
    DartMap.perimeters_ne_top hcol hnX hfin
  refine ⟨hperimeters.1, hperimeters.2, ?_⟩
  exact DartMap.xor_hull_finite hcol hnX hρ hperiod
    (DartMap.darts_subset_hullDarts_union hcol hnX hρ hperiod)
    (DartMap.hullDarts_disjoint hcol hnX hρ hperiod) hendM.1 hendM.2

/-- The full hull dichotomy, assuming one-endedness and almost-sure interface closure. -/
theorem main_of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    (hend : ∀ᵐ M ∂ν, M.realize.darts.Infinite ∧ M.realize.IsOneEnded)
    (hclosure : ∀ᵐ M ∂ν, M.IsNice → M.whitePerimeter ≠ ⊤ ∨ M.blackPerimeter ≠ ⊤) :
    ∀ᵐ M ∂ν, M.IsNice →
      M.whitePerimeter ≠ ⊤ ∧ M.blackPerimeter ≠ ⊤ ∧ Xor M.IsWhiteHullFinite M.IsBlackHullFinite := by
  filter_upwards [hdich_of ha0 ha1 hμ hν hend, hclosure] with M hdich hclosed
  intro hnice
  exact hdich hnice (hclosed hnice)


/-- **Closure** (CL): almost surely, if the root edge is nice then one of the two hull perimeters is finite.
Interface-following peeling: the arcs are killed a.s. (`Peeling.tendsto_aliveMass`), the start mass is
`P(nice)` (`Peeling.startMass_eq`), killed histories confine the interface in finite maps
(`Closure.percolate_ge`), and that event is decided by a ball (`InterfaceLocality`). -/
theorem hclosure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν) :
    ∀ᵐ M ∂ν, M.IsNice → M.whitePerimeter ≠ ⊤ ∨ M.blackPerimeter ≠ ⊤ :=
  Closure.hclosure_of Peeling.arcStructure ha0 ha1
    (Peeling.tendsto_aliveMass ha0 ha1 Peeling.arcStructure)
    (fun _ hn => Peeling.startMass_eq ha0.le ha1.le Peeling.arcStructure hn)
    InterfaceLocality.interfaceEvent_determined_by_ball
    (fun n F hF => Closure.percolate_ge ha0.le ha1.le n F hF) hμ hν

/-- **The hull dichotomy.** -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν) :
    ∀ᵐ M ∂ν, M.IsNice →
      M.whitePerimeter ≠ ⊤ ∧ M.blackPerimeter ≠ ⊤ ∧ Xor M.IsWhiteHullFinite M.IsBlackHullFinite :=
  main_of ha0 ha1 hμ hν (UiptOneEnded.hend ha0.le ha1.le hμ hν) (hclosure ha0 ha1 hμ hν)

end PercolationLooptrees.Proofs.UiptHullDichotomy
