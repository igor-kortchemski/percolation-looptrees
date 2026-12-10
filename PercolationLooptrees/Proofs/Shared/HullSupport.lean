module

public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.IsBernoulliPercolationAeIsTriangulationLimit
public import PercolationLooptrees.Proofs.Proposition41
public import PercolationLooptrees.Proofs.Shared.InterfaceCount
public import PercolationLooptrees.Proofs.Shared.TriangulationLimit

/-!
# Support and white-black symmetry of finite hulls

On a percolated UIPT, a finite white hull is represented by a hull map whenever the
finite-hull classification is available. At the critical parameter, colour flip followed by
reversal exchanges the events that the white and black hulls are infinite at a fixed perimeter.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory
open scoped ENNReal

namespace PercolationLooptrees.Proofs.HullSupport

open PercolationLooptrees

/-- A finite white hull has a hull-map representative, and both interface perimeters are finite. -/
theorem hshape_of {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {μ : Measure (LocalMap Unit)}
    {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hI2W : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.whiteHull.darts.Finite → ∃ b : BallType Colour,
        X.whiteHullColoured.IsIsoTo b ∧ X.IsWhiteHull b.shape ∧
          IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.whitePerimeter ∧
          b.IsHullShaped .white b.shape.perimeter) :
    ∀ᵐ M ∂ν, M.IsNice → M.IsWhiteHullFinite → ∃ h, IsHullMap h ∧ M.IsWhiteHull h ∧
      M.whitePerimeter = (h.perimeter : ℕ∞) ∧ M.blackPerimeter ≠ ⊤ := by
  filter_upwards [Proofs.IsBernoulliPercolationAeIsTriangulationLimit.main ha0 ha1 hμ hν] with M hM
  intro hnice hfin
  let X : DartMap ℕ Colour := M.realize
  have hX : X.IsRealization M := M.realize_isRealization_of (hR1 M)
  have hcol : X.IsColTri := hM.isColTri_of_isRealization hX
  have hnX : X.IsNice := hnice
  have hfinX : X.whiteHull.darts.Finite := hfin
  obtain ⟨b, _hbiso, hbwhite, hbhull, hbper, _hbshape⟩ := hI2W hcol hnX hfinX
  refine ⟨b.shape, hbhull, hbwhite, hbper.symm, ?_⟩
  exact (DartMap.perimeters_ne_top hcol hnX (Or.inl hfinX)).2

/-- At criticality, flip-and-reverse identifies the two infinite-hull events at fixed perimeter. -/
theorem hsym_of {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation (1 / 2) μ ν)
    (hR1U : ∀ M : LocalMap Unit, ∃ X : DartMap ℕ Unit, X.IsRealization M)
    (hR1C : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hmeasN : MeasurableSet {M : LocalMap Colour | M.IsNice})
    (hmeasW : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n})
    (hmeasB : ∀ n : ℕ∞, MeasurableSet {M : LocalMap Colour | M.blackPerimeter = n})
    (hmeasWF : MeasurableSet {M : LocalMap Colour | M.IsWhiteHullFinite})
    (hmeasBF : MeasurableSet {M : LocalMap Colour | M.IsBlackHullFinite}) (n : ℕ) :
    ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ ¬ M.IsWhiteHullFinite} =
      ν {M | M.IsNice ∧ M.blackPerimeter = (n : ℕ∞) ∧ ¬ M.IsBlackHullFinite} := by
  have _hmeasW := hmeasW
  have _hmeasWF := hmeasWF
  have hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y := fun hX hY =>
    Proofs.DartMapIsRealizationIsIsomorphic.main hX hY
  have hν' : IsBernoulliPercolation (1 - 1 / 2) μ ν := by
    have heq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [heq]
    exact hν
  have hmap : ν.map LocalMap.flipReverse = ν :=
    Proofs.Proposition41.map_flipReverse_of (by norm_num) (by norm_num) hμ hν hν' hR1U hR1C hR2
  have hfr : Measurable LocalMap.flipReverse := by
    rw [show LocalMap.flipReverse = LocalMap.reverse ∘ LocalMap.flip by
      funext M
      exact LocalMap.flipReverse_eq_of hR1C hR2 M]
    exact (Proofs.ReversalColour.measurable_reverse_colour hR1C).comp LocalMap.measurable_flip
  let A : Set (LocalMap Colour) := {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
    ¬ M.IsWhiteHullFinite}
  let B : Set (LocalMap Colour) := {M | M.IsNice ∧ M.blackPerimeter = (n : ℕ∞) ∧
    ¬ M.IsBlackHullFinite}
  have hBmeas : MeasurableSet B :=
    hmeasN.inter ((hmeasB (n : ℕ∞)).inter hmeasBF.compl)
  have hpre : LocalMap.flipReverse ⁻¹' B = A := by
    ext M
    constructor
    · intro hM
      have hn' : M.flipReverse.IsNice := hM.1
      have hback := LocalMap.flipReverse_hulls_of hR1C hR2 (M := M.flipReverse) hn'
      have hn : M.IsNice := by
        have hn'' := hback.1
        rwa [LocalMap.flipReverse_flipReverse_of hR1C hR2 M] at hn''
      have hD := LocalMap.flipReverse_hulls_of hR1C hR2 hn
      refine ⟨hn, ?_, ?_⟩
      · calc
          M.whitePerimeter = M.flipReverse.blackPerimeter := hD.2.2.2.2.1.symm
          _ = (n : ℕ∞) := hM.2.1
      · intro hfin
        exact hM.2.2 (hD.2.2.2.2.2.2.mpr hfin)
    · intro hM
      have hD := LocalMap.flipReverse_hulls_of hR1C hR2 hM.1
      refine ⟨hD.1, ?_, ?_⟩
      · calc
          M.flipReverse.blackPerimeter = M.whitePerimeter := hD.2.2.2.2.1
          _ = (n : ℕ∞) := hM.2.1
      · intro hfin
        exact hM.2.2 (hD.2.2.2.2.2.2.mp hfin)
  change ν A = ν B
  calc
    ν A = ν (LocalMap.flipReverse ⁻¹' B) := by rw [hpre]
    _ = (ν.map LocalMap.flipReverse) B := (Measure.map_apply hfr hBmeas).symm
    _ = ν B := by rw [hmap]

end PercolationLooptrees.Proofs.HullSupport
