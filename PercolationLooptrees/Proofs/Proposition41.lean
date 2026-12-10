module

public import PercolationLooptrees.Proofs.IsUIPTReverseInvariant
public import PercolationLooptrees.Proofs.MeasurableHulls
public import PercolationLooptrees.Proofs.MeasurableSetIsNice
public import Mathlib.Probability.ConditionalProbability

/-!
# Proposition 4.1: white-black symmetry after flipping and reversing
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.Proposition41

open PercolationLooptrees

private lemma flipReverse_eq_comp
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y) :
    LocalMap.flipReverse = LocalMap.reverse ∘ LocalMap.flip := by
  funext M
  exact LocalMap.flipReverse_eq_of hR1 hR2 M

private lemma measurable_flipReverse
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y) : Measurable LocalMap.flipReverse := by
  rw [flipReverse_eq_comp hR1 hR2]
  exact (ReversalColour.measurable_reverse_colour hR1).comp LocalMap.measurable_flip

private lemma nice_flipReverse_iff
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y) (M : LocalMap Colour) :
    M.flipReverse.IsNice ↔ M.IsNice := by
  constructor
  · intro hn
    have hn' := (LocalMap.flipReverse_hulls_of hR1 hR2 (M := M.flipReverse) hn).1
    rw [LocalMap.flipReverse_flipReverse_of hR1 hR2 M] at hn'
    exact hn'
  · intro hn
    exact (LocalMap.flipReverse_hulls_of hR1 hR2 hn).1

/-- Colour flip followed by root reversal changes the Bernoulli parameter from `a` to `1 - a`. -/
theorem map_flipReverse_of {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} {ν ν' : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (hν' : IsBernoulliPercolation (1 - a) μ ν')
    (hR1U : ∀ M : LocalMap Unit, ∃ X : DartMap ℕ Unit, X.IsRealization M)
    (hR1C : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y) : ν.map LocalMap.flipReverse = ν' := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hμrev : ∀ S : Set (LocalMap Unit), MeasurableSet S →
      μ (LocalMap.reverse ⁻¹' S) = μ S := by
    intro S hS
    exact IsUIPTReverseInvariant.reverse_invariant_of_realizations hμ hR1U S hS
  have hrev : ν'.map LocalMap.reverse = ν' :=
    IsBernoulliPercolation.map_reverse_of (by linarith) (by linarith) hν' hR1U hR1C hμrev
  calc
    ν.map LocalMap.flipReverse = (ν.map LocalMap.flip).map LocalMap.reverse := by
      rw [Measure.map_map (ReversalColour.measurable_reverse_colour hR1C)
        LocalMap.measurable_flip, flipReverse_eq_comp hR1C hR2]
    _ = ν'.map LocalMap.reverse := by rw [IsBernoulliPercolation.map_flip_eq hν hν']
    _ = ν' := hrev

/-- Proposition 4.1, as an equality of the conditioned joint hull laws. -/
theorem of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν ν' : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (hν' : IsBernoulliPercolation (1 - a) μ ν')
    (hR1U : ∀ M : LocalMap Unit, ∃ X : DartMap ℕ Unit, X.IsRealization M)
    (hR1C : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y)
    (hnice : MeasurableSet {M : LocalMap Colour | M.IsNice})
    (hhulls : Measurable fun M : LocalMap Colour => (M.whiteHull, M.blackHull))
    (S : Set (LocalMap Unit × LocalMap Unit)) (hS : MeasurableSet S) :
    ProbabilityTheory.cond ν {M | M.IsNice}
        ((fun M : LocalMap Colour => (M.whiteHull, M.blackHull)) ⁻¹' S) =
      ProbabilityTheory.cond ν' {M | M.IsNice}
        ((fun M : LocalMap Colour => (M.blackHull, M.whiteHull)) ⁻¹' S) := by
  let N : Set (LocalMap Colour) := {M | M.IsNice}
  let F : LocalMap Colour → LocalMap Unit × LocalMap Unit :=
    fun M => (M.whiteHull, M.blackHull)
  let G : LocalMap Colour → LocalMap Unit × LocalMap Unit :=
    fun M => (M.blackHull, M.whiteHull)
  have hmap : ν.map LocalMap.flipReverse = ν' :=
    map_flipReverse_of ha0.le ha1.le hμ hν hν' hR1U hR1C hR2
  have hfr : Measurable LocalMap.flipReverse := measurable_flipReverse hR1C hR2
  have hG : Measurable G := by
    exact measurable_swap.comp hhulls
  have hNB : MeasurableSet (N ∩ G ⁻¹' S) := hnice.inter (hG hS)
  have hpreN : LocalMap.flipReverse ⁻¹' N = N := by
    ext M
    exact nice_flipReverse_iff hR1C hR2 M
  have hpre : LocalMap.flipReverse ⁻¹' (N ∩ G ⁻¹' S) = N ∩ F ⁻¹' S := by
    ext M
    constructor
    · intro hM
      have hMN : M.flipReverse.IsNice := hM.1
      have hn : M.IsNice := (nice_flipReverse_iff hR1C hR2 M).mp hMN
      have hD := LocalMap.flipReverse_hulls_of hR1C hR2 hn
      refine ⟨hn, ?_⟩
      change (M.whiteHull, M.blackHull) ∈ S
      have hGS : (M.flipReverse.blackHull, M.flipReverse.whiteHull) ∈ S := hM.2
      rw [hD.2.2.1, hD.2.1] at hGS
      exact hGS
    · intro hM
      have hn : M.IsNice := hM.1
      have hD := LocalMap.flipReverse_hulls_of hR1C hR2 hn
      refine ⟨hD.1, ?_⟩
      change (M.flipReverse.blackHull, M.flipReverse.whiteHull) ∈ S
      rw [hD.2.2.1, hD.2.1]
      exact hM.2
  have hnum : ν (N ∩ F ⁻¹' S) = ν' (N ∩ G ⁻¹' S) := by
    calc
      ν (N ∩ F ⁻¹' S) = ν (LocalMap.flipReverse ⁻¹' (N ∩ G ⁻¹' S)) := by rw [hpre]
      _ = (ν.map LocalMap.flipReverse) (N ∩ G ⁻¹' S) :=
        (Measure.map_apply hfr hNB).symm
      _ = ν' (N ∩ G ⁻¹' S) := by rw [hmap]
  have hden : ν N = ν' N := by
    calc
      ν N = ν (LocalMap.flipReverse ⁻¹' N) := by rw [hpreN]
      _ = (ν.map LocalMap.flipReverse) N := (Measure.map_apply hfr hnice).symm
      _ = ν' N := by rw [hmap]
  change ProbabilityTheory.cond ν N (F ⁻¹' S) = ProbabilityTheory.cond ν' N (G ⁻¹' S)
  rw [ProbabilityTheory.cond_apply hnice, ProbabilityTheory.cond_apply hnice, hnum, hden]

/-- Proposition 4.1 with the canonical realizations and their measurable hull data. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ : Measure (LocalMap Unit)}
    {ν ν' : Measure (LocalMap Colour)} (hμ : IsUIPT μ) (hν : IsBernoulliPercolation a μ ν)
    (hν' : IsBernoulliPercolation (1 - a) μ ν') (S : Set (LocalMap Unit × LocalMap Unit))
    (hS : MeasurableSet S) :
    ProbabilityTheory.cond ν {M | M.IsNice}
        ((fun M : LocalMap Colour => (M.whiteHull, M.blackHull)) ⁻¹' S) =
      ProbabilityTheory.cond ν' {M | M.IsNice}
        ((fun M : LocalMap Colour => (M.blackHull, M.whiteHull)) ⁻¹' S) := by
  exact of ha0 ha1 hμ hν hν'
    (fun M => ⟨M.canonicalRealization, M.canonicalRealization_isRealization⟩)
    (fun M => ⟨M.canonicalRealization, M.canonicalRealization_isRealization⟩)
    (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY)
    MeasurableSetIsNice.main MeasurableHulls.main S hS

end PercolationLooptrees.Proofs.Proposition41
