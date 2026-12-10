module

public import PercolationLooptrees.Proofs.LocalMapHullDataOfIsRealization
public import PercolationLooptrees.Proofs.Shared.Measurability

/-!
# Measurability of local hull data via a measurable realization

If a measurable choice of realizations is available, uniqueness up to isomorphism identifies every
local hull notion with the corresponding dart-map notion at the chosen realization.  The desired
measurability statements therefore reduce to their dart-map counterparts.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees.Proofs.LocalMeasurability

open PercolationLooptrees

private theorem realize_isRealization {α : Type} [Inhabited α]
    {G : LocalMap α → DartMap ℕ α} (hGR : ∀ M, (G M).IsRealization M) (M : LocalMap α) :
    M.realize.IsRealization M := by
  exact Classical.epsilon_spec (p := fun X : DartMap ℕ α => X.IsRealization M) ⟨G M, hGR M⟩

private theorem isomorphic_realize {α : Type} [Inhabited α]
    {G : LocalMap α → DartMap ℕ α} (hGR : ∀ M, (G M).IsRealization M)
    (hR2 : ∀ {M : LocalMap α} {X Y : DartMap ℕ α}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y) (M : LocalMap α) :
    (G M).IsIsomorphic M.realize :=
  hR2 (hGR M) (realize_isRealization hGR M)

private theorem measurableSet_dart_isWhiteHull (h : ExposureBoundaryMap) :
    MeasurableSet {X : DartMap ℕ Colour | X.IsWhiteHull h} := by
  change MeasurableSet ((fun X : DartMap ℕ Colour => X.whiteHull) ⁻¹'
    {Y : DartMap ℕ Unit | Y.IsIsoTo (ballOf h)})
  exact DartMap.measurable_whiteHull (DartMap.measurableSet_isIsoTo (ballOf h))

section ColourRealization

variable {F : LocalMap Colour → DartMap ℕ Colour} (hF : Measurable F)
  (hFR : ∀ M, (F M).IsRealization M)
  (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
    Y.IsRealization M → X.IsIsomorphic Y)

include hFR hR2

private theorem transport (M : LocalMap Colour) :
    (M.IsNice ↔ (F M).IsNice) ∧ M.whitePerimeter = (F M).whitePerimeter ∧
      M.blackPerimeter = (F M).blackPerimeter ∧
      M.whiteHull = (F M).whiteHull.toLocal ∧ M.blackHull = (F M).blackHull.toLocal ∧
      M.whiteHullColoured = (F M).whiteHullColoured.toLocal ∧
      M.blackHullColoured = (F M).blackHullColoured.toLocal ∧
      (M.IsWhiteHullFinite ↔ (F M).whiteHull.darts.Finite) ∧
      (M.IsBlackHullFinite ↔ (F M).blackHull.darts.Finite) ∧
      (∀ h, M.IsWhiteHull h ↔ (F M).IsWhiteHull h) ∧
      (∀ h, M.IsBlackHull h ↔ (F M).IsBlackHull h) ∧
      M.necklaceWord = (F M).necklaceWord ∧ M.flipReverse = (F M).flip.reverse.toLocal :=
  LocalMapHullDataOfIsRealization.of_isIsomorphic (hFR M).1
    (isomorphic_realize hFR hR2 M)

include hF

/-- Niceness is measurable on local maps. -/
theorem measurableSet_isNice_of : MeasurableSet {M : LocalMap Colour | M.IsNice} := by
  have hset : {M : LocalMap Colour | M.IsNice} = F ⁻¹' {X : DartMap ℕ Colour | X.IsNice} := by
    ext M
    rcases transport hFR hR2 M with ⟨hNice, _, _, _, _, _, _, _, _, _, _, _, _⟩
    exact hNice
  rw [hset]
  exact hF DartMap.measurableSet_isNice

/-- The event that the white hull is a fixed exposure boundary map is measurable. -/
theorem measurableSet_isWhiteHull_of (h : ExposureBoundaryMap) :
    MeasurableSet {M : LocalMap Colour | M.IsWhiteHull h} := by
  have hset : {M : LocalMap Colour | M.IsWhiteHull h} =
      F ⁻¹' {X : DartMap ℕ Colour | X.IsWhiteHull h} := by
    ext M
    rcases transport hFR hR2 M with ⟨_, _, _, _, _, _, _, _, _, hWhite, _, _, _⟩
    exact hWhite h
  rw [hset]
  exact hF (measurableSet_dart_isWhiteHull h)

/-- The white perimeter has measurable level sets. -/
theorem measurableSet_whitePerimeter_eq_of (n : ℕ∞) :
    MeasurableSet {M : LocalMap Colour | M.whitePerimeter = n} := by
  have hset : {M : LocalMap Colour | M.whitePerimeter = n} =
      F ⁻¹' {X : DartMap ℕ Colour | X.whitePerimeter = n} := by
    ext M
    rcases transport hFR hR2 M with ⟨_, hWhite, _, _, _, _, _, _, _, _, _, _, _⟩
    change M.whitePerimeter = n ↔ (F M).whitePerimeter = n
    rw [hWhite]
  rw [hset]
  exact hF (DartMap.measurableSet_whitePerimeter_eq n)

/-- The black perimeter has measurable level sets. -/
theorem measurableSet_blackPerimeter_eq_of (n : ℕ∞) :
    MeasurableSet {M : LocalMap Colour | M.blackPerimeter = n} := by
  have hset : {M : LocalMap Colour | M.blackPerimeter = n} =
      F ⁻¹' {X : DartMap ℕ Colour | X.blackPerimeter = n} := by
    ext M
    rcases transport hFR hR2 M with ⟨_, _, hBlack, _, _, _, _, _, _, _, _, _, _⟩
    change M.blackPerimeter = n ↔ (F M).blackPerimeter = n
    rw [hBlack]
  rw [hset]
  exact hF (DartMap.measurableSet_blackPerimeter_eq n)

/-- The combined nice white-hull black-perimeter event is measurable. -/
theorem measurableSet_hullEvent_of (h : ExposureBoundaryMap) (m : ℕ∞) :
    MeasurableSet {M : LocalMap Colour | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = m} :=
  (measurableSet_isNice_of hF hFR hR2).inter
    ((measurableSet_isWhiteHull_of hF hFR hR2 h).inter
      (measurableSet_blackPerimeter_eq_of hF hFR hR2 m))

/-- Finiteness of the white hull is a measurable event. -/
theorem measurableSet_isWhiteHullFinite_of :
    MeasurableSet {M : LocalMap Colour | M.IsWhiteHullFinite} := by
  have hset : {M : LocalMap Colour | M.IsWhiteHullFinite} =
      F ⁻¹' {X : DartMap ℕ Colour | X.whiteHull.darts.Finite} := by
    ext M
    rcases transport hFR hR2 M with ⟨_, _, _, _, _, _, _, hFinite, _, _, _, _, _⟩
    exact hFinite
  rw [hset]
  exact hF DartMap.measurableSet_whiteHull_finite

/-- Finiteness of the black hull is a measurable event. -/
theorem measurableSet_isBlackHullFinite_of :
    MeasurableSet {M : LocalMap Colour | M.IsBlackHullFinite} := by
  have hset : {M : LocalMap Colour | M.IsBlackHullFinite} =
      F ⁻¹' {X : DartMap ℕ Colour | X.blackHull.darts.Finite} := by
    ext M
    rcases transport hFR hR2 M with ⟨_, _, _, _, _, _, _, _, hFinite, _, _, _, _⟩
    exact hFinite
  rw [hset]
  exact hF DartMap.measurableSet_blackHull_finite

/-- The uncoloured white and black hulls form a measurable pair. -/
theorem measurable_hulls_of : Measurable fun M : LocalMap Colour => (M.whiteHull, M.blackHull) := by
  have hfun : (fun M : LocalMap Colour => (M.whiteHull, M.blackHull)) =
      (fun M => ((F M).whiteHull.toLocal, (F M).blackHull.toLocal)) := by
    funext M
    rcases transport hFR hR2 M with ⟨_, _, _, hWhite, hBlack, _, _, _, _, _, _, _, _⟩
    rw [hWhite, hBlack]
  rw [hfun]
  exact (DartMap.measurable_toLocal.comp (DartMap.measurable_whiteHull.comp hF)).prodMk
    (DartMap.measurable_toLocal.comp (DartMap.measurable_blackHull.comp hF))

/-- Colour flip followed by root reversal is measurable on local maps. -/
theorem measurable_flipReverse_of : Measurable LocalMap.flipReverse := by
  have hfun : (LocalMap.flipReverse : LocalMap Colour → LocalMap Colour) =
      fun M => (F M).flip.reverse.toLocal := by
    funext M
    rcases transport hFR hR2 M with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFlipReverse⟩
    exact hFlipReverse
  rw [hfun]
  exact DartMap.measurable_toLocal.comp
    (DartMap.measurable_reverse.comp (DartMap.measurable_flip.comp hF))

end ColourRealization

/-- Root reversal is measurable for any countable decoration type with a measurable choice of
realizations unique up to isomorphism. -/
theorem measurable_reverse_of {α : Type} [Inhabited α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {G : LocalMap α → DartMap ℕ α} (hG : Measurable G)
    (hGR : ∀ M, (G M).IsRealization M)
    (hR2' : ∀ {M : LocalMap α} {X Y : DartMap ℕ α}, X.IsRealization M → Y.IsRealization M →
      X.IsIsomorphic Y) :
    Measurable (LocalMap.reverse : LocalMap α → LocalMap α) := by
  have hfun : (LocalMap.reverse : LocalMap α → LocalMap α) =
      fun M => (G M).reverse.toLocal := by
    funext M
    change M.realize.reverse.toLocal = (G M).reverse.toLocal
    exact ((isomorphic_realize hGR hR2' M).reverse (hGR M).1.isClosed).toLocal_eq
      (hGR M).1.reverse.isClosed |>.symm
  rw [hfun]
  exact DartMap.measurable_toLocal.comp (DartMap.measurable_reverse.comp hG)

end PercolationLooptrees.Proofs.LocalMeasurability
