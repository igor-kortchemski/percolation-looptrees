module

public import PercolationLooptrees.Proofs.Shared.HullWeights
public import PercolationLooptrees.Proofs.Shared.LibraryBridge
public import PercolationLooptrees.Proofs.Shared.DartMapIso
public import PercolationLooptrees.Proofs.Shared.HullSupport
public import PercolationLooptrees.Proofs.Shared.LocalMeasurability
public import PercolationLooptrees.Proofs.Shared.RealizationMeasurable
public import PercolationLooptrees.Proofs.Proposition42
public import PercolationLooptrees.Proofs.Proposition42Zero
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization
public import PercolationLooptrees.Defs.ScalingLimits
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# The perimeter-conditioned white-hull law

This module combines the positive- and zero-black-perimeter cases of Proposition 4.2.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology Asymptotics
open scoped ENNReal BigOperators BGW.RandomMaps.ExposureDiscrete Classical

namespace PercolationLooptrees.Proofs.WhiteHullLawGivenPerimeterEq

private lemma isWhiteHullFinite_of_isWhiteHull {M : LocalMap Colour}
    {h : ExposureBoundaryMap} (hh : M.IsWhiteHull h) : M.IsWhiteHullFinite := by
  cases h with
  | none =>
      change M.realize.whiteHull.darts.Finite
      rw [hh.2]
      exact Set.finite_empty
  | some T =>
      rcases hh with ⟨g, _, hrange, _, _⟩
      change M.realize.whiteHull.darts.Finite
      rw [← hrange]
      exact Set.finite_range g

private lemma isWhiteHull_unique {M : LocalMap Colour} {h h' : ExposureBoundaryMap}
    (hh : M.IsWhiteHull h) (hh' : M.IsWhiteHull h') : h = h' := by
  have heq := DartMap.isIsoTo_unique hh hh'
  exact congrArg BallType.shape heq

private lemma Q_singleton (a : ℝ) (T : ExposureBoundaryMap) :
    Q a {T} = exposureWeight a T := by
  classical
  rw [Q, Measure.sum_apply _ MeasurableSet.of_discrete]
  rw [tsum_eq_single T (fun U hU => by simp [Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, hU])]
  simp [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]

private lemma Q_apply_eq_tsum (a : ℝ) (S : Set ExposureBoundaryMap) :
    Q a S = ∑' T : ExposureBoundaryMap, if T ∈ S then exposureWeight a T else 0 := by
  classical
  rw [Q, Measure.sum_apply _ MeasurableSet.of_discrete]
  apply tsum_congr
  intro T
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  by_cases hT : T ∈ S
  · rw [ite_eq_left hT, Set.indicator_of_mem hT]
    simp
  · rw [ite_eq_right hT, Set.indicator_of_notMem hT]
    simp

private lemma Qhull_eq_Q_singleton {a : ℝ} {h : ExposureBoundaryMap} (hn : h ≠ none) :
    Qhull a {h} = Q a {h} := by
  classical
  simp [Qhull, hn]

private lemma none_ne_of_perimeter_pos {n : ℕ} (hn : 1 ≤ n)
    {h : ExposureBoundaryMap} (hh : h.perimeter = n) : h ≠ none := by
  intro hnone
  subst h
  rw [LibraryBridge.perimeter_none] at hh
  omega

private lemma Q_sum_valid (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑' h : ExposureBoundaryMap, if IsHullMap h ∧ h.perimeter = n then Q a {h} else 0) =
      Q a {T | T.perimeter = n} := by
  calc
    _ = ∑' T : ExposureBoundaryMap,
        if IsHullMap T ∧ T.perimeter = n then exposureWeight a T else 0 := by
      apply tsum_congr
      intro T
      split_ifs with hT
      · rw [Q_singleton]
      · rfl
    _ = _ := by
      rw [Q_apply_eq_tsum]
      apply tsum_congr
      intro T
      by_cases hp : T.perimeter = n
      · by_cases hh : IsHullMap T
        · have hnT : T ≠ none := none_ne_of_perimeter_pos hn hp
          have htri : IsTriangulationWithBoundary T := hh.resolve_left hnT
          simp [hh, hp, exposureWeight, htri]
        · have htri : ¬ IsTriangulationWithBoundary T := fun htri => hh (Or.inr htri)
          simp [hh, hp, exposureWeight, htri]
      · simp [hp]

private lemma law_singleton {ν : Measure (LocalMap Colour)} (n : ℕ)
    (h : ExposureBoundaryMap) :
    whiteHullLawGivenPerimeter ν n {h} =
      ProbabilityTheory.cond ν
        {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ M.IsWhiteHullFinite}
        {M | M.IsWhiteHull h} := by
  classical
  rw [whiteHullLawGivenPerimeter, Measure.sum_apply _ MeasurableSet.of_discrete]
  rw [tsum_eq_single h (fun h' hh' => by
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [Ne.symm hh'])]
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp

/-- The perimeter-conditioned law from Proposition 4.2. -/
theorem of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {ν : Measure (LocalMap Colour)} {n : ℕ} (hn : 1 ≤ n)
    (hcore : ∀ h : ExposureBoundaryMap, IsHullMap h → ∀ m : ℕ, 1 ≤ m →
      ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
        ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
          ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m * Ka (1 - a) m) * Qhull a {h})
    (hzero : ∀ h : ExposureBoundaryMap,
      ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = 0} = 0)
    (hshape : ∀ᵐ M ∂ν, M.IsNice → M.IsWhiteHullFinite → ∃ h, IsHullMap h ∧ M.IsWhiteHull h ∧
      M.whitePerimeter = (h.perimeter : ℕ∞) ∧ M.blackPerimeter ≠ ⊤)
    (hmeasC : MeasurableSet {M : LocalMap Colour |
      M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ M.IsWhiteHullFinite})
    (hmeasH : ∀ h, MeasurableSet {M : LocalMap Colour | M.IsWhiteHull h})
    (hmeasB : ∀ m : ℕ∞, MeasurableSet {M : LocalMap Colour | M.blackPerimeter = m}) :
    whiteHullLawGivenPerimeter ν n = ProbabilityTheory.cond (Q a) {T | T.perimeter = n} := by
  let C : Set (LocalMap Colour) :=
    {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ M.IsWhiteHullFinite}
  let H : ExposureBoundaryMap → Set (LocalMap Colour) := fun h => {M | M.IsWhiteHull h}
  let B : ℕ∞ → Set (LocalMap Colour) := fun m => {M | M.blackPerimeter = m}
  let U : ExposureBoundaryMap → ℕ∞ → Set (LocalMap Colour) := fun h m => C ∩ H h ∩ B m
  let R : ℕ → ℝ := fun m => if 1 ≤ m then
    72 * Real.sqrt (6 * Real.pi) * 12 ^ n * ((n + m).choose n : ℝ) * 12 ^ m * Ka (1 - a) m
    else 0
  let S : ℝ := ∑' m, R m
  let D : ℝ≥0∞ := ENNReal.ofReal S * Q a {T | T.perimeter = n}
  have hC : MeasurableSet C := hmeasC
  have hH (h) : MeasurableSet (H h) := hmeasH h
  have hB (m) : MeasurableSet (B m) := hmeasB m
  have hnonneg (m) : 0 ≤ R m := by
    dsimp only [R]
    split_ifs
    · have hKa := HullWeights.Ka_nonneg (b := 1 - a) (by linarith) (by linarith) m
      exact mul_nonneg (by positivity) hKa
    · exact le_rfl
  have hR : Summable R := by
    let v : ℕ → ℝ := fun m => 72 * Real.sqrt (6 * Real.pi) * 12 ^ n *
      (((n + m).choose n : ℝ) * 12 ^ m * Ka (1 - a) m)
    have hv : Summable v :=
      (HullWeights.summable_choose_mul_Ka (by linarith) (by linarith) n).mul_left _
    have hi := hv.indicator {m : ℕ | 1 ≤ m}
    convert hi using 1
    ext m
    dsimp only [R, v, Set.indicator]
    by_cases hm : 1 ≤ m <;> simp [hm, mul_assoc]
  have hS : 0 < S := by
    dsimp only [S]
    apply hR.tsum_pos hnonneg 1
    dsimp only [R]
    rw [ite_eq_left (by omega)]
    have hKa := HullWeights.Ka_pos (b := 1 - a) (by linarith) (by linarith) (m := 1) (by omega)
    have hchoose : 0 < ((n + 1).choose n : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    exact mul_pos (by positivity) hKa
  have hQ0 : Q a {T | T.perimeter = n} ≠ 0 := HullWeights.Q_perimeter_pos ha0 ha1 hn
  have hQtop : Q a {T | T.perimeter = n} ≠ ⊤ := HullWeights.Q_perimeter_ne_top ha0 ha1 n
  have hS0 : ENNReal.ofReal S ≠ 0 := (ENNReal.ofReal_pos.mpr hS).ne'
  have hD0 : D ≠ 0 := mul_ne_zero hS0 hQ0
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop
  have hdata : ∀ᵐ M ∂ν, ∀ h : ExposureBoundaryMap,
      M.IsNice → M.IsWhiteHullFinite → M.IsWhiteHull h →
        IsHullMap h ∧ M.whitePerimeter = (h.perimeter : ℕ∞) ∧ M.blackPerimeter ≠ ⊤ := by
    filter_upwards [hshape] with M hM
    intro h hnice hfin hh
    obtain ⟨h', hh', hM', hp, hb⟩ := hM hnice hfin
    have heq : h' = h := isWhiteHull_unique hM' hh
    subst h'
    exact ⟨hh', hp, hb⟩
  have hvalid (h : ExposureBoundaryMap) (hh : IsHullMap h) (hp : h.perimeter = n) (m : ℕ∞) :
      ν (U h m) = if m = 0 then 0 else ENNReal.ofReal (R m.toNat) * Qhull a {h} := by
    have hinter : ν (U h m) =
        ν {M | M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = m} := by
      apply measure_congr
      filter_upwards [hdata] with M hM
      apply propext
      simp only [U, C, H, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hM'
        exact ⟨hM'.1.1.1, hM'.1.2, hM'.2⟩
      · rintro ⟨hnice, hhM, hb⟩
        have hfin := isWhiteHullFinite_of_isWhiteHull hhM
        obtain ⟨_, hpM, _⟩ := hM h hnice hfin hhM
        exact ⟨⟨⟨hnice, hpM.trans (by exact_mod_cast hp), hfin⟩, hhM⟩, hb⟩
    rw [hinter]
    by_cases htop : m = ⊤
    · subst m
      have hnull : ν {M : LocalMap Colour | M.IsNice ∧ M.IsWhiteHull h ∧
          M.blackPerimeter = ⊤} = 0 := by
        rw [← measure_empty (μ := ν)]
        apply measure_congr
        filter_upwards [hdata] with M hM
        apply propext
        constructor
        · rintro ⟨hnice, hhM, hb⟩
          have hfin := isWhiteHullFinite_of_isWhiteHull hhM
          obtain ⟨_, _, hb'⟩ := hM h hnice hfin hhM
          exact hb' hb
        · intro hM
          exact hM.elim
      rw [hnull]
      simp [R]
    by_cases hm : m = 0
    · subst m
      simpa only [ENat.natCast_zero, ↓reduceIte] using hzero h
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hk]
      by_cases hk0 : k = 0
      · subst k
        simpa only [ENat.natCast_zero, ↓reduceIte] using hzero h
      · have hk1 : 1 ≤ k := by omega
        rw [hcore h hh k hk1]
        simp only [ENat.toNat_natCast]
        have hRk : R k = 72 * Real.sqrt (6 * Real.pi) * 12 ^ h.perimeter *
            ((h.perimeter + k).choose h.perimeter : ℝ) * 12 ^ k * Ka (1 - a) k := by
          dsimp only [R]
          rw [ite_eq_left hk1, hp]
        rw [hRk]
        have hk0' : (k : ℕ∞) ≠ 0 := by exact_mod_cast hk0
        rw [ite_eq_right hk0']
  have hper (h : ExposureBoundaryMap) (hh : IsHullMap h) (hp : h.perimeter = n) :
      ν (C ∩ H h) = ENNReal.ofReal S * Qhull a {h} := by
    have hUnion : ν (C ∩ H h) = ν (⋃ m : ℕ, U h (m : ℕ∞)) := by
      apply measure_congr
      filter_upwards [hdata] with M hM
      apply propext
      simp only [U, C, H, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hM'
        have hnice : M.IsNice := hM'.1.1
        have hperM : M.whitePerimeter = (n : ℕ∞) := hM'.1.2.1
        have hfin : M.IsWhiteHullFinite := hM'.1.2.2
        have hhM : M.IsWhiteHull h := hM'.2
        obtain ⟨_, _, hb⟩ := hM h hnice hfin hhM
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hb
        refine Set.mem_iUnion.mpr ⟨m, ?_⟩
        exact ⟨⟨⟨hnice, hperM, hfin⟩, hhM⟩, hm.symm⟩
      · intro hM
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hM
        exact hm.1
    rw [hUnion, measure_iUnion]
    · calc
        _ = ∑' m : ℕ, ENNReal.ofReal (R m) * Qhull a {h} := by
          apply tsum_congr
          intro m
          by_cases hm : m = 0
          · rw [hvalid h hh hp (m : ℕ∞)]
            have hcast : (m : ℕ∞) = 0 := by exact_mod_cast hm
            rw [ite_eq_left hcast]
            subst m
            simp [R]
          · have hcast : (m : ℕ∞) ≠ 0 := by exact_mod_cast hm
            rw [hvalid h hh hp (m : ℕ∞), ite_eq_right hcast]
            simp only [ENat.toNat_natCast]
        _ = (∑' m : ℕ, ENNReal.ofReal (R m)) * Qhull a {h} := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal S * Qhull a {h} := by
          rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hR]
    · intro i j hij
      simp only [Function.onFun, Set.disjoint_left]
      intro M hMi hMj
      apply hij
      exact_mod_cast hMi.2.symm.trans hMj.2
    · intro m
      exact (hC.inter (hH h)).inter (hB (m : ℕ∞))
  have htotal : ν C = D := by
    have hUnion : ν C = ν (⋃ h : ExposureBoundaryMap, C ∩ H h) := by
      apply measure_congr
      filter_upwards [hshape] with M hM
      apply propext
      simp only [C, H, Set.mem_ofPred_eq]
      constructor
      · intro hM'
        have hnice : M.IsNice := hM'.1
        have hpM : M.whitePerimeter = (n : ℕ∞) := hM'.2.1
        have hfin : M.IsWhiteHullFinite := hM'.2.2
        obtain ⟨h, hh, hhM, hp, _⟩ := hM hnice hfin
        refine Set.mem_iUnion.mpr ⟨h, ?_⟩
        exact ⟨⟨hnice, hpM, hfin⟩, hhM⟩
      · intro hM
        obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hM
        exact hh.1
    rw [hUnion, measure_iUnion]
    · calc
        _ = ∑' h : ExposureBoundaryMap,
            if IsHullMap h ∧ h.perimeter = n then ENNReal.ofReal S * Q a {h} else 0 := by
          apply tsum_congr
          intro h
          by_cases hp : IsHullMap h ∧ h.perimeter = n
          · rw [hper h hp.1 hp.2, Qhull_eq_Q_singleton (none_ne_of_perimeter_pos hn hp.2), ite_eq_left hp]
          · rw [ite_eq_right hp]
            have hnull : ν (C ∩ H h) = 0 := by
              rw [← measure_empty (μ := ν)]
              apply measure_congr
              filter_upwards [hdata] with M hM
              apply propext
              simp only [C, H, Set.mem_empty_iff_false]
              constructor
              · rintro ⟨⟨hnice, hperM, hfin⟩, hhM⟩
                obtain ⟨hh', hp', _⟩ := hM h hnice hfin hhM
                exact (hp ⟨hh', by exact_mod_cast hp'.symm.trans hperM⟩).elim
              · intro hM
                exact hM.elim
            rw [hnull]
        _ = (∑' h : ExposureBoundaryMap,
            if IsHullMap h ∧ h.perimeter = n then ENNReal.ofReal S * Q a {h} else 0) := rfl
        _ = ENNReal.ofReal S * (∑' h : ExposureBoundaryMap,
            if IsHullMap h ∧ h.perimeter = n then Q a {h} else 0) := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro h
          split_ifs <;> simp
        _ = D := by rw [Q_sum_valid a hn]
    · intro h h' hne
      simp only [Function.onFun, Set.disjoint_left]
      intro M hM hM'
      exact hne (isWhiteHull_unique hM.2 hM'.2)
    · intro h
      exact hC.inter (hH h)
  apply Measure.ext_of_singleton
  intro h
  rw [law_singleton n h]
  by_cases hp : IsHullMap h ∧ h.perimeter = n
  · have hneq : h ≠ none := none_ne_of_perimeter_pos hn hp.2
    rw [ProbabilityTheory.cond_apply hmeasC]
    change (ν C)⁻¹ * ν (C ∩ H h) = _
    rw [hper h hp.1 hp.2, htotal, Qhull_eq_Q_singleton hneq]
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      show {T : ExposureBoundaryMap | T.perimeter = n} ∩ {h} = {h} by
        rw [Set.inter_eq_right]
        exact Set.singleton_subset_iff.mpr hp.2]
    have hcancel : ENNReal.ofReal S * Q a {h} =
        D * ((Q a {T | T.perimeter = n})⁻¹ * Q a {h}) := by
      dsimp only [D]
      calc
        _ = ENNReal.ofReal S *
            ((Q a {T | T.perimeter = n} * (Q a {T | T.perimeter = n})⁻¹) * Q a {h}) := by
          rw [ENNReal.mul_inv_cancel hQ0 hQtop]
          simp
        _ = _ := by ring
    rw [hcancel, ← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul]
  · have hnull : ν (C ∩ H h) = 0 := by
      rw [← measure_empty (μ := ν)]
      apply measure_congr
      filter_upwards [hdata] with M hM
      apply propext
      simp only [C, H, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨⟨hnice, hperM, hfin⟩, hhM⟩
        obtain ⟨hh', hp', _⟩ := hM h hnice hfin hhM
        exact (hp ⟨hh', by exact_mod_cast hp'.symm.trans hperM⟩).elim
      · intro hM
        exact hM.elim
    rw [ProbabilityTheory.cond_apply hmeasC]
    change (ν C)⁻¹ * ν (C ∩ H h) = _
    rw [hnull, mul_zero]
    by_cases hph : h.perimeter = n
    · have hneq : h ≠ none := none_ne_of_perimeter_pos hn hph
      have htri : ¬ IsTriangulationWithBoundary h := fun htri => hp ⟨Or.inr htri, hph⟩
      rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        show {T : ExposureBoundaryMap | T.perimeter = n} ∩ {h} = {h} by
          rw [Set.inter_eq_right]
          exact Set.singleton_subset_iff.mpr hph,
        Q_singleton, exposureWeight, ite_eq_right htri, mul_zero]
    · rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        show {T : ExposureBoundaryMap | T.perimeter = n} ∩ {h} = ∅ by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro T hT
          rcases hT with ⟨hper, rfl⟩
          exact hph hper,
        measure_empty, mul_zero]

/-- The perimeter-conditioned white-hull law. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) {n : ℕ} (hn : 1 ≤ n) :
    whiteHullLawGivenPerimeter ν n = ProbabilityTheory.cond (Q a) {T | T.perimeter = n} := by
  apply of ha0 ha1 hn
    (fun h hh m hm => Proposition42.core ha0 ha1 hμ hν h hh m hm)
    (fun h => Proposition42Zero.main ha0 ha1 hμ hν h)
    (HullSupport.hshape_of ha0.le ha1.le hμ hν
      (fun M => Proofs.LocalMapExistsIsRealization.main M)
      (fun hX hn hfin => DartMap.whiteHull_isHullShaped hX hn hfin))
  · apply MeasurableSet.inter
    · exact LocalMeasurability.measurableSet_isNice_of
        LocalMap.measurable_canonicalRealization
        (fun M => M.canonicalRealization_isRealization)
        (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY)
    · apply MeasurableSet.inter
      · exact LocalMeasurability.measurableSet_whitePerimeter_eq_of
          LocalMap.measurable_canonicalRealization
          (fun M => M.canonicalRealization_isRealization)
          (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY) (n : ℕ∞)
      · exact LocalMeasurability.measurableSet_isWhiteHullFinite_of
          LocalMap.measurable_canonicalRealization
          (fun M => M.canonicalRealization_isRealization)
          (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY)
  · intro h
    exact LocalMeasurability.measurableSet_isWhiteHull_of
      LocalMap.measurable_canonicalRealization
      (fun M => M.canonicalRealization_isRealization)
      (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY) h
  · intro m
    exact LocalMeasurability.measurableSet_blackPerimeter_eq_of
      LocalMap.measurable_canonicalRealization
      (fun M => M.canonicalRealization_isRealization)
      (fun hX hY => DartMapIsRealizationIsIsomorphic.main hX hY) m

end PercolationLooptrees.Proofs.WhiteHullLawGivenPerimeterEq
