module

public import PercolationLooptrees.Proofs.Shared.RootLoop
public import PercolationLooptrees.Proofs.Shared.Cap
public import PercolationLooptrees.Proofs.Shared.Enumeration
public import PercolationLooptrees.Proofs.Shared.ColouredCylinders
public import PercolationLooptrees.Proofs.DartMapOfRawMapIsRealization
public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Tactic.Ring

/-!
# The probability of a nice percolation on the UIPT
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete Classical

namespace PercolationLooptrees.Proofs.UiptProbIsNice

private lemma truncate_one_isNice_iff (b : BallType Colour) :
    (b.truncate 1).IsNice ↔ b.IsNice := by
  rcases b with ⟨T, κ⟩
  cases T with
  | none => rfl
  | some M =>
      rcases M with ⟨m, M⟩
      let X := DartMap.ofRawMap (chosenRaw M) κ
      have hW : X.IsWellFormed := DartMap.ofRawMap_isWellFormed (chosenRaw M) κ
      have hb : ∀ r, ∃ c, (X.ball r).IsIsoTo c :=
        Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw M) κ
      have hR : X.IsRealization X.toLocal :=
        Proofs.DartMapOfRawMapIsRealization.main (chosenRaw M) κ
      have hn := hR.isNice_iff
      rw [DartMap.toLocal_ball hW hb 1] at hn
      exact hn.symm

private lemma local_isNice_iff_ball_one (hR1 : ∀ M : LocalMap Colour,
    ∃ X : DartMap ℕ Colour, X.IsRealization M) (M : LocalMap Colour) :
    M.IsNice ↔ (M.ball 1).IsNice := by
  obtain ⟨X, hX⟩ := hR1 M
  have hreal : M.realize.IsRealization M := Classical.epsilon_spec (hR1 M)
  have hiso : X.IsIsomorphic M.realize :=
    Proofs.DartMapIsRealizationIsIsomorphic.main hX hreal
  change M.realize.IsNice ↔ (M.ball 1).IsNice
  rw [← hiso.isNice_iff hX.1, hX.isNice_iff]

private lemma uniformTriangulation_singleton {N : ℕ} {T : ExposureBoundaryMap}
    (hfin : (sphereTriangulations N).Finite) (hT : T ∈ sphereTriangulations N) :
    uniformTriangulation N {T} = (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformTriangulation, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    Measure.count_apply MeasurableSet.of_discrete]
  have hinter : sphereTriangulations N ∩ {T} = {T} := by
    rw [Set.inter_eq_right]
    exact Set.singleton_subset_iff.mpr hT
  rw [hinter, Measure.count_singleton, mul_one]
  congr 2
  let _ : Finite (sphereTriangulations N) := hfin
  exact congrArg (fun x : ℕ∞ => (x : ℝ≥0∞))
    (ENat.card_eq_coe_natCard (sphereTriangulations N))

private lemma uniformTriangulation_singleton_eq_zero {N : ℕ} {T : ExposureBoundaryMap}
    (hT : T ∉ sphereTriangulations N) : uniformTriangulation N {T} = 0 := by
  classical
  rw [uniformTriangulation, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
  have hempty : sphereTriangulations N ∩ {T} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro U hU
    rcases hU with ⟨hUs, rfl⟩
    exact hT hUs
  rw [hempty]
  simp

private lemma percolate_uniform_isNice {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite) (N : ℕ) :
    percolate a (uniformTriangulation N) {b | b.IsNice} =
      (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
        (Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧
          ¬IsRootLoop T} : ℝ≥0∞) * ENNReal.ofReal (a * (1 - a)) := by
  rw [RootLoop.percolate_isNice_apply ha0 ha1]
  calc
    _ = ∑' T : ExposureBoundaryMap, (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
        (if T ∈ sphereTriangulations N ∧ ¬IsRootLoop T then
          ENNReal.ofReal (a * (1 - a)) else 0) := by
      apply tsum_congr
      intro T
      by_cases hT : T = none
      · subst T
        have hshape : (none : ExposureBoundaryMap) ∉ sphereTriangulations N := by
          intro h
          exact (show IsTriangulationWithBoundary none from h.1.1).elim
        simp [hshape]
      · rw [ite_eq_right hT]
        by_cases hshape : T ∈ sphereTriangulations N
        · rw [uniformTriangulation_singleton (hfin N) hshape]
          by_cases hloop : IsRootLoop T <;> simp [hshape, hloop]
        · rw [uniformTriangulation_singleton_eq_zero hshape]
          simp [hshape]
    _ = (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
        ∑' T : ExposureBoundaryMap, if T ∈ sphereTriangulations N ∧ ¬IsRootLoop T then
          ENNReal.ofReal (a * (1 - a)) else 0 := ENNReal.tsum_mul_left
    _ = (Nat.card (sphereTriangulations N) : ℝ≥0∞)⁻¹ *
        ∑' T : {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬IsRootLoop T},
          ENNReal.ofReal (a * (1 - a)) := by
      congr 1
      let S : Set ExposureBoundaryMap := {T | T ∈ sphereTriangulations N ∧ ¬IsRootLoop T}
      let e : ↥S ≃ {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧
        ¬IsRootLoop T} := Equiv.subtypeEquivRight (fun _ => by rfl)
      have hsub : (∑' T : ExposureBoundaryMap,
          if T ∈ sphereTriangulations N ∧ ¬IsRootLoop T then
            ENNReal.ofReal (a * (1 - a)) else 0) = ∑' _ : ↥S,
            ENNReal.ofReal (a * (1 - a)) := by
        simpa only [S, Set.indicator_apply, Set.mem_ofPred_eq] using
          (tsum_subtype S (fun _ => ENNReal.ofReal (a * (1 - a)))).symm
      exact hsub.trans (e.tsum_eq (fun _ : {T : ExposureBoundaryMap //
        T ∈ sphereTriangulations N ∧ ¬IsRootLoop T} => ENNReal.ofReal (a * (1 - a))))
    _ = _ := by
      let _ : Finite {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧
        ¬IsRootLoop T} := (hfin N).subset (fun _ hT => hT.1)
      rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard]
      norm_cast
      rw [mul_assoc]

private lemma percolate_uniform_isNice_of_three {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1)
    (hdigon : ∀ N : ℕ, 3 ≤ N →
      Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬IsRootLoop T} =
        w (N - 2) 2) (N : ℕ) (hN : 3 ≤ N) :
    percolate a (uniformTriangulation N) {b | b.IsNice} =
      ENNReal.ofReal (a * (1 - a) * ((w (N - 2) 2 : ℝ) / w (N - 1) 1)) := by
  rw [percolate_uniform_isNice ha0.le ha1.le hfin N, hcap N,
    ite_eq_right (by omega), hdigon N hN]
  have hw : 0 < (w (N - 1) 1 : ℝ) := by
    exact_mod_cast Enumeration.w_pos (N - 1) 1 (by omega) (by omega)
  rw [ENNReal.ofReal_mul (mul_nonneg ha0.le (sub_nonneg.mpr ha1.le)),
    ENNReal.ofReal_div_of_pos hw, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The UIPT niceness probability from the finite sphere and digon counts. -/
theorem of_counts {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν)
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1)
    (hdigon : ∀ N : ℕ, 3 ≤ N →
      Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬IsRootLoop T} =
        w (N - 2) 2) :
    ν {M | M.IsNice} = ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)) := by
  have hlocal : {M : LocalMap Colour | M.IsNice} =
      {M | M.ball 1 ∈ {B | B.IsNice}} := by
    ext M
    exact local_isNice_iff_ball_one hR1 M
  have hfinite : {b : BallType Colour | b.truncate 1 ∈ {B | B.IsNice}} =
      {b | b.IsNice} := by
    ext b
    exact truncate_one_isNice_iff b
  have hlimit := IsBernoulliPercolation.tendsto_percolate_ball_mem ha0.le ha1.le hμ hν 1
    {B | B.IsNice}
  rw [hlocal]
  rw [hfinite] at hlimit
  have hratio : Tendsto (fun N : ℕ =>
      a * (1 - a) * ((w (N - 2) 2 : ℝ) / w (N - 1) 1)) atTop
      (𝓝 (Real.sqrt 3 / 2 * a * (1 - a))) := by
    have ht := (tendsto_const_nhds.mul Enumeration.tendsto_w_two_div_w_one :
      Tendsto (fun N : ℕ => a * (1 - a) * ((w (N - 2) 2 : ℝ) / w (N - 1) 1)) atTop
        (𝓝 (a * (1 - a) * (Real.sqrt 3 / 2))))
    convert ht using 1
    ring_nf
  apply tendsto_nhds_unique hlimit
  apply (ENNReal.tendsto_ofReal hratio).congr'
  filter_upwards [eventually_ge_atTop 3] with N hN
  exact (percolate_uniform_isNice_of_three ha0 ha1 hfin hcap hdigon N hN).symm

/-- The probability that the percolation is nice, with the cap and digon counts instantiated by
their proved theorems. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    ν {M | M.IsNice} = ENNReal.ofReal (Real.sqrt 3 / 2 * a * (1 - a)) := by
  exact of_counts ha0 ha1 hμ hν (fun M => Proofs.LocalMapExistsIsRealization.main M)
    Cap.finite_sphereTriangulations Cap.card_sphereTriangulations
    Cap.card_sphereTriangulations_not_rootLoop

end PercolationLooptrees.Proofs.UiptProbIsNice
