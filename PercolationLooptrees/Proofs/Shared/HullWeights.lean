module

public import PercolationLooptrees.Proofs.Shared.HullTreeLaw
public import PercolationLooptrees.Proofs.Shared.QExplicit
public import PercolationLooptrees.Proofs.Proposition3_6
public import BGW.LocallyFinite.Atoms
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds

import BGW.RandomMaps.ScoopBoltzmannTriangulation

/-!
# Positivity and summability of hull weights

This module proves the elementary positivity and normalisation facts for the tree
weights entering Proposition 4.2.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees BGW.RandomMaps BGW.Multitype.TwoType MeasureTheory
open Filter
open scoped BigOperators ENNReal NNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.HullWeights

open PercolationLooptrees

private lemma gammaC_pos' : 0 < gammaC := by
  rw [gammaC, sub_pos, ← Real.sqrt_one]
  gcongr
  norm_num

private lemma q_eq_critical' (k : ℕ) :
    q k = (criticalFillingPartition k).toReal * (1 / 12 : ℝ) ^ k := by
  rw [q, criticalFillingPartition_eq_tsum_count, ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.coe_toReal, coe_criticalExposureRadius]
    simp only [simpleBoundaryTriangulationCount_def, rc, one_div]
    exact mul_comm _ _
  · intro n
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))

private lemma q_nonneg' (k : ℕ) : 0 ≤ q k := by
  rw [q_eq_critical']
  positivity

private lemma xi_bounds' {a : ℝ} (ha0 : 0 < a) (_ha1 : a < 1) :
    0 < xi a ∧ xi a < 1 := by
  have hden : 0 < gammaC + 2 * a := add_pos gammaC_pos' (by positivity)
  rw [xi]
  constructor
  · exact div_pos gammaC_pos' hden
  · exact (div_lt_one hden).mpr (by linarith)

private lemma muWhite_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    0 < muWhite a j := by
  obtain ⟨hxi, hxi1⟩ := xi_bounds' ha0 ha1
  exact mul_pos (sub_pos.mpr hxi1) (pow_pos hxi j)

private lemma hasSum_q_one' :
    HasSum (fun k : ℕ => q k) ((1 / 24 : ℝ) - 1 / (24 * Real.sqrt 3)) := by
  have h := hasSum_criticalFillingPartition_mul_pow (y := (1 / 12 : ℝ))
    (by norm_num) (by norm_num)
  convert h using 1
  · ext k
    exact q_eq_critical' k
  · norm_num
    ring

private lemma Zbullet_pos' : 0 < Zbullet := by
  have hs : Summable (fun k : ℕ => q (k + 1)) :=
    hasSum_q_one'.summable.comp_injective (add_left_injective 1)
  exact hs.tsum_pos (fun k => q_nonneg' (k + 1)) 0 (by
    rw [show 0 + 1 = 1 by rfl, QExplicit.q_one]
    have hs3 : Real.sqrt 3 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    positivity)

private lemma Gamma_neg_three_halves :
    Real.Gamma (-(3 / 2) : ℝ) = 4 * Real.sqrt Real.pi / 3 := by
  have h₁ := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
  have h₂ := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  norm_num at h₁ h₂
  rw [Real.Gamma_one_half_eq, h₁] at h₂
  linarith

private lemma q_pos' (k : ℕ) (hk : 1 ≤ k) : 0 < q k := by
  by_cases hk1 : k = 1
  · subst k
    rw [QExplicit.q_one]
    have hs3 : Real.sqrt 3 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    positivity
  · rw [QExplicit.q_eq_gamma k (by omega), Gamma_neg_three_halves]
    have hkR : (0 : ℝ) < (k : ℝ) - 3 / 2 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    have hΓ : 0 < Real.Gamma ((k : ℝ) - 3 / 2) := Real.Gamma_pos_of_pos hkR
    positivity

private lemma muBlack_pos (j : ℕ) : 0 < muBlack j :=
  div_pos (q_pos' (j + 1) (by omega)) Zbullet_pos'

private lemma phi_nonneg (k : ℕ) : 0 ≤ phi k := by
  rw [phi]
  exact div_nonneg (by unfold Cp; positivity)
    (mul_nonneg (by positivity) (q_nonneg' _))

private lemma phi_pos (k : ℕ) : 0 < phi k := by
  rw [phi]
  exact div_pos (by unfold Cp; positivity)
    (mul_pos (by positivity) (q_pos' (k + 1) (by omega)))

private lemma twoTypeGW_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : PlaneTree) :
    0 ≤ twoTypeGW (muWhite a) muBlack t :=
  mul_nonneg (finprod_nonneg fun _ => (muBlack_pos _).le)
    (finprod_nonneg fun _ => (muWhite_pos ha0 ha1 _).le)

private lemma phiSum_nonneg (t : PlaneTree) :
    0 ≤ ∑ᶠ u : BlackVertex t, phi (childCount t u.1.1) :=
  finsum_nonneg fun _ => (phi_pos _).le

private lemma theta_pos {b : ℝ} (hb0 : 0 < b) : 0 < rc * (gammaC + 2 * b) / 2 := by
  exact div_pos (mul_pos (by rw [rc]; positivity) (add_pos gammaC_pos' (by positivity))) (by norm_num)

/-- The hull kernel is nonnegative. -/
theorem Ka_nonneg {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (m : ℕ) : 0 ≤ Ka b m := by
  rw [Ka]
  apply mul_nonneg (pow_nonneg (theta_pos hb0).le _)
  apply tsum_nonneg
  intro t
  exact mul_nonneg (twoTypeGW_nonneg hb0 hb1 t.1) (phiSum_nonneg t.1)

/-- The hull kernel is strictly positive at every positive perimeter. -/
theorem Ka_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {m : ℕ} (hm : 1 ≤ m) : 0 < Ka b m := by
  classical
  let t : PlaneTree := .node [.node (List.replicate (m - 1) .leaf)]
  have hts : t.size = m + 1 := by simp [t, PlaneTree.size_node]; omega
  let wt : {t : PlaneTree // t.size = m + 1} := ⟨t, hts⟩
  let bv : BlackVertex t := ⟨⟨[0], by
    refine ⟨.node (List.replicate (m - 1) .leaf), ?_⟩
    simp [t, PlaneTree.fringe?]⟩, ⟨0, by simp⟩⟩
  have hprod : 0 < twoTypeGW (muWhite b) muBlack t := by
    let _ : Finite (BlackVertex t) := Finite.of_injective (fun u : BlackVertex t => u.1)
      Subtype.val_injective
    let _ : Finite (WhiteVertex t) := Finite.of_injective (fun u : WhiteVertex t => u.1)
      Subtype.val_injective
    let _ := Fintype.ofFinite (BlackVertex t)
    let _ := Fintype.ofFinite (WhiteVertex t)
    rw [twoTypeGW, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    exact mul_pos (Finset.prod_pos fun _ _ => muBlack_pos _)
      (Finset.prod_pos fun _ _ => muWhite_pos hb0 hb1 _)
  have hsum : 0 < ∑ᶠ u : BlackVertex t, phi (childCount t u.1.1) := by
    let _ : Finite (BlackVertex t) := Finite.of_injective (fun u : BlackVertex t => u.1)
      Subtype.val_injective
    let _ := Fintype.ofFinite (BlackVertex t)
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_pos' (fun _ _ => (phi_pos _).le)
      ⟨bv, Finset.mem_univ _, phi_pos _⟩
  rw [Ka]
  apply mul_pos (pow_pos (theta_pos hb0) _)
  rw [tsum_fintype]
  exact Finset.sum_pos' (fun s _ => mul_nonneg (twoTypeGW_nonneg hb0 hb1 s.1) (phiSum_nonneg s.1))
    ⟨wt, Finset.mem_univ _, mul_pos hprod hsum⟩


private lemma hasSum_muBlack : HasSum muBlack 1 := by
  have hs : HasSum (fun k : ℕ => q (k + 1)) Zbullet :=
    (hasSum_q_one'.summable.comp_injective (add_left_injective 1)).hasSum
  convert hs.mul_right Zbullet⁻¹ using 1
  · ext k
    rfl
  · exact (mul_inv_cancel₀ Zbullet_pos'.ne').symm

private lemma degrees_eq_childCount' (t : PlaneTree) :
    t.degrees = t.vertices.map (childCount t) := by
  have h := congrArg (List.map fun d : Option ℕ => d.getD 0)
    (PlaneTree.map_fringe?_vertices_rootDegree t).symm
  change t.degrees = t.vertices.map
    (fun u => ((t.fringe? u).map PlaneTree.rootDegree).getD 0)
  simpa [List.map_map, Function.comp_def] using h

private lemma prod_vertex_eq_listDegrees' {M : Type*} [CommMonoid M] (f : ℕ → M)
    (t : PlaneTree) :
    (∏ u : t.Vertex, f (childCount t u.1)) = (t.degrees.map f).prod := by
  classical
  rw [degrees_eq_childCount', List.map_map, ← List.prod_toFinset _ (PlaneTree.nodup_vertices t)]
  symm
  exact Finset.prod_subtype _ (fun a => by rw [List.mem_toFinset, PlaneTree.mem_vertices_iff]) _

private lemma coe_listProd' (l : List ℝ≥0) :
    (((l.prod : ℝ≥0) : ℝ≥0∞)) = (l.map ENNReal.ofNNRealHom).prod :=
  map_list_prod ENNReal.ofNNRealHom l

private lemma weight_eq_coe_listProd' (p : ℕ → ℝ≥0) (t : PlaneTree) :
    PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t =
      (((t.degrees.map p).prod : ℝ≥0) : ℝ≥0∞) := by
  rw [PlaneTree.weight]
  change (t.degrees.map (ENNReal.ofNNRealHom ∘ p)).prod = _
  rw [← List.map_map]
  exact (coe_listProd' (t.degrees.map p)).symm

private lemma ofReal_gwWeight (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k) (t : PlaneTree) :
    ENNReal.ofReal (gwWeight ν t) =
      PlaneTree.weight (fun k => ENNReal.ofReal (ν k)) t := by
  let p : ℕ → ℝ≥0 := fun k => (ν k).toNNReal
  have hp (k : ℕ) : (p k : ℝ) = ν k := Real.coe_toNNReal _ (hν k)
  have hp' (k : ℕ) : ENNReal.ofReal (ν k) = (p k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hp]
  rw [gwWeight, prod_vertex_eq_listDegrees']
  rw [show t.degrees.map ν = t.degrees.map (fun k => (p k : ℝ)) by
    apply List.map_congr_left
    intro k _
    exact (hp k).symm]
  have hc : (t.degrees.map (fun k => (p k : ℝ))).prod =
      (((t.degrees.map p).prod : ℝ≥0) : ℝ) := by
    simpa only [List.map_map, Function.comp_def] using
      (NNReal.coe_list_prod (t.degrees.map p)).symm
  rw [hc]
  simp_rw [hp']
  rw [weight_eq_coe_listProd', ← ENNReal.ofReal_coe_nnreal]

private def jsSizeEquiv (n : ℕ) : {t : PlaneTree // t.size = n} ≃ {t : PlaneTree // t.size = n} :=
  Equiv.subtypeEquiv jsBijection (fun t => by
    change t.size = n ↔ (jsCollapseEven t).size = n
    rw [size_jsCollapseEven])

/-- The size-`n` mass of the two-type law is at most one. -/
theorem sum_twoTypeGW_size_le_one {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (n : ℕ) :
    ∑' t : {t : PlaneTree // t.size = n}, twoTypeGW (muWhite b) muBlack t.1 ≤ 1 := by
  classical
  obtain ⟨hxi0, hxi1⟩ := xi_bounds' hb0 hb1
  have hmain (τ : PlaneTree) :
      twoTypeGW (muWhite b) muBlack (jsBijection.symm τ) = gwWeight (nuA b) τ := by
    change twoTypeGW (fun i => (1 - xi b) * xi b ^ i) muBlack (jsBijection.symm τ) =
      gwWeight (nuJS (xi b) muBlack) τ
    exact Proposition3_6.main hxi0 hxi1 muBlack (fun k => (muBlack_pos k).le) hasSum_muBlack τ
  have hjs (t : PlaneTree) :
      twoTypeGW (muWhite b) muBlack t = gwWeight (nuA b) (jsBijection t) := by
    have h := hmain (jsBijection t)
    simp only [jsBijection.symm_apply_apply] at h
    exact h
  have hν (k : ℕ) : 0 ≤ nuA b k := by
    cases k with
    | zero => exact sub_nonneg.mpr hxi1.le
    | succ k => exact mul_nonneg hxi0.le (muBlack_pos k).le
  let p : ℕ → ℝ≥0 := fun k => (nuA b k).toNNReal
  have hp (k : ℕ) : ENNReal.ofReal (nuA b k) = (p k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    exact (Real.coe_toNNReal _ (hν k)).symm
  have hμ (k : ℕ) : nuAMeasure b {k} = (p k : ℝ≥0∞) := by
    simp only [nuAMeasure, Measure.sum_apply _ (measurableSet_singleton k),
      Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k), smul_eq_mul]
    rw [tsum_eq_single k (fun j hj => by simp [hj])]
    simp only [Set.indicator_of_mem (Set.mem_singleton k), Pi.one_apply, mul_one, hp]
  let _ : IsProbabilityMeasure (nuAMeasure b) := nuAMeasure_isProbability hb0 hb1
  have hle : (∑ t : {t : PlaneTree // t.size = n},
      PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1) ≤ 1 := by
    rw [← LocallyFinite.bienaymeLaw_sizeEvent_eq_sum_weight_coe (nuAMeasure b) p hμ n]
    exact prob_le_one
  rw [tsum_fintype, ← ENNReal.ofReal_le_one,
    ENNReal.ofReal_sum_of_nonneg (fun t _ => twoTypeGW_nonneg hb0 hb1 t.1)]
  calc
    (∑ t : {t : PlaneTree // t.size = n},
        ENNReal.ofReal (twoTypeGW (muWhite b) muBlack t.1)) =
        ∑ t : {t : PlaneTree // t.size = n},
          PlaneTree.weight (fun k => ENNReal.ofReal (nuA b k)) (jsBijection t.1) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hjs, ofReal_gwWeight _ hν]
    _ = ∑ t : {t : PlaneTree // t.size = n},
          PlaneTree.weight (fun k => ENNReal.ofReal (nuA b k)) t.1 :=
      Equiv.sum_comp (jsSizeEquiv n)
        (fun t : {t : PlaneTree // t.size = n} =>
          PlaneTree.weight (fun k => ENNReal.ofReal (nuA b k)) t.1)
    _ = ∑ t : {t : PlaneTree // t.size = n},
          PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 := by simp only [hp]
    _ ≤ 1 := hle


private lemma exists_pos_const_of_eventually {f g : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 0 < g k) (hfg : ∀ᶠ k in atTop, f k ≤ g k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, f k ≤ C * g k := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hfg
  let S : ℝ := ∑ k ∈ Finset.range K, f k / g k
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => div_nonneg (hf k) (hg k).le
  refine ⟨max 1 S, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k => ?_⟩
  by_cases hk : k < K
  · calc
      f k = g k * (f k / g k) := by field_simp [(hg k).ne']
      _ ≤ g k * S := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ => div_nonneg (hf i) (hg i).le)
          (Finset.mem_range.mpr hk)) (hg k).le
      _ ≤ g k * max 1 S := mul_le_mul_of_nonneg_left (le_max_right _ _) (hg k).le
      _ = max 1 S * g k := mul_comm _ _
  · calc
      f k ≤ g k := hK k (le_of_not_gt hk)
      _ = 1 * g k := by ring
      _ ≤ max 1 S * g k := mul_le_mul_of_nonneg_right (le_max_left _ _) (hg k).le

private lemma choose_add_le (n m : ℕ) : (n + m).choose n ≤ (m + 1) ^ n := by
  simpa [Nat.add_comm] using Nat.choose_add_le_add_one_pow m n

private lemma centralBinomial_ratio_le (p : ℕ) :
    ((2 * p).factorial : ℝ) / (p.factorial : ℝ) ^ 2 ≤ (4 : ℝ) ^ p := by
  have hfactNat : (2 * p).choose p * p.factorial * p.factorial = (2 * p).factorial := by
    simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial p p
  have hfact : ((2 * p).choose p : ℝ) * (p.factorial : ℝ) ^ 2 = (2 * p).factorial := by
    calc
      ((2 * p).choose p : ℝ) * (p.factorial : ℝ) ^ 2 =
          ((2 * p).choose p : ℝ) * (p.factorial : ℝ) * (p.factorial : ℝ) := by ring
      _ = (2 * p).factorial := by exact_mod_cast hfactNat
  calc
    ((2 * p).factorial : ℝ) / (p.factorial : ℝ) ^ 2 = ((2 * p).choose p : ℝ) := by
      exact (div_eq_iff (by positivity)).mpr hfact.symm
    _ ≤ (4 : ℝ) ^ p := by
      have h := Nat.choose_le_two_pow (2 * p) p
      have h' : ((2 * p).choose p : ℝ) ≤ ((2 ^ (2 * p) : ℕ) : ℝ) := by exact_mod_cast h
      convert h' using 1 ; norm_num [pow_mul]

private lemma Cp_div_twelve_le (p : ℕ) :
    Cp p / (12 : ℝ) ^ p ≤ (1 / (36 * Real.sqrt (2 * Real.pi))) * p := by
  have hpow : (3 : ℝ) ^ ((p : ℤ) - 2) * 4 ^ p = 12 ^ p / 9 := by
    calc
      (3 : ℝ) ^ ((p : ℤ) - 2) * 4 ^ p = (3 ^ p * 4 ^ p) / 9 := by
        rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
        norm_num
        ring
      _ = 12 ^ p / 9 := by rw [← mul_pow]; norm_num
  calc
    Cp p / (12 : ℝ) ^ p =
        ((3 : ℝ) ^ ((p : ℤ) - 2) * p / (4 * Real.sqrt (2 * Real.pi))) *
          (((2 * p).factorial : ℝ) / (p.factorial : ℝ) ^ 2) / 12 ^ p := by
      rw [Cp]
      ring
    _ ≤ ((3 : ℝ) ^ ((p : ℤ) - 2) * p / (4 * Real.sqrt (2 * Real.pi))) *
          (4 : ℝ) ^ p / 12 ^ p := by
      gcongr
      exact centralBinomial_ratio_le p
    _ = p * ((3 : ℝ) ^ ((p : ℤ) - 2) * 4 ^ p) /
          (4 * Real.sqrt (2 * Real.pi)) / 12 ^ p := by ring
    _ = p * (12 ^ p / 9) / (4 * Real.sqrt (2 * Real.pi)) / 12 ^ p := by rw [hpow]
    _ = (1 / (36 * Real.sqrt (2 * Real.pi))) * p := by
      field_simp [show Real.sqrt (2 * Real.pi) ≠ 0 by positivity,
        show (12 : ℝ) ^ p ≠ 0 by positivity]
      ring

private lemma phi_polynomial_eventually :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, phi k ≤ B * ((k + 1 : ℕ) : ℝ) ^ 4 := by
  let c : ℝ := 1 / (32 * Real.sqrt (3 * Real.pi))
  let A : ℝ := 1 / (36 * Real.sqrt (2 * Real.pi))
  obtain ⟨C, hC⟩ := QExplicit.q_isEquivalent.isBigO_symm.bound
  let D : ℝ := max C 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCs := (tendsto_add_atTop_nat 1).eventually hC
  refine ⟨A / (c / D), div_pos hA (div_pos hc hD), ?_⟩
  filter_upwards [hCs] with k hk
  have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hv0 : 0 ≤ c * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) :=
    mul_nonneg hc.le (Real.rpow_nonneg hkR.le _)
  simp only [Real.norm_eq_abs] at hk
  change |c * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)| ≤ C * |q (k + 1)| at hk
  rw [abs_of_nonneg hv0, abs_of_nonneg (q_nonneg' (k + 1))] at hk
  have hkD : c * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) ≤ D * q (k + 1) := by
    change c * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) ≤ max C 1 * q (k + 1)
    exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (q_nonneg' (k + 1)))
  have hq : (c / D) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) ≤ q (k + 1) := by
    have hkD' : c * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) ≤ q (k + 1) * D := by
      simpa only [mul_comm] using hkD
    have h := (div_le_iff₀ hD).mpr hkD'
    convert h using 1; ring
  have hr : ((k + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 4 := by
    have hx1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have h := Real.rpow_le_rpow_of_exponent_le hx1
      (show (7 / 2 : ℝ) ≤ (4 : ℕ) by norm_num)
    rwa [Real.rpow_natCast] at h
  change phi k ≤ A / (c / D) * ((k + 1 : ℕ) : ℝ) ^ 4
  calc
    phi k = (Cp (k + 1) / (12 : ℝ) ^ (k + 1)) / q (k + 1) := by rw [phi]; ring
    _ ≤ (A * ((k + 1 : ℕ) : ℝ)) / q (k + 1) :=
      div_le_div_of_nonneg_right (Cp_div_twelve_le (k + 1)) (q_nonneg' (k + 1))
    _ ≤ (A * ((k + 1 : ℕ) : ℝ)) /
          ((c / D) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) :=
      (div_le_div_iff_of_pos_left (mul_pos hA hkR) (q_pos' (k + 1) (by omega))
        (mul_pos (div_pos hc hD) (Real.rpow_pos_of_pos hkR _))).mpr hq
    _ = A / (c / D) * ((k + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ) := by
      rw [show (A * ((k + 1 : ℕ) : ℝ)) /
          ((c / D) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) =
          A / (c / D) * (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ)) by ring]
      congr 1
      calc
        ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) =
            ((k + 1 : ℕ) : ℝ) ^ (1 - (-(5 / 2) : ℝ)) :=
          (Real.rpow_one_sub' (y := -(5 / 2 : ℝ)) hkR.le (by norm_num)).symm
        _ = ((k + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ) := by norm_num
    _ ≤ A / (c / D) * ((k + 1 : ℕ) : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hr (div_pos hA (div_pos hc hD)).le


private lemma phi_polynomial_global : ∃ C : ℝ, 0 < C ∧ ∀ k, phi k ≤ C * ((k + 1 : ℕ) : ℝ) ^ 4 := by
  obtain ⟨B, hB, hbound⟩ := phi_polynomial_eventually
  obtain ⟨D, hD, hDb⟩ := exists_pos_const_of_eventually
    (f := fun k => phi k / B) (g := fun k => ((k + 1 : ℕ) : ℝ) ^ 4)
    (fun k => div_nonneg (phi_pos k).le hB.le) (fun k => by positivity)
    (hbound.mono fun k hk => by
      apply (div_le_iff₀ hB).mpr
      simpa only [mul_comm] using hk)
  refine ⟨D * B, mul_pos hD hB, fun k => ?_⟩
  have hk := (div_le_iff₀ hB).mp (hDb k)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hk

private lemma phiSum_le_size {C : ℝ} (hC : 0 < C)
    (hφ : ∀ k, phi k ≤ C * ((k + 1 : ℕ) : ℝ) ^ 4) (t : PlaneTree) :
    (∑ᶠ u : BlackVertex t, phi (childCount t u.1.1)) ≤ C * (t.size : ℝ) ^ 5 := by
  classical
  let _ : Finite (BlackVertex t) := Finite.of_injective (fun u : BlackVertex t => u.1)
    Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex t)
  have hdegrees : (∑ u : BlackVertex t, (childCount t u.1.1 + 1)) = t.size - 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ScoopBoltzmannTriangulationAux.finsum_one_add_childCount_blackVertex t
  have hchild (u : BlackVertex t) : childCount t u.1.1 + 1 ≤ t.size - 1 := by
    rw [← hdegrees]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (childCount t i.1.1 + 1))
      (Finset.mem_univ u)
  have hcard : Nat.card (BlackVertex t) ≤ t.size := by
    have h := ScoopBoltzmannTriangulationAux.natCard_white_add_black t
    omega
  rw [finsum_eq_sum_of_fintype]
  calc
    (∑ u : BlackVertex t, phi (childCount t u.1.1)) ≤
        ∑ _u : BlackVertex t, C * ((t.size - 1 : ℕ) : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro u _
      refine (hφ (childCount t u.1.1)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast hchild u
    _ = (Nat.card (BlackVertex t) : ℝ) * (C * ((t.size - 1 : ℕ) : ℝ) ^ 4) := by
      simp [Finset.sum_const, Nat.card_eq_fintype_card]
    _ ≤ (t.size : ℝ) * (C * ((t.size - 1 : ℕ) : ℝ) ^ 4) := by
      gcongr
    _ ≤ (t.size : ℝ) * (C * (t.size : ℝ) ^ 4) := by
      gcongr
      exact_mod_cast Nat.sub_le t.size 1
    _ = C * (t.size : ℝ) ^ 5 := by ring

private lemma Ka_le_aux {C : ℝ} (hC : 0 < C)
    (hφ : ∀ k, phi k ≤ C * ((k + 1 : ℕ) : ℝ) ^ 4)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (m : ℕ) :
    Ka b m ≤ C * (rc * (gammaC + 2 * b) / 2) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ 5 := by
  have hs : (∑' t : {t : PlaneTree // t.size = m + 1},
      twoTypeGW (muWhite b) muBlack t.1 * ∑ᶠ u : BlackVertex t.1,
        phi (childCount t.1 u.1.1)) ≤ C * ((m + 1 : ℕ) : ℝ) ^ 5 := by
    have hmass : (∑ t : {t : PlaneTree // t.size = m + 1},
        twoTypeGW (muWhite b) muBlack t.1) ≤ 1 := by
      simpa only [tsum_fintype] using sum_twoTypeGW_size_le_one hb0 hb1 (m + 1)
    rw [tsum_fintype]
    calc
      (∑ t : {t : PlaneTree // t.size = m + 1},
          twoTypeGW (muWhite b) muBlack t.1 * ∑ᶠ u : BlackVertex t.1,
            phi (childCount t.1 u.1.1)) ≤
          ∑ t : {t : PlaneTree // t.size = m + 1}, twoTypeGW (muWhite b) muBlack t.1 *
            (C * ((m + 1 : ℕ) : ℝ) ^ 5) := by
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left _ (twoTypeGW_nonneg hb0 hb1 t.1)
        simpa only [t.2] using phiSum_le_size hC hφ t.1
      _ = (∑ t : {t : PlaneTree // t.size = m + 1}, twoTypeGW (muWhite b) muBlack t.1) *
            (C * ((m + 1 : ℕ) : ℝ) ^ 5) := by rw [Finset.sum_mul]
      _ ≤ 1 * (C * ((m + 1 : ℕ) : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = C * ((m + 1 : ℕ) : ℝ) ^ 5 := one_mul _
  rw [Ka]
  calc
    (rc * (gammaC + 2 * b) / 2) ^ (m + 1) *
        (∑' t : {t : PlaneTree // t.size = m + 1},
          twoTypeGW (muWhite b) muBlack t.1 * ∑ᶠ u : BlackVertex t.1,
            phi (childCount t.1 u.1.1)) ≤
        (rc * (gammaC + 2 * b) / 2) ^ (m + 1) * (C * ((m + 1 : ℕ) : ℝ) ^ 5) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg (theta_pos hb0).le _)
    _ = C * (rc * (gammaC + 2 * b) / 2) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ 5 := by ring

private lemma sqrt_432' : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  calc
    Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
    _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
    _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]

private lemma twelve_theta_lt_one {b : ℝ} (hb1 : b < 1) :
    12 * (rc * (gammaC + 2 * b) / 2) < 1 := by
  have heq : 12 * (rc * (gammaC + 2 * b) / 2) =
      (gammaC + 2 * b) / (2 * Real.sqrt 3) := by
    rw [rc, sqrt_432']
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  rw [heq]
  apply (div_lt_one (by positivity)).mpr
  rw [gammaC]
  have hs : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    gcongr
    norm_num
  linarith

/-- The binomial-weighted hull kernel is summable. -/
theorem summable_choose_mul_Ka {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (n : ℕ) :
    Summable (fun m : ℕ => ((n + m).choose n : ℝ) * 12 ^ m * Ka b m) := by
  obtain ⟨C, hC, hφ⟩ := phi_polynomial_global
  let θ : ℝ := rc * (gammaC + 2 * b) / 2
  let ρ : ℝ := 12 * θ
  have hρ0 : 0 < ρ := mul_pos (by norm_num) (theta_pos hb0)
  have hρ1 : ρ < 1 := twelve_theta_lt_one hb1
  have hnorm : ‖ρ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hρ0.le]
    exact hρ1
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (n + 5) hnorm
  have hshift := hs.comp_injective (add_left_injective 1)
  have hmaj : Summable (fun m : ℕ =>
      (C / 12) * (((m + 1 : ℕ) : ℝ) ^ (n + 5) * ρ ^ (m + 1))) := by
    exact hshift.mul_left (C / 12)
  apply Summable.of_nonneg_of_le _ _ hmaj
  · intro m
    exact mul_nonneg (by positivity) (Ka_nonneg hb0 hb1 m)
  · intro m
    have hchoose : ((n + m).choose n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ n := by
      exact_mod_cast choose_add_le n m
    calc
      ((n + m).choose n : ℝ) * 12 ^ m * Ka b m ≤
          ((n + m).choose n : ℝ) * 12 ^ m *
            (C * θ ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ 5) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [θ] using Ka_le_aux hC hφ hb0 hb1 m
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ n * 12 ^ m *
            (C * θ ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ 5) := by
        gcongr
        exact mul_nonneg (mul_nonneg hC.le (pow_nonneg (theta_pos hb0).le _)) (by positivity)
      _ = (C / 12) * (((m + 1 : ℕ) : ℝ) ^ (n + 5) * ρ ^ (m + 1)) := by
        dsimp only [ρ]
        simp only [pow_succ, mul_pow]
        ring

private lemma Q_apply_perimeter_eq_Qhull (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Q a {T | T.perimeter = n} = Qhull a {T | T.perimeter = n} := by
  classical
  let S : Set ExposureBoundaryMap := {T | T.perimeter = n}
  have hS : MeasurableSet S := by trivial
  have hnone : (none : ExposureBoundaryMap) ∉ S := by
    simp only [S, Set.mem_ofPred_eq, ExposureBoundaryMap.perimeter]
    omega
  have hzero : (Measure.dirac (none : ExposureBoundaryMap)) S = 0 := by
    rw [Measure.dirac_apply' _ hS]
    exact Set.indicator_of_notMem hnone _
  change Q a S = (Q a + ENNReal.ofReal (a * rc) • Measure.dirac (none : ExposureBoundaryMap)) S
  rw [Measure.add_apply, Measure.smul_apply, hzero]
  simp

/-- Positive-perimeter hulls have positive `Q`-mass. -/
theorem Q_perimeter_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n) :
    Q a {T | T.perimeter = n} ≠ 0 := by
  rw [Q_apply_perimeter_eq_Qhull a hn, Qhull_eq_criticalExposureMeasure ha0.le]
  exact (criticalExposurePerimeterCellMass_pos (a := ⟨a, ha0.le⟩)
    (by exact_mod_cast ha0) (by exact_mod_cast ha1) n hn).ne'

open scoped Classical in
private lemma criticalExposureMeasure_apply_tsum' (a : ℝ≥0) (S : Set ExposureBoundaryMap) :
    criticalExposureMeasure a S = ∑' M : ExposureBoundaryMap,
      if M ∈ S then (criticalExposureWeight a M : ℝ≥0∞) else 0 := by
  classical
  have hS : MeasurableSet S := by trivial
  rw [criticalExposureMeasure, Measure.sum_apply _ hS]
  apply tsum_congr
  intro M
  by_cases hM : M ∈ S <;>
    simp [Measure.smul_apply, Measure.dirac_apply' _ hS, hM]

open scoped Classical in
private lemma criticalExposureMeasure_perimeter' (a : ℝ≥0) (n : ℕ) :
    criticalExposureMeasure a {M | ExposureBoundaryMap.perimeter M = n} =
      ∑ t : SizeCell .even (n + 1), exposureCellMass a (n + 1) t := by
  classical
  have hfibre (u : PlaneTree) : exposureTreeFibreMass a u = ∑' M : {M : ExposureBoundaryMap //
      ExposureBoundaryMap.scoopTree M = u}, (criticalExposureWeight a M.1 : ℝ≥0∞) := by
    rw [exposureTreeFibreMass, criticalExposureMeasure_apply_tsum']
    convert (tsum_subtype {M : ExposureBoundaryMap |
      ExposureBoundaryMap.scoopTree M = u}
      (fun M => (criticalExposureWeight a M : ℝ≥0∞))).symm using 1 <;> rfl
  rw [criticalExposureMeasure_apply_tsum']
  calc
    _ = ∑' M : ExposureBoundaryMap, if M.scoopTree.size = n + 1 then
        (criticalExposureWeight a M : ℝ≥0∞) else 0 := by
      apply tsum_congr
      intro M
      by_cases hp : M.perimeter = n
      · have hs : M.scoopTree.size = n + 1 := by
          rw [ExposureBoundaryMap.scoopTree_size_eq_perimeter_add_one M]
          omega
        simp only [Set.mem_ofPred_eq, hp, hs, ite_true]
      · have hs : M.scoopTree.size ≠ n + 1 := by
          rw [ExposureBoundaryMap.scoopTree_size_eq_perimeter_add_one M]
          omega
        simp only [Set.mem_ofPred_eq, hp, hs, ite_false]
    _ = ∑' u : PlaneTree, ∑' M : {M : ExposureBoundaryMap //
        ExposureBoundaryMap.scoopTree M = u}, if M.1.scoopTree.size = n + 1 then
          (criticalExposureWeight a M.1 : ℝ≥0∞) else 0 :=
      (ENNReal.tsum_fiberwise _ (fun M : ExposureBoundaryMap => M.scoopTree)).symm
    _ = ∑' u : PlaneTree, if u.size = n + 1 then exposureTreeFibreMass a u else 0 := by
      apply tsum_congr
      intro u
      by_cases hu : u.size = n + 1
      · rw [ite_eq_left hu, hfibre]
        apply tsum_congr
        intro M
        rw [M.2, ite_eq_left hu]
      · rw [ite_eq_right hu]
        apply ENNReal.tsum_eq_zero.mpr
        intro M
        rw [M.2, ite_eq_right hu]
    _ = ∑' u : {u : PlaneTree | u.size = n + 1}, exposureTreeFibreMass a u.1 := by
      convert (tsum_subtype {u : PlaneTree | u.size = n + 1}
        (fun u => exposureTreeFibreMass a u)).symm using 1
      simp only [Set.indicator, Set.mem_ofPred_eq]
    _ = ∑ t : SizeCell .even (n + 1), exposureCellMass a (n + 1) t := by
      let _ : Fintype {u : PlaneTree | u.size = n + 1} :=
        (BGW.PlaneTree.finite_size_eq (n + 1)).fintype
      rw [tsum_fintype]
      let E : {u : PlaneTree | u.size = n + 1} ≃ SizeCell .even (n + 1) :=
        { toFun := fun u => ⟨⟨u.1, .even⟩, rfl, u.2⟩
          invFun := fun t => ⟨t.1.tree, t.2.2⟩
          left_inv := fun _ => rfl
          right_inv := by
            intro t
            apply Subtype.ext
            apply TwoTypeTree.ext
            · rfl
            · exact t.2.1.symm }
      have hE := E.tsum_eq (fun t : SizeCell .even (n + 1) => exposureCellMass a (n + 1) t)
      rw [tsum_fintype] at hE
      simpa [E, exposureCellMass] using hE

/-- Every fixed perimeter has finite `Q`-mass. -/
theorem Q_perimeter_ne_top {a : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1) (n : ℕ) :
    Q a {T | T.perimeter = n} ≠ ⊤ := by
  have hle : Q a {T | T.perimeter = n} ≤
      criticalExposureMeasure (NNReal.mk a _ha0.le) {T | T.perimeter = n} := by
    have hmono : Q a ≤ Qhull a := by rw [Qhull]; exact Measure.le_add_right le_rfl
    exact (hmono _ ).trans_eq (Qhull_eq_criticalExposureMeasure _ha0.le ▸ rfl)
  apply ne_top_of_le_ne_top _ hle
  rw [criticalExposureMeasure_perimeter' (NNReal.mk a _ha0.le) n]
  exact sum_exposureCellMass_ne_top (NNReal.mk a _ha0.le) (n + 1)

end PercolationLooptrees.Proofs.HullWeights
