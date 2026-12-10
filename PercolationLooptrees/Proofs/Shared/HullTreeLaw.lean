module

public import PercolationLooptrees.Proofs.ContinuousGhScale
public import BGW.LocallyFinite.SimplyGenerated
public import BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration
import BGW.RandomMaps.ScoopBoltzmannTriangulation

/-!
# The perimeter-conditioned hull law as a one-type tree law

This module identifies the offspring law obtained by collapsing the two-type
exposure tree with `nuA`, and transports the perimeter-conditioned exposure
measure through the Janson--Stefansson bijection.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees BGW.Multitype.TwoType MeasureTheory GromovHausdorff ProbabilityTheory
open scoped ENNReal NNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs

open PercolationLooptrees

private lemma coe_criticalQ_eq (p : ℕ) : (criticalQ p : ℝ) = q p := by
  have hsum : (criticalFillingPartition p).toReal = ∑' j : ℕ,
      (w j p : ℝ) * rc ^ j := by
    rw [criticalFillingPartition_eq_tsum_count]
    rw [ENNReal.tsum_toReal_eq (by simp [ENNReal.mul_ne_top])]
    apply tsum_congr
    intro j
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.coe_toReal, coe_criticalExposureRadius]
    simp [w, rc, simpleBoundaryTriangulationCount_def]
  have hQ := congrArg ENNReal.toReal (coe_criticalQ p)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at hQ
  rw [q, ← hsum]
  simpa [mul_comm] using hQ

private lemma coe_criticalBlackNormalizer :
    (criticalBlackNormalizer : ℝ) = Zbullet := by
  have hZ : Zbullet = (criticalBlackNormalizer : ℝ) *
      ∑' k : ℕ, (criticalBlackOffspring k : ℝ) := by
    rw [Zbullet]
    simp_rw [← coe_criticalQ_eq, criticalQ_eq_normalizer_mul_offspring]
    simp only [NNReal.coe_mul, tsum_mul_left]
  have hs : (∑' k : ℕ, (criticalBlackOffspring k : ℝ)) = 1 := by
    rw [← NNReal.coe_tsum, hasSum_criticalBlackOffspring.tsum_eq]
    simp
  rw [hZ, hs, mul_one]

private lemma coe_muBlack (k : ℕ) :
    (criticalBlackOffspring k : ℝ) = muBlack k := by
  have hQ1 : 0 < (criticalQ 1 : ℝ) := by
    rw [← ENNReal.coe_toReal, coe_criticalQ]
    exact ENNReal.toReal_pos (mul_ne_zero (by simp) criticalFillingPartition_one_pos.ne')
      (ENNReal.mul_ne_top (by simp) (criticalFillingPartition_ne_top 1))
  have hQ : (criticalQ (k + 1) : ℝ) =
      (criticalBlackNormalizer : ℝ) * (criticalBlackOffspring k : ℝ) := by
    exact_mod_cast criticalQ_eq_normalizer_mul_offspring k
  have hZ : (criticalBlackNormalizer : ℝ) ≠ 0 := by
    intro hZ
    have hZnn : criticalBlackNormalizer = 0 := by exact_mod_cast hZ
    have h0 : (criticalQ (0 + 1) : ℝ) =
        (criticalBlackNormalizer : ℝ) * (criticalBlackOffspring 0 : ℝ) := by
      exact_mod_cast criticalQ_eq_normalizer_mul_offspring 0
    simp [hZnn] at h0
    exact hQ1.ne' (by simpa using h0)
  rw [muBlack, ← coe_criticalQ_eq, hQ, ← coe_criticalBlackNormalizer,
    mul_div_cancel_left₀ _ hZ]

private lemma coe_criticalExposureGamma_eq :
    (criticalExposureGamma : ℝ) = gammaC := by
  apply Real.coe_toNNReal
  apply sub_nonneg.mpr
  rw [← Real.sqrt_one]
  gcongr; norm_num

private lemma coe_criticalExposureXi_eq {a : ℝ} (ha : 0 ≤ a) :
    (criticalExposureXi (NNReal.mk a ha : ℝ≥0) : ℝ) = xi a := by
  simp [criticalExposureXi, xi, coe_criticalExposureGamma_eq]

private lemma criticalExposureXi_le_one' (a : ℝ≥0) : criticalExposureXi a ≤ 1 := by
  have hden : 0 < criticalExposureGamma + 2 * a :=
    add_pos_of_pos_of_nonneg criticalExposureGamma_pos (by positivity)
  apply (div_le_one hden).mpr
  exact le_add_of_nonneg_right (by positivity)

private lemma coe_jsReducedOffspring {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (jsReducedOffspring (1 - criticalExposureXi (NNReal.mk a ha : ℝ≥0))
      (criticalExposureXi (NNReal.mk a ha : ℝ≥0)) criticalBlackOffspring k : ℝ) = nuA a k := by
  cases k with
  | zero =>
      have hξ := criticalExposureXi_le_one' (NNReal.mk a ha)
      rw [jsReducedOffspring, nuA, nuJS, NNReal.coe_sub hξ, coe_criticalExposureXi_eq ha]
      simp only [NNReal.coe_one]
  | succ k =>
      simp [jsReducedOffspring, nuA, nuJS, coe_muBlack, coe_criticalExposureXi_eq ha]

private lemma hasSum_nuA {a : ℝ} (ha0 : 0 < a) : HasSum (nuA a) 1 := by
  let x : ℝ≥0 := criticalExposureXi (NNReal.mk a ha0.le : ℝ≥0)
  have hξ : x < 1 := by
    exact criticalExposureXi_pos_and_lt_one (a := NNReal.mk a ha0.le) ha0 |>.2
  have hs : HasSum (jsReducedOffspring (1 - x) x criticalBlackOffspring) 1 :=
    hasSum_jsReducedOffspring hasSum_criticalBlackOffspring (tsub_add_cancel_of_le hξ.le)
  have hsr := NNReal.hasSum_coe.2 hs
  dsimp only [x] at hsr
  simpa only [coe_jsReducedOffspring ha0.le, NNReal.coe_one] using hsr

/-- The real-valued offspring law `nuA a`, packaged as a measure on `ℕ`. -/
def nuAMeasure (a : ℝ) : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal (nuA a k) • Measure.dirac k

/-- `nuAMeasure` is a probability law for a strictly positive exposure below one. -/
theorem nuAMeasure_isProbability {a : ℝ} (ha0 : 0 < a) (_ha1 : a < 1) :
    IsProbabilityMeasure (nuAMeasure a) := by
  apply HasSum.isProbabilityMeasure_sum_dirac (fun k => ?_) (hasSum_nuA ha0)
  rw [← coe_jsReducedOffspring ha0.le k]
  positivity

private lemma exposureWeight_some_eq_coe_criticalExposureWeight {a : ℝ} (ha : 0 ≤ a)
    (M : Σ m, BoundaryMap m) :
    exposureWeight a (some M) =
      (criticalExposureWeight (NNReal.mk a ha : ℝ≥0) (some M) : ℝ≥0∞) := by
  have hrc : 0 ≤ rc := by rw [rc]; positivity
  have hleft : 0 ≤ rc ^ ExposureBoundaryMap.totalVertexCount (some M) *
      (12 : ℝ)⁻¹ ^ ExposureBoundaryMap.perimeter (some M) *
      a ^ ExposureBoundaryMap.exposedVertexCount (some M) := by positivity
  have hright : 0 ≤ (criticalExposureWeight (NNReal.mk a ha : ℝ≥0) (some M) : ℝ) := by
    positivity
  by_cases h : M.2.IsTriangulation
  · simp only [exposureWeight, IsTriangulationWithBoundary, h, ↓reduceIte]
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_eq_ofReal_iff hleft hright]
    simp only [criticalExposureWeight_some_apply, h, ite_true,
      NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_mk]
    rw [coe_criticalExposureRadius, ExposureBoundaryMap.perimeter_some,
      show rc = 1 / Real.sqrt 432 from rfl]
  · simp [exposureWeight, IsTriangulationWithBoundary, h,
      criticalExposureWeight_some_apply]

private lemma Q_singleton (a : ℝ) (T : ExposureBoundaryMap) :
    Q a {T} = exposureWeight a T := by
  classical
  simp only [Q, Measure.sum_apply _ (measurableSet_singleton T),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton T), smul_eq_mul]
  rw [tsum_eq_single T (fun N hN => by simp [hN])]
  simp

/-- `Qhull` is exactly the library's exposure-Boltzmann measure, including its vertex atom. -/
theorem Qhull_eq_criticalExposureMeasure {a : ℝ} (ha : 0 ≤ a) :
    Qhull a = criticalExposureMeasure (NNReal.mk a ha : ℝ≥0) := by
  classical
  apply Measure.ext_of_singleton
  intro T
  rw [Qhull, criticalExposureMeasure_singleton]
  cases T with
  | none =>
      simp [Q_singleton, exposureWeight, IsTriangulationWithBoundary,
        criticalExposureWeight_none, ← ENNReal.ofReal_coe_nnreal]
      rw [coe_criticalExposureRadius]
      rfl
  | some M =>
      have hne : none ∉ ({some M} : Set ExposureBoundaryMap) := by simp
      have hzero : (Measure.dirac none) ({some M} : Set ExposureBoundaryMap) = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        exact Set.indicator_of_notMem hne _
      simp only [Measure.add_apply, Measure.smul_apply, hzero, smul_zero, add_zero, Q_singleton]
      exact exposureWeight_some_eq_coe_criticalExposureWeight ha M

end PercolationLooptrees.Proofs


namespace HullTreeLaw

open PercolationLooptrees

local instance : MeasurableSpace PlaneTree := ⊤

private lemma contractedGH_leaf_eq : contractedGH PlaneTree.leaf = toGHSpace PUnit.{1} := by
  let _ : Subsingleton (LoopPrimePoint PlaneTree.leaf) := by
    have hcard := card_loopPrimePoint PlaneTree.leaf
    rw [PlaneTree.size_leaf] at hcard
    exact Fintype.card_le_one_iff_subsingleton.mp hcard.le
  let _ : Subsingleton (ContractedLoopPoint PlaneTree.leaf) :=
    (toContracted_surjective PlaneTree.leaf).subsingleton
  rw [contractedGH_eq_toGHSpace, toGHSpace_eq_toGHSpace_iff_isometryEquiv]
  let x : ContractedLoopPoint PlaneTree.leaf := Classical.choice inferInstance
  exact ⟨{ toEquiv := ⟨fun _ => PUnit.unit, fun _ => x,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
           isometry_toFun := Isometry.of_dist_eq fun a b => by
             rw [Subsingleton.elim a b, dist_self, dist_self] }⟩

private lemma scoopGH_eq_contractedGH_jsCollapse (T : ExposureBoundaryMap) :
    scoopGH T = contractedGH (jsCollapseEven T.scoopTree) := by
  cases T with
  | none =>
      rw [scoopGH_none]
      change toGHSpace PUnit.{1} = contractedGH (jsCollapseEven PlaneTree.leaf)
      rw [jsCollapseEven_leaf]
      exact contractedGH_leaf_eq.symm
  | some M =>
      rw [ExposureBoundaryMap.scoopTree_some, BoundaryMap.scoopSplit_fst_fst]
      change boundaryScoopGH M.2 = contractedGH (jsCollapseEven M.2.scoopTree)
      exact boundaryScoopGH_jsCollapse M.2

private lemma cond_Qhull_eq_cond_Q (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (Qhull a)[|{T | T.perimeter = n}] = (Q a)[|{T | T.perimeter = n}] := by
  classical
  let S : Set ExposureBoundaryMap := {T | T.perimeter = n}
  have hS : MeasurableSet S := by trivial
  have hne : none ∉ S := by
    simp only [S, Set.mem_ofPred_eq, ExposureBoundaryMap.perimeter]
    omega
  have hdirac : (Measure.dirac none).restrict S = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.dirac_apply' _ hS]
    exact Set.indicator_of_notMem hne _
  rw [Qhull]
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_add, Measure.restrict_smul, hdirac, smul_zero, add_zero]
  have hmass : (Q a + ENNReal.ofReal (a * rc) • Measure.dirac (none : ExposureBoundaryMap)) S = Q a S := by
    have hzero : (Measure.dirac none) S = 0 := by
      rw [Measure.dirac_apply' _ hS]
      exact Set.indicator_of_notMem hne _
    simp only [Measure.add_apply, Measure.smul_apply, hzero, smul_zero, add_zero]
  rw [hmass]

end HullTreeLaw



namespace PercolationLooptrees.Proofs

open PercolationLooptrees
open HullTreeLaw

/-- The law of the scaled boundary after conditioning on positive perimeter is exactly the
scaled contracted-looptree law of the correspondingly size-conditioned one-type Bienaymé tree. -/
theorem scaledBoundaryLaw_cond_Q_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n)
    (s : ℝ) :
    scaledBoundaryLaw (ProbabilityTheory.cond (Q a) {T | T.perimeter = n}) s =
      ((let _ : IsProbabilityMeasure (nuAMeasure a) := nuAMeasure_isProbability ha0 ha1
        BGW.LocallyFinite.bienaymeLaw (nuAMeasure a))[|BGW.LocallyFinite.sizeEvent (n + 1)]).map
        (fun τ => ghScale s (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))) := by
  classical
  let _ : IsProbabilityMeasure (nuAMeasure a) := nuAMeasure_isProbability ha0 ha1
  let a' : ℝ≥0 := NNReal.mk a ha0.le
  let p : ℕ → ℝ≥0 := jsReducedOffspring (1 - criticalExposureXi a')
    (criticalExposureXi a') criticalBlackOffspring
  have ha'0 : 0 < a' := by exact_mod_cast ha0
  have ha'1 : a' < 1 := by exact_mod_cast ha1
  have hnorm : ∑ t : {t : PlaneTree // t.size = n + 1},
      PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 ≠ 0 := by
    exact sum_jsReducedOffspring_exposure_ne_zero ha'0 ha'1 n hn
  have hnuAtom (k : ℕ) : nuAMeasure a {k} = (p k : ℝ≥0∞) := by
    simp only [nuAMeasure, Measure.sum_apply _ (measurableSet_singleton k),
      Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k), smul_eq_mul]
    rw [tsum_eq_single k (fun j hj => by simp [hj])]
    rw [Set.indicator_of_mem (Set.mem_singleton k)]
    simp only [Pi.one_apply, mul_one, ← coe_jsReducedOffspring ha0.le k,
      ENNReal.ofReal_coe_nnreal]
    rfl

  have hQ : (Q a)[|{T | T.perimeter = n}] =
      (criticalExposureMeasure a')[|{T | T.perimeter = n}] := by
    calc
      (Q a)[|{T | T.perimeter = n}] = (Qhull a)[|{T | T.perimeter = n}] :=
        (cond_Qhull_eq_cond_Q a hn).symm
      _ = (criticalExposureMeasure a')[|{T | T.perimeter = n}] := by
        rw [Qhull_eq_criticalExposureMeasure ha0.le]
  have hscoop :
      Measure.map jsCollapseEven
        (Measure.map ExposureBoundaryMap.scoopTree
          ((criticalExposureMeasure a')[|{T | T.perimeter = n}])) =
        Measure.map (fun t : {t : PlaneTree // t.size = n + 1} => t.1)
          (PlaneTree.simplyGeneratedPMF p (n + 1) hnorm).toMeasure := by
    rw [map_scoopTree_cond_criticalExposureMeasure ha'0 ha'1 n hn]
    rw [Measure.map_map measurable_from_top measurable_from_top]
    have he := congrArg
      (fun q : PMF {t : PlaneTree // t.size = n + 1} =>
        Measure.map (fun t : {t : PlaneTree // t.size = n + 1} => t.1) q.toMeasure)
      (scoopTree_gwQ_oneType ha'0 ha'1 n hn)
    rw [scoopTree_conditioned_twoTypeLaw ha'0 ha'1 n hn] at he
    have hval : Measurable (fun t : {t : PlaneTree // t.size = n + 1} => t.1) :=
      measurable_subtype_coe
    have hcollapse : Measurable (jsCollapseSizeEquiv (n + 1)) := measurable_of_countable _
    rw [← PMF.toMeasure_map _ _ hcollapse, Measure.map_map hval hcollapse] at he
    have hpoint : (fun t : SizeCell .even (n + 1) => jsCollapseEven t.1.tree) =
        (fun t : SizeCell .even (n + 1) =>
          ((jsCollapseSizeEquiv (n + 1) t : {t : PlaneTree // t.size = n + 1}) : PlaneTree)) := by
      funext t
      exact (jsCollapseSizeEquiv_apply (n + 1) t).symm
    simpa only [Function.comp_def, p, hpoint] using he
  have htree :
      Measure.map (fun t : PlaneTree => t.toLocallyFinite)
        (Measure.map jsCollapseEven
          (Measure.map ExposureBoundaryMap.scoopTree
            ((criticalExposureMeasure a')[|{T | T.perimeter = n}]))) =
        (BGW.LocallyFinite.bienaymeLaw (nuAMeasure a))[|BGW.LocallyFinite.sizeEvent (n + 1)] := by
    rw [hscoop, Measure.map_map
      (measurable_from_top : Measurable (fun t : PlaneTree => t.toLocallyFinite))
      (measurable_subtype_coe : Measurable (fun t : {t : PlaneTree // t.size = n + 1} => t.1))]
    have hgw := BGW.LocallyFinite.map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent
      (nuAMeasure a) p hnuAtom (n + 1) hnorm
    rw [← PMF.toMeasure_map _ _
      (measurable_of_countable (fun t : {t : PlaneTree // t.size = n + 1} =>
        t.1.toLocallyFinite))] at hgw
    exact hgw
  have htreeGH := congrArg
    (Measure.map (BGW.RandomMaps.contractedGH ∘ BGW.Looptrees.finiteTreeOrLeaf)) htree
  rw [Measure.map_map BGW.RandomMaps.measurable_contractedGH_finiteTreeOrLeaf
      measurable_from_top,
    Measure.map_map measurable_from_top measurable_from_top] at htreeGH
  rw [Measure.map_map measurable_from_top measurable_from_top] at htreeGH
  have hbase : Measure.map scoopGH ((Q a)[|{T | ExposureBoundaryMap.perimeter T = n}]) =
      ((BGW.LocallyFinite.bienaymeLaw (nuAMeasure a))[|BGW.LocallyFinite.sizeEvent (n + 1)]).map
        (BGW.RandomMaps.contractedGH ∘ BGW.Looptrees.finiteTreeOrLeaf) := by
    rw [hQ]
    simpa only [Function.comp_def, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite,
      ← scoopGH_eq_contractedGH_jsCollapse] using htreeGH
  unfold scaledBoundaryLaw
  have hscalecomp : (fun T : ExposureBoundaryMap => ghScale s (scoopGH T)) =
      ghScale s ∘ scoopGH := rfl
  rw [hscalecomp, ← Measure.map_map (ContinuousGhScale.continuous_ghScale_aux s).measurable
      measurable_scoopGH,
    hbase, Measure.map_map
    (ContinuousGhScale.continuous_ghScale_aux s).measurable
    BGW.RandomMaps.measurable_contractedGH_finiteTreeOrLeaf]
  rfl

end PercolationLooptrees.Proofs
