module

public import PercolationLooptrees.Proofs.TiltParamSpec
public import PercolationLooptrees.Proofs.Shared.QExplicit
public import BGW.LocallyFinite.Tilting
public import BGW.Looptrees.GaussianIdentification
public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The critical exponential tilt in the subcritical case

The size-conditioned Bienaymé law is invariant under exponential tilting.  For the offspring law
`nuA a`, the critical tilt `nuTilde a` has the finite second moment supplied by `Proofs.TiltParamSpec.main`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW.StableTrees BGW.StableTrees.Attraction
open scoped ENNReal ProbabilityTheory

namespace PercolationLooptrees.Proofs.Tilting

open PercolationLooptrees

private theorem q_nonneg (k : ℕ) : 0 ≤ q k := by
  unfold q
  apply mul_nonneg (pow_nonneg (by norm_num) _)
  exact tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (by dsimp [rc]; positivity) n)

private theorem coe_criticalQ_eq (p : ℕ) :
    (BGW.RandomMaps.criticalQ p : ℝ) = q p := by
  have hsum : (BGW.RandomMaps.criticalFillingPartition p).toReal = ∑' j : ℕ,
      (w j p : ℝ) * rc ^ j := by
    rw [BGW.RandomMaps.criticalFillingPartition_eq_tsum_count]
    rw [ENNReal.tsum_toReal_eq (by simp [ENNReal.mul_ne_top])]
    apply tsum_congr
    intro j
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.coe_toReal, BGW.RandomMaps.coe_criticalExposureRadius]
    simp [w, rc, BGW.RandomMaps.simpleBoundaryTriangulationCount_def]
  have hQ := congrArg ENNReal.toReal (BGW.RandomMaps.coe_criticalQ p)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at hQ
  rw [q, ← hsum]
  simpa [mul_comm] using hQ

private theorem coe_criticalBlackNormalizer :
    (BGW.RandomMaps.criticalBlackNormalizer : ℝ) = Zbullet := by
  have hZ : Zbullet = (BGW.RandomMaps.criticalBlackNormalizer : ℝ) *
      ∑' k : ℕ, (BGW.RandomMaps.criticalBlackOffspring k : ℝ) := by
    rw [Zbullet]
    simp_rw [← coe_criticalQ_eq, BGW.RandomMaps.criticalQ_eq_normalizer_mul_offspring]
    simp only [NNReal.coe_mul, tsum_mul_left]
  have hs : (∑' k : ℕ, (BGW.RandomMaps.criticalBlackOffspring k : ℝ)) = 1 := by
    rw [← NNReal.coe_tsum, BGW.RandomMaps.hasSum_criticalBlackOffspring.tsum_eq]
    simp
  rw [hZ, hs, mul_one]

private theorem gamma_neg_three_halves : Real.Gamma (-(3 / 2) : ℝ) =
    4 * Real.sqrt Real.pi / 3 := by
  have h₁ := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
  have h₂ := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  norm_num at h₁ h₂
  rw [Real.Gamma_one_half_eq, h₁] at h₂
  linarith

private theorem q_pos {k : ℕ} (hk : 1 ≤ k) : 0 < q k := by
  by_cases hk1 : k = 1
  · subst k
    rw [Proofs.QExplicit.q_one]
    have hs : Real.sqrt 3 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    exact div_pos (by linarith) (by norm_num)
  · rw [Proofs.QExplicit.q_eq_gamma k (by omega), gamma_neg_three_halves]
    exact div_pos (Real.Gamma_pos_of_pos (by
      have : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith)) (by positivity)

private theorem nuA_nonneg_aux {a : ℝ} (ha0 : 0 < a) (_ha1 : a < 1 / 2) (k : ℕ) :
    0 ≤ nuA a k := by
  have hgamma : 0 < gammaC := by
    have hs : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [gammaC]
    linarith
  have hden : 0 < gammaC + 2 * a := add_pos hgamma (by linarith)
  have hxi0 : 0 < xi a := div_pos hgamma hden
  have hxi1 : xi a < 1 := by
    rw [xi]
    exact (div_lt_one hden).mpr (by linarith)
  have hZ : 0 ≤ Zbullet := tsum_nonneg fun j => q_nonneg (j + 1)
  cases k with
  | zero => exact sub_nonneg.mpr hxi1.le
  | succ k =>
      dsimp [nuA, nuJS, muBlack]
      exact mul_nonneg hxi0.le (div_nonneg (q_nonneg (k + 1)) hZ)

private theorem genFunA_tilt_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    0 < genFunA a (tiltParam a) := by
  have hnonneg : 0 ≤ genFunA a (tiltParam a) := by
    unfold genFunA
    exact tsum_nonneg fun k => mul_nonneg (nuA_nonneg_aux ha0 ha1 k)
      (pow_nonneg (Proofs.TiltParamSpec.main ha0 ha1).1.le k)
  apply lt_of_le_of_ne hnonneg
  intro hzero
  have hp := (Proofs.TiltParamSpec.main ha0 ha1).2.2.1
  have hall : ∀ k, nuTilde a k = 0 := by
    intro k
    rw [nuTilde, ← hzero]
    exact div_zero _
  have hsum : (∑' k, nuTilde a k) = 0 := by simp [hall]
  rw [hp.tsum_eq] at hsum
  norm_num at hsum

private theorem nuA_pos_aux {a : ℝ} (ha0 : 0 < a) (_ha1 : a < 1 / 2) (k : ℕ) :
    0 < nuA a k := by
  have hgamma : 0 < gammaC := by
    have hs : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [gammaC]
    linarith
  have hden : 0 < gammaC + 2 * a := add_pos hgamma (by linarith)
  have hxi0 : 0 < xi a := div_pos hgamma hden
  have hxi1 : xi a < 1 := by
    rw [xi]
    exact (div_lt_one hden).mpr (by linarith)
  have hZ : 0 < Zbullet := by
    rw [← coe_criticalBlackNormalizer]
    have hQr : 0 < (BGW.RandomMaps.criticalQ 1 : ℝ) := by
      rw [coe_criticalQ_eq]
      exact q_pos (by norm_num)
    have hQ : 0 < BGW.RandomMaps.criticalQ 1 := by exact_mod_cast hQr
    have hprod : 0 < BGW.RandomMaps.criticalBlackNormalizer *
        BGW.RandomMaps.criticalBlackOffspring 0 := by
      rw [← BGW.RandomMaps.criticalQ_eq_normalizer_mul_offspring 0]
      simpa using hQ
    have hpos := pos_of_mul_pos_left hprod BGW.RandomMaps.criticalBlackOffspring_zero_pos.le
    exact_mod_cast hpos
  cases k with
  | zero => exact sub_pos.mpr hxi1
  | succ k =>
      dsimp [nuA, nuJS, muBlack]
      exact mul_pos hxi0 (div_pos (q_pos (Nat.succ_pos k)) hZ)

/-- The tilted offspring coefficients are nonnegative. -/
theorem nuTilde_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (k : ℕ) :
    0 ≤ nuTilde a k := by
  exact div_nonneg
    (mul_nonneg (nuA_nonneg_aux ha0 ha1 k) (pow_nonneg (Proofs.TiltParamSpec.main ha0 ha1).1.le k))
    (genFunA_tilt_pos ha0 ha1).le

private theorem nuTilde_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (k : ℕ) :
    0 < nuTilde a k := by
  exact div_pos
    (mul_pos (nuA_pos_aux ha0 ha1 k)
      (pow_pos (Proofs.TiltParamSpec.main ha0 ha1).1 k))
    (genFunA_tilt_pos ha0 ha1)

/-- The critical tilt as a probability mass function on `ℕ`. -/
def nuTildePMF (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 2) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (nuTilde a k), by
    apply ENNReal.summable.hasSum_iff.2
    rw [← ENNReal.ofReal_tsum_of_nonneg (nuTilde_nonneg ha0 ha1)
      (Proofs.TiltParamSpec.main ha0 ha1).2.2.1.summable,
      (Proofs.TiltParamSpec.main ha0 ha1).2.2.1.tsum_eq, ENNReal.ofReal_one]⟩

@[simp] private theorem nuTildePMF_apply (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (k : ℕ) : nuTildePMF a ha0 ha1 k = ENNReal.ofReal (nuTilde a k) := rfl

/-- Finite positive exponential tilting preserves every size-conditioned Bienaymé law. -/
theorem cond_sizeEvent_eq_of_tilt (μ ν : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c l : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) (hl0 : l ≠ 0)
    (hl : l ≠ ⊤) (h : ∀ k, ν {k} = c * l ^ k * μ {k}) (n : ℕ) :
    (BGW.LocallyFinite.bienaymeLaw ν)[|BGW.LocallyFinite.sizeEvent n] =
      (BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n] := by
  exact BGW.LocallyFinite.cond_sizeEvent_eq_of_tilt μ ν c l h hc0 hc hl0 hl n

private theorem nuTilde_tilt_masses {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : ∀ k, μ {k} = ENNReal.ofReal (nuA a k))
    (k : ℕ) :
    (nuTildePMF a ha0 ha1).toMeasure {k} =
      (ENNReal.ofReal (genFunA a (tiltParam a)))⁻¹ * ENNReal.ofReal (tiltParam a) ^ k * μ {k} := by
  have hl := (Proofs.TiltParamSpec.main ha0 ha1).1.le
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), nuTildePMF_apply, hμ, nuTilde,
    ENNReal.ofReal_div_of_pos (genFunA_tilt_pos ha0 ha1), ENNReal.ofReal_mul (nuA_nonneg_aux ha0 ha1 k),
    ENNReal.ofReal_pow hl]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem cond_sizeEvent_nuTilde {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hμ : ∀ k, μ {k} = ENNReal.ofReal (nuA a k)) (n : ℕ) :
    (BGW.LocallyFinite.bienaymeLaw (nuTildePMF a ha0 ha1).toMeasure)[|BGW.LocallyFinite.sizeEvent n] =
      (BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n] := by
  apply cond_sizeEvent_eq_of_tilt μ (nuTildePMF a ha0 ha1).toMeasure
    (c := (ENNReal.ofReal (genFunA a (tiltParam a)))⁻¹)
    (l := ENNReal.ofReal (tiltParam a))
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (genFunA_tilt_pos ha0 ha1)))
    (ENNReal.ofReal_ne_zero_iff.mpr (Proofs.TiltParamSpec.main ha0 ha1).1)
    ENNReal.ofReal_ne_top
    (nuTilde_tilt_masses ha0 ha1 μ hμ)

private theorem summable_mean_nuTilde {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    Summable (fun k : ℕ => (k : ℝ) * nuTilde a k) := by
  by_contra h
  have hm := (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.1
  rw [nuTildeMean, tsum_eq_zero_of_not_summable h] at hm
  norm_num at hm

private theorem summable_variance_nuTilde {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    Summable (fun k : ℕ => ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k) := by
  by_contra h
  have hv := (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.2
  rw [sigmaTildeSq, tsum_eq_zero_of_not_summable h] at hv
  exact hv.false

private theorem summable_sq_nuTilde {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * nuTilde a k) := by
  have hs := (Proofs.TiltParamSpec.main ha0 ha1).2.2.1
  have hm := (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.1
  have hsum := (summable_variance_nuTilde ha0 ha1).add
    (((summable_mean_nuTilde ha0 ha1).mul_left 2).sub hs.summable)
  apply hsum.congr
  intro k
  rw [hm]
  ring

/-- The first moment of the critical tilt, in PMF form. -/
theorem hasSum_nat_mul_nuTildePMF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    HasSum (fun k : ℕ => (k : ℝ) * (nuTildePMF a ha0 ha1 k).toReal) 1 := by
  have hs : HasSum (fun k : ℕ => (k : ℝ) * nuTilde a k) 1 := by
    rw [← (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.1]
    exact (summable_mean_nuTilde ha0 ha1).hasSum
  refine hs.congr_fun fun k => ?_
  rw [nuTildePMF_apply, ENNReal.toReal_ofReal (nuTilde_nonneg ha0 ha1 k)]

/-- The second moment of the centered step law, in PMF form. -/
theorem hasSum_sq_nuTildePMF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (nuTildePMF a ha0 ha1 k).toReal)
      (sigmaTildeSq a) := by
  have hsummable : Summable (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * nuTilde a k) := by
    apply (summable_variance_nuTilde ha0 ha1).congr
    intro k
    rw [(Proofs.TiltParamSpec.main ha0 ha1).2.2.2.1]
  have hs : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * nuTilde a k)
      (sigmaTildeSq a) := by
    rw [sigmaTildeSq, (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.1]
    exact hsummable.hasSum
  refine hs.congr_fun fun k => ?_
  rw [nuTildePMF_apply, ENNReal.toReal_ofReal (nuTilde_nonneg ha0 ha1 k)]

/-- The even-degree mass of the critical tilt. -/
theorem evenMass_nuTildePMF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    BGW.Looptrees.evenMass (nuTildePMF a ha0 ha1) = nuTildeEven a := by
  rw [BGW.Looptrees.evenMass, Measure.real,
    PMF.toMeasure_apply (nuTildePMF a ha0 ha1)
      (by measurability : MeasurableSet {k : ℕ | Even k}),
    ENNReal.tsum_toReal_eq (fun k => by
      by_cases hk : Even k <;> simp [hk])]
  unfold nuTildeEven
  apply tsum_congr
  intro k
  by_cases hk : Even k
  · have hk' : k ∈ {k : ℕ | Even k} := hk
    rw [Set.indicator_of_mem hk', nuTildePMF_apply,
      ENNReal.toReal_ofReal (nuTilde_nonneg ha0 ha1 k),
      ite_eq_left (Nat.even_iff.mp hk)]
  · have hk' : k ∉ {k : ℕ | Even k} := hk
    rw [Set.indicator_of_notMem hk', ENNReal.toReal_zero,
      ite_eq_right (fun h => hk (Nat.even_iff.mpr h))]

/-- Every positive size is admissible for the critical tilt. -/
theorem bienaymeLaw_nuTildePMF_sizeEvent_ne_zero {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1 / 2) (n : ℕ) :
    BGW.LocallyFinite.bienaymeLaw (nuTildePMF a ha0 ha1).toMeasure
      (BGW.LocallyFinite.sizeEvent (n + 1)) ≠ 0 := by
  rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff]
  refine ⟨BGW.PlaneTree.node (List.replicate n BGW.PlaneTree.leaf), ?_, ?_⟩
  · simp [BGW.PlaneTree.size_node, Nat.add_comm]
  · rw [BGW.PlaneTree.weight_ne_zero_iff]
    intro d _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d), nuTildePMF_apply]
    exact ENNReal.ofReal_ne_zero_iff.mpr (nuTilde_pos ha0 ha1 d)

private theorem critical_nuTildePMF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    IsCritical (nuTildePMF a ha0 ha1) := by
  unfold IsCritical
  have heq : (fun k : ℕ => (k : ℝ≥0∞) * nuTildePMF a ha0 ha1 k) =
      fun k : ℕ => ENNReal.ofReal ((k : ℝ) * nuTilde a k) := by
    funext k
    rw [nuTildePMF_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (Nat.cast_nonneg k) (nuTilde_nonneg ha0 ha1 k))
    (summable_mean_nuTilde ha0 ha1), ← nuTildeMean,
    (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.1, ENNReal.ofReal_one]

private theorem nondegenerate_nuTildePMF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    nuTildePMF a ha0 ha1 1 ≠ 1 := by
  intro hone
  have hsupport := ((nuTildePMF a ha0 ha1).apply_eq_one_iff 1).mp hone
  have hzero : ∀ k : ℕ, nuTilde a k = if k = 1 then nuTilde a 1 else 0 := by
    intro k
    by_cases hk : k = 1
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hmass : nuTildePMF a ha0 ha1 k = 0 :=
        ((nuTildePMF a ha0 ha1).apply_eq_zero_iff k).2 (by simp [hsupport, hk])
      rw [nuTildePMF_apply, ENNReal.ofReal_eq_zero] at hmass
      exact le_antisymm hmass (nuTilde_nonneg ha0 ha1 k)
  have hvar := (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.2
  rw [sigmaTildeSq] at hvar
  have hsum : (∑' k : ℕ, ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k) = 0 := by
    calc
      _ = ∑' _k : ℕ, (0 : ℝ) := by
        apply tsum_congr
        intro k
        have hm := (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.1
        by_cases hk : k = 1
        · subst k
          simp [hm]
        · rw [hzero k]
          simp [hk]
      _ = 0 := tsum_zero
  rw [hsum] at hvar
  exact hvar.false

private theorem memLp_two_nuTildePMF {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    MemLp (fun j : ℕ => (j : ℝ)) 2 (nuTildePMF a ha0 ha1).toMeasure := by
  refine (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnn : 0 ≤ᵐ[(nuTildePMF a ha0 ha1).toMeasure] fun k : ℕ => (k : ℝ) ^ 2 :=
    ae_of_all _ fun k => sq_nonneg (k : ℝ)
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), nuTildePMF_apply]
  have heq : (fun k : ℕ => ENNReal.ofReal ((k : ℝ) ^ 2) * ENNReal.ofReal (nuTilde a k)) =
      fun k : ℕ => ENNReal.ofReal ((k : ℝ) ^ 2 * nuTilde a k) := by
    funext (k : ℕ)
    exact (ENNReal.ofReal_mul (sq_nonneg (k : ℝ))).symm
  rw [heq]
  exact (summable_sq_nuTilde ha0 ha1).tsum_ofReal_lt_top

private theorem variance_stepLaw_nuTilde {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    BGW.Probability.RandomWalk.variance (stepLaw (nuTildePMF a ha0 ha1)) = sigmaTildeSq a := by
  rw [BGW.Probability.RandomWalk.variance, mean_stepLaw (critical_nuTildePMF ha0 ha1)]
  simp only [sub_zero]
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hcenter : MemLp (fun k : ℕ => (k : ℝ) - 1) 2 (nuTildePMF a ha0 ha1).toMeasure :=
    (memLp_two_nuTildePMF ha0 ha1).sub (memLp_const 1)
  rw [PMF.integral_eq_tsum _ _ hcenter.integrable_sq]
  unfold sigmaTildeSq
  rw [(Proofs.TiltParamSpec.main ha0 ha1).2.2.2.1]
  apply tsum_congr
  intro k
  rw [nuTildePMF_apply, ENNReal.toReal_ofReal (nuTilde_nonneg ha0 ha1 k)]
  simp only [smul_eq_mul]
  ring

theorem stableDomain_nuTilde {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    StableDomain (nuTildePMF a ha0 ha1) 2 (norming (stepLaw (nuTildePMF a ha0 ha1)) 2) := by
  exact stableDomain_norming_finiteVariance (critical_nuTildePMF ha0 ha1)
    (nondegenerate_nuTildePMF ha0 ha1) (memLp_two_nuTildePMF ha0 ha1)

theorem natCast_div_norming_sq_nuTilde {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (n : ℕ)
    (hn : 1 ≤ n) :
    (n : ℝ) / (norming (stepLaw (nuTildePMF a ha0 ha1)) 2 n) ^ 2 = 2 / sigmaTildeSq a := by
  have hfin := (BGW.StableTrees.Scalar.memLp_step_of_memLp_offspring
    (memLp_two_nuTildePMF ha0 ha1)).integrable_sq
  rw [norming_eq_sqrt_variance hfin, variance_stepLaw_nuTilde,
    Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.2.le) (by norm_num))]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hσ0 : sigmaTildeSq a ≠ 0 := (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.2.ne'
  field_simp

theorem Ca_eq_of_lt_half {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    Ca a = Real.sqrt (sigmaTildeSq a) / 2 + nuTildeEven a / (2 * Real.sqrt (sigmaTildeSq a)) := by
  have hσ : 0 < sigmaTildeSq a := (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.2
  have hs : 0 < Real.sqrt (sigmaTildeSq a) := Real.sqrt_pos.mpr hσ
  rw [Ca, ite_eq_right (not_lt_of_ge ha1.le), ite_eq_left ha1]
  field_simp [hs.ne']
  nlinarith [Real.sq_sqrt hσ.le]

end PercolationLooptrees.Proofs.Tilting
