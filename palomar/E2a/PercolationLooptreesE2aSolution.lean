module

public import PercolationLooptrees.Statements.Section1
public import PercolationLooptrees.Statements.Section4

/-!
# Palomar Solution: Theorem 1.2 (i), (iii)

Exports the compared statements (proved in `PercolationLooptrees.Statements`), the library pins
`clockwiseDissection_gh_tendsto`, `exposedVertexCount_some_ofRaw`, `ScaledMetric.dist_toScaled`,
and proves the pins `scaledCrtGHLaw_eq_map_ghScale` and `dist_connectedMetricSpace` below. Does not
import the Challenge.
-/

open MeasureTheory GromovHausdorff

public section

namespace PercolationLooptrees.Palomar

/-- `c · 𝒯_𝐞` is `𝒯_𝐞` with distances multiplied by `c`. -/
theorem scaledCrtGHLaw_eq_map_ghScale (c : ℝ) (hc : 0 < c) (h1 : (0 : ℝ) < 1) :
    (BGW.Combinatorics.Dissection.scaledCrtGHLaw c hc : Measure GHSpace) =
      (BGW.Combinatorics.Dissection.scaledCrtGHLaw 1 h1 : Measure GHSpace).map (ghScale c) := by
  have key : ∀ e : C(unitInterval, ℝ),
      BGW.ContinuumTrees.Coding.forgetToGH (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (c • e)) =
        ghScale c (BGW.ContinuumTrees.Coding.forgetToGH
          (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace ((1 : ℝ) • e))) := by
    intro e
    rw [one_smul, BGW.ContinuumTrees.Coding.underlyingGH_forgetRoot_rootedMeasuredGHSpace,
      BGW.ContinuumTrees.Coding.underlyingGH_forgetRoot_rootedMeasuredGHSpace,
      PercolationLooptrees.Proofs.CircleBound.ghScale_toGHSpace' c hc,
      GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv]
    have hiso := BGW.ContinuumTrees.Coding.isometry_scalingMap_ofScaled e c hc
    refine ⟨(IsometryEquiv.mk (Equiv.ofBijective _ ⟨hiso.injective, ?_⟩) hiso).symm⟩
    intro y
    obtain ⟨x, rfl⟩ := BGW.ContinuumTrees.Coding.scalingMap_surjective e c hc.le y
    exact ⟨BGW.MetricMeasure.ScaledMetric.toScaled ⟨c, hc⟩ x, rfl⟩
  have hf : Measurable fun e : C(unitInterval, ℝ) =>
      BGW.ContinuumTrees.Coding.forgetToGH (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace ((1 : ℝ) • e)) :=
    (BGW.ContinuumTrees.Coding.continuous_forgetToGH.comp
      (BGW.ContinuumTrees.Coding.continuous_rootedMeasuredGHSpace.comp
        (continuous_const_smul (1 : ℝ)))).measurable
  have hg : Measurable (ghScale c) := (PercolationLooptrees.continuous_ghScale c).measurable
  have hfun : (fun e : C(unitInterval, ℝ) =>
      BGW.ContinuumTrees.Coding.forgetToGH (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace (c • e))) =
      ghScale c ∘ fun e : C(unitInterval, ℝ) =>
        BGW.ContinuumTrees.Coding.forgetToGH (BGW.ContinuumTrees.Coding.rootedMeasuredGHSpace ((1 : ℝ) • e)) :=
    funext key
  rw [BGW.Combinatorics.Dissection.scaledCrtGHLaw_eq_map c hc,
    BGW.Combinatorics.Dissection.scaledCrtGHLaw_eq_map 1 h1]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [hfun]
  exact (Measure.map_map hg hf).symm

open Filter Topology in
/-- Satisfiability of `clockwiseDissection_gh_tendsto`: the offspring law of uniform dissections,
`geometricTailOffspring c` (`μ 0 = (1 − 2c)/(1 − c)`, `μ 1 = 0`, `μ (k + 2) = c^{k+1}`) at the
critical parameter `c = 1 − √2/2`, along `q k = k + 2`. -/
theorem exists_admissible_offspring_crt :
    ∃ μ : PMF ℕ, BGW.LocallyFinite.offspringMean μ.toMeasure = 1 ∧ μ 1 = 0 ∧
      (∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) ∧
      ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧ (∀ k, 2 ≤ q k) ∧
        ∀ k, 0 < BGW.Combinatorics.Dissection.clockwiseDissectionNormalizer μ (q k) := by
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 - Real.sqrt 2 / 2 := ⟨_, rfl⟩
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs2' : Real.sqrt 2 < 2 := by nlinarith
  have hc : c ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by rw [hc_def]; linarith, by rw [hc_def]; linarith⟩
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c < 1 := by linarith [hc.2]
  have h1c : 1 - c = Real.sqrt 2 / 2 := by rw [hc_def]; ring
  have hcne : c ≠ 0 := hc.1.ne'
  have hsne : Real.sqrt 2 ≠ 0 := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : PMF ℕ, μ = BGW.Combinatorics.Dissection.geometricTailOffspring hc := ⟨_, rfl⟩
  have h0 : μ 0 = ENNReal.ofReal ((1 - 2 * c) / (1 - c)) := by
    rw [hμ]; exact BGW.Combinatorics.Dissection.geometricTailOffspring_zero hc
  have h1 : μ 1 = 0 := by rw [hμ]; exact BGW.Combinatorics.Dissection.geometricTailOffspring_one hc
  have h2 : ∀ k, μ (k + 2) = ENNReal.ofReal (c ^ (k + 1)) := by
    rw [hμ]; exact BGW.Combinatorics.Dissection.geometricTailOffspring_add_two hc
  have hlin : ∀ f : ℕ → ENNReal, ∫⁻ k, f k ∂μ.toMeasure = ∑' k, f k * μ k := by
    intro f
    rw [lintegral_countable']
    exact tsum_congr fun k => by rw [PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)]
  refine ⟨μ, ?_, h1, ?_, fun k => k + 2, tendsto_add_atTop_nat 2, fun k => Nat.le_add_left 2 k,
    fun k => ?_⟩
  · -- the mean: `∑ (k + 2) c^{k+1} = c · c/(1 − c)² + 2c/(1 − c) = 1`
    have hreal : HasSum (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * c ^ (k + 1)) 1 := by
      have hg := hasSum_geometric_of_lt_one hc0 hc1
      have hn : HasSum (fun n : ℕ => (n : ℝ) * c ^ n) (c / (1 - c) ^ 2) :=
        hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1)
      have hsum := (hn.mul_left c).add (hg.mul_left (2 * c))
      have hsq : (1 - c) ^ 2 = 1 / 2 := by rw [h1c, div_pow, hs2]; norm_num
      have hinv : (1 - c)⁻¹ = Real.sqrt 2 := by
        rw [h1c, inv_div]
        field_simp
        nlinarith [hs2, hs0]
      rw [hsq, hinv] at hsum
      convert hsum using 1
      · funext k; push_cast; ring
      · rw [hc_def]; linear_combination (1 / 2 : ℝ) * hs2
    have hreal' : HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1 := by
      refine (hasSum_nat_add_iff' 2).mp ?_
      convert hreal using 1
      · funext n
        show ((n + 2 : ℕ) : ℝ) * (μ (n + 2)).toReal = ((n + 2 : ℕ) : ℝ) * c ^ (n + 1)
        rw [h2, ENNReal.toReal_ofReal (pow_nonneg hc0 _)]
      · simp [Finset.sum_range_succ, h1]
    have hterm : ∀ k : ℕ, (k : ENNReal) * μ k = ENNReal.ofReal ((k : ℝ) * (μ k).toReal) := by
      intro k
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (PMF.apply_ne_top μ k)]
    show ∫⁻ k : ℕ, (k : ENNReal) ∂μ.toMeasure = 1
    rw [hlin, tsum_congr hterm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
        hreal'.summable, hreal'.tsum_eq, ENNReal.ofReal_one]
  · -- an exponential moment: `t = log 2`, as `2c < 1`
    refine ⟨Real.log 2, Real.log_pos one_lt_two, ?_⟩
    have hexp : ∀ k : ℕ, Real.exp (Real.log 2 * k) = 2 ^ k := by
      intro k; rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
    have h2c : 2 * c < 1 := by linarith [hc.2]
    have hsumm : Summable fun k : ℕ => (2 * c) ^ k / c :=
      (hasSum_geometric_of_lt_one (by positivity) h2c).summable.div_const c
    have hbound : ∀ k : ℕ, ENNReal.ofReal (Real.exp (Real.log 2 * k)) * μ k ≤
        ENNReal.ofReal ((2 * c) ^ k / c) := by
      intro k
      rw [hexp k]
      match k with
      | 0 =>
        rw [h0, pow_zero, pow_zero, ENNReal.ofReal_one, one_mul]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_div_iff₀ (by linarith) hc.1]
        nlinarith [hc.1, hc.2]
      | 1 => rw [h1, mul_zero]; exact zero_le
      | k + 2 =>
        rw [h2 k, ← ENNReal.ofReal_mul (p := (2 : ℝ) ^ (k + 2)) (by positivity)]
        apply le_of_eq
        congr 1
        field_simp
        ring
    refine ⟨?_, ?_⟩
    · exact (measurable_of_countable _).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun k => (Real.exp_pos _).le), hlin]
      calc ∑' k : ℕ, ENNReal.ofReal (Real.exp (Real.log 2 * k)) * μ k
          ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * c) ^ k / c) := ENNReal.tsum_le_tsum hbound
        _ = ENNReal.ofReal (∑' k : ℕ, (2 * c) ^ k / c) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
  · rw [BGW.Combinatorics.Dissection.clockwiseDissectionNormalizer_eq, hμ]
    exact BGW.Combinatorics.Dissection.dissectionNormalizer_geometricTailOffspring_pos hc
      (Nat.le_add_left 2 k)

/-- The path metric of a connected graph has distance `G.dist`. -/
theorem dist_connectedMetricSpace {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (x y : V) :
    @dist V hG.metricSpace.toDist x y = (G.dist x y : ℝ) := rfl

end PercolationLooptrees.Palomar
