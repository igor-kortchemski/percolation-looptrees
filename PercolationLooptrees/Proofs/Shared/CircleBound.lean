module

public import PercolationLooptrees.Defs.ScalingLimits
public import BGW.Looptrees.CircleLimit
public import BGW.MetricMeasure.ScaledGHDist
public import BGW.Looptrees.BrownianLooptreeAuxScaling
public import BGW.Looptrees.Contracted
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Deterministic circle bounds and convergence to a constant

This module collects the scaling and approximation estimates used for the supercritical case of
Theorem 1.2, together with the elementary criterion for convergence in distribution to a Dirac
mass on varying probability spaces.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees MeasureTheory Filter Topology GromovHausdorff
open scoped BoundedContinuousFunction

namespace PercolationLooptrees.Proofs.CircleBound

/-- The project's real-valued `ghScale` computes on any compact representative. -/
theorem ghScale_toGHSpace' (c : ℝ) (hc : 0 < c) (X : Type) [MetricSpace X] [CompactSpace X]
    [Nonempty X] : ghScale c (toGHSpace X) =
      toGHSpace (BGW.MetricMeasure.ScaledMetric ⟨c, hc⟩ X) := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (toGHSpace X).toGHSpace_rep
  simp only [ghScale, hc, ↓reduceDIte]
  exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
    ⟨BGW.MetricMeasure.ScaledMetric.isometryEquiv ⟨c, hc⟩ e⟩

/-- Gromov--Hausdorff distance contracts by the scale factor under `ghScale`. -/
theorem dist_ghScale_toGHSpace_le' (c : ℝ) (hc : 0 < c) (X Y : Type) [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    dist (ghScale c (toGHSpace X)) (ghScale c (toGHSpace Y)) ≤
      c * GromovHausdorff.ghDist X Y := by
  rw [ghScale_toGHSpace' c hc X, ghScale_toGHSpace' c hc Y]
  change ghDist (BGW.MetricMeasure.ScaledMetric ⟨c, hc⟩ X)
    (BGW.MetricMeasure.ScaledMetric ⟨c, hc⟩ Y) ≤ c * ghDist X Y
  exact BGW.Looptrees.BrownianLooptreeGluing.ghDist_scaled_le (X := X) (Y := Y) ⟨c, hc⟩

private theorem tailLoopPrimeGH_eq_ghScale (τ : BGW.PlaneTree) {n : ℕ} (hn : 0 < n) :
    BGW.Looptrees.tailLoopPrimeGH n τ =
      ghScale ((n : ℝ)⁻¹) (toGHSpace (BGW.Looptrees.LoopPrimePoint τ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnmax : max (n : ℝ) 1 = n := max_eq_left (by exact_mod_cast hn)
  rw [BGW.Looptrees.tailLoopPrimeGH, ghScale_toGHSpace' _ (inv_pos.mpr hnR)]
  apply congrArg (fun d : Set.Ioi (0 : ℝ) =>
    toGHSpace (BGW.MetricMeasure.ScaledMetric d (BGW.Looptrees.LoopPrimePoint τ)))
  apply Subtype.ext
  simp [hnmax, one_div]

/-- The normalized contracted looptree is within the displayed deterministic error of its
comparison circle. -/
theorem dist_ghScale_contractedGH_circleGH_le (τ : BGW.PlaneTree) {n : ℕ} (hn : 0 < n) :
    dist (ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH τ))
        (BGW.Looptrees.circleGH (((τ.maxDegree : ℝ) + 1) / (n : ℝ))) ≤
      (2 * (τ.treeHeight : ℝ) +
        (BGW.Looptrees.largestDetachedSize τ
          ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ : ℝ) + 1 / 2) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnR
  calc
    dist (ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH τ))
        (BGW.Looptrees.circleGH (((τ.maxDegree : ℝ) + 1) / (n : ℝ))) ≤
      dist (ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH τ))
          (ghScale ((n : ℝ)⁻¹) (toGHSpace (BGW.Looptrees.LoopPrimePoint τ))) +
        dist (ghScale ((n : ℝ)⁻¹) (toGHSpace (BGW.Looptrees.LoopPrimePoint τ)))
          (BGW.Looptrees.circleGH (((τ.maxDegree : ℝ) + 1) / (n : ℝ))) := dist_triangle _ _ _
    _ ≤ (n : ℝ)⁻¹ * (2 * (τ.treeHeight : ℝ)) +
        ((BGW.Looptrees.largestDetachedSize τ
          ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ : ℝ) + 1 / 2) / (n : ℝ) := by
      apply add_le_add
      · rw [BGW.RandomMaps.contractedGH_eq_toGHSpace, dist_comm
          (ghScale ((n : ℝ)⁻¹) (toGHSpace (BGW.Looptrees.ContractedLoopPoint τ)))
          (ghScale ((n : ℝ)⁻¹) (toGHSpace (BGW.Looptrees.LoopPrimePoint τ)))]
        exact (dist_ghScale_toGHSpace_le' _ hc _ _).trans
          (mul_le_mul_of_nonneg_left (ghDist_loopPrime_contracted_le τ) hc.le)
      · rw [← tailLoopPrimeGH_eq_ghScale τ hn]
        exact dist_tailLoopPrimeGH_circleGH_le τ hn
    _ = _ := by
      field_simp
      ring

private theorem integral_sub_const_le {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {F : Ω → E} (hF : Measurable F)
    (f : E →ᵇ ℝ) {x : E} {δ η : ℝ} (hη : 0 ≤ η)
    (hcont : ∀ y, dist y x ≤ δ → ‖f y - f x‖ ≤ η) :
    |(∫ ω, f (F ω) ∂P) - f x| ≤
      η + 2 * ‖f‖ * P.real {ω | δ < dist (F ω) x} := by
  let A := {ω | δ < dist (F ω) x}
  have hdist : Measurable (fun ω => dist (F ω) x) :=
    (continuous_id.dist continuous_const).measurable.comp hF
  have hA : MeasurableSet A := measurableSet_lt measurable_const hdist
  have hIntF : Integrable (fun ω => f (F ω)) P :=
    Integrable.of_bound (f.continuous.measurable.comp hF).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω => f.norm_coe_le_norm (F ω))
  have hI : Integrable (fun ω => η + A.indicator (fun _ => 2 * ‖f‖) ω) P :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have hpt (ω : Ω) : ‖f (F ω) - f x‖ ≤ η + A.indicator (fun _ => 2 * ‖f‖) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have hb : ‖f (F ω) - f x‖ ≤ 2 * ‖f‖ := by
        simpa only [dist_eq_norm] using f.dist_le_two_norm (F ω) x
      exact hb.trans (le_add_of_nonneg_left hη)
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact hcont (F ω) (le_of_not_gt hω)
  have heq : (∫ ω, f (F ω) ∂P) - f x = ∫ ω, (f (F ω) - f x) ∂P := by
    rw [integral_sub hIntF (integrable_const _), integral_const]
    simp
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∫ ω, (f (F ω) - f x) ∂P‖ ≤ ∫ ω, ‖f (F ω) - f x‖ ∂P :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (η + A.indicator (fun _ => 2 * ‖f‖) ω) ∂P :=
      integral_mono (hIntF.sub (integrable_const _)).norm hI hpt
    _ = η + 2 * ‖f‖ * P.real A := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
        integral_indicator_const _ hA, integral_const]
      simp [smul_eq_mul, mul_comm]

/-- Random variables whose probability of being away from a fixed point tends to zero converge in
distribution to the Dirac mass at that point. -/
theorem convergesInDistribution_dirac_of_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : (n : ℕ) → Measure (Ω n)) (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    {F : (n : ℕ) → Ω n → E} (hF : ∀ n, Measurable (F n)) {x : E}
    (h : ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε < dist (F n ω) x}) atTop (𝓝 0)) :
    ConvergesInDistribution (fun n => (P n).map (F n)) (Measure.dirac x) := by
  rw [ConvergesInDistribution]
  intro f
  rw [integral_dirac' f x f.continuous.stronglyMeasurable]
  have hmap (n : ℕ) : (∫ y, f y ∂(P n).map (F n)) = ∫ ω, f (F n ω) ∂P n :=
    integral_map (hF n).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [hmap]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 4) (by positivity)
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  have hcont' (y : E) (hy : dist y x ≤ d) : ‖f y - f x‖ ≤ ε / 4 := by
    have hy' : dist y x < δ := hy.trans_lt (by simp [d, hδ])
    simpa only [dist_eq_norm] using (hcont hy').le
  have htail : Tendsto (fun n => 2 * ‖f‖ * (P n).real {ω | d < dist (F n ω) x})
      atTop (𝓝 0) := by
    simpa using (h d hd).const_mul (2 * ‖f‖)
  have htail' : ∀ᶠ n in atTop, 2 * ‖f‖ * (P n).real {ω | d < dist (F n ω) x} < ε / 4 := by
    apply htail.eventually_lt_const
    positivity
  filter_upwards [hP, htail'] with n hnP hntail
  let _ : IsProbabilityMeasure (P n) := hnP
  have hb := integral_sub_const_le (P n) (hF n) f (by positivity) hcont'
  exact hb.trans_lt (by linarith)

end PercolationLooptrees.Proofs.CircleBound
