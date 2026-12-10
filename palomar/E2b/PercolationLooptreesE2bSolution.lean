module

public import PercolationLooptrees.Statements.Section1
public import PercolationLooptrees.Statements.Section4

/-!
# Palomar Solution: Theorem 1.2 (ii)

Exports the compared statements (proved in `PercolationLooptrees.Statements`), the library pins
`Looptrees.Proofs.Corollary1_3.tendsto_dissectionGHLaw_seq`, `exposedVertexCount_some_ofRaw`,
`ScaledMetric.dist_toScaled`, and proves the pin `dist_connectedMetricSpace` below. Does not import
the Challenge.
-/

public section

namespace PercolationLooptrees.Palomar

open MeasureTheory Filter Topology Asymptotics in
/-- Satisfiability of `Corollary1_3.tendsto_dissectionGHLaw_seq` at `α = 3/2`: the law with tail
`μ([k, ∞)) = max(k, 2)^{−3/2} / S` for `k ≥ 1`, where `S = Σ_{k ≥ 1} max(k, 2)^{−3/2}` (so that
`μ 1 = 0` and the mean `Σ_{k ≥ 1} μ([k, ∞))` is `1`); the polygon sizes `q` are extracted from
`Corollary1_3.frequently_admissible`. -/
theorem exists_admissible_offspring_looptree :
    ∃ (μ : PMF ℕ) (c : ℝ), 0 < c ∧ μ 1 = 0 ∧ BGW.LocallyFinite.offspringMean μ.toMeasure = 1 ∧
      ((fun k : ℕ => (μ.toMeasure (Set.Ici k)).toReal) ~[atTop]
        fun k : ℕ => c * (k : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
        ∀ k, 2 ≤ q k ∧ 0 < BGW.Combinatorics.Dissection.dissectionNormalizer μ (q k) := by
  -- `s k = max(k, 2)^{−3/2}`
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun k => ((max k 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hs_pos : ∀ k, 0 < s k := fun k => by
    rw [hs]; exact Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hs_anti : ∀ k, s (k + 1) ≤ s k := fun k => by
    rw [hs]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 (by omega))
      (Nat.cast_le.2 (max_le_max (Nat.le_succ k) le_rfl)) (by norm_num)
  have hs_eq : ∀ k, 2 ≤ k → s k = (k : ℝ) ^ (-(3 / 2 : ℝ)) := fun k hk => by
    rw [hs]; simp only [max_eq_left hk]
  have hs12 : s 1 = s 2 := by simp only [hs, show max 1 2 = 2 from rfl, max_self]
  have hs_summ : Summable s := by
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.summable_nat_rpow.2 (by norm_num)
    refine (summable_nat_add_iff 2).1 (((summable_nat_add_iff 2).2 h1).congr fun n => ?_)
    exact (hs_eq (n + 2) (by omega)).symm
  have hS_summ : Summable fun k => s (k + 1) := (summable_nat_add_iff 1).2 hs_summ
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' k, s (k + 1) := ⟨_, rfl⟩
  have hS_ge : s 1 ≤ S := by
    rw [hS]
    exact hS_summ.le_tsum 0 (fun j _ => (hs_pos _).le)
  have hS_pos : 0 < S := lt_of_lt_of_le (hs_pos 1) hS_ge
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / S := ⟨_, rfl⟩
  have ha_pos : 0 < a := by rw [ha]; exact one_div_pos.2 hS_pos
  have haS : a * S = 1 := by rw [ha]; exact one_div_mul_cancel hS_pos.ne'
  -- the tail `T k = μ([k, ∞))`
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun k => if k = 0 then 1 else a * s k := ⟨_, rfl⟩
  have hT0 : T 0 = 1 := by rw [hT]; simp
  have hTs : ∀ k, k ≠ 0 → T k = a * s k := fun k hk => by rw [hT]; simp [hk]
  have hT_nonneg : ∀ k, 0 ≤ T k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hT0]; exact zero_le_one
    · rw [hTs k hk.ne']; exact mul_nonneg ha_pos.le (hs_pos k).le
  have hT_anti : ∀ k, T (k + 1) ≤ T k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · show T 1 ≤ T 0
      rw [hT0, hTs 1 one_ne_zero]
      calc a * s 1 ≤ a * S := mul_le_mul_of_nonneg_left hS_ge ha_pos.le
        _ = 1 := haS
    · rw [hTs (k + 1) (by omega), hTs k hk.ne']
      exact mul_le_mul_of_nonneg_left (hs_anti k) ha_pos.le
  have hT_ev : (fun k : ℕ => a * (k : ℝ) ^ (-(3 / 2 : ℝ))) =ᶠ[atTop] T := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [hTs k (by omega), hs_eq k hk]
  have hT_lim : Tendsto T atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul a
    rw [mul_zero] at h
    exact h.congr' hT_ev
  have htel : ∀ k, HasSum (fun i => T (i + k) - T (i + k + 1)) (T k) := by
    intro k
    have hps : ∀ n, ∑ i ∈ Finset.range n, (T (i + k) - T (i + k + 1)) = T k - T (n + k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show n + 1 + k = n + k + 1 by omega]
        ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.2 (hT_anti _))]
    simp_rw [hps]
    simpa using tendsto_const_nhds.sub (hT_lim.comp (tendsto_add_atTop_nat k))
  -- the law
  have hf : HasSum (fun k => ENNReal.ofReal (T k - T (k + 1))) 1 := by
    have h := htel 0
    simp only [add_zero] at h
    rw [hT0] at h
    have h' := (ENNReal.summable (f := fun k => ENNReal.ofReal (T k - T (k + 1)))).hasSum
    rwa [← ENNReal.ofReal_tsum_of_nonneg (fun k => sub_nonneg.2 (hT_anti k)) h.summable, h.tsum_eq,
      ENNReal.ofReal_one] at h'
  let μ : PMF ℕ := ⟨fun k => ENNReal.ofReal (T k - T (k + 1)), hf⟩
  have hμk : ∀ k, μ k = ENNReal.ofReal (T k - T (k + 1)) := fun k => rfl
  have hIci : ∀ k, μ.toMeasure (Set.Ici k) = ENNReal.ofReal (T k) := by
    intro k
    rw [PMF.toMeasure_apply_eq_tsum,
      ← Summable.sum_add_tsum_nat_add' (f := (Set.Ici k).indicator ⇑μ) (k := k) ENNReal.summable]
    have h1 : ∑ i ∈ Finset.range k, (Set.Ici k).indicator (⇑μ) i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp [show ¬ k ≤ i by omega]
    have h2 : ∀ i, (Set.Ici k).indicator (⇑μ) (i + k) = ENNReal.ofReal (T (i + k) - T (i + k + 1)) :=
      fun i => by rw [Set.indicator_of_mem (by simp)]; rfl
    rw [h1, zero_add, tsum_congr h2,
      ← ENNReal.ofReal_tsum_of_nonneg (fun i => sub_nonneg.2 (hT_anti _)) (htel k).summable,
      (htel k).tsum_eq]
  have hμ1 : μ 1 = 0 := by
    rw [hμk]
    show ENNReal.ofReal (T 1 - T 2) = 0
    rw [hTs 1 one_ne_zero, hTs 2 two_ne_zero, hs12, sub_self, ENNReal.ofReal_zero]
  have hmean : BGW.LocallyFinite.offspringMean μ.toMeasure = 1 := by
    have hlin : ∀ f : ℕ → ENNReal, ∫⁻ k, f k ∂μ.toMeasure = ∑' k, f k * μ k := by
      intro f
      rw [lintegral_countable']
      exact tsum_congr fun k => by rw [PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)]
    have hkμ : ∀ k : ℕ, (k : ENNReal) * μ k = ∑' j : ℕ, if j < k then μ k else 0 := by
      intro k
      rw [tsum_eq_sum (s := Finset.range k) ?_]
      · rw [Finset.sum_congr rfl (g := fun _ => μ k) (fun j hj => by simp [Finset.mem_range.1 hj]),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro j hj
        rw [Finset.mem_range] at hj
        simp [hj]
    have hTsumm : Summable fun j => T (j + 1) :=
      (hS_summ.mul_left a).congr fun j => (hTs (j + 1) (Nat.succ_ne_zero j)).symm
    have hTsum1 : ∑' j, T (j + 1) = 1 := by
      rw [tsum_congr fun j => hTs (j + 1) (Nat.succ_ne_zero j), tsum_mul_left, ← hS, haS]
    show ∫⁻ k : ℕ, (k : ENNReal) ∂μ.toMeasure = 1
    calc ∫⁻ k : ℕ, (k : ENNReal) ∂μ.toMeasure = ∑' k : ℕ, (k : ENNReal) * μ k := hlin _
      _ = ∑' k : ℕ, ∑' j : ℕ, if j < k then μ k else 0 := tsum_congr hkμ
      _ = ∑' j : ℕ, ∑' k : ℕ, if j < k then μ k else 0 := ENNReal.tsum_comm
      _ = ∑' j : ℕ, ENNReal.ofReal (T (j + 1)) := tsum_congr fun j => by
        rw [← hIci (j + 1), PMF.toMeasure_apply_eq_tsum]
        refine tsum_congr fun k => ?_
        rw [Set.indicator_apply]
        simp only [Set.mem_Ici]
        split_ifs <;> first | rfl | omega
      _ = ENNReal.ofReal (∑' j : ℕ, T (j + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => hT_nonneg _) hTsumm).symm
      _ = 1 := by rw [hTsum1, ENNReal.ofReal_one]
  refine ⟨μ, a, ha_pos, hμ1, hmean, ?_, ?_⟩
  · refine IsEquivalent.refl.congr_left ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [hIci, ENNReal.toReal_ofReal (hT_nonneg k), hTs k (by omega), hs_eq k hk]
  · obtain ⟨φ, hφm, hφ⟩ := Filter.extraction_of_frequently_atTop
      (Looptrees.Proofs.Corollary1_3.frequently_admissible hμ1 hmean)
    exact ⟨φ, hφm.tendsto_atTop, hφ⟩

/-- The path metric of a connected graph has distance `G.dist`. -/
theorem dist_connectedMetricSpace {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (x y : V) :
    @dist V hG.metricSpace.toDist x y = (G.dist x y : ℝ) := rfl

end PercolationLooptrees.Palomar
