module

public import PercolationLooptrees.Proofs.Shared.Tilting
public import PercolationLooptrees.Proofs.Shared.HullTreeLaw
public import BGW.StableTrees.BrownianPair
public import BGW.Combinatorics.Dissection.GaussianLimit
public import BGW.ContinuumTrees.CodingGHCompat
public import PercolationLooptrees.Proofs.Shared.ContractedGaussian

/-!
# Helpers for `PercolationLooptrees.theorem_1_2_subcritical`

The exact constant for the Brownian coding law, and the reduction of Theorem 1.2 (iii) to the
hull-law identification and the tree-level limit.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees GromovHausdorff
open scoped ENNReal ProbabilityTheory

namespace PercolationLooptrees.Proofs.Theorem12Subcritical

open PercolationLooptrees

/-- Coding the height coordinate of `excLaw 2` at scale `b` gives the `b * √2` CRT law. -/
theorem excLaw_two_map_coding_eq (b : ℝ) (hb : 0 < b) :
    ((BGW.StableTrees.excLaw 2 : Measure _).map
        (fun p : D 1 ℝ × C(unitInterval, ℝ) =>
          toGHSpace (BGW.ContinuumTrees.Coding.Space (b • p.2))) : Measure GHSpace) =
      (BGW.Combinatorics.Dissection.scaledCrtGHLaw (b * Real.sqrt 2) (by positivity) :
        Measure GHSpace) := by
  have hF : Measurable (fun p : D 1 ℝ × C(unitInterval, ℝ) =>
      toGHSpace (Coding.Space (b • p.2))) := by
    exact (Coding.continuous_forgetToGH.comp
      ((Coding.continuous_rootedMeasuredGHSpace.comp (continuous_id.const_smul b)).comp
        continuous_snd)).measurable
  rw [BGW.StableTrees.BrownianIdentification.excLaw_two]
  change Measure.map (fun p : D 1 ℝ × C(unitInterval, ℝ) =>
      toGHSpace (Coding.Space (b • p.2)))
    (Measure.map (fun e : C(unitInterval, ℝ) =>
      (BGW.Skorokhod.ofContinuous (T := 1) (Real.sqrt 2 • e), Real.sqrt 2 • e))
      BGW.ContinuumTrees.VervaatBridge.law) = _
  rw [Measure.map_map hF BGW.StableTrees.BrownianIdentification.measurable_sqrtTwoPair,
    BGW.Combinatorics.Dissection.scaledCrtGHLaw_eq_map]
  congr 1
  funext e
  change toGHSpace (Coding.Space (b • (Real.sqrt 2 • e))) =
    Coding.forgetToGH (Coding.rootedMeasuredGHSpace ((b * Real.sqrt 2) • e))
  rw [smul_smul]
  rfl

/-- Theorem 1.2 (iii), reduced to the hull law and the contracted-tree limit. -/
theorem theorem_1_2_subcritical_of {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1 / 2) {ν : Measure (LocalMap Colour)}
    (hlaw : ∀ n : ℕ, 1 ≤ n → whiteHullLawGivenPerimeter ν n =
      ProbabilityTheory.cond (Q a) {T | T.perimeter = n})
    (htree : ∃ hc : 0 < Real.sqrt (sigmaTildeSq a) / 2 +
          nuTildeEven a / (2 * Real.sqrt (sigmaTildeSq a)),
      ConvergesInDistribution
        (fun n : ℕ => ((BGW.LocallyFinite.bienaymeLaw
            (Proofs.Tilting.nuTildePMF a ha0 ha1).toMeasure)[|
              BGW.LocallyFinite.sizeEvent (n + 1)]).map
          (fun τ => ghScale ((n : ℝ) ^ (-(1 / 2 : ℝ)))
            (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))))
        (BGW.Combinatorics.Dissection.scaledCrtGHLaw
          (Real.sqrt (sigmaTildeSq a) / 2 + nuTildeEven a / (2 * Real.sqrt (sigmaTildeSq a))) hc :
            Measure GHSpace)) :
    ∃ hC : 0 < Ca a,
      ConvergesInDistribution
        (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n)
          ((n : ℝ) ^ (-(1 / 2 : ℝ))))
        (BGW.Combinatorics.Dissection.scaledCrtGHLaw (Ca a) hC : Measure GHSpace) := by
  have hσ : 0 < sigmaTildeSq a := (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.2
  have hsqrt : 0 < Real.sqrt (sigmaTildeSq a) := Real.sqrt_pos.mpr hσ
  have heven : 0 ≤ nuTildeEven a := by
    apply tsum_nonneg
    intro k
    by_cases hk : k % 2 = 0
    · simp [hk, Proofs.Tilting.nuTilde_nonneg ha0 ha1]
    · simp [hk]
  have hCa : 0 < Ca a := by
    rw [Proofs.Tilting.Ca_eq_of_lt_half ha0 ha1]
    positivity
  refine ⟨hCa, ?_⟩
  obtain ⟨hc, htree⟩ := htree
  simp only [Proofs.Tilting.Ca_eq_of_lt_half ha0 ha1]
  let _ : IsProbabilityMeasure (nuAMeasure a) :=
    nuAMeasure_isProbability ha0 (by linarith)
  have hμ (k : ℕ) : nuAMeasure a {k} = ENNReal.ofReal (nuA a k) := by
    simp only [nuAMeasure, Measure.sum_apply _ (measurableSet_singleton k),
      Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k), smul_eq_mul]
    rw [tsum_eq_single k (fun j hj => by simp [hj])]
    simp
  rw [ConvergesInDistribution] at htree ⊢
  intro f
  refine (htree f).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlaws : scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n)
      ((n : ℝ) ^ (-(1 / 2 : ℝ))) =
      ((BGW.LocallyFinite.bienaymeLaw
        (Proofs.Tilting.nuTildePMF a ha0 ha1).toMeasure)[|
          BGW.LocallyFinite.sizeEvent (n + 1)]).map
        (fun τ => ghScale ((n : ℝ) ^ (-(1 / 2 : ℝ)))
          (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))) := by
    calc
      _ = scaledBoundaryLaw (ProbabilityTheory.cond (Q a) {T | T.perimeter = n})
          ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [hlaw n hn]
      _ = ((BGW.LocallyFinite.bienaymeLaw (nuAMeasure a))[|
          BGW.LocallyFinite.sizeEvent (n + 1)]).map
          (fun τ => ghScale ((n : ℝ) ^ (-(1 / 2 : ℝ)))
            (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))) :=
        scaledBoundaryLaw_cond_Q_eq ha0 (by linarith) hn _
      _ = _ := by
        rw [Proofs.Tilting.cond_sizeEvent_nuTilde ha0 ha1 (nuAMeasure a) hμ (n + 1)]
  rw [hlaws]

/-- The contracted-tree limit in Theorem 1.2 (iii). -/
theorem htree_of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    ∃ hc : 0 < Real.sqrt (sigmaTildeSq a) / 2 + nuTildeEven a / (2 * Real.sqrt (sigmaTildeSq a)),
      ConvergesInDistribution
        (fun n : ℕ => ((BGW.LocallyFinite.bienaymeLaw
            (Proofs.Tilting.nuTildePMF a ha0 ha1).toMeasure)[|BGW.LocallyFinite.sizeEvent (n + 1)]).map
          (fun τ => ghScale ((n : ℝ) ^ (-(1 / 2 : ℝ)))
            (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))))
        (BGW.Combinatorics.Dissection.scaledCrtGHLaw
          (Real.sqrt (sigmaTildeSq a) / 2 + nuTildeEven a / (2 * Real.sqrt (sigmaTildeSq a))) hc :
            Measure GHSpace) := by
  rw [← Proofs.Tilting.evenMass_nuTildePMF ha0 ha1]
  exact Proofs.ContractedGaussian.contractedLoop_crt_limit
    (Proofs.Tilting.nuTildePMF a ha0 ha1)
    (Proofs.Tilting.hasSum_nat_mul_nuTildePMF ha0 ha1)
    (Proofs.Tilting.hasSum_sq_nuTildePMF ha0 ha1)
    (Proofs.TiltParamSpec.main ha0 ha1).2.2.2.2
    (fun n => Proofs.Tilting.bienaymeLaw_nuTildePMF_sizeEvent_ne_zero ha0 ha1 n)

end PercolationLooptrees.Proofs.Theorem12Subcritical
