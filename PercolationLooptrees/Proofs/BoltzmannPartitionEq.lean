module

public import PercolationLooptrees.Proofs.Shared.QExplicit
public import PercolationLooptrees.Proofs.Shared.Cap

/-!
# The partition function of the critical Boltzmann law

This file evaluates the partition function from the census of sphere triangulations by their
number of vertices.  The census and finiteness are hypotheses here; they are supplied by the
cap-counting theorem.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees.Proofs.BoltzmannPartitionEq

private lemma rc_nonneg : 0 ≤ rc := by
  rw [rc]
  positivity

private lemma ofReal_rc :
    ENNReal.ofReal rc = (criticalExposureRadius : ℝ≥0∞) := by
  rw [rc, ← coe_criticalExposureRadius, ENNReal.ofReal_coe_nnreal]

private lemma ofReal_rc_pow (N : ℕ) :
    ENNReal.ofReal (rc ^ N) = (criticalExposureRadius : ℝ≥0∞) ^ N := by
  rw [ENNReal.ofReal_pow rc_nonneg, ofReal_rc]

private lemma tsum_fiber (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite) (N : ℕ) :
    ∑' T : ExposureBoundaryMap.totalVertexCount ⁻¹' {N}, boltzmannWeight T.1 =
      (Nat.card (sphereTriangulations N) : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞) ^ N := by
  classical
  let _ : Fintype (sphereTriangulations N) := (hfin N).fintype
  let e : sphereTriangulations N → ExposureBoundaryMap.totalVertexCount ⁻¹' {N} :=
    fun T => ⟨T.1, T.2.2⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z => z.1) h
  have hsupp : Function.support (fun T : ExposureBoundaryMap.totalVertexCount ⁻¹' {N} =>
      boltzmannWeight T.1) ⊆ Set.range e := by
    intro T hT
    have hs : IsSphereTriangulation T.1 := by
      by_contra hn
      exact hT (by simp [boltzmannWeight, hn])
    exact ⟨⟨T.1, hs, T.2⟩, rfl⟩
  calc
    _ = ∑' T : sphereTriangulations N,
        (criticalExposureRadius : ℝ≥0∞) ^ N := by
      rw [← he.tsum_eq hsupp]
      apply tsum_congr
      intro T
      have hN : T.1.totalVertexCount = N := T.2.2
      change (if IsSphereTriangulation T.1 then ENNReal.ofReal (rc ^ T.1.totalVertexCount)
        else 0) = _
      simp [T.2.1, hN, ofReal_rc_pow]
    _ = (ENat.card (sphereTriangulations N) : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞) ^ N := ENNReal.tsum_const _
    _ = _ := by
      rw [ENat.card_eq_coe_natCard]
      norm_cast

private lemma partition_eq_tsum (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite) :
    boltzmannPartition = ∑' N : ℕ, (Nat.card (sphereTriangulations N) : ℝ≥0∞) *
      (criticalExposureRadius : ℝ≥0∞) ^ N := by
  rw [boltzmannPartition, ← ENNReal.tsum_fiberwise boltzmannWeight
    ExposureBoundaryMap.totalVertexCount]
  exact tsum_congr (tsum_fiber hfin)

private lemma card_term_of_card
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1) (j : ℕ) :
    (Nat.card (sphereTriangulations (j + 3)) : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞) ^ (j + 3) =
      (criticalExposureRadius : ℝ≥0∞) *
        ((w (j + 2) 1 : ℝ≥0∞) * (criticalExposureRadius : ℝ≥0∞) ^ (j + 2)) := by
  rw [hcap]
  have hj : ¬j + 3 ≤ 2 := by omega
  simp only [ite_eq_right hj]
  rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
  ac_rfl

private lemma card_zero_of_card
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1) (N : ℕ) (hN : N ≤ 2) :
    (Nat.card (sphereTriangulations N) : ℝ≥0∞) = 0 := by
  simp [hcap, hN]

private lemma partition_eq_tail (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1) :
    boltzmannPartition = (criticalExposureRadius : ℝ≥0∞) *
      ∑' j : ℕ, (w (j + 2) 1 : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞) ^ (j + 2) := by
  rw [partition_eq_tsum hfin]
  calc
    _ = ∑' j : ℕ, (Nat.card (sphereTriangulations (j + 3)) : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞) ^ (j + 3) := by
      rw [tsum_eq_zero_add' ENNReal.summable]
      rw [card_zero_of_card hcap 0 (by omega), zero_mul, zero_add]
      rw [tsum_eq_zero_add' ENNReal.summable]
      rw [card_zero_of_card hcap 1 (by omega), zero_mul, zero_add]
      rw [tsum_eq_zero_add' ENNReal.summable]
      rw [card_zero_of_card hcap 2 (by omega), zero_mul, zero_add]
    _ = ∑' j : ℕ, (criticalExposureRadius : ℝ≥0∞) *
        ((w (j + 2) 1 : ℝ≥0∞) * (criticalExposureRadius : ℝ≥0∞) ^ (j + 2)) :=
      tsum_congr (card_term_of_card hcap)
    _ = _ := ENNReal.tsum_mul_left

private lemma fillingPartition_eq_tail :
    criticalFillingPartition 1 =
      (criticalExposureRadius : ℝ≥0∞) +
        ∑' j : ℕ, (w (j + 2) 1 : ℝ≥0∞) *
          (criticalExposureRadius : ℝ≥0∞) ^ (j + 2) := by
  rw [criticalFillingPartition_eq_tsum_count]
  have hcount (j : ℕ) : simpleBoundaryTriangulationCount j 1 = w j 1 := by
    rw [w, simpleBoundaryTriangulationCount_def]
  simp_rw [hcount]
  rw [tsum_eq_zero_add' ENNReal.summable]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [pow_zero, mul_one, Nat.zero_add, pow_one]
  rw [Proofs.QExplicit.w_zero_one, Proofs.QExplicit.w_one_one]
  simp [add_assoc]

private lemma fillingPartition_one_eq_ofReal :
    criticalFillingPartition 1 = ENNReal.ofReal ((2 - Real.sqrt 3) / 4) := by
  rw [← Proofs.QExplicit.criticalFillingPartition_one_toReal]
  exact (ENNReal.ofReal_toReal (criticalFillingPartition_ne_top 1)).symm

/-- The partition function, computed from the finite census of sphere triangulations and the
cap count. -/
theorem of_card (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hcap : ∀ N : ℕ, Nat.card (sphereTriangulations N) =
      if N ≤ 2 then 0 else w (N - 1) 1) :
    boltzmannPartition = ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2) := by
  rw [partition_eq_tail hfin hcap]
  have htail : (∑' j : ℕ, (w (j + 2) 1 : ℝ≥0∞) *
      (criticalExposureRadius : ℝ≥0∞) ^ (j + 2)) =
      criticalFillingPartition 1 - (criticalExposureRadius : ℝ≥0∞) :=
    ENNReal.eq_sub_of_add_eq (by simp) (by simpa [add_comm] using fillingPartition_eq_tail.symm)
  rw [htail, fillingPartition_one_eq_ofReal, ← ofReal_rc]
  calc
    ENNReal.ofReal rc * (ENNReal.ofReal ((2 - Real.sqrt 3) / 4) - ENNReal.ofReal rc) =
        ENNReal.ofReal rc * ENNReal.ofReal ((2 - Real.sqrt 3) / 4 - rc) := by
      rw [ENNReal.ofReal_sub _ rc_nonneg]
    _ = ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4 - rc)) :=
      (ENNReal.ofReal_mul rc_nonneg).symm
    _ = _ := by
      congr 1
      ring

/-- The partition function, with the census supplied by the cap bijection (`Proofs.Cap`). -/
theorem main :
    boltzmannPartition = ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2) :=
  of_card Proofs.Cap.finite_sphereTriangulations Proofs.Cap.card_sphereTriangulations

end PercolationLooptrees.Proofs.BoltzmannPartitionEq
