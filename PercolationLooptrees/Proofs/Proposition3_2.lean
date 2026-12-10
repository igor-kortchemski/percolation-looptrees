module

public import PercolationLooptrees.Proofs.Shared.HullTreeLaw
import BGW.RandomMaps.ScoopBoltzmannTriangulation

/-!
# Helpers for Proposition 3.2

The project's exposure measure agrees with the library's exposure-Boltzmann measure on every
component-tree fibre of size at least two. The remaining lemmas identify the real-valued
offspring weights with the library's nonnegative weights.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees MeasureTheory
open BGW.Multitype.TwoType
open scoped BigOperators ENNReal NNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.Proposition3_2

open PercolationLooptrees

private def blackVertexNodeEquiv (ts : List PlaneTree) :
    BlackVertex (PlaneTree.node ts) ≃ Σ i : Fin ts.length, WhiteVertex ts[i.1] where
  toFun b := by
    match hb : b.1.1 with
    | [] => exact False.elim (by
        have ho := b.2
        rw [hb] at ho
        exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) ho)
    | i :: u =>
      have hs := b.1.2
      rw [hb, PlaneTree.IsVertex, PlaneTree.fringe?_node_cons] at hs
      have hi : i < ts.length := by
        by_contra hi
        have hs' := hs
        have hget : ts[i]? = none := List.getElem?_eq_none_iff.mpr (le_of_not_gt hi)
        rw [hget] at hs'
        simp at hs'
      let s := ts[i]
      have hu : s.IsVertex u := by
        simpa only [PlaneTree.IsVertex, List.getElem?_eq_getElem hi, Option.bind_some, s] using hs
      have he : Even u.length := by
        have ho := b.2
        rw [hb] at ho
        obtain ⟨k, hk⟩ := ho
        simp only [List.length_cons] at hk
        exact ⟨k, by omega⟩
      exact ⟨⟨i, hi⟩, ⟨⟨u, hu⟩, he⟩⟩
  invFun x :=
    let i := x.1
    let u := x.2
    ⟨⟨i.1 :: u.1.1, by
        obtain ⟨s, hs⟩ := u.1.2
        refine ⟨s, ?_⟩
        simp only [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem i.isLt,
          Option.bind_some]
        exact hs⟩, by
        obtain ⟨k, hk⟩ := u.2
        simp only [List.length_cons]
        exact ⟨k, by omega⟩⟩
  left_inv := by
    rintro ⟨⟨v, hv⟩, ho⟩
    cases v with
    | nil => exact False.elim ((Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) ho)
    | cons i u => rfl
  right_inv := by
    rintro ⟨i, ⟨⟨u, hu⟩, he⟩⟩
    rfl

private def whiteVertexNodeEquiv (ts : List PlaneTree) :
    WhiteVertex (PlaneTree.node ts) ≃ Option (Σ i : Fin ts.length, BlackVertex ts[i.1]) where
  toFun w := by
    match hw : w.1.1 with
    | [] => exact none
    | i :: u =>
      have hs := w.1.2
      rw [hw, PlaneTree.IsVertex, PlaneTree.fringe?_node_cons] at hs
      have hi : i < ts.length := by
        by_contra hi
        have hs' := hs
        have hget : ts[i]? = none := List.getElem?_eq_none_iff.mpr (le_of_not_gt hi)
        rw [hget] at hs'
        simp at hs'
      let s := ts[i]
      have hu : s.IsVertex u := by
        simpa only [PlaneTree.IsVertex, List.getElem?_eq_getElem hi, Option.bind_some, s] using hs
      have ho : Odd u.length := by
        have he := w.2
        rw [hw] at he
        obtain ⟨k, hk⟩ := he
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      exact some ⟨⟨i, hi⟩, ⟨⟨u, hu⟩, ho⟩⟩
  invFun x :=
    match x with
    | none => ⟨⟨[], ⟨PlaneTree.node ts, rfl⟩⟩, ⟨0, rfl⟩⟩
    | some y =>
      let i := y.1
      let u := y.2
      ⟨⟨i.1 :: u.1.1, by
          obtain ⟨s, hs⟩ := u.1.2
          refine ⟨s, ?_⟩
          simp only [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem i.isLt,
            Option.bind_some]
          exact hs⟩, by
          obtain ⟨k, hk⟩ := u.2
          simp only [List.length_cons]
          exact ⟨k + 1, by omega⟩⟩
  left_inv := by
    rintro ⟨⟨v, hv⟩, he⟩
    cases v <;> rfl
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some y =>
      obtain ⟨i, ⟨⟨u, hu⟩, ho⟩⟩ := y
      rfl

private theorem fin_prod_eq_list_prod (ts : List PlaneTree) (f : PlaneTree → ℝ) :
    (∏ i : Fin ts.length, f ts[i.1]) = (ts.map f).prod := by
  rw [← List.prod_ofFn, List.ofFn_getElem_eq_map]

private theorem parityWeights_swap (w₀ w₁ : ℕ → ℝ≥0) (t : PlaneTree) :
    ((parityWeights w₁ w₀ t).1 = (parityWeights w₀ w₁ t).2) ∧
      ((parityWeights w₁ w₀ t).2 = (parityWeights w₀ w₁ t).1) := by
  induction t with
  | node ts ih =>
    have h₁ : (ts.map fun t => (parityWeights w₁ w₀ t).2) =
        ts.map fun t => (parityWeights w₀ w₁ t).1 :=
      List.map_congr_left fun t ht => (ih t ht).2
    have h₂ : (ts.map fun t => (parityWeights w₁ w₀ t).1) =
        ts.map fun t => (parityWeights w₀ w₁ t).2 :=
      List.map_congr_left fun t ht => (ih t ht).1
    constructor
    · rw [parityWeights_even_node, parityWeights_odd_node, h₁]
    · rw [parityWeights_odd_node, parityWeights_even_node, h₂]

private theorem twoTypeGW_eq_coe_parityWeights (w₀ w₁ : ℕ → ℝ≥0) (t : PlaneTree) :
    twoTypeGW (fun k => (w₀ k : ℝ)) (fun k => (w₁ k : ℝ)) t =
      ((parityWeights w₀ w₁ t).1 : ℝ) := by
  induction t generalizing w₀ w₁ with
  | node ts ih =>
    let _ : Finite (WhiteVertex (PlaneTree.node ts)) :=
      Finite.of_injective (fun w : WhiteVertex (PlaneTree.node ts) => w.1) Subtype.val_injective
    let _ : Finite (BlackVertex (PlaneTree.node ts)) :=
      Finite.of_injective (fun b : BlackVertex (PlaneTree.node ts) => b.1) Subtype.val_injective
    let _ := Fintype.ofFinite (WhiteVertex (PlaneTree.node ts))
    let _ := Fintype.ofFinite (BlackVertex (PlaneTree.node ts))
    let _ : ∀ i : Fin ts.length, Finite (WhiteVertex ts[i.1]) := fun i =>
      Finite.of_injective (fun w : WhiteVertex ts[i.1] => w.1) Subtype.val_injective
    let _ : ∀ i : Fin ts.length, Finite (BlackVertex ts[i.1]) := fun i =>
      Finite.of_injective (fun b : BlackVertex ts[i.1] => b.1) Subtype.val_injective
    let _ : ∀ i : Fin ts.length, Fintype (WhiteVertex ts[i.1]) := fun i => Fintype.ofFinite _
    let _ : ∀ i : Fin ts.length, Fintype (BlackVertex ts[i.1]) := fun i => Fintype.ofFinite _
    have hW (f : ℕ → ℝ) :
        (∏ᶠ w : WhiteVertex (PlaneTree.node ts), f (childCount (PlaneTree.node ts) w.1.1)) =
          f ts.length * ∏ i : Fin ts.length,
            ∏ᶠ b : BlackVertex ts[i.1], f (childCount ts[i.1] b.1.1) := by
      calc
        (∏ᶠ w : WhiteVertex (PlaneTree.node ts), f (childCount (PlaneTree.node ts) w.1.1)) =
            ∏ᶠ x : Option (Σ i : Fin ts.length, BlackVertex ts[i.1]),
              f (childCount (PlaneTree.node ts) ((whiteVertexNodeEquiv ts).symm x).1.1) :=
          (finprod_comp_equiv (whiteVertexNodeEquiv ts).symm).symm
        _ = f ts.length * ∏ᶠ x : Σ i : Fin ts.length, BlackVertex ts[i.1],
              f (childCount (PlaneTree.node ts) (x.1.1 :: x.2.1.1)) := by
          rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_option]
          simp [whiteVertexNodeEquiv, childCount, PlaneTree.fringe?]
        _ = f ts.length * ∏ i : Fin ts.length,
              ∏ᶠ b : BlackVertex ts[i.1], f (childCount ts[i.1] b.1.1) := by
          congr 1
          rw [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
          apply Finset.prod_congr rfl
          intro i _
          rw [finprod_eq_prod_of_fintype]
          apply Finset.prod_congr rfl
          intro b _
          change f (childCount (PlaneTree.node ts) (i.1 :: b.1.1)) = f (childCount ts[i.1] b.1.1)
          simp [childCount, PlaneTree.fringe?]
    have hB (f : ℕ → ℝ) :
        (∏ᶠ b : BlackVertex (PlaneTree.node ts), f (childCount (PlaneTree.node ts) b.1.1)) =
          ∏ i : Fin ts.length,
            ∏ᶠ w : WhiteVertex ts[i.1], f (childCount ts[i.1] w.1.1) := by
      calc
        (∏ᶠ b : BlackVertex (PlaneTree.node ts), f (childCount (PlaneTree.node ts) b.1.1)) =
            ∏ᶠ x : Σ i : Fin ts.length, WhiteVertex ts[i.1],
              f (childCount (PlaneTree.node ts) ((blackVertexNodeEquiv ts).symm x).1.1) :=
          (finprod_comp_equiv (blackVertexNodeEquiv ts).symm).symm
        _ = ∏ i : Fin ts.length,
              ∏ᶠ w : WhiteVertex ts[i.1], f (childCount ts[i.1] w.1.1) := by
          rw [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
          apply Finset.prod_congr rfl
          intro i _
          rw [finprod_eq_prod_of_fintype]
          apply Finset.prod_congr rfl
          intro w _
          change f (childCount (PlaneTree.node ts) (i.1 :: w.1.1)) = f (childCount ts[i.1] w.1.1)
          simp [childCount, PlaneTree.fringe?]
    rw [twoTypeGW, hB (fun k => (w₁ k : ℝ)), hW (fun k => (w₀ k : ℝ))]
    calc
      (∏ i : Fin ts.length, ∏ᶠ w : WhiteVertex ts[i.1],
            (w₁ (childCount ts[i.1] w.1.1) : ℝ)) *
          ((w₀ ts.length : ℝ) * ∏ i : Fin ts.length,
            ∏ᶠ b : BlackVertex ts[i.1], (w₀ (childCount ts[i.1] b.1.1) : ℝ)) =
          (w₀ ts.length : ℝ) * ∏ i : Fin ts.length, twoTypeGW
            (fun k => (w₁ k : ℝ)) (fun k => (w₀ k : ℝ)) ts[i.1] := by
        simp only [twoTypeGW, Finset.prod_mul_distrib]
        ac_rfl
      _ = (w₀ ts.length : ℝ) * ∏ i : Fin ts.length,
            ((parityWeights w₀ w₁ ts[i.1]).2 : ℝ) := by
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        calc
          twoTypeGW (fun k => (w₁ k : ℝ)) (fun k => (w₀ k : ℝ)) ts[i.1] =
              ((parityWeights w₁ w₀ ts[i.1]).1 : ℝ) := ih ts[i.1] (List.get_mem ts i) w₁ w₀
          _ = ((parityWeights w₀ w₁ ts[i.1]).2 : ℝ) := by
            rw [(parityWeights_swap w₀ w₁ ts[i.1]).1]
      _ = ((parityWeights w₀ w₁ (PlaneTree.node ts)).1 : ℝ) := by
        rw [parityWeights_even_node, NNReal.coe_mul, NNReal.coe_list_prod,
          fin_prod_eq_list_prod ts (fun t => ((parityWeights w₀ w₁ t).2 : ℝ))]
        simp only [List.map_map, Function.comp_def]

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

private lemma coe_criticalBlackNormalizer_eq :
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

private lemma coe_criticalBlackOffspring_eq (k : ℕ) :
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
  rw [muBlack, ← coe_criticalQ_eq, hQ, ← coe_criticalBlackNormalizer_eq,
    mul_div_cancel_left₀ _ hZ]

private lemma coe_criticalExposureGamma_eq :
    (criticalExposureGamma : ℝ) = gammaC := by
  apply Real.coe_toNNReal
  apply sub_nonneg.mpr
  rw [← Real.sqrt_one]
  gcongr
  norm_num

private lemma coe_criticalExposureXi_eq {a : ℝ} (ha : 0 ≤ a) :
    (criticalExposureXi (NNReal.mk a ha : ℝ≥0) : ℝ) = xi a := by
  simp [criticalExposureXi, xi, coe_criticalExposureGamma_eq]

private lemma coe_exposureTwoTypeWeights_even {a : ℝ} (ha0 : 0 < a) (k : ℕ) :
    ((exposureTwoTypeWeights (NNReal.mk a ha0.le : ℝ≥0) .even k : ℝ≥0) : ℝ) =
      muWhite a k := by
  have hxi : criticalExposureXi (NNReal.mk a ha0.le : ℝ≥0) ≤ 1 :=
    (criticalExposureXi_pos_and_lt_one (a := NNReal.mk a ha0.le)
      (by exact_mod_cast ha0)).2.le
  simp [exposureTwoTypeWeights, geometricWeights, muWhite, NNReal.coe_sub hxi,
    coe_criticalExposureXi_eq ha0.le]

private lemma coe_criticalExposureTreeFactor_eq {a : ℝ} (ha : 0 ≤ a) :
    ((criticalExposureTreeFactor (NNReal.mk a ha : ℝ≥0) : ℝ≥0) : ℝ) =
      rc * (2 * a + gammaC) / 2 := by
  simp [criticalExposureTreeFactor, rc, coe_criticalExposureRadius,
    coe_criticalExposureGamma_eq]

private lemma Q_treeFibre_eq {a : ℝ} (ha : 0 ≤ a) (t : PlaneTree) (ht : 2 ≤ t.size) :
    Q a {T | treeOf T = t} = exposureTreeFibreMass (NNReal.mk a ha : ℝ≥0) t := by
  rw [exposureTreeFibreMass, ← PercolationLooptrees.Proofs.Qhull_eq_criticalExposureMeasure ha]
  have hnone : (none : ExposureBoundaryMap) ∉ {T | treeOf T = t} := by
    intro h
    have hs := congrArg PlaneTree.size h
    change PlaneTree.leaf.size = t.size at hs
    rw [PlaneTree.size_leaf] at hs
    omega
  rw [Qhull, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (by exact MeasurableSpace.measurableSet_top)]
  simp [hnone]

private lemma real_exposureTreeWeight {a : ℝ} (ha0 : 0 < a) (t : PlaneTree) :
    ((exposureTreeWeight (NNReal.mk a ha0.le : ℝ≥0) t : ℝ≥0) : ℝ) =
      (rc * (2 * a + gammaC) / 2) ^ t.size * twoTypeGW (muWhite a) muBlack t := by
  let a' : ℝ≥0 := NNReal.mk a ha0.le
  have hW : (fun k => ((exposureTwoTypeWeights a' .even k : ℝ≥0) : ℝ)) = muWhite a := by
    funext k
    exact coe_exposureTwoTypeWeights_even ha0 k
  have hB : (fun k => ((exposureTwoTypeWeights a' .odd k : ℝ≥0) : ℝ)) = muBlack := by
    funext k
    exact coe_criticalBlackOffspring_eq k
  have hGW := twoTypeGW_eq_coe_parityWeights
    (exposureTwoTypeWeights a' .even) (exposureTwoTypeWeights a' .odd) t
  rw [hW, hB] at hGW
  rw [exposureTreeWeight_def]
  simp only [NNReal.coe_mul, NNReal.coe_pow]
  rw [coe_criticalExposureTreeFactor_eq ha0.le]
  change _ * ((parityWeights (exposureTwoTypeWeights a' .even)
    (exposureTwoTypeWeights a' .odd) t).1 : ℝ) = _
  rw [← hGW]

/-- The project form of Proposition 3.2, obtained from the library's tree-fibre identity. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : PlaneTree) (ht : 2 ≤ t.size) :
    Q a {T | treeOf T = t} =
      ENNReal.ofReal ((rc * (2 * a + gammaC) / 2) ^ t.size *
        twoTypeGW (muWhite a) muBlack t) := by
  let a' : ℝ≥0 := NNReal.mk a ha0.le
  have ha0' : 0 < a' := by exact_mod_cast ha0
  have ha1' : a' < 1 := by exact_mod_cast ha1
  calc
    Q a {T | treeOf T = t} = exposureTreeFibreMass a' t := Q_treeFibre_eq ha0.le t ht
    _ = (exposureTreeWeight a' t : ℝ≥0∞) := gwQ_treeAtom ha0' ha1' t
    _ = ENNReal.ofReal (((exposureTreeWeight a' t : ℝ≥0) : ℝ)) := by
      rw [ENNReal.ofReal_coe_nnreal]
    _ = _ := by rw [real_exposureTreeWeight ha0 t]

end PercolationLooptrees.Proofs.Proposition3_2
