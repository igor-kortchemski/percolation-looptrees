module

public import PercolationLooptrees.Defs.Exposure

/-!
# Helpers for Proposition 3.6

The real-valued weights of the project are identified with the nonnegative weights used by the
library, after which the library's weight transport under the Janson–Stefánsson collapse applies.
-/

@[expose] public section

noncomputable section

open BGW BGW.Looptrees
open scoped BigOperators ENNReal NNReal

namespace PercolationLooptrees.Proofs.Proposition3_6

open BGW.Multitype.TwoType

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

private theorem degrees_eq_childCount (t : PlaneTree) :
    t.degrees = t.vertices.map (childCount t) := by
  have h := congrArg (List.map fun d : Option ℕ => d.getD 0)
    (PlaneTree.map_fringe?_vertices_rootDegree t).symm
  change t.degrees = t.vertices.map
    (fun u => ((t.fringe? u).map PlaneTree.rootDegree).getD 0)
  simpa [List.map_map, Function.comp_def] using h

private theorem prod_vertex_eq_listDegrees {M : Type*} [CommMonoid M] (f : ℕ → M)
    (t : PlaneTree) :
    (∏ u : t.Vertex, f (childCount t u.1)) = (t.degrees.map f).prod := by
  classical
  rw [degrees_eq_childCount, List.map_map, ← List.prod_toFinset _ (PlaneTree.nodup_vertices t)]
  symm
  exact Finset.prod_subtype _ (fun a => by rw [List.mem_toFinset, PlaneTree.mem_vertices_iff]) _

private theorem coe_listProd (l : List ℝ≥0) :
    (((l.prod : ℝ≥0) : ℝ≥0∞)) = (l.map ENNReal.ofNNRealHom).prod :=
  map_list_prod ENNReal.ofNNRealHom l

private theorem weight_eq_coe_listProd (p : ℕ → ℝ≥0) (t : PlaneTree) :
    PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t =
      (((t.degrees.map p).prod : ℝ≥0) : ℝ≥0∞) := by
  rw [PlaneTree.weight]
  change (t.degrees.map (ENNReal.ofNNRealHom ∘ p)).prod = _
  rw [← List.map_map]
  exact (coe_listProd (t.degrees.map p)).symm

private theorem nuJS_nonneg' {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (μ : ℕ → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (k : ℕ) : 0 ≤ nuJS lam μ k := by
  cases k with
  | zero => simpa [nuJS] using sub_nonneg.mpr hlam1
  | succ k => exact mul_nonneg hlam (hμ k)

/-- The project weight identity underlying Proposition 3.6. -/
theorem main {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (μ : ℕ → ℝ)
    (hμ0 : ∀ k, 0 ≤ μ k) (_hμ1 : HasSum μ 1) (τ : PlaneTree) :
    twoTypeGW (fun i => (1 - lam) * lam ^ i) μ (jsBijection.symm τ) = gwWeight (nuJS lam μ) τ := by
  let a : ℝ≥0 := (1 - lam).toNNReal
  let b : ℝ≥0 := lam.toNNReal
  let m : ℕ → ℝ≥0 := fun k => (μ k).toNNReal
  let w : VertexType → ℕ → ℝ≥0 := geometricWeights a b m
  have ha : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
  have hw₀ (k : ℕ) : ((w .even k : ℝ≥0) : ℝ) = (1 - lam) * lam ^ k := by
    simp [w, geometricWeights, a, b, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hlam0.le]
  have hw₁ (k : ℕ) : ((w .odd k : ℝ≥0) : ℝ) = μ k := by
    simp [w, geometricWeights, m, Real.coe_toNNReal _ (hμ0 k)]
  have hnu (k : ℕ) : jsReducedOffspring a b m k = (nuJS lam μ k).toNNReal := by
    cases k with
    | zero => rfl
    | succ k =>
      simp [jsReducedOffspring, nuJS, b, m, Real.toNNReal_mul hlam0.le]
  have hlib := coe_twoTypeWeight_geometric_jsCollapseEven a b m (jsBijection.symm τ)
  have hcollapse : jsCollapseEven (jsBijection.symm τ) = τ := jsBijection.apply_symm_apply τ
  rw [hcollapse] at hlib
  simp_rw [hnu] at hlib
  rw [weight_eq_coe_listProd] at hlib
  have hlibNN : twoTypeWeight w ⟨(jsBijection.symm τ), .even⟩ =
      (τ.degrees.map fun k => (nuJS lam μ k).toNNReal).prod := by
    simpa only [w] using ENNReal.coe_inj.mp hlib
  calc
    twoTypeGW (fun i => (1 - lam) * lam ^ i) μ (jsBijection.symm τ) =
        twoTypeGW (fun k => ((w .even k : ℝ≥0) : ℝ))
          (fun k => ((w .odd k : ℝ≥0) : ℝ)) (jsBijection.symm τ) := by
      simp only [hw₀, hw₁]
    _ = ((parityWeights (w .even) (w .odd) (jsBijection.symm τ)).1 : ℝ) :=
      twoTypeGW_eq_coe_parityWeights (w .even) (w .odd) (jsBijection.symm τ)
    _ = ((twoTypeWeight w ⟨(jsBijection.symm τ), .even⟩ : ℝ≥0) : ℝ) := rfl
    _ = (((τ.degrees.map fun k => (nuJS lam μ k).toNNReal).prod : ℝ≥0) : ℝ) := by rw [hlibNN]
    _ = gwWeight (nuJS lam μ) τ := by
      rw [gwWeight, prod_vertex_eq_listDegrees,
        NNReal.coe_list_prod]
      simp only [List.map_map, Function.comp_def]
      apply congrArg List.prod
      apply List.map_congr_left
      intro k _
      exact Real.coe_toNNReal _ (nuJS_nonneg' hlam0.le hlam1.le μ hμ0 k)

end PercolationLooptrees.Proofs.Proposition3_6
