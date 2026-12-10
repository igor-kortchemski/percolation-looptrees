module

public import PercolationLooptrees.Proofs.ExistsUipt
public import PercolationLooptrees.Proofs.Shared.CapBall
public import PercolationLooptrees.Proofs.Shared.Colouring
public import PercolationLooptrees.Proofs.Shared.PeelingInterface
public import PercolationLooptrees.Proofs.Shared.InterfaceCount
public import PercolationLooptrees.Proofs.Shared.TriangulationLimit

/-!
# Finite coloured transfer for interface peeling
-/

@[expose] public section

noncomputable section

open scoped ENNReal BGW.RandomMaps.ExposureDiscrete
open BGW.RandomMaps

namespace PercolationLooptrees.Proofs.Closure

open MeasureTheory Peeling Proofs.Colouring

attribute [local instance] Proofs.Colouring.colourFintype

private theorem prefixWeight_eq_prod (a : ℝ) {k : ℕ} (c : Fin k → Colour) :
    prefixWeight a c = ∏ i, colourProb a (c i) := by
  classical
  unfold prefixWeight
  exact Finset.prod_congr rfl fun i _ => by cases c i <;> simp [colourProb]

open scoped Classical in
private theorem percolate_by_shape (a : ℝ) (P : Measure ExposureBoundaryMap)
    (E : Set (BallType Colour)) :
    percolate a P E = ∑' T : ExposureBoundaryMap, P {T} *
      ∑' κ : Decoration Colour T, if (⟨T, κ⟩ : BallType Colour) ∈ E then
        colourWeight a ⟨T, κ⟩ else 0 := by
  let e : BallType Colour ≃ Σ T : ExposureBoundaryMap, Decoration Colour T :=
    { toFun := fun b => ⟨b.shape, b.deco⟩
      invFun := fun b => ⟨b.1, b.2⟩
      left_inv := fun b => by cases b; rfl
      right_inv := fun b => by cases b; rfl }
  have happ : percolate a P E = ∑' b : BallType Colour,
      if b ∈ E then P {b.shape} * colourWeight a b else 0 := by
    simp only [percolate, Measure.sum_apply _ MeasurableSet.of_discrete, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [happ, ← e.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro T
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro κ
  change (if (⟨T, κ⟩ : BallType Colour) ∈ E then P {T} * colourWeight a ⟨T, κ⟩ else 0) = _
  split_ifs <;> simp

open scoped Classical in
private theorem uniform_by_shape (N : ℕ) (A : Set ExposureBoundaryMap) :
    uniformTriangulation N A = ∑' T : ExposureBoundaryMap,
      if T ∈ A then uniformTriangulation N {T} else 0 := by
  let S := (Cap.finite_sphereTriangulations N).toFinset
  have hS : (↑S : Set ExposureBoundaryMap) = sphereTriangulations N :=
    Set.Finite.coe_toFinset _
  have hz (T : ExposureBoundaryMap) (hT : T ∉ S) : uniformTriangulation N {T} = 0 := by
    have he : sphereTriangulations N ∩ {T} = ∅ := by
      rw [← hS]
      simpa using hT
    rw [uniformTriangulation, ProbabilityTheory.uniformOn,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete, he, measure_empty, mul_zero]
  rw [tsum_eq_sum (s := S) (fun T hT => by simp [hz T hT])]
  let R := S.filter (· ∈ A)
  have hR : (↑R : Set ExposureBoundaryMap) = sphereTriangulations N ∩ A := by
    rw [← hS]
    ext T
    simp [R]
  change _ = ∑ T ∈ S, if T ∈ A then uniformTriangulation N {T} else 0
  rw [← Finset.sum_filter, sum_measure_singleton, hR]
  unfold uniformTriangulation ProbabilityTheory.uniformOn
  rw [ProbabilityTheory.cond_apply' MeasurableSet.of_discrete,
    ProbabilityTheory.cond_apply' MeasurableSet.of_discrete, ← Set.inter_assoc, Set.inter_self]

open scoped Classical in
private theorem transfer_by_shape {ι : Type} (a : ℝ) (N : ℕ) (F : Finset ι)
    (w : ι → ℝ≥0∞) (A : ι → Set ExposureBoundaryMap) (E : Set (BallType Colour))
    (h : ∀ T ∈ sphereTriangulations N, (∑ i ∈ F, if T ∈ A i then w i else 0) ≤
      ∑' κ : Decoration Colour T, if (⟨T, κ⟩ : BallType Colour) ∈ E then
        colourWeight a ⟨T, κ⟩ else 0) :
    (∑ i ∈ F, w i * uniformTriangulation N (A i)) ≤
      percolate a (uniformTriangulation N) E := by
  rw [percolate_by_shape]
  calc
    _ = ∑ i ∈ F, ∑' T : ExposureBoundaryMap,
        uniformTriangulation N {T} * (if T ∈ A i then w i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [uniform_by_shape, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro T
      split_ifs <;> simp [mul_comm]
    _ = ∑' T : ExposureBoundaryMap, uniformTriangulation N {T} *
        (∑ i ∈ F, if T ∈ A i then w i else 0) := by
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact tsum_congr fun T => (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro T
      by_cases hT : T ∈ sphereTriangulations N
      · exact mul_le_mul_right (h T hT) _
      · have hz : uniformTriangulation N {T} = 0 := by
          have he : sphereTriangulations N ∩ {T} = ∅ := by simpa using hT
          rw [uniformTriangulation, ProbabilityTheory.uniformOn,
            ProbabilityTheory.cond_apply MeasurableSet.of_discrete, he, measure_empty, mul_zero]
        simp [hz]

private theorem colour_counts (l : List Colour) :
    l.count .white + l.count .black = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp <;> omega

/-- A face-closed set containing the root bounds the interface if every edge
crossing out of it is monochromatic. -/
private theorem perimeter_le_of_confined {D : Type} [Finite D] {X : DartMap D Colour}
    (hX : X.IsColTri) (hn : X.IsNice) {ρ : D} (hρ : X.root = some ρ)
    (S : Set D) {L : ℕ} (hS : S.encard ≤ L) (hr : ρ ∈ S)
    (hf : Set.MapsTo X.face S S)
    (he : ∀ d ∈ S, X.deco d ≠ X.deco (X.edge d) → X.edge d ∈ S) :
    X.whitePerimeter + X.blackPerimeter ≤ L := by
  have hiter (n : ℕ) : X.interfaceNext^[n] ρ ∈ S := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let d := X.interfaceNext^[n] ρ
      have hnxt := InterfaceCount.interface_iterates hX hn hρ (n + 1)
      rw [Function.iterate_succ_apply'] at hnxt
      have hm (x : D) (hx : x ∈ X.darts) (hx' : X.interfaceNext d = X.edge x) :
          X.deco x ≠ X.deco (X.edge x) := by
        have hblack := hnxt.2.2
        rw [hx', hX.1.edge_edge _ hx] at hblack
        rw [← hx', hnxt.2.1, hblack]
        decide
      have hd := (InterfaceCount.interface_iterates hX hn hρ n).1
      by_cases hl : X.interfaceLetter d = .white
      · have hx : X.interfaceNext d = X.edge (X.face d) := by simp [DartMap.interfaceNext, hl]
        rw [hx]
        exact he _ (hf ih) (hm _ (InterfaceCount.face_mem hX.1 hd) hx)
      · have hx : X.interfaceNext d = X.edge (X.face (X.face d)) := by
          simp [DartMap.interfaceNext, hl]
        rw [hx]
        exact he _ (hf (hf ih)) (hm _ (InterfaceCount.face_mem hX.1
          (InterfaceCount.face_mem hX.1 hd)) hx)
  let p := Function.minimalPeriod X.interfaceNext ρ
  have hp : 0 < p :=
    X.interface_periodic hX hn hρ (Or.inl (Set.toFinite _))
  have hbound : (p : ℕ∞) ≤ L := by
    rw [← Set.Nat.encard_range]
    exact (Set.encard_le_encard_of_injOn (fun i (_ : i < p) => hiter i)
      (fun i hi j hj hij => Function.iterate_injOn_Iio_minimalPeriod hi hj hij)).trans hS
  have hcount := X.necklaceWord_count hX hn hρ hp
  rw [← hcount.1, ← hcount.2, ← ENat.natCast_add, colour_counts]
  exact (show (X.necklaceWord.length : ℕ∞) ≤ L by
    simpa [DartMap.necklaceWord, hρ, p] using hbound)

private theorem follows_drop {r : History → ℕ} {h : History}
    (hh : h.Follows r) (i : ℕ) : History.Follows r (h.drop i) := by
  induction i generalizing h with
  | zero => exact hh
  | succ i ih =>
    cases h with
    | nil => exact trivial
    | cons s h => exact ih hh.1

private theorem nice_start_colours {ξ : ℕ → Colour} {h : History}
    (hh : h.Follows (ifaceRule ξ)) (hn : NiceStart whiteArc blackArc ξ h) :
    h.drop (h.length - 1) = [.grow (ifaceRule ξ [])] ∧ ξ 0 = .white ∧ ξ 1 = .black := by
  have hlen : (h.drop (h.length - 1)).length = 1 := by
    rw [List.length_drop]
    have := hn.1
    omega
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.mp hlen
  have hfollow := follows_drop hh (h.length - 1)
  have harcs := hn.2
  rw [hs] at hfollow harcs
  obtain ⟨hg, h0, h1⟩ := (arcStructure.start ξ s hfollow).mp harcs
  exact ⟨hs.trans (congrArg (fun s => [s]) hg), h0, h1⟩

private theorem killed_prefix_mono {ξ : ℕ → Colour} {h : History}
    (h0 : ξ 0 = .white) (hk : ¬ ArcAlive whiteArc blackArc ξ h) :
    ∃ i < h.length, ∃ c : Colour, ∀ t ∈ holeAges (h.drop i), ξ t = c := by
  classical
  by_contra hn
  apply hk
  intro i hi
  repeat' constructor
  · by_contra hw
    have hz : ((holeAges (h.drop i)).map ξ).count .white = 0 := by
      simp only [whiteArc, h0, ↓reduceIte] at hw
      omega
    apply hn
    refine ⟨i, hi, .black, fun t ht => ?_⟩
    exact eq_black_of_ne_white (fun h => List.count_eq_zero.mp hz
      (List.mem_map.mpr ⟨t, ht, h⟩))
  · by_contra hb
    have hz : ((holeAges (h.drop i)).map ξ).count .black = 0 := by
      simp only [blackArc, h0, ↓reduceIte] at hb
      omega
    apply hn
    refine ⟨i, hi, .white, fun t ht => ?_⟩
    cases hc : ξ t with
    | white => rfl
    | black => exact (List.count_eq_zero.mp hz (List.mem_map.mpr ⟨t, ht, hc⟩)).elim

/-- Two prefixes realized by the same colouring agree if the vertex queried at
each index is determined by the earlier colours. -/
private theorem adaptive_prefix_unique {Ω : Type} {k : ℕ}
    (g : (Fin k → Colour) → Fin k → Ω) {c c' : Fin k → Colour}
    (hg : ∀ i, (∀ j, j < i → c j = c' j) → g c i = g c' i)
    (κ : Ω → Colour) (hc : κ ∘ g c = c) (hc' : κ ∘ g c' = c') :
    c = c' := by
  funext i
  induction i using WellFounded.induction (wellFounded_lt (α := Fin k)) with
  | h i ih =>
    calc
      c i = κ (g c i) := (congrFun hc i).symm
      _ = κ (g c' i) := congrArg κ (hg i ih)
      _ = c' i := congrFun hc' i

open Proofs.PeelingExplore in
private theorem exploreState_congr_prefix {ξ ξ' : ℕ → Colour} {j : ℕ}
    (U : SimpleBoundaryTriangulation j 1) (k : ℕ) (h : ∀ t < k, ξ t = ξ' t) :
    exploreState (ifaceRule ξ) U k = exploreState (ifaceRule ξ') U k := by
  have hlen (i : ℕ) : (explore (ifaceRule ξ) i U).length ≤ i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rcases explore_succ (rule := ifaceRule ξ) i U with hi | ⟨s, hi⟩
      · rw [hi]
        exact Nat.le.step ih
      · rw [hi, List.length_cons]
        exact Nat.succ_le_succ ih
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    simp only [exploreState, ← he]
    have hpos : ifaceRule ξ (exploreState (ifaceRule ξ) U k).1 =
        ifaceRule ξ' (exploreState (ifaceRule ξ) U k).1 :=
      arcStructure.local_rule ξ ξ' _ fun t ht => h t (by
        have hle := hlen k
        change t ≤ (explore (ifaceRule ξ) k U).length at ht
        omega)
    generalize exploreState (ifaceRule ξ) U k = st at hpos ⊢
    obtain ⟨e, m, W⟩ := st
    change ifaceRule ξ e = ifaceRule ξ' e at hpos
    simp only [advance, hpos]
    split
    · rename_i hp
      generalize (rootPeelEquiv hp).symm (reroot (ifaceRule ξ' e) W) = z
      rcases z with A | ⟨⟨b, x, L, R⟩ | C⟩
      · exact congrArg (fun k : ℕ => (⟨.grow k :: e, m - 1, A.1⟩ : State)) hpos
      · simp only [observe]
        split
        · exact congrArg (fun k : ℕ => (⟨.split k b true x.1.2 _ R :: e, x.1.1, L⟩ : State)) hpos
        · exact congrArg (fun k : ℕ => (⟨.split k b false x.1.1 _ L :: e, x.1.2, R⟩ : State)) hpos
      · rfl
    · rfl

section CapTransfer

open Proofs.CapBall Equiv Equiv.Perm

private theorem cap_edge_root {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).edge (Sum.inl X.root) = Sum.inr 1 := by
  exact Cap.glueEdge_inl_root X Cap.capαG 1 hfix

private theorem cap_edge_edge_root {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).edge (Sum.inl (X.edge X.root)) = Sum.inr 0 := by
  change Cap.glueEdge X Cap.capαG 1 (Sum.inl (X.edge X.root)) = _
  rw [Cap.glueEdge_inl_edge_root X Cap.capαG 1 (Cap.capαG_ne 1)]
  exact congrArg Sum.inr (by decide)

private theorem cap_edge_other {D : Type} [DecidableEq D] (X : Cap.AMap D)
    {d : D} (h1 : d ≠ X.root) (h2 : d ≠ X.edge X.root) :
    (Cap.cap X).edge (Sum.inl d) = Sum.inl (X.edge d) := by
  exact Cap.glueEdge_inl_other X Cap.capαG 1 h1 h2

private theorem cap_vertex_root {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).vertex (Sum.inl X.root) = Sum.inr 2 := by
  rw [Cap.cap_vertex, Cap.glueEdge_inl_root X Cap.capαG 1 hfix]
  exact congrArg Sum.inr (by decide)

private theorem cap_vertex_edge_root {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).vertex (Sum.inl (X.edge X.root)) = Sum.inr 1 := by
  rw [Cap.cap_vertex, Cap.glueEdge_inl_edge_root X Cap.capαG 1 (Cap.capαG_ne 1)]
  exact congrArg Sum.inr (by decide)

private theorem cap_vertex_other {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) {d : D} (h1 : d ≠ X.root)
    (h2 : d ≠ X.edge X.root) :
    (Cap.cap X).vertex (Sum.inl d) = Sum.inl (X.vertex d) := by
  rw [Cap.cap_vertex, Cap.glueEdge_inl_other X Cap.capαG 1 h1 h2]
  exact congrArg Sum.inl (by rw [Cap.AMap.face_apply, hα])

private theorem cap_vertex_zero {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (_hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).vertex (Sum.inr 0) = Sum.inl (X.vertex X.root) := by
  have h := Cap.glueEdge_inr_αG X Cap.capαG 1 (Cap.capαG_invol 1) (Cap.capαG_ne 1)
  rw [show Cap.capαG 1 = 0 by decide] at h
  rw [Cap.cap_vertex, h]
  exact congrArg Sum.inl (by rw [Cap.AMap.face_apply, hα])

private theorem cap_vertex_one {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : X.edge X.root ≠ X.root) :
    (Cap.cap X).vertex (Sum.inr 1) = Sum.inl (X.vertex (X.edge X.root)) := by
  rw [Cap.cap_vertex, Cap.glueEdge_inr_g₀ X Cap.capαG 1 (hα _) hfix]
  rfl

private theorem cap_vertex_two {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).vertex (Sum.inr 2) = Sum.inr 3 := by
  rw [Cap.cap_vertex, Cap.glueEdge_inr_other X Cap.capαG 1 Cap.capαG_invol
    (by decide) (by decide)]
  exact congrArg Sum.inr (by decide)

private theorem cap_vertex_three {D : Type} [DecidableEq D] (X : Cap.AMap D) :
    (Cap.cap X).vertex (Sum.inr 3) = Sum.inr 0 := by
  rw [Cap.cap_vertex, Cap.glueEdge_inr_other X Cap.capαG 1 Cap.capαG_invol
    (by decide) (by decide)]
  exact congrArg Sum.inr (by decide)

private theorem sameVertex_trans {D α : Type} {X : DartMap D α} {a b c : D}
    (hab : X.SameVertex a b) (hbc : X.SameVertex b c) : X.SameVertex a c := by
  obtain ⟨i, rfl⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  exact ⟨j + i, by rw [Function.iterate_add_apply, hj]⟩

private theorem sameVertex_of_sameCycle {D : Type} [Finite D] (C : Peeling.AMap D)
    {a b : D} (h : C.vertex.SameCycle a b) : C.toDartMap.SameVertex a b := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  change ∃ n : ℕ, (⇑C.vertex)^[n] a = b
  exact ⟨n, by simpa only [Equiv.Perm.coe_pow] using hn⟩

private theorem sameCycle_of_sameVertex {D : Type} (C : Peeling.AMap D)
    {a b : D} (h : C.toDartMap.SameVertex a b) : C.vertex.SameCycle a b := by
  obtain ⟨n, hn⟩ := h
  change (⇑C.vertex)^[n] a = b at hn
  exact ⟨n, by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hn⟩

private theorem cap_sameVertex_proj {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) {x y : D ⊕ Fin 4}
    (hxy : (capDartMap X).SameVertex x y) :
    (toPeeling X).toDartMap.SameVertex (capProj X x) (capProj X y) := by
  obtain ⟨k, hk⟩ := hxy
  induction k generalizing x with
  | zero => exact ⟨0, by simpa using congrArg (capProj X) hk⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      have hs : (toPeeling X).toDartMap.SameVertex (capProj X x)
          (capProj X ((Cap.cap X).vertex x)) := by
        rcases x with d | i
        · by_cases h1 : d = X.root
          · subst d; rw [cap_vertex_root X (hfix _)]; exact ⟨0, rfl⟩
          by_cases h2 : d = X.edge X.root
          · subst d; rw [cap_vertex_edge_root X]; exact ⟨0, rfl⟩
          · rw [cap_vertex_other X hα h1 h2]
            exact ⟨1, rfl⟩
        · rcases Cap.fin4_cases i with rfl | rfl | rfl | rfl
          · rw [cap_vertex_zero X hα (hfix _)]; exact ⟨1, rfl⟩
          · rw [cap_vertex_one X hα (hfix _)]; exact ⟨1, rfl⟩
          · rw [cap_vertex_two X]; exact ⟨0, rfl⟩
          · rw [cap_vertex_three X]; exact ⟨0, rfl⟩
      exact sameVertex_trans hs (ih hk)

private theorem cap_sameVertex_lift {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d) {d e : D}
    (hde : (toPeeling X).toDartMap.SameVertex d e) :
    (capDartMap X).SameVertex (Sum.inl d) (Sum.inl e) := by
  obtain ⟨k, hk⟩ := hde
  induction k generalizing d with
  | zero =>
      obtain rfl : d = e := by simpa using hk
      exact ⟨0, rfl⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      have hs : (capDartMap X).SameVertex (Sum.inl d) (Sum.inl (X.vertex d)) := by
        by_cases h1 : d = X.root
        · subst d
          refine ⟨4, ?_⟩
          show (Cap.cap X).vertex ((Cap.cap X).vertex ((Cap.cap X).vertex
            ((Cap.cap X).vertex (Sum.inl X.root)))) = _
          rw [cap_vertex_root X (hfix _), cap_vertex_two X, cap_vertex_three X,
            cap_vertex_zero X hα (hfix _)]
        · by_cases h2 : d = X.edge X.root
          · subst d
            refine ⟨2, ?_⟩
            show (Cap.cap X).vertex ((Cap.cap X).vertex (Sum.inl (X.edge X.root))) = _
            rw [cap_vertex_edge_root X, cap_vertex_one X hα (hfix _)]
          · exact ⟨1, cap_vertex_other X hα h1 h2⟩
      exact sameVertex_trans hs (ih hk)

private theorem cap_edge_inl_proj {D : Type} [DecidableEq D] (X : Cap.AMap D)
    (hα : X.edge (X.edge X.root) = X.root) (hfix : ∀ d, X.edge d ≠ d) (d : D) :
    capProj X ((Cap.cap X).edge (Sum.inl d)) = X.edge d := by
  by_cases h1 : d = X.root
  · subst d
    rw [cap_edge_root X (hfix _)]
    rfl
  by_cases h2 : d = X.edge X.root
  · subst d
    rw [cap_edge_edge_root X]
    simpa [capProj] using hα.symm
  calc
    capProj X ((Cap.cap X).edge (Sum.inl d)) = capProj X (Sum.inl (X.edge d)) :=
      congrArg (capProj X) (cap_edge_other X h1 h2)
    _ = X.edge d := rfl

private theorem aiso_rep_realize {D : Type} [Finite D] [DecidableEq D]
    (Y : Cap.AMap D) (hY : Y.Valid) :
    Peeling.AIso (Peeling.rep (Cap.realize Y hY)) (toPeeling Y) := by
  have hraw : RawBoundaryMapIso (Peeling.repRaw (Cap.realize Y hY).2)
      (Peeling.toRaw (M := toPeeling Y) hY) := by
    apply BoundaryMap.ofRaw_eq_iff.mp
    exact Peeling.ofRaw_repRaw _
  exact ((Peeling.aiso_iff_rawIso _ _).mpr hraw).trans
    (Peeling.aiso_toRaw (M := toPeeling Y) hY).symm

private theorem cap_cycle_iff {D : Type} [Finite D] [DecidableEq D] (X : Cap.AMap D)
    (hX : X.Valid) (a b : D ⊕ Fin 4) :
    (Cap.cap X).vertex.SameCycle a b ↔ X.vertex.SameCycle (capProj X a) (capProj X b) := by
  constructor
  · intro h
    exact sameCycle_of_sameVertex (toPeeling X)
      (cap_sameVertex_proj X hX.1 hX.2.1 (sameVertex_of_sameCycle (toPeeling (Cap.cap X)) h))
  · intro h
    have key (z : D ⊕ Fin 4) : (Cap.cap X).vertex.SameCycle z (Sum.inl (capProj X z)) := by
      have h0 : (Cap.cap X).vertex.SameCycle (Sum.inl X.root) (Sum.inr 0) :=
        (Cap.sameCycle_of_eq (cap_vertex_root X (hX.2.1 _))).trans
          ((Cap.sameCycle_of_eq (cap_vertex_two X)).trans (Cap.sameCycle_of_eq (cap_vertex_three X)))
      rcases z with d | i
      · exact SameCycle.refl _ _
      · rcases Cap.fin4_cases i with rfl | rfl | rfl | rfl
        · exact h0.symm
        · exact (Cap.sameCycle_of_eq (cap_vertex_edge_root X)).symm
        · exact (Cap.sameCycle_of_eq (cap_vertex_root X (hX.2.1 _))).symm
        · exact ((Cap.sameCycle_of_eq (cap_vertex_root X (hX.2.1 _))).trans
            (Cap.sameCycle_of_eq (cap_vertex_two X))).symm
    have hl := sameCycle_of_sameVertex (toPeeling (Cap.cap X))
      (cap_sameVertex_lift X hX.1 hX.2.1 (sameVertex_of_sameCycle (toPeeling X) h))
    exact (key a).trans (hl.trans (key b).symm)

private theorem cap_region_to_sphere {D : Type} [Fintype D] [DecidableEq D] (X : Cap.AMap D)
    (hX : X.Valid) (κ : D → Colour) (hn : κ X.root ≠ κ (X.edge X.root))
    (S : Set (D ⊕ Fin 4)) {L : ℕ} (hS : S.encard ≤ L)
    (hr : (Cap.cap X).root ∈ S) (hf : Set.MapsTo (Cap.cap X).face S S)
    (hb : ∀ d ∈ S, (Cap.cap X).edge d ∉ S →
      κ (capProj X d) = κ (capProj X ((Cap.cap X).edge d))) :
    ∃ R : Set D, R.encard ≤ L ∧ X.root ∈ R ∧ Set.MapsTo X.face R R ∧
      ∀ d ∈ R, κ d ≠ κ (X.edge d) → X.edge d ∈ R := by
  have hc : ∀ d ∈ S, κ (capProj X d) ≠ κ (capProj X ((Cap.cap X).edge d)) →
      (Cap.cap X).edge d ∈ S := fun d hd h => Classical.byContradiction fun he => h (hb d hd he)
  have hg0 : Sum.inr 0 ∈ S := hf hr
  have hg1 : Sum.inr 1 ∈ S := by
    have h := hf hg0
    rwa [Cap.cap_face X hX.1] at h
  have ha0 : (Cap.cap X).edge (Sum.inr 0) = Sum.inl (X.edge X.root) := by
    rw [← cap_edge_edge_root X, (Cap.cap_valid X hX.1 hX.2.1 hX).1]
  have ha1 : (Cap.cap X).edge (Sum.inr 1) = Sum.inl X.root := by
    rw [← cap_edge_root X (hX.2.1 _), (Cap.cap_valid X hX.1 hX.2.1 hX).1]
  have hroot : Sum.inl X.root ∈ S := by
    rw [← ha1]
    apply hc _ hg1
    rw [ha1]
    exact hn.symm
  have hedge : Sum.inl (X.edge X.root) ∈ S := by
    rw [← ha0]
    apply hc _ hg0
    rw [ha0]
    exact hn
  let R : Set D := Sum.inl ⁻¹' S
  refine ⟨R, ?_, hroot, ?_, ?_⟩
  · exact (Set.encard_le_encard_of_injOn (f := Sum.inl) (fun _ hd => hd)
      Sum.inl_injective.injOn).trans hS
  · intro d hd
    have h := hf hd
    rw [Cap.cap_face X hX.1] at h
    exact h
  · intro d hd hdiff
    by_cases h0 : d = X.root
    · exact h0 ▸ hedge
    by_cases h1 : d = X.edge X.root
    · subst d
      change Sum.inl (X.edge (X.edge X.root)) ∈ S
      rwa [hX.1]
    change Sum.inl (X.edge d) ∈ S
    rw [← cap_edge_other X h0 h1]
    exact hc _ hd (by rwa [cap_edge_inl_proj X (hX.1 _) hX.2.1])

end CapTransfer

open Peeling.Proofs.ClosureGeometry Proofs.PeelingExplore Proofs.CapBall Equiv Equiv.Perm

private theorem cost_drop (h : History) (i : ℕ) : History.cost (h.drop i) ≤ h.cost := by
  induction i generalizing h with
  | zero => rfl
  | succ i ih =>
    cases h with
    | nil => rfl
    | cons s h => exact (ih h).trans (Nat.le_add_right _ _)

private theorem coloured_bound {m j n N : ℕ} (M : BoundaryMap m)
    (hM : (some ⟨m, M⟩ : ExposureBoundaryMap) ∈ sphereTriangulations N)
    (U : SimpleBoundaryTriangulation j 1)
    (e : Fin (2 * U.1.1.1) ≃ Fin (2 * m) ⊕ Fin 4)
    (he : ∀ d, e ((rep U.1.1).edge d) = (Cap.cap (Cap.toA (chosenRaw M))).edge (e d))
    (hv : ∀ d, e ((rep U.1.1).vertex d) = (Cap.cap (Cap.toA (chosenRaw M))).vertex (e d))
    (hr : e (rep U.1.1).root = (Cap.cap (Cap.toA (chosenRaw M))).root)
    (ξ : ℕ → Colour) (hn : (explore (ifaceRule ξ) n U).length = n)
    (hnice : NiceStart whiteArc blackArc ξ (explore (ifaceRule ξ) n U))
    (hkilled : ¬ ArcAlive whiteArc blackArc ξ (explore (ifaceRule ξ) n U))
    (κ : Fin (2 * m) → Colour) (hκ : IsCycleConst (chosenRaw M).rotation.vertex κ)
    (hc : ∀ t ≤ n, ∀ d, bornAt U (ifaceRule ξ) t = some d →
      κ (capProj (Cap.toA (chosenRaw M)) (e d)) = ξ t) :
    let b : BallType Colour := ⟨some ⟨m, M⟩, κ⟩
    b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤
      (6 * ((explore (ifaceRule ξ) n U).cost + n + 2) : ℕ) := by
  let R := chosenRaw M
  let X := Cap.toA R
  let r := ifaceRule ξ
  let h := explore r n U
  have hX : X.Valid := Cap.toA_valid R
  have hf (d : Fin (2 * U.1.1.1)) : e ((rep U.1.1).face d) = (Cap.cap X).face (e d) :=
    iso_face (N := toPeeling (Cap.cap X)) he hv d
  obtain ⟨hstart, h0, h1⟩ := nice_start_colours (follows_explore n U) hnice
  have hpos : 1 ≤ n := hn ▸ hnice.1
  have hfirst : explore r 1 U = [.grow (r [])] := by
    rw [explore_drop n U hn 1 hpos]
    simpa only [hn] using hstart
  have hw : κ X.root = .white := by
    have hh := hc 0 (Nat.zero_le _) _ (bornAt_zero U r)
    rw [hr] at hh
    exact hh.trans h0
  have hb : κ (X.edge X.root) = .black := by
    have hh := hc 1 hpos _ (bornAt_one U r hfirst)
    rw [hf, hf, hr] at hh
    rw [Cap.cap_face X hX.1] at hh
    exact hh.trans h1
  have hdiff : κ X.root ≠ κ (X.edge X.root) := by rw [hw, hb]; decide
  obtain ⟨i, hi, c, hm⟩ := killed_prefix_mono h0 hkilled
  let k := n - i
  have hle : k ≤ n := Nat.sub_le _ _
  have hp : 1 ≤ k := by change i < h.length at hi; change h.length = n at hn; omega
  have hcut : explore r k U = h.drop i := by
    rw [explore_drop n U hn k hle]
    congr 1
    change n - (n - i) = i
    change i < h.length at hi
    change h.length = n at hn
    omega
  have hlen : (explore r k U).length = k := by rw [hcut, List.length_drop, hn]
  have hgrow : (explore r k U).drop (k - 1) = [.grow (r [])] := by
    rw [← explore_drop k U hlen 1 hp]
    exact hfirst
  let κ' : Fin (2 * U.1.1.1) → Colour := κ ∘ capProj X ∘ e
  have hκ' : ∀ a b, (rep U.1.1).vertex.SameCycle a b → κ' a = κ' b :=
    fun a b hab => hκ.eq_of_sameCycle ((cap_cycle_iff X hX _ _).mp
      ((conj_sameCycle e hv).mpr hab))
  obtain ⟨S, hSc, hSr, hSf, hSb⟩ := region_of_monochromatic_hole U r hlen hgrow κ' hκ' ξ
    (fun t ht d hd => hc t (ht.trans hle) d hd) c (by simpa only [hcut] using hm)
  let A := e.symm ⁻¹' S
  have hA : A.encard ≤ (6 * ((explore r k U).cost + k + 2) : ℕ) := by
    rw [show A = e.symm ⁻¹' S from rfl, Set.encard_preimage_of_bijective e.symm.bijective]
    exact hSc
  have hAr : (Cap.cap X).root ∈ A := by
    change e.symm (Cap.cap X).root ∈ S
    rwa [← hr, Equiv.symm_apply_apply]
  have hAf : Set.MapsTo (Cap.cap X).face A A := by
    intro d hd
    change e.symm ((Cap.cap X).face d) ∈ S
    have hs := (hf (e.symm d)).trans (congrArg (Cap.cap X).face (e.apply_symm_apply d))
    rw [e.symm_apply_eq.mpr hs.symm]
    exact hSf hd
  have hAb : ∀ d ∈ A, (Cap.cap X).edge d ∉ A →
      κ (capProj X d) = κ (capProj X ((Cap.cap X).edge d)) := by
    intro d hd hd'
    have hde : e.symm ((Cap.cap X).edge d) = (rep U.1.1).edge (e.symm d) :=
      e.symm_apply_eq.mpr (((he (e.symm d)).trans (congrArg (Cap.cap X).edge (e.apply_symm_apply d))).symm)
    have hh := hSb (e.symm d) hd (hde ▸ hd')
    have heq : e ((rep U.1.1).edge (e.symm d)) = (Cap.cap X).edge d := by rw [he, e.apply_symm_apply]
    simpa only [κ', Function.comp_apply, Equiv.apply_symm_apply, heq] using hh.1.trans hh.2.symm
  obtain ⟨B, hBc, hBr, hBf, hBe⟩ := cap_region_to_sphere X hX κ hdiff A hA hAr hAf hAb
  let Y := DartMap.ofRawMap R κ
  have hy : Y.IsColTri := BallType.IsColouredTriangulation.isColTri
    ⟨hM.1, (isVertexColouring_ofRawMap_iff _ κ).mpr hκ⟩
  have hnY : Y.IsNice := ⟨X.root, rfl, Set.mem_univ _, hw, hb⟩
  refine ⟨hnY, (perimeter_le_of_confined hy hnY (ρ := X.root) rfl B hBc hBr hBf hBe).trans ?_⟩
  exact_mod_cast (show 6 * ((explore r k U).cost + k + 2) ≤ 6 * (h.cost + n + 2) by
    have hcost : (explore r k U).cost ≤ h.cost := hcut.symm ▸ cost_drop h i
    omega)

open scoped Classical in
private theorem cylinder_weight {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (g : Fin k → Ω) (hg : Function.Injective g)
    (c : Fin k → Colour) :
    (∑ κ : Ω → Colour, if κ ∘ g = c then ∏ x, colourProb a (κ x) else 0) =
      prefixWeight a c := by
  classical
  have hc : IsCycleConst (1 : Equiv.Perm (Fin k)) c := fun _ => rfl
  have huniv : cycleMins (1 : Equiv.Perm (Fin k)) = Finset.univ := by
    ext i
    simp [mem_cycleMins, IsCycleMin]
  have h := sum_constrained (1 : Equiv.Perm (Fin k)) g
    (fun i j => by simpa using (hg.eq_iff (a := i) (b := j))) (colourProb a)
    (colourProb_add ha0 ha1) c
  rw [ite_eq_left hc, huniv, ← prefixWeight_eq_prod] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro κ _
  split_ifs with h h' h''
  · rfl
  · exact (h' (congrFun h)).elim
  · exact (h (funext h'')).elim
  · rfl

open scoped Classical in
private theorem sum_product_colours {Ω : Type} [Fintype Ω] [DecidableEq Ω] {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ κ : Ω → Colour, ∏ x, colourProb a (κ x) = 1 := by
  classical
  rw [← Finset.sum_congr Fintype.piFinset_univ (fun _ _ => rfl),
    ← Finset.prod_univ_sum (fun _ : Ω => Finset.univ)]
  simp [sum_colour, colourProb_add ha0 ha1]

open scoped Classical in
private theorem discard_auxiliary_colours {Ω J : Type} [Fintype Ω] [Fintype J] [DecidableEq Ω] [DecidableEq J] {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (P : (Ω → Colour) → Prop) :
    (∑ κ : Ω ⊕ J → Colour, if P (κ ∘ Sum.inl) then ∏ x, colourProb a (κ x) else 0) =
      ∑ κ : Ω → Colour, if P κ then ∏ x, colourProb a (κ x) else 0 := by
  classical
  let e := Equiv.sumArrowEquivProdArrow Ω J Colour
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro κ _
  by_cases h : P κ
  · rw [ite_eq_left h, ← mul_one (∏ x, colourProb a (κ x)), ← sum_product_colours (Ω := J) ha0 ha1,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    rw [ite_eq_left (show P (e.symm (κ, η) ∘ Sum.inl) from h), Fintype.prod_sum_type]
    rfl
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun η _ => ite_eq_right (show ¬ P (e.symm (κ, η) ∘ Sum.inl) from h)

open scoped Classical in
private theorem sum_disjoint_prefixes {Ω I : Type} [Fintype Ω] [DecidableEq Ω] {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {k : ℕ} (F : Finset I) (c : I → Fin k → Colour)
    (g : (Fin k → Colour) → Fin k → Ω) (P : (Ω → Colour) → Prop)
    (hinj : ∀ i ∈ F, Function.Injective (g (c i)))
    (hdisj : ∀ κ i j, i ∈ F → j ∈ F → κ ∘ g (c i) = c i → κ ∘ g (c j) = c j → i = j)
    (hP : ∀ κ i, i ∈ F → κ ∘ g (c i) = c i → P κ) :
    (∑ i ∈ F, prefixWeight a (c i)) ≤
      ∑ κ : Ω → Colour, if P κ then ∏ x, colourProb a (κ x) else 0 := by
  classical
  calc
    _ = ∑ i ∈ F, ∑ κ : Ω → Colour,
        if κ ∘ g (c i) = c i then ∏ x, colourProb a (κ x) else 0 :=
      Finset.sum_congr rfl fun i hi => (cylinder_weight ha0 ha1 _ (hinj i hi) _).symm
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro κ _
      by_cases h : ∃ i ∈ F, κ ∘ g (c i) = c i
      · obtain ⟨i, hi, hκ⟩ := h
        rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left hκ, ite_eq_left (hP κ i hi hκ)]
        intro j hj hji
        exact ite_eq_right fun h' => hji (hdisj κ j i hj hi h' hκ)
      · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun h' => h ⟨i, hi, h'⟩]
        exact zero_le

open scoped Classical in
private theorem vertex_colour_sum {m : ℕ} (a : ℝ) (M : BoundaryMap m)
    (E : Set (BallType Colour)) :
    (∑' κ : Fin (2 * m) → Colour,
      if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour) ∈ E then colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) =
    ∑ c : cycleMins (chosenRaw M).rotation.vertex → Colour,
      if (⟨some ⟨m, M⟩, c ∘ cycleMinSub (chosenRaw M).rotation.vertex⟩ : BallType Colour) ∈ E then
        ∏ x, colourProb a (c x) else 0 := by
  let π := (chosenRaw M).rotation.vertex
  let f (κ : Fin (2 * m) → Colour) :=
    if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour) ∈ E then
      ∏ d ∈ cycleMins π, colourProb a (κ d) else 0
  rw [tsum_fintype]
  calc
    _ = ∑ κ : Fin (2 * m) → Colour, if IsCycleConst π κ then f κ else 0 := by
      apply Finset.sum_congr rfl
      intro κ _
      rw [colourWeight_some]
      unfold f
      split_ifs <;> rfl
    _ = _ := by
      rw [sum_isCycleConst_eq]
      apply Finset.sum_congr rfl
      intro c _
      change (if (⟨some ⟨m, M⟩, c ∘ cycleMinSub π⟩ : BallType Colour) ∈ E then
        ∏ d ∈ cycleMins π, colourProb a (c (cycleMinSub π d)) else 0) = _
      apply if_congr Iff.rfl _ rfl
      rw [← Finset.prod_coe_sort (cycleMins π)]
      exact Finset.prod_congr rfl fun d _ => by rw [cycleMinSub_coe]

private theorem capF_exposure {N m : ℕ} (M : BoundaryMap m)
    (hM : (some ⟨m, M⟩ : ExposureBoundaryMap) ∈ sphereTriangulations N)
    (r : History → ℕ) (n : ℕ) :
    let T : Cap.SphereRep N := ⟨⟨m, M⟩, (Cap.mem_sphereTriangulations_iff M N).mp hM⟩
    ExistsUipt.peelingExposure r N n (some ⟨m, M⟩) = explore r n (Cap.capF N T) := by
  let T : Cap.SphereRep N := ⟨⟨m, M⟩, (Cap.mem_sphereTriangulations_iff M N).mp hM⟩
  have hn := Cap.three_le_of_sphereRep T
  have h : (Cap.toSphereSet N T) = ⟨some ⟨m, M⟩, hM⟩ := rfl
  change _ = explore r n (Cap.capF N T)
  rw [ExistsUipt.peelingExposure, dite_eq_left (And.intro hn hM), ← h]
  change explore r n (Cap.capEquiv hn (Cap.toSphereSet N T)) = _
  unfold Cap.capEquiv
  simp only [Equiv.trans_apply]
  let e := Equiv.ofBijective (Cap.toSphereSet N) (Cap.toSphereSet_bijective N)
  change explore r n (Cap.capF N (e.symm (e T))) = _
  rw [e.symm_apply_apply]

/-- Coloured histories with a nice start and a killed prefix transfer to
a bounded-perimeter event on finite coloured spheres. -/
theorem percolate_ge {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ)
    (F : Finset ((Fin (n + 1) → Colour) × Peeling.History))
    (hF : ∀ ce ∈ F, ce.2.length = n ∧
      Peeling.History.Follows (Peeling.ifaceRule (Peeling.colourExtend ce.1)) ce.2 ∧
      Peeling.NiceStart Peeling.whiteArc Peeling.blackArc (Peeling.colourExtend ce.1) ce.2 ∧
      ¬ Peeling.ArcAlive Peeling.whiteArc Peeling.blackArc (Peeling.colourExtend ce.1) ce.2) :
    ∃ L : ℕ, ∀ N : ℕ, ∑ ce ∈ F, Peeling.prefixWeight a ce.1 *
        uniformTriangulation N
          {T | ExistsUipt.peelingExposure (Peeling.ifaceRule (Peeling.colourExtend ce.1)) N n T = ce.2} ≤
      percolate a (uniformTriangulation N)
        {b | b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤ (L : ℕ∞)} := by
  classical
  let L := F.sup (fun ce => 6 * (ce.2.cost + n + 2))
  let E : Set (BallType Colour) := {b | b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤ (L : ℕ∞)}
  refine ⟨L, fun N => transfer_by_shape a N F (fun ce => prefixWeight a ce.1)
    (fun ce => {T | ExistsUipt.peelingExposure (ifaceRule (colourExtend ce.1)) N n T = ce.2}) E ?_⟩
  intro T hT
  obtain ⟨⟨m, M⟩, rfl⟩ := Cap.exists_some_of_mem hT
  let R := chosenRaw M
  let X := Cap.toA R
  let T₀ : Cap.SphereRep N := ⟨⟨m, M⟩, (Cap.mem_sphereTriangulations_iff M N).mp hT⟩
  let U := Cap.capF N T₀
  have hX : X.Valid := Cap.toA_valid R
  obtain ⟨e, he, hv, hr⟩ : AIso (rep U.1.1) (toPeeling (Cap.cap X)) :=
    aiso_rep_realize (Cap.cap X) (Cap.cap_valid X hX.1 hX.2.1 hX)
  let r (c : Fin (n + 1) → Colour) := ifaceRule (colourExtend c)
  let G := F.filter fun ce => explore (r ce.1) n U = ce.2
  have hsum : (∑ ce ∈ F, if (some ⟨m, M⟩ : ExposureBoundaryMap) ∈
      {T | ExistsUipt.peelingExposure (r ce.1) N n T = ce.2} then prefixWeight a ce.1 else 0) =
      ∑ ce ∈ G, prefixWeight a ce.1 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun ce _ => by
      change (if ExistsUipt.peelingExposure (r ce.1) N n (some ⟨m, M⟩) = ce.2 then _ else _) = _
      rw [capF_exposure M hT])
  refine le_trans (b := ∑ ce ∈ G, prefixWeight a ce.1) ?_ ?_
  · apply Eq.le
    refine (Finset.sum_congr rfl fun ce _ => ?_).trans hsum
    exact ite_inst_congr _ _ _ _
  refine le_trans ?_ ((vertex_colour_sum a M E).ge.trans
    (ENNReal.tsum_le_tsum fun κ => (ite_inst_congr _ _ _ _).le))
  let π := R.rotation.vertex
  let Ω := cycleMins π
  -- A split receives its own auxiliary Bernoulli coordinate.
  let g (c : Fin (n + 1) → Colour) (i : Fin (n + 1)) : Ω ⊕ Fin (n + 1) :=
    match bornAt U (r c) i with
    | none => Sum.inr i
    | some d => Sum.inl (cycleMinSub π (capProj X (e d)))
  let P (κ : Ω → Colour) : Prop :=
    (⟨some ⟨m, M⟩, κ ∘ cycleMinSub π⟩ : BallType Colour) ∈ E
  change (∑ ce ∈ G, prefixWeight a ce.1) ≤
    ∑ κ : Ω → Colour, @ite ℝ≥0∞ (P κ) (Classical.propDecidable _) (∏ x, colourProb a (κ x)) 0
  refine le_trans ?_ (discard_auxiliary_colours (Ω := ↥Ω) (J := Fin (n + 1)) ha0 ha1 P).le
  refine sum_disjoint_prefixes ha0 ha1 G Prod.fst g (fun κ => P (κ ∘ Sum.inl)) ?_ ?_ ?_
  · intro ce hce
    obtain ⟨hf, hx⟩ := Finset.mem_filter.mp hce
    have hlen : (explore (r ce.1) n U).length = n := hx ▸ (hF ce hf).1
    have hneq (i j : Fin (n + 1)) (hij : i < j) : g ce.1 i ≠ g ce.1 j := by
      unfold g
      cases hi : bornAt U (r ce.1) i <;> cases hj : bornAt U (r ce.1) j
      · exact fun hh => hij.ne (Sum.inr_injective hh)
      · intro hh
        cases hh
      · intro hh
        cases hh
      · rename_i d d'
        intro hh
        have hcyc := (cycleMinSub_eq_iff π _ _).mp (Sum.inl_injective hh)
        exact bornAt_distinct U (r ce.1) hlen hij
          (Nat.le_of_lt_succ j.isLt) hi hj ((conj_sameCycle e hv).mp
            ((cap_cycle_iff X hX _ _).mpr hcyc))
    intro i j hh
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hneq i j hij hh).elim
    · exact hij
    · exact (hneq j i hij hh.symm).elim
  · intro κ ce ce' hce hce' hc hc'
    have hcol : ce.1 = ce'.1 := adaptive_prefix_unique g (fun i hi => by
      have hh : ∀ t < i.val, colourExtend ce.1 t = colourExtend ce'.1 t := by
        intro t ht
        have htn : t < n + 1 := ht.trans i.isLt
        simp only [colourExtend, dite_eq_left htn]
        exact hi ⟨t, htn⟩ ht
      unfold g
      rw [bornAt_congr U (exploreState_congr_prefix U i hh)]) κ hc hc'
    exact Prod.ext hcol ((Finset.mem_filter.mp hce).2.symm.trans
      (hcol ▸ (Finset.mem_filter.mp hce').2))
  · intro κ ce hce hκ
    obtain ⟨hf, hx⟩ := Finset.mem_filter.mp hce
    have hh := hF ce hf
    let κ₀ : Fin (2 * m) → Colour := κ ∘ Sum.inl ∘ cycleMinSub π
    obtain ⟨hnice, hbd⟩ := coloured_bound M hT U e he hv hr (colourExtend ce.1)
      (hx ▸ hh.1) (hx ▸ hh.2.2.1) (hx ▸ hh.2.2.2) κ₀ (isCycleConst_comp_cycleMinSub π (κ ∘ Sum.inl))
      (fun t ht d hd => by
        have hti : t < n + 1 := Nat.lt_succ_of_le ht
        let i : Fin (n + 1) := ⟨t, hti⟩
        have hg : g ce.1 i = Sum.inl (cycleMinSub π (capProj X (e d))) := by
          change bornAt U (r ce.1) t = some d at hd
          change (match bornAt U (r ce.1) t with
            | none => Sum.inr i
            | some d => Sum.inl (cycleMinSub π (capProj X (e d)))) = _
          rw [hd]
        have hc := congrFun hκ i
        simpa only [Function.comp_apply, hg, colourExtend, dite_eq_left hti, κ₀, i] using hc)
    refine ⟨hnice, hbd.trans ?_⟩
    rw [hx]
    exact_mod_cast (Finset.le_sup (f := fun ce => 6 * (ce.2.cost + n + 2)) hf)

end PercolationLooptrees.Proofs.Closure
