module

public import PercolationLooptrees.Proofs.Shared.QExplicit
public import PercolationLooptrees.Proofs.Shared.LibraryBridge
public import PercolationLooptrees.Proofs.Shared.Cap
public import PercolationLooptrees.Proofs.Shared.HullShape
public import PercolationLooptrees.Proofs.Shared.HullPartition
public import PercolationLooptrees.Proofs.Proposition21Weighted
public import PercolationLooptrees.Proofs.Proposition21Finite
public import PercolationLooptrees.Proofs.Proposition42Zero
public import PercolationLooptrees.Proofs.BoltzmannPartitionEq

/-!
# Proposition 5.1 from the weighted coloured count

The analytic input is the weighted count of coloured triangulations with prescribed white and
black hulls.  Everything else in this file is a computation with the two explicit discrete
measures and the hull weights.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees MeasureTheory
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.Proposition51

private lemma rc_nonneg : 0 ≤ rc := by
  rw [rc]
  positivity

private lemma rc_pos : 0 < rc := by
  rw [rc]
  positivity

private lemma one_sub_nonneg {a : ℝ} (ha1 : a < 1) : 0 ≤ 1 - a := by linarith

open scoped Classical in
private lemma percolate_apply (a : ℝ) (P : Measure ExposureBoundaryMap)
    (s : Set (BallType Colour)) :
    percolate a P s = ∑' b : BallType Colour,
      if b ∈ s then P {b.shape} * colourWeight a b else 0 := by
  classical
  simp only [percolate, Measure.sum_apply _ MeasurableSet.of_discrete,
    Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]

private lemma boltzmannLaw_singleton (T : ExposureBoundaryMap) :
    boltzmannLaw {T} = boltzmannPartition⁻¹ * boltzmannWeight T := by
  classical
  simp only [boltzmannLaw, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  rw [tsum_eq_single T (fun U hU => by simp [hU])]
  simp

private lemma dartMap_blackPerimeter_ne_top {D : Type} [Finite D]
    (X : DartMap D Colour) : X.blackPerimeter ≠ ⊤ := by
  classical
  cases hr : X.root with
  | none => simp [DartMap.blackPerimeter, hr]
  | some ρ =>
      simp only [DartMap.blackPerimeter, hr, DartMap.hullPerimeterAt]
      exact (Set.toFinite _).encard_lt_top.ne

private lemma blackPerimeter_ne_top (b : BallType Colour) : b.blackPerimeter ≠ ⊤ := by
  rcases b with ⟨T, κ⟩
  cases T with
  | none => simp [BallType.blackPerimeter]
  | some M =>
      rcases M with ⟨m, M⟩
      exact dartMap_blackPerimeter_ne_top (D := Fin (2 * m)) (DartMap.ofRawMap (chosenRaw M) κ)

private lemma perimeter_some_pos (M : Σ m, BoundaryMap m) :
    0 < ExposureBoundaryMap.perimeter (some M) := by
  rcases M with ⟨m, M⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  simpa [ExposureBoundaryMap.perimeter_some] using R.perimeter_pos

open scoped Classical in
private lemma colourWeight_eq_zero_of_not_vertexColouring {a : ℝ} {b : BallType Colour}
    (hb : ¬b.IsVertexColouring) : colourWeight a b = 0 := by
  rcases b with ⟨T, κ⟩
  cases T with
  | none => exact (hb trivial).elim
  | some M =>
      change (if (DartMap.ofRawMap (chosenRaw M.2) κ).IsVertexColouring then _ else 0) = 0
      simp only [BallType.IsVertexColouring] at hb
      rw [ite_eq_right hb]

open scoped Classical in
private lemma Qhull_apply (a : ℝ) (s : Set ExposureBoundaryMap) :
    Qhull a s = (∑' T : ExposureBoundaryMap,
        if T ∈ s then exposureWeight a T else 0) +
      if none ∈ s then ENNReal.ofReal (a * rc) else 0 := by
  classical
  simp only [Qhull, Q, Measure.add_apply, Measure.sum_apply _ MeasurableSet.of_discrete,
    Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]

open scoped Classical in
private lemma Qhull_singleton (a : ℝ) (T : ExposureBoundaryMap) :
    Qhull a {T} = exposureWeight a T + if T = none then ENNReal.ofReal (a * rc) else 0 := by
  rw [Qhull_apply]
  by_cases h : T = none
  · subst T
    simp
  · have h' : none ≠ T := Ne.symm h
    simp [h, h']

private lemma Qhull_eq_zero_of_not_hull {a : ℝ} {h : ExposureBoundaryMap}
    (hh : ¬IsHullMap h) : Qhull a {h} = 0 := by
  rcases h with _ | M
  · exact (hh (Or.inl rfl)).elim
  · rw [Qhull_singleton]
    have ht : ¬IsTriangulationWithBoundary (some M) := fun ht => hh (Or.inr ht)
    simp [exposureWeight, ht]

private lemma natCard_whiteVertex_leaf : Nat.card (WhiteVertex PlaneTree.leaf) = 1 := by
  let w : WhiteVertex PlaneTree.leaf :=
    ⟨⟨[], PlaneTree.isVertex_nil _⟩, ⟨0, rfl⟩⟩
  let _ : Nonempty (WhiteVertex PlaneTree.leaf) := ⟨w⟩
  let _ : Subsingleton (WhiteVertex PlaneTree.leaf) := ⟨fun u v => by
    apply Subtype.ext
    apply Subtype.ext
    cases hu : u.1.1 with
    | nil =>
        cases hv : v.1.1 with
        | nil => rfl
        | cons i l =>
            have h := v.1.2
            rw [hv] at h
            simp [PlaneTree.IsVertex, PlaneTree.leaf] at h
    | cons i l =>
        have h := u.1.2
        rw [hu] at h
        simp [PlaneTree.IsVertex, PlaneTree.leaf] at h⟩
  exact Nat.card_unique

private lemma exposedVertexCount_none : ExposureBoundaryMap.exposedVertexCount none = 1 := by
  rw [ExposureBoundaryMap.exposedVertexCount_def]
  rw [Proofs.LibraryBridge.scoopTree_none]
  exact natCard_whiteVertex_leaf

private lemma totalVertexCount_none : ExposureBoundaryMap.totalVertexCount none = 1 := by
  exact Proofs.LibraryBridge.totalVertexCount_none

private lemma perimeter_none : ExposureBoundaryMap.perimeter none = 0 := by
  exact Proofs.LibraryBridge.perimeter_none

open scoped Classical in
private lemma hull_weight_single {a : ℝ} (ha0 : 0 < a) {h : ExposureBoundaryMap}
    (hh : IsHullMap h) :
    ENNReal.ofReal (rc ^ h.totalVertexCount) * ENNReal.ofReal (a ^ h.exposedVertexCount) =
      ENNReal.ofReal (12 ^ h.perimeter) * Qhull a {h} := by
  rcases hh with rfl | hh
  · rw [Qhull_singleton]
    simp only [exposureWeight, IsTriangulationWithBoundary, ↓reduceIte, zero_add,
      perimeter_none, pow_zero, ENNReal.ofReal_one, one_mul,
      totalVertexCount_none, exposedVertexCount_none, pow_one]
    rw [← ENNReal.ofReal_mul rc_nonneg]
    congr 1
    ring
  · rcases h with _ | M
    · exact (hh.elim)
    · rw [Qhull_singleton]
      have hne : (some M : ExposureBoundaryMap) ≠ none := by simp
      simp only [hne, ↓reduceIte, add_zero, exposureWeight, hh]
      rw [ExposureBoundaryMap.perimeter_some]
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 12 ^ M.2.perimeter)]
      rw [← ENNReal.ofReal_mul (pow_nonneg rc_nonneg _)]
      apply congrArg ENNReal.ofReal
      rw [inv_pow]
      field_simp

private lemma exposureWeight_zero_of_perimeter_zero {a : ℝ} {T : ExposureBoundaryMap}
    (hT : T.perimeter = 0) : exposureWeight a T = 0 := by
  rcases T with _ | M
  · simp [exposureWeight, IsTriangulationWithBoundary]
  · exact (Nat.ne_of_gt (perimeter_some_pos M) hT).elim

open scoped Classical in
private lemma hull_weight_perimeter_zero {a : ℝ} (_ha : 0 ≤ a) :
    Qhull a {T | T.perimeter = 0} = ENNReal.ofReal (a * rc) := by
  rw [Qhull_apply]
  simp only [Set.mem_ofPred_eq]
  have hsum : (∑' T : ExposureBoundaryMap, @ite ℝ≥0∞ (T ∈ {T | T.perimeter = 0})
      (Classical.propDecidable _) (exposureWeight a T) 0) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro T
    by_cases hT : T.perimeter = 0
    · simp [hT, exposureWeight_zero_of_perimeter_zero hT]
    · simp [hT]
  simp only [perimeter_none, ite_true]
  exact (congrArg (fun x : ℝ≥0∞ => x + ENNReal.ofReal (a * rc)) hsum).trans (zero_add _)

open scoped Classical in
private lemma hull_weight_perimeter {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (∑' T : ExposureBoundaryMap,
      if IsHullMap T ∧ T.perimeter = m then
        ENNReal.ofReal (rc ^ T.totalVertexCount) * ENNReal.ofReal (a ^ T.exposedVertexCount)
      else 0) =
      ENNReal.ofReal (12 ^ m) * Qhull a {T | T.perimeter = m} := by
  by_cases hm : m = 0
  · subst m
    rw [hull_weight_perimeter_zero ha]
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    have hfun : (fun T : ExposureBoundaryMap =>
        if IsHullMap T ∧ T.perimeter = 0 then
          ENNReal.ofReal (rc ^ T.totalVertexCount) * ENNReal.ofReal (a ^ T.exposedVertexCount)
        else 0) = (fun T => if T = none then ENNReal.ofReal (a * rc) else 0) := by
      funext T
      rcases T with _ | M
      · simp only [IsHullMap, totalVertexCount_none, exposedVertexCount_none, perimeter_none,
          pow_one, true_or, true_and, ite_true]
        rw [← ENNReal.ofReal_mul rc_nonneg]
        congr 1
        ring
      · have hp : ExposureBoundaryMap.perimeter (some M) ≠ 0 :=
          Nat.ne_of_gt (perimeter_some_pos M)
        simp [hp]
    rw [hfun, tsum_ite_eq]
  · rw [Qhull_apply]
    have hnone : ExposureBoundaryMap.perimeter (none : ExposureBoundaryMap) ≠ m := by
      rw [perimeter_none]
      exact Ne.symm hm
    simp only [Set.mem_ofPred_eq, hnone, ↓reduceIte, add_zero]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro T
    rcases T with _ | M
    · have hzero : (0 : ℕ) ≠ m := Ne.symm hm
      simp [IsHullMap, IsTriangulationWithBoundary, hzero]
    · by_cases htri : M.2.IsTriangulation
      · by_cases hp : ExposureBoundaryMap.perimeter (some M) = m
        · simp only [hp, and_true, IsHullMap, Option.some_ne_none, false_or,
            IsTriangulationWithBoundary, htri, ite_true, exposureWeight]
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 12 ^ m)]
          rw [← ENNReal.ofReal_mul (pow_nonneg rc_nonneg _)]
          apply congrArg ENNReal.ofReal
          rw [ExposureBoundaryMap.perimeter_some] at hp
          rw [← hp, inv_pow]
          field_simp
        · simp [hp]
      · have hh : ¬IsHullMap (some M) := by simp [IsHullMap, IsTriangulationWithBoundary, htri]
        simp [hh, exposureWeight, IsTriangulationWithBoundary, htri]

private lemma sqrt_432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
  calc
    Real.sqrt 432 = Real.sqrt (12 ^ 2 * 3) := by norm_num
    _ = Real.sqrt (12 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
    _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]

private lemma rc_eq_sqrt : rc = Real.sqrt 3 / 36 := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsquare : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [rc, sqrt_432]
  field_simp
  nlinarith

private lemma partition_constant_identity :
    rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2 = (3 * Real.sqrt 3 - 5) / 216 := by
  have hsquare : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [rc_eq_sqrt]
  nlinarith

private lemma partition_constant_pos :
    0 < rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2 := by
  have hs : (5 : ℝ) / 3 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num [div_pow])
  rw [partition_constant_identity]
  linarith


open scoped Classical in
private def colouredEventWeight (a : ℝ) (h : ExposureBoundaryMap) (b : BallType Colour) : ℝ≥0∞ :=
  if b.IsNice ∧ b.IsWhiteHull h then boltzmannLaw {b.shape} * colourWeight a b else 0

private def vertexFiber (N : ℕ) : Set (BallType Colour) :=
  (fun b : BallType Colour => b.shape.totalVertexCount) ⁻¹' {N}

open scoped Classical in
private lemma boltzmann_slice (a : ℝ) (h : ExposureBoundaryMap) (N m : ℕ) :
    (∑' b : {b : vertexFiber N //
        b.1.blackPerimeter.toNat = m}, colouredEventWeight a h b.1.1) =
      (boltzmannPartition⁻¹ * ENNReal.ofReal (rc ^ N)) *
        ∑' b : BallType Colour,
          (if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
              b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0) := by
  classical
  let e : {b : vertexFiber N // b.1.blackPerimeter.toNat = m} ≃
      {b : BallType Colour // b.shape.totalVertexCount = N ∧ b.blackPerimeter.toNat = m} :=
    { toFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
      invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' b : {b : BallType Colour //
        b.shape.totalVertexCount = N ∧ b.blackPerimeter.toNat = m},
        colouredEventWeight a h b.1 := e.tsum_eq _
    _ = ∑' b : BallType Colour, Set.indicator
        {b : BallType Colour | b.shape.totalVertexCount = N ∧ b.blackPerimeter.toNat = m}
        (colouredEventWeight a h) b := tsum_subtype _ _
    _ = ∑' b : BallType Colour,
        (if b.shape.totalVertexCount = N ∧ b.blackPerimeter.toNat = m then
          colouredEventWeight a h b else 0) := by
      apply tsum_congr
      intro b
      by_cases hb : b.shape.totalVertexCount = N ∧ b.blackPerimeter.toNat = m <;>
        simp [hb]
    _ = ∑' b : BallType Colour, (boltzmannPartition⁻¹ * ENNReal.ofReal (rc ^ N)) *
        (if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
            b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0) := by
      apply tsum_congr
      intro b
      by_cases hV : b.shape.totalVertexCount = N
      · by_cases hm : b.blackPerimeter.toNat = m
        · have hb : b.blackPerimeter = (m : ℕ∞) := by
            rw [← hm]
            exact (ENat.natCast_toNat (blackPerimeter_ne_top b)).symm
          by_cases hS : b.shape ∈ sphereTriangulations N
          · by_cases hE : b.IsNice ∧ b.IsWhiteHull h
            · simp [hV, hS, hE, hb, colouredEventWeight, boltzmannLaw_singleton,
                boltzmannWeight, hS.1]
            · simp [hV, hS, hE, hb, colouredEventWeight]
          · have hST : ¬IsSphereTriangulation b.shape := fun ht => hS ⟨ht, hV⟩
            simp [hV, hS, hST, hb, colouredEventWeight, boltzmannLaw_singleton,
              boltzmannWeight]
        · have hb : b.blackPerimeter ≠ (m : ℕ∞) := by
            intro hb
            have hbn : (b.blackPerimeter.toNat : ℕ∞) = (m : ℕ∞) :=
              (ENat.natCast_toNat (blackPerimeter_ne_top b)).trans hb
            exact hm (ENat.natCast_inj.mp hbn)
          simp [hV, hm, hb, sphereTriangulations]
      · simp [hV, sphereTriangulations]
    _ = _ := ENNReal.tsum_mul_left

open scoped Classical in
private lemma weightedCount_eq_zero_of_perimeter_add_eq_zero {a : ℝ}
    {h : ExposureBoundaryMap} (hh : IsHullMap h) (N m : ℕ) (hz : h.perimeter + m = 0)
    (hpos : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      b.IsWhiteHull none → b.blackPerimeter ≠ 0) :
    (∑' b : BallType Colour,
      (if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
          b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0)) = 0 := by
  have hn : h.perimeter = 0 := by omega
  have hm : m = 0 := by omega
  have hnone : h = none := by
    rcases hh with hnone | hh
    · exact hnone
    · exfalso
      rcases h with _ | M
      · exact (hh.elim)
      · have hp := perimeter_some_pos M
        simp only [ExposureBoundaryMap.perimeter_some] at hn
        omega
  subst h
  subst m
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  by_cases hb : b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull none ∧
      b.blackPerimeter = (0 : ℕ∞)
  · simp only [hb]
    by_cases hvc : b.IsVertexColouring
    · exact (hpos b ⟨hb.1.1, hvc⟩ hb.2.1 hb.2.2.1 hb.2.2.2).elim
    · exact colourWeight_eq_zero_of_not_vertexColouring hvc
  · simp [hb]

private lemma eventWeight_eq_zero_of_not_hull {a : ℝ} {h : ExposureBoundaryMap}
    (hh : ¬IsHullMap h)
    (hhull : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      ∀ h, b.IsWhiteHull h → IsHullMap h) (b : BallType Colour) :
    colouredEventWeight a h b = 0 := by
  classical
  by_cases hE : b.IsNice ∧ b.IsWhiteHull h
  · by_cases hS : IsSphereTriangulation b.shape
    · by_cases hvc : b.IsVertexColouring
      · exact (hh (hhull b ⟨hS, hvc⟩ hE.1 h hE.2)).elim
      · simp [colouredEventWeight, hE, colourWeight_eq_zero_of_not_vertexColouring hvc]
    · simp [colouredEventWeight, hE, boltzmannLaw_singleton, boltzmannWeight, hS]
  · simp [colouredEventWeight, hE]

private lemma percolate_partition (a : ℝ) (h : ExposureBoundaryMap) :
    percolate a boltzmannLaw {b | b.IsNice ∧ b.IsWhiteHull h} =
      ∑' m : ℕ, ∑' N : ℕ, ∑' b : {b : vertexFiber N //
        b.1.blackPerimeter.toNat = m}, colouredEventWeight a h b.1.1 := by
  classical
  rw [percolate_apply]
  calc
    _ = ∑' b : BallType Colour, colouredEventWeight a h b := by
      apply tsum_congr
      intro b
      by_cases hb : b.IsNice ∧ b.IsWhiteHull h <;> simp [colouredEventWeight, hb]
    _ = ∑' N : ℕ, ∑' b : vertexFiber N, colouredEventWeight a h b.1 :=
      (ENNReal.tsum_fiberwise (colouredEventWeight a h)
        (fun b : BallType Colour => b.shape.totalVertexCount)).symm
    _ = ∑' N : ℕ, ∑' m : ℕ, ∑' b : {b : vertexFiber N //
        b.1.blackPerimeter.toNat = m}, colouredEventWeight a h b.1.1 := by
      apply tsum_congr
      intro N
      exact (ENNReal.tsum_fiberwise
        (fun b : vertexFiber N => colouredEventWeight a h b.1)
        (fun b => b.1.blackPerimeter.toNat)).symm
    _ = _ := ENNReal.tsum_comm

open scoped Classical in
private lemma sum_vertices (a : ℝ) (h : ExposureBoundaryMap) (m : ℕ) :
    (∑' N : ℕ, ENNReal.ofReal (rc ^ N) *
      ∑' t : ExposureBoundaryMap,
        (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
          then ENNReal.ofReal (a ^ t.exposedVertexCount) else 0)) =
      ENNReal.ofReal (rc ^ h.totalVertexCount) *
        ∑' t : ExposureBoundaryMap,
          (if IsHullMap t ∧ t.perimeter = m then
            ENNReal.ofReal (rc ^ t.totalVertexCount) * ENNReal.ofReal (a ^ t.exposedVertexCount)
          else 0) := by
  calc
    _ = ∑' N : ℕ, ∑' t : ExposureBoundaryMap,
        (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
          ENNReal.ofReal (rc ^ N) * ENNReal.ofReal (a ^ t.exposedVertexCount) else 0) := by
      apply tsum_congr
      intro N
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      split_ifs <;> simp
    _ = ∑' t : ExposureBoundaryMap, ∑' N : ℕ,
        (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
          ENNReal.ofReal (rc ^ N) * ENNReal.ofReal (a ^ t.exposedVertexCount) else 0) :=
      ENNReal.tsum_comm
    _ = ∑' t : ExposureBoundaryMap,
        (if IsHullMap t ∧ t.perimeter = m then
          ENNReal.ofReal (rc ^ (h.totalVertexCount + t.totalVertexCount)) *
            ENNReal.ofReal (a ^ t.exposedVertexCount) else 0) := by
      apply tsum_congr
      intro t
      by_cases ht : IsHullMap t
      · by_cases hp : t.perimeter = m
        · simp only [ht, hp, true_and]
          rw [tsum_eq_single (h.totalVertexCount + t.totalVertexCount)]
          · simp
          · intro N hN
            have hN' : h.totalVertexCount + t.totalVertexCount ≠ N := Ne.symm hN
            simp only [hN', ite_false]
        · simp [ht, hp]
      · simp [ht]
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      by_cases ht : IsHullMap t ∧ t.perimeter = m
      · simp only [ht, and_true, ite_true, pow_add]
        rw [ENNReal.ofReal_mul (pow_nonneg rc_nonneg _)]
        simp only [mul_comm, mul_left_comm]
      · simp [ht]

open scoped Classical in
private lemma m_sum_of_pos {a : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1)
    {h : ExposureBoundaryMap} (hh : IsHullMap h) (m : ℕ) (hp : 0 < h.perimeter + m)
    (hweighted : ∀ (N : ℕ) (h : ExposureBoundaryMap), IsHullMap h → ∀ m : ℕ,
      0 < h.perimeter + m →
      ∑' b : BallType Colour,
          (if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
              b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0) =
        ENNReal.ofReal (a ^ h.exposedVertexCount * ((h.perimeter + m).choose h.perimeter : ℝ)) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
              then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)) :
    (∑' N : ℕ, ∑' b : {b : vertexFiber N //
        b.1.blackPerimeter.toNat = m}, colouredEventWeight a h b.1.1) =
      (boltzmannPartition⁻¹ *
        ENNReal.ofReal (a ^ h.exposedVertexCount *
          ((h.perimeter + m).choose h.perimeter : ℝ))) *
        (ENNReal.ofReal (rc ^ h.totalVertexCount) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m then
              ENNReal.ofReal (rc ^ t.totalVertexCount) *
                ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount)
            else 0)) := by
  calc
    _ = ∑' N : ℕ, (boltzmannPartition⁻¹ * ENNReal.ofReal (rc ^ N)) *
        (ENNReal.ofReal (a ^ h.exposedVertexCount *
          ((h.perimeter + m).choose h.perimeter : ℝ)) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
              then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)) := by
      apply tsum_congr
      intro N
      rw [boltzmann_slice, hweighted N h hh m hp]
    _ = ∑' N : ℕ, (boltzmannPartition⁻¹ *
        ENNReal.ofReal (a ^ h.exposedVertexCount *
          ((h.perimeter + m).choose h.perimeter : ℝ))) *
        (ENNReal.ofReal (rc ^ N) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
              then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)) := by
      apply tsum_congr
      intro N
      ac_rfl
    _ = (boltzmannPartition⁻¹ *
        ENNReal.ofReal (a ^ h.exposedVertexCount *
          ((h.perimeter + m).choose h.perimeter : ℝ))) *
        (∑' N : ℕ, ENNReal.ofReal (rc ^ N) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
              then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)) :=
      ENNReal.tsum_mul_left
    _ = _ := by rw [sum_vertices]

private lemma m_sum_of_not_pos {a : ℝ} {h : ExposureBoundaryMap} (hh : IsHullMap h)
    (m : ℕ) (hp : ¬0 < h.perimeter + m)
    (hpos : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      b.IsWhiteHull none → b.blackPerimeter ≠ 0) :
    (∑' N : ℕ, ∑' b : {b : vertexFiber N //
        b.1.blackPerimeter.toNat = m}, colouredEventWeight a h b.1.1) = 0 := by
  have hz : h.perimeter + m = 0 := Nat.eq_zero_of_not_pos hp
  apply ENNReal.tsum_eq_zero.mpr
  intro N
  rw [boltzmann_slice, weightedCount_eq_zero_of_perimeter_add_eq_zero hh N m hz hpos,
    mul_zero]

open scoped Classical in
private lemma final_summand {a : ℝ} (ha0 : 0 < a) {h : ExposureBoundaryMap}
    (hh : IsHullMap h) (m : ℕ)
    (hpart : boltzmannPartition = ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)) :
    (boltzmannPartition⁻¹ *
        ENNReal.ofReal (a ^ h.exposedVertexCount *
          ((h.perimeter + m).choose h.perimeter : ℝ))) *
        (ENNReal.ofReal (rc ^ h.totalVertexCount) *
          (ENNReal.ofReal (12 ^ m) * Qhull (1 - a) {T | T.perimeter = m})) =
      ENNReal.ofReal ((rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)⁻¹ * 12 ^ h.perimeter) *
        Qhull a {h} *
          (ENNReal.ofReal (12 ^ m * ((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}) := by
  rw [hpart]
  calc
    _ = (ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2))⁻¹ *
        (ENNReal.ofReal (rc ^ h.totalVertexCount) * ENNReal.ofReal (a ^ h.exposedVertexCount)) *
          ENNReal.ofReal (12 ^ m) *
            ENNReal.ofReal (((h.perimeter + m).choose h.perimeter : ℝ)) *
              Qhull (1 - a) {T | T.perimeter = m} := by
      rw [ENNReal.ofReal_mul (pow_nonneg ha0.le _)]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = ((ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2))⁻¹ *
          ENNReal.ofReal (12 ^ h.perimeter) * Qhull a {h}) *
        (ENNReal.ofReal (12 ^ m) *
          ENNReal.ofReal (((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}) := by
      rw [hull_weight_single ha0 hh]
      ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos partition_constant_pos,
        ENNReal.ofReal_mul (inv_nonneg.2 partition_constant_pos.le),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 12 ^ m)]

open scoped Classical in
/-- Proposition 5.1, obtained from the weighted coloured count. -/
theorem of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h : ExposureBoundaryMap)
    (hfin : ∀ N : ℕ, (sphereTriangulations N).Finite)
    (hpart : boltzmannPartition = ENNReal.ofReal (rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2))
    (hweighted : ∀ (N : ℕ) (h : ExposureBoundaryMap), IsHullMap h → ∀ m : ℕ,
      0 < h.perimeter + m →
      ∑' b : BallType Colour,
          (if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
              b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0) =
        ENNReal.ofReal (a ^ h.exposedVertexCount * ((h.perimeter + m).choose h.perimeter : ℝ)) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
              then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0))
    (hhull : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      ∀ h, b.IsWhiteHull h → IsHullMap h)
    (hpos : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      b.IsWhiteHull none → b.blackPerimeter ≠ 0) :
    percolate a boltzmannLaw {b | b.IsNice ∧ b.IsWhiteHull h} =
      ENNReal.ofReal ((rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)⁻¹ * 12 ^ h.perimeter) *
        Qhull a {h} *
        ∑' m : ℕ, if 0 < h.perimeter + m then
          ENNReal.ofReal (12 ^ m * ((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}
        else 0 := by
  have _ : (sphereTriangulations 0).Finite := hfin 0
  by_cases hh : IsHullMap h
  · rw [percolate_partition]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro m
    by_cases hp : 0 < h.perimeter + m
    · simp only [ite_eq_left hp]
      rw [m_sum_of_pos ha0 ha1 hh m hp hweighted,
        hull_weight_perimeter (one_sub_nonneg ha1) m, final_summand ha0 hh m hpart]
    · simp only [ite_eq_right hp]
      rw [m_sum_of_not_pos hh m hp hpos, mul_zero]
  · have hleft : percolate a boltzmannLaw {b | b.IsNice ∧ b.IsWhiteHull h} = 0 := by
      rw [percolate_apply]
      apply ENNReal.tsum_eq_zero.mpr
      intro b
      simpa [colouredEventWeight] using eventWeight_eq_zero_of_not_hull hh hhull b
    have hright := Qhull_eq_zero_of_not_hull (a := a) hh
    rw [hleft, hright, mul_zero, zero_mul]

open scoped Classical in
/-- Proposition 5.1, with the weighted coloured count discharged. -/
theorem main {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h : ExposureBoundaryMap) :
    percolate a boltzmannLaw {b | b.IsNice ∧ b.IsWhiteHull h} =
      ENNReal.ofReal ((rc * ((2 - Real.sqrt 3) / 4) - rc ^ 2)⁻¹ * 12 ^ h.perimeter) *
        Qhull a {h} *
        ∑' m : ℕ, if 0 < h.perimeter + m then
          ENNReal.ofReal (12 ^ m * ((h.perimeter + m).choose h.perimeter : ℝ)) *
            Qhull (1 - a) {T | T.perimeter = m}
        else 0 := by
  exact of ha0 ha1 h Cap.finite_sphereTriangulations BoltzmannPartitionEq.main
    (fun N h hh m hnm => Proofs.Proposition21Weighted.of ha0.le ha1.le Proofs.Proposition21Finite.main
      (fun _ hb hn => BallType.colourWeight_eq_hulls
        DartMap.whiteHull_isHullShaped DartMap.blackHull_isHullShaped a hb hn)
      (fun _ hb hn h => BallType.isWhiteHull_iff_whiteHullColoured_shape hb hn h) N h hh m hnm)
    (fun b hb hn _ hh => (BallType.isWhiteHull_imp hb hn hh).1)
    (fun b hb hn h0 => Proposition42Zero.blackPerimeter_ne_zero_of_isWhiteHull_none hb hn h0)

end PercolationLooptrees.Proofs.Proposition51
