module

public import PercolationLooptrees.Defs.ScalingLimits
public import PercolationLooptrees.Proofs.Shared.NuA
public import PercolationLooptrees.Proofs.Shared.CircleBound
public import BGW.LocallyFinite.NongenericLocation
public import BGW.LocallyFinite.NongenericAttachedForest
public import BGW.LocallyFinite.NongenericHeight
public import BGW.LocallyFinite.NongenericFluctuations
public import BGW.Looptrees.Contracted
public import BGW.Looptrees.DominantCycle
public import BGW.Looptrees.CircleLimit
public import BGW.Looptrees.BrownianLooptreeAuxScaling
public import BGW.Analysis.RegularVariation.SlowVariation
public import BGW.Skorokhod.Restrict
public import BGW.Skorokhod.Measurable

/-!
# Helpers for `PercolationLooptrees.theorem_1_2_supercritical`

Tree level of Theorem 1.2 (i). Let `ρ` be a non-generic offspring
law (`IsNongenericLaw ρ θ L`) of mean `1 - γ`, and let `τ_{n+1}` be the Bienaymé tree conditioned
to have `n + 1` vertices. Then `n⁻¹ · contracted(τ_{n+1})` converges in probability, for the
Gromov–Hausdorff distance, to the circle `circleGH γ` of circumference `γ`
(`contractedLoop_circle_limit`).

Route.
* Deterministic bound: with `w` the first maximum-degree vertex, `Δ` its degree, `H` the
  height and `A` the largest component of `τ` minus `w`,
  `d_GH(c · contracted τ, circle γ) ≤ c (2H + A + 1/2) + |c (Δ + 1) − γ|`, for `c = n⁻¹`
  (`dist_ghScale_contractedGH_circleGH_le`).
* `Δ / (γ (n + 1)) → 1` (`nongeneric_maxDegree_div_tendsto`), `H = O_P(log n)`
  (`nongeneric_height_log_concentration`).
* `A ≤ outside + attachedSizeMax`; `attachedSizeMax = O_P(B_n) = o_P(n)`
  (`nongeneric_attachedSizeMax_frechet`, `nongeneric_attachedSizeMax_tendsto_zero`,
  `exists_slowlyVarying_norming`).
* The outside component is `n − Z_Δ`, where `Z_Δ` is the total size of the attached forest. The
  terminal value `(Z_Δ − Δ/γ)/B_n` of the attached-size process is tight, since the process
  converges in law in `D[0,1]` (`nongeneric_attachedSizeProcess_tendsto`) and evaluation at the
  terminal time is continuous. Hence the outside component is `o_P(n)`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology GromovHausdorff ProbabilityTheory
open BGW BGW.LocallyFinite
open BGW.Skorokhod (D)
open BGW.StableTrees.Attraction (IsStableAttracted norming)
open BGW.Probability.WordStatistics (incrementLaw)
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open BGW.Looptrees (finiteTreeOrLeaf outsideComponentSize largestDetachedSize
  childComponentSize circleGH)
open scoped ENNReal

attribute [local instance] BGW.LocallyFinite.nongenericHeightPlaneTreeMeasurableSpace

namespace PercolationLooptrees.Proofs.Theorem12Supercritical

/-! ### Gromov–Hausdorff scaling -/

/-- `ghScale c` of an explicit compact space is the space with distances multiplied by `c`. -/
theorem ghScale_toGHSpace {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {c : ℝ}
    (hc : 0 < c) :
    ghScale c (toGHSpace X) =
      toGHSpace (BGW.MetricMeasure.ScaledMetric (⟨c, hc⟩ : Set.Ioi (0 : ℝ)) X) := by
  simp only [ghScale, hc, ↓reduceDIte]
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (toGHSpace X).toGHSpace_rep
  let c' : Set.Ioi (0 : ℝ) := ⟨c, hc⟩
  let iso : BGW.MetricMeasure.ScaledMetric c' (toGHSpace X).Rep ≃ᵢ
      BGW.MetricMeasure.ScaledMetric c' X :=
    { toFun := fun x => BGW.MetricMeasure.ScaledMetric.toScaled c'
        (e (BGW.MetricMeasure.ScaledMetric.ofScaled c' x))
      invFun := fun x => BGW.MetricMeasure.ScaledMetric.toScaled c'
        (e.symm (BGW.MetricMeasure.ScaledMetric.ofScaled c' x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        change (c' : ℝ) * dist (e (BGW.MetricMeasure.ScaledMetric.ofScaled c' x))
          (e (BGW.MetricMeasure.ScaledMetric.ofScaled c' y)) =
          (c' : ℝ) * dist (BGW.MetricMeasure.ScaledMetric.ofScaled c' x)
            (BGW.MetricMeasure.ScaledMetric.ofScaled c' y)
        rw [e.dist_eq] }
  exact ⟨iso⟩

/-! ### Deterministic bound -/

/-- **Deterministic bound.** For `n > 0`, the contracted looptree scaled by `n⁻¹` is within
`(2H + A + 1/2)/n + |(Δ + 1)/n − γ|` of the circle of circumference `γ`, where `H` is the height,
`Δ` the maximum degree and `A` the largest component left by deleting the first maximum-degree
vertex. -/
theorem dist_ghScale_contractedGH_circleGH_le (t : PlaneTree) {n : ℕ} (hn : 0 < n) (γ : ℝ) :
    dist (ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH t)) (circleGH γ) ≤
      (2 * (t.treeHeight : ℝ) +
          (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) + 1 / 2) /
          n +
        |((t.maxDegree : ℝ) + 1) / n - γ| := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hnR
  have hscale : (⟨1 / max (n : ℝ) 1, one_div_pos.mpr (lt_max_of_lt_right zero_lt_one)⟩ :
      Set.Ioi (0 : ℝ)) = ⟨(n : ℝ)⁻¹, hc⟩ := by
    apply Subtype.ext
    change 1 / max (n : ℝ) 1 = (n : ℝ)⁻¹
    rw [max_eq_left (by exact_mod_cast hn : (1 : ℝ) ≤ n), one_div]
  have htail : BGW.Looptrees.tailLoopPrimeGH n t =
      toGHSpace (BGW.MetricMeasure.ScaledMetric (⟨(n : ℝ)⁻¹, hc⟩ : Set.Ioi (0 : ℝ))
        (BGW.Looptrees.LoopPrimePoint t)) := by
    rw [BGW.Looptrees.tailLoopPrimeGH, hscale]
  have hgh : ghDist (BGW.Looptrees.ContractedLoopPoint t) (BGW.Looptrees.LoopPrimePoint t) ≤
      2 * (t.treeHeight : ℝ) := by
    have h := BGW.Looptrees.ghDist_loopPrime_contracted_le t
    change dist (toGHSpace (BGW.Looptrees.LoopPrimePoint t))
      (toGHSpace (BGW.Looptrees.ContractedLoopPoint t)) ≤ _ at h
    change dist (toGHSpace (BGW.Looptrees.ContractedLoopPoint t))
      (toGHSpace (BGW.Looptrees.LoopPrimePoint t)) ≤ _
    rw [dist_comm]
    exact h
  have h1 : dist (ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH t))
      (BGW.Looptrees.tailLoopPrimeGH n t) ≤ 2 * (t.treeHeight : ℝ) / n := by
    rw [BGW.RandomMaps.contractedGH_eq_toGHSpace, ghScale_toGHSpace hc, htail]
    calc dist (toGHSpace (BGW.MetricMeasure.ScaledMetric
            (⟨(n : ℝ)⁻¹, hc⟩ : Set.Ioi (0 : ℝ)) (BGW.Looptrees.ContractedLoopPoint t)))
          (toGHSpace (BGW.MetricMeasure.ScaledMetric
            (⟨(n : ℝ)⁻¹, hc⟩ : Set.Ioi (0 : ℝ)) (BGW.Looptrees.LoopPrimePoint t)))
        ≤ (n : ℝ)⁻¹ *
            ghDist (BGW.Looptrees.ContractedLoopPoint t) (BGW.Looptrees.LoopPrimePoint t) :=
          BGW.Looptrees.BrownianLooptreeGluing.ghDist_scaled_le _
      _ ≤ (n : ℝ)⁻¹ * (2 * (t.treeHeight : ℝ)) := mul_le_mul_of_nonneg_left hgh hc.le
      _ = 2 * (t.treeHeight : ℝ) / n := by rw [div_eq_inv_mul]
  have h2 := BGW.Looptrees.dist_tailLoopPrimeGH_circleGH_le t hn
  have h3 : dist (circleGH (((t.maxDegree : ℝ) + 1) / (n : ℝ))) (circleGH γ) ≤
      |((t.maxDegree : ℝ) + 1) / n - γ| := by
    have := BGW.Looptrees.lipschitzWith_circleGH.dist_le_mul
      (((t.maxDegree : ℝ) + 1) / (n : ℝ)) γ
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using this
  calc dist (ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH t)) (circleGH γ)
      ≤ dist (ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH t))
            (BGW.Looptrees.tailLoopPrimeGH n t) +
          dist (BGW.Looptrees.tailLoopPrimeGH n t)
            (circleGH (((t.maxDegree : ℝ) + 1) / (n : ℝ))) +
          dist (circleGH (((t.maxDegree : ℝ) + 1) / (n : ℝ))) (circleGH γ) :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * (t.treeHeight : ℝ) / n +
          ((largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) +
            1 / 2) / n +
          |((t.maxDegree : ℝ) + 1) / n - γ| := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- The real-number bookkeeping of the final estimate. -/
theorem real_bound_aux {x γ η ε H A Δ : ℝ} (hx : 1 ≤ x) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη : 0 < η) (hηε : 10 * η ≤ ε) (hlarge : (3 + η) / x ≤ ε / 2) (hH : H ≤ η * x)
    (hA : A ≤ 2 * (η * x)) (hΔ : |Δ / (γ * (x + 1)) - 1| ≤ η) :
    (2 * H + A + 1 / 2) / x + |(Δ + 1) / x - γ| ≤ ε := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hγne : γ ≠ 0 := hγ0.ne'
  set q := Δ / (γ * (x + 1)) with hq
  have hΔeq : Δ = γ * (x + 1) * q := by
    rw [hq]
    field_simp
  have hr := abs_le.mp hΔ
  have h1 : (2 * H + A) / x ≤ 4 * η := by
    rw [div_le_iff₀ hx0]
    linarith
  have e1 : (2 * H + A + 1 / 2) / x = (2 * H + A) / x + (1 / 2) / x := add_div _ _ _
  have h2 : (Δ + 1) / x - γ = γ * (q - 1) + (γ * q + 1) / x := by
    rw [hΔeq]
    field_simp
    ring
  have h3 : |γ * q + 1| ≤ γ * (1 + η) + 1 := by
    have hm1 : γ * (q - 1) ≤ γ * η := mul_le_mul_of_nonneg_left hr.2 hγ0.le
    have hm2 : 0 ≤ γ * (2 + (q - 1) + η) :=
      mul_nonneg hγ0.le (by linarith [hr.1])
    rw [abs_le]
    constructor <;> nlinarith
  have h4 : |(Δ + 1) / x - γ| ≤ γ * η + (γ * (1 + η) + 1) / x := by
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hγ0, abs_div, abs_of_pos hx0]
    exact add_le_add (mul_le_mul_of_nonneg_left hΔ hγ0.le)
      (div_le_div_of_nonneg_right h3 hx0.le)
  have h5 : (1 / 2) / x + (γ * (1 + η) + 1) / x ≤ (3 + η) / x := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hx0.le
    nlinarith
  have h6 : γ * η ≤ η := by nlinarith
  rw [e1]
  linarith

/-! ### Combinatorics at the first maximum-degree vertex -/

theorem getD_map_size_le_foldr_max (l : List PlaneTree) (i : ℕ) :
    ((l[i]?).map PlaneTree.size).getD 0 ≤ (l.map PlaneTree.size).foldr max 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem?_cons_succ, List.map_cons, List.foldr_cons]
      exact (ih i).trans (le_max_right _ _)

/-- Every child component of the first maximum-degree vertex has size at most
`attachedSizeMax`. -/
theorem childComponentSize_le_attachedSizeMax (t : PlaneTree) (i : ℕ) :
    childComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ i ≤
      attachedSizeMax t := by
  rw [BGW.Looptrees.childComponentSize_maxDegreeVertex]
  have hc : t.attachedChild (i + 1) = (t.attachedForest)[i]? := by
    simp [PlaneTree.attachedChild]
  rw [hc]
  exact getD_map_size_le_foldr_max t.maxDegreeFringe.children i

/-- `A ≤ outside + attachedSizeMax` at the first maximum-degree vertex. -/
theorem largestDetachedSize_le_outside_add (t : PlaneTree) :
    largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ ≤
      outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ +
        attachedSizeMax t := by
  refine (BGW.Looptrees.largestDetachedSize_le_iff t _ _).mpr ?_
  exact ⟨Nat.le_add_right _ _, fun i _ =>
    (childComponentSize_le_attachedSizeMax t i).trans (Nat.le_add_left _ _)⟩

/-- The outside component, the vertex `w` and the attached forest partition the tree. -/
theorem outside_add_attached (t : PlaneTree) :
    outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ + 1 +
      (t.attachedForest.map PlaneTree.size).sum = t.size := by
  have hO : outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ + 1 =
      (t.cut t.maxDegreeVertex).size :=
    BGW.Looptrees.outsideComponentSize_add_one t _
  have h : (t.cut t.maxDegreeVertex).size + t.maxDegreeFringe.size =
      t.size + PlaneTree.leaf.size :=
    PlaneTree.size_graft_add t.fringe_maxDegreeVertex PlaneTree.leaf
  have hsize := PlaneTree.size_node t.maxDegreeFringe.children
  rw [PlaneTree.node_children] at hsize
  rw [PlaneTree.size_leaf] at h
  have hf : t.attachedForest = t.maxDegreeFringe.children := rfl
  rw [hf]
  omega

/-- The attached-size sum over all `Δ` attached components. -/
theorem attachedSizeSum_maxDegree (t : PlaneTree) :
    attachedSizeSum t t.maxDegree = (t.attachedForest.map PlaneTree.size).sum := by
  rw [attachedSizeSum, ← PlaneTree.length_attachedForest, List.take_length]
  rfl

/-- The terminal value of the attached-size process. -/
theorem attachedSizeProcess_one (γ b : ℝ) (t : PlaneTree) :
    attachedSizeProcess γ b t ⟨1, zero_le_one, le_rfl⟩ =
      (((t.attachedForest.map PlaneTree.size).sum : ℕ) - (t.maxDegree : ℝ) / γ) / b := by
  rw [attachedSizeProcess_apply]
  simp only [mul_one, Nat.floor_natCast, attachedSizeSum_maxDegree]

/-! ### Events of the size-conditioned law -/

theorem measurableSet_preimage_finiteTreeOrLeaf (Q : PlaneTree → Prop) :
    MeasurableSet {T : BGW.LocallyFinite.Tree | Q (finiteTreeOrLeaf T)} :=
  BGW.Looptrees.measurable_finiteTreeOrLeaf (MeasurableSpace.measurableSet_top (s := {t | Q t}))

/-- Under the size-conditioned law, a finite-tree event is the preimage of the predicate under
the decoder. -/
theorem cond_real_finiteTreeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ] (N : ℕ)
    (Q : PlaneTree → Prop) :
    ((bienaymeLaw μ)[|sizeEvent N]).real (finiteTreeEvent Q) =
      ((bienaymeLaw μ)[|sizeEvent N]).real {T | Q (finiteTreeOrLeaf T)} := by
  simp only [measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [ae_cond_mem (μ := bienaymeLaw μ) (measurableSet_sizeEvent N)] with T hT
  obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
  apply propext
  rw [BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff,
    BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]

/-- Monotonicity of decoded events, using only trees of the conditioning size. -/
theorem cond_real_le_of_imp (μ : Measure ℕ) [IsProbabilityMeasure μ] (N : ℕ)
    {Q₁ Q₂ : PlaneTree → Prop} (h : ∀ t : PlaneTree, t.size = N → Q₁ t → Q₂ t) :
    ((bienaymeLaw μ)[|sizeEvent N]).real {T | Q₁ (finiteTreeOrLeaf T)} ≤
      ((bienaymeLaw μ)[|sizeEvent N]).real {T | Q₂ (finiteTreeOrLeaf T)} := by
  simp only [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_cond_mem (μ := bienaymeLaw μ) (measurableSet_sizeEvent N)] with T hT
  obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
  have hsize : t.size = N := (toLocallyFinite_mem_sizeEvent_iff t N).mp hT
  change Q₁ (finiteTreeOrLeaf t.toLocallyFinite) → Q₂ (finiteTreeOrLeaf t.toLocallyFinite)
  rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
  exact h t hsize

/-- Union bound for decoded events. -/
theorem cond_real_le_add (μ : Measure ℕ) [IsProbabilityMeasure μ] (N : ℕ)
    {Q Q₁ Q₂ : PlaneTree → Prop} (h : ∀ t : PlaneTree, t.size = N → Q t → Q₁ t ∨ Q₂ t) :
    ((bienaymeLaw μ)[|sizeEvent N]).real {T | Q (finiteTreeOrLeaf T)} ≤
      ((bienaymeLaw μ)[|sizeEvent N]).real {T | Q₁ (finiteTreeOrLeaf T)} +
        ((bienaymeLaw μ)[|sizeEvent N]).real {T | Q₂ (finiteTreeOrLeaf T)} := by
  refine (cond_real_le_of_imp μ N (Q₂ := fun t => Q₁ t ∨ Q₂ t) h).trans ?_
  exact measureReal_union_le {T | Q₁ (finiteTreeOrLeaf T)} {T | Q₂ (finiteTreeOrLeaf T)}

theorem tendsto_zero_of_forall_eventually_lt {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u n < δ) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_order]
  exact ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (h0 n), h⟩

/-! ### The norming sequence -/

/-- A norming of the centred walk with `B_N = o(N)`. -/
theorem exists_norming {ρ : Measure ℕ} [IsProbabilityMeasure ρ] {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}
    (h : IsNongenericLaw ρ θ L) (hγ : ∫ k, (k : ℝ) ∂ρ = 1 - γ) :
    ∃ B : ℕ → ℝ, IsStableAttracted (incrementLaw ρ) (min θ 2) (-γ) B ∧
      Tendsto (fun N : ℕ => B N / N) atTop (𝓝 0) := by
  refine ⟨_, h.isStableAttracted_norming hγ, ?_⟩
  obtain ⟨L', hmeas, hsv, hnn, _, hform⟩ := h.exists_slowlyVarying_norming
  have hα : 1 < min θ 2 := lt_min h.one_lt one_lt_two
  have hε : 0 < 1 - 1 / min θ 2 := by
    have : 1 / min θ 2 < 1 := (div_lt_one (by linarith)).mpr hα
    linarith
  have ht := (BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero
    hmeas (fun x hx => hnn x hx.le) hsv hε).comp tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [hform n hn, show -(1 - 1 / min θ 2) = 1 / min θ 2 - 1 by ring,
    Real.rpow_sub hnpos, Real.rpow_one]
  ring

theorem eventually_norming_small {B : ℕ → ℝ} (hBo : Tendsto (fun N : ℕ => B N / N) atTop (𝓝 0))
    (hpos : ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < B N) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 0 < B (n + 1) ∧ B (n + 1) ≤ a * n := by
  obtain ⟨K, hK⟩ := hpos
  have hBo1 := hBo.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hBo1.eventually (gt_mem_nhds (show 0 < a / 2 by positivity)),
    eventually_ge_atTop 1, eventually_ge_atTop K] with n h1 hn hnK
  have hBp : 0 < B (n + 1) := hK _ (by omega)
  refine ⟨hBp, ?_⟩
  simp only [Function.comp_apply] at h1
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hN] at h1
  push_cast at h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := mul_le_mul_of_nonneg_left hn1 ha.le
  nlinarith

/-! ### The four probabilistic estimates -/

/-- `P(η < |Δ/(γ(n+1)) − 1|) → 0`. -/
theorem maxDegree_tendsto {ρ : Measure ℕ} [IsProbabilityMeasure ρ] {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}
    (h : IsNongenericLaw ρ θ L) (hγ : ∫ k, (k : ℝ) ∂ρ = 1 - γ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ((bienaymeLaw ρ)[|sizeEvent (n + 1)]).real
      {T | η < |((finiteTreeOrLeaf T).maxDegree : ℝ) / (γ * ((n + 1 : ℕ) : ℝ)) - 1|})
      atTop (𝓝 0) := by
  have := (nongeneric_maxDegree_div_tendsto h hγ hη).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  exact cond_real_finiteTreeEvent ρ (n + 1) _

/-- `P(η n < H) → 0`. -/
theorem height_tendsto {ρ : Measure ℕ} [IsProbabilityMeasure ρ] {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}
    (h : IsNongenericLaw ρ θ L) (hγ : ∫ k, (k : ℝ) ∂ρ = 1 - γ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ((bienaymeLaw ρ)[|sizeEvent (n + 1)]).real
      {T | η * n < ((finiteTreeOrLeaf T).treeHeight : ℝ)}) atTop (𝓝 0) := by
  have hγ0 : 0 < γ := by have := h.mean_lt_one; linarith
  have hγ1 : γ < 1 := by have := h.mean_pos; linarith
  let p : unitInterval := ⟨γ, hγ0.le, hγ1.le⟩
  have hp : (p : ℝ) = γ := rfl
  have htight := nongeneric_height_log_concentration p h (by rw [hp]; exact hγ)
  apply tendsto_zero_of_forall_eventually_lt (fun n => measureReal_nonneg)
  intro δ hδ
  obtain ⟨K, hKc, hK⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight)
      (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  have hKm : MeasurableSet Kᶜ := hKc.isClosed.measurableSet.compl
  have hc : 0 < Real.log (1 / (1 - γ)) := by
    apply Real.log_pos
    rw [one_div]
    exact (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hev1 : ∀ᶠ x : ℝ in atTop, Real.log x / x < Real.log (1 / (1 - γ)) * η / 4 :=
    hlog.eventually (gt_mem_nhds (by positivity))
  have hev2 := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually hev1
  have hev3 := tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * |R| / η)
  filter_upwards [hev2, hev3, eventually_ge_atTop 1] with n h2 h3 hn
  simp only [Function.comp_apply] at h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  -- `ℓ(n+1) + R < η n`
  have hell : BGW.LocallyFinite.nongenericHeightLogNorm (1 - (p : ℝ)) (n + 1) + R < η * n := by
    rw [BGW.LocallyFinite.nongenericHeightLogNorm, hp]
    rw [div_lt_iff₀ hN] at h2
    have hl : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (1 / (1 - γ)) ≤ η * ((n : ℝ) + 1) / 4 := by
      rw [div_le_iff₀ hc]
      push_cast at h2 ⊢
      nlinarith
    have hR4 : |R| ≤ η * n / 4 := by
      rw [div_le_iff₀ hη] at h3
      linarith
    have hnη : η ≤ η * n := by nlinarith
    linarith [le_abs_self R]
  have hle : ((bienaymeLaw ρ)[|sizeEvent (n + 1)])
      {T | η * n < ((finiteTreeOrLeaf T).treeHeight : ℝ)} ≤
      BGW.LocallyFinite.nongenericCenteredHeightLaw ρ (1 - (p : ℝ)) (n + 1) Kᶜ := by
    rw [BGW.LocallyFinite.nongenericCenteredHeightLaw, Measure.map_apply measurable_from_top hKm,
      BGW.LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map,
      Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf
        (MeasurableSpace.measurableSet_top)]
    apply measure_mono
    intro T hT
    simp only [Set.mem_ofPred_eq] at hT
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    intro hmem
    have hb := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
    have := (abs_le.mp hb).2
    linarith
  have hmass := hK _ ⟨n + 1, rfl⟩
  have hfin := ENNReal.toReal_le_of_le_ofReal (by linarith : (0 : ℝ) ≤ δ / 2) (hle.trans hmass)
  rw [measureReal_def]
  linarith

/-- `P(η n < attachedSizeMax) → 0`. -/
theorem attachedSizeMax_tendsto {ρ : Measure ℕ} [IsProbabilityMeasure ρ] {θ : ℝ} {L : ℝ → ℝ}
    {γ : ℝ} (h : IsNongenericLaw ρ θ L) (hγ : ∫ k, (k : ℝ) ∂ρ = 1 - γ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ((bienaymeLaw ρ)[|sizeEvent (n + 1)]).real
      {T | η * n < (attachedSizeMax (finiteTreeOrLeaf T) : ℝ)}) atTop (𝓝 0) := by
  have hγ0 : 0 < γ := by have := h.mean_lt_one; linarith
  obtain ⟨B, hB, hBo⟩ := exists_norming h hγ
  by_cases hθ : θ < 2
  · apply tendsto_zero_of_forall_eventually_lt (fun n => measureReal_nonneg)
    intro δ hδ
    set c : ℝ := 1 / (γ ^ θ * Real.Gamma (1 - θ))
    have hexp : Tendsto (fun u : ℝ => Real.exp (c * u ^ (-θ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun u : ℝ => u ^ (-θ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith [h.one_lt])
      have h2 := h1.const_mul c
      rw [mul_zero] at h2
      have h3 := (Real.continuous_exp.tendsto 0).comp h2
      simpa only [Real.exp_zero, Function.comp_def] using h3
    obtain ⟨u, hu1, hu0⟩ := ((hexp.eventually (lt_mem_nhds
      (show 1 - δ / 2 < 1 by linarith))).and (eventually_gt_atTop 0)).exists
    have hfr := (nongeneric_attachedSizeMax_frechet h hγ hθ hB hu0).comp
      (tendsto_add_atTop_nat 1)
    filter_upwards [hfr.eventually (lt_mem_nhds hu1),
      eventually_norming_small hBo hB.pos (div_pos hη hu0)] with n hn hsmall
    obtain ⟨hBp, hBu⟩ := hsmall
    simp only [Function.comp_apply] at hn
    rw [cond_real_finiteTreeEvent] at hn
    have hBu' : u * B (n + 1) ≤ η * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hu0] at hBu
      linarith
    have hsub : {T : BGW.LocallyFinite.Tree | η * n < (attachedSizeMax (finiteTreeOrLeaf T) : ℝ)}
        ⊆ {T | (attachedSizeMax (finiteTreeOrLeaf T) : ℝ) / B (n + 1) ≤ u}ᶜ := by
      intro T hT hle
      simp only [Set.mem_ofPred_eq] at hT hle
      rw [div_le_iff₀ hBp] at hle
      linarith
    have hmeas := measurableSet_preimage_finiteTreeOrLeaf
      (fun t => (attachedSizeMax t : ℝ) / B (n + 1) ≤ u)
    calc ((bienaymeLaw ρ)[|sizeEvent (n + 1)]).real
          {T | η * n < (attachedSizeMax (finiteTreeOrLeaf T) : ℝ)}
        ≤ ((bienaymeLaw ρ)[|sizeEvent (n + 1)]).real
          {T | (attachedSizeMax (finiteTreeOrLeaf T) : ℝ) / B (n + 1) ≤ u}ᶜ :=
          measureReal_mono hsub
      _ = ((bienaymeLaw ρ)[|sizeEvent (n + 1)]).real Set.univ -
          ((bienaymeLaw ρ)[|sizeEvent (n + 1)]).real
            {T | (attachedSizeMax (finiteTreeOrLeaf T) : ℝ) / B (n + 1) ≤ u} :=
          measureReal_compl hmeas
      _ < δ := by
          have := measureReal_le_one (μ := (bienaymeLaw ρ)[|sizeEvent (n + 1)]) (s := Set.univ)
          linarith
  · have hθ' : 2 ≤ θ := le_of_not_gt hθ
    have hz := (nongeneric_attachedSizeMax_tendsto_zero h hγ hθ' hB one_pos).comp
      (tendsto_add_atTop_nat 1)
    apply squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) _ hz
    filter_upwards [eventually_norming_small hBo hB.pos hη] with n hsmall
    obtain ⟨hBp, hBu⟩ := hsmall
    simp only [Function.comp_apply]
    rw [cond_real_finiteTreeEvent]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro T hT
    simp only [Set.mem_ofPred_eq] at hT ⊢
    rw [lt_div_iff₀ hBp]
    linarith

/-- Tightness of the terminal value of a sequence of laws on `D[0,1]` that converges weakly. -/
theorem tendsto_measureReal_eval_one_gt {P : ℕ → Measure (D 1 ℝ)}
    (hP : ∀ n, IsFiniteMeasure (P n)) {Q : Measure (D 1 ℝ)} [IsFiniteMeasure Q]
    (hconv : ∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ,
      Tendsto (fun n => ∫ x, f x ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => (P n).real {x : D 1 ℝ | c n < |x ⟨1, zero_le_one, le_rfl⟩|})
      atTop (𝓝 0) := by
  let e : D 1 ℝ → ℝ := fun x => x ⟨1, zero_le_one, le_rfl⟩
  have he : Continuous e :=
    (BGW.Skorokhod.lipschitzWith_one_eval_right (T := 1) (E := ℝ) zero_le_one).continuous
  have hS : ∀ a : ℝ, MeasurableSet {x : D 1 ℝ | a < |e x|} := fun a =>
    measurableSet_lt measurable_const he.abs.measurable
  have hQ : Tendsto (fun k : ℕ => Q.real {x : D 1 ℝ | (k : ℝ) < |e x|}) atTop (𝓝 0) := by
    have hanti : Antitone (fun k : ℕ => {x : D 1 ℝ | (k : ℝ) < |e x|}) := by
      intro a b hab x hx
      change ((b : ℕ) : ℝ) < |e x| at hx
      change ((a : ℕ) : ℝ) < |e x|
      exact lt_of_le_of_lt (Nat.cast_le.mpr hab) hx
    have hinter : (⋂ k : ℕ, {x : D 1 ℝ | (k : ℝ) < |e x|}) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]
      exact exists_nat_ge |e x|
    have ht := tendsto_measure_iInter_atTop (μ := Q)
      (s := fun k : ℕ => {x : D 1 ℝ | (k : ℝ) < |e x|})
      (fun k => (hS (k : ℝ)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter, measure_empty] at ht
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  apply tendsto_zero_of_forall_eventually_lt (fun n => measureReal_nonneg)
  intro δ hδ
  obtain ⟨K, hK⟩ := (hQ.eventually (gt_mem_nhds (half_pos hδ))).exists
  let g : D 1 ℝ → ℝ := fun x => min 1 (max 0 (|e x| - K))
  have hg : Continuous g := continuous_const.min (continuous_const.max (he.abs.sub continuous_const))
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_min zero_le_one (le_max_left _ _)
  have hg1 : ∀ x, g x ≤ 1 := fun x => min_le_left _ _
  let φ : BoundedContinuousFunction (D 1 ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
      exact hg1 x)
  have hφ : ∀ x, φ x = g x := fun x => rfl
  have hφint : ∀ (M : Measure (D 1 ℝ)) [IsFiniteMeasure M], Integrable (fun x => φ x) M :=
    fun M _ => Integrable.of_bound hg.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [hφ, Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
        exact hg1 x)
  have hQφ : ∫ x, φ x ∂Q ≤ Q.real {x : D 1 ℝ | (K : ℝ) < |e x|} := by
    rw [← integral_indicator_one (hS (K : ℝ))]
    apply integral_mono (hφint Q) ((integrable_const (1 : ℝ)).indicator (hS (K : ℝ)))
    intro x
    by_cases hx : (K : ℝ) < |e x|
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ite_true]
      rw [hφ]
      exact hg1 x
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ite_false]
      rw [hφ]
      have : |e x| - K ≤ 0 := by linarith [not_lt.mp hx]
      simp only [g, max_eq_left this, min_eq_right zero_le_one, le_refl]
  have hlim := hconv φ
  filter_upwards [hlim.eventually (gt_mem_nhds (show ∫ x, φ x ∂Q < δ by linarith)),
    hc.eventually_ge_atTop ((K : ℝ) + 1)] with n hn hcn
  have := hP n
  calc (P n).real {x : D 1 ℝ | c n < |x ⟨1, zero_le_one, le_rfl⟩|}
      = ∫ x, ({x : D 1 ℝ | c n < |e x|}.indicator 1 x : ℝ) ∂P n :=
        (integral_indicator_one (hS (c n))).symm
    _ ≤ ∫ x, φ x ∂P n := by
        apply integral_mono ((integrable_const (1 : ℝ)).indicator (hS (c n))) (hφint (P n))
        intro x
        by_cases hx : c n < |e x|
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ite_true]
          rw [hφ]
          have : 1 ≤ |e x| - K := by linarith
          simp only [g, max_eq_right (by linarith : (0 : ℝ) ≤ |e x| - K),
            min_eq_left this, le_refl]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ite_false]
          exact hg0 x
    _ < δ := hn

/-- The terminal value of the attached-size process, as an event of the conditioned tree. -/
theorem attachedSizeProcessLaw_real_eq (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (γ : ℝ)
    (B : ℕ → ℝ) (N : ℕ) {S : Set (D 1 ℝ)} (hS : MeasurableSet S) :
    (attachedSizeProcessLaw ρ γ B N).real S =
      ((bienaymeLaw ρ)[|sizeEvent N]).real
        {T | attachedSizeProcess γ (B N) (finiteTreeOrLeaf T) ∈ S} := by
  have hm : Measurable (attachedSizeProcess γ (B N) ∘ finiteTreeOrLeaf) :=
    (measurable_from_top (f := attachedSizeProcess γ (B N))).comp
      BGW.Looptrees.measurable_finiteTreeOrLeaf
  rw [attachedSizeProcessLaw_eq_map]
  change (((bienaymeLaw ρ)[|sizeEvent N]).map
    (attachedSizeProcess γ (B N) ∘ finiteTreeOrLeaf)).real S = _
  rw [measureReal_def, Measure.map_apply hm hS]
  rfl

/-- `P(η n < outside) → 0`. -/
theorem outside_tendsto {ρ : Measure ℕ} [IsProbabilityMeasure ρ] {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}
    (h : IsNongenericLaw ρ θ L) (hγ : ∫ k, (k : ℝ) ∂ρ = 1 - γ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ((bienaymeLaw ρ)[|sizeEvent (n + 1)]).real
      {T | η * n < (outsideComponentSize (finiteTreeOrLeaf T)
        ⟨(finiteTreeOrLeaf T).maxDegreeVertex,
          (finiteTreeOrLeaf T).maxDegreeVertex_isVertex⟩ : ℝ)}) atTop (𝓝 0) := by
  have hγ0 : 0 < γ := by have := h.mean_lt_one; linarith
  obtain ⟨B, hB, hBo⟩ := exists_norming h hγ
  let c : ℕ → ℝ := fun n => η * n / (2 * B (n + 1))
  have hc : Tendsto c atTop atTop := by
    rw [tendsto_atTop]
    intro M
    filter_upwards [eventually_norming_small hBo hB.pos
      (show 0 < η / (2 * (|M| + 1)) by positivity)] with n hsmall
    obtain ⟨hBp, hBu⟩ := hsmall
    show M ≤ η * n / (2 * B (n + 1))
    rw [le_div_iff₀ (by positivity)]
    have h1 : B (n + 1) * (2 * (|M| + 1)) ≤ η * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hBu
      linarith
    have h2 : M * B (n + 1) ≤ |M| * B (n + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) hBp.le
    nlinarith
  have hfin : ∀ N, IsFiniteMeasure (attachedSizeProcessLaw ρ γ B N) := fun N => by
    rw [attachedSizeProcessLaw_eq_map]
    infer_instance
  have hlimfin : IsFiniteMeasure (attachedSizeLimitLaw θ γ) := by
    unfold attachedSizeLimitLaw
    infer_instance
  have hX := tendsto_measureReal_eval_one_gt (P := fun n => attachedSizeProcessLaw ρ γ B (n + 1))
    (fun n => hfin (n + 1)) (Q := attachedSizeLimitLaw θ γ)
    (fun f => (nongeneric_attachedSizeProcess_tendsto h hγ hB f).comp (tendsto_add_atTop_nat 1))
    hc
  have hD := maxDegree_tendsto h hγ (show 0 < η / 4 by positivity)
  have hsum := hD.add hX
  rw [zero_add] at hsum
  apply squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) _ hsum
  filter_upwards [eventually_norming_small hBo hB.pos one_pos, eventually_ge_atTop 1]
    with n hsmall hn
  obtain ⟨hBp, -⟩ := hsmall
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [attachedSizeProcessLaw_real_eq ρ γ B (n + 1)
    (measurableSet_lt measurable_const
      ((BGW.Skorokhod.lipschitzWith_one_eval_right (T := 1) (E := ℝ)
        zero_le_one).continuous.abs.measurable))]
  refine cond_real_le_add ρ (n + 1)
    (Q := fun t => η * n <
      (outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ))
    (Q₁ := fun t => η / 4 < |(t.maxDegree : ℝ) / (γ * ((n + 1 : ℕ) : ℝ)) - 1|)
    (Q₂ := fun t => attachedSizeProcess γ (B (n + 1)) t ∈
      {x : D 1 ℝ | c n < |x ⟨1, zero_le_one, le_rfl⟩|}) ?_
  intro t ht hO
  by_contra hcon
  have h1 : |(t.maxDegree : ℝ) / (γ * ((n + 1 : ℕ) : ℝ)) - 1| ≤ η / 4 :=
    le_of_not_gt fun h' => hcon (Or.inl h')
  have h2 : |attachedSizeProcess γ (B (n + 1)) t ⟨1, zero_le_one, le_rfl⟩| ≤ c n :=
    le_of_not_gt fun h' => hcon (Or.inr h')
  rw [attachedSizeProcess_one, abs_div, abs_of_pos hBp, div_le_iff₀ hBp] at h2
  have hcB : c n * B (n + 1) = η * n / 2 := by
    simp only [c]
    field_simp
  rw [hcB] at h2
  have hnat := outside_add_attached t
  rw [ht] at hnat
  set O := outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩
  set Z := (t.attachedForest.map PlaneTree.size).sum
  have hOZ : (O : ℝ) = n - Z := by
    have := congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast at this
    linarith
  push_cast at h1
  set q := (t.maxDegree : ℝ) / (γ * ((n : ℝ) + 1)) with hq
  have hΔ : (t.maxDegree : ℝ) / γ = ((n : ℝ) + 1) * q := by
    rw [hq]
    field_simp
  have hq1 := abs_le.mp h1
  have hw := abs_le.mp h2
  have hmul : ((n : ℝ) + 1) * (-(η / 4)) ≤ ((n : ℝ) + 1) * (q - 1) :=
    mul_le_mul_of_nonneg_left hq1.1 (by positivity)
  have hηn : η ≤ η * n := by nlinarith
  linarith

/-! ### Theorem 1.2 (i), tree level -/

/-- **Tree level of Theorem 1.2 (i).** For a non-generic offspring law `ρ` of mean
`1 - γ`, the contracted looptree of the Bienaymé tree conditioned to have `n + 1` vertices, scaled
by `n⁻¹`, converges in probability to the circle of circumference `γ`. -/
theorem contractedLoop_circle_limit {ρ : Measure ℕ} [IsProbabilityMeasure ρ] {θ : ℝ}
    {L : ℝ → ℝ} {γ : ℝ} (h : BGW.LocallyFinite.IsNongenericLaw ρ θ L)
    (hγ : ∫ k, (k : ℝ) ∂ρ = 1 - γ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((BGW.LocallyFinite.bienaymeLaw ρ)[|BGW.LocallyFinite.sizeEvent (n + 1)]).real
        {τ | ε < dist (ghScale ((n : ℝ)⁻¹)
          (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ)))
            (BGW.Looptrees.circleGH γ)})
      atTop (𝓝 0) := by
  have hγ0 : 0 < γ := by have := h.mean_lt_one; linarith
  have hγ1 : γ < 1 := by have := h.mean_pos; linarith
  set η : ℝ := ε / 10 with hη_def
  have hη : 0 < η := by positivity
  have hA := height_tendsto h hγ hη
  have hB := attachedSizeMax_tendsto h hγ hη
  have hC := outside_tendsto h hγ hη
  have hD := maxDegree_tendsto h hγ hη
  have hsum := ((hA.add hB).add hC).add hD
  simp only [add_zero] at hsum
  apply squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) _ hsum
  have hlarge : ∀ᶠ n : ℕ in atTop, (3 + η) / n ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 + η)).eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  filter_upwards [eventually_ge_atTop 1, hlarge] with n hn hlg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (cond_real_le_add ρ (n + 1)
    (Q := fun t => ε < dist (ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH t)) (circleGH γ))
    (Q₁ := fun t =>
    ((η * n < (t.treeHeight : ℝ) ∨ η * n < (attachedSizeMax t : ℝ)) ∨
      η * n < (outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ)))
    (Q₂ := fun t => η < |(t.maxDegree : ℝ) / (γ * ((n + 1 : ℕ) : ℝ)) - 1|) ?_).trans ?_
  · intro t _ hbad
    by_contra hcon
    have hH : (t.treeHeight : ℝ) ≤ η * n :=
      le_of_not_gt fun h' => hcon (Or.inl (Or.inl (Or.inl h')))
    have hM : (attachedSizeMax t : ℝ) ≤ η * n :=
      le_of_not_gt fun h' => hcon (Or.inl (Or.inl (Or.inr h')))
    have hO : (outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) ≤
        η * n :=
      le_of_not_gt fun h' => hcon (Or.inl (Or.inr h'))
    have hΔ : |(t.maxDegree : ℝ) / (γ * ((n + 1 : ℕ) : ℝ)) - 1| ≤ η :=
      le_of_not_gt fun h' => hcon (Or.inr h')
    push_cast at hΔ
    have hAle : (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) ≤
        2 * (η * n) := by
      have := largestDetachedSize_le_outside_add t
      have hcast : (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) ≤
          (outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) +
            (attachedSizeMax t : ℝ) := by exact_mod_cast this
      linarith
    have hdist := dist_ghScale_contractedGH_circleGH_le t (n := n) (by omega) γ
    have hreal := real_bound_aux hn1 hγ0 hγ1 hη (by rw [hη_def]; linarith) hlg hH hAle hΔ
    have : ε < ε := lt_of_lt_of_le hbad (hdist.trans hreal)
    exact lt_irrefl _ this
  · have h3 := cond_real_le_add ρ (n + 1)
      (Q := fun t => (η * n < (t.treeHeight : ℝ) ∨ η * n < (attachedSizeMax t : ℝ)) ∨
        η * n < (outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ))
      (Q₁ := fun t => η * n < (t.treeHeight : ℝ) ∨ η * n < (attachedSizeMax t : ℝ))
      (Q₂ := fun t => η * n <
        (outsideComponentSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ))
      (fun _ _ hq => hq)
    have h2 := cond_real_le_add ρ (n + 1)
      (Q := fun t => η * n < (t.treeHeight : ℝ) ∨ η * n < (attachedSizeMax t : ℝ))
      (Q₁ := fun t => η * n < (t.treeHeight : ℝ))
      (Q₂ := fun t => η * n < (attachedSizeMax t : ℝ))
      (fun _ _ hq => hq)
    linarith


section HullLaw

/-- **Theorem 1.2 (i), up to the identification of the perimeter-conditioned white-hull law.**
In the supercritical regime the scaled contracted boundary converges in distribution to the circle
of circumference `Ca a`. -/
theorem theorem_1_2_supercritical_of_hullLaw {a : ℝ}
    (ha0 : 1 / 2 < a) (ha1 : a < 1) {ν : Measure (LocalMap Colour)}
    (hlaw : ∀ n : ℕ, 1 ≤ n → whiteHullLawGivenPerimeter ν n =
      ProbabilityTheory.cond (Q a) {T | T.perimeter = n}) :
    0 < Ca a ∧
      ConvergesInDistribution
        (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ)⁻¹))
        (Measure.dirac (BGW.Looptrees.circleGH (Ca a))) := by
  have ha : 0 < a := by linarith
  let _ : IsProbabilityMeasure (nuAMeasure a) := nuAMeasure_isProbability ha ha1
  have hCa : 0 < Ca a := by
    rw [Ca, ite_eq_left ha0]
    exact div_pos (by linarith) (by
      have : 0 < Real.sqrt 3 := by positivity
      linarith)
  refine ⟨hCa, ?_⟩
  have hng : BGW.LocallyFinite.IsNongenericLaw (nuAMeasure a) (3 / 2)
      (fun x : ℝ => nuA a ⌊x⌋₊ * x ^ (5 / 2 : ℝ)) :=
    NuA.isNongenericLaw_nuAMeasure ha0 ha1
  have hmean : ∫ k, (k : ℝ) ∂nuAMeasure a = 1 - Ca a := by
    calc
      ∫ k, (k : ℝ) ∂nuAMeasure a = ∑' k : ℕ, (k : ℝ) * nuA a k := by
        rw [nuAMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
        apply tsum_congr
        intro k
        rw [ENNReal.toReal_ofReal (NuA.nuA_pos ha ha1 k).le, smul_eq_mul]
        ring
      _ = 1 - Ca a := by
        rw [CaEqOneSubMean.main ha0 ha1]
        ring
  let P : ℕ → Measure BGW.LocallyFinite.Tree := fun n =>
    (BGW.LocallyFinite.bienaymeLaw (nuAMeasure a))[|BGW.LocallyFinite.sizeEvent (n + 1)]
  let F : ℕ → BGW.LocallyFinite.Tree → GHSpace := fun n τ =>
    ghScale ((n : ℝ)⁻¹) (BGW.RandomMaps.contractedGH (BGW.Looptrees.finiteTreeOrLeaf τ))
  have hF (n : ℕ) : Measurable (F n) := by
    exact (ContinuousGhScale.continuous_ghScale_aux _).measurable.comp
      BGW.RandomMaps.measurable_contractedGH_finiteTreeOrLeaf
  have hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n) := by
    filter_upwards [] with n
    exact BGW.LocallyFinite.isProbabilityMeasure_cond_sizeEvent (nuAMeasure a)
      (NuA.bienaymeLaw_sizeEvent_ne_zero ha ha1 n)
  have hconv : ConvergesInDistribution (fun n => (P n).map (F n))
      (Measure.dirac (BGW.Looptrees.circleGH (Ca a))) := by
    apply CircleBound.convergesInDistribution_dirac_of_tendsto P hP hF
    intro ε hε
    exact contractedLoop_circle_limit hng hmean hε
  intro f
  refine (hconv f).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have heq : scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ)⁻¹) =
      (P n).map (F n) := by
    calc
      _ = scaledBoundaryLaw (ProbabilityTheory.cond (Q a) {T | T.perimeter = n}) ((n : ℝ)⁻¹) := by
        rw [hlaw n hn]
      _ = (P n).map (F n) := scaledBoundaryLaw_cond_Q_eq ha ha1 hn _
  rw [heq]

end HullLaw

end PercolationLooptrees.Proofs.Theorem12Supercritical
