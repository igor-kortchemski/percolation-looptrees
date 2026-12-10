module

public import PercolationLooptrees.Proofs.Shared.Flip
public import PercolationLooptrees.Proofs.Shared.Reversal
public import PercolationLooptrees.Proofs.Shared.Colouring
public import PercolationLooptrees.Proofs.Shared.Interface
public import PercolationLooptrees.Proofs.LocalMapHullDataOfIsRealization
public import Mathlib.Data.Fintype.BigOperators

/-!
# Root reversal with colours

The coloured marginal of a reversed ball, reversal invariance of Bernoulli percolation, and the
elementary properties of colour flip followed by root reversal.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

namespace Proofs.ReversalColour

private def rawReverse {m : ℕ} (R : RawBoundaryMap m) : RawBoundaryMap m :=
  ⟨R.rotation, R.rotation.edge R.rootDart⟩

private lemma chosenRaw_ofRaw_iso {m : ℕ} (R : RawBoundaryMap m) :
    RawBoundaryMapIso (chosenRaw (BoundaryMap.ofRaw R)) R := by
  apply BoundaryMap.ofRaw_eq_iff.mp
  exact Function.surjInv_eq BoundaryMap.ofRaw_surjective (BoundaryMap.ofRaw R)

private lemma exists_isIsoTo_reverse_ball {D α : Type} {X : DartMap D α}
    (hX : X.IsWellFormed) (hb : ∀ r, ∃ b, (X.ball r).IsIsoTo b) (r : ℕ) :
    ∃ b, (X.reverse.ball r).IsIsoTo b := by
  obtain ⟨b, hb⟩ := hb (r + 1)
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rcases hb with ⟨hroot, hdarts⟩
    have hempty : X.reverse.ballDarts r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hd' : d ∈ X.ballDarts (r + 1) := DartMap.reverse_ballDarts_subset hX r hd
      change X.ballDarts (r + 1) = ∅ at hdarts
      rw [hdarts] at hd'
      exact hd'
    have hroot' : (X.reverse.ball r).root = none := by
      by_cases hr : r = 0
      · simp [DartMap.ball, DartMap.restrict, hr]
      · simp only [DartMap.ball, DartMap.restrict, hr, ↓reduceIte]
        simp only [DartMap.reverse]
        by_cases hXroot : X.root = none
        · simp [hXroot]
        · exfalso
          have hrootBall : (X.ball (r + 1)).root = X.root := by
            simp [DartMap.ball, DartMap.restrict]
          rw [hrootBall] at hroot
          exact hXroot hroot
    exact ⟨default, hroot', hempty⟩
  · let Y := DartMap.ofRawMap (chosenRaw M) κ
    have hYX : Y.IsIsomorphic (X.ball (r + 1)) := DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hb
    have hrev : Y.reverse.IsIsomorphic (X.ball (r + 1)).reverse :=
      hYX.reverse (DartMap.ofRawMap_isWellFormed (chosenRaw M) κ).isClosed
    have hballs : (Y.reverse.ball r).IsIsomorphic (((X.ball (r + 1)).reverse).ball r) :=
      hrev.ball (DartMap.ofRawMap_isWellFormed (chosenRaw M) κ).reverse.isClosed r
    obtain ⟨c, hcY⟩ : ∃ c, (Y.reverse.ball r).IsIsoTo c := by
      change ∃ c, ((DartMap.ofRawMap (rawReverse (chosenRaw M)) κ).ball r).IsIsoTo c
      exact Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ _
    refine ⟨c, ((DartMap.reverse_ball_isIsomorphic hX r).isIsoTo_iff
      (hX.reverse.ball r) c).mpr (hballs.isIsoTo hcY)⟩

end Proofs.ReversalColour

namespace LocalMap

/-- The chosen realization is a realization whenever one exists. -/
theorem realize_isRealization_of {α : Type} [Inhabited α] {M : LocalMap α}
    (h : ∃ X : DartMap ℕ α, X.IsRealization M) : M.realize.IsRealization M := by
  exact Classical.epsilon_spec h

/-- Reversal acts on local balls by `revBall`, with one extra radius on the original map. -/
theorem reverse_ball_of {α : Type} [Inhabited α] {M : LocalMap α}
    (h : ∃ X : DartMap ℕ α, X.IsRealization M) (r : ℕ) :
    M.reverse.ball r = BallType.revBall r (M.ball (r + 1)) := by
  have hX : M.realize.IsRealization M := M.realize_isRealization_of h
  rw [show M.reverse = M.realize.reverse.toLocal from rfl,
    DartMap.toLocal_ball hX.1.reverse
      (Proofs.ReversalColour.exists_isIsoTo_reverse_ball hX.1
        (fun s => ⟨M.ball s, hX.2 s⟩)) r,
    DartMap.reverse_ball_classify hX.1 (fun s => ⟨M.ball s, hX.2 s⟩) r,
    hX.ball_classify (r + 1)]

end LocalMap

namespace Proofs.ReversalColour

private lemma isIsoTo_forget_ofRawMap {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → Colour) (r : ℕ) {b : BallType Colour}
    (h : ((DartMap.ofRawMap R κ).ball r).IsIsoTo b) :
    ((DartMap.ofRawMap R (fun _ => ())).ball r).IsIsoTo b.forget := by
  rcases b with ⟨(_ | ⟨k, N⟩), β⟩
  · refine ⟨h.1, ?_⟩
    change (DartMap.ofRawMap R (fun _ => ())).ballDarts r = ∅
    rw [Proofs.Colouring.ballDarts_ofRawMap_eq R (fun _ => ()) κ r]
    exact h.2
  · obtain ⟨g, hg, hrange, hroot, hcomm⟩ := h
    exact Proofs.Colouring.isIsoToRaw_ball_ofRawMap_comp hg hrange hroot
      (fun i => ⟨(hcomm i).1, (hcomm i).2.1⟩) (fun _ => ())

/-- Truncation does not depend on the colours of a finite map. -/
theorem forget_truncate (r : ℕ) (b : BallType Colour) :
    (b.truncate r).forget = b.forget.truncate r := by
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rfl
  · obtain ⟨c, hc⟩ : ∃ c, ((DartMap.ofRawMap (chosenRaw M) κ).ball r).IsIsoTo c :=
      Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ _
    have hu := isIsoTo_forget_ofRawMap (chosenRaw M) κ r hc
    change ((DartMap.ofRawMap (chosenRaw M) κ).ball r).classify.forget =
      ((DartMap.ofRawMap (chosenRaw M) (fun _ => ())).ball r).classify
    rw [DartMap.classify_eq_of_isIsoTo hc, DartMap.classify_eq_of_isIsoTo hu]

/-- Reversing a finite map before truncating agrees with reversing its radius-`r + 1` ball. -/
theorem revBall_truncate_succ {α : Type} (r : ℕ) (b : BallType α) :
    BallType.revBall r (b.truncate (r + 1)) = BallType.revBall r b := by
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rfl
  · change BallType.revBall r ((DartMap.ofRawMap (chosenRaw M) κ).ball (r + 1)).classify =
      ((DartMap.ofRawMap (chosenRaw M) κ).reverse.ball r).classify
    exact (DartMap.reverse_ball_classify (DartMap.ofRawMap_isWellFormed (chosenRaw M) κ)
      (fun s => Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ _) r).symm

open scoped Classical in
private def rawColourWeight (a : ℝ) {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → Colour) : ℝ≥0∞ :=
  if Proofs.Colouring.IsCycleConst R.rotation.vertex κ then
    ∏ d ∈ Proofs.Colouring.cycleMins R.rotation.vertex,
      Proofs.Colouring.colourProb a (κ d)
  else 0

private lemma sameCycle_rawIso {m : ℕ} {R S : RawBoundaryMap m}
    (e : Fin (2 * m) ≃ Fin (2 * m))
    (hv : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) (i j : Fin (2 * m)) :
    R.rotation.vertex.SameCycle i j ↔ S.rotation.vertex.SameCycle (e i) (e j) := by
  have hpow (n : ℕ) (d : Fin (2 * m)) :
      e ((R.rotation.vertex ^ n) d) = (S.rotation.vertex ^ n) (e d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv, ih]
  constructor
  · intro hij
    obtain ⟨n, hn⟩ := hij.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← hpow n i, hn]
  · intro hij
    obtain ⟨n, hn⟩ := hij.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    apply e.injective
    rw [zpow_natCast, hpow, hn]

private lemma rawColourWeight_iso {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m : ℕ}
    {R S : RawBoundaryMap m} (e : Fin (2 * m) ≃ Fin (2 * m))
    (hv : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (κ : Fin (2 * m) → Colour) :
    rawColourWeight a R (κ ∘ e) = rawColourWeight a S κ := by
  have hSame (i j : Fin (2 * m)) :
      S.rotation.vertex.SameCycle i j ↔
        R.rotation.vertex.SameCycle (e.symm i) (e.symm j) := by
    simpa using (sameCycle_rawIso e hv (e.symm i) (e.symm j)).symm
  have hsum := Proofs.Colouring.sum_cycleConst_weight R.rotation.vertex S.rotation.vertex e.symm
    hSame (Proofs.Colouring.colourProb a) (Proofs.Colouring.colourProb_add ha0 ha1) κ
  have hsingle : (Finset.sum Finset.univ (fun (κ₁ : Fin (2 * m) → Colour) =>
      if κ₁ ∘ e.symm = κ then rawColourWeight a R κ₁ else 0)) =
        rawColourWeight a R (κ ∘ e) := by
    have hcomp : (κ ∘ e) ∘ e.symm = κ := by
      funext d
      simp
    refine (Finset.sum_eq_single (s := Finset.univ)
      (f := fun κ₁ : Fin (2 * m) → Colour =>
        if κ₁ ∘ e.symm = κ then rawColourWeight a R κ₁ else 0) (κ ∘ e) ?_ ?_).trans ?_
    · intro κ₁ _ hκ₁
      rw [ite_eq_right]
      intro hκ₁κ
      apply hκ₁
      funext d
      have hd := congrFun hκ₁κ (e d)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hd
    · intro h
      exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_left hcomp]
  calc
    rawColourWeight a R (κ ∘ e) = ∑ κ₁ : Fin (2 * m) → Colour,
        if κ₁ ∘ e.symm = κ then rawColourWeight a R κ₁ else 0 := hsingle.symm
    _ = rawColourWeight a S κ := by
      convert hsum using 1
      · apply Finset.sum_congr rfl
        intro κ₁ _
        apply Proofs.Colouring.ite_inst_congr
      · apply Proofs.Colouring.ite_inst_congr

private lemma ofRawMap_isIsomorphic_of_rawIso {α : Type} {m : ℕ}
    {R S : RawBoundaryMap m} (e : Fin (2 * m) ≃ Fin (2 * m))
    (he : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hv : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hr : e R.rootDart = S.rootDart) (κ : Fin (2 * m) → α) :
    (DartMap.ofRawMap R (κ ∘ e)).IsIsomorphic (DartMap.ofRawMap S κ) := by
  refine ⟨e, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ => Set.mem_univ _, e.injective.injOn,
      fun y _ => ⟨e.symm y, Set.mem_univ _, e.apply_symm_apply y⟩⟩
  · exact congrArg some hr
  · intro d _
    exact ⟨he d, hv d, rfl⟩

end Proofs.ReversalColour

namespace BallType

/-- Forgetting colours commutes with reversed finite balls. -/
theorem forget_revBall (r : ℕ) (b : BallType Colour) :
    (BallType.revBall r b).forget = BallType.revBall r b.forget := by
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rfl
  · change ((DartMap.ofRawMap (Proofs.ReversalColour.rawReverse (chosenRaw M)) κ).ball r).classify.forget =
      ((DartMap.ofRawMap (Proofs.ReversalColour.rawReverse (chosenRaw M))
        (fun _ => ())).ball r).classify
    obtain ⟨c, hc⟩ : ∃ c, ((DartMap.ofRawMap
        (Proofs.ReversalColour.rawReverse (chosenRaw M)) κ).ball r).IsIsoTo c :=
      Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ _
    have hu := Proofs.ReversalColour.isIsoTo_forget_ofRawMap
      (Proofs.ReversalColour.rawReverse (chosenRaw M)) κ r hc
    rw [DartMap.classify_eq_of_isIsoTo hc, DartMap.classify_eq_of_isIsoTo hu]

end BallType

open scoped Classical in
/-- The coloured marginal of a reversed finite ball. -/
theorem sum_colourWeight_revBall {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (T : ExposureBoundaryMap)
    (r : ℕ) (B : BallType Colour) :
    ∑' κ : Decoration Colour T,
        (if BallType.revBall r (⟨T, κ⟩ : BallType Colour) = B then colourWeight a ⟨T, κ⟩ else 0) =
      if BallType.revBall r (ballOf T) = B.forget then colourWeight a B else 0 := by
  rcases T with (_ | ⟨m, M⟩)
  · change (∑' _ : Unit, if (default : BallType Colour) = B then 1 else 0) = _
    rw [tsum_fintype]
    simp only [Fintype.univ_unit, Finset.sum_singleton, BallType.revBall, ballOf]
    convert Proofs.Colouring.final_default a B using 1
    apply Proofs.Colouring.ite_inst_congr
  · let R := chosenRaw M
    let R' := Proofs.ReversalColour.rawReverse R
    let S := chosenRaw (BoundaryMap.ofRaw R')
    have hRS : RawBoundaryMapIso S R' := Proofs.ReversalColour.chosenRaw_ofRaw_iso R'
    obtain ⟨e, he, hv, hr⟩ := rawBoundaryMapIso_iff.mp hRS
    let edec : (Fin (2 * m) → Colour) ≃ (Fin (2 * m) → Colour) :=
      { toFun := fun κ => κ ∘ e.symm
        invFun := fun κ => κ ∘ e
        left_inv := fun κ => by funext d; simp
        right_inv := fun κ => by funext d; simp }
    have hweight (κ : Fin (2 * m) → Colour) :
        colourWeight a (⟨some ⟨m, M⟩, κ ∘ e.symm⟩ : BallType Colour) =
          colourWeight a (⟨some ⟨m, BoundaryMap.ofRaw R'⟩, κ⟩ : BallType Colour) := by
      rw [Proofs.Colouring.colourWeight_some, Proofs.Colouring.colourWeight_some]
      change Proofs.ReversalColour.rawColourWeight a R (κ ∘ e.symm) =
        Proofs.ReversalColour.rawColourWeight a S κ
      calc
        Proofs.ReversalColour.rawColourWeight a R (κ ∘ e.symm) =
            Proofs.ReversalColour.rawColourWeight a R' (κ ∘ e.symm) := rfl
        _ = Proofs.ReversalColour.rawColourWeight a S ((κ ∘ e.symm) ∘ e) :=
          (Proofs.ReversalColour.rawColourWeight_iso ha0 ha1 e hv (κ ∘ e.symm)).symm
        _ = Proofs.ReversalColour.rawColourWeight a S κ := by
          have hcomp : (κ ∘ e.symm) ∘ e = κ := by
            funext d
            exact congrArg κ (e.symm_apply_apply d)
          rw [hcomp]
    have htruncate (κ : Fin (2 * m) → Colour) :
        BallType.revBall r (⟨some ⟨m, M⟩, κ ∘ e.symm⟩ : BallType Colour) =
          (⟨some ⟨m, BoundaryMap.ofRaw R'⟩, κ⟩ : BallType Colour).truncate r := by
      change ((DartMap.ofRawMap R' (κ ∘ e.symm)).ball r).classify =
        ((DartMap.ofRawMap S κ).ball r).classify
      have hiso : (DartMap.ofRawMap S κ).IsIsomorphic
          (DartMap.ofRawMap R' (κ ∘ e.symm)) := by
        simpa only [Function.comp_def, Equiv.symm_apply_apply] using
          Proofs.ReversalColour.ofRawMap_isIsomorphic_of_rawIso e he hv hr (κ ∘ e.symm)
      exact ((hiso.ball (DartMap.ofRawMap_isWellFormed S κ).isClosed r).classify_eq_of_isClosed
        ((DartMap.ofRawMap_isWellFormed S κ).isClosed.ball r)).symm
    change (∑' κ : Fin (2 * m) → Colour,
      (if BallType.revBall r (⟨some ⟨m, M⟩, κ⟩ : BallType Colour) = B then
        colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0)) = _
    rw [← edec.tsum_eq]
    calc
      (∑' κ : Fin (2 * m) → Colour,
          if BallType.revBall r (⟨some ⟨m, M⟩, κ ∘ e.symm⟩ : BallType Colour) = B then
            colourWeight a ⟨some ⟨m, M⟩, κ ∘ e.symm⟩ else 0) =
        ∑' κ : Fin (2 * m) → Colour,
          if (⟨some ⟨m, BoundaryMap.ofRaw R'⟩, κ⟩ : BallType Colour).truncate r = B then
            colourWeight a ⟨some ⟨m, BoundaryMap.ofRaw R'⟩, κ⟩ else 0 := by
          apply tsum_congr
          intro κ
          rw [htruncate κ, hweight κ]
      _ = if (ballOf (some ⟨m, BoundaryMap.ofRaw R'⟩ : ExposureBoundaryMap)).truncate r =
          B.forget then colourWeight a B else 0 := by
        exact sum_colourWeight_truncate ha0 ha1
          (some ⟨m, BoundaryMap.ofRaw R'⟩ : ExposureBoundaryMap) r B
      _ = if BallType.revBall r (ballOf (some ⟨m, M⟩ : ExposureBoundaryMap)) = B.forget then
          colourWeight a B else 0 := by
        have hreverse : (some ⟨m, BoundaryMap.ofRaw R'⟩ : ExposureBoundaryMap) =
            ExposureBoundaryMap.reverse (some ⟨m, M⟩ : ExposureBoundaryMap) := rfl
        rw [hreverse, ballOf_reverse_truncate, Proofs.ReversalColour.revBall_truncate_succ]

namespace Proofs.ReversalColour

theorem measurable_reverse_colour
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M) :
    Measurable (LocalMap.reverse (α := Colour)) := by
  apply Proofs.Measurability.measurable_localMap
  intro r
  have hball : Measurable (fun M : LocalMap Colour => M.ball (r + 1)) :=
    (measurable_pi_apply (r + 1)).comp (Measurable.of_comap_le le_rfl)
  have heq : (fun M : LocalMap Colour => M.reverse.ball r) =
      fun M => BallType.revBall r (M.ball (r + 1)) := by
    funext M
    exact LocalMap.reverse_ball_of (hR1 M) r
  rw [heq]
  exact (measurable_of_countable (BallType.revBall r)).comp hball

private lemma measure_colour_ball_mem_eq_tsum (ν : Measure (LocalMap Colour))
    (r : ℕ) (A : Set (BallType Colour)) : ν {M | M.ball r ∈ A} =
      ∑' b, A.indicator (fun b => ν {M : LocalMap Colour | M.ball r = b}) b := by
  have hset : {M : LocalMap Colour | M.ball r ∈ A} =
      ⋃ b ∈ A, {M : LocalMap Colour | M.ball r = b} := by
    ext M
    simp
  rw [hset, measure_biUnion (Set.to_countable A)]
  · exact tsum_subtype A (fun b => ν {M : LocalMap Colour | M.ball r = b})
  · intro b hb c hc hbc
    simp only [Set.disjoint_left, Set.mem_ofPred_eq]
    intro M hMb hMc
    exact hbc (hMb.symm.trans hMc)
  · intro b hb
    exact ((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq

private lemma unit_ballOf_shape (b : BallType Unit) : ballOf b.shape = b := by
  rcases b with ⟨(_ | ⟨m, M⟩), u⟩
  · cases u
    rfl
  · congr

private lemma measure_unit_ball_shape_mem_eq_tsum (μ : Measure (LocalMap Unit))
    (r : ℕ) (A : Set ExposureBoundaryMap) : μ {M | (M.ball r).shape ∈ A} =
      ∑' T, A.indicator (fun T => μ {M : LocalMap Unit | M.ball r = ballOf T}) T := by
  have hset : {M : LocalMap Unit | (M.ball r).shape ∈ A} =
      ⋃ T ∈ A, {M : LocalMap Unit | M.ball r = ballOf T} := by
    ext M
    constructor
    · intro hM
      apply Set.mem_iUnion.mpr
      refine ⟨(M.ball r).shape, Set.mem_iUnion.mpr ⟨hM, ?_⟩⟩
      exact (unit_ballOf_shape (M.ball r)).symm
    · intro hM
      obtain ⟨T, hT⟩ := Set.mem_iUnion.mp hM
      obtain ⟨hTA, hball⟩ := Set.mem_iUnion.mp hT
      change M.ball r = ballOf T at hball
      change (M.ball r).shape ∈ A
      rw [hball]
      exact hTA
  rw [hset, measure_biUnion (Set.to_countable A)]
  · exact tsum_subtype A (fun T => μ {M : LocalMap Unit | M.ball r = ballOf T})
  · intro T hT U hU hTU
    simp only [Set.disjoint_left, Set.mem_ofPred_eq]
    intro M hMT hMU
    apply hTU
    exact congrArg BallType.shape (hMT.symm.trans hMU)
  · intro T hT
    exact ((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq

private lemma flipReverse_realization {M : LocalMap Colour}
    (hX : M.realize.IsRealization M) : M.realize.flip.reverse.IsRealization M.flipReverse := by
  have hbflip : ∀ r, ∃ b, (M.realize.flip.ball r).IsIsoTo b := by
    intro r
    refine ⟨(M.ball r).flip, ?_⟩
    rw [DartMap.flip_ball]
    exact DartMap.isIsoTo_flip_iff.mpr (hX.2 r)
  exact DartMap.isRealization_toLocal hX.1.flip.reverse
    (exists_isIsoTo_reverse_ball hX.1.flip hbflip)

private lemma flip_reverse_flip_reverse {D : Type} (X : DartMap D Colour)
    (hX : X.IsWellFormed) : X.flip.reverse.flip.reverse = X := by
  cases X with
  | mk darts edge vertex deco root =>
      cases root with
      | none =>
          simp only [DartMap.flip, DartMap.reverse, Option.map_none]
          congr
          funext d
          cases deco d <;> rfl
      | some ρ =>
          have hρ : ρ ∈ darts := hX.root_mem ρ rfl
          have hee : edge (edge ρ) = ρ := hX.edge_edge ρ hρ
          simp only [DartMap.flip, DartMap.reverse, Option.map_some, hee]
          congr
          funext d
          cases deco d <;> rfl

end Proofs.ReversalColour

namespace IsBernoulliPercolation

/-- Reversal preserves the law of Bernoulli site percolation when it preserves the uncoloured law. -/
theorem map_reverse_of {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ : Measure (LocalMap Unit)} [IsFiniteMeasure μ] {ν : Measure (LocalMap Colour)}
    (hν : IsBernoulliPercolation a μ ν)
    (hR1U : ∀ M : LocalMap Unit, ∃ X : DartMap ℕ Unit, X.IsRealization M)
    (hR1C : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hμrev : ∀ S : Set (LocalMap Unit), MeasurableSet S → μ (LocalMap.reverse ⁻¹' S) = μ S) :
    ν.map LocalMap.reverse = ν := by
  classical
  let _ : IsFiniteMeasure ν := ⟨by rw [hν.measure_univ]; exact measure_lt_top μ Set.univ⟩
  have hmeas : Measurable (LocalMap.reverse (α := Colour)) :=
    Proofs.ReversalColour.measurable_reverse_colour hR1C
  apply LocalMap.measure_ext_of_ball
  intro r B
  let A : Set (BallType Colour) := BallType.revBall r ⁻¹' {B}
  let U : Set ExposureBoundaryMap := {T | BallType.revBall r (ballOf T) = B.forget}
  have hpre : LocalMap.reverse ⁻¹' {M : LocalMap Colour | M.ball r = B} =
      {M : LocalMap Colour | M.ball (r + 1) ∈ A} := by
    ext M
    change M.reverse.ball r = B ↔ M.ball (r + 1) ∈ A
    rw [LocalMap.reverse_ball_of (hR1C M) r]
    rfl
  have hUpre : {M : LocalMap Unit | M.ball (r + 1) ∈ BallType.revBall r ⁻¹' {B.forget}} =
      {M : LocalMap Unit | (M.ball (r + 1)).shape ∈ U} := by
    ext M
    change (BallType.revBall r (M.ball (r + 1)) = B.forget) ↔
      (BallType.revBall r (ballOf (M.ball (r + 1)).shape) = B.forget)
    rw [Proofs.ReversalColour.unit_ballOf_shape]
  have hμpre : {M : LocalMap Unit | M.ball (r + 1) ∈ BallType.revBall r ⁻¹' {B.forget}} =
      LocalMap.reverse ⁻¹' {M : LocalMap Unit | M.ball r = B.forget} := by
    ext M
    change M.ball (r + 1) ∈ BallType.revBall r ⁻¹' {B.forget} ↔ M.reverse.ball r = B.forget
    rw [LocalMap.reverse_ball_of (hR1U M) r]
    rfl
  calc
    (ν.map LocalMap.reverse) {M : LocalMap Colour | M.ball r = B} =
        ν (LocalMap.reverse ⁻¹' {M : LocalMap Colour | M.ball r = B}) := by
      exact Measure.map_apply hmeas
        (((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq)
    _ = ν {M : LocalMap Colour | M.ball (r + 1) ∈ A} := by rw [hpre]
    _ = ∑' c, A.indicator (fun c => ν {M : LocalMap Colour | M.ball (r + 1) = c}) c :=
      Proofs.ReversalColour.measure_colour_ball_mem_eq_tsum ν (r + 1) A
    _ = ∑' c : BallType Colour, if BallType.revBall r c = B then
        μ {M : LocalMap Unit | M.ball (r + 1) = c.forget} * colourWeight a c else 0 := by
      apply tsum_congr
      intro c
      by_cases hc : BallType.revBall r c = B
      · rw [Set.indicator_of_mem (show c ∈ A from hc), hν (r + 1) c, ite_eq_left hc]
      · rw [Set.indicator_of_notMem (show c ∉ A from hc), ite_eq_right hc]
    _ = ∑' T : ExposureBoundaryMap, ∑' κ : Decoration Colour T,
        if BallType.revBall r (⟨T, κ⟩ : BallType Colour) = B then
          μ {M : LocalMap Unit | M.ball (r + 1) = ballOf T} * colourWeight a ⟨T, κ⟩ else 0 := by
      let e : (Σ T : ExposureBoundaryMap, Decoration Colour T) ≃ BallType Colour :=
        { toFun := fun p => ⟨p.1, p.2⟩
          invFun := fun b => ⟨b.shape, b.deco⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← e.tsum_eq, ENNReal.tsum_sigma']
      rfl
    _ = ∑' T : ExposureBoundaryMap, μ {M : LocalMap Unit | M.ball (r + 1) = ballOf T} *
        ∑' κ : Decoration Colour T,
          if BallType.revBall r (⟨T, κ⟩ : BallType Colour) = B then
            colourWeight a ⟨T, κ⟩ else 0 := by
      apply tsum_congr
      intro T
      calc
        (∑' κ : Decoration Colour T,
          if BallType.revBall r (⟨T, κ⟩ : BallType Colour) = B then
            μ {M : LocalMap Unit | M.ball (r + 1) = ballOf T} * colourWeight a ⟨T, κ⟩ else 0) =
          ∑' κ : Decoration Colour T, μ {M : LocalMap Unit | M.ball (r + 1) = ballOf T} *
            (if BallType.revBall r (⟨T, κ⟩ : BallType Colour) = B then
              colourWeight a ⟨T, κ⟩ else 0) := by
            apply tsum_congr
            intro κ
            by_cases h : BallType.revBall r (⟨T, κ⟩ : BallType Colour) = B
            · rw [ite_eq_left h, ite_eq_left h]
            · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        _ = _ := ENNReal.tsum_mul_left
    _ = ∑' T : ExposureBoundaryMap, μ {M : LocalMap Unit | M.ball (r + 1) = ballOf T} *
        (if BallType.revBall r (ballOf T) = B.forget then colourWeight a B else 0) := by
      apply tsum_congr
      intro T
      rw [sum_colourWeight_revBall ha0 ha1 T r B]
    _ = ∑' T : ExposureBoundaryMap, U.indicator
        (fun T => μ {M : LocalMap Unit | M.ball (r + 1) = ballOf T} * colourWeight a B) T := by
      apply tsum_congr
      intro T
      by_cases hT : T ∈ U
      · rw [Set.indicator_of_mem hT]
        change BallType.revBall r (ballOf T) = B.forget at hT
        rw [ite_eq_left hT]
      · rw [Set.indicator_of_notMem hT]
        change ¬BallType.revBall r (ballOf T) = B.forget at hT
        rw [ite_eq_right hT, mul_zero]
    _ = (∑' T : ExposureBoundaryMap, U.indicator
        (fun T => μ {M : LocalMap Unit | M.ball (r + 1) = ballOf T}) T) * colourWeight a B := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro T
      by_cases hT : T ∈ U
      · rw [Set.indicator_of_mem hT, Set.indicator_of_mem hT]
      · rw [Set.indicator_of_notMem hT, Set.indicator_of_notMem hT, zero_mul]
    _ = μ {M : LocalMap Unit | (M.ball (r + 1)).shape ∈ U} * colourWeight a B := by
      rw [Proofs.ReversalColour.measure_unit_ball_shape_mem_eq_tsum μ (r + 1) U]
    _ = μ {M : LocalMap Unit | M.ball (r + 1) ∈ BallType.revBall r ⁻¹' {B.forget}} *
        colourWeight a B := by rw [hUpre]
    _ = μ (LocalMap.reverse ⁻¹' {M : LocalMap Unit | M.ball r = B.forget}) *
        colourWeight a B := by
      rw [← hμpre]
    _ = μ {M : LocalMap Unit | M.ball r = B.forget} * colourWeight a B := by
      rw [hμrev {M : LocalMap Unit | M.ball r = B.forget}
        (((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq)]
    _ = ν {M : LocalMap Colour | M.ball r = B} := (hν r B).symm

end IsBernoulliPercolation

namespace LocalMap

/-- `flipReverse` agrees with colour flip followed by local reversal. -/
theorem flipReverse_eq_of
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y) (M : LocalMap Colour) :
    M.flipReverse = M.flip.reverse := by
  have hM : M.realize.IsRealization M := M.realize_isRealization_of (hR1 M)
  have hMF : (M.flip).realize.IsRealization M.flip := (M.flip).realize_isRealization_of (hR1 M.flip)
  have hiso : (M.flip).realize.IsIsomorphic M.realize.flip := hR2 hMF hM.flip
  change M.realize.flip.reverse.toLocal = (M.flip).realize.reverse.toLocal
  exact ((hiso.reverse hMF.1.isClosed).toLocal_eq hMF.1.isClosed.reverse).symm

/-- `flipReverse` is nice exactly in the nice event and interchanges all white and black hull data. -/
theorem flipReverse_hulls_of
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y) {M : LocalMap Colour}
    (hn : M.IsNice) :
    M.flipReverse.IsNice ∧ M.flipReverse.whiteHull = M.blackHull ∧
      M.flipReverse.blackHull = M.whiteHull ∧
      M.flipReverse.whitePerimeter = M.blackPerimeter ∧
      M.flipReverse.blackPerimeter = M.whitePerimeter ∧
      (M.flipReverse.IsWhiteHullFinite ↔ M.IsBlackHullFinite) ∧
      (M.flipReverse.IsBlackHullFinite ↔ M.IsWhiteHullFinite) := by
  let X := M.realize
  let Y := X.flip.reverse
  have hX : X.IsRealization M := M.realize_isRealization_of (hR1 M)
  have hY : Y.IsRealization M.flipReverse := Proofs.ReversalColour.flipReverse_realization hX
  have hYiso : Y.IsIsomorphic M.flipReverse.realize :=
    hR2 hY (M.flipReverse.realize_isRealization_of (hR1 M.flipReverse))
  obtain ⟨hnY, hwper, hbper, hw, hb, hwc, hbc, hwfin, hbfin, hwh, hbh, hword, hfr⟩ :=
    Proofs.LocalMapHullDataOfIsRealization.of_isIsomorphic hY.1 hYiso
  have hD := DartMap.flip_reverse_hulls hX.1 hn
  refine ⟨hnY.mpr hD.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hw.trans (congrArg DartMap.toLocal hD.2.1)
  · exact hb.trans (congrArg DartMap.toLocal hD.2.2.1)
  · exact hwper.trans hD.2.2.2.1
  · exact hbper.trans hD.2.2.2.2.1
  · change (M.flipReverse.IsWhiteHullFinite ↔ X.blackHull.darts.Finite)
    rw [← hD.2.1]
    exact hwfin
  · change (M.flipReverse.IsBlackHullFinite ↔ X.whiteHull.darts.Finite)
    rw [← hD.2.2.1]
    exact hbfin

/-- Colour flip followed by root reversal is an involution. -/
theorem flipReverse_flipReverse_of
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (hR2 : ∀ {M : LocalMap Colour} {X Y : DartMap ℕ Colour}, X.IsRealization M →
      Y.IsRealization M → X.IsIsomorphic Y) (M : LocalMap Colour) :
    M.flipReverse.flipReverse = M := by
  let X := M.realize
  let Y := X.flip.reverse
  have hX : X.IsRealization M := M.realize_isRealization_of (hR1 M)
  have hY : Y.IsRealization M.flipReverse := Proofs.ReversalColour.flipReverse_realization hX
  have hZ : M.flipReverse.realize.IsRealization M.flipReverse :=
    M.flipReverse.realize_isRealization_of (hR1 M.flipReverse)
  have hZY : M.flipReverse.realize.IsIsomorphic Y := hR2 hZ hY
  change M.flipReverse.realize.flip.reverse.toLocal = M
  calc
    M.flipReverse.realize.flip.reverse.toLocal = Y.flip.reverse.toLocal :=
      ((hZY.flip).reverse hZ.1.flip.isClosed).toLocal_eq hZ.1.flip.isClosed.reverse
    _ = X.toLocal := congrArg DartMap.toLocal (Proofs.ReversalColour.flip_reverse_flip_reverse X hX.1)
    _ = M := hX.toLocal_eq

end LocalMap

end PercolationLooptrees
