module

public import PercolationLooptrees.Defs.UIPT
public import PercolationLooptrees.Proofs.Shared.BallIso
public import PercolationLooptrees.Proofs.Shared.Balls

/-!
# Root reversal for finite maps and balls
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory Filter Topology
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

namespace Proofs.Reversal

private def rawReverse {m : ℕ} (R : RawBoundaryMap m) : RawBoundaryMap m :=
  ⟨R.rotation, R.rotation.edge R.rootDart⟩

private lemma rawReverse_reverse {m : ℕ} (R : RawBoundaryMap m) :
    rawReverse (rawReverse R) = R := by
  unfold rawReverse
  simp only [R.rotation.edge_involutive]

private lemma chosenRaw_ofRaw_iso {m : ℕ} (R : RawBoundaryMap m) :
    RawBoundaryMapIso (chosenRaw (BoundaryMap.ofRaw R)) R := by
  apply BoundaryMap.ofRaw_eq_iff.mp
  exact Function.surjInv_eq BoundaryMap.ofRaw_surjective (BoundaryMap.ofRaw R)


private lemma rawReverse_iso {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : RawBoundaryMapIso (rawReverse R) (rawReverse S) := by
  obtain ⟨e, he, hv, hr⟩ := rawBoundaryMapIso_iff.mp h
  apply rawBoundaryMapIso_iff.mpr
  refine ⟨e, he, hv, ?_⟩
  exact (he R.rootDart).trans (congrArg S.rotation.edge hr)

private lemma ofRaw_chosenRaw {m : ℕ} (M : BoundaryMap m) :
    BoundaryMap.ofRaw (chosenRaw M) = M :=
  Function.surjInv_eq BoundaryMap.ofRaw_surjective M

private lemma raw_all_faceDegrees_eq_three {m : ℕ} {R : RawBoundaryMap m}
    (h : IsSphereTriangulation (some ⟨m, BoundaryMap.ofRaw R⟩)) :
    ∀ f, R.rotation.faceDegree f = 3 := by
  intro f
  by_cases hf : f = R.externalFace
  · subst f
    rw [← R.perimeter_eq_faceDegree]
    exact (BoundaryMap.perimeter_ofRaw R).symm.trans
      ((ExposureBoundaryMap.perimeter_some _).symm.trans h.2)
  · exact BoundaryMap.isTriangulation_ofRaw R |>.mp h.1 f hf

private lemma rawReverse_isSphereTriangulation_iff {m : ℕ} (R : RawBoundaryMap m) :
    IsSphereTriangulation (some ⟨m, BoundaryMap.ofRaw (rawReverse R)⟩) ↔
      IsSphereTriangulation (some ⟨m, BoundaryMap.ofRaw R⟩) := by
  constructor
  · intro h
    have hrev := raw_all_faceDegrees_eq_three h
    refine ⟨?_, ?_⟩
    · apply BoundaryMap.isTriangulation_ofRaw R |>.mpr
      intro f _
      exact hrev f
    · exact (ExposureBoundaryMap.perimeter_some _).trans <|
        (BoundaryMap.perimeter_ofRaw R).trans <|
          R.perimeter_eq_faceDegree.trans (hrev R.externalFace)
  · intro h
    have hall := raw_all_faceDegrees_eq_three h
    refine ⟨?_, ?_⟩
    · apply BoundaryMap.isTriangulation_ofRaw (rawReverse R) |>.mpr
      intro f _
      exact hall f
    · exact (ExposureBoundaryMap.perimeter_some _).trans <|
        (BoundaryMap.perimeter_ofRaw (rawReverse R)).trans <|
          (rawReverse R).perimeter_eq_faceDegree.trans (hall (rawReverse R).externalFace)

private lemma rawReverse_totalVertexCount {m : ℕ} (R : RawBoundaryMap m) :
    ExposureBoundaryMap.totalVertexCount (some ⟨m, BoundaryMap.ofRaw (rawReverse R)⟩) =
      ExposureBoundaryMap.totalVertexCount (some ⟨m, BoundaryMap.ofRaw R⟩) := by
  rw [ExposureBoundaryMap.totalVertexCount_some_ofRaw,
    ExposureBoundaryMap.totalVertexCount_some_ofRaw]
  rfl

end Proofs.Reversal

/-- Root reversal of a finite rooted map. -/
def _root_.BGW.RandomMaps.ExposureBoundaryMap.reverse : ExposureBoundaryMap → ExposureBoundaryMap
  | none => none
  | some ⟨m, M⟩ => some ⟨m, BoundaryMap.ofRaw
      ⟨(chosenRaw M).rotation, (chosenRaw M).rotation.edge (chosenRaw M).rootDart⟩⟩

private lemma Proofs.Reversal.reverse_some_ofRaw {m : ℕ} (R : RawBoundaryMap m) :
    ExposureBoundaryMap.reverse (some ⟨m, BoundaryMap.ofRaw R⟩) =
      some ⟨m, BoundaryMap.ofRaw (rawReverse R)⟩ := by
  change (some ⟨m, BoundaryMap.ofRaw (rawReverse (chosenRaw (BoundaryMap.ofRaw R)))⟩ :
    ExposureBoundaryMap) = _
  exact congrArg (fun B : BoundaryMap m => (some ⟨m, B⟩ : ExposureBoundaryMap)) <|
    BoundaryMap.ofRaw_eq_iff.mpr (rawReverse_iso (chosenRaw_ofRaw_iso R))

private lemma Proofs.Reversal.reverse_some {m : ℕ} (M : BoundaryMap m) :
    ExposureBoundaryMap.reverse (some ⟨m, M⟩) =
      some ⟨m, BoundaryMap.ofRaw (rawReverse (chosenRaw M))⟩ := by
  rfl

/-- Root reversal is an involution. -/
theorem _root_.BGW.RandomMaps.ExposureBoundaryMap.reverse_reverse (T : ExposureBoundaryMap) :
    T.reverse.reverse = T := by
  rcases T with (_ | ⟨m, M⟩)
  · rfl
  · rw [← Proofs.Reversal.ofRaw_chosenRaw M, Proofs.Reversal.reverse_some_ofRaw,
      Proofs.Reversal.reverse_some_ofRaw, Proofs.Reversal.rawReverse_reverse]

private lemma Proofs.Reversal.reverse_mem_sphereTriangulations {N : ℕ}
    {T : ExposureBoundaryMap} (h : T ∈ sphereTriangulations N) :
    T.reverse ∈ sphereTriangulations N := by
  rcases T with (_ | ⟨m, M⟩)
  · exact (show IsTriangulationWithBoundary none from h.1.1).elim
  · rw [← ofRaw_chosenRaw M] at h ⊢
    rw [reverse_some_ofRaw]
    exact ⟨rawReverse_isSphereTriangulation_iff _ |>.mpr h.1,
      (rawReverse_totalVertexCount _).trans h.2⟩

/-- Reversal preserves rooted triangulations of the sphere with a prescribed vertex count. -/
theorem _root_.BGW.RandomMaps.ExposureBoundaryMap.reverse_mem_sphereTriangulations_iff
    {N : ℕ} {T : ExposureBoundaryMap} :
    T.reverse ∈ sphereTriangulations N ↔ T ∈ sphereTriangulations N := by
  constructor
  · intro h
    have h' := Proofs.Reversal.reverse_mem_sphereTriangulations h
    simpa only [ExposureBoundaryMap.reverse_reverse] using h'
  · exact Proofs.Reversal.reverse_mem_sphereTriangulations

private lemma Proofs.Reversal.reverse_injective :
    Function.Injective ExposureBoundaryMap.reverse := by
  intro S T h
  have h' := congrArg ExposureBoundaryMap.reverse h
  simpa only [ExposureBoundaryMap.reverse_reverse] using h'

private lemma Proofs.Reversal.reverse_image_inter_preimage (N : ℕ)
    (S : Set ExposureBoundaryMap) :
    ExposureBoundaryMap.reverse ''
      (sphereTriangulations N ∩ ExposureBoundaryMap.reverse ⁻¹' S) =
        sphereTriangulations N ∩ S := by
  ext T
  constructor
  · rintro ⟨U, ⟨hUN, hUS⟩, rfl⟩
    exact ⟨reverse_mem_sphereTriangulations hUN, hUS⟩
  · rintro ⟨hTN, hTS⟩
    refine ⟨T.reverse, ⟨?_, ?_⟩, ExposureBoundaryMap.reverse_reverse T⟩
    · exact reverse_mem_sphereTriangulations hTN
    · simpa only [Set.mem_preimage, ExposureBoundaryMap.reverse_reverse] using hTS

/-- The uniform finite triangulation law is invariant under root reversal. -/
theorem uniformTriangulation_reverse_preimage (N : ℕ) (S : Set ExposureBoundaryMap) :
    uniformTriangulation N (ExposureBoundaryMap.reverse ⁻¹' S) = uniformTriangulation N S := by
  have hcount : Measure.count (sphereTriangulations N ∩ ExposureBoundaryMap.reverse ⁻¹' S) =
      Measure.count (sphereTriangulations N ∩ S) := by
    rw [← Proofs.Reversal.reverse_image_inter_preimage N S]
    exact (Measure.count_injective_image Proofs.Reversal.reverse_injective _).symm
  simp only [uniformTriangulation, ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply
    MeasurableSet.of_discrete]
  rw [hcount]

/-- The root-reversed ball of a decorated finite map. -/
def BallType.revBall {α : Type} (r : ℕ) : BallType α → BallType α
  | ⟨none, _⟩ => default
  | ⟨some ⟨_, M⟩, κ⟩ => ((DartMap.ofRawMap (chosenRaw M) κ).reverse.ball r).classify

namespace Proofs.Reversal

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

private lemma unit_classify_ball_eq_of_rawIso {m : ℕ}
    {R S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) (r : ℕ) :
    ((DartMap.ofRawMap R (fun _ => ())).ball r).classify =
      ((DartMap.ofRawMap S (fun _ => ())).ball r).classify := by
  obtain ⟨e, he, hv, hr⟩ := rawBoundaryMapIso_iff.mp h
  have hiso := ofRawMap_isIsomorphic_of_rawIso e he hv hr (fun _ : Fin (2 * m) => ())
  exact (hiso.ball (DartMap.ofRawMap_isWellFormed R _).isClosed r).classify_eq
    ((DartMap.ofRawMap_isWellFormed R _).ball r)

end Proofs.Reversal

namespace DartMap

/-- Reversal commutes with ball classification after increasing the intermediate radius by one. -/
theorem reverse_ball_classify {D α : Type} {X : DartMap D α} (hX : X.IsWellFormed)
    (hb : ∀ r, ∃ b, (X.ball r).IsIsoTo b) (r : ℕ) :
      (X.reverse.ball r).classify = BallType.revBall r ((X.ball (r + 1)).classify) := by
  classical
  obtain ⟨b, hb⟩ := hb (r + 1)
  rw [classify_eq_of_isIsoTo hb]
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rcases hb with ⟨hroot, hdarts⟩
    have hempty : X.reverse.ballDarts r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hd' : d ∈ X.ballDarts (r + 1) := reverse_ballDarts_subset hX r hd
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
    have hnone : (X.reverse.ball r).IsIsoTo (default : BallType α) := ⟨hroot', hempty⟩
    rw [classify_eq_of_isIsoTo hnone]
    rfl
  · let Y := DartMap.ofRawMap (chosenRaw M) κ
    have hYX : Y.IsIsomorphic (X.ball (r + 1)) := ofRawMap_isIsomorphic_of_isIsoToRaw hb
    have hrev : Y.reverse.IsIsomorphic (X.ball (r + 1)).reverse :=
      hYX.reverse (ofRawMap_isWellFormed (chosenRaw M) κ).isClosed
    have hballs : (Y.reverse.ball r).IsIsomorphic (((X.ball (r + 1)).reverse).ball r) :=
      hrev.ball (ofRawMap_isWellFormed (chosenRaw M) κ).reverse.isClosed r
    obtain ⟨c, hcY⟩ : ∃ c, (Y.reverse.ball r).IsIsoTo c := by
      change ∃ c, ((DartMap.ofRawMap (Proofs.Reversal.rawReverse (chosenRaw M)) κ).ball r).IsIsoTo c
      exact Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ _
    have hcX : (X.reverse.ball r).IsIsoTo c :=
      ((reverse_ball_isIsomorphic hX r).isIsoTo_iff (hX.reverse.ball r) c).mpr
        (hballs.isIsoTo hcY)
    rw [classify_eq_of_isIsoTo hcX]
    change c = (Y.reverse.ball r).classify
    exact (classify_eq_of_isIsoTo hcY).symm

end DartMap

/-- Finite root reversal acts on truncations by `revBall`. -/
theorem ballOf_reverse_truncate (T : ExposureBoundaryMap) (r : ℕ) :
    (ballOf T.reverse).truncate r = BallType.revBall r ((ballOf T).truncate (r + 1)) := by
  rcases T with (_ | ⟨m, M⟩)
  · rfl
  · rw [Proofs.Reversal.reverse_some]
    simp only [ballOf, BallType.truncate, unitDecoration]
    rw [← DartMap.reverse_ball_classify (DartMap.ofRawMap_isWellFormed (chosenRaw M) _)
      (fun s => Proofs.DartMap.exists_isIsoTo_ball_ofRawMap _ _ _) r]
    change ((DartMap.ofRawMap (chosenRaw (BoundaryMap.ofRaw
      (Proofs.Reversal.rawReverse (chosenRaw M)))) (fun _ => ())).ball r).classify =
        ((DartMap.ofRawMap (Proofs.Reversal.rawReverse (chosenRaw M))
          (fun _ => ())).ball r).classify
    exact Proofs.Reversal.unit_classify_ball_eq_of_rawIso
      (Proofs.Reversal.chosenRaw_ofRaw_iso
        (Proofs.Reversal.rawReverse (chosenRaw M))) r

end PercolationLooptrees
