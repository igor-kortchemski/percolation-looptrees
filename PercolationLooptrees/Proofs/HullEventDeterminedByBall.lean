module

public import PercolationLooptrees.Proofs.Shared.TriangulationLimit
public import PercolationLooptrees.Proofs.Shared.HullLocality

/-!
# Hull events determined by a ball

This module converts uniform locality on coloured triangulations into a single clopen test valid
on finite coloured sphere triangulations and on every triangulation limit.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees

namespace Proofs.HullEventDeterminedByBall

open Proofs.TriangulationLimit

private lemma not_isColouredTriangulation_none (κ : Decoration Colour none) :
    ¬(⟨none, κ⟩ : BallType Colour).IsColouredTriangulation := by
  intro hb
  exact (show IsTriangulationWithBoundary none from hb.1.1).elim

/-- The clopen hull-event test obtained from a uniform locality radius. -/
theorem of_local
    (hR1 : ∀ M : LocalMap Colour, ∃ X : DartMap ℕ Colour, X.IsRealization M)
    (h : ExposureBoundaryMap) (m : ℕ)
    (hloc : ∃ R : ℕ, ∀ (D D' : Type) (X : DartMap D Colour) (Y : DartMap D' Colour),
      X.IsColTri → Y.IsColTri → (X.ball R).IsIsomorphic (Y.ball R) →
      ((X.IsNice ∧ X.IsWhiteHull h ∧ X.blackPerimeter = (m : ℕ∞)) ↔
        (Y.IsNice ∧ Y.IsWhiteHull h ∧ Y.blackPerimeter = (m : ℕ∞)))) :
    ∃ (R : ℕ) (S : Set (BallType Colour)),
      (∀ b : BallType Colour, b.IsColouredTriangulation →
        (b.IsNice ∧ b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞) ↔ b.truncate R ∈ S)) ∧
      ∀ M : LocalMap Colour, M.IsTriangulationLimit →
        (M.IsNice ∧ M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞) ↔ M.ball R ∈ S) := by
  obtain ⟨R, hloc⟩ := hloc
  let S : Set (BallType Colour) := {B | ∃ b' : BallType Colour, b'.IsColouredTriangulation ∧
    b'.truncate R = B ∧
    (b'.IsNice ∧ b'.IsWhiteHull h ∧ b'.blackPerimeter = (m : ℕ∞))}
  refine ⟨R, S, ?_, ?_⟩
  · intro b hb
    constructor
    · intro hevent
      exact ⟨b, hb, rfl, hevent⟩
    · rintro ⟨b', hb', hEq, hevent'⟩
      rcases b with ⟨shape, κ⟩
      cases shape with
      | none => exact (not_isColouredTriangulation_none κ hb).elim
      | some shape =>
          rcases shape with ⟨n, N⟩
          rcases b' with ⟨shape', κ'⟩
          cases shape' with
          | none => exact (not_isColouredTriangulation_none κ' hb').elim
          | some shape' =>
              rcases shape' with ⟨n', N'⟩
              let X := DartMap.ofRawMap (chosenRaw N) κ
              let Y := DartMap.ofRawMap (chosenRaw N') κ'
              obtain ⟨c, hc⟩ := Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw N) κ R
              have hX : (X.ball R).IsIsoTo (BallType.truncate R (⟨some ⟨n, N⟩, κ⟩ : BallType Colour)) := by
                change (X.ball R).IsIsoTo (X.ball R).classify
                rw [DartMap.classify_eq_of_isIsoTo hc]
                exact hc
              obtain ⟨c', hc'⟩ := Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw N') κ' R
              have hY0 : (Y.ball R).IsIsoTo (Y.ball R).classify := by
                rw [DartMap.classify_eq_of_isIsoTo hc']
                exact hc'
              have hY : (Y.ball R).IsIsoTo (BallType.truncate R (⟨some ⟨n, N⟩, κ⟩ : BallType Colour)) := by
                rw [← hEq]
                exact hY0
              let _ : Nonempty (Fin (2 * n')) := ⟨(chosenRaw N').rootDart⟩
              have hXY : (X.ball R).IsIsomorphic (Y.ball R) :=
                isIsomorphic_of_common_isIsoTo hX hY
              exact (hloc _ _ X Y hb.isColTri hb'.isColTri hXY).mpr hevent'
  · intro M hM
    let X : DartMap ℕ Colour := M.realize
    have hX : X.IsRealization M := Classical.epsilon_spec (hR1 M)
    have hcol : X.IsColTri := hM.isColTri_of_isRealization hX
    have hball : M.ball R = (X.ball R).classify := hX.ball_classify R |>.symm
    change (M.realize.IsNice ∧ M.realize.IsWhiteHull h ∧ M.realize.blackPerimeter = (m : ℕ∞)) ↔
      M.ball R ∈ S
    change (X.IsNice ∧ X.IsWhiteHull h ∧ X.blackPerimeter = (m : ℕ∞)) ↔ M.ball R ∈ S
    rw [hball]
    constructor
    · intro hevent
      obtain ⟨b, hb, hbr⟩ := hM R
      rcases b with ⟨shape, κ⟩
      cases shape with
      | none => exact (not_isColouredTriangulation_none κ hb).elim
      | some shape =>
          rcases shape with ⟨n, N⟩
          let Y := DartMap.ofRawMap (chosenRaw N) κ
          obtain ⟨c, hc⟩ := Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw N) κ R
          have hY : (Y.ball R).IsIsoTo (Y.ball R).classify := by
            rw [DartMap.classify_eq_of_isIsoTo hc]
            exact hc
          have hXc : (X.ball R).IsIsoTo (Y.ball R).classify := by
            have hx := hX.2 R
            rw [← hbr] at hx
            exact hx
          let _ : Nonempty (Fin (2 * n)) := ⟨(chosenRaw N).rootDart⟩
          have hXY : (X.ball R).IsIsomorphic (Y.ball R) :=
            isIsomorphic_of_common_isIsoTo hXc hY
          have hfin := (hloc _ _ X Y hcol hb.isColTri hXY).mp hevent
          exact ⟨⟨some ⟨n, N⟩, κ⟩, hb, hbr.trans hball, hfin⟩
    · intro hmem
      obtain ⟨b, hb, hEq, hevent⟩ := hmem
      rcases b with ⟨shape, κ⟩
      cases shape with
      | none => exact (not_isColouredTriangulation_none κ hb).elim
      | some shape =>
          rcases shape with ⟨n, N⟩
          let Y := DartMap.ofRawMap (chosenRaw N) κ
          obtain ⟨c, hc⟩ := Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw N) κ R
          have hY : (Y.ball R).IsIsoTo (Y.ball R).classify := by
            rw [DartMap.classify_eq_of_isIsoTo hc]
            exact hc
          have hXc : (X.ball R).IsIsoTo (Y.ball R).classify := by
            have hx : (X.ball R).IsIsoTo (X.ball R).classify := by
              rw [← hball]
              exact hX.2 R
            rwa [← hEq] at hx
          let _ : Nonempty (Fin (2 * n)) := ⟨(chosenRaw N).rootDart⟩
          have hXY : (X.ball R).IsIsomorphic (Y.ball R) :=
            isIsomorphic_of_common_isIsoTo hXc hY
          exact (hloc _ _ X Y hcol hb.isColTri hXY).mpr hevent

end Proofs.HullEventDeterminedByBall

end PercolationLooptrees
