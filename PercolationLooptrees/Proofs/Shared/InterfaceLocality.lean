module

public import PercolationLooptrees.Proofs.HullEventDeterminedByBall
public import PercolationLooptrees.Proofs.LocalMapExistsIsRealization

/-!
# Locality of the bounded-interface event

The event that a coloured triangulation is nice and that the sum of its two hull perimeters is at
most `L` is determined by the ball of radius `3 * L + 4`.  On this event the root interface is
periodic with period at most `L`; conversely, the letters on a periodic interface count the two
perimeters.  A ball isomorphism transports the interface walk and its period.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open scoped ENNReal

namespace PercolationLooptrees

namespace Proofs.InterfaceLocality

open Proofs.TriangulationLimit Proofs.InterfaceCount Proofs.SubmapPlanar

/-- A radius large enough to contain and compute the first `L` steps of the root interface. -/
private def radius (L : ℕ) : ℕ := 3 * L + 4

private lemma period_bounds_of_event {D : Type} {X : DartMap D Colour} (hX : X.IsColTri)
    (L : ℕ) (hevent : X.IsNice ∧ X.whitePerimeter + X.blackPerimeter ≤ (L : ℕ∞)) :
    ∃ ρ : D, X.root = some ρ ∧ 0 < Function.minimalPeriod X.interfaceNext ρ ∧
      Function.minimalPeriod X.interfaceNext ρ ≤ L := by
  obtain ⟨hn, hsum⟩ := hevent
  have hn' := hn
  obtain ⟨ρ, hρ, -, -, -⟩ := hn'
  have htop : X.whitePerimeter ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENat.natCast_ne_top L)
    exact (by simp : X.whitePerimeter ≤ X.whitePerimeter + X.blackPerimeter).trans hsum
  have hp := DartMap.interface_periodic hX hn hρ (Or.inr (Or.inr (Or.inl htop)))
  obtain ⟨hcw, hcb⟩ := DartMap.necklaceWord_count hX hn hρ hp
  have hlen : X.necklaceWord.length = Function.minimalPeriod X.interfaceNext ρ := by
    simp only [DartMap.necklaceWord, hρ, List.length_map, List.length_range]
  have hcounts : X.necklaceWord.count .white + X.necklaceWord.count .black =
      Function.minimalPeriod X.interfaceNext ρ := by
    rw [← hlen]
    exact Proofs.HullLocality.count_white_add_count_black X.necklaceWord
  refine ⟨ρ, hρ, hp, ?_⟩
  exact_mod_cast (show ((Function.minimalPeriod X.interfaceNext ρ : ℕ) : ℕ∞) ≤ (L : ℕ∞) by
    rw [← hcounts, Nat.cast_add, hcw, hcb]
    exact hsum)

private lemma event_of_period_bounds {D : Type} {X : DartMap D Colour} (hX : X.IsColTri)
    {L : ℕ} (hn : X.IsNice) {ρ : D} (hρ : X.root = some ρ)
    (hp : 0 < Function.minimalPeriod X.interfaceNext ρ)
    (hpL : Function.minimalPeriod X.interfaceNext ρ ≤ L) :
    X.IsNice ∧ X.whitePerimeter + X.blackPerimeter ≤ (L : ℕ∞) := by
  obtain ⟨hcw, hcb⟩ := DartMap.necklaceWord_count hX hn hρ hp
  have hlen : X.necklaceWord.length = Function.minimalPeriod X.interfaceNext ρ := by
    simp only [DartMap.necklaceWord, hρ, List.length_map, List.length_range]
  have hcounts : X.necklaceWord.count .white + X.necklaceWord.count .black =
      Function.minimalPeriod X.interfaceNext ρ := by
    rw [← hlen]
    exact Proofs.HullLocality.count_white_add_count_black X.necklaceWord
  refine ⟨hn, ?_⟩
  calc
    X.whitePerimeter + X.blackPerimeter =
        ((X.necklaceWord.count .white + X.necklaceWord.count .black : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, hcw, hcb]
    _ = ((Function.minimalPeriod X.interfaceNext ρ : ℕ) : ℕ∞) := by rw [hcounts]
    _ ≤ (L : ℕ∞) := by exact_mod_cast hpL

private lemma nice_of_locIso {D D' : Type} {X : DartMap D Colour} {Y : DartMap D' Colour}
    {R : ℕ} {f : D → D'} (hX : X.IsWellFormed) (hf : Proofs.HullLocality.LocIso X Y R f)
    (hR : 1 < R) (hn : X.IsNice) : Y.IsNice := by
  obtain ⟨ρ, hρ, hρd, hw, hb⟩ := hn
  have hρ0 : ρ ∈ X.reach 0 :=
    (mem_reach_zero X ρ).mpr ⟨hX.root_mem ρ hρ, ρ, hρ, 0, rfl⟩
  have hρB : ρ ∈ X.ballDarts R := mem_ballDarts_of_reach hρ0 (by omega)
  have heB : X.edge ρ ∈ X.ballDarts R :=
    mem_ballDarts_of_reach (reach_edge hX hρ0) (by omega)
  have hYρ : Y.root = some (f ρ) := by rw [← hf.root, hρ]; rfl
  refine ⟨f ρ, hYρ, ((mem_ballDarts Y R _).mp (hf.bij.mapsTo hρB)).1, ?_, ?_⟩
  · rw [hf.deco _ hρB, hw]
  · rw [← hf.edge _ hρB, hf.deco _ heB, hb]

private lemma forward {D D' : Type} {X : DartMap D Colour} {Y : DartMap D' Colour}
    {L : ℕ} {f : D → D'} (hX : X.IsColTri) (hY : Y.IsColTri)
    (hf : Proofs.HullLocality.LocIso X Y (radius L) f)
    (hevent : X.IsNice ∧ X.whitePerimeter + X.blackPerimeter ≤ (L : ℕ∞)) :
    Y.IsNice ∧ Y.whitePerimeter + Y.blackPerimeter ≤ (L : ℕ∞) := by
  obtain ⟨ρ, hρ, hp, hpL⟩ := period_bounds_of_event hX L hevent
  have hρ0 : ρ ∈ X.reach 0 :=
    (mem_reach_zero X ρ).mpr ⟨hX.1.root_mem ρ hρ, ρ, hρ, 0, rfl⟩
  have hρB : ρ ∈ X.ballDarts (radius L) :=
    mem_ballDarts_of_reach hρ0 (by simp [radius])
  have hYρ : Y.root = some (f ρ) := by rw [← hf.root, hρ]; rfl
  have hnY : Y.IsNice := nice_of_locIso hX.1 hf (by simp [radius]) hevent.1
  obtain ⟨p, hp_eq⟩ : ∃ p, Function.minimalPeriod X.interfaceNext ρ = p := ⟨_, rfl⟩
  have hp_pos : 0 < p := by rwa [← hp_eq]
  have hdR : ∀ k, X.interfaceNext^[k] ρ ∈ X.reach (3 * p) := by
    intro k
    have he : X.interfaceNext^[k % p] ρ = X.interfaceNext^[k] ρ := by
      rw [← hp_eq]
      exact Function.iterate_mod_minimalPeriod_eq
    rw [← he]
    exact reach_mono (by have := Nat.mod_lt k hp_pos; omega)
      (Proofs.HullLocality.iterate_interfaceNext_reach hX.1 hρ0 (k % p))
  have hdB : ∀ k, X.interfaceNext^[k] ρ ∈ X.ballDarts (radius L) := fun k =>
    mem_ballDarts_of_reach (hdR k) (by unfold radius; omega)
  have hd_le : ∀ k ≤ p, f (X.interfaceNext^[k] ρ) = Y.interfaceNext^[k] (f ρ) := fun k hk =>
    hf.iterate_interfaceNext hX.1 hY.1 hρ0 (by have hpL' := hpL; rw [hp_eq] at hpL'; unfold radius; omega)
  have hYper : Function.IsPeriodicPt Y.interfaceNext p (f ρ) := by
    show Y.interfaceNext^[p] (f ρ) = f ρ
    rw [← hd_le p le_rfl]
    congr 1
    rw [← hp_eq]
    exact Function.iterate_minimalPeriod
  have hd_all : ∀ k, f (X.interfaceNext^[k] ρ) = Y.interfaceNext^[k] (f ρ) := by
    intro k
    have he : X.interfaceNext^[k % p] ρ = X.interfaceNext^[k] ρ := by
      rw [← hp_eq]
      exact Function.iterate_mod_minimalPeriod_eq
    rw [← hYper.iterate_mod_apply k, ← he]
    exact hd_le _ (Nat.mod_lt _ hp_pos).le
  have hpY : Function.minimalPeriod Y.interfaceNext (f ρ) = p := by
    rw [← hp_eq, eq_comm, Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    show X.interfaceNext^[n] ρ = ρ ↔ Y.interfaceNext^[n] (f ρ) = f ρ
    rw [← hd_all n]
    exact ⟨fun h => by rw [h], fun h => hf.bij.injOn (hdB n) hρB h⟩
  apply event_of_period_bounds hY hnY hYρ
  · rw [hpY]
    exact hp_pos
  · rw [hpY, ← hp_eq]
    exact hpL

private theorem interfaceEvent_local (L : ℕ) :
    ∃ R : ℕ, ∀ (D D' : Type) (X : DartMap D Colour) (Y : DartMap D' Colour),
      X.IsColTri → Y.IsColTri → (X.ball R).IsIsomorphic (Y.ball R) →
      ((X.IsNice ∧ X.whitePerimeter + X.blackPerimeter ≤ (L : ℕ∞)) ↔
        (Y.IsNice ∧ Y.whitePerimeter + Y.blackPerimeter ≤ (L : ℕ∞))) := by
  refine ⟨radius L, fun D D' X Y hX hY hiso => ?_⟩
  obtain ⟨f, hf⟩ := Proofs.HullLocality.locIso_of_isIsomorphic (by simp [radius]) hiso
  constructor
  · exact forward hX hY hf
  · intro hevent
    obtain ⟨ρ', hρ', -⟩ := hevent.1
    have hne : Nonempty D := by
      cases hXr : X.root with
      | none =>
        have h0 := hf.root
        rw [hXr, hρ'] at h0
        simp at h0
      | some ρ => exact ⟨ρ⟩
    let _ : Nonempty D := hne
    obtain ⟨g, hg⟩ := Proofs.HullLocality.locIso_of_isIsomorphic (by simp [radius])
      (hiso.symm (hX.1.isClosed.ball _))
    exact forward hY hX hg hevent

private lemma not_isColouredTriangulation_none (κ : Decoration Colour none) :
    ¬(⟨none, κ⟩ : BallType Colour).IsColouredTriangulation := by
  intro hb
  exact (show IsTriangulationWithBoundary none from hb.1.1).elim

/-- **The bounded-interface event is decided by a ball (CL-L).** -/
theorem interfaceEvent_determined_by_ball (L : ℕ) :
    ∃ (R : ℕ) (S : Set (BallType Colour)),
      (∀ b : BallType Colour, b.IsColouredTriangulation →
        (b.IsNice ∧ b.whitePerimeter + b.blackPerimeter ≤ (L : ℕ∞) ↔ b.truncate R ∈ S)) ∧
        ∀ M : LocalMap Colour, M.IsTriangulationLimit →
          (M.IsNice ∧ M.whitePerimeter + M.blackPerimeter ≤ (L : ℕ∞) ↔ M.ball R ∈ S) := by
  obtain ⟨R, hloc⟩ := interfaceEvent_local L
  let S : Set (BallType Colour) := {B | ∃ b' : BallType Colour, b'.IsColouredTriangulation ∧
    b'.truncate R = B ∧ (b'.IsNice ∧ b'.whitePerimeter + b'.blackPerimeter ≤ (L : ℕ∞))}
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
              have hX : (X.ball R).IsIsoTo
                  (BallType.truncate R (⟨some ⟨n, N⟩, κ⟩ : BallType Colour)) := by
                change (X.ball R).IsIsoTo (X.ball R).classify
                rw [DartMap.classify_eq_of_isIsoTo hc]
                exact hc
              obtain ⟨c', hc'⟩ := Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw N') κ' R
              have hY0 : (Y.ball R).IsIsoTo (Y.ball R).classify := by
                rw [DartMap.classify_eq_of_isIsoTo hc']
                exact hc'
              have hY : (Y.ball R).IsIsoTo
                  (BallType.truncate R (⟨some ⟨n, N⟩, κ⟩ : BallType Colour)) := by
                rw [← hEq]
                exact hY0
              let _ : Nonempty (Fin (2 * n')) := ⟨(chosenRaw N').rootDart⟩
              have hXY : (X.ball R).IsIsomorphic (Y.ball R) :=
                isIsomorphic_of_common_isIsoTo hX hY
              exact (hloc _ _ X Y hb.isColTri hb'.isColTri hXY).mpr hevent'
  · intro M hM
    let X : DartMap ℕ Colour := M.realize
    have hX : X.IsRealization M :=
      Classical.epsilon_spec (Proofs.LocalMapExistsIsRealization.main M)
    have hcol : X.IsColTri := hM.isColTri_of_isRealization hX
    have hball : M.ball R = (X.ball R).classify := hX.ball_classify R |>.symm
    change (M.realize.IsNice ∧ M.realize.whitePerimeter + M.realize.blackPerimeter ≤ (L : ℕ∞)) ↔
      M.ball R ∈ S
    change (X.IsNice ∧ X.whitePerimeter + X.blackPerimeter ≤ (L : ℕ∞)) ↔ M.ball R ∈ S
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

end Proofs.InterfaceLocality

end PercolationLooptrees
