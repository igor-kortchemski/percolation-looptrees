module

public import PercolationLooptrees.Proofs.Shared.BallIso
public import PercolationLooptrees.Proofs.Shared.Balls
public import PercolationLooptrees.Proofs.Shared.HullTransport

/-!
# Basic realization and truncation lemmas

Truncation of classified balls agrees with taking a smaller ball.  This gives the coherence needed
for the canonical local map of a well-formed dart map, and the elementary transport API for its
realizations.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees

namespace Proofs.RealizationBasics

open Proofs.SubmapPlanar

variable {D D' α : Type}

/-- Isomorphisms into a larger ball classify every smaller ball correctly. -/
lemma classify_ball_of_isIsomorphic {Z : DartMap D α} {Y : DartMap D' α}
    (hZ : Z.IsWellFormed) (hY : Y.IsWellFormed) {r s : ℕ} (h : r ≤ s)
    (hiso : Z.IsIsomorphic (Y.ball s)) :
    (Z.ball r).classify = (Y.ball r).classify := by
  exact ((hiso.ball hZ.isClosed r).trans
    (DartMap.ball_ball_isIsomorphic hY h)).classify_eq_of_isClosed (hZ.isClosed.ball r)

/-- Truncating the classification of a ball gives the classification of the smaller ball. -/
lemma classify_ball_truncate {Y : DartMap D α} (hY : Y.IsWellFormed)
    (hb : ∀ r, ∃ b, (Y.ball r).IsIsoTo b) {r s : ℕ} (h : r ≤ s) :
    ((Y.ball s).classify).truncate r = (Y.ball r).classify := by
  classical
  obtain ⟨b, hb⟩ := hb s
  rw [DartMap.classify_eq_of_isIsoTo hb]
  rcases b with ⟨shape, κ⟩
  cases shape with
  | none =>
      change (Y.ball s).root = none ∧ (Y.ball s).darts = ∅ at hb
      have hr : (Y.ball r).IsIsoTo default := by
        refine ⟨?_, ?_⟩
        · by_cases hr0 : r = 0
          · simp [DartMap.ball, DartMap.restrict, hr0]
          · have hs0 : s ≠ 0 := by omega
            change (if r = 0 then none else Y.root) = none
            rw [ite_eq_right hr0]
            have hbroot := hb.1
            change (if s = 0 then none else Y.root) = none at hbroot
            simpa only [hs0, ↓reduceIte] using hbroot
        · apply Set.eq_empty_iff_forall_notMem.mpr
          intro d hd
          obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts Y r d).mp hd
          have hd' : d ∈ Y.ballDarts s :=
            (mem_ballDarts Y s d).mpr ⟨hdD, n, by omega, hreach⟩
          have hs : (Y.ball s).darts = ∅ := hb.2
          change d ∈ (Y.ball s).darts at hd'
          rw [hs] at hd'
          exact hd'
      rw [DartMap.classify_eq_of_isIsoTo hr]
      rfl
  | some shape =>
      rcases shape with ⟨m, M⟩
      change (((DartMap.ofRawMap (chosenRaw M) κ).ball r).classify) = (Y.ball r).classify
      exact classify_ball_of_isIsomorphic
        (DartMap.ofRawMap_isWellFormed (chosenRaw M) κ) hY h
        (DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hb)

end Proofs.RealizationBasics

namespace BallType

open Proofs.RealizationBasics

/-- Iterated truncation of a finite ball type is truncation at the smaller radius. -/
theorem truncate_truncate {α : Type} {r s : ℕ} (h : r ≤ s) (b : BallType α) :
    (b.truncate s).truncate r = b.truncate r := by
  classical
  rcases b with ⟨shape, κ⟩
  cases shape with
  | none => rfl
  | some shape =>
      rcases shape with ⟨m, M⟩
      exact classify_ball_truncate
        (DartMap.ofRawMap_isWellFormed (chosenRaw M) κ)
        (Proofs.DartMap.exists_isIsoTo_ball_ofRawMap (chosenRaw M) κ) h

end BallType

namespace Proofs.RealizationBasics

variable {α : Type}

/-- Coherence for balls whose radii differ by an explicit summand. -/
private lemma localMap_ball_truncate_add (M : LocalMap α) (r k : ℕ) :
    (M.ball (r + k)).truncate r = M.ball r := by
  have hself (q : ℕ) : (M.ball q).truncate q = M.ball q := by
    calc
      (M.ball q).truncate q = ((M.ball (q + 1)).truncate q).truncate q := by
        rw [M.coherent q]
      _ = (M.ball (q + 1)).truncate q := BallType.truncate_truncate (Nat.le_refl q) _
      _ = M.ball q := M.coherent q
  induction k with
  | zero => simpa only [Nat.add_zero] using hself r
  | succ k ih =>
      calc
        (M.ball (r + (k + 1))).truncate r =
            ((M.ball (r + (k + 1))).truncate (r + k)).truncate r :=
          (BallType.truncate_truncate (show r ≤ r + k by omega) _).symm
        _ = (M.ball (r + k)).truncate r := by
          exact congrArg (BallType.truncate r)
            (by simpa only [Nat.add_assoc] using M.coherent (r + k))
        _ = M.ball r := ih

end Proofs.RealizationBasics


namespace LocalMap

open Proofs.RealizationBasics

/-- Coherence of a local map holds between any two radii, not only consecutive ones. -/
theorem ball_truncate_of_le {α : Type} (M : LocalMap α) {r s : ℕ} (h : r ≤ s) :
    (M.ball s).truncate r = M.ball r := by
  let k := s - r
  have hs : s = r + k := by omega
  rw [hs]
  exact localMap_ball_truncate_add M r k

end LocalMap

namespace DartMap

open Proofs.RealizationBasics

variable {D D' α : Type}

/-- Every ball of a well-formed dart map with planar finite balls is the corresponding
classified ball. -/
theorem toLocal_ball {X : DartMap D α} (hX : X.IsWellFormed)
    (hb : ∀ r, ∃ b, (X.ball r).IsIsoTo b) (r : ℕ) : X.toLocal.ball r = (X.ball r).classify := by
  classical
  have hc : ∀ r, ((X.ball (r + 1)).classify).truncate r = (X.ball r).classify :=
    fun r => classify_ball_truncate hX hb (Nat.le_succ r)
  unfold DartMap.toLocal
  rw [dite_eq_left hc]

/-- A well-formed dart map with planar finite balls realizes its canonical local map. -/
theorem isRealization_toLocal {X : DartMap D α} (hX : X.IsWellFormed)
    (hb : ∀ r, ∃ b, (X.ball r).IsIsoTo b) : X.IsRealization X.toLocal := by
  refine ⟨hX, fun r => ?_⟩
  rw [toLocal_ball hX hb r]
  obtain ⟨b, hb⟩ := hb r
  rw [classify_eq_of_isIsoTo hb]
  exact hb

/-- A realization classifies each of its balls by the corresponding ball of the local map. -/
theorem IsRealization.ball_classify {X : DartMap D α} {M : LocalMap α}
    (h : X.IsRealization M) (r : ℕ) : (X.ball r).classify = M.ball r := by
  exact classify_eq_of_isIsoTo (h.2 r)

/-- The canonical local map of a realization is the local map it realizes. -/
theorem IsRealization.toLocal_eq {X : DartMap D α} {M : LocalMap α}
    (h : X.IsRealization M) : X.toLocal = M := by
  classical
  have hc : ∀ r, ((X.ball (r + 1)).classify).truncate r = (X.ball r).classify := by
    intro r
    rw [h.ball_classify, h.ball_classify]
    exact M.coherent r
  have hb : (fun r => (X.ball r).classify) = M.ball := funext h.ball_classify
  unfold DartMap.toLocal
  rw [dite_eq_left hc]
  cases M
  congr

/-- Realization is invariant under dart-map isomorphism. -/
theorem IsRealization.of_isIsomorphic {X : DartMap D α} {Y : DartMap D' α} {M : LocalMap α}
    (hX : X.IsRealization M) (h : X.IsIsomorphic Y) (hY : Y.IsWellFormed) :
    Y.IsRealization M := by
  exact ⟨hY, fun r => (h.ball hX.1.isClosed r).isIsoTo (hX.2 r)⟩

/-- Niceness of a well-formed coloured dart map is detected by its ball of radius one. -/
theorem isNice_iff_ball_one {D : Type} {X : DartMap D Colour} (hX : X.IsWellFormed) :
    X.IsNice ↔ (X.ball 1).IsNice := by
  constructor
  · rintro ⟨ρ, hroot, hρ, hwhite, hblack⟩
    have _hedge := hX.edge_mem ρ hρ
    refine ⟨ρ, ?_, ?_, hwhite, hblack⟩
    · simp [DartMap.ball, DartMap.restrict, hroot]
    · exact (Proofs.SubmapPlanar.mem_ballDarts X 1 ρ).mpr ⟨hρ, 0, Nat.zero_lt_one,
        Or.inl ((Proofs.SubmapPlanar.mem_reach_zero X ρ).mpr ⟨hρ, ρ, hroot, 0, rfl⟩)⟩
  · rintro ⟨ρ, hroot, hρ, hwhite, hblack⟩
    refine ⟨ρ, ?_, ?_, hwhite, ?_⟩
    · simpa [DartMap.ball, DartMap.restrict] using hroot
    · exact ((Proofs.SubmapPlanar.mem_ballDarts X 1 ρ).mp hρ).1
    · change (X.ball 1).deco ((X.ball 1).edge ρ) = Colour.black at hblack
      exact hblack

/-- A realization is nice exactly when its ball of radius one is nice. -/
theorem IsRealization.isNice_iff {D : Type} {X : DartMap D Colour} {M : LocalMap Colour}
    (h : X.IsRealization M) : X.IsNice ↔ (M.ball 1).IsNice := by
  rw [isNice_iff_ball_one h.1]
  let b := M.ball 1
  have hb : (X.ball 1).IsIsoTo b := h.2 1
  change (X.ball 1).IsNice ↔ b.IsNice
  rcases b with ⟨shape, κ⟩
  cases shape with
  | none =>
      change (X.ball 1).root = none ∧ (X.ball 1).darts = ∅ at hb
      change (X.ball 1).IsNice ↔ False
      simp only [iff_false]
      rintro ⟨ρ, -, hρ, -, -⟩
      rw [hb.2] at hρ
      exact hρ
  | some shape =>
      rcases shape with ⟨m, N⟩
      change (X.ball 1).IsNice ↔ (DartMap.ofRawMap (chosenRaw N) κ).IsNice
      exact (DartMap.ofRawMap_isIsomorphic_of_isIsoToRaw hb).isNice_iff
        (DartMap.ofRawMap_isWellFormed (chosenRaw N) κ) |>.symm

end DartMap

end PercolationLooptrees
