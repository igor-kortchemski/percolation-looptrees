module

public import PercolationLooptrees.Proofs.Shared.Balls
public import PercolationLooptrees.Proofs.Shared.Measurability
public import PercolationLooptrees.Proofs.IsBernoulliPercolationUnique

/-!
# Colour flip of a percolation

Flipping white and black commutes with balls, truncation and realization. It sends Bernoulli site
percolation of parameter `a` to Bernoulli site percolation of parameter `1 - a`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory

namespace PercolationLooptrees

/-- Exchange white and black. -/
def Colour.swap : Colour → Colour
  | .white => .black
  | .black => .white

private theorem Colour.swap_swap (c : Colour) : c.swap.swap = c := by
  cases c <;> rfl

private theorem Colour.swap_injective : Function.Injective Colour.swap := by
  intro c d h
  have h' := congrArg Colour.swap h
  simpa only [Colour.swap_swap] using h'

private theorem Colour.swap_eq_iff (c d : Colour) : c.swap = d ↔ c = d.swap := by
  constructor
  · intro h
    have h' := congrArg Colour.swap h
    simpa only [Colour.swap_swap] using h'
  · intro h
    rw [h, Colour.swap_swap]

namespace DartMap

variable {D : Type}

@[simp] theorem flip_deco (X : DartMap D Colour) (d : D) : X.flip.deco d = (X.deco d).swap := rfl

end DartMap

namespace BallType

/-- Exchange white and black in a coloured ball type. -/
def flip : BallType Colour → BallType Colour
  | ⟨none, u⟩ => ⟨none, u⟩
  | ⟨some M, κ⟩ => ⟨some M, fun i => (κ i).swap⟩

@[simp] theorem flip_flip (b : BallType Colour) : b.flip.flip = b := by
  rcases b with ⟨T, κ⟩
  cases T with
  | none => rfl
  | some M =>
      simp only [flip]
      congr
      funext i
      exact Colour.swap_swap (κ i)

@[simp] theorem forget_flip (b : BallType Colour) : b.flip.forget = b.forget := by
  rcases b with ⟨T, κ⟩
  cases T <;> rfl

end BallType

namespace DartMap

variable {D : Type}

private theorem flip_reach (X : DartMap D Colour) (n : ℕ) : X.flip.reach n = X.reach n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [DartMap.reach]
      rw [ih]
      simp only [DartMap.flip, DartMap.SameVertex]

private theorem flip_ballDarts (X : DartMap D Colour) (r : ℕ) :
    X.flip.ballDarts r = X.ballDarts r := by
  unfold DartMap.ballDarts
  simp_rw [flip_reach X]
  simp only [DartMap.flip]

@[simp] theorem flip_ball (X : DartMap D Colour) (r : ℕ) : X.flip.ball r = (X.ball r).flip := by
  unfold DartMap.ball DartMap.restrict
  rw [flip_ballDarts]
  simp only [DartMap.flip]

theorem isIsoTo_flip_iff {X : DartMap D Colour} {b : BallType Colour} :
    X.flip.IsIsoTo b.flip ↔ X.IsIsoTo b := by
  rcases b with ⟨T, κ⟩
  cases T with
  | none => rfl
  | some M =>
      constructor <;> rintro ⟨g, hg, hrange, hroot, hcomm⟩
      · refine ⟨g, hg, hrange, hroot, fun i => ⟨(hcomm i).1, (hcomm i).2.1, ?_⟩⟩
        exact Colour.swap_injective (hcomm i).2.2
      · refine ⟨g, hg, hrange, hroot, fun i => ⟨(hcomm i).1, (hcomm i).2.1, ?_⟩⟩
        exact congrArg Colour.swap (hcomm i).2.2

theorem classify_flip (X : DartMap D Colour) : X.flip.classify = X.classify.flip := by
  classical
  by_cases h : ∃ b, X.IsIsoTo b
  · obtain ⟨b, hb⟩ := h
    rw [DartMap.classify_eq_of_isIsoTo hb,
      DartMap.classify_eq_of_isIsoTo (isIsoTo_flip_iff.mpr hb)]
  · have hf : ¬∃ b, X.flip.IsIsoTo b := by
      rintro ⟨b, hb⟩
      apply h
      refine ⟨b.flip, isIsoTo_flip_iff.mp ?_⟩
      simpa only [BallType.flip_flip] using hb
    unfold DartMap.classify
    rw [dite_eq_right h, dite_eq_right hf]
    rfl

end DartMap

namespace BallType

@[simp] theorem truncate_flip (r : ℕ) (b : BallType Colour) :
    b.flip.truncate r = (b.truncate r).flip := by
  rcases b with ⟨T, κ⟩
  cases T with
  | none => rfl
  | some T =>
      rcases T with ⟨m, M⟩
      change ((DartMap.ofRawMap (chosenRaw M) (fun i => (κ i).swap)).ball r).classify =
        (((DartMap.ofRawMap (chosenRaw M) κ).ball r).classify).flip
      have hRaw : DartMap.ofRawMap (chosenRaw M) (fun i => (κ i).swap) =
          (DartMap.ofRawMap (chosenRaw M) κ).flip := rfl
      rw [hRaw, DartMap.flip_ball, DartMap.classify_flip]

end BallType

private theorem isVertexColouring_flip {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → Colour) :
    (DartMap.ofRawMap R (fun i => (κ i).swap)).IsVertexColouring ↔
      (DartMap.ofRawMap R κ).IsVertexColouring := by
  constructor
  · intro h d hd
    exact Colour.swap_injective (h d hd)
  · intro h d hd
    exact congrArg Colour.swap (h d hd)

private theorem vertexCountOfColour_flip {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → Colour) (c : Colour) :
    vertexCountOfColour R (fun i => (κ i).swap) c = vertexCountOfColour R κ c.swap := by
  unfold vertexCountOfColour
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro d
  exact and_congr (Colour.swap_eq_iff (κ d) c) Iff.rfl

@[simp] theorem colourWeight_flip (a : ℝ) (b : BallType Colour) :
    colourWeight a b.flip = colourWeight (1 - a) b := by
  rcases b with ⟨T, κ⟩
  cases T with
  | none => rfl
  | some T =>
      rcases T with ⟨m, M⟩
      change Fin (2 * m) → Colour at κ
      simp only [BallType.flip, colourWeight]
      by_cases h : (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring
      · have hf := (isVertexColouring_flip (chosenRaw M) κ).mpr h
        have hw := vertexCountOfColour_flip (chosenRaw M) κ Colour.white
        have hb := vertexCountOfColour_flip (chosenRaw M) κ Colour.black
        rw [ite_eq_left hf, ite_eq_left h, hw, hb]
        simp only [Colour.swap]
        rw [sub_sub_cancel, mul_comm]
      · have hf : ¬(DartMap.ofRawMap (chosenRaw M) (fun i => (κ i).swap)).IsVertexColouring :=
          fun hf => h ((isVertexColouring_flip (chosenRaw M) κ).mp hf)
        rw [ite_eq_right hf, ite_eq_right h]

namespace LocalMap

/-- Exchange white and black in every ball of a coloured local map. -/
def flip (M : LocalMap Colour) : LocalMap Colour :=
  ⟨fun r => (M.ball r).flip, fun r => by
    rw [BallType.truncate_flip, M.coherent]⟩

@[simp] theorem flip_flip (M : LocalMap Colour) : M.flip.flip = M := by
  cases M with
  | mk balls coh => simp only [LocalMap.flip, BallType.flip_flip]

theorem measurable_flip : Measurable LocalMap.flip := by
  apply Proofs.Measurability.measurable_localMap
  intro r
  have hball : Measurable fun M : LocalMap Colour => M.ball r :=
    (measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)
  exact (Measurable.of_discrete (f := BallType.flip)).comp hball

end LocalMap

namespace IsBernoulliPercolation

theorem map_flip {a : ℝ} {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hν : IsBernoulliPercolation a μ ν) :
    IsBernoulliPercolation (1 - a) μ (ν.map LocalMap.flip) := by
  intro r b
  have hmeas : MeasurableSet {M : LocalMap Colour | M.ball r = b} :=
    ((measurable_pi_apply r).comp (Measurable.of_comap_le le_rfl)) measurableSet_eq
  rw [Measure.map_apply LocalMap.measurable_flip hmeas]
  have hpre : LocalMap.flip ⁻¹' {M : LocalMap Colour | M.ball r = b} =
      {M : LocalMap Colour | M.ball r = b.flip} := by
    ext M
    change (M.ball r).flip = b ↔ M.ball r = b.flip
    constructor
    · intro h
      rw [← h, BallType.flip_flip]
    · intro h
      rw [h, BallType.flip_flip]
  rw [hpre, hν r b.flip, BallType.forget_flip, colourWeight_flip]

theorem map_flip_eq {a : ℝ} {μ : Measure (LocalMap Unit)} [IsFiniteMeasure μ]
    {ν ν' : Measure (LocalMap Colour)} (hν : IsBernoulliPercolation a μ ν)
    (hν' : IsBernoulliPercolation (1 - a) μ ν') : ν.map LocalMap.flip = ν' :=
  IsBernoulliPercolation.unique_aux hν.map_flip hν'

end IsBernoulliPercolation

namespace DartMap

theorem IsRealization.flip {D : Type} {X : DartMap D Colour} {M : LocalMap Colour}
    (h : X.IsRealization M) : X.flip.IsRealization M.flip := by
  refine ⟨h.1.flip, fun r => ?_⟩
  change (X.flip.ball r).IsIsoTo (M.ball r).flip
  rw [DartMap.flip_ball, DartMap.isIsoTo_flip_iff]
  exact h.2 r

end DartMap

end PercolationLooptrees
