module

public import PercolationLooptrees.Defs.UIPT
public import PercolationLooptrees.Proofs.Shared.Colouring

/-!
# Helpers for `PercolationLooptrees.percolate_truncate`

The colour law of the truncations of a percolated law of finite maps. The measure
`percolate a P` is a sum of atoms on the discrete type `BallType Colour`; regroup them by shape
(`BallType Colour ≃ Σ T, Decoration Colour T`). For a fixed shape `T`, the colourings of `T` whose
truncation is `B` have total weight `colourWeight a B` if `[T]_r` is the shape of `B` and `0`
otherwise (`sum_colourWeight_truncate`). The remaining sum of the atoms `P {T}` over the
shapes with `[T]_r = forget B` is `P {T | [T]_r = forget B}`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees.Proofs.PercolateTruncate

/-- The colour law of the balls of percolated finite maps: given the ball, its
vertex colours are i.i.d. -/
theorem percolate_truncate_aux {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (P : Measure ExposureBoundaryMap) (r : ℕ) (B : BallType Colour) :
    percolate a P {b | b.truncate r = B} =
      P {T | (ballOf T).truncate r = B.forget} * colourWeight a B := by
  classical
  -- `percolate a P` as a sum of atoms
  have h1 : percolate a P {b | b.truncate r = B} =
      ∑' b : BallType Colour, if b.truncate r = B then P {b.shape} * colourWeight a b else 0 := by
    rw [percolate, Measure.sum_apply _ (by exact MeasurableSpace.measurableSet_top)]
    refine tsum_congr fun b => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ (by exact MeasurableSpace.measurableSet_top),
      smul_eq_mul]
    by_cases hb : b.truncate r = B
    · rw [ite_eq_left hb,
        Set.indicator_of_mem (show b ∈ {b : BallType Colour | b.truncate r = B} from hb),
        Pi.one_apply, mul_one]
    · rw [ite_eq_right hb,
        Set.indicator_of_notMem (show b ∉ {b : BallType Colour | b.truncate r = B} from hb),
        mul_zero]
  -- `P` as a sum of atoms
  have hP : P {T | (ballOf T).truncate r = B.forget} =
      ∑' T : ExposureBoundaryMap, if (ballOf T).truncate r = B.forget then P {T} else 0 := by
    conv_lhs => rw [← Measure.sum_smul_dirac P]
    rw [Measure.sum_apply _ (by exact MeasurableSpace.measurableSet_top)]
    refine tsum_congr fun T => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ (by exact MeasurableSpace.measurableSet_top),
      smul_eq_mul]
    by_cases hT : (ballOf T).truncate r = B.forget
    · rw [ite_eq_left hT, Set.indicator_of_mem
        (show T ∈ {T : ExposureBoundaryMap | (ballOf T).truncate r = B.forget} from hT),
        Pi.one_apply, mul_one]
    · rw [ite_eq_right hT, Set.indicator_of_notMem
        (show T ∉ {T : ExposureBoundaryMap | (ballOf T).truncate r = B.forget} from hT),
        mul_zero]
  -- the colourings of a fixed shape (PC-1)
  have h2 : ∀ T : ExposureBoundaryMap, ∑' κ : Decoration Colour T,
      (if (⟨T, κ⟩ : BallType Colour).truncate r = B then P {T} * colourWeight a ⟨T, κ⟩ else 0) =
      (if (ballOf T).truncate r = B.forget then P {T} else 0) * colourWeight a B := by
    intro T
    calc ∑' κ : Decoration Colour T,
          (if (⟨T, κ⟩ : BallType Colour).truncate r = B then P {T} * colourWeight a ⟨T, κ⟩
            else 0)
        = ∑' κ : Decoration Colour T, P {T} *
          (if (⟨T, κ⟩ : BallType Colour).truncate r = B then colourWeight a ⟨T, κ⟩ else 0) := by
          refine tsum_congr fun κ => ?_
          by_cases h : (⟨T, κ⟩ : BallType Colour).truncate r = B
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      _ = P {T} * ∑' κ : Decoration Colour T,
          (if (⟨T, κ⟩ : BallType Colour).truncate r = B then colourWeight a ⟨T, κ⟩ else 0) :=
          ENNReal.tsum_mul_left
      _ = P {T} * (if (ballOf T).truncate r = B.forget then colourWeight a B else 0) := by
          rw [sum_colourWeight_truncate ha0 ha1 T r B]
      _ = (if (ballOf T).truncate r = B.forget then P {T} else 0) * colourWeight a B := by
          by_cases h : (ballOf T).truncate r = B.forget
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]
  -- regroup the atoms by shape
  let e : (Σ T : ExposureBoundaryMap, Decoration Colour T) ≃ BallType Colour :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun b => ⟨b.shape, b.deco⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [h1, ← e.tsum_eq, ENNReal.tsum_sigma']
  refine (tsum_congr fun T => h2 T).trans ?_
  rw [ENNReal.tsum_mul_right, hP]

end PercolationLooptrees.Proofs.PercolateTruncate
