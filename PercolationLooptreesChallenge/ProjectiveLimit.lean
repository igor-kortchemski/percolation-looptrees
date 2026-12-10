/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import PercolationLooptreesChallenge.KolmogorovExtension
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory NormedSpace Set

open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

end L2

namespace ProbabilityTheory

variable {ι : Type*} {d : ℕ}

def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1

variable [DecidableEq ι]

theorem gaussianProjectiveFamily._proof_1 :
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).AtLeastTwo := by sorry -- construction hole

noncomputable def gaussianProjectiveFamily :
  (I : Finset.{0} NNReal) →
    @MeasureTheory.Measure.{0} (↥I → Real) (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace) :=
  fun I =>
    @MeasureTheory.Measure.map.{0, 0}
      (WithLp.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
            (@AddMonoidWithOne.toNatCast.{0} ENNReal
              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
            ProbabilityTheory.gaussianProjectiveFamily._proof_1))
        (↥I → Real))
      (↥I → Real)
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
            (@AddMonoidWithOne.toNatCast.{0} ENNReal
              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
            PiLp.innerProductSpace._proof_1))
        ((i : ↥I) → (fun x => Real) i) (@MeasurableSpace.pi.{0, 0} (↥I) (fun x => Real) fun a => Real.measurableSpace))
      (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace)
      (@DFunLike.coe.{1, 1, 1}
        (@MeasurableEquiv.{0, 0}
          (WithLp.{0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                ProbabilityTheory.gaussianProjectiveFamily._proof_1))
            (↥I → Real))
          (↥I → Real)
          (@WithLp.measurableSpace.{0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                ProbabilityTheory.gaussianProjectiveFamily._proof_1))
            (↥I → Real) (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace))
          (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace))
        (WithLp.{0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
              (@AddMonoidWithOne.toNatCast.{0} ENNReal
                (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
              ProbabilityTheory.gaussianProjectiveFamily._proof_1))
          (↥I → Real))
        (fun x => ↥I → Real)
        (@EquivLike.toFunLike.{1, 1, 1}
          (@MeasurableEquiv.{0, 0}
            (WithLp.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                  ProbabilityTheory.gaussianProjectiveFamily._proof_1))
              (↥I → Real))
            (↥I → Real)
            (@WithLp.measurableSpace.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                  ProbabilityTheory.gaussianProjectiveFamily._proof_1))
              (↥I → Real) (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace))
            (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace))
          (WithLp.{0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                ProbabilityTheory.gaussianProjectiveFamily._proof_1))
            (↥I → Real))
          (↥I → Real)
          (@MeasurableEquiv.instEquivLike.{0, 0}
            (WithLp.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                  ProbabilityTheory.gaussianProjectiveFamily._proof_1))
              (↥I → Real))
            (↥I → Real)
            (@WithLp.measurableSpace.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                  ProbabilityTheory.gaussianProjectiveFamily._proof_1))
              (↥I → Real) (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace))
            (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace)))
        (@MeasurableEquiv.symm.{0, 0} (↥I → Real)
          (WithLp.{0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                ProbabilityTheory.gaussianProjectiveFamily._proof_1))
            (↥I → Real))
          (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace)
          (@WithLp.measurableSpace.{0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                ProbabilityTheory.gaussianProjectiveFamily._proof_1))
            (↥I → Real) (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace))
          (@MeasurableEquiv.toLp.{0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                ProbabilityTheory.gaussianProjectiveFamily._proof_1))
            (↥I → Real) (@MeasurableSpace.pi.{0, 0} (↥I) (fun a => Real) fun a => Real.measurableSpace))))
      (@ProbabilityTheory.multivariateGaussian.{0} (↥I) (@Finset.Subtype.fintype.{0} NNReal I)
        (fun a b =>
          @Subtype.instDecidableEq.{1} NNReal
            (@Membership.mem.{0, 0} NNReal (Finset.{0} NNReal)
              (@SetLike.instMembership.{0, 0} (Finset.{0} NNReal) NNReal (@Finset.instSetLike.{0} NNReal)) I)
            (fun a b => @LinearOrder.toDecidableEq.{0} NNReal NNReal.instLinearOrder a b) a b)
        (@OfNat.ofNat.{0} (EuclideanSpace.{0, 0} Real ↥I) (nat_lit 0)
          (@Zero.toOfNat0.{0} (EuclideanSpace.{0, 0} Real ↥I)
            (@NegZeroClass.toZero.{0} (EuclideanSpace.{0, 0} Real ↥I)
              (@SubNegZeroMonoid.toNegZeroClass.{0} (EuclideanSpace.{0, 0} Real ↥I)
                (@SubtractionMonoid.toSubNegZeroMonoid.{0} (EuclideanSpace.{0, 0} Real ↥I)
                  (@SubtractionCommMonoid.toSubtractionMonoid.{0} (EuclideanSpace.{0, 0} Real ↥I)
                    (@AddCommGroup.toDivisionAddCommMonoid.{0} (EuclideanSpace.{0, 0} Real ↥I)
                      (@WithLp.instAddCommGroup.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                            (@AddMonoidWithOne.toNatCast.{0} ENNReal
                              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                            PiLp.innerProductSpace._proof_1))
                        ((i : ↥I) → (fun x => Real) i)
                        (@Pi.addCommGroup.{0, 0} (↥I) (fun x => Real) fun i => Real.instAddCommGroup)))))))))
        (ProbabilityTheory.brownianCovMatrix I))

lemma isProjectiveMeasureFamily_gaussianProjectiveFamily :
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := by sorry -- construction hole

theorem gaussianLimit._proof_1 :
  ∀ (i : NNReal),
    @TopologicalSpace.IsCompletelyPseudoMetrizableSpace.{0} Real
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) := by sorry -- construction hole

theorem gaussianLimit._proof_2 :
  ∀ (i : Finset.{0} NNReal),
    @MeasureTheory.IsFiniteMeasure.{0} (↥i → Real)
      (@MeasurableSpace.pi.{0, 0} (↥i) (fun a => Real) fun a => Real.measurableSpace)
      (ProbabilityTheory.gaussianProjectiveFamily i) := by sorry -- construction hole

noncomputable def gaussianLimit :
  @MeasureTheory.Measure.{0} (NNReal → Real)
    (@MeasurableSpace.pi.{0, 0} NNReal (fun a => Real) fun a => Real.measurableSpace) :=
  @MeasureTheory.projectiveLimit.{0, 0} NNReal (fun a => Real) (fun a => Real.measurableSpace)
    (fun i =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (fun i => instSecondCountableTopologyReal) ProbabilityTheory.gaussianLimit._proof_1 (fun i => Real.borelSpace)
    ProbabilityTheory.gaussianProjectiveFamily ProbabilityTheory.gaussianLimit._proof_2
    ProbabilityTheory.isProjectiveMeasureFamily_gaussianProjectiveFamily

end ProbabilityTheory
