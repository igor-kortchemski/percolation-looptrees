/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import PercolationLooptreesChallenge.ProjectiveLimit
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.MetricSpace.Holder

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open MeasureTheory NNReal WithLp Finset MeasurableSpace Filter

open scoped ENNReal NNReal Topology BoundedContinuousFunction


namespace ProbabilityTheory

section IsPreBrownianReal
variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

/-- If `X` is a pre-Brownian process then there exists a modification of `X` which is measurable
and locally β-Hölder for `0 < β < 1/2` (and thus continuous). See `IsPreBrownianReal.mk`. -/
lemma IsPreBrownianReal.exists_continuous_modification (h : IsPreBrownianReal X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))),
        ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := by sorry -- construction hole

end IsPreBrownianReal

theorem IsPreBrownianReal.mk._proof_1 :
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).AtLeastTwo := by sorry -- construction hole

/-- If `h : IsPreBrownianReal X P`, then `h.mk X` is a continuous modification of `X`. -/
protected noncomputable def IsPreBrownianReal.mk.{u_2} :
  {Ω : Type u_2} →
    {mΩ : MeasurableSpace.{u_2} Ω} →
      {P : @MeasureTheory.Measure.{u_2} Ω mΩ} →
        (X : NNReal → Ω → Real) → @ProbabilityTheory.IsPreBrownianReal.{u_2} Ω mΩ X P → NNReal → Ω → Real :=
  fun {Ω} {mΩ} {P} X h =>
    @Exists.choose.{u_2 + 1} (NNReal → Ω → Real)
      (fun Y =>
        And (∀ (t : NNReal), @Measurable.{u_2, 0} Ω Real mΩ Real.measurableSpace (Y t))
          (And
            (∀ (t : NNReal),
              @Filter.EventuallyEq.{u_2, 0} Ω Real
                (@MeasureTheory.ae.{u_2, u_2} Ω (@MeasureTheory.Measure.{u_2} Ω mΩ)
                  (@MeasureTheory.Measure.instFunLike.{u_2} Ω mΩ)
                  (@MeasureTheory.Measure.instOuterMeasureClass.{u_2} Ω mΩ) P)
                (Y t) (X t))
            (∀ (ω : Ω) (t β : NNReal),
              @LT.lt.{0} NNReal (@Preorder.toLT.{0} NNReal (@PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder))
                  (@OfNat.ofNat.{0} NNReal (nat_lit 0) (@Zero.toOfNat0.{0} NNReal NNReal.instZero)) β →
                @LT.lt.{0} Real Real.instLT (↑β)
                    (⨆ n,
                      @HDiv.hDiv.{0, 0, 0} Real Real Real
                        (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
                          (@Nat.cast.{0} Real Real.instNatCast
                            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n
                              (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
                          (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
                        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                          (@OfNat.ofNat.{0} Real (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                              ProbabilityTheory.IsPreBrownianReal.mk._proof_1))
                          (@Nat.cast.{0} Real Real.instNatCast
                            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n
                              (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) →
                  ∃ U,
                    And
                      (@Membership.mem.{0, 0} (Set.{0} NNReal) (Filter.{0} NNReal) (@Filter.instMembership.{0} NNReal)
                        (@nhds.{0} NNReal NNReal.instTopologicalSpace t) U)
                      (∃ C,
                        @HolderOnWith.{0, 0} NNReal Real
                          (@EMetricSpace.toPseudoEMetricSpace.{0} NNReal
                            (@MetricSpace.toEMetricSpace.{0} NNReal instMetricSpaceNNReal))
                          (@EMetricSpace.toPseudoEMetricSpace.{0} Real
                            (@MetricSpace.toEMetricSpace.{0} Real Real.metricSpace))
                          C β (fun x => Y x ω) U))))
      (@ProbabilityTheory.IsPreBrownianReal.exists_continuous_modification.{u_2} Ω mΩ X P h)



def preBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t

lemma isPreBrownianReal_preBrownian : IsPreBrownianReal preBrownian gaussianLimit := by sorry -- construction hole

noncomputable def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := isPreBrownianReal_preBrownian.mk

section Measure

end Measure

end ProbabilityTheory
