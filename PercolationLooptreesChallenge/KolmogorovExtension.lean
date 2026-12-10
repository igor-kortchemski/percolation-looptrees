/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/
module

public import PercolationLooptreesChallenge.StableLooptree

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

open Set

open scoped ENNReal

namespace MeasureTheory

section
variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}

section InnerRegular

variable [∀ i, TopologicalSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
  [∀ i, SecondCountableTopology (α i)] [∀ i, R1Space (α i)] [∀ I, IsFiniteMeasure (P I)]

end InnerRegular

section CompletelyPseudoMetrizable

variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]

/-- The content `projectiveFamilyContent hP` is σ-subadditive. -/
theorem isSigmaSubadditive_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by sorry -- construction hole
end CompletelyPseudoMetrizable
end
end MeasureTheory

namespace MeasureTheory

theorem projectiveLimit._proof_1.{u_1, u_2} :
  ∀ {ι : Type u_2} {α : ι → Type u_1} [inst : (i : ι) → MeasurableSpace.{u_1} (α i)],
    @LE.le.{max u_1 u_2} (MeasurableSpace.{max u_2 u_1} ((i : ι) → α i))
      (@Preorder.toLE.{max u_1 u_2} (MeasurableSpace.{max u_2 u_1} ((i : ι) → α i))
        (@PartialOrder.toPreorder.{max u_1 u_2} (MeasurableSpace.{max u_2 u_1} ((i : ι) → α i))
          (@MeasurableSpace.instPartialOrder.{max u_1 u_2} ((i : ι) → α i))))
      (@MeasurableSpace.pi.{u_2, u_1} ι α inst)
      (@MeasurableSpace.generateFrom.{max u_2 u_1} ((i : ι) → α i)
        (@MeasureTheory.measurableCylinders.{u_1, u_2} ι α inst)) := by sorry -- construction hole

/-- The projective limit of a projective family of finite measures on products of second-countable
completely pseudo-metrizable spaces (for example Polish spaces).
See `isProjectiveLimit_projectiveLimit`. -/
noncomputable def projectiveLimit.{u_1, u_2} :
  {ι : Type u_1} →
    {α : ι → Type u_2} →
      [inst : (i : ι) → MeasurableSpace.{u_2} (α i)] →
        [inst_1 : (i : ι) → TopologicalSpace.{u_2} (α i)] →
          [∀ (i : ι), @SecondCountableTopology.{u_2} (α i) (inst_1 i)] →
            [∀ (i : ι), @TopologicalSpace.IsCompletelyPseudoMetrizableSpace.{u_2} (α i) (inst_1 i)] →
              [∀ (i : ι), @BorelSpace.{u_2} (α i) (inst_1 i) (inst i)] →
                (P :
                    (J : Finset.{u_1} ι) →
                      @MeasureTheory.Measure.{max u_1 u_2}
                        ((j : ↥J) →
                          α
                            (@Subtype.val.{u_1 + 1} ι
                              (fun x =>
                                @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                                  (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι (@Finset.instSetLike.{u_1} ι)) J
                                  x)
                              j))
                        (@MeasurableSpace.pi.{u_1, u_2} (↥J)
                          (fun j =>
                            α
                              (@Subtype.val.{u_1 + 1} ι
                                (fun x =>
                                  @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                                    (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι (@Finset.instSetLike.{u_1} ι))
                                    J x)
                                j))
                          fun a =>
                          inst
                            (@Subtype.val.{u_1 + 1} ι
                              (fun x =>
                                @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                                  (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι (@Finset.instSetLike.{u_1} ι)) J
                                  x)
                              a))) →
                  [∀ (i : Finset.{u_1} ι),
                        @MeasureTheory.IsFiniteMeasure.{max u_1 u_2}
                          ((j : ↥i) →
                            α
                              (@Subtype.val.{u_1 + 1} ι
                                (fun x =>
                                  @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                                    (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι (@Finset.instSetLike.{u_1} ι))
                                    i x)
                                j))
                          (@MeasurableSpace.pi.{u_1, u_2} (↥i)
                            (fun j =>
                              α
                                (@Subtype.val.{u_1 + 1} ι
                                  (fun x =>
                                    @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                                      (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι
                                        (@Finset.instSetLike.{u_1} ι))
                                      i x)
                                  j))
                            fun a =>
                            inst
                              (@Subtype.val.{u_1 + 1} ι
                                (fun x =>
                                  @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                                    (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι (@Finset.instSetLike.{u_1} ι))
                                    i x)
                                a))
                          (P i)] →
                    @MeasureTheory.IsProjectiveMeasureFamily.{u_1, u_2} ι α inst P →
                      @MeasureTheory.Measure.{max u_1 u_2} ((i : ι) → α i) (@MeasurableSpace.pi.{u_1, u_2} ι α inst) :=
  fun {ι} {α} [inst : (i : ι) → MeasurableSpace.{u_2} (α i)] [inst_1 : (i : ι) → TopologicalSpace.{u_2} (α i)]
      [inst_2 : ∀ (i : ι), @SecondCountableTopology.{u_2} (α i) (inst_1 i)]
      [inst_3 : ∀ (i : ι), @TopologicalSpace.IsCompletelyPseudoMetrizableSpace.{u_2} (α i) (inst_1 i)]
      [inst_4 : ∀ (i : ι), @BorelSpace.{u_2} (α i) (inst_1 i) (inst i)] P
      [inst_5 :
        ∀ (i : Finset.{u_1} ι),
          @MeasureTheory.IsFiniteMeasure.{max u_1 u_2}
            ((j : ↥i) →
              α
                (@Subtype.val.{u_1 + 1} ι
                  (fun x =>
                    @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                      (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι (@Finset.instSetLike.{u_1} ι)) i x)
                  j))
            (@MeasurableSpace.pi.{u_1, u_2} (↥i)
              (fun j =>
                α
                  (@Subtype.val.{u_1 + 1} ι
                    (fun x =>
                      @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                        (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι (@Finset.instSetLike.{u_1} ι)) i x)
                    j))
              fun a =>
              inst
                (@Subtype.val.{u_1 + 1} ι
                  (fun x =>
                    @Membership.mem.{u_1, u_1} ι (Finset.{u_1} ι)
                      (@SetLike.instMembership.{u_1, u_1} (Finset.{u_1} ι) ι (@Finset.instSetLike.{u_1} ι)) i x)
                  a))
            (P i)]
      hP =>
    @MeasureTheory.AddContent.measure.{max u_1 u_2} ((i : ι) → α i)
      (@MeasureTheory.measurableCylinders.{u_2, u_1} ι α inst) (@MeasurableSpace.pi.{u_1, u_2} ι α inst)
      (@MeasureTheory.projectiveFamilyContent.{u_1, u_2} ι α inst P hP)
      (@MeasureTheory.isSetSemiring_measurableCylinders.{u_1, u_2} ι α inst)
      (@MeasureTheory.projectiveLimit._proof_1.{u_2, u_1} ι α inst)
      (@MeasureTheory.isSigmaSubadditive_projectiveFamilyContent.{u_1, u_2} ι α inst P inst_1 inst_2 inst_3 inst_4 inst_5
        hP)


end MeasureTheory
