/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.StableLooptree
public meta import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section
set_option backward.privateInPublic.warn false
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace SimpleGraph


theorem Connected.metricSpace._proof_1.{u_1} :
  ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V} (u : V),
    @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u u))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) := by sorry -- construction hole

theorem Connected.metricSpace._proof_2.{u_1} :
  ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V} (u v : V),
    @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
      (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G v u)) := by sorry -- construction hole

theorem Connected.metricSpace._proof_3.{u_1} :
  ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V},
    @SimpleGraph.Connected.{u_1} V G →
      ∀ (u v w : V),
        @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u w))
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
            (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
            (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G v w))) := by sorry -- construction hole

theorem Connected.metricSpace._proof_4.{u_1} :
  ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V} (hG : @SimpleGraph.Connected.{u_1} V G) (x y : V),
    @Eq.{1} ENNReal
      (↑(NNReal.mk ((fun u v => @Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v)) x y)
          (@dist_nonneg'.{u_1 + 1} V x y
            (fun u v => @Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
            (fun u => @SimpleGraph.Connected.metricSpace._proof_1.{u_1} V G u)
            (fun u v => @SimpleGraph.Connected.metricSpace._proof_2.{u_1} V G u v) fun u v w =>
            @SimpleGraph.Connected.metricSpace._proof_3.{u_1} V G hG u v w)))
      (ENNReal.ofReal (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G x y))) := by sorry -- construction hole

theorem Connected.metricSpace._proof_5.{u_1} :
  ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V} (hG : @SimpleGraph.Connected.{u_1} V G),
    @Eq.{u_1 + 1} (Filter.{u_1} (Prod.{u_1, u_1} V V))
      (@uniformity.{u_1} V
        (@UniformSpace.ofDist.{u_1} V (fun u v => @Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
          (fun u => @SimpleGraph.Connected.metricSpace._proof_1.{u_1} V G u)
          (fun u v => @SimpleGraph.Connected.metricSpace._proof_2.{u_1} V G u v) fun u v w =>
          @SimpleGraph.Connected.metricSpace._proof_3.{u_1} V G hG u v w))
      (⨅ ε,
        ⨅ (_ : @GT.gt.{0} Real Real.instLT ε (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
          @Filter.principal.{u_1} (Prod.{u_1, u_1} V V)
            (@Set.ofPred.{u_1} (Prod.{u_1, u_1} V V) fun p =>
              @LT.lt.{0} Real Real.instLT
                (@Nat.cast.{0} Real Real.instNatCast
                  (@SimpleGraph.dist.{u_1} V G (@Prod.fst.{u_1, u_1} V V p) (@Prod.snd.{u_1, u_1} V V p)))
                ε)) := by sorry -- construction hole

theorem Connected.metricSpace._proof_6.{u_1} :
  ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V} (hG : @SimpleGraph.Connected.{u_1} V G),
    @Eq.{u_1 + 1} (Set.{u_1} (Set.{u_1} V))
      (@Filter.sets.{u_1} V
        (@Bornology.cobounded.{u_1} V
          (@Bornology.ofDist.{u_1} V (fun u v => @Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
            (fun u v => @SimpleGraph.Connected.metricSpace._proof_2.{u_1} V G u v) fun u v w =>
            @SimpleGraph.Connected.metricSpace._proof_3.{u_1} V G hG u v w)))
      (@Set.ofPred.{u_1} (Set.{u_1} V) fun s =>
        ∃ C,
          ∀ (x : V),
            @Membership.mem.{u_1, u_1} V (Set.{u_1} V) (@Set.instMembership.{u_1} V)
                (@Compl.compl.{u_1} (Set.{u_1} V) (@Set.instCompl.{u_1} V) s) x →
              ∀ (y : V),
                @Membership.mem.{u_1, u_1} V (Set.{u_1} V) (@Set.instMembership.{u_1} V)
                    (@Compl.compl.{u_1} (Set.{u_1} V) (@Set.instCompl.{u_1} V) s) y →
                  @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G x y)) C) := by sorry -- construction hole

theorem Connected.metricSpace._proof_8.{u_1} :
  ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V},
    @SimpleGraph.Connected.{u_1} V G →
      ∀ (x y : V),
        @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G x y)) := by sorry -- construction hole

theorem Connected.metricSpace._proof_9.{u_1} :
  ∀ {V : Type u_1} {G : SimpleGraph.{u_1} V},
    @SimpleGraph.Connected.{u_1} V G →
      ∀ {u v : V},
        @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
          @Eq.{u_1 + 1} V u v := by sorry -- construction hole

/-- The path metric of a connected simple graph: the real cast of `SimpleGraph.dist`. -/
@[instance_reducible] noncomputable def Connected.metricSpace.{u_1} :
  {V : Type u_1} → {G : SimpleGraph.{u_1} V} → @SimpleGraph.Connected.{u_1} V G → MetricSpace.{u_1} V :=
  fun {V} {G} hG =>
    @MetricSpace.mk.{u_1} V
      (@PseudoMetricSpace.mk.{u_1} V
        (@Dist.mk.{u_1} V fun u v => @Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
        (fun u => @SimpleGraph.Connected.metricSpace._proof_1.{u_1} V G u)
        (fun u v => @SimpleGraph.Connected.metricSpace._proof_2.{u_1} V G u v)
        (fun u v w => @SimpleGraph.Connected.metricSpace._proof_3.{u_1} V G hG u v w)
        (fun x y =>
          ↑(NNReal.mk ((fun u v => @Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v)) x y)
              (@SimpleGraph.Connected.metricSpace._proof_8.{u_1} V G hG x y)))
        (@SimpleGraph.Connected.metricSpace._proof_4.{u_1} V G hG)
        (@UniformSpace.ofDist.{u_1} V (fun u v => @Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
          (fun u => @SimpleGraph.Connected.metricSpace._proof_1.{u_1} V G u)
          (fun u v => @SimpleGraph.Connected.metricSpace._proof_2.{u_1} V G u v) fun u v w =>
          @SimpleGraph.Connected.metricSpace._proof_3.{u_1} V G hG u v w)
        (@SimpleGraph.Connected.metricSpace._proof_5.{u_1} V G hG)
        (@Bornology.ofDist.{u_1} V (fun u v => @Nat.cast.{0} Real Real.instNatCast (@SimpleGraph.dist.{u_1} V G u v))
          (fun u v => @SimpleGraph.Connected.metricSpace._proof_2.{u_1} V G u v) fun u v w =>
          @SimpleGraph.Connected.metricSpace._proof_3.{u_1} V G hG u v w)
        (@SimpleGraph.Connected.metricSpace._proof_6.{u_1} V G hG))
      (@SimpleGraph.Connected.metricSpace._proof_9.{u_1} V G hG)

end SimpleGraph
