module

public import PercolationLooptrees.Defs.UIPT
public import PercolationLooptrees.Proofs.Shared.Colouring
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

-- Coordinator allowance for this file: proof-only access to the numerical `none` equations.
import BGW.RandomMaps.ScoopBoltzmannTriangulation

/-!
# Colour sums over possible finite hulls

The boundary condition in `BallType.IsHullShaped` fixes exactly the exterior vertex cycles.  The
sum over the remaining cycles is one, so the total colour weight is the colour probability raised
to the number of exterior vertices.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps BGW.Looptrees Equiv Equiv.Perm
open scoped BGW.RandomMaps.ExposureDiscrete ENNReal

namespace PercolationLooptrees

/-- Colour weight of a possible hull of colour `c`: the vertex map `†` stands for the origin, of
colour `c`. -/
def hullColourWeight (a : ℝ) (c : Colour) (b : BallType Colour) : ℝ≥0∞ :=
  if b.shape = none then ENNReal.ofReal (if c = .white then a else 1 - a) else colourWeight a b

namespace Proofs.HullColour

open Colouring

local instance colourFintypeLocal : Fintype Colour := colourFintype

theorem orbit_eq_orbit_iff {D : Type*} {f : Perm D} {x y : D} :
    orbit f x = orbit f y ↔ f.SameCycle x y := by
  rw [orbit_eq_mk, orbit_eq_mk, Quotient.eq]
  exact Iff.rfl

/-- The vertex map has perimeter zero. -/
private theorem perimeter_none : ExposureBoundaryMap.perimeter none = 0 := rfl

/-- The vertex map has one exposed vertex. -/
private theorem exposedVertexCount_none : ExposureBoundaryMap.exposedVertexCount none = 1 := by
  change Nat.card (WhiteVertex PlaneTree.leaf) = 1
  have hsum := ScoopBoltzmannTriangulationAux.natCard_white_add_black PlaneTree.leaf
  have hpos : 0 < Nat.card (WhiteVertex PlaneTree.leaf) := by
    let w : WhiteVertex PlaneTree.leaf := ⟨⟨[], ⟨PlaneTree.leaf, rfl⟩⟩, ⟨0, rfl⟩⟩
    let _ : Nonempty (WhiteVertex PlaneTree.leaf) := ⟨w⟩
    let _ : Finite (WhiteVertex PlaneTree.leaf) :=
      Finite.of_injective (fun w : WhiteVertex PlaneTree.leaf => w.1) Subtype.val_injective
    exact Nat.card_pos
  rw [PlaneTree.size_leaf] at hsum
  omega

/-- The vertex map has one vertex. -/
private theorem totalVertexCount_none : ExposureBoundaryMap.totalVertexCount none = 1 := rfl

/-- A hull-shaped ball has the perimeter prescribed by its colour-sum index. -/
theorem perimeter_shape {c : Colour} {n : ℕ} {b : BallType Colour}
    (hb : b.IsHullShaped c n) : b.shape.perimeter = n := by
  rcases hb with hb | hb
  · rw [hb.1, hb.2, perimeter_none]
  · exact hb.2.1

/-- Equality with a fixed hull shape determines the hull-shaped perimeter index. -/
theorem perimeter_eq_of_shape {c : Colour} {n : ℕ} {b : BallType Colour}
    (hb : b.IsHullShaped c n) {h : ExposureBoundaryMap} (hshape : b.shape = h) :
    n = h.perimeter := by
  rw [← perimeter_shape hb, hshape]

/-- A non-singleton possible hull has strictly positive perimeter. -/
theorem perimeter_pos_of_some {m : ℕ} {M : BoundaryMap m} :
    0 < ExposureBoundaryMap.perimeter (some ⟨m, M⟩ : ExposureBoundaryMap) := by
  obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective M
  rw [ExposureBoundaryMap.perimeter_some, ← hR, BoundaryMap.perimeter_ofRaw]
  exact R.perimeter_pos

/-- The ball-type sigma presentation used for regrouping by shape. -/
def ballTypeSigmaEquiv : BallType Colour ≃ Σ T : ExposureBoundaryMap, Decoration Colour T where
  toFun b := ⟨b.shape, b.deco⟩
  invFun b := ⟨b.1, b.2⟩
  left_inv b := by cases b; rfl
  right_inv b := by cases b; rfl

/-- Regroup a sum over coloured ball types first by shape and then by decoration. -/
theorem tsum_ballType (F : BallType Colour → ℝ≥0∞) :
    ∑' b, F b = ∑' T : ExposureBoundaryMap, ∑' κ : Decoration Colour T, F ⟨T, κ⟩ := by
  exact (ballTypeSigmaEquiv.tsum_eq (fun b => F ⟨b.1, b.2⟩)).trans
    (ENNReal.tsum_sigma' (fun b => F ⟨b.1, b.2⟩))

section Exterior

variable {m : ℕ} (R : RawBoundaryMap m)

/-- A chosen external dart representing an exterior vertex. -/
def exteriorDart (v : R.ExteriorVertex) : Fin (2 * m) := v.2.choose

theorem isExternal_exteriorDart (v : R.ExteriorVertex) : R.IsExternal (exteriorDart R v) :=
  v.2.choose_spec.1

theorem orbit_exteriorDart (v : R.ExteriorVertex) :
    orbit R.rotation.vertex (exteriorDart R v) = v.1 :=
  v.2.choose_spec.2

/-- The exterior vertex represented by an external dart. -/
def exteriorVertexOfDart (d : R.ExternalDart) : R.ExteriorVertex :=
  ⟨orbit R.rotation.vertex d.1, ⟨d.1, d.2, rfl⟩⟩

/-- The least dart in the vertex cycle of an exterior vertex. -/
def exteriorMin (v : R.ExteriorVertex) : Colouring.cycleMins R.rotation.vertex :=
  Colouring.cycleMinSub R.rotation.vertex (exteriorDart R v)

theorem exteriorMin_injective : Function.Injective (exteriorMin R) := by
  intro v w hvw
  apply Subtype.ext
  have hcycle : R.rotation.vertex.SameCycle (exteriorDart R v) (exteriorDart R w) :=
    (Colouring.cycleMinSub_eq_iff _ _ _).mp hvw
  exact (orbit_exteriorDart R v).symm.trans
    (((orbit_eq_orbit_iff).mpr hcycle).trans (orbit_exteriorDart R w))

theorem exteriorMin_sameCycle (d : R.ExternalDart) :
    R.rotation.vertex.SameCycle (exteriorDart R (exteriorVertexOfDart R d)) d.1 := by
  apply (orbit_eq_orbit_iff).mp
  exact orbit_exteriorDart R (exteriorVertexOfDart R d)

/-- Boundary colours are colours on all exterior vertex representatives. -/
theorem boundary_colour_iff {κ : Fin (2 * m) → Colour}
    (hκ : Colouring.IsCycleConst R.rotation.vertex κ) (c : Colour) :
    (DartMap.ofRawMap R κ).BoundaryHasColour c ↔ ∀ v : R.ExteriorVertex, κ (exteriorDart R v) = c := by
  have hext : (DartMap.ofRawMap R κ).BoundaryHasColour c ↔
      ∀ d : R.ExternalDart, κ d.1 = c := by
    constructor
    · intro hb d
      obtain ⟨k, hk⟩ := d.2.exists_nat_pow_eq
      have h := hb R.rootDart rfl k
      change κ (R.rotation.facePerm^[k] (R.rotation.edge R.rootDart)) = c at h
      rw [← hk]
      exact h
    · intro hb ρ hρ k
      have hρ' : ρ = R.rootDart := Option.some.inj hρ.symm
      subst ρ
      exact hb ⟨R.rotation.facePerm^[k] (R.rotation.edge R.rootDart),
        ((SameCycle.refl _ _).pow_left).symm⟩
  rw [hext]
  constructor
  · intro h v
    exact h ⟨exteriorDart R v, isExternal_exteriorDart R v⟩
  · intro h d
    have hd := h (exteriorVertexOfDart R d)
    exact (hκ.eq_of_sameCycle (exteriorMin_sameCycle R d)).symm.trans hd

end Exterior

section FiniteSum

open scoped Classical

/-- The total weight of vertex colourings whose exterior vertices have a prescribed colour. -/
theorem sum_boundary_colourWeight {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (c : Colour) {m : ℕ} (M : BoundaryMap m) :
    ∑ κ : Fin (2 * m) → Colour,
      (if (DartMap.ofRawMap (chosenRaw M) κ).BoundaryHasColour c then
        colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) =
      colourProb a c ^ Nat.card (chosenRaw M).ExteriorVertex := by
  let R := chosenRaw M
  let _ : Fintype R.ExteriorVertex := Fintype.ofFinite _
  let _ : LinearOrder R.ExteriorVertex := linearOrderOfSTO WellOrderingRel
  let fixed : R.ExteriorVertex → Colour := fun _ => c
  have hmin : Function.Injective (exteriorMin R) := exteriorMin_injective R
  have hΨ : ∀ v w : R.ExteriorVertex,
      exteriorMin R v = exteriorMin R w ↔ (1 : Perm R.ExteriorVertex).SameCycle v w := by
    intro v w
    rw [sameCycle_one]
    exact hmin.eq_iff
  have hsum := sum_constrained (1 : Perm R.ExteriorVertex) (exteriorMin R) hΨ
    (colourProb a) (colourProb_add ha0 ha1) fixed
  have hcycle : Colouring.IsCycleConst (1 : Perm R.ExteriorVertex) fixed := by
    intro v
    rfl
  have hmins : Colouring.cycleMins (1 : Perm R.ExteriorVertex) = Finset.univ := by
    ext v
    simp only [Colouring.mem_cycleMins, Finset.mem_univ, iff_true]
    intro k
    simp
  rw [ite_eq_left hcycle, hmins] at hsum
  have hprod : (∏ x, colourProb a (fixed x)) =
      colourProb a c ^ Nat.card R.ExteriorVertex := by
    simp [fixed, Nat.card_eq_fintype_card]
  rw [hprod] at hsum
  calc
    ∑ κ : Fin (2 * m) → Colour,
        (if (DartMap.ofRawMap R κ).BoundaryHasColour c then
          colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) =
      ∑ κ : Fin (2 * m) → Colour,
        (if Colouring.IsCycleConst R.rotation.vertex κ then
          (if (DartMap.ofRawMap R κ).BoundaryHasColour c then
            ∏ d ∈ Colouring.cycleMins R.rotation.vertex, colourProb a (κ d) else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro κ _
        rw [colourWeight_some]
        split_ifs <;> rfl
    _ = ∑ f : Colouring.cycleMins R.rotation.vertex → Colour,
        (if (DartMap.ofRawMap R (fun d => f (Colouring.cycleMinSub R.rotation.vertex d))).BoundaryHasColour c then
          ∏ d ∈ Colouring.cycleMins R.rotation.vertex,
            colourProb a (f (Colouring.cycleMinSub R.rotation.vertex d)) else 0) := by
        exact sum_isCycleConst_eq R.rotation.vertex (fun κ =>
          if (DartMap.ofRawMap R κ).BoundaryHasColour c then
            ∏ d ∈ Colouring.cycleMins R.rotation.vertex, colourProb a (κ d) else 0)
    _ = ∑ f : Colouring.cycleMins R.rotation.vertex → Colour,
        (if ∀ v, f (exteriorMin R v) = fixed v then
          ∏ d ∈ Colouring.cycleMins R.rotation.vertex,
            colourProb a (f (Colouring.cycleMinSub R.rotation.vertex d)) else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        have hconst : Colouring.IsCycleConst R.rotation.vertex
            (fun d => f (Colouring.cycleMinSub R.rotation.vertex d)) :=
          isCycleConst_comp_cycleMinSub _ _
        rw [boundary_colour_iff R hconst]
        exact Colouring.ite_inst_congr _ _ _ _
    _ = ∑ f : Colouring.cycleMins R.rotation.vertex → Colour,
        (if ∀ v, f (exteriorMin R v) = fixed v then ∏ x, colourProb a (f x) else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        congr 1
        calc
          (∏ d ∈ Colouring.cycleMins R.rotation.vertex,
              colourProb a (f (Colouring.cycleMinSub R.rotation.vertex d))) =
              ∏ d ∈ (Colouring.cycleMins R.rotation.vertex).attach,
                colourProb a (f (Colouring.cycleMinSub R.rotation.vertex d)) :=
            (Finset.prod_attach _ _).symm
          _ = ∏ d ∈ (Colouring.cycleMins R.rotation.vertex).attach, colourProb a (f d) := by
            apply Finset.prod_congr rfl
            intro d _
            rw [Colouring.cycleMinSub_coe]
          _ = ∏ x, colourProb a (f x) := by rw [Finset.attach_eq_univ]
    _ = colourProb a c ^ Nat.card R.ExteriorVertex := hsum

theorem colourProb_apply (a : ℝ) (c : Colour) :
    colourProb a c = ENNReal.ofReal (if c = .white then a else 1 - a) := by
  cases c <;> rfl

end FiniteSum

open scoped Classical in
/-- The hull colour sum on an ordinary boundary map. -/
theorem tsum_hullColourWeight_some {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (c : Colour) {m : ℕ} (M : BoundaryMap m)
    (htri : IsTriangulationWithBoundary (some ⟨m, M⟩ : ExposureBoundaryMap)) :
    ∑' κ : Decoration Colour (some ⟨m, M⟩ : ExposureBoundaryMap),
        (if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsHullShaped c
            (ExposureBoundaryMap.perimeter (some ⟨m, M⟩ : ExposureBoundaryMap))
          then hullColourWeight a c ⟨some ⟨m, M⟩, κ⟩ else 0) =
      ENNReal.ofReal ((if c = .white then a else 1 - a) ^
        ExposureBoundaryMap.exposedVertexCount (some ⟨m, M⟩ : ExposureBoundaryMap)) := by
  have hM : BoundaryMap.ofRaw (chosenRaw M) = M := Function.surjInv_eq _ _
  have hExp : ExposureBoundaryMap.exposedVertexCount (some ⟨m, M⟩ : ExposureBoundaryMap) =
      Nat.card (chosenRaw M).ExteriorVertex := by
    calc
      ExposureBoundaryMap.exposedVertexCount (some ⟨m, M⟩ : ExposureBoundaryMap) =
          ExposureBoundaryMap.exposedVertexCount
            (some ⟨m, BoundaryMap.ofRaw (chosenRaw M)⟩ : ExposureBoundaryMap) := by rw [hM]
      _ = Nat.card (chosenRaw M).ExteriorVertex :=
        ExposureBoundaryMap.exposedVertexCount_some_ofRaw _
  rw [hExp]
  let _ : Fintype (Decoration Colour (some ⟨m, M⟩ : ExposureBoundaryMap)) :=
    inferInstanceAs (Fintype (Fin (2 * m) → Colour))
  rw [tsum_fintype]
  calc
    ∑ κ : Fin (2 * m) → Colour,
        (if (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsHullShaped c
            (ExposureBoundaryMap.perimeter (some ⟨m, M⟩ : ExposureBoundaryMap))
          then hullColourWeight a c ⟨some ⟨m, M⟩, κ⟩ else 0) =
      ∑ κ : Fin (2 * m) → Colour,
        (if (DartMap.ofRawMap (chosenRaw M) κ).BoundaryHasColour c then
          colourWeight a ⟨some ⟨m, M⟩, κ⟩ else 0) := by
        apply Finset.sum_congr rfl
        intro κ _
        by_cases hv : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsVertexColouring
        · have hshape : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsHullShaped c
              (ExposureBoundaryMap.perimeter (some ⟨m, M⟩ : ExposureBoundaryMap)) ↔
              (DartMap.ofRawMap (chosenRaw M) κ).BoundaryHasColour c := by
            constructor
            · intro hs
              rcases hs with hs | hs
              · cases hs.1
              · exact hs.2.2.2
            · intro hb
              exact Or.inr ⟨htri, rfl, hv, hb⟩
          rw [hshape]
          simp [hullColourWeight]
        · have hz : colourWeight a ⟨some ⟨m, M⟩, κ⟩ = 0 := by
            rw [colourWeight_some, ite_eq_right]
            intro hκ
            exact hv ((isVertexColouring_ofRawMap_iff _ _).mpr hκ)
          have hz' : hullColourWeight a c (⟨some ⟨m, M⟩, κ⟩ : BallType Colour) = 0 := by
            simp [hullColourWeight, hz]
          rw [hz']
          by_cases hs : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsHullShaped c
              (ExposureBoundaryMap.perimeter (some ⟨m, M⟩ : ExposureBoundaryMap))
          · rcases hs with hs | hs
            · cases hs.1
            · exact (hv hs.2.2.1).elim
          · simp [hs, hz]
    _ = colourProb a c ^ Nat.card (chosenRaw M).ExteriorVertex :=
      sum_boundary_colourWeight ha0 ha1 c M
    _ = ENNReal.ofReal ((if c = .white then a else 1 - a) ^
        Nat.card (chosenRaw M).ExteriorVertex) := by
      rw [colourProb_apply]
      apply (ENNReal.ofReal_pow _ _).symm
      cases c <;> simp [ha0, sub_nonneg.mpr ha1]


open scoped Classical in
theorem tsum_hullColourWeight {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (c : Colour) (h : ExposureBoundaryMap) (hh : IsHullMap h) :
    ∑' κ : Decoration Colour h,
        (if (⟨h, κ⟩ : BallType Colour).IsHullShaped c h.perimeter
          then hullColourWeight a c ⟨h, κ⟩ else 0) =
      ENNReal.ofReal ((if c = .white then a else 1 - a) ^ h.exposedVertexCount) := by
  cases h with
  | none =>
      change (∑' κ : Unit,
        (if (⟨none, κ⟩ : BallType Colour).IsHullShaped c
            (ExposureBoundaryMap.perimeter (none : ExposureBoundaryMap))
          then hullColourWeight a c ⟨none, κ⟩ else 0)) = _
      have hnone : (⟨none, ()⟩ : BallType Colour).IsHullShaped c
          (ExposureBoundaryMap.perimeter (none : ExposureBoundaryMap)) :=
        Or.inl ⟨rfl, perimeter_none⟩
      rw [tsum_eq_single ()]
      · simp [hnone, hullColourWeight, exposedVertexCount_none]
      · intro κ hκ
        exact (hκ (Subsingleton.elim κ ())).elim
  | some M =>
      rcases M with ⟨m, M⟩
      apply tsum_hullColourWeight_some ha0 ha1 c M
      rcases hh with hh | hh
      · cases hh
      · exact hh

end Proofs.HullColour

end PercolationLooptrees
