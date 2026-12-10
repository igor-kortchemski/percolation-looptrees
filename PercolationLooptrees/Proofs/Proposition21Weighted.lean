module

public import PercolationLooptrees.Proofs.Shared.HullColour
public import PercolationLooptrees.Proofs.Shared.TriangulationLimit
public import PercolationLooptrees.Proofs.CardNecklace
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

-- Coordinator allowance for this file: proof-only access to the numerical `none` equations.
import BGW.RandomMaps.ScoopBoltzmannTriangulation

/-!
# The weighted form of the finite necklace bijection

The sum is first regrouped by hull shapes.  The two colour sums are evaluated by
`HullColour.tsum_hullColourWeight`, while the necklace factor is the binomial coefficient.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory
open scoped BGW.RandomMaps.ExposureDiscrete ENNReal

namespace PercolationLooptrees.Proofs.Proposition21Weighted

open HullColour

private lemma isHullMap_of_hullShaped {c : Colour} {n : ℕ} {b : BallType Colour}
    (hb : b.IsHullShaped c n) : IsHullMap b.shape := by
  rcases hb with hb | hb
  · exact Or.inl hb.1
  · exact Or.inr hb.1

open scoped Classical in
private lemma tsum_weight_shape {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (c : Colour) (h : ExposureBoundaryMap) (hh : IsHullMap h) :
    ∑' b : BallType Colour,
      (if b.IsHullShaped c h.perimeter ∧ b.shape = h then hullColourWeight a c b else 0) =
        ENNReal.ofReal ((if c = .white then a else 1 - a) ^ h.exposedVertexCount) := by
  rw [tsum_ballType]
  calc
    (∑' t : ExposureBoundaryMap, ∑' κ : Decoration Colour t,
        (if (⟨t, κ⟩ : BallType Colour).IsHullShaped c h.perimeter ∧ t = h then
          hullColourWeight a c ⟨t, κ⟩ else 0)) =
      ∑' t : ExposureBoundaryMap,
        (if t = h then ENNReal.ofReal
          ((if c = .white then a else 1 - a) ^ h.exposedVertexCount) else 0) := by
        apply tsum_congr
        intro t
        by_cases ht : t = h
        · subst t
          simpa using HullColour.tsum_hullColourWeight ha0 ha1 c h hh
        · simp only [ht, and_false, ↓reduceIte]
          exact ENNReal.tsum_eq_zero.mpr fun κ => by simp
    _ = ENNReal.ofReal ((if c = .white then a else 1 - a) ^ h.exposedVertexCount) := by
      exact tsum_ite_eq h _

open scoped Classical in
private lemma tsum_black_total {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ)
    (Q : ExposureBoundaryMap → Prop) :
    ∑' b : BallType Colour,
      (if b.IsHullShaped .black m ∧ Q b.shape then hullColourWeight a .black b else 0) =
      ∑' t : ExposureBoundaryMap,
        (if IsHullMap t ∧ t.perimeter = m ∧ Q t then
          ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) := by
  rw [tsum_ballType]
  apply tsum_congr
  intro t
  by_cases ht : IsHullMap t ∧ t.perimeter = m ∧ Q t
  · rw [ite_eq_left ht]
    simpa [ht.2.1, ht.2.2] using HullColour.tsum_hullColourWeight ha0 ha1 .black t ht.1
  · rw [ite_eq_right ht]
    apply ENNReal.tsum_eq_zero.mpr
    intro κ
    rw [ite_eq_right]
    intro hb
    exact ht ⟨isHullMap_of_hullShaped hb.1, perimeter_shape hb.1, hb.2⟩

open scoped Classical in
private lemma tsum_necklace_const (n m : ℕ) (C : ℝ≥0∞) :
    ∑' w : Necklace n m, (if w.1 ∈ necklaceWords n m then C else 0) =
      ((n + m).choose n : ℝ≥0∞) * C := by
  have hcard : Nat.card (Necklace n m) ≠ 0 := by
    rw [CardNecklace.natCard_necklace]
    exact (Nat.choose_pos (Nat.le_add_right n m)).ne'
  let _ : Finite (Necklace n m) := Nat.finite_of_card_ne_zero hcard
  simp only [Subtype.property, ↓reduceIte]
  rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, CardNecklace.natCard_necklace,
    ENat.toENNReal_coe]


open scoped Classical in
private lemma tsum_necklace_list_const (n m : ℕ) (C : ℝ≥0∞) :
    ∑' w : List Colour, (if w ∈ necklaceWords n m then C else 0) =
      ((n + m).choose n : ℝ≥0∞) * C := by
  calc
    (∑' w : List Colour, (if w ∈ necklaceWords n m then C else 0)) =
        ∑' _w : Necklace n m, C := by
      calc
        _ = ∑' w : List Colour, Set.indicator (necklaceWords n m) (fun _ => C) w := by
          apply tsum_congr
          intro w
          by_cases hw : w ∈ necklaceWords n m <;> simp [hw]
        _ = _ := tsum_subtype (necklaceWords n m) (fun _ => C) |>.symm
    _ = ((n + m).choose n : ℝ≥0∞) * C := by
      simpa using tsum_necklace_const n m C

open scoped Classical in
private lemma tsum_triple {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n m N : ℕ) (h : ExposureBoundaryMap) (hh : IsHullMap h) (hn : h.perimeter = n) :
    ∑' p : BallType Colour × BallType Colour × List Colour,
      (if p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧
          p.2.2 ∈ necklaceWords n m ∧ p.1.shape = h ∧
          p.1.shape.totalVertexCount + p.2.1.shape.totalVertexCount = N then
        hullColourWeight a .white p.1 * hullColourWeight a .black p.2.1 else 0) =
      ((n + m).choose n : ℝ≥0∞) *
          ENNReal.ofReal (a ^ h.exposedVertexCount) *
        ∑' t : ExposureBoundaryMap,
          (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
            ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) := by
  subst n
  rw [ENNReal.tsum_prod']
  calc
    _ = ∑' p₁ : BallType Colour, ∑' p₂ : BallType Colour, ∑' w : List Colour,
        (if p₁.IsHullShaped .white h.perimeter ∧ p₂.IsHullShaped .black m ∧
            w ∈ necklaceWords h.perimeter m ∧ p₁.shape = h ∧
            p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N then
          hullColourWeight a .white p₁ * hullColourWeight a .black p₂ else 0) := by
        apply tsum_congr
        intro p₁
        rw [ENNReal.tsum_prod']
    _ = ∑' p₁ : BallType Colour,
        (((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
          (if p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h then
            hullColourWeight a .white p₁ else 0)) *
        ∑' t : ExposureBoundaryMap,
          (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
            ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) := by
        apply tsum_congr
        intro p₁
        calc
          (∑' p₂ : BallType Colour, ∑' w : List Colour,
              (if p₁.IsHullShaped .white h.perimeter ∧ p₂.IsHullShaped .black m ∧
                  w ∈ necklaceWords h.perimeter m ∧ p₁.shape = h ∧
                  p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N then
                hullColourWeight a .white p₁ * hullColourWeight a .black p₂ else 0)) =
            ∑' p₂ : BallType Colour,
              (if p₁.IsHullShaped .white h.perimeter ∧ p₂.IsHullShaped .black m ∧
                  p₁.shape = h ∧ p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N then
                ((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
                  (hullColourWeight a .white p₁ * hullColourWeight a .black p₂) else 0) := by
              apply tsum_congr
              intro p₂
              by_cases hcond : p₁.IsHullShaped .white h.perimeter ∧ p₂.IsHullShaped .black m ∧
                  p₁.shape = h ∧ p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N
              · rw [ite_eq_left hcond]
                calc
                  (∑' w : List Colour,
                      (if p₁.IsHullShaped .white h.perimeter ∧ p₂.IsHullShaped .black m ∧
                          w ∈ necklaceWords h.perimeter m ∧ p₁.shape = h ∧
                          p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N then
                        hullColourWeight a .white p₁ * hullColourWeight a .black p₂ else 0)) =
                    ∑' w : List Colour,
                      (if w ∈ necklaceWords h.perimeter m then
                        hullColourWeight a .white p₁ * hullColourWeight a .black p₂ else 0) := by
                      apply tsum_congr
                      intro w
                      by_cases hw : w ∈ necklaceWords h.perimeter m
                      · rw [ite_eq_left (show p₁.IsHullShaped .white h.perimeter ∧
                            p₂.IsHullShaped .black m ∧ w ∈ necklaceWords h.perimeter m ∧
                            p₁.shape = h ∧
                            p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N from
                          ⟨hcond.1, hcond.2.1, hw, hcond.2.2.1, hcond.2.2.2⟩),
                          ite_eq_left hw]
                      · rw [ite_eq_right (fun hf => hw hf.2.2.1), ite_eq_right hw]
                  _ = ((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
                      (hullColourWeight a .white p₁ * hullColourWeight a .black p₂) :=
                    tsum_necklace_list_const h.perimeter m _
              · rw [ite_eq_right hcond]
                apply ENNReal.tsum_eq_zero.mpr
                intro w
                rw [ite_eq_right]
                intro hf
                exact hcond ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
          _ = (if p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h then
                (((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
                  hullColourWeight a .white p₁) *
                  ∑' t : ExposureBoundaryMap,
                    (if IsHullMap t ∧ t.perimeter = m ∧
                        h.totalVertexCount + t.totalVertexCount = N then
                      ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) else 0) := by
              by_cases hp : p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h
              · rw [ite_eq_left hp]
                rcases hp with ⟨hpwhite, hph⟩
                subst h
                calc
                  _ = ∑' p₂ : BallType Colour, (((p₁.shape.perimeter + m).choose p₁.shape.perimeter :
                      ℝ≥0∞) * hullColourWeight a .white p₁) *
                      (if p₂.IsHullShaped .black m ∧
                          p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N then
                        hullColourWeight a .black p₂ else 0) := by
                      apply tsum_congr
                      intro p₂
                      by_cases hq : p₂.IsHullShaped .black m ∧
                          p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N
                      · simp [hpwhite, hq, mul_assoc]
                      · simp [hpwhite, hq]
                  _ = (((p₁.shape.perimeter + m).choose p₁.shape.perimeter : ℝ≥0∞) *
                      hullColourWeight a .white p₁) *
                      ∑' p₂ : BallType Colour,
                        (if p₂.IsHullShaped .black m ∧
                            p₁.shape.totalVertexCount + p₂.shape.totalVertexCount = N then
                          hullColourWeight a .black p₂ else 0) := ENNReal.tsum_mul_left
                  _ = _ := by
                    convert congrArg (fun z : ℝ≥0∞ =>
                      (((p₁.shape.perimeter + m).choose p₁.shape.perimeter : ℝ≥0∞) *
                        hullColourWeight a .white p₁) * z)
                      (tsum_black_total ha0 ha1 m
                        (fun t => p₁.shape.totalVertexCount + t.totalVertexCount = N)) using 1
                    case e'_2 =>
                      congr 1
                      apply tsum_congr
                      intro p₂
                      apply Colouring.ite_inst_congr
                    case e'_3 =>
                      congr 1
                      apply tsum_congr
                      intro t
                      apply Colouring.ite_inst_congr
              · rw [ite_eq_right hp]
                apply ENNReal.tsum_eq_zero.mpr
                intro p₂
                rw [ite_eq_right]
                intro hf
                exact hp ⟨hf.1, hf.2.2.1⟩
          _ = (((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
                (if p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h then
                  hullColourWeight a .white p₁ else 0)) *
              ∑' t : ExposureBoundaryMap,
                (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
                  ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) := by
              by_cases hp : p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h <;>
                simp [hp, mul_assoc]
    _ = ∑' p₁ : BallType Colour, ((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
        ((if p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h then
            hullColourWeight a .white p₁ else 0) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
              ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)) := by
      apply tsum_congr
      intro p₁
      rw [mul_assoc]
    _ = ((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
        (∑' p₁ : BallType Colour,
          (if p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h then
            hullColourWeight a .white p₁ else 0) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
              ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)) := by
      exact (ENNReal.tsum_mul_left
        (a := ((h.perimeter + m).choose h.perimeter : ℝ≥0∞))
        (f := fun p₁ : BallType Colour =>
          (if p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h then
            hullColourWeight a .white p₁ else 0) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
              ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)))
    _ = ((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
        ((∑' p₁ : BallType Colour,
          (if p₁.IsHullShaped .white h.perimeter ∧ p₁.shape = h then
            hullColourWeight a .white p₁ else 0)) *
          ∑' t : ExposureBoundaryMap,
            (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
              ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0)) := by
      rw [ENNReal.tsum_mul_right]
    _ = _ := by
      rw [tsum_weight_shape ha0 ha1 .white h hh]
      simp only [ite_true, mul_assoc]




private lemma whitePerimeter_ne_top (b : BallType Colour) : b.whitePerimeter ≠ ⊤ := by
  rcases b with ⟨_ | ⟨k, M⟩, κ⟩
  · simp [BallType.whitePerimeter]
  · simp only [BallType.whitePerimeter, DartMap.whitePerimeter]
    split
    · simp
    · simp only [DartMap.hullPerimeterAt]
      exact Set.encard_ne_top_iff.mpr (Set.toFinite _)

private lemma whitePerimeter_add_blackPerimeter_pos_of_isColouredTriangulation
    {b : BallType Colour} (hb : b.IsColouredTriangulation) (hn : b.IsNice) :
    0 < b.whitePerimeter + b.blackPerimeter := by
  rcases b with ⟨_ | ⟨k, M⟩, κ⟩
  · simp [BallType.IsColouredTriangulation, IsSphereTriangulation,
      IsTriangulationWithBoundary] at hb
  · exact DartMap.whitePerimeter_add_blackPerimeter_pos hb.isColTri hn

private lemma whitePerimeter_eq_perimeter_of_isWhiteHull
    (h21 : ∀ n m : ℕ, 0 < n + m →
      Set.BijOn
        (fun b : BallType Colour => (b.whiteHullColoured, b.blackHullColoured, b.necklaceWord))
        {b | b.IsColouredTriangulation ∧ b.IsNice ∧ b.whitePerimeter = (n : ℕ∞) ∧
          b.blackPerimeter = (m : ℕ∞)}
        {p | p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧
          p.2.2 ∈ necklaceWords n m} ∧
      ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
        b.whitePerimeter = (n : ℕ∞) → b.blackPerimeter = (m : ℕ∞) →
        b.shape.totalVertexCount =
          b.whiteHullColoured.shape.totalVertexCount + b.blackHullColoured.shape.totalVertexCount)
    (hclass : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      ∀ h, b.IsWhiteHull h ↔ b.whiteHullColoured.shape = h)
    {b : BallType Colour} (hb : b.IsColouredTriangulation) (hn : b.IsNice)
    {h : ExposureBoundaryMap} (hhull : b.IsWhiteHull h) {m : ℕ}
    (hm : b.blackPerimeter = (m : ℕ∞)) : b.whitePerimeter = (h.perimeter : ℕ∞) := by
  let n := b.whitePerimeter.toNat
  have hwp : b.whitePerimeter = (n : ℕ∞) :=
    (ENat.natCast_toNat (whitePerimeter_ne_top b)).symm
  have hpos : 0 < n + m := by
    have hp := whitePerimeter_add_blackPerimeter_pos_of_isColouredTriangulation hb hn
    rw [hwp, hm] at hp
    exact_mod_cast hp
  have hp := (h21 n m hpos).1.mapsTo (show b.IsColouredTriangulation ∧ b.IsNice ∧
    b.whitePerimeter = (n : ℕ∞) ∧ b.blackPerimeter = (m : ℕ∞) from ⟨hb, hn, hwp, hm⟩)
  have hshape : b.whiteHullColoured.shape = h := (hclass b hb hn h).mp hhull
  have hn' : n = h.perimeter := perimeter_eq_of_shape hp.1 hshape
  rwa [hn'] at hwp

open scoped Classical in
/-- The weighted form of Proposition 2.1, obtained from the finite necklace bijection. -/
theorem of {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h21 : ∀ n m : ℕ, 0 < n + m →
      Set.BijOn
        (fun b : BallType Colour => (b.whiteHullColoured, b.blackHullColoured, b.necklaceWord))
        {b | b.IsColouredTriangulation ∧ b.IsNice ∧ b.whitePerimeter = (n : ℕ∞) ∧
          b.blackPerimeter = (m : ℕ∞)}
        {p | p.1.IsHullShaped .white n ∧ p.2.1.IsHullShaped .black m ∧
          p.2.2 ∈ necklaceWords n m} ∧
      ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
        b.whitePerimeter = (n : ℕ∞) → b.blackPerimeter = (m : ℕ∞) →
        b.shape.totalVertexCount =
          b.whiteHullColoured.shape.totalVertexCount + b.blackHullColoured.shape.totalVertexCount)
    (hcolour : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      colourWeight a b = hullColourWeight a .white b.whiteHullColoured *
        hullColourWeight a .black b.blackHullColoured)
    (hclass : ∀ b : BallType Colour, b.IsColouredTriangulation → b.IsNice →
      ∀ h, b.IsWhiteHull h ↔ b.whiteHullColoured.shape = h)
    (N : ℕ) (h : ExposureBoundaryMap) (hh : IsHullMap h) (m : ℕ)
    (hnm : 0 < h.perimeter + m) :
    ∑' b : BallType Colour,
        (if b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
            b.blackPerimeter = (m : ℕ∞) then colourWeight a b else 0) =
      ENNReal.ofReal (a ^ h.exposedVertexCount * ((h.perimeter + m).choose h.perimeter : ℝ)) *
        ∑' t : ExposureBoundaryMap,
          (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N
            then ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) := by
  have hbij : Set.BijOn
      (fun b : BallType Colour => (b.whiteHullColoured, b.blackHullColoured, b.necklaceWord))
      {b | b.IsColouredTriangulation ∧ b.IsNice ∧ b.IsWhiteHull h ∧
        b.blackPerimeter = (m : ℕ∞) ∧ b.shape.totalVertexCount = N}
      {p | (p.1.IsHullShaped .white h.perimeter ∧ p.2.1.IsHullShaped .black m ∧
          p.2.2 ∈ necklaceWords h.perimeter m) ∧
        p.1.shape = h ∧ p.1.shape.totalVertexCount + p.2.1.shape.totalVertexCount = N} := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      have hwp := whitePerimeter_eq_perimeter_of_isWhiteHull h21 hclass hb.1 hb.2.1
        hb.2.2.1 hb.2.2.2.1
      have hp := (h21 h.perimeter m hnm).1.mapsTo (show b.IsColouredTriangulation ∧ b.IsNice ∧
        b.whitePerimeter = (h.perimeter : ℕ∞) ∧ b.blackPerimeter = (m : ℕ∞) from
          ⟨hb.1, hb.2.1, hwp, hb.2.2.2.1⟩)
      refine ⟨hp, (hclass b hb.1 hb.2.1 h).mp hb.2.2.1, ?_⟩
      exact ((h21 h.perimeter m hnm).2 b hb.1 hb.2.1 hwp hb.2.2.2.1).symm.trans hb.2.2.2.2
    · apply (h21 h.perimeter m hnm).1.injOn.mono
      intro b hb
      exact ⟨hb.1, hb.2.1,
        whitePerimeter_eq_perimeter_of_isWhiteHull h21 hclass hb.1 hb.2.1
          hb.2.2.1 hb.2.2.2.1,
        hb.2.2.2.1⟩
    · intro p hp
      obtain ⟨b, hb, rfl⟩ := (h21 h.perimeter m hnm).1.surjOn hp.1
      have hbN : b.shape.totalVertexCount = N :=
        ((h21 h.perimeter m hnm).2 b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2).trans hp.2.2
      exact ⟨b, ⟨hb.1, hb.2.1, (hclass b hb.1 hb.2.1 h).mpr hp.2.1, hb.2.2.2, hbN⟩, rfl⟩
  calc
    _ = ∑' b : {b : BallType Colour // b.IsColouredTriangulation ∧ b.IsNice ∧
          b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞) ∧ b.shape.totalVertexCount = N},
        hullColourWeight a .white b.1.whiteHullColoured *
          hullColourWeight a .black b.1.blackHullColoured := by
      let S : Set (BallType Colour) := {b | b.IsColouredTriangulation ∧ b.IsNice ∧
        b.IsWhiteHull h ∧ b.blackPerimeter = (m : ℕ∞) ∧ b.shape.totalVertexCount = N}
      let W : BallType Colour → ℝ≥0∞ := fun b =>
        hullColourWeight a .white b.whiteHullColoured * hullColourWeight a .black b.blackHullColoured
      calc
        _ = ∑' b, Set.indicator S W b := by
          apply tsum_congr
          intro b
          by_cases hb : b ∈ S
          · rw [Set.indicator_of_mem hb]
            have he : b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
                b.blackPerimeter = (m : ℕ∞) :=
              ⟨⟨hb.1.1, hb.2.2.2.2⟩, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
            rw [ite_eq_left he]
            exact hcolour b hb.1 hb.2.1
          · rw [Set.indicator_of_notMem hb]
            by_cases he : b.shape ∈ sphereTriangulations N ∧ b.IsNice ∧ b.IsWhiteHull h ∧
              b.blackPerimeter = (m : ℕ∞)
            · by_cases hw : colourWeight a b = 0
              · simp [he, hw]
              · exfalso
                apply hb
                exact ⟨⟨he.1.1, Colouring.isVertexColouring_of_colourWeight_ne_zero hw⟩,
                  he.2.1, he.2.2.1, he.2.2.2, he.1.2⟩
            · simp [he]
        _ = _ := (tsum_subtype S W).symm
    _ = ∑' p : {p : BallType Colour × BallType Colour × List Colour //
          (p.1.IsHullShaped .white h.perimeter ∧ p.2.1.IsHullShaped .black m ∧
            p.2.2 ∈ necklaceWords h.perimeter m) ∧
          p.1.shape = h ∧ p.1.shape.totalVertexCount + p.2.1.shape.totalVertexCount = N},
        hullColourWeight a .white p.1.1 * hullColourWeight a .black p.1.2.1 := by
      exact (Set.BijOn.equiv _ hbij).tsum_eq
        (fun p => hullColourWeight a .white p.1.1 * hullColourWeight a .black p.1.2.1)
    _ = ∑' p : BallType Colour × BallType Colour × List Colour,
        (if p.1.IsHullShaped .white h.perimeter ∧ p.2.1.IsHullShaped .black m ∧
            p.2.2 ∈ necklaceWords h.perimeter m ∧ p.1.shape = h ∧
            p.1.shape.totalVertexCount + p.2.1.shape.totalVertexCount = N then
          hullColourWeight a .white p.1 * hullColourWeight a .black p.2.1 else 0) := by
      let T : Set (BallType Colour × BallType Colour × List Colour) :=
        {p | (p.1.IsHullShaped .white h.perimeter ∧ p.2.1.IsHullShaped .black m ∧
            p.2.2 ∈ necklaceWords h.perimeter m) ∧
          p.1.shape = h ∧ p.1.shape.totalVertexCount + p.2.1.shape.totalVertexCount = N}
      let W : BallType Colour × BallType Colour × List Colour → ℝ≥0∞ := fun p =>
        hullColourWeight a .white p.1 * hullColourWeight a .black p.2.1
      calc
        _ = ∑' p, Set.indicator T W p := tsum_subtype T W
        _ = _ := by
          apply tsum_congr
          intro p
          by_cases hp : p ∈ T
          · rw [Set.indicator_of_mem hp]
            change (p.1.IsHullShaped .white h.perimeter ∧ p.2.1.IsHullShaped .black m ∧
              p.2.2 ∈ necklaceWords h.perimeter m) ∧
              p.1.shape = h ∧ p.1.shape.totalVertexCount + p.2.1.shape.totalVertexCount = N at hp
            rw [ite_eq_left]
            exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hp.2.1, hp.2.2⟩
          · rw [Set.indicator_of_notMem hp]
            change ¬((p.1.IsHullShaped .white h.perimeter ∧ p.2.1.IsHullShaped .black m ∧
              p.2.2 ∈ necklaceWords h.perimeter m) ∧
              p.1.shape = h ∧ p.1.shape.totalVertexCount + p.2.1.shape.totalVertexCount = N) at hp
            rw [ite_eq_right]
            intro hc
            apply hp
            exact ⟨⟨hc.1, hc.2.1, hc.2.2.1⟩, hc.2.2.2.1, hc.2.2.2.2⟩
    _ = ((h.perimeter + m).choose h.perimeter : ℝ≥0∞) *
          ENNReal.ofReal (a ^ h.exposedVertexCount) *
        ∑' t : ExposureBoundaryMap,
          (if IsHullMap t ∧ t.perimeter = m ∧ h.totalVertexCount + t.totalVertexCount = N then
            ENNReal.ofReal ((1 - a) ^ t.exposedVertexCount) else 0) :=
      tsum_triple ha0 ha1 h.perimeter m N h hh rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul (pow_nonneg ha0 _), ENNReal.ofReal_natCast]
      ac_rfl

end PercolationLooptrees.Proofs.Proposition21Weighted
