module

public import PercolationLooptrees.Proofs.Shared.PeelingGeometry
public import PercolationLooptrees.Proofs.Shared.PeelingArcs

/-!
# The interface-following peeling rule

The colours on the hole are read in boundary order.  The peeling position is the first black
vertex whose cyclic predecessor is white.  Rotating there puts the hole in the normal form
`black^B ++ white^W`; all the arc formulas in this file are consequences of that normal form.
-/

@[expose] public section

namespace PercolationLooptrees.Peeling

open BGW.RandomMaps

namespace Proofs.PeelingInterface

/-- The cyclic predecessor/successor pairs of a list. -/
def cyclicPairs (l : List Colour) : List (Colour × Colour) :=
  (l.rotate (l.length - 1)).zip l

/-- The distinguished white-to-black pair. -/
def isIfacePair (z : Colour × Colour) : Bool :=
  decide (z.1 = .white ∧ z.2 = .black)

/-- The interface position of a colour list. -/
def colourIfaceRule (l : List Colour) : ℕ :=
  let k := (cyclicPairs l).findIdx isIfacePair
  if k < l.length then k else 0

private theorem length_cyclicPairs (l : List Colour) : (cyclicPairs l).length = l.length := by
  simp [cyclicPairs]

private theorem getElem_cyclicPairs (l : List Colour) (i : ℕ) (hi : i < l.length) :
    (cyclicPairs l)[i]'(by simpa only [length_cyclicPairs] using hi) =
      (l[(i + (l.length - 1)) % l.length]'(Nat.mod_lt _ (by omega)), l[i]) := by
  simp [cyclicPairs, List.getElem_rotate]

private theorem colourIfaceRule_eq (l : List Colour) {k : ℕ} (hk : k < l.length)
    (here : l[(k + (l.length - 1)) % l.length]'(Nat.mod_lt _ (by omega)) = .white ∧ l[k] = .black)
    (before : ∀ j (hj : j < k),
      ¬(l[(j + (l.length - 1)) % l.length]'(Nat.mod_lt _ (by omega)) = .white ∧ l[j] = .black)) :
    colourIfaceRule l = k := by
  have hp : (cyclicPairs l).findIdx isIfacePair = k := by
    apply (List.findIdx_eq (by simpa only [length_cyclicPairs] using hk)).2
    constructor
    · rw [getElem_cyclicPairs l k hk]
      simp [isIfacePair, here.1, here.2]
    · intro j hj
      have hjl : j < l.length := by omega
      rw [getElem_cyclicPairs l j hjl]
      simp only [isIfacePair, decide_eq_false_iff_not]
      exact before j hj
  simp [colourIfaceRule, hp, hk]

private theorem colourIfaceRule_eq_zero_of_false (l : List Colour)
    (h : ∀ z ∈ cyclicPairs l, isIfacePair z = false) : colourIfaceRule l = 0 := by
  have hp := List.findIdx_eq_length_of_false h
  simp [colourIfaceRule, hp, length_cyclicPairs]

private theorem block_getElem (B W i : ℕ) (hi : i < B + W) :
    (List.replicate B Colour.black ++ List.replicate W Colour.white)[i]'(by simpa using hi) =
      if i < B then .black else .white := by
  by_cases h : i < B
  · rw [List.getElem_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp [h]

private theorem block_pair_iff {B W r : ℕ} (hB : 1 ≤ B) (hW : 1 ≤ W) (hr : r < B + W) :
    ((List.replicate B Colour.black ++ List.replicate W Colour.white)[
        (r + (B + W - 1)) % (B + W)]'(by simpa using
    (Nat.mod_lt _ (show 0 < B + W by omega))) = .white ∧
      (List.replicate B Colour.black ++ List.replicate W Colour.white)[r]'(by simpa using hr) = .black) ↔
      r = 0 := by
  rw [block_getElem B W r hr, block_getElem B W ((r + (B + W - 1)) % (B + W))
    (Nat.mod_lt _ (by omega))]
  by_cases h0 : r = 0
  · subst r
    have hm : (0 + (B + W - 1)) % (B + W) = B + W - 1 := by
      simpa only [Nat.zero_add] using
        (Nat.mod_eq_of_lt (a := B + W - 1) (b := B + W) (by omega))
    rw [hm]
    have hn : ¬B + W - 1 < B := by omega
    have hB0 : B ≠ 0 := by omega
    simp [hB0, hn]
  · have hm : (r + (B + W - 1)) % (B + W) = r - 1 := by
      have he : r + (B + W - 1) = (B + W) + (r - 1) := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    by_cases h : r < B
    · have hp : r - 1 < B := by omega
      simp [h, hp, h0]
    · simp [h, h0]

private theorem colourIfaceRule_replicate (n : ℕ) (c : Colour) :
    colourIfaceRule (List.replicate n c) = 0 := by
  apply colourIfaceRule_eq_zero_of_false
  intro z hz
  simp [cyclicPairs] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  cases c <;> simp [isIfacePair]

private theorem colourIfaceRule_of_rotate_eq (l : List Colour) {B W k : ℕ}
    (hB : 1 ≤ B) (hW : 1 ≤ W) (hk : k < l.length)
    (hrot : l.rotate k = List.replicate B .black ++ List.replicate W .white) :
    colourIfaceRule l = k := by
  have hlen : l.length = B + W := by
    have := congrArg List.length hrot
    simpa using this
  have hk0 : k < l.length := hk
  rw [hlen] at hk
  apply colourIfaceRule_eq l hk0
  · have hc := List.getElem_eq_getElem_rotate l k k hk0
    have hp := List.getElem_eq_getElem_rotate l k ((k + (l.length - 1)) % l.length)
      (Nat.mod_lt _ (by omega))
    simp only [hlen, Nat.mod_eq_of_lt hk, hrot] at hc hp
    have he : B + W - k + k = B + W := by omega
    have hr : (B + W - k + k) % (B + W) = 0 := by simp [he]
    have hrp : (B + W - k + (k + (B + W - 1)) % (B + W)) % (B + W) = B + W - 1 := by
      simp only [Nat.add_mod_mod, ← Nat.add_assoc]
      have he' : B + W - k + k + (B + W - 1) = (B + W) + (B + W - 1) := by omega
      rw [he', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hr] at hc
    simp only [hrp] at hp
    simp only [block_getElem B W 0 (by omega)] at hc
    simp only [block_getElem B W (B + W - 1) (by omega)] at hp
    have hn : ¬B + W - 1 < B := by omega
    have hBpos : 0 < B := by omega
    simp [hBpos, hn] at hc hp
    exact ⟨by simpa only [hlen] using hp, hc⟩
  · intro j hj
    have hjl : j < B + W := by omega
    have hjl0 : j < l.length := by omega
    have hc := List.getElem_eq_getElem_rotate l k j hjl0
    have hp := List.getElem_eq_getElem_rotate l k ((j + (l.length - 1)) % l.length)
      (Nat.mod_lt _ (by omega))
    simp only [hlen, Nat.mod_eq_of_lt hk, hrot] at hc hp
    intro hpair
    simp only [hlen] at hpair
    rw [hp, hc] at hpair
    have hm : (B + W - k + j) % (B + W) < B + W := Nat.mod_lt _ (by omega)
    have hmod : (B + W - k + (j + (B + W - 1)) % (B + W)) % (B + W) =
        ((B + W - k + j) % (B + W) + (B + W - 1)) % (B + W) := by
      simp only [Nat.add_mod_mod, Nat.mod_add_mod, ← Nat.add_assoc]
    simp only [hmod, block_pair_iff hB hW hm] at hpair
    have hlt : B + W - k + j < B + W := by omega
    rw [Nat.mod_eq_of_lt hlt] at hpair
    omega

private theorem colourIfaceRule_block (B W : ℕ) :
    colourIfaceRule (List.replicate B .black ++ List.replicate W .white) = 0 := by
  by_cases hB : B = 0
  · subst B
    simpa using colourIfaceRule_replicate W .white
  by_cases hW : W = 0
  · subst W
    simpa using colourIfaceRule_replicate B .black
  apply colourIfaceRule_of_rotate_eq _ (Nat.one_le_iff_ne_zero.mpr hB)
    (Nat.one_le_iff_ne_zero.mpr hW) (k := 0) (by simp; omega)
  simp

private theorem colourIfaceRule_append_white (B W : ℕ) :
    colourIfaceRule (List.replicate B .black ++ List.replicate W .white ++ [.white]) = 0 := by
  rw [List.append_assoc, ← List.replicate_succ']
  exact colourIfaceRule_block B (W + 1)

private theorem colourIfaceRule_append_black {B W : ℕ} (hW : 1 ≤ W) :
    colourIfaceRule (List.replicate B .black ++ List.replicate W .white ++ [.black]) = B + W := by
  let l := List.replicate B Colour.black ++ List.replicate W Colour.white
  apply colourIfaceRule_of_rotate_eq _ (B := B + 1) (W := W) (k := B + W)
    (by omega) hW (by simp)
  change (l ++ [Colour.black]).rotate (B + W) = _
  have hl : l.length = B + W := by simp [l]
  rw [← hl, List.rotate_append_length_eq]
  simp [l, List.replicate_succ]

private theorem colourIfaceRule_append_black_of_zero (B : ℕ) :
    colourIfaceRule (List.replicate B .black ++ List.replicate 0 .white ++ [.black]) = 0 := by
  simp only [List.replicate_zero, List.append_nil, ← List.replicate_succ']
  exact colourIfaceRule_replicate (B + 1) .black

private theorem take_block (B W n : ℕ) :
    (List.replicate B Colour.black ++ List.replicate W Colour.white).take n =
      List.replicate (min n B) Colour.black ++ List.replicate (min (n - B) W) Colour.white := by
  simp only [List.take_append, List.length_replicate, List.take_replicate]

private theorem drop_block (B W n : ℕ) :
    (List.replicate B Colour.black ++ List.replicate W Colour.white).drop n =
      List.replicate (B - n) Colour.black ++ List.replicate (W - (n - B)) Colour.white := by
  simp only [List.drop_append, List.length_replicate, List.drop_replicate]

private theorem colourIfaceRule_take_block (B W n : ℕ) :
    colourIfaceRule ((List.replicate B Colour.black ++ List.replicate W Colour.white).take n) = 0 := by
  rw [take_block]
  exact colourIfaceRule_block _ _

private theorem colourIfaceRule_drop_block (B W n : ℕ) :
    colourIfaceRule ((List.replicate B Colour.black ++ List.replicate W Colour.white).drop n) = 0 := by
  rw [drop_block]
  exact colourIfaceRule_block _ _

/-- Every label on a hole is at most the current time. -/
private theorem ages_le (h : History) {a : ℕ} (ha : a ∈ holeAges h) : a ≤ h.length := by
  induction h with
  | nil => simpa [holeAges] using ha
  | cons s h ih =>
    have hmem : a ∈ holeAges h ∨ a = h.length + 1 := by
      cases s with
      | grow k => simpa [holeAges, List.mem_rotate] using ha
      | split k i b x q V =>
        cases b
        · exact Or.inl (List.mem_rotate.mp (List.mem_of_mem_drop (by simpa [holeAges] using ha)))
        · exact Or.inl (List.mem_rotate.mp (List.mem_of_mem_take (by simpa [holeAges] using ha)))
    rcases hmem with hm | rfl
    · exact Nat.le.step (ih hm)
    · exact Nat.le_refl _

private theorem map_ages_congr {ξ ξ' : ℕ → Colour} {h : History}
    (hξ : ∀ t ≤ h.length, ξ t = ξ' t) : (holeAges h).map ξ = (holeAges h).map ξ' := by
  apply List.map_congr_left
  intro a ha
  exact hξ a (ages_le h ha)

private theorem ages_length {rule : History → ℕ} {h : History} (hh : h.Follows rule) :
    (holeAges h).length = h.perim := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    obtain ⟨hh, hv, _⟩ := hh
    have he := ih hh
    cases s with
    | grow k => simp [holeAges, History.perim, Step.perimAfter, he]
    | split k a b x q V =>
      have ha : a < History.perim h := hv.1
      cases b
      · simp [holeAges, History.perim, Step.perimAfter, he]
      · simp [holeAges, History.perim, Step.perimAfter, he, Nat.succ_le_of_lt ha]

end Proofs.PeelingInterface

open Proofs.PeelingInterface

/-- Rotation putting the first black vertex after a white one at the front (`0` if none). -/
def ifaceRule (ξ : ℕ → Colour) (h : History) : ℕ :=
  colourIfaceRule ((holeAges h).map ξ)

/-- White vertices on the hole if the root vertex is white, else `0`. -/
def whiteArc (ξ : ℕ → Colour) (h : History) : ℕ :=
  if ξ 0 = .white then ((holeAges h).map ξ).count .white else 0

/-- Black vertices on the hole if the root vertex is white, else `0`. -/
def blackArc (ξ : ℕ → Colour) (h : History) : ℕ :=
  if ξ 0 = .white then ((holeAges h).map ξ).count .black else 0

namespace Proofs.PeelingInterface

private theorem ifaceRule_congr {ξ ξ' : ℕ → Colour} {h : History}
    (hξ : ∀ t ≤ h.length, ξ t = ξ' t) : ifaceRule ξ h = ifaceRule ξ' h := by
  simp only [ifaceRule, map_ages_congr hξ]

private theorem arcs_congr {ξ ξ' : ℕ → Colour} {h : History}
    (hξ : ∀ t ≤ h.length, ξ t = ξ' t) :
    whiteArc ξ h = whiteArc ξ' h ∧ blackArc ξ h = blackArc ξ' h := by
  have h0 := hξ 0 (Nat.zero_le _)
  have hm := map_ages_congr hξ
  simp only [whiteArc, blackArc, h0]
  rw [hm]
  exact ⟨rfl, rfl⟩

/-- The normal form used in the induction. -/
private def Normal (ξ : ℕ → Colour) (h : History) : Prop :=
  (((holeAges h).rotate (ifaceRule ξ h)).map ξ) =
    List.replicate (blackArc ξ h) .black ++ List.replicate (whiteArc ξ h) .white

private theorem normal_nil {ξ : ℕ → Colour} (h0 : ξ 0 = .white) : Normal ξ [] := by
  simp [Normal, ifaceRule, colourIfaceRule, whiteArc, blackArc, holeAges, h0]

private theorem normal_of_follows {ξ : ℕ → Colour} {h : History}
    (hh : h.Follows (ifaceRule ξ)) (h0 : ξ 0 = .white) : Normal ξ h := by
  induction h with
  | nil => exact normal_nil h0
  | cons s h ih =>
    obtain ⟨hh, hv, hk⟩ := hh
    have hn := ih hh
    cases s with
    | grow k =>
      change k = ifaceRule ξ h at hk
      subst k
      let C := ((holeAges h).rotate (ifaceRule ξ h)).map ξ
      let B := blackArc ξ h
      let W := whiteArc ξ h
      change C = List.replicate B .black ++ List.replicate W .white at hn
      have hClen : C.length = B + W := by rw [hn]; simp
      cases hc : ξ (h.length + 1) with
      | white =>
        have hWc : whiteArc ξ (.grow (ifaceRule ξ h) :: h) = W + 1 := by
          simp only [whiteArc, ite_eq_left h0, holeAges, List.map_append, List.map_singleton, hc]
          change (C ++ [Colour.white]).count .white = W + 1
          rw [hn]
          simp [W, List.count_replicate]
        have hBc : blackArc ξ (.grow (ifaceRule ξ h) :: h) = B := by
          simp only [blackArc, ite_eq_left h0, holeAges, List.map_append, List.map_singleton, hc]
          change (C ++ [Colour.white]).count .black = B
          rw [hn]
          simp [B, List.count_replicate]
        have hrule : ifaceRule ξ (.grow (ifaceRule ξ h) :: h) = 0 := by
          simp only [ifaceRule, holeAges, List.map_append, List.map_singleton]
          change colourIfaceRule (C ++ [ξ (h.length + 1)]) = _
          rw [hc, hn]
          exact colourIfaceRule_append_white B W
        unfold Normal
        rw [hrule]
        simp only [List.rotate_zero, holeAges, List.map_append, List.map_singleton, hc]
        rw [hWc, hBc]
        change C ++ [Colour.white] = List.replicate B .black ++ List.replicate (W + 1) .white
        rw [hn, List.replicate_succ', List.append_assoc]
      | black =>
        have hWc : whiteArc ξ (.grow (ifaceRule ξ h) :: h) = W := by
          simp only [whiteArc, ite_eq_left h0, holeAges, List.map_append, List.map_singleton, hc]
          change (C ++ [Colour.black]).count .white = W
          rw [hn]
          simp [W, List.count_replicate]
        have hBc : blackArc ξ (.grow (ifaceRule ξ h) :: h) = B + 1 := by
          simp only [blackArc, ite_eq_left h0, holeAges, List.map_append, List.map_singleton, hc]
          change (C ++ [Colour.black]).count .black = B + 1
          rw [hn]
          simp [B, List.count_replicate]
        by_cases hW : W = 0
        · subst W
          rw [hW] at hn
          have hrule : ifaceRule ξ (.grow (ifaceRule ξ h) :: h) = 0 := by
            simp only [ifaceRule, holeAges, List.map_append, List.map_singleton]
            change colourIfaceRule (C ++ [ξ (h.length + 1)]) = _
            rw [hc, hn]
            exact colourIfaceRule_append_black_of_zero B
          unfold Normal
          rw [hrule]
          simp only [List.rotate_zero, holeAges, List.map_append, List.map_singleton, hc]
          rw [hWc, hBc, hW]
          change C ++ [Colour.black] = List.replicate (B + 1) .black ++ List.replicate 0 .white
          rw [hn, List.replicate_succ']
          simp
        · have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr hW
          have hrule : ifaceRule ξ (.grow (ifaceRule ξ h) :: h) = B + W := by
            simp only [ifaceRule, holeAges, List.map_append, List.map_singleton]
            change colourIfaceRule (C ++ [ξ (h.length + 1)]) = _
            rw [hc, hn]
            exact colourIfaceRule_append_black hW1
          unfold Normal
          rw [hrule]
          simp only [holeAges]
          rw [List.map_rotate, List.map_append, List.map_singleton, hc, hWc, hBc]
          change (C ++ [Colour.black]).rotate (B + W) =
            List.replicate (B + 1) .black ++ List.replicate W .white
          rw [← hClen, List.rotate_append_length_eq, hn, List.replicate_succ]
          simp
    | split k a b x q V =>
      change k = ifaceRule ξ h at hk
      subst k
      let C := ((holeAges h).rotate (ifaceRule ξ h)).map ξ
      let B := blackArc ξ h
      let W := whiteArc ξ h
      change C = List.replicate B .black ++ List.replicate W .white at hn
      cases b
      · have hWc : whiteArc ξ (.split (ifaceRule ξ h) a false x q V :: h) = W - (a - B) := by
          simp only [whiteArc, ite_eq_left h0, holeAges, List.map_drop]
          change (C.drop a).count .white = W - (a - B)
          rw [hn, drop_block]
          simp [List.count_replicate]
        have hBc : blackArc ξ (.split (ifaceRule ξ h) a false x q V :: h) = B - a := by
          simp only [blackArc, ite_eq_left h0, holeAges, List.map_drop]
          change (C.drop a).count .black = B - a
          rw [hn, drop_block]
          simp [List.count_replicate]
        have hrule : ifaceRule ξ (.split (ifaceRule ξ h) a false x q V :: h) = 0 := by
          simp only [ifaceRule, holeAges, List.map_drop]
          change colourIfaceRule (C.drop a) = 0
          rw [hn]
          exact colourIfaceRule_drop_block B W a
        unfold Normal
        rw [hrule]
        simp only [List.rotate_zero, holeAges, List.map_drop]
        rw [hWc, hBc]
        change C.drop a = List.replicate (B - a) .black ++ List.replicate (W - (a - B)) .white
        rw [hn, drop_block]
      · have hWc : whiteArc ξ (.split (ifaceRule ξ h) a true x q V :: h) = min (a + 1 - B) W := by
          simp only [whiteArc, ite_eq_left h0, holeAges, List.map_take]
          change (C.take (a + 1)).count .white = min (a + 1 - B) W
          rw [hn, take_block]
          simp [List.count_replicate]
        have hBc : blackArc ξ (.split (ifaceRule ξ h) a true x q V :: h) = min (a + 1) B := by
          simp only [blackArc, ite_eq_left h0, holeAges, List.map_take]
          change (C.take (a + 1)).count .black = min (a + 1) B
          rw [hn, take_block]
          simp [List.count_replicate]
        have hrule : ifaceRule ξ (.split (ifaceRule ξ h) a true x q V :: h) = 0 := by
          simp only [ifaceRule, holeAges, List.map_take]
          change colourIfaceRule (C.take (a + 1)) = 0
          rw [hn]
          exact colourIfaceRule_take_block B W (a + 1)
        unfold Normal
        rw [hrule]
        simp only [List.rotate_zero, holeAges, List.map_take]
        rw [hWc, hBc]
        change C.take (a + 1) = List.replicate (min (a + 1) B) .black ++
          List.replicate (min (a + 1 - B) W) .white
        rw [hn, take_block]
private theorem grow_arcs {ξ : ℕ → Colour} {h : History}
    (hh : h.Follows (ifaceRule ξ)) (h0 : ξ 0 = .white) :
    whiteArc ξ (.grow (ifaceRule ξ h) :: h) =
        whiteArc ξ h + (if ξ (h.length + 1) = .white then 1 else 0) ∧
      blackArc ξ (.grow (ifaceRule ξ h) :: h) =
        blackArc ξ h + (if ξ (h.length + 1) = .black then 1 else 0) := by
  have hn := normal_of_follows hh h0
  let C := ((holeAges h).rotate (ifaceRule ξ h)).map ξ
  let B := blackArc ξ h
  let W := whiteArc ξ h
  change C = List.replicate B .black ++ List.replicate W .white at hn
  cases hc : ξ (h.length + 1) with
  | white =>
    have hWc : whiteArc ξ (.grow (ifaceRule ξ h) :: h) = W + 1 := by
      simp only [whiteArc, ite_eq_left h0, holeAges, List.map_append, List.map_singleton, hc]
      change (C ++ [Colour.white]).count .white = W + 1
      rw [hn]
      simp [W, List.count_replicate]
    have hBc : blackArc ξ (.grow (ifaceRule ξ h) :: h) = B := by
      simp only [blackArc, ite_eq_left h0, holeAges, List.map_append, List.map_singleton, hc]
      change (C ++ [Colour.white]).count .black = B
      rw [hn]
      simp [B, List.count_replicate]
    simp [hWc, hBc, B, W]
  | black =>
    have hWc : whiteArc ξ (.grow (ifaceRule ξ h) :: h) = W := by
      simp only [whiteArc, ite_eq_left h0, holeAges, List.map_append, List.map_singleton, hc]
      change (C ++ [Colour.black]).count .white = W
      rw [hn]
      simp [W, List.count_replicate]
    have hBc : blackArc ξ (.grow (ifaceRule ξ h) :: h) = B + 1 := by
      simp only [blackArc, ite_eq_left h0, holeAges, List.map_append, List.map_singleton, hc]
      change (C ++ [Colour.black]).count .black = B + 1
      rw [hn]
      simp [B, List.count_replicate]
    simp [hWc, hBc, B, W]

private theorem split_right_arcs {ξ : ℕ → Colour} {h : History} (a x q : ℕ)
    (V : SimpleBoundaryTriangulation x q) (hh : h.Follows (ifaceRule ξ)) (h0 : ξ 0 = .white) :
    whiteArc ξ (.split (ifaceRule ξ h) a false x q V :: h) =
        whiteArc ξ h - (a - blackArc ξ h) ∧
      blackArc ξ (.split (ifaceRule ξ h) a false x q V :: h) = blackArc ξ h - a := by
  have hn := normal_of_follows hh h0
  let C := ((holeAges h).rotate (ifaceRule ξ h)).map ξ
  let B := blackArc ξ h
  let W := whiteArc ξ h
  change C = List.replicate B .black ++ List.replicate W .white at hn
  have hWc : whiteArc ξ (.split (ifaceRule ξ h) a false x q V :: h) = W - (a - B) := by
    simp only [whiteArc, ite_eq_left h0, holeAges, List.map_drop]
    change (C.drop a).count .white = W - (a - B)
    rw [hn, drop_block]
    simp [List.count_replicate]
  have hBc : blackArc ξ (.split (ifaceRule ξ h) a false x q V :: h) = B - a := by
    simp only [blackArc, ite_eq_left h0, holeAges, List.map_drop]
    change (C.drop a).count .black = B - a
    rw [hn, drop_block]
    simp [List.count_replicate]
  exact ⟨hWc, hBc⟩

private theorem split_left_arcs {ξ : ℕ → Colour} {h : History} (a x q : ℕ)
    (V : SimpleBoundaryTriangulation x q) (hh : h.Follows (ifaceRule ξ)) (h0 : ξ 0 = .white) :
    whiteArc ξ (.split (ifaceRule ξ h) a true x q V :: h) =
        min (a + 1 - blackArc ξ h) (whiteArc ξ h) ∧
      blackArc ξ (.split (ifaceRule ξ h) a true x q V :: h) = min (a + 1) (blackArc ξ h) := by
  have hn := normal_of_follows hh h0
  let C := ((holeAges h).rotate (ifaceRule ξ h)).map ξ
  let B := blackArc ξ h
  let W := whiteArc ξ h
  change C = List.replicate B .black ++ List.replicate W .white at hn
  have hWc : whiteArc ξ (.split (ifaceRule ξ h) a true x q V :: h) = min (a + 1 - B) W := by
    simp only [whiteArc, ite_eq_left h0, holeAges, List.map_take]
    change (C.take (a + 1)).count .white = min (a + 1 - B) W
    rw [hn, take_block]
    simp [List.count_replicate]
  have hBc : blackArc ξ (.split (ifaceRule ξ h) a true x q V :: h) = min (a + 1) B := by
    simp only [blackArc, ite_eq_left h0, holeAges, List.map_take]
    change (C.take (a + 1)).count .black = min (a + 1) B
    rw [hn, take_block]
    simp [List.count_replicate]
  exact ⟨hWc, hBc⟩

private theorem arc_sum {ξ : ℕ → Colour} {h : History}
    (hh : h.Follows (ifaceRule ξ)) (h0 : ξ 0 = .white) :
    whiteArc ξ h + blackArc ξ h = History.perim h := by
  have hn := normal_of_follows hh h0
  have hl := congrArg List.length hn
  have ha := ages_length hh
  simp only [List.length_rotate, List.length_map, List.length_append, List.length_replicate] at hl
  rw [ha] at hl
  omega

private theorem root_white {ξ : ℕ → Colour} {h : History} (hW : 1 ≤ whiteArc ξ h) : ξ 0 = .white := by
  by_contra h0
  simp [whiteArc, h0] at hW

end Proofs.PeelingInterface

theorem arcStructure : ArcStructure ifaceRule whiteArc blackArc where
  local_rule _ _ _ hξ := Proofs.PeelingInterface.ifaceRule_congr hξ
  local_arcs _ _ _ hξ := Proofs.PeelingInterface.arcs_congr hξ
  start ξ s hs := by
    obtain ⟨hh, hv, hk⟩ := hs
    cases s with
    | grow k =>
      change k = ifaceRule ξ [] at hk
      subst k
      cases h0 : ξ 0 <;> cases h1 : ξ 1 <;>
        simp [whiteArc, blackArc, holeAges, h0, h1]
    | split k a b x q V =>
      have ha : a < 1 := hv.1
      have ha0 : a = 0 := by omega
      subst a
      cases b <;> cases h0 : ξ 0 <;>
        simp [whiteArc, blackArc, holeAges, h0]
  start_one ξ h0 h1 := by
    simp [whiteArc, blackArc, holeAges, h0, h1]
  sum ξ h hh hW _ := Proofs.PeelingInterface.arc_sum hh (Proofs.PeelingInterface.root_white hW)
  grow ξ h hh hW _ := Proofs.PeelingInterface.grow_arcs hh (Proofs.PeelingInterface.root_white hW)
  split_left ξ h a x q V hh hW hB hv := by
    have h0 := Proofs.PeelingInterface.root_white hW
    obtain ⟨hWc, hBc⟩ := Proofs.PeelingInterface.split_left_arcs a x q V hh h0
    have hp : whiteArc ξ h + blackArc ξ h = History.perim h := Proofs.PeelingInterface.arc_sum hh h0
    have ha : a < History.perim h := hv.1
    have hq : q = History.perim h - a := hv.2
    constructor
    · intro hlt
      have hBmin : min (a + 1) (blackArc ξ h) = blackArc ξ h := by omega
      have hWmin : min (a + 1 - blackArc ξ h) (whiteArc ξ h) = whiteArc ξ h - (q - 1) := by
        omega
      rw [hWc, hBc, hWmin, hBmin]
      exact ⟨rfl, rfl⟩
    · intro hge
      have hz : a + 1 - blackArc ξ h = 0 := by omega
      rw [hWc, hz]
      simp
  split_right ξ h a x q V hh hW hB hv := by
    have h0 := Proofs.PeelingInterface.root_white hW
    obtain ⟨hWc, hBc⟩ := Proofs.PeelingInterface.split_right_arcs a x q V hh h0
    have hq : q = a + 1 := hv.2
    constructor
    · intro hlt
      have hab : a - blackArc ξ h = 0 := by omega
      rw [hBc, hWc, hab]
      constructor
      · congr 2; omega
      · simp
    · intro hge
      have hz : blackArc ξ h - a = 0 := by omega
      rw [hBc, hz]

end PercolationLooptrees.Peeling
