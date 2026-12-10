module

public import PercolationLooptrees.Defs.Percolation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.PowersetCard

/-!
# Helpers for `PercolationLooptrees.card_necklace`

A word in two letters is determined by the positions of its white letters.  We use vectors to
identify the cardinality of those positions with the number of white letters in the word.
-/

@[expose] public section

namespace PercolationLooptrees.Proofs.CardNecklace

private lemma length_eq_count_white_add_count_black (w : List Colour) :
    w.length = w.count Colour.white + w.count Colour.black := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [ih] <;> omega

private lemma length_of_mem_necklaceWords {w : List Colour} {n m : ℕ}
    (hw : w ∈ necklaceWords n m) : w.length = n + m := by
  rw [length_eq_count_white_add_count_black, hw.1, hw.2]

private def toVector {n m : ℕ} (w : Necklace n m) : List.Vector Colour (n + m) :=
  ⟨w.1, length_of_mem_necklaceWords w.2⟩

private def positionsVector {k n : ℕ} (s : Set.powersetCard (Fin k) n) :
    List.Vector Colour k :=
  List.Vector.ofFn fun i => if i ∈ s.1 then Colour.white else Colour.black

private lemma count_white_positionsVector {k n : ℕ} (s : Set.powersetCard (Fin k) n) :
    (positionsVector s).toList.count Colour.white = n := by
  rw [← Fin.card_filter_univ_eq_vector_get_eq_count]
  calc
    (Finset.univ.filter fun i => (positionsVector s).get i = Colour.white).card =
        s.1.card := by
      congr 1
      ext i
      simp [positionsVector]
    _ = n := s.2

private lemma mem_necklaceWords_positionsVector {n m : ℕ}
    (s : Set.powersetCard (Fin (n + m)) n) :
    (positionsVector s).toList ∈ necklaceWords n m := by
  have hwhite := count_white_positionsVector s
  have hlength := length_eq_count_white_add_count_black (positionsVector s).toList
  refine ⟨hwhite, ?_⟩
  apply Nat.add_left_cancel (n := n)
  calc
    n + (positionsVector s).toList.count Colour.black =
        (positionsVector s).toList.count Colour.white +
          (positionsVector s).toList.count Colour.black := by rw [hwhite]
    _ = (positionsVector s).toList.length := hlength.symm
    _ = n + m := by simp [positionsVector]

private lemma toVector_positionsVector {n m : ℕ}
    (s : Set.powersetCard (Fin (n + m)) n) :
    toVector (⟨(positionsVector s).toList, mem_necklaceWords_positionsVector s⟩ : Necklace n m) =
      positionsVector s := by
  apply List.Vector.toList_injective
  rfl

/-- Necklaces are equivalent to the choices of the positions of their white letters. -/
private noncomputable def necklaceEquiv (n m : ℕ) :
    Necklace n m ≃ Set.powersetCard (Fin (n + m)) n where
  toFun w :=
    ⟨Finset.univ.filter fun i => (toVector w).get i = Colour.white, by
      change (Finset.univ.filter fun i => (toVector w).get i = Colour.white).card = n
      rw [Fin.card_filter_univ_eq_vector_get_eq_count]
      exact w.2.1⟩
  invFun s := ⟨(positionsVector s).toList, mem_necklaceWords_positionsVector s⟩
  left_inv w := by
    apply Subtype.ext
    change (List.Vector.ofFn fun i =>
      if i ∈ Finset.univ.filter fun j => (toVector w).get j = Colour.white
      then Colour.white else Colour.black).toList = (toVector w).toList
    congr 1
    apply List.Vector.ext
    intro i
    simp only [List.Vector.get_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : (toVector w).get i <;> simp
  right_inv s := by
    apply Subtype.ext
    dsimp only
    rw [toVector_positionsVector]
    ext i
    simp [positionsVector]

/-- The number of necklaces is a binomial coefficient. -/
theorem natCard_necklace (n m : ℕ) : Nat.card (Necklace n m) = (n + m).choose n := by
  rw [Nat.card_congr (necklaceEquiv n m), Set.powersetCard.card, Nat.card_eq_fintype_card]
  simp

end PercolationLooptrees.Proofs.CardNecklace
