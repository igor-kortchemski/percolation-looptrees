module

public import PercolationLooptrees.Proofs.Shared.Interface
public import PercolationLooptrees.Proofs.Shared.SubmapPlanar

/-!
# Interface letters count the perimeters (IF-3)

Let `X` be a nicely percolated coloured triangulation (`DartMap.IsColTri`, `DartMap.IsNice`) with
root `ρ`, and let `d_k = interfaceNext^[k] ρ` be the interface walk, assumed periodic of period
`p > 0`. The exterior darts of the white hull are exactly the darts `φ² d_k : w → u` of the white
letters and those of the black hull the darts `φ d_k : v → w` of the black letters
(`DartMap.exteriorWhiteHullDarts_eq`, `DartMap.exteriorBlackHullDarts_eq`, `k < p`); hence the
letters of the necklace word count the two perimeters (`DartMap.necklaceWord_count`), and a finite
hull or perimeter makes both perimeters finite (`DartMap.perimeters_ne_top`).

The representatives are the ones of the plan: a white letter `d_k : u → v` (third vertex `w`
white) carries the white–white edge `w → u` of its triangle, which is the dart `φ² d_k`; a black
letter carries the black–black edge `v → w`, the dart `φ d_k`. Both are hull darts whose face is
the interface triangle of `d_k`.

**Inclusion ⊇.** The white origins of the walk lie in the white cluster of `ρ` and the black ones
in the black cluster of `α ρ`; the interface triangles are exterior (each step crosses a
bichromatic, hence non-cluster, edge). These are the lemmas of `Shared/Interface.lean` (private
there, reproved here for a general periodic walk).

**Inclusion ⊆.** An exterior hull dart is a cluster dart whose triangle is exterior. A triangle
all of whose vertices are in the cluster is never exterior. Otherwise the triangle carries a
white-to-black dart `e` with white end in the white cluster (resp. black end in the black cluster)
and exterior face, and it remains to see that `e` is one of the `d_k`. This is planarity: let `Γ`
be the set of the `2p` darts of the edges crossed by the interface. Walking from `ρ` to `e` inside
the white cluster, and from the face of `α ρ` to the face of `e` through the exterior (the
triangles of the interface are left only through their monochromatic third edges, whose far ends
are joined to the black side of the interface), one obtains, if `e` is not on the interface, a
walk from the origin of `ρ` to the origin of `α ρ` that crosses no edge of `Γ`
(`sep_X` is the contradiction).

The contradiction is Euler's formula in a large ball `X.ball R` (a library map, DM-3 class):
the interface darts form a dual cycle, and a dual cycle separates a planar map
(`sep_abstract`). If the two ends of `d_0` were joined off `Γ`, the complement `S` of `Γ` would
be connected and would meet every vertex, so Euler's inequality would hold for the submap on `S`
(library `card_orbitClass_add_card_orbitClass_le`). But removing the `p` edges of `Γ` one at a time
from the genus-zero map lowers the number of faces by at most one for each of the first `p - 1`
edges and raises it by one for the last (the faces of the walk have been merged into a single face
which contains both darts of the last edge), which gives `2 (V + F_S) ≥ #S + 8`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Equiv Equiv.Perm
open scoped ENNReal

namespace PercolationLooptrees.Proofs.InterfaceCount

open PercolationLooptrees SubmapPlanar

/-! ### A dual cycle separates a finite planar map -/

section Abstract

variable {E : Type}

/-- The darts of the edges crossed by the dual cycle `δ`. -/
def gam (α : E → E) (δ : ℕ → E) : Set E := {x | ∃ k, x = δ k ∨ x = α (δ k)}

/-- A step of a walk crossing no edge of `Γ`: cross an edge off `Γ`, or turn around a vertex. -/
def sepStep (σ α : Perm E) (Γ : Set E) (a b : E) : Prop :=
  (a ∉ Γ ∧ b = α a) ∨ σ.SameCycle a b

/-- A step between two darts off `Γ`. -/
def ngStep (σ α : Perm E) (Γ : Set E) (a b : E) : Prop :=
  a ∉ Γ ∧ b ∉ Γ ∧ (b = α a ∨ σ.SameCycle a b)

/-- The darts of the edges `1, …, j` of the dual cycle. -/
def remSet (α : E → E) (δ : ℕ → E) (j : ℕ) : Set E :=
  {x | ∃ i, 0 < i ∧ i ≤ j ∧ (x = δ i ∨ x = α (δ i))}

theorem forall_of_closed {α σ : Perm E} (hconn : RotationConnected α σ) {Q : E → Prop}
    (hQ : ∀ x, Q x → Q (α x) ∧ Q (α.symm x) ∧ Q (σ x) ∧ Q (σ.symm x)) {x0 : E} (h0 : Q x0)
    (w : E) : Q w := by
  suffices H : ∀ gs : List (Perm E), (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) →
      ∀ x, Q x → Q (gs.foldl (fun x g => g x) x) by
    obtain ⟨gs, hgs, hfold⟩ := (rotationConnected_iff α σ).mp hconn x0 w
    rw [← hfold]
    exact H gs hgs x0 h0
  intro gs
  induction gs with
  | nil => intro _ x hx; exact hx
  | cons g gs ih =>
    intro hgs x hx
    rw [List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    rcases hgs g (by simp) with h | h | h | h <;> rw [h]
    · exact (hQ _ hx).1
    · exact (hQ _ hx).2.1
    · exact (hQ _ hx).2.2.1
    · exact (hQ _ hx).2.2.2

theorem gam_edge_iff {α : Perm E} (hα : ∀ x, α (α x) = x) {δ : ℕ → E} (x : E) :
    α x ∈ gam α δ ↔ x ∈ gam α δ := by
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k, Or.inr (by rw [← hk, hα])⟩
    · exact ⟨k, Or.inl (α.injective hk)⟩
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k, Or.inr (by rw [hk])⟩
    · exact ⟨k, Or.inl (by rw [hk, hα])⟩

theorem remSet_compl_edge {α : Perm E} (hα : ∀ x, α (α x) = x) (δ : ℕ → E) (j : ℕ) :
    ∀ x ∈ (remSet α δ j)ᶜ, α x ∈ (remSet α δ j)ᶜ := by
  intro x hx hax
  apply hx
  obtain ⟨i, hi, hij, h | h⟩ := hax
  · exact ⟨i, hi, hij, Or.inr (by rw [← h, hα])⟩
  · exact ⟨i, hi, hij, Or.inl (α.injective h)⟩

theorem remSet_subset (α : E → E) (δ : ℕ → E) (j : ℕ) : remSet α δ j ⊆ gam α δ := by
  rintro x ⟨i, -, -, h⟩
  exact ⟨i, h⟩

theorem not_mem_remSet {α : Perm E} {δ : ℕ → E} {p : ℕ}
    (hinj : ∀ i j, i < p → j < p → δ i = δ j → i = j) (hne : ∀ i j, δ i ≠ α (δ j))
    {j k : ℕ} (hk : k < p) (hj : j < p) (hkj : k = 0 ∨ j < k) :
    δ k ∉ remSet α δ j ∧ α (δ k) ∉ remSet α δ j := by
  have key : ∀ i, 0 < i → i ≤ j → δ k ≠ δ i := by
    intro i hi hij h
    have := hinj k i hk (by omega) h
    omega
  constructor
  · rintro ⟨i, hi, hij, h | h⟩
    · exact key i hi hij h
    · exact hne k i h
  · rintro ⟨i, hi, hij, h | h⟩
    · exact hne i k h.symm
    · exact key i hi hij (α.injective h)

variable [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem ncard_insert_insert {T : Set E} {a b : E} (hab : a ≠ b) (ha : a ∉ T) (hb : b ∉ T) :
    (insert a (insert b T)).ncard = T.ncard + 2 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, ha]), Set.ncard_insert_of_notMem hb]

/-- Removing the edges `1, …, j` of the dual cycle loses at most `j` faces. -/
theorem count_remove (σ α : Perm E) (hα : ∀ x, α (α x) = x) (hfix : ∀ x, α x ≠ x)
    (δ : ℕ → E) {p : ℕ} (hinj : ∀ i j, i < p → j < p → δ i = δ j → i = j)
    (hne : ∀ i j, δ i ≠ α (δ j)) :
    ∀ j, j < p → Nat.card (OrbitClass (α.trans σ)) ≤
        Nat.card (OrbitClass (psi σ α hα (remSet α δ j)ᶜ)) + j ∧
      (remSet α δ j)ᶜ.ncard + 2 * j = Fintype.card E := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : (remSet α δ 0)ᶜ = Set.univ := by
      apply Set.eq_univ_of_forall
      rintro x ⟨i, hi, hi0, -⟩
      omega
    have hpsi : psi σ α hα Set.univ = α.trans σ := by
      ext x
      rw [psi_apply, hatFun_of_mem (Set.mem_univ x) (Set.mem_univ _)]
      rfl
    rw [h0, hpsi, Set.ncard_univ, Nat.card_eq_fintype_card (α := E)]
    omega
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hT := remSet_compl_edge hα δ (j + 1)
    have ha : δ (j + 1) ∉ (remSet α δ (j + 1))ᶜ := fun h =>
      h ⟨j + 1, by omega, le_rfl, Or.inl rfl⟩
    have hb : α (δ (j + 1)) ∉ (remSet α δ (j + 1))ᶜ := fun h =>
      h ⟨j + 1, by omega, le_rfl, Or.inr rfl⟩
    obtain ⟨hna, hnb⟩ := not_mem_remSet hinj hne (j := j) (k := j + 1) hj (by omega)
      (Or.inr (by omega))
    have hset : (remSet α δ j)ᶜ =
        insert (δ (j + 1)) (insert (α (δ (j + 1))) (remSet α δ (j + 1))ᶜ) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_compl_iff]
      constructor
      · intro hx
        by_cases h1 : x = δ (j + 1)
        · exact Or.inl h1
        by_cases h2 : x = α (δ (j + 1))
        · exact Or.inr (Or.inl h2)
        refine Or.inr (Or.inr ?_)
        rintro ⟨i, hi, hij, h⟩
        rcases Nat.lt_or_ge i (j + 1) with hlt | hge
        · exact hx ⟨i, hi, by omega, h⟩
        · have hi' : i = j + 1 := by omega
          subst hi'
          rcases h with h | h
          · exact h1 h
          · exact h2 h
      · rintro (rfl | rfl | hx)
        · exact hna
        · exact hnb
        · exact fun ⟨i, hi, hij, h⟩ => hx ⟨i, hi, by omega, h⟩
    have hpsi := psi_insert σ α hα hT ha
    rw [← hset] at hpsi
    have hc := card_orbitClass_mul_swap_le (psi σ α hα (remSet α δ (j + 1))ᶜ) (δ (j + 1))
      (α (δ (j + 1)))
    rw [← hpsi] at hc
    have hcard := ncard_insert_insert (hfix (δ (j + 1))).symm ha hb
    rw [← hset] at hcard
    constructor <;> omega

/-- **A dual cycle separates a planar map.** In a connected genus-zero rotation system, let `δ` be
a periodic sequence of darts whose consecutive faces are adjacent across the edges of `δ`
(`α (δ (k+1))` lies in the triangle of `δ k`, whose third edge is not crossed). Then the origins of
`δ 0` and of `α (δ 0)` are not joined by a walk crossing no edge `{δ k, α (δ k)}`. -/
theorem sep_abstract (σ α : Perm E) (hα : ∀ x, α (α x) = x) (hfix : ∀ x, α x ≠ x)
    (hconn : RotationConnected α σ)
    (hgenus : 2 * (Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ))) =
      Fintype.card E + 4)
    (δ : ℕ → E) {p : ℕ} (hp : 0 < p) (hper : ∀ k, δ (k + p) = δ k)
    (hinj : ∀ i j, i < p → j < p → δ i = δ j → i = j) (hne : ∀ i j, δ i ≠ α (δ j))
    (htri3 : ∀ k, σ (α (σ (α (σ (α (δ k)))))) = δ k)
    (htri : ∀ k, (α (δ (k + 1)) = σ (α (δ k)) ∧ σ (α (σ (α (δ k)))) ∉ gam α δ ∧
        α (σ (α (σ (α (δ k))))) ∉ gam α δ) ∨
      (α (δ (k + 1)) = σ (α (σ (α (δ k)))) ∧ σ (α (δ k)) ∉ gam α δ ∧
        α (σ (α (δ k))) ∉ gam α δ))
    (hsep : ¬ σ.SameCycle (δ 0) (α (δ 0)))
    (hpath : Relation.ReflTransGen (sepStep σ α (gam α δ)) (δ 0) (α (δ 0))) : False := by
  have hΓα : ∀ x, x ∉ gam α δ → α x ∉ gam α δ := fun x hx h => hx ((gam_edge_iff hα x).mp h)
  have hΓmem : ∀ k, δ k ∈ gam α δ ∧ α (δ k) ∈ gam α δ :=
    fun k => ⟨⟨k, Or.inl rfl⟩, ⟨k, Or.inr rfl⟩⟩
  have hsymm : ∀ {a b}, Relation.ReflTransGen (sepStep σ α (gam α δ)) a b →
      Relation.ReflTransGen (sepStep σ α (gam α δ)) b a := fun h =>
    reflTransGen_symm_of (fun x y hxy => by
      rcases hxy with ⟨hx, rfl⟩ | hxy
      · exact Or.inl ⟨hΓα x hx, (hα x).symm⟩
      · exact Or.inr hxy.symm) h
  have hsc : ∀ {a b}, σ.SameCycle a b → Relation.ReflTransGen (sepStep σ α (gam α δ)) a b :=
    fun h => Relation.ReflTransGen.single (Or.inr h)
  have hnext : ∀ x, σ.SameCycle x (σ x) := fun x =>
    sameCycle_apply_right.mpr (SameCycle.refl _ _)
  have hcross : ∀ {x}, x ∉ gam α δ → Relation.ReflTransGen (sepStep σ α (gam α δ)) x (α x) :=
    fun hx => Relation.ReflTransGen.single (Or.inl ⟨hx, rfl⟩)
  -- consecutive darts of the cycle are linked on both sides
  have hchain : ∀ k, Relation.ReflTransGen (sepStep σ α (gam α δ)) (δ k) (δ (k + 1)) ∧
      Relation.ReflTransGen (sepStep σ α (gam α δ)) (α (δ k)) (α (δ (k + 1))) := by
    intro k
    rcases htri k with ⟨h, ht, hat⟩ | ⟨h, ht, hat⟩
    · have hd : δ (k + 1) = α (σ (α (δ k))) := by rw [← h, hα]
      constructor
      · have h1 : σ.SameCycle (α (σ (α (σ (α (δ k)))))) (δ k) := by
          have := hnext (α (σ (α (σ (α (δ k))))))
          rwa [htri3 k] at this
        have h2 : σ.SameCycle (δ (k + 1)) (σ (α (σ (α (δ k))))) := by
          rw [hd]; exact hnext _
        have h3 := hcross hat
        rw [hα] at h3
        exact ((hsc h1.symm).trans h3).trans (hsc h2.symm)
      · rw [h]; exact hsc (hnext _)
    · have hd : δ (k + 1) = α (σ (α (σ (α (δ k))))) := by rw [← h, hα]
      constructor
      · have e1 : σ (δ (k + 1)) = δ k := by rw [hd]; exact htri3 k
        have h1 : σ.SameCycle (δ (k + 1)) (δ k) := by rw [← e1]; exact hnext _
        exact hsc h1.symm
      · have h1 : σ.SameCycle (α (σ (α (δ k)))) (α (δ (k + 1))) := by
          rw [h]; exact hnext _
        exact ((hsc (hnext (α (δ k)))).trans (hcross ht)).trans (hsc h1)
  have hchain0 : ∀ k, Relation.ReflTransGen (sepStep σ α (gam α δ)) (δ 0) (δ k) ∧
      Relation.ReflTransGen (sepStep σ α (gam α δ)) (α (δ 0)) (α (δ k)) := by
    intro k
    induction k with
    | zero => exact ⟨.refl, .refl⟩
    | succ k ih => exact ⟨ih.1.trans (hchain k).1, ih.2.trans (hchain k).2⟩
  have hΓlk : ∀ x ∈ gam α δ, Relation.ReflTransGen (sepStep σ α (gam α δ)) (δ 0) x := by
    rintro x ⟨k, rfl | rfl⟩
    · exact (hchain0 k).1
    · exact hpath.trans (hchain0 k).2
  -- a dart off `Γ` linked to `δ 0`
  obtain ⟨x0, hx0, hx0lk⟩ : ∃ x0, x0 ∉ gam α δ ∧
      Relation.ReflTransGen (sepStep σ α (gam α δ)) (δ 0) x0 := by
    have key : ∀ b, Relation.ReflTransGen (sepStep σ α (gam α δ)) (δ 0) b →
        σ.SameCycle (δ 0) b ∨ ∃ x0, x0 ∉ gam α δ ∧
          Relation.ReflTransGen (sepStep σ α (gam α δ)) (δ 0) x0 := by
      intro b hb
      induction hb with
      | refl => exact Or.inl (SameCycle.refl _ _)
      | @tail b c hb hbc ih =>
        rcases hbc with ⟨hbΓ, -⟩ | hbc
        · exact Or.inr ⟨b, hbΓ, hb⟩
        · rcases ih with ih | ih
          · exact Or.inl (ih.trans hbc)
          · exact Or.inr ih
    exact (key _ hpath).resolve_left hsep
  -- every dart is linked to `x0`
  have hall : ∀ w, Relation.ReflTransGen (sepStep σ α (gam α δ)) x0 w := by
    refine forall_of_closed hconn (Q := Relation.ReflTransGen (sepStep σ α (gam α δ)) x0) ?_
      (x0 := x0) .refl
    intro x hx
    have hαx : Relation.ReflTransGen (sepStep σ α (gam α δ)) x0 (α x) := by
      by_cases hxΓ : x ∈ gam α δ
      · exact (hsymm hx0lk).trans (hΓlk _ ((gam_edge_iff hα x).mpr hxΓ))
      · exact hx.trans (hcross hxΓ)
    refine ⟨hαx, ?_, hx.trans (hsc (hnext x)),
      hx.trans (hsc (sameCycle_symm_apply_right.mpr (SameCycle.refl _ _)))⟩
    have hsymmx : α.symm x = α x := by rw [Equiv.symm_apply_eq, hα]
    rw [hsymmx]
    exact hαx
  -- every dart is at a vertex of a dart joined to `x0` off `Γ`
  have hQ : ∀ w, ∃ b, b ∉ gam α δ ∧ Relation.ReflTransGen (ngStep σ α (gam α δ)) x0 b ∧
      σ.SameCycle b w := by
    intro w
    have hw := hall w
    induction hw with
    | refl => exact ⟨x0, hx0, .refl, SameCycle.refl _ _⟩
    | @tail a c _ hac ih =>
      obtain ⟨b, hb, hpb, hba⟩ := ih
      rcases hac with ⟨haΓ, rfl⟩ | hac
      · exact ⟨α a, hΓα a haΓ,
          (hpb.tail ⟨hb, haΓ, Or.inr hba⟩).tail ⟨haΓ, hΓα a haΓ, Or.inl rfl⟩, SameCycle.refl _ _⟩
      · exact ⟨b, hb, hpb, hba.trans hac⟩
  -- the submap off `Γ` is connected
  set S : Set E := (gam α δ)ᶜ with hSdef
  have hS : ∀ x ∈ S, α x ∈ S := fun x hx => hΓα x hx
  have hpathS : ∀ z : S, Relation.ReflTransGen
      (PermAdj (restrictPerm α S hα hS) (frPerm σ S)) ⟨x0, hx0⟩ z := by
    have H : ∀ y, Relation.ReflTransGen (ngStep σ α (gam α δ)) x0 y → ∀ hy : y ∈ S,
        Relation.ReflTransGen (PermAdj (restrictPerm α S hα hS) (frPerm σ S))
          ⟨x0, hx0⟩ ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => intro _; exact .refl
      | @tail a c _ hac ih =>
        intro hc
        obtain ⟨ha, -, hac⟩ := hac
        refine (ih ha).trans ?_
        rcases hac with rfl | hac
        · exact Relation.ReflTransGen.single (Or.inl (Subtype.ext rfl))
        · obtain ⟨n, hn⟩ :=
            ((sameCycle_frPerm_iff σ S ⟨a, ha⟩ ⟨c, hc⟩).mpr hac).exists_nat_pow_eq
          have h := reflTransGen_iterate (restrictPerm α S hα hS) (frPerm σ S) ⟨a, ha⟩ n
          rwa [← Equiv.Perm.coe_pow, hn] at h
    rintro ⟨z, hz⟩
    obtain ⟨b, hb, hpb, hbz⟩ := hQ z
    exact H z (hpb.tail ⟨hb, hz, Or.inr hbz⟩) hz
  have hconnS : RotationConnected (restrictPerm α S hα hS) (frPerm σ S) :=
    rotationConnected_of_reflTransGen _ _ (fun x y =>
      (reflTransGen_symm_of (permAdj_symm _ _) (hpathS x)).trans (hpathS y))
  -- Euler's inequality for the submap off `Γ`
  have heuler := card_orbitClass_add_card_orbitClass_le (restrictPerm α S hα hS) (frPerm σ S)
    (fun x => Subtype.ext (hα x)) (fun x h => hfix x (congrArg Subtype.val h)) hconnS
  rw [restrictPerm_trans_frPerm, card_orbitClass_frPerm, card_orbitClass_frPerm,
    Nat.card_coe_set_eq] at heuler
  have hmeetσ : meetSet σ S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro o
    obtain ⟨w, rfl⟩ := orb_surjective σ o
    obtain ⟨b, hb, -, hbw⟩ := hQ w
    exact mem_meetSet.mpr ⟨b, hb, orb_eq hbw⟩
  have hcompl : (meetSet (psi σ α hα S) S)ᶜ.ncard = (meetSet σ S)ᶜ.ncard :=
    ncard_compl_meetSet_eq (fun x hx => by rw [psi_apply, hatFun_of_not_mem hx])
  rw [hmeetσ, Set.compl_univ, Set.ncard_empty] at hcompl
  have hψS := Set.ncard_add_ncard_compl (meetSet (psi σ α hα S) S)
  rw [hcompl, add_zero] at hψS
  rw [hmeetσ, Set.ncard_univ] at heuler
  -- counting the faces of the submap off `Γ`
  have hmod : ∀ k, δ k = δ (k % p) := by
    intro k
    have h : ∀ q r, δ (r + p * q) = δ r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih => intro r; rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
    conv_lhs => rw [← Nat.mod_add_div k p]
    exact h _ _
  obtain ⟨hn0, hn1⟩ := not_mem_remSet hinj hne (j := p - 1) (k := 0) hp (by omega) (Or.inl rfl)
  have hU : (remSet α δ (p - 1))ᶜ = insert (δ 0) (insert (α (δ 0)) S) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_compl_iff, hSdef]
    constructor
    · intro hx
      by_cases h0 : x = δ 0
      · exact Or.inl h0
      by_cases h1 : x = α (δ 0)
      · exact Or.inr (Or.inl h1)
      refine Or.inr (Or.inr ?_)
      rintro ⟨k, hk⟩
      rw [hmod k] at hk
      rcases Nat.eq_zero_or_pos (k % p) with hk0 | hkpos
      · rw [hk0] at hk
        rcases hk with hk | hk
        · exact h0 hk
        · exact h1 hk
      · exact hx ⟨k % p, hkpos, by have := Nat.mod_lt k hp; omega, hk⟩
    · rintro (rfl | rfl | hx)
      · exact hn0
      · exact hn1
      · exact fun h => hx (remSet_subset _ _ _ h)
  obtain ⟨hc1, hc2⟩ := count_remove σ α hα hfix δ hinj hne (p - 1) (by omega)
  have hδ0 : δ 0 ∉ S := fun h => h (hΓmem 0).1
  have hpsiU := psi_insert σ α hα hS hδ0
  rw [← hU] at hpsiU
  have hpsiS : psi σ α hα S = psi σ α hα (remSet α δ (p - 1))ᶜ * swap (δ 0) (α (δ 0)) := by
    rw [hpsiU, mul_assoc, swap_mul_self, mul_one]
  have hcardS := ncard_insert_insert (hfix (δ 0)).symm hδ0 (fun h => h (hΓmem 0).2)
  rw [← hU] at hcardS
  -- the last removal splits the face of the merged walk
  have hwalk : (psi σ α hα (remSet α δ (p - 1))ᶜ).SameCycle (δ 0) (α (δ 0)) := by
    have hUα := remSet_compl_edge hα δ (p - 1)
    have hin : ∀ x, x ∈ (remSet α δ (p - 1))ᶜ →
        psi σ α hα (remSet α δ (p - 1))ᶜ x = σ (α x) := fun x hx => by
      rw [psi_apply, hatFun_of_mem hx (hUα x hx)]
    have hout : ∀ x, x ∉ (remSet α δ (p - 1))ᶜ →
        psi σ α hα (remSet α δ (p - 1))ᶜ x = σ x := fun x hx => by
      rw [psi_apply, hatFun_of_not_mem hx]
    have hoffΓ : ∀ x, x ∉ gam α δ → x ∈ (remSet α δ (p - 1))ᶜ :=
      fun x hx h => hx (remSet_subset _ _ _ h)
    have hstep : ∀ {x y}, (psi σ α hα (remSet α δ (p - 1))ᶜ).SameCycle (δ 0) x →
        psi σ α hα (remSet α δ (p - 1))ᶜ x = y →
        (psi σ α hα (remSet α δ (p - 1))ᶜ).SameCycle (δ 0) y := fun h e => by
      rw [← e]; exact sameCycle_apply_right.mpr h
    have hcyc : ∀ k, k + 1 < p → α (δ (k + 1)) ∉ (remSet α δ (p - 1))ᶜ := fun k hk h =>
      h ⟨k + 1, by omega, by omega, Or.inr rfl⟩
    have hmain : ∀ k, k < p →
        (psi σ α hα (remSet α δ (p - 1))ᶜ).SameCycle (δ 0) (σ (α (δ k))) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact hstep (SameCycle.refl _ _) (hin _ hn0)
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        have hout' := hout _ (hcyc k hk)
        rcases htri k with ⟨h, -, -⟩ | ⟨h, ht, -⟩
        · rw [← h] at ih
          exact hstep ih hout'
        · have h1 : psi σ α hα (remSet α δ (p - 1))ᶜ (σ (α (δ k))) = α (δ (k + 1)) := by
            rw [hin _ (hoffΓ _ ht), h]
          exact hstep (hstep ih h1) hout'
    have hlast := hmain (p - 1) (by omega)
    have hδp : δ (p - 1 + 1) = δ 0 := by
      rw [Nat.sub_add_cancel hp]
      simpa using hper 0
    rcases htri (p - 1) with ⟨h, -, -⟩ | ⟨h, ht, -⟩
    · rw [hδp] at h
      rw [← h] at hlast
      exact hlast
    · rw [hδp] at h
      have h1 : psi σ α hα (remSet α δ (p - 1))ᶜ (σ (α (δ (p - 1)))) = α (δ 0) := by
        rw [hin _ (hoffΓ _ ht), h]
      exact hstep hlast h1
  have hsplit := card_orbitClass_mul_swap_of_sameCycle (hfix (δ 0)).symm hwalk
  rw [← hpsiS] at hsplit
  omega

end Abstract

/-! ### Transport to a dart map isomorphic to a library map -/

section Transport

variable {D : Type}

/-- A step of a walk in a dart map crossing no edge of `Γ`: cross an edge off `Γ`, or move to a
dart at the same vertex. -/
def walkStep {β : Type} (Y : DartMap D β) (Γ : Set D) (a b : D) : Prop :=
  a ∈ Y.darts ∧ b ∈ Y.darts ∧ ((a ∉ Γ ∧ b = Y.edge a) ∨ Y.SameVertex a b ∨ Y.SameVertex b a)

theorem sep_transport {E : Type} [Fintype E] [DecidableEq E] (σ α : Perm E)
    (hα : ∀ x, α (α x) = x) (hfix : ∀ x, α x ≠ x) (hconn : RotationConnected α σ)
    (hgenus : 2 * (Nat.card (OrbitClass σ) + Nat.card (OrbitClass (α.trans σ))) =
      Fintype.card E + 4)
    {β : Type} {Y : DartMap D β} (g : E → D) (hginj : Function.Injective g)
    (hgrange : Set.range g = Y.darts) (hedge : ∀ i, Y.edge (g i) = g (α i))
    (hvert : ∀ i, Y.vertex (g i) = g (σ i))
    (d : ℕ → D) {p : ℕ} (hp : 0 < p)
    (hper : ∀ k, d (k + p) = d k) (hmem : ∀ k, d k ∈ Y.darts)
    (hinj : ∀ i j, i < p → j < p → d i = d j → i = j) (hne : ∀ i j, d i ≠ Y.edge (d j))
    (htri3 : ∀ k, Y.face (Y.face (Y.face (d k))) = d k)
    (htri : ∀ k, (Y.edge (d (k + 1)) = Y.face (d k) ∧ Y.face (Y.face (d k)) ∉ gam Y.edge d ∧
        Y.edge (Y.face (Y.face (d k))) ∉ gam Y.edge d) ∨
      (Y.edge (d (k + 1)) = Y.face (Y.face (d k)) ∧ Y.face (d k) ∉ gam Y.edge d ∧
        Y.edge (Y.face (d k)) ∉ gam Y.edge d))
    (hsep : ∀ n, Y.vertex^[n] (d 0) ≠ Y.edge (d 0))
    (hpath : Relation.ReflTransGen (walkStep Y (gam Y.edge d)) (d 0) (Y.edge (d 0))) :
    False := by
  have hrange : ∀ k, d k ∈ Set.range g := fun k => by rw [hgrange]; exact hmem k
  obtain ⟨δ, hgδ⟩ : ∃ δ : ℕ → E, ∀ k, g (δ k) = d k :=
    ⟨fun k => (hrange k).choose, fun k => (hrange k).choose_spec⟩
  have hface : ∀ i, Y.face (g i) = g (σ (α i)) := fun i => by
    rw [DartMap.face, hedge, hvert]
  have hviter : ∀ n i, Y.vertex^[n] (g i) = g ((⇑σ)^[n] i) := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', ih, hvert, Function.iterate_succ_apply']
  have hΓ : ∀ i, g i ∈ gam Y.edge d ↔ i ∈ gam α δ := by
    intro i
    simp only [gam, Set.mem_ofPred_eq]
    refine exists_congr fun k => ?_
    rw [← hgδ k, hedge, hginj.eq_iff, hginj.eq_iff]
  refine sep_abstract σ α hα hfix hconn hgenus δ hp ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    apply hginj
    rw [hgδ, hgδ, hper]
  · intro i j hi hj h
    exact hinj i j hi hj (by rw [← hgδ, ← hgδ, h])
  · intro i j h
    apply hne i j
    rw [← hgδ, ← hgδ, hedge, h]
  · intro k
    apply hginj
    rw [← hface, ← hface, ← hface, hgδ]
    exact htri3 k
  · intro k
    have e1 : g (σ (α (δ k))) = Y.face (d k) := by rw [← hgδ k, hface]
    have e2 : g (σ (α (σ (α (δ k))))) = Y.face (Y.face (d k)) := by rw [← e1, hface]
    have e3 : g (α (δ (k + 1))) = Y.edge (d (k + 1)) := by rw [← hgδ (k + 1), hedge]
    have e4 : g (α (σ (α (σ (α (δ k)))))) = Y.edge (Y.face (Y.face (d k))) := by
      rw [← e2, hedge]
    have e5 : g (α (σ (α (δ k)))) = Y.edge (Y.face (d k)) := by rw [← e1, hedge]
    rcases htri k with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨hginj (by rw [e3, e1, h1]), fun h => h2 ?_, fun h => h3 ?_⟩
      · rw [← e2]; exact (hΓ _).mpr h
      · rw [← e4]; exact (hΓ _).mpr h
    · refine Or.inr ⟨hginj (by rw [e3, e2, h1]), fun h => h2 ?_, fun h => h3 ?_⟩
      · rw [← e1]; exact (hΓ _).mpr h
      · rw [← e5]; exact (hΓ _).mpr h
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    apply hsep n
    rw [← hgδ 0, hviter, hedge, ← Equiv.Perm.coe_pow, hn]
  · have key : ∀ b, Relation.ReflTransGen (walkStep Y (gam Y.edge d)) (d 0) b →
        ∃ i, g i = b ∧ Relation.ReflTransGen (sepStep σ α (gam α δ)) (δ 0) i := by
      intro b hb
      induction hb with
      | refl => exact ⟨δ 0, hgδ 0, .refl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨i, rfl, hi⟩ := ih
        obtain ⟨-, hc, hbc⟩ := hbc
        rw [← hgrange] at hc
        obtain ⟨j, rfl⟩ := hc
        refine ⟨j, rfl, hi.tail ?_⟩
        rcases hbc with ⟨hΓi, he⟩ | ⟨n, hn⟩ | ⟨n, hn⟩
        · rw [hedge] at he
          exact Or.inl ⟨fun h => hΓi ((hΓ i).mpr h), hginj he⟩
        · rw [hviter] at hn
          rw [← hginj hn]
          exact Or.inr (sameCycle_iterate σ i n)
        · rw [hviter] at hn
          rw [← hginj hn]
          exact Or.inr (sameCycle_iterate σ j n).symm
    obtain ⟨i, hi, hpi⟩ := key _ hpath
    have hi' : i = α (δ 0) := hginj (by rw [hi, ← hgδ 0, hedge])
    rwa [hi'] at hpi

theorem sep_of_isIsoToRaw {β : Type} {Y : DartMap D β} {m : ℕ} {Rw : RawBoundaryMap m}
    {κ : Fin (2 * m) → β} (hY : Y.IsIsoToRaw Rw κ) (d : ℕ → D) {p : ℕ} (hp : 0 < p)
    (hper : ∀ k, d (k + p) = d k) (hmem : ∀ k, d k ∈ Y.darts)
    (hinj : ∀ i j, i < p → j < p → d i = d j → i = j) (hne : ∀ i j, d i ≠ Y.edge (d j))
    (htri3 : ∀ k, Y.face (Y.face (Y.face (d k))) = d k)
    (htri : ∀ k, (Y.edge (d (k + 1)) = Y.face (d k) ∧ Y.face (Y.face (d k)) ∉ gam Y.edge d ∧
        Y.edge (Y.face (Y.face (d k))) ∉ gam Y.edge d) ∨
      (Y.edge (d (k + 1)) = Y.face (Y.face (d k)) ∧ Y.face (d k) ∉ gam Y.edge d ∧
        Y.edge (Y.face (d k)) ∉ gam Y.edge d))
    (hsep : ∀ n, Y.vertex^[n] (d 0) ≠ Y.edge (d 0))
    (hpath : Relation.ReflTransGen (walkStep Y (gam Y.edge d)) (d 0) (Y.edge (d 0))) :
    False := by
  obtain ⟨g, hginj, hgrange, -, hcomm⟩ := hY
  refine sep_transport Rw.rotation.vertex Rw.rotation.edge Rw.rotation.edge_involutive
    Rw.rotation.edge_fixedPointFree Rw.rotation.connected ?_ g hginj hgrange
    (fun i => (hcomm i).1) (fun i => (hcomm i).2.1) d hp hper hmem hinj hne htri3 htri hsep hpath
  have h := Rw.rotation.genus_zero
  rw [Fintype.card_fin]
  omega

end Transport

/-! ### Elementary facts on coloured triangulations -/

section Basic

variable {D : Type} {X : DartMap D Colour}

theorem face_mem (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) : X.face d ∈ X.darts :=
  hX.vertex_mem _ (hX.edge_mem _ hd)

theorem edge_injOn (hX : X.IsWellFormed) : Set.InjOn X.edge X.darts := by
  intro a ha b hb hab
  rw [← hX.edge_edge a ha, ← hX.edge_edge b hb, hab]

theorem vertex_injOn (hX : X.IsWellFormed) : Set.InjOn X.vertex X.darts := by
  intro a ha b hb hab
  obtain ⟨m, hm, hma⟩ := hX.vertex_periodic a ha
  obtain ⟨n, hn, hnb⟩ := hX.vertex_periodic b hb
  exact Function.IsPeriodicPt.eq_of_apply_eq hma hnb hm hn hab

theorem face_injOn (hX : X.IsWellFormed) : Set.InjOn X.face X.darts := by
  intro a ha b hb hab
  exact edge_injOn hX ha hb (vertex_injOn hX (hX.edge_mem a ha) (hX.edge_mem b hb) hab)

theorem deco_face (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) :
    X.deco (X.face d) = X.deco (X.edge d) :=
  hX.2.1 _ (hX.1.edge_mem _ hd)

theorem face_three (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) :
    X.face (X.face (X.face d)) = d := by
  have h := Function.iterate_minimalPeriod (f := X.face) (x := d)
  rw [hX.2.2.1 d hd] at h
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h

theorem vertex_edge_ff (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) :
    X.vertex (X.edge (X.face (X.face d))) = d :=
  face_three hX hd

theorem deco_edge_ff (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) :
    X.deco (X.edge (X.face (X.face d))) = X.deco d := by
  have he : X.edge (X.face (X.face d)) ∈ X.darts :=
    hX.1.edge_mem _ (face_mem hX.1 (face_mem hX.1 hd))
  rw [← hX.2.1 _ he, vertex_edge_ff hX hd]

theorem sameVertex_mem (hX : X.IsWellFormed) {a b : D} (ha : a ∈ X.darts)
    (h : X.SameVertex a b) : b ∈ X.darts := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hX.vertex_mem _ ih

theorem deco_vertex_iterate (hX : X.IsColTri) {d : D} (hd : d ∈ X.darts) (n : ℕ) :
    X.deco (X.vertex^[n] d) = X.deco d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', hX.2.1 _ (sameVertex_mem hX.1 hd ⟨n, rfl⟩), ih]

theorem deco_of_inCluster (hX : X.IsColTri) {c : Colour} {t d : D}
    (ht : X.deco t = c) (h : X.InCluster c t d) : X.deco d = c := by
  induction h with
  | refl => exact ht
  | tail h hstep ih =>
      obtain ⟨hd, hd', hstep⟩ := hstep
      rcases hstep with hvd | hvd' | ⟨he, hdc, hd'c⟩
      · calc
          X.deco _ = X.deco (X.vertex _) := congrArg X.deco hvd.symm
          _ = X.deco _ := hX.2.1 _ hd
          _ = c := ih
      · calc
          X.deco _ = X.deco (X.vertex _) := (hX.2.1 _ hd').symm
          _ = X.deco _ := congrArg X.deco hvd'
          _ = c := ih
      · exact hd'c

theorem nice_root {ρ : D} (hn : X.IsNice) (hρ : X.root = some ρ) :
    ρ ∈ X.darts ∧ X.deco ρ = .white ∧ X.deco (X.edge ρ) = .black := by
  obtain ⟨ρ', hρ', hd, hw, hb⟩ := hn
  rw [hρ] at hρ'
  have hrr : ρ' = ρ := (Option.some.inj hρ').symm
  subst ρ'
  exact ⟨hd, hw, hb⟩

theorem exterior_face (hX : X.IsColTri) {c : Colour} {t d : D} (hd : d ∈ X.darts)
    (h : X.IsExterior c t d) : X.IsExterior c t (X.face d) :=
  h.tail ⟨hd, face_mem hX.1 hd, Or.inl rfl⟩

theorem exterior_cross_to_d (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (hρw : X.deco (X.edge ρ) = .black)
    (h : X.IsExterior .black (X.edge ρ) (X.edge d)) : X.IsExterior .black (X.edge ρ) d := by
  have hee : X.edge (X.edge d) = d := hX.1.edge_edge d hd
  have hnc : ¬X.IsClusterDart .black (X.edge ρ) (X.edge d) := by
    intro hc
    have hcol := deco_of_inCluster hX hρw (hee ▸ hc.2)
    rw [hw] at hcol
    cases hcol
  exact h.tail ⟨hX.1.edge_mem _ hd, hd, Or.inr (Or.inr ⟨hee, hnc⟩)⟩

theorem whiteCluster_next (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (hcl : X.InCluster .white ρ d) :
    X.InCluster .white ρ (X.interfaceNext d) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hff : X.face (X.face d) ∈ X.darts := face_mem hX.1 hf
  have he : X.edge (X.face (X.face d)) ∈ X.darts := hX.1.edge_mem _ hff
  have htri : X.vertex (X.edge (X.face (X.face d))) = d := vertex_edge_ff hX hd
  have hecol : X.deco (X.edge (X.face (X.face d))) = .white := by
    rw [← hX.2.1 _ he, htri]
    exact hw
  have hstep₁ : X.monoStep .white d (X.edge (X.face (X.face d))) :=
    ⟨hd, he, Or.inr (Or.inl htri)⟩
  by_cases hl : X.interfaceLetter d = .white
  · have hffcol : X.deco (X.face (X.face d)) = .white := by
      rw [deco_face hX hf]
      exact hl
    have hstep₂ : X.monoStep .white (X.edge (X.face (X.face d))) (X.face (X.face d)) :=
      ⟨he, hff, Or.inr (Or.inr ⟨hX.1.edge_edge _ hff, hecol, hffcol⟩)⟩
    have hstep₃ : X.monoStep .white (X.face (X.face d)) (X.edge (X.face d)) :=
      ⟨hff, hX.1.edge_mem _ hf, Or.inr (Or.inl rfl)⟩
    simpa only [DartMap.InCluster, DartMap.interfaceNext, hl, ↓reduceIte] using
      ((hcl.tail hstep₁).tail hstep₂).tail hstep₃
  · simpa only [DartMap.InCluster, DartMap.interfaceNext, hl, ↓reduceIte] using hcl.tail hstep₁

theorem blackCluster_next (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hb : X.deco (X.edge d) = .black)
    (hcl : X.InCluster .black (X.edge ρ) (X.edge d)) :
    X.InCluster .black (X.edge ρ) (X.edge (X.interfaceNext d)) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hstep₁ : X.monoStep .black (X.edge d) (X.face d) :=
    ⟨hX.1.edge_mem _ hd, hf, Or.inl rfl⟩
  have hfd : X.deco (X.face d) = .black := (deco_face hX hd).trans hb
  by_cases hl : X.interfaceLetter d = .white
  · simpa only [DartMap.InCluster, DartMap.interfaceNext, hl, ↓reduceIte,
      hX.1.edge_edge _ hf] using hcl.tail hstep₁
  · have hl' : X.interfaceLetter d = .black := by
      cases h : X.interfaceLetter d with
      | white => exact (hl h).elim
      | black => rfl
    have he : X.edge (X.face d) ∈ X.darts := hX.1.edge_mem _ hf
    have hecol : X.deco (X.edge (X.face d)) = .black := hl'
    have hstep₂ : X.monoStep .black (X.face d) (X.edge (X.face d)) :=
      ⟨hf, he, Or.inr (Or.inr ⟨rfl, hfd, hecol⟩)⟩
    have hstep₃ : X.monoStep .black (X.edge (X.face d)) (X.face (X.face d)) :=
      ⟨he, face_mem hX.1 hf, Or.inl rfl⟩
    simpa only [DartMap.InCluster, DartMap.interfaceNext, hl, ↓reduceIte,
      hX.1.edge_edge _ (face_mem hX.1 hf)] using
      ((hcl.tail hstep₁).tail hstep₂).tail hstep₃

theorem whiteExterior_next (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hb : X.deco (X.edge d) = .black)
    (hρw : X.deco ρ = .white) (h : X.IsExterior .white ρ d) :
    X.IsExterior .white ρ (X.interfaceNext d) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hff : X.face (X.face d) ∈ X.darts := face_mem hX.1 hf
  have h₁ : X.IsExterior .white ρ (X.face d) := exterior_face hX hd h
  have h₂ : X.IsExterior .white ρ (X.face (X.face d)) := exterior_face hX hf h₁
  by_cases hl : X.interfaceLetter d = .white
  · have hnc : ¬X.IsClusterDart .white ρ (X.face d) := by
      intro hc
      have hcol := deco_of_inCluster hX hρw hc.1
      rw [deco_face hX hd, hb] at hcol
      cases hcol
    have hcross : X.IsExterior .white ρ (X.edge (X.face d)) :=
      h₁.tail ⟨hf, hX.1.edge_mem _ hf, Or.inr (Or.inr ⟨rfl, hnc⟩)⟩
    simpa only [DartMap.interfaceNext, hl, ↓reduceIte] using hcross
  · have hl' : X.interfaceLetter d = .black := by
      cases h : X.interfaceLetter d with
      | white => exact (hl h).elim
      | black => rfl
    have hnc : ¬X.IsClusterDart .white ρ (X.face (X.face d)) := by
      intro hc
      have hcol := deco_of_inCluster hX hρw hc.1
      rw [deco_face hX hf, show X.deco (X.edge (X.face d)) = .black from hl'] at hcol
      cases hcol
    have hcross : X.IsExterior .white ρ (X.edge (X.face (X.face d))) :=
      h₂.tail ⟨hff, hX.1.edge_mem _ hff, Or.inr (Or.inr ⟨rfl, hnc⟩)⟩
    simpa only [DartMap.interfaceNext, hl, ↓reduceIte] using hcross

theorem blackExterior_next (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (hρb : X.deco (X.edge ρ) = .black)
    (h : X.IsExterior .black (X.edge ρ) (X.edge d)) :
    X.IsExterior .black (X.edge ρ) (X.edge (X.interfaceNext d)) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have h₀ : X.IsExterior .black (X.edge ρ) d := exterior_cross_to_d hX hd hw hρb h
  have h₁ : X.IsExterior .black (X.edge ρ) (X.face d) := exterior_face hX hd h₀
  have h₂ : X.IsExterior .black (X.edge ρ) (X.face (X.face d)) := exterior_face hX hf h₁
  by_cases hl : X.interfaceLetter d = .white
  · simpa only [DartMap.interfaceNext, hl, ↓reduceIte, hX.1.edge_edge _ hf] using h₁
  · simpa only [DartMap.interfaceNext, hl, ↓reduceIte,
      hX.1.edge_edge _ (face_mem hX.1 hf)] using h₂

theorem white_boundary_cluster (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hw : X.deco d = .white) (hl : X.interfaceLetter d = .white)
    (hcl : X.InCluster .white ρ d) : X.IsClusterDart .white ρ (X.face (X.face d)) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have hff : X.face (X.face d) ∈ X.darts := face_mem hX.1 hf
  have he : X.edge (X.face (X.face d)) ∈ X.darts := hX.1.edge_mem _ hff
  have htri : X.vertex (X.edge (X.face (X.face d))) = d := vertex_edge_ff hX hd
  have hecol : X.deco (X.edge (X.face (X.face d))) = .white := by
    rw [← hX.2.1 _ he, htri]
    exact hw
  have hffcol : X.deco (X.face (X.face d)) = .white := by
    rw [deco_face hX hf]
    exact hl
  have hstep₁ : X.monoStep .white d (X.edge (X.face (X.face d))) :=
    ⟨hd, he, Or.inr (Or.inl htri)⟩
  have hstep₂ : X.monoStep .white (X.edge (X.face (X.face d))) (X.face (X.face d)) :=
    ⟨he, hff, Or.inr (Or.inr ⟨hX.1.edge_edge _ hff, hecol, hffcol⟩)⟩
  exact ⟨(hcl.tail hstep₁).tail hstep₂, hcl.tail hstep₁⟩

theorem black_boundary_cluster (hX : X.IsColTri) {ρ d : D} (hd : d ∈ X.darts)
    (hb : X.deco (X.edge d) = .black) (hl : X.interfaceLetter d = .black)
    (hcl : X.InCluster .black (X.edge ρ) (X.edge d)) :
    X.IsClusterDart .black (X.edge ρ) (X.face d) := by
  have hf : X.face d ∈ X.darts := face_mem hX.1 hd
  have he : X.edge (X.face d) ∈ X.darts := hX.1.edge_mem _ hf
  have hfd : X.deco (X.face d) = .black := (deco_face hX hd).trans hb
  have hecol : X.deco (X.edge (X.face d)) = .black := hl
  have hstep₁ : X.monoStep .black (X.edge d) (X.face d) :=
    ⟨hX.1.edge_mem _ hd, hf, Or.inl rfl⟩
  have hstep₂ : X.monoStep .black (X.face d) (X.edge (X.face d)) :=
    ⟨hf, he, Or.inr (Or.inr ⟨rfl, hfd, hecol⟩)⟩
  exact ⟨hcl.tail hstep₁, (hcl.tail hstep₁).tail hstep₂⟩

/-- A triangle all of whose vertices lie in the cluster is not exterior. -/
theorem not_exterior_of_mono (hX : X.IsColTri) {c : Colour} {t a : D} (htc : X.deco t = c)
    (ht : ¬ X.IsClusterDart c t t) (ha : a ∈ X.darts) (hcl : X.IsClusterDart c t a)
    (hz : X.deco (X.face (X.face a)) = c) : ¬ X.IsExterior c t a := by
  have hea := hX.1.edge_mem _ ha
  have hf := face_mem hX.1 ha
  have hef := hX.1.edge_mem _ hf
  have hff := face_mem hX.1 hf
  have heff := hX.1.edge_mem _ hff
  have hca := deco_of_inCluster hX htc hcl.2
  have hdf : X.deco (X.face a) = c := (deco_face hX ha).trans hca
  have hdef : X.deco (X.edge (X.face a)) = c := (deco_face hX hf).symm.trans hz
  have c1 : X.InCluster c t (X.face a) := hcl.2.tail ⟨hea, hf, Or.inl rfl⟩
  have c2 : X.InCluster c t (X.edge (X.face a)) :=
    c1.tail ⟨hf, hef, Or.inr (Or.inr ⟨rfl, hdf, hdef⟩)⟩
  have c3 : X.InCluster c t (X.face (X.face a)) := c2.tail ⟨hef, hff, Or.inl rfl⟩
  have c4 : X.InCluster c t (X.edge (X.face (X.face a))) :=
    hcl.1.tail ⟨ha, heff, Or.inr (Or.inl (vertex_edge_ff hX ha))⟩
  have hF : ∀ x, (x = a ∨ x = X.face a ∨ x = X.face (X.face a)) → X.IsClusterDart c t x := by
    rintro x (rfl | rfl | rfl)
    · exact hcl
    · exact ⟨c1, c2⟩
    · exact ⟨c3, c4⟩
  intro hext
  suffices H : ∀ x, X.IsExterior c t x → ¬ (x = a ∨ x = X.face a ∨ x = X.face (X.face a)) from
    H a hext (Or.inl rfl)
  intro x hx
  induction hx with
  | refl => exact fun h => ht (hF t h)
  | @tail x x' _ hstep ih =>
    obtain ⟨hx, hx', hs⟩ := hstep
    intro hP
    rcases hs with h | h | ⟨h, hnc⟩
    · apply ih
      have hxeq : x = X.face (X.face x') := by rw [← h]; exact (face_three hX hx).symm
      rcases hP with rfl | rfl | rfl
      · exact Or.inr (Or.inr hxeq)
      · exact Or.inl (hxeq.trans (face_three hX ha))
      · exact Or.inr (Or.inl (hxeq.trans (face_three hX hf)))
    · apply ih
      rcases hP with rfl | rfl | rfl
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
      · exact Or.inl (h.symm.trans (face_three hX ha))
    · have hcx := hF x' hP
      subst h
      exact hnc ⟨by have := hcx.2; rwa [hX.1.edge_edge _ hx] at this, hcx.1⟩

end Basic

/-! ### Balls -/

section Ball

variable {D : Type} {X : DartMap D Colour}

theorem reach_vertex (hX : X.IsWellFormed) : ∀ {n : ℕ} {x : D}, x ∈ X.reach n →
    X.vertex x ∈ X.reach n
  | 0, x, hx => by
    obtain ⟨hxd, ρ, hρ, k, hk⟩ := (mem_reach_zero X x).mp hx
    exact (mem_reach_zero X _).mpr ⟨hX.vertex_mem _ hxd, ρ, hρ, k + 1, by
      rw [Function.iterate_succ_apply', hk]⟩
  | n + 1, x, hx => by
    rcases (mem_reach_succ X n x).mp hx with hx | ⟨hxd, d', hd', k, hk⟩
    · exact (mem_reach_succ X n _).mpr (Or.inl (reach_vertex hX hx))
    · exact (mem_reach_succ X n _).mpr (Or.inr ⟨hX.vertex_mem _ hxd, d', hd', k + 1, by
        rw [Function.iterate_succ_apply', hk]⟩)

theorem reach_vertex_iterate (hX : X.IsWellFormed) {n : ℕ} {x : D} (hx : x ∈ X.reach n)
    (j : ℕ) : X.vertex^[j] x ∈ X.reach n := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact reach_vertex hX ih

theorem reach_edge (hX : X.IsWellFormed) {n : ℕ} {x : D} (hx : x ∈ X.reach n) :
    X.edge x ∈ X.reach (n + 1) :=
  (mem_reach_succ X n _).mpr (Or.inr ⟨hX.edge_mem _ (reach_subset_darts X n hx), x, hx, 0, rfl⟩)

theorem reach_face (hX : X.IsWellFormed) {n : ℕ} {x : D} (hx : x ∈ X.reach n) :
    X.face x ∈ X.reach (n + 1) :=
  reach_vertex hX (reach_edge hX hx)

theorem reach_mono {m n : ℕ} (h : m ≤ n) : X.reach m ⊆ X.reach n := by
  induction n, h using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ n _ ih => exact fun x hx => (mem_reach_succ X n x).mpr (Or.inl (ih hx))

theorem mem_ballDarts_of_reach {n R : ℕ} {x : D} (hx : x ∈ X.reach n) (h : n < R) :
    x ∈ X.ballDarts R :=
  (mem_ballDarts X R x).mpr ⟨reach_subset_darts X n hx, n, h, Or.inl hx⟩

theorem ball_vertex_iterate (hX : X.IsWellFormed) {n R : ℕ} {x : D} (hx : x ∈ X.reach n)
    (h : n < R) (j : ℕ) : (X.ball R).vertex^[j] x = X.vertex^[j] x :=
  iterate_firstReturn_eq_of_forall_mem j
    (fun i _ => mem_ballDarts_of_reach (reach_vertex_iterate hX hx i) h)

theorem ball_face (hX : X.IsWellFormed) {n R : ℕ} {x : D} (hx : x ∈ X.reach n)
    (h : n + 1 < R) : (X.ball R).face x = X.face x := by
  have := ball_vertex_iterate hX (reach_edge hX hx) h 1
  exact this

theorem walkStep_ball (hX : X.IsWellFormed) {Γ : Set D} {a b : D} (h : walkStep X Γ a b) :
    ∃ N, ∀ R ≥ N, walkStep (X.ball R) Γ a b := by
  obtain ⟨ha, hb, h⟩ := h
  obtain ⟨na, hna⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach ha)
  obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach hb)
  refine ⟨na + nb + 1, fun R hR => ⟨mem_ballDarts_of_reach hna (by omega),
    mem_ballDarts_of_reach hnb (by omega), ?_⟩⟩
  rcases h with h | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j, by rw [ball_vertex_iterate hX hna (by omega)]; exact hj⟩)
  · exact Or.inr (Or.inr ⟨j, by rw [ball_vertex_iterate hX hnb (by omega)]; exact hj⟩)

theorem walk_ball (hX : X.IsWellFormed) {Γ : Set D} {a b : D}
    (h : Relation.ReflTransGen (walkStep X Γ) a b) :
    ∃ N, ∀ R ≥ N, Relation.ReflTransGen (walkStep (X.ball R) Γ) a b := by
  induction h with
  | refl => exact ⟨0, fun _ _ => .refl⟩
  | tail _ hbc ih =>
    obtain ⟨N1, h1⟩ := ih
    obtain ⟨N2, h2⟩ := walkStep_ball hX hbc
    exact ⟨max N1 N2, fun R hR =>
      (h1 R (le_of_max_le_left hR)).tail (h2 R (le_of_max_le_right hR))⟩

end Ball

/-! ### Periodic interface walks -/

section Cycle

variable {D : Type} {X : DartMap D Colour}

/-- A periodic interface walk of period `p`. -/
structure IsCycle (X : DartMap D Colour) (d : ℕ → D) (p : ℕ) : Prop where
  pos : 0 < p
  per : ∀ k, d (k + p) = d k
  mem : ∀ k, d k ∈ X.darts
  white : ∀ k, X.deco (d k) = .white
  black : ∀ k, X.deco (X.edge (d k)) = .black
  next : ∀ k, d (k + 1) = X.interfaceNext (d k)
  inj : ∀ i j, i < p → j < p → d i = d j → i = j

/-- The darts of the interface triangles. -/
def triSet (X : DartMap D Colour) (d : ℕ → D) : Set D :=
  {x | ∃ k, x = d k ∨ x = X.face (d k) ∨ x = X.face (X.face (d k))}

variable {d : ℕ → D} {p : ℕ}

theorem cycle_mod (hc : IsCycle X d p) (k : ℕ) : d k = d (k % p) := by
  have h : ∀ q r, d (r + p * q) = d r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.mul_succ, ← Nat.add_assoc, hc.per, ih]
  conv_lhs => rw [← Nat.mod_add_div k p]
  exact h _ _

theorem cycle_edge_next (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    (X.interfaceLetter (d k) = .white ∧ X.edge (d (k + 1)) = X.face (d k)) ∨
      (X.interfaceLetter (d k) = .black ∧ X.edge (d (k + 1)) = X.face (X.face (d k))) := by
  have hf := face_mem hX.1 (hc.mem k)
  have hff := face_mem hX.1 hf
  by_cases hl : X.interfaceLetter (d k) = .white
  · left
    refine ⟨hl, ?_⟩
    rw [hc.next k]
    simp only [DartMap.interfaceNext, hl, ↓reduceIte]
    exact hX.1.edge_edge _ hf
  · right
    refine ⟨?_, ?_⟩
    · cases h : X.interfaceLetter (d k) with
      | white => exact (hl h).elim
      | black => rfl
    · rw [hc.next k]
      simp only [DartMap.interfaceNext, hl, ↓reduceIte]
      exact hX.1.edge_edge _ hff

theorem cycle_colours (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    X.deco (X.face (d k)) = .black ∧
      X.deco (X.face (X.face (d k))) = X.interfaceLetter (d k) ∧
      X.deco (X.edge (X.face (X.face (d k)))) = .white := by
  have hd := hc.mem k
  have hf := face_mem hX.1 hd
  exact ⟨(deco_face hX hd).trans (hc.black k), deco_face hX hf,
    (deco_edge_ff hX hd).trans (hc.white k)⟩

theorem not_gam_of_mono (hX : X.IsColTri) (hc : IsCycle X d p) {x : D}
    (hmono : X.deco x = X.deco (X.edge x)) : x ∉ gam X.edge d := by
  rintro ⟨k, rfl | rfl⟩
  · rw [hc.white k, hc.black k] at hmono
    cases hmono
  · rw [hX.1.edge_edge _ (hc.mem k), hc.white k, hc.black k] at hmono
    cases hmono

theorem gam_edge_mem (hX : X.IsColTri) (hc : IsCycle X d p) {x : D} (hx : x ∈ X.darts) :
    X.edge x ∈ gam X.edge d ↔ x ∈ gam X.edge d := by
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k, Or.inr (by rw [← hk, hX.1.edge_edge _ hx])⟩
    · exact ⟨k, Or.inl (edge_injOn hX.1 hx (hc.mem k) hk)⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inr rfl⟩
    · exact ⟨k, Or.inl (hX.1.edge_edge _ (hc.mem k))⟩

theorem third_not_gam (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    (X.interfaceLetter (d k) = .white → X.face (X.face (d k)) ∉ gam X.edge d ∧
        X.edge (X.face (X.face (d k))) ∉ gam X.edge d) ∧
      (X.interfaceLetter (d k) = .black → X.face (d k) ∉ gam X.edge d ∧
        X.edge (X.face (d k)) ∉ gam X.edge d) := by
  have hd := hc.mem k
  have hf := face_mem hX.1 hd
  have hff := face_mem hX.1 hf
  obtain ⟨c1, c2, c3⟩ := cycle_colours hX hc k
  constructor
  · intro hl
    have h1 : X.deco (X.face (X.face (d k))) = .white := c2.trans hl
    refine ⟨not_gam_of_mono hX hc (h1.trans c3.symm), not_gam_of_mono hX hc ?_⟩
    rw [hX.1.edge_edge _ hff, c3, h1]
  · intro hl
    have h1 : X.deco (X.edge (X.face (d k))) = .black := hl
    refine ⟨not_gam_of_mono hX hc (c1.trans h1.symm), not_gam_of_mono hX hc ?_⟩
    rw [hX.1.edge_edge _ hf, c1, h1]

theorem cycle_tri (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    (X.edge (d (k + 1)) = X.face (d k) ∧ X.face (X.face (d k)) ∉ gam X.edge d ∧
        X.edge (X.face (X.face (d k))) ∉ gam X.edge d) ∨
      (X.edge (d (k + 1)) = X.face (X.face (d k)) ∧ X.face (d k) ∉ gam X.edge d ∧
        X.edge (X.face (d k)) ∉ gam X.edge d) := by
  obtain ⟨hw, hb⟩ := third_not_gam hX hc k
  rcases cycle_edge_next hX hc k with ⟨hl, h⟩ | ⟨hl, h⟩
  · exact Or.inl ⟨h, hw hl⟩
  · exact Or.inr ⟨h, hb hl⟩

theorem face_mem_triSet (hX : X.IsColTri) (hc : IsCycle X d p) {x : D} (hx : x ∈ triSet X d) :
    X.face x ∈ triSet X d := by
  obtain ⟨k, rfl | rfl | rfl⟩ := hx
  · exact ⟨k, Or.inr (Or.inl rfl)⟩
  · exact ⟨k, Or.inr (Or.inr rfl)⟩
  · exact ⟨k, Or.inl (face_three hX (hc.mem k))⟩

theorem mem_triSet_of_face (hX : X.IsColTri) (hc : IsCycle X d p) {x : D} (hxd : x ∈ X.darts)
    (hx : X.face x ∈ triSet X d) : x ∈ triSet X d := by
  have h := face_mem_triSet hX hc (face_mem_triSet hX hc hx)
  rwa [face_three hX hxd] at h

theorem gam_subset_triSet (hX : X.IsColTri) (hc : IsCycle X d p) :
    gam X.edge d ⊆ triSet X d := by
  rintro x ⟨k, rfl | rfl⟩
  · exact ⟨k, Or.inl rfl⟩
  · obtain ⟨j, hj⟩ : ∃ j, d k = d (j + 1) := by
      cases k with
      | zero =>
        refine ⟨p - 1, ?_⟩
        rw [Nat.sub_add_cancel hc.pos]
        simpa using (hc.per 0).symm
      | succ k => exact ⟨k, rfl⟩
    rw [hj]
    rcases cycle_edge_next hX hc j with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨j, Or.inr (Or.inl h)⟩
    · exact ⟨j, Or.inr (Or.inr h)⟩

theorem walkStep_sameVertex (hX : X.IsWellFormed) {Γ : Set D} {a b : D} (ha : a ∈ X.darts)
    (h : X.SameVertex a b) : walkStep X Γ a b ∧ walkStep X Γ b a := by
  have hb := sameVertex_mem hX ha h
  exact ⟨⟨ha, hb, Or.inr (Or.inl h)⟩, ⟨hb, ha, Or.inr (Or.inr h)⟩⟩

theorem walkStep_edge (hX : X.IsWellFormed) {Γ : Set D} {a : D} (ha : a ∈ X.darts)
    (haΓ : a ∉ Γ) : walkStep X Γ a (X.edge a) :=
  ⟨ha, hX.edge_mem _ ha, Or.inl ⟨haΓ, rfl⟩⟩

theorem walk_symm (hX : X.IsColTri) (hc : IsCycle X d p) {a b : D}
    (h : Relation.ReflTransGen (walkStep X (gam X.edge d)) a b) :
    Relation.ReflTransGen (walkStep X (gam X.edge d)) b a := by
  refine reflTransGen_symm_of (fun x y hxy => ?_) h
  obtain ⟨hx, hy, h⟩ := hxy
  refine ⟨hy, hx, ?_⟩
  rcases h with ⟨hxΓ, rfl⟩ | h | h
  · exact Or.inl ⟨fun h' => hxΓ ((gam_edge_mem hX hc hx).mp h'), (hX.1.edge_edge x hx).symm⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem cycle_chain (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    Relation.ReflTransGen (walkStep X (gam X.edge d)) (d k) (d (k + 1)) ∧
      Relation.ReflTransGen (walkStep X (gam X.edge d)) (X.edge (d k)) (X.edge (d (k + 1))) := by
  have hd := hc.mem k
  have hf := face_mem hX.1 hd
  have hff := face_mem hX.1 hf
  have hed := hX.1.edge_mem _ hd
  obtain ⟨hwt, hbt⟩ := third_not_gam hX hc k
  rcases cycle_edge_next hX hc k with ⟨hl, h⟩ | ⟨hl, h⟩
  · obtain ⟨-, het⟩ := hwt hl
    have hd1 : d (k + 1) = X.edge (X.face (d k)) := by
      rw [← h, hX.1.edge_edge _ (hc.mem (k + 1))]
    constructor
    · have het_mem := hX.1.edge_mem _ hff
      have s1 : X.SameVertex (X.edge (X.face (X.face (d k)))) (d k) := ⟨1, vertex_edge_ff hX hd⟩
      have s2 : X.SameVertex (d (k + 1)) (X.face (X.face (d k))) := ⟨1, by rw [hd1]; rfl⟩
      have w1 := (walkStep_sameVertex (Γ := gam X.edge d) hX.1 het_mem s1).2
      have w2 : walkStep X (gam X.edge d) (X.edge (X.face (X.face (d k))))
          (X.face (X.face (d k))) := by
        have := walkStep_edge hX.1 het_mem het
        rwa [hX.1.edge_edge _ hff] at this
      have w3 := (walkStep_sameVertex (Γ := gam X.edge d) hX.1 (hc.mem _) s2).2
      exact ((Relation.ReflTransGen.single w1).tail w2).tail w3
    · have s : X.SameVertex (X.edge (d k)) (X.edge (d (k + 1))) := ⟨1, by rw [h]; rfl⟩
      exact .single (walkStep_sameVertex hX.1 hed s).1
  · obtain ⟨ht, -⟩ := hbt hl
    have hd1 : d (k + 1) = X.edge (X.face (X.face (d k))) := by
      rw [← h, hX.1.edge_edge _ (hc.mem (k + 1))]
    constructor
    · have s : X.SameVertex (d (k + 1)) (d k) := ⟨1, by rw [hd1]; exact vertex_edge_ff hX hd⟩
      exact .single (walkStep_sameVertex hX.1 (hc.mem _) s).2
    · have s1 : X.SameVertex (X.edge (d k)) (X.face (d k)) := ⟨1, rfl⟩
      have s2 : X.SameVertex (X.edge (X.face (d k))) (X.edge (d (k + 1))) :=
        ⟨1, by rw [h]; rfl⟩
      have w1 := (walkStep_sameVertex (Γ := gam X.edge d) hX.1 hed s1).1
      have w2 := walkStep_edge hX.1 hf ht
      have w3 := (walkStep_sameVertex (Γ := gam X.edge d) hX.1 (hX.1.edge_mem _ hf) s2).1
      exact ((Relation.ReflTransGen.single w1).tail w2).tail w3

theorem cycle_chain0 (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    Relation.ReflTransGen (walkStep X (gam X.edge d)) (d 0) (d k) ∧
      Relation.ReflTransGen (walkStep X (gam X.edge d)) (X.edge (d 0)) (X.edge (d k)) := by
  induction k with
  | zero => exact ⟨.refl, .refl⟩
  | succ k ih => exact ⟨ih.1.trans (cycle_chain hX hc k).1, ih.2.trans (cycle_chain hX hc k).2⟩

theorem whiteCluster_cycle (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    X.InCluster .white (d 0) (d k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [hc.next k]
    exact whiteCluster_next hX (hc.mem k) (hc.white k) ih

theorem blackCluster_cycle (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    X.InCluster .black (X.edge (d 0)) (X.edge (d k)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [hc.next k]
    exact blackCluster_next hX (hc.mem k) (hc.black k) ih

theorem whiteExterior_cycle (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    X.IsExterior .white (d 0) (d k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [hc.next k]
    exact whiteExterior_next hX (hc.mem k) (hc.black k) (hc.white 0) ih

theorem blackExterior_cycle (hX : X.IsColTri) (hc : IsCycle X d p) (k : ℕ) :
    X.IsExterior .black (X.edge (d 0)) (X.edge (d k)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [hc.next k]
    exact blackExterior_next hX (hc.mem k) (hc.white k) (hc.black 0) ih

/-- **Planarity.** The two ends of the root interface dart are not joined by a walk crossing no
edge of the interface. -/
theorem sep_X (hX : X.IsColTri) (hc : IsCycle X d p)
    (hpath : Relation.ReflTransGen (walkStep X (gam X.edge d)) (d 0) (X.edge (d 0))) : False := by
  obtain ⟨n0, hn0⟩ : ∃ n0, ∀ k, d k ∈ X.reach n0 := by
    have h : ∀ q, ∃ n0, ∀ k, k < q → d k ∈ X.reach n0 := by
      intro q
      induction q with
      | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | succ q ih =>
        obtain ⟨n1, h1⟩ := ih
        obtain ⟨n2, h2⟩ := Set.mem_iUnion.mp (hX.1.darts_subset_reach (hc.mem q))
        refine ⟨max n1 n2, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact reach_mono (le_max_left _ _) (h1 k hk)
        · exact reach_mono (le_max_right _ _) h2
    obtain ⟨n0, h0⟩ := h p
    refine ⟨n0, fun k => ?_⟩
    rw [cycle_mod hc k]
    exact h0 _ (Nat.mod_lt _ hc.pos)
  obtain ⟨N, hN⟩ := walk_ball hX.1 hpath
  obtain ⟨b, hb⟩ := hX.2.2.2 (max N (n0 + 4))
  have hd0 : ∀ k, d k ∈ X.ballDarts (max N (n0 + 4)) := fun k =>
    mem_ballDarts_of_reach (hn0 k) (by omega)
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · obtain ⟨-, hempty⟩ : (X.ball (max N (n0 + 4))).root = none ∧
        (X.ball (max N (n0 + 4))).darts = ∅ := hb
    have h0 : d 0 ∈ (X.ball (max N (n0 + 4))).darts := hd0 0
    rw [hempty] at h0
    exact h0
  · have hb' : (X.ball (max N (n0 + 4))).IsIsoToRaw (chosenRaw M) κ := hb
    have hf1 : ∀ k, (X.ball (max N (n0 + 4))).face (d k) = X.face (d k) := fun k =>
      ball_face hX.1 (hn0 k) (by omega)
    have hf2 : ∀ k, (X.ball (max N (n0 + 4))).face (X.face (d k)) = X.face (X.face (d k)) :=
      fun k => ball_face hX.1 (reach_face hX.1 (hn0 k)) (by omega)
    have hf3 : ∀ k, (X.ball (max N (n0 + 4))).face (X.face (X.face (d k))) =
        X.face (X.face (X.face (d k))) := fun k =>
      ball_face hX.1 (reach_face hX.1 (reach_face hX.1 (hn0 k))) (by omega)
    refine sep_of_isIsoToRaw hb' d hc.pos hc.per hd0 hc.inj ?_ ?_ ?_ ?_
      (hN _ (le_max_left _ _))
    · intro i j h
      have h' := congrArg X.deco h
      change X.deco (d i) = X.deco (X.edge (d j)) at h'
      rw [hc.white, hc.black] at h'
      cases h'
    · intro k
      rw [hf1, hf2, hf3]
      exact face_three hX (hc.mem k)
    · intro k
      rw [hf1, hf2]
      exact cycle_tri hX hc k
    · intro n h
      rw [ball_vertex_iterate hX.1 (hn0 0) (by omega)] at h
      have h1 := deco_vertex_iterate hX (hc.mem 0) n
      rw [h] at h1
      change X.deco (X.edge (d 0)) = X.deco (d 0) at h1
      rw [hc.black, hc.white] at h1
      cases h1

theorem walk_of_inCluster (hX : X.IsColTri) (hc : IsCycle X d p) {c : Colour} {t a : D}
    (h : X.InCluster c t a) : Relation.ReflTransGen (walkStep X (gam X.edge d)) t a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hx, hy, hs⟩ := hstep
    refine ih.tail ?_
    rcases hs with h | h | ⟨he, hxc, hyc⟩
    · exact (walkStep_sameVertex hX.1 hx ⟨1, h⟩).1
    · exact (walkStep_sameVertex hX.1 hy ⟨1, h⟩).2
    · rw [← he]
      exact walkStep_edge hX.1 hx (not_gam_of_mono hX hc (by rw [hxc, he, hyc]))

/-- Along an exterior walk, a dart is in an interface triangle or linked to `z`, provided the
crossings out of the interface triangles are linked to `z`. -/
theorem exterior_inv (hX : X.IsColTri) (hc : IsCycle X d p) {c : Colour} {t z : D}
    (ht : t ∈ triSet X d)
    (hcross : ∀ a ∈ triSet X d, a ∈ X.darts → ¬ X.IsClusterDart c t a →
      X.edge a ∉ triSet X d → Relation.ReflTransGen (walkStep X (gam X.edge d)) z (X.edge a))
    {e : D} (he : X.IsExterior c t e) :
    e ∈ triSet X d ∨ Relation.ReflTransGen (walkStep X (gam X.edge d)) z e := by
  induction he with
  | refl => exact Or.inl ht
  | @tail a a' _ hstep ih =>
    obtain ⟨ha, ha', hs⟩ := hstep
    by_cases ha'Ω : a' ∈ triSet X d
    · exact Or.inl ha'Ω
    right
    by_cases haΩ : a ∈ triSet X d
    · rcases hs with h | h | ⟨h, hnc⟩
      · exact absurd (h ▸ face_mem_triSet hX hc haΩ) ha'Ω
      · exact absurd (mem_triSet_of_face hX hc ha' (by rw [h]; exact haΩ)) ha'Ω
      · rw [← h]
        exact hcross a haΩ ha hnc (by rw [h]; exact ha'Ω)
    · have hw := ih.resolve_left haΩ
      have haΓ : a ∉ gam X.edge d := fun h => haΩ (gam_subset_triSet hX hc h)
      have ha'Γ : a' ∉ gam X.edge d := fun h => ha'Ω (gam_subset_triSet hX hc h)
      rcases hs with h | h | ⟨h, -⟩
      · subst h
        exact (hw.tail (walkStep_edge hX.1 ha haΓ)).tail
          (walkStep_sameVertex hX.1 (hX.1.edge_mem _ ha) ⟨1, rfl⟩).1
      · subst h
        have hea' : X.edge a' ∉ gam X.edge d := fun h => ha'Γ ((gam_edge_mem hX hc ha').mp h)
        have w1 := (walkStep_sameVertex (Γ := gam X.edge d) hX.1 (hX.1.edge_mem _ ha')
          (show X.SameVertex (X.edge a') (X.face a') from ⟨1, rfl⟩)).2
        have w2 := walkStep_edge hX.1 (hX.1.edge_mem _ ha') hea'
        rw [hX.1.edge_edge _ ha'] at w2
        exact (hw.tail w1).tail w2
      · subst h
        exact hw.tail (walkStep_edge hX.1 ha haΓ)

theorem hcross_white (hX : X.IsColTri) (hc : IsCycle X d p) :
    ∀ a ∈ triSet X d, a ∈ X.darts → ¬ X.IsClusterDart .white (d 0) a →
      X.edge a ∉ triSet X d →
      Relation.ReflTransGen (walkStep X (gam X.edge d)) (X.edge (d 0)) (X.edge a) := by
  rintro a ⟨k, rfl | rfl | rfl⟩ _ hnc heΩ
  · exact absurd (gam_subset_triSet hX hc ⟨k, Or.inr rfl⟩) heΩ
  · rcases cycle_edge_next hX hc k with ⟨-, h⟩ | ⟨-, h⟩
    · exfalso
      apply heΩ
      rw [← h, hX.1.edge_edge _ (hc.mem (k + 1))]
      exact ⟨k + 1, Or.inl rfl⟩
    · have hf := face_mem hX.1 (hc.mem k)
      have s : X.SameVertex (X.edge (X.face (d k))) (X.edge (d (k + 1))) := ⟨1, by rw [h]; rfl⟩
      exact (cycle_chain0 hX hc (k + 1)).2.tail
        (walkStep_sameVertex hX.1 (hX.1.edge_mem _ hf) s).2
  · rcases cycle_edge_next hX hc k with ⟨hl, -⟩ | ⟨-, h⟩
    · exact absurd (white_boundary_cluster hX (hc.mem k) (hc.white k) hl
        (whiteCluster_cycle hX hc k)) hnc
    · exfalso
      apply heΩ
      rw [← h, hX.1.edge_edge _ (hc.mem (k + 1))]
      exact ⟨k + 1, Or.inl rfl⟩

theorem hcross_black (hX : X.IsColTri) (hc : IsCycle X d p) :
    ∀ a ∈ triSet X d, a ∈ X.darts → ¬ X.IsClusterDart .black (X.edge (d 0)) a →
      X.edge a ∉ triSet X d →
      Relation.ReflTransGen (walkStep X (gam X.edge d)) (d 0) (X.edge a) := by
  rintro a ⟨k, rfl | rfl | rfl⟩ _ hnc heΩ
  · exact absurd (gam_subset_triSet hX hc ⟨k, Or.inr rfl⟩) heΩ
  · rcases cycle_edge_next hX hc k with ⟨-, h⟩ | ⟨hl, -⟩
    · exfalso
      apply heΩ
      rw [← h, hX.1.edge_edge _ (hc.mem (k + 1))]
      exact ⟨k + 1, Or.inl rfl⟩
    · exact absurd (black_boundary_cluster hX (hc.mem k) (hc.black k) hl
        (blackCluster_cycle hX hc k)) hnc
  · rcases cycle_edge_next hX hc k with ⟨-, -⟩ | ⟨-, h⟩
    · have hff := face_mem hX.1 (face_mem hX.1 (hc.mem k))
      have s : X.SameVertex (X.edge (X.face (X.face (d k)))) (d k) :=
        ⟨1, vertex_edge_ff hX (hc.mem k)⟩
      exact (cycle_chain0 hX hc k).1.tail (walkStep_sameVertex hX.1 (hX.1.edge_mem _ hff) s).2
    · exfalso
      apply heΩ
      rw [← h, hX.1.edge_edge _ (hc.mem (k + 1))]
      exact ⟨k + 1, Or.inl rfl⟩

theorem not_mem_triSet (hX : X.IsColTri) (hc : IsCycle X d p) {e : D}
    (hew : X.deco e = .white) (heb : X.deco (X.edge e) = .black) (hne : ∀ k, d k ≠ e) :
    e ∉ triSet X d := by
  rintro ⟨k, h | h | h⟩
  · exact hne k h.symm
  · rw [h, (cycle_colours hX hc k).1] at hew
    cases hew
  · rw [h, (cycle_colours hX hc k).2.2] at heb
    cases heb

/-- An exterior white-to-black dart with white end in the white cluster is on the interface. -/
theorem mem_cycle_white (hX : X.IsColTri) (hc : IsCycle X d p) {e : D}
    (hew : X.deco e = .white) (heb : X.deco (X.edge e) = .black)
    (hcl : X.InCluster .white (d 0) e) (hext : X.IsExterior .white (d 0) e) : ∃ k, d k = e := by
  by_contra hne
  have hne' : ∀ k, d k ≠ e := fun k h => hne ⟨k, h⟩
  have heΩ := not_mem_triSet hX hc hew heb hne'
  have h1 := (exterior_inv hX hc (gam_subset_triSet hX hc ⟨0, Or.inl rfl⟩)
    (hcross_white hX hc) hext).resolve_left heΩ
  have h2 := walk_of_inCluster hX hc hcl
  exact sep_X hX hc (h2.trans (walk_symm hX hc h1))

/-- An exterior white-to-black dart with black end in the black cluster is on the interface. -/
theorem mem_cycle_black (hX : X.IsColTri) (hc : IsCycle X d p) {e : D} (he : e ∈ X.darts)
    (hew : X.deco e = .white) (heb : X.deco (X.edge e) = .black)
    (hcl : X.InCluster .black (X.edge (d 0)) (X.edge e))
    (hext : X.IsExterior .black (X.edge (d 0)) e) : ∃ k, d k = e := by
  by_contra hne
  have hne' : ∀ k, d k ≠ e := fun k h => hne ⟨k, h⟩
  have heΩ := not_mem_triSet hX hc hew heb hne'
  have h1 := (exterior_inv hX hc (gam_subset_triSet hX hc ⟨0, Or.inr rfl⟩)
    (hcross_black hX hc) hext).resolve_left heΩ
  have heΓ : e ∉ gam X.edge d := fun h => heΩ (gam_subset_triSet hX hc h)
  have h1' := h1.tail (walkStep_edge hX.1 he heΓ)
  have h2 := walk_of_inCluster hX hc hcl
  exact sep_X hX hc (h1'.trans (walk_symm hX hc h2))

theorem interface_iterates (hX : X.IsColTri) (hn : X.IsNice) {ρ : D} (hρ : X.root = some ρ)
    (n : ℕ) :
    X.interfaceNext^[n] ρ ∈ X.darts ∧ X.deco (X.interfaceNext^[n] ρ) = .white ∧
      X.deco (X.edge (X.interfaceNext^[n] ρ)) = .black := by
  induction n with
  | zero => exact nice_root hn hρ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact DartMap.interfaceNext_mem hX ih.1 ih.2.1 ih.2.2

theorem isCycle_iterate (hX : X.IsColTri) (hn : X.IsNice) {ρ : D} (hρ : X.root = some ρ)
    (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ) :
    IsCycle X (fun k => X.interfaceNext^[k] ρ) (Function.minimalPeriod X.interfaceNext ρ) := by
  refine ⟨hfin, fun k => ?_, fun k => (interface_iterates hX hn hρ k).1,
    fun k => (interface_iterates hX hn hρ k).2.1, fun k => (interface_iterates hX hn hρ k).2.2,
    fun k => ?_, fun i j hi hj h => Function.iterate_injOn_Iio_minimalPeriod hi hj h⟩
  · show X.interfaceNext^[k + Function.minimalPeriod X.interfaceNext ρ] ρ =
      X.interfaceNext^[k] ρ
    rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]
  · show X.interfaceNext^[k + 1] ρ = X.interfaceNext (X.interfaceNext^[k] ρ)
    exact Function.iterate_succ_apply' _ _ _

theorem count_map_range (f : ℕ → Colour) (c : Colour) (n : ℕ) :
    ((List.range n).map f).count c = ((Finset.range n).filter (fun k => f k = c)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : f n = c
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]

end Cycle

end PercolationLooptrees.Proofs.InterfaceCount

namespace PercolationLooptrees

namespace DartMap

open Proofs.InterfaceCount

variable {D : Type} {X : DartMap D Colour}

/-- The darts of the root interface (the first period of the walk). -/
theorem exteriorWhiteHullDarts_eq (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ) (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ) :
    {d | d ∈ X.hullDarts .white ρ ∧ X.IsExterior .white ρ d} =
      (fun k => X.face (X.face (X.interfaceNext^[k] ρ))) ''
        {k | k < Function.minimalPeriod X.interfaceNext ρ ∧
          X.interfaceLetter (X.interfaceNext^[k] ρ) = .white} := by
  have hc := isCycle_iterate hX hn hρ hfin
  have hρw : X.deco ρ = .white := hc.white 0
  have hρb : X.deco (X.edge ρ) = .black := hc.black 0
  ext a
  constructor
  · rintro ⟨⟨ha, hcl | hne⟩, hext⟩
    swap
    · exact absurd hext hne
    have hwa : X.deco a = .white := deco_of_inCluster hX hρw hcl.1
    have hwea : X.deco (X.edge a) = .white := deco_of_inCluster hX hρw hcl.2
    have hnt : ¬ X.IsClusterDart .white ρ ρ := fun h => by
      have := deco_of_inCluster hX hρw h.2
      rw [hρb] at this
      cases this
    cases hz : X.deco (X.face (X.face a)) with
    | white => exact absurd hext (not_exterior_of_mono hX hρw hnt ha hcl hz)
    | black =>
      have hf := face_mem hX.1 ha
      have hef : X.deco (X.face a) = .white := (deco_face hX ha).trans hwea
      have hbf : X.deco (X.edge (X.face a)) = .black := (deco_face hX hf).symm.trans hz
      have hclf : X.InCluster .white ρ (X.face a) :=
        hcl.2.tail ⟨hX.1.edge_mem _ ha, hf, Or.inl rfl⟩
      have hextf : X.IsExterior .white ρ (X.face a) := exterior_face hX ha hext
      obtain ⟨k, hk⟩ := mem_cycle_white hX hc hef hbf hclf hextf
      have hk' : X.interfaceNext^[k] ρ = X.face a := hk
      refine ⟨k % Function.minimalPeriod X.interfaceNext ρ, ⟨Nat.mod_lt _ hfin, ?_⟩, ?_⟩
      · show X.deco (X.edge (X.face (X.interfaceNext^[k % Function.minimalPeriod
          X.interfaceNext ρ] ρ))) = .white
        rw [Function.iterate_mod_minimalPeriod_eq, hk', deco_edge_ff hX ha]
        exact hwa
      · show X.face (X.face (X.interfaceNext^[k % Function.minimalPeriod X.interfaceNext ρ] ρ)) = a
        rw [Function.iterate_mod_minimalPeriod_eq, hk', face_three hX ha]
  · rintro ⟨k, ⟨-, hl⟩, rfl⟩
    have hd : X.interfaceNext^[k] ρ ∈ X.darts := hc.mem k
    refine ⟨⟨face_mem hX.1 (face_mem hX.1 hd), Or.inl ?_⟩, ?_⟩
    · exact white_boundary_cluster hX hd (hc.white k) hl (whiteCluster_cycle hX hc k)
    · exact exterior_face hX (face_mem hX.1 hd) (exterior_face hX hd (whiteExterior_cycle hX hc k))

/-- The darts of the black boundary along the root interface. -/
theorem exteriorBlackHullDarts_eq (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ) (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ) :
    {d | d ∈ X.hullDarts .black (X.edge ρ) ∧ X.IsExterior .black (X.edge ρ) d} =
      (fun k => X.face (X.interfaceNext^[k] ρ)) ''
        {k | k < Function.minimalPeriod X.interfaceNext ρ ∧
          X.interfaceLetter (X.interfaceNext^[k] ρ) = .black} := by
  have hc := isCycle_iterate hX hn hρ hfin
  have hρd : ρ ∈ X.darts := hc.mem 0
  have hρw : X.deco ρ = .white := hc.white 0
  have hρb : X.deco (X.edge ρ) = .black := hc.black 0
  ext a
  constructor
  · rintro ⟨⟨ha, hcl | hne⟩, hext⟩
    swap
    · exact absurd hext hne
    have hba : X.deco a = .black := deco_of_inCluster hX hρb hcl.1
    have hbea : X.deco (X.edge a) = .black := deco_of_inCluster hX hρb hcl.2
    have hnt : ¬ X.IsClusterDart .black (X.edge ρ) (X.edge ρ) := fun h => by
      have := deco_of_inCluster hX hρb h.2
      rw [hX.1.edge_edge _ hρd, hρw] at this
      cases this
    cases hz : X.deco (X.face (X.face a)) with
    | black => exact absurd hext (not_exterior_of_mono hX hρb hnt ha hcl hz)
    | white =>
      have hf := face_mem hX.1 ha
      have hff := face_mem hX.1 hf
      have hbe : X.deco (X.edge (X.face (X.face a))) = .black := (deco_edge_ff hX ha).trans hba
      have hcle : X.InCluster .black (X.edge ρ) (X.edge (X.face (X.face a))) :=
        hcl.1.tail ⟨ha, hX.1.edge_mem _ hff, Or.inr (Or.inl (vertex_edge_ff hX ha))⟩
      have hexte : X.IsExterior .black (X.edge ρ) (X.face (X.face a)) :=
        exterior_face hX hf (exterior_face hX ha hext)
      obtain ⟨k, hk⟩ := mem_cycle_black hX hc hff hz hbe hcle hexte
      have hk' : X.interfaceNext^[k] ρ = X.face (X.face a) := hk
      refine ⟨k % Function.minimalPeriod X.interfaceNext ρ, ⟨Nat.mod_lt _ hfin, ?_⟩, ?_⟩
      · show X.deco (X.edge (X.face (X.interfaceNext^[k % Function.minimalPeriod
          X.interfaceNext ρ] ρ))) = .black
        rw [Function.iterate_mod_minimalPeriod_eq, hk', face_three hX ha]
        exact hbea
      · show X.face (X.interfaceNext^[k % Function.minimalPeriod X.interfaceNext ρ] ρ) = a
        rw [Function.iterate_mod_minimalPeriod_eq, hk', face_three hX ha]
  · rintro ⟨k, ⟨-, hl⟩, rfl⟩
    have hd : X.interfaceNext^[k] ρ ∈ X.darts := hc.mem k
    refine ⟨⟨face_mem hX.1 hd, Or.inl ?_⟩, ?_⟩
    · exact black_boundary_cluster hX hd (hc.black k) hl (blackCluster_cycle hX hc k)
    · exact exterior_face hX hd
        (exterior_cross_to_d hX hd (hc.white k) hρb (blackExterior_cycle hX hc k))

/-- **IF-3.** On a finite interface, the letters of the necklace word count the perimeters. -/
theorem necklaceWord_count (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ) (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ) :
    ((X.necklaceWord.count .white : ℕ) : ℕ∞) = X.whitePerimeter ∧
      ((X.necklaceWord.count .black : ℕ) : ℕ∞) = X.blackPerimeter := by
  have hc := isCycle_iterate hX hn hρ hfin
  have hword : X.necklaceWord = (List.range (Function.minimalPeriod X.interfaceNext ρ)).map
      (fun k => X.interfaceLetter (X.interfaceNext^[k] ρ)) := by
    simp only [DartMap.necklaceWord, hρ]
  have hinjW : Set.InjOn (fun k => X.face (X.face (X.interfaceNext^[k] ρ)))
      {k | k < Function.minimalPeriod X.interfaceNext ρ ∧
        X.interfaceLetter (X.interfaceNext^[k] ρ) = .white} := by
    intro i hi j hj h
    have h' := face_injOn hX.1 (face_mem hX.1 (hc.mem i)) (face_mem hX.1 (hc.mem j)) h
    exact hc.inj i j hi.1 hj.1 (face_injOn hX.1 (hc.mem i) (hc.mem j) h')
  have hinjB : Set.InjOn (fun k => X.face (X.interfaceNext^[k] ρ))
      {k | k < Function.minimalPeriod X.interfaceNext ρ ∧
        X.interfaceLetter (X.interfaceNext^[k] ρ) = .black} := by
    intro i hi j hj h
    exact hc.inj i j hi.1 hj.1 (face_injOn hX.1 (hc.mem i) (hc.mem j) h)
  constructor
  · simp only [DartMap.whitePerimeter, hρ, DartMap.hullPerimeterAt]
    rw [exteriorWhiteHullDarts_eq hX hn hρ hfin, hinjW.encard_image, hword, count_map_range,
      ← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext k
    simp
  · simp only [DartMap.blackPerimeter, hρ, DartMap.hullPerimeterAt]
    rw [exteriorBlackHullDarts_eq hX hn hρ hfin, hinjB.encard_image, hword, count_map_range,
      ← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext k
    simp

/-- IF-4 + IF-3: a finite hull or perimeter makes both perimeters finite. -/
theorem perimeters_ne_top (hX : X.IsColTri) (hn : X.IsNice)
    (hfin : X.whiteHull.darts.Finite ∨ X.blackHull.darts.Finite ∨ X.whitePerimeter ≠ ⊤ ∨
      X.blackPerimeter ≠ ⊤) :
    X.whitePerimeter ≠ ⊤ ∧ X.blackPerimeter ≠ ⊤ := by
  have hn' := hn
  obtain ⟨ρ, hρ, -⟩ := hn'
  have hp := interface_periodic hX hn hρ hfin
  obtain ⟨hw, hb⟩ := necklaceWord_count hX hn hρ hp
  refine ⟨?_, ?_⟩
  · rw [← hw]; exact ENat.natCast_ne_top _
  · rw [← hb]; exact ENat.natCast_ne_top _

end DartMap

end PercolationLooptrees
