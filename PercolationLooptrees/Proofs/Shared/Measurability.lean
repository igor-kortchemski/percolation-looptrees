module

public import PercolationLooptrees.Defs.Percolation
public import PercolationLooptrees.Proofs.Shared.DartMapIso
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.Finset.Sort

/-!
# Measurability on `DartMap ℕ α` (MS-2 core)

The σ-algebra on dart maps with darts `ℕ` is the coarsest one making the coordinates measurable:
membership of each dart, the edge map, the rotation, the decoration and the root, i.e. the maps
`ℕ → Prop`, `ℕ → ℕ`, `ℕ → ℕ`, `ℕ → α`, `ℕ → Prop` with their product σ-algebras (`Prop` and `ℕ`
are discrete). Every notion used for the hulls of Section 2.2 of the paper is a countable Boolean
combination of coordinate conditions:

* iterates of the rotation are measurable functions of the map (induction on the number of steps);
* `Relation.ReflTransGen` (clusters, exterior) is a union over the lengths of the paths (`relPow`);
* first returns, minimal periods and `Nat.findGreatest` are finite combinations of conditions on
  iterates;
* `Set.Finite` and `Set.encard` are unions over enumerations `Fin k → ℕ`;
* `IsIsoTo b` is a union over the labellings `Fin (2 * m) → ℕ` of the darts of `b`, and
  `classify` is determined by `IsIsoTo` (rigidity, `DartMap.classify_eq_of_isIsoTo`).

The colours carry the discrete σ-algebra (global instances, declared only in this module).
-/

@[expose] public section

noncomputable section

open BGW.RandomMaps

namespace PercolationLooptrees

/-! ### Colours -/

instance : Fintype Colour :=
  Fintype.ofEquiv Bool
    { toFun := fun b => cond b Colour.white Colour.black
      invFun := fun c => match c with
        | .white => true
        | .black => false
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun c => by cases c <;> rfl }

instance : MeasurableSpace Colour := ⊤

instance : DiscreteMeasurableSpace Colour := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-! ### The σ-algebra on dart maps with darts `ℕ` -/

/-- Coordinates: membership, edge, rotation, decoration, root. -/
instance DartMap.measurableSpaceNat {α : Type} [MeasurableSpace α] :
    MeasurableSpace (DartMap ℕ α) :=
  MeasurableSpace.comap (fun X : DartMap ℕ α => ((fun n => n ∈ X.darts), X.edge, X.vertex, X.deco,
    (fun n => X.root = some n))) inferInstance

namespace Proofs.Measurability

/-! ### Measurable predicates -/

section Combinators

variable {β : Type*} [MeasurableSpace β]

theorem mCongr {p q : β → Prop} (h : ∀ x, p x ↔ q x) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x} := by
  have e : {x | p x} = {x | q x} := Set.ext h
  rw [e]
  exact hq

theorem mConst (p : Prop) : MeasurableSet {_x : β | p} := by
  by_cases hp : p
  · have e : {_x : β | p} = Set.univ := Set.ext fun _ => iff_true_intro hp
    rw [e]
    exact MeasurableSet.univ
  · have e : {_x : β | p} = ∅ := Set.ext fun _ => iff_false_intro hp
    rw [e]
    exact MeasurableSet.empty

theorem mAnd {p q : β → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} :=
  hp.inter hq

theorem mOr {p q : β → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∨ q x} :=
  hp.union hq

theorem mNot {p : β → Prop} (hp : MeasurableSet {x | p x}) : MeasurableSet {x | ¬ p x} :=
  hp.compl

theorem mImp {p q : β → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x → q x} :=
  mCongr (fun _ => imp_iff_not_or) (mOr (mNot hp) hq)

theorem mIff {p q : β → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ↔ q x} :=
  mCongr (fun _ => iff_iff_implies_and_implies) (mAnd (mImp hp hq) (mImp hq hp))

theorem mExists {ι : Sort*} [Countable ι] {p : ι → β → Prop}
    (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∃ i, p i x} := by
  have e : {x | ∃ i, p i x} = ⋃ i, {x | p i x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [e]
  exact MeasurableSet.iUnion h

theorem mForall {ι : Sort*} [Countable ι] {p : ι → β → Prop}
    (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i, p i x} := by
  have e : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iInter h

theorem mEqC {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ] {f : β → γ}
    (hf : Measurable f) (c : γ) : MeasurableSet {x | f x = c} :=
  hf (measurableSet_singleton c)

/-- Substitution of a measurable function with countable discrete values. -/
theorem mSubst {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]
    {f : β → γ} (hf : Measurable f) {P : γ → β → Prop} (hP : ∀ c, MeasurableSet {x | P c x}) :
    MeasurableSet {x | P (f x) x} := by
  have e : ∀ x, P (f x) x ↔ ∃ c, f x = c ∧ P c x := fun x =>
    ⟨fun h => ⟨f x, rfl, h⟩, fun ⟨c, hc, h⟩ => by subst hc; exact h⟩
  exact mCongr e (mExists fun c => mAnd (mEqC hf c) (hP c))

theorem mEq {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]
    {f g : β → γ} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
  mSubst hg (P := fun c x => f x = c) fun c => mEqC hf c

theorem measurable_of_measurableSet_eq {γ : Type*} [MeasurableSpace γ] [Countable γ]
    {f : β → γ} (h : ∀ c, MeasurableSet {x | f x = c}) : Measurable f := by
  intro s _
  have e : ∀ x, f x ∈ s ↔ ∃ c, c ∈ s ∧ f x = c := fun x =>
    ⟨fun hx => ⟨f x, hx, rfl⟩, fun ⟨c, hc, hxc⟩ => by subst hxc; exact hc⟩
  exact mCongr e (mExists fun c => mAnd (mConst _) (h c))

/-- Evaluation of a measurable family at a measurable index with countable discrete values. -/
theorem measurable_apply_of {γ δ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [Countable γ] [MeasurableSpace δ] {G : β → γ → δ} (hG : ∀ c, Measurable fun x => G x c)
    {f : β → γ} (hf : Measurable f) : Measurable fun x => G x (f x) := by
  intro s hs
  exact mSubst hf (P := fun c x => G x c ∈ s) fun c => hG c hs

theorem measurable_iterate_of {f : β → ℕ → ℕ} (hf : ∀ n, Measurable fun x => f x n) (k : ℕ)
    {g : β → ℕ} (hg : Measurable g) : Measurable fun x => (f x)^[k] (g x) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    have e : (fun x => (f x)^[k + 1] (g x)) = fun x => f x ((f x)^[k] (g x)) := by
      funext x
      rw [Function.iterate_succ_apply']
    rw [e]
    exact measurable_apply_of hf ih

end Combinators

/-! ### First returns, minimal periods, `Nat.findGreatest` -/

theorem firstReturn_eq_iff {f : ℕ → ℕ} {S : Set ℕ} {d y : ℕ} :
    firstReturn f S d = y ↔
      (∃ k, f^[k + 1] d = y ∧ f^[k + 1] d ∈ S ∧ ∀ j, j < k → ¬ f^[j + 1] d ∈ S) ∨
        ((∀ k, ¬ f^[k + 1] d ∈ S) ∧ d = y) := by
  classical
  unfold firstReturn
  split_ifs with h
  · constructor
    · intro hy
      exact Or.inl ⟨Nat.find h, hy, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
    · rintro (⟨k, hk, hkS, hmin⟩ | ⟨hno, -⟩)
      · have hfind : Nat.find h = k := (Nat.find_eq_iff h).mpr ⟨hkS, fun j hj => hmin j hj⟩
        subst hfind
        exact hk
      · obtain ⟨k, hk⟩ := h
        exact absurd hk (hno k)
  · constructor
    · intro hy
      exact Or.inr ⟨fun k hk => h ⟨k, hk⟩, hy⟩
    · rintro (⟨k, -, hkS, -⟩ | ⟨-, hy⟩)
      · exact (h ⟨k, hkS⟩).elim
      · exact hy

theorem measurable_firstReturn_of {β : Type*} [MeasurableSpace β] {f : β → ℕ → ℕ}
    (hf : ∀ n, Measurable fun x => f x n) {S : β → Set ℕ}
    (hS : ∀ n, MeasurableSet {x | n ∈ S x}) (d : ℕ) :
    Measurable fun x => firstReturn (f x) (S x) d := by
  apply measurable_of_measurableSet_eq
  intro y
  have hit (k : ℕ) : Measurable fun x => (f x)^[k] d :=
    measurable_iterate_of hf k (g := fun _ => d) measurable_const
  have hmem (k : ℕ) : MeasurableSet {x | (f x)^[k] d ∈ S x} :=
    mSubst (hit k) (P := fun n x => n ∈ S x) hS
  have e : ∀ x, firstReturn (f x) (S x) d = y ↔
      ((∃ k, (f x)^[k + 1] d = y ∧ (f x)^[k + 1] d ∈ S x ∧
          ∀ j, j < k → ¬ (f x)^[j + 1] d ∈ S x) ∨
        ((∀ k, ¬ (f x)^[k + 1] d ∈ S x) ∧ d = y)) := fun x => firstReturn_eq_iff
  exact mCongr e (mOr (mExists fun k => mAnd (mEqC (hit (k + 1)) y)
      (mAnd (hmem (k + 1)) (mForall fun j => mImp (mConst _) (mNot (hmem (j + 1))))))
    (mAnd (mForall fun k => mNot (hmem (k + 1))) (mConst _)))

theorem minimalPeriod_eq_iff {f : ℕ → ℕ} {x k : ℕ} :
    Function.minimalPeriod f x = k ↔
      (0 < k ∧ f^[k] x = x ∧ ∀ j, 0 < j → j < k → ¬ f^[j] x = x) ∨
        (k = 0 ∧ ∀ j, 0 < j → ¬ f^[j] x = x) := by
  have hper : ∀ j, 0 < j → f^[j] x = x → 0 < Function.minimalPeriod f x := fun j hj hjx =>
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mem_periodicPts.mpr ⟨j, hj, hjx⟩)
  have hfix : f^[Function.minimalPeriod f x] x = x := Function.iterate_minimalPeriod
  have hinj : ∀ j, 0 < j → j < Function.minimalPeriod f x → ¬ f^[j] x = x := by
    intro j hj hjk hjx
    have h0 : (0 : ℕ) < Function.minimalPeriod f x := lt_trans hj hjk
    have hj0 : j = 0 := Function.iterate_injOn_Iio_minimalPeriod hjk h0 (by simpa using hjx)
    omega
  constructor
  · rintro rfl
    rcases Nat.eq_zero_or_pos (Function.minimalPeriod f x) with h0 | h0
    · exact Or.inr ⟨h0, fun j hj hjx => absurd (hper j hj hjx) (by omega)⟩
    · exact Or.inl ⟨h0, hfix, hinj⟩
  · rintro (⟨hk, hkx, hmin⟩ | ⟨rfl, hno⟩)
    · have hpos := hper k hk hkx
      rcases lt_trichotomy (Function.minimalPeriod f x) k with hlt | heq | hgt
      · exact absurd hfix (hmin _ hpos hlt)
      · exact heq
      · exact absurd hkx (hinj k hk hgt)
    · rcases Nat.eq_zero_or_pos (Function.minimalPeriod f x) with h0 | h0
      · exact h0
      · exact absurd hfix (hno _ h0)

theorem measurable_findGreatest_of {β : Type*} [MeasurableSpace β] {P : β → ℕ → Prop}
    {inst : ∀ x, DecidablePred (P x)} (hP : ∀ j, MeasurableSet {x | P x j}) {N : β → ℕ}
    (hN : Measurable N) : Measurable fun x => @Nat.findGreatest (P x) (inst x) (N x) := by
  have hconst : ∀ n, Measurable fun x => @Nat.findGreatest (P x) (inst x) n := by
    intro n
    induction n with
    | zero =>
      have e : (fun x => @Nat.findGreatest (P x) (inst x) 0) = fun _ => 0 :=
        funext fun x => Nat.findGreatest_zero
      rw [e]
      exact measurable_const
    | succ n ih =>
      apply measurable_of_measurableSet_eq
      intro y
      have e : ∀ x, @Nat.findGreatest (P x) (inst x) (n + 1) = y ↔
          ((P x (n + 1) ∧ n + 1 = y) ∨
            (¬ P x (n + 1) ∧ @Nat.findGreatest (P x) (inst x) n = y)) := by
        intro x
        rw [Nat.findGreatest_succ]
        split_ifs with h
        · exact ⟨fun e => Or.inl ⟨h, e⟩, fun e => e.elim (fun e => e.2) (fun e => absurd h e.1)⟩
        · exact ⟨fun e => Or.inr ⟨h, e⟩, fun e => e.elim (fun e => absurd e.1 h) (fun e => e.2)⟩
      exact mCongr e (mOr (mAnd (hP (n + 1)) (mConst _)) (mAnd (mNot (hP (n + 1))) (mEqC ih y)))
  exact measurable_apply_of hconst hN

/-! ### Paths of a relation -/

/-- `relPow R n a b`: there is an `R`-path of length `n` from `a` to `b`. -/
def relPow {D : Type} (R : D → D → Prop) : ℕ → D → D → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, relPow R n a c ∧ R c b

theorem reflTransGen_iff_exists_relPow {D : Type} {R : D → D → Prop} {a b : D} :
    Relation.ReflTransGen R a b ↔ ∃ n, relPow R n a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, (rfl : a = a)⟩
    | tail _ hcb ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, (⟨_, hn, hcb⟩ : ∃ c, relPow R n a c ∧ R c _)⟩
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero =>
      have hab : a = b := hn
      subst hab
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨c, hc, hcb⟩ := hn
      exact (ih hc).tail hcb

theorem measurableSet_relPow {β : Type*} [MeasurableSpace β] {R : β → ℕ → ℕ → Prop}
    (hR : ∀ a b, MeasurableSet {x | R x a b}) (n a b : ℕ) :
    MeasurableSet {x | relPow (R x) n a b} := by
  induction n generalizing b with
  | zero =>
    show MeasurableSet {_x : β | a = b}
    exact mConst _
  | succ n ih =>
    show MeasurableSet {x | ∃ c, relPow (R x) n a c ∧ R x c b}
    exact mExists fun c => mAnd (ih c) (hR c b)

/-! ### Finiteness and cardinality of sets of darts -/

theorem exists_injective_fin_range_eq {S : Set ℕ} (h : S.Finite) :
    ∃ g : Fin h.toFinset.card → ℕ, Function.Injective g ∧ Set.range g = S :=
  ⟨h.toFinset.orderEmbOfFin rfl, RelEmbedding.injective _,
    by rw [Finset.range_orderEmbOfFin, h.coe_toFinset]⟩

theorem finite_iff_exists_fin {S : Set ℕ} :
    S.Finite ↔ ∃ k, ∃ g : Fin k → ℕ, ∀ n, n ∈ S ↔ ∃ i, g i = n := by
  constructor
  · intro h
    obtain ⟨g, -, hrange⟩ := exists_injective_fin_range_eq h
    exact ⟨_, g, fun n => (Set.ext_iff.mp hrange.symm n).trans Set.mem_range⟩
  · rintro ⟨k, g, hS⟩
    have e : S = Set.range g := Set.ext fun n => (hS n).trans Set.mem_range.symm
    rw [e]
    exact Set.finite_range g

theorem encard_eq_coe_iff_exists {S : Set ℕ} {k : ℕ} :
    S.encard = k ↔ ∃ g : Fin k → ℕ, Function.Injective g ∧ ∀ n, n ∈ S ↔ ∃ i, g i = n := by
  constructor
  · intro h
    have hfin : S.Finite := Set.encard_ne_top_iff.mp (by rw [h]; exact ENat.natCast_ne_top k)
    have hcard : hfin.toFinset.card = k := by
      have h' := hfin.encard_eq_coe_toFinset_card
      rw [h] at h'
      exact_mod_cast h'.symm
    obtain ⟨g, hg, hrange⟩ := exists_injective_fin_range_eq hfin
    subst hcard
    exact ⟨g, hg, fun n => (Set.ext_iff.mp hrange.symm n).trans Set.mem_range⟩
  · rintro ⟨g, hg, hS⟩
    have e : S = ↑(Finset.univ.image g) := by
      ext n
      rw [hS n]
      simp
    rw [e, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hg,
      Finset.card_univ, Fintype.card_fin]

theorem encard_eq_top_iff_not_finite {S : Set ℕ} : S.encard = ⊤ ↔ ¬ S.Finite := by
  rw [← Set.encard_ne_top_iff, not_not]

theorem measurableSet_setFinite {β : Type*} [MeasurableSpace β] {S : β → Set ℕ}
    (hS : ∀ n, MeasurableSet {x | n ∈ S x}) : MeasurableSet {x | (S x).Finite} :=
  mCongr (fun x => finite_iff_exists_fin (S := S x))
    (mExists fun _ => mExists fun _ => mForall fun n => mIff (hS n) (mConst _))

theorem measurableSet_encard_eq_of {β : Type*} [MeasurableSpace β] {S : β → Set ℕ}
    (hS : ∀ n, MeasurableSet {x | n ∈ S x}) (m : ℕ∞) : MeasurableSet {x | (S x).encard = m} := by
  induction m using ENat.recTopCoe with
  | top =>
    exact mCongr (fun x => encard_eq_top_iff_not_finite (S := S x))
      (mNot (measurableSet_setFinite hS))
  | coe k =>
    exact mCongr (fun x => encard_eq_coe_iff_exists (S := S x) (k := k))
      (mExists fun g => mAnd (mConst _) (mForall fun n => mIff (hS n) (mConst _)))

/-! ### Coordinates -/

section Coordinates

variable {α : Type} [MeasurableSpace α]

theorem measurable_coord : Measurable (fun X : DartMap ℕ α => ((fun n => n ∈ X.darts), X.edge,
    X.vertex, X.deco, (fun n => X.root = some n))) :=
  Measurable.of_comap_le le_rfl

theorem measurableSet_mem_darts (n : ℕ) : MeasurableSet {X : DartMap ℕ α | n ∈ X.darts} :=
  measurableSet_setOfPred.mpr ((measurable_pi_apply n).comp (measurable_fst.comp measurable_coord))

theorem measurable_edge_apply (n : ℕ) : Measurable fun X : DartMap ℕ α => X.edge n :=
  (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_coord))

theorem measurable_vertex_apply (n : ℕ) : Measurable fun X : DartMap ℕ α => X.vertex n :=
  (measurable_pi_apply n).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_coord)))

theorem measurable_deco_apply (n : ℕ) : Measurable fun X : DartMap ℕ α => X.deco n :=
  (measurable_pi_apply n).comp (measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_coord))))

theorem measurableSet_root_eq (n : ℕ) : MeasurableSet {X : DartMap ℕ α | X.root = some n} :=
  measurableSet_setOfPred.mpr ((measurable_pi_apply n).comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_coord)))))

/-- A map into dart maps is measurable as soon as all its coordinates are. -/
theorem measurable_dartMap {β : Type*} [MeasurableSpace β] {F : β → DartMap ℕ α}
    (hd : ∀ n, MeasurableSet {x | n ∈ (F x).darts}) (he : ∀ n, Measurable fun x => (F x).edge n)
    (hv : ∀ n, Measurable fun x => (F x).vertex n) (hc : ∀ n, Measurable fun x => (F x).deco n)
    (hr : ∀ n, MeasurableSet {x | (F x).root = some n}) : Measurable F := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have h : Measurable fun x => ((fun n => n ∈ (F x).darts), (F x).edge, (F x).vertex, (F x).deco,
      (fun n => (F x).root = some n)) :=
    Measurable.prodMk (measurable_pi_iff.mpr fun n => measurableSet_setOfPred.mp (hd n))
      (Measurable.prodMk (measurable_pi_iff.mpr he) (Measurable.prodMk (measurable_pi_iff.mpr hv)
        (Measurable.prodMk (measurable_pi_iff.mpr hc)
          (measurable_pi_iff.mpr fun n => measurableSet_setOfPred.mp (hr n)))))
  exact h ht

theorem measurableSet_root_eq_none : MeasurableSet {X : DartMap ℕ α | X.root = none} := by
  have e : ∀ X : DartMap ℕ α, X.root = none ↔ ∀ n, ¬ X.root = some n := by
    intro X
    constructor
    · intro h n hn
      exact Option.some_ne_none n (hn.symm.trans h)
    · intro h
      cases hX : X.root with
      | none => rfl
      | some ρ => exact absurd hX (h ρ)
  exact mCongr e (mForall fun n => mNot (measurableSet_root_eq n))

theorem measurableSet_darts_eq (T : Set ℕ) : MeasurableSet {X : DartMap ℕ α | X.darts = T} :=
  mCongr (fun _ => Set.ext_iff) (mForall fun n => mIff (measurableSet_mem_darts n) (mConst _))

theorem measurableSet_eq_darts (T : Set ℕ) : MeasurableSet {X : DartMap ℕ α | T = X.darts} :=
  mCongr (fun _ => eq_comm) (measurableSet_darts_eq T)

/-- A measurable choice of dart in the rotation orbit. -/
theorem measurable_vertex_iterate (k : ℕ) {g : DartMap ℕ α → ℕ} (hg : Measurable g) :
    Measurable fun X : DartMap ℕ α => X.vertex^[k] (g X) :=
  measurable_iterate_of measurable_vertex_apply k hg

theorem measurableSet_vertex_iterate_eq (k x y : ℕ) :
    MeasurableSet {X : DartMap ℕ α | X.vertex^[k] x = y} :=
  mEqC (measurable_vertex_iterate (g := fun _ => x) k measurable_const) y

theorem measurable_face_apply (n : ℕ) : Measurable fun X : DartMap ℕ α => X.face n :=
  measurable_apply_of (G := fun X m => X.vertex m) measurable_vertex_apply (measurable_edge_apply n)

theorem measurable_minimalPeriod_vertex (t : ℕ) :
    Measurable fun X : DartMap ℕ α => Function.minimalPeriod X.vertex t := by
  apply measurable_of_measurableSet_eq
  intro k
  have hit : ∀ j, MeasurableSet {X : DartMap ℕ α | X.vertex^[j] t = t} := fun j =>
    measurableSet_vertex_iterate_eq j t t
  exact mCongr (fun X => minimalPeriod_eq_iff (f := X.vertex) (x := t) (k := k))
    (mOr (mAnd (mConst _) (mAnd (hit k)
        (mForall fun j => mImp (mConst _) (mImp (mConst _) (mNot (hit j))))))
      (mAnd (mConst _) (mForall fun j => mImp (mConst _) (mNot (hit j)))))

/-! ### Reach, balls, reversal -/

theorem measurableSet_mem_reach (n d : ℕ) : MeasurableSet {X : DartMap ℕ α | d ∈ X.reach n} := by
  induction n generalizing d with
  | zero =>
    show MeasurableSet {X : DartMap ℕ α |
      d ∈ X.darts ∧ ∃ ρ, X.root = some ρ ∧ ∃ k, X.vertex^[k] ρ = d}
    exact mAnd (measurableSet_mem_darts d) (mExists fun ρ => mAnd (measurableSet_root_eq ρ)
      (mExists fun k => measurableSet_vertex_iterate_eq k ρ d))
  | succ n ih =>
    show MeasurableSet {X : DartMap ℕ α | d ∈ X.reach n ∨
      (d ∈ X.darts ∧ ∃ d', d' ∈ X.reach n ∧ ∃ k, X.vertex^[k] (X.edge d') = d)}
    exact mOr (ih d) (mAnd (measurableSet_mem_darts d) (mExists fun d' => mAnd (ih d')
      (mExists fun k => mEqC (measurable_vertex_iterate k (measurable_edge_apply d')) d)))

theorem measurableSet_mem_ballDarts (r d : ℕ) :
    MeasurableSet {X : DartMap ℕ α | d ∈ X.ballDarts r} := by
  show MeasurableSet {X : DartMap ℕ α |
    d ∈ X.darts ∧ ∃ n, n < r ∧ (d ∈ X.reach n ∨ X.edge d ∈ X.reach n)}
  exact mAnd (measurableSet_mem_darts d) (mExists fun n => mAnd (mConst _)
    (mOr (measurableSet_mem_reach n d) (mSubst (measurable_edge_apply d)
      (P := fun m X => m ∈ X.reach n) fun m => measurableSet_mem_reach n m)))

theorem measurable_ball' (r : ℕ) : Measurable fun X : DartMap ℕ α => X.ball r := by
  apply measurable_dartMap
  · intro n
    exact measurableSet_mem_ballDarts r n
  · intro n
    exact measurable_edge_apply n
  · intro n
    show Measurable fun X : DartMap ℕ α => firstReturn X.vertex (X.ballDarts r) n
    exact measurable_firstReturn_of measurable_vertex_apply
      (fun m => measurableSet_mem_ballDarts r m) n
  · intro n
    exact measurable_deco_apply n
  · intro n
    show MeasurableSet {X : DartMap ℕ α | (if r = 0 then none else X.root) = some n}
    by_cases hr : r = 0
    · subst hr
      show MeasurableSet {_X : DartMap ℕ α | (none : Option ℕ) = some n}
      exact mConst _
    · simp only [hr, ↓reduceIte]
      exact measurableSet_root_eq n

theorem option_map_eq_some_iff {f : ℕ → ℕ} {o : Option ℕ} {n : ℕ} :
    o.map f = some n ↔ ∃ ρ, o = some ρ ∧ f ρ = n := by
  cases o with
  | none =>
    exact ⟨fun h => (Option.some_ne_none n h.symm).elim,
      fun ⟨ρ, h, _⟩ => (Option.some_ne_none ρ h.symm).elim⟩
  | some ρ =>
    exact ⟨fun h => ⟨ρ, rfl, Option.some.inj h⟩,
      fun ⟨ρ', h, h'⟩ => by cases h; exact congrArg some h'⟩

theorem measurable_reverse' : Measurable (DartMap.reverse : DartMap ℕ α → DartMap ℕ α) := by
  apply measurable_dartMap
  · intro n
    exact measurableSet_mem_darts n
  · intro n
    exact measurable_edge_apply n
  · intro n
    exact measurable_vertex_apply n
  · intro n
    exact measurable_deco_apply n
  · intro n
    show MeasurableSet {X : DartMap ℕ α | X.root.map X.edge = some n}
    exact mCongr (fun X => option_map_eq_some_iff (f := X.edge) (o := X.root) (n := n))
      (mExists fun ρ => mAnd (measurableSet_root_eq ρ) (mEqC (measurable_edge_apply ρ) n))

/-- Case analysis on the root of a dart map. -/
theorem mRoot {P : DartMap ℕ α → Prop} (Q0 : DartMap ℕ α → Prop) (Q : ℕ → DartMap ℕ α → Prop)
    (h0 : ∀ X : DartMap ℕ α, X.root = none → (P X ↔ Q0 X))
    (h1 : ∀ (X : DartMap ℕ α) (ρ : ℕ), X.root = some ρ → (P X ↔ Q ρ X))
    (m0 : MeasurableSet {X | Q0 X}) (m1 : ∀ ρ, MeasurableSet {X | Q ρ X}) :
    MeasurableSet {X | P X} := by
  have e : ∀ X : DartMap ℕ α, P X ↔ ((X.root = none ∧ Q0 X) ∨ ∃ ρ, X.root = some ρ ∧ Q ρ X) := by
    intro X
    cases hX : X.root with
    | none =>
      rw [h0 X hX]
      exact ⟨fun h => Or.inl ⟨rfl, h⟩, fun h => h.elim (fun h => h.2)
        (fun ⟨ρ, hρ, _⟩ => (Option.some_ne_none ρ hρ.symm).elim)⟩
    | some ρ =>
      rw [h1 X ρ hX]
      refine ⟨fun h => Or.inr ⟨ρ, rfl, h⟩, fun h => h.elim
        (fun h => (Option.some_ne_none ρ h.1).elim) ?_⟩
      rintro ⟨ρ', hρ', h⟩
      cases hρ'
      exact h
  exact mCongr e (mOr (mAnd measurableSet_root_eq_none m0)
    (mExists fun ρ => mAnd (measurableSet_root_eq ρ) (m1 ρ)))

theorem measurable_rootCases {γ : Type*} [MeasurableSpace γ] {F : DartMap ℕ α → γ}
    (A : DartMap ℕ α → γ) (B : ℕ → DartMap ℕ α → γ)
    (h0 : ∀ X : DartMap ℕ α, X.root = none → F X = A X)
    (h1 : ∀ (X : DartMap ℕ α) (ρ : ℕ), X.root = some ρ → F X = B ρ X)
    (hA : Measurable A) (hB : ∀ ρ, Measurable (B ρ)) : Measurable F := by
  intro s hs
  exact mRoot (P := fun X => F X ∈ s) (fun X => A X ∈ s) (fun ρ X => B ρ X ∈ s)
    (fun X hX => by show F X ∈ s ↔ A X ∈ s; rw [h0 X hX])
    (fun X ρ hX => by show F X ∈ s ↔ B ρ X ∈ s; rw [h1 X ρ hX]) (hA hs) (fun ρ => hB ρ hs)

theorem measurableSet_darts_finite : MeasurableSet {X : DartMap ℕ α | X.darts.Finite} :=
  measurableSet_setFinite (S := fun X : DartMap ℕ α => X.darts) measurableSet_mem_darts

end Coordinates

/-! ### Isomorphism classes -/

theorem classify_eq_iff {D α : Type} (X : DartMap D α) (b : BallType α) :
    X.classify = b ↔ X.IsIsoTo b ∨ (b = default ∧ ¬ ∃ b', X.IsIsoTo b') := by
  constructor
  · intro h
    by_cases hex : ∃ b', X.IsIsoTo b'
    · left
      obtain ⟨b', hb'⟩ := hex
      rw [DartMap.classify_eq_of_isIsoTo hb'] at h
      rw [← h]
      exact hb'
    · right
      refine ⟨?_, hex⟩
      rw [← h]
      unfold DartMap.classify
      rw [dite_eq_right hex]
  · rintro (h | ⟨rfl, hex⟩)
    · exact DartMap.classify_eq_of_isIsoTo h
    · unfold DartMap.classify
      rw [dite_eq_right hex]

theorem toLocal_ball_eq_iff {D α : Type} (X : DartMap D α) (r : ℕ) (b : BallType α) :
    X.toLocal.ball r = b ↔
      ((∀ s, ((X.ball (s + 1)).classify).truncate s = (X.ball s).classify) ∧
          (X.ball r).classify = b) ∨
        (¬ (∀ s, ((X.ball (s + 1)).classify).truncate s = (X.ball s).classify) ∧ default = b) := by
  by_cases hC : ∀ s, ((X.ball (s + 1)).classify).truncate s = (X.ball s).classify
  · have e : X.toLocal = ⟨fun s => (X.ball s).classify, hC⟩ := by
      unfold DartMap.toLocal
      exact dite_eq_left hC
    rw [e]
    exact ⟨fun h => Or.inl ⟨hC, h⟩, fun h => h.elim (fun h => h.2) (fun h => absurd hC h.1)⟩
  · have e : X.toLocal = LocalMap.vertexMap := by
      unfold DartMap.toLocal
      exact dite_eq_right hC
    rw [e]
    exact ⟨fun h => Or.inr ⟨hC, h⟩, fun h => h.elim (fun h => absurd h.1 hC) (fun h => h.2)⟩

/-- A map into local maps is measurable as soon as all its balls are. -/
theorem measurable_localMap {β : Type*} [MeasurableSpace β] {α : Type} {F : β → LocalMap α}
    (h : ∀ r, Measurable fun x => (F x).ball r) : Measurable F := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  exact (measurable_pi_iff.mpr h) ht

section Classify

variable {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurableSet_isIsoToRaw {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → α) :
    MeasurableSet {X : DartMap ℕ α | X.IsIsoToRaw R κ} := by
  simp only [DartMap.IsIsoToRaw]
  exact mExists fun g => mAnd (mConst _) (mAnd (measurableSet_eq_darts _)
    (mAnd (measurableSet_root_eq _) (mForall fun i => mAnd (mEqC (measurable_edge_apply (g i)) _)
      (mAnd (mEqC (measurable_vertex_apply (g i)) _) (mEqC (measurable_deco_apply (g i)) _)))))

theorem measurableSet_isIsoTo' (b : BallType α) : MeasurableSet {X : DartMap ℕ α | X.IsIsoTo b} := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · show MeasurableSet {X : DartMap ℕ α | X.root = none ∧ X.darts = ∅}
    exact mAnd measurableSet_root_eq_none (measurableSet_darts_eq ∅)
  · exact measurableSet_isIsoToRaw (chosenRaw M) κ

variable [Countable α]

theorem measurable_classify' : Measurable (DartMap.classify : DartMap ℕ α → BallType α) := by
  apply measurable_of_measurableSet_eq
  intro b
  exact mCongr (fun X => classify_eq_iff X b) (mOr (measurableSet_isIsoTo' b)
    (mAnd (mConst _) (mNot (mExists fun b' => measurableSet_isIsoTo' b'))))

theorem measurable_toLocal' : Measurable (DartMap.toLocal : DartMap ℕ α → LocalMap α) := by
  apply measurable_localMap
  intro r
  apply measurable_of_measurableSet_eq
  intro b
  have hC : MeasurableSet {X : DartMap ℕ α |
      ∀ s, ((X.ball (s + 1)).classify).truncate s = (X.ball s).classify} :=
    mForall fun s => mEq ((measurable_of_countable (BallType.truncate s)).comp
      (measurable_classify'.comp (measurable_ball' (s + 1))))
      (measurable_classify'.comp (measurable_ball' s))
  exact mCongr (fun X => toLocal_ball_eq_iff X r b)
    (mOr (mAnd hC (mEqC (measurable_classify'.comp (measurable_ball' r)) b))
      (mAnd (mNot hC) (mConst _)))

end Classify

/-! ### Clusters and hulls -/

section Hulls

theorem measurable_flip' : Measurable (DartMap.flip : DartMap ℕ Colour → DartMap ℕ Colour) := by
  apply measurable_dartMap
  · intro n
    exact measurableSet_mem_darts n
  · intro n
    exact measurable_edge_apply n
  · intro n
    exact measurable_vertex_apply n
  · intro n
    exact (measurable_of_countable (fun c : Colour =>
      (⟨∅, id, id, fun _ => c, none⟩ : DartMap ℕ Colour).flip.deco 0)).comp
        (measurable_deco_apply n)
  · intro n
    exact measurableSet_root_eq n

theorem measurableSet_monoStep (c : Colour) (d d' : ℕ) :
    MeasurableSet {X : DartMap ℕ Colour | X.monoStep c d d'} := by
  show MeasurableSet {X : DartMap ℕ Colour | d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.vertex d = d' ∨ X.vertex d' = d ∨ (X.edge d = d' ∧ X.deco d = c ∧ X.deco d' = c))}
  exact mAnd (measurableSet_mem_darts d) (mAnd (measurableSet_mem_darts d')
    (mOr (mEqC (measurable_vertex_apply d) d') (mOr (mEqC (measurable_vertex_apply d') d)
      (mAnd (mEqC (measurable_edge_apply d) d') (mAnd (mEqC (measurable_deco_apply d) c)
        (mEqC (measurable_deco_apply d') c))))))

theorem measurableSet_inCluster (c : Colour) (t d : ℕ) :
    MeasurableSet {X : DartMap ℕ Colour | X.InCluster c t d} := by
  have e : ∀ X : DartMap ℕ Colour, X.InCluster c t d ↔ ∃ n, relPow (X.monoStep c) n t d :=
    fun X => reflTransGen_iff_exists_relPow
  exact mCongr e (mExists fun n =>
    measurableSet_relPow (fun a b => measurableSet_monoStep c a b) n t d)

theorem measurableSet_isClusterDart (c : Colour) (t d : ℕ) :
    MeasurableSet {X : DartMap ℕ Colour | X.IsClusterDart c t d} := by
  show MeasurableSet {X : DartMap ℕ Colour | X.InCluster c t d ∧ X.InCluster c t (X.edge d)}
  exact mAnd (measurableSet_inCluster c t d) (mSubst (measurable_edge_apply d)
    (P := fun e X => X.InCluster c t e) fun e => measurableSet_inCluster c t e)

theorem measurableSet_exteriorStep (c : Colour) (t d d' : ℕ) :
    MeasurableSet {X : DartMap ℕ Colour | X.exteriorStep c t d d'} := by
  show MeasurableSet {X : DartMap ℕ Colour | d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.face d = d' ∨ X.face d' = d ∨ (X.edge d = d' ∧ ¬ X.IsClusterDart c t d))}
  exact mAnd (measurableSet_mem_darts d) (mAnd (measurableSet_mem_darts d')
    (mOr (mEqC (measurable_face_apply d) d') (mOr (mEqC (measurable_face_apply d') d)
      (mAnd (mEqC (measurable_edge_apply d) d') (mNot (measurableSet_isClusterDart c t d))))))

theorem measurableSet_isExterior (c : Colour) (t d : ℕ) :
    MeasurableSet {X : DartMap ℕ Colour | X.IsExterior c t d} := by
  have e : ∀ X : DartMap ℕ Colour, X.IsExterior c t d ↔
      ∃ n, relPow (X.exteriorStep c t) n t d :=
    fun X => reflTransGen_iff_exists_relPow
  exact mCongr e (mExists fun n =>
    measurableSet_relPow (fun a b => measurableSet_exteriorStep c t a b) n t d)

theorem measurableSet_mem_hullDarts (c : Colour) (t d : ℕ) :
    MeasurableSet {X : DartMap ℕ Colour | d ∈ X.hullDarts c t} := by
  show MeasurableSet {X : DartMap ℕ Colour |
    d ∈ X.darts ∧ (X.IsClusterDart c t d ∨ ¬ X.IsExterior c t d)}
  exact mAnd (measurableSet_mem_darts d)
    (mOr (measurableSet_isClusterDart c t d) (mNot (measurableSet_isExterior c t d)))

theorem measurableSet_vertex_iterate_mem_hullDarts (c : Colour) (t j : ℕ) :
    MeasurableSet {X : DartMap ℕ Colour | X.vertex^[j] t ∈ X.hullDarts c t} :=
  mSubst (measurable_vertex_iterate (g := fun _ => t) j measurable_const)
    (P := fun m X => m ∈ X.hullDarts c t) fun m => measurableSet_mem_hullDarts c t m

open Classical in
theorem hullRoot_eq_some_iff (X : DartMap ℕ Colour) (c : Colour) (t n : ℕ) :
    X.hullRoot c t = some n ↔ ∃ j, Nat.findGreatest (fun j => X.vertex^[j] t ∈ X.hullDarts c t)
        (Function.minimalPeriod X.vertex t - 1) = j ∧ X.vertex^[j] t ∈ X.hullDarts c t ∧
        X.vertex^[j] t = n := by
  unfold DartMap.hullRoot
  try dsimp only
  split_ifs with h
  · exact ⟨fun e => ⟨_, rfl, h, Option.some.inj e⟩,
      fun ⟨j, hj, _, he⟩ => by subst hj; exact congrArg some he⟩
  · exact ⟨fun e => (by cases e), fun ⟨j, hj, hm, _⟩ => by subst hj; exact (h hm).elim⟩

open Classical in
theorem measurable_hullRootIndex (c : Colour) (t : ℕ) :
    Measurable fun X : DartMap ℕ Colour =>
      Nat.findGreatest (fun j => X.vertex^[j] t ∈ X.hullDarts c t)
        (Function.minimalPeriod X.vertex t - 1) :=
  measurable_findGreatest_of (P := fun X j => X.vertex^[j] t ∈ X.hullDarts c t)
    (fun j => measurableSet_vertex_iterate_mem_hullDarts c t j)
    ((measurable_of_countable (fun k : ℕ => k - 1)).comp (measurable_minimalPeriod_vertex t))

theorem measurableSet_hullRoot_eq (c : Colour) (t n : ℕ) :
    MeasurableSet {X : DartMap ℕ Colour | X.hullRoot c t = some n} :=
  mCongr (fun X => hullRoot_eq_some_iff X c t n)
    (mExists fun j => mAnd (mEqC (measurable_hullRootIndex c t) j)
      (mAnd (measurableSet_vertex_iterate_mem_hullDarts c t j)
        (measurableSet_vertex_iterate_eq j t n)))

theorem measurable_hullAt (c : Colour) (t : ℕ) :
    Measurable fun X : DartMap ℕ Colour => X.hullAt c t := by
  apply measurable_dartMap
  · intro n
    exact measurableSet_mem_hullDarts c t n
  · intro n
    exact measurable_edge_apply n
  · intro n
    show Measurable fun X : DartMap ℕ Colour => firstReturn X.vertex (X.hullDarts c t) n
    exact measurable_firstReturn_of measurable_vertex_apply
      (fun m => measurableSet_mem_hullDarts c t m) n
  · intro n
    show Measurable fun _ : DartMap ℕ Colour => ()
    exact measurable_const
  · intro n
    exact measurableSet_hullRoot_eq c t n

theorem measurable_hullColouredAt (c : Colour) (t : ℕ) :
    Measurable fun X : DartMap ℕ Colour => X.hullColouredAt c t := by
  apply measurable_dartMap
  · intro n
    exact measurableSet_mem_hullDarts c t n
  · intro n
    exact measurable_edge_apply n
  · intro n
    show Measurable fun X : DartMap ℕ Colour => firstReturn X.vertex (X.hullDarts c t) n
    exact measurable_firstReturn_of measurable_vertex_apply
      (fun m => measurableSet_mem_hullDarts c t m) n
  · intro n
    exact measurable_deco_apply n
  · intro n
    exact measurableSet_hullRoot_eq c t n

theorem measurable_hullAt_edge (c : Colour) (ρ : ℕ) :
    Measurable fun X : DartMap ℕ Colour => X.hullAt c (X.edge ρ) :=
  measurable_apply_of (G := fun X t => X.hullAt c t) (fun t => measurable_hullAt c t)
    (measurable_edge_apply ρ)

theorem measurable_hullColouredAt_edge (c : Colour) (ρ : ℕ) :
    Measurable fun X : DartMap ℕ Colour => X.hullColouredAt c (X.edge ρ) :=
  measurable_apply_of (G := fun X t => X.hullColouredAt c t)
    (fun t => measurable_hullColouredAt c t) (measurable_edge_apply ρ)

theorem measurable_emptyColoured :
    Measurable fun X : DartMap ℕ Colour => (⟨∅, id, id, X.deco, none⟩ : DartMap ℕ Colour) := by
  apply measurable_dartMap
  · intro n
    show MeasurableSet {_X : DartMap ℕ Colour | n ∈ (∅ : Set ℕ)}
    exact mConst _
  · intro n
    show Measurable fun _ : DartMap ℕ Colour => n
    exact measurable_const
  · intro n
    show Measurable fun _ : DartMap ℕ Colour => n
    exact measurable_const
  · intro n
    exact measurable_deco_apply n
  · intro n
    show MeasurableSet {_X : DartMap ℕ Colour | (none : Option ℕ) = some n}
    exact mConst _

theorem measurableSet_hullPerimeterAt_eq (c : Colour) (t : ℕ) (m : ℕ∞) :
    MeasurableSet {X : DartMap ℕ Colour | X.hullPerimeterAt c t = m} :=
  measurableSet_encard_eq_of (S := fun X : DartMap ℕ Colour =>
      {d | d ∈ X.hullDarts c t ∧ X.IsExterior c t d})
    (fun d => show MeasurableSet {X : DartMap ℕ Colour |
        d ∈ X.hullDarts c t ∧ X.IsExterior c t d} from
      mAnd (measurableSet_mem_hullDarts c t d) (measurableSet_isExterior c t d)) m

end Hulls

end Proofs.Measurability

open Proofs.Measurability

/-! ### Targets -/

section Targets

-- The brief states the targets in this full instance context; the more general helpers
-- `Proofs.Measurability.measurableSet_isIsoTo'` (no `[Countable α]`), `measurable_ball'` and
-- `measurable_reverse'` (only `[MeasurableSpace α]`) are the ones to use otherwise.
variable {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

set_option linter.unusedSectionVars false in
theorem DartMap.measurableSet_isIsoTo (b : BallType α) :
    MeasurableSet {X : DartMap ℕ α | X.IsIsoTo b} :=
  measurableSet_isIsoTo' b

theorem DartMap.measurable_classify : Measurable (DartMap.classify : DartMap ℕ α → BallType α) :=
  measurable_classify'

set_option linter.unusedSectionVars false in
theorem DartMap.measurable_ball (r : ℕ) : Measurable fun X : DartMap ℕ α => X.ball r :=
  measurable_ball' r

set_option linter.unusedSectionVars false in
theorem DartMap.measurable_reverse :
    Measurable (DartMap.reverse : DartMap ℕ α → DartMap ℕ α) :=
  measurable_reverse'

theorem DartMap.measurable_toLocal : Measurable (DartMap.toLocal : DartMap ℕ α → LocalMap α) :=
  measurable_toLocal'

end Targets

section ColourTargets

theorem DartMap.measurable_flip :
    Measurable (DartMap.flip : DartMap ℕ Colour → DartMap ℕ Colour) :=
  measurable_flip'

theorem DartMap.measurableSet_isNice : MeasurableSet {X : DartMap ℕ Colour | X.IsNice} := by
  show MeasurableSet {X : DartMap ℕ Colour | ∃ ρ, X.root = some ρ ∧ ρ ∈ X.darts ∧
    X.deco ρ = .white ∧ X.deco (X.edge ρ) = .black}
  exact mExists fun ρ => mAnd (measurableSet_root_eq ρ) (mAnd (measurableSet_mem_darts ρ)
    (mAnd (mEqC (measurable_deco_apply ρ) _) (mSubst (measurable_edge_apply ρ)
      (P := fun e X => X.deco e = Colour.black) fun e => mEqC (measurable_deco_apply e) _)))

theorem DartMap.measurable_whiteHull : Measurable fun X : DartMap ℕ Colour => X.whiteHull :=
  measurable_rootCases (fun _ => DartMap.empty) (fun ρ X => X.hullAt .white ρ)
    (fun X h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; rfl)
    (fun X ρ h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; rfl)
    measurable_const (fun ρ => measurable_hullAt .white ρ)

theorem DartMap.measurable_blackHull : Measurable fun X : DartMap ℕ Colour => X.blackHull :=
  measurable_rootCases (fun _ => DartMap.empty) (fun ρ X => X.hullAt .black (X.edge ρ))
    (fun X h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; rfl)
    (fun X ρ h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; rfl)
    measurable_const (fun ρ => measurable_hullAt_edge .black ρ)

theorem DartMap.measurable_whiteHullColoured :
    Measurable fun X : DartMap ℕ Colour => X.whiteHullColoured :=
  measurable_rootCases (fun X => (⟨∅, id, id, X.deco, none⟩ : DartMap ℕ Colour))
    (fun ρ X => X.hullColouredAt .white ρ)
    (fun X h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; rfl)
    (fun X ρ h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; rfl)
    measurable_emptyColoured (fun ρ => measurable_hullColouredAt .white ρ)

theorem DartMap.measurable_blackHullColoured :
    Measurable fun X : DartMap ℕ Colour => X.blackHullColoured :=
  measurable_rootCases (fun X => (⟨∅, id, id, X.deco, none⟩ : DartMap ℕ Colour))
    (fun ρ X => X.hullColouredAt .black (X.edge ρ))
    (fun X h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; rfl)
    (fun X ρ h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; rfl)
    measurable_emptyColoured (fun ρ => measurable_hullColouredAt_edge .black ρ)

theorem DartMap.measurableSet_whitePerimeter_eq (n : ℕ∞) :
    MeasurableSet {X : DartMap ℕ Colour | X.whitePerimeter = n} :=
  mRoot (fun _ => (0 : ℕ∞) = n) (fun ρ X => X.hullPerimeterAt .white ρ = n)
    (fun X h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; exact Iff.rfl)
    (fun X ρ h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; exact Iff.rfl)
    (mConst _) (fun ρ => measurableSet_hullPerimeterAt_eq .white ρ n)

theorem DartMap.measurableSet_blackPerimeter_eq (n : ℕ∞) :
    MeasurableSet {X : DartMap ℕ Colour | X.blackPerimeter = n} :=
  mRoot (fun _ => (0 : ℕ∞) = n) (fun ρ X => X.hullPerimeterAt .black (X.edge ρ) = n)
    (fun X h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; exact Iff.rfl)
    (fun X ρ h => by rcases X with ⟨_, _, _, _, _ | _⟩ <;> cases h; exact Iff.rfl)
    (mConst _) (fun ρ => mSubst (measurable_edge_apply ρ)
      (P := fun t X => X.hullPerimeterAt .black t = n)
      fun t => measurableSet_hullPerimeterAt_eq .black t n)

theorem DartMap.measurableSet_whiteHull_finite :
    MeasurableSet {X : DartMap ℕ Colour | X.whiteHull.darts.Finite} :=
  DartMap.measurable_whiteHull measurableSet_darts_finite

theorem DartMap.measurableSet_blackHull_finite :
    MeasurableSet {X : DartMap ℕ Colour | X.blackHull.darts.Finite} :=
  DartMap.measurable_blackHull measurableSet_darts_finite

end ColourTargets

end PercolationLooptrees
