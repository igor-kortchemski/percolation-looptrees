module

public import PercolationLooptrees.Proofs.Shared.RootLoop
public import PercolationLooptrees.Proofs.Shared.SubmapPlanar
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Cap and digon bijections

* `card_sphereTriangulations`: `#𝕋_N = w_{N-1,1}` for `N ≥ 3`, and `𝕋_N = ∅` for `N ≤ 2`.
* `card_sphereTriangulations_not_rootLoop`: the rooted triangulations of the sphere with `N ≥ 3`
  vertices whose root edge is not a loop are counted by `w_{N-2,2}`.

Both bijections are slit gluings. A rooted map is recorded on any finite dart type by its edge
involution `α`, its vertex rotation `σ` and its root `ρ` (`AMap`), with faces `φ = σ ∘ α`. Given a
small gadget map `(G, α_G, φ_G)` and a gadget dart `g₀`, the slit gluing of `X` with the gadget
(`glue`) has darts `D ⊕ G`, faces `φ ⊕ φ_G`, and the edge involution of `α ⊕ α_G` with the two
edges `{ρ, α ρ}` and `{g₀, α_G g₀}` cross-reconnected into `{ρ, g₀}` and `{α_G g₀, α ρ}`.
* Cap: the gadget is the folded monogon (a loop enclosing a pendant edge) and the gadget dart is
  the pendant edge; the result is the root edge doubled into a digon containing a loop at the root
  vertex, rooted at the loop: a simple triangulation of the `1`-gon (`capEquiv`).
* Digon: the gadget is the single edge; the result is the root edge cut open into a `2`-gon, rooted
  at the old root dart: a simple triangulation of the `2`-gon when the root is not a loop.

The vertex rotation of a gluing is computed from `φ` and `α`; the vertex counts are compared by a
projection argument (`card_orbitClass_eq_of_proj`), the face counts are additive, and planarity
follows from Euler's relation. The inverse maps cut out the gadget (`exists_unglue`): every simple
triangulation of the `1`-gon with at least two inner vertices (resp. of the `2`-gon with at least
one inner vertex) is a gluing.

-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Equiv Equiv.Perm

namespace PercolationLooptrees.Proofs.Cap

/-! ### Orbits -/

section Orbits

variable {D : Type*}

theorem orbit_eq_iff {f : Perm D} {x y : D} : orbit f x = orbit f y ↔ f.SameCycle x y := by
  rw [orbit_eq_mk, orbit_eq_mk]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem orbit_surjective (f : Perm D) : Function.Surjective (orbit f) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ d => exact ⟨d, orbit_eq_mk f d⟩

theorem sameCycle_of_eq {f : Perm D} {x y : D} (h : f x = y) : f.SameCycle x y :=
  ⟨1, by rw [zpow_one, h]⟩

/-- The cycle through a point of a finite permutation has cardinality its minimal period. -/
theorem minimalPeriod_eq_natCard {D : Type} [Finite D] (p : Perm D) (d : D) :
    Function.minimalPeriod p d = Nat.card {e // p.SameCycle d e} := by
  let e : MulAction.orbit (Subgroup.zpowers p) d ≃ {x // p.SameCycle d x} :=
    Equiv.subtypeEquivRight fun x => by
      constructor
      · intro hx
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hx
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp g.2
        refine ⟨z, ?_⟩
        rw [← hg]
        change (p ^ z) d = (g : Equiv.Perm D) d
        rw [hz]
      · rintro ⟨z, hz⟩
        apply MulAction.mem_orbit_iff.mpr
        refine ⟨⟨p ^ z, Subgroup.zpow_mem_zpowers p z⟩, ?_⟩
        exact hz
  let _ : Fintype (MulAction.orbit (Subgroup.zpowers p) d) := Fintype.ofFinite _
  calc
    Function.minimalPeriod p d = Fintype.card (MulAction.orbit (Subgroup.zpowers p) d) :=
      MulAction.minimalPeriod_eq_card p d
    _ = Nat.card (MulAction.orbit (Subgroup.zpowers p) d) := Nat.card_eq_fintype_card.symm
    _ = Nat.card {x // p.SameCycle d x} := Nat.card_congr e

theorem card_sameCycle_eq_one_iff {D : Type} [Finite D] (f : Perm D) (x : D) :
    Nat.card {y // f.SameCycle x y} = 1 ↔ f x = x := by
  rw [← minimalPeriod_eq_natCard, Function.minimalPeriod_eq_one_iff_isFixedPt]
  rfl

theorem card_sameCycle_eq_two_iff {D : Type} [Finite D] (f : Perm D) (x : D) :
    Nat.card {y // f.SameCycle x y} = 2 ↔ f x ≠ x ∧ f (f x) = x := by
  rw [← minimalPeriod_eq_natCard]
  constructor
  · intro h
    have h2 : (⇑f)^[2] x = x := by
      have := Function.iterate_minimalPeriod (f := ⇑f) (x := x)
      rwa [h] at this
    refine ⟨fun h1 => ?_, h2⟩
    have : Function.minimalPeriod f x = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h1
    omega
  · rintro ⟨h1, h2⟩
    exact Function.minimalPeriod_eq_prime (p := 2) h2 h1

/-- A point of a triangular cycle. -/
def Tri3 {D : Type*} (f : Perm D) (x : D) : Prop := f x ≠ x ∧ f (f x) ≠ x ∧ f (f (f x)) = x

theorem card_sameCycle_eq_three_iff {D : Type} [Finite D] (f : Perm D) (x : D) :
    Nat.card {y // f.SameCycle x y} = 3 ↔ Tri3 f x := by
  rw [← minimalPeriod_eq_natCard]
  constructor
  · intro h
    have h3 : (⇑f)^[3] x = x := by
      have := Function.iterate_minimalPeriod (f := ⇑f) (x := x)
      rwa [h] at this
    refine ⟨fun h1 => ?_, fun h2 => ?_, h3⟩
    · have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h1
      omega
    · have := Function.IsPeriodicPt.minimalPeriod_le (n := 2) (by norm_num) h2
      omega
  · rintro ⟨h1, -, h3⟩
    exact Function.minimalPeriod_eq_prime (p := 3) h3 h1

/-! #### Projections of permutations -/

theorem proj_sameCycle {A B : Type*} [Finite A] {π : Perm A} {π₀ : Perm B} {g : A → B}
    (h1 : ∀ x, π₀.SameCycle (g (π x)) (g x)) {x y : A} (h : π.SameCycle x y) :
    π₀.SameCycle (g x) (g y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (h1 _).symm

theorem incl_sameCycle {A B : Type*} [Finite B] {π : Perm A} {π₀ : Perm B} {ι : B → A}
    (h2 : ∀ b, π.SameCycle (ι b) (ι (π₀ b))) {b c : B} (h : π₀.SameCycle b c) :
    π.SameCycle (ι b) (ι c) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (h2 _)

/-- Two permutations related by a projection and a section have the same number of orbits. -/
theorem card_orbitClass_eq_of_proj {A B : Type*} [Finite A] [Finite B] (π : Perm A)
    (π₀ : Perm B) (ι : B → A) (g : A → B)
    (h1 : ∀ x, π₀.SameCycle (g (π x)) (g x))
    (h2 : ∀ b, π.SameCycle (ι b) (ι (π₀ b)))
    (h3 : ∀ x, π.SameCycle x (ι (g x)))
    (h4 : ∀ b, π₀.SameCycle (g (ι b)) b) :
    Nat.card (OrbitClass π) = Nat.card (OrbitClass π₀) := by
  apply Nat.card_congr
  exact
    { toFun := Quotient.map g (fun _ _ h => proj_sameCycle h1 h)
      invFun := Quotient.map ι (fun _ _ h => incl_sameCycle h2 h)
      left_inv := fun q => Quotient.inductionOn q fun x => Quotient.sound (h3 x).symm
      right_inv := fun q => Quotient.inductionOn q fun b => Quotient.sound (h4 b) }

theorem sameCycle_iff_of_proj {A B : Type*} [Finite A] [Finite B] {π : Perm A}
    {π₀ : Perm B} {ι : B → A} {g : A → B}
    (h1 : ∀ x, π₀.SameCycle (g (π x)) (g x))
    (h2 : ∀ b, π.SameCycle (ι b) (ι (π₀ b)))
    (h3 : ∀ x, π.SameCycle x (ι (g x))) (x y : A) :
    π.SameCycle x y ↔ π₀.SameCycle (g x) (g y) :=
  ⟨fun h => proj_sameCycle h1 h,
    fun h => (h3 x).trans ((incl_sameCycle h2 h).trans (h3 y).symm)⟩

/-! #### Sums of permutations -/

theorem sumCongr_zpow {E : Type*} (f : Perm D) (g : Perm E) (z : ℤ) :
    Perm.sumCongr f g ^ z = Perm.sumCongr (f ^ z) (g ^ z) := by
  have := map_zpow (sumCongrHom D E) (f, g) z
  simpa [sumCongrHom] using this.symm

theorem sumCongr_sameCycle_inl {E : Type*} (f : Perm D) (g : Perm E) (x : D) (y : D ⊕ E) :
    (Perm.sumCongr f g).SameCycle (Sum.inl x) y ↔ ∃ x', y = Sum.inl x' ∧ f.SameCycle x x' := by
  constructor
  · rintro ⟨z, hz⟩
    rw [sumCongr_zpow] at hz
    exact ⟨_, hz.symm, z, rfl⟩
  · rintro ⟨x', rfl, z, hz⟩
    exact ⟨z, by rw [sumCongr_zpow]; simp [hz]⟩

theorem sumCongr_sameCycle_inr {E : Type*} (f : Perm D) (g : Perm E) (x : E) (y : D ⊕ E) :
    (Perm.sumCongr f g).SameCycle (Sum.inr x) y ↔ ∃ x', y = Sum.inr x' ∧ g.SameCycle x x' := by
  constructor
  · rintro ⟨z, hz⟩
    rw [sumCongr_zpow] at hz
    exact ⟨_, hz.symm, z, rfl⟩
  · rintro ⟨x', rfl, z, hz⟩
    exact ⟨z, by rw [sumCongr_zpow]; simp [hz]⟩

theorem card_orbit_sumCongr {E : Type*} [Finite D] [Finite E] (f : Perm D) (g : Perm E) :
    Nat.card (OrbitClass (Perm.sumCongr f g)) =
      Nat.card (OrbitClass f) + Nat.card (OrbitClass g) := by
  let F : OrbitClass f ⊕ OrbitClass g → OrbitClass (Perm.sumCongr f g) :=
    Sum.elim
      (Quotient.lift (fun x => orbit (Perm.sumCongr f g) (Sum.inl x)) (fun a b hab =>
        orbit_eq_iff.mpr ((sumCongr_sameCycle_inl f g a _).mpr ⟨b, rfl, hab⟩)))
      (Quotient.lift (fun x => orbit (Perm.sumCongr f g) (Sum.inr x)) (fun a b hab =>
        orbit_eq_iff.mpr ((sumCongr_sameCycle_inr f g a _).mpr ⟨b, rfl, hab⟩)))
  have hF : Function.Bijective F := by
    constructor
    · rintro (a | a) (b | b) hab
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        have h : (Perm.sumCongr f g).SameCycle (Sum.inl a) (Sum.inl b) := orbit_eq_iff.mp hab
        obtain ⟨x', hx', hs⟩ := (sumCongr_sameCycle_inl f g _ _).mp h
        rw [Sum.inl.injEq] at hx'
        subst hx'
        exact congrArg Sum.inl (Quotient.sound hs)
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        have h : (Perm.sumCongr f g).SameCycle (Sum.inl a) (Sum.inr b) := orbit_eq_iff.mp hab
        obtain ⟨x', hx', _⟩ := (sumCongr_sameCycle_inl f g _ _).mp h
        exact absurd hx' Sum.inr_ne_inl
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        have h : (Perm.sumCongr f g).SameCycle (Sum.inr a) (Sum.inl b) := orbit_eq_iff.mp hab
        obtain ⟨x', hx', _⟩ := (sumCongr_sameCycle_inr f g _ _).mp h
        exact absurd hx' Sum.inl_ne_inr
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        have h : (Perm.sumCongr f g).SameCycle (Sum.inr a) (Sum.inr b) := orbit_eq_iff.mp hab
        obtain ⟨x', hx', hs⟩ := (sumCongr_sameCycle_inr f g _ _).mp h
        rw [Sum.inr.injEq] at hx'
        subst hx'
        exact congrArg Sum.inr (Quotient.sound hs)
    · intro q
      obtain ⟨y, rfl⟩ := orbit_surjective _ q
      rcases y with x | x
      · exact ⟨Sum.inl (Quotient.mk _ x), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ x), rfl⟩
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_sum]

/-- Orbit count of a permutation from a labelling of its orbits by representatives. -/
theorem orbitCard_of_representatives {D : Type*} [Finite D] (f : Perm D) {k : ℕ}
    (label : D → Fin k) (representative : Fin k → D)
    (hlabel : ∀ d, label (f d) = label d)
    (hrep : ∀ d, f.SameCycle d (representative (label d)))
    (hround : ∀ i, label (representative i) = i) : Nat.card (OrbitClass f) = k := by
  have hinv : ∀ a b, f.SameCycle a b → label a = label b := by
    intro a b hab
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, hlabel, ih]
  let e : OrbitClass f ≃ Fin k :=
    { toFun := Quotient.lift label hinv
      invFun := fun i => Quotient.mk _ (representative i)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ d => exact Quotient.sound (hrep d).symm
      right_inv := hround }
  simpa using Nat.card_congr e

/-! #### Closed sets and connectivity -/

theorem closed_symm [Finite D] {f : Perm D} {C : Set D} (h : ∀ x ∈ C, f x ∈ C) :
    ∀ x ∈ C, f.symm x ∈ C := by
  let F : C → C := fun x => ⟨f x.1, h x.1 x.2⟩
  have hinj : Function.Injective F := fun x y hxy =>
    Subtype.ext (f.injective (congrArg Subtype.val hxy))
  have hsurj := Finite.injective_iff_surjective.mp hinj
  intro y hy
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  have hfx : f x.1 = y := congrArg Subtype.val hx
  rw [← hfx, Equiv.symm_apply_apply]
  exact x.2

/-- Connectivity is the absence of proper nonempty closed sets. -/
theorem rc_iff [Finite D] (f g : Perm D) :
    RotationConnected f g ↔
      ∀ C : Set D, (∀ x ∈ C, f x ∈ C ∧ g x ∈ C) → ∀ x ∈ C, ∀ y, y ∈ C := by
  constructor
  · intro hc C hC x hx y
    obtain ⟨gs, hgs, hfold⟩ := (rotationConnected_iff f g).mp hc x y
    rw [← hfold]
    have key : ∀ (l : List (Perm D)) (z : D),
        (∀ a ∈ l, a = f ∨ a = f.symm ∨ a = g ∨ a = g.symm) → z ∈ C →
          l.foldl (fun x a => a x) z ∈ C := by
      intro l
      induction l with
      | nil => exact fun z _ hz => hz
      | cons a l ih =>
        intro z hl hz
        apply ih (a z) (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        rcases hl a List.mem_cons_self with rfl | rfl | rfl | rfl
        · exact (hC z hz).1
        · exact closed_symm (fun y hy => (hC y hy).1) z hz
        · exact (hC z hz).2
        · exact closed_symm (fun y hy => (hC y hy).2) z hz
    exact key gs x hgs hx
  · intro h
    rw [rotationConnected_iff]
    intro d e
    let C : Set D := {y | ∃ gs : List (Perm D),
      (∀ a ∈ gs, a = f ∨ a = f.symm ∨ a = g ∨ a = g.symm) ∧ gs.foldl (fun x a => a x) d = y}
    have hC : ∀ x ∈ C, f x ∈ C ∧ g x ∈ C := by
      rintro y ⟨gs, hgs, rfl⟩
      constructor
      · refine ⟨gs ++ [f], ?_, by simp⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hgs a ha
        · simp only [List.mem_singleton] at ha
          exact Or.inl ha
      · refine ⟨gs ++ [g], ?_, by simp⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hgs a ha
        · simp only [List.mem_singleton] at ha
          exact Or.inr (Or.inr (Or.inl ha))
    exact h C hC d ⟨[], by simp, rfl⟩ e

/-- Connectivity through edges and faces. -/
def EFConn (α φ : Perm D) : Prop :=
  ∀ C : Set D, (∀ x ∈ C, α x ∈ C ∧ φ x ∈ C) → ∀ x ∈ C, ∀ y, y ∈ C

theorem rotationConnected_iff_efConn [Finite D] (α σ : Perm D) (hα : ∀ d, α (α d) = d) :
    RotationConnected α σ ↔ EFConn α (α.trans σ) := by
  rw [rc_iff]
  constructor
  · intro h C hC
    apply h C
    intro x hx
    refine ⟨(hC x hx).1, ?_⟩
    have := (hC (α x) (hC x hx).1).2
    simpa [hα] using this
  · intro h C hC
    apply h C
    intro x hx
    refine ⟨(hC x hx).1, ?_⟩
    have := (hC (α x) (hC x hx).1).2
    simpa using this

end Orbits

/-! ### Rooted maps on a dart type -/

/-- A rooted map: edge involution, vertex rotation and root dart on a dart type. Faces are the
orbits of `face = edge.trans vertex`; the external face is the face of `edge root`. -/
structure AMap (D : Type) where
  /-- The edge involution. -/
  edge : Perm D
  /-- The vertex rotation. -/
  vertex : Perm D
  /-- The root dart. -/
  root : D

namespace AMap

variable {D : Type} (M : AMap D)

/-- Faces apply the edge involution first. -/
def face : Perm D := M.edge.trans M.vertex

theorem face_apply (d : D) : M.face d = M.vertex (M.edge d) := rfl

/-- External darts: the face on the right of the root. -/
def IsExt (d : D) : Prop := M.face.SameCycle (M.edge M.root) d

/-- The perimeter. -/
def perim : ℕ := Nat.card {d // M.IsExt d}

/-- The number of exterior vertices. -/
def extV : ℕ :=
  Nat.card {v : OrbitClass M.vertex // ∃ d, M.IsExt d ∧ orbit M.vertex d = v}

/-- The number of inner vertices. -/
def inner : ℕ :=
  Nat.card {v : OrbitClass M.vertex // ∀ d, orbit M.vertex d = v → ¬ M.IsExt d}

/-- The number of vertices. -/
def nV : ℕ := Nat.card (OrbitClass M.vertex)

/-- Simple boundary. -/
def Simple : Prop := M.extV = M.perim

/-- Triangulation with boundary. -/
def Tri : Prop :=
  ∀ f : OrbitClass M.face, f ≠ orbit M.face (M.edge M.root) →
    Nat.card {d // orbit M.face d = f} = 3

/-- Every face is a triangle (a triangulation of the sphere). -/
def AllTri : Prop := ∀ d, Tri3 M.face d

/-- The root edge is a loop. -/
def RootLoop : Prop := M.vertex.SameCycle M.root (M.edge M.root)

/-- A connected genus-zero rotation system. -/
def Valid : Prop :=
  (∀ d, M.edge (M.edge d) = d) ∧ (∀ d, M.edge d ≠ d) ∧ RotationConnected M.edge M.vertex ∧
    2 * (Nat.card (OrbitClass M.vertex) + Nat.card (OrbitClass M.face)) = Nat.card D + 4

theorem vertex_eq_face_edge {M : AMap D} (hα : ∀ d, M.edge (M.edge d) = d) (d : D) :
    M.vertex d = M.face (M.edge d) := by
  rw [face_apply, hα]

theorem isExt_face_iff (d : D) : M.IsExt (M.face d) ↔ M.IsExt d := by
  unfold IsExt
  exact ⟨fun h => h.trans (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _)).symm,
    fun h => h.trans (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _))⟩

theorem simple_iff [Finite D] : M.Simple ↔
    ∀ d d', M.IsExt d → M.IsExt d' → M.vertex.SameCycle d d' → d = d' := by
  let F : {d // M.IsExt d} →
      {v : OrbitClass M.vertex // ∃ d, M.IsExt d ∧ orbit M.vertex d = v} :=
    fun d => ⟨orbit M.vertex d.1, d.1, d.2, rfl⟩
  have hF : Function.Surjective F := by
    rintro ⟨v, d, hd, rfl⟩
    exact ⟨⟨d, hd⟩, rfl⟩
  have hinj : Function.Injective F ↔
      ∀ d d', M.IsExt d → M.IsExt d' → M.vertex.SameCycle d d' → d = d' := by
    constructor
    · intro h d d' hd hd' hs
      have := @h ⟨d, hd⟩ ⟨d', hd'⟩ (Subtype.ext (orbit_eq_iff.mpr hs))
      exact congrArg Subtype.val this
    · intro h a b hab
      exact Subtype.ext (h a.1 b.1 a.2 b.2 (orbit_eq_iff.mp (congrArg Subtype.val hab)))
  rw [← hinj]
  unfold Simple extV perim
  constructor
  · intro hc
    exact (hF.bijective_of_nat_card_le hc.ge).1
  · intro hi
    exact (Nat.card_eq_of_bijective F ⟨hi, hF⟩).symm

theorem natCard_vertex [Finite D] : M.nV = M.inner + M.extV := by
  classical
  let P : OrbitClass M.vertex → Prop := fun v => ∃ d, M.IsExt d ∧ orbit M.vertex d = v
  unfold nV
  rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum, add_comm]
  unfold inner extV
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  simp only [P, not_exists, not_and]
  exact ⟨fun h d hd hv => h d hv hd, fun h d hv hd => h d hd hv⟩

theorem tri_iff : M.Tri ↔
    ∀ d, ¬ M.IsExt d → Nat.card {d' // M.face.SameCycle d d'} = 3 := by
  have hcard (d : D) : Nat.card {d' // orbit M.face d' = orbit M.face d} =
      Nat.card {d' // M.face.SameCycle d d'} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro d'
    exact ⟨fun h => (orbit_eq_iff.mp h).symm, fun h => orbit_eq_iff.mpr h.symm⟩
  have hne (d : D) : orbit M.face d ≠ orbit M.face (M.edge M.root) ↔ ¬ M.IsExt d :=
    not_congr ⟨fun h => (orbit_eq_iff.mp h).symm, fun h => orbit_eq_iff.mpr h.symm⟩
  constructor
  · intro h d hd
    rw [← hcard]
    exact h _ ((hne d).mpr hd)
  · intro h f hf
    obtain ⟨d, rfl⟩ := orbit_surjective _ f
    rw [hcard]
    exact h d ((hne d).mp hf)

theorem allTri_iff [Finite D] : M.AllTri ↔ M.Tri ∧ M.perim = 3 := by
  rw [tri_iff]
  constructor
  · intro h
    exact ⟨fun d _ => (card_sameCycle_eq_three_iff _ _).mpr (h d),
      (card_sameCycle_eq_three_iff _ _).mpr (h _)⟩
  · rintro ⟨h, hp⟩ d
    rw [← card_sameCycle_eq_three_iff]
    by_cases hd : M.IsExt d
    · rw [← hp]
      unfold perim IsExt
      exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
        ⟨fun h' => hd.trans h', fun h' => hd.symm.trans h'⟩)
    · exact h d hd

end AMap

/-! ### Isomorphism -/

/-- Rooted isomorphism of maps on two dart types. -/
def AIso {D E : Type} (M : AMap D) (N : AMap E) : Prop :=
  ∃ e : D ≃ E, (∀ d, e (M.edge d) = N.edge (e d)) ∧ (∀ d, e (M.vertex d) = N.vertex (e d)) ∧
    e M.root = N.root

namespace AIso

variable {D E F : Type} {M : AMap D} {N : AMap E} {P : AMap F}

theorem refl (M : AMap D) : AIso M M :=
  ⟨Equiv.refl D, fun _ => rfl, fun _ => rfl, rfl⟩

theorem symm (h : AIso M N) : AIso N M := by
  obtain ⟨e, he, hv, hr⟩ := h
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · intro d
    apply e.injective
    simp [he]
  · intro d
    apply e.injective
    simp [hv]
  · rw [← hr]
    simp

theorem trans (h : AIso M N) (h' : AIso N P) : AIso M P := by
  obtain ⟨e, he, hv, hr⟩ := h
  obtain ⟨e', he', hv', hr'⟩ := h'
  exact ⟨e.trans e', fun d => by simp [he, he'], fun d => by simp [hv, hv'],
    by simp [hr, hr']⟩

end AIso

section Invariance

variable {D E : Type}

theorem conj_symm {f : Perm D} {g : Perm E} (e : D ≃ E) (h : ∀ d, e (f d) = g (e d))
    (y : E) : e (f.symm (e.symm y)) = g.symm y := by
  apply g.injective
  rw [← h]
  simp

theorem conj_zpow {f : Perm D} {g : Perm E} (e : D ≃ E) (h : ∀ d, e (f d) = g (e d))
    (z : ℤ) (d : D) : e ((f ^ z) d) = (g ^ z) (e d) := by
  induction z using Int.induction_on generalizing d with
  | zero => rfl
  | succ z ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih, h]
  | pred z ih =>
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih]
    congr 1
    have := conj_symm e h (e d)
    simpa only [Perm.inv_def, Equiv.symm_apply_apply] using this

theorem conj_sameCycle {f : Perm D} {g : Perm E} (e : D ≃ E)
    (h : ∀ d, e (f d) = g (e d)) {x y : D} : g.SameCycle (e x) (e y) ↔ f.SameCycle x y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, e.injective ?_⟩
    rw [conj_zpow e h, hz]
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← conj_zpow e h, hz]

/-- Orbits of conjugate permutations. -/
def orbitEquiv {f : Perm D} {g : Perm E} (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) :
    OrbitClass f ≃ OrbitClass g :=
  Quotient.congr e (fun _ _ => (conj_sameCycle e h).symm)

theorem orbitEquiv_orbit {f : Perm D} {g : Perm E} (e : D ≃ E)
    (h : ∀ d, e (f d) = g (e d)) (d : D) : orbitEquiv e h (orbit f d) = orbit g (e d) := by
  rw [orbit_eq_mk, orbit_eq_mk]
  rfl

theorem card_orbit_conj {f : Perm D} {g : Perm E} (e : D ≃ E)
    (h : ∀ d, e (f d) = g (e d)) : Nat.card (OrbitClass f) = Nat.card (OrbitClass g) :=
  Nat.card_congr (orbitEquiv e h)

variable {M : AMap D} {N : AMap E} {e : D ≃ E}
  (he : ∀ d, e (M.edge d) = N.edge (e d)) (hv : ∀ d, e (M.vertex d) = N.vertex (e d))

include he hv

theorem iso_face (d : D) : e (M.face d) = N.face (e d) := by
  rw [AMap.face_apply, AMap.face_apply, hv, he]

omit he in
theorem iso_nV : M.nV = N.nV := card_orbit_conj e hv

variable (hr : e M.root = N.root)
include hr

theorem iso_isExt (d : D) : N.IsExt (e d) ↔ M.IsExt d := by
  unfold AMap.IsExt
  rw [← hr, ← he]
  exact conj_sameCycle e (iso_face he hv)

theorem iso_perim : M.perim = N.perim :=
  Nat.card_congr (e.subtypeEquiv fun d => (iso_isExt he hv hr d).symm)

theorem iso_inner : M.inner = N.inner := by
  apply Nat.card_congr
  refine (orbitEquiv e hv).subtypeEquiv ?_
  intro v
  constructor
  · intro h d' hd'
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [iso_isExt he hv hr]
    apply h d
    apply (orbitEquiv e hv).injective
    rw [orbitEquiv_orbit, hd']
  · intro h d hd
    rw [← iso_isExt he hv hr]
    apply h
    rw [← orbitEquiv_orbit, hd]

theorem iso_extV : M.extV = N.extV := by
  apply Nat.card_congr
  refine (orbitEquiv e hv).subtypeEquiv ?_
  intro v
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨e d, (iso_isExt he hv hr d).mpr hd, (orbitEquiv_orbit e hv d).symm⟩
  · rintro ⟨d', hd', hv'⟩
    obtain ⟨d, rfl⟩ := e.surjective d'
    refine ⟨d, (iso_isExt he hv hr d).mp hd', ?_⟩
    apply (orbitEquiv e hv).injective
    rw [orbitEquiv_orbit, hv']

theorem iso_simple : M.Simple ↔ N.Simple := by
  unfold AMap.Simple
  rw [iso_extV he hv hr, iso_perim he hv hr]

theorem iso_tri : M.Tri ↔ N.Tri := by
  rw [AMap.tri_iff, AMap.tri_iff]
  have hcard (d : D) : Nat.card {d' // M.face.SameCycle d d'} =
      Nat.card {d' // N.face.SameCycle (e d) d'} :=
    Nat.card_congr (e.subtypeEquiv fun d' => (conj_sameCycle e (iso_face he hv)).symm)
  constructor
  · intro h d' hd'
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [← hcard]
    exact h d (fun hx => hd' ((iso_isExt he hv hr d).mpr hx))
  · intro h d hd
    rw [hcard]
    exact h (e d) (fun hx => hd ((iso_isExt he hv hr d).mp hx))

theorem iso_rootLoop : M.RootLoop ↔ N.RootLoop := by
  unfold AMap.RootLoop
  rw [← hr, ← he]
  exact (conj_sameCycle e hv).symm

omit hr in
theorem iso_allTri : M.AllTri ↔ N.AllTri := by
  have hf := iso_face he hv
  constructor
  · intro h d'
    obtain ⟨d, rfl⟩ := e.surjective d'
    obtain ⟨h1, h2, h3⟩ := h d
    refine ⟨fun h' => h1 (e.injective ?_), fun h' => h2 (e.injective ?_), ?_⟩
    · rw [hf, h']
    · rw [hf, hf, h']
    · rw [← hf, ← hf, ← hf, h3]
  · intro h d
    obtain ⟨h1, h2, h3⟩ := h (e d)
    refine ⟨fun h' => h1 ?_, fun h' => h2 ?_, e.injective ?_⟩
    · rw [← hf, h']
    · rw [← hf, ← hf, h']
    · rw [hf, hf, hf, h3]

omit hr in
theorem iso_rc [Finite D] [Finite E] (h : RotationConnected M.edge M.vertex) :
    RotationConnected N.edge N.vertex := by
  rw [rc_iff] at h ⊢
  intro C hC x hx y
  have hC' : ∀ d ∈ {d | e d ∈ C}, M.edge d ∈ {d | e d ∈ C} ∧ M.vertex d ∈ {d | e d ∈ C} := by
    intro d hd
    simp only [Set.mem_ofPred_eq] at hd ⊢
    rw [he, hv]
    exact hC _ hd
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  exact h _ hC' x' hx y'

omit hr in
theorem iso_valid [Finite D] [Finite E] (h : M.Valid) : N.Valid := by
  obtain ⟨hi, hf, hc, hg⟩ := h
  refine ⟨?_, ?_, iso_rc he hv hc, ?_⟩
  · intro d'
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [← he, ← he, hi]
  · intro d' hd
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [← he] at hd
    exact hf d (e.injective hd)
  · rw [← card_orbit_conj e hv, ← card_orbit_conj e (iso_face he hv), ← Nat.card_congr e]
    exact hg

end Invariance

namespace AIso

variable {D E : Type} {M : AMap D} {N : AMap E}

theorem perim_eq (h : AIso M N) : M.perim = N.perim := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_perim he hv hr

theorem inner_eq (h : AIso M N) : M.inner = N.inner := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_inner he hv hr

theorem nV_eq (h : AIso M N) : M.nV = N.nV := by
  obtain ⟨e, _, hv, _⟩ := h
  exact iso_nV (e := e) hv

theorem simple_iff (h : AIso M N) : M.Simple ↔ N.Simple := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_simple he hv hr

theorem tri_iff (h : AIso M N) : M.Tri ↔ N.Tri := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_tri he hv hr

theorem allTri_iff (h : AIso M N) : M.AllTri ↔ N.AllTri := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_allTri he hv

theorem rootLoop_iff (h : AIso M N) : M.RootLoop ↔ N.RootLoop := by
  obtain ⟨e, he, hv, hr⟩ := h
  exact iso_rootLoop he hv hr

theorem valid [Finite D] [Finite E] (h : AIso M N) (hM : M.Valid) : N.Valid := by
  obtain ⟨e, he, hv, _⟩ := h
  exact iso_valid he hv hM

theorem card_eq (h : AIso M N) : Nat.card D = Nat.card E := by
  obtain ⟨e, _, _, _⟩ := h
  exact Nat.card_congr e

end AIso

/-! ### Raw maps and quotient classes -/

/-- A raw boundary map as a rooted map on its darts. -/
def toA {m : ℕ} (R : RawBoundaryMap m) : AMap (Fin (2 * m)) :=
  ⟨R.rotation.edge, R.rotation.vertex, R.rootDart⟩

theorem toA_valid {m : ℕ} (R : RawBoundaryMap m) : (toA R).Valid := by
  refine ⟨R.rotation.edge_involutive, R.rotation.edge_fixedPointFree, R.rotation.connected, ?_⟩
  have h := R.rotation.genus_zero
  rw [show Nat.card (Fin (2 * m)) = 2 * m by simp]
  change 2 * (Nat.card (OrbitClass R.rotation.vertex) +
    Nat.card (OrbitClass (R.rotation.edge.trans R.rotation.vertex))) = 2 * m + 4
  omega

theorem aiso_iff_rawIso {m : ℕ} (R S : RawBoundaryMap m) :
    AIso (toA R) (toA S) ↔ RawBoundaryMapIso R S := by
  rw [rawBoundaryMapIso_iff]
  constructor
  · rintro ⟨e, he, hv, hr⟩
    exact ⟨e, he, hv, hr⟩
  · rintro ⟨e, he, hv, hr⟩
    exact ⟨e, he, hv, hr⟩

theorem sigma_eq_iff {k k' : ℕ} (R : RawBoundaryMap k) (S : RawBoundaryMap k') :
    (⟨k, BoundaryMap.ofRaw R⟩ : Σ m, BoundaryMap m) = ⟨k', BoundaryMap.ofRaw S⟩ ↔
      AIso (toA R) (toA S) := by
  constructor
  · intro h
    have hk : k = k' := congrArg Sigma.fst h
    subst hk
    have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact (aiso_iff_rawIso R S).mpr (BoundaryMap.ofRaw_eq_iff.mp h')
  · intro h
    have hc := h.card_eq
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
    have hk : k = k' := by omega
    subst hk
    rw [BoundaryMap.ofRaw_eq_iff.mpr ((aiso_iff_rawIso R S).mp h)]

section Realize

variable {D : Type}

theorem card_eq_two_mul {M : AMap D} (hM : M.Valid) :
    Nat.card D = 2 * (Nat.card D / 2) := by
  have := hM.2.2.2
  omega

/-- The dart numbering of a valid map. -/
def finEquiv [Finite D] {M : AMap D} (hM : M.Valid) : D ≃ Fin (2 * (Nat.card D / 2)) :=
  (Finite.equivFin D).trans (finCongr (card_eq_two_mul hM))

/-- The renumbered map on `Fin (2 * m)`. -/
def renum [Finite D] {M : AMap D} (hM : M.Valid) : AMap (Fin (2 * (Nat.card D / 2))) :=
  ⟨(finEquiv hM).permCongr M.edge, (finEquiv hM).permCongr M.vertex, finEquiv hM M.root⟩

theorem aiso_renum [Finite D] {M : AMap D} (hM : M.Valid) : AIso M (renum hM) :=
  ⟨finEquiv hM, fun d => by simp [renum, Equiv.permCongr_apply],
    fun d => by simp [renum, Equiv.permCongr_apply], rfl⟩

theorem renum_valid [Finite D] {M : AMap D} (hM : M.Valid) : (renum hM).Valid :=
  (aiso_renum hM).valid hM

/-- The raw boundary map of a valid map. -/
def toRaw [Finite D] {M : AMap D} (hM : M.Valid) : RawBoundaryMap (Nat.card D / 2) where
  rotation :=
    { edge := (renum hM).edge
      vertex := (renum hM).vertex
      edge_involutive := (renum_valid hM).1
      edge_fixedPointFree := (renum_valid hM).2.1
      connected := (renum_valid hM).2.2.1
      genus_zero := by
        have h := (renum_valid hM).2.2.2
        rw [show Nat.card (Fin (2 * (Nat.card D / 2))) = 2 * (Nat.card D / 2) by simp] at h
        change Nat.card (OrbitClass (renum hM).vertex) +
          Nat.card (OrbitClass (renum hM).face) = _
        omega }
  rootDart := (renum hM).root

theorem aiso_toRaw [Finite D] {M : AMap D} (hM : M.Valid) : AIso M (toA (toRaw hM)) :=
  aiso_renum hM

/-- The rooted quotient class of a valid map. -/
def realize [Finite D] (M : AMap D) (hM : M.Valid) : Σ m, BoundaryMap m :=
  ⟨Nat.card D / 2, BoundaryMap.ofRaw (toRaw hM)⟩

theorem realize_eq_iff [Finite D] {E : Type} [Finite E] {M : AMap D} {N : AMap E}
    (hM : M.Valid) (hN : N.Valid) : realize M hM = realize N hN ↔ AIso M N := by
  unfold realize
  rw [sigma_eq_iff]
  constructor
  · intro h
    exact (aiso_toRaw hM).trans (h.trans (aiso_toRaw hN).symm)
  · intro h
    exact (aiso_toRaw hM).symm.trans (h.trans (aiso_toRaw hN))

theorem realize_eq_mk_iff [Finite D] {M : AMap D} (hM : M.Valid) {k : ℕ}
    (R : RawBoundaryMap k) :
    realize M hM = ⟨k, BoundaryMap.ofRaw R⟩ ↔ AIso M (toA R) := by
  unfold realize
  rw [sigma_eq_iff]
  constructor
  · intro h
    exact (aiso_toRaw hM).trans h
  · intro h
    exact (aiso_toRaw hM).symm.trans h

theorem realize_perimeter [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).2.perimeter = M.perim := by
  change (BoundaryMap.ofRaw (toRaw hM)).perimeter = _
  rw [BoundaryMap.perimeter_ofRaw]
  exact ((aiso_toRaw hM).perim_eq).symm

theorem realize_inner [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).2.innerVertexCount = M.inner := by
  change (BoundaryMap.ofRaw (toRaw hM)).innerVertexCount = _
  rw [BoundaryMap.innerVertexCount_ofRaw]
  exact ((aiso_toRaw hM).inner_eq).symm

theorem realize_simple [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).2.IsSimpleBoundary ↔ M.Simple := by
  change (BoundaryMap.ofRaw (toRaw hM)).IsSimpleBoundary ↔ _
  rw [BoundaryMap.isSimpleBoundary_ofRaw]
  exact ((aiso_toRaw hM).simple_iff).symm

theorem realize_tri [Finite D] {M : AMap D} (hM : M.Valid) :
    (realize M hM).2.IsTriangulation ↔ M.Tri := by
  change (BoundaryMap.ofRaw (toRaw hM)).IsTriangulation ↔ _
  rw [BoundaryMap.isTriangulation_ofRaw]
  exact ((aiso_toRaw hM).tri_iff).symm

end Realize

/-! #### The chosen representatives -/

theorem ofRaw_chosenRaw {m : ℕ} (M : BoundaryMap m) : BoundaryMap.ofRaw (chosenRaw M) = M :=
  Function.surjInv_eq BoundaryMap.ofRaw_surjective M

theorem aiso_chosenRaw_ofRaw {m : ℕ} (R : RawBoundaryMap m) :
    AIso (toA (chosenRaw (BoundaryMap.ofRaw R))) (toA R) :=
  (aiso_iff_rawIso _ _).mpr (BoundaryMap.ofRaw_eq_iff.mp (ofRaw_chosenRaw _))

theorem realize_chosenRaw {m : ℕ} (M : BoundaryMap m) :
    realize (toA (chosenRaw M)) (toA_valid _) = ⟨m, M⟩ := by
  have h := (realize_eq_mk_iff (toA_valid (chosenRaw M)) (chosenRaw M)).mpr (AIso.refl _)
  rw [h, ofRaw_chosenRaw]

theorem aiso_chosenRaw_realize {D : Type} [Finite D] {X : AMap D} (hX : X.Valid) :
    AIso (toA (chosenRaw (realize X hX).2)) X :=
  (aiso_chosenRaw_ofRaw (toRaw hX)).trans (aiso_toRaw hX).symm

theorem closed_sameCycle {D : Type*} [Finite D] {f : Perm D} {C : Set D}
    (h : ∀ x ∈ C, f x ∈ C) {x y : D} (hx : x ∈ C) (hxy : f.SameCycle x y) : y ∈ C := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact h _ ih

/-! ### Slit gluing with a gadget -/

section Glue

variable {D G : Type} [DecidableEq D] [DecidableEq G]

/-- The edge involution of the slit gluing: `{ρ, α ρ}` and `{g₀, α_G g₀}` become
`{ρ, g₀}` and `{α_G g₀, α ρ}`. -/
def glueEdge (X : AMap D) (αG : Perm G) (g₀ : G) : Perm (D ⊕ G) :=
  swap (Sum.inl (X.edge X.root)) (Sum.inr g₀) * Perm.sumCongr X.edge αG *
    swap (Sum.inl (X.edge X.root)) (Sum.inr g₀)

/-- The slit gluing of `X` with the gadget `(α_G, φ_G)` at `g₀`, rooted at `r`. -/
def glue (X : AMap D) (αG φG : Perm G) (g₀ : G) (r : D ⊕ G) : AMap (D ⊕ G) :=
  ⟨glueEdge X αG g₀, (glueEdge X αG g₀).trans (Perm.sumCongr X.face φG), r⟩

variable (X : AMap D) (αG φG : Perm G) (g₀ : G)

theorem glueEdge_apply (x : D ⊕ G) : glueEdge X αG g₀ x =
    swap (Sum.inl (X.edge X.root)) (Sum.inr g₀)
      (Sum.map X.edge αG (swap (Sum.inl (X.edge X.root)) (Sum.inr g₀) x)) := rfl

theorem glue_vertex_apply (r : D ⊕ G) (x : D ⊕ G) : (glue X αG φG g₀ r).vertex x =
    Perm.sumCongr X.face φG (glueEdge X αG g₀ x) := rfl

theorem glueEdge_inl_root (hfix : X.edge X.root ≠ X.root) :
    glueEdge X αG g₀ (Sum.inl X.root) = Sum.inr g₀ := by
  rw [glueEdge_apply, swap_apply_of_ne_of_ne (by simpa using hfix.symm) Sum.inl_ne_inr]
  simp

theorem glueEdge_inl_edge_root (hfixG : αG g₀ ≠ g₀) :
    glueEdge X αG g₀ (Sum.inl (X.edge X.root)) = Sum.inr (αG g₀) := by
  rw [glueEdge_apply, swap_apply_left]
  simp only [_root_.Sum.map_inr]
  exact swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simpa using hfixG)

theorem glueEdge_inr_g₀ (hα : X.edge (X.edge X.root) = X.root) (hfix : X.edge X.root ≠ X.root) :
    glueEdge X αG g₀ (Sum.inr g₀) = Sum.inl X.root := by
  rw [glueEdge_apply, swap_apply_right]
  simp only [_root_.Sum.map_inl, hα]
  exact swap_apply_of_ne_of_ne (by simpa using hfix.symm) Sum.inl_ne_inr

theorem glueEdge_inr_αG (hαG : αG (αG g₀) = g₀) (hfixG : αG g₀ ≠ g₀) :
    glueEdge X αG g₀ (Sum.inr (αG g₀)) = Sum.inl (X.edge X.root) := by
  rw [glueEdge_apply, swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simpa using hfixG)]
  simp only [_root_.Sum.map_inr, hαG]
  exact swap_apply_right _ _

theorem glueEdge_inl_other {d : D} (h1 : d ≠ X.root) (h2 : d ≠ X.edge X.root) :
    glueEdge X αG g₀ (Sum.inl d) = Sum.inl (X.edge d) := by
  rw [glueEdge_apply, swap_apply_of_ne_of_ne (by simpa using h2) Sum.inl_ne_inr]
  simp only [_root_.Sum.map_inl]
  exact swap_apply_of_ne_of_ne (by simpa using fun h => h1 (X.edge.injective h))
    Sum.inl_ne_inr

theorem glueEdge_inr_other (hαG : ∀ g, αG (αG g) = g) {g : G} (h1 : g ≠ g₀)
    (h2 : g ≠ αG g₀) : glueEdge X αG g₀ (Sum.inr g) = Sum.inr (αG g) := by
  rw [glueEdge_apply, swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simpa using h1)]
  simp only [_root_.Sum.map_inr]
  refine swap_apply_of_ne_of_ne Sum.inr_ne_inl ?_
  simp only [ne_eq, Sum.inr.injEq]
  intro h
  apply h2
  rw [← h, hαG]

theorem glueEdge_involutive (hα : ∀ d, X.edge (X.edge d) = d) (hαG : ∀ g, αG (αG g) = g)
    (x : D ⊕ G) : glueEdge X αG g₀ (glueEdge X αG g₀ x) = x := by
  rw [glueEdge_apply, glueEdge_apply, swap_apply_self]
  have : ∀ y : D ⊕ G, Sum.map X.edge αG (Sum.map X.edge αG y) = y := by
    rintro (d | g) <;> simp [hα, hαG]
  rw [this, swap_apply_self]

theorem glueEdge_ne (hfix : ∀ d, X.edge d ≠ d) (hfixG : ∀ g, αG g ≠ g) (x : D ⊕ G) :
    glueEdge X αG g₀ x ≠ x := by
  have key : ∀ y : D ⊕ G, Sum.map X.edge αG y ≠ y := by
    rintro (d | g) <;> simp [hfix, hfixG]
  intro h
  apply key (swap (Sum.inl (X.edge X.root)) (Sum.inr g₀) x)
  have := congrArg (swap (Sum.inl (X.edge X.root)) (Sum.inr g₀)) h
  rwa [glueEdge_apply, swap_apply_self] at this

theorem glue_face (hα : ∀ d, X.edge (X.edge d) = d) (hαG : ∀ g, αG (αG g) = g)
    (r : D ⊕ G) : (glue X αG φG g₀ r).face = Perm.sumCongr X.face φG := by
  ext x
  change Perm.sumCongr X.face φG (glueEdge X αG g₀ (glueEdge X αG g₀ x)) = _
  rw [glueEdge_involutive X αG g₀ hα hαG]

/-- Gluing respects isomorphism. -/
theorem glue_aiso {D' : Type} [DecidableEq D'] {X : AMap D} {Y : AMap D'} (h : AIso X Y)
    (αG φG : Perm G) (g₀ : G) (r : D ⊕ G) (r' : D' ⊕ G)
    (hr : ∀ e : D ≃ D', e X.root = Y.root → Equiv.sumCongr e (Equiv.refl G) r = r') :
    AIso (glue X αG φG g₀ r) (glue Y αG φG g₀ r') := by
  obtain ⟨e, he, hv, hroot⟩ := h
  let E : D ⊕ G ≃ D' ⊕ G := Equiv.sumCongr e (Equiv.refl G)
  have hf : ∀ d, e (X.face d) = Y.face (e d) := iso_face he hv
  have hsw : ∀ x, E (swap (Sum.inl (X.edge X.root)) (Sum.inr g₀) x) =
      swap (Sum.inl (Y.edge Y.root)) (Sum.inr g₀) (E x) := by
    intro x
    have h1 : E (Sum.inl (X.edge X.root)) = Sum.inl (Y.edge Y.root) := by
      simp [E, he, hroot]
    have h2 : E (Sum.inr g₀) = Sum.inr g₀ := rfl
    rw [← h1, ← h2]
    exact (E.injective.swap_apply _ _ _).symm
  have hmap : ∀ y, E (Sum.map X.edge αG y) = Sum.map Y.edge αG (E y) := by
    rintro (d | g) <;> simp [E, he]
  have hedge : ∀ x, E (glueEdge X αG g₀ x) = glueEdge Y αG g₀ (E x) := by
    intro x
    rw [glueEdge_apply, glueEdge_apply, hsw, hmap, hsw]
  have hface : ∀ x, E (Perm.sumCongr X.face φG x) = Perm.sumCongr Y.face φG (E x) := by
    rintro (d | g) <;> simp [E, hf]
  refine ⟨E, hedge, fun x => ?_, hr e hroot⟩
  change E (Perm.sumCongr X.face φG (glueEdge X αG g₀ x)) =
    Perm.sumCongr Y.face φG (glueEdge Y αG g₀ (E x))
  rw [hface, hedge]

/-- A gluing isomorphism fixing the gadget restricts to an isomorphism. -/
theorem aiso_of_glue {D' : Type} [DecidableEq D'] {X : AMap D} {Y : AMap D'}
    (hαX : ∀ d, X.edge (X.edge d) = d) (hfixX : ∀ d, X.edge d ≠ d)
    (hαY : ∀ d, Y.edge (Y.edge d) = d) (hfixY : ∀ d, Y.edge d ≠ d)
    (hαG : ∀ g, αG (αG g) = g) (hfixG : ∀ g, αG g ≠ g) (e : D ⊕ G ≃ D' ⊕ G)
    (he : ∀ x, e (glueEdge X αG g₀ x) = glueEdge Y αG g₀ (e x))
    (hf : ∀ x, e (Perm.sumCongr X.face φG x) = Perm.sumCongr Y.face φG (e x))
    (hG : ∀ g, e (Sum.inr g) = Sum.inr g) : AIso X Y := by
  have hl : ∀ d, ∃ d', e (Sum.inl d) = Sum.inl d' := by
    intro d
    rcases h : e (Sum.inl d) with d' | g
    · exact ⟨d', rfl⟩
    · exact absurd (e.injective (h.trans (hG g).symm)) Sum.inl_ne_inr
  have hG' : ∀ g, e.symm (Sum.inr g) = Sum.inr g := fun g => by rw [e.symm_apply_eq, hG]
  have hl' : ∀ d', ∃ d, e.symm (Sum.inl d') = Sum.inl d := by
    intro d'
    rcases h : e.symm (Sum.inl d') with d | g
    · exact ⟨d, rfl⟩
    · exact absurd (e.symm.injective (h.trans (hG' g).symm)) Sum.inl_ne_inr
  choose f hf1 using hl
  choose f' hf2 using hl'
  have hff : ∀ d, f' (f d) = d := by
    intro d
    have := hf2 (f d)
    rw [← hf1 d, e.symm_apply_apply] at this
    exact (Sum.inl_injective this).symm
  have hff' : ∀ d', f (f' d') = d' := by
    intro d'
    have := hf1 (f' d')
    rw [← hf2 d', e.apply_symm_apply] at this
    exact (Sum.inl_injective this).symm
  have finj : Function.Injective f := fun a b h => by rw [← hff a, h, hff b]
  have hFf : ∀ d, f (X.face d) = Y.face (f d) := by
    intro d
    have := hf (Sum.inl d)
    simp only [Perm.sumCongr_apply, _root_.Sum.map_inl, hf1] at this
    exact Sum.inl_injective this
  have hroot : f X.root = Y.root := by
    have := he (Sum.inr g₀)
    rw [glueEdge_inr_g₀ X αG g₀ (hαX _) (hfixX _), hG,
      glueEdge_inr_g₀ Y αG g₀ (hαY _) (hfixY _), hf1] at this
    exact Sum.inl_injective this
  have hroot' : f (X.edge X.root) = Y.edge Y.root := by
    have := he (Sum.inr (αG g₀))
    rw [glueEdge_inr_αG X αG g₀ (hαG _) (hfixG _), hG,
      glueEdge_inr_αG Y αG g₀ (hαG _) (hfixG _), hf1] at this
    exact Sum.inl_injective this
  have hFe : ∀ d, f (X.edge d) = Y.edge (f d) := by
    intro d
    by_cases h1 : d = X.root
    · rw [h1, hroot, hroot']
    by_cases h2 : d = X.edge X.root
    · rw [h2, hαX, hroot', hαY, hroot]
    · have := he (Sum.inl d)
      rw [glueEdge_inl_other X αG g₀ h1 h2, hf1, hf1,
        glueEdge_inl_other Y αG g₀ (fun h => h1 (finj (h.trans hroot.symm)))
          (fun h => h2 (finj (h.trans hroot'.symm)))] at this
      exact Sum.inl_injective this
  refine ⟨⟨f, f', hff, hff'⟩, hFe, fun d => ?_, hroot⟩
  change f (X.vertex d) = Y.vertex (f d)
  rw [AMap.vertex_eq_face_edge hαX, AMap.vertex_eq_face_edge hαY, hFf, hFe]

theorem glue_efConn [Finite D] [Finite G] (hα : ∀ d, X.edge (X.edge d) = d)
    (hfix : ∀ d, X.edge d ≠ d) (hαG : ∀ g, αG (αG g) = g) (hfixG : ∀ g, αG g ≠ g)
    (hcyc : φG.SameCycle g₀ (αG g₀))
    (hGconn : ∀ C : Set G, (∀ g ∈ C, φG g ∈ C) →
      (∀ g ∈ C, g ≠ g₀ → g ≠ αG g₀ → αG g ∈ C) → ∀ g ∈ C, ∀ h, h ∈ C)
    (hX : EFConn X.edge X.face) : EFConn (glueEdge X αG g₀) (Perm.sumCongr X.face φG) := by
  intro C hC x hx
  have hφ : ∀ y ∈ C, Perm.sumCongr X.face φG y ∈ C := fun y hy => (hC y hy).2
  have hS : ∀ g h, φG.SameCycle g h → Sum.inr g ∈ C → Sum.inr h ∈ C := fun g h hgh hg =>
    closed_sameCycle hφ hg ((sumCongr_sameCycle_inr _ _ _ _).mpr ⟨h, rfl, hgh⟩)
  have hρ : Sum.inl X.root ∈ C ↔ Sum.inr g₀ ∈ C := by
    constructor
    · intro h
      have := (hC _ h).1
      rwa [glueEdge_inl_root X αG g₀ (hfix _)] at this
    · intro h
      have := (hC _ h).1
      rwa [glueEdge_inr_g₀ X αG g₀ (hα _) (hfix _)] at this
  have hαρ : Sum.inl (X.edge X.root) ∈ C ↔ Sum.inr (αG g₀) ∈ C := by
    constructor
    · intro h
      have := (hC _ h).1
      rwa [glueEdge_inl_edge_root X αG g₀ (hfixG _)] at this
    · intro h
      have := (hC _ h).1
      rwa [glueEdge_inr_αG X αG g₀ (hαG _) (hfixG _)] at this
  have hg₀ : Sum.inr g₀ ∈ C ↔ Sum.inr (αG g₀) ∈ C := ⟨hS _ _ hcyc, hS _ _ hcyc.symm⟩
  have hCD : ∀ d ∈ {d | Sum.inl d ∈ C},
      X.edge d ∈ {d | Sum.inl d ∈ C} ∧ X.face d ∈ {d | Sum.inl d ∈ C} := by
    intro d hd
    refine ⟨?_, hφ _ hd⟩
    by_cases h1 : d = X.root
    · rw [h1] at hd ⊢
      exact hαρ.mpr (hg₀.mp (hρ.mp hd))
    by_cases h2 : d = X.edge X.root
    · rw [h2] at hd ⊢
      change Sum.inl (X.edge (X.edge X.root)) ∈ C
      rw [hα]
      exact hρ.mpr (hg₀.mpr (hαρ.mp hd))
    · have := (hC _ hd).1
      rwa [glueEdge_inl_other X αG g₀ h1 h2] at this
  have hG1 : ∀ g ∈ {g | Sum.inr g ∈ C}, φG g ∈ {g | Sum.inr g ∈ C} := fun g hg => hφ _ hg
  have hG2 : ∀ g ∈ {g | Sum.inr g ∈ C}, g ≠ g₀ → g ≠ αG g₀ → αG g ∈ {g | Sum.inr g ∈ C} := by
    intro g hg h1 h2
    have := (hC _ hg).1
    rwa [glueEdge_inr_other X αG g₀ hαG h1 h2] at this
  have hgad : Sum.inr g₀ ∈ C := by
    rcases x with d | g
    · exact hρ.mp (hX _ hCD d hx X.root)
    · exact hGconn _ hG1 hG2 g hx g₀
  have hallG := hGconn _ hG1 hG2 g₀ hgad
  have hallD := hX _ hCD X.root (hρ.mpr hgad)
  rintro (d | g)
  · exact hallD d
  · exact hallG g

theorem efConn_of_glue (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)
    (hαG : ∀ g, αG (αG g) = g) (hfixG : ∀ g, αG g ≠ g)
    (h : EFConn (glueEdge X αG g₀) (Perm.sumCongr X.face φG)) : EFConn X.edge X.face := by
  intro C hC x hx y
  let C' : Set (D ⊕ G) := {z | Sum.elim (· ∈ C) (fun _ => X.root ∈ C) z}
  have hC' : ∀ z ∈ C', glueEdge X αG g₀ z ∈ C' ∧ Perm.sumCongr X.face φG z ∈ C' := by
    rintro (d | g) hz
    · change d ∈ C at hz
      refine ⟨?_, (hC d hz).2⟩
      by_cases h1 : d = X.root
      · rw [h1, glueEdge_inl_root X αG g₀ (hfix _)]
        rw [h1] at hz
        exact hz
      by_cases h2 : d = X.edge X.root
      · rw [h2, glueEdge_inl_edge_root X αG g₀ (hfixG _)]
        rw [h2] at hz
        have := (hC _ hz).1
        rw [hα] at this
        exact this
      · rw [glueEdge_inl_other X αG g₀ h1 h2]
        exact (hC d hz).1
    · change X.root ∈ C at hz
      refine ⟨?_, hz⟩
      by_cases h1 : g = g₀
      · rw [h1, glueEdge_inr_g₀ X αG g₀ (hα _) (hfix _)]
        exact hz
      by_cases h2 : g = αG g₀
      · rw [h2, glueEdge_inr_αG X αG g₀ (hαG _) (hfixG _)]
        exact (hC _ hz).1
      · rw [glueEdge_inr_other X αG g₀ hαG h1 h2]
        exact hz
  exact h C' hC' (Sum.inl x) hx (Sum.inl y)

theorem glue_valid [Finite D] [Finite G] (r : D ⊕ G) (hX : X.Valid)
    (hαG : ∀ g, αG (αG g) = g) (hfixG : ∀ g, αG g ≠ g)
    (hcyc : φG.SameCycle g₀ (αG g₀))
    (hGconn : ∀ C : Set G, (∀ g ∈ C, φG g ∈ C) →
      (∀ g ∈ C, g ≠ g₀ → g ≠ αG g₀ → αG g ∈ C) → ∀ g ∈ C, ∀ h, h ∈ C)
    (hV : (glue X αG φG g₀ r).nV = X.nV)
    (hFG : 2 * Nat.card (OrbitClass φG) = Nat.card G) : (glue X αG φG g₀ r).Valid := by
  obtain ⟨hα, hfix, hc, hg⟩ := hX
  refine ⟨glueEdge_involutive X αG g₀ hα hαG, glueEdge_ne X αG g₀ hfix hfixG, ?_, ?_⟩
  · refine (rotationConnected_iff_efConn (glue X αG φG g₀ r).edge (glue X αG φG g₀ r).vertex
      (glueEdge_involutive X αG g₀ hα hαG)).mpr ?_
    change EFConn _ (glue X αG φG g₀ r).face
    rw [glue_face X αG φG g₀ hα hαG]
    exact glue_efConn X αG φG g₀ hα hfix hαG hfixG hcyc hGconn
      ((rotationConnected_iff_efConn _ _ hα).mp hc)
  · change 2 * ((glue X αG φG g₀ r).nV + Nat.card (OrbitClass (glue X αG φG g₀ r).face)) = _
    rw [hV, glue_face X αG φG g₀ hα hαG, card_orbit_sumCongr, Nat.card_sum]
    unfold AMap.nV
    omega

theorem valid_of_glue [Finite D] [Finite G] (r : D ⊕ G) (hα : ∀ d, X.edge (X.edge d) = d)
    (hfix : ∀ d, X.edge d ≠ d) (hαG : ∀ g, αG (αG g) = g) (hfixG : ∀ g, αG g ≠ g)
    (hV : (glue X αG φG g₀ r).nV = X.nV)
    (hFG : 2 * Nat.card (OrbitClass φG) = Nat.card G) (h : (glue X αG φG g₀ r).Valid) :
    X.Valid := by
  obtain ⟨-, -, hc, hg⟩ := h
  refine ⟨hα, hfix, ?_, ?_⟩
  · rw [rotationConnected_iff_efConn _ _ hα]
    replace hc := (rotationConnected_iff_efConn (glue X αG φG g₀ r).edge
      (glue X αG φG g₀ r).vertex (glueEdge_involutive X αG g₀ hα hαG)).mp hc
    change EFConn _ (glue X αG φG g₀ r).face at hc
    rw [glue_face X αG φG g₀ hα hαG] at hc
    exact efConn_of_glue X αG φG g₀ hα hfix hαG hfixG hc
  · change 2 * ((glue X αG φG g₀ r).nV + Nat.card (OrbitClass (glue X αG φG g₀ r).face)) = _
      at hg
    rw [hV, glue_face X αG φG g₀ hα hαG, card_orbit_sumCongr, Nat.card_sum] at hg
    unfold AMap.nV at hg
    omega

end Glue

/-! ### The cap gadget: a loop enclosing a pendant edge -/

section CapGadget

/-- Gadget darts `0 = a`, `1 = b`, `2 = c`, `3 = c'`: edges `{a, b}` and `{c, c'}`. -/
def capαG : Perm (Fin 4) := swap 0 1 * swap 2 3

/-- Gadget faces: the triangle `(b c a)` and the monogon `(c')`. -/
def capφG : Perm (Fin 4) := swap 0 2 * swap 0 1

theorem fin4_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

theorem capαG_invol : ∀ g, capαG (capαG g) = g := by decide

theorem capαG_ne : ∀ g, capαG g ≠ g := by decide

theorem cap_hcyc : capφG.SameCycle 1 (capαG 1) := ⟨2, by decide⟩

theorem cap_gconn : ∀ C : Set (Fin 4), (∀ g ∈ C, capφG g ∈ C) →
    (∀ g ∈ C, g ≠ 1 → g ≠ capαG 1 → capαG g ∈ C) → ∀ g ∈ C, ∀ h, h ∈ C := by
  intro C h1 h2 g hg
  have e0 : capφG 0 = 1 := by decide
  have e1 : capφG 1 = 2 := by decide
  have e2 : capφG 2 = 0 := by decide
  have a2 : capαG 2 = 3 := by decide
  have a3 : capαG 3 = 2 := by decide
  have h2C : (2 : Fin 4) ∈ C := by
    rcases fin4_cases g with rfl | rfl | rfl | rfl
    · have := h1 _ (h1 _ hg)
      rwa [e0, e1] at this
    · have := h1 _ hg
      rwa [e1] at this
    · exact hg
    · have := h2 _ hg (by decide) (by decide)
      rwa [a3] at this
  have h0C : (0 : Fin 4) ∈ C := by
    have := h1 _ h2C
    rwa [e2] at this
  have h1C : (1 : Fin 4) ∈ C := by
    have := h1 _ h0C
    rwa [e0] at this
  have h3C : (3 : Fin 4) ∈ C := by
    have := h2 _ h2C (by decide) (by decide)
    rwa [a2] at this
  intro h
  rcases fin4_cases h with rfl | rfl | rfl | rfl <;> assumption

theorem cap_hFG : 2 * Nat.card (OrbitClass capφG) = Nat.card (Fin 4) := by
  have h : Nat.card (OrbitClass capφG) = 2 := by
    apply orbitCard_of_representatives _ (fun d : Fin 4 => if d = 3 then 1 else 0)
      (fun i : Fin 2 => if i = 1 then 3 else 0)
    · decide
    · intro d
      rcases fin4_cases d with rfl | rfl | rfl | rfl
      · exact SameCycle.refl _ _
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact SameCycle.refl _ _
    · decide
  rw [h, Nat.card_eq_fintype_card, Fintype.card_fin]

variable {D : Type} [DecidableEq D]

/-- The cap of a rooted map: the root edge doubled into a digon containing a loop at the root
vertex, rooted at the loop with the monogon on its right. -/
def cap (X : AMap D) : AMap (D ⊕ Fin 4) := glue X capαG capφG 1 (Sum.inr 2)

variable (X : AMap D) (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)

theorem cap_vertex (x : D ⊕ Fin 4) :
    (cap X).vertex x = Perm.sumCongr X.face capφG (glueEdge X capαG 1 x) := rfl

include hα hfix in
theorem cap_nV [Finite D] : (cap X).nV = X.nV := by
  have hρ : X.edge X.root ≠ X.root := hfix _
  let g : D ⊕ Fin 4 → D := Sum.elim id (fun i => if i = 1 then X.edge X.root else X.root)
  have vρ : (cap X).vertex (Sum.inl X.root) = Sum.inr 2 := by
    rw [cap_vertex, glueEdge_inl_root X capαG 1 hρ]
    exact congrArg Sum.inr (by decide)
  have vαρ : (cap X).vertex (Sum.inl (X.edge X.root)) = Sum.inr 1 := by
    rw [cap_vertex, glueEdge_inl_edge_root X capαG 1 (capαG_ne 1)]
    exact congrArg Sum.inr (by decide)
  have vd : ∀ d, d ≠ X.root → d ≠ X.edge X.root →
      (cap X).vertex (Sum.inl d) = Sum.inl (X.vertex d) := by
    intro d h1 h2
    rw [cap_vertex, glueEdge_inl_other X capαG 1 h1 h2]
    show Sum.inl (X.face (X.edge d)) = Sum.inl (X.vertex d)
    rw [AMap.face_apply, hα]
  have v1 : (cap X).vertex (Sum.inr 1) = Sum.inl (X.vertex (X.edge X.root)) := by
    rw [cap_vertex, glueEdge_inr_g₀ X capαG 1 (hα _) hρ]
    rfl
  have v0 : (cap X).vertex (Sum.inr 0) = Sum.inl (X.vertex X.root) := by
    have h := glueEdge_inr_αG X capαG 1 (capαG_invol 1) (capαG_ne 1)
    rw [show capαG 1 = 0 by decide] at h
    rw [cap_vertex, h]
    show Sum.inl (X.face (X.edge X.root)) = Sum.inl (X.vertex X.root)
    rw [AMap.face_apply, hα]
  have v2 : (cap X).vertex (Sum.inr 2) = Sum.inr 3 := by
    rw [cap_vertex, glueEdge_inr_other X capαG 1 capαG_invol (by decide) (by decide)]
    exact congrArg Sum.inr (by decide)
  have v3 : (cap X).vertex (Sum.inr 3) = Sum.inr 0 := by
    rw [cap_vertex, glueEdge_inr_other X capαG 1 capαG_invol (by decide) (by decide)]
    exact congrArg Sum.inr (by decide)
  have sc : ∀ d, X.vertex.SameCycle (X.vertex d) d := fun d => (sameCycle_of_eq rfl).symm
  have c30 : (cap X).vertex.SameCycle (Sum.inl X.root) (Sum.inr 0) :=
    (sameCycle_of_eq vρ).trans ((sameCycle_of_eq v2).trans (sameCycle_of_eq v3))
  apply card_orbitClass_eq_of_proj _ _ Sum.inl g
  · rintro (d | i)
    · by_cases h1 : d = X.root
      · rw [h1, vρ]
        exact SameCycle.refl _ _
      by_cases h2 : d = X.edge X.root
      · rw [h2, vαρ]
        exact SameCycle.refl _ _
      · rw [vd d h1 h2]
        exact sc d
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · rw [v0]
        exact sc _
      · rw [v1]
        exact sc _
      · rw [v2]
        exact SameCycle.refl _ _
      · rw [v3]
        exact SameCycle.refl _ _
  · intro d
    by_cases h1 : d = X.root
    · rw [h1]
      exact c30.trans (sameCycle_of_eq v0)
    by_cases h2 : d = X.edge X.root
    · rw [h2]
      exact (sameCycle_of_eq vαρ).trans (sameCycle_of_eq v1)
    · exact sameCycle_of_eq (vd d h1 h2)
  · rintro (d | i)
    · exact SameCycle.refl _ _
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact c30.symm
      · exact (sameCycle_of_eq vαρ).symm
      · exact (sameCycle_of_eq vρ).symm
      · exact ((sameCycle_of_eq vρ).trans (sameCycle_of_eq v2)).symm
  · intro d
    exact SameCycle.refl _ _

include hα hfix in
theorem cap_valid [Finite D] (hX : X.Valid) : (cap X).Valid :=
  glue_valid X capαG capφG 1 (Sum.inr 2) hX capαG_invol capαG_ne cap_hcyc cap_gconn
    (cap_nV X hα hfix) cap_hFG

include hα hfix in
theorem valid_of_cap [Finite D] (h : (cap X).Valid) : X.Valid :=
  valid_of_glue X capαG capφG 1 (Sum.inr 2) hα hfix capαG_invol capαG_ne
    (cap_nV X hα hfix) cap_hFG h

include hα in
theorem cap_face : (cap X).face = Perm.sumCongr X.face capφG :=
  glue_face X capαG capφG 1 hα capαG_invol _

include hα in
theorem cap_ext_card [Finite D] :
    Nat.card {y // (cap X).face.SameCycle ((cap X).edge (cap X).root) y} = 1 := by
  have he : (cap X).edge (cap X).root = Sum.inr 3 := by
    change glueEdge X capαG 1 (Sum.inr 2) = _
    rw [glueEdge_inr_other X capαG 1 capαG_invol (by decide) (by decide)]
    exact congrArg Sum.inr (by decide)
  rw [card_sameCycle_eq_one_iff, he, cap_face X hα]
  exact congrArg Sum.inr (by decide)

include hα in
theorem cap_perim [Finite D] : (cap X).perim = 1 := cap_ext_card X hα

include hα in
theorem cap_isExt_eq [Finite D] {y z : D ⊕ Fin 4} (hy : (cap X).IsExt y)
    (hz : (cap X).IsExt z) : y = z := by
  have hs := (Nat.card_eq_one_iff_unique.mp (cap_ext_card X hα)).1
  exact congrArg Subtype.val (@Subsingleton.elim _ hs ⟨y, hy⟩ ⟨z, hz⟩)

include hα in
theorem cap_simple [Finite D] : (cap X).Simple := by
  rw [AMap.simple_iff]
  intro d d' hd hd' _
  exact cap_isExt_eq X hα hd hd'

include hα in
theorem cap_tri_iff [Finite D] : (cap X).Tri ↔ X.AllTri := by
  have hext3 : (cap X).IsExt (Sum.inr 3) := by
    have he : (cap X).edge (cap X).root = Sum.inr 3 := by
      change glueEdge X capαG 1 (Sum.inr 2) = _
      rw [glueEdge_inr_other X capαG 1 capαG_invol (by decide) (by decide)]
      exact congrArg Sum.inr (by decide)
    unfold AMap.IsExt
    rw [he]
  rw [AMap.tri_iff, cap_face X hα]
  constructor
  · intro h d
    have hd : ¬ (cap X).IsExt (Sum.inl d) := fun hd =>
      Sum.inl_ne_inr (cap_isExt_eq X hα hd hext3)
    have := (card_sameCycle_eq_three_iff _ _).mp (h _ hd)
    simpa [Tri3] using this
  · intro h y hy
    rw [card_sameCycle_eq_three_iff]
    rcases y with d | i
    · have := h d
      simpa [Tri3] using this
    · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> first
        | exact absurd hext3 hy
        | (refine ⟨?_, ?_, ?_⟩ <;> simp only [Perm.sumCongr_apply, _root_.Sum.map_inr, ne_eq,
            Sum.inr.injEq] <;> decide)

include hα hfix in
theorem cap_inner [Finite D] : (cap X).inner + 1 = X.nV := by
  have h1 := (cap X).natCard_vertex
  have h2 : (cap X).extV = 1 := (cap_simple X hα).trans (cap_perim X hα)
  rw [cap_nV X hα hfix] at h1
  omega

end CapGadget

section CapGadget
variable {D : Type} [DecidableEq D]

theorem cap_edge_inr2 (X : AMap D) : glueEdge X capαG 1 (Sum.inr 2) = Sum.inr 3 := by
  rw [glueEdge_inr_other X capαG 1 capαG_invol (by decide) (by decide)]
  exact congrArg Sum.inr (by decide)

/-- The cap reflects isomorphism. -/
theorem aiso_of_cap_aiso {D' : Type} [DecidableEq D'] {X : AMap D} {Y : AMap D'}
    (hαX : ∀ d, X.edge (X.edge d) = d) (hfixX : ∀ d, X.edge d ≠ d)
    (hαY : ∀ d, Y.edge (Y.edge d) = d) (hfixY : ∀ d, Y.edge d ≠ d)
    (h : AIso (cap X) (cap Y)) : AIso X Y := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hf : ∀ x, e (Perm.sumCongr X.face capφG x) = Perm.sumCongr Y.face capφG (e x) := by
    intro x
    have := iso_face he hv x
    rwa [cap_face X hαX, cap_face Y hαY] at this
  have he' : ∀ x, e (glueEdge X capαG 1 x) = glueEdge Y capαG 1 (e x) := he
  have k : ∀ {Z : Type} (f : Perm Z) (i : Fin 4),
      Perm.sumCongr f capφG (Sum.inr i) = Sum.inr (capφG i) := fun _ _ => rfl
  have e2 : e (Sum.inr 2) = Sum.inr 2 := hr
  have e0 : e (Sum.inr 0) = Sum.inr 0 := by
    have := hf (Sum.inr 2)
    rw [e2, k, k, show capφG 2 = 0 by decide] at this
    exact this
  have e1 : e (Sum.inr 1) = Sum.inr 1 := by
    have := hf (Sum.inr 0)
    rw [e0, k, k, show capφG 0 = 1 by decide] at this
    exact this
  have e3 : e (Sum.inr 3) = Sum.inr 3 := by
    have := he' (Sum.inr 2)
    rw [e2, cap_edge_inr2, cap_edge_inr2] at this
    exact this
  refine aiso_of_glue capαG capφG 1 hαX hfixX hαY hfixY capαG_invol capαG_ne e he' hf ?_
  intro g
  rcases fin4_cases g with rfl | rfl | rfl | rfl <;> assumption

end CapGadget

/-! ### Cutting out a gadget -/

theorem sameCycle_fixed {D : Type*} [Finite D] {f : Perm D} {x y : D} (hx : f x = x)
    (h : f.SameCycle x y) : y = x :=
  closed_sameCycle (C := {x}) (fun w hw => by
    rw [Set.mem_singleton_iff] at hw ⊢
    rw [hw, hx]) (Set.mem_singleton x) h

section Unglue

variable {E G : Type} [Finite E] [DecidableEq E] [DecidableEq G]

/-- Every map containing a copy of the gadget glued along a slit is a gluing. -/
theorem exists_unglue (Y : AMap E) (hα : ∀ x, Y.edge (Y.edge x) = x)
    (hfix : ∀ x, Y.edge x ≠ x) (αG φG : Perm G) (g₀ : G) (hαG : ∀ g, αG (αG g) = g)
    (hfixG : ∀ g, αG g ≠ g) (ι : G → E) (hι : Function.Injective ι)
    (hU1 : ∀ i, Y.face (ι i) = ι (φG i))
    (hU2 : ∀ i, i ≠ g₀ → i ≠ αG g₀ → Y.edge (ι i) = ι (αG i))
    (hU3 : ∀ i, Y.edge (ι g₀) ≠ ι i) (hU3' : ∀ i, Y.edge (ι (αG g₀)) ≠ ι i) :
    ∃ (D₀ : Type) (_ : Finite D₀) (_ : DecidableEq D₀) (X₀ : AMap D₀) (ψ : E ≃ D₀ ⊕ G),
      (∀ d, X₀.edge (X₀.edge d) = d) ∧ (∀ d, X₀.edge d ≠ d) ∧
      (∀ x, ψ (Y.edge x) = glueEdge X₀ αG g₀ (ψ x)) ∧
      (∀ x, ψ (Y.face x) = Perm.sumCongr X₀.face φG (ψ x)) ∧
      (∀ i, ψ (ι i) = Sum.inr i) ∧ ψ (Y.edge (ι g₀)) = Sum.inl X₀.root := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, z = Y.edge (ι (αG g₀)) := ⟨_, rfl⟩
  obtain ⟨ρv, hρv⟩ : ∃ ρv, ρv = Y.edge (ι g₀) := ⟨_, rfl⟩
  have hzE : Y.edge z = ι (αG g₀) := by rw [hz, hα]
  have hρE : Y.edge ρv = ι g₀ := by rw [hρv, hα]
  have hzR : ∀ i, z ≠ ι i := by rw [hz]; exact hU3'
  have hρR : ∀ i, ρv ≠ ι i := by rw [hρv]; exact hU3
  have hgg : ι (αG g₀) ≠ ι g₀ := fun h => hfixG g₀ (hι h)
  have hzρ : z ≠ ρv := fun h => hgg (by rw [← hzE, ← hρE, h])
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm E, τ = swap (ι g₀) z := ⟨_, rfl⟩
  have τ1 : τ (ι g₀) = z := by rw [hτ, swap_apply_left]
  have τ2 : τ z = ι g₀ := by rw [hτ, swap_apply_right]
  have τ3 : ∀ x, x ≠ ι g₀ → x ≠ z → τ x = x := fun x h1 h2 => by
    rw [hτ, swap_apply_of_ne_of_ne h1 h2]
  have ττ : ∀ x, τ (τ x) = x := fun x => by rw [hτ, swap_apply_self]
  obtain ⟨αs, hαs⟩ : ∃ αs : Perm E, αs = τ * Y.edge * τ := ⟨_, rfl⟩
  have αs_apply : ∀ x, αs x = τ (Y.edge (τ x)) := fun x => by rw [hαs]; rfl
  have αs_invol : ∀ x, αs (αs x) = x := fun x => by rw [αs_apply, αs_apply, ττ, hα, ττ]
  have αs_ne : ∀ x, αs x ≠ x := fun x h => by
    rw [αs_apply] at h
    apply hfix (τ x)
    have := congrArg τ h
    rwa [ττ] at this
  have nz : ∀ i, ι i ≠ z := fun i h => hzR i h.symm
  have αs_g₀ : αs (ι g₀) = ι (αG g₀) := by
    rw [αs_apply, τ1, hzE, τ3 _ hgg (nz _)]
  have αs_αg₀ : αs (ι (αG g₀)) = ι g₀ := by
    rw [αs_apply, τ3 _ hgg (nz _), ← hz, τ2]
  have αs_other : ∀ i, i ≠ g₀ → i ≠ αG g₀ → αs (ι i) = ι (αG i) := by
    intro i h1 h2
    have h3 : αG i ≠ g₀ := fun h => h2 (by rw [← h, hαG])
    rw [αs_apply, τ3 _ (fun h => h1 (hι h)) (nz _), hU2 i h1 h2,
      τ3 _ (fun h => h3 (hι h)) (nz _)]
  have αs_ρ : αs ρv = z := by
    rw [αs_apply, τ3 _ (hρR _) (fun h => hzρ h.symm), hρE, τ1]
  have αs_out : ∀ x, x ∉ Set.range ι → x ≠ ρv → x ≠ z → αs x = Y.edge x := by
    intro x hx h1 h2
    have hx0 : x ≠ ι g₀ := fun h => hx ⟨g₀, h.symm⟩
    have e1 : Y.edge x ≠ ι g₀ := fun h => h1 (by rw [hρv, ← h, hα])
    have e2 : Y.edge x ≠ z := fun h => hx ⟨αG g₀, by rw [← hzE, ← h, hα]⟩
    rw [αs_apply, τ3 _ hx0 h2, τ3 _ e1 e2]
  have αs_range : ∀ i, αs (ι i) ∈ Set.range ι := by
    intro i
    by_cases h1 : i = g₀
    · rw [h1, αs_g₀]
      exact ⟨_, rfl⟩
    by_cases h2 : i = αG g₀
    · rw [h2, αs_αg₀]
      exact ⟨_, rfl⟩
    · rw [αs_other i h1 h2]
      exact ⟨_, rfl⟩
  have hRα : ∀ x, αs x ∉ Set.range ι ↔ x ∉ Set.range ι := by
    intro x
    constructor
    · rintro h ⟨i, rfl⟩
      exact h (αs_range i)
    · rintro hx ⟨i, hi⟩
      apply hx
      rw [← αs_invol x, ← hi]
      exact αs_range i
  have hRφ : ∀ x, Y.face x ∉ Set.range ι ↔ x ∉ Set.range ι := by
    intro x
    constructor
    · rintro h ⟨i, rfl⟩
      exact h ⟨φG i, (hU1 i).symm⟩
    · rintro h ⟨i, hi⟩
      apply h
      refine ⟨φG.symm i, Y.face.injective ?_⟩
      rw [hU1, Equiv.apply_symm_apply, hi]
  have hρout : ρv ∉ Set.range ι := fun ⟨i, hi⟩ => hρR i hi.symm
  have hzout : z ∉ Set.range ι := fun ⟨i, hi⟩ => hzR i hi.symm
  let αS : Perm {x : E // x ∉ Set.range ι} := αs.subtypePerm hRα
  let φS : Perm {x : E // x ∉ Set.range ι} := Y.face.subtypePerm hRφ
  let X₀ : AMap {x : E // x ∉ Set.range ι} := ⟨αS, αS.trans φS, ⟨ρv, hρout⟩⟩
  have hX₀α : ∀ d, X₀.edge (X₀.edge d) = d := fun d => Subtype.ext (αs_invol d.1)
  have hX₀fix : ∀ d, X₀.edge d ≠ d := fun d h => αs_ne d.1 (congrArg Subtype.val h)
  have hX₀face : ∀ d, (X₀.face d).1 = Y.face d.1 := fun d => by
    change Y.face (αs (αs d.1)) = Y.face d.1
    rw [αs_invol]
  have hX₀eroot : X₀.edge X₀.root = ⟨z, hzout⟩ := Subtype.ext αs_ρ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E ≃ {x : E // x ∉ Set.range ι} ⊕ G,
      ψ = (Equiv.sumCompl (fun x => x ∈ Set.range ι)).symm.trans
        ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective ι hι).symm)) :=
    ⟨_, rfl⟩
  have hψι : ∀ i, ψ (ι i) = Sum.inr i := by
    intro i
    have h1 : (Equiv.sumCompl (fun x => x ∈ Set.range ι)).symm (ι i) =
        Sum.inl ⟨ι i, ⟨i, rfl⟩⟩ := Equiv.sumCompl_symm_apply_of_pos _
    rw [hψ]
    simp only [Equiv.trans_apply, h1]
    change Sum.inr ((Equiv.ofInjective ι hι).symm _) = Sum.inr i
    exact congrArg Sum.inr (Equiv.ofInjective_symm_apply hι i)
  have hψout : ∀ x (h : x ∉ Set.range ι), ψ x = Sum.inl ⟨x, h⟩ := by
    intro x h
    have h1 : (Equiv.sumCompl (fun x => x ∈ Set.range ι)).symm x = Sum.inr ⟨x, h⟩ :=
      Equiv.sumCompl_symm_apply_of_neg _
    rw [hψ]
    simp only [Equiv.trans_apply, h1]
    rfl
  refine ⟨_, inferInstance, inferInstance, X₀, ψ, hX₀α, hX₀fix, ?_, ?_, hψι, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hx
      rw [hψι]
      by_cases h1 : i = g₀
      · rw [h1, ← hρv, hψout ρv hρout, glueEdge_inr_g₀ X₀ αG g₀ (hX₀α _) (hX₀fix _)]
      by_cases h2 : i = αG g₀
      · rw [h2, ← hz, hψout z hzout, glueEdge_inr_αG X₀ αG g₀ (hαG _) (hfixG _), hX₀eroot]
      · rw [hU2 i h1 h2, hψι, glueEdge_inr_other X₀ αG g₀ hαG h1 h2]
    · rw [hψout x hx]
      by_cases h1 : x = ρv
      · subst h1
        rw [hρE, hψι]
        exact (glueEdge_inl_root X₀ αG g₀ (hX₀fix _)).symm
      by_cases h2 : x = z
      · subst h2
        rw [hzE, hψι, show (⟨x, hx⟩ : {x : E // x ∉ Set.range ι}) = X₀.edge X₀.root from
          hX₀eroot.symm, glueEdge_inl_edge_root X₀ αG g₀ (hfixG _)]
      · have hout : Y.edge x ∉ Set.range ι := by
          rw [← αs_out x hx h1 h2]
          exact (hRα x).mpr hx
        rw [hψout _ hout, glueEdge_inl_other X₀ αG g₀
          (fun h => h1 (congrArg Subtype.val h)) (fun h => h2 (by rw [hX₀eroot] at h; exact congrArg Subtype.val h))]
        exact congrArg Sum.inl (Subtype.ext (αs_out x hx h1 h2).symm)
  · intro x
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hx
      rw [hU1, hψι, hψι]
      rfl
    · rw [hψout x hx, hψout _ ((hRφ x).mpr hx)]
      exact congrArg Sum.inl (Subtype.ext (hX₀face ⟨x, hx⟩).symm)

  · rw [← hρv, hψout ρv hρout]

omit [Finite E] [DecidableEq E] in
theorem aiso_glue_of_unglue {D₀ : Type} [DecidableEq D₀] {Y : AMap E}
    (hα : ∀ x, Y.edge (Y.edge x) = x) {αG φG : Perm G} {g₀ : G} {X₀ : AMap D₀}
    {ψ : E ≃ D₀ ⊕ G} (hE : ∀ x, ψ (Y.edge x) = glueEdge X₀ αG g₀ (ψ x))
    (hF : ∀ x, ψ (Y.face x) = Perm.sumCongr X₀.face φG (ψ x)) :
    AIso Y (glue X₀ αG φG g₀ (ψ Y.root)) :=
  ⟨ψ, hE, fun x => by rw [AMap.vertex_eq_face_edge hα, hF, hE]; rfl, rfl⟩

end Unglue

/-- A simple triangulation of the `1`-gon with at least two inner vertices is a cap. -/
theorem cap_inverse {E : Type} [Finite E] [DecidableEq E] (Y : AMap E) (hY : Y.Valid)
    (hp : Y.perim = 1) (htri : Y.Tri) (hn : 3 ≤ Y.nV) :
    ∃ (D₀ : Type) (_ : Finite D₀) (_ : DecidableEq D₀) (X₀ : AMap D₀),
      X₀.Valid ∧ X₀.AllTri ∧ X₀.nV = Y.nV ∧ AIso Y (cap X₀) := by
  obtain ⟨hα, hfix, hconn, hgenus⟩ := hY
  have hF1 : Y.face (Y.edge Y.root) = Y.edge Y.root := (card_sameCycle_eq_one_iff _ _).mp hp
  have hF2 : ¬ Y.IsExt Y.root := fun h => hfix _ (sameCycle_fixed hF1 h).symm
  obtain ⟨h1, h2, h3⟩ := (card_sameCycle_eq_three_iff _ _).mp ((Y.tri_iff.mp htri) _ hF2)
  have hab : Y.face Y.root ≠ Y.face (Y.face Y.root) := fun h =>
    h1 (Y.face.injective h).symm
  have hcc' : Y.root ≠ Y.edge Y.root := fun h => hfix _ h.symm
  have hac' : Y.face Y.root ≠ Y.edge Y.root := fun h => hab (by rw [h, hF1])
  have hbc' : Y.face (Y.face Y.root) ≠ Y.edge Y.root := fun h => hcc' (by
    have e := h3
    rw [h, hF1] at e
    exact e.symm)
  have hdeg : Y.edge (Y.face (Y.face Y.root)) ≠ Y.face Y.root := by
    intro hd
    have hd' : Y.edge (Y.face Y.root) = Y.face (Y.face Y.root) := by
      calc
        Y.edge (Y.face Y.root) = Y.edge (Y.edge (Y.face (Y.face Y.root))) := congrArg Y.edge hd.symm
        _ = _ := hα _
    let S : Set E := {Y.face Y.root, Y.face (Y.face Y.root), Y.root, Y.edge Y.root}
    have hS : ∀ x ∈ S, Y.edge x ∈ S ∧ Y.face x ∈ S := by
      intro x hx
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨Or.inr (Or.inl hd'), Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inl hd, Or.inr (Or.inr (Or.inl h3))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inl (hα _))), Or.inr (Or.inr (Or.inr hF1))⟩
    have hall := (rotationConnected_iff_efConn _ _ hα).mp hconn S hS Y.root (by simp [S])
    have va : Y.vertex (Y.face Y.root) = Y.root := by
      rw [AMap.vertex_eq_face_edge hα, hd', h3]
    have vc : Y.vertex Y.root = Y.edge Y.root := by
      rw [AMap.vertex_eq_face_edge hα, hF1]
    have hsurj : Function.Surjective (fun i : Fin 2 =>
        orbit Y.vertex (if i = 0 then Y.face Y.root else Y.face (Y.face Y.root))) := by
      intro q
      obtain ⟨x, rfl⟩ := orbit_surjective _ q
      have hx := hall x
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, orbit_eq_iff.mpr (sameCycle_of_eq va)⟩
      · exact ⟨0, orbit_eq_iff.mpr ((sameCycle_of_eq va).trans (sameCycle_of_eq vc))⟩
    have := Nat.card_le_card_of_surjective _ hsurj
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    unfold AMap.nV at hn
    omega
  let ι : Fin 4 → E := ![Y.face Y.root, Y.face (Y.face Y.root), Y.root, Y.edge Y.root]
  have ι0 : ι 0 = Y.face Y.root := rfl
  have ι1 : ι 1 = Y.face (Y.face Y.root) := rfl
  have ι2 : ι 2 = Y.root := rfl
  have ι3 : ι 3 = Y.edge Y.root := rfl
  have hι : Function.Injective ι := by
    intro i j h
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso
         simp only [ι0, ι1, ι2, ι3] at h
         first
          | exact hab h | exact hab h.symm | exact h1 h | exact h1 h.symm
          | exact hac' h | exact hac' h.symm | exact h2 h | exact h2 h.symm
          | exact hbc' h | exact hbc' h.symm | exact hcc' h | exact hcc' h.symm)
  have hU1 : ∀ i, Y.face (ι i) = ι (capφG i) := by
    intro i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [show capφG 0 = 1 by decide, ι0, ι1]
    · rw [show capφG 1 = 2 by decide]
      exact h3
    · rw [show capφG 2 = 0 by decide, ι2, ι0]
    · rw [show capφG 3 = 3 by decide]
      exact hF1
  have hU2 : ∀ i, i ≠ 1 → i ≠ capαG 1 → Y.edge (ι i) = ι (capαG i) := by
    intro i hi1 hi2
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact absurd (by decide : (0 : Fin 4) = capαG 1) hi2
    · exact absurd rfl hi1
    · rw [show capαG 2 = 3 by decide, ι2, ι3]
    · rw [show capαG 3 = 2 by decide]
      exact hα _
  have hU3 : ∀ i, Y.edge (ι 1) ≠ ι i := by
    intro i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact hdeg
    · exact hfix _
    · intro h
      apply hbc'
      have := congrArg Y.edge h
      rw [hα] at this
      exact this
    · intro h
      exact h2 (Y.edge.injective h)
  have hU3' : ∀ i, Y.edge (ι (capαG 1)) ≠ ι i := by
    rw [show capαG 1 = 0 by decide]
    intro i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact hfix _
    · intro h
      apply hdeg
      have := congrArg Y.edge h
      rw [hα] at this
      exact this.symm
    · intro h
      apply hac'
      have := congrArg Y.edge h
      rw [hα] at this
      exact this
    · intro h
      exact h1 (Y.edge.injective h)
  obtain ⟨D₀, hfin, hdec, X₀, ψ, hα₀, hfix₀, hE, hF, hψι, _⟩ :=
    exists_unglue Y hα hfix capαG capφG 1 capαG_invol capαG_ne ι hι hU1 hU2 hU3 hU3'
  have hiso : AIso Y (cap X₀) := by
    have h := aiso_glue_of_unglue hα hE hF (φG := capφG)
    have hr : ψ Y.root = Sum.inr 2 := hψι 2
    rw [hr] at h
    exact h
  have hvalid : (cap X₀).Valid := hiso.valid ⟨hα, hfix, hconn, hgenus⟩
  exact ⟨D₀, hfin, hdec, X₀, valid_of_cap X₀ hα₀ hfix₀ hvalid,
    (cap_tri_iff X₀ hα₀).mp (hiso.tri_iff.mp htri),
    (cap_nV X₀ hα₀ hfix₀).symm.trans hiso.nV_eq.symm, hiso⟩

/-! ### The cap bijection on rooted triangulations of the sphere -/

theorem isSphereTriangulation_ofRaw_iff {m : ℕ} (R : RawBoundaryMap m) :
    IsSphereTriangulation (some ⟨m, BoundaryMap.ofRaw R⟩) ↔ (toA R).AllTri := by
  rw [AMap.allTri_iff]
  unfold IsSphereTriangulation
  rw [ExposureBoundaryMap.perimeter_some, BoundaryMap.perimeter_ofRaw]
  exact and_congr (BoundaryMap.isTriangulation_ofRaw R) Iff.rfl

theorem mem_sphereTriangulations_iff {m : ℕ} (M : BoundaryMap m) (N : ℕ) :
    (some ⟨m, M⟩ : ExposureBoundaryMap) ∈ sphereTriangulations N ↔
      (toA (chosenRaw M)).AllTri ∧ (toA (chosenRaw M)).nV = N := by
  have h1 := isSphereTriangulation_ofRaw_iff (chosenRaw M)
  have h2 := ExposureBoundaryMap.totalVertexCount_some_ofRaw (chosenRaw M)
  rw [ofRaw_chosenRaw] at h1 h2
  constructor
  · rintro ⟨hs, hv⟩
    exact ⟨h1.mp hs, h2.symm.trans hv⟩
  · rintro ⟨hs, hv⟩
    exact ⟨h1.mpr hs, h2.trans hv⟩

theorem exists_some_of_mem {N : ℕ} {T : ExposureBoundaryMap}
    (hT : T ∈ sphereTriangulations N) : ∃ M : Σ m, BoundaryMap m, T = some M := by
  rcases T with _ | M
  · exact (hT.1.1 : False).elim
  · exact ⟨M, rfl⟩

/-- Rooted triangulations of the sphere with `N` vertices, on their chosen representatives. -/
def SphereRep (N : ℕ) : Type :=
  {M : Σ m, BoundaryMap m // (toA (chosenRaw M.2)).AllTri ∧ (toA (chosenRaw M.2)).nV = N}

/-- The inclusion of `SphereRep N` into `𝕋_N`. -/
def toSphereSet (N : ℕ) (M : SphereRep N) : sphereTriangulations N :=
  ⟨some M.1, (mem_sphereTriangulations_iff M.1.2 N).mpr M.2⟩

theorem toSphereSet_bijective (N : ℕ) : Function.Bijective (toSphereSet N) := by
  constructor
  · intro M₁ M₂ h
    apply Subtype.ext
    exact Option.some_injective _ (congrArg Subtype.val h)
  · rintro ⟨T, hT⟩
    obtain ⟨⟨m, M⟩, rfl⟩ := exists_some_of_mem hT
    exact ⟨⟨⟨m, M⟩, (mem_sphereTriangulations_iff M N).mp hT⟩, rfl⟩

/-- The cap of a finite rooted map, as a quotient class. -/
def capClass (M : Σ m, BoundaryMap m) : Σ k, BoundaryMap k :=
  realize (cap (toA (chosenRaw M.2)))
    (cap_valid _ (toA_valid _).1 (toA_valid _).2.1 (toA_valid _))

/-- The cap bijection `𝕋_N → 𝒯_{N-1,1}`. -/
def capF (N : ℕ) (M : SphereRep N) : SimpleBoundaryTriangulation (N - 1) 1 :=
  ⟨⟨capClass M.1, (realize_simple _).mpr (cap_simple _ (toA_valid _).1),
      (realize_perimeter _).trans (cap_perim _ (toA_valid _).1)⟩,
    (realize_tri _).mpr ((cap_tri_iff _ (toA_valid _).1).mpr M.2.1),
    (realize_inner _).trans (by
      have := cap_inner _ (toA_valid (chosenRaw M.1.2)).1 (toA_valid _).2.1
      rw [M.2.2] at this
      omega)⟩

theorem capF_injective (N : ℕ) : Function.Injective (capF N) := by
  intro M₁ M₂ h
  have h' : capClass M₁.1 = capClass M₂.1 := congrArg (fun T => T.1.1) h
  unfold capClass at h'
  rw [realize_eq_iff] at h'
  have hX := aiso_of_cap_aiso (toA_valid _).1 (toA_valid _).2.1 (toA_valid _).1
    (toA_valid _).2.1 h'
  have hs := (sigma_eq_iff _ _).mpr hX
  rw [ofRaw_chosenRaw, ofRaw_chosenRaw] at hs
  exact Subtype.ext hs

theorem capF_surjective (N : ℕ) (hN : 3 ≤ N) : Function.Surjective (capF N) := by
  intro Y
  obtain ⟨R, hR⟩ : ∃ R, R = chosenRaw Y.1.1.2 := ⟨_, rfl⟩
  have hRv := toA_valid R
  have hY1 : Y.1.1.2 = BoundaryMap.ofRaw R := by rw [hR, ofRaw_chosenRaw]
  have hp : (toA R).perim = 1 := by
    have := Y.1.2.2
    rw [hY1, BoundaryMap.perimeter_ofRaw] at this
    exact this
  have hs : (toA R).Simple := by
    have := Y.1.2.1
    rw [hY1, BoundaryMap.isSimpleBoundary_ofRaw] at this
    exact this
  have ht : (toA R).Tri := by
    have := Y.2.1
    rw [hY1, BoundaryMap.isTriangulation_ofRaw] at this
    exact this
  have hi : (toA R).inner = N - 1 := by
    have := Y.2.2
    rw [hY1, BoundaryMap.innerVertexCount_ofRaw] at this
    exact this
  have hn : (toA R).nV = N := by
    have h1 := (toA R).natCard_vertex
    have he : (toA R).extV = 1 := hs.trans hp
    omega
  obtain ⟨D₀, hfin, hdec, X₀, hX₀, htri₀, hn₀, hiso⟩ :=
    cap_inverse (toA R) hRv hp ht (by omega)
  refine ⟨⟨realize X₀ hX₀, (aiso_chosenRaw_realize hX₀).allTri_iff.mpr htri₀,
    (aiso_chosenRaw_realize hX₀).nV_eq.trans (hn₀.trans hn)⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change capClass (realize X₀ hX₀) = Y.1.1
  have hY : Y.1.1 = realize (toA R) hRv := by
    simpa only [hR] using (realize_chosenRaw Y.1.1.2).symm
  trans realize (toA R) hRv
  · unfold capClass
    rw [realize_eq_iff]
    exact (glue_aiso (aiso_chosenRaw_realize hX₀) capαG capφG 1 (Sum.inr 2) (Sum.inr 2)
      (fun _ _ => rfl)).trans hiso.symm
  · exact hY.symm

/-- Cutting the cap slit identifies rooted spheres with simple monogon triangulations. -/
def capEquiv {N : ℕ} (hN : 3 ≤ N) :
    sphereTriangulations N ≃ SimpleBoundaryTriangulation (N - 1) 1 :=
  (Equiv.ofBijective _ (toSphereSet_bijective N)).symm.trans
    (Equiv.ofBijective _ ⟨capF_injective N, capF_surjective N hN⟩)

theorem three_le_of_sphereRep {N : ℕ} (M : SphereRep N) : 3 ≤ N := by
  have h := edgeCount_simpleBoundaryTriangulation (capF N M)
  have h1 : (capF N M).1.1.1 = Nat.card (Fin (2 * M.1.1) ⊕ Fin 4) / 2 := rfl
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin] at h1
  have hm := (chosenRaw M.1.2).rootDart.pos
  omega

theorem card_sphereRep (N : ℕ) :
    Nat.card (SphereRep N) = Nat.card (sphereTriangulations N) :=
  Nat.card_eq_of_bijective _ (toSphereSet_bijective N)

/-- `𝕋_N` is finite. -/
theorem finite_sphereTriangulations (N : ℕ) : (sphereTriangulations N).Finite := by
  have := finite_simpleBoundaryTriangulation (N - 1) 1
  have : Finite (SphereRep N) := Finite.of_injective _ (capF_injective N)
  have : Finite (sphereTriangulations N) := Finite.of_surjective _ (toSphereSet_bijective N).2
  exact Set.toFinite _

/-- **FS-4.** `#𝕋_N = w_{N-1,1}` (and `𝕋_N = ∅` for `N ≤ 2`). -/
theorem card_sphereTriangulations (N : ℕ) :
    Nat.card (sphereTriangulations N) = if N ≤ 2 then 0 else w (N - 1) 1 := by
  rw [← card_sphereRep]
  split_ifs with hN
  · have : IsEmpty (SphereRep N) := ⟨fun M => by have := three_le_of_sphereRep M; omega⟩
    exact Nat.card_of_isEmpty
  · exact Nat.card_eq_of_bijective _ ⟨capF_injective N, capF_surjective N (by omega)⟩

/-! ### Opening a non-loop root edge into a digon -/

section DigonGadget

private def digonSwap : Perm (Fin 2) := swap 0 1

private theorem digonSwap_invol : ∀ i, digonSwap (digonSwap i) = i := by decide
private theorem digonSwap_ne : ∀ i, digonSwap i ≠ i := by decide
private theorem fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private theorem digonSwap_zero : digonSwap 0 = 1 := by decide
private theorem digonSwap_one : digonSwap 1 = 0 := by decide

private theorem digon_gconn (C : Set (Fin 2)) (hC : ∀ i ∈ C, digonSwap i ∈ C)
    (_ : ∀ i ∈ C, i ≠ 0 → i ≠ digonSwap 0 → digonSwap i ∈ C) :
    ∀ i ∈ C, ∀ j, j ∈ C := by
  intro i hi j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · exact hi
  · exact digonSwap_zero ▸ hC 0 hi
  · exact digonSwap_one ▸ hC 1 hi
  · exact hi

private theorem digon_face_count : 2 * Nat.card (OrbitClass digonSwap) = Nat.card (Fin 2) := by
  have hc : ∀ i : Fin 2, digonSwap.SameCycle 0 i := by
    intro i
    rcases fin2_cases i with rfl | rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_of_eq digonSwap_zero
  have hs : Subsingleton (OrbitClass digonSwap) := ⟨fun a b => by
    obtain ⟨i, rfl⟩ := orbit_surjective _ a
    obtain ⟨j, rfl⟩ := orbit_surjective _ b
    exact orbit_eq_iff.mpr ((hc i).symm.trans (hc j))⟩
  let : Nonempty (OrbitClass digonSwap) := ⟨orbit digonSwap 0⟩
  rw [Nat.card_unique, Nat.card_fin]

variable {D : Type} [DecidableEq D]

/-- Open the root edge, keeping the root dart and adding the two exterior darts. -/
private def digon (X : AMap D) : AMap (D ⊕ Fin 2) :=
  glue X digonSwap digonSwap 0 (Sum.inl X.root)

variable (X : AMap D) (hα : ∀ d, X.edge (X.edge d) = d) (hfix : ∀ d, X.edge d ≠ d)

include hα in
private theorem digon_face :
    (digon X).face = Perm.sumCongr X.face digonSwap :=
  glue_face X digonSwap digonSwap 0 hα digonSwap_invol _

include hfix in
private theorem digon_root_edge : (digon X).edge (digon X).root = Sum.inr 0 :=
  glueEdge_inl_root X digonSwap 0 (hfix _)

include hα hfix in
private theorem digon_vertex_orbits [Finite D] :
    (digon X).nV = X.nV ∧ ((digon X).RootLoop ↔ X.RootLoop) := by
  let g : D ⊕ Fin 2 → D := Sum.elim id (fun i => if i = 0 then X.edge X.root else X.root)
  have vρ : (digon X).vertex (Sum.inl X.root) = Sum.inr 1 := by
    rw [digon, glue_vertex_apply, glueEdge_inl_root X digonSwap 0 (hfix _)]
    exact congrArg Sum.inr digonSwap_zero
  have veρ : (digon X).vertex (Sum.inl (X.edge X.root)) = Sum.inr 0 := by
    rw [digon, glue_vertex_apply, glueEdge_inl_edge_root X digonSwap 0 (digonSwap_ne 0)]
    exact congrArg Sum.inr (by decide)
  have v0 : (digon X).vertex (Sum.inr 0) = Sum.inl (X.vertex (X.edge X.root)) := by
    rw [digon, glue_vertex_apply, glueEdge_inr_g₀ X digonSwap 0 (hα _) (hfix _)]
    rfl
  have v1 : (digon X).vertex (Sum.inr 1) = Sum.inl (X.vertex X.root) := by
    have e := glueEdge_inr_αG X digonSwap 0 (digonSwap_invol 0) (digonSwap_ne 0)
    rw [digonSwap_zero] at e
    rw [digon, glue_vertex_apply, e]
    change Sum.inl (X.face (X.edge X.root)) = Sum.inl (X.vertex X.root)
    rw [X.face_apply, hα]
  have vd : ∀ d, d ≠ X.root → d ≠ X.edge X.root →
      (digon X).vertex (Sum.inl d) = Sum.inl (X.vertex d) := by
    intro d h1 h2
    rw [digon, glue_vertex_apply, glueEdge_inl_other X digonSwap 0 h1 h2]
    change Sum.inl (X.face (X.edge d)) = Sum.inl (X.vertex d)
    rw [X.face_apply, hα]
  have sc (d : D) : X.vertex.SameCycle (X.vertex d) d := (sameCycle_of_eq rfl).symm
  have h1 : ∀ x, X.vertex.SameCycle (g ((digon X).vertex x)) (g x) := by
    rintro (d | i)
    · by_cases hr : d = X.root
      · rw [hr, vρ]
        exact SameCycle.refl _ _
      by_cases he : d = X.edge X.root
      · rw [he, veρ]
        exact SameCycle.refl _ _
      · rw [vd d hr he]
        exact sc d
    · rcases fin2_cases i with rfl | rfl
      · rw [v0]
        exact sc _
      · rw [v1]
        exact sc _
  have h2 : ∀ d, (digon X).vertex.SameCycle (Sum.inl d) (Sum.inl (X.vertex d)) := by
    intro d
    by_cases hr : d = X.root
    · rw [hr]
      exact (sameCycle_of_eq vρ).trans (sameCycle_of_eq v1)
    by_cases he : d = X.edge X.root
    · rw [he]
      exact (sameCycle_of_eq veρ).trans (sameCycle_of_eq v0)
    · exact sameCycle_of_eq (vd d hr he)
  have h3 : ∀ x, (digon X).vertex.SameCycle x (Sum.inl (g x)) := by
    rintro (d | i)
    · exact SameCycle.refl _ _
    · rcases fin2_cases i with rfl | rfl
      · exact (sameCycle_of_eq veρ).symm
      · exact (sameCycle_of_eq vρ).symm
  have h4 : ∀ d, X.vertex.SameCycle (g (Sum.inl d)) d := fun d => SameCycle.refl _ d
  refine ⟨card_orbitClass_eq_of_proj _ _ Sum.inl g h1 h2 h3 h4, ?_⟩
  unfold AMap.RootLoop
  rw [digon_root_edge X hfix]
  exact sameCycle_iff_of_proj (π := (digon X).vertex) (π₀ := X.vertex)
    h1 h2 h3 (Sum.inl X.root) (Sum.inr 0)

include hα hfix in
private theorem digon_valid [Finite D] (hX : X.Valid) : (digon X).Valid :=
  glue_valid X digonSwap digonSwap 0 (Sum.inl X.root) hX
    digonSwap_invol digonSwap_ne (sameCycle_of_eq rfl) digon_gconn
    (digon_vertex_orbits X hα hfix).1 digon_face_count

include hα hfix in
private theorem valid_of_digon [Finite D] (h : (digon X).Valid) : X.Valid :=
  valid_of_glue X digonSwap digonSwap 0 (Sum.inl X.root) hα hfix digonSwap_invol digonSwap_ne
    (digon_vertex_orbits X hα hfix).1 digon_face_count h

include hα hfix in
private theorem digon_perim [Finite D] : (digon X).perim = 2 := by
  unfold AMap.perim AMap.IsExt
  rw [digon_root_edge X hfix, digon_face X hα, card_sameCycle_eq_two_iff]
  exact ⟨fun h => digonSwap_ne 0 (Sum.inr.inj h), congrArg Sum.inr (digonSwap_invol 0)⟩

include hα hfix in
private theorem digon_isExt [Finite D] (d : D ⊕ Fin 2) :
    (digon X).IsExt d ↔ d = Sum.inr 0 ∨ d = Sum.inr 1 := by
  unfold AMap.IsExt
  rw [digon_root_edge X hfix, digon_face X hα]
  let S : Set (D ⊕ Fin 2) := {Sum.inr 0, Sum.inr 1}
  have hS : ∀ x ∈ S, Perm.sumCongr X.face digonSwap x ∈ S := by
    intro x hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (congrArg Sum.inr digonSwap_zero)
    · exact Or.inl (congrArg Sum.inr digonSwap_one)
  constructor
  · exact closed_sameCycle hS (by simp [S])
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact sameCycle_of_eq (congrArg Sum.inr digonSwap_zero)

include hα hfix in
private theorem digon_simple_iff [Finite D] : (digon X).Simple ↔ ¬ X.RootLoop := by
  have h01 : (digon X).vertex.SameCycle (Sum.inr 0) (Sum.inr 1) ↔ X.RootLoop := by
    have hstep : (digon X).vertex (digon X).root = Sum.inr 1 := by
      change (digon X).vertex (Sum.inl X.root) = _
      rw [digon, glue_vertex_apply, glueEdge_inl_root X digonSwap 0 (hfix _)]
      exact congrArg Sum.inr digonSwap_zero
    rw [← (digon_vertex_orbits X hα hfix).2]
    unfold AMap.RootLoop
    rw [digon_root_edge X hfix]
    have h := sameCycle_of_eq hstep
    exact ⟨fun hc => h.trans hc.symm, fun hc => hc.symm.trans h⟩
  rw [AMap.simple_iff]
  constructor
  · intro hs hl
    have he := hs (Sum.inr 0) (Sum.inr 1) ((digon_isExt X hα hfix _).mpr (Or.inl rfl))
      ((digon_isExt X hα hfix _).mpr (Or.inr rfl)) (h01.mpr hl)
    exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj he)
  · intro hn d d' hd hd' hc
    rcases (digon_isExt X hα hfix _).mp hd with rfl | rfl <;>
      rcases (digon_isExt X hα hfix _).mp hd' with rfl | rfl
    · rfl
    · exact (hn (h01.mp hc)).elim
    · exact (hn (h01.mp hc.symm)).elim
    · rfl

include hα hfix in
private theorem digon_tri_iff [Finite D] : (digon X).Tri ↔ X.AllTri := by
  rw [AMap.tri_iff, digon_face X hα]
  constructor
  · intro h d
    have hd : ¬ (digon X).IsExt (Sum.inl d) := by
      rw [digon_isExt X hα hfix]
      simp
    have := (card_sameCycle_eq_three_iff _ _).mp (h _ hd)
    simpa [Tri3] using this
  · intro h d hd
    rw [card_sameCycle_eq_three_iff]
    rcases d with x | i
    · simpa [Tri3] using h x
    · exact (hd ((digon_isExt X hα hfix _).mpr (by
        rcases fin2_cases i with rfl | rfl <;> simp))).elim

private theorem digon_aiso {D' : Type} [DecidableEq D'] {X : AMap D} {Y : AMap D'}
    (h : AIso X Y) : AIso (digon X) (digon Y) :=
  glue_aiso h digonSwap digonSwap 0 (Sum.inl X.root) (Sum.inl Y.root)
    (fun e he => congrArg Sum.inl (show e X.root = Y.root from he))

private theorem aiso_of_digon_aiso {D' : Type} [DecidableEq D'] {X : AMap D} {Y : AMap D'}
    (hX : X.Valid) (hY : Y.Valid) (h : AIso (digon X) (digon Y)) : AIso X Y := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hf : ∀ x, e (Perm.sumCongr X.face digonSwap x) =
      Perm.sumCongr Y.face digonSwap (e x) := by
    intro x
    have := iso_face he hv x
    rwa [digon_face X hX.1, digon_face Y hY.1] at this
  have e0 : e (Sum.inr 0) = Sum.inr 0 := by
    have := he (digon X).root
    rwa [digon_root_edge X hX.2.1, hr, digon_root_edge Y hY.2.1] at this
  have e1 : e (Sum.inr 1) = Sum.inr 1 := by
    have := hf (Sum.inr 0)
    simpa only [e0, Perm.sumCongr_apply, _root_.Sum.map_inr, digonSwap_zero] using this
  exact aiso_of_glue digonSwap digonSwap 0 hX.1 hX.2.1 hY.1 hY.2.1
    digonSwap_invol digonSwap_ne e he hf (fun i => by
      rcases fin2_cases i with rfl | rfl <;> assumption)

end DigonGadget

/-- A simple triangulated digon with an inner vertex comes from opening a non-loop root edge. -/
private theorem digon_inverse {E : Type} [Finite E] [DecidableEq E] (Y : AMap E)
    (hY : Y.Valid) (hp : Y.perim = 2) (hs : Y.Simple) (ht : Y.Tri) (hn : 3 ≤ Y.nV) :
    ∃ (D₀ : Type) (_ : Finite D₀) (_ : DecidableEq D₀) (X₀ : AMap D₀),
      X₀.Valid ∧ X₀.AllTri ∧ ¬ X₀.RootLoop ∧ X₀.nV = Y.nV ∧ AIso Y (digon X₀) := by
  let a := Y.edge Y.root
  let b := Y.face a
  obtain ⟨hb, hba⟩ := (card_sameCycle_eq_two_iff Y.face a).mp hp
  let ι : Fin 2 → E := fun i => if i = 0 then a else b
  have ι0 : ι 0 = a := rfl
  have ι1 : ι 1 = b := rfl
  have hι : Function.Injective ι := by
    intro i j h
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rfl
    · exact (hb h.symm).elim
    · exact (hb h).elim
    · rfl
  have hF : ∀ i, Y.face (ι i) = ι (digonSwap i) := by
    intro i
    rcases fin2_cases i with rfl | rfl
    · rw [digonSwap_zero, ι0, ι1]
    · rw [digonSwap_one, ι0, ι1]
      exact hba
  -- Paired exterior darts would make the exterior face the entire connected map.
  have hab : Y.edge a ≠ b := by
    intro he
    have he' : Y.edge b = a := (congrArg Y.edge he).symm.trans (hY.1 a)
    let S : Set E := {a, b}
    have hS : ∀ x ∈ S, Y.edge x ∈ S ∧ Y.face x ∈ S := by
      intro x hx
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl
      · exact ⟨Or.inr he, Or.inr rfl⟩
      · exact ⟨Or.inl he', Or.inl hba⟩
    have hall := (rotationConnected_iff_efConn _ _ hY.1).mp hY.2.2.1 S hS a (by simp [S])
    have hsurj : Function.Surjective (orbit Y.vertex ∘ ι) := by
      intro q
      obtain ⟨x, rfl⟩ := orbit_surjective _ q
      have hx := hall x
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have hcard := Nat.card_le_card_of_surjective _ hsurj
    rw [Nat.card_fin] at hcard
    unfold AMap.nV at hn
    omega
  have hU2 : ∀ i, i ≠ 0 → i ≠ digonSwap 0 → Y.edge (ι i) = ι (digonSwap i) := by
    intro i h0 h1
    rcases fin2_cases i with rfl | rfl
    · exact (h0 rfl).elim
    · exact (h1 digonSwap_zero.symm).elim
  have hU3 : ∀ i, Y.edge (ι 0) ≠ ι i := by
    intro i
    rcases fin2_cases i with rfl | rfl
    · exact hY.2.1 a
    · exact hab
  have hU3' : ∀ i, Y.edge (ι (digonSwap 0)) ≠ ι i := by
    rw [digonSwap_zero, ι1]
    intro i
    rcases fin2_cases i with rfl | rfl
    · intro he
      exact hab ((congrArg Y.edge he).symm.trans (hY.1 b))
    · exact hY.2.1 b
  obtain ⟨D₀, hfin, hdec, X₀, ψ, hα, hfix, he, hf, _, hroot⟩ :=
    exists_unglue Y hY.1 hY.2.1 digonSwap digonSwap 0 digonSwap_invol digonSwap_ne
      ι hι hF hU2 hU3 hU3'
  have hiso : AIso Y (digon X₀) := by
    have h := aiso_glue_of_unglue hY.1 he hf
    rw [ι0, show Y.edge a = Y.root from hY.1 _] at hroot
    rw [hroot] at h
    exact h
  exact ⟨D₀, hfin, hdec, X₀, valid_of_digon X₀ hα hfix (hiso.valid hY),
    (digon_tri_iff X₀ hα hfix).mp (hiso.tri_iff.mp ht),
    (digon_simple_iff X₀ hα hfix).mp (hiso.simple_iff.mp hs),
    (digon_vertex_orbits X₀ hα hfix).1.symm.trans hiso.nV_eq.symm, hiso⟩

/-! ### The digon bijection on quotient classes -/

private theorem isRootLoop_some_iff {m : ℕ} (M : BoundaryMap m) :
    IsRootLoop (some ⟨m, M⟩) ↔ (toA (chosenRaw M)).RootLoop := by
  change (∃ k : ℕ, (⇑(chosenRaw M).rotation.vertex)^[k] (chosenRaw M).rootDart =
      (chosenRaw M).rotation.edge (chosenRaw M).rootDart) ↔
      (chosenRaw M).rotation.vertex.SameCycle (chosenRaw M).rootDart
        ((chosenRaw M).rotation.edge (chosenRaw M).rootDart)
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by simpa only [Equiv.Perm.coe_pow] using hk⟩

private def NonLoopSphereRep (N : ℕ) : Type :=
  {M : SphereRep N // ¬ (toA (chosenRaw M.1.2)).RootLoop}

private def toNonLoopSphere (N : ℕ) (M : NonLoopSphereRep N) :
    {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬ IsRootLoop T} :=
  ⟨(toSphereSet N M.1).1, (toSphereSet N M.1).2, fun h => M.2 ((isRootLoop_some_iff _).mp h)⟩

private theorem toNonLoopSphere_bijective (N : ℕ) : Function.Bijective (toNonLoopSphere N) := by
  constructor
  · intro M₁ M₂ h
    apply Subtype.ext
    apply (toSphereSet_bijective N).1
    have hval := congrArg Subtype.val h
    exact Subtype.ext hval
  · rintro ⟨T, hT, hloop⟩
    obtain ⟨⟨m, M⟩, rfl⟩ := exists_some_of_mem hT
    exact ⟨⟨⟨⟨m, M⟩, (mem_sphereTriangulations_iff M N).mp hT⟩,
      fun h => hloop ((isRootLoop_some_iff M).mpr h)⟩, rfl⟩

private def digonClass (M : Σ m, BoundaryMap m) : Σ k, BoundaryMap k :=
  realize (digon (toA (chosenRaw M.2)))
    (digon_valid _ (toA_valid _).1 (toA_valid _).2.1 (toA_valid _))

private def digonF (N : ℕ) (M : NonLoopSphereRep N) : SimpleBoundaryTriangulation (N - 2) 2 := by
  let X := toA (chosenRaw M.1.1.2)
  have hv : X.Valid := toA_valid _
  have hs : (digon X).Simple := (digon_simple_iff X hv.1 hv.2.1).mpr M.2
  have hp : (digon X).perim = 2 := digon_perim X hv.1 hv.2.1
  refine ⟨⟨digonClass M.1.1, (realize_simple _).mpr hs, (realize_perimeter _).trans hp⟩,
    (realize_tri _).mpr ((digon_tri_iff X hv.1 hv.2.1).mpr M.1.2.1),
    (realize_inner _).trans ?_⟩
  have he : (digon X).extV = 2 := hs.trans hp
  have h := (digon X).natCard_vertex
  have hV : (digon X).nV = N := (digon_vertex_orbits X hv.1 hv.2.1).1.trans M.1.2.2
  change (digon X).inner = N - 2
  omega

private theorem digonF_injective (N : ℕ) : Function.Injective (digonF N) := by
  intro M₁ M₂ h
  have h' : digonClass M₁.1.1 = digonClass M₂.1.1 := congrArg (fun T => T.1.1) h
  unfold digonClass at h'
  rw [realize_eq_iff] at h'
  have hX := aiso_of_digon_aiso (toA_valid _) (toA_valid _) h'
  have hs := (sigma_eq_iff _ _).mpr hX
  rw [ofRaw_chosenRaw, ofRaw_chosenRaw] at hs
  exact Subtype.ext (Subtype.ext hs)

private theorem digonF_surjective (N : ℕ) (hN : 3 ≤ N) : Function.Surjective (digonF N) := by
  intro Y
  let R := chosenRaw Y.1.1.2
  have hRv := toA_valid R
  have hY1 : Y.1.1.2 = BoundaryMap.ofRaw R := (ofRaw_chosenRaw _).symm
  have hp : (toA R).perim = 2 := by
    have := Y.1.2.2
    rwa [hY1, BoundaryMap.perimeter_ofRaw] at this
  have hs : (toA R).Simple := by
    have := Y.1.2.1
    rwa [hY1, BoundaryMap.isSimpleBoundary_ofRaw] at this
  have ht : (toA R).Tri := by
    have := Y.2.1
    rwa [hY1, BoundaryMap.isTriangulation_ofRaw] at this
  have hi : (toA R).inner = N - 2 := by
    have := Y.2.2
    rwa [hY1, BoundaryMap.innerVertexCount_ofRaw] at this
  have hn : (toA R).nV = N := by
    have h := (toA R).natCard_vertex
    have he : (toA R).extV = 2 := hs.trans hp
    omega
  obtain ⟨D₀, hfin, hdec, X₀, hX₀, ht₀, hl₀, hn₀, hiso⟩ :=
    digon_inverse (toA R) hRv hp hs ht (by omega)
  have hrep := aiso_chosenRaw_realize hX₀
  refine ⟨⟨⟨realize X₀ hX₀, hrep.allTri_iff.mpr ht₀, hrep.nV_eq.trans (hn₀.trans hn)⟩,
    fun h => hl₀ (hrep.rootLoop_iff.mp h)⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change digonClass (realize X₀ hX₀) = Y.1.1
  trans realize (toA R) hRv
  · unfold digonClass
    rw [realize_eq_iff]
    exact (digon_aiso hrep).trans hiso.symm
  · exact realize_chosenRaw _

/-- Slitting the root edge gives a simple triangulated digon. -/
@[no_expose] def digonEquiv {N : ℕ} (hN : 3 ≤ N) :
    {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬ IsRootLoop T} ≃
      SimpleBoundaryTriangulation (N - 2) 2 :=
  (Equiv.ofBijective _ (toNonLoopSphere_bijective N)).symm.trans
    (Equiv.ofBijective _ ⟨digonF_injective N, digonF_surjective N hN⟩)

/-- **FS-5.** Spheres with a non-loop root edge are counted by the digon coefficient. -/
theorem card_sphereTriangulations_not_rootLoop (N : ℕ) (hN : 3 ≤ N) :
    Nat.card {T : ExposureBoundaryMap // T ∈ sphereTriangulations N ∧ ¬ IsRootLoop T} =
      w (N - 2) 2 :=
  Nat.card_congr (digonEquiv hN)

end PercolationLooptrees.Proofs.Cap
