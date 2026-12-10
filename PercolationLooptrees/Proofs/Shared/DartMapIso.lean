module

public import PercolationLooptrees.Defs.LocalMaps

/-!
# Isomorphisms of dart maps

Elementary isomorphism API, rigidity of rooted maps, and well-formedness of the dart map associated
with a library raw boundary map.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees

namespace DartMap

variable {D D' D'' α : Type}


/-- A dart map whose root and structural maps stay on its dart set, with an involutive edge map.
Unlike `IsWellFormed`, this does not require connectedness, fixed-point-freeness, or finite vertex
orbits. -/
structure IsClosed {D α : Type} (X : DartMap D α) : Prop where
  root_mem : ∀ ρ, X.root = some ρ → ρ ∈ X.darts
  edge_mem : ∀ d ∈ X.darts, X.edge d ∈ X.darts
  edge_edge : ∀ d ∈ X.darts, X.edge (X.edge d) = d
  vertex_mem : ∀ d ∈ X.darts, X.vertex d ∈ X.darts

/-- Every genuine dart map is closed. -/
theorem IsWellFormed.isClosed {X : DartMap D α} (hX : X.IsWellFormed) : X.IsClosed where
  root_mem := hX.root_mem
  edge_mem := hX.edge_mem
  edge_edge := hX.edge_edge
  vertex_mem := hX.vertex_mem

/-- Root reversal preserves closedness. -/
theorem IsClosed.reverse {X : DartMap D α} (hX : X.IsClosed) : X.reverse.IsClosed := by
  refine ⟨?_, hX.edge_mem, hX.edge_edge, hX.vertex_mem⟩
  intro ρ hρ
  cases hr : X.root with
  | none => simp [DartMap.reverse, hr] at hρ
  | some ρ₀ =>
      have hρ₀ : ρ₀ ∈ X.darts := hX.root_mem ρ₀ hr
      simp only [DartMap.reverse, hr, Option.map_some, Option.some.injEq] at hρ
      subst ρ
      exact hX.edge_mem ρ₀ hρ₀

/-- The identity is an isomorphism of dart maps. -/
theorem IsIsomorphic.refl (X : DartMap D α) : X.IsIsomorphic X := by
  refine ⟨id, Set.bijOn_id _, by simp, ?_⟩
  intro d hd
  exact ⟨rfl, rfl, rfl⟩

/-- Isomorphisms of dart maps compose. -/
theorem IsIsomorphic.trans {X : DartMap D α} {Y : DartMap D' α} {Z : DartMap D'' α}
    (hXY : X.IsIsomorphic Y) (hYZ : Y.IsIsomorphic Z) : X.IsIsomorphic Z := by
  rcases hXY with ⟨f, hf, hfroot, hfcomm⟩
  rcases hYZ with ⟨g, hg, hgroot, hgcomm⟩
  refine ⟨g ∘ f, hg.comp hf, ?_, ?_⟩
  · calc
      X.root.map (g ∘ f) = (X.root.map f).map g := by cases X.root <;> rfl
      _ = Y.root.map g := congrArg (Option.map g) hfroot
      _ = Z.root := hgroot
  · intro d hd
    have hfd : f d ∈ Y.darts := hf.mapsTo hd
    rcases hfcomm d hd with ⟨hfe, hfv, hfdeco⟩
    rcases hgcomm (f d) hfd with ⟨hge, hgv, hgdeco⟩
    refine ⟨?_, ?_, ?_⟩
    · calc
        g (f (X.edge d)) = g (Y.edge (f d)) := congrArg g hfe
        _ = Z.edge (g (f d)) := hge
    · calc
        g (f (X.vertex d)) = g (Y.vertex (f d)) := congrArg g hfv
        _ = Z.vertex (g (f d)) := hgv
    · exact hgdeco.trans hfdeco

namespace W3

/-- Transport an isomorphism to a raw map along an isomorphism of dart maps. -/
private theorem isIsoToRaw_of_isIsomorphic {X : DartMap D α} {Y : DartMap D' α}
    (hXY : X.IsIsomorphic Y) {m : ℕ} {R : RawBoundaryMap m} {κ : Fin (2 * m) → α}
    (hR : X.IsIsoToRaw R κ) : Y.IsIsoToRaw R κ := by
  rcases hXY with ⟨f, hf, hfroot, hfcomm⟩
  rcases hR with ⟨g, hg, hgrange, hgroot, hgcomm⟩
  refine ⟨f ∘ g, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply hg
    apply hf.injOn
    · rw [← hgrange]
      exact ⟨i, rfl⟩
    · rw [← hgrange]
      exact ⟨j, rfl⟩
    · exact hij
  · rw [Set.range_comp, hgrange, hf.image_eq]
  · rw [← hfroot, hgroot]
    rfl
  · intro i
    have hgi : g i ∈ X.darts := by rw [← hgrange]; exact ⟨i, rfl⟩
    rcases hfcomm (g i) hgi with ⟨hfe, hfv, hfdeco⟩
    rcases hgcomm i with ⟨hge, hgv, hgdeco⟩
    refine ⟨?_, ?_, ?_⟩
    · calc
        Y.edge (f (g i)) = f (X.edge (g i)) := hfe.symm
        _ = f (g (R.rotation.edge i)) := congrArg f hge
    · calc
        Y.vertex (f (g i)) = f (X.vertex (g i)) := hfv.symm
        _ = f (g (R.rotation.vertex i)) := congrArg f hgv
    · exact hfdeco.trans hgdeco

/-- Transport any ball-type isomorphism along an isomorphism of dart maps. -/
private theorem isIsoTo_of_isIsomorphic {X : DartMap D α} {Y : DartMap D' α}
    (hXY : X.IsIsomorphic Y) {b : BallType α} (hb : X.IsIsoTo b) : Y.IsIsoTo b := by
  rcases hXY with ⟨f, hf, hfroot, hfcomm⟩
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rcases hb with ⟨hXroot, hXdarts⟩
    refine ⟨?_, ?_⟩
    · rw [← hfroot, hXroot]
      rfl
    · rw [← hf.image_eq, hXdarts]
      exact Set.image_empty f
  · exact isIsoToRaw_of_isIsomorphic ⟨f, hf, hfroot, hfcomm⟩ hb

/-- Transport a ball-type isomorphism backwards using pointwise preimages. -/
private theorem isIsoTo_of_isIsomorphic_reverse {X : DartMap D α} {Y : DartMap D' α}
    (hXY : X.IsIsomorphic Y) (hX : X.IsWellFormed) {b : BallType α}
    (hb : Y.IsIsoTo b) : X.IsIsoTo b := by
  classical
  rcases hXY with ⟨f, hf, hfroot, hfcomm⟩
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rcases hb with ⟨hYroot, hYdarts⟩
    refine ⟨?_, ?_⟩
    · cases hr : X.root with
      | none => rfl
      | some ρ =>
        rw [hr] at hfroot
        simp only [Option.map_some, hYroot] at hfroot
        contradiction
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hfd : f d ∈ Y.darts := hf.mapsTo hd
      rw [hYdarts] at hfd
      exact hfd
  · rcases hb with ⟨g, hg, hgrange, hgroot, hgcomm⟩
    have hgmem (i : Fin (2 * m)) : g i ∈ Y.darts := by
      rw [← hgrange]
      exact ⟨i, rfl⟩
    choose g₀ hg₀mem hg₀ using fun i => hf.surjOn (hgmem i)
    refine ⟨g₀, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      apply hg
      rw [← hg₀ i, ← hg₀ j, hij]
    · apply Set.Subset.antisymm
      · intro d hd
        obtain ⟨i, rfl⟩ := hd
        exact hg₀mem i
      · intro d hd
        have hfd : f d ∈ Y.darts := hf.mapsTo hd
        rw [← hgrange] at hfd
        obtain ⟨i, hi⟩ := hfd
        refine ⟨i, hf.injOn (hg₀mem i) hd ?_⟩
        rw [hg₀, hi]
    · cases hr : X.root with
      | none =>
        rw [hr] at hfroot
        simp only [Option.map_none, hgroot] at hfroot
        contradiction
      | some ρ =>
        have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
        have hroots : f ρ = g (chosenRaw M).rootDart := by
          rw [hr] at hfroot
          exact Option.some.inj (hfroot.trans hgroot)
        have heq : g₀ (chosenRaw M).rootDart = ρ := by
          apply hf.injOn (hg₀mem _) hρ
          rw [hg₀, hroots]
        exact congrArg some heq.symm
    · intro i
      have hcomm := hfcomm (g₀ i) (hg₀mem i)
      have hraw := hgcomm i
      refine ⟨?_, ?_, ?_⟩
      · apply hf.injOn (hX.edge_mem _ (hg₀mem i)) (hg₀mem _)
        calc
          f (X.edge (g₀ i)) = Y.edge (f (g₀ i)) := hcomm.1
          _ = Y.edge (g i) := congrArg Y.edge (hg₀ i)
          _ = g ((chosenRaw M).rotation.edge i) := hraw.1
          _ = f (g₀ ((chosenRaw M).rotation.edge i)) := (hg₀ _).symm
      · apply hf.injOn (hX.vertex_mem _ (hg₀mem i)) (hg₀mem _)
        calc
          f (X.vertex (g₀ i)) = Y.vertex (f (g₀ i)) := hcomm.2.1
          _ = Y.vertex (g i) := congrArg Y.vertex (hg₀ i)
          _ = g ((chosenRaw M).rotation.vertex i) := hraw.2.1
          _ = f (g₀ ((chosenRaw M).rotation.vertex i)) := (hg₀ _).symm
      · calc
          X.deco (g₀ i) = Y.deco (f (g₀ i)) := hcomm.2.2.symm
          _ = Y.deco (g i) := congrArg Y.deco (hg₀ i)
          _ = κ i := hraw.2.2

/-- Transport a ball-type isomorphism backwards using only closure of the source. -/
private theorem isIsoTo_of_isIsomorphic_reverse_of_isClosed {X : DartMap D α}
    {Y : DartMap D' α} (hXY : X.IsIsomorphic Y) (hX : X.IsClosed) {b : BallType α}
    (hb : Y.IsIsoTo b) : X.IsIsoTo b := by
  classical
  rcases hXY with ⟨f, hf, hfroot, hfcomm⟩
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · rcases hb with ⟨hYroot, hYdarts⟩
    refine ⟨?_, ?_⟩
    · cases hr : X.root with
      | none => rfl
      | some ρ =>
        rw [hr] at hfroot
        simp only [Option.map_some, hYroot] at hfroot
        contradiction
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hfd : f d ∈ Y.darts := hf.mapsTo hd
      rw [hYdarts] at hfd
      exact hfd
  · rcases hb with ⟨g, hg, hgrange, hgroot, hgcomm⟩
    have hgmem (i : Fin (2 * m)) : g i ∈ Y.darts := by
      rw [← hgrange]
      exact ⟨i, rfl⟩
    choose g₀ hg₀mem hg₀ using fun i => hf.surjOn (hgmem i)
    refine ⟨g₀, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      apply hg
      rw [← hg₀ i, ← hg₀ j, hij]
    · apply Set.Subset.antisymm
      · intro d hd
        obtain ⟨i, rfl⟩ := hd
        exact hg₀mem i
      · intro d hd
        have hfd : f d ∈ Y.darts := hf.mapsTo hd
        rw [← hgrange] at hfd
        obtain ⟨i, hi⟩ := hfd
        refine ⟨i, hf.injOn (hg₀mem i) hd ?_⟩
        rw [hg₀, hi]
    · cases hr : X.root with
      | none =>
        rw [hr] at hfroot
        simp only [Option.map_none, hgroot] at hfroot
        contradiction
      | some ρ =>
        have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
        have hroots : f ρ = g (chosenRaw M).rootDart := by
          rw [hr] at hfroot
          exact Option.some.inj (hfroot.trans hgroot)
        have heq : g₀ (chosenRaw M).rootDart = ρ := by
          apply hf.injOn (hg₀mem _) hρ
          rw [hg₀, hroots]
        exact congrArg some heq.symm
    · intro i
      have hcomm := hfcomm (g₀ i) (hg₀mem i)
      have hraw := hgcomm i
      refine ⟨?_, ?_, ?_⟩
      · apply hf.injOn (hX.edge_mem _ (hg₀mem i)) (hg₀mem _)
        calc
          f (X.edge (g₀ i)) = Y.edge (f (g₀ i)) := hcomm.1
          _ = Y.edge (g i) := congrArg Y.edge (hg₀ i)
          _ = g ((chosenRaw M).rotation.edge i) := hraw.1
          _ = f (g₀ ((chosenRaw M).rotation.edge i)) := (hg₀ _).symm
      · apply hf.injOn (hX.vertex_mem _ (hg₀mem i)) (hg₀mem _)
        calc
          f (X.vertex (g₀ i)) = Y.vertex (f (g₀ i)) := hcomm.2.1
          _ = Y.vertex (g i) := congrArg Y.vertex (hg₀ i)
          _ = g ((chosenRaw M).rotation.vertex i) := hraw.2.1
          _ = f (g₀ ((chosenRaw M).rotation.vertex i)) := (hg₀ _).symm
      · calc
          X.deco (g₀ i) = Y.deco (f (g₀ i)) := hcomm.2.2.symm
          _ = Y.deco (g i) := congrArg Y.deco (hg₀ i)
          _ = κ i := hraw.2.2

/-- Forward orbits of a finite permutation contain the inverse image. -/
private lemma exists_iterate_eq_symm_apply {ι : Type} [Finite ι]
    (p : Equiv.Perm ι) (i : ι) : ∃ n : ℕ, p^[n] i = p.symm i := by
  have hcycle : p.SameCycle i (p.symm i) := ⟨-1, by simp⟩
  obtain ⟨n, hn⟩ := hcycle.exists_nat_pow_eq
  exact ⟨n, by simpa only [Equiv.Perm.iterate_eq_pow] using hn⟩

/-- Preservation of an equality under all forward iterates. -/
private lemma eq_iterates_of_eq {ι : Type} {g g' : ι → D} {p : Equiv.Perm ι}
    (hp : ∀ i, g i = g' i → g (p i) = g' (p i)) {i : ι} (hi : g i = g' i) (n : ℕ) :
    g (p^[n] i) = g' (p^[n] i) := by
  induction n with
  | zero => exact hi
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using hp (p^[n] i) ih

/-- Preservation of an equality under a finite permutation also holds for its inverse. -/
private lemma eq_symm_of_eq {ι : Type} [Finite ι] {g g' : ι → D} {p : Equiv.Perm ι}
    (hp : ∀ i, g i = g' i → g (p i) = g' (p i)) {i : ι} (hi : g i = g' i) :
    g (p.symm i) = g' (p.symm i) := by
  obtain ⟨n, hn⟩ := exists_iterate_eq_symm_apply p i
  rw [← hn]
  exact eq_iterates_of_eq hp hi n

end W3

/-- Transport an isomorphism to a ball type along an isomorphism of dart maps. -/
theorem IsIsomorphic.isIsoTo {X : DartMap D α} {Y : DartMap D' α}
    (h : X.IsIsomorphic Y) {b : BallType α} (hb : X.IsIsoTo b) : Y.IsIsoTo b :=
  W3.isIsoTo_of_isIsomorphic h hb

/-- Isomorphic closed dart maps represent exactly the same finite ball types. -/
theorem IsIsomorphic.isIsoTo_iff_of_isClosed {X : DartMap D α} {Y : DartMap D' α}
    (h : X.IsIsomorphic Y) (hX : X.IsClosed) (b : BallType α) :
    X.IsIsoTo b ↔ Y.IsIsoTo b := by
  exact ⟨h.isIsoTo, W3.isIsoTo_of_isIsomorphic_reverse_of_isClosed h hX⟩

/-- Closedness is transported by an isomorphism. -/
theorem IsIsomorphic.isClosed {X : DartMap D α} {Y : DartMap D' α}
    (h : X.IsIsomorphic Y) (hX : X.IsClosed) : Y.IsClosed := by
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  have hpre {y : D'} (hy : y ∈ Y.darts) : ∃ x ∈ X.darts, f x = y := hf.surjOn hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    cases hr : X.root with
    | none => simp [hr, hy] at hfroot
    | some ρ =>
        have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
        rw [hr] at hfroot
        simp only [Option.map_some] at hfroot
        have hρy : f ρ = y := Option.some.inj (hfroot.trans hy)
        rw [← hρy]
        exact hf.mapsTo hρ
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hpre hy
    rw [← (hfcomm x hx).1]
    exact hf.mapsTo (hX.edge_mem x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hpre hy
    calc
      Y.edge (Y.edge (f x)) = Y.edge (f (X.edge x)) := by rw [(hfcomm x hx).1]
      _ = f (X.edge (X.edge x)) := (hfcomm (X.edge x) (hX.edge_mem x hx)).1.symm
      _ = f x := by rw [hX.edge_edge x hx]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hpre hy
    rw [← (hfcomm x hx).2.1]
    exact hf.mapsTo (hX.vertex_mem x hx)

/-- An isomorphism of a closed source map can be inverted on the dart sets. -/
theorem IsIsomorphic.symm [Nonempty D] {X : DartMap D α} {Y : DartMap D' α}
    (h : X.IsIsomorphic Y) (hX : X.IsClosed) : Y.IsIsomorphic X := by
  have hY : Y.IsClosed := h.isClosed hX
  rcases h with ⟨f, hf, hfroot, hfcomm⟩
  let g : D' → D := Function.invFunOn f X.darts
  have hinv : Set.InvOn g f X.darts Y.darts := hf.invOn_invFunOn
  have hg : Set.BijOn g Y.darts X.darts := hf.symm hinv.symm
  refine ⟨g, hg, ?_, ?_⟩
  · cases hr : X.root with
    | none => simpa [hr] using hfroot.symm
    | some ρ =>
        have hρ : ρ ∈ X.darts := hX.root_mem ρ hr
        rw [hr] at hfroot
        simp only [Option.map_some] at hfroot
        rw [← hfroot]
        simp only [Option.map_some, Option.some.injEq]
        exact hinv.1 hρ
  · intro y hy
    have hgy : g y ∈ X.darts := hg.mapsTo hy
    have hfgy : f (g y) = y := hinv.2 hy
    refine ⟨?_, ?_, ?_⟩
    · apply hf.injOn (hg.mapsTo (hY.edge_mem y hy)) (hX.edge_mem (g y) hgy)
      calc
        f (g (Y.edge y)) = Y.edge y := hinv.2 (hY.edge_mem y hy)
        _ = Y.edge (f (g y)) := by rw [hfgy]
        _ = f (X.edge (g y)) := (hfcomm (g y) hgy).1.symm
    · apply hf.injOn (hg.mapsTo (hY.vertex_mem y hy))
        (hX.vertex_mem (g y) hgy)
      calc
        f (g (Y.vertex y)) = Y.vertex y := hinv.2 (hY.vertex_mem y hy)
        _ = Y.vertex (f (g y)) := by rw [hfgy]
        _ = f (X.vertex (g y)) := (hfcomm (g y) hgy).2.1.symm
    · calc
        X.deco (g y) = Y.deco (f (g y)) := (hfcomm (g y) hgy).2.2.symm
        _ = Y.deco y := by rw [hfgy]

/-- Isomorphic dart maps represent exactly the same finite ball types. -/
theorem IsIsomorphic.isIsoTo_iff {X : DartMap D α} {Y : DartMap D' α}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) (b : BallType α) :
    X.IsIsoTo b ↔ Y.IsIsoTo b := by
  exact ⟨W3.isIsoTo_of_isIsomorphic h, W3.isIsoTo_of_isIsomorphic_reverse h hX⟩

/-- Two rooted isomorphic embeddings of a connected raw map coincide. -/
theorem isIsoToRaw_witness_unique {X : DartMap D α} {m : ℕ} (R : RawBoundaryMap m)
    {g g' : Fin (2 * m) → D} (hroot : g R.rootDart = g' R.rootDart)
    (hg : ∀ i, X.edge (g i) = g (R.rotation.edge i) ∧
      X.vertex (g i) = g (R.rotation.vertex i))
    (hg' : ∀ i, X.edge (g' i) = g' (R.rotation.edge i) ∧
      X.vertex (g' i) = g' (R.rotation.vertex i)) : g = g' := by
  have hedge : ∀ i, g i = g' i → g (R.rotation.edge i) = g' (R.rotation.edge i) := by
    intro i hi
    rw [← hg i |>.1, ← hg' i |>.1, hi]
  have hvertex : ∀ i, g i = g' i → g (R.rotation.vertex i) = g' (R.rotation.vertex i) := by
    intro i hi
    rw [← hg i |>.2, ← hg' i |>.2, hi]
  have hedge_symm : ∀ i, g i = g' i → g (R.rotation.edge.symm i) = g' (R.rotation.edge.symm i) :=
    fun i hi => W3.eq_symm_of_eq (g := g) (g' := g') hedge hi
  have hvertex_symm : ∀ i, g i = g' i →
      g (R.rotation.vertex.symm i) = g' (R.rotation.vertex.symm i) := fun i hi => W3.eq_symm_of_eq (g := g) (g' := g') hvertex hi
  have hword : ∀ (gs : List (Equiv.Perm (Fin (2 * m)))) (i : Fin (2 * m)),
      (∀ p ∈ gs, p = R.rotation.edge ∨ p = R.rotation.edge.symm ∨
        p = R.rotation.vertex ∨ p = R.rotation.vertex.symm) →
      g i = g' i → g (gs.foldl (fun x p => p x) i) = g' (gs.foldl (fun x p => p x) i) := by
    intro gs
    induction gs with
    | nil => intro i hp hi; exact hi
    | cons p gs ih =>
      intro i hp hi
      apply ih (p i)
      · intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      · rcases hp p (List.mem_cons_self) with rfl | rfl | rfl | rfl
        · exact hedge i hi
        · exact hedge_symm i hi
        · exact hvertex i hi
        · exact hvertex_symm i hi
  funext i
  obtain ⟨gs, hgs, hfold⟩ := (rotationConnected_iff R.rotation.edge R.rotation.vertex).mp R.rotation.connected R.rootDart i
  have hi := hword gs R.rootDart hgs hroot
  rwa [hfold] at hi

/-- A dart map is isomorphic to at most one decorated ball type. -/
theorem isIsoTo_unique {X : DartMap D α} {b b' : BallType α}
    (h : X.IsIsoTo b) (h' : X.IsIsoTo b') : b = b' := by
  classical
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩ <;> rcases b' with ⟨(_ | ⟨m', M'⟩), κ'⟩
  · cases κ
    cases κ'
    rfl
  · rcases h with ⟨hroot, hdarts⟩
    rcases h' with ⟨g', hg', hgrange', hgroot', hgcomm'⟩
    rw [hroot] at hgroot'
    contradiction
  · rcases h' with ⟨hroot', hdarts'⟩
    rcases h with ⟨g, hg, hgrange, hgroot, hgcomm⟩
    rw [hroot'] at hgroot
    contradiction
  · rcases h with ⟨g, hg, hgrange, hgroot, hgcomm⟩
    rcases h' with ⟨g', hg', hgrange', hgroot', hgcomm'⟩
    let _ : Nonempty (Fin (2 * m')) := ⟨(chosenRaw M').rootDart⟩
    let e₀ : Fin (2 * m) → Fin (2 * m') := fun i => Function.invFun g' (g i)
    have he₀ (i : Fin (2 * m)) : g' (e₀ i) = g i := by
      apply Function.invFun_eq
      change g i ∈ Set.range g'
      rw [hgrange', ← hgrange]
      exact ⟨i, rfl⟩
    have he₀inj : Function.Injective e₀ := by
      intro i j hij
      apply hg
      rw [← he₀ i, ← he₀ j, hij]
    have he₀surj : Function.Surjective e₀ := by
      intro j
      have hj : g' j ∈ Set.range g := by
        rw [hgrange, ← hgrange']
        exact ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hj
      refine ⟨i, hg' ?_⟩
      rw [he₀, hi]
    let e : Fin (2 * m) ≃ Fin (2 * m') := Equiv.ofBijective e₀ ⟨he₀inj, he₀surj⟩
    have he (i : Fin (2 * m)) : g' (e i) = g i := he₀ i
    have hm : m = m' := by
      have hc := Fintype.card_congr e
      simp only [Fintype.card_fin] at hc
      omega
    subst m'
    have hraw : RawBoundaryMapIso (chosenRaw M) (chosenRaw M') := by
      rw [rawBoundaryMapIso_iff]
      refine ⟨e, ?_, ?_, ?_⟩
      · intro i
        apply hg'
        rw [he]
        calc
          g ((chosenRaw M).rotation.edge i) = X.edge (g i) := (hgcomm i).1.symm
          _ = X.edge (g' (e i)) := congrArg X.edge (he i).symm
          _ = g' ((chosenRaw M').rotation.edge (e i)) := (hgcomm' (e i)).1
      · intro i
        apply hg'
        rw [he]
        calc
          g ((chosenRaw M).rotation.vertex i) = X.vertex (g i) := (hgcomm i).2.1.symm
          _ = X.vertex (g' (e i)) := congrArg X.vertex (he i).symm
          _ = g' ((chosenRaw M').rotation.vertex (e i)) := (hgcomm' (e i)).2.1
      · apply hg'
        rw [he]
        exact Option.some.inj (hgroot.symm.trans hgroot')
    have hM : M = M' := by
      have hq : BoundaryMap.ofRaw (chosenRaw M) = BoundaryMap.ofRaw (chosenRaw M') :=
        BoundaryMap.ofRaw_eq_iff.mpr hraw
      simpa only [chosenRaw, Function.surjInv_eq] using hq
    subst M'
    have hgroots : g (chosenRaw M).rootDart = g' (chosenRaw M).rootDart :=
      Option.some.inj (hgroot.symm.trans hgroot')
    have hgg' : g = g' := isIsoToRaw_witness_unique (chosenRaw M) hgroots
      (fun i => ⟨(hgcomm i).1, (hgcomm i).2.1⟩)
      (fun i => ⟨(hgcomm' i).1, (hgcomm' i).2.1⟩)
    have hκ : κ = κ' := by
      funext i
      rw [← hgcomm i |>.2.2, ← hgcomm' i |>.2.2, hgg']
    cases hκ
    rfl

/-- The classification of a dart map represented by a ball type is that ball type. -/
theorem classify_eq_of_isIsoTo {X : DartMap D α} {b : BallType α} (h : X.IsIsoTo b) :
    X.classify = b := by
  classical
  unfold DartMap.classify
  rw [dite_eq_left ⟨b, h⟩]
  exact isIsoTo_unique (Exists.choose_spec (show ∃ b, X.IsIsoTo b from ⟨b, h⟩)) h

/-- Isomorphic genuine dart maps have the same classification. -/
theorem IsIsomorphic.classify_eq {X : DartMap D α} {Y : DartMap D' α}
    (h : X.IsIsomorphic Y) (hX : X.IsWellFormed) : X.classify = Y.classify := by
  classical
  unfold DartMap.classify
  by_cases hEX : ∃ b, X.IsIsoTo b
  · have hEY : ∃ b, Y.IsIsoTo b := by
      obtain ⟨b, hb⟩ := hEX
      exact ⟨b, (h.isIsoTo_iff hX b).mp hb⟩
    rw [dite_eq_left hEX, dite_eq_left hEY]
    exact isIsoTo_unique (W3.isIsoTo_of_isIsomorphic h hEX.choose_spec) hEY.choose_spec
  · have hnEY : ¬∃ b, Y.IsIsoTo b := by
      rintro ⟨b, hb⟩
      exact hEX ⟨b, (h.isIsoTo_iff hX b).mpr hb⟩
    rw [dite_eq_right hEX, dite_eq_right hnEY]

/-- Isomorphic closed dart maps have the same classification. -/
theorem IsIsomorphic.classify_eq_of_isClosed {X : DartMap D α} {Y : DartMap D' α}
    (h : X.IsIsomorphic Y) (hX : X.IsClosed) : X.classify = Y.classify := by
  classical
  unfold DartMap.classify
  by_cases hEX : ∃ b, X.IsIsoTo b
  · have hEY : ∃ b, Y.IsIsoTo b := by
      obtain ⟨b, hb⟩ := hEX
      exact ⟨b, (h.isIsoTo_iff_of_isClosed hX b).mp hb⟩
    rw [dite_eq_left hEX, dite_eq_left hEY]
    exact isIsoTo_unique (h.isIsoTo hEX.choose_spec) hEY.choose_spec
  · have hnEY : ¬∃ b, Y.IsIsoTo b := by
      rintro ⟨b, hb⟩
      exact hEX ⟨b, (h.isIsoTo_iff_of_isClosed hX b).mpr hb⟩
    rw [dite_eq_right hEX, dite_eq_right hnEY]

namespace W3

/-- Concatenate two forward vertex-orbit witnesses. -/
private lemma ofRawMap_sameVertex_trans {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → α) {a b c : Fin (2 * m)}
    (hab : (DartMap.ofRawMap R κ).SameVertex a b)
    (hbc : (DartMap.ofRawMap R κ).SameVertex b c) :
    (DartMap.ofRawMap R κ).SameVertex a c := by
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  refine ⟨j + i, ?_⟩
  rw [Function.iterate_add_apply, hi, hj]

/-- Reachability is invariant along a forward vertex orbit. -/
private lemma ofRawMap_sameVertex_mem_reach {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → α) {n : ℕ} {d e : Fin (2 * m)}
    (hd : d ∈ (DartMap.ofRawMap R κ).reach n)
    (hde : (DartMap.ofRawMap R κ).SameVertex d e) : e ∈ (DartMap.ofRawMap R κ).reach n := by
  induction n generalizing d e with
  | zero =>
      rcases hd with ⟨hd, ρ, hρ, hρd⟩
      exact ⟨Set.mem_univ _, ρ, hρ, ofRawMap_sameVertex_trans R κ hρd hde⟩
  | succ n ih =>
      rcases hd with hd | ⟨hd, d', hd', hd'd⟩
      · exact Or.inl (ih hd hde)
      · exact Or.inr ⟨Set.mem_univ _, d', hd', ofRawMap_sameVertex_trans R κ hd'd hde⟩

/-- Taking the opposite dart increases the reachability radius by at most one. -/
private lemma ofRawMap_edge_mem_reach {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → α) {n : ℕ} {d : Fin (2 * m)}
    (hd : d ∈ (DartMap.ofRawMap R κ).reach n) :
    R.rotation.edge d ∈ (DartMap.ofRawMap R κ).reach (n + 1) := by
  exact Or.inr ⟨Set.mem_univ _, d, hd, ⟨0, rfl⟩⟩

/-- Vertex symmetry preserves reachability in a finite raw map. -/
private lemma ofRawMap_vertex_symm_mem_reach {m : ℕ} (R : RawBoundaryMap m)
    (κ : Fin (2 * m) → α) {n : ℕ} {d : Fin (2 * m)}
    (hd : d ∈ (DartMap.ofRawMap R κ).reach n) :
    R.rotation.vertex.symm d ∈ (DartMap.ofRawMap R κ).reach n := by
  apply ofRawMap_sameVertex_mem_reach R κ hd
  obtain ⟨k, hk⟩ := exists_iterate_eq_symm_apply R.rotation.vertex d
  exact ⟨k, hk⟩

end W3

/-- The dart map associated with a library raw boundary map is genuine. -/
theorem ofRawMap_isWellFormed {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → α) :
    (DartMap.ofRawMap R κ).IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact Set.mem_univ ρ
  · intro d hd
    obtain ⟨gs, hgs, hfold⟩ := (rotationConnected_iff R.rotation.edge R.rotation.vertex).mp R.rotation.connected R.rootDart d
    have hroot : ∃ n : ℕ, R.rootDart ∈ (DartMap.ofRawMap R κ).reach n := by
      refine ⟨0, Set.mem_univ _, R.rootDart, rfl, 0, rfl⟩
    have hword : ∀ (gs : List (Equiv.Perm (Fin (2 * m)))) (i : Fin (2 * m)),
        (∃ n : ℕ, i ∈ (DartMap.ofRawMap R κ).reach n) →
        (∀ p ∈ gs, p = R.rotation.edge ∨ p = R.rotation.edge.symm ∨
          p = R.rotation.vertex ∨ p = R.rotation.vertex.symm) →
        ∃ n : ℕ, gs.foldl (fun x p => p x) i ∈ (DartMap.ofRawMap R κ).reach n := by
      intro gs
      induction gs with
      | nil => intro i hi hp; exact hi
      | cons p gs ih =>
        intro i hi hp
        apply ih (p i)
        · rcases hi with ⟨n, hn⟩
          rcases hp p (List.mem_cons_self) with rfl | rfl | rfl | rfl
          · exact ⟨n + 1, W3.ofRawMap_edge_mem_reach R κ hn⟩
          · have he : R.rotation.edge.symm i = R.rotation.edge i := by
              apply R.rotation.edge.injective
              simp only [Equiv.apply_symm_apply, R.rotation.edge_involutive]
            rw [he]
            exact ⟨n + 1, W3.ofRawMap_edge_mem_reach R κ hn⟩
          · exact ⟨n, W3.ofRawMap_sameVertex_mem_reach R κ hn ⟨1, rfl⟩⟩
          · exact ⟨n, W3.ofRawMap_vertex_symm_mem_reach R κ hn⟩
        · intro q hq
          exact hp q (List.mem_cons_of_mem p hq)
    obtain ⟨n, hn⟩ := hword gs R.rootDart hroot hgs
    rw [hfold] at hn
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  · intro d hd
    exact Set.mem_univ _
  · intro d hd
    exact R.rotation.edge_involutive d
  · intro d hd
    exact R.rotation.edge_fixedPointFree d
  · intro d hd
    exact Set.mem_univ _
  · intro d hd
    refine ⟨orderOf R.rotation.vertex, orderOf_pos _, ?_⟩
    change R.rotation.vertex^[orderOf R.rotation.vertex] d = d
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl

/-- A raw-map realization gives an isomorphism from its canonical dart map. -/
theorem ofRawMap_isIsomorphic_of_isIsoToRaw {X : DartMap D α} {m : ℕ} {R : RawBoundaryMap m}
    {κ : Fin (2 * m) → α} (h : X.IsIsoToRaw R κ) : (DartMap.ofRawMap R κ).IsIsomorphic X := by
  rcases h with ⟨g, hg, hgrange, hgroot, hgcomm⟩
  refine ⟨g, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    rw [← hgrange]
    exact ⟨i, rfl⟩
  · exact hg.injOn
  · intro d hd
    rw [← hgrange] at hd
    obtain ⟨i, hi⟩ := hd
    exact ⟨i, Set.mem_univ _, hi⟩
  · change some (g R.rootDart) = X.root
    exact hgroot.symm
  · intro i hi
    exact ⟨(hgcomm i).1.symm, (hgcomm i).2.1.symm, (hgcomm i).2.2⟩

end DartMap

end PercolationLooptrees
