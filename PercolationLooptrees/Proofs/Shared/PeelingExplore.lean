module

public import PercolationLooptrees.Proofs.Shared.PeelingHistory
public import PercolationLooptrees.Defs.Exposure

/-!
# Finite peeling explorations

A history records each removed triangle and, at a split, the component that was filled.
The unexplored component is the larger one, with ties resolved in favor of the left component.
-/

public section

noncomputable section

namespace PercolationLooptrees

open BGW.RandomMaps

local notation "SBT" => SimpleBoundaryTriangulation

namespace Peeling

/-- Move the root along the face on its right. -/
@[expose] def AMap.reroot {D : Type} (k : ℕ) (M : AMap D) : AMap D :=
  { M with root := M.edge ((M.face ^ k) (M.edge M.root)) }

end Peeling

namespace Proofs.PeelingExplore

open Peeling

abbrev State := Σ h : History, Σ n : ℕ, SBT n (History.perim h)

abbrev PeelData (n p : ℕ) :=
  {_T : SBT (n - 1) (p + 1) // n ≠ 0} ⊕
    ((Σ a : Fin p, Σ x : Finset.antidiagonal n,
      SBT x.1.1 (a.1 + 1) × SBT x.1.2 (p - a.1)) ⊕ {T : SBT n p // T.1.1.1 = 1})

@[expose] def observe (rule : History → ℕ) (h : History) {n : ℕ}
    (T : SBT n (History.perim h)) (z : PeelData n (History.perim h)) : State :=
  match z with
  | .inl A => ⟨Step.grow (rule h) :: h, n - 1, A.1⟩
  | .inr (.inl ⟨a, x, L, R⟩) =>
    if x.1.2 ≤ x.1.1 then
      ⟨Step.split (rule h) a true x.1.2 _ R :: h, x.1.1, L⟩
    else
      ⟨Step.split (rule h) a false x.1.1 _ L :: h, x.1.2, R⟩
  | .inr (.inr _) => ⟨h, n, T⟩

@[expose] def advance (rule : History → ℕ) : State → State
  | ⟨h, n, T⟩ =>
    if hp : 1 ≤ History.perim h then
      observe rule h T ((rootPeelEquiv hp).symm (reroot (rule h) T))
    else ⟨h, n, T⟩

/-- Darts of one substitution into the unexplored component. -/
abbrev stepDarts : Step → Type → Type
  | .grow _, D => D ⊕ Bool
  | .split _ _ true _ _ W, D => (D ⊕ Fin (2 * W.1.1.1)) ⊕ Bool
  | .split _ _ false _ _ W, D => (Fin (2 * W.1.1.1) ⊕ D) ⊕ Bool

@[expose] def stepDecEq (s : Step) (D : Type) [DecidableEq D] : DecidableEq (stepDarts s D) := by
  cases s with
  | grow => exact inferInstanceAs (DecidableEq (_ ⊕ Bool))
  | split k a b x q W =>
    cases b
    · exact inferInstanceAs (DecidableEq ((Fin (2 * W.1.1.1) ⊕ D) ⊕ Bool))
    · exact inferInstanceAs (DecidableEq ((D ⊕ Fin (2 * W.1.1.1)) ⊕ Bool))

abbrev stepFintype (s : Step) (D : Type) [Fintype D] : Fintype (stepDarts s D) := by
  cases s with
  | grow => exact inferInstanceAs (Fintype (_ ⊕ Bool))
  | split k a b x q W =>
    cases b
    · exact inferInstanceAs (Fintype ((Fin (2 * W.1.1.1) ⊕ D) ⊕ Bool))
    · exact inferInstanceAs (Fintype ((D ⊕ Fin (2 * W.1.1.1)) ⊕ Bool))

@[expose] def fillStep (p : ℕ) (s : Step) {D : Type} [DecidableEq D] (V : AMap D) :
    AMap (stepDarts s D) :=
  match s with
  | .grow k => (ins V).reroot (p - k % p)
  | .split k _ true _ _ W => (ins (glue V (rep W.1.1))).reroot (p - k % p)
  | .split k _ false _ _ W => (ins (glue (rep W.1.1) V)).reroot (p - k % p)

end Proofs.PeelingExplore

namespace Peeling

open Proofs.PeelingExplore

/-- The exploration state after `k` steps: history, inner count and unexplored part. -/
@[expose] def exploreState (rule : History → ℕ) {j : ℕ} (U : SBT j 1) :
    ℕ → Σ h : History, Σ j' : ℕ, SBT j' (History.perim h)
  | 0 => ⟨[], j, U⟩
  | k + 1 => advance rule (exploreState rule U k)

/-- The history after the given number of exploration steps. -/
@[expose] def explore (rule : History → ℕ) (k : ℕ) {j : ℕ} (U : SBT j 1) : History :=
  (exploreState rule U k).1

variable {rule : History → ℕ} {j : ℕ}

theorem explore_zero (U : SBT j 1) : explore rule 0 U = [] := rfl

private theorem advance_history (st : State) :
    (advance rule st).1 = st.1 ∨
      ∃ s : Step, (advance rule st).1 = s :: st.1 := by
  obtain ⟨h, n, T⟩ := st
  simp only [advance]
  split
  · rename_i hp
    generalize (rootPeelEquiv hp).symm (reroot (rule h) T) = z
    rcases z with A | ⟨⟨a, x, L, R⟩ | C⟩
    · exact Or.inr ⟨_, rfl⟩
    · simp only [observe]
      split <;> exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem explore_succ (k : ℕ) (U : SBT j 1) :
    explore rule (k + 1) U = explore rule k U ∨
      ∃ s : Step, explore rule (k + 1) U = s :: explore rule k U :=
  advance_history (exploreState rule U k)

private theorem follows_advance (st : State) (hh : History.Follows rule st.1) :
    History.Follows rule (advance rule st).1 := by
  obtain ⟨h, n, T⟩ := st
  simp only [advance]
  split
  · rename_i hp
    generalize (rootPeelEquiv hp).symm (reroot (rule h) T) = z
    rcases z with A | ⟨⟨a, x, L, R⟩ | C⟩
    · exact ⟨hh, trivial, rfl⟩
    · simp only [observe]
      split <;> exact ⟨hh, ⟨a.isLt, rfl⟩, rfl⟩
    · exact hh
  · exact hh

theorem follows_explore (k : ℕ) (U : SBT j 1) :
    History.Follows rule (explore rule k U) := by
  induction k with
  | zero => trivial
  | succ k ih => exact follows_advance (exploreState rule U k) ih

private theorem explore_length_le (k : ℕ) (U : SBT j 1) :
    (explore rule k U).length ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rcases explore_succ (rule := rule) k U with he | ⟨s, he⟩
    · rw [he]
      omega
    · rw [he, List.length_cons]
      omega

private theorem explore_succ_of_length (k : ℕ) (U : SBT j 1)
    (hk : (explore rule (k + 1) U).length = k + 1) :
    ∃ s : Step, explore rule (k + 1) U = s :: explore rule k U := by
  rcases explore_succ (rule := rule) k U with he | hs
  · have := explore_length_le (rule := rule) k U
    rw [he] at hk
    omega
  · exact hs

theorem explore_drop (k : ℕ) (U : SBT j 1)
    (hk : (explore rule k U).length = k) (i : ℕ) (hi : i ≤ k) :
    explore rule i U = (explore rule k U).drop (k - i) := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    by_cases he : i = k + 1
    · subst i
      rw [Nat.sub_self, List.drop_zero]
    · obtain ⟨s, hs⟩ := explore_succ_of_length k U hk
      have hk' : (explore rule k U).length = k := by
        rw [hs, List.length_cons] at hk
        omega
      have hd : k + 1 - i = (k - i) + 1 := by omega
      rw [hs, hd, List.drop_succ_cons]
      exact ih hk' (by omega)

private theorem reroot_aiso {D E : Type} {M : AMap D} {N : AMap E}
    (k : ℕ) (h : AIso M N) : AIso (M.reroot k) (N.reroot k) := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hf (d : D) : e (M.face d) = N.face (e d) := by
    rw [AMap.face_apply, AMap.face_apply, hv, he]
  have hk (n : ℕ) (d : D) : e ((M.face ^ n) d) = (N.face ^ n) (e d) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  refine ⟨e, he, hv, ?_⟩
  simp only [AMap.reroot, he, hk, hr]

private theorem rep_reroot_aiso {n p : ℕ} (k : ℕ) (T : SBT n p) :
    AIso (rep (reroot k T).1.1) ((rep T.1.1).reroot k) := by
  rw [reroot_ofRaw k T _ (ofRaw_repRaw T.1.1.2)]
  change AIso (toA (repRaw (BoundaryMap.ofRaw (rerootRaw k (repRaw T.1.1.2)))))
    (toA (rerootRaw k (repRaw T.1.1.2)))
  apply (aiso_iff_rawIso _ _).mpr
  apply BoundaryMap.ofRaw_eq_iff.mp
  exact ofRaw_repRaw _

/-- The dart type after substituting a map with dart type `D` into the remaining hole. -/
@[expose] def History.Darts : History → Type → Type
  | [], D => D
  | s :: h, D => History.Darts h (stepDarts s D)

instance instHistoryDecidableEq (h : History) (D : Type) [DecidableEq D] : DecidableEq (History.Darts h D) :=
  match h with
  | [] => inferInstanceAs (DecidableEq D)
  | s :: h => @instHistoryDecidableEq h (stepDarts s D) (stepDecEq s D)

instance instHistoryFintype (h : History) (D : Type) [Fintype D] [DecidableEq D] : Fintype (History.Darts h D) :=
  match h with
  | [] => inferInstanceAs (Fintype D)
  | s :: h => @instHistoryFintype h (stepDarts s D) (stepFintype s D) (stepDecEq s D)

/-- Undo the recorded peeling steps by substitution, starting with the newest step. -/
@[expose] def History.fill (h : History) {D : Type} [DecidableEq D] (V : AMap D) : AMap (h.Darts D) :=
  match h with
  | [] => V
  | s :: h => @History.fill h (stepDarts s D) (stepDecEq s D) (fillStep (History.perim h) s V)

private theorem fillStep_aiso (p : ℕ) (s : Step) {D E : Type} [DecidableEq D] [DecidableEq E]
    {M : AMap D} {N : AMap E} (h : AIso M N) : AIso (fillStep p s M) (fillStep p s N) := by
  cases s with
  | grow => exact reroot_aiso _ (ins_aiso h)
  | split k a b x q W =>
    cases b
    · exact reroot_aiso _ (ins_aiso (glue_aiso (AIso.refl _) h))
    · exact reroot_aiso _ (ins_aiso (glue_aiso h (AIso.refl _)))

private theorem fill_aiso (h : History) {D E : Type} [DecidableEq D] [DecidableEq E]
    {M : AMap D} {N : AMap E} (hMN : AIso M N) : AIso (h.fill M) (h.fill N) := by
  induction h generalizing D E with
  | nil => exact hMN
  | cons s h ih => exact @ih _ _ (stepDecEq s D) (stepDecEq s E) _ _ (fillStep_aiso _ s hMN)

private def State.filled (st : State) : AMap (st.1.Darts (Fin (2 * st.2.2.1.1.1))) :=
  st.1.fill (rep st.2.2.1.1)

private theorem undo_reroot {n p : ℕ} (k : ℕ) (T W : SBT n p) (e : reroot k T = W) :
    AIso (rep T.1.1) ((rep W.1.1).reroot (p - k % p)) := by
  have he := (reroot k).symm_apply_eq.mpr e.symm
  rw [reroot_symm_apply] at he
  rw [← he]
  exact rep_reroot_aiso _ _

private theorem advance_filled (st : State) :
    AIso (State.filled st) (State.filled (advance rule st)) := by
  obtain ⟨h, n, T⟩ := st
  by_cases hp : 1 ≤ History.perim h
  · have ha : advance rule ⟨h, n, T⟩ =
        observe rule h T ((rootPeelEquiv hp).symm (reroot (rule h) T)) := by
      simp only [advance, dite_eq_left hp]
    rw [ha]
    generalize he : (rootPeelEquiv hp).symm (reroot (rule h) T) = z
    have hr := undo_reroot (rule h) T _ ((rootPeelEquiv hp).symm_apply_eq.mp he)
    rcases z with A | ⟨⟨a, x, L, R⟩ | C⟩
    · exact fill_aiso h (hr.trans (reroot_aiso _ (rootPeelEquiv_inl_aiso hp A)))
    · by_cases hle : x.1.2 ≤ x.1.1
      · have hb : observe rule h T (.inr (.inl ⟨a, x, L, R⟩)) =
            ⟨Step.split (rule h) a true x.1.2 _ R :: h, x.1.1, L⟩ := by
          simp only [observe, ite_eq_left hle]
        rw [hb]
        exact fill_aiso h (hr.trans (reroot_aiso _ (rootPeelEquiv_inr_inl_aiso hp a x L R)))
      · have hb : observe rule h T (.inr (.inl ⟨a, x, L, R⟩)) =
            ⟨Step.split (rule h) a false x.1.1 _ L :: h, x.1.2, R⟩ := by
          simp only [observe, ite_eq_right hle]
        rw [hb]
        exact fill_aiso h (hr.trans (reroot_aiso _ (rootPeelEquiv_inr_inl_aiso hp a x L R)))
    · exact AIso.refl _
  · have ha : advance rule ⟨h, n, T⟩ = ⟨h, n, T⟩ := by
      simp only [advance, dite_eq_right hp]
    rw [ha]
    exact AIso.refl _

theorem aiso_rep_fill (k : ℕ) (U : SBT j 1) :
    AIso (rep U.1.1) ((explore rule k U).fill (rep (exploreState rule U k).2.2.1.1)) := by
  change AIso (rep U.1.1) (State.filled (exploreState rule U k))
  induction k with
  | zero => exact AIso.refl _
  | succ k ih => exact ih.trans (advance_filled (exploreState rule U k))

/-! ### Counting inputs with a fixed history -/

private theorem one_le_history_perim {h : History} (hh : History.Follows rule h) :
    1 ≤ History.perim h := by
  induction h with
  | nil => decide
  | cons s h ih =>
    obtain ⟨_, hv, _⟩ := hh
    cases s with
    | grow k =>
      change 1 ≤ History.perim h + 1
      omega
    | split k a b x q W =>
      have ha : a < History.perim h := hv.1
      cases b
      · change 1 ≤ History.perim h - a
        omega
      · change 1 ≤ a + 1
        omega

private def State.total (st : State) : ℕ := st.2.1 + History.cost st.1

private theorem observe_count (h : History) {n : ℕ} (T : SBT n (History.perim h))
    (z : PeelData n (History.perim h)) :
    State.total (observe rule h T z) = n + History.cost h := by
  rcases z with A | ⟨⟨a, x, L, R⟩ | C⟩
  · have := A.2
    change n - 1 + (History.cost h + 1) = n + History.cost h
    omega
  · have hx : x.1.1 + x.1.2 = n := Finset.mem_antidiagonal.mp x.2
    simp only [observe]
    split
    · change x.1.1 + (History.cost h + x.1.2) = n + History.cost h
      omega
    · change x.1.2 + (History.cost h + x.1.1) = n + History.cost h
      omega
  · rfl

private theorem advance_count (st : State) :
    State.total (advance rule st) = State.total st := by
  obtain ⟨h, n, T⟩ := st
  by_cases hp : 1 ≤ History.perim h
  · simp only [advance, dite_eq_left hp]
    exact observe_count h T _
  · simp only [advance, dite_eq_right hp]

private theorem exploreState_count (k : ℕ) (U : SBT j 1) :
    (exploreState rule U k).2.1 + History.cost (explore rule k U) = j := by
  induction k with
  | zero => exact Nat.add_zero _
  | succ k ih => exact (advance_count (rule := rule) (exploreState rule U k)).trans ih

private theorem advance_insert (h : History) {n : ℕ} (hp : 1 ≤ History.perim h)
    (z : PeelData n (History.perim h)) :
    let T := (reroot (rule h)).symm (rootPeelEquiv hp z)
    advance rule ⟨h, n, T⟩ = observe rule h T z := by
  dsimp only
  simp only [advance, dite_eq_left hp, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem advance_reaches (h : History) (s : Step) {n : ℕ}
    (hh : History.Follows rule h) (hv : s.ValidAt (History.perim h)) (hk : s.pos = rule h)
    (hn : 2 * s.cost + 1 ≤ n) (V : SBT (n - s.cost) (History.perim (s :: h))) :
    ∃ T : SBT n (History.perim h), advance rule ⟨h, n, T⟩ = ⟨s :: h, n - s.cost, V⟩ := by
  have hp := one_le_history_perim hh
  cases s with
  | grow k =>
    change k = rule h at hk
    subst k
    have hn' : n ≠ 0 := by
      change 2 * 1 + 1 ≤ n at hn
      omega
    exact ⟨_, advance_insert (rule := rule) h hp (.inl ⟨V, hn'⟩)⟩
  | split k a b x q W =>
    change k = rule h at hk
    subst k
    change 2 * x + 1 ≤ n at hn
    obtain ⟨ha, hq⟩ := hv
    let A : Fin (History.perim h) := ⟨a, ha⟩
    cases b
    · change q = a + 1 at hq
      subst q
      let X : Finset.antidiagonal n :=
        ⟨(x, n - x), Finset.mem_antidiagonal.mpr (by dsimp; omega)⟩
      have hlt : ¬ X.1.2 ≤ X.1.1 := by
        change ¬ n - x ≤ x
        omega
      refine ⟨_, (advance_insert (rule := rule) h hp (.inr (.inl ⟨A, X, W, V⟩))).trans ?_⟩
      simp only [observe, ite_eq_right hlt]
      rfl
    · change q = History.perim h - a at hq
      subst q
      let X : Finset.antidiagonal n :=
        ⟨(n - x, x), Finset.mem_antidiagonal.mpr (by dsimp; omega)⟩
      have hle : X.1.2 ≤ X.1.1 := by
        change x ≤ n - x
        omega
      refine ⟨_, (advance_insert (rule := rule) h hp (.inr (.inl ⟨A, X, V, W⟩))).trans ?_⟩
      simp only [observe, ite_eq_left hle]
      rfl

private theorem state_cast (h : History) {m n : ℕ} (e : m = n)
    (V : SBT n (History.perim h)) :
    (⟨h, m, e.symm ▸ V⟩ : State) = ⟨h, n, V⟩ := by
  cases e
  rfl

private theorem exploreState_reaches (h : History) (hh : History.Follows rule h)
    (hj : 2 * History.cost h + 1 ≤ j) (V : SBT (j - History.cost h) (History.perim h)) :
    ∃ U : SBT j 1, exploreState rule U h.length = ⟨h, j - History.cost h, V⟩ := by
  induction h with
  | nil => exact ⟨V, rfl⟩
  | cons s h ih =>
    obtain ⟨hh, hv, hk⟩ := hh
    change 2 * (History.cost h + s.cost) + 1 ≤ j at hj
    have hsub : j - History.cost h - s.cost = j - History.cost (s :: h) :=
      Nat.sub_sub _ _ _
    let V' : SBT (j - History.cost h - s.cost) (History.perim (s :: h)) := hsub.symm ▸ V
    obtain ⟨T, hT⟩ := advance_reaches h s hh hv hk (by omega) V'
    obtain ⟨U, hU⟩ := ih hh (by omega) T
    refine ⟨U, ?_⟩
    change advance rule (exploreState rule U h.length) = _
    rw [hU, hT]
    exact state_cast (s :: h) hsub V

private theorem eq_of_exploreState_eq (k : ℕ) {U V : SBT j 1}
    (he : exploreState rule U k = exploreState rule V k) : U = V := by
  have hU := aiso_rep_fill (rule := rule) k U
  have hV := aiso_rep_fill (rule := rule) k V
  change AIso (rep U.1.1) (State.filled (exploreState rule U k)) at hU
  change AIso (rep V.1.1) (State.filled (exploreState rule V k)) at hV
  rw [he] at hU
  have hr := (realize_eq_iff (rep_valid U.1.1) (rep_valid V.1.1)).mpr (hU.trans hV.symm)
  rw [realize_rep, realize_rep] at hr
  exact Subtype.ext (Subtype.ext hr)

private theorem exploreState_of_history (h : History) (U : SBT j 1)
    (hU : explore rule h.length U = h) :
    ∃ V : SBT (j - History.cost h) (History.perim h),
      exploreState rule U h.length = ⟨h, j - History.cost h, V⟩ := by
  have hn := exploreState_count (rule := rule) h.length U
  change (exploreState rule U h.length).1 = h at hU
  change (exploreState rule U h.length).2.1 +
    History.cost (exploreState rule U h.length).1 = j at hn
  generalize exploreState rule U h.length = st at hU hn ⊢
  obtain ⟨h', n, T⟩ := st
  change h' = h at hU
  subst h'
  change n + History.cost h = j at hn
  have he : n = j - History.cost h := by omega
  subst n
  exact ⟨T, rfl⟩

private def historyEquiv (h : History) (hh : History.Follows rule h)
    (hj : 2 * History.cost h + 1 ≤ j) :
    SBT (j - History.cost h) (History.perim h) ≃ {U : SBT j 1 // explore rule h.length U = h} := by
  let f (V : SBT (j - History.cost h) (History.perim h)) :=
    (exploreState_reaches (j := j) h hh hj V).choose
  have hf (V : SBT (j - History.cost h) (History.perim h)) :
      exploreState rule (f V) h.length = ⟨h, j - History.cost h, V⟩ :=
    (exploreState_reaches h hh hj V).choose_spec
  refine Equiv.ofBijective (fun V => ⟨f V, congrArg Sigma.fst (hf V)⟩) ⟨?_, ?_⟩
  · intro V W he
    have he' : f V = f W := congrArg Subtype.val he
    have hs := (hf V).symm.trans ((congrArg (fun U => exploreState rule U h.length) he').trans (hf W))
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hs).2)).2
  · rintro ⟨U, hU⟩
    obtain ⟨V, hV⟩ := exploreState_of_history h U hU
    exact ⟨V, Subtype.ext (eq_of_exploreState_eq h.length ((hf V).trans hV.symm))⟩

theorem eventually_card_explore (h : History) (hh : History.Follows rule h) :
    ∀ᶠ j in Filter.atTop, Nat.card {U : SBT j 1 // explore rule h.length U = h} =
      w (j - History.cost h) (History.perim h) := by
  filter_upwards [Filter.eventually_ge_atTop (2 * History.cost h + 1)] with j hj
  exact Nat.card_congr (historyEquiv h hh hj).symm

end Peeling

end PercolationLooptrees
