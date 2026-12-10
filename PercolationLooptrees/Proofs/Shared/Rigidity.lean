module

public import PercolationLooptrees.Proofs.Shared.BallIso
public import PercolationLooptrees.Proofs.Shared.Balls
public import PercolationLooptrees.Proofs.Shared.LibraryBridge

/-!
# Rigidity and uniqueness of realizations

Rooted ball isomorphisms are unique on the darts. Their restrictions are compatible, so they
extend to a single isomorphism of the two realizations.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps
open Function
open PercolationLooptrees.Proofs.SubmapPlanar

namespace PercolationLooptrees.DartMap

variable {D D' α : Type} {X : DartMap D α} {Y : DartMap D' α}

/-- The function `f` is a root-preserving isomorphism of `X` onto `Y`. -/
def IsIsoVia (X : DartMap D α) (Y : DartMap D' α) (f : D → D') : Prop :=
  Set.BijOn f X.darts Y.darts ∧ X.root.map f = Y.root ∧
    ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧ f (X.vertex d) = Y.vertex (f d) ∧
      Y.deco (f d) = X.deco d

theorem isIsomorphic_iff_exists_isIsoVia : X.IsIsomorphic Y ↔ ∃ f, X.IsIsoVia Y f :=
  Iff.rfl

/-- Two rooted isomorphisms agree on every dart of a well-formed source. -/
theorem IsWellFormed.eqOn_of_isIsoVia (hX : X.IsWellFormed) {f f' : D → D'}
    (hf : X.IsIsoVia Y f) (hf' : X.IsIsoVia Y f') : Set.EqOn f f' X.darts := by
  have hedge {d : D} (hd : d ∈ X.darts) (heq : f d = f' d) :
      f (X.edge d) = f' (X.edge d) := by
    rw [(hf.2.2 d hd).1, (hf'.2.2 d hd).1, heq]
  have horbit {d : D} (hd : d ∈ X.darts) (heq : f d = f' d) (k : ℕ) :
      X.vertex^[k] d ∈ X.darts ∧ f (X.vertex^[k] d) = f' (X.vertex^[k] d) := by
    induction k with
    | zero => exact ⟨hd, heq⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hX.vertex_mem _ ih.1, ?_⟩
        rw [(hf.2.2 _ ih.1).2.1, (hf'.2.2 _ ih.1).2.1, ih.2]
  have hreach (n : ℕ) : Set.EqOn f f' (X.reach n) := by
    induction n with
    | zero =>
        intro d hd
        obtain ⟨-, ρ, hρ, k, hk⟩ := (mem_reach_zero X d).mp hd
        have hroot := hf.2.1.trans hf'.2.1.symm
        rw [hρ] at hroot
        have heq : f ρ = f' ρ := Option.some.inj hroot
        rw [← hk]
        exact (horbit (hX.root_mem ρ hρ) heq k).2
    | succ n ih =>
        intro d hd
        rcases (mem_reach_succ X n d).mp hd with hd | ⟨-, e, he, k, hk⟩
        · exact ih hd
        · have heD := reach_subset_darts X n he
          rw [← hk]
          exact (horbit (hX.edge_mem e heD) (hedge heD (ih he)) k).2
  intro d hd
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach hd)
  exact hreach n hn

private def withLabels {E β γ : Type} (Z : DartMap E β) (label : E → γ) : DartMap E γ :=
  ⟨Z.darts, Z.edge, Z.vertex, label, Z.root⟩

private theorem withLabels_ball {E β γ : Type} (Z : DartMap E β) (label : E → γ) (r : ℕ) :
    (withLabels Z label).ball r = withLabels (Z.ball r) label := by
  have hreach (n : ℕ) : (withLabels Z label).reach n = Z.reach n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        ext d
        simp only [mem_reach_succ, ih]
        rfl
  have hdarts : (withLabels Z label).ballDarts r = Z.ballDarts r := by
    ext d
    simp only [mem_ballDarts, hreach]
    rfl
  simp only [DartMap.ball, DartMap.restrict, hdarts]
  rfl

/-- The same function witnesses the isomorphism of the balls. -/
theorem IsIsoVia.ball {f : D → D'} (hX : X.IsClosed) (hf : X.IsIsoVia Y f) (r : ℕ) :
    (X.ball r).IsIsoVia (Y.ball r) f := by
  -- Retain the original witness by using its values as dart labels.
  have hX' : (withLabels X f).IsClosed := ⟨hX.root_mem, hX.edge_mem, hX.edge_edge, hX.vertex_mem⟩
  have hiso : (withLabels X f).IsIsomorphic (withLabels Y id) :=
    ⟨f, hf.1, hf.2.1, fun d hd => ⟨(hf.2.2 d hd).1, (hf.2.2 d hd).2.1, rfl⟩⟩
  have hballs := hiso.ball hX' r
  rw [withLabels_ball, withLabels_ball] at hballs
  obtain ⟨g, hg, -, hgcomm⟩ := hballs
  change Set.BijOn g (X.ball r).darts (Y.ball r).darts at hg
  have heq : Set.EqOn g f (X.ball r).darts := fun d hd => (hgcomm d hd).2.2
  have hsub : (X.ball r).darts ⊆ X.darts :=
    fun d hd => ((mem_ballDarts X r d).mp hd).1
  refine ⟨hg.congr heq, ?_, ?_⟩
  · by_cases hr : r = 0
    · simp [DartMap.ball, DartMap.restrict, hr]
    · simpa [DartMap.ball, DartMap.restrict, hr] using hf.2.1
  · intro d hd
    refine ⟨(hf.2.2 d (hsub hd)).1, ?_, (hf.2.2 d (hsub hd)).2.2⟩
    have hgvertex : g ((X.ball r).vertex d) = (Y.ball r).vertex (g d) :=
      (hgcomm d hd).2.1
    rwa [heq ((hX.ball r).vertex_mem d hd), heq hd] at hgvertex

private theorem iso_of_common_ballType [Nonempty D'] {b : BallType α}
    (hX : X.IsIsoTo b) (hY : Y.IsIsoTo b) : X.IsIsomorphic Y := by
  rcases b with ⟨(_ | ⟨m, M⟩), κ⟩
  · change X.root = none ∧ X.darts = ∅ at hX
    change Y.root = none ∧ Y.darts = ∅ at hY
    refine ⟨fun _ => Classical.arbitrary D', ?_, ?_, ?_⟩
    · simp [hX.2, hY.2, Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
    · rw [hX.1, hY.1]
      rfl
    · simp [hX.2]
  · let R := chosenRaw M
    have : Nonempty (Fin (2 * m)) := ⟨R.rootDart⟩
    exact ((ofRawMap_isIsomorphic_of_isIsoToRaw hX).symm
      (ofRawMap_isWellFormed R κ).isClosed).trans (ofRawMap_isIsomorphic_of_isIsoToRaw hY)

private theorem ballDarts_mono_for_rigidity (X : DartMap D α) {r s : ℕ} (hrs : r ≤ s) :
    X.ballDarts r ⊆ X.ballDarts s := by
  intro d hd
  obtain ⟨hdD, n, hn, hreach⟩ := (mem_ballDarts X r d).mp hd
  exact (mem_ballDarts X s d).mpr ⟨hdD, n, hn.trans_le hrs, hreach⟩

private theorem ball_ball_root_eq (X : DartMap D α) {r s : ℕ} (hrs : r ≤ s) :
    ((X.ball s).ball r).root = (X.ball r).root := by
  by_cases hr : r = 0
  · subst r
    rfl
  · have hs : s ≠ 0 := by omega
    simp [DartMap.ball, DartMap.restrict, hr, hs]

private theorem ball_ball_vertex_eq (hX : X.IsWellFormed) {r s : ℕ} (hrs : r ≤ s)
    {d : D} (hd : d ∈ X.ballDarts r) :
    ((X.ball s).ball r).vertex d = (X.ball r).vertex d := by
  change firstReturn (firstReturn X.vertex (X.ballDarts s)) ((X.ball s).ballDarts r) d =
    firstReturn X.vertex (X.ballDarts r) d
  rw [ballDarts_ball_eq hX hrs]
  exact firstReturn_firstReturn (ballDarts_mono_for_rigidity X hrs)
    (hX.vertex_periodic d ((mem_ballDarts X r d).mp hd).1) hd

private theorem IsIsoVia.smaller_ball (hX : X.IsWellFormed) (hY : Y.IsWellFormed)
    {f : D → D'} {r s : ℕ} (hrs : r ≤ s) (hf : (X.ball s).IsIsoVia (Y.ball s) f) :
    (X.ball r).IsIsoVia (Y.ball r) f := by
  obtain ⟨hbij, hroot, hcomm⟩ := hf.ball (hX.ball s).isClosed r
  have hxD : ((X.ball s).ball r).darts = (X.ball r).darts := ballDarts_ball_eq hX hrs
  have hyD : ((Y.ball s).ball r).darts = (Y.ball r).darts := ballDarts_ball_eq hY hrs
  rw [hxD, hyD] at hbij
  rw [ball_ball_root_eq X hrs, ball_ball_root_eq Y hrs] at hroot
  refine ⟨hbij, hroot, fun d hd => ?_⟩
  have hc := hcomm d (hxD ▸ hd)
  refine ⟨hc.1, ?_, hc.2.2⟩
  simpa only [ball_ball_vertex_eq hX hrs hd, ball_ball_vertex_eq hY hrs (hbij.mapsTo hd)]
    using hc.2.1

private theorem exists_mem_ballDarts (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) :
    ∃ r, d ∈ X.ballDarts r := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach hd)
  exact ⟨n + 1, (mem_ballDarts X (n + 1) d).mpr ⟨hd, n, Nat.lt_succ_self n, Or.inl hn⟩⟩

private theorem ball_vertex_eq_of_mem {r : ℕ} {d : D} (hd : X.vertex d ∈ X.ballDarts r) :
    (X.ball r).vertex d = X.vertex d := by
  change firstReturn X.vertex (X.ballDarts r) d = X.vertex d
  exact firstReturn_eq_iterate (k := 1) Nat.zero_lt_one hd (fun j hj hj' => by omega)

/-- Two realizations of one local map are root-preservingly isomorphic. -/
theorem IsRealization.isIsomorphic_of [Nonempty D'] {M : LocalMap α}
    (hX : X.IsRealization M) (hY : Y.IsRealization M) : X.IsIsomorphic Y := by
  classical
  have hball (r : ℕ) : ∃ f, (X.ball r).IsIsoVia (Y.ball r) f :=
    isIsomorphic_iff_exists_isIsoVia.mp (iso_of_common_ballType (hX.2 r) (hY.2 r))
  choose g hg using hball
  have hcompat {r s : ℕ} (hrs : r ≤ s) : Set.EqOn (g s) (g r) (X.ballDarts r) :=
    (hX.1.ball r).eqOn_of_isIsoVia (IsIsoVia.smaller_ball hX.1 hY.1 hrs (hg s)) (hg r)
  let f (d : D) : D' :=
    if h : ∃ r, d ∈ X.ballDarts r then g (Nat.find h) d else Classical.arbitrary D'
  have hagree {r : ℕ} {d : D} (hd : d ∈ X.ballDarts r) : f d = g r d := by
    have hex : ∃ s, d ∈ X.ballDarts s := ⟨r, hd⟩
    rw [show f d = g (Nat.find hex) d by simp only [f, dite_eq_left hex]]
    exact (hcompat (Nat.find_min' hex hd) (Nat.find_spec hex)).symm
  have hmaps : Set.MapsTo f X.darts Y.darts := by
    intro d hd
    obtain ⟨r, hr⟩ := exists_mem_ballDarts hX.1 hd
    rw [hagree hr]
    exact ((mem_ballDarts Y r _).mp ((hg r).1.mapsTo hr)).1
  refine ⟨f, ⟨hmaps, ?_, ?_⟩, ?_, ?_⟩
  · intro d hd e he hde
    obtain ⟨r, hr⟩ := exists_mem_ballDarts hX.1 hd
    obtain ⟨s, hs⟩ := exists_mem_ballDarts hX.1 he
    have hd' := ballDarts_mono_for_rigidity X (Nat.le_max_left r s) hr
    have he' := ballDarts_mono_for_rigidity X (Nat.le_max_right r s) hs
    exact (hg (max r s)).1.injOn hd' he' ((hagree hd').symm.trans (hde.trans (hagree he')))
  · intro e he
    obtain ⟨r, hr⟩ := exists_mem_ballDarts hY.1 he
    obtain ⟨d, hd, hde⟩ := (hg r).1.surjOn hr
    exact ⟨d, ((mem_ballDarts X r d).mp hd).1, (hagree hd).trans hde⟩
  · have hroot : X.root.map (g 1) = Y.root := by
      simpa [DartMap.ball, DartMap.restrict] using (hg 1).2.1
    cases hr : X.root with
    | none => simpa only [hr, Option.map_none] using hroot
    | some ρ =>
        have hρ : ρ ∈ (X.ball 1).darts := (hX.1.ball 1).root_mem ρ (by
          simp [DartMap.ball, DartMap.restrict, hr])
        simpa only [hr, Option.map_some, hagree hρ] using hroot
  · intro d hd
    obtain ⟨r, hr⟩ := exists_mem_ballDarts hX.1 hd
    obtain ⟨s, hs⟩ := exists_mem_ballDarts hX.1 (hX.1.vertex_mem d hd)
    obtain ⟨t, ht⟩ := exists_mem_ballDarts hY.1 (hY.1.vertex_mem (f d) (hmaps hd))
    let u := r + s + t
    have hd' := ballDarts_mono_for_rigidity X (s := u) (by dsimp [u]; omega) hr
    have hvX := ballDarts_mono_for_rigidity X (s := u) (by dsimp [u]; omega) hs
    have hvY := ballDarts_mono_for_rigidity Y (s := u) (by dsimp [u]; omega) ht
    have hedge : X.edge d ∈ X.ballDarts u := (hX.1.ball u).edge_mem d hd'
    obtain ⟨he, hv, hc⟩ := (hg u).2.2 d hd'
    change g u (X.edge d) = Y.edge (g u d) at he
    change Y.deco (g u d) = X.deco d at hc
    rw [← hagree hd'] at he hv hc
    rw [ball_vertex_eq_of_mem hvX, ball_vertex_eq_of_mem hvY, ← hagree hvX] at hv
    exact ⟨(hagree hedge).trans he, hv, hc⟩

end PercolationLooptrees.DartMap
