module

public import PercolationLooptrees.Proofs.Shared.NecklaceGlue
public import PercolationLooptrees.Proofs.Shared.HullShape
public import PercolationLooptrees.Proofs.Shared.HullPartition

/-!
# Inverse laws for finite necklace surgery

The interface triangles identify the boundary darts of each hull. In the glued map, exterior
walks that leave the strip enter the opposite side, which identifies the two hull dart sets.
The induced rotation skips inserted interface darts. Its root comes from the last marked
corner before the interface root. Conversely, these marks determine the insertions into
each induced rotation, so the two hulls and the word recover the original rooted map.
-/

@[expose] public section

noncomputable section

open scoped ENat

namespace PercolationLooptrees.Proofs.NecklaceDecompose

/-- Decomposition of a finite nicely coloured triangulation gives admissible hulls and word. -/
theorem admissible {b : BallType Colour} (hb : b.IsColouredTriangulation) (hn : b.IsNice)
    {n m : ℕ} (hw : b.whitePerimeter = n) (hk : b.blackPerimeter = m) :
    b.whiteHullColoured.IsHullShaped .white n ∧ b.blackHullColoured.IsHullShaped .black m ∧
      b.necklaceWord ∈ necklaceWords n m := by
  rcases b with ⟨_ | ⟨e, M⟩, κ⟩
  · exact hn.elim
  let X := DartMap.ofRawMap (chosenRaw M) κ
  have ht : (X).IsColTri := hb.isColTri
  have hx : (X).IsNice := hn
  have hwp : (X).whitePerimeter = n := hw
  have hbp : (X).blackPerimeter = m := hk
  obtain ⟨w, hwiso, _, _, hwp', hwshape⟩ :=
    (X).whiteHull_isHullShaped ht hx (Set.toFinite _)
  obtain ⟨k, hkiso, _, _, hbp', hkshape⟩ :=
    (X).blackHull_isHullShaped ht hx (Set.toFinite _)
  have hnice := hx
  obtain ⟨ρ, hρ, -⟩ := hnice
  have hp := DartMap.interface_periodic ht hx hρ (Or.inl (Set.toFinite _))
  obtain ⟨hcw, hcb⟩ := DartMap.necklaceWord_count ht hx hρ hp
  change (X).whiteHullColoured.classify.IsHullShaped .white n ∧
    (X).blackHullColoured.classify.IsHullShaped .black m ∧
    (X).necklaceWord.count .white = n ∧ (X).necklaceWord.count .black = m
  rw [DartMap.classify_eq_of_isIsoTo hwiso, DartMap.classify_eq_of_isIsoTo hkiso]
  exact ⟨(ENat.natCast_inj.mp (hwp'.trans hwp)) ▸ hwshape,
    (ENat.natCast_inj.mp (hbp'.trans hbp)) ▸ hkshape,
    ENat.natCast_inj.mp (hcw.trans hwp), ENat.natCast_inj.mp (hcb.trans hbp)⟩

open NecklaceGlue InterfaceCount HullShape

attribute [local instance] StripSide.finiteD

private theorem colTri_of_iso {D E : Type} [Nonempty D]
    {X : DartMap D Colour} {Y : DartMap E Colour} (hx : (X).IsColTri)
    (hiso : (X).IsIsomorphic Y) : Y.IsColTri := by
  have hc := hiso.isClosed hx.1.isClosed
  have hxy := hiso
  obtain ⟨f, hf, hr, hm⟩ := hiso.symm hx.1.isClosed
  have hmap (d : E) (hd : d ∈ Y.darts) :
      f (Y.face d) = (X).face (f d) := by
    change f (Y.vertex (Y.edge d)) = (X).vertex ((X).edge (f d))
    rw [(hm _ (hc.edge_mem _ hd)).2.1, (hm d hd).1]
  have hY : Y.IsWellFormed := by
    refine ⟨hc.root_mem, ?_, hc.edge_mem, hc.edge_edge, ?_, hc.vertex_mem, ?_⟩
    · intro d hd
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hx.1.darts_subset_reach (hf.mapsTo hd))
      exact Set.mem_iUnion.mpr ⟨n, reach_pullback hf.injOn hr hc.root_mem hc.edge_mem
        hc.vertex_mem (fun i hi => (hm i hi).1) (fun i hi => (hm i hi).2.1)
        hf.surjOn n d hd hn⟩
    · intro d hd he
      exact hx.1.edge_ne _ (hf.mapsTo hd) ((hm d hd).1.symm.trans (congrArg f he))
    · intro d hd
      obtain ⟨n, hn, hp⟩ := hx.1.vertex_periodic _ (hf.mapsTo hd)
      have hi (k : ℕ) : Y.vertex^[k] d ∈ Y.darts ∧
          f (Y.vertex^[k] d) = (X).vertex^[k] (f d) := by
        induction k with
        | zero => exact ⟨hd, rfl⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (hm _ ih.1).2.1, ih.2]
          exact ⟨hc.vertex_mem _ ih.1, rfl⟩
      exact ⟨n, hn, hf.injOn (hi n).1 hd ((hi n).2.trans hp)⟩
  refine ⟨hY, (hxy.isVertexColouring_iff hx.1).mp hx.2.1, ?_, ?_⟩
  · intro d hd
    have hiter (n : ℕ) : Y.face^[n] d ∈ Y.darts ∧
        f (Y.face^[n] d) = (X).face^[n] (f d) := by
      induction n with
      | zero => exact ⟨hd, rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hmap _ ih.1, ih.2]
        exact ⟨face_mem hY ih.1, rfl⟩
    have hp (n : ℕ) : Function.IsPeriodicPt Y.face n d ↔
        Function.IsPeriodicPt (X).face n (f d) := by
      change Y.face^[n] d = d ↔ (X).face^[n] (f d) = f d
      rw [← (hiter n).2]
      exact ⟨congrArg f, hf.injOn (hiter n).1 hd⟩
    have h₁ := ((hp _).mpr (Function.isPeriodicPt_minimalPeriod (X).face (f d))).minimalPeriod_dvd
    have h₂ := ((hp _).mp (Function.isPeriodicPt_minimalPeriod Y.face d)).minimalPeriod_dvd
    rw [Nat.dvd_antisymm h₁ h₂]
    exact hx.2.2.1 _ (hf.mapsTo hd)
  · intro r
    obtain ⟨b, hb⟩ := hx.2.2.2 r
    exact ⟨b, (hxy.ball hx.1.isClosed r).isIsoTo hb⟩

private theorem assembled_colTri {a b : BallType Colour} {w : List Colour}
    (h : Compatible a b w) : (assembledDartMap h).IsColTri := by
  let F := Peeling.realize (assembledMap h) (assembled_valid h)
  let κ := outputColour (assembledMap h) (assembled_valid h) (assembledColour h)
  let R := chosenRaw F.2
  let : Nonempty (Fin (2 * F.1)) := ⟨R.rootDart⟩
  exact colTri_of_iso ((assemble_spec h).1.isColTri (M := F.2) (κ := κ)) (toBall_iso _ _ _)

section Strip

variable {a b : BallType Colour} {w : List Colour} (h : Compatible a b w)

local notation "X" => assembledDartMap h
local notation "s" => wordTurn w
local notation "L" => wordLetter w
local notation "W" => leftSide h
local notation "B" => rightSide h
local notation "i₀" => startIndex h
local notation "ιw" => whiteDart s L W B
local notation "ιb" => blackDart s L W B

private abbrev stripIndex (k : ℕ) : Fin w.length := (⇑s)^[k] i₀

private abbrev stripCycle (k : ℕ) : StripDart s L W B := (X).interfaceNext^[k] (ιw i₀)

private theorem stripCycle_eq (k : ℕ) : stripCycle h k = ιw (stripIndex h k) :=
  word_iterate w W B h.positive (right_laws h).baseColour k

private theorem stripCycle_hits (i : Fin w.length) : ∃ k, stripIndex h k = i := by
  obtain ⟨k, hk⟩ := (turn_transitive i₀ i).exists_nat_pow_eq
  exact ⟨k, by simpa only [stripIndex, Equiv.Perm.coe_pow] using hk⟩

private def stripSide : StripDart s L W B → Colour
  | .inl _ => .white
  | .inr _ => .black

private theorem strip_walk_side {d e : StripDart s L W B}
    (hw : Relation.ReflTransGen (walkStep X (gam (X).edge (stripCycle h))) d e) :
    stripSide h e = stripSide h d := by
  have hv (x : StripDart s L W B) : stripSide h ((X).vertex x) = stripSide h x := by
    cases x <;> rfl
  have hiter (n : ℕ) (x : StripDart s L W B) :
      stripSide h ((X).vertex^[n] x) = stripSide h x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hv, ih]
  induction hw with
  | refl => rfl
  | @tail x y _ hs ih =>
    obtain ⟨_, _, hs⟩ := hs
    rcases hs with ⟨hn, rfl⟩ | ⟨k, rfl⟩ | ⟨k, hk⟩
    · refine (show stripSide h ((X).edge x) = stripSide h x from ?_).trans ih
      rcases x with (d | i) | (d | i)
      · rfl
      · obtain ⟨k, hk⟩ := stripCycle_hits h i
        exact (hn ⟨k, Or.inl (by rw [stripCycle_eq, hk]; rfl)⟩).elim
      · rfl
      · obtain ⟨k, hk⟩ := stripCycle_hits h i
        exact (hn ⟨k, Or.inr (by rw [stripCycle_eq, hk]; rfl)⟩).elim
    · exact (hiter k x).trans ih
    · exact ((congrArg (stripSide h) hk).symm.trans (hiter k y)).symm.trans ih

private theorem strip_hull_subsets :
    Set.range (Sum.inl ∘ Sum.inl : (W).D → StripDart s L W B) ⊆ (X).hullDarts .white (ιw i₀) ∧
    Set.range (Sum.inr ∘ Sum.inl : (B).D → StripDart s L W B) ⊆ (X).hullDarts .black (ιb i₀) := by
  have ht := assembled_colTri h
  have hn := strip_nice s L W B i₀
  have hp := word_period w W B h.positive (right_laws h).baseColour
  have hc := isCycle_iterate ht hn (ρ := ιw i₀) rfl (hp.symm ▸ h.positive)
  have hl (k : ℕ) : (X).interfaceLetter (stripCycle h k) = L (stripIndex h k) := by
    rw [stripCycle_eq]
    exact (interface_step s L W B i₀ (right_laws h).baseColour _).1
  constructor
  · rintro _ ⟨d, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [Function.comp_apply]
    by_cases htri : Sum.inl (Sum.inl d) ∈ triSet X (stripCycle h)
    · obtain ⟨k, hk | hk | hk⟩ := htri
      · rw [stripCycle_eq] at hk
        cases hk
      · rw [stripCycle_eq] at hk
        cases hi : L (stripIndex h k) with
        | white => rw [(white_triangle s L W B i₀ _ hi).1] at hk; cases hk
        | black => rw [(black_triangle s L W B i₀ _ hi).1] at hk; cases hk
      · cases hi : L (stripIndex h k) with
        | white =>
          rw [hk]
          exact Or.inl (white_boundary_cluster ht (hc.mem k) (hc.white k)
            ((hl k).trans hi) (whiteCluster_cycle ht hc k))
        | black =>
          rw [stripCycle_eq, (black_triangle s L W B i₀ _ hi).1,
            (black_triangle s L W B i₀ _ hi).2.1] at hk
          cases hk
    · right
      intro he
      have hw := (exterior_inv ht hc (gam_subset_triSet ht hc ⟨0, Or.inl rfl⟩)
        (hcross_white ht hc) he).resolve_left htri
      cases strip_walk_side h hw
  · rintro _ ⟨d, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [Function.comp_apply]
    by_cases htri : Sum.inr (Sum.inl d) ∈ triSet X (stripCycle h)
    · obtain ⟨k, hk | hk | hk⟩ := htri
      · rw [stripCycle_eq] at hk
        cases hk
      · cases hi : L (stripIndex h k) with
        | white =>
          rw [stripCycle_eq, (white_triangle s L W B i₀ _ hi).1] at hk
          cases hk
        | black =>
          rw [hk]
          exact Or.inl (black_boundary_cluster ht (hc.mem k) (hc.black k)
            ((hl k).trans hi) (blackCluster_cycle ht hc k))
      · rw [stripCycle_eq] at hk
        cases hi : L (stripIndex h k) with
        | white =>
          rw [(white_triangle s L W B i₀ _ hi).1, (white_triangle s L W B i₀ _ hi).2.1] at hk
          cases hk
        | black =>
          rw [(black_triangle s L W B i₀ _ hi).1, (black_triangle s L W B i₀ _ hi).2.1] at hk
          cases hk
    · right
      intro he
      have hw := (exterior_inv ht hc (gam_subset_triSet ht hc ⟨0, Or.inr rfl⟩)
        (hcross_black ht hc) he).resolve_left htri
      cases strip_walk_side h hw

private theorem strip_hull_darts :
    (X).hullDarts .white (ιw i₀) = Set.range (Sum.inl ∘ Sum.inl : (W).D → _) ∧
    (X).hullDarts .black (ιb i₀) = Set.range (Sum.inr ∘ Sum.inl : (B).D → _) := by
  have ht := assembled_colTri h
  have hn := strip_nice s L W B i₀
  have hp := word_period w W B h.positive (right_laws h).baseColour
  have hc := isCycle_iterate ht hn (ρ := ιw i₀) rfl (hp.symm ▸ h.positive)
  have hd := (X).hullDarts_disjoint ht hn (ρ := ιw i₀) rfl hc.pos
  obtain ⟨hw, hb⟩ := strip_hull_subsets h
  have hW (k : ℕ) : stripCycle h k ∉ (X).hullDarts .white (ιw i₀) := by
    rintro ⟨_, hcl | he⟩
    · have hcol := deco_of_inCluster ht (hc.white 0) hcl.2
      rw [hc.black k] at hcol
      cases hcol
    · exact he (whiteExterior_cycle ht hc k)
  have hB (k : ℕ) : (X).edge (stripCycle h k) ∉ (X).hullDarts .black (ιb i₀) := by
    rintro ⟨_, hcl | he⟩
    · have hcol := deco_of_inCluster ht (hc.black 0) hcl.2
      rw [ht.1.edge_edge _ (hc.mem k), hc.white k] at hcol
      cases hcol
    · exact he (blackExterior_cycle ht hc k)
  have hwi (i : Fin w.length) : ιw i ∉ (X).hullDarts .white (ιw i₀) := by
    obtain ⟨k, hk⟩ := stripCycle_hits h i
    simpa only [stripCycle_eq, hk] using hW k
  have hbi (i : Fin w.length) : ιb i ∉ (X).hullDarts .black (ιb i₀) := by
    obtain ⟨k, hk⟩ := stripCycle_hits h i
    have hh := hB k
    rw [stripCycle_eq, hk] at hh
    exact hh
  constructor
  · refine Set.Subset.antisymm ?_ hw
    rintro ((d | i) | (d | i)) hx
    · exact ⟨d, rfl⟩
    · exact (hwi i hx).elim
    · exact (Set.disjoint_left.mp hd hx (hb ⟨d, rfl⟩)).elim
    · exact (hwi i (hullDarts_edge ht.1 hx)).elim
  · refine Set.Subset.antisymm ?_ hb
    rintro ((d | i) | (d | i)) hx
    · exact (Set.disjoint_left.mp hd (hw ⟨d, rfl⟩) hx).elim
    · exact (hbi i (hullDarts_edge ht.1 hx)).elim
    · exact ⟨d, rfl⟩
    · exact (hbi i hx).elim

end Strip

private theorem hullRoot_eq_of_backwards {D : Type} {X : DartMap D Colour}
    {p : Equiv.Perm D} (hp : X.vertex = p) {c : Colour} {t d : D} {k : ℕ} (hk : 0 < k)
    (hperiod : 0 < Function.minimalPeriod (⇑p) t)
    (hd : (⇑p.symm)^[k] t = d) (hm : d ∈ X.hullDarts c t)
    (hmin : ∀ j < k, (⇑p.symm)^[j] t ∉ X.hullDarts c t) :
    X.hullRoot c t = some d := by
  classical
  let N := Function.minimalPeriod (⇑p) t
  have hf : (⇑p)^[N] t = t := Function.iterate_minimalPeriod
  have hl := (show Function.LeftInverse (⇑p.symm) (⇑p) from p.symm_apply_apply)
  have hb : (⇑p.symm)^[N] t = t := by
    conv_lhs => rw [← hf]
    exact hl.iterate N t
  have hkN : k < N := by
    by_contra! hle
    have hred : (⇑p.symm)^[k - N] t = d := by
      rw [← hb, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hd]
    exact hmin _ (Nat.sub_lt hk hperiod) (hred.symm ▸ hm)
  have hback (j : ℕ) (hj : j ≤ N) : (⇑p)^[j] t = (⇑p.symm)^[N - j] t := by
    calc
      (⇑p)^[j] t = (⇑p.symm)^[N - j] ((⇑p)^[N - j] ((⇑p)^[j] t)) :=
        (hl.iterate _ _).symm
      _ = (⇑p.symm)^[N - j] t := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, hf]
  have he : (⇑p)^[N - k] t = d := by
    rw [hback _ (Nat.sub_le _ _), show N - (N - k) = k by omega, hd]
  have hgreatest : Nat.findGreatest (fun j => X.vertex^[j] t ∈ X.hullDarts c t)
      (Function.minimalPeriod X.vertex t - 1) = N - k := by
    rw [hp]
    apply Nat.findGreatest_eq_iff.mpr
    change N - k ≤ N - 1 ∧ _ ∧ _
    refine ⟨by omega, fun _ => he.symm ▸ hm, ?_⟩
    intro j hj hjN
    rw [hback j (by omega)]
    exact hmin _ (by omega)
  unfold DartMap.hullRoot
  dsimp only
  rw [hgreatest, hp, he, ite_eq_left hm]


private theorem attachment_root {D I : Type} [Finite D] [Finite I]
    (M : Peeling.AMap D) (p : Equiv.Perm I) (S : Set I) (i : S)
    (hp : ∀ x y, p.SameCycle x y) (hc : Nat.card S = M.perim) :
    ((attachmentOfCycle M p S i hp hc).base i : D) = M.edge M.root := by
  let q := SubmapPlanar.frPerm p S
  have hall (j : S) : q.SameCycle i j :=
    (SubmapPlanar.sameCycle_frPerm_iff p S i j).mpr (hp i j)
  let e : {j // q.SameCycle i j} ≃ S :=
    ⟨Subtype.val, fun j => ⟨j, hall j⟩, fun _ => rfl, fun _ => rfl⟩
  have hq : Function.minimalPeriod q i = Nat.card S :=
    (cyclePeriod_card q i).trans (Nat.card_congr e)
  have ht : Function.minimalPeriod M.face (M.edge M.root) = Nat.card S :=
    (cyclePeriod_card M.face (M.edge M.root)).trans hc.symm
  have hn : 0 < Nat.card S := @Nat.card_pos _ ⟨i⟩ _
  let z : Fin (Nat.card S) := ⟨0, hn⟩
  let f := (cyclePeriodEquiv q i hq).trans e
  have hzero : f z = i := rfl
  change (cyclePeriodEquiv M.face (M.edge M.root) ht (f.symm i)).val = _
  rw [(f.symm_apply_eq).mpr hzero.symm]
  rfl

open SubmapPlanar BGW.RandomMaps

section Corners

variable {E I : Type} [Finite I] {p : Equiv.Perm I} {S : Set I}
variable {X : DartMap E Colour} {P : Equiv.Perm E} {c : Colour} {u : I → E} {i₀ : I}

/-- The rotation at the corners of one side of the interface in the original map. -/
private structure SideCorners (X : DartMap E Colour) (P : Equiv.Perm E) (p : Equiv.Perm I)
    (S : Set I) (c : Colour) (u : I → E) (i₀ : I) where
  base : S → E
  base_mem : ∀ i, base i ∈ X.hullDarts c (u i₀)
  interface_out : ∀ i, u i ∉ X.hullDarts c (u i₀)
  marked : ∀ i : S, P (u i) = base i
  unmarked : ∀ i ∉ S, P (u i) = u (p i)
  afterBase : ∀ i : S, P (X.edge (base i)) = u (p i)
  vertex_closed : ∀ d ∈ X.hullDarts c (u i₀),
    P d ∈ X.hullDarts c (u i₀) ∨ P d ∈ Set.range u

omit [Finite I] in
private theorem corner_backwards (C : SideCorners X P p S c u i₀) (j : ℕ)
    (hj : ∀ k, 0 < k → k ≤ j → (⇑p.symm)^[k] i₀ ∉ S) :
    (⇑P.symm)^[j] (u i₀) = u ((⇑p.symm)^[j] i₀) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (fun k hk hkj => hj k hk (by omega))]
    apply P.injective
    rw [P.apply_symm_apply, C.unmarked ((⇑p.symm)^[j + 1] i₀) (hj (j + 1) (by omega) le_rfl),
      Function.iterate_succ_apply', p.apply_symm_apply]

private theorem corner_root (C : SideCorners X P p S c u i₀) (hP : X.vertex = P) (hX : X.IsWellFormed)
    (hr : u i₀ ∈ X.darts) (hp : ∀ i j, p.SameCycle i j) (hn : S.Nonempty) :
    X.hullRoot c (u i₀) = some (X.edge (C.base (previousCorner p S i₀ hp hn))) := by
  have hnonempty := hn
  obtain ⟨i, hi⟩ := hnonempty
  obtain ⟨k, hk⟩ := exists_future p.symm (fun i j => (hp i j).inv) i₀ i
  obtain ⟨j, hj, hjS, hmin, hret⟩ := firstReturn_spec ⟨k, hk ▸ hi⟩
  have he : previousCorner p S i₀ hp hn = ⟨_, hjS⟩ := Subtype.ext hret
  have hback : (⇑P.symm)^[j] (u i₀) = X.edge (C.base ⟨_, hjS⟩) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Function.iterate_succ_apply', corner_backwards C j (fun k hk hle => hmin k hk (by omega))]
    apply P.injective
    rw [P.apply_symm_apply, C.afterBase ⟨_, hjS⟩]
    apply congrArg u
    change _ = p ((⇑p.symm)^[j + 1] i₀)
    rw [Function.iterate_succ_apply', p.apply_symm_apply]
  obtain ⟨n, hn', hper⟩ := hX.vertex_periodic _ hr
  rw [hP] at hper
  rw [he]
  refine hullRoot_eq_of_backwards hP hj (Function.IsPeriodicPt.minimalPeriod_pos hn' hper)
    hback (hullDarts_edge hX (C.base_mem _)) ?_
  intro k hk
  rw [corner_backwards C k (fun l hl hle => hmin l hl (by omega))]
  exact C.interface_out _

end Corners

private theorem firstReturn_embed {D E : Type} [Finite D] (p : Equiv.Perm D) (f : E → E)
    {g : D → E} (hg : Function.Injective g) (h : Function.Semiconj g p f)
    {S : Set D} {x : D} (hx : x ∈ S) :
    firstReturn f (g '' S) (g x) = g (firstReturn p S x) := by
  obtain ⟨k, hk, hS, hmin, hret⟩ := firstReturn_spec (exists_iterate_succ_mem p hx)
  rw [hret, firstReturn_eq_iterate hk]
  · exact (iterate_semiconj h k x).symm
  · rw [← iterate_semiconj h k x]
    exact ⟨_, hS, rfl⟩
  · intro j hj hjk hmem
    rw [← iterate_semiconj h j x] at hmem
    obtain ⟨y, hy, he⟩ := hmem
    exact hmin j hj hjk (hg he ▸ hy)

private theorem side_hull_isIsoTo {I E : Type} [Finite I] {p : Equiv.Perm I} {S : Set I}
    {X : DartMap E Colour} {P : Equiv.Perm E} (hP : X.vertex = P)
    (hX : X.IsWellFormed) (i₀ : I) (c : Colour) (hp : ∀ i j, p.SameCycle i j)
    (b : BallType Colour) (hc : Nat.card S = b.shape.perimeter)
    {g : (sideOfHull p S i₀ hp b hc).D ⊕ I → E} (hg : Function.Injective g)
    (hv : Function.Semiconj g (sideOfHull p S i₀ hp b hc).vertex P)
    (he : ∀ d, X.edge (g (Sum.inl d)) = g (Sum.inl ((sideOfHull p S i₀ hp b hc).edge d)))
    (hκ : ∀ d, X.deco (g (Sum.inl d)) = (sideOfHull p S i₀ hp b hc).κ d)
    (hr : g (Sum.inr i₀) ∈ X.darts)
    (hull : X.hullDarts c (g (Sum.inr i₀)) = Set.range (g ∘ Sum.inl)) :
    (X.hullColouredAt c (g (Sum.inr i₀))).IsIsoTo b := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · have hEmpty : X.hullDarts c (g (Sum.inr i₀)) = ∅ := by
      rw [hull]
      exact Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨d, _⟩; exact d.elim)
    refine ⟨?_, hEmpty⟩
    change X.hullRoot c _ = none
    cases hr : X.hullRoot c (g (Sum.inr i₀)) with
    | none => rfl
    | some d =>
      obtain ⟨_, _, _, hd, _⟩ := hullRoot_some hr
      rw [hEmpty] at hd
      exact hd.elim
  · let R := chosenRaw M
    let AMap := Peeling.toA R
    have hper : AMap.perim = ExposureBoundaryMap.perimeter (some ⟨m, M⟩) := by
      rw [LibraryBridge.perimeter_some, ← Function.surjInv_eq BGW.RandomMaps.BoundaryMap.ofRaw_surjective M,
        BGW.RandomMaps.BoundaryMap.perimeter_ofRaw]
      rfl
    have hn : 0 < AMap.perim :=
      @Nat.card_pos _ ⟨⟨AMap.edge AMap.root, AMap.isExt_edge_root⟩⟩ _
    have hS : S.Nonempty := by
      have hs : 0 < Nat.card S := (hc.trans hper.symm) ▸ hn
      obtain ⟨i⟩ := (Nat.card_pos_iff.mp hs).1
      exact ⟨i, i.2⟩
    let i := previousCorner p S i₀ hp hS
    let A := attachmentOfCycle AMap p S i hp (hc.trans hper.symm)
    change Fin (2 * m) ⊕ I → E at g
    change Function.Semiconj g A.attach P at hv
    let T := StripSide.ofAttachment A κ
    let C : SideCorners X P p S c (g ∘ Sum.inr) i₀ :=
      { base := fun j => g (Sum.inl (T.base j))
        base_mem := fun j => hull.symm ▸ Set.mem_range_self (T.base j)
        interface_out := by
          intro j
          change g (Sum.inr j) ∉ X.hullDarts c (g (Sum.inr i₀))
          erw [hull]
          rintro ⟨d, hd⟩
          cases hg hd
        marked := fun j => (hv _).symm.trans (congrArg g (T.marked j))
        unmarked := fun j hj => (hv _).symm.trans (congrArg g (T.unmarked j hj))
        afterBase := by
          intro j
          erw [he]
          exact (hv _).symm.trans (congrArg g (T.afterBase j))
        vertex_closed := by
          intro d hd
          obtain ⟨d, rfl⟩ := hull ▸ hd
          change P (g (Sum.inl d)) ∈ X.hullDarts c (g (Sum.inr i₀)) ∨
            P (g (Sum.inl d)) ∈ Set.range (g ∘ Sum.inr)
          erw [← hv, hull]
          change g (T.vertex (Sum.inl d)) ∈ Set.range (g ∘ Sum.inl) ∨
            g (T.vertex (Sum.inl d)) ∈ Set.range (g ∘ Sum.inr)
          generalize T.vertex (Sum.inl d) = v
          cases v with
          | inl v => exact Or.inl (Set.mem_range_self v)
          | inr v => exact Or.inr (Set.mem_range_self v) }
    have hx : X.hullRoot c (g (Sum.inr i₀)) = some (g (Sum.inl (AMap.edge (A.base i)))) := by
      have hh := corner_root C hP hX hr hp hS
      change X.hullRoot c (g (Sum.inr i₀)) = some (X.edge (g (Sum.inl (A.base i)))) at hh
      erw [he] at hh
      exact hh
    have hbase : (A.base i : _) = AMap.edge AMap.root := attachment_root _ _ _ _ _ _
    have hα := (Peeling.toA_valid R).1
    rw [hbase, hα] at hx
    refine ⟨g ∘ Sum.inl, hg.comp Sum.inl_injective, hull.symm, hx, fun d => ⟨he d, ?_, hκ d⟩⟩
    change firstReturn X.vertex (X.hullDarts c (g (Sum.inr i₀))) (g (Sum.inl d)) =
      g (Sum.inl (AMap.vertex d))
    erw [hull, hP]
    have hrange : Set.range (g ∘ Sum.inl) = g '' Set.range Sum.inl :=
      Set.range_comp g Sum.inl
    erw [hrange, firstReturn_embed A.attach P hg hv (Set.mem_range_self d), A.attach_firstReturn]

private theorem assembled_hulls {a b : BallType Colour} {w : List Colour}
    (h : Compatible a b w) :
    (assembledDartMap h).whiteHullColoured.IsIsoTo a ∧
      (assembledDartMap h).blackHullColoured.IsIsoTo b := by
  obtain ⟨hw, hb⟩ := strip_hull_darts h
  have ht := assembled_colTri h
  let V := (assembledMap h).vertex
  constructor
  · exact side_hull_isIsoTo (P := V) rfl ht.1 (startIndex h) .white
      (fun i j => (turn_transitive i j).inv) a ((count_whiteCuts w).trans h.whiteCount)
      (g := Sum.inl) Sum.inl_injective (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Set.mem_univ _) hw
  · exact side_hull_isIsoTo (P := V) rfl ht.1 (startIndex h) .black
      turn_transitive b ((count_blackCuts w).trans h.blackCount)
      (g := Sum.inr) Sum.inr_injective (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Set.mem_univ _) hb

/-- Decomposing the glued map recovers both coloured rooted hulls. -/
theorem hulls_glueNecklace {n m : ℕ} (hnm : 0 < n + m) {a b : BallType Colour}
    {w : List Colour} (ha : a.IsHullShaped .white n) (hb : b.IsHullShaped .black m)
    (hw : w ∈ necklaceWords n m) :
    (glueNecklace a b w).whiteHullColoured = a ∧ (glueNecklace a b w).blackHullColoured = b := by
  classical
  have h := compatible_of_words hnm ha hb hw
  rw [glueNecklace, dite_eq_left h]
  let F := Peeling.realize (assembledMap h) (assembled_valid h)
  let κ := outputColour (assembledMap h) (assembled_valid h) (assembledColour h)
  let R := chosenRaw F.2
  let X := DartMap.ofRawMap R κ
  have hX := DartMap.ofRawMap_isWellFormed R κ
  have he : X.IsIsomorphic (assembledDartMap h) := toBall_iso _ _ _
  obtain ⟨hw, hb⟩ := assembled_hulls h
  obtain ⟨hwr, hwe, hwee, hwv⟩ := hX.whiteHullColoured_closed
  obtain ⟨hbr, hbe, hbee, hbv⟩ := hX.blackHullColoured_closed
  change X.whiteHullColoured.classify = a ∧ X.blackHullColoured.classify = b
  exact ⟨DartMap.classify_eq_of_isIsoTo (((he.whiteHullColoured hX).isIsoTo_iff_of_isClosed
      ⟨hwr, hwe, hwee, hwv⟩ a).mpr hw),
    DartMap.classify_eq_of_isIsoTo (((he.blackHullColoured hX).isIsoTo_iff_of_isClosed
      ⟨hbr, hbe, hbee, hbv⟩ b).mpr hb)⟩

section Reconstruct

variable {E I : Type} [Finite I] {p : Equiv.Perm I} {S : Set I}
variable {X : DartMap E Colour} {P : Equiv.Perm E} {c : Colour} {u : I → E} {i₀ : I}

private theorem corner_face (C : SideCorners X P p S c u i₀) (hP : X.vertex = P) (i : S) :
    firstReturn X.vertex (X.hullDarts c (u i₀)) (X.edge (C.base i)) =
      C.base (frPerm p S i) := by
  obtain ⟨k, hk, hkS, hmin, hret⟩ := firstReturn_spec (exists_iterate_succ_mem p i.2)
  have hrun (j : ℕ) (hj : j < k) :
      (⇑P)^[j + 1] (X.edge (C.base i)) = u ((⇑p)^[j + 1] i.val) := by
    induction j with
    | zero => exact C.afterBase i
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega), C.unmarked _ (hmin _ (by omega) (by omega)),
        Function.iterate_succ_apply' (⇑p) (j + 1)]
  have he : (⟨(⇑p)^[k] i.val, hkS⟩ : S) = frPerm p S i := Subtype.ext hret.symm
  have hend : (⇑P)^[k + 1] (X.edge (C.base i)) = C.base (frPerm p S i) := by
    have hh := hrun (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at hh
    rw [Function.iterate_succ_apply', hh, ← he]
    exact C.marked ⟨_, hkS⟩
  rw [hP, firstReturn_eq_iterate (k := k + 1) (by omega)
    (hend.symm ▸ C.base_mem _) (fun j hj hjk => ?_), hend]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [hrun j (by omega)]
  exact C.interface_out _

private theorem splice_semiconj (C : SideCorners X P p S c u i₀) (hP : X.vertex = P) (hX : X.IsWellFormed)
    (hr : u i₀ ∈ X.darts) (hp : ∀ i j, p.SameCycle i j)
    (b : BallType Colour) (hc : Nat.card S = b.shape.perimeter)
    (hb : (X.hullColouredAt c (u i₀)).IsIsoTo b) :
    ∃ (g : (sideOfHull p S i₀ hp b hc).D → E),
      Function.Injective g ∧ Set.range g = X.hullDarts c (u i₀) ∧
      Function.Semiconj (Sum.elim g u) (sideOfHull p S i₀ hp b hc).vertex P ∧
      ∀ d, X.edge (g d) = g ((sideOfHull p S i₀ hp b hc).edge d) ∧
        X.deco (g d) = (sideOfHull p S i₀ hp b hc).κ d := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · have hn : ∀ i, i ∉ S := by
      intro i hi
      have hpos : 0 < Nat.card S := @Nat.card_pos _ ⟨⟨i, hi⟩⟩ _
      exact hpos.ne' (hc.trans LibraryBridge.perimeter_none)
    refine ⟨Empty.elim, fun x _ _ => x.elim, ?_, ?_, fun x => x.elim⟩
    · exact (Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨d, _⟩; exact d.elim)).trans hb.2.symm
    · rintro (d | i)
      · exact d.elim
      · exact (C.unmarked i (hn i)).symm
  · let R := chosenRaw M
    let H := Peeling.toA R
    have hper : H.perim = ExposureBoundaryMap.perimeter (some ⟨m, M⟩) := by
      rw [LibraryBridge.perimeter_some, ← Function.surjInv_eq BoundaryMap.ofRaw_surjective M,
        BoundaryMap.perimeter_ofRaw]
      rfl
    have hn : 0 < H.perim := @Nat.card_pos _ ⟨⟨H.edge H.root, H.isExt_edge_root⟩⟩ _
    have hS : S.Nonempty := by
      have hs : 0 < Nat.card S := (hc.trans hper.symm) ▸ hn
      obtain ⟨i⟩ := (Nat.card_pos_iff.mp hs).1
      exact ⟨i, i.2⟩
    let i := previousCorner p S i₀ hp hS
    let A := attachmentOfCycle H p S i hp (hc.trans hper.symm)
    obtain ⟨g, hg, hrange, hroot, hgmap⟩ := hb
    change X.hullRoot c (u i₀) = some (g H.root) at hroot
    change Set.range g = X.hullDarts c (u i₀) at hrange
    have he (d : Fin (2 * m)) : X.edge (g d) = g (H.edge d) := (hgmap d).1
    have hv (d : Fin (2 * m)) :
        firstReturn X.vertex (X.hullDarts c (u i₀)) (g d) = g (H.vertex d) :=
      (hgmap d).2.1
    have hbase0 : C.base i = g (A.base i) := by
      have hh := Option.some.inj ((corner_root C hP hX hr hp hS).symm.trans hroot)
      have hd := (C.base_mem i).1
      have hge := he H.root
      rw [← hh, hX.edge_edge _ hd] at hge
      exact hge.trans (congrArg g (attachment_root _ _ _ _ _ _).symm)
    have hbase (j : S) : C.base j = g (A.base j) := by
      have hstep (j : S) (hj : C.base j = g (A.base j)) :
          C.base (frPerm p S j) = g (A.base (frPerm p S j)) := by
        rw [← corner_face C hP j, hj, he, hv, A.advance]
        rfl
      obtain ⟨k, hk⟩ := ((sameCycle_frPerm_iff p S i j).mpr (hp i j)).exists_nat_pow_eq
      rw [← hk, Equiv.Perm.coe_pow]
      clear hk
      induction k with
      | zero => exact hbase0
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    refine ⟨g, hg, hrange, ?_, fun d => ⟨he d, (hgmap d).2.2⟩⟩
    change Function.Semiconj (Sum.elim g u) A.attach P
    rintro (d | j)
    · by_cases hd : H.IsExt (H.vertex d)
      · let j := A.corner ⟨H.vertex d, hd⟩
        have hj : (A.base (frPerm p S j) : Fin (2 * m)) = H.vertex d := by
          have hcorner : A.base (frPerm p S j) = ⟨H.vertex d, hd⟩ := by
            simp [j, Attachment.corner]
          exact congrArg Subtype.val hcorner
        have hde : H.edge (A.base j) = d := H.vertex.injective ((A.advance j).symm.trans hj)
        rw [A.attach_boundary d hd]
        change u (p j) = P (g d)
        rw [← hde, ← he, ← hbase]
        exact (C.afterBase j).symm
      · rw [A.attach_inside d hd]
        change g (H.vertex d) = P (g d)
        have hdmem : g d ∈ X.hullDarts c (u i₀) :=
          hrange ▸ Set.mem_range_self _
        rcases C.vertex_closed _ hdmem with hm | hnew
        · have hh : firstReturn X.vertex (X.hullDarts c (u i₀)) (g d) = P (g d) := by
            rw [hP, firstReturn_eq_iterate (k := 1) (by omega)
              (by simpa only [Function.iterate_one] using hm) (by omega), Function.iterate_one]
          exact (hv d).symm.trans hh
        · obtain ⟨j, hj⟩ := hnew
          have hje := p.apply_symm_apply j
          by_cases hmark : p.symm j ∈ S
          · let i : S := ⟨p.symm j, hmark⟩
            have hh := C.afterBase i
            change P (X.edge (C.base i)) = u (p (p.symm j)) at hh
            rw [hje, hj, hbase] at hh
            have hd' := hg ((he (A.base i)).symm.trans (P.injective hh))
            exact (hd (hd' ▸ (H.isExt_face_iff _).mpr (A.base i).2)).elim
          · have hh := C.unmarked _ hmark
            rw [hje, hj] at hh
            exact (C.interface_out _ (P.injective hh ▸ hdmem)).elim
    · by_cases hj : j ∈ S
      · rw [A.attach_marked ⟨j, hj⟩]
        exact (hbase ⟨j, hj⟩).symm.trans (C.marked ⟨j, hj⟩).symm
      · rw [A.attach_unmarked j hj]
        exact (C.unmarked j hj).symm

end Reconstruct

section IndexedInterface

open HullPartition

variable {E : Type} {X : DartMap E Colour} {ρ : E}
variable (ht : X.IsColTri) (hn : X.IsNice) (hr : X.root = some ρ)
variable (hp : 0 < Function.minimalPeriod X.interfaceNext ρ)

private theorem word_eq (hr : X.root = some ρ) :
    X.necklaceWord = (List.range (Function.minimalPeriod X.interfaceNext ρ)).map
      (fun k => X.interfaceLetter (X.interfaceNext^[k] ρ)) := by
  simp only [DartMap.necklaceWord, hr]

private theorem word_length (hr : X.root = some ρ) : X.necklaceWord.length = Function.minimalPeriod X.interfaceNext ρ := by
  simp [word_eq hr]

private abbrev idart (i : Fin X.necklaceWord.length) := X.interfaceNext^[i.val] ρ

local notation "δ" => idart (X := X) (ρ := ρ)

private theorem idart_index (hr : X.root = some ρ)
    (hp : 0 < Function.minimalPeriod X.interfaceNext ρ) (k : ℕ) :
    ∃ i : Fin X.necklaceWord.length, δ i = X.interfaceNext^[k] ρ := by
  refine ⟨⟨k % Function.minimalPeriod X.interfaceNext ρ, (word_length hr).symm ▸ Nat.mod_lt k hp⟩, ?_⟩
  exact Function.iterate_mod_minimalPeriod_eq

private theorem idart_injective (hr : X.root = some ρ) : Function.Injective (δ) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hi' := hi.trans_eq (word_length hr)
  have hj' := hj.trans_eq (word_length hr)
  exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hi' hj' h)

private theorem idart_next (hr : X.root = some ρ) (i : Fin X.necklaceWord.length) :
    δ (wordTurn X.necklaceWord i) = X.interfaceNext (δ i) := by
  change X.interfaceNext^[(wordTurn X.necklaceWord i).val] ρ = _
  have hp : (i.val + 1) % X.necklaceWord.length =
      (i.val + 1) % Function.minimalPeriod X.interfaceNext ρ :=
    congrArg (fun n => (i.val + 1) % n) (word_length hr)
  rw [turn_val, hp, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

private theorem idart_letter (hr : X.root = some ρ) (i : Fin X.necklaceWord.length) :
    X.interfaceLetter (δ i) = wordLetter X.necklaceWord i := by
  change _ = X.necklaceWord[i.val]
  simp only [word_eq hr, List.getElem_map, List.getElem_range]

include ht hn hr hp

omit hp in
private theorem idart_data (i : Fin X.necklaceWord.length) :
    δ i ∈ X.darts ∧ X.deco (δ i) = .white ∧
      X.deco (X.edge (δ i)) = .black :=
  interface_iterates ht hn hr i.val

private theorem idart_not_hulls (i : Fin X.necklaceWord.length) :
    (δ i ∉ X.hullDarts .white ρ ∧
      X.edge (δ i) ∉ X.hullDarts .white ρ) ∧
    (δ i ∉ X.hullDarts .black (X.edge ρ) ∧
      X.edge (δ i) ∉ X.hullDarts .black (X.edge ρ)) := by
  have hc := isCycle_iterate ht hn hr hp
  have hw : δ i ∉ X.hullDarts .white ρ := cycle_not_mem ht hc i.val
  have hb : X.edge (δ i) ∉ X.hullDarts .black (X.edge ρ) := by
    rintro ⟨_, hc' | hx⟩
    · have hcol := deco_of_inCluster ht (hc.black 0) hc'.2
      rw [ht.1.edge_edge _ (hc.mem i.val), hc.white i.val] at hcol
      cases hcol
    · exact hx (blackExterior_cycle ht hc i.val)
  refine ⟨⟨hw, ?_⟩, ⟨?_, hb⟩⟩
  · intro hm
    have hh := hullDarts_edge ht.1 hm
    rw [ht.1.edge_edge _ (hc.mem i.val)] at hh
    exact hw hh
  · exact fun hm => hb (hullDarts_edge ht.1 hm)

private theorem idart_cover {d : E} (hd : d ∈ X.darts) :
    (d ∈ X.hullDarts .white ρ ∨ d ∈ X.hullDarts .black (X.edge ρ)) ∨
      ∃ i : Fin X.necklaceWord.length, d = δ i ∨ d = X.edge (δ i) := by
  rcases X.darts_subset_hullDarts_union ht hn hr hp hd with h | ⟨k, hk⟩
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := idart_index hr hp k
    exact Or.inr ⟨i, hi.symm ▸ hk⟩

private theorem idart_vertex_closed
    {c : Colour} {t : E} (u : Fin X.necklaceWord.length → E)
    (hside : ∀ d ∈ X.darts, X.AtHullVertex c t d →
      (d ∈ X.hullDarts .white ρ → d ∈ X.hullDarts c t) ∧
      (d ∈ X.hullDarts .black (X.edge ρ) → d ∈ X.hullDarts c t) ∧
      (∀ i, d = δ i → d ∈ Set.range u) ∧
      (∀ i, d = X.edge (δ i) → d ∈ Set.range u))
    {d : E} (hd : d ∈ X.hullDarts c t) :
    X.vertex d ∈ X.hullDarts c t ∨ X.vertex d ∈ Set.range u := by
  have hmem := ht.1.vertex_mem _ hd.1
  obtain ⟨hw, hb, hiw, hib⟩ := hside _ hmem ⟨d, Or.inr hd, 1, rfl⟩
  rcases idart_cover ht hn hr hp hmem with (h | h) | ⟨i, h | h⟩
  · exact Or.inl (hw h)
  · exact Or.inl (hb h)
  · exact Or.inr (hiw i h)
  · exact Or.inr (hib i h)

private theorem idart_white_vertex_closed {d : E} (hd : d ∈ X.hullDarts .white ρ) :
    X.vertex d ∈ X.hullDarts .white ρ ∨
      X.vertex d ∈ Set.range (δ) := by
  refine idart_vertex_closed ht hn hr hp _ (fun d hd hw => ?_) hd
  have hnot := (X.atHullVertex_xor ht hn hr hp hd).resolve_right (fun h => h.2 hw)
  refine ⟨id, fun hb => (hnot.2 ⟨d, Or.inr hb, 0, rfl⟩).elim, fun i h => ⟨i, h.symm⟩, ?_⟩
  intro i he
  rw [he] at hnot
  exact (hnot.2 (atHullVertex_of_inCluster ht.1
    (blackCluster_cycle ht (isCycle_iterate ht hn hr hp) i.val))).elim

private theorem idart_black_vertex_closed {d : E} (hd : d ∈ X.hullDarts .black (X.edge ρ)) :
    X.vertex d ∈ X.hullDarts .black (X.edge ρ) ∨
      X.vertex d ∈ Set.range (fun i => X.edge (δ i)) := by
  refine idart_vertex_closed ht hn hr hp _ (fun d hd hb => ?_) hd
  have hnot := (X.atHullVertex_xor ht hn hr hp hd).resolve_left (fun h => h.2 hb)
  refine ⟨fun hw => (hnot.2 ⟨d, Or.inr hw, 0, rfl⟩).elim, id, ?_, fun i h => ⟨i, h.symm⟩⟩
  intro i he
  rw [he] at hnot
  exact (hnot.2 (atHullVertex_of_inCluster ht.1
    (whiteCluster_cycle ht (isCycle_iterate ht hn hr hp) i.val))).elim

end IndexedInterface

section InterfaceCorners

variable {E : Type} {X : DartMap E Colour} {ρ : E}
variable (ht : X.IsColTri) (hn : X.IsNice) (hr : X.root = some ρ)
variable (hp : 0 < Function.minimalPeriod X.interfaceNext ρ)
variable {P : Equiv.Perm E} (hP : X.vertex = P)
variable (hpos : 0 < X.necklaceWord.length)

local notation "δ" => idart (X := X) (ρ := ρ)
local notation "ε" => (fun i => X.edge (δ i))
local notation "s" => wordTurn X.necklaceWord
local notation "L" => wordLetter X.necklaceWord
local notation "i₀" => (Fin.mk 0 hpos : Fin X.necklaceWord.length)

include ht hn hr in
private theorem indexed_triangle (i : Fin X.necklaceWord.length) :
    (L i = .white → X.face (δ i) = X.edge (δ (s i))) ∧
      (L i = .black → X.face (X.face (δ i)) = X.edge (δ (s i))) := by
  have hw := idart_letter hr i
  have hs := idart_next hr i
  have hd := (idart_data ht hn hr i).1
  constructor
  · intro hl
    have hh := hw.trans hl
    rw [hs, DartMap.interfaceNext, ite_eq_left hh, ht.1.edge_edge _ (face_mem ht.1 hd)]
  · intro hl
    have hh := hw.trans hl
    have hne : X.interfaceLetter (δ i) ≠ .white := by simp [hh]
    rw [hs, DartMap.interfaceNext, ite_eq_right hne,
      ht.1.edge_edge _ (face_mem ht.1 (face_mem ht.1 hd))]

private def whiteCorners :
    SideCorners X P (s).symm (whiteCuts s L) .white δ i₀ where
  base := fun j => X.face (X.face (δ ((s).symm j)))
  base_mem j :=
    have hc := isCycle_iterate ht hn hr hp
    cycle_e_mem ht hc ((idart_letter hr ((s).symm j)).trans j.2)
  interface_out j := (idart_not_hulls ht hn hr hp j).1.1
  marked j := by
    have hf := (indexed_triangle ht hn hr ((s).symm j)).1 j.2
    rw [(s).apply_symm_apply] at hf
    rw [← hP]
    calc
      X.vertex (δ j) = X.face (X.edge (δ j)) :=
        congrArg X.vertex (ht.1.edge_edge _ (idart_data ht hn hr j).1).symm
      _ = X.face (X.face (δ ((s).symm j))) := congrArg X.face hf.symm
  unmarked j hj := by
    have hl : L ((s).symm j) = .black := by
      change L ((s).symm j) ≠ .white at hj
      cases h : L ((s).symm j)
      · exact (hj h).elim
      · rfl
    have hf := (indexed_triangle ht hn hr ((s).symm j)).2 hl
    rw [(s).apply_symm_apply] at hf
    have hd := (idart_data ht hn hr ((s).symm j)).1
    rw [← hP, ← vertex_edge_ff ht hd, hf, ht.1.edge_edge _ (idart_data ht hn hr j).1]
  afterBase j := by
    rw [← hP]
    exact vertex_edge_ff ht (idart_data ht hn hr _).1
  vertex_closed d hd := by
    rw [← hP]
    exact idart_white_vertex_closed ht hn hr hp hd

private def blackCorners :
    SideCorners X P s (blackCuts L) .black (ε) i₀ where
  base := fun j => X.face (δ j)
  base_mem j :=
    have hc := isCycle_iterate ht hn hr hp
    ⟨face_mem ht.1 (hc.mem j.val), Or.inl (black_boundary_cluster ht (hc.mem j.val)
      (hc.black j.val) ((idart_letter hr j).trans j.2) (blackCluster_cycle ht hc j.val))⟩
  interface_out j := (idart_not_hulls ht hn hr hp j).2.2
  marked _ := by rw [← hP]; rfl
  unmarked j hj := by
    have hl : L j = .white := by
      change L j ≠ .black at hj
      cases h : L j
      · rfl
      · exact (hj h).elim
    rw [← hP]
    exact (indexed_triangle ht hn hr j).1 hl
  afterBase j := by
    rw [← hP]
    exact (indexed_triangle ht hn hr j).2 j.2
  vertex_closed d hd := by
    rw [← hP]
    exact idart_black_vertex_closed ht hn hr hp hd

end InterfaceCorners

private theorem injective_sum_elim {E A B : Type} {f : A → E} {g : B → E}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ a b, f a ≠ g b) : Function.Injective (Sum.elim f g) := by
  rintro (a | b) (a' | b') h
  · exact congrArg Sum.inl (hf h)
  · exact (hd a b' h).elim
  · exact (hd a' b h.symm).elim
  · exact congrArg Sum.inr (hg h)

private theorem inverse_iso {E : Type} {X : DartMap E Colour} {ρ : E}
    (ht : X.IsColTri) (hn : X.IsNice) (hr : X.root = some ρ)
    (hp : 0 < Function.minimalPeriod X.interfaceNext ρ)
    {P : Equiv.Perm E} (hP : X.vertex = P)
    {a b : BallType Colour} (h : Compatible a b X.necklaceWord)
    (ha : X.whiteHullColoured.IsIsoTo a) (hb : X.blackHullColoured.IsIsoTo b) :
    (assembledDartMap h).IsIsomorphic X := by
  let δ : Fin X.necklaceWord.length → E := idart (X := X) (ρ := ρ)
  let ε := fun i => X.edge (δ i)
  have hW : (X.hullColouredAt .white (δ (startIndex h))).IsIsoTo a := by
    change (X.hullColouredAt .white ρ).IsIsoTo a
    simpa only [DartMap.whiteHullColoured, hr] using ha
  have hB : (X.hullColouredAt .black (ε (startIndex h))).IsIsoTo b := by
    change (X.hullColouredAt .black (X.edge ρ)).IsIsoTo b
    simpa only [DartMap.blackHullColoured, hr] using hb
  have hδr : δ (startIndex h) ∈ X.darts := (idart_data ht hn hr (startIndex h)).1
  obtain ⟨gW, hW_inj, hW_range, hW_v, hW_map⟩ :=
    splice_semiconj (whiteCorners ht hn hr hp hP h.positive) hP ht.1 hδr
      (fun i j => (turn_transitive i j).inv) a ((count_whiteCuts _).trans h.whiteCount) hW
  obtain ⟨gB, hB_inj, hB_range, hB_v, hB_map⟩ :=
    splice_semiconj (blackCorners ht hn hr hp hP h.positive) hP ht.1 (ht.1.edge_mem _ hδr)
      turn_transitive b ((count_blackCuts _).trans h.blackCount) hB
  have hδ : Function.Injective δ := idart_injective hr
  have hε : Function.Injective ε := by
    intro i j he
    apply hδ
    have hh := congrArg X.edge he
    exact (ht.1.edge_edge _ (idart_data ht hn hr i).1).symm.trans
      (hh.trans (ht.1.edge_edge _ (idart_data ht hn hr j).1))
  have hgW (d : _) : gW d ∈ X.hullDarts .white ρ := hW_range ▸ Set.mem_range_self _
  have hgB (d : _) : gB d ∈ X.hullDarts .black (X.edge ρ) := hB_range ▸ Set.mem_range_self _
  change Set.range gW = X.hullDarts .white ρ at hW_range
  change Set.range gB = X.hullDarts .black (X.edge ρ) at hB_range
  let fW := Sum.elim gW δ
  let fB := Sum.elim gB ε
  let f := Sum.elim fW fB
  have hWb : ∀ d e, gW d ≠ gB e := by
    intro d e hde
    have hd := X.hullDarts_disjoint ht hn hr hp
    exact Set.disjoint_left.mp hd (hgW d) (hde.symm ▸ hgB e)
  have hdarts (i : Fin X.necklaceWord.length) :
      (δ i ∉ X.hullDarts .white ρ ∧ ε i ∉ X.hullDarts .white ρ) ∧
        (δ i ∉ X.hullDarts .black (X.edge ρ) ∧ ε i ∉ X.hullDarts .black (X.edge ρ)) :=
    idart_not_hulls ht hn hr hp i
  have hfW : Function.Injective fW :=
    injective_sum_elim hW_inj hδ (fun d i he => (hdarts i).1.1 (he ▸ hgW d))
  have hfB : Function.Injective fB :=
    injective_sum_elim hB_inj hε (fun d i he => (hdarts i).2.2 (he ▸ hgB d))
  have hf : Function.Injective f :=
    injective_sum_elim hfW hfB (by
      rintro (d | i) (e | j)
      · exact hWb d e
      · intro he
        change gW d = ε j at he
        exact (hdarts j).1.2 (he ▸ hgW d)
      · intro he
        change δ i = gB e at he
        exact (hdarts i).2.1 (he.symm ▸ hgB e)
      · intro he
        have hcw := (idart_data ht hn hr i).2.1
        change δ i = ε j at he
        have hcb := (idart_data ht hn hr j).2.2
        have hcol : Colour.white = Colour.black :=
          hcw.symm.trans ((congrArg X.deco he).trans hcb)
        cases hcol)
  refine ⟨f, ⟨?_, hf.injOn, ?_⟩, hr.symm, ?_⟩
  · rintro ((d | i) | (d | i)) _
    · exact (hgW d).1
    · exact (idart_data ht hn hr i).1
    · exact (hgB d).1
    · exact ht.1.edge_mem _ (idart_data ht hn hr i).1
  · intro d hd
    rcases idart_cover ht hn hr hp hd with (hw | hb) | ⟨i, hw | hb⟩
    · obtain ⟨e, he⟩ := hW_range.symm ▸ hw
      exact ⟨.inl (.inl e), Set.mem_univ _, he⟩
    · obtain ⟨e, he⟩ := hB_range.symm ▸ hb
      exact ⟨.inr (.inl e), Set.mem_univ _, he⟩
    · exact ⟨.inl (.inr i), Set.mem_univ _, hw.symm⟩
    · exact ⟨.inr (.inr i), Set.mem_univ _, hb.symm⟩
  · rintro ((d | i) | (d | i)) _
    · exact ⟨(hW_map d).1.symm, hP.symm ▸ hW_v (.inl d), (hW_map d).2⟩
    · exact ⟨rfl, hP.symm ▸ hW_v (.inr i), (idart_data ht hn hr i).2.1⟩
    · exact ⟨(hB_map d).1.symm, hP.symm ▸ hB_v (.inl d), (hB_map d).2⟩
    · exact ⟨(ht.1.edge_edge _ (idart_data ht hn hr i).1).symm, hP.symm ▸ hB_v (.inr i),
        (idart_data ht hn hr i).2.2⟩

/-- Gluing the two coloured hulls and the interface word reconstructs the original finite map. -/
theorem glueNecklace_hulls {n m : ℕ} (hnm : 0 < n + m) {b : BallType Colour}
    (ht : b.IsColouredTriangulation) (hn : b.IsNice)
    (hw : b.whitePerimeter = n) (hb : b.blackPerimeter = m) :
    glueNecklace b.whiteHullColoured b.blackHullColoured b.necklaceWord = b := by
  obtain ⟨ha, hk, hword⟩ := admissible ht hn hw hb
  have h := compatible_of_words hnm ha hk hword
  classical
  rw [glueNecklace, dite_eq_left h]
  rcases b with ⟨_ | ⟨e, M⟩, κ⟩
  · exact hn.elim
  let R := chosenRaw M
  let X := DartMap.ofRawMap R κ
  have hX : X.IsColTri := ht.isColTri
  have hnice : X.IsNice := hn
  have hr : X.root = some R.rootDart := rfl
  have hp := DartMap.interface_periodic hX hnice hr (Or.inl (Set.toFinite _))
  obtain ⟨a, ha', _, _, _, _⟩ := DartMap.whiteHull_isHullShaped hX hnice (Set.toFinite _)
  obtain ⟨b, hb', _, _, _, _⟩ := DartMap.blackHull_isHullShaped hX hnice (Set.toFinite _)
  have ha'' : X.whiteHullColoured.IsIsoTo X.whiteHullColoured.classify := by
    rw [DartMap.classify_eq_of_isIsoTo ha']
    exact ha'
  have hb'' : X.blackHullColoured.IsIsoTo X.blackHullColoured.classify := by
    rw [DartMap.classify_eq_of_isIsoTo hb']
    exact hb'
  have hi := inverse_iso hX hnice hr hp (P := R.rotation.vertex) rfl h ha'' hb''
  have hOut : (assembledDartMap h).IsIsoTo ⟨some ⟨e, M⟩, κ⟩ :=
    (hi.isIsoTo_iff (assembled_colTri h).1 _).mpr
      ⟨id, Function.injective_id, Set.range_id, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  exact DartMap.isIsoTo_unique
    ((toBall_iso (assembledMap h) (assembled_valid h) (assembledColour h)).isIsoTo
      ⟨id, Function.injective_id, Set.range_id, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩) hOut

end PercolationLooptrees.Proofs.NecklaceDecompose
