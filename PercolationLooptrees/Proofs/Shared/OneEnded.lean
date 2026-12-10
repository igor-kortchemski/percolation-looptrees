module

public import PercolationLooptrees.Proofs.Shared.HullShape
public import Mathlib.Combinatorics.SimpleGraph.Ends.Properties

/-!
# One-endedness and finiteness of the hulls (IF-12)

The interface is a finite collection of darts when its walk is periodic.  Removing the finite
collection of their vertices separates the two hulls, by `InterfaceCount.sep_X`.  On the other
hand, an infinite hull is the vertex set of an infinite, connected, locally finite graph, so after
this finite removal it still has an infinite component.  One-endedness therefore forbids both
hulls from being infinite, while the cover of the ambient map forbids both from being finite.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps

namespace PercolationLooptrees

/-- Remove the vertices of a finite dart set `K`: steps between darts not at a vertex of `K`. -/
def DartMap.offStep {D : Type} (X : DartMap D Colour) (K : Set D) (d d' : D) : Prop :=
  d ∈ X.darts ∧ d' ∈ X.darts ∧ (∀ k ∈ K, ¬ X.SameVertex k d ∧ ¬ X.SameVertex k d') ∧
    (X.edge d = d' ∨ X.vertex d = d' ∨ X.vertex d' = d)

/-- One end: off any finite set of vertices, any two darts with infinite components are joined. -/
def DartMap.IsOneEnded {D : Type} (X : DartMap D Colour) : Prop :=
  ∀ K : Set D, K.Finite → ∀ a b : D,
    {d | Relation.ReflTransGen (X.offStep K) a d}.Infinite →
    {d | Relation.ReflTransGen (X.offStep K) b d}.Infinite →
    Relation.ReflTransGen (X.offStep K) a b

namespace Proofs.OneEnded

open InterfaceCount HullShape SubmapPlanar

variable {D : Type} {X : DartMap D Colour}

/-! ### Finite vertices and symmetry -/

theorem sameVertex_refl' (d : D) : X.SameVertex d d := ⟨0, rfl⟩

theorem sameVertex_trans' {a b c : D} (hab : X.SameVertex a b) (hbc : X.SameVertex b c) :
    X.SameVertex a c := by
  obtain ⟨m, rfl⟩ := hab
  obtain ⟨n, hn⟩ := hbc
  exact ⟨n + m, by rw [Function.iterate_add_apply, hn]⟩

theorem sameVertex_symm' (hX : X.IsWellFormed) {a b : D} (ha : a ∈ X.darts)
    (hab : X.SameVertex a b) : X.SameVertex b a := by
  obtain ⟨p, hp, hpa⟩ := hX.vertex_periodic a ha
  obtain ⟨k, rfl⟩ := hab
  have hk : k % p < p := Nat.mod_lt _ hp
  have hpa' : Function.IsPeriodicPt X.vertex p a := hpa
  refine ⟨p - k % p, ?_⟩
  rw [← hpa'.iterate_mod_apply k, ← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
  exact hpa

theorem sameVertex_finite' (hX : X.IsWellFormed) {d : D} (hd : d ∈ X.darts) :
    {e | X.SameVertex d e}.Finite := by
  obtain ⟨p, hp, hpd⟩ := hX.vertex_periodic d hd
  apply (Set.finite_range fun k : Fin p => X.vertex^[k.1] d).subset
  intro e he
  obtain ⟨k, rfl⟩ := he
  refine ⟨⟨k % p, Nat.mod_lt _ hp⟩, ?_⟩
  exact (show Function.IsPeriodicPt X.vertex p d from hpd).iterate_mod_apply k

/-- The darts at the vertices meeting a dart set. -/
def vertexRemoval (X : DartMap D Colour) (K : Set D) : Set D :=
  {d | ∃ k ∈ K, X.SameVertex k d}

theorem vertexRemoval_finite (hX : X.IsWellFormed) {K : Set D} (hK : K.Finite)
    (hKd : K ⊆ X.darts) : (vertexRemoval X K).Finite := by
  unfold vertexRemoval
  rw [show {d | ∃ k ∈ K, X.SameVertex k d} = ⋃ k ∈ K, {d | X.SameVertex k d} by
    ext d
    constructor
    · rintro ⟨k, hk, hkd⟩
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hkd⟩⟩
    · intro h
      obtain ⟨k, h⟩ := Set.mem_iUnion.mp h
      obtain ⟨hk, hkd⟩ := Set.mem_iUnion.mp h
      exact ⟨k, hk, hkd⟩]
  exact hK.biUnion fun k hk => sameVertex_finite' hX (hKd hk)

theorem offStep_symm (hX : X.IsWellFormed) {K : Set D} {a b : D}
    (h : X.offStep K a b) : X.offStep K b a := by
  obtain ⟨ha, hb, hav, hs⟩ := h
  refine ⟨hb, ha, fun k hk => ⟨(hav k hk).2, (hav k hk).1⟩, ?_⟩
  rcases hs with he | hv | hv
  · exact Or.inl (by rw [← he, hX.edge_edge _ ha])
  · exact Or.inr (Or.inr hv)
  · exact Or.inr (Or.inl hv)

theorem offPath_symm (hX : X.IsWellFormed) {K : Set D} {a b : D}
    (h : Relation.ReflTransGen (X.offStep K) a b) :
    Relation.ReflTransGen (X.offStep K) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact (Relation.ReflTransGen.single (offStep_symm hX hab)).trans ih

/-! ### Reachability in a hull -/

/-- A first-return rotation in a hull moves within an original vertex. -/
theorem sameVertex_hullColouredAt {c : Colour} {t a b : D}
    (h : (X.hullColouredAt c t).SameVertex a b) : X.SameVertex a b := by
  obtain ⟨k, hk⟩ := h
  change (firstReturn X.vertex (X.hullDarts c t))^[k] a = b at hk
  induction k generalizing a with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    obtain ⟨j, hj⟩ := exists_iterate_eq_firstReturn X.vertex (X.hullDarts c t) a
    exact sameVertex_trans' ⟨j, hj.symm⟩ (ih hk)

/-- A path from `t` to a dart reachable in its induced coloured hull. -/
theorem walk_of_mem_hull_reach (hX : X.IsColTri) {c : Colour} {t : D} (ht : t ∈ X.darts)
    {Γ : Set D} (hΓ : ∀ z ∈ X.hullDarts c t, z ∉ Γ) :
    ∀ {n : ℕ} {y : D}, y ∈ (X.hullColouredAt c t).reach n →
      Relation.ReflTransGen (walkStep X Γ) t y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    obtain ⟨hyS, r, hr, hry⟩ := (mem_reach_zero _ _).mp hy
    obtain ⟨j, -, hjr, hrS, -⟩ := hullRoot_some (c := c) hr
    have htr : X.SameVertex t r := ⟨j, hjr⟩
    exact Relation.ReflTransGen.single
      (walkStep_sameVertex (Γ := Γ) hX.1 ht
        (sameVertex_trans' htr (sameVertex_hullColouredAt hry))).1
  | succ n ih =>
    intro y hy
    rcases (mem_reach_succ _ _ _).mp hy with hy | ⟨hyS, z, hz, hzy⟩
    · exact ih hy
    · have hwz := ih hz
      have hzS : z ∈ X.hullDarts c t := reach_subset_darts _ _ hz
      have hezS : X.edge z ∈ X.hullDarts c t := hullDarts_edge hX.1 hzS
      have hze : walkStep X Γ z (X.edge z) := walkStep_edge hX.1 hzS.1 (hΓ z hzS)
      have hey : X.SameVertex (X.edge z) y := sameVertex_hullColouredAt hzy
      exact (hwz.tail hze).tail (walkStep_sameVertex hX.1 hezS.1 hey).1

/-- The cycle darts and their reverses do not belong to either hull. -/
theorem cycle_not_mem_hulls (hX : X.IsColTri) {d : ℕ → D} {p : ℕ} (hc : IsCycle X d p) :
    ∀ z ∈ gam X.edge d, z ∉ X.hullDarts .white (d 0) ∧
      z ∉ X.hullDarts .black (X.edge (d 0)) := by
  have hw : ∀ k, d k ∉ X.hullDarts .white (d 0) := cycle_not_mem hX hc
  have hb : ∀ k, X.edge (d k) ∉ X.hullDarts .black (X.edge (d 0)) := by
    intro k hk
    obtain ⟨-, hcl | hne⟩ := hk
    · have hcol := deco_of_inCluster hX (hc.black 0) hcl.2
      rw [hX.1.edge_edge _ (hc.mem k), hc.white k] at hcol
      cases hcol
    · exact hne (blackExterior_cycle hX hc k)
  have hw' : ∀ k, X.edge (d k) ∉ X.hullDarts .white (d 0) := by
    intro k hk
    have hh := hullDarts_edge hX.1 hk
    rw [hX.1.edge_edge _ (hc.mem k)] at hh
    exact hw k hh
  have hb' : ∀ k, d k ∉ X.hullDarts .black (X.edge (d 0)) := by
    intro k hk
    obtain ⟨-, hcl | hne⟩ := hk
    · have hcol := deco_of_inCluster hX (hc.black 0) hcl.1
      rw [hc.white k] at hcol
      cases hcol
    · apply hne
      exact exterior_cross_to_d hX (hc.mem k) (hc.white k) (hc.black 0)
        (blackExterior_cycle hX hc k)
  rintro z ⟨k, rfl | rfl⟩
  · exact ⟨hw k, hb' k⟩
  · exact ⟨hw' k, hb k⟩

/-- An off-interface path cannot join a white-hull dart to a black-hull dart. -/
theorem no_offStep_between_hulls (hX : X.IsColTri) {d : ℕ → D} {p : ℕ} (hc : IsCycle X d p)
    {a b : D} (ha : a ∈ X.hullDarts .white (d 0))
    (hb : b ∈ X.hullDarts .black (X.edge (d 0)))
    (hconnW : X.hullDarts .white (d 0) ⊆ ⋃ n, (X.hullColouredAt .white (d 0)).reach n)
    (hconnB : X.hullDarts .black (X.edge (d 0)) ⊆
      ⋃ n, (X.hullColouredAt .black (X.edge (d 0))).reach n)
    (hab : Relation.ReflTransGen (X.offStep (gam X.edge d)) a b) : False := by
  have hΓ := cycle_not_mem_hulls hX hc
  have htW : d 0 ∈ X.darts := hc.mem 0
  have htB : X.edge (d 0) ∈ X.darts := hX.1.edge_mem _ htW
  have hwa : Relation.ReflTransGen (walkStep X (gam X.edge d)) (d 0) a := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hconnW ha)
    exact walk_of_mem_hull_reach hX htW (fun z hz hzg => (hΓ z hzg).1 hz) hn
  have hbb : Relation.ReflTransGen (walkStep X (gam X.edge d)) (X.edge (d 0)) b := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hconnB hb)
    exact walk_of_mem_hull_reach hX htB (fun z hz hzg => (hΓ z hzg).2 hz) hn
  have hstep : ∀ {x y : D}, X.offStep (gam X.edge d) x y → walkStep X (gam X.edge d) x y := by
    intro x y hxy
    obtain ⟨hx, hy, hav, hs⟩ := hxy
    refine ⟨hx, hy, ?_⟩
    rcases hs with he | hv | hv
    · left
      refine ⟨?_, he.symm⟩
      rintro ⟨k, rfl | rfl⟩
      · exact (hav (d k) ⟨k, Or.inl rfl⟩).1 ⟨0, rfl⟩
      · apply (hav (d k) ⟨k, Or.inl rfl⟩).2
        rw [← hX.1.edge_edge _ (hc.mem k), he]
        exact ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨1, hv⟩)
    · exact Or.inr (Or.inr ⟨1, hv⟩)
  have hab' : Relation.ReflTransGen (walkStep X (gam X.edge d)) a b :=
    Relation.ReflTransGen.mono (fun _ _ hs => hstep hs) _ _ hab
  exact sep_X hX hc (hwa.trans (hab'.trans (walk_symm hX hc hbb)))

/-! ### A locally finite graph on a hull -/

/-- The edge-or-turn graph on a set of hull darts. -/
def hullGraph (X : DartMap D Colour) (S : Set D) : SimpleGraph S where
  Adj a b := a.val ≠ b.val ∧
    (X.edge a.val = b.val ∨ X.edge b.val = a.val ∨
      X.SameVertex a.val b.val ∨ X.SameVertex b.val a.val)
  symm := ⟨by
    intro a b h
    obtain ⟨hne, he | he | hv | hv⟩ := h
    · exact ⟨hne.symm, Or.inr (Or.inl he)⟩
    · exact ⟨hne.symm, Or.inl he⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr hv))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl hv))⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

theorem graph_reachable_sameVertex {S : Set D} {a b : S}
    (h : X.SameVertex a.val b.val) : (hullGraph X S).Reachable a b := by
  by_cases hab : a = b
  · subst a
    exact .rfl
  · apply SimpleGraph.Adj.reachable
    refine ⟨fun h' => hab (Subtype.ext h'), Or.inr (Or.inr (Or.inl h))⟩

theorem graph_reachable_of_mem_hull_reach (hX : X.IsColTri) {c : Colour} {t : D} :
    ∀ {n : ℕ} {y : X.hullDarts c t}, y.val ∈ (X.hullColouredAt c t).reach n →
      ∃ r : D, X.hullRoot c t = some r ∧ ∃ hr : r ∈ X.hullDarts c t,
        (hullGraph X (X.hullDarts c t)).Reachable ⟨r, hr⟩ y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    obtain ⟨-, r, hr, hry⟩ := (mem_reach_zero _ _).mp hy
    obtain ⟨-, -, -, hrS, -⟩ := hullRoot_some (c := c) hr
    refine ⟨r, hr, hrS, ?_⟩
    exact graph_reachable_sameVertex (sameVertex_hullColouredAt hry)
  | succ n ih =>
    intro y hy
    rcases (mem_reach_succ _ _ _).mp hy with hy | ⟨hyS, z, hz, hzy⟩
    · exact ih hy
    · have hzS : z ∈ X.hullDarts c t := reach_subset_darts _ _ hz
      let z' : X.hullDarts c t := ⟨z, hzS⟩
      obtain ⟨r, hr, hrS, hrz⟩ := ih (y := z') hz
      have hezS : X.edge z ∈ X.hullDarts c t := hullDarts_edge hX.1 hzS
      let e : X.hullDarts c t := ⟨X.edge z, hezS⟩
      have hze : (hullGraph X (X.hullDarts c t)).Reachable z' e := by
        by_cases hze : z = X.edge z
        · have hze' : z' = e := Subtype.ext hze
          rw [hze']
        · have hadj : (hullGraph X (X.hullDarts c t)).Adj z' e := ⟨hze, Or.inl rfl⟩
          exact hadj.reachable
      have hey : (hullGraph X (X.hullDarts c t)).Reachable e y := by
        exact graph_reachable_sameVertex (sameVertex_hullColouredAt hzy)
      exact ⟨r, hr, hrS, (hrz.trans hze).trans hey⟩

theorem hullGraph_preconnected (hX : X.IsColTri) {c : Colour} {t : D}
    (hconn : X.hullDarts c t ⊆ ⋃ n, (X.hullColouredAt c t).reach n) :
    (hullGraph X (X.hullDarts c t)).Preconnected := by
  intro a b
  obtain ⟨na, hna⟩ := Set.mem_iUnion.mp (hconn a.property)
  obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp (hconn b.property)
  obtain ⟨ra, hra, hrSa, hpa⟩ := graph_reachable_of_mem_hull_reach hX hna
  obtain ⟨rb, hrb, hrSb, hpb⟩ := graph_reachable_of_mem_hull_reach hX hnb
  rw [hra] at hrb
  have habr : ra = rb := Option.some.inj hrb
  subst rb
  exact hpa.symm.trans hpb

/-- The neighbour set is contained in one edge partner and one finite vertex orbit. -/
theorem hullGraph_neighbor_finite (hX : X.IsWellFormed) {S : Set D} (hSd : S ⊆ X.darts)
    (a : S) : ((hullGraph X S).neighborSet a).Finite := by
  have hfinite : ({z : S | z.val = X.edge a.val ∨ X.SameVertex a.val z.val}).Finite := by
    have h1 : ({z : D | z = X.edge a.val}).Finite := Set.finite_singleton _
    have h2 : {z : D | X.SameVertex a.val z}.Finite := sameVertex_finite' hX (hSd a.property)
    have h3 : ({z : D | z = X.edge a.val ∨ X.SameVertex a.val z}).Finite := by
      simpa only [Set.ofPred_or] using h1.union h2
    exact h3.preimage (fun _ _ _ _ h => Subtype.ext h)
  apply hfinite.subset
  rintro b ⟨-, he | he | hv | hv⟩
  · exact Or.inl he.symm
  · have ha := hSd a.property
    have hb := hSd b.property
    left
    calc
      b.val = X.edge (X.edge b.val) := (hX.edge_edge _ hb).symm
      _ = X.edge a.val := congrArg X.edge he
  · exact Or.inr hv
  · exact Or.inr (sameVertex_symm' hX (hSd b.property) hv)

/-- A forward vertex orbit avoiding the removed vertices gives an `offStep` path. -/
theorem offPath_vertexIterate (hX : X.IsWellFormed) {K : Set D} {u : D} (hu : u ∈ X.darts)
    (n : ℕ) (hnK : X.vertex^[n] u ∉ vertexRemoval X K) :
    Relation.ReflTransGen (X.offStep K) u (X.vertex^[n] u) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have hz : X.vertex^[n] u ∈ X.darts := InterfaceCount.sameVertex_mem hX hu ⟨n, rfl⟩
    have hzK : X.vertex^[n] u ∉ vertexRemoval X K := by
      rintro ⟨k, hk, hkz⟩
      apply hnK
      rw [Function.iterate_succ_apply']
      exact ⟨k, hk, sameVertex_trans' hkz ⟨1, rfl⟩⟩
    have hny : X.vertex^[n + 1] u = X.vertex (X.vertex^[n] u) :=
      Function.iterate_succ_apply' _ _ _
    have hstep : X.offStep K (X.vertex^[n] u) (X.vertex^[n + 1] u) := by
      rw [hny]
      refine ⟨hz, hX.vertex_mem _ hz, ?_, Or.inr (Or.inl rfl)⟩
      intro k hk
      refine ⟨fun hkz => hzK ⟨k, hk, hkz⟩, fun hky => ?_⟩
      exact hnK ⟨k, hk, by rwa [hny]⟩
    exact (ih hzK).tail hstep

/-- A graph reachability path outside the removed vertices becomes an `offStep` path. -/
theorem offPath_of_induce_reachable (hX : X.IsWellFormed) {S K : Set D} (hSd : S ⊆ X.darts)
    (L : Set S) (hL : ∀ z, z ∈ L ↔ z.val ∈ vertexRemoval X K) {a b : ↥Lᶜ}
    (h : (hullGraph X S).induce Lᶜ |>.Reachable a b) :
    Relation.ReflTransGen (X.offStep K) a.val.val b.val.val := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    apply ih.trans
    obtain ⟨-, hxy⟩ := hxy
    have hx : x.val.val ∉ vertexRemoval X K := fun hx' => x.property ((hL x.val).mpr hx')
    have hy : y.val.val ∉ vertexRemoval X K := fun hy' => y.property ((hL y.val).mpr hy')
    have hmemx := hSd x.val.property
    have hmemy := hSd y.val.property
    have havoid : ∀ k ∈ K, ¬ X.SameVertex k x.val.val ∧ ¬ X.SameVertex k y.val.val := by
      intro k hk
      exact ⟨fun h' => hx ⟨k, hk, h'⟩, fun h' => hy ⟨k, hk, h'⟩⟩
    have pathSameVertex : ∀ {u v : D}, X.SameVertex u v → u ∈ S → v ∈ S →
        u ∉ vertexRemoval X K → v ∉ vertexRemoval X K →
        Relation.ReflTransGen (X.offStep K) u v := by
      intro u v huv hu _ _ hvK
      obtain ⟨n, hn⟩ := huv
      have hvn : X.vertex^[n] u ∉ vertexRemoval X K := by rwa [hn]
      simpa only [hn] using offPath_vertexIterate hX (hSd hu) n hvn
    rcases hxy with he | he | hv | hv
    · exact Relation.ReflTransGen.single ⟨hmemx, hmemy, havoid, Or.inl he⟩
    · have heq : X.edge x.val.val = y.val.val := by
        calc
          X.edge x.val.val = X.edge (X.edge y.val.val) := congrArg X.edge he.symm
          _ = y.val.val := hX.edge_edge _ hmemy
      exact Relation.ReflTransGen.single ⟨hmemx, hmemy, havoid, Or.inl heq⟩
    · exact pathSameVertex hv x.val.property y.val.property hx hy
    · exact pathSameVertex (sameVertex_symm' hX hmemy hv) x.val.property y.val.property hx hy

/-- An infinite connected hull has an infinite component after removing vertices over `K`. -/
theorem exists_infinite_offComponent (hX : X.IsColTri) {c : Colour} {t : D}
    (hconn : X.hullDarts c t ⊆ ⋃ n, (X.hullColouredAt c t).reach n)
    (hinf : (X.hullDarts c t).Infinite) {K : Set D} (hK : K.Finite) (hKd : K ⊆ X.darts) :
    ∃ a ∈ X.hullDarts c t, {d | Relation.ReflTransGen (X.offStep K) a d}.Infinite := by
  let S := X.hullDarts c t
  let G := hullGraph X S
  let B := vertexRemoval X K
  have hB : B.Finite := vertexRemoval_finite hX.1 hK hKd
  let Ls : Set S := Subtype.val ⁻¹' B
  have hLs : Ls.Finite := hB.preimage (fun _ _ _ _ h => Subtype.ext h)
  let L : Finset S := hLs.toFinset
  let _ : Infinite S := hinf.to_subtype
  let _ : ∀ v : S, Fintype (G.neighborSet v) := fun v =>
    (hullGraph_neighbor_finite (S := S) hX.1 (fun _ hz => hz.1) v).fintype
  let _ : Fact G.Preconnected := ⟨hullGraph_preconnected hX hconn⟩
  obtain ⟨e, he⟩ := G.nonempty_ends_of_infinite
  let C := e (Opposite.op L)
  have hC : C.supp.Infinite := G.end_componentCompl_infinite ⟨e, he⟩ (Opposite.op L)
  obtain ⟨a, haC⟩ := C.nonempty
  obtain ⟨haL, ha⟩ := haC
  let a' : ↥(L : Set S)ᶜ := ⟨a, haL⟩
  have hsub : Subtype.val '' C.supp ⊆
      {d | Relation.ReflTransGen (X.offStep K) a'.val.val d} := by
    rintro d ⟨z, hzC, rfl⟩
    obtain ⟨hzL, hz⟩ := hzC
    let z' : ↥(L : Set S)ᶜ := ⟨z, hzL⟩
    have heq : G.componentComplMk a'.property = G.componentComplMk z'.property := ha.trans hz.symm
    have hr : (G.induce (L : Set S)ᶜ).Reachable a' z' :=
      SimpleGraph.ConnectedComponent.eq.mp heq
    exact offPath_of_induce_reachable (S := S) hX.1 (fun _ hz' => hz'.1) (L : Set S)
      (fun z => by
        change z ∈ hLs.toFinset ↔ z.val ∈ B
        exact hLs.mem_toFinset) hr
  refine ⟨a.val, a.property, ?_⟩
  exact (hC.image (fun _ _ _ _ h => Subtype.ext h)).mono hsub

/-- Changing only the dart decorations preserves graph reachability from the root. -/
theorem flip_reach_eq (X : DartMap D Colour) (n : ℕ) : X.flip.reach n = X.reach n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [DartMap.reach]
    rw [ih]
    simp only [DartMap.flip, DartMap.SameVertex]

/-! ### The two finiteness exclusions -/

theorem interface_gam_finite {d : ℕ → D} {p : ℕ} (hc : IsCycle X d p) :
    (gam X.edge d).Finite := by
  have hr : (Set.range d).Finite := by
    apply (Set.finite_range fun k : Fin p => d k.val).subset
    rintro z ⟨k, rfl⟩
    exact ⟨⟨k % p, Nat.mod_lt _ hc.pos⟩, (cycle_mod hc k).symm⟩
  have he : (X.edge '' Set.range d).Finite := hr.image X.edge
  have hg : gam X.edge d = Set.range d ∪ X.edge '' Set.range d := by
    ext z
    constructor
    · rintro ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨d k, ⟨k, rfl⟩, rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨z, ⟨k, rfl⟩, rfl⟩)
      · exact ⟨k, Or.inl rfl⟩
      · exact ⟨k, Or.inr rfl⟩
  rw [hg]
  exact hr.union he

theorem not_both_hulls_finite (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ) (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ)
    (hcover : X.darts ⊆ X.hullDarts .white ρ ∪ X.hullDarts .black (X.edge ρ) ∪
      {d | ∃ k, d = X.interfaceNext^[k] ρ ∨ d = X.edge (X.interfaceNext^[k] ρ)})
    (hinf : X.darts.Infinite) :
    ¬(X.hullDarts .white ρ).Finite ∨ ¬(X.hullDarts .black (X.edge ρ)).Finite := by
  by_cases hw : (X.hullDarts .white ρ).Finite
  · right
    intro hb
    have hc := isCycle_iterate hX hn hρ hfin
    have hg : (gam X.edge (fun k => X.interfaceNext^[k] ρ)).Finite := interface_gam_finite hc
    have hcover' : X.darts ⊆ X.hullDarts .white ρ ∪ X.hullDarts .black (X.edge ρ) ∪
        gam X.edge (fun k => X.interfaceNext^[k] ρ) := hcover
    exact hinf (((hw.union hb).union hg).subset hcover')
  · exact Or.inl hw

end Proofs.OneEnded

namespace DartMap

open Proofs Proofs.OneEnded Proofs.InterfaceCount

/-- **IF-12.** In an infinite one-ended map covered by the two hulls and a finite interface,
exactly one of the hulls is finite. -/
theorem xor_hull_finite {D : Type} {X : DartMap D Colour} (hX : X.IsColTri) (hn : X.IsNice)
    {ρ : D} (hρ : X.root = some ρ) (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ)
    (hcover : X.darts ⊆ X.hullDarts .white ρ ∪ X.hullDarts .black (X.edge ρ) ∪
      {d | ∃ k, d = X.interfaceNext^[k] ρ ∨ d = X.edge (X.interfaceNext^[k] ρ)})
    (hdisj : Disjoint (X.hullDarts .white ρ) (X.hullDarts .black (X.edge ρ)))
    (hinf : X.darts.Infinite) (hend : X.IsOneEnded) :
    Xor X.whiteHull.darts.Finite X.blackHull.darts.Finite := by
  have _hdisj := hdisj
  have hW : X.whiteHull.darts = X.hullDarts .white ρ := by simp only [DartMap.whiteHull, hρ]; rfl
  have hB : X.blackHull.darts = X.hullDarts .black (X.edge ρ) := by
    simp only [DartMap.blackHull, hρ]; rfl
  rw [hW, hB]
  have hc := isCycle_iterate hX hn hρ hfin
  let d : ℕ → D := fun k => X.interfaceNext^[k] ρ
  have hconnW : X.hullDarts .white ρ ⊆ ⋃ n, (X.hullColouredAt .white ρ).reach n :=
    Proofs.HullShape.hull_connected hX hn hρ
  have hY : X.flip.reverse.IsColTri := hX.flip_reverse
  have hnY : X.flip.reverse.IsNice := (DartMap.flip_reverse_hulls hX.1 hn).1
  have hrootY : X.flip.reverse.root = some (X.edge ρ) := by
    simp only [DartMap.reverse, DartMap.flip, hρ, Option.map_some]
  have hconnY := Proofs.HullShape.hull_connected hY hnY hrootY
  have hmaps := (DartMap.flip_reverse_hulls hX.1 hn).2.2.2.2.2.1
  have hmap : X.flip.reverse.hullColouredAt .white (X.edge ρ) =
      (X.hullColouredAt .black (X.edge ρ)).flip := by
    simpa only [DartMap.whiteHullColoured, DartMap.blackHullColoured, hrootY, hρ] using hmaps
  have hconnB : X.hullDarts .black (X.edge ρ) ⊆
      ⋃ n, (X.hullColouredAt .black (X.edge ρ)).reach n := by
    intro y hy
    have hdarts := congrArg DartMap.darts hmap
    have hyY : y ∈ X.flip.reverse.hullDarts .white (X.edge ρ) := by
      exact (Set.ext_iff.mp hdarts y).mpr hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hconnY hyY)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hr := congrArg (fun Z : DartMap D Colour => Z.reach n) hmap
    have hy' := (Set.ext_iff.mp hr y).mp hn
    rw [flip_reach_eq] at hy'
    exact hy'
  have hboth : ¬((X.hullDarts .white ρ).Infinite ∧ (X.hullDarts .black (X.edge ρ)).Infinite) := by
    rintro ⟨hwi, hbi⟩
    have hg : (gam X.edge d).Finite := interface_gam_finite hc
    have hgd : gam X.edge d ⊆ X.darts := by
      rintro z ⟨k, rfl | rfl⟩
      · exact hc.mem k
      · exact hX.1.edge_mem _ (hc.mem k)
    obtain ⟨a, haW, ha⟩ := exists_infinite_offComponent hX hconnW hwi hg hgd
    obtain ⟨b, hbB, hb⟩ := exists_infinite_offComponent hX hconnB hbi hg hgd
    have hab := hend (gam X.edge d) hg a b ha hb
    exact no_offStep_between_hulls hX hc haW hbB hconnW hconnB hab
  have hnotboth := not_both_hulls_finite hX hn hρ hfin hcover hinf
  by_cases hw : (X.hullDarts .white ρ).Finite
  · left
    refine ⟨hw, ?_⟩
    intro hb
    exact hnotboth.resolve_left (Set.Finite.not_infinite hw) hb
  · right
    have hwi : (X.hullDarts .white ρ).Infinite := hw
    have hbn : ¬(X.hullDarts .black (X.edge ρ)).Infinite := by
      intro hbi
      exact hboth ⟨hwi, hbi⟩
    exact ⟨Set.not_infinite.mp hbn, hw⟩

end DartMap

end PercolationLooptrees
