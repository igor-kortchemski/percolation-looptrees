module

public import PercolationLooptrees.Proofs.Shared.InterfaceCount
public import PercolationLooptrees.Proofs.Shared.HullColour
public import PercolationLooptrees.Proofs.Shared.TriangulationLimit
public import PercolationLooptrees.Proofs.Shared.LibraryBridge

/-!
# Cover and vertex partition of the two hulls (IF-6)

Let `X` be a nicely percolated coloured triangulation (`DartMap.IsColTri`, `DartMap.IsNice`) with
root `ρ` and a finite root interface. Write `H°` for the white hull darts (from `ρ`) and `H•` for
the black hull darts (from `α ρ`).

* `DartMap.hullDarts_disjoint`: `H° ∩ H• = ∅`.
* `DartMap.darts_subset_hullDarts_union`: every dart is in `H°`, in `H•`, or is a dart `d_k` or
  `α d_k` of an edge crossed by the interface.
* `DartMap.atHullVertex_xor`: every vertex is a vertex of exactly one of the two hulls, the vertex
  of `ρ` counting for the white hull and the vertex of `α ρ` for the black one (this matters for
  the vertex map `†`).
* For a finite coloured triangulation of the sphere, the total number of vertices is the sum of
  the vertex numbers of the two coloured hulls (`BallType.totalVertexCount_eq_hulls`) and the
  colour weight factorizes over the two hulls (`BallType.colourWeight_eq_hulls`), assuming I2's
  classification of finite hulls (`hI2W`, `hI2B`).

**Disjointness and uniqueness of the side** use no planarity. The white cluster lies in the black
exterior (`exterior_of_inCluster`: a monochromatic white path never crosses a black cluster edge,
and turning around a white vertex is a face step followed by the crossing of a non-black-cluster
edge), and symmetrically. Every dart is exterior for one of the two colours
(`exterior_cover`): the property is closed under `α` and `σ` (crossing a non-cluster edge, or
leaving the white cluster for the black exterior) and the map is connected. A vertex carrying a
non-white-exterior dart and a non-black-exterior dart is therefore in one of the two clusters
(exteriority is constant around a vertex outside the cluster), hence on one side only.

**Cover** uses planarity through `Proofs.InterfaceCount.sep_X`: a dart in neither hull is exterior
for both colours, so it lies in an interface triangle (otherwise it is joined to both ends of the
root edge off the interface, `exterior_inv`), and the darts of the interface triangles are
interface darts or hull boundary darts.

**Finite consequences.** On a finite map the vertices are the `σ`-cycles, indexed by their least
darts (`Colouring.cycleMins`). A coloured hull isomorphic to a library map `b₁` has the first
return of `σ` as rotation, so the cycles of `b₁` correspond to the cycles of `σ` meeting the hull;
these are the vertices of the hull side by IF-6 (the vertex of the root is one of them as soon as
the hull is not `†`, `exists_hull_at_root`).
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps Equiv Equiv.Perm
open scoped ENNReal

namespace PercolationLooptrees

namespace DartMap

/-- `d` is at a vertex of the hull of colour `c` rooted at `t` (or at the vertex of `t`). -/
def AtHullVertex {D : Type} (X : DartMap D Colour) (c : Colour) (t d : D) : Prop :=
  ∃ d', (d' = t ∨ d' ∈ X.hullDarts c t) ∧ X.SameVertex d' d

end DartMap

namespace Proofs.HullPartition

open SubmapPlanar (mem_reach_zero mem_reach_succ reach_subset_darts sameCycle_iterate
  sameCycle_firstReturn)
open InterfaceCount (deco_of_inCluster nice_root sameVertex_mem isCycle_iterate cycle_edge_next
  white_boundary_cluster black_boundary_cluster whiteCluster_cycle blackCluster_cycle
  gam_subset_triSet exterior_inv hcross_white hcross_black walk_symm sep_X triSet)

/-! ### Clusters, exteriors and connectivity -/

section Dart

variable {D : Type} {X : DartMap D Colour}

theorem sameVertex_trans {a b c : D} (hab : X.SameVertex a b) (hbc : X.SameVertex b c) :
    X.SameVertex a c := by
  obtain ⟨m, rfl⟩ := hab
  obtain ⟨n, hn⟩ := hbc
  exact ⟨n + m, by rw [Function.iterate_add_apply, hn]⟩

theorem sameVertex_symm (hX : X.IsWellFormed) {a b : D} (ha : a ∈ X.darts)
    (hab : X.SameVertex a b) : X.SameVertex b a := by
  obtain ⟨p, hp, hpa⟩ := hX.vertex_periodic a ha
  obtain ⟨k, rfl⟩ := hab
  have hk : k % p < p := Nat.mod_lt _ hp
  have hpa' : Function.IsPeriodicPt X.vertex p a := hpa
  refine ⟨p - k % p, ?_⟩
  rw [← hpa'.iterate_mod_apply k, ← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
  exact hpa

theorem mem_of_inCluster {c : Colour} {t x : D} (ht : t ∈ X.darts) (h : X.InCluster c t x) :
    x ∈ X.darts := by
  induction h with
  | refl => exact ht
  | tail _ hs _ => exact hs.2.1

/-- A cluster contains all the darts at its vertices. -/
theorem inCluster_sameVertex (hX : X.IsWellFormed) {c : Colour} {t a b : D} (ha : a ∈ X.darts)
    (h : X.InCluster c t a) (hab : X.SameVertex a b) : X.InCluster c t b := by
  obtain ⟨k, rfl⟩ := hab
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk : X.vertex^[k] a ∈ X.darts := sameVertex_mem hX ha ⟨k, rfl⟩
    exact Relation.ReflTransGen.tail ih ⟨hk, hX.vertex_mem _ hk, Or.inl rfl⟩

theorem exterior_edge (hX : X.IsWellFormed) {c : Colour} {t x : D} (hx : x ∈ X.darts)
    (h : X.IsExterior c t x) (hnc : ¬ X.IsClusterDart c t x) : X.IsExterior c t (X.edge x) :=
  Relation.ReflTransGen.tail h ⟨hx, hX.edge_mem x hx, Or.inr (Or.inr ⟨rfl, hnc⟩)⟩

theorem exterior_vertex (hX : X.IsWellFormed) {c : Colour} {t x : D} (hx : x ∈ X.darts)
    (h : X.IsExterior c t x) (hnc : ¬ X.IsClusterDart c t x) : X.IsExterior c t (X.vertex x) := by
  have hex := hX.edge_mem x hx
  have hf : X.face (X.edge x) = X.vertex x := by
    show X.vertex (X.edge (X.edge x)) = X.vertex x
    rw [hX.edge_edge x hx]
  exact Relation.ReflTransGen.tail (exterior_edge hX hx h hnc)
    ⟨hex, hX.vertex_mem x hx, Or.inl hf⟩

/-- Exteriority propagates around a vertex outside the cluster. -/
theorem exterior_sameVertex (hX : X.IsWellFormed) {c : Colour} {t a b : D} (ha : a ∈ X.darts)
    (hext : X.IsExterior c t a) (hab : X.SameVertex a b) (hnc : ¬ X.InCluster c t b) :
    X.IsExterior c t b := by
  obtain ⟨k, rfl⟩ := hab
  induction k with
  | zero => exact hext
  | succ k ih =>
    have hk : X.vertex^[k] a ∈ X.darts := sameVertex_mem hX ha ⟨k, rfl⟩
    have hnc' : ¬ X.InCluster c t (X.vertex^[k] a) := fun h => hnc (by
      rw [Function.iterate_succ_apply']
      exact Relation.ReflTransGen.tail h ⟨hk, hX.vertex_mem _ hk, Or.inl rfl⟩)
    rw [Function.iterate_succ_apply']
    exact exterior_vertex hX hk (ih hnc') (fun h => hnc' h.1)

/-- **Connectivity.** A predicate on darts closed under `edge` and `vertex` that holds at one dart
holds at every dart. -/
theorem forall_of_closed_darts (hX : X.IsWellFormed) {Q : D → Prop}
    (hedge : ∀ x ∈ X.darts, Q x → Q (X.edge x)) (hvert : ∀ x ∈ X.darts, Q x → Q (X.vertex x))
    {x : D} (hx : x ∈ X.darts) (hQ : Q x) {y : D} (hy : y ∈ X.darts) : Q y := by
  have hsv : ∀ a ∈ X.darts, ∀ b, X.SameVertex a b → Q a → Q b := by
    intro a ha b hab hQa
    obtain ⟨k, rfl⟩ := hab
    induction k with
    | zero => exact hQa
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hvert _ (sameVertex_mem hX ha ⟨k, rfl⟩) ih
  have hsv' : ∀ a ∈ X.darts, ∀ b, X.SameVertex a b → Q b → Q a := fun a ha b hab hQb =>
    hsv b (sameVertex_mem hX ha hab) a (sameVertex_symm hX ha hab) hQb
  have hA : ∀ n, ∀ z ∈ X.reach n, Q z → ∀ ρ, X.root = some ρ → Q ρ := by
    intro n
    induction n with
    | zero =>
      intro z hz hQz ρ hρ
      obtain ⟨-, ρ', hρ', hsz⟩ := (mem_reach_zero X z).mp hz
      obtain rfl : ρ = ρ' := Option.some.inj (hρ.symm.trans hρ')
      exact hsv' ρ (hX.root_mem ρ hρ) z hsz hQz
    | succ n ih =>
      intro z hz hQz
      rcases (mem_reach_succ X n z).mp hz with hz | ⟨-, d', hd', hsz⟩
      · exact ih z hz hQz
      · have hd'm := reach_subset_darts X n hd'
        have h1 : Q (X.edge d') := hsv' _ (hX.edge_mem _ hd'm) z hsz hQz
        have h2 := hedge _ (hX.edge_mem _ hd'm) h1
        rw [hX.edge_edge _ hd'm] at h2
        exact ih d' hd' h2
  have hB : ∀ n, ∀ z ∈ X.reach n, (∀ ρ, X.root = some ρ → Q ρ) → Q z := by
    intro n
    induction n with
    | zero =>
      intro z hz hR
      obtain ⟨-, ρ', hρ', hsz⟩ := (mem_reach_zero X z).mp hz
      exact hsv ρ' (hX.root_mem ρ' hρ') z hsz (hR ρ' hρ')
    | succ n ih =>
      intro z hz hR
      rcases (mem_reach_succ X n z).mp hz with hz | ⟨-, d', hd', hsz⟩
      · exact ih z hz hR
      · have hd'm := reach_subset_darts X n hd'
        exact hsv _ (hX.edge_mem _ hd'm) z hsz (hedge _ hd'm (ih d' hd' hR))
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach hx)
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (hX.darts_subset_reach hy)
  exact hB n₂ y hn₂ (hA n₁ x hn₁ hQ)

/-- A cluster of colour `c` lies in the exterior of every cluster of the other colour `c'` whose
exterior contains its starting dart. -/
theorem exterior_of_inCluster (hX : X.IsColTri) {c c' : Colour} (hcc : c ≠ c') {t t' x : D}
    (ht : X.deco t = c) (ht' : X.deco t' = c') (h0 : X.IsExterior c' t' t)
    (hx : X.InCluster c t x) : X.IsExterior c' t' x := by
  have hncl : ∀ w, X.deco w = c → ¬ X.IsClusterDart c' t' w := fun w hw hcl =>
    hcc (hw.symm.trans (deco_of_inCluster hX ht' hcl.1))
  induction hx with
  | refl => exact h0
  | @tail y z hy hs ih =>
    obtain ⟨hyd, hzd, hs⟩ := hs
    have hyc : X.deco y = c := deco_of_inCluster hX ht hy
    rcases hs with h1 | h1 | ⟨h1, -, -⟩
    · rw [← h1]
      exact exterior_vertex hX.1 hyd ih (hncl y hyc)
    · have hzc : X.deco z = c := by
        rw [← hX.2.1 z hzd, h1]
        exact hyc
      have hf : X.face (X.edge z) = y := by
        show X.vertex (X.edge (X.edge z)) = y
        rw [hX.1.edge_edge z hzd, h1]
      have hez := hX.1.edge_mem z hzd
      have h2 : X.IsExterior c' t' (X.edge z) :=
        Relation.ReflTransGen.tail ih ⟨hyd, hez, Or.inr (Or.inl hf)⟩
      have hnc : ¬ X.IsClusterDart c' t' (X.edge z) := fun hcl => by
        have h3 := deco_of_inCluster hX ht' hcl.2
        rw [hX.1.edge_edge z hzd, hzc] at h3
        exact hcc h3
      have h3 := exterior_edge hX.1 hez h2 hnc
      rwa [hX.1.edge_edge z hzd] at h3
    · rw [← h1]
      exact exterior_edge hX.1 hyd ih (hncl y hyc)

theorem exterior_black_root (hX : X.IsColTri) {ρ : D} (hρd : ρ ∈ X.darts)
    (hρw : X.deco ρ = .white) (hρb : X.deco (X.edge ρ) = .black) :
    X.IsExterior .black (X.edge ρ) ρ := by
  have hnc : ¬ X.IsClusterDart .black (X.edge ρ) (X.edge ρ) := fun hcl => by
    have h := deco_of_inCluster hX hρb hcl.2
    rw [hX.1.edge_edge ρ hρd, hρw] at h
    cases h
  have h := exterior_edge hX.1 (hX.1.edge_mem ρ hρd)
    (Relation.ReflTransGen.refl : X.IsExterior .black (X.edge ρ) (X.edge ρ)) hnc
  rwa [hX.1.edge_edge ρ hρd] at h

theorem exterior_white_edge_root (hX : X.IsColTri) {ρ : D} (hρd : ρ ∈ X.darts)
    (hρw : X.deco ρ = .white) (hρb : X.deco (X.edge ρ) = .black) :
    X.IsExterior .white ρ (X.edge ρ) := by
  have hnc : ¬ X.IsClusterDart .white ρ ρ := fun hcl => by
    have h := deco_of_inCluster hX hρw hcl.2
    rw [hρb] at h
    cases h
  exact exterior_edge hX.1 hρd (Relation.ReflTransGen.refl : X.IsExterior .white ρ ρ) hnc

/-- The white cluster lies in the black exterior. -/
theorem white_cluster_blackExt (hX : X.IsColTri) {ρ x : D} (hρd : ρ ∈ X.darts)
    (hρw : X.deco ρ = .white) (hρb : X.deco (X.edge ρ) = .black)
    (h : X.InCluster .white ρ x) : X.IsExterior .black (X.edge ρ) x :=
  exterior_of_inCluster hX (by decide) hρw hρb (exterior_black_root hX hρd hρw hρb) h

/-- The black cluster lies in the white exterior. -/
theorem black_cluster_whiteExt (hX : X.IsColTri) {ρ x : D} (hρd : ρ ∈ X.darts)
    (hρw : X.deco ρ = .white) (hρb : X.deco (X.edge ρ) = .black)
    (h : X.InCluster .black (X.edge ρ) x) : X.IsExterior .white ρ x :=
  exterior_of_inCluster hX (by decide) hρb hρw (exterior_white_edge_root hX hρd hρw hρb) h

/-- Every dart is white-exterior or black-exterior. -/
theorem exterior_cover (hX : X.IsColTri) {ρ : D} (hρd : ρ ∈ X.darts)
    (hρw : X.deco ρ = .white) (hρb : X.deco (X.edge ρ) = .black) {x : D} (hx : x ∈ X.darts) :
    X.IsExterior .white ρ x ∨ X.IsExterior .black (X.edge ρ) x := by
  refine forall_of_closed_darts hX.1
    (Q := fun x => X.IsExterior .white ρ x ∨ X.IsExterior .black (X.edge ρ) x) ?_ ?_ hρd
    (Or.inl Relation.ReflTransGen.refl) hx
  · intro y hy hQ
    rcases hQ with h | h
    · by_cases hc : X.IsClusterDart .white ρ y
      · exact Or.inr (white_cluster_blackExt hX hρd hρw hρb hc.2)
      · exact Or.inl (exterior_edge hX.1 hy h hc)
    · by_cases hc : X.IsClusterDart .black (X.edge ρ) y
      · exact Or.inl (black_cluster_whiteExt hX hρd hρw hρb hc.2)
      · exact Or.inr (exterior_edge hX.1 hy h hc)
  · intro y hy hQ
    rcases hQ with h | h
    · by_cases hc : X.IsClusterDart .white ρ y
      · exact Or.inr (white_cluster_blackExt hX hρd hρw hρb
          (Relation.ReflTransGen.tail hc.1 ⟨hy, hX.1.vertex_mem y hy, Or.inl rfl⟩))
      · exact Or.inl (exterior_vertex hX.1 hy h hc)
    · by_cases hc : X.IsClusterDart .black (X.edge ρ) y
      · exact Or.inl (black_cluster_whiteExt hX hρd hρw hρb
          (Relation.ReflTransGen.tail hc.1 ⟨hy, hX.1.vertex_mem y hy, Or.inl rfl⟩))
      · exact Or.inr (exterior_vertex hX.1 hy h hc)

/-- A dart of the cluster is at a vertex of the hull. -/
theorem atHullVertex_of_inCluster (hX : X.IsWellFormed) {c : Colour} {t x : D}
    (h : X.InCluster c t x) : X.AtHullVertex c t x := by
  induction h with
  | refl => exact ⟨t, Or.inl rfl, 0, rfl⟩
  | @tail y z hy hs ih =>
    obtain ⟨e, he, hey⟩ := ih
    have hs0 := hs
    obtain ⟨hyd, hzd, hs'⟩ := hs
    rcases hs' with h1 | h1 | ⟨h1, -, -⟩
    · exact ⟨e, he, sameVertex_trans hey ⟨1, h1⟩⟩
    · exact ⟨e, he, sameVertex_trans hey (sameVertex_symm hX hzd ⟨1, h1⟩)⟩
    · refine ⟨z, Or.inr ⟨hzd, Or.inl ⟨Relation.ReflTransGen.tail hy hs0, ?_⟩⟩, 0, rfl⟩
      rw [← h1, hX.edge_edge y hyd]
      exact hy

/-- A cluster with an edge has an edge at the vertex of its starting dart. -/
theorem exists_cluster_at_root (hX : X.IsWellFormed) {c : Colour} {t x : D}
    (h : X.InCluster c t x) :
    X.SameVertex t x ∨ ∃ s ∈ X.darts, X.IsClusterDart c t s ∧ X.SameVertex t s := by
  induction h with
  | refl => exact Or.inl ⟨0, rfl⟩
  | @tail y z hy hs ih =>
    rcases ih with ih | ih
    · have hs0 := hs
      obtain ⟨hyd, hzd, hs'⟩ := hs
      rcases hs' with h1 | h1 | ⟨h1, -, -⟩
      · exact Or.inl (sameVertex_trans ih ⟨1, h1⟩)
      · exact Or.inl (sameVertex_trans ih (sameVertex_symm hX hzd ⟨1, h1⟩))
      · refine Or.inr ⟨y, hyd, ⟨hy, ?_⟩, ih⟩
        rw [h1]
        exact Relation.ReflTransGen.tail hy hs0
    · exact Or.inr ih

/-- A nonempty hull has a dart at the vertex of its starting dart. -/
theorem exists_hull_at_root (hX : X.IsWellFormed) {c : Colour} {t : D} (ht : t ∈ X.darts)
    (hne : (X.hullDarts c t).Nonempty) : ∃ s ∈ X.hullDarts c t, X.SameVertex s t := by
  have hcl : ∃ y, X.IsClusterDart c t y := by
    by_contra hno
    have hno' : ∀ y, ¬ X.IsClusterDart c t y := fun y hy => hno ⟨y, hy⟩
    obtain ⟨x, hxd, hx⟩ := hne
    rcases hx with hx | hx
    · exact hno' x hx
    · exact hx (forall_of_closed_darts hX (Q := fun y => X.IsExterior c t y)
        (fun y hy h => exterior_edge hX hy h (hno' y))
        (fun y hy h => exterior_vertex hX hy h (hno' y)) ht Relation.ReflTransGen.refl hxd)
  obtain ⟨y, hy⟩ := hcl
  have hyd : y ∈ X.darts := mem_of_inCluster ht hy.1
  rcases exists_cluster_at_root hX hy.1 with h | ⟨s, hsd, hs, hts⟩
  · exact ⟨y, ⟨hyd, Or.inl hy⟩, sameVertex_symm hX ht h⟩
  · exact ⟨s, ⟨hsd, Or.inl hs⟩, sameVertex_symm hX ht hts⟩

/-- No vertex is at both hulls. -/
theorem not_both (hX : X.IsColTri) {ρ : D} (hρd : ρ ∈ X.darts) (hρw : X.deco ρ = .white)
    (hρb : X.deco (X.edge ρ) = .black) {d : D} :
    ¬ (X.AtHullVertex .white ρ d ∧ X.AtHullVertex .black (X.edge ρ) d) := by
  rintro ⟨⟨a, ha, had⟩, ⟨b, hb, hbd⟩⟩
  have hρe := hX.1.edge_mem ρ hρd
  have had' : a ∈ X.darts := by
    rcases ha with ha | ha
    · rw [ha]; exact hρd
    · exact ha.1
  have hbd' : b ∈ X.darts := by
    rcases hb with hb | hb
    · rw [hb]; exact hρe
    · exact hb.1
  have hab : X.SameVertex a b := sameVertex_trans had (sameVertex_symm hX.1 hbd' hbd)
  have hba : X.SameVertex b a := sameVertex_symm hX.1 had' hab
  by_cases hca : X.InCluster .white ρ a
  · have hcb := inCluster_sameVertex hX.1 had' hca hab
    have hbw := deco_of_inCluster hX hρw hcb
    rcases hb with hb | ⟨-, hb | hb⟩
    · rw [hb, hρb] at hbw
      cases hbw
    · rw [deco_of_inCluster hX hρb hb.1] at hbw
      cases hbw
    · exact hb (white_cluster_blackExt hX hρd hρw hρb hcb)
  · have haW : ¬ X.IsExterior .white ρ a := by
      rcases ha with ha | ⟨-, ha | ha⟩
      · rw [ha] at hca
        exact (hca Relation.ReflTransGen.refl).elim
      · exact (hca ha.1).elim
      · exact ha
    by_cases hcb : X.InCluster .black (X.edge ρ) b
    · exact haW (black_cluster_whiteExt hX hρd hρw hρb (inCluster_sameVertex hX.1 hbd' hcb hba))
    · have hbB : ¬ X.IsExterior .black (X.edge ρ) b := by
        rcases hb with hb | ⟨-, hb | hb⟩
        · rw [hb] at hcb
          exact (hcb Relation.ReflTransGen.refl).elim
        · exact (hcb hb.1).elim
        · exact hb
      have haB : X.IsExterior .black (X.edge ρ) a :=
        (exterior_cover hX hρd hρw hρb had').resolve_left haW
      exact hbB (exterior_sameVertex hX.1 had' haB hab hcb)

end Dart

end Proofs.HullPartition

/-! ### The targets on dart maps -/

namespace DartMap

open Proofs.HullPartition
open Proofs.InterfaceCount (nice_root isCycle_iterate cycle_edge_next white_boundary_cluster
  black_boundary_cluster whiteCluster_cycle blackCluster_cycle gam_subset_triSet exterior_inv
  hcross_white hcross_black walk_symm sep_X triSet deco_of_inCluster)

variable {D : Type} {X : DartMap D Colour}

/-- **IF-6 (disjointness).** The two hulls have no common dart. -/
theorem hullDarts_disjoint (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ) (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ) :
    Disjoint (X.hullDarts .white ρ) (X.hullDarts .black (X.edge ρ)) := by
  -- Disjointness needs no planarity: the finiteness of the interface is not used.
  have _ := hfin
  obtain ⟨hρd, hρw, hρb⟩ := nice_root hn hρ
  rw [Set.disjoint_left]
  rintro x ⟨hx, hW⟩ ⟨-, hB⟩
  rcases hW with hW | hW <;> rcases hB with hB | hB
  · have h1 := deco_of_inCluster hX hρw hW.1
    rw [deco_of_inCluster hX hρb hB.1] at h1
    cases h1
  · exact hB (white_cluster_blackExt hX hρd hρw hρb hW.1)
  · exact hW (black_cluster_whiteExt hX hρd hρw hρb hB.1)
  · rcases exterior_cover hX hρd hρw hρb hx with h | h
    · exact hW h
    · exact hB h

/-- **IF-6 (cover).** Every dart is a dart of one of the two hulls or of an edge crossed by the
root interface. -/
theorem darts_subset_hullDarts_union (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ) (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ) :
    X.darts ⊆ X.hullDarts .white ρ ∪ X.hullDarts .black (X.edge ρ) ∪
      {d | ∃ k, d = X.interfaceNext^[k] ρ ∨ d = X.edge (X.interfaceNext^[k] ρ)} := by
  have hc := isCycle_iterate hX hn hρ hfin
  intro x hx
  by_cases hW : x ∈ X.hullDarts .white ρ
  · exact Or.inl (Or.inl hW)
  by_cases hB : x ∈ X.hullDarts .black (X.edge ρ)
  · exact Or.inl (Or.inr hB)
  have hWc : ¬ X.IsClusterDart .white ρ x := fun h => hW ⟨hx, Or.inl h⟩
  have hWe : X.IsExterior .white ρ x := by
    by_contra h
    exact hW ⟨hx, Or.inr h⟩
  have hBc : ¬ X.IsClusterDart .black (X.edge ρ) x := fun h => hB ⟨hx, Or.inl h⟩
  have hBe : X.IsExterior .black (X.edge ρ) x := by
    by_contra h
    exact hB ⟨hx, Or.inr h⟩
  have hT : x ∈ triSet X (fun k => X.interfaceNext^[k] ρ) := by
    rcases exterior_inv hX hc (gam_subset_triSet hX hc ⟨0, Or.inl rfl⟩) (hcross_white hX hc)
      hWe with h1 | h1
    · exact h1
    rcases exterior_inv hX hc (gam_subset_triSet hX hc ⟨0, Or.inr rfl⟩) (hcross_black hX hc)
      hBe with h2 | h2
    · exact h2
    exact (sep_X hX hc (h2.trans (walk_symm hX hc h1))).elim
  obtain ⟨k, h | h | h⟩ := hT
  · exact Or.inr ⟨k, Or.inl h⟩
  · rcases cycle_edge_next hX hc k with ⟨-, he⟩ | ⟨hl, -⟩
    · exact Or.inr ⟨k + 1, Or.inr (h.trans he.symm)⟩
    · subst h
      exact (hBc (black_boundary_cluster hX (hc.mem k) (hc.black k) hl
        (blackCluster_cycle hX hc k))).elim
  · rcases cycle_edge_next hX hc k with ⟨hl, -⟩ | ⟨-, he⟩
    · subst h
      exact (hWc (white_boundary_cluster hX (hc.mem k) (hc.white k) hl
        (whiteCluster_cycle hX hc k))).elim
    · exact Or.inr ⟨k + 1, Or.inr (h.trans he.symm)⟩

/-- **IF-6 (vertex partition).** Every vertex is a vertex of exactly one of the two hulls, the
vertex of `ρ` being a white hull vertex and the vertex of `α ρ` a black one. -/
theorem atHullVertex_xor (hX : X.IsColTri) (hn : X.IsNice) {ρ : D}
    (hρ : X.root = some ρ) (hfin : 0 < Function.minimalPeriod X.interfaceNext ρ) {d : D}
    (hd : d ∈ X.darts) :
    Xor (X.AtHullVertex .white ρ d) (X.AtHullVertex .black (X.edge ρ) d) := by
  have hc := isCycle_iterate hX hn hρ hfin
  obtain ⟨hρd, hρw, hρb⟩ := nice_root hn hρ
  have hone : X.AtHullVertex .white ρ d ∨ X.AtHullVertex .black (X.edge ρ) d := by
    rcases darts_subset_hullDarts_union hX hn hρ hfin hd with (h | h) | ⟨k, h | h⟩
    · exact Or.inl ⟨d, Or.inr h, 0, rfl⟩
    · exact Or.inr ⟨d, Or.inr h, 0, rfl⟩
    · rw [h]
      exact Or.inl (atHullVertex_of_inCluster hX.1 (whiteCluster_cycle hX hc k))
    · rw [h]
      exact Or.inr (atHullVertex_of_inCluster hX.1 (blackCluster_cycle hX hc k))
  have htwo := not_both hX hρd hρw hρb (d := d)
  rcases hone with h | h
  · exact Or.inl ⟨h, fun h' => htwo ⟨h, h'⟩⟩
  · exact Or.inr ⟨h, fun h' => htwo ⟨h', h⟩⟩

end DartMap

/-! ### Finite consequences -/

namespace Proofs.HullPartition

open Colouring
open SubmapPlanar (sameCycle_iterate sameCycle_firstReturn)

theorem iterate_of_sameCycle {E : Type} [Finite E] {σ : Perm E} {a b : E}
    (h : σ.SameCycle a b) : ∃ k, (⇑σ)^[k] a = b := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  exact ⟨k, by rw [← Equiv.Perm.coe_pow]; exact hk⟩

theorem sameCycle_of_iterate {E : Type} {σ : Perm E} {a b : E} {k : ℕ}
    (h : (⇑σ)^[k] a = b) : σ.SameCycle a b := by
  rw [← h]
  exact sameCycle_iterate σ a k

/-- The vertices of a finite map are indexed by the least darts of the cycles. -/
theorem card_orbitClass {E : Type} [Fintype E] [LinearOrder E] (σ : Perm E) :
    Nat.card (OrbitClass σ) = (cycleMins σ).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := Quotient.lift (cycleMinSub σ) fun a b h => (cycleMinSub_eq_iff σ a b).mpr h
      invFun := fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (x : E)
      left_inv := fun q => Quotient.inductionOn q fun d =>
        @Quotient.sound _ (Equiv.Perm.SameCycle.setoid σ) _ _ (sameCycle_cycleMin σ d).symm
      right_inv := fun x => cycleMinSub_coe σ x }

theorem totalVertexCount_some_eq {m : ℕ} (M : BoundaryMap m) :
    ExposureBoundaryMap.totalVertexCount (some ⟨m, M⟩) =
      (cycleMins (chosenRaw M).rotation.vertex).card := by
  have hM : BoundaryMap.ofRaw (chosenRaw M) = M := Function.surjInv_eq _ _
  have h := ExposureBoundaryMap.totalVertexCount_some_ofRaw (chosenRaw M)
  rw [hM] at h
  rw [h, card_orbitClass]

theorem hullColourWeight_none (a : ℝ) (c : Colour) (u : Decoration Colour none) :
    hullColourWeight a c ⟨none, u⟩ = colourProb a c := by
  simp [hullColourWeight, HullColour.colourProb_apply]

theorem card_split {E : Type} (s : Finset E) (p q : E → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ s, ¬ p x ↔ q x) :
    (s.filter p).card + (s.filter q).card = s.card := by
  have h2 : s.filter q = s.filter (fun x => ¬ p x) :=
    Finset.filter_congr fun x hx => (h x hx).symm
  rw [h2, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact Finset.sum_filter_add_sum_filter_not s p _

theorem prod_split {E : Type} (s : Finset E) (p q : E → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ s, ¬ p x ↔ q x) (f : E → ℝ≥0∞) :
    (∏ x ∈ s.filter p, f x) * (∏ x ∈ s.filter q, f x) = ∏ x ∈ s, f x := by
  have h2 : s.filter q = s.filter (fun x => ¬ p x) :=
    Finset.filter_congr fun x hx => (h x hx).symm
  rw [h2]
  exact Finset.prod_filter_mul_prod_filter_not s p f

/-- **Counting the vertices of a coloured hull.** Let `Y` be the restriction of a finite coloured
map (rotation `σ`, colouring `κ` constant on vertices) to a set of darts `S`, isomorphic to `b₁`.
The vertices of `b₁` are the vertices of the map meeting `S`, together with the vertex of `t`
(which meets `S` unless `S` is empty, and is then the vertex `†`). -/
theorem hull_count {m : ℕ} (σ : Perm (Fin (2 * m))) (κ : Fin (2 * m) → Colour)
    (hκ : IsCycleConst σ κ) (Y : DartMap (Fin (2 * m)) Colour) (S : Set (Fin (2 * m)))
    (hYd : Y.darts = S) (hYv : Y.vertex = firstReturn σ S) (hYdeco : Y.deco = κ)
    (b₁ : BallType Colour) (h₁ : Y.IsIsoTo b₁) (t : Fin (2 * m))
    (ht : S.Nonempty → ∃ s ∈ S, ∃ k, (⇑σ)^[k] s = t)
    (P : Fin (2 * m) → Prop) [DecidablePred P]
    (hP : ∀ d, P d ↔ ∃ e, (e = t ∨ e ∈ S) ∧ ∃ k, (⇑σ)^[k] e = d) :
    b₁.shape.totalVertexCount = ((cycleMins σ).filter P).card ∧
      ∀ (a : ℝ) (c : Colour), κ t = c →
        hullColourWeight a c b₁ = ∏ d ∈ (cycleMins σ).filter P, colourProb a (κ d) := by
  rcases b₁ with ⟨_ | ⟨m₁, M₁⟩, κ₁⟩
  · obtain ⟨-, hdarts⟩ := h₁
    have hS : S = ∅ := hYd.symm.trans hdarts
    have hfilter : (cycleMins σ).filter P = {cycleMin σ t} := by
      ext d
      rw [Finset.mem_filter, Finset.mem_singleton, hP]
      constructor
      · rintro ⟨hdm, e, he, k, hk⟩
        rcases he with he | he
        · rw [he] at hk
          rw [← cycleMin_eq_self (mem_cycleMins.mp hdm)]
          exact (cycleMin_eq_of_sameCycle (sameCycle_of_iterate hk)).symm
        · rw [hS] at he
          simp at he
      · intro hd
        rw [hd]
        exact ⟨mem_cycleMins.mpr (isCycleMin_cycleMin σ t), t, Or.inl rfl,
          iterate_of_sameCycle (sameCycle_cycleMin σ t)⟩
    rw [hfilter, Finset.card_singleton]
    refine ⟨LibraryBridge.totalVertexCount_none, fun a c hc => ?_⟩
    rw [Finset.prod_singleton, hκ.apply_cycleMin, hc]
    exact hullColourWeight_none a c κ₁
  · change Y.IsIsoToRaw (chosenRaw M₁) κ₁ at h₁
    obtain ⟨g, hg, hrange, -, hcomm⟩ := h₁
    have hgS : ∀ i, g i ∈ S := fun i => by
      rw [← hYd, ← hrange]
      exact Set.mem_range_self i
    have hfr : ∀ i, firstReturn σ S (g i) = g ((chosenRaw M₁).rotation.vertex i) := fun i => by
      rw [← hYv]
      exact (hcomm i).2.1
    have hsc : ∀ i j, (chosenRaw M₁).rotation.vertex.SameCycle i j ↔ σ.SameCycle (g i) (g j) :=
      sameCycle_iff_of_firstReturn hg hgS hfr
    have hdeco : ∀ i, κ₁ i = κ (g i) := fun i => by
      rw [← (hcomm i).2.2, hYdeco]
    have hκ₁ : IsCycleConst (chosenRaw M₁).rotation.vertex κ₁ := fun i => by
      rw [hdeco, hdeco, ← hfr]
      exact (hκ.eq_of_sameCycle (sameCycle_firstReturn σ (hgS i))).symm
    have hne : S.Nonempty := ⟨g (chosenRaw M₁).rootDart, hgS _⟩
    have hmaps : ∀ i ∈ cycleMins (chosenRaw M₁).rotation.vertex,
        cycleMin σ (g i) ∈ (cycleMins σ).filter P := by
      intro i _
      rw [Finset.mem_filter, hP]
      exact ⟨mem_cycleMins.mpr (isCycleMin_cycleMin σ _), g i, Or.inr (hgS i),
        iterate_of_sameCycle (sameCycle_cycleMin σ (g i))⟩
    have hinj : Set.InjOn (fun i => cycleMin σ (g i))
        (cycleMins (chosenRaw M₁).rotation.vertex : Set (Fin (2 * m₁))) := by
      intro i hi j hj hij
      have h1 : σ.SameCycle (g i) (g j) := cycleMin_eq_iff.mp hij
      exact eq_of_isCycleMin (mem_cycleMins.mp hi) (mem_cycleMins.mp hj) ((hsc i j).mpr h1)
    have hsurj : Set.SurjOn (fun i => cycleMin σ (g i))
        (cycleMins (chosenRaw M₁).rotation.vertex : Set (Fin (2 * m₁)))
        ((cycleMins σ).filter P : Set (Fin (2 * m))) := by
      intro d hd
      rw [Finset.mem_coe, Finset.mem_filter, hP] at hd
      obtain ⟨hdm, e, he, k, hk⟩ := hd
      have hsd : ∃ s ∈ S, σ.SameCycle s d := by
        rcases he with he | he
        · rw [he] at hk
          obtain ⟨s, hs, k', hk'⟩ := ht hne
          exact ⟨s, hs, (sameCycle_of_iterate hk').trans (sameCycle_of_iterate hk)⟩
        · exact ⟨e, he, sameCycle_of_iterate hk⟩
      obtain ⟨s, hs, hsd⟩ := hsd
      rw [← hYd, ← hrange] at hs
      obtain ⟨i, rfl⟩ := hs
      refine ⟨cycleMin (chosenRaw M₁).rotation.vertex i,
        Finset.mem_coe.mpr (mem_cycleMins.mpr (isCycleMin_cycleMin _ i)), ?_⟩
      show cycleMin σ (g (cycleMin (chosenRaw M₁).rotation.vertex i)) = d
      have h1 : σ.SameCycle (g (cycleMin (chosenRaw M₁).rotation.vertex i)) d :=
        ((hsc _ _).mp (sameCycle_cycleMin _ i)).symm.trans hsd
      rw [cycleMin_eq_of_sameCycle h1]
      exact cycleMin_eq_self (mem_cycleMins.mp hdm)
    refine ⟨?_, fun a c _ => ?_⟩
    · exact (totalVertexCount_some_eq M₁).trans
        (Finset.card_nbij (fun i => cycleMin σ (g i)) hmaps hinj hsurj)
    · have hsh : ¬ ((⟨some ⟨m₁, M₁⟩, κ₁⟩ : BallType Colour).shape = none) :=
        Option.some_ne_none _
      rw [hullColourWeight, ite_eq_right hsh]
      refine (colourWeight_some a M₁ κ₁).trans ?_
      rw [ite_eq_left hκ₁]
      exact Finset.prod_nbij (fun i => cycleMin σ (g i)) hmaps hinj hsurj
        (fun i _ => by simp only [hdeco, hκ.apply_cycleMin])

/-- Both finite consequences of IF-6, on a finite coloured triangulation of the sphere. -/
theorem finite_split
    (hI2W : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.whiteHull.darts.Finite →
      ∃ b : BallType Colour, X.whiteHullColoured.IsIsoTo b ∧ X.IsWhiteHull b.shape ∧
        IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.whitePerimeter ∧
        b.IsHullShaped .white b.shape.perimeter)
    (hI2B : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.blackHull.darts.Finite →
      ∃ b : BallType Colour, X.blackHullColoured.IsIsoTo b ∧ X.IsBlackHull b.shape ∧
        IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.blackPerimeter ∧
        b.IsHullShaped .black b.shape.perimeter)
    {m : ℕ} {M : BoundaryMap m} {κ : Fin (2 * m) → Colour}
    (hb : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsColouredTriangulation)
    (hn : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).IsNice) :
    ExposureBoundaryMap.totalVertexCount (some ⟨m, M⟩) =
        (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).whiteHullColoured.shape.totalVertexCount +
          (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).blackHullColoured.shape.totalVertexCount ∧
      ∀ a : ℝ, colourWeight a ⟨some ⟨m, M⟩, κ⟩ =
        hullColourWeight a .white (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).whiteHullColoured *
          hullColourWeight a .black (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).blackHullColoured := by
  classical
  let X : DartMap (Fin (2 * m)) Colour := DartMap.ofRawMap (chosenRaw M) κ
  have hX : X.IsColTri := BallType.IsColouredTriangulation.isColTri hb
  have hn' : X.IsNice := hn
  have hρ : X.root = some (chosenRaw M).rootDart := rfl
  have hfin := DartMap.interface_periodic hX hn' hρ (Or.inl (Set.toFinite _))
  obtain ⟨hρd, hρw, hρb⟩ := InterfaceCount.nice_root hn' hρ
  have hκ : IsCycleConst (chosenRaw M).rotation.vertex κ :=
    (isVertexColouring_ofRawMap_iff (chosenRaw M) κ).mp hb.2
  obtain ⟨bW, hbW, -⟩ := hI2W hX hn' (Set.toFinite _)
  obtain ⟨bB, hbB, -⟩ := hI2B hX hn' (Set.toFinite _)
  have eW : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).whiteHullColoured = bW :=
    DartMap.classify_eq_of_isIsoTo hbW
  have eB : (⟨some ⟨m, M⟩, κ⟩ : BallType Colour).blackHullColoured = bB :=
    DartMap.classify_eq_of_isIsoTo hbB
  rw [eW, eB]
  have hbW' : (X.hullColouredAt .white (chosenRaw M).rootDart).IsIsoTo bW := hbW
  have hbB' : (X.hullColouredAt .black (X.edge (chosenRaw M).rootDart)).IsIsoTo bB := hbB
  have hW := hull_count (chosenRaw M).rotation.vertex κ hκ
    (X.hullColouredAt .white (chosenRaw M).rootDart) (X.hullDarts .white (chosenRaw M).rootDart)
    rfl rfl rfl bW hbW' (chosenRaw M).rootDart
    (fun hne => exists_hull_at_root hX.1 hρd hne)
    (fun d => X.AtHullVertex .white (chosenRaw M).rootDart d) (fun _ => Iff.rfl)
  have hB := hull_count (chosenRaw M).rotation.vertex κ hκ
    (X.hullColouredAt .black (X.edge (chosenRaw M).rootDart))
    (X.hullDarts .black (X.edge (chosenRaw M).rootDart))
    rfl rfl rfl bB hbB' (X.edge (chosenRaw M).rootDart)
    (fun hne => exists_hull_at_root hX.1 (hX.1.edge_mem _ hρd) hne)
    (fun d => X.AtHullVertex .black (X.edge (chosenRaw M).rootDart) d) (fun _ => Iff.rfl)
  have hxor : ∀ d ∈ cycleMins (chosenRaw M).rotation.vertex,
      ¬ X.AtHullVertex .white (chosenRaw M).rootDart d ↔
        X.AtHullVertex .black (X.edge (chosenRaw M).rootDart) d := by
    intro d _
    rcases DartMap.atHullVertex_xor hX hn' hρ hfin (Set.mem_univ d) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h => (h h1).elim, fun h => (h2 h).elim⟩
    · exact ⟨fun _ => h1, fun _ => h2⟩
  refine ⟨?_, fun a => ?_⟩
  · rw [hW.1, hB.1, totalVertexCount_some_eq M]
    exact (card_split _ _ _ hxor).symm
  · refine (colourWeight_some a M κ).trans ?_
    rw [ite_eq_left hκ, hW.2 a .white hρw, hB.2 a .black hρb]
    exact (prod_split _ _ _ hxor _).symm

end Proofs.HullPartition

namespace BallType

/-- **IF-6, vertex additivity.** The vertices of a finite nicely coloured triangulation of the
sphere are those of its two coloured hulls (`†` counting for its single vertex). -/
theorem totalVertexCount_eq_hulls
    (hI2W : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.whiteHull.darts.Finite →
      ∃ b : BallType Colour, X.whiteHullColoured.IsIsoTo b ∧ X.IsWhiteHull b.shape ∧
        IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.whitePerimeter ∧
        b.IsHullShaped .white b.shape.perimeter)
    (hI2B : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.blackHull.darts.Finite →
      ∃ b : BallType Colour, X.blackHullColoured.IsIsoTo b ∧ X.IsBlackHull b.shape ∧
        IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.blackPerimeter ∧
        b.IsHullShaped .black b.shape.perimeter)
    {b : BallType Colour} (hb : b.IsColouredTriangulation) (hn : b.IsNice) :
    b.shape.totalVertexCount =
      b.whiteHullColoured.shape.totalVertexCount + b.blackHullColoured.shape.totalVertexCount := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · exact hn.elim
  · exact (Proofs.HullPartition.finite_split hI2W hI2B hb hn).1

/-- **IF-6 with colours.** The colour weight of a finite nicely coloured triangulation of the
sphere is the product of the colour weights of its two coloured hulls. -/
theorem colourWeight_eq_hulls
    (hI2W : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.whiteHull.darts.Finite →
      ∃ b : BallType Colour, X.whiteHullColoured.IsIsoTo b ∧ X.IsWhiteHull b.shape ∧
        IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.whitePerimeter ∧
        b.IsHullShaped .white b.shape.perimeter)
    (hI2B : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.blackHull.darts.Finite →
      ∃ b : BallType Colour, X.blackHullColoured.IsIsoTo b ∧ X.IsBlackHull b.shape ∧
        IsHullMap b.shape ∧ (b.shape.perimeter : ℕ∞) = X.blackPerimeter ∧
        b.IsHullShaped .black b.shape.perimeter)
    (a : ℝ) {b : BallType Colour} (hb : b.IsColouredTriangulation) (hn : b.IsNice) :
    colourWeight a b = hullColourWeight a .white b.whiteHullColoured *
      hullColourWeight a .black b.blackHullColoured := by
  rcases b with ⟨_ | ⟨m, M⟩, κ⟩
  · exact hn.elim
  · exact (Proofs.HullPartition.finite_split hI2W hI2B hb hn).2 a

end BallType

end PercolationLooptrees
