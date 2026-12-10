module

public import BGW.RandomMaps.ScoopBoltzmannTriangulation
public import Mathlib.Logic.Relation

/-!
# Rooted maps on darts, balls and the local space

Infrastructure for the infinite maps of Sections 1, 2.1–2.2 and 4.1 of N. Curien and
I. Kortchemski, *Percolation on random triangulations and stable looptrees*.

* `DartMap D α`: the dart-level data of a rooted map (possibly infinite) on a dart type `D`: a set of
  darts, the edge involution `α` (`edge`), the rotation `σ` around vertices (`vertex`), a decoration
  of each dart (the colour of its origin, or `Unit`) and an optional root dart (`none` is the vertex
  map `†`). Faces are the orbits of `φ = σ ∘ α` (`face`), as in the library
  (`PlanarRotationSystem.facePerm = edge.trans vertex`). No axiom is bundled in the structure:
  sub-structures (balls, hulls) are again `DartMap`s on the same dart type, with the induced rotation
  (first return); genuine maps are singled out by the predicate `IsWellFormed`.
* `BallType α`: finite rooted maps up to root-preserving isomorphism, the library's
  `ExposureBoundaryMap` (`none` is `†`), with a decoration of the darts of a chosen representative
  (`chosenRaw`; the library's quotient `BoundaryMap` is opaque). Countable and discrete.
* `DartMap.ball r`: Curien's ball `[M]_r`, the submap of the edges with an endpoint at graph distance
  `< r` from the root vertex (`[M]_0 = †`), with the induced rotation.
* `LocalMap α`: compatible sequences of balls `([M]_r)_{r ≥ 0}` (`truncate r (M_{r+1}) = M_r`), with
  the product σ-algebra and topology of the discrete type `BallType α`: the local topology.
* `DartMap.IsWellFormed`: the dart map is a genuine rooted, connected, locally finite map: the root
  is a dart, every dart is reachable from the root vertex (`darts = ⋃ n, reach n`, so `darts = ∅`
  iff there is no root), `edge` is an involution without fixed point of `darts`, and `vertex` maps
  `darts` into itself with finite cycles (hence is a permutation of `darts` with finite orbits).
* `LocalMap.realize`: a concrete realization on the darts `ℕ`: a **well-formed** `DartMap ℕ α`
  whose balls are the given ones (`IsRealization`), chosen by `Classical.epsilon`. Realizations exist
  (nested union of the balls) and two realizations are root-preservingly isomorphic (`IsIsomorphic`,
  by rigidity of rooted maps); geometric notions (clusters, hulls, perimeters) are defined
  intrinsically on dart maps, hence do not depend on the choice. These facts are stated as
  `LocalMap.exists_isRealization`, `DartMap.IsRealization.isIsomorphic` and
  `LocalMap.hullData_of_isRealization` (draft statements).

Conventions (totality). Classification of a finite dart map (`classify`) and the realization of a
local map are chosen by choice, with the vertex map `†` as value when no isomorphic object exists;
`DartMap.toLocal` returns the constant sequence `†` if the balls of the dart map are not coherent.
Neither case happens for maps (to be proved: existence and coherence of balls, rigidity).
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory

namespace PercolationLooptrees

/-! ### Dart maps -/

/-- The dart-level data of a rooted map on the dart type `D`: the set `darts` of darts, the edge
involution `edge` (`α`), the rotation `vertex` (`σ`, whose orbits are the vertices), a decoration
`deco` of every dart, and an optional root dart (`none` for the vertex map `†`). The values of the
maps outside `darts` are irrelevant. -/
structure DartMap (D : Type) (α : Type) where
  /-- The darts (half-edges). -/
  darts : Set D
  /-- The edge involution `α`: the other half of the edge. -/
  edge : D → D
  /-- The rotation `σ` around the origin of each dart. -/
  vertex : D → D
  /-- A decoration of each dart (for coloured maps, the colour of its origin). -/
  deco : D → α
  /-- The root dart, `none` for the vertex map `†`. -/
  root : Option D

instance {D α : Type} [Inhabited α] : Inhabited (DartMap D α) :=
  ⟨⟨∅, id, id, fun _ => default, none⟩⟩

/-- The first-return map of `f` to the set `S`: `f^[k+1] d` for the least `k` with `f^[k+1] d ∈ S`
(and `d` itself if there is none). Used for the rotation induced on a set of darts. -/
def firstReturn {D : Type} (f : D → D) (S : Set D) (d : D) : D := by
  classical
  exact if h : ∃ k : ℕ, f^[k + 1] d ∈ S then f^[Nat.find h + 1] d else d

namespace DartMap

variable {D α : Type} (X : DartMap D α)

/-- The face permutation `φ = σ ∘ α`; the faces are its orbits. The face of `edge d` is the face on
the right of `d` (the library's convention: the external face of a boundary map is the face of
`edge rootDart`); it contains the corner between `d` and `vertex d`. -/
def face (d : D) : D := X.vertex (X.edge d)

/-- `d'` is a dart at the origin of `d` (forward `σ`-orbit, which is the orbit for locally finite
maps). -/
def SameVertex (d d' : D) : Prop := ∃ k : ℕ, X.vertex^[k] d = d'

/-- `reach n`: the darts whose origin is at graph distance `≤ n` from the root vertex. -/
def reach : ℕ → Set D
  | 0 => {d | d ∈ X.darts ∧ ∃ ρ, X.root = some ρ ∧ X.SameVertex ρ d}
  | n + 1 => reach n ∪ {d | d ∈ X.darts ∧ ∃ d' ∈ reach n, X.SameVertex (X.edge d') d}

/-- The graph distance from the root vertex to the origin of `d` (`⊤` if unreachable). -/
def rootDist (d : D) : ℕ∞ := ⨅ (n : ℕ) (_ : d ∈ X.reach n), (n : ℕ∞)

/-- The darts of Curien's ball `[M]_r`: the darts of the edges with an endpoint at graph distance
`< r` from the root vertex. -/
def ballDarts (r : ℕ) : Set D :=
  {d | d ∈ X.darts ∧ ∃ n < r, d ∈ X.reach n ∨ X.edge d ∈ X.reach n}

/-- The dart map induced on the set of darts `S` (edge map unchanged, rotation = first return to
`S`), with root `root`. -/
def restrict (S : Set D) (root : Option D) : DartMap D α where
  darts := S
  edge := X.edge
  vertex := firstReturn X.vertex S
  deco := X.deco
  root := root

/-- Curien's ball `[M]_r` as a dart map: the edges with an endpoint at distance `< r` from the root
vertex, with the induced rotation, rooted at the root edge; `[M]_0 = †`. -/
def ball (r : ℕ) : DartMap D α :=
  X.restrict (X.ballDarts r) (if r = 0 then none else X.root)

/-- Root reversal: the same map rooted at the reversed root edge. -/
def reverse : DartMap D α := { X with root := X.root.map X.edge }

/-- `d'` lies in the face of `d` (forward `φ`-orbit, which is the orbit when faces are finite). -/
def SameFace (d d' : D) : Prop := ∃ k : ℕ, X.face^[k] d = d'

/-- **Genuine rooted maps.** `X` is a rooted, connected, locally finite map:
* the root (if any) is a dart, and every dart is reachable from the root vertex
  (`darts ⊆ ⋃ n, reach n`; the converse inclusion holds by definition of `reach`), so that
  `darts = ∅` iff `root = none` (the vertex map `†`);
* `edge` maps `darts` to itself and is an involution without fixed point on `darts`;
* `vertex` maps `darts` to itself and every dart is periodic: the vertices (`σ`-orbits) are finite
  cycles. Periodicity also gives injectivity on `darts`, so `vertex` is a permutation of `darts`.
Values of `edge`, `vertex`, `deco` outside `darts` are irrelevant (never read by the definitions on
well-formed maps). Planarity is not required here: it holds for realizations of local maps, whose
balls are planar library maps. -/
structure IsWellFormed : Prop where
  /-- The root is a dart. -/
  root_mem : ∀ ρ, X.root = some ρ → ρ ∈ X.darts
  /-- Connectedness: every dart is at finite distance from the root vertex. -/
  darts_subset_reach : X.darts ⊆ ⋃ n, X.reach n
  /-- `edge` preserves the darts. -/
  edge_mem : ∀ d ∈ X.darts, X.edge d ∈ X.darts
  /-- `edge` is an involution on the darts. -/
  edge_edge : ∀ d ∈ X.darts, X.edge (X.edge d) = d
  /-- `edge` has no fixed point. -/
  edge_ne : ∀ d ∈ X.darts, X.edge d ≠ d
  /-- `vertex` preserves the darts. -/
  vertex_mem : ∀ d ∈ X.darts, X.vertex d ∈ X.darts
  /-- Local finiteness: every vertex is a finite cycle of `vertex`. -/
  vertex_periodic : ∀ d ∈ X.darts, ∃ k : ℕ, 0 < k ∧ X.vertex^[k] d = d

/-- A root-preserving isomorphism of dart maps: a bijection `f` of the darts of `X` onto those of
`Y` conjugating the edge maps and the rotations, preserving the decorations and sending the root to
the root (`none` to `none`). -/
def IsIsomorphic {D' : Type} (Y : DartMap D' α) : Prop :=
  ∃ f : D → D', Set.BijOn f X.darts Y.darts ∧ X.root.map f = Y.root ∧
    ∀ d ∈ X.darts, f (X.edge d) = Y.edge (f d) ∧ f (X.vertex d) = Y.vertex (f d) ∧
      Y.deco (f d) = X.deco d

/-- `X` is isomorphic to the library's raw map `R` decorated by `κ`: an injection `g` of the darts
of `R` onto the darts of `X` conjugating edge maps, rotations and decorations, and sending the root
to the root. -/
def IsIsoToRaw {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → α) : Prop :=
  ∃ g : Fin (2 * m) → D, Function.Injective g ∧ Set.range g = X.darts ∧
    X.root = some (g R.rootDart) ∧
    ∀ i, X.edge (g i) = g (R.rotation.edge i) ∧ X.vertex (g i) = g (R.rotation.vertex i) ∧
      X.deco (g i) = κ i

/-- The dart map of a library raw map `R` decorated by `κ`. -/
def ofRawMap {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → α) : DartMap (Fin (2 * m)) α where
  darts := Set.univ
  edge := R.rotation.edge
  vertex := R.rotation.vertex
  deco := κ
  root := some R.rootDart

end DartMap

/-! ### Finite rooted maps with decorations (ball types) -/

/-- The chosen representative of a rooted map (the library's quotient `BoundaryMap` is opaque). -/
def chosenRaw {m : ℕ} (M : BoundaryMap m) : RawBoundaryMap m :=
  Function.surjInv (f := BoundaryMap.ofRaw) BoundaryMap.ofRaw_surjective M

/-- Decorations of a finite rooted map: a value on each dart of the chosen representative; nothing
for the vertex map `†`. -/
def Decoration (α : Type) : ExposureBoundaryMap → Type
  | none => Unit
  | some M => Fin (2 * M.1) → α

/-- A finite rooted map up to root-preserving isomorphism (the library's `ExposureBoundaryMap`,
`none` being the vertex map `†`) with a decoration of the darts of its chosen representative. With
`α = Unit` these are the finite rooted maps; with `α = Colour`, the vertex-coloured ones (the
colouring is then constant on vertices). Rooted maps have no nontrivial automorphism, so a decorated
map is determined by its shape and this decoration. -/
structure BallType (α : Type) where
  /-- The underlying rooted map. -/
  shape : ExposureBoundaryMap
  /-- The decoration of the darts of `chosenRaw` of the shape. -/
  deco : Decoration α shape

instance (α : Type) : Inhabited (BallType α) := ⟨⟨none, ()⟩⟩

/-- Ball types are discrete. -/
instance (α : Type) : MeasurableSpace (BallType α) := ⊤

instance (α : Type) : DiscreteMeasurableSpace (BallType α) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance (α : Type) : TopologicalSpace (BallType α) := ⊥

instance (α : Type) : DiscreteTopology (BallType α) := ⟨rfl⟩

/-- The trivial decoration. -/
def unitDecoration : (T : ExposureBoundaryMap) → Decoration Unit T
  | none => ()
  | some _ => fun _ => ()

/-- A finite rooted map (or `†`) as an undecorated ball type. -/
def ballOf (T : ExposureBoundaryMap) : BallType Unit := ⟨T, unitDecoration T⟩

namespace DartMap

variable {D α : Type} (X : DartMap D α)

/-- `X` is isomorphic to the decorated finite rooted map `b` (for `b = †`: `X` has no dart and no
root). -/
def IsIsoTo : BallType α → Prop
  | ⟨none, _⟩ => X.root = none ∧ X.darts = ∅
  | ⟨some ⟨_, M⟩, κ⟩ => X.IsIsoToRaw (chosenRaw M) κ

/-- The isomorphism class of a finite dart map, chosen among the ball types isomorphic to it (unique
by rigidity); `†` if there is none (convention, never used for finite connected planar maps). -/
def classify : BallType α := by
  classical
  exact if h : ∃ b, X.IsIsoTo b then h.choose else default

end DartMap

/-- Curien's truncation `[·]_r` on finite decorated rooted maps: the class of the ball of radius `r`
of the chosen representative. -/
def BallType.truncate {α : Type} (r : ℕ) : BallType α → BallType α
  | ⟨none, _⟩ => default
  | ⟨some ⟨_, M⟩, κ⟩ => ((DartMap.ofRawMap (chosenRaw M) κ).ball r).classify

/-! ### The local space -/

/-- A (possibly infinite) decorated rooted map in the local topology: a sequence of balls
`ball r = [M]_r` with `[M_{r+1}]_r = M_r` (Curien's compatible sequences). Finite maps are the
eventually constant sequences. -/
structure LocalMap (α : Type) where
  /-- The ball of radius `r`. -/
  ball : ℕ → BallType α
  /-- Compatibility of the balls. -/
  coherent : ∀ r, (ball (r + 1)).truncate r = ball r

/-- The σ-algebra of the local space: the product σ-algebra of the discrete ball types. -/
instance (α : Type) : MeasurableSpace (LocalMap α) :=
  MeasurableSpace.comap LocalMap.ball inferInstance

/-- The local topology: the product topology of the discrete ball types. -/
instance (α : Type) : TopologicalSpace (LocalMap α) :=
  TopologicalSpace.induced LocalMap.ball inferInstance

/-- The vertex map `†` as a local map (all balls `†`). -/
def LocalMap.vertexMap {α : Type} : LocalMap α := ⟨fun _ => default, fun _ => rfl⟩

instance (α : Type) : Inhabited (LocalMap α) := ⟨LocalMap.vertexMap⟩

namespace DartMap

variable {D α : Type} (X : DartMap D α)

/-- `X` realizes the local map `M`: `X` is a genuine rooted map (`IsWellFormed`: connected, with
a fixed-point-free involutive edge map and finite vertex cycles on its darts) and its balls are those
of `M`. Well-formedness excludes unreachable components and rotations leaving the dart set, so two
realizations of `M` are root-preservingly isomorphic (the isomorphisms of the balls are unique by
rigidity, hence compatible) and every intrinsic notion (hulls, perimeters, finiteness) is the same
on all realizations. -/
def IsRealization (M : LocalMap α) : Prop :=
  X.IsWellFormed ∧ ∀ r, (X.ball r).IsIsoTo (M.ball r)

/-- The local map of a dart map: the classes of its balls (constant `†` if they are not coherent,
which does not happen; to be proved). -/
def toLocal : LocalMap α := by
  classical
  exact if h : ∀ r, ((X.ball (r + 1)).classify).truncate r = (X.ball r).classify then
    ⟨fun r => (X.ball r).classify, h⟩ else LocalMap.vertexMap

end DartMap

/-- A realization of the local map `M` on the darts `ℕ`, chosen by `Classical.epsilon` among the
well-formed dart maps whose balls are those of `M`. Existence (nested union of the balls) and
uniqueness up to root-preserving isomorphism are the statements `LocalMap.exists_isRealization` and
`DartMap.IsRealization.isIsomorphic`; the choice is therefore irrelevant for every
isomorphism-invariant notion. -/
def LocalMap.realize {α : Type} [Inhabited α] (M : LocalMap α) : DartMap ℕ α :=
  Classical.epsilon fun X : DartMap ℕ α => X.IsRealization M

/-- Root reversal on the local space. -/
def LocalMap.reverse {α : Type} [Inhabited α] (M : LocalMap α) : LocalMap α :=
  M.realize.reverse.toLocal

/-! ### Countability of ball types -/

instance (m : ℕ) : Finite (RawBoundaryMap m) := by
  refine Finite.of_injective
    (fun R : RawBoundaryMap m => (R.rotation.edge, R.rotation.vertex, R.rootDart)) ?_
  rintro ⟨⟨e₁, v₁, _, _, _, _⟩, r₁⟩ ⟨⟨e₂, v₂, _, _, _, _⟩, r₂⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

instance (m : ℕ) : Countable (BoundaryMap m) :=
  (BoundaryMap.ofRaw_surjective (m := m)).countable

instance (α : Type) [Countable α] (T : ExposureBoundaryMap) : Countable (Decoration α T) := by
  cases T with
  | none => exact inferInstanceAs (Countable Unit)
  | some M => exact inferInstanceAs (Countable (Fin (2 * M.1) → α))

instance (α : Type) [Countable α] : Countable (BallType α) := by
  refine Function.Injective.countable
    (f := fun b : BallType α => (⟨b.shape, b.deco⟩ : Σ T : ExposureBoundaryMap, Decoration α T)) ?_
  rintro ⟨s₁, d₁⟩ ⟨s₂, d₂⟩ h
  cases h
  rfl

end PercolationLooptrees
