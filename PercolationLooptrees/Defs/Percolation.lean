module

public import PercolationLooptrees.Defs.LocalMaps
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Site percolation, clusters and hulls (Sections 2.1–2.2 and 4.1)

Definitions of Sections 2.1–2.2 of N. Curien and I. Kortchemski, *Percolation on random
triangulations and stable looptrees*, on (possibly infinite) vertex-coloured dart maps, and their
transport to finite coloured maps (`BallType Colour`) and to the local space (`LocalMap Colour`).

For a coloured dart map with root dart `ρ`, nice when `ρ` goes from a white vertex (the white origin)
to a black vertex (the black origin), and a colour `c` with starting dart `t` (`t = ρ` for the white
hull, `t = α ρ` for the black hull):

* the cluster (`InCluster c t`): the darts whose origin is joined to the origin of `t` by a path of
  vertices of colour `c`; its edges (`IsClusterDart`) are all the edges with both endpoints in it
  (loops and multiple edges included), as in Section 2.2;
* the components of the complement of the cluster on the sphere are the classes of faces under
  adjacency across non-cluster edges (two faces sharing a non-cluster vertex share a non-cluster
  edge); the exterior component (`IsExterior c t`) is the class of the face of `t`, which is incident
  to the other origin (the face of `t` contains the corner at the target of `t` after `α t`);
* the hull (`hullAt c t`) consists of the cluster edges and of all the edges whose faces are not
  exterior, with the induced rotation; it is rooted at the last hull dart in the rotation
  `t, σ t, σ² t, …` around the origin of `t`, i.e. the hull dart at the origin whose right-hand corner
  in the hull contains `t`: the external face lies on its right, and the choice at a pinch point is
  the boundary visit through the corner of the root cross-edge (reversal-equivariant);
* the perimeter (`hullPerimeterAt c t`) is the number of hull darts whose face is exterior (half-edges
  of `∂H` belonging to the exterior, an edge with the exterior on both sides counting twice), in
  `ℕ∞`; the vertex map `†` (no cluster edge) has perimeter `0`;
* the necklace (`necklaceWord`): the word read along the percolation interface through the root
  edge. Starting from `ρ`, each interface triangle (the face of the current white-to-black dart) has a
  third vertex; the letter is its colour (`white`: the triangle carries an edge of `∂H°`; `black`: an
  edge of `∂H•`) and the walk continues through the white-to-black side of that triangle. An
  `(n, m)`-necklace is a word with `n` white and `m` black letters (`necklaceWords n m`); there are
  `binom(n+m, n)` of them.

All definitions are intrinsic and total: they are applied verbatim to every coloured dart map. They
are meaningful on well-formed maps (`DartMap.IsWellFormed`), which is what realizations of local maps
and library maps are. Off the nice event the values are meaningless; every statement intersects with
`IsNice`.
-/

@[expose] public section

noncomputable section

open BGW BGW.RandomMaps MeasureTheory
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

/-- The two colours of the site percolation. -/
inductive Colour where
  | white
  | black
  deriving DecidableEq, Inhabited

/-- The empty dart map `†` (no dart, no root). -/
def DartMap.empty {D : Type} : DartMap D Unit := ⟨∅, id, id, fun _ => (), none⟩

namespace DartMap

variable {D : Type} (X : DartMap D Colour)

/-- The decoration is a vertex colouring: constant along the rotation. -/
def IsVertexColouring : Prop := ∀ d ∈ X.darts, X.deco (X.vertex d) = X.deco d

/-- The percolation is nice: the root edge goes from a white vertex to a black vertex. -/
def IsNice : Prop :=
  ∃ ρ, X.root = some ρ ∧ ρ ∈ X.darts ∧ X.deco ρ = .white ∧ X.deco (X.edge ρ) = .black

/-- One step inside the `c`-coloured cluster: turn around a vertex, or cross an edge whose two
endpoints have colour `c`. -/
def monoStep (c : Colour) (d d' : D) : Prop :=
  d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.vertex d = d' ∨ X.vertex d' = d ∨ (X.edge d = d' ∧ X.deco d = c ∧ X.deco d' = c))

/-- The origin of `d` is in the `c`-cluster of the origin of `t`. -/
def InCluster (c : Colour) (t d : D) : Prop := Relation.ReflTransGen (X.monoStep c) t d

/-- The edge of `d` belongs to the cluster: both endpoints are in the cluster. -/
def IsClusterDart (c : Colour) (t d : D) : Prop := X.InCluster c t d ∧ X.InCluster c t (X.edge d)

/-- One step in the complement of the cluster: stay in a face, or cross a non-cluster edge. -/
def exteriorStep (c : Colour) (t : D) (d d' : D) : Prop :=
  d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.face d = d' ∨ X.face d' = d ∨ (X.edge d = d' ∧ ¬ X.IsClusterDart c t d))

/-- The face of `d` lies in the exterior component: the component of the complement of the cluster
containing the face of `t`. -/
def IsExterior (c : Colour) (t d : D) : Prop := Relation.ReflTransGen (X.exteriorStep c t) t d

/-- The darts of the hull: the cluster edges and the edges whose faces are not exterior. -/
def hullDarts (c : Colour) (t : D) : Set D :=
  {d | d ∈ X.darts ∧ (X.IsClusterDart c t d ∨ ¬ X.IsExterior c t d)}

/-- The root of the hull: the last hull dart in `t, σ t, …, σ^{p-1} t` (`p` the degree of the origin
of `t`); `none` if there is none (then the hull is `†`). -/
def hullRoot (c : Colour) (t : D) : Option D := by
  classical
  exact
    let j := Nat.findGreatest (fun j => X.vertex^[j] t ∈ X.hullDarts c t)
      (Function.minimalPeriod X.vertex t - 1)
    if X.vertex^[j] t ∈ X.hullDarts c t then some (X.vertex^[j] t) else none

/-- The hull of the `c`-cluster of the origin of `t`, filled in except for the component containing
the face of `t`, as an (uncoloured) dart map with the induced rotation. -/
def hullAt (c : Colour) (t : D) : DartMap D Unit where
  darts := X.hullDarts c t
  edge := X.edge
  vertex := firstReturn X.vertex (X.hullDarts c t)
  deco := fun _ => ()
  root := X.hullRoot c t

/-- The perimeter of the hull: the number of its darts whose face is exterior, in `ℕ∞`. -/
def hullPerimeterAt (c : Colour) (t : D) : ℕ∞ :=
  {d | d ∈ X.hullDarts c t ∧ X.IsExterior c t d}.encard

/-- The white hull `H°` (Section 2.2), from the root dart. -/
def whiteHull : DartMap D Unit :=
  match X.root with
  | none => DartMap.empty
  | some ρ => X.hullAt .white ρ

/-- The black hull `H•` (Section 2.2), from the reversed root dart. -/
def blackHull : DartMap D Unit :=
  match X.root with
  | none => DartMap.empty
  | some ρ => X.hullAt .black (X.edge ρ)

/-- The perimeter `#∂H°`. -/
def whitePerimeter : ℕ∞ :=
  match X.root with
  | none => 0
  | some ρ => X.hullPerimeterAt .white ρ

/-- The perimeter `#∂H•`. -/
def blackPerimeter : ℕ∞ :=
  match X.root with
  | none => 0
  | some ρ => X.hullPerimeterAt .black (X.edge ρ)

/-- `H° = h` for a finite triangulation with boundary `h` (or `†`): equality up to root-preserving
isomorphism, forgetting the colours. -/
def IsWhiteHull (h : ExposureBoundaryMap) : Prop := X.whiteHull.IsIsoTo (ballOf h)

/-- `H• = h`. -/
def IsBlackHull (h : ExposureBoundaryMap) : Prop := X.blackHull.IsIsoTo (ballOf h)

/-- The colour flip `∘ ↔ •`. -/
def flip : DartMap D Colour :=
  { X with deco := fun d => match X.deco d with | .white => .black | .black => .white }

/-- The hull with the colours of its vertices (used in the decomposition of Proposition 2.1). -/
def hullColouredAt (c : Colour) (t : D) : DartMap D Colour where
  darts := X.hullDarts c t
  edge := X.edge
  vertex := firstReturn X.vertex (X.hullDarts c t)
  deco := X.deco
  root := X.hullRoot c t

/-- The coloured white hull. -/
def whiteHullColoured : DartMap D Colour :=
  match X.root with
  | none => ⟨∅, id, id, X.deco, none⟩
  | some ρ => X.hullColouredAt .white ρ

/-- The coloured black hull. -/
def blackHullColoured : DartMap D Colour :=
  match X.root with
  | none => ⟨∅, id, id, X.deco, none⟩
  | some ρ => X.hullColouredAt .black (X.edge ρ)

/-- All the vertices of the boundary (the face on the right of the root, i.e. the face of
`edge ρ`) have colour `c`; no condition for `†`. -/
def BoundaryHasColour (c : Colour) : Prop :=
  ∀ ρ, X.root = some ρ → ∀ k : ℕ, X.deco (X.face^[k] (X.edge ρ)) = c

/-- The letter of the interface triangle of the white-to-black dart `d` (`d : u → v`): the colour
of the third vertex `w` of the face `d, φ d, φ² d` of `d` (`φ d : v → w`, so `w` is the origin of
`edge (φ d)`). -/
def interfaceLetter (d : D) : Colour := X.deco (X.edge (X.face d))

/-- One step of the interface walk: from the white-to-black dart `d : u → v`, cross the interface
triangle `(u, v, w)` of `d`; the next white-to-black dart is `w → v` (`edge (φ d)`) if `w` is white,
and `u → w` (`edge (φ² d)`) if `w` is black. -/
def interfaceNext (d : D) : D :=
  if X.interfaceLetter d = .white then X.edge (X.face d) else X.edge (X.face (X.face d))

/-- The necklace of a nicely percolated triangulation: the word of the letters of the interface
triangles met by the interface walk from the root dart until it comes back to the root dart. Empty
if there is no root or if the walk does not come back (infinite interface; convention). -/
def necklaceWord : List Colour :=
  match X.root with
  | none => []
  | some ρ => (List.range (Function.minimalPeriod X.interfaceNext ρ)).map
      fun k => X.interfaceLetter (X.interfaceNext^[k] ρ)

end DartMap

/-- The `(n, m)`-necklaces (Section 2.2), encoded by the word read along the interface from the root
edge: `n` white letters (triangles with an edge on the white boundary) and `m` black letters. -/
def necklaceWords (n m : ℕ) : Set (List Colour) :=
  {w | w.count Colour.white = n ∧ w.count Colour.black = m}

/-- The type of `(n, m)`-necklaces (it has `binom(n+m, n)` elements: `card_necklace`). -/
abbrev Necklace (n m : ℕ) : Type := ↥(necklaceWords n m)

/-! ### Finite coloured maps -/

namespace BallType

/-- The colouring of a finite coloured map is constant on vertices. -/
def IsVertexColouring : BallType Colour → Prop
  | ⟨none, _⟩ => True
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring

/-- The percolation of a finite coloured map is nice. -/
def IsNice : BallType Colour → Prop
  | ⟨none, _⟩ => False
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).IsNice

/-- `H° = h` in a finite coloured map. -/
def IsWhiteHull (h : ExposureBoundaryMap) : BallType Colour → Prop
  | ⟨none, _⟩ => False
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).IsWhiteHull h

/-- `#∂H°` in a finite coloured map. -/
def whitePerimeter : BallType Colour → ℕ∞
  | ⟨none, _⟩ => 0
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).whitePerimeter

/-- `#∂H•` in a finite coloured map. -/
def blackPerimeter : BallType Colour → ℕ∞
  | ⟨none, _⟩ => 0
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).blackPerimeter

/-- The coloured white hull of a finite coloured map. -/
def whiteHullColoured : BallType Colour → BallType Colour
  | ⟨none, _⟩ => default
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).whiteHullColoured.classify

/-- The coloured black hull of a finite coloured map. -/
def blackHullColoured : BallType Colour → BallType Colour
  | ⟨none, _⟩ => default
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).blackHullColoured.classify

/-- All boundary vertices of a finite coloured map have colour `c`. -/
def BoundaryHasColour (c : Colour) : BallType Colour → Prop
  | ⟨none, _⟩ => True
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).BoundaryHasColour c

/-- The necklace word of a finite coloured map. -/
def necklaceWord : BallType Colour → List Colour
  | ⟨none, _⟩ => []
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).necklaceWord

/-- Forget the colours. -/
def forget (b : BallType Colour) : BallType Unit := ballOf b.shape

end BallType

/-- The number of vertices of colour `c` of a raw map coloured by `κ` (each vertex counted at its
smallest dart). -/
def vertexCountOfColour {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → Colour) (c : Colour) :
    ℕ :=
  Nat.card {d : Fin (2 * m) // κ d = c ∧ ∀ k : ℕ, d ≤ (⇑R.rotation.vertex)^[k] d}

/-- The probability `a^{#white vertices} (1 − a)^{#black vertices}` of a vertex colouring of a finite
map under Bernoulli site percolation of parameter `a` (zero if the decoration is not constant on
vertices; `1` for `†`, whose vertex carries no colour in a ball type). -/
def colourWeight (a : ℝ) : BallType Colour → ℝ≥0∞
  | ⟨none, _⟩ => 1
  | ⟨some ⟨_, M⟩, κ⟩ => by
    classical
    exact if (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring then
      ENNReal.ofReal a ^ vertexCountOfColour (chosenRaw M) κ .white *
        ENNReal.ofReal (1 - a) ^ vertexCountOfColour (chosenRaw M) κ .black
    else 0

/-- Bernoulli site percolation of parameter `a` on a law `P` of finite rooted maps: colour each vertex
white with probability `a`, black with probability `1 − a`, independently. -/
def percolate (a : ℝ) (P : Measure ExposureBoundaryMap) : Measure (BallType Colour) :=
  Measure.sum fun b : BallType Colour => (P {b.shape} * colourWeight a b) • Measure.dirac b

/-! ### Coloured local maps -/

/-- `ν` is the law of the site percolation of parameter `a` on a random map of law `μ`: given the
map, its vertices are coloured independently, white with probability `a`. Equivalently, for every
radius `r`, conditionally on `[M]_r`, the colours of the (finitely many) vertices of `[M]_r` are
i.i.d.; this is stated on the cylinder events `{[M]_r = b}`, which determine the law. -/
def IsBernoulliPercolation (a : ℝ) (μ : Measure (LocalMap Unit)) (ν : Measure (LocalMap Colour)) :
    Prop :=
  ∀ (r : ℕ) (b : BallType Colour),
    ν {M | M.ball r = b} = μ {M | M.ball r = b.forget} * colourWeight a b

namespace LocalMap

variable (M : LocalMap Colour)

/-- The percolation is nice. -/
def IsNice : Prop := M.realize.IsNice

/-- The white hull `H°` as a local map (possibly infinite). -/
def whiteHull : LocalMap Unit := M.realize.whiteHull.toLocal

/-- The black hull `H•` as a local map (possibly infinite). -/
def blackHull : LocalMap Unit := M.realize.blackHull.toLocal

/-- `#∂H°` in `ℕ∞`. -/
def whitePerimeter : ℕ∞ := M.realize.whitePerimeter

/-- `#∂H•` in `ℕ∞`. -/
def blackPerimeter : ℕ∞ := M.realize.blackPerimeter

/-- `H° = h` for a finite triangulation with boundary `h` (or `†`). -/
def IsWhiteHull (h : ExposureBoundaryMap) : Prop := M.realize.IsWhiteHull h

/-- `H• = h`. -/
def IsBlackHull (h : ExposureBoundaryMap) : Prop := M.realize.IsBlackHull h

/-- `|H°| < ∞`. -/
def IsWhiteHullFinite : Prop := M.realize.whiteHull.darts.Finite

/-- `|H•| < ∞`. -/
def IsBlackHullFinite : Prop := M.realize.blackHull.darts.Finite

/-- The white hull `H°` with the colours of its vertices, as a (possibly infinite) local map. -/
def whiteHullColoured : LocalMap Colour := M.realize.whiteHullColoured.toLocal

/-- The black hull `H•` with the colours of its vertices, as a (possibly infinite) local map. -/
def blackHullColoured : LocalMap Colour := M.realize.blackHullColoured.toLocal

/-- The necklace word read along the interface through the root edge (empty if it is infinite). -/
def necklaceWord : List Colour := M.realize.necklaceWord

/-- Colour flip followed by root reversal (the involution of Proposition 4.1). -/
def flipReverse : LocalMap Colour := M.realize.flip.reverse.toLocal

end LocalMap

end PercolationLooptrees
