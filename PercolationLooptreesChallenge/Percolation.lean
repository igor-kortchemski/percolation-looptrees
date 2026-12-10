/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.ScoopLawAuxCore
public import PercolationLooptreesChallenge.ScoopBoltzmannTriangulation
public import PercolationLooptreesChallenge.GaussianLimit

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

universe u

-- These spellings preserve the formalization's instance paths, without changing values.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
local infix:50 " <ᵣ " => @LT.lt ℝ (@Preorder.toLT ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder))
local notation "zeroRField" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero)
local notation "zeroRSemiring" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  (@MulZeroClass.toZero ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "invRField" => @Inv.inv ℝ Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv
local notation "mulRSemiring" => @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@MulZeroClass.toMul ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "coeNNSemiring" => @Subtype.val ℝ (fun x => @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder)) zeroRSemiring x)

/-- A triangulation with (general) boundary, i.e. an element of `𝕋^B` (the vertex map `none` is not one).
(Project definition, placed here so that its `match` auxiliary is its own, as in the formalization.) -/
def PercolationLooptrees.IsTriangulationWithBoundary : BGW.RandomMaps.ExposureBoundaryMap → Prop
  | none => False
  | some T => T.2.IsTriangulation

/-! ## The formalization: local maps (`PercolationLooptrees.Defs.LocalMaps`) -/

noncomputable section
open BGW BGW.RandomMaps MeasureTheory

namespace PercolationLooptrees

/-- The dart-level data of a rooted map on the dart type `D`. -/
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

/-- The first-return map of `f` to the set `S`. -/
def firstReturn {D : Type} (f : D → D) (S : Set D) (d : D) : D := by
  classical
  exact if h : ∃ k : ℕ, f^[k + 1] d ∈ S then f^[Nat.find h + 1] d else d

namespace DartMap

variable {D α : Type} (X : DartMap D α)

/-- The face permutation `φ = σ ∘ α`. -/
def face (d : D) : D := X.vertex (X.edge d)

/-- `d'` is a dart at the origin of `d`. -/
def SameVertex (d d' : D) : Prop := ∃ k : ℕ, X.vertex^[k] d = d'

/-- `reach n`: the darts whose origin is at graph distance `≤ n` from the root vertex. -/
def reach : ℕ → Set D
  | 0 => {d | d ∈ X.darts ∧ ∃ ρ, X.root = some ρ ∧ X.SameVertex ρ d}
  | n + 1 => reach n ∪ {d | d ∈ X.darts ∧ ∃ d' ∈ reach n, X.SameVertex (X.edge d') d}

/-- The darts of Curien's ball `[M]_r`. -/
def ballDarts (r : ℕ) : Set D :=
  {d | d ∈ X.darts ∧ ∃ n < r, d ∈ X.reach n ∨ X.edge d ∈ X.reach n}

/-- The dart map induced on the set of darts `S`. -/
def restrict (S : Set D) (root : Option D) : DartMap D α where
  darts := S
  edge := X.edge
  vertex := firstReturn X.vertex S
  deco := X.deco
  root := root

/-- Curien's ball `[M]_r` as a dart map. -/
def ball (r : ℕ) : DartMap D α :=
  X.restrict (X.ballDarts r) (if r = 0 then none else X.root)

/-- **Genuine rooted maps.** -/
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

/-- `X` is isomorphic to the library's raw map `R` decorated by `κ`. -/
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

/-- The chosen representative of a rooted map. -/
def chosenRaw {m : ℕ} (M : BoundaryMap m) : RawBoundaryMap m :=
  Function.surjInv (f := BoundaryMap.ofRaw) BoundaryMap.ofRaw_surjective M

-- `bootstrap.genMatcherCode false` only gives `Decoration` its own `match` auxiliary, as in the formalization.
set_option bootstrap.genMatcherCode false in
/-- Decorations of a finite rooted map: a value on each dart of the chosen representative. -/
def Decoration (α : Type) : ExposureBoundaryMap → Type
  | none => Unit
  | some M => Fin (2 * M.1) → α

/-- A finite rooted map up to root-preserving isomorphism with a decoration of the darts of its chosen
representative. -/
structure BallType (α : Type) where
  /-- The underlying rooted map. -/
  shape : ExposureBoundaryMap
  /-- The decoration of the darts of `chosenRaw` of the shape. -/
  deco : Decoration α shape

instance (α : Type) : Inhabited (BallType α) := ⟨⟨none, ()⟩⟩

/-- Ball types are discrete. -/
instance (α : Type) : MeasurableSpace (BallType α) := ⊤

-- `bootstrap.genMatcherCode false` only makes `unitDecoration` share `Decoration`'s `match` auxiliary, as in the
-- formalization.
set_option bootstrap.genMatcherCode false in
/-- The trivial decoration. -/
def unitDecoration : (T : ExposureBoundaryMap) → Decoration Unit T
  | none => ()
  | some _ => fun _ => ()

/-- A finite rooted map (or `†`) as an undecorated ball type. -/
def ballOf (T : ExposureBoundaryMap) : BallType Unit := ⟨T, unitDecoration T⟩

namespace DartMap

variable {D α : Type} (X : DartMap D α)

/-- `X` is isomorphic to the decorated finite rooted map `b`. -/
def IsIsoTo : BallType α → Prop
  | ⟨none, _⟩ => X.root = none ∧ X.darts = ∅
  | ⟨some ⟨_, M⟩, κ⟩ => X.IsIsoToRaw (chosenRaw M) κ

/-- The isomorphism class of a finite dart map. -/
def classify : BallType α := by
  classical
  exact if h : ∃ b, X.IsIsoTo b then h.choose else default

end DartMap

/-- Curien's truncation `[·]_r` on finite decorated rooted maps. -/
def BallType.truncate {α : Type} (r : ℕ) : BallType α → BallType α
  | ⟨none, _⟩ => default
  | ⟨some ⟨_, M⟩, κ⟩ => ((DartMap.ofRawMap (chosenRaw M) κ).ball r).classify

/-- A (possibly infinite) decorated rooted map in the local topology: a sequence of compatible balls. -/
structure LocalMap (α : Type) where
  /-- The ball of radius `r`. -/
  ball : ℕ → BallType α
  /-- Compatibility of the balls. -/
  coherent : ∀ r, (ball (r + 1)).truncate r = ball r

/-- The σ-algebra of the local space: the product σ-algebra of the discrete ball types. -/
instance (α : Type) : MeasurableSpace (LocalMap α) :=
  MeasurableSpace.comap LocalMap.ball inferInstance

namespace DartMap

variable {D α : Type} (X : DartMap D α)

/-- `X` realizes the local map `M`: a genuine rooted map whose balls are those of `M`. -/
def IsRealization (M : LocalMap α) : Prop :=
  X.IsWellFormed ∧ ∀ r, (X.ball r).IsIsoTo (M.ball r)

end DartMap

theorem LocalMap.realize._proof_1 : ∀ {α : Type} [Inhabited α], Nonempty (DartMap ℕ α) := by sorry
/-- A realization of the local map `M` on the darts `ℕ`, chosen by `Classical.epsilon`. -/
def LocalMap.realize {α : Type} [Inhabited α] (M : LocalMap α) : DartMap ℕ α :=
  @Classical.epsilon (DartMap ℕ α) LocalMap.realize._proof_1 fun X : DartMap ℕ α => X.IsRealization M

end PercolationLooptrees

/-! ## The formalization: site percolation and hulls (`PercolationLooptrees.Defs.Percolation`) -/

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

/-- One step inside the `c`-coloured cluster. -/
def monoStep (c : Colour) (d d' : D) : Prop :=
  d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.vertex d = d' ∨ X.vertex d' = d ∨ (X.edge d = d' ∧ X.deco d = c ∧ X.deco d' = c))

/-- The origin of `d` is in the `c`-cluster of the origin of `t`. -/
def InCluster (c : Colour) (t d : D) : Prop := Relation.ReflTransGen (X.monoStep c) t d

/-- The edge of `d` belongs to the cluster. -/
def IsClusterDart (c : Colour) (t d : D) : Prop := X.InCluster c t d ∧ X.InCluster c t (X.edge d)

/-- One step in the complement of the cluster. -/
def exteriorStep (c : Colour) (t : D) (d d' : D) : Prop :=
  d ∈ X.darts ∧ d' ∈ X.darts ∧
    (X.face d = d' ∨ X.face d' = d ∨ (X.edge d = d' ∧ ¬ X.IsClusterDart c t d))

/-- The face of `d` lies in the exterior component. -/
def IsExterior (c : Colour) (t d : D) : Prop := Relation.ReflTransGen (X.exteriorStep c t) t d

/-- The darts of the hull. -/
def hullDarts (c : Colour) (t : D) : Set D :=
  {d | d ∈ X.darts ∧ (X.IsClusterDart c t d ∨ ¬ X.IsExterior c t d)}

/-- The root of the hull. -/
def hullRoot (c : Colour) (t : D) : Option D := by
  classical
  exact
    let j := Nat.findGreatest (fun j => X.vertex^[j] t ∈ X.hullDarts c t)
      (Function.minimalPeriod X.vertex t - 1)
    if X.vertex^[j] t ∈ X.hullDarts c t then some (X.vertex^[j] t) else none

/-- The hull of the `c`-cluster of the origin of `t`. -/
def hullAt (c : Colour) (t : D) : DartMap D Unit where
  darts := X.hullDarts c t
  edge := X.edge
  vertex := firstReturn X.vertex (X.hullDarts c t)
  deco := fun _ => ()
  root := X.hullRoot c t

/-- The perimeter of the hull. -/
def hullPerimeterAt (c : Colour) (t : D) : ℕ∞ :=
  {d | d ∈ X.hullDarts c t ∧ X.IsExterior c t d}.encard

/-- The white hull `H°`. -/
def whiteHull : DartMap D Unit :=
  match X.root with
  | none => DartMap.empty
  | some ρ => X.hullAt .white ρ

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

/-- `H° = h`. -/
def IsWhiteHull (h : ExposureBoundaryMap) : Prop := X.whiteHull.IsIsoTo (ballOf h)

end DartMap

namespace BallType

/-- The colouring of a finite coloured map is constant on vertices. -/
def IsVertexColouring : BallType Colour → Prop
  | ⟨none, _⟩ => True
  | ⟨some ⟨_, M⟩, κ⟩ => (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring

/-- Forget the colours. -/
def forget (b : BallType Colour) : BallType Unit := ballOf b.shape

end BallType

/-- The number of vertices of colour `c` of a raw map coloured by `κ`. -/
def vertexCountOfColour {m : ℕ} (R : RawBoundaryMap m) (κ : Fin (2 * m) → Colour) (c : Colour) :
    ℕ :=
  Nat.card {d : Fin (2 * m) // κ d = c ∧ ∀ k : ℕ, d ≤ (⇑R.rotation.vertex)^[k] d}

/-- The probability `a^{#white vertices} (1 − a)^{#black vertices}` of a vertex colouring. -/
def colourWeight (a : ℝ) : BallType Colour → ℝ≥0∞
  | ⟨none, _⟩ => 1
  | ⟨some ⟨_, M⟩, κ⟩ => by
    classical
    exact if (DartMap.ofRawMap (chosenRaw M) κ).IsVertexColouring then
      ENNReal.ofReal a ^ vertexCountOfColour (chosenRaw M) κ .white *
        ENNReal.ofReal (1 - a) ^ vertexCountOfColour (chosenRaw M) κ .black
    else 0

/-- `ν` is the law of the site percolation of parameter `a` on a random map of law `μ`. -/
def IsBernoulliPercolation (a : ℝ) (μ : Measure (LocalMap Unit)) (ν : Measure (LocalMap Colour)) :
    Prop :=
  ∀ (r : ℕ) (b : BallType Colour),
    ν {M | M.ball r = b} = μ {M | M.ball r = b.forget} * colourWeight a b

namespace LocalMap

variable (M : LocalMap Colour)

/-- The percolation is nice. -/
def IsNice : Prop := M.realize.IsNice

/-- `#∂H°` in `ℕ∞`. -/
def whitePerimeter : ℕ∞ := M.realize.whitePerimeter

/-- `#∂H•` in `ℕ∞`. -/
def blackPerimeter : ℕ∞ := M.realize.blackPerimeter

/-- `H° = h` for a finite triangulation with boundary `h` (or `†`). -/
def IsWhiteHull (h : ExposureBoundaryMap) : Prop := M.realize.IsWhiteHull h

/-- `|H°| < ∞`. -/
def IsWhiteHullFinite : Prop := M.realize.whiteHull.darts.Finite

end LocalMap

end PercolationLooptrees

/-! ## The formalization: Boltzmann triangulations with exposure (`PercolationLooptrees.Defs.Exposure`) -/

open BGW.Looptrees

namespace PercolationLooptrees

theorem rc._proof_1 : ((431 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The critical radius `r_c = 1/√432`. -/
def rc : ℝ := 1 / Real.sqrt litR[432, PercolationLooptrees.rc._proof_1]

theorem gammaC._proof_1 : ((2 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `γ = √3 − 1`. -/
def gammaC : ℝ := Real.sqrt litR[3, PercolationLooptrees.gammaC._proof_1] - 1

theorem xi._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `ξ = γ/(γ + 2a)`. -/
def xi (a : ℝ) : ℝ := gammaC / (gammaC + litR[2, PercolationLooptrees.xi._proof_1] * a)

/-- `w_{n,p}`: the number of rooted triangulations with simple boundary of perimeter `p` and `n` inner vertices. -/
def w (n p : ℕ) : ℕ := Nat.card (SimpleBoundaryTriangulation n p)

theorem q._proof_1 : ((11 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `q_k = 12^{-k} Σ_n w_{n,k} r_c^n`. -/
def q (k : ℕ) : ℝ := (litR[12, PercolationLooptrees.q._proof_1])⁻¹ ^ k * ∑' n : ℕ, (w n k : ℝ) * rc ^ n

theorem Cp._proof_1 : ((3 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- `C_p = 3^{p−2} p (2p)! / (4 √(2π) (p!)²)`. -/
def Cp (p : ℕ) : ℝ :=
  litR[3, PercolationLooptrees.gammaC._proof_1] ^ ((p : ℤ) - 2) * p * (2 * p).factorial /
    (litR[4, PercolationLooptrees.Cp._proof_1] * Real.sqrt (litR[2, PercolationLooptrees.xi._proof_1] * Real.pi) *
      (p.factorial : ℝ) ^ 2)

/-- The weight `Q_a(T) = r_c^{#V(T)} 12^{−#∂T} a^{#𝓔(T)}` of Definition 3.1 (zero off triangulations). -/
def exposureWeight (a : ℝ) (T : ExposureBoundaryMap) : ℝ≥0∞ := by
  classical
  exact if IsTriangulationWithBoundary T then
    ENNReal.ofReal (rc ^ T.totalVertexCount * (litR[12, PercolationLooptrees.q._proof_1])⁻¹ ^ T.perimeter *
      a ^ T.exposedVertexCount)
  else 0

theorem Q._proof_1 : @IsScalarTower ENNReal ENNReal ENNReal (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
  (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal ENNReal.instCommSemiring))
  (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal (@instDistribOfSemiring ENNReal
  (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) (@Algebra.toSMul ENNReal ENNReal
  ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal
  ENNReal.instCommSemiring)) := by sorry
/-- **Definition 3.1.** The critical Boltzmann measure with exposure `a`, `Q_a`, on triangulations with boundary. -/
def Q (a : ℝ) : Measure ExposureBoundaryMap :=
  Measure.sum fun T => smulMeasure[PercolationLooptrees.Q._proof_1] (exposureWeight a T) (Measure.dirac T)

/-- The two-type Galton–Watson weight `GW_{μ∘,μ•}(t)`. -/
def twoTypeGW (μw μb : ℕ → ℝ) (t : PlaneTree) : ℝ :=
  (∏ᶠ u : BlackVertex t, μb (childCount t u.1.1)) * ∏ᶠ u : WhiteVertex t, μw (childCount t u.1.1)

/-- The normalizing constant `Z_• = Σ_{j ≥ 0} q_{j+1}`. -/
def Zbullet : ℝ := ∑' j : ℕ, q (j + 1)

/-- `μ^•(j) = q_{j+1}/Z_•`. -/
def muBlack (j : ℕ) : ℝ := q (j + 1) / Zbullet

/-- `μ^∘_a(j) = (1 − ξ) ξ^j`. -/
def muWhite (a : ℝ) (j : ℕ) : ℝ := (1 - xi a) * xi a ^ j

/-- `φ(k) = C_{k+1}/(12^{k+1} q_{k+1})`. -/
def phi (k : ℕ) : ℝ := Cp (k + 1) / (litR[12, PercolationLooptrees.q._proof_1] ^ (k + 1) * q (k + 1))

/-- `K_a(p) = (r_c(γ + 2a)/2)^{p+1} GW_{μ∘_a,μ•}[Σ_{u ∈ •(τ)} φ(k_u) 1_{|τ| = p+1}]` (Proposition 3.4). -/
def Ka (a : ℝ) (p : ℕ) : ℝ :=
  (rc * (gammaC + litR[2, PercolationLooptrees.xi._proof_1] * a) / litR[2, PercolationLooptrees.xi._proof_1]) ^ (p + 1) *
    ∑' t : {t : PlaneTree // t.size = p + 1},
      twoTypeGW (muWhite a) muBlack t.1 * ∑ᶠ u : BlackVertex t.1, phi (childCount t.1 u.1.1)

-- `bootstrap.genMatcherCode false` only gives `nuJS` its own `match` auxiliary, as in the formalization.
set_option bootstrap.genMatcherCode false in
/-- The offspring law `ν` of Proposition 3.6: `ν_0 = 1 − λ`, `ν_k = λ μ_{k−1}` (`k ≥ 1`). -/
def nuJS (lam : ℝ) (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - lam
  | k + 1 => lam * μ k

end PercolationLooptrees

/-! ## The formalization: the UIPT (`PercolationLooptrees.Defs.UIPT`) -/

open Filter Topology

namespace PercolationLooptrees

/-- A rooted triangulation of the sphere (type I). -/
def IsSphereTriangulation (T : ExposureBoundaryMap) : Prop :=
  IsTriangulationWithBoundary T ∧ T.perimeter = 3

/-- `𝕋_N`: the rooted triangulations of the sphere with `N` vertices. -/
def sphereTriangulations (N : ℕ) : Set ExposureBoundaryMap :=
  {T | IsSphereTriangulation T ∧ T.totalVertexCount = N}

/-- `T_N`: the uniform law on `𝕋_N`. -/
def uniformTriangulation (N : ℕ) : Measure ExposureBoundaryMap :=
  ProbabilityTheory.uniformOn (sphereTriangulations N)

/-- **The UIPT** (Section 1, `eq:charT`): for every `r`, `[T_N]_r → [T_∞]_r` in distribution as `N → ∞`. -/
def IsUIPT (μ : Measure (LocalMap Unit)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (r : ℕ) (b : BallType Unit),
      Tendsto (fun N : ℕ => uniformTriangulation N {T | (ballOf T).truncate r = b}) atTop
        (𝓝 (μ {M | M.ball r = b}))

end PercolationLooptrees

/-! ## The formalization: scaling limits of the hull boundary (`PercolationLooptrees.Defs.ScalingLimits`) -/

open GromovHausdorff
open scoped BoundedContinuousFunction

namespace PercolationLooptrees

/-- The Borel σ-algebra of the Gromov–Hausdorff space. -/
instance ghSpaceMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

theorem ghScale._proof_1 : ∀ (c : ℝ) (X : GHSpace) (h : (0 : ℝ) < c),
    CompactSpace (BGW.MetricMeasure.ScaledMetric (⟨c, h⟩ : Set.Ioi (0 : ℝ)) X.Rep) := by sorry
theorem ghScale._proof_2 : ∀ (c : ℝ) (X : GHSpace) (h : (0 : ℝ) < c),
    Nonempty (BGW.MetricMeasure.ScaledMetric (⟨c, h⟩ : Set.Ioi (0 : ℝ)) X.Rep) := by sorry
theorem ghScale._proof_3 : @CompactSpace PUnit.{1} (@UniformSpace.toTopologicalSpace PUnit.{1}
    (@PseudoMetricSpace.toUniformSpace PUnit.{1} (@MetricSpace.toPseudoMetricSpace PUnit.{1} instMetricSpacePUnit))) := by
  sorry
/-- Scaling of a GH class: `c · X` for `c > 0`; the one-point class for `c ≤ 0`. -/
def ghScale (c : ℝ) (X : GHSpace) : GHSpace :=
  if h : 0 < c then
    @toGHSpace (BGW.MetricMeasure.ScaledMetric ⟨c, h⟩ X.Rep) _ (ghScale._proof_1 c X h) (ghScale._proof_2 c X h)
  else @toGHSpace PUnit.{1} _ ghScale._proof_3 _

/-- Convergence in distribution (weak convergence): the integrals of every bounded continuous function converge. -/
def ConvergesInDistribution {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : ℕ → Measure X) (L : Measure X) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂P n) atTop (𝓝 (∫ x, f x ∂L))

theorem whiteHullLawGivenPerimeter._proof_1 : @IsScalarTower ENNReal ENNReal ENNReal (@Algebra.toSMul ENNReal ENNReal
  ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal
  ENNReal.instCommSemiring)) (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal (@instDistribOfSemiring ENNReal
  (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) (@Algebra.toSMul ENNReal ENNReal
  ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal
  ENNReal.instCommSemiring)) := by sorry
/-- The law of `H°_a(n)`: the white hull of the percolated UIPT of law `ν`, conditioned on the event that the
percolation is nice, `#∂H° = n` and `|H°| < ∞`, as a law on finite hulls. -/
def whiteHullLawGivenPerimeter (ν : Measure (LocalMap Colour)) (n : ℕ) :
    Measure ExposureBoundaryMap :=
  Measure.sum fun h : ExposureBoundaryMap =>
    smulMeasure[PercolationLooptrees.whiteHullLawGivenPerimeter._proof_1]
      (ProbabilityTheory.cond ν {M | M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧ M.IsWhiteHullFinite}
        {M | M.IsWhiteHull h}) (Measure.dirac h)

/-- The law of `s · ∂H` (as a GH class) for a random finite hull `H` of law `P`. -/
def scaledBoundaryLaw (P : Measure ExposureBoundaryMap) (s : ℝ) : Measure GHSpace :=
  P.map fun T => ghScale s (scoopGH T)

/-- `ν_a` (Section 3.2, *Application*). -/
def nuA (a : ℝ) : ℕ → ℝ := nuJS (xi a) muBlack

/-- The generating function `F_a(z) = Σ_k ν_a(k) z^k`. -/
def genFunA (a z : ℝ) : ℝ := ∑' k : ℕ, nuA a k * z ^ k

/-- `λ_a` (eq. `def:lambdaa`), chosen by `Classical.epsilon`. -/
def tiltParam (a : ℝ) : ℝ :=
  Classical.epsilon fun l : ℝ =>
    0 < l ∧ l < 1 ∧ ∑' k : ℕ, (k : ℝ) * nuA a k * l ^ k = genFunA a l

/-- The critical tilted offspring law `ν̃_a(k) = ν_a(k) λ_a^k / F_a(λ_a)`. -/
def nuTilde (a : ℝ) (k : ℕ) : ℝ := nuA a k * tiltParam a ^ k / genFunA a (tiltParam a)

/-- The mean of `ν̃_a`. -/
def nuTildeMean (a : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * nuTilde a k

/-- `σ̃_a²`: the variance of `ν̃_a`. -/
def sigmaTildeSq (a : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) - nuTildeMean a) ^ 2 * nuTilde a k

/-- `ν̃_a(2ℤ₊) = ν̃_a(0) + ν̃_a(2) + ν̃_a(4) + ⋯`. -/
def nuTildeEven (a : ℝ) : ℝ := ∑' k : ℕ, if k % 2 = 0 then nuTilde a k else 0

theorem Ca._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem Ca._proof_2 : ((2 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem Ca._proof_3 : ((3 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The constant `C_a` of Theorem 1.2 (eq. `eq:Ca`); the value `0` at `a = 1/2` is a convention. -/
def Ca (a : ℝ) : ℝ :=
  if 1 / litR[2, PercolationLooptrees.Ca._proof_1] < a then
    (litR[2, PercolationLooptrees.Ca._proof_1] * a - 1) /
      (Real.sqrt litR[3, PercolationLooptrees.Ca._proof_2] - 1 + litR[2, PercolationLooptrees.Ca._proof_1] * a)
  else if a < 1 / litR[2, PercolationLooptrees.Ca._proof_1] then
    litR[2, PercolationLooptrees.Ca._proof_1] / Real.sqrt (sigmaTildeSq a) *
      (1 / litR[4, PercolationLooptrees.Ca._proof_3] * (sigmaTildeSq a + nuTildeEven a))
  else 0

end PercolationLooptrees

end

/-! ## The statements -/

noncomputable section
open BGW BGW.RandomMaps MeasureTheory Filter Topology Asymptotics GromovHausdorff
open scoped ENNReal BGW.RandomMaps.ExposureDiscrete

namespace PercolationLooptrees

/-- Existence of the UIPT (type I) as the local limit of uniform triangulations (`eq:charT`). -/
theorem exists_uipt : ∃ μ : Measure (LocalMap Unit), IsUIPT μ := by
  sorry -- statement

/-- Uniqueness of the UIPT: the ball laws determine the law on the local space. -/
theorem IsUIPT.unique {μ μ' : Measure (LocalMap Unit)} (hμ : IsUIPT μ) (hμ' : IsUIPT μ') :
    μ = μ' := by
  sorry -- statement

/-- Existence of the Bernoulli site percolation of a random map. -/
theorem exists_isBernoulliPercolation {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (μ : Measure (LocalMap Unit)) [IsProbabilityMeasure μ] :
    ∃ ν : Measure (LocalMap Colour), IsProbabilityMeasure ν ∧ IsBernoulliPercolation a μ ν := by
  sorry -- statement

/-- **Proposition 4.2** (conditioned law, corrected normalisation). For `h ∈ 𝕋^B` and `m ≥ 1`, conditionally on nice,
`P_a(H° = h, #∂H• = m | nice) = 72 √(6π) / ((√3/2) a (1 − a)) · 12^n Q_a(h) binom(n+m, n) 12^m K_{1−a}(m)`. -/
theorem proposition_4_2_conditioned {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) (h : ExposureBoundaryMap)
    (hh : IsTriangulationWithBoundary h) (m : ℕ) (hm : 1 ≤ m) :
    ProbabilityTheory.cond ν {M | M.IsNice}
        {M | M.IsWhiteHull h ∧ M.blackPerimeter = (m : ℕ∞)} =
      ENNReal.ofReal (72 * Real.sqrt (6 * Real.pi) / (Real.sqrt 3 / 2 * a * (1 - a)) *
          12 ^ h.perimeter * ((h.perimeter + m).choose h.perimeter : ℝ) * 12 ^ m *
          Ka (1 - a) m) * Q a {h} := by
  sorry -- statement

/-- **Theorem 1.1** (corrected constant). For `a = 1/2`, conditionally on nice,
`P(#∂H° = n) ∼ 4 · 3^{1/6} / Γ(−2/3)² · n^{−4/3}`. -/
theorem theorem_1_1 {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation (1 / 2) μ ν) :
    IsEquivalent atTop
      (fun n : ℕ => (ProbabilityTheory.cond ν {M | M.IsNice} {M | M.whitePerimeter = n}).toReal)
      (fun n : ℕ => 4 * (3 : ℝ) ^ (1 / 6 : ℝ) / Real.Gamma (-2 / 3) ^ 2 * (n : ℝ) ^ (-4 / 3 : ℝ)) := by
  sorry -- statement

/-- **Theorem 1.2 (i)**, `1/2 < a < 1`: `n^{−1} · ∂H°_a(n) → C_a · 𝒞_1` in distribution for the Gromov–Hausdorff
topology. -/
theorem theorem_1_2_supercritical {a : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    0 < Ca a ∧
      ConvergesInDistribution
        (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ)⁻¹))
        (Measure.dirac (BGW.Looptrees.circleGH (Ca a))) := by
  sorry -- statement

/-- **Theorem 1.2 (ii)** (corrected constant), `a = 1/2`:
`n^{−2/3} · ∂H°_{1/2}(n) → 3^{−1/3} · 𝓛_{3/2}` in distribution for the Gromov–Hausdorff topology. -/
theorem theorem_1_2_critical {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)}
    (hμ : IsUIPT μ) (hν : IsBernoulliPercolation (1 / 2) μ ν) :
    ConvergesInDistribution
      (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ) ^ (-(2 / 3 : ℝ))))
      ((BGW.Looptrees.looptreeLaw (3 / 2) : Measure GHSpace).map
        (ghScale ((3 : ℝ) ^ (-(1 / 3 : ℝ))))) := by
  sorry -- statement

/-- **Theorem 1.2 (iii)**, `0 < a < 1/2`: `n^{−1/2} · ∂H°_a(n) → C_a · 𝒯_𝐞` in distribution for the
Gromov–Hausdorff topology. -/
theorem theorem_1_2_subcritical {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    {μ : Measure (LocalMap Unit)} {ν : Measure (LocalMap Colour)} (hμ : IsUIPT μ)
    (hν : IsBernoulliPercolation a μ ν) :
    ∃ hC : 0 < Ca a,
      ConvergesInDistribution
        (fun n : ℕ => scaledBoundaryLaw (whiteHullLawGivenPerimeter ν n) ((n : ℝ) ^ (-(1 / 2 : ℝ))))
        (BGW.Combinatorics.Dissection.scaledCrtGHLaw (Ca a) hC : Measure GHSpace) := by
  sorry -- statement

/-- **Theorem 1.3** (near-critical scaling constants):
`C_a ∼ (2/√3)(a − 1/2)` as `a ↓ 1/2`, and `C_a ∼ (3^{3/4}/8)(1/2 − a)^{−1/2}` as `a ↑ 1/2`. -/
theorem theorem_1_3 :
    IsEquivalent (𝓝[>] (1 / 2 : ℝ)) Ca (fun a => 2 / Real.sqrt 3 * (a - 1 / 2)) ∧
      IsEquivalent (𝓝[<] (1 / 2 : ℝ)) Ca
        (fun a => (3 : ℝ) ^ (3 / 4 : ℝ) / 8 * (1 / 2 - a) ^ (-(1 / 2 : ℝ))) := by
  sorry -- statement

end PercolationLooptrees

end
