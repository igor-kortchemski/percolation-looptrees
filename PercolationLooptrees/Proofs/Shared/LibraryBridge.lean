module

public import BGW.RandomMaps.ScoopBoltzmannTriangulation

/-!
# Public equations for the library's exposure carrier on the vertex map

`BGW.RandomMaps.ExposureBoundaryMap` is `Option (Σ m, BoundaryMap m)`; the library defines its
perimeter, exposed and total vertex counts and tree of components by pattern matching. These lemmas
state the values, including on the vertex map `none`. The bodies are exposed by `random-trees-lean`
1.1.0, so the lemmas hold by `rfl` without `import all`.
-/

public section

namespace PercolationLooptrees.Proofs.LibraryBridge

open BGW BGW.RandomMaps

@[simp] theorem perimeter_none : ExposureBoundaryMap.perimeter none = 0 := rfl
@[simp] theorem scoopTree_none : ExposureBoundaryMap.scoopTree none = PlaneTree.leaf := rfl
@[simp] theorem totalVertexCount_none : ExposureBoundaryMap.totalVertexCount none = 1 := rfl
theorem perimeter_some (M : Σ m, BoundaryMap m) :
    ExposureBoundaryMap.perimeter (some M) = M.2.perimeter := rfl
theorem scoopTree_some (M : Σ m, BoundaryMap m) :
    ExposureBoundaryMap.scoopTree (some M) = M.2.scoopSplit.1.1 := rfl
theorem totalVertexCount_some (M : Σ m, BoundaryMap m) :
    ExposureBoundaryMap.totalVertexCount (some M) =
      M.2.innerVertexCount + ExposureBoundaryMap.exposedVertexCount (some M) := rfl
theorem exposedVertexCount_eq (M : ExposureBoundaryMap) :
    ExposureBoundaryMap.exposedVertexCount M = Nat.card (BGW.Looptrees.WhiteVertex M.scoopTree) :=
  rfl

end PercolationLooptrees.Proofs.LibraryBridge
