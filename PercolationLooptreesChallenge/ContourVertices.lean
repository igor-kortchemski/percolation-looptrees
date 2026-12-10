/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.StableLooptree

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

namespace BGW.PlaneTree

/-- Vertex addresses along the complete contour, including both endpoint visits. -/
def vertexContour : PlaneTree → List (List ℕ) :=
  fold fun cs => [] :: (cs.mapIdx fun i c => c.map (List.cons i) ++ [[]]).flatten

end BGW.PlaneTree
