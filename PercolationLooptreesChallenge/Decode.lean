/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.Distance

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
set_option warn.sorry false

@[expose] public section

abbrev BGW.PlaneForest : Type := List BGW.PlaneTree

namespace BGW.PlaneForest

/-- Reconstruct an ordered forest from its depth-first outdegrees. -/
def ofDegrees? : List ℕ → Option PlaneForest
  | [] => some []
  | d :: ds => (ofDegrees? ds).bind fun ts =>
      if d ≤ ts.length then some (PlaneTree.node (ts.take d) :: ts.drop d) else none

end BGW.PlaneForest

namespace BGW.PlaneTree

/-- Reconstruct a single tree, rejecting failed parses and nonsingleton forests. -/
def ofDegrees? (ds : List ℕ) : Option PlaneTree :=
  match PlaneForest.ofDegrees? ds with
  | some [t] => some t
  | _ => none

end BGW.PlaneTree
