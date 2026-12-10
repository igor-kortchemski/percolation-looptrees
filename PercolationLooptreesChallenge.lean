/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PercolationLooptreesChallenge.Percolation

/-!
# Percolation on random triangulations and stable looptrees

Comparator entry point for the nine statements selected in `comparator.json`.
The imported modules restate the map, looptree, and Brownian CRT definitions
reached by those statements. Named construction holes supply the proof terms
used in the definitions. The Skorokhod metric is the single definition hole
and is pinned by `BGW.Skorokhod.dist_eq_j1Dist`.
-/
