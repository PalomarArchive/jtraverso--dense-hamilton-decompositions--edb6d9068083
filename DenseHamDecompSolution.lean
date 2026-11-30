/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseHamDecomp.Main

/-!
# Proof of the statement in `DenseHamDecompChallenge.lean`

`DenseHamDecomp.hamilton_decomposition_of_dense` is proved in `DenseHamDecomp/Main.lean`, from

* `DenseHamDecomp/Robust.lean`: a graph of minimum degree `(1/2 + ε) n` is a robust expander;
* `OverfullWork.DirectedRobustExpansion.cms_theorem_5_5` (registered entry
  PALOMAR-2026-11-22-000032, jtraverso/overfull-criteria @ ce7f10c, lake dependency): every
  even-regular robust expander of linear degree has a Hamilton decomposition;
* `Plantholt.exists_isPerfectMatching_of_minDegree` (same dependency): a perfect matching when
  `n ≤ 2δ` and `n` is even.

The definitions `HasSpanningCycle` and `HamiltonDecomposition` are those of the dependency.
-/
