/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Hamilton decompositions of dense regular graphs

`DenseHamDecomp.hamilton_decomposition_of_dense` (Kühn–Osthus, *Hamilton decompositions of
regular expanders: applications*, J. Combin. Theory Ser. B 104 (2014), Theorem 1.2: the Hamilton
decomposition conjecture of Nash-Williams for `D ≥ (1/2 + ε) n`). For every `ε > 0` there is `N`
such that every `D`-regular graph `G` on `n ≥ N` vertices with `D ≥ (1/2 + ε) n`

* decomposes into `D / 2` edge-disjoint Hamilton cycles if `D` is even;
* has a perfect matching `M` such that `G - M` decomposes into `(D - 1) / 2` Hamilton cycles if
  `D` is odd.

A Hamilton decomposition (`OverfullWork.DirectedRobustExpansion.HamiltonDecomposition G k`) is a
family of `k` spanning subgraphs of `G`, each 2-regular and containing a spanning cycle, such that
every edge of `G` lies in exactly one of them. The definitions `HasSpanningCycle` and
`HamiltonDecomposition` are copied verbatim, under the same names, from the registered entry
PALOMAR-2026-11-22-000032 (jtraverso/overfull-criteria @ ce7f10c).
-/

@[expose] public section

namespace OverfullWork.DirectedRobustExpansion
open Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- A cyclic ordering visiting every vertex once and following the given adjacency. -/
def HasSpanningCycle (Adj : V → V → Prop) : Prop :=
  ∃ T : List V, ∃ x : V, T.Nodup ∧ (∀ v, v ∈ T) ∧ T.head? = some x ∧
    (T ++ [x]).IsChain Adj

structure HamiltonDecomposition (G : SimpleGraph V) (k : ℕ) : Type u where
  factor : Fin k → SimpleGraph V
  factor_le : ∀ i, factor i ≤ G
  partition : ∀ v w, G.Adj v w → ∃! i, (factor i).Adj v w
  degrees : ∀ i v, (factor i).degree v = 2
  spanning : ∀ i, HasSpanningCycle (factor i).Adj

end OverfullWork.DirectedRobustExpansion

namespace DenseHamDecomp

open OverfullWork.DirectedRobustExpansion Finset

universe u

/-- **Hamilton decompositions of dense regular graphs** (Kühn–Osthus 2014, Theorem 1.2). -/
theorem hamilton_decomposition_of_dense (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ), N ≤ Fintype.card V → (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ D →
      G.IsRegularOfDegree D →
      (Even D → Nonempty (HamiltonDecomposition G (D / 2))) ∧
      (Odd D → ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        Nonempty (HamiltonDecomposition (G \ M.spanningCoe) (D / 2))) := by
  sorry

end DenseHamDecomp
