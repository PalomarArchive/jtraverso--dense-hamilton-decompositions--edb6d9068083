# Hamilton decompositions of dense regular graphs in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

**Theorem (Kühn–Osthus 2014, Theorem 1.2).** For every `ε > 0` there is `N` such that every
`D`-regular graph on `n ≥ N` vertices with `D ≥ (1/2 + ε) n` has a Hamilton decomposition:

- if `D` is even, it splits into `D/2` edge-disjoint Hamilton cycles;
- if `D` is odd, it splits into `(D−1)/2` Hamilton cycles and one perfect matching.

This is the Hamilton decomposition conjecture of Nash-Williams above `(1/2 + ε) n`.

The audited statement is `DenseHamDecomp.hamilton_decomposition_of_dense` in
[`DenseHamDecompChallenge.lean`](DenseHamDecompChallenge.lean), which imports only Mathlib. The
definitions `HasSpanningCycle` and `HamiltonDecomposition` are copied verbatim, under the same
names, from the registered entry PALOMAR-2026-11-22-000032.

## How the proof goes

* `DenseHamDecomp/Robust.lean`: a graph of minimum degree `(1/2 + ε) n` is a robust
  `(ν, τ)`-expander. Robustness is in the convention of the dependency. It holds whenever
  `ν ≤ τ`, `ν ≤ ε/2` and `ν(1 + 1/τ) ≤ ε/2`. The proof double counts `∑_v |N(v) ∩ S|`.
* `DenseHamDecomp/Main.lean`: the theorem.
  - **Even `D`:** apply `cms_theorem_5_5`, which says that even-regular robust expanders of linear
    degree have a Hamilton decomposition (Kühn–Osthus).
  - **Odd `D`:** first remove a perfect matching, which exists by Tutte's theorem when `n ≤ 2δ`.
    The remaining graph is `(D−1)`-regular and still a robust expander.

This is Phase 1 of a formalization of the Hamilton decomposition conjecture of Csaba, Kühn, Lo,
Osthus and Treglown (Memoirs AMS 244, 2016); see [`BLUEPRINT.md`](BLUEPRINT.md).

## Dependency

* [overfull-criteria](https://github.com/jtraverso/overfull-criteria) @ `ce7f10c`
  (PALOMAR-2026-11-22-000032, robust expanders) is pinned as a lake dependency; no code is copied
  from it.

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

The dependency is large: about 860 modules are compiled the first time. The only axioms are
`propext`, `Classical.choice` and `Quot.sound`.
