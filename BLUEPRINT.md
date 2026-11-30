# CKLOT: the Hamilton decomposition conjecture (plan)

Source: B. Csaba, D. Kühn, A. Lo, D. Osthus, A. Treglown, *Proof of the 1-factorization and
Hamilton decomposition conjectures*, Memoirs AMS 244 (2016), no. 1154; arXiv:1401.4159
(`papers/cklot_1401.4159.pdf`, text in `papers/cklot.txt`).

**Target (Theorem 1.1.3).** There is `n₀` such that for `n ≥ n₀` every `D`-regular graph on `n`
vertices with `D ≥ ⌊n/2⌋` decomposes into Hamilton cycles and at most one perfect matching.

Scope decision (author, 2026-11-29): the 1-factorization half (Theorem 1.1.1) is being approached
elsewhere through Chen–Shan in jtraverso/overfull-criteria; this repository does the Hamilton
decomposition half, in its own repository, without touching those branches.

## Reused registered infrastructure (lake `require`, no copies)

* jtraverso/overfull-criteria @ ce7f10c (PALOMAR-2026-11-22-000032, robust expanders):
  `IsRealRobust`, `HamiltonDecomposition`, `cms_theorem_5_5` (= memoir Theorem 1.3.4: even-regular
  robust expanders of linear degree have Hamilton decompositions), `Plantholt.exists_isPerfectMatching_of_minDegree`.
* Later, as needed: KLOS Theorem 3.1 (robust partition; branch `palomar-klos-theorem-3-1`,
  not yet registered), Walecki (000007), Dirac (000020).

## Phases

| Phase | Memoir | Content | Status |
|---|---|---|---|
| P1 | Thm 1.3.4 + Prop. 1.3.6 route | `D ≥ (1/2 + ε) n` (Kühn–Osthus 2014, Thm 1.2): dense ⇒ robust expander (`Robust.lean`), even case by `cms_theorem_5_5`, odd case after removing a perfect matching (`Main.lean`) | written; waiting for the dependency build |
| P2 | Lemma 1.3.2 | trichotomy for `δ ≥ (1/2 − ε) n`: ε-close to `K_{n/2,n/2}`, ε-close to `2K_{n/2}`, or robust `(ρ, ν)`-expander | next |
| P3 | Thm 1.3.5 (Ch. 4, §5.5) | bipartite case: `D ≥ (1/2 − ε) n` even, ε-bipartite ⇒ Hamilton decomposition (exceptional sets, path systems, balanced exceptional factors, bipartite robust decomposition lemma) | planned |
| P4 | Thm 1.3.3 (Ch. 2–3, §§5.3–5.4) | two cliques case: `D ≥ n − 2⌊n/4⌋ − 1`, ε-close to `2K_{n/2}`, min cut `F` ⇒ `⌊min(D,F)/2⌋` Hamilton cycles + perfect matchings (exceptional systems, schemes, localized exceptional systems, robust decomposition lemma) | planned |
| P5 | §1.3 | assemble Theorem 1.1.3 (and, at no extra cost, Theorem 1.1.1) | planned |

### P2 proof sketch (own write-up of Lemma 1.3.2)

Let `δ ≥ (1/2 − ρ) n` and suppose `G` is not a robust `(ν, τ)`-expander: some `S` with
`τn ≤ |S| ≤ (1 − τ)n` has `R := RN_ν(S)` of size `< |S| + νn`.

1. Double counting `∑_v deg_S(v) = ∑_{s∈S} deg s ≥ |S|(1/2 − ρ)n`, with `deg_S < νn` off `R`:
   `e(S, R) ≥ |S|(1/2 − ρ)n − νn²`, so `|R| ≥ (1/2 − ρ − ν/τ)n` and `|S| > (1/2 − η)n`.
2. `|S|` large is impossible: `T = V ∖ R` has `|T| > n − |S| − νn > 0`, and a vertex of `T` has
   `< νn` neighbours in `S`, hence `> (1/2 − ρ − ν)n` in `V ∖ S`, too many if `|S| > (1/2 + η')n`.
3. So `|S|, |R| ≈ n/2` and `S` is almost complete to `R`. A vertex of `S ∖ R` has `< νn`
   neighbours in `S` but is adjacent to almost all of `R ∩ S`, so `|R ∩ S|` or `|S ∖ R|` is small:
   * `R ≈ S`: `S` almost a clique and `e(S, V∖S)` small ⇒ ε-close to `2K_{n/2}`;
   * `R ≈ V ∖ S`: `e(S)` small ⇒ ε-close to `K_{n/2,n/2}`.
4. Move `O(η n)` vertices to get `|A| = ⌊n/2⌋` exactly (cost `O(η n²)` edges).

P1 is a separate deliverable (Hamilton decompositions above `(1/2 + ε) n`). P2–P5 give the exact
threshold `⌊n/2⌋`.
