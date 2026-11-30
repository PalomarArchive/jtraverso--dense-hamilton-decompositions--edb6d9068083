/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseHamDecomp.Robust
public import OverfullWork.OsthusStadenApproximateHamiltonPacking
public import Plantholt.Dirac

/-!
# Hamilton decompositions of dense regular graphs (Kühn–Osthus)

`hamilton_decomposition_of_dense`: for every `ε > 0` and `n` large, a `D`-regular graph on `n`
vertices with `D ≥ (1/2 + ε) n`

* decomposes into `D / 2` Hamilton cycles if `D` is even;
* has a perfect matching `M` such that `G - M` decomposes into `(D - 1) / 2` Hamilton cycles if
  `D` is odd.

This is the Hamilton decomposition conjecture of Nash-Williams for `D ≥ (1/2 + ε) n`
(Kühn–Osthus, *Hamilton decompositions of regular expanders: applications*, JCTB 2014,
Theorem 1.2). Proof: a dense graph is a robust expander (`isRealRobust_of_minDegree`); the even case
is the decomposition of even-regular robust expanders (`cms_theorem_5_5`, registered entry
PALOMAR-2026-11-22-000032); in the odd case a perfect matching (Tutte's theorem, through
`Plantholt.exists_isPerfectMatching_of_minDegree`) is removed first.
-/

@[expose] public section

namespace DenseHamDecomp

open OverfullWork.RobustExpansion OverfullWork.DirectedRobustExpansion Finset

universe u

/-- Removing a perfect matching from a `D`-regular graph lowers every degree by one. -/
theorem degree_sdiff_perfectMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : G.Subgraph} (hM : M.IsPerfectMatching)
    [DecidableRel (G \ M.spanningCoe).Adj] (v : V) :
    (G \ M.spanningCoe).degree v + 1 = G.degree v := by
  classical
  obtain ⟨w, hw, huniq⟩ := hM.1 (hM.2 v)
  have hGw : G.Adj v w := M.adj_sub hw
  have hset : (G \ M.spanningCoe).neighborFinset v = (G.neighborFinset v).erase w := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj,
      SimpleGraph.Subgraph.spanningCoe_adj, mem_erase, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (h ▸ hw), h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => h1 (huniq u h)⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hset, card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hGw)]
  have : 0 < #(G.neighborFinset v) := card_pos.2 ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hGw⟩
  omega

/-- **Hamilton decompositions of dense regular graphs** (Kühn–Osthus 2014, Theorem 1.2). -/
theorem hamilton_decomposition_of_dense (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ), N ≤ Fintype.card V → (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ D →
      G.IsRegularOfDegree D →
      (Even D → Nonempty (HamiltonDecomposition G (D / 2))) ∧
      (Odd D → ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        Nonempty (HamiltonDecomposition (G \ M.spanningCoe) (D / 2))) := by
  obtain ⟨τ, hτ, hcms⟩ := cms_theorem_5_5.{u} (1 / 2) (by norm_num)
  set ν : ℝ := min τ (min (ε / 4) (ε / 4 / (1 + 1 / τ)))
  have hpos : 0 < 1 + 1 / τ := by positivity
  have hν : 0 < ν := lt_min hτ (lt_min (by linarith) (div_pos (by linarith) hpos))
  have hντ : ν ≤ τ := min_le_left _ _
  have hνε : ν ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hνε' : ν * (1 + 1 / τ) ≤ ε / 4 := by
    have : ν ≤ ε / 4 / (1 + 1 / τ) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hpos] at this
  obtain ⟨N₀, hN₀⟩ := hcms ν hν
  refine ⟨max N₀ (⌈2 / ε⌉₊ + 1), ?_⟩
  intro V _ _ G _ D hN hD hreg
  have hN0 : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hN
  have hNε : ⌈2 / ε⌉₊ + 1 ≤ Fintype.card V := (le_max_right _ _).trans hN
  set n : ℝ := (Fintype.card V : ℝ)
  have hn2 : 2 / ε ≤ n := by
    have := Nat.le_ceil (2 / ε)
    have : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hNε
    push_cast at this
    linarith
  have hεn : 1 ≤ ε / 2 * n := by
    rw [div_le_iff₀ hε] at hn2
    linarith
  have hdegG : ∀ v, (G.degree v : ℝ) = D := fun v => by rw [hreg v]
  -- robustness of any graph of minimum degree `(1/2 + ε/2) n`
  have hrob : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, (1 / 2 + ε / 2) * n ≤ H.degree v) → IsRealRobust H ν τ := fun H _ hH =>
    isRealRobust_of_minDegree H hτ hν hντ (by linarith) (by linarith) hH
  constructor
  · intro hev
    obtain ⟨k, hk⟩ := hev
    have hDk : D / 2 = k := by omega
    rw [hDk]
    refine hN₀ G k hN0 ?_ (hrob G fun v => ?_) fun v => ?_
    · have : (D : ℝ) = 2 * k := by rw [hk]; push_cast; ring
      have hn0 : 0 ≤ n := Nat.cast_nonneg _
      nlinarith
    · rw [hdegG]; nlinarith
    · rw [hreg v]; omega
  · intro hodd
    classical
    -- `n` is even
    have hneven : Even (Fintype.card V) := by
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
      rw [Finset.sum_congr rfl fun v _ => hreg v, sum_const, card_univ, smul_eq_mul] at hsum
      have : Even (Fintype.card V * D) := ⟨#G.edgeFinset, by omega⟩
      rcases Nat.even_mul.1 this with h | h
      · exact h
      · exact absurd h (Nat.not_even_iff_odd.2 hodd)
    have hmin : Fintype.card V ≤ 2 * G.minDegree := by
      have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      have hle : D ≤ G.minDegree :=
        SimpleGraph.le_minDegree_of_forall_le_degree G D fun v => (hreg v).ge
      have : (Fintype.card V : ℝ) ≤ 2 * D := by
        have hn0 : 0 ≤ n := Nat.cast_nonneg _
        nlinarith
      have : Fintype.card V ≤ 2 * D := by exact_mod_cast this
      omega
    obtain ⟨M, hM⟩ := Plantholt.exists_isPerfectMatching_of_minDegree G hneven hmin
    refine ⟨M, hM, ?_⟩
    obtain ⟨k, hk⟩ := hodd
    have hDk : D / 2 = k := by omega
    rw [hDk]
    have hdegH : ∀ v, (G \ M.spanningCoe).degree v = 2 * k := fun v => by
      have := degree_sdiff_perfectMatching G hM v
      rw [hreg v] at this
      omega
    refine hN₀ (G \ M.spanningCoe) k hN0 ?_ (hrob _ fun v => ?_) hdegH
    · have : (D : ℝ) = 2 * k + 1 := by rw [hk]; push_cast; ring
      have hn0 : 0 ≤ n := Nat.cast_nonneg _
      nlinarith
    · rw [hdegH v]
      have : (D : ℝ) = 2 * k + 1 := by rw [hk]; push_cast; ring
      push_cast
      nlinarith

end DenseHamDecomp
