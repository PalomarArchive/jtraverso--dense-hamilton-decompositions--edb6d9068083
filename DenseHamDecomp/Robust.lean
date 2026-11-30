/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.RealRobustExpansion

/-!
# Graphs of minimum degree `(1/2 + ε) n` are robust expanders

`isRealRobust_of_minDegree`: if every degree is at least `(1/2 + ε) n`, then `G` is a robust
`(ν, τ)`-expander (in the convention `OverfullWork.RobustExpansion.IsRealRobust` of the registered
entry PALOMAR-2026-11-22-000032) whenever `ν ≤ τ`, `ν ≤ ε / 2` and `ν (1 + 1/τ) ≤ ε / 2`.

* if `|S| > (1/2 - ε/2) n`, every vertex has more than `(ε/2) n` neighbours in `S`, so the
  robust neighbourhood is everything;
* otherwise double counting `∑_v |N(v) ∩ S| = ∑_{s ∈ S} deg s ≥ |S| (1/2 + ε) n` gives
  `|RN| ≥ (1/2 + ε) n - ν n² / |S|`.
-/

@[expose] public section

namespace DenseHamDecomp

open OverfullWork.RobustExpansion OverfullWork.PrunedCore Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem neighboursIn_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    neighboursIn G S v ≤ #S := by
  unfold neighboursIn
  exact card_le_card fun y hy => (mem_filter.1 hy).2

theorem sum_neighboursIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v, neighboursIn G S v = ∑ s ∈ S, G.degree s := by
  classical
  have h1 : ∀ v, neighboursIn G S v = ∑ s ∈ S, if G.Adj v s then 1 else 0 := by
    intro v
    unfold neighboursIn
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext s
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset, G.adj_comm]

/-- **Dense graphs are robust expanders.** -/
theorem isRealRobust_of_minDegree (G : SimpleGraph V) [DecidableRel G.Adj] {ε ν τ : ℝ}
    (hτ : 0 < τ) (hν : 0 < ν) (hντ : ν ≤ τ) (hνε : ν ≤ ε / 2) (hνε' : ν * (1 + 1 / τ) ≤ ε / 2)
    (hdeg : ∀ v, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ G.degree v) : IsRealRobust G ν τ := by
  intro S hlo hhi
  set n : ℝ := (Fintype.card V : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  by_cases hbig : (1 / 2 - ε / 2) * n < (#S : ℝ)
  · -- every vertex is in the robust neighbourhood
    have hall : realNeighbourhood G ν S = univ := by
      apply eq_univ_of_forall
      intro v
      unfold realNeighbourhood
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      -- `deg_S v ≥ deg v - |Sᶜ|`
      have hsplit : G.degree v ≤ neighboursIn G S v + #Sᶜ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        unfold neighboursIn
        calc #(G.neighborFinset v)
            = #((G.neighborFinset v).filter fun y => y ∈ S) +
                #((G.neighborFinset v).filter fun y => ¬ y ∈ S) :=
              (card_filter_add_card_filter_not _).symm
          _ ≤ _ := by
              gcongr
              intro y hy
              simpa using (mem_filter.1 hy).2
      have hc : (#Sᶜ : ℝ) = n - #S := by
        rw [card_compl, Nat.cast_sub (card_le_univ S)]
      have h1 : (G.degree v : ℝ) ≤ neighboursIn G S v + (n - #S) := by
        rw [← hc]; exact_mod_cast hsplit
      have h2 := hdeg v
      nlinarith
    rw [hall, card_univ]
    have := mul_le_mul_of_nonneg_right hντ hn0
    linarith
  · push_neg at hbig
    rcases eq_or_lt_of_le hn0 with h0 | hnpos0
    · have hS0 : (#S : ℝ) ≤ 0 := by rw [← h0] at hhi; linarith
      have h1 : (0 : ℝ) ≤ (#(realNeighbourhood G ν S) : ℝ) := Nat.cast_nonneg _
      rw [← h0]
      linarith
    have hSpos : 0 < (#S : ℝ) := lt_of_lt_of_le (mul_pos hτ hnpos0) hlo
    set R := realNeighbourhood G ν S
    -- double counting
    have hcount : (#S : ℝ) * ((1 / 2 + ε) * n) ≤ (#R : ℝ) * #S + n * (ν * n) := by
      have hsum : ((∑ s ∈ S, G.degree s : ℕ) : ℝ) = ((∑ v, neighboursIn G S v : ℕ) : ℝ) := by
        rw [sum_neighboursIn]
      have hlow : (#S : ℝ) * ((1 / 2 + ε) * n) ≤ ((∑ s ∈ S, G.degree s : ℕ) : ℝ) := by
        push_cast
        rw [mul_comm]
        calc (1 / 2 + ε) * n * (#S : ℝ) = ∑ _s ∈ S, (1 / 2 + ε) * n := by
              rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ s ∈ S, (G.degree s : ℝ) := sum_le_sum fun s _ => hdeg s
      have hup : ((∑ v, neighboursIn G S v : ℕ) : ℝ) ≤ (#R : ℝ) * #S + n * (ν * n) := by
        push_cast
        rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ R)]
        have hA : ∑ v ∈ univ.filter (fun v => v ∈ R), (neighboursIn G S v : ℝ) ≤
            (#R : ℝ) * #S := by
          calc _ ≤ ∑ _v ∈ univ.filter (fun v => v ∈ R), (#S : ℝ) :=
                sum_le_sum fun v _ => by exact_mod_cast neighboursIn_le_card G S v
            _ = _ := by
                rw [sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
        have hB : ∑ v ∈ univ.filter (fun v => v ∉ R), (neighboursIn G S v : ℝ) ≤ n * (ν * n) := by
          calc _ ≤ ∑ _v ∈ univ.filter (fun v => v ∉ R), ν * n := by
                refine sum_le_sum fun v hv => ?_
                have hvR : v ∉ R := (mem_filter.1 hv).2
                simp only [R, realNeighbourhood, mem_filter, mem_univ, true_and, not_le] at hvR
                exact hvR.le
            _ ≤ ∑ _v : V, ν * n :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
                  mul_nonneg hν.le hn0
            _ = n * (ν * n) := by rw [sum_const, card_univ, nsmul_eq_mul]
        linarith
      linarith
    -- conclude
    by_contra hcon
    push_neg at hcon
    have h3 : (#R : ℝ) * #S < ((#S : ℝ) + ν * n) * #S := mul_lt_mul_of_pos_right hcon hSpos
    have h4 : ((#S : ℝ) + ν * n) * #S ≤ ((1 / 2 - ε / 2) * n + ν * n) * #S :=
      mul_le_mul_of_nonneg_right (by linarith) hSpos.le
    -- `|S| (3ε/2 - ν) n < ν n²` and `|S| ≥ τ n`
    have h5 : (#S : ℝ) * (3 * ε / 2 - ν) * n < ν * n * n := by nlinarith
    have hnpos : 0 < n := by
      by_contra h
      have : n = 0 := le_antisymm (not_lt.1 h) hn0
      rw [this] at h5
      simp at h5
    have h6 : (#S : ℝ) * (3 * ε / 2 - ν) < ν * n := by
      have := h5
      rw [mul_assoc ν, ← mul_assoc] at this
      nlinarith
    have h7 : τ * n * (3 * ε / 2 - ν) ≤ (#S : ℝ) * (3 * ε / 2 - ν) := by
      apply mul_le_mul_of_nonneg_right hlo
      nlinarith [hνε]
    have h8 : τ * (3 * ε / 2 - ν) < ν := by
      have := lt_of_le_of_lt h7 h6
      nlinarith
    have h9 : ν * (1 + 1 / τ) = ν + ν / τ := by ring
    have h10 : 3 * ε / 2 < ν + ν / τ := by
      have : τ * (3 * ε / 2) < ν + τ * ν := by nlinarith
      have := (div_lt_div_iff_of_pos_right hτ).2 this
      field_simp at this ⊢
      nlinarith
    linarith

end DenseHamDecomp
