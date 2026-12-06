/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Basic
public import CslibFrontier.Computability.DecisionTree.Circuit
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Mass production for adaptive table queries

Fix a Boolean table with `L` address bits. A decision tree describes an adaptive computation:
each query label has an address function of the original input, and each leaf label has an
output function of that input. Batch the distinct addresses, evaluate the table on the batch,
then route the returned bits through the tree.

The original input length `n` and output length `p` are independent of `L`. The resulting
bound charges the table by its mass complexity, the address and leaf circuits by their ordinary
size, and four gates per output bit and internal node for routing. Constants are free in the
final cost. This is a nonuniform circuit-size statement, not a uniform running-time or
oracle-query bound.

Adaptive unfolding followed by mass production already appears in
[Ren and Santhanam][RenSanthanam2021], proof of Claim 75, p. 35:41. The statements here retain
the finite overhead and allow the number of queries to grow. The rank bound uses the existing
decision-tree leaf bound instead of paying for a complete tree.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_eval_table_le`: finite adaptive
  compilation with one mass-production circuit.
* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_eval_table_le_of_rank`: the
  binomial leaf budget for a bounded-rank tree.
-/

public section

namespace Cslib.Circuits.Boolean.MassProduction

variable {n L p k : ℕ} {ι β : Type*}

private theorem ecomplexityFrom_table_le (F : BooleanFunction L)
    (addr : BitString n → BitString (k * L))
    (decode : BitString (n + k) → BitString p) :
    ecomplexityFrom interpretation nonconstantCost
        (fun x => decode (Fin.append x (directProduct F k (addr x)))) id ≤
      massComplexity F k +
        (complexity interpretation addr + complexity interpretation decode : ℕ) := by
  obtain ⟨ca, ha, hsa⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := addr)
  obtain ⟨cf, hf, hsf⟩ := exists_computes_cost_eq_massComplexity (f := F) (k := k)
  obtain ⟨cd, hd, hsd⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := decode)
  let c := cd.comp ((Circuit.id signature n).append (cf.comp ca))
  have hc : c.ComputesFrom interpretation
      (fun x => decode (Fin.append x (directProduct F k (addr x)))) id := by
    intro x
    simp only [c, id_eq, Circuit.eval_comp, Circuit.eval_append,
      Circuit.id, Circuit.eval_wiring, Function.comp_id]
    rw [ha x, hf _, hd _]
  have hcost : c.program.cost nonconstantCost ≤
      ca.size + cf.program.cost nonconstantCost + cd.size := by
    have haCost := Program.cost_nonconstantCost_le ca.program
    have hdCost := Program.cost_nonconstantCost_le cd.program
    simp only [c, Circuit.cost_program_comp, Circuit.cost_program_append,
      Circuit.id, Circuit.cost_program_wiring, zero_add]
    omega
  calc
    _ ≤ (c.program.cost nonconstantCost : ℕ∞) := ecomplexityFrom_le_of_computesFrom c hc
    _ ≤ (ca.size + cf.program.cost nonconstantCost + cd.size : ℕ) := by exact_mod_cast hcost
    _ = _ := by
      rw [hsa, hsd, Nat.cast_add, Nat.cast_add, hsf, Nat.cast_add]
      ac_rfl

/-- Compile a decision tree whose answers come from a fixed Boolean table. All distinct
query labels are evaluated in one batch; repeated labels share the table answer. The address
and leaf costs are ordinary circuit size, so the conclusion also holds when they contain
constant gates. -/
theorem ecomplexityFrom_eval_table_le [DecidableEq ι] (t : DecisionTree ι β)
    (F : BooleanFunction L) (addr : ι → BitString n → BitString L)
    (out : β → BitString n → BitString p) {A B : ℕ}
    (haddr : ∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A)
    (hout : ∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B) :
    ecomplexityFrom interpretation nonconstantCost
        (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
      massComplexity F t.allQueries.card +
        (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount) : ℕ) := by
  obtain ⟨batch, decode, hbatch, hdecode, heval⟩ :=
    t.exists_tableFactorization addr out haddr hout
  have h := ecomplexityFrom_table_le F batch decode
  simp only [heval] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact_mod_cast Nat.add_le_add hbatch hdecode

/-- A rank-`r`, depth-`d` tree needs at most `(∑ j ≤ r, choose d j) - 1` batched table
evaluations. In particular the rank, rather than the full depth, controls the branching
overhead for decision lists and other trees of small rank. -/
theorem ecomplexityFrom_eval_table_le_of_rank [DecidableEq ι] (t : DecisionTree ι β)
    (F : BooleanFunction L) (addr : ι → BitString n → BitString L)
    (out : β → BitString n → BitString p) {A B r d : ℕ}
    (haddr : ∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A)
    (hout : ∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B)
    (hr : t.rank ≤ r) (hd : t.depth ≤ d) :
    let leaves := ∑ j ∈ Finset.range (r + 1), d.choose j
    ecomplexityFrom interpretation nonconstantCost
        (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
      massComplexity F (leaves - 1) +
        ((leaves - 1) * A + p * (B * leaves + 4 * (leaves - 1)) : ℕ) := by
  dsimp only
  have hl := t.leafCount_le_sum_choose_of_rank_le hr hd
  have hcount := t.leafCount_eq_nodeCount_add_one
  have hn : t.nodeCount ≤ (∑ j ∈ Finset.range (r + 1), d.choose j) - 1 := by omega
  have hc := t.card_allQueries_le_nodeCount.trans hn
  refine (ecomplexityFrom_eval_table_le t F addr out haddr hout).trans
    (add_le_add (massComplexity_mono hc) ?_)
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right A hc)
    (Nat.mul_le_mul_left p (Nat.add_le_add (Nat.mul_le_mul_left B hl)
      (Nat.mul_le_mul_left 4 hn)))

end Cslib.Circuits.Boolean.MassProduction
