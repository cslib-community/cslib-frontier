/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import Mathlib.Data.Fintype.EquivFin

/-!
# Circuit factorization of adaptive table access

A decision tree whose labels specify input-dependent table addresses can be evaluated by first
computing every distinct address, then evaluating the table independently at those addresses, and
finally selecting the appropriate leaf output. The address computation and the final decoder do
not depend on the table.

The address circuit preserves sharing between the bits of each address. The decoder uses a
four-gate multiplexer at each internal node for each output bit. Repeated query labels need only
one table evaluation, including when they occur on different branches.

## Main results

* `Cslib.DecisionTree.exists_tableFactorization`: factor an adaptive table computation through
  a direct product of the table, with separate circuit-size bounds for address preparation and
  decoding.
-/

public section

namespace Cslib.DecisionTree

open Circuits Circuits.Boolean

variable {ι β : Type*}

private theorem complexity_sharedFamily_le {n m k : ℕ}
    (f : Fin k → BitString n → BitString m) :
    complexity interpretation (fun x => BitString.blocksEquiv.symm (fun j => f j x)) ≤
      ∑ j, complexity interpretation (f j) := by
  classical
  choose cs hcs hsize using fun j : Fin k =>
    exists_computes_size_eq_complexity (I := interpretation) (f := f j)
  let c : Circuit signature n (k * m) :=
    (Circuit.parallelFamily cs).comp
      (Circuit.wiring signature fun a => (finProdFinEquiv.symm a).2)
  have hc : c.Computes interpretation
      (fun x => BitString.blocksEquiv.symm (fun j => f j x)) := by
    intro x
    funext a
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective a
    change ((Circuit.parallelFamily cs).comp _).eval interpretation x _ = _
    rw [Circuit.eval_comp]
    change (Circuit.parallelFamily cs).eval interpretation
        (fun b => x (finProdFinEquiv.symm b).2) (finProdFinEquiv (j, a)) = _
    rw [Circuit.eval_parallelFamily_apply]
    have hblock : BitString.block
        (fun b : Fin (k * n) => x (finProdFinEquiv.symm b).2) j = x := by
      funext b
      simp only [BitString.block_apply, Equiv.symm_apply_apply]
    rw [hblock, hcs j]
    simp only [BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  refine (complexity_le_of_computes c hc).trans_eq ?_
  simp only [c, Circuit.size_comp, Circuit.size_wiring, Circuit.size_parallelFamily, hsize,
    Nat.zero_add]

private theorem complexity_eval_le [DecidableEq ι] {n B : ℕ}
    (t : DecisionTree ι β) (query : ι → BooleanFunction n) (out : β → BooleanFunction n)
    (hquery : ∀ i ∈ t.allQueries, complexity interpretation (single (query i)) = 0)
    (hout : ∀ b, complexity interpretation (single (out b)) ≤ B) :
    complexity interpretation (single fun x => out (t.eval (fun i => query i x)) x) ≤
      B * t.leafCount + 4 * t.nodeCount := by
  revert hquery
  induction t with
  | leaf b =>
    intro _
    simpa only [eval_leaf, leafCount, nodeCount_leaf, Nat.mul_one, Nat.mul_zero,
      Nat.add_zero] using hout b
  | node i left right ihl ihr =>
    intro hquery
    have hroot := hquery i (by simp [allQueries])
    have hleft := ihl fun j hj => hquery j (by simp [allQueries, hj])
    have hright := ihr fun j hj => hquery j (by simp [allQueries, hj])
    have heq : (fun x => out ((node i left right).eval (fun j => query j x)) x) =
        fun x => if query i x then out (right.eval (fun j => query j x)) x
          else out (left.eval (fun j => query j x)) x := by
      funext x
      cases h : query i x <;> simp [eval_node, h]
    rw [heq]
    have h := complexity_ite_le (query i)
      (fun x => out (right.eval (fun j => query j x)) x)
      (fun x => out (left.eval (fun j => query j x)) x)
    rw [hroot, Nat.zero_add] at h
    simp only [leafCount, nodeCount_node, Nat.mul_add, Nat.mul_one]
    omega

/-- An adaptive decision tree factors through one nonadaptive batch containing every distinct
query label. The two surrounding functions are independent of the Boolean table `F`.

The address bound counts a whole multi-output circuit for each distinct label, preserving
sharing between its address bits. The output hypothesis bounds each bit of each leaf output;
the decoder pays this bound for every structural leaf and four gates per structural node.
The statement also covers an empty query set and zero input, address, or output width. -/
theorem exists_tableFactorization [DecidableEq ι] {n L p A B : ℕ}
    (t : DecisionTree ι β) (addr : ι → BitString n → BitString L)
    (out : β → BitString n → BitString p)
    (haddr : ∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A)
    (hout : ∀ b j, complexity interpretation (single fun x => out b x j) ≤ B) :
    ∃ (batch : BitString n → BitString (t.allQueries.card * L))
      (decode : BitString (n + t.allQueries.card) → BitString p),
      complexity interpretation batch ≤ t.allQueries.card * A ∧
      complexity interpretation decode ≤ p * (B * t.leafCount + 4 * t.nodeCount) ∧
      ∀ (F : BooleanFunction L) (x : BitString n),
        decode (Fin.append x (directProduct F t.allQueries.card (batch x))) =
          out (t.eval (fun i => F (addr i x))) x := by
  classical
  let e := t.allQueries.equivFin
  let batch (x : BitString n) : BitString (t.allQueries.card * L) :=
    BitString.blocksEquiv.symm (fun j => addr (e.symm j).val x)
  let query (i : ι) (z : BitString (n + t.allQueries.card)) : Bool :=
    if hi : i ∈ t.allQueries then z (Fin.natAdd n (e ⟨i, hi⟩)) else false
  let decode (z : BitString (n + t.allQueries.card)) : BitString p :=
    out (t.eval (fun i => query i z)) (z ∘ Fin.castAdd t.allQueries.card)
  have hbatch : complexity interpretation batch ≤ t.allQueries.card * A := by
    calc
      complexity interpretation batch ≤
          ∑ j, complexity interpretation (addr (e.symm j).val) :=
        complexity_sharedFamily_le _
      _ ≤ ∑ _j : Fin t.allQueries.card, A :=
        Finset.sum_le_sum fun j _ => haddr _ (e.symm j).property
      _ = t.allQueries.card * A := by simp
  have hquery : ∀ i ∈ t.allQueries, complexity interpretation (single (query i)) = 0 := by
    intro i hi
    have heq : query i = fun z => z (Fin.natAdd n (e ⟨i, hi⟩)) := by
      funext z
      simp only [query, dif_pos hi]
    rw [heq]
    exact complexity_wiring (I := interpretation) (fun _ : Fin 1 => Fin.natAdd n (e ⟨i, hi⟩))
  have hleaf (b : β) (j : Fin p) :
      complexity interpretation
        (single fun z : BitString (n + t.allQueries.card) =>
          out b (z ∘ Fin.castAdd t.allQueries.card) j) ≤ B := by
    have h := complexity_comp_le (I := interpretation)
      (fun z : BitString (n + t.allQueries.card) => z ∘ Fin.castAdd t.allQueries.card)
      (single fun x => out b x j)
    rw [complexity_wiring, Nat.zero_add] at h
    exact h.trans (hout b j)
  have hdecode : complexity interpretation decode ≤
      p * (B * t.leafCount + 4 * t.nodeCount) := by
    calc
      complexity interpretation decode ≤
          ∑ j, complexity interpretation
            (single fun z => out (t.eval (fun i => query i z))
              (z ∘ Fin.castAdd t.allQueries.card) j) :=
        complexity_pi_le _
      _ ≤ ∑ _j : Fin p, (B * t.leafCount + 4 * t.nodeCount) :=
        Finset.sum_le_sum fun j _ =>
          complexity_eval_le t query
            (fun b z => out b (z ∘ Fin.castAdd t.allQueries.card) j) hquery (fun b => hleaf b j)
      _ = p * (B * t.leafCount + 4 * t.nodeCount) := by simp
  refine ⟨batch, decode, hbatch, hdecode, ?_⟩
  intro F x
  have hinput : (Fin.append x (directProduct F t.allQueries.card (batch x))) ∘
      Fin.castAdd t.allQueries.card = x := by
    funext j
    exact Fin.append_left _ _ j
  have heval : t.eval (fun i => query i
      (Fin.append x (directProduct F t.allQueries.card (batch x)))) =
      t.eval (fun i => F (addr i x)) := by
    apply t.eval_eq_of_forall_mem_queries
    intro i hi
    have his : i ∈ t.allQueries := t.queries_subset_allQueries _ hi
    dsimp only [query]
    rw [dif_pos his, Fin.append_right]
    change F (BitString.block (batch x) (e ⟨i, his⟩)) = _
    have hblock : BitString.block (batch x) = fun j => addr (e.symm j).val x :=
      BitString.block_blocksEquiv_symm _
    rw [hblock]
    simp only [Equiv.symm_apply_apply]
  dsimp only [decode]
  rw [hinput, heval]

end Cslib.DecisionTree
