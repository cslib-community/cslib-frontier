/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Adaptive
public import Mathlib.Logic.Function.Iterate
import CslibFrontier.Computability.Circuit.Iteration
import Mathlib.Tactic.Ring

/-!
# Eliminating repeated access to a fixed Boolean table

An oracle step computes an address from the current state, reads one Boolean value from a fixed
table, and applies the state update selected by that value. After unfolding all possible answer
histories, every address and every final state is an ordinary circuit function of the original
input. The table evaluations can therefore be performed together using Boolean mass production.

The finite bound charges the circuits computing all hypothetical addresses and final states,
as well as the circuit selecting the actual outcome. The number of primary state bits need not
equal the address length. The table is hardwired into the resulting nonuniform circuit; the
bound concerns its number of nonconstant gates, with constants free.

This is an original consequence of the library's mass-production theorem and standard
unfolding of a bounded adaptive computation. It does not assert a uniform construction-time
bound.

## Main definitions

* `Cslib.Circuits.Boolean.MassProduction.oracleStep`: one Boolean table query followed by the
  selected state update.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_le`: compile
  `q` adaptive steps using at most `2 ^ q` simultaneous table evaluations.
* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_mul_le`: repeat
  the compiled block to simulate any multiple of `q` steps.
-/

public section

namespace Cslib.Circuits.Boolean.MassProduction

variable {n L : ℕ}

/-- Read the fixed Boolean table `F` at address `A x`, then apply the update `U` selected by
the returned bit to the current state `x`. -/
@[expose] def oracleStep (F : BooleanFunction L) (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) (x : BitString n) : BitString n :=
  U (F (A x)) x

private abbrev BoundedState (n budget : ℕ) :=
  {g : BitString n → BitString n // complexity interpretation g ≤ budget}

/-- Unfold the oracle answers, keeping the ordinary state functions as query and leaf labels. -/
private theorem exists_oracleStep_tree (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) {s : ℕ}
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ∃ t : DecisionTree (BoundedState n (q * s)) (BoundedState n (q * s)),
      t.depth ≤ q ∧ ∀ (F : BooleanFunction L) (x : BitString n),
        (t.eval (fun g => F (A (g.val x)))).val x = (oracleStep F A U)^[q] x := by
  have hid : complexity interpretation (id : BitString n → BitString n) = 0 := by
    simpa only [Function.comp_def, Function.id_def] using
      (complexity_wiring (I := interpretation) (id : Fin n → Fin n))
  induction q with
  | zero =>
    refine ⟨.leaf ⟨id, hid.le.trans (Nat.zero_le _)⟩, by simp, ?_⟩
    intro F x
    rfl
  | succ q ih =>
    obtain ⟨t, ht, heval⟩ := ih
    let lift (b : Bool) (g : BoundedState n (q * s)) : BoundedState n ((q + 1) * s) :=
      ⟨g.val ∘ U b, (complexity_comp_le (U b) g.val).trans
        ((Nat.add_le_add (hU b) g.property).trans_eq (by
          rw [Nat.succ_mul, Nat.add_comm]))⟩
    let identity : BoundedState n ((q + 1) * s) :=
      ⟨id, hid.le.trans (Nat.zero_le _)⟩
    let branch (b : Bool) := (t.mapQueries (lift b)).map (lift b)
    refine ⟨.node identity (branch false) (branch true), ?_, ?_⟩
    · simpa only [branch, DecisionTree.depth_node, DecisionTree.depth_map,
        DecisionTree.depth_mapQueries, max_self] using Nat.add_le_add_right ht 1
    · intro F x
      have hbranch (b : Bool) :
          ((branch b).eval (fun g => F (A (g.val x)))).val x =
            (oracleStep F A U)^[q] (U b x) := by
        simp only [branch, DecisionTree.eval_map, DecisionTree.eval_mapQueries]
        change (t.eval (fun g => F (A (g.val (U b x))))).val (U b x) = _
        exact heval F (U b x)
      change (cond (F (A x))
        ((branch true).eval (fun g => F (A (g.val x))))
        ((branch false).eval (fun g => F (A (g.val x))))).val x =
          (oracleStep F A U)^[q] (U (F (A x)) x)
      cases hanswer : F (A x)
      · simpa only [hanswer, Bool.cond_false] using hbranch false
      · simpa only [hanswer, Bool.cond_true] using hbranch true

/-- Compile `q` adaptive Boolean queries to a fixed table. If address computation costs at most
`a` gates and each answer-dependent state update costs at most `s` gates, all hypothetical
addresses and final states fit the displayed overhead. No decision tree or transcript compiler
is assumed: the proof constructs it from `A` and `U`. -/
theorem ecomplexityFrom_oracleStep_iterate_le (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n) {a s : ℕ}
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
      massComplexity F (2 ^ q) + (2 ^ q * (a + q * s + n * (q * s + 4)) : ℕ) := by
  classical
  obtain ⟨t, ht, heval⟩ := exists_oracleStep_tree A U hU q
  have haddr : ∀ g ∈ t.allQueries,
      complexity interpretation (A ∘ g.val) ≤ a + q * s := by
    intro g _
    exact (complexity_comp_le g.val A).trans
      ((Nat.add_le_add g.property hA).trans_eq (Nat.add_comm _ _))
  have hout : ∀ (g : BoundedState n (q * s)) (j : Fin n),
      complexity interpretation (single (fun x => g.val x j)) ≤ q * s := by
    intro g j
    have h := complexity_comp_le (I := interpretation) g.val
      (fun y : BitString n => y ∘ (fun _ : Fin 1 => j))
    rw [complexity_wiring, Nat.add_zero] at h
    exact h.trans g.property
  have h := ecomplexityFrom_eval_table_le t F (fun g => A ∘ g.val) (fun g => g.val)
    haddr hout
  have heq : (fun x => (t.eval (fun g => F ((A ∘ g.val) x))).val x) =
      (oracleStep F A U)^[q] := funext (heval F)
  rw [heq] at h
  have hleaves : t.leafCount ≤ 2 ^ q :=
    t.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) ht)
  have hnodes : t.nodeCount ≤ 2 ^ q := by
    have := t.leafCount_eq_nodeCount_add_one
    omega
  have hqueries : t.allQueries.card ≤ 2 ^ q :=
    t.card_allQueries_le_nodeCount.trans hnodes
  refine h.trans (add_le_add (massComplexity_mono hqueries) ?_)
  have hoverhead :
      t.allQueries.card * (a + q * s) + n * (q * s * t.leafCount + 4 * t.nodeCount) ≤
        2 ^ q * (a + q * s + n * (q * s + 4)) := by
    calc
      _ ≤ 2 ^ q * (a + q * s) + n * (q * s * 2 ^ q + 4 * 2 ^ q) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hqueries)
          (Nat.mul_le_mul_left n (Nat.add_le_add
            (Nat.mul_le_mul_left (q * s) hleaves) (Nat.mul_le_mul_left 4 hnodes)))
      _ = _ := by ring
  exact_mod_cast hoverhead

/-- Repeat a block of `q` compiled oracle steps `r` times. This multiplies the block's
nonconstant-gate budget by `r`, and computes exactly `q * r` state transitions. -/
theorem ecomplexityFrom_oracleStep_iterate_mul_le (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n) {a s : ℕ}
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q r : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q * r] id ≤
      (r : ℕ∞) *
        (massComplexity F (2 ^ q) + (2 ^ q * (a + q * s + n * (q * s + 4)) : ℕ)) := by
  obtain ⟨c, hc, hcost⟩ := exists_computesFrom_cost_eq_ecomplexityFrom
    (I := interpretation) (cost := nonconstantCost) (sources := id)
    (Interpretation.IsComplete.exists_computes (oracleStep F A U)^[q])
  have hc' : c.Computes interpretation (oracleStep F A U)^[q] := hc
  rw [Function.iterate_mul]
  calc
    _ ≤ ((c.iterate r).program.cost nonconstantCost : ℕ∞) :=
      ecomplexityFrom_le_of_computesFrom _ (hc'.iterate r)
    _ = (r : ℕ∞) *
        ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id := by
      rw [Circuit.cost_program_iterate, Nat.cast_mul, hcost]
    _ ≤ _ := mul_le_mul_right (ecomplexityFrom_oracleStep_iterate_le F A U hA hU q) _

end Cslib.Circuits.Boolean.MassProduction
