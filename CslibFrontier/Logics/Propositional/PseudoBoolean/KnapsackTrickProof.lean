/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick
-- `import all`: the acceptance proof unfolds `stepTop`, `runTop`, the reification steps and the
-- emitter's definitions.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance
import all CslibFrontier.Logics.Propositional.PseudoBoolean.Reification
import all CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackDP
import all CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD

/-!
# The two-equality knapsack propagator: acceptance and exactness

The checker accepts the proof of the two-equality knapsack propagator
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick`) on every instance, and the
propagator removes exactly the unsupported values: those of the items, of the weight and of the
profit. Both are proved, not checked when the proof runs.

**Acceptance** (`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.checkRed_propagate`). The proof runs
and the database it reaches holds the removal clause `D ⇒ [x ≠ v]`
(`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_remClause_iff`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_remSClause_iff`) of every removed value
(`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.runTop_propagate`). Each step is
shown to run from an invariant on the proof so far
(`Inst.Run`): the database keeps the formula, its numbers
and variables are below the next ones, and the extension variables are above the direct
literals. Each `rup` step is accepted by the completeness of unit propagation on constraints over
distinct variables (`CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete`), from the
meaning of the constraints its hints name; the sums of the partial states are over the direct
literals in their numbering, so the slack lemmas of the shared emitter
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackDP`) apply to them:
* a transition (`Inst.trSteps_spec`) adds the forward half
  of each of the four partial states of a node to the backward half of that of its successor;
  under the item's at-most-one constraint, which makes the other values of the item false, the
  sum puts the successor in the partial state
  (`Inst.dim_trans`, from
  `trans_gen`, the transition lemma over a block of
  variables);
* a clause `S_t ⇒ [W ≠ u]` (`Inst.sSteps_spec`) adds the
  `↓` partial state of `t` to the inequality `∑ wⱼ v [xⱼ = v] ≥ ∑ u [W = u]` when `u` is above
  the weight of `t`, which bounds `W` from above, and the `↑` partial state to the converse
  inequality otherwise (`Inst.link_down`,
  `Inst.link_up`).

**The encoding** is exact (`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_formula_iff`): the
assignments satisfying the formula and agreeing with the antecedent are exactly those whose direct
literals pick a value of the current domain of each item, of `W` and of `P`, the values of `W` and
`P` being the weight and the profit of the items' values.

**Exactness** (`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removed_iff`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removedW_iff`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removedP_iff`). A value is *supported* when some
choice of values of the current domains of the items, with that value, has its weight and its
profit in theirs (`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.Solution`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.SupportedN`,
`Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.SupportedS`). A removed value is unsupported because
the checker's soundness makes its derived clause `D ⇒ [x ≠ v]` hold at every solution of the
formula (`Inst.holds_of_run`), and a supported value gives
one, the direct literals of a choice (`Inst.asg`), agreeing
with the antecedent. An unsupported value is removed because the layers are exactly the states
reachable under the current domains (`Inst.mem_lay_iff`)
and the backward pass keeps exactly the states with a feasible completion
(`DynamicProgramming.mem_liveStates_iff`). So the remaining values of `W` and
`P` are exactly the weights and profits of the feasible states of the last layer, and their
bounds, the least and greatest of them, are exact too.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.weight`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.profit`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.Solution`: the weight and the profit of a choice of
  values, and the solutions under the current domains.
* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.SupportedN`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.SupportedS`: supported values.

## Main results

* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_formula_iff`: the solutions of the encoding
  under the antecedent are exactly the choices of values of the current domains with the weight
  and the profit in theirs.
* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.runTop_propagate`: the propagator's proof runs and
  derives the removal clause of every removed value, whose meaning is
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_remClause_iff` and
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.holds_remSClause_iff`.
* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.checkRed_propagate`: the checker accepts every proof
  of the propagator.
* `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removed_iff`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removedW_iff`,
  `Cslib.Logic.PL.VeriPB.Knapsack.Trick.Inst.mem_removedP_iff`: the propagator removes exactly the
  unsupported values of the current domains.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
* [S. Gocht, C. McCreesh, J. Nordström, *An Auditable Constraint Programming
  Solver*][GochtMcCreeshNordstrom2022]
-/


namespace Cslib.Logic.PL.VeriPB.Knapsack.Trick

open PBConstr
open Knapsack.Inst (part part_succ part_add_part part_const lhs_sumTerms vars_sumTerms
  nodup_sumTerms holds_dimC holds_clause holds_negate_clause consistent_append lhs_map_negate
  nodup_impl_single slack_fwd slack_bwd trans_gen push_steps mem_of_lookup sub_cons vars_impl
  push_push rup_clause rup_clause_append holds_clause_negD_false holds_clause_negD_iff
  alo_conflict_clause vars_clause_append rup_alo_clause rup_dead_clause rup_dead_succ_clause
  rup_rem_clause emitFilter_spec emitMap_spec emitFlatMap_spec emitBack_spec
  lit_of vars_add polEval_add vars_clause bit Sub Sub.refl Sub.trans)

/-! ### Sums over lists of positions -/

private theorem sum_range_single {m k : ℕ} (f : ℕ → ℕ) (hk : k < m)
    (h0 : ∀ j < m, j ≠ k → f j = 0) : ((List.range m).map f).sum = f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hkm : k = m
    · subst hkm
      have : ((List.range k).map f).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
          exact h0 j (by simp at hj; omega) (by simp at hj; omega)
      simp [this]
    · rw [ih (by omega) (fun j hj hne => h0 j (by omega) hne)]
      simp [h0 m (by omega) (Ne.symm hkm)]

private theorem sum_range_add (m : ℕ) (f g : ℕ → ℕ) :
    ((List.range m).map fun j => f j + g j).sum =
      ((List.range m).map f).sum + ((List.range m).map g).sum := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega

private theorem sum_range_le_card {m : ℕ} (f : ℕ → ℕ) (h1 : ∀ j < m, f j ≤ 1) :
    ((List.range m).map f).sum ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have := ih fun j hj => h1 j (by omega)
    have := h1 m (by omega)
    omega

/-- A zero among values at most `1` leaves the sum at most `m - 1`. -/
private theorem sum_range_one_zero {m j : ℕ} (f : ℕ → ℕ) (h1 : ∀ i < m, f i ≤ 1) (hj : j < m)
    (hfj : f j = 0) : ((List.range m).map f).sum + 1 ≤ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hjm : j = m
    · have := sum_range_le_card (m := m) f fun i hi => h1 i (by omega)
      have : f m = 0 := hjm ▸ hfj
      omega
    · have := ih (fun i hi => h1 i (by omega)) (by omega)
      have := h1 m (by omega)
      omega

/-- Two zeros among values at most `1` leave the sum at most `m - 2`. -/
private theorem sum_range_two_zero {m k k' : ℕ} (f : ℕ → ℕ) (h1 : ∀ j < m, f j ≤ 1)
    (hk : k < m) (hk' : k' < m) (hne : k ≠ k') (hfk : f k = 0) (hfk' : f k' = 0) :
    ((List.range m).map f).sum + 2 ≤ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases hm : k = m ∨ k' = m
    · have hz : f m = 0 := by rcases hm with rfl | rfl <;> assumption
      obtain ⟨j, hj, hfj⟩ : ∃ j < m, f j = 0 := by
        rcases hm with rfl | rfl
        · exact ⟨k', by omega, hfk'⟩
        · exact ⟨k, by omega, hfk⟩
      have := sum_range_one_zero f (fun i hi => h1 i (by omega)) hj hfj
      omega
    · push Not at hm
      have := ih (fun j hj => h1 j (by omega)) (by omega) (by omega)
      have := h1 m (by omega)
      omega

private theorem lhs_filterMap_range (σ : ℕ → Bool) (m : ℕ) (c lit : ℕ → ℕ) (pol : Bool) :
    lhs σ ((List.range m).filterMap fun k => if c k = 0 then none else some (c k, (lit k, pol))) =
      ((List.range m).map fun k => bit (σ (lit k)) pol (c k)).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      lhs_append, List.map_append, List.sum_append, ih]
    split_ifs with h
    · simp [bit, h]
    · simp only [lhs_cons, lhs_nil, termVal, Literal.eval_mk, bit, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      cases σ (lit m) <;> cases pol <;> simp

private theorem vars_filterMap_range {m : ℕ} {c lit : ℕ → ℕ} {pol : Bool} {x : ℕ}
    (h : x ∈ ((List.range m).filterMap fun k =>
      if c k = 0 then none else some (c k, (lit k, pol))).map termVar) :
    ∃ k < m, lit k = x := by
  simp only [List.mem_map, List.mem_filterMap, List.mem_range] at h
  obtain ⟨t, ⟨k, hk, ht⟩, rfl⟩ := h
  split_ifs at ht
  cases ht
  exact ⟨k, hk, rfl⟩

private theorem nodup_filterMap_range (m : ℕ) (c lit : ℕ → ℕ) (pol : Bool)
    (hlit : ∀ k < m, ∀ k' < m, lit k = lit k' → k = k') :
    (((List.range m).filterMap fun k =>
      if c k = 0 then none else some (c k, (lit k, pol))).map termVar).Nodup := by
  rw [List.map_filterMap, List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  refine List.nodup_range.imp_of_mem fun hk hk' hne x hx y hy hxy => ?_
  have hdigit (j z : ℕ)
      (hz : (if c j = 0 then none else some (c j, (lit j, pol))).map termVar = some z) :
      lit j = z := by
    by_cases hj : c j = 0
    · simp [hj] at hz
    · simpa only [hj, ite_false, Option.map_some, Option.some.injEq, termVar_mk] using hz
  exact hne (hlit _ (List.mem_range.mp hk) _ (List.mem_range.mp hk')
    ((hdigit _ x hx).trans (hxy.trans (hdigit _ y hy).symm)))

/-! ### The variables of the items -/

namespace Inst

variable (I : Inst)

theorem off_succ (j : ℕ) : I.off (j + 1) = I.off j + I.len j := by
  simp [off, List.range_succ]

theorem off_mono {i j : ℕ} (h : i ≤ j) : I.off i ≤ I.off j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [off_succ]; omega

/-- The terms of the items are the Boolean emitter's terms over their coefficients. -/
theorem terms_eq (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    I.terms a pol i = Knapsack.Inst.sumTerms (I.flat a) pol (I.off i) := rfl

/-- The totals of the items are the Boolean emitter's totals over their coefficients. -/
theorem tot_eq (a : ℕ → ℕ → ℕ) (i : ℕ) : I.tot a i = Knapsack.Inst.tot (I.flat a) (I.off i) := rfl

/-- The coefficients of the items `j < i`. -/
private def coefsN (a : ℕ → ℕ → ℕ) (i : ℕ) : List ℕ :=
  (List.range i).flatMap fun j => (List.range (I.len j)).map (a j)

private theorem length_coefsN (a : ℕ → ℕ → ℕ) (i : ℕ) : (I.coefsN a i).length = I.off i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [coefsN, List.range_succ, off_succ] at ih ⊢; omega

private theorem getD_coefsN (a : ℕ → ℕ → ℕ) {i j k : ℕ} (hj : j < i) (hk : k < I.len j) :
    (I.coefsN a i).getD (I.var j k) 0 = a j k := by
  induction i with
  | zero => omega
  | succ i ih =>
    have e : I.coefsN a (i + 1) = I.coefsN a i ++ (List.range (I.len i)).map (a i) := by
      simp [coefsN, List.range_succ]
    rw [e]
    by_cases hji : j < i
    · have hlt : I.var j k < (I.coefsN a i).length := by
        rw [length_coefsN, var]
        have := I.off_mono (show j + 1 ≤ i by omega)
        rw [off_succ] at this
        omega
      rw [List.getD_append _ _ _ _ hlt, ih hji]
    · have hji : j = i := by omega
      subst hji
      rw [List.getD_append_right _ _ _ _ (by rw [length_coefsN, var]; omega)]
      simp [length_coefsN, var, List.getD_eq_getElem?_getD, hk]

theorem flat_var (a : ℕ → ℕ → ℕ) {j k : ℕ} (hj : j < I.n) (hk : k < I.len j) :
    I.flat a (I.var j k) = a j k :=
  I.getD_coefsN a hj hk

/-- The variables of the items `j < i` are below `off i`. -/
theorem var_lt {i j k : ℕ} (hj : j < i) (hk : k < I.len j) : I.var j k < I.off i := by
  have := I.off_mono (show j + 1 ≤ i by omega)
  rw [off_succ] at this
  simp only [var]; omega

theorem var_inj {j k j' k' : ℕ} (hk : k < I.len j) (hk' : k' < I.len j')
    (h : I.var j k = I.var j' k') : j = j' ∧ k = k' := by
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have := I.var_lt hlt hk; simp only [var] at this h; omega
  · simp only [var] at h; exact ⟨rfl, by omega⟩
  · have := I.var_lt hlt hk'; simp only [var] at this h; omega

theorem off_le_wBase {i : ℕ} (hi : i ≤ I.n) : I.off i ≤ I.wBase := I.off_mono hi

theorem wBase_le_M : I.wBase ≤ I.M := by simp only [M, pBase]; omega

/-- The sum over the positions of item `i`. -/
def rowPart (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) : ℕ :=
  ((List.range (I.len i)).map fun k => bit (σ (I.var i k)) pol (a i k)).sum

/-- The total over the positions of item `i`. -/
def rowTot (a : ℕ → ℕ → ℕ) (i : ℕ) : ℕ := ((List.range (I.len i)).map (a i)).sum

private theorem part_add_len (σ : ℕ → Bool) (A : ℕ → ℕ) (pol : Bool) (m l : ℕ) :
    part σ A pol (m + l) = part σ A pol m + ((List.range l).map fun t => bit (σ (m + t)) pol
      (A (m + t))).sum := by
  induction l with
  | zero => simp
  | succ l ih => rw [← Nat.add_assoc, part_succ, ih, List.range_succ]; simp; omega

private theorem tot_add_len (A : ℕ → ℕ) (m l : ℕ) :
    Knapsack.Inst.tot A (m + l) =
      Knapsack.Inst.tot A m + ((List.range l).map fun t => A (m + t)).sum := by
  induction l with
  | zero => simp
  | succ l ih => rw [← Nat.add_assoc, Knapsack.Inst.tot_succ, ih, List.range_succ]; simp; omega

theorem part_off_succ (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) {i : ℕ} (hi : i < I.n) :
    part σ (I.flat a) pol (I.off (i + 1)) =
      part σ (I.flat a) pol (I.off i) + I.rowPart σ a pol i := by
  rw [off_succ, part_add_len, rowPart]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [show I.off i + t = I.var i t from rfl, I.flat_var a hi (by simpa using ht)]

theorem tot_succ (a : ℕ → ℕ → ℕ) {i : ℕ} (hi : i < I.n) :
    I.tot a (i + 1) = I.tot a i + I.rowTot a i := by
  rw [tot_eq, tot_eq, off_succ, tot_add_len, rowTot]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [show I.off i + t = I.var i t from rfl, I.flat_var a hi (by simpa using ht)]

theorem rowPart_add (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    I.rowPart σ a pol i + I.rowPart σ a (!pol) i = I.rowTot a i := by
  rw [rowPart, rowPart, ← sum_range_add, rowTot]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  cases σ (I.var i k) <;> cases pol <;> simp [bit]

/-- **The assignment picks the position `k` of item `i`**: its direct literal is true and the
others of the item false. -/
def Picks (σ : ℕ → Bool) (i k : ℕ) : Prop :=
  k < I.len i ∧ σ (I.var i k) = true ∧ ∀ k' < I.len i, k' ≠ k → σ (I.var i k') = false

theorem rowPart_true {σ : ℕ → Bool} {i k : ℕ} (h : I.Picks σ i k) (a : ℕ → ℕ → ℕ) :
    I.rowPart σ a true i = a i k := by
  rw [rowPart, sum_range_single _ h.1 fun j hj hne => by simp [bit, h.2.2 j hj hne]]
  simp [bit, h.2.1]

theorem rowPart_false {σ : ℕ → Bool} {i k : ℕ} (h : I.Picks σ i k) (a : ℕ → ℕ → ℕ) :
    I.rowPart σ a false i + a i k = I.rowTot a i := by
  have := I.rowPart_add σ a false i
  rw [Bool.not_false, I.rowPart_true h] at this
  omega

theorem lhs_terms (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    lhs σ (I.terms a pol i) = part σ (I.flat a) pol (I.off i) := lhs_sumTerms σ _ pol _

theorem vars_terms {a : ℕ → ℕ → ℕ} {pol : Bool} {i x : ℕ}
    (h : x ∈ (I.terms a pol i).map termVar) : x < I.off i := vars_sumTerms h

theorem nodup_terms (a : ℕ → ℕ → ℕ) (pol : Bool) (i : ℕ) :
    ((I.terms a pol i).map termVar).Nodup := nodup_sumTerms _ pol _

theorem holds_dimC' (σ : ℕ → Bool) (a : ℕ → ℕ → ℕ) (pol : Bool) (i d : ℕ) :
    (I.dimC a pol i d).Holds σ ↔ d ≤ part σ (I.flat a) pol (I.off i) := holds_dimC σ _ pol _ d

theorem vars_dimC {a : ℕ → ℕ → ℕ} {pol : Bool} {i d x : ℕ} (h : x ∈ (I.dimC a pol i d).vars) :
    x < I.off i := vars_sumTerms h

/-! ### The domains of the sums -/

theorem lhs_sTerms (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) :
    lhs σ (sTerms D base pol) =
      ((List.range D.length).map fun k => bit (σ (base + k)) pol (dval D k)).sum :=
  lhs_filterMap_range σ _ (dval D) (base + ·) pol

theorem vars_sTerms {D : Dom} {base : ℕ} {pol : Bool} {x : ℕ}
    (h : x ∈ (sTerms D base pol).map termVar) : base ≤ x ∧ x < base + D.length := by
  obtain ⟨k, hk, rfl⟩ := vars_filterMap_range h
  omega

theorem nodup_sTerms (D : Dom) (base : ℕ) (pol : Bool) :
    ((sTerms D base pol).map termVar).Nodup :=
  nodup_filterMap_range _ _ _ pol fun k _ k' _ h => by simpa using h

/-- The sum of a domain at an assignment of its direct literals. -/
def sPart (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) : ℕ :=
  ((List.range D.length).map fun k => bit (σ (base + k)) pol (dval D k)).sum

theorem sPart_add (σ : ℕ → Bool) (D : Dom) (base : ℕ) (pol : Bool) :
    sPart σ D base pol + sPart σ D base (!pol) = sTot D := by
  rw [sPart, sPart, ← sum_range_add, sTot]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  cases σ (base + k) <;> cases pol <;> simp [bit]

/-- The assignment picks the position `k` of a domain. -/
def PicksD (σ : ℕ → Bool) (D : Dom) (base k : ℕ) : Prop :=
  k < D.length ∧ σ (base + k) = true ∧ ∀ k' < D.length, k' ≠ k → σ (base + k') = false

theorem sPart_true {σ : ℕ → Bool} {D : Dom} {base k : ℕ} (h : PicksD σ D base k) :
    sPart σ D base true = dval D k := by
  rw [sPart, sum_range_single _ h.1 fun j hj hne => by simp [bit, h.2.2 j hj hne]]
  simp [bit, h.2.1]

theorem holds_alo (σ : ℕ → Bool) (base m : ℕ) :
    (alo base m).Holds σ ↔ ∃ k < m, σ (base + k) = true := by
  simp only [alo, Holds, lhs, List.map_map]
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Function.comp_apply, termVal, Literal.eval_mk]
    constructor
    · intro h
      by_cases hm : σ (base + m) = true
      · exact ⟨m, by omega, hm⟩
      · obtain ⟨k, hk, hσ⟩ := ih.1 (by simp [hm] at h; omega)
        exact ⟨k, by omega, hσ⟩
    · rintro ⟨k, hk, hσ⟩
      by_cases hkm : k = m
      · subst hkm; simp [hσ]
      · have := ih.2 ⟨k, by omega, hσ⟩; omega

private theorem lhs_amo (σ : ℕ → Bool) (base m : ℕ) :
    lhs σ (amo base m).terms = ((List.range m).map fun k => (!σ (base + k)).toNat).sum := by
  simp only [amo, lhs, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp [termVal]

theorem eq_false_of_amo {σ : ℕ → Bool} {base m k : ℕ} (h : (amo base m).Holds σ) (hk : k < m)
    (hσ : σ (base + k) = true) {k' : ℕ} (hk' : k' < m) (hne : k' ≠ k) :
    σ (base + k') = false := by
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  have := sum_range_two_zero (fun j => (!σ (base + j)).toNat)
    (fun j _ => by cases σ (base + j) <;> simp) hk hk' (Ne.symm hne) (by simp [hσ]) (by simp [hc])
  simp only [Holds] at h
  rw [lhs_amo] at h
  simp only [amo] at h
  omega

theorem holds_amo_of {σ : ℕ → Bool} {base m k : ℕ}
    (h : ∀ k' < m, k' ≠ k → σ (base + k') = false) : (amo base m).Holds σ := by
  simp only [Holds]
  rw [lhs_amo]
  simp only [amo]
  suffices ∀ m', m' ≤ m → (m' ≤ k → ((List.range m').map fun j => (!σ (base + j)).toNat).sum = m') ∧
      m' ≤ ((List.range m').map fun j => (!σ (base + j)).toNat).sum + 1 by
    have := (this m le_rfl).2; omega
  intro m' hm'
  induction m' with
  | zero => simp
  | succ m' ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rcases lt_trichotomy m' k with hlt | rfl | hgt
    · simp [h m' (by omega) (by omega), ih₁ (by omega)]
    · constructor
      · intro; omega
      · have := ih₁ le_rfl; omega
    · simp [h m' (by omega) (by omega)]; omega

theorem holds_cS (σ : ℕ → Bool) (v : ℕ) :
    (cS v).Holds σ ↔ σ v = true ∧ σ (v + 1) = true ∧ σ (v + 2) = true ∧ σ (v + 3) = true := by
  simp only [cS, Holds, lhs, List.range_succ, List.range_zero, List.nil_append,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    termVal, Literal.eval_mk, Nat.add_zero]
  cases σ v <;> cases σ (v + 1) <;> cases σ (v + 2) <;> cases σ (v + 3) <;> simp

/-! ### Running the proof -/

/-- The checker state with the database `db` and the next number `m`, all else as at the start. -/
def state (db : List (ℕ × PBConstr)) (m : ℕ) : State :=
  { State.init I.formula none (some I.pres) with db := db, next := m }

/-- **The proof so far runs** from the formula to the database `db`: the numbers of `db` are
below the next one, its variables below the next free one, which is not a direct literal, and
`db` keeps the formula. -/
def Run (e : ProofLog) (db : List (ℕ × PBConstr)) : Prop :=
  runTop I.formula none (State.init I.formula none (some I.pres)) e.steps.reverse =
      some (I.state db e.next) ∧
    (∀ x ∈ db, x.1 < e.next) ∧ (∀ x ∈ db, ∀ v ∈ x.2.vars, v < e.var) ∧ I.M ≤ e.var ∧
    Sub (initDb I.formula) db

theorem Run.sub {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) :
    Sub (initDb I.formula) db := h.2.2.2.2

/-- **A step that is not a deletion runs** when it adds the constraint `c` at the next number,
by the Boolean emitter's `runTop_push_step`. -/
theorem Run.step {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {st : Step}
    (hst : ∀ ids, st ≠ .del ids) {c : PBConstr}
    (hr : runStep db e.next st = some ((e.next, c) :: db, e.next + 1))
    (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run (e.push [.step st] 1 0) ((e.next, c) :: db) ∧ Sub db ((e.next, c) :: db) := by
  have hs := sub_cons h.2.1 c
  obtain ⟨h1, h2, h3⟩ := Knapsack.Inst.runTop_push_step h.1 h.2.1 h.2.2.1 hst hr hv
  exact ⟨⟨h1, h2, h3, by simpa [ProofLog.push] using h.2.2.2.1, h.sub.trans hs⟩, hs⟩

/-- **A `pol` step runs.** -/
theorem Run.pol {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {ops : List PolOp}
    {c : PBConstr} (hp : polEval db ops [] = some [c]) (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run (e.push [.step (.pol ops)] 1 0) ((e.next, c) :: db) ∧ Sub db ((e.next, c) :: db) :=
  Run.step I h (by intro ids h; cases h) (by simp [runStep, hp]) hv

/-- **A `rup` step runs** when the checker accepts it. -/
theorem Run.rup {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {c : PBConstr}
    {hs : List Hint} (hr : rup db c hs = true) (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run (e.push [.step (.rup c hs)] 1 0) ((e.next, c.normalize) :: db) ∧
      Sub db ((e.next, c.normalize) :: db) :=
  Run.step I h (by intro ids h; cases h) (by simp [runStep, hr])
    fun v hv' => hv _ (mem_vars_of_mem_vars_normalize hv')

/-- The variables of the formula are direct literals. -/
theorem vars_formula : ∀ c ∈ I.formula, ∀ v ∈ c.vars, v < I.M := by
  intro c hc v hv
  have hW := I.wBase_le_M
  have hn := I.off_le_wBase (le_refl I.n)
  simp only [formula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩
  · simp only [linkW₁, PBConstr.vars, List.map_append, List.mem_append] at hv
    rcases hv with hv | hv
    · have := I.vars_terms hv; omega
    · have := vars_sTerms hv; simp only [M, pBase] at this ⊢; omega
  · simp only [linkW₂, PBConstr.vars, List.map_append, List.mem_append] at hv
    rcases hv with hv | hv
    · have := I.vars_terms hv; omega
    · have := vars_sTerms hv; simp only [M, pBase] at this ⊢; omega
  · simp only [linkP₁, PBConstr.vars, List.map_append, List.mem_append] at hv
    rcases hv with hv | hv
    · have := I.vars_terms hv; omega
    · have := vars_sTerms hv; simp only [M] at this ⊢; omega
  · simp only [linkP₂, PBConstr.vars, List.map_append, List.mem_append] at hv
    rcases hv with hv | hv
    · have := I.vars_terms hv; omega
    · have := vars_sTerms hv; simp only [M] at this ⊢; omega
  all_goals first
    | (simp only [alo, amo, PBConstr.vars, List.map_map, List.mem_map, List.mem_range,
        Function.comp_apply, termVar_mk] at hv
       obtain ⟨k, hk, rfl⟩ := hv
       simp only [M, pBase] at *
       omega)
    | (simp only [alo, amo, PBConstr.vars, List.map_map, List.mem_map, List.mem_range,
        Function.comp_apply, termVar_mk] at hv
       obtain ⟨k, hk, rfl⟩ := hv
       have := I.var_lt (i := I.n) hj hk
       simp only [var] at this
       omega)

theorem vars_initDb : ∀ x ∈ initDb I.formula, ∀ v ∈ x.2.vars, v < I.M := by
  intro x hx v hv
  simp only [initDb, List.mem_map] at hx
  obtain ⟨⟨c, i⟩, hci, rfl⟩ := hx
  exact I.vars_formula c (List.fst_mem_of_mem_zipIdx hci) v (mem_vars_of_mem_vars_normalize hv)

theorem length_formula : I.formula.length = 8 + 2 * I.n := by
  simp only [formula, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

private theorem find_zipIdx (L : List PBConstr) : ∀ (k m : ℕ), k ≤ m →
    (((L.zipIdx k).map fun e => (e.2 + 1, e.1.normalize)).find? (·.1 == m + 1)).map (·.2) =
      (L[m - k]?).map normalize := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro k m hkm
    rw [List.zipIdx_cons, List.map_cons, List.find?_cons]
    by_cases hk : k = m
    · subst hk; simp
    · have : (k + 1 == m + 1) = false := by simp; omega
      simp only [this]
      rw [ih (k + 1) m (by omega), show m - k = (m - (k + 1)) + 1 by omega]
      simp

theorem lookup_initDb (L : List PBConstr) (m : ℕ) :
    lookup (initDb L) (m + 1) = (L[m]?).map normalize := by
  simpa [lookup, initDb] using find_zipIdx L 0 m (Nat.zero_le m)

/-- The proof starts at the formula. -/
theorem run_init : I.Run ⟨[], I.start, I.M⟩ (initDb I.formula) := by
  refine ⟨?_, ?_, fun x hx v hv => I.vars_initDb x hx v hv, le_rfl, Sub.refl _⟩
  · simp only [List.reverse_nil, runTop_nil, state]
    congr 1
    simp only [State.init, start, length_formula]
    congr 1
    omega
  · intro x hx
    simp only [initDb, List.mem_map] at hx
    obtain ⟨⟨c, i⟩, hci, rfl⟩ := hx
    have := (List.mem_zipIdx_iff_getElem?.1 hci)
    have hi : i < I.formula.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : I.formula.length ≤ i)] at this
    rw [length_formula] at hi
    simp only [start]; omega

/-- **A reification by the next free variable runs**, for a satisfiable constraint over older
variables, by the Boolean emitter's `runTop_push_reify`. -/
theorem Run.reify {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {c : PBConstr}
    (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ) :
    I.Run (e.push (reify e.var c) 4 1)
        ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) ∧
      Sub db ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) := by
  obtain ⟨hrun, hid, hvar, hn, h0⟩ := h
  have hsub := Knapsack.Inst.sub_reify hid c
  have hfresh : (I.state db e.next).fresh e.var = true := by
    simp only [State.fresh, Bool.and_eq_true, List.all_eq_true, List.mem_append]
    refine ⟨fun x hx => ?_, ?_⟩
    · have : e.var ∉ x.2.vars := fun hm => by
        rcases hx with hx | hx
        · have := hvar x hx _ hm; omega
        · simp only [state, State.init] at hx
          have := I.vars_initDb x hx _ hm; omega
      simpa using this
    · simp [State.avoidsVar, state, State.init, pres]
      omega
  obtain ⟨r1, r2, r3⟩ := Knapsack.Inst.runTop_push_reify rfl hrun hid hvar hv hsat hfresh
  exact ⟨⟨r1, r2, r3, by simp [ProofLog.push]; omega, h0.trans hsub⟩, hsub⟩

theorem vars_of_lookup {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {k : ℕ}
    {c : PBConstr} (hk : lookup db k = some c) : ∀ v ∈ c.vars, v < e.var :=
  fun v hv => h.2.2.1 _ (mem_of_lookup hk) v hv

/-- A `pol` step adding two constraints of the database runs. -/
theorem Run.add {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {a b : ℕ}
    {c d : PBConstr} (ha : lookup db a = some c) (hb : lookup db b = some d) :
    I.Run (e.push [.step (.pol [.id a, .id b, .add])] 1 0) ((e.next, c.add d) :: db) ∧
      Sub db ((e.next, c.add d) :: db) :=
  Run.pol I h (polEval_add ha hb) fun v hv => (vars_add hv).elim
    (I.vars_of_lookup h ha v) (I.vars_of_lookup h hb v)

/-- The formula's constraint number `m + 1` is in the database. -/
theorem lookup_formula {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {m : ℕ}
    {c : PBConstr} (hm : I.formula[m]? = some c) : lookup db (m + 1) = some c.normalize :=
  by
  have := lookup_initDb I.formula m
  rw [hm, Option.map_some] at this
  exact Run.sub I h _ _ this

private theorem getElem?_flatMap_pair (a b : ℕ → PBConstr) : ∀ {n i : ℕ}, i < n →
    ((List.range n).flatMap fun j => [a j, b j])[2 * i]? = some (a i) ∧
      ((List.range n).flatMap fun j => [a j, b j])[2 * i + 1]? = some (b i)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hlen : ((List.range n).flatMap fun j => [a j, b j]).length = 2 * n := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]; ring
    rw [List.range_succ, List.flatMap_append]
    by_cases hi : i < n
    · obtain ⟨h1, h2⟩ := getElem?_flatMap_pair a b hi
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ⟨h1, h2⟩
    · have : i = n := by omega
      subst this
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      simp

theorem lookup_item {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {i : ℕ}
    (hi : i < I.n) :
    lookup db (aloId i) = some (alo (I.off i) (I.len i)).normalize ∧
      lookup db (amoId i) = some (amo (I.off i) (I.len i)).normalize := by
  obtain ⟨h1, h2⟩ := getElem?_flatMap_pair (fun j => alo (I.off j) (I.len j))
    (fun j => amo (I.off j) (I.len j)) hi
  rw [show aloId i = 8 + 2 * i + 1 by simp only [aloId]; omega,
    show amoId i = 9 + 2 * i + 1 by simp only [amoId]; omega]
  constructor
  · refine I.lookup_formula h (m := 8 + 2 * i) ?_
    rw [formula,
      List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simpa using h1
  · refine I.lookup_formula h (m := 9 + 2 * i) ?_
    rw [formula,
      List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simpa [show 9 + 2 * i - 8 = 2 * i + 1 by omega] using h2

theorem lookup_fixed {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) :
    lookup db 1 = some I.linkW₁.normalize ∧ lookup db 2 = some I.linkW₂.normalize ∧
      lookup db 3 = some I.linkP₁.normalize ∧ lookup db 4 = some I.linkP₂.normalize ∧
      lookup db 5 = some (alo I.wBase I.wDom.length).normalize ∧
      lookup db 6 = some (amo I.wBase I.wDom.length).normalize ∧
      lookup db 7 = some (alo I.pBase I.pDom.length).normalize ∧
      lookup db 8 = some (amo I.pBase I.pDom.length).normalize :=
  ⟨I.lookup_formula h (m := 0) rfl, I.lookup_formula h (m := 1) rfl,
    I.lookup_formula h (m := 2) rfl, I.lookup_formula h (m := 3) rfl,
    I.lookup_formula h (m := 4) rfl, I.lookup_formula h (m := 5) rfl,
    I.lookup_formula h (m := 6) rfl, I.lookup_formula h (m := 7) rfl⟩

/-- A reification by the next free variable runs, with the numbers of its halves. -/
theorem Run.reify' {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {c : PBConstr}
    (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ) :
    ∃ db', I.Run (e.push (VeriPB.reify e.var c) 4 1) db' ∧ Sub db db' ∧
      lookup db' (e.next + 1) = some (impl [(e.var, true)] c).normalize ∧
      lookup db' (e.next + 3) = some (impl [(e.var, false)] c.negate).normalize := by
  obtain ⟨h', s'⟩ := Run.reify I h hv hsat
  exact ⟨_, h', s', by simp (disch := omega) only [lookup_cons, ite_eq_right, ↓reduceIte],
    ((lookup_cons _ _ _ _).trans (ite_eq_left rfl))⟩

/-! ### Nodes -/

theorem dimS_le {i : ℕ} {st : St} (h : st.1 ≤ I.tot I.cw i ∧ st.2 ≤ I.tot I.cp i) (d : ℕ) :
    dimS st d ≤ I.tot (I.dimA d) i := by
  simp only [dimS, dimA]; split_ifs <;> simp [h.1, h.2]

theorem sat_cD {i : ℕ} {st : St} (h : st.1 ≤ I.tot I.cw i ∧ st.2 ≤ I.tot I.cp i) (d : ℕ) :
    ∃ σ, (I.cD i st d).Holds σ := by
  refine ⟨fun _ => dimPol d, ?_⟩
  rw [cD, holds_dimC', part_const]
  have := I.dimS_le h d
  split_ifs
  · exact this
  · exact Nat.sub_le _ _

theorem vars_cD {i : ℕ} {st : St} {d x : ℕ} (h : x ∈ (I.cD i st d).vars) : x < I.off i :=
  I.vars_dimC h

/-- **The facts about a node** of layer `i` in the database `db`, its variables below `V`. -/
structure NodeOk (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (u : Node) : Prop where
  /-- The state is within the totals. -/
  bnd : u.st.1 ≤ I.tot I.cw i ∧ u.st.2 ≤ I.tot I.cp i
  /-- The variables are extension variables. -/
  nv : I.M ≤ u.v
  /-- The variables are below `V`. -/
  lt : u.v + 4 < V
  /-- `z_d ⇒ …`. -/
  fw : ∀ d < 4, lookup db (u.fwd d) = some (impl [(u.z d, true)] (I.cD i u.st d)).normalize
  /-- `… ⇒ z_d`. -/
  bw : ∀ d < 4, lookup db (u.bwd d) = some (impl [(u.z d, false)] (I.cD i u.st d).negate).normalize
  /-- `S ⇒ …`. -/
  sf : lookup db (u.fwd 4) = some (impl [(u.S, true)] (cS u.v)).normalize
  /-- `… ⇒ S`. -/
  sb : lookup db (u.bwd 4) = some (impl [(u.S, false)] (cS u.v).negate).normalize

theorem NodeOk.mono {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {u : Node}
    (h : I.NodeOk i db V u) (hs : Sub db db') (hV : V ≤ V') : I.NodeOk i db' V' u :=
  ⟨h.bnd, h.nv, by have := h.lt; omega, fun d hd => hs _ _ (h.fw d hd),
    fun d hd => hs _ _ (h.bw d hd), hs _ _ h.sf, hs _ _ h.sb⟩

/-- **Creating a layer runs**, and gives nodes with their facts. -/
theorem mkLayer_spec {i : ℕ} (hi : i ≤ I.n) : ∀ (sts : List St) (e : ProofLog)
    (db : List (ℕ × PBConstr)), I.Run e db →
    (∀ st ∈ sts, st.1 ≤ I.tot I.cw i ∧ st.2 ≤ I.tot I.cp i) →
    ∃ db', I.Run (I.mkLayer i e sts).1 db' ∧ Sub db db' ∧
      (I.mkLayer i e sts).2.map (·.st) = sts ∧
      (∀ u ∈ (I.mkLayer i e sts).2, I.NodeOk i db' (I.mkLayer i e sts).1.var u) ∧
      e.var ≤ (I.mkLayer i e sts).1.var ∧ e.next ≤ (I.mkLayer i e sts).1.next
  | [], e, db, h, _ => ⟨db, h, Sub.refl _, rfl, by simp [mkLayer], by simp [mkLayer],
      by simp [mkLayer]⟩
  | st :: sts, e, db, h, hst => by
    have hb := hst st List.mem_cons_self
    have hn := h.2.2.2.1
    have hoff := I.off_le_wBase hi
    have hW := I.wBase_le_M
    have hcv : ∀ d, ∀ k, ∀ v ∈ (I.cD i st d).vars, v < e.var + k := fun d k v hv => by
      have := I.vars_cD hv; omega
    obtain ⟨d₁, h₁, s₁, f₁, b₁⟩ := Run.reify' I h (c := I.cD i st 0) (hcv 0 0) (I.sat_cD hb 0)
    obtain ⟨d₂, h₂, s₂, f₂, b₂⟩ := Run.reify' I h₁ (c := I.cD i st 1) (hcv 1 1) (I.sat_cD hb 1)
    obtain ⟨d₃, h₃, s₃, f₃, b₃⟩ := Run.reify' I h₂ (c := I.cD i st 2) (hcv 2 2) (I.sat_cD hb 2)
    obtain ⟨d₄, h₄, s₄, f₄, b₄⟩ := Run.reify' I h₃ (c := I.cD i st 3) (hcv 3 3) (I.sat_cD hb 3)
    obtain ⟨d₅, h₅, s₅, f₅, b₅⟩ := Run.reify' I h₄ (c := cS e.var)
      (fun v hv => by
        simp only [cS, PBConstr.vars, List.map_map, List.mem_map, List.mem_range,
          Function.comp_apply, termVar_mk] at hv
        obtain ⟨d, hd, rfl⟩ := hv
        simp only [ProofLog.push]; omega)
      ⟨fun _ => true, by simp [cS, Holds, lhs, termVal, List.range_succ]⟩
    simp only [ProofLog.push] at f₁ b₁ f₂ b₂ f₃ b₃ f₄ b₄ f₅ b₅ h₂ h₃ h₄ h₅
    have he : I.nodeSteps i (mkNode e st) = VeriPB.reify e.var (I.cD i st 0) ++
        VeriPB.reify (e.var + 1) (I.cD i st 1) ++ VeriPB.reify (e.var + 1 + 1) (I.cD i st 2) ++
        VeriPB.reify (e.var + 1 + 1 + 1) (I.cD i st 3) ++
        VeriPB.reify (e.var + 1 + 1 + 1 + 1) (cS e.var) := by
      simp [nodeSteps, mkNode, Node.z, Node.S]
    have hpush : e.push (I.nodeSteps i (mkNode e st)) 20 5 =
        ⟨(VeriPB.reify (e.var + 1 + 1 + 1 + 1) (cS e.var)).reverse ++
          ((VeriPB.reify (e.var + 1 + 1 + 1) (I.cD i st 3)).reverse ++
          ((VeriPB.reify (e.var + 1 + 1) (I.cD i st 2)).reverse ++
          ((VeriPB.reify (e.var + 1) (I.cD i st 1)).reverse ++
          ((VeriPB.reify e.var (I.cD i st 0)).reverse ++ e.steps)))),
          e.next + 4 + 4 + 4 + 4 + 4, e.var + 1 + 1 + 1 + 1 + 1⟩ := by
      rw [he]; simp [ProofLog.push]
    rw [← hpush] at h₅
    obtain ⟨db', hr, hs, hmap, hok, hv, hnx⟩ := mkLayer_spec hi sts _ _ h₅
      (fun s hs => hst s (List.mem_cons_of_mem _ hs))
    have hsall := s₂.trans (s₃.trans (s₄.trans (s₅.trans hs)))
    refine ⟨db', hr, s₁.trans hsall, ?_, ?_, ?_, ?_⟩
    · simp only [mkLayer, List.map_cons, hmap]; rfl
    · simp only [mkLayer, List.mem_cons]
      rintro u (rfl | hu)
      · have hv' : e.var + 5 ≤ (I.mkLayer i (e.push (I.nodeSteps i ⟨st, e.var, e.next⟩) 20 5)
            sts).1.var := le_trans (by simp [ProofLog.push]) hv
        -- Both halves of the reification of each partial state, at once.
        have hfb : ∀ d < 4, lookup db' (e.next + 4 * d + 1) =
              some (impl [(e.var + d, true)] (I.cD i st d)).normalize ∧
            lookup db' (e.next + 4 * d + 3) =
              some (impl [(e.var + d, false)] (I.cD i st d).negate).normalize := by
          intro d hd
          rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
          · exact ⟨hsall _ _ f₁, hsall _ _ b₁⟩
          · exact ⟨(s₃.trans (s₄.trans (s₅.trans hs))) _ _ (by simpa [Nat.add_assoc] using f₂),
              (s₃.trans (s₄.trans (s₅.trans hs))) _ _ (by simpa [Nat.add_assoc] using b₂)⟩
          · exact ⟨(s₄.trans (s₅.trans hs)) _ _ (by simpa [Nat.add_assoc] using f₃),
              (s₄.trans (s₅.trans hs)) _ _ (by simpa [Nat.add_assoc] using b₃)⟩
          · exact ⟨(s₅.trans hs) _ _ (by simpa [Nat.add_assoc] using f₄),
              (s₅.trans hs) _ _ (by simpa [Nat.add_assoc] using b₄)⟩
        refine ⟨hb, by simp only [mkNode]; omega, by simp only [mkNode]; omega,
          fun d hd => (hfb d hd).1, fun d hd => (hfb d hd).2, ?_, ?_⟩
        · simp only [Node.fwd, Node.S]
          exact hs _ _ (by simpa [mkNode, Nat.add_assoc] using f₅)
        · simp only [Node.bwd, Node.S]
          exact hs _ _ (by simpa [mkNode, Nat.add_assoc] using b₅)
      · exact hok u hu
    · simp only [mkLayer]; exact le_trans (by simp [ProofLog.push]) hv
    · simp only [mkLayer]; exact le_trans (by simp [ProofLog.push]) hnx

/-! ### Transitions -/

theorem dimA_le_rowTot {i k : ℕ} (hk : k < I.len i) (a : ℕ → ℕ → ℕ) : a i k ≤ I.rowTot a i := by
  rw [rowTot]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)

/-- **A partial state follows the transition**: if `u` of layer `i` is in its partial state `d` and
the assignment picks the position `k` of item `i`, the sum of the two halves puts the successor
`t` in its partial state `d`. -/
theorem dim_trans {i k d : ℕ} (hi : i < I.n) (hd : d < 4) {u t : Node} {db : List (ℕ × PBConstr)}
    {V : ℕ} (hu : I.NodeOk i db V u) (ht : I.NodeOk (i + 1) db V t)
    (hst : t.st = I.succ i u.st k) {σ : ℕ → Bool} (hp : I.Picks σ i k)
    (hA : ((impl [(u.z d, true)] (I.cD i u.st d)).normalize.add
      (impl [(t.z d, false)] (I.cD (i + 1) t.st d).negate).normalize).Holds σ)
    (hz : σ (u.z d) = true) : σ (t.z d) = true := by
  have hoff := I.off_le_wBase (show i + 1 ≤ I.n by omega)
  have hoff' := I.off_mono (Nat.le_add_right i 1)
  have hW := I.wBase_le_M
  have hun := hu.nv
  have htn := ht.nv
  have hub := I.dimS_le hu.bnd d
  have htb := I.dimS_le ht.bnd d
  have hrow := I.dimA_le_rowTot hp.1 (I.dimA d)
  have htot := I.tot_succ (I.dimA d) hi
  have hsd : dimS t.st d = dimS u.st d + I.dimA d i k := by
    rw [hst]; simp only [dimS, succ, dimA]; split_ifs <;> rfl
  simp only [cD] at hA
  cases hpol : dimPol d
  · have hδ := I.part_off_succ σ (I.dimA d) false hi
    have hrp := I.rowPart_false hp (I.dimA d)
    simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hA
    exact trans_gen (by simp only [Node.z]; omega) (by simp only [Node.z]; omega) hδ
      (by simp only [tot_eq] at htot hub hsd ⊢; omega) (Nat.sub_le _ _) hA hz
  · have hδ := I.part_off_succ σ (I.dimA d) true hi
    rw [I.rowPart_true hp] at hδ
    simp only [hpol, ↓reduceIte] at hA
    exact trans_gen (by simp only [Node.z]; omega) (by simp only [Node.z]; omega) hδ
      (by omega) htb hA hz

/-- The literals that make the other positions of item `i` false. -/
def othersFalse (i k : ℕ) : List (Literal ℕ) :=
  ((List.range (I.len i)).filter (· != k)).map fun k' => (I.var i k', false)

theorem picks_of {σ : ℕ → Bool} {i k : ℕ} (hk : k < I.len i) (h1 : σ (I.var i k) = true)
    (h2 : Consistent σ (I.othersFalse i k)) : I.Picks σ i k :=
  ⟨hk, h1, fun k' hk' hne => by
    have := h2 (I.var i k', false)
      (List.mem_map.2 ⟨k', by simp [hk', hne], rfl⟩)
    simpa using this⟩

theorem consistent_othersFalse {σ : ℕ → Bool} {i k : ℕ} (hk : k < I.len i)
    (hamo : (amo (I.off i) (I.len i)).Holds σ) (h1 : σ (I.var i k) = true) :
    Consistent σ (I.othersFalse i k) := by
  intro l hl
  simp only [othersFalse, List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] at hl
  obtain ⟨k', ⟨hk', hne⟩, rfl⟩ := hl
  have := eq_false_of_amo (base := I.off i) hamo hk h1 hk' hne
  simpa [var] using this

theorem nodeSteps_vars {i : ℕ} {u : Node} {db : List (ℕ × PBConstr)} {V : ℕ}
    (hu : I.NodeOk i db V u) : u.S < V := by
  have := hu.lt; simp only [Node.S]; omega

/-- One RUP step unfolding a node's `S ⇒ z₀ ∧ z₁ ∧ z₂ ∧ z₃` implication. -/
private theorem rupOk_node_fwd {db : List (ℕ × PBConstr)} {neg : PBConstr} {u : Node}
    {hs : List Hint} {K : List (Literal ℕ)}
    (hsf : lookup db (u.fwd 4) = some (impl [(u.S, true)] (cS u.v)).normalize)
    (hS : (u.S, true) ∈ K)
    (hrest : RupOk db neg hs
      ([(u.z 0, true), (u.z 1, true), (u.z 2, true), (u.z 3, true)] ++ K)) :
    RupOk db neg (.id (u.fwd 4) :: hs) K :=
  Knapsack.Inst.RupOk.id_imp hsf (nodup_termVar_normalize _) (fun σ hσ hc' => by
    rw [holds_normalize, holds_impl] at hc'
    have := (holds_cS σ _).1 (hc' (by simp [lit_of hσ hS]))
    simp only [Node.z, Nat.add_zero]
    simp [Consistent, this]) hrest

/-- Close a RUP derivation by conflict against `z₀ ∧ z₁ ∧ z₂ ∧ z₃ ⇒ S`. -/
private theorem rupOk_node_bwd_conflict {db : List (ℕ × PBConstr)} {neg : PBConstr} {t : Node}
    {hs : List Hint} {K : List (Literal ℕ)}
    (hsb : lookup db (t.bwd 4) = some (impl [(t.S, false)] (cS t.v).negate).normalize)
    (h0 : (t.z 0, true) ∈ K) (h1 : (t.z 1, true) ∈ K) (h2 : (t.z 2, true) ∈ K)
    (h3 : (t.z 3, true) ∈ K) (hS : (t.S, false) ∈ K) :
    RupOk db neg (.id (t.bwd 4) :: hs) K :=
  Knapsack.Inst.RupOk.id_conflict hsb (nodup_termVar_normalize _) fun σ hσ hc' => by
    rw [holds_normalize, holds_impl_neg_negate] at hc'
    have ha := hc' ((holds_cS σ _).2 ⟨lit_of hσ h0, lit_of hσ h1, lit_of hσ h2, lit_of hσ h3⟩)
    have hb := lit_of hσ hS
    simp only [Node.S] at ha hb
    simp [ha] at hb

/-- **A transition runs**: from a node `u` of layer `i` by the position `k` of item `i` to its
successor `t`, the four additions and the RUP step derive `S_u ∧ [xᵢ = v] ⇒ S_t`. -/
theorem trSteps_spec {i k : ℕ} (hi : i < I.n) (hk : k < I.len i) {e : ProofLog}
    {db : List (ℕ × PBConstr)} (h : I.Run e db) {u t : Node} (hu : I.NodeOk i db e.var u)
    (ht : I.NodeOk (i + 1) db e.var t) (hst : t.st = I.succ i u.st k) :
    ∃ db', I.Run (e.push (I.trSteps i k u t e) 5 0) db' ∧ Sub db db' ∧
      lookup db' (e.next + 4) = some (I.trClause i k u t).normalize := by
  obtain ⟨h₁, s₁⟩ := Run.add I h (hu.fw 0 (by omega)) (ht.bw 0 (by omega))
  obtain ⟨h₂, s₂⟩ := Run.add I h₁ (s₁ _ _ (hu.fw 1 (by omega))) (s₁ _ _ (ht.bw 1 (by omega)))
  obtain ⟨h₃, s₃⟩ := Run.add I h₂ (s₂ _ _ (s₁ _ _ (hu.fw 2 (by omega))))
    (s₂ _ _ (s₁ _ _ (ht.bw 2 (by omega))))
  obtain ⟨h₄, s₄⟩ := Run.add I h₃ (s₃ _ _ (s₂ _ _ (s₁ _ _ (hu.fw 3 (by omega)))))
    (s₃ _ _ (s₂ _ _ (s₁ _ _ (ht.bw 3 (by omega)))))
  simp only [ProofLog.push] at h₂ h₃ h₄ s₂ s₃ s₄
  set c := fun d => (impl [(u.z d, true)] (I.cD i u.st d)).normalize.add
    (impl [(t.z d, false)] (I.cD (i + 1) t.st d).negate).normalize with hc
  set db₄ := (e.next + 1 + 1 + 1, c 3) :: (e.next + 1 + 1, c 2) :: (e.next + 1, c 1) ::
    (e.next, c 0) :: db with hdb₄
  have hl : ∀ d < 4, lookup db₄ (e.next + d) = some (c d) := by
    intro d hd
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [hdb₄, lookup_cons, ite_eq_right, ↓reduceIte, Nat.add_zero]
  have hsub : Sub db db₄ := s₁.trans (s₂.trans (s₃.trans s₄))
  have hamo := (I.lookup_item h hi).2
  have hr : rup db₄ (I.trClause i k u t) [.neg, .id (amoId i), .id (u.fwd 4), .id e.next,
      .id (e.next + 1), .id (e.next + 2), .id (e.next + 3), .id (t.bwd 4)] = true := by
    refine rup_clause ?_
    simp only [List.map_cons, List.map_nil, Std.Sat.Literal.negate,
      Bool.not_false, Bool.not_true, List.append_nil]
    refine Knapsack.Inst.RupOk.id_imp (L := I.othersFalse i k) (hsub _ _ hamo)
      (nodup_termVar_normalize _) ?_ ?_
    · intro σ hσ hc'
      rw [holds_normalize] at hc'
      exact I.consistent_othersFalse hk hc' (lit_of hσ (by simp))
    refine rupOk_node_fwd (hsub _ _ hu.sf) (by simp) ?_
    have hpk : ∀ σ, Consistent σ ([(u.z 0, true), (u.z 1, true), (u.z 2, true), (u.z 3, true)] ++
        (I.othersFalse i k ++ [(u.S, true), (I.var i k, true), (t.S, false)])) → I.Picks σ i k :=
      fun σ hσ => I.picks_of hk (lit_of hσ (by simp)) (fun l hl => hσ l (by simp [hl]))
    have hstep : ∀ d < 4, ∀ σ, Consistent σ ([(u.z 0, true), (u.z 1, true), (u.z 2, true),
        (u.z 3, true)] ++ (I.othersFalse i k ++ [(u.S, true), (I.var i k, true), (t.S, false)])) →
        (c d).Holds σ → σ (t.z d) = true := fun d hd σ hσ hcd =>
      I.dim_trans hi hd hu ht hst (hpk σ hσ) hcd (lit_of hσ (by
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;> simp))
    have hone : ∀ d < 4, ∀ σ, Consistent σ ([(u.z 0, true), (u.z 1, true), (u.z 2, true),
        (u.z 3, true)] ++ (I.othersFalse i k ++ [(u.S, true), (I.var i k, true), (t.S, false)])) →
        (c d).Holds σ → Consistent σ [(t.z d, true)] := fun d hd σ hσ hcd l hl => by
      simp only [List.mem_singleton] at hl
      subst hl
      simpa using hstep d hd σ hσ hcd
    refine Knapsack.Inst.RupOk.id_imp (L := [(t.z 0, true)])
      (by have := hl 0 (by omega); rwa [Nat.add_zero] at this)
      (nodup_termVar_normalize _) (hone 0 (by omega)) ?_
    refine Knapsack.Inst.RupOk.id_imp (L := [(t.z 1, true)]) (hl 1 (by omega))
      (nodup_termVar_normalize _) (fun σ hσ => hone 1 (by omega) σ (consistent_append.1 hσ).2) ?_
    refine Knapsack.Inst.RupOk.id_imp (L := [(t.z 2, true)]) (hl 2 (by omega))
      (nodup_termVar_normalize _) (fun σ hσ => hone 2 (by omega) σ
        (consistent_append.1 (consistent_append.1 hσ).2).2) ?_
    refine Knapsack.Inst.RupOk.id_imp (L := [(t.z 3, true)]) (hl 3 (by omega))
      (nodup_termVar_normalize _) (fun σ hσ => hone 3 (by omega) σ
        (consistent_append.1 (consistent_append.1 (consistent_append.1 hσ).2).2).2) ?_
    exact rupOk_node_bwd_conflict (hsub _ _ ht.sb) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hM := h.2.2.2.1
  have hvar : I.var i k < I.M := by
    have := I.var_lt (i := I.n) hi hk
    have := I.wBase_le_M
    simp only [wBase] at *; omega
  obtain ⟨h₅, s₅⟩ := Run.rup I h₄ hr (fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact I.nodeSteps_vars hu
    · simp only; omega
    · exact I.nodeSteps_vars ht)
  refine ⟨_, ?_, hsub.trans s₅, ?_⟩
  · simp only [ProofLog.push] at h₅ ⊢
    convert h₅ using 2
    simp [trSteps]
  · simp [show e.next + 1 + 1 + 1 + 1 = e.next + 4 by omega, lookup_cons]

theorem tgt_spec {L : List Node} {st : St} (h : ∃ t ∈ L, t.st = st) :
    tgt L st ∈ L ∧ (tgt L st).st = st := by
  obtain ⟨y, hy, hf, hst⟩ := DynamicProgramming.find?_of_mem_map (List.mem_map.2 h)
  simpa [tgt, hf] using ⟨hy, hst⟩

theorem mem_livePos {D : Dom} {k : ℕ} : k ∈ livePos D ↔ k < D.length ∧ dlive D k = true := by
  simp [livePos]

/-- The facts about a transition out of `u` into `L'`. -/
def TrOk (i : ℕ) (db : List (ℕ × PBConstr)) (L' : List Node) (u : Node) (x : Tr) : Prop :=
  x.tgt ∈ L' ∧ x.tgt.st = I.succ i u.st x.pos ∧ x.pos < I.len i ∧
    lookup db x.id = some (I.trClause i x.pos u x.tgt).normalize

theorem trans1_spec {i : ℕ} (hi : i < I.n) {L' : List Node} {u : Node}
    (ks : List ℕ) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : I.Run e db)
    (hu : I.NodeOk i db e.var u) (hL' : ∀ t ∈ L', I.NodeOk (i + 1) db e.var t)
    (hks : ∀ k ∈ ks, k < I.len i ∧ ∃ t ∈ L', t.st = I.succ i u.st k) :
    ∃ db', I.Run (I.trans1 i L' u e ks).1 db' ∧ Sub db db' ∧
      (I.trans1 i L' u e ks).2.map (·.pos) = ks ∧
      (∀ x ∈ (I.trans1 i L' u e ks).2, I.TrOk i db' L' u x) ∧
      (I.trans1 i L' u e ks).1.var = e.var := by
  have hres := emitMap_spec (f := I.trans1 i L' u)
    (step := fun e k => let t := tgt L' (I.succ i u.st k);
      (e.push (I.trSteps i k u t e) 5 0, ⟨k, t, e.next + 4⟩))
    (key := Tr.pos) (keyIn := id)
    (ElemOk := fun db V k => I.NodeOk i db V u ∧ (∀ t ∈ L', I.NodeOk (i + 1) db V t) ∧
      k < I.len i ∧ ∃ t ∈ L', t.st = I.succ i u.st k)
    (OutOk := fun db _ x => I.TrOk i db L' u x)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s ⟨hu', hL'', hk⟩ => ⟨hu'.mono I s le_rfl, fun t ht => (hL'' t ht).mono I s le_rfl, hk⟩)
    (fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, s _ _ h4⟩)
    (fun {e' db' k} hr ⟨hu', hL'', hk, hcov⟩ => by
      obtain ⟨htm, hts⟩ := tgt_spec hcov
      obtain ⟨db₁, h₁, s₁, hl₁⟩ := I.trSteps_spec hi hk hr hu' (hL'' _ htm) hts
      exact ⟨db₁, h₁, s₁, rfl, ⟨htm, hts, hk, hl₁⟩, by simp [ProofLog.push]⟩)
    ks e db h (fun k hk => ⟨hu, hL', hks k hk⟩)
  simpa only [List.map_id] using hres

/-- **The facts about the transitions out of a node** of layer `i` into the layer `L'`. -/
structure OutOk (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (L' : List Node) (o : Out) : Prop where
  /-- The node's facts. -/
  u : I.NodeOk i db V o.u
  /-- The positions. -/
  pos : o.tr.map (·.pos) = livePos (I.dom i)
  /-- The transitions' facts. -/
  tr : ∀ x ∈ o.tr, I.TrOk i db L' o.u x
  /-- `S ∧ D ⇒ ⋁ S'`. -/
  succ : lookup db o.succ = some (I.succClause i o.u o.tr).normalize

theorem OutOk.mono {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ}
    {L' : List Node} {o : Out} (h : I.OutOk i db V L' o) (hs : Sub db db') (hV : V ≤ V') :
    I.OutOk i db' V' L' o :=
  ⟨h.u.mono I hs hV, h.pos, fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := h.tr x hx
    exact ⟨h1, h2, h3, hs _ _ h4⟩, hs _ _ h.succ⟩

theorem holds_trClause {σ : ℕ → Bool} {i k : ℕ} {u t : Node} :
    (I.trClause i k u t).normalize.Holds σ ↔
      (σ u.S = true → σ (I.var i k) = true → σ t.S = true) := by
  rw [holds_normalize, trClause, holds_clause]
  cases hu : σ u.S <;> cases hi : σ (I.var i k) <;> cases ht : σ t.S <;> simp [hu, hi, ht]

theorem mem_negItem {i : ℕ} {l : Literal ℕ} :
    l ∈ I.negItem i ↔ ∃ k < I.len i, dlive (I.dom i) k = false ∧ l = (I.var i k, true) := by
  simp only [negItem, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    by_cases hl : dlive (I.dom i) k = true
    · simp [hl] at h
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨k, hk, by simpa using hl, h.symm⟩
  · rintro ⟨k, hk, hl, rfl⟩
    exact ⟨k, hk, by simp [hl]⟩

/-- **A node's transitions run**, then `S_u ∧ D ⇒ ⋁ S_t` by RUP. -/
theorem transOut_spec {i : ℕ} (hi : i < I.n) {L' : List Node} {e : ProofLog}
    {db : List (ℕ × PBConstr)} (h : I.Run e db) {u : Node} (hu : I.NodeOk i db e.var u)
    (hL' : ∀ t ∈ L', I.NodeOk (i + 1) db e.var t)
    (hks : ∀ k ∈ livePos (I.dom i), ∃ t ∈ L', t.st = I.succ i u.st k) :
    ∃ db', I.Run (I.transOut i L' e u).1 db' ∧ Sub db db' ∧
      (I.transOut i L' e u).2.u = u ∧
      I.OutOk i db' (I.transOut i L' e u).1.var L' (I.transOut i L' e u).2 ∧
      (I.transOut i L' e u).1.var = e.var := by
  obtain ⟨db₁, h₁, s₁, hmap, hall, hv⟩ := I.trans1_spec hi (livePos (I.dom i)) e db h hu hL'
    (fun k hk => ⟨(mem_livePos.1 hk).1, hks k hk⟩)
  have hvo : (I.transOut i L' e u).1.var = e.var := by
    simp only [transOut, ProofLog.push, Nat.add_zero]; exact hv
  set r := I.trans1 i L' u e (livePos (I.dom i)) with hr
  have hrup : rup db₁ (I.succClause i u r.2) (.neg :: r.2.map (fun x => .id x.id) ++
      [.id (aloId i)]) = true := by
    refine rup_clause ?_
    set K := ((u.S, false) :: I.negItem i ++ r.2.map fun x => (x.tgt.S, true)).map
      Std.Sat.Literal.negate ++ [] with hK
    have hSK : (u.S, true) ∈ K := by simp [hK, Std.Sat.Literal.negate]
    have hTK : ∀ x ∈ r.2, (x.tgt.S, false) ∈ K := fun x hx =>
      List.mem_append_left _ (List.mem_map.2 ⟨(x.tgt.S, true), List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)), rfl⟩)
    have := Knapsack.Inst.RupOk.id_imps (neg := (I.succClause i u r.2).negate)
      (rest := [.id (aloId i)]) r.2 Tr.id (fun x => (I.var i x.pos, false))
      (K₀ := K) (fun _ hl => hl) (fun x hx => by
        obtain ⟨-, -, -, hl⟩ := hall x hx
        refine ⟨_, hl, fun σ hσ hc => ?_⟩
        have h1 := I.holds_trClause.1 hc (lit_of hσ hSK)
        have h2 := lit_of hσ (hTK x hx)
        by_contra hne
        simp only [Literal.eval_mk] at hne ⊢
        simp_all) ?_
    · exact this
    · refine Knapsack.Inst.RupOk.id_conflict ((I.lookup_item h₁ hi).1) (nodup_termVar_normalize _)
        fun σ hσ hc => ?_
      rw [holds_normalize, holds_alo] at hc
      obtain ⟨k, hk, hσk⟩ := hc
      by_cases hl : dlive (I.dom i) k = true
      · have hkm : k ∈ r.2.map (·.pos) := by rw [hmap]; exact mem_livePos.2 ⟨hk, hl⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hkm
        have := lit_of hσ (v := I.var i x.pos) (b := false)
          (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩))
        simp [var] at this; simp [this] at hσk
      · have hm : (I.var i k, false) ∈ K :=
          List.mem_append_left _ (List.mem_map.2 ⟨(I.var i k, true), List.mem_cons_of_mem _
            (List.mem_append_left _ (I.mem_negItem.2 ⟨k, hk, by simpa using hl, rfl⟩)), rfl⟩)
        have := lit_of hσ (v := I.var i k) (b := false) (List.mem_append_right _ hm)
        simp [var] at this; simp [this] at hσk
  obtain ⟨h₂, s₂⟩ := Run.rup I h₁ hrup (fun v hv' => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv'
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hl
    rw [hv]
    rcases hl with (rfl | hl) | ⟨x, hx, rfl⟩
    · exact I.nodeSteps_vars hu
    · obtain ⟨k, hk, -, rfl⟩ := I.mem_negItem.1 hl
      have := I.var_lt (i := I.n) hi hk
      have := I.wBase_le_M
      have := h.2.2.2.1
      simp only [wBase] at *; omega
    · exact I.nodeSteps_vars (hL' _ (hall x hx).1))
  refine ⟨_, h₂, s₁.trans s₂, rfl, ⟨hu.mono I (s₁.trans s₂) hvo.ge, hmap, fun x hx => ?_, ?_⟩,
    hvo⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hall x hx
    exact ⟨h1, h2, h3, s₂ _ _ h4⟩
  · exact (lookup_cons _ _ _ _).trans (ite_eq_left rfl)

theorem trans_spec {i : ℕ} (hi : i < I.n) {L' : List Node}
    (L : List Node) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : I.Run e db)
    (hL : ∀ u ∈ L, I.NodeOk i db e.var u) (hL' : ∀ t ∈ L', I.NodeOk (i + 1) db e.var t)
    (hs : ∀ u ∈ L, ∀ k ∈ livePos (I.dom i), ∃ t ∈ L', t.st = I.succ i u.st k) :
    ∃ db', I.Run (I.trans i L' e L).1 db' ∧ Sub db db' ∧
      (I.trans i L' e L).2.map (·.u) = L ∧
      (∀ o ∈ (I.trans i L' e L).2, I.OutOk i db' (I.trans i L' e L).1.var L' o) ∧
      (I.trans i L' e L).1.var = e.var := by
  have hres := emitMap_spec (f := I.trans i L') (step := I.transOut i L')
    (key := Out.u) (keyIn := id)
    (ElemOk := fun db V u => I.NodeOk i db V u ∧ (∀ t ∈ L', I.NodeOk (i + 1) db V t) ∧
      ∀ k ∈ livePos (I.dom i), ∃ t ∈ L', t.st = I.succ i u.st k)
    (OutOk := fun db V o => I.OutOk i db V L' o)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s he => ⟨he.1.mono I s le_rfl, fun t ht => (he.2.1 t ht).mono I s le_rfl, he.2.2⟩)
    (fun s ho => ho.mono I s le_rfl)
    (fun hr he => I.transOut_spec hi hr he.1 he.2.1 he.2.2)
    L e db h (fun u hu => ⟨hL u hu, hL', hs u hu⟩)
  simpa only [List.map_id] using hres

/-! ### The antecedent and the layers -/

theorem vars_antecedent {l : Literal ℕ} (h : l ∈ I.antecedent) : l.1 < I.M := by
  have hW := I.wBase_le_M
  simp only [antecedent, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_range] at h
  rcases h with (⟨j, hj, k, hk, hl⟩ | ⟨k, hk, hl⟩) | ⟨k, hk, hl⟩ <;>
    split_ifs at hl <;> cases hl
  · have := I.var_lt (i := I.n) hj hk; simp only [wBase] at *; omega
  · simp only [M, pBase] at *; omega
  · simp only [M] at *; omega

theorem mem_nextL {i : ℕ} {L : List St} {t : St} :
    t ∈ I.nextL i L ↔ ∃ st ∈ L, ∃ k ∈ livePos (I.dom i), t = I.succ i st k := by
  simp only [nextL, List.mem_dedup, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨st, hst, k, hk, rfl⟩; exact ⟨st, hst, k, hk, rfl⟩
  · rintro ⟨st, hst, k, hk, rfl⟩; exact ⟨st, hst, k, hk, rfl⟩

theorem le_tot_of_mem_lay : ∀ {i : ℕ} {st : St}, i ≤ I.n → st ∈ I.lay i →
    st.1 ≤ I.tot I.cw i ∧ st.2 ≤ I.tot I.cp i
  | 0, st, _, h => by simp only [lay, List.mem_singleton] at h; subst h; simp
  | i + 1, st, hi, h => by
    obtain ⟨s, hs, k, hk, rfl⟩ := I.mem_nextL.1 h
    have := le_tot_of_mem_lay (by omega) hs
    have hk := (mem_livePos.1 hk).1
    rw [I.tot_succ _ (by omega), I.tot_succ _ (by omega)]
    have := I.dimA_le_rowTot hk I.cw
    have := I.dimA_le_rowTot hk I.cp
    simp only [succ]; omega

/-- Under the antecedent and the falsity of every node of `L'`, the clause `S_u ∧ D ⇒ ⋁ S_t`
of a node whose targets are in `L'` makes `S_u` false. -/
theorem succ_false {i : ℕ} (hi : i < I.n) {o : Out} {σ : ℕ → Bool}
    {K : List (Literal ℕ)} (hD : ∀ l ∈ I.antecedent, l ∈ K)
    (hL' : ∀ x ∈ o.tr, (x.tgt.S, false) ∈ K) (hσ : Consistent σ K)
    (hc : (I.succClause i o.u o.tr).normalize.Holds σ) : σ o.u.S = false := by
  rw [holds_normalize, succClause, holds_clause] at hc
  obtain ⟨l, hl, hev⟩ := hc
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hl
  rcases hl with (rfl | hl) | ⟨x, hx, rfl⟩
  · simpa using hev
  · obtain ⟨k, hk, hlv, rfl⟩ := I.mem_negItem.1 hl
    have hmem : (I.var i k, false) ∈ I.antecedent := by
      simp only [antecedent, List.mem_append, List.mem_flatMap, List.mem_filterMap,
        List.mem_range]
      exact .inl (.inl ⟨i, hi, k, hk, by simp [hlv]⟩)
    have := lit_of hσ (hD _ hmem)
    simp [this] at hev
  · have := lit_of hσ (hL' x hx)
    simp [this] at hev

/-- **The at-least-one constraint of the next layer runs.** -/
theorem rup_alo {i : ℕ} (hi : i < I.n) {db : List (ℕ × PBConstr)} {V : ℕ}
    {L L' : List Node} {outs : List Out} {a : ℕ} (hmap : outs.map (·.u) = L)
    (houts : ∀ o ∈ outs, I.OutOk i db V L' o)
    (halo : lookup db a = some (I.aloClause L).normalize) :
    rup db (I.aloClause L') (.neg :: outs.map (fun o => .id o.succ) ++ [.id a]) = true :=
  rup_alo_clause Node.S Out.u Out.succ hmap
    (fun o ho => ⟨_, (houts o ho).succ, fun _ hσ hc => I.succ_false hi
      (fun _ hl => List.mem_append_left _ hl)
      (fun _ hx => List.mem_append_right _ (List.mem_map.2 ⟨_, ((houts o ho).tr _ hx).1, rfl⟩))
      hσ hc⟩)
    halo

/-- **The facts about a layer** `i` of the forward pass. -/
structure LayOk (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (r : Layer) : Prop where
  /-- The index. -/
  idx : r.i = i
  /-- The states are those of the layer. -/
  lay : r.nodes.map (·.st) = I.lay i
  /-- The nodes' facts. -/
  nodes : ∀ u ∈ r.nodes, I.NodeOk i db V u
  /-- The at-least-one constraint. -/
  alo : lookup db r.alo = some (I.aloClause r.nodes).normalize

theorem LayOk.mono {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ}
    {r : Layer} (h : I.LayOk i db V r) (hs : Sub db db') (hV : V ≤ V') :
    I.LayOk i db' V' r :=
  ⟨h.idx, h.lay, fun u hu => (h.nodes u hu).mono I hs hV, hs _ _ h.alo⟩

/-- **The layers before layer `j`**, latest first, the nodes of layer `j` being `L'`: each with
its facts and its transitions into the layer after it. -/
def Chain (db : List (ℕ × PBConstr)) (V : ℕ) : ℕ → List Node → List Layer → Prop
  | _, _, [] => True
  | j, L', r :: rs => r.i + 1 = j ∧ I.LayOk r.i db V r ∧ r.outs.map (·.u) = r.nodes ∧
      (∀ o ∈ r.outs, I.OutOk r.i db V L' o) ∧ Chain db V r.i r.nodes rs

theorem Chain.mono {db db' : List (ℕ × PBConstr)} {V V' : ℕ} (hs : Sub db db')
    (hV : V ≤ V') : ∀ {j : ℕ} {L' : List Node} {rs : List Layer}, I.Chain db V j L' rs →
      I.Chain db' V' j L' rs
  | _, _, [], _ => trivial
  | _, _, _ :: _, ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2.mono I hs hV, h3, fun o ho => (h4 o ho).mono I hs hV, Chain.mono hs hV h5⟩

/-- **The forward pass runs**: from layer `i`, the layers `i + 1, …, n` with their transitions and
at-least-one constraints. -/
theorem fwd_spec : ∀ (k i : ℕ) (e : ProofLog) (L : List Node) (a : ℕ)
    (recs : List Layer) (db : List (ℕ × PBConstr)), i + k = I.n → I.Run e db →
    I.LayOk i db e.var ⟨i, L, [], a⟩ → I.Chain db e.var i L recs →
    recs.map (·.i) = (List.range i).reverse →
    ∃ db', I.Run (I.fwd k i e L a recs).1 db' ∧ Sub db db' ∧
      ∃ rn rs, (I.fwd k i e L a recs).2 = rn :: rs ∧
        I.LayOk I.n db' (I.fwd k i e L a recs).1.var rn ∧
        I.Chain db' (I.fwd k i e L a recs).1.var I.n rn.nodes rs ∧
        rs.map (·.i) = (List.range I.n).reverse
  | 0, i, e, L, a, recs, db, hk, h, hL, hc, hidx => by
    simp only [Nat.add_zero] at hk
    subst hk
    exact ⟨db, h, Sub.refl _, _, recs, rfl, hL, hc, hidx⟩
  | k + 1, i, e, L, a, recs, db, hk, h, hL, hc, hidx => by
    have hi : i < I.n := by omega
    have hLl : L.map (·.st) = I.lay i := hL.lay
    obtain ⟨db₁, h₁, s₁, hmap₁, hok₁, hv₁, -⟩ := I.mkLayer_spec (i := i + 1) (by omega)
      (I.nextL i (L.map (·.st))) e db h (fun st hst => by
        rw [hLl] at hst; exact I.le_tot_of_mem_lay (i := i + 1) (by omega) hst)
    set r₁ := I.mkLayer (i + 1) e (I.nextL i (L.map (·.st))) with hr₁
    have hlay₁ : r₁.2.map (·.st) = I.lay (i + 1) := by rw [hmap₁, hLl]; rfl
    obtain ⟨db₂, h₂, s₂, hmap₂, hok₂, hv₂⟩ := I.trans_spec hi L r₁.1 db₁ h₁
      (fun u hu => (hL.nodes u hu).mono I s₁ hv₁)
      hok₁ (fun u hu k hk => by
        have : I.succ i u.st k ∈ r₁.2.map (·.st) := by
          rw [hmap₁]; exact I.mem_nextL.2 ⟨u.st, List.mem_map_of_mem hu, k, hk, rfl⟩
        obtain ⟨t, ht, hts⟩ := List.mem_map.1 this
        exact ⟨t, ht, hts⟩)
    set r₂ := I.trans i r₁.2 r₁.1 L with hr₂
    have hrup := I.rup_alo hi hmap₂ hok₂ (s₂ _ _ (s₁ _ _ hL.alo))
    obtain ⟨h₃, s₃⟩ := Run.rup I h₂ hrup (fun _ hv => vars_clause_append
      (fun _ hl => by have := I.vars_antecedent hl; have := h₂.2.2.2.1; omega)
      (fun _ hl => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
        rw [hv₂]; exact I.nodeSteps_vars (hok₁ t ht)) hv)
    have hV : r₁.1.var ≤ (r₂.1.push [.step (.rup (I.aloClause r₁.2)
        (.neg :: r₂.2.map (fun o => .id o.succ) ++ [.id a]))] 1 0).var := by
      simp [ProofLog.push, hv₂]
    have hs := s₁.trans (s₂.trans s₃)
    obtain ⟨db', h', s', rest⟩ := fwd_spec k (i + 1) _ r₁.2 r₂.1.next
      (⟨i, L, r₂.2, a⟩ :: recs) _ (by omega) h₃
      ⟨rfl, hlay₁, fun u hu => (hok₁ u hu).mono I (s₂.trans s₃) hV,
        ((lookup_cons _ _ _ _).trans (ite_eq_left rfl))⟩
      ⟨rfl, ⟨rfl, hLl, fun u hu => (hL.nodes u hu).mono I hs (le_trans hv₁ hV), hs _ _ hL.alo⟩,
        hmap₂, fun o ho => (hok₂ o ho).mono I s₃ (by rw [hv₂]; exact hV),
        hc.mono I hs (le_trans hv₁ hV)⟩
      (by simp [List.range_succ, hidx])
    exact ⟨db', h', s₁.trans (s₂.trans (s₃.trans s')), rest⟩

/-- **The forward pass from the start runs.** -/
theorem forward_spec :
    ∃ db, I.Run I.forward.1 db ∧ ∃ rn rs, I.forward.2 = rn :: rs ∧
      I.LayOk I.n db I.forward.1.var rn ∧
      I.Chain db I.forward.1.var I.n rn.nodes rs ∧
      rs.map (·.i) = (List.range I.n).reverse := by
  obtain ⟨db₁, h₀, s₀, hmap₀, hok₀, hv₀, -⟩ := I.mkLayer_spec (i := 0) (Nat.zero_le _)
    (I.lay 0) ⟨[], I.start, I.M⟩ _ I.run_init (fun st hst =>
      I.le_tot_of_mem_lay (Nat.zero_le _) hst)
  set r₀ := I.mkLayer 0 ⟨[], I.start, I.M⟩ (I.lay 0) with hr₀
  obtain ⟨u₀, hu₀, hst₀⟩ := List.map_eq_singleton_iff.1 hmap₀
  have hn₀ := hok₀ u₀ (by rw [hu₀]; simp)
  have hz : ∀ d < 4, ∀ σ, (I.cD 0 u₀.st d).Holds σ := fun d _ σ => by
    rw [cD, holds_dimC', hst₀]
    split_ifs
    · simp [dimS]
    · simp [dimS, tot_eq, off, Knapsack.Inst.tot]
  have hrup : rup db₁ (I.aloClause r₀.2) [.neg, .id ((r₀.2.headD noNode).bwd 0),
      .id ((r₀.2.headD noNode).bwd 1), .id ((r₀.2.headD noNode).bwd 2),
      .id ((r₀.2.headD noNode).bwd 3), .id ((r₀.2.headD noNode).bwd 4)] = true := by
    rw [hu₀]
    refine rup_clause_append ?_
    simp only [List.headD_cons, List.map_cons, List.map_nil, Std.Sat.Literal.negate,
      Bool.not_true]
    have hbw : ∀ d < 4, ∀ {hs K},
        RupOk db₁ (I.aloClause [u₀]).negate hs ([(u₀.z d, true)] ++ K) →
        RupOk db₁ (I.aloClause [u₀]).negate (.id (u₀.bwd d) :: hs) K := fun d hd =>
      Knapsack.Inst.RupOk.id_imp (hn₀.bw d hd) (nodup_termVar_normalize _) fun σ _ hc => by
        rw [holds_normalize, holds_impl_neg_negate] at hc
        simp [Consistent, hc (hz d hd σ)]
    refine hbw 0 (by omega) (hbw 1 (by omega) (hbw 2 (by omega) (hbw 3 (by omega) ?_)))
    exact rupOk_node_bwd_conflict hn₀.sb (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨h₁, s₁⟩ := Run.rup I h₀ hrup (fun _ hv => vars_clause_append
    (fun _ hl => by have := I.vars_antecedent hl; have := h₀.2.2.2.1; omega)
    (fun _ hl => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl; exact I.nodeSteps_vars (hok₀ t ht)) hv)
  obtain ⟨db₂, h₂, s₂, rest⟩ := I.fwd_spec I.n 0 _ r₀.2 r₀.1.next [] _ (by omega) h₁
    ⟨rfl, hmap₀, fun u hu => (hok₀ u hu).mono I s₁ (by simp [ProofLog.push]),
      ((lookup_cons _ _ _ _).trans (ite_eq_left rfl))⟩ trivial rfl
  exact ⟨db₂, h₂, rest⟩

/-! ### The sums at the last layer -/

/-- The coefficients of the sum `s`. -/
def sA (s : Bool) : ℕ → ℕ → ℕ := if s then I.cp else I.cw

/-- The first inequality of the sum `s`: at least its sum over the items. -/
def sLink₁ (s : Bool) : PBConstr := if s then I.linkP₁ else I.linkW₁

/-- The second inequality of the sum `s`: at most its sum over the items. -/
def sLink₂ (s : Bool) : PBConstr := if s then I.linkP₂ else I.linkW₂

theorem cD_up (s : Bool) (i : ℕ) (st : St) :
    I.cD i st (sUp s) = I.dimC (I.sA s) true i (sCoord s st) := by
  cases s <;> rfl

theorem cD_down (s : Bool) (i : ℕ) (st : St) :
    I.cD i st (sUp s + 1) = I.dimC (I.sA s) false i (I.tot (I.sA s) i - sCoord s st) := by
  cases s <;> rfl

theorem sLink₁_eq (s : Bool) :
    I.sLink₁ s = ⟨I.terms (I.sA s) true I.n ++ sTerms (I.sDom s) (I.sBase s) false,
      sTot (I.sDom s)⟩ := by cases s <;> rfl

theorem sLink₂_eq (s : Bool) :
    I.sLink₂ s = ⟨I.terms (I.sA s) false I.n ++ sTerms (I.sDom s) (I.sBase s) true,
      I.tot (I.sA s) I.n⟩ := by cases s <;> rfl

theorem wBase_le_sBase (s : Bool) : I.wBase ≤ I.sBase s := by
  cases s <;> simp [sBase, pBase]

theorem sBase_add_le_M (s : Bool) : I.sBase s + (I.sDom s).length ≤ I.M := by
  cases s <;> simp [sBase, sDom, M, pBase]

theorem lookup_sums {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) (s : Bool) :
    lookup db (if s then 3 else 1) = some (I.sLink₁ s).normalize ∧
      lookup db (if s then 4 else 2) = some (I.sLink₂ s).normalize ∧
      lookup db (sAlo s) = some (alo (I.sBase s) (I.sDom s).length).normalize ∧
      lookup db (sAmo s) = some (amo (I.sBase s) (I.sDom s).length).normalize := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := I.lookup_fixed h
  cases s
  · exact ⟨h1, h2, h5, h6⟩
  · exact ⟨h3, h4, h7, h8⟩

theorem nodup_link (a : ℕ → ℕ → ℕ) (pol pol' : Bool) (s : Bool) :
    ((I.terms a pol I.n ++ sTerms (I.sDom s) (I.sBase s) pol').map termVar).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨I.nodup_terms a pol I.n, nodup_sTerms _ _ _, fun x hx y hy => ?_⟩
  have h1 := I.vars_terms hx
  have h2 := (vars_sTerms hy).1
  have := I.wBase_le_sBase s
  simp only [wBase] at this
  omega

/-- The `↑` partial state of a node of the last layer plus the second inequality of the sum
bounds the sum's value from below. -/
theorem link_up (s : Bool) {σ : ℕ → Bool} {st : St} {z : ℕ} (hz : I.M ≤ z)
    (hA : ((impl [(z, true)] (I.dimC (I.sA s) true I.n (sCoord s st))).normalize.add
      (I.sLink₂ s).normalize).Holds σ) (hzσ : σ z = true) :
    sCoord s st ≤ sPart σ (I.sDom s) (I.sBase s) true := by
  have hoff := I.off_le_wBase (le_refl I.n)
  have hW := I.wBase_le_M
  have h1 := slack_fwd (c := I.dimC (I.sA s) true I.n (sCoord s st)) (z := z)
    (fun h => by have := I.vars_dimC h; omega) (I.nodup_terms _ true I.n) σ
  have h2 := slack_normalize (c := I.sLink₂ s) (by rw [sLink₂_eq]; exact I.nodup_link _ _ _ s) σ
  have h3 := part_add_part σ (I.flat (I.sA s)) true (I.off I.n)
  rw [holds_add_iff] at hA
  rw [sLink₂_eq] at h2 hA
  simp only [dimC, Knapsack.Inst.dimC, lhs_sumTerms, hzσ, ite_true, lhs_append, lhs_sTerms,
    terms_eq] at h1 h2 hA
  simp only [Bool.not_true] at h3
  simp only [sPart, tot_eq] at *
  omega

/-- The `↓` partial state of a node of the last layer plus the first inequality of the sum bounds
the sum's value from above. -/
theorem link_down (s : Bool) {σ : ℕ → Bool} {st : St} {z : ℕ} (hz : I.M ≤ z)
    (hb : sCoord s st ≤ I.tot (I.sA s) I.n)
    (hA : ((impl [(z, true)] (I.dimC (I.sA s) false I.n
      (I.tot (I.sA s) I.n - sCoord s st))).normalize.add (I.sLink₁ s).normalize).Holds σ)
    (hzσ : σ z = true) : sPart σ (I.sDom s) (I.sBase s) true ≤ sCoord s st := by
  have hoff := I.off_le_wBase (le_refl I.n)
  have hW := I.wBase_le_M
  have h1 := slack_fwd (c := I.dimC (I.sA s) false I.n (I.tot (I.sA s) I.n - sCoord s st))
    (z := z) (fun h => by have := I.vars_dimC h; omega) (I.nodup_terms _ false I.n) σ
  have h2 := slack_normalize (c := I.sLink₁ s) (by rw [sLink₁_eq]; exact I.nodup_link _ _ _ s) σ
  have h3 := part_add_part σ (I.flat (I.sA s)) true (I.off I.n)
  have h4 := sPart_add σ (I.sDom s) (I.sBase s) true
  rw [holds_add_iff] at hA
  rw [sLink₁_eq] at h2 hA
  simp only [dimC, Knapsack.Inst.dimC, lhs_sumTerms, hzσ, ite_true, lhs_append, lhs_sTerms,
    terms_eq] at h1 h2 hA
  simp only [Bool.not_true] at h3
  simp only [sPart, tot_eq, Bool.not_true] at *
  omega

/-- The literals that make the other positions of the sum `s` false. -/
def othersFalseS (s : Bool) (k : ℕ) : List (Literal ℕ) :=
  ((List.range (I.sDom s).length).filter (· != k)).map fun k' => (I.sBase s + k', false)

/-- **A clause `S_t ⇒ [s ≠ u]` runs**, for a node `t` of the last layer and a value `u` of the
current domain of the sum `s` other than its coordinate. -/
theorem sSteps_spec (s : Bool) {k : ℕ} {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db)
    {t : Node} (ht : I.NodeOk I.n db e.var t) (hk : k < (I.sDom s).length)
    (hne : dval (I.sDom s) k ≠ sCoord s t.st) :
    ∃ db', I.Run (e.push (I.sSteps s t k e) 2 0) db' ∧ Sub db db' ∧
      lookup db' (e.next + 1) = some (I.sClause s t k).normalize := by
  obtain ⟨hl₁, hl₂, -, hamo⟩ := I.lookup_sums h s
  have hb : sCoord s t.st ≤ I.tot (I.sA s) I.n := by
    have := ht.bnd; cases s
    · exact this.1
    · exact this.2
  -- The addition, and its meaning at an assignment picking `k`.
  have key : ∃ c d, polEval db (if sCoord s t.st < dval (I.sDom s) k then
        [PolOp.id (t.fwd (sUp s + 1)), .id (if s then 3 else 1), .add]
      else [PolOp.id (t.fwd (sUp s)), .id (if s then 4 else 2), .add]) [] = some [c] ∧
      d < 4 ∧ (∀ v ∈ c.vars, v < e.var) ∧ (c.terms.map termVar).Nodup ∧
      ∀ σ, σ (t.z d) = true → PicksD σ (I.sDom s) (I.sBase s) k → ¬ c.Holds σ := by
    by_cases hlt : sCoord s t.st < dval (I.sDom s) k
    · simp only [hlt, ↓reduceIte]
      have hf := ht.fw (sUp s + 1) (by cases s <;> simp [sUp])
      refine ⟨_, sUp s + 1, polEval_add hf hl₁, by cases s <;> simp [sUp],
        fun v hv => (vars_add hv).elim (I.vars_of_lookup h hf v) (I.vars_of_lookup h hl₁ v),
        nodup_termVar_normalize _, fun σ hz hp hA => ?_⟩
      rw [cD_down] at hA
      have := I.link_down s (z := t.z (sUp s + 1)) (by have := ht.nv; simp only [Node.z]; omega)
        hb hA hz
      rw [sPart_true hp] at this
      omega
    · simp only [hlt, ↓reduceIte]
      have hf := ht.fw (sUp s) (by cases s <;> simp [sUp])
      refine ⟨_, sUp s, polEval_add hf hl₂, by cases s <;> simp [sUp],
        fun v hv => (vars_add hv).elim (I.vars_of_lookup h hf v) (I.vars_of_lookup h hl₂ v),
        nodup_termVar_normalize _, fun σ hz hp hA => ?_⟩
      rw [cD_up] at hA
      have := I.link_up s (z := t.z (sUp s)) (by have := ht.nv; simp only [Node.z]; omega) hA hz
      rw [sPart_true hp] at this
      omega
  obtain ⟨c, d, hp, hd, hvc, hnd, hsem⟩ := key
  obtain ⟨h₁, s₁⟩ := Run.pol I h hp hvc
  have hr : rup ((e.next, c) :: db) (I.sClause s t k)
      [.neg, .id (sAmo s), .id (t.fwd 4), .id e.next] = true := by
    refine rup_clause ?_
    simp only [List.map_cons, List.map_nil, Std.Sat.Literal.negate, Bool.not_false,
      List.append_nil]
    refine Knapsack.Inst.RupOk.id_imp (L := I.othersFalseS s k) (s₁ _ _ hamo)
      (nodup_termVar_normalize _) (fun σ hσ hc l hl => ?_) ?_
    · rw [holds_normalize] at hc
      simp only [othersFalseS, List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] at hl
      obtain ⟨k', ⟨hk', hne'⟩, rfl⟩ := hl
      simpa using eq_false_of_amo hc hk (lit_of hσ (by simp)) hk' hne'
    refine rupOk_node_fwd (s₁ _ _ ht.sf) (by simp) ?_
    refine Knapsack.Inst.RupOk.id_conflict ((lookup_cons _ _ _ _).trans (ite_eq_left rfl)) hnd
      fun σ hσ hc => ?_
    refine hsem σ ?_ ⟨hk, lit_of hσ (by simp), fun k' hk' hne' => lit_of hσ ?_⟩ hc
    · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
        exact lit_of hσ (by simp)
    · simp only [List.mem_append, othersFalseS, List.mem_map, List.mem_filter, List.mem_range,
        bne_iff_ne]
      exact .inr (.inl ⟨k', ⟨hk', hne'⟩, rfl⟩)
  obtain ⟨h₂, s₂⟩ := Run.rup I h₁ hr (fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [ProofLog.push]
    rcases hl with rfl | rfl
    · exact I.nodeSteps_vars ht
    · have := I.sBase_add_le_M s; have := h.2.2.2.1; simp only; omega)
  refine ⟨_, ?_, s₁.trans s₂, ?_⟩
  · simp only [ProofLog.push] at h₂ ⊢
    convert h₂ using 2
    simp [sSteps]
  · simp [ProofLog.push, lookup_cons]

/-- The clauses `S ⇒ [s ≠ u]` in the database. -/
private def SlOk (db : List (ℕ × PBConstr)) (sl : List ((ℕ × Bool × ℕ) × ℕ)) : Prop :=
  ∀ x ∈ sl,
    lookup db x.2 = some (clause [(x.1.1, false), (I.sBase x.1.2.1 + x.1.2.2, false)]).normalize

private theorem SlOk.mono {db db' : List (ℕ × PBConstr)} {sl : List ((ℕ × Bool × ℕ) × ℕ)}
    (h : I.SlOk db sl) (hs : Sub db db') : I.SlOk db' sl := fun x hx => hs _ _ (h x hx)

theorem mem_others {s : Bool} {t : Node} {k : ℕ} :
    k ∈ I.others s t ↔ k ∈ livePos (I.sDom s) ∧ dval (I.sDom s) k ≠ sCoord s t.st := by
  simp [others]

private theorem sAll_spec {t : Node} (xs : List (Bool × ℕ)) (e : ProofLog)
    (db : List (ℕ × PBConstr)) (h : I.Run e db) (ht : I.NodeOk I.n db e.var t)
    (hxs : ∀ x ∈ xs, x.2 ∈ I.others x.1 t) :
    ∃ db', I.Run (I.sAll t e xs).1 db' ∧ Sub db db' ∧ I.SlOk db' (I.sAll t e xs).2 ∧
      (I.sAll t e xs).2.map (·.1) = xs.map (fun x => (t.S, x)) ∧
      (I.sAll t e xs).1.var = e.var := by
  obtain ⟨db', h', s', hmap, hsl, hv⟩ := emitMap_spec (f := I.sAll t)
    (step := fun e x => (e.push (I.sSteps x.1 t x.2 e) 2 0, ((t.S, x.1, x.2), e.next + 1)))
    (key := Prod.fst) (keyIn := fun x => (t.S, x))
    (ElemOk := fun db V x => I.NodeOk I.n db V t ∧ x.2 ∈ I.others x.1 t)
    (OutOk := fun db _ y =>
      lookup db y.2 = some (clause [(y.1.1, false), (I.sBase y.1.2.1 + y.1.2.2, false)]).normalize)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s ⟨ht', hx⟩ => ⟨ht'.mono I s le_rfl, hx⟩)
    (fun s hy => s _ _ hy)
    (fun {e' db' x} hr ⟨ht', hx⟩ => by
      obtain ⟨hkl, hne⟩ := I.mem_others.1 hx
      obtain ⟨db₁, h₁, s₁, hl₁⟩ := I.sSteps_spec x.1 hr ht' (mem_livePos.1 hkl).1 hne
      exact ⟨db₁, h₁, s₁, rfl, hl₁, by simp [ProofLog.push]⟩)
    xs e db h (fun x hx => ⟨ht, hxs x hx⟩)
  exact ⟨db', h', s', hsl, hmap, hv⟩

private theorem sLayer_spec (ts : List Node) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run e db) (hts : ∀ t ∈ ts, I.NodeOk I.n db e.var t) :
    ∃ db', I.Run (I.sLayer e ts).1 db' ∧ Sub db db' ∧ I.SlOk db' (I.sLayer e ts).2 ∧
      (∀ t ∈ ts, ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ (I.sLayer e ts).2) ∧
      (I.sLayer e ts).1.var = e.var := by
  obtain ⟨db', h', s', hsl, hcov, hv⟩ := emitFlatMap_spec (f := I.sLayer)
    (step := fun e t => I.sAll t e ((I.others false t).map (false, ·) ++
      (I.others true t).map (true, ·)))
    (ElemOk := fun db V t => I.NodeOk I.n db V t)
    (OutOk := fun db y =>
      lookup db y.2 = some (clause [(y.1.1, false), (I.sBase y.1.2.1 + y.1.2.2, false)]).normalize)
    (Cov := fun t ys => ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ ys)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s ht => ht.mono I s le_rfl) (fun s hy => s _ _ hy)
    (fun {e' db' t} hr ht => by
      obtain ⟨db₁, h₁, s₁, hsl₁, hmap₁, hv₁⟩ := I.sAll_spec
        ((I.others false t).map (false, ·) ++ (I.others true t).map (true, ·)) e' db' hr ht
        (fun x hx => by
          simp only [List.mem_append, List.mem_map] at hx
          rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> exact hk)
      refine ⟨db₁, h₁, s₁, hsl₁, fun s k hk => ?_, hv₁⟩
      have hmem : (t.S, s, k) ∈ (I.sAll t e' ((I.others false t).map (false, ·) ++
          (I.others true t).map (true, ·))).2.map (·.1) := by
        rw [hmap₁]; cases s <;> simp [hk]
      obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hmem
      exact ⟨y.2, hy1 ▸ hy⟩)
    ts e db h hts
  exact ⟨db', h', s', hsl, fun t ht s k hk => by
    obtain ⟨ys, hsub, hc⟩ := hcov t ht
    obtain ⟨m, hm⟩ := hc s k hk
    exact ⟨m, hsub _ hm⟩, hv⟩

/-! ### The backward pass -/

/-- The refutations `dl` are in the database. -/
def DeadOk (db : List (ℕ × PBConstr)) (dl : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ dl, lookup db x.2 = some (I.deadClause x.1).normalize

theorem DeadOk.mono {db db' : List (ℕ × PBConstr)} {dl : List (ℕ × ℕ)}
    (h : I.DeadOk db dl) (hs : Sub db db') : I.DeadOk db' dl := fun x hx => hs _ _ (h x hx)

theorem mem_antecedent_sum (s : Bool) {k : ℕ} (hk : k < (I.sDom s).length)
    (hl : dlive (I.sDom s) k = false) : (I.sBase s + k, false) ∈ I.antecedent := by
  cases s
  · simp only [sDom, sBase, Bool.false_eq_true, ↓reduceIte] at hk hl ⊢
    simp only [antecedent, List.mem_append, List.mem_filterMap, List.mem_range]
    exact .inl (.inr ⟨k, hk, by simp [hl]⟩)
  · simp only [sDom, sBase, ↓reduceIte] at hk hl ⊢
    simp only [antecedent, List.mem_append, List.mem_filterMap, List.mem_range]
    exact .inr ⟨k, hk, by simp [hl]⟩

theorem mem_antecedent_item {j k : ℕ} (hj : j < I.n) (hk : k < I.len j)
    (hl : dlive (I.dom j) k = false) : (I.var j k, false) ∈ I.antecedent := by
  simp only [antecedent, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact .inl (.inl ⟨j, hj, k, hk, by simp [hl]⟩)

theorem deadSum_spec {st : St} (h : I.feasible st = false) :
    ∀ k ∈ livePos (I.sDom (I.deadSum st)), dval (I.sDom (I.deadSum st)) k ≠
      sCoord (I.deadSum st) st := by
  intro k hk
  cases hd : I.deadSum st
  · rw [hd] at hk
    simp only [deadSum, List.any_eq_false, beq_iff_eq] at hd
    exact hd k hk
  · rw [hd] at hk
    have hd' : (livePos I.wDom).any (fun k => dval I.wDom k == st.1) = true := hd
    simp only [feasible, hd', Bool.true_and, List.any_eq_false, beq_iff_eq] at h
    exact h k hk

/-- **The refutations of the infeasible states of the last layer run**, from their clauses
`S_t ⇒ [s ≠ u]` and the at-least-one constraint of the sum. -/
private theorem deadFinal_spec {sl : List ((ℕ × Bool × ℕ) × ℕ)} (ts : List Node) (e : ProofLog)
    (db : List (ℕ × PBConstr)) (h : I.Run e db) (hts : ∀ t ∈ ts, I.NodeOk I.n db e.var t)
    (hsl : I.SlOk db sl)
    (hcov : ∀ t ∈ ts, ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ sl) :
    ∃ db', I.Run (I.deadFinal sl e ts).1 db' ∧ Sub db db' ∧
      I.DeadOk db' (I.deadFinal sl e ts).2 ∧
      (∀ t ∈ ts, I.feasible t.st = false → ∃ k, (t.S, k) ∈ (I.deadFinal sl e ts).2) ∧
      (I.deadFinal sl e ts).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov', hv⟩ := emitFilter_spec
    (f := I.deadFinal sl) (cond := fun t => !I.feasible t.st)
    (nextLog := fun e t =>
      let s := I.deadSum t.st
      e.push [.step (.rup (I.deadClause t.S)
        (.neg :: (I.others s t).map (fun k => .id (plook sl (t.S, s, k))) ++
          [.id (sAlo s)]))] 1 0)
    (mkOut := fun t e => (t.S, e.next))
    (ElemOk := fun db V t => I.SlOk db sl ∧ I.NodeOk I.n db V t ∧
      ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ sl)
    (OutOk := fun db _ y => lookup db y.2 = some (I.deadClause y.1).normalize)
    (fun _ => rfl) (fun _ t _ => by simp only [deadFinal]; cases I.feasible t.st <;> rfl)
    (fun s ⟨hs', ht, hc⟩ => ⟨hs'.mono I s, ht.mono I s le_rfl, hc⟩) (fun s hy => s _ _ hy)
    (fun {e' db' t} hr ⟨hsl', ht, hct⟩ hf => by
      have hfF : I.feasible t.st = false := by simpa using hf
      set s := I.deadSum t.st with hs
      have hrup : rup db' (I.deadClause t.S) (.neg :: (I.others s t).map
          (fun k => .id (plook sl (t.S, s, k))) ++ [.id (sAlo s)]) = true :=
        rup_dead_clause (D := I.antecedent) (lit := (t.S, false)) (xs := I.others s t)
          (fun k => plook sl (t.S, s, k)) (fun k => I.sBase s + k)
          (fun k hk => by
            have hm := DynamicProgramming.pairLookup_mem (hct s k hk)
            refine ⟨_, hsl' _ hm, fun σ hσ hc => ?_⟩
            rw [holds_normalize, holds_clause] at hc
            have hS := lit_of hσ (v := t.S) (b := true) (by simp [Std.Sat.Literal.negate])
            obtain ⟨l, hl, hev⟩ := hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · simp [hS] at hev
            · simpa using hev)
          ⟨_, (I.lookup_sums hr s).2.2.1, fun σ hσ hc => by
            rw [holds_normalize, holds_alo] at hc
            obtain ⟨k, hk, hσk⟩ := hc
            by_cases hl : dlive (I.sDom s) k = true
            · have hkl : k ∈ livePos (I.sDom s) := mem_livePos.2 ⟨hk, hl⟩
              have hko : k ∈ I.others s t := I.mem_others.2 ⟨hkl, I.deadSum_spec hfF k hkl⟩
              have := lit_of hσ (v := I.sBase s + k) (b := false)
                (List.mem_append_left _ (List.mem_map.2 ⟨k, hko, rfl⟩))
              simp [this] at hσk
            · have := lit_of hσ (v := I.sBase s + k) (b := false)
                (List.mem_append_right _ (List.mem_append_left _
                  (I.mem_antecedent_sum s hk (by simpa using hl))))
              simp [this] at hσk⟩
      obtain ⟨h₁, s₁⟩ := Run.rup I hr hrup (fun _ hv => vars_clause_append
        (fun _ hl => by have := I.vars_antecedent hl; have := hr.2.2.2.1; omega)
        (by simp [I.nodeSteps_vars ht]) hv)
      exact ⟨_, h₁, s₁, (lookup_cons _ _ _ _).trans (ite_eq_left rfl), by simp [ProofLog.push]⟩)
    ts e db h (fun t ht => ⟨hsl, hts t ht, hcov t ht⟩)
  exact ⟨db', h', s', fun y hy => by obtain ⟨_, _, _, ho⟩ := hys y hy; exact ho,
    fun t ht hf => by obtain ⟨e', he'⟩ := hcov' t ht (by simp [hf]); exact ⟨_, he'⟩, hv⟩

/-- **The refutations of an earlier layer run**: a state all of whose targets are refuted is
refuted by RUP. -/
theorem deadLayer_spec {i : ℕ} (hi : i < I.n) {A : List St} {dl : List (ℕ × ℕ)}
    {L' : List Node} (os : List Out) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : I.Run e db)
    (hos : ∀ o ∈ os, I.OutOk i db e.var L' o) (hdl : I.DeadOk db dl)
    (hL' : ∀ t ∈ L', t.st ∉ A → ∃ k, (t.S, k) ∈ dl) :
    ∃ db', I.Run (I.deadLayer i A dl e os).1 db' ∧ Sub db db' ∧
      I.DeadOk db' (I.deadLayer i A dl e os).2 ∧
      (∀ o ∈ os, ((livePos (I.dom i)).any fun k => I.succ i o.u.st k ∈ A) = false →
        ∃ k, (o.u.S, k) ∈ (I.deadLayer i A dl e os).2) ∧
      (I.deadLayer i A dl e os).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFilter_spec
    (f := I.deadLayer i A dl)
    (cond := fun o => !((livePos (I.dom i)).any fun k => I.succ i o.u.st k ∈ A))
    (nextLog := fun e o => e.push [.step (.rup (I.deadClause o.u.S)
      (.neg :: o.tr.map (fun x => .id (plook dl x.tgt.S)) ++ [.id o.succ]))] 1 0)
    (mkOut := fun o e => (o.u.S, e.next))
    (ElemOk := fun db V o => I.DeadOk db dl ∧ I.OutOk i db V L' o)
    (OutOk := fun db _ y => lookup db y.2 = some (I.deadClause y.1).normalize)
    (fun _ => rfl)
    (fun _ o _ => by
      simp only [deadLayer]
      cases ((livePos (I.dom i)).any fun k => I.succ i o.u.st k ∈ A) <;> rfl)
    (fun s ⟨hd, ho⟩ => ⟨hd.mono I s, ho.mono I s le_rfl⟩) (fun s hy => s _ _ hy)
    (fun {e' db' o} hr ⟨hdl', ho⟩ hany => by
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hany
      have hdead : ∀ x ∈ o.tr, (x.tgt.S, plook dl x.tgt.S) ∈ dl := fun x hx => by
        obtain ⟨htm, hts, -, -⟩ := ho.tr x hx
        exact DynamicProgramming.pairLookup_mem
          (hL' _ htm fun hA => hany _ (ho.pos ▸ List.mem_map_of_mem hx) (hts ▸ hA))
      have hrup : rup db' (I.deadClause o.u.S)
          (.neg :: o.tr.map (fun x => .id (plook dl x.tgt.S)) ++ [.id o.succ]) = true :=
        rup_dead_succ_clause _ _ (fun x hx => hdl' _ (hdead x hx))
          ⟨_, ho.succ, fun _ _ hD hT hσ hc => I.succ_false hi hD hT hσ hc⟩
      obtain ⟨h₁, s₁⟩ := Run.rup I hr hrup (fun _ hv => vars_clause_append
        (fun _ hl => by have := I.vars_antecedent hl; have := hr.2.2.2.1; omega)
        (by simp [I.nodeSteps_vars ho.u]) hv)
      exact ⟨_, h₁, s₁, (lookup_cons _ _ _ _).trans (ite_eq_left rfl), by simp [ProofLog.push]⟩)
    os e db h (fun o ho => ⟨hdl, hos o ho⟩)
  exact ⟨db', h', s', fun y hy => by obtain ⟨_, _, _, ho⟩ := hys y hy; exact ho,
    fun o ho hf => by obtain ⟨e', he'⟩ := hcov o ho (by simp [hf]); exact ⟨_, he'⟩, hv⟩

/-- What the backward pass returns for a layer `r` before the last: its facts, the alive states
and the refutations of the layer `next` after it. -/
structure BackAt (db : List (ℕ × PBConstr)) (V : ℕ) (next : List Node) (x : Back) : Prop where
  /-- The index is that of an item. -/
  lt : x.layer.i < I.n
  /-- The layer's facts. -/
  lay : I.LayOk x.layer.i db V x.layer
  /-- The transitions are out of the nodes. -/
  outs : x.layer.outs.map (·.u) = x.layer.nodes
  /-- The transitions' facts. -/
  out : ∀ o ∈ x.layer.outs, I.OutOk x.layer.i db V next o
  /-- The alive states of the next layer. -/
  alive : x.alive = I.alive (x.layer.i + 1)
  /-- The refutations are in the database. -/
  dead : I.DeadOk db x.dead
  /-- Every node of the next layer that is not alive is refuted. -/
  cover : ∀ t ∈ next, t.st ∉ x.alive → ∃ k, (t.S, k) ∈ x.dead

theorem BackAt.mono {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {next : List Node}
    {x : Back} (h : I.BackAt db V next x) (hs : Sub db db')
    (hV : V ≤ V') : I.BackAt db' V' next x :=
  ⟨h.lt, h.lay.mono I hs hV, h.outs, fun o ho => (h.out o ho).mono I hs hV, h.alive,
    h.dead.mono I hs, h.cover⟩

/-- **The backward pass runs.** -/
theorem backAll_spec (rs : List Layer) (e : ProofLog) (A : List St) (dl : List (ℕ × ℕ)) (j : ℕ)
    (L' : List Node) (db : List (ℕ × PBConstr)) (h : I.Run e db) (hch : I.Chain db e.var j L' rs)
    (hj : j ≤ I.n) (hA : A = I.alive j) (hdl : I.DeadOk db dl)
    (hcov : ∀ t ∈ L', t.st ∉ A → ∃ k, (t.S, k) ∈ dl) :
    ∃ db', I.Run (I.backAll e A dl rs).1 db' ∧ Sub db db' ∧
      (∀ x ∈ (I.backAll e A dl rs).2, ∃ next, I.BackAt db' e.var next x) ∧
      (I.backAll e A dl rs).2.map (·.layer) = rs ∧ (I.backAll e A dl rs).1.var = e.var :=
  emitBack_spec (LayOk := I.LayOk) (OutOk := I.OutOk)
    (layerIdx := Layer.i) (layerNodes := Layer.nodes) (layerOuts := Layer.outs)
    (nodeSt := Node.st) (nodeS := Node.S) (outU := Out.u)
    (mkBack := Back.mk) (backLayer := Back.layer)
    (layFn := I.lay) (choices := fun j => livePos (I.dom j)) (step := I.succ) (accept := I.feasible)
    (deadLayer := I.deadLayer) (backAll := I.backAll)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun h => h) (fun s hc => hc.mono I s le_rfl) (fun hl => hl.lay)
    (fun hi hr ho hd hc => I.deadLayer_spec hi _ _ _ hr ho hd hc)
    (fun s hi hlay houts hout hA' hd hc =>
      BackAt.mono I ⟨hi, hlay, houts, hout, hA', hd, hc⟩ s le_rfl)
    rs e A dl j L' db h hch hj hA hdl hcov

/-! ### The removals -/

theorem tgt_tau {o : Out} {k : ℕ} (hk : k ∈ o.tr.map (·.pos)) :
    ∃ x ∈ o.tr, x.pos = k ∧ o.tgtOf k = x.tgt ∧ o.tau k = x.id := by
  obtain ⟨y, hy, hf, hpos⟩ := DynamicProgramming.find?_of_mem_map hk
  exact ⟨y, hy, hpos, by simp [Out.tgtOf, hf], by simp [Out.tau, hf]⟩

theorem remClause_eq_clause (i k : ℕ) :
    I.remClause i k = clause (I.negD ++ [(I.var i k, false)]) := rfl

/-- **A removal of an item value runs**: if every transition by the position `k` out of layer `r`
leads to a refuted state, the refutations, the transitions and the at-least-one constraint of the
layer give `D ⇒ [xᵢ ≠ v]` by RUP. -/
theorem rup_rem {db : List (ℕ × PBConstr)} {V : ℕ} {next : List Node} {r : Layer}
    {A : List St} {dl : List (ℕ × ℕ)} (hx : I.BackAt db V next ⟨r, A, dl⟩) {k : ℕ}
    (hk : k ∈ livePos (I.dom r.i)) (hall : ∀ o ∈ r.outs, I.succ r.i o.u.st k ∉ A) :
    rup db (I.remClause r.i k) (.neg :: r.outs.map (fun o => .id (plook dl (o.tgtOf k).S)) ++
      r.outs.map (fun o => .id (o.tau k)) ++ [.id r.alo]) = true := by
  rw [remClause_eq_clause]
  have htr : ∀ o ∈ r.outs, ∃ y ∈ o.tr, y.pos = k ∧ o.tgtOf k = y.tgt ∧ o.tau k = y.id :=
    fun o ho => tgt_tau (by rw [(hx.out o ho).pos]; exact hk)
  refine rup_rem_clause Node.S Out.u (fun o => plook dl (o.tgtOf k).S) (·.tau k)
    (fun o => (o.tgtOf k).S) hx.outs (fun o ho => by
      obtain ⟨y, hy, rfl, ht, -⟩ := htr o ho
      obtain ⟨hym, hys, -, -⟩ := (hx.out o ho).tr y hy
      rw [ht]
      exact hx.dead _ (DynamicProgramming.pairLookup_mem (hx.cover _ hym (hys ▸ hall o ho))))
    (fun o ho => by
      obtain ⟨z, hz, rfl, ht, hτ⟩ := htr o ho
      obtain ⟨-, -, -, hzl⟩ := (hx.out o ho).tr z hz
      exact ⟨_, hτ ▸ hzl, fun σ hc hu hlit =>
        ht ▸ I.holds_trClause.1 hc hu (by simpa [Std.Sat.Literal.negate] using hlit)⟩)
    hx.lay.alo

private theorem remLayer_spec {next : List Node} {r : Layer} {A : List St}
    {dl : List (ℕ × ℕ)} (ks : List ℕ) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : I.Run e db)
    (hx : I.BackAt db e.var next ⟨r, A, dl⟩) (hks : ∀ k ∈ ks, k ∈ livePos (I.dom r.i)) :
    ∃ db', I.Run (I.remLayer r A dl e ks).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (I.remLayer r A dl e ks).2, y.1.1 = r.i ∧ y.1.2 ∈ ks ∧
        lookup db' y.2 = some (I.remClause r.i y.1.2).normalize) ∧
      (∀ k ∈ ks, (r.outs.all fun o => I.succ r.i o.u.st k ∉ A) = true →
        ∃ m, ((r.i, k), m) ∈ (I.remLayer r A dl e ks).2) ∧
      (I.remLayer r A dl e ks).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFilter_spec
    (f := I.remLayer r A dl)
    (cond := fun k => r.outs.all fun o => I.succ r.i o.u.st k ∉ A)
    (nextLog := fun e k =>
      let hs := .neg :: r.outs.map (fun o => .id (plook dl (o.tgtOf k).S)) ++
        r.outs.map (fun o => .id (o.tau k)) ++ [.id r.alo]
      e.push [.step (.rup (I.remClause r.i k) hs)] 1 0)
    (mkOut := fun k e => ((r.i, k), e.next))
    (ElemOk := fun db V k => I.BackAt db V next ⟨r, A, dl⟩ ∧ k ∈ livePos (I.dom r.i))
    (OutOk := fun db k y => y.1 = (r.i, k) ∧ lookup db y.2 = some (I.remClause r.i k).normalize)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s ⟨h', hk⟩ => ⟨h'.mono I s le_rfl, hk⟩) (fun s ⟨h1, h2⟩ => ⟨h1, s _ _ h2⟩)
    (fun {e' db' k} hr ⟨hx', hk⟩ hall => by
      have hrup := I.rup_rem hx' hk (by simpa using hall)
      obtain ⟨h₁, s₁⟩ := Run.rup I hr hrup (fun _ hv => vars_clause_append
        (fun _ hl => by have := I.vars_antecedent hl; have := hr.2.2.2.1; omega)
        (by
          have : r.i < I.n := hx'.lt
          have := I.var_lt (i := I.n) this (mem_livePos.1 hk).1
          have := I.wBase_le_M
          have := hr.2.2.2.1; simp only [wBase] at *; simp; omega) hv)
      exact ⟨_, h₁, s₁, ⟨rfl, (lookup_cons _ _ _ _).trans (ite_eq_left rfl)⟩,
        by simp [ProofLog.push]⟩)
    ks e db h (fun k hk => ⟨hx, hks k hk⟩)
  refine ⟨db', h', s', fun y hy => ?_,
    fun k hk hall => by obtain ⟨e', he'⟩ := hcov k hk hall; exact ⟨_, he'⟩, hv⟩
  obtain ⟨k, hk, -, h1, h2⟩ := hys y hy
  exact ⟨by simp [h1], by simp [h1, hk], by simpa [h1] using h2⟩

private theorem remAll_spec (xs : List Back) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run e db) (hxs : ∀ x ∈ xs, ∃ next, I.BackAt db e.var next x) :
    ∃ db', I.Run (I.remAll e xs).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (I.remAll e xs).2, y.1.2 ∈ livePos (I.dom y.1.1) ∧ y.1.1 < I.n ∧
        lookup db' y.2 = some (I.remClause y.1.1 y.1.2).normalize) ∧
      (∀ x ∈ xs, ∀ k ∈ livePos (I.dom x.layer.i),
        (x.layer.outs.all fun o => I.succ x.layer.i o.u.st k ∉ x.alive) = true →
        ∃ m, ((x.layer.i, k), m) ∈ (I.remAll e xs).2) ∧ (I.remAll e xs).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFlatMap_spec (f := I.remAll)
    (step := fun e x => I.remLayer x.layer x.alive x.dead e (livePos (I.dom x.layer.i)))
    (ElemOk := fun db V x => ∃ next, I.BackAt db V next x)
    (OutOk := fun db y => y.1.2 ∈ livePos (I.dom y.1.1) ∧ y.1.1 < I.n ∧
      lookup db y.2 = some (I.remClause y.1.1 y.1.2).normalize)
    (Cov := fun x ys => ∀ k ∈ livePos (I.dom x.layer.i),
      (x.layer.outs.all fun o => I.succ x.layer.i o.u.st k ∉ x.alive) = true →
      ∃ m, ((x.layer.i, k), m) ∈ ys)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s ⟨nx, hn⟩ => ⟨nx, hn.mono I s le_rfl⟩) (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, s _ _ h3⟩)
    (fun {e' db' x} hr ⟨nx, hx⟩ => by
      obtain ⟨db₁, h₁, s₁, hys₁, hcov₁, hv₁⟩ :=
        I.remLayer_spec (livePos (I.dom x.layer.i)) e' db' hr hx (fun _ hk => hk)
      exact ⟨db₁, h₁, s₁, fun y hy => by
        obtain ⟨h1, h2, h3⟩ := hys₁ y hy
        exact ⟨h1 ▸ h2, h1 ▸ hx.lt, h1 ▸ h3⟩, hcov₁, hv₁⟩)
    xs e db h hxs
  exact ⟨db', h', s', hys, fun x hx k hk hall => by
    obtain ⟨ys, hsub, hc⟩ := hcov x hx
    obtain ⟨m, hm⟩ := hc k hk hall
    exact ⟨m, hsub _ hm⟩, hv⟩

theorem remSClause_eq_clause (s : Bool) (k : ℕ) :
    I.remSClause s k = clause (I.negD ++ [(I.sBase s + k, false)]) := rfl

/-- **The removals of the values of the sum `s` run.** -/
private theorem remSum_spec (s : Bool) {L : List Node} {sl : List ((ℕ × Bool × ℕ) × ℕ)}
    {dl : List (ℕ × ℕ)} {a : ℕ} (ks : List ℕ) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run e db) (hsl : I.SlOk db sl) (hdl : I.DeadOk db dl)
    (ha : lookup db a = some (I.aloClause L).normalize)
    (hcov : ∀ t ∈ L, ∀ s k, k ∈ I.others s t → ∃ m, ((t.S, s, k), m) ∈ sl)
    (hdc : ∀ t ∈ L, I.feasible t.st = false → ∃ m, (t.S, m) ∈ dl)
    (hks : ∀ k ∈ ks, k ∈ livePos (I.sDom s)) :
    ∃ db', I.Run (I.remSum s L sl dl a e ks).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (I.remSum s L sl dl a e ks).2, y.1 ∈ ks ∧
        lookup db' y.2 = some (I.remSClause s y.1).normalize) ∧
      (∀ k ∈ ks, (L.all fun t => !(I.feasible t.st && sCoord s t.st == dval (I.sDom s) k)) =
        true → ∃ m, (k, m) ∈ (I.remSum s L sl dl a e ks).2) ∧
      (I.remSum s L sl dl a e ks).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov', hv⟩ := emitFilter_spec
    (f := I.remSum s L sl dl a)
    (cond := fun k => L.all fun t => !(I.feasible t.st && sCoord s t.st == dval (I.sDom s) k))
    (nextLog := fun e k =>
      let hs := .neg :: L.map (fun t => .id (if I.feasible t.st then plook sl (t.S, s, k)
        else plook dl t.S)) ++ [.id a]
      e.push [.step (.rup (I.remSClause s k) hs)] 1 0)
    (mkOut := fun k e => (k, e.next))
    (ElemOk := fun db _ k => I.SlOk db sl ∧ I.DeadOk db dl ∧
      lookup db a = some (I.aloClause L).normalize ∧ k ∈ livePos (I.sDom s))
    (OutOk := fun db k y => y.1 = k ∧ lookup db y.2 = some (I.remSClause s k).normalize)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s' ⟨h1, h2, h3, hk⟩ => ⟨h1.mono I s', h2.mono I s', s' _ _ h3, hk⟩)
    (fun s' ⟨h1, h2⟩ => ⟨h1, s' _ _ h2⟩)
    (fun {e' db' k} hr ⟨hsl', hdl', ha', hk⟩ hall => by
      have hrup : rup db' (I.remSClause s k) (.neg :: L.map (fun t => .id (if I.feasible t.st
          then plook sl (t.S, s, k) else plook dl t.S)) ++ [.id a]) = true := by
        rw [remSClause_eq_clause]
        refine rup_dead_clause (D := I.antecedent) (lit := (I.sBase s + k, false)) (xs := L)
          (fun t => if I.feasible t.st then plook sl (t.S, s, k) else plook dl t.S)
          (·.S) ?_ ⟨_, ha', fun σ hσ => alo_conflict_clause Node.S
            (fun m hm => hσ m (by simp [hm])) fun t ht => lit_of hσ (v := t.S) (b := false)
            (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩))⟩
        intro t ht
        by_cases hf : I.feasible t.st = true
        · simp only [hf, ↓reduceIte]
          have hne : dval (I.sDom s) k ≠ sCoord s t.st := by
            have := List.all_eq_true.1 hall t ht
            simp only [hf, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at this
            exact Ne.symm this
          have hm := DynamicProgramming.pairLookup_mem (hcov t ht s k (I.mem_others.2 ⟨hk, hne⟩))
          refine ⟨_, hsl' _ hm, fun σ hσ hc => ?_⟩
          rw [holds_normalize, holds_clause] at hc
          have hS := lit_of hσ (v := I.sBase s + k) (b := true) (by simp [Std.Sat.Literal.negate])
          obtain ⟨l, hl, hev⟩ := hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · simpa using hev
          · simp [hS] at hev
        · have hfF : I.feasible t.st = false := by simpa using hf
          simp only [hfF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, hdl' _ (DynamicProgramming.pairLookup_mem (hdc t ht hfF)), fun _ hσ hc =>
            holds_clause_negD_false (consistent_append.1 hσ).1 hc⟩
      obtain ⟨h₁, s₁⟩ := Run.rup I hr hrup (fun _ hv => vars_clause_append
        (fun _ hl => by have := I.vars_antecedent hl; have := hr.2.2.2.1; omega)
        (by
          intro l hl
          simp only [List.mem_singleton] at hl; subst hl
          have := I.sBase_add_le_M s
          have : (if s then I.pBase else I.wBase) = I.sBase s := rfl
          have := (mem_livePos.1 hk).1
          have := hr.2.2.2.1; omega) hv)
      exact ⟨_, h₁, s₁, ⟨rfl, (lookup_cons _ _ _ _).trans (ite_eq_left rfl)⟩,
        by simp [ProofLog.push]⟩)
    ks e db h (fun k hk => ⟨hsl, hdl, ha, hks k hk⟩)
  refine ⟨db', h', s', fun y hy => ?_,
    fun k hk hall => by obtain ⟨e', he'⟩ := hcov' k hk hall; exact ⟨_, he'⟩, hv⟩
  obtain ⟨k, hk, -, rfl, h2⟩ := hys y hy
  exact ⟨hk, h2⟩

/-! ### The whole proof -/

theorem remSum_cover {s : Bool} {L : List Node} {k : ℕ} (hL : L.map (·.st) = I.lay I.n)
    (h : ∀ st ∈ I.lay I.n, ¬ (I.feasible st = true ∧ sCoord s st = dval (I.sDom s) k)) :
    (L.all fun t => !(I.feasible t.st && sCoord s t.st == dval (I.sDom s) k)) = true := by
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  intro t ht
  have := h t.st (by rw [← hL]; exact List.mem_map_of_mem ht)
  by_cases hf : I.feasible t.st = true
  · exact .inr fun he => this ⟨hf, he⟩
  · exact .inl (by simpa using hf)

/-- **The whole proof runs**, and derives the removal clause of every removed value; every value
of a current domain without support in the diagram is removed. -/
private theorem emit_spec : ∃ db, I.Run I.emit.acc db ∧
    (∀ y ∈ I.emit.items, y.1.2 ∈ livePos (I.dom y.1.1) ∧ y.1.1 < I.n ∧
      lookup db y.2 = some (I.remClause y.1.1 y.1.2).normalize) ∧
    (∀ j < I.n, ∀ k ∈ livePos (I.dom j), (∀ st ∈ I.lay j, I.succ j st k ∉ I.alive (j + 1)) →
      ∃ m, ((j, k), m) ∈ I.emit.items) ∧
    (∀ s : Bool, ∀ y ∈ (if s then I.emit.ps else I.emit.ws), y.1 ∈ livePos (I.sDom s) ∧
      lookup db y.2 = some (I.remSClause s y.1).normalize) ∧
    (∀ s : Bool, ∀ k ∈ livePos (I.sDom s),
      (∀ st ∈ I.lay I.n, ¬ (I.feasible st = true ∧ sCoord s st = dval (I.sDom s) k)) →
      ∃ m, (k, m) ∈ (if s then I.emit.ps else I.emit.ws)) := by
  obtain ⟨db₂, h₂, rn, rs, hf, hrn, hc, hidx⟩ := I.forward_spec
  set f := I.forward with hfdef
  obtain ⟨db₃, h₃, s₃, hsl₃, hcov₃, hv₃⟩ := I.sLayer_spec rn.nodes f.1 db₂ h₂ hrn.nodes
  set sp := I.sLayer f.1 rn.nodes with hsp
  obtain ⟨db₄, h₄, s₄, hd₄, hall₄, hv₄⟩ := I.deadFinal_spec (sl := sp.2) rn.nodes sp.1 db₃ h₃
    (fun t ht => by rw [hv₃]; exact (hrn.nodes t ht).mono I s₃ le_rfl) hsl₃ hcov₃
  set dp := I.deadFinal sp.2 sp.1 rn.nodes with hdp
  have hA : (rn.nodes.map (·.st)).filter I.feasible = I.alive I.n := by
    simp only [alive, Nat.sub_self, DynamicProgramming.liveStates_zero, hrn.lay]
  obtain ⟨db₅, h₅, s₅, hall₅, hmap₅, hv₅⟩ := I.backAll_spec rs dp.1
    ((rn.nodes.map (·.st)).filter I.feasible) dp.2 I.n rn.nodes db₄ h₄
    (by rw [hv₄, hv₃]; exact hc.mono I (s₃.trans s₄) le_rfl) le_rfl hA hd₄
    (fun t ht hn => hall₄ t ht (by
      have : t.st ∈ rn.nodes.map (·.st) := List.mem_map_of_mem ht
      simpa [List.mem_filter, this] using hn))
  set bp := I.backAll dp.1 ((rn.nodes.map (·.st)).filter I.feasible) dp.2 rs with hbp
  obtain ⟨db₆, h₆, s₆, hys₆, hcov₆, hv₆⟩ := I.remAll_spec _ _ db₅ h₅ (fun x hx => by
    rw [hv₅]; exact hall₅ x hx)
  set rp := I.remAll bp.1 bp.2 with hrp
  have hs₆ := s₄.trans (s₅.trans s₆)
  obtain ⟨db₇, h₇, s₇, hys₇, hcov₇, -⟩ := I.remSum_spec false (L := rn.nodes) (sl := sp.2)
    (dl := dp.2) (a := rn.alo) (livePos I.wDom) rp.1 db₆ h₆ (hsl₃.mono I hs₆)
    (hd₄.mono I (s₅.trans s₆)) (s₃.trans hs₆ _ _ hrn.alo) hcov₃ hall₄ (fun k hk => hk)
  set rw' := I.remSum false rn.nodes sp.2 dp.2 rn.alo rp.1 (livePos I.wDom) with hrw
  obtain ⟨db₈, h₈, s₈, hys₈, hcov₈, -⟩ := I.remSum_spec true (L := rn.nodes) (sl := sp.2)
    (dl := dp.2) (a := rn.alo) (livePos I.pDom) rw'.1 db₇ h₇ (hsl₃.mono I (hs₆.trans s₇))
    (hd₄.mono I (s₅.trans (s₆.trans s₇))) (s₃.trans (hs₆.trans s₇) _ _ hrn.alo) hcov₃ hall₄
    (fun k hk => hk)
  have he : I.emit = ⟨(I.remSum true rn.nodes sp.2 dp.2 rn.alo rw'.1 (livePos I.pDom)).1,
      rp.2, rw'.2, (I.remSum true rn.nodes sp.2 dp.2 rn.alo rw'.1 (livePos I.pDom)).2⟩ := by
    simp only [emit]
    rw [← hfdef, hf]
    rfl
  rw [he]
  refine ⟨db₈, h₈, fun y hy => ?_, fun j hj k hk hall => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hys₆ y hy
    exact ⟨h1, h2, s₇.trans s₈ _ _ h3⟩
  · have hjr : j ∈ rs.map (·.i) := by rw [hidx]; simpa using hj
    rw [← hmap₅, List.map_map] at hjr
    obtain ⟨x, hx, hxj⟩ := List.mem_map.1 hjr
    simp only [Function.comp_apply] at hxj
    obtain ⟨nx, hnx⟩ := hall₅ x hx
    refine hcov₆ x hx k (hxj ▸ hk) ?_ |>.imp fun m hm => hxj ▸ hm
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro o ho
    have hu : o.u ∈ x.layer.nodes := by rw [← hnx.outs]; exact List.mem_map_of_mem ho
    have hst : o.u.st ∈ I.lay x.layer.i := by rw [← hnx.lay.lay]; exact List.mem_map_of_mem hu
    rw [hnx.alive, hxj]
    exact hall _ (hxj ▸ hst)
  · cases s
    · intro y hy
      obtain ⟨h1, h2⟩ := hys₇ y hy
      exact ⟨h1, s₈ _ _ h2⟩
    · exact hys₈
  · intro k hk hall
    have hcv := I.remSum_cover hrn.lay hall
    cases s
    · exact hcov₇ k hk hcv
    · exact hcov₈ k hk hcv

/-- **The propagator's proof runs, and derives the removal clause** `D ⇒ [x ≠ v]` of every removed
value: the checker, run on the formula with the direct literals preserved, reaches a database
holding the normalized removal clause of each removed value of an item, of `W` and of `P`. -/
public theorem runTop_propagate :
    ∃ s, runTop I.formula none (State.init I.formula none (some I.pres))
        I.propagate.proof.steps = some s ∧
      (∀ j k, (j, k) ∈ I.propagate.removed →
        ∃ m, lookup s.db m = some (I.remClause j k).normalize) ∧
      (∀ k ∈ I.propagate.removedW, ∃ m, lookup s.db m = some (I.remSClause false k).normalize) ∧
      ∀ k ∈ I.propagate.removedP, ∃ m, lookup s.db m = some (I.remSClause true k).normalize := by
  obtain ⟨db, h, hys, -, hss, -⟩ := I.emit_spec
  refine ⟨I.state db I.emit.acc.next, h.1, fun j k hm => ?_, fun k hm => ?_, fun k hm => ?_⟩
  · simp only [propagate, List.mem_map] at hm
    obtain ⟨y, hy, hyk⟩ := hm
    obtain ⟨-, -, hl⟩ := hys y hy
    rw [hyk] at hl
    exact ⟨y.2, hl⟩
  · simp only [propagate, List.mem_map] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    exact ⟨y.2, (hss false y hy).2⟩
  · simp only [propagate, List.mem_map] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    exact ⟨y.2, (hss true y hy).2⟩

/-- **The checker accepts the propagator's proof**, with the direct literals preserved. -/
public theorem checkRed_propagate :
    checkRed I.formula none I.propagate.proof (some I.pres) = true := by
  obtain ⟨s, hs, -⟩ := I.runTop_propagate
  rw [checkRed, hs]
  rfl

/-- **The removal clause of an item value holds exactly when** an assignment agreeing with the
antecedent does not give item `j` the value at position `k`. -/
public theorem holds_remClause_iff (j k : ℕ) (σ : ℕ → Bool) :
    (I.remClause j k).Holds σ ↔ (Consistent σ I.antecedent → σ (I.var j k) = false) := by
  rw [remClause_eq_clause]
  exact holds_clause_negD_iff I.antecedent _ σ

/-- **The removal clause of a value of a sum holds exactly when** an assignment agreeing with the
antecedent does not give the sum `s` (`W` for `false`, `P` for `true`) the value at position
`k`. -/
public theorem holds_remSClause_iff (s : Bool) (k : ℕ) (σ : ℕ → Bool) :
    (I.remSClause s k).Holds σ ↔
      (Consistent σ I.antecedent → σ ((if s then I.pBase else I.wBase) + k) = false) := by
  rw [remSClause_eq_clause]
  exact holds_clause_negD_iff I.antecedent _ σ

/-! ### The dynamic program is exact -/

/-- `∑_{j<i} a j (c j)`, the sum of a choice `c` of positions over the first `i` items. -/
def pre (a : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ := ((List.range i).map fun j => a j (c j)).sum

/-- The state of a choice after the first `i` items. -/
def stC (c : ℕ → ℕ) (i : ℕ) : St := (pre I.cw c i, pre I.cp c i)

/-- The choice `c` picks positions of the current domains for the items `i ≤ j < m`. -/
def Allowed (c : ℕ → ℕ) (i m : ℕ) : Prop := ∀ j, i ≤ j → j < m → c j ∈ livePos (I.dom j)

theorem pre_succ (a : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (i : ℕ) : pre a c (i + 1) = pre a c i + a i (c i) := by
  simp [pre, List.range_succ]

private theorem stC_succ (c : ℕ → ℕ) (i : ℕ) : I.stC c (i + 1) = I.succ i (I.stC c i) (c i) := by
  simp [stC, succ, pre_succ]

/-- **The layers are the reachable states**: the states of the choices allowed by the current
domains on the first `i` items. -/
theorem mem_lay_iff {i : ℕ} {st : St} : st ∈ I.lay i ↔ ∃ c, I.Allowed c 0 i ∧ I.stC c i = st := by
  have h := DynamicProgramming.mem_exactLayer_iff
    (layer := I.lay) (choices := fun j => livePos (I.dom j)) (step := I.succ)
    (init := (0, 0)) (stateOf := I.stC)
    rfl (fun _ _ => by simp only [lay, mem_nextL, eq_comm])
    (fun _ => rfl) (fun c j => I.stC_succ c j) (i := i) (st := st)
  simpa only [Allowed, Nat.zero_le, true_implies] using h

/-- The value at position `k` of item `j` is supported, in the dynamic program's terms. -/
private def SupN (j k : ℕ) : Prop :=
  ∃ c, I.Allowed c 0 I.n ∧ c j = k ∧ I.feasible (I.stC c I.n) = true

/-- **Completeness of the dynamic program**: if no transition by the position `k` out of layer
`j` reaches an alive state, the value is unsupported, and conversely. -/
theorem forall_not_alive_iff {j : ℕ} (hj : j < I.n) {k : ℕ} (hk : k ∈ livePos (I.dom j)) :
    (∀ st ∈ I.lay j, I.succ j st k ∉ I.alive (j + 1)) ↔ ¬ I.SupN j k := by
  have h := DynamicProgramming.forall_not_liveStates_iff
    (layer := I.lay) (choices := fun j => livePos (I.dom j)) (step := I.succ)
    (accept := I.feasible) (n := I.n) (init := (0, 0)) (stateOf := I.stC)
    rfl (fun _ _ => by simp only [lay, mem_nextL, eq_comm])
    (fun _ => rfl) (fun c j => I.stC_succ c j) hj hk
  simpa only [alive, SupN, Allowed, Nat.zero_le, true_implies] using h

/-- The value at position `k` of the sum `s` is supported, in the dynamic program's terms. -/
private def SupS (s : Bool) (k : ℕ) : Prop :=
  ∃ c, I.Allowed c 0 I.n ∧ I.feasible (I.stC c I.n) = true ∧
    sCoord s (I.stC c I.n) = dval (I.sDom s) k

theorem forall_not_final_iff (s : Bool) (k : ℕ) :
    (∀ st ∈ I.lay I.n, ¬ (I.feasible st = true ∧ sCoord s st = dval (I.sDom s) k)) ↔
      ¬ I.SupS s k := by
  constructor
  · rintro hall ⟨c, hc, hf, he⟩
    exact hall _ ((I.mem_lay_iff).2 ⟨c, hc, rfl⟩) ⟨hf, he⟩
  · rintro hns st hst ⟨hf, he⟩
    obtain ⟨c, hc, rfl⟩ := (I.mem_lay_iff).1 hst
    exact hns ⟨c, hc, hf, he⟩

/-! ### The assignment of a choice -/

/-- The assignment of the direct literals that picks the position `c j` of each item `j`, `kw`
of the weight and `kp` of the profit. -/
def asg (c : ℕ → ℕ) (kw kp : ℕ) (x : ℕ) : Bool :=
  if x < I.wBase then (List.range I.n).any (fun j => x == I.var j (c j))
  else if x < I.pBase then x - I.wBase == kw else x - I.pBase == kp

theorem asg_var {c : ℕ → ℕ} (hc : ∀ j < I.n, c j < I.len j) (kw kp : ℕ) {j k : ℕ}
    (hj : j < I.n) (hk : k < I.len j) : I.asg c kw kp (I.var j k) = (k == c j) := by
  have hlt : I.var j k < I.wBase := I.var_lt hj hk
  simp only [asg, hlt, ↓reduceIte]
  cases h : (k == c j)
  · simp only [List.any_eq_false, List.mem_range, beq_iff_eq]
    intro j' hj' he
    obtain ⟨rfl, rfl⟩ := I.var_inj hk (hc j' hj') he
    simp at h
  · simp only [beq_iff_eq] at h
    subst h
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨j, hj, rfl⟩

theorem asg_w (c : ℕ → ℕ) (kw kp : ℕ) {k : ℕ} (hk : k < I.wDom.length) :
    I.asg c kw kp (I.wBase + k) = (k == kw) := by
  simp [asg, pBase, hk]

theorem asg_p (c : ℕ → ℕ) (kw kp : ℕ) (k : ℕ) :
    I.asg c kw kp (I.pBase + k) = (k == kp) := by
  have : I.wBase ≤ I.pBase := by simp [pBase]
  simp only [asg, show ¬ I.pBase + k < I.wBase by omega, show ¬ I.pBase + k < I.pBase by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]

theorem picks_asg {c : ℕ → ℕ} (hc : ∀ j < I.n, c j < I.len j) (kw kp : ℕ) {j : ℕ}
    (hj : j < I.n) : I.Picks (I.asg c kw kp) j (c j) :=
  ⟨hc j hj, by rw [I.asg_var hc kw kp hj (hc j hj)]; simp,
    fun k' hk' hne => by rw [I.asg_var hc kw kp hj hk']; simpa using hne⟩

theorem part_of_picks {σ : ℕ → Bool} {c : ℕ → ℕ} (hc : ∀ j < I.n, I.Picks σ j (c j))
    (a : ℕ → ℕ → ℕ) : ∀ {i : ℕ}, i ≤ I.n → part σ (I.flat a) true (I.off i) = pre a c i
  | 0, _ => by simp [off, pre, part]
  | i + 1, hi => by
    rw [I.part_off_succ _ a true (by omega), part_of_picks hc a (by omega),
      I.rowPart_true (hc i (by omega)) a, pre_succ]

theorem picksD_w {c : ℕ → ℕ} {kw kp : ℕ} (hkw : kw < I.wDom.length) :
    PicksD (I.asg c kw kp) I.wDom I.wBase kw :=
  ⟨hkw, by rw [I.asg_w c kw kp hkw]; simp,
    fun k' hk' hne => by rw [I.asg_w c kw kp hk']; simpa using hne⟩

theorem picksD_p {c : ℕ → ℕ} {kw kp : ℕ} (hkp : kp < I.pDom.length) :
    PicksD (I.asg c kw kp) I.pDom I.pBase kp :=
  ⟨hkp, by rw [I.asg_p c kw kp kp]; simp,
    fun k' _ hne => by rw [I.asg_p c kw kp k']; simpa using hne⟩

/-- **The sum inequalities at an assignment picking the positions `c j` of the items, `kw` of `W`
and `kp` of `P`**: those of the weight hold exactly when the value at `kw` is the weight of `c`, and
those of the profit exactly when the value at `kp` is its profit. -/
theorem holds_links_iff {σ : ℕ → Bool} {c : ℕ → ℕ} {kw kp : ℕ}
    (hc : ∀ j < I.n, I.Picks σ j (c j)) (hkw : PicksD σ I.wDom I.wBase kw)
    (hkp : PicksD σ I.pDom I.pBase kp) :
    (I.linkW₁.Holds σ ∧ I.linkW₂.Holds σ ↔ dval I.wDom kw = pre I.cw c I.n) ∧
      (I.linkP₁.Holds σ ∧ I.linkP₂.Holds σ ↔ dval I.pDom kp = pre I.cp c I.n) := by
  have hpw := I.part_of_picks hc I.cw le_rfl
  have hpp := I.part_of_picks hc I.cp le_rfl
  have aw := part_add_part σ (I.flat I.cw) true (I.off I.n)
  have ap := part_add_part σ (I.flat I.cp) true (I.off I.n)
  have sw := sPart_add σ I.wDom I.wBase true
  have sp := sPart_add σ I.pDom I.pBase true
  have tw := sPart_true hkw
  have tp := sPart_true hkp
  simp only [Bool.not_true] at aw ap sw sp
  simp only [linkW₁, linkW₂, linkP₁, linkP₂, Holds, lhs_append, lhs_terms, lhs_sTerms, tot_eq]
  simp only [sPart] at *
  exact ⟨⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨by omega, by omega⟩⟩,
    ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨by omega, by omega⟩⟩⟩

/-- **An assignment picking the positions `c j` of the items, `kw` of `W` and `kp` of `P` solves
the formula** when the weight and the profit of `c` are the values at `kw` and `kp`. -/
theorem holds_formula_of {σ : ℕ → Bool} {c : ℕ → ℕ} {kw kp : ℕ}
    (hc : ∀ j < I.n, I.Picks σ j (c j)) (hkw : PicksD σ I.wDom I.wBase kw)
    (hkp : PicksD σ I.pDom I.pBase kp)
    (hw : dval I.wDom kw = pre I.cw c I.n) (hp : dval I.pDom kp = pre I.cp c I.n) :
    ∀ c' ∈ I.formula, c'.Holds σ := by
  have hW := (I.holds_links_iff hc hkw hkp).1.2 hw
  have hP := (I.holds_links_iff hc hkw hkp).2.2 hp
  intro c' hc'
  simp only [formula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hc'
  rcases hc' with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩
  · exact hW.1
  · exact hW.2
  · exact hP.1
  · exact hP.2
  · exact (holds_alo _ _ _).2 ⟨kw, hkw.1, hkw.2.1⟩
  · exact holds_amo_of (k := kw) hkw.2.2
  · exact (holds_alo _ _ _).2 ⟨kp, hkp.1, hkp.2.1⟩
  · exact holds_amo_of (k := kp) hkp.2.2
  · exact (holds_alo _ _ _).2 ⟨c j, (hc j hj).1, (hc j hj).2.1⟩
  · exact holds_amo_of (k := c j) (hc j hj).2.2

/-- **The assignment of a choice solves the formula** when the weight and the profit are the
values it picks for `W` and `P`. -/
theorem holds_formula_asg {c : ℕ → ℕ} (hc : ∀ j < I.n, c j < I.len j) {kw kp : ℕ}
    (hkw : kw < I.wDom.length) (hkp : kp < I.pDom.length)
    (hw : dval I.wDom kw = pre I.cw c I.n) (hp : dval I.pDom kp = pre I.cp c I.n) :
    ∀ c' ∈ I.formula, c'.Holds (I.asg c kw kp) :=
  I.holds_formula_of (fun _ hj => I.picks_asg hc kw kp hj) (I.picksD_w hkw) (I.picksD_p hkp) hw hp

/-- **An assignment picking positions of the current domains agrees with the antecedent.** -/
theorem consistent_of {σ : ℕ → Bool} {c : ℕ → ℕ} {kw kp : ℕ}
    (hc : ∀ j < I.n, I.Picks σ j (c j)) (hcl : ∀ j < I.n, dlive (I.dom j) (c j) = true)
    (hkw : PicksD σ I.wDom I.wBase kw) (hkwl : dlive I.wDom kw = true)
    (hkp : PicksD σ I.pDom I.pBase kp) (hkpl : dlive I.pDom kp = true) :
    Consistent σ I.antecedent := by
  intro l hl
  simp only [antecedent, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_range] at hl
  rcases hl with (⟨j, hj, k, hk, hl⟩ | ⟨k, hk, hl⟩) | ⟨k, hk, hl⟩ <;>
    split_ifs at hl with hlv <;> cases hl
  · have hne : k ≠ c j := fun h => by rw [h, hcl j hj] at hlv; exact hlv rfl
    simp [(hc j hj).2.2 k hk hne]
  · have hne : k ≠ kw := fun h => by rw [h, hkwl] at hlv; exact hlv rfl
    simp [hkw.2.2 k hk hne]
  · have hne : k ≠ kp := fun h => by rw [h, hkpl] at hlv; exact hlv rfl
    simp [hkp.2.2 k hk hne]

/-- **The assignment of an allowed choice agrees with the antecedent.** -/
theorem consistent_asg {c : ℕ → ℕ} (hc : I.Allowed c 0 I.n) {kw kp : ℕ}
    (hkw : kw ∈ livePos I.wDom) (hkp : kp ∈ livePos I.pDom) :
    Consistent (I.asg c kw kp) I.antecedent := by
  have hc' : ∀ j < I.n, c j < I.len j := fun j hj => (mem_livePos.1 (hc j (Nat.zero_le _) hj)).1
  exact I.consistent_of (fun _ hj => I.picks_asg hc' kw kp hj)
    (fun j hj => (mem_livePos.1 (hc j (Nat.zero_le _) hj)).2) (I.picksD_w (mem_livePos.1 hkw).1)
    (mem_livePos.1 hkw).2 (I.picksD_p (mem_livePos.1 hkp).1) (mem_livePos.1 hkp).2

theorem exists_of_feasible {st : St} (h : I.feasible st = true) :
    (∃ kw ∈ livePos I.wDom, dval I.wDom kw = st.1) ∧
      ∃ kp ∈ livePos I.pDom, dval I.pDom kp = st.2 := by
  simpa [feasible, List.any_eq_true] using h

/-- A constraint of the database over the direct literals holds at every solution of the formula,
by the Boolean emitter's `holds_of_runTop`. -/
theorem holds_of_run {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run e db) {k : ℕ}
    {c : PBConstr} (hk : lookup db k = some c) (hv : ∀ x ∈ c.vars, x < I.M) {σ : ℕ → Bool}
    (hσ : ∀ c ∈ I.formula, c.Holds σ) : c.Holds σ :=
  Knapsack.Inst.holds_of_runTop (s := I.state db e.next) h.1 rfl rfl rfl hk
    (fun x hx => by simpa [pres] using hv x hx) hσ

/-! ### The encoding is exact -/

/-- **The weight of a choice** `c` of positions: `∑ⱼ wⱼ vⱼ`, `vⱼ` the value at position `c j` of
item `j`. -/
@[expose] public def weight (c : ℕ → ℕ) : ℕ := ((List.range I.n).map fun j => I.cw j (c j)).sum

/-- **The profit of a choice** `c` of positions: `∑ⱼ pⱼ vⱼ`, `vⱼ` the value at position `c j` of
item `j`. -/
@[expose] public def profit (c : ℕ → ℕ) : ℕ := ((List.range I.n).map fun j => I.cp j (c j)).sum

private theorem mem_formula_item {j : ℕ} (hj : j < I.n) :
    alo (I.off j) (I.len j) ∈ I.formula ∧ amo (I.off j) (I.len j) ∈ I.formula :=
  ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp⟩),
    List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp⟩)⟩

/-- The exactly-one constraints of a domain and the assignment's choice in it. -/
private theorem picksD_of {σ : ℕ → Bool} {D : Dom} {base : ℕ} (h₁ : (alo base D.length).Holds σ)
    (h₂ : (amo base D.length).Holds σ) : ∃ k, PicksD σ D base k := by
  obtain ⟨k, hk, hσ⟩ := (holds_alo σ _ _).1 h₁
  exact ⟨k, hk, hσ, fun k' hk' hne => eq_false_of_amo h₂ hk hσ hk' hne⟩

/-- **The encoding is exact**: an assignment satisfies the formula and agrees with the antecedent
exactly when its direct literals pick a position `c j` of the current domain of each item `j`, a
position `kw` of that of `W` and `kp` of that of `P`, the values at `kw` and `kp` being the weight
and the profit of `c`. -/
public theorem holds_formula_iff (σ : ℕ → Bool) :
    ((∀ c ∈ I.formula, c.Holds σ) ∧ Consistent σ I.antecedent) ↔
      ∃ c kw kp, (∀ j < I.n, c j ∈ livePos (I.dom j)) ∧ kw ∈ livePos I.wDom ∧
        kp ∈ livePos I.pDom ∧ dval I.wDom kw = I.weight c ∧ dval I.pDom kp = I.profit c ∧
        (∀ j < I.n, ∀ k < I.len j, σ (I.var j k) = (k == c j)) ∧
        (∀ k < I.wDom.length, σ (I.wBase + k) = (k == kw)) ∧
        ∀ k < I.pDom.length, σ (I.pBase + k) = (k == kp) := by
  constructor
  · rintro ⟨hF, hD⟩
    have hex : ∀ j, j < I.n → ∃ k, I.Picks σ j k := fun j hj =>
      picksD_of (D := I.dom j) (hF _ (I.mem_formula_item hj).1) (hF _ (I.mem_formula_item hj).2)
    choose! c hc using hex
    obtain ⟨kw, hpw⟩ := picksD_of (D := I.wDom) (base := I.wBase)
      (hF _ (List.mem_append_left _ (by simp))) (hF _ (List.mem_append_left _ (by simp)))
    obtain ⟨kp, hpp⟩ := picksD_of (D := I.pDom) (base := I.pBase)
      (hF _ (List.mem_append_left _ (by simp))) (hF _ (List.mem_append_left _ (by simp)))
    have hlive : ∀ j < I.n, dlive (I.dom j) (c j) = true := fun j hj => by
      by_contra hl
      have := lit_of hD (I.mem_antecedent_item hj (hc j hj).1 (by simpa using hl))
      simp [(hc j hj).2.1] at this
    have hlw : dlive I.wDom kw = true := by
      by_contra hl
      have := lit_of hD (I.mem_antecedent_sum false (k := kw) hpw.1 (by simpa [sDom] using hl))
      simp [sBase, hpw.2.1] at this
    have hlp : dlive I.pDom kp = true := by
      by_contra hl
      have := lit_of hD (I.mem_antecedent_sum true (k := kp) hpp.1 (by simpa [sDom] using hl))
      simp [sBase, hpp.2.1] at this
    have hL := I.holds_links_iff hc hpw hpp
    refine ⟨c, kw, kp, fun j hj => mem_livePos.2 ⟨(hc j hj).1, hlive j hj⟩,
      mem_livePos.2 ⟨hpw.1, hlw⟩, mem_livePos.2 ⟨hpp.1, hlp⟩,
      hL.1.1 ⟨hF _ (List.mem_append_left _ (by simp)), hF _ (List.mem_append_left _ (by simp))⟩,
      hL.2.1 ⟨hF _ (List.mem_append_left _ (by simp)), hF _ (List.mem_append_left _ (by simp))⟩,
      fun j hj k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · by_cases h : k = c j
      · rw [h, (hc j hj).2.1]; simp
      · rw [(hc j hj).2.2 k hk h]; simp [h]
    · by_cases h : k = kw
      · rw [h, hpw.2.1]; simp
      · rw [hpw.2.2 k hk h]; simp [h]
    · by_cases h : k = kp
      · rw [h, hpp.2.1]; simp
      · rw [hpp.2.2 k hk h]; simp [h]
  · rintro ⟨c, kw, kp, hc, hkw, hkp, hw, hp, hσc, hσw, hσp⟩
    have hpk : ∀ j < I.n, I.Picks σ j (c j) := fun j hj => by
      have hlt := (mem_livePos.1 (hc j hj)).1
      exact ⟨hlt, by rw [hσc j hj _ hlt]; simp,
        fun k' hk' hne => by rw [hσc j hj k' hk']; simpa using hne⟩
    have hpw : PicksD σ I.wDom I.wBase kw := ⟨(mem_livePos.1 hkw).1,
      by rw [hσw _ (mem_livePos.1 hkw).1]; simp,
      fun k' hk' hne => by rw [hσw k' hk']; simpa using hne⟩
    have hpp : PicksD σ I.pDom I.pBase kp := ⟨(mem_livePos.1 hkp).1,
      by rw [hσp _ (mem_livePos.1 hkp).1]; simp,
      fun k' hk' hne => by rw [hσp k' hk']; simpa using hne⟩
    exact ⟨I.holds_formula_of hpk hpw hpp hw hp, I.consistent_of hpk
      (fun j hj => (mem_livePos.1 (hc j hj)).2) hpw (mem_livePos.1 hkw).2 hpp (mem_livePos.1 hkp).2⟩

/-! ### The removals are exactly the unsupported values -/

/-- **A solution under the current domains**: a choice `c` of positions of the current domains of
the items whose weight and profit are values of the current domains of `W` and `P`. -/
@[expose] public def Solution (c : ℕ → ℕ) : Prop :=
  (∀ j < I.n, c j ∈ livePos (I.dom j)) ∧ (∃ kw ∈ livePos I.wDom, dval I.wDom kw = I.weight c) ∧
    ∃ kp ∈ livePos I.pDom, dval I.pDom kp = I.profit c

/-- **The value at position `k` of item `j` is supported**: `j` is an item and some solution
under the current domains picks the position `k` for it. -/
@[expose] public def SupportedN (j k : ℕ) : Prop := j < I.n ∧ ∃ c, I.Solution c ∧ c j = k

/-- **The value at position `k` of the sum `s` is supported** (`W` for `false`, `P` for `true`):
the position is in the current domain and the value there is the weight, or the profit, of some
solution under the current domains. -/
@[expose] public def SupportedS (s : Bool) (k : ℕ) : Prop :=
  k ∈ livePos (if s then I.pDom else I.wDom) ∧ ∃ c, I.Solution c ∧
    dval (if s then I.pDom else I.wDom) k = if s then I.profit c else I.weight c

private theorem solution_iff (c : ℕ → ℕ) :
    I.Solution c ↔ I.Allowed c 0 I.n ∧ I.feasible (I.stC c I.n) = true := by
  simp only [Solution, Allowed, feasible, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hc, ⟨kw, hkw, hw⟩, kp, hkp, hp⟩
    exact ⟨fun j _ hj => hc j hj, ⟨kw, hkw, hw⟩, kp, hkp, hp⟩
  · rintro ⟨hc, ⟨kw, hkw, hw⟩, kp, hkp, hp⟩
    exact ⟨fun j hj => hc j (Nat.zero_le _) hj, ⟨kw, hkw, hw⟩, kp, hkp, hp⟩

private theorem supportedN_iff (j k : ℕ) : I.SupportedN j k ↔ j < I.n ∧ I.SupN j k := by
  constructor
  · rintro ⟨hj, c, hs, hcj⟩
    obtain ⟨ha, hf⟩ := (I.solution_iff c).1 hs
    exact ⟨hj, c, ha, hcj, hf⟩
  · rintro ⟨hj, c, ha, hcj, hf⟩
    exact ⟨hj, c, (I.solution_iff c).2 ⟨ha, hf⟩, hcj⟩

private theorem supportedS_iff (s : Bool) (k : ℕ) :
    I.SupportedS s k ↔ k ∈ livePos (I.sDom s) ∧ I.SupS s k := by
  have hco : ∀ c, sCoord s (I.stC c I.n) = if s then I.profit c else I.weight c := by
    intro c; cases s <;> rfl
  constructor
  · rintro ⟨hk, c, hs, he⟩
    obtain ⟨ha, hf⟩ := (I.solution_iff c).1 hs
    exact ⟨hk, c, ha, hf, by rw [hco]; exact he.symm⟩
  · rintro ⟨hk, c, ha, hf, he⟩
    exact ⟨hk, c, (I.solution_iff c).2 ⟨ha, hf⟩, by rw [← hco]; exact he.symm⟩

private theorem mem_removed_iff' {j k : ℕ} :
    (j, k) ∈ I.propagate.removed ↔ j < I.n ∧ k ∈ livePos (I.dom j) ∧ ¬ I.SupN j k := by
  obtain ⟨db, h, hys, hcov, -, -⟩ := I.emit_spec
  constructor
  · intro hm
    simp only [propagate, List.mem_map] at hm
    obtain ⟨y, hy, hyk⟩ := hm
    obtain ⟨hb, hj, hl⟩ := hys y hy
    rw [hyk] at hb hj hl
    refine ⟨hj, hb, fun ⟨c, hc, hcj, hfin⟩ => ?_⟩
    obtain ⟨⟨kw, hkw, hw⟩, ⟨kp, hkp, hp⟩⟩ := I.exists_of_feasible hfin
    have hc' : ∀ j < I.n, c j < I.len j := fun j hj => (mem_livePos.1 (hc j (Nat.zero_le _) hj)).1
    have hcl := I.holds_of_run h hl
      (fun _ hx => vars_clause_append (fun _ hl => I.vars_antecedent hl)
        (by
          intro l hl
          simp only [List.mem_singleton] at hl; subst hl
          have := I.var_lt (i := I.n) hj (mem_livePos.1 hb).1
          have := I.wBase_le_M; simp only [wBase] at *; omega)
        (mem_vars_of_mem_vars_normalize hx))
      (I.holds_formula_asg hc' (kw := kw) (kp := kp) (mem_livePos.1 hkw).1 (mem_livePos.1 hkp).1
        hw hp)
    rw [remClause_eq_clause] at hcl
    have hfalse := holds_clause_negD_false (I.consistent_asg hc hkw hkp) hcl
    simp [I.asg_var hc' _ _ hj (mem_livePos.1 hb).1, hcj] at hfalse
  · rintro ⟨hj, hk, hns⟩
    obtain ⟨m, hm⟩ := hcov j hj k hk ((I.forall_not_alive_iff hj hk).2 hns)
    exact List.mem_map.2 ⟨_, hm, rfl⟩

private theorem mem_removedS_iff' (s : Bool) {k : ℕ} :
    k ∈ (if s then I.propagate.removedP else I.propagate.removedW) ↔
      k ∈ livePos (I.sDom s) ∧ ¬ I.SupS s k := by
  obtain ⟨db, h, -, -, hys, hcov⟩ := I.emit_spec
  have hrem : (if s then I.propagate.removedP else I.propagate.removedW) =
      (if s then I.emit.ps else I.emit.ws).map (·.1) := by
    cases s <;> rfl
  rw [hrem]
  constructor
  · intro hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hb, hl⟩ := hys s y hy
    refine ⟨hb, fun ⟨c, hc, hfin, he⟩ => ?_⟩
    obtain ⟨⟨kw, hkw, hw⟩, ⟨kp, hkp, hp⟩⟩ := I.exists_of_feasible hfin
    have hc' : ∀ j < I.n, c j < I.len j := fun j hj => (mem_livePos.1 (hc j (Nat.zero_le _) hj)).1
    -- The position `y.1` for the sum `s`, the found one for the other.
    obtain ⟨kw', kp', hkw', hkp', hw', hp', hsk⟩ : ∃ kw' kp', kw' ∈ livePos I.wDom ∧
        kp' ∈ livePos I.pDom ∧ dval I.wDom kw' = pre I.cw c I.n ∧
        dval I.pDom kp' = pre I.cp c I.n ∧ I.asg c kw' kp' (I.sBase s + y.1) = true := by
      cases s
      · refine ⟨y.1, kp, hb, hkp, ?_, hp, ?_⟩
        · simpa [sCoord, stC, sDom] using he.symm
        · simp [sBase, I.asg_w c _ _ (mem_livePos.1 hb).1]
      · refine ⟨kw, y.1, hkw, hb, hw, ?_, ?_⟩
        · simpa [sCoord, stC, sDom] using he.symm
        · simp [sBase, I.asg_p]
    have hcl := I.holds_of_run h hl
      (fun _ hx => vars_clause_append (fun _ hl => I.vars_antecedent hl)
        (by
          intro l hl
          simp only [List.mem_singleton] at hl; subst hl
          have := I.sBase_add_le_M s; have := (mem_livePos.1 hb).1
          have : (if s then I.pBase else I.wBase) = I.sBase s := rfl
          omega) (mem_vars_of_mem_vars_normalize hx))
      (I.holds_formula_asg hc' (mem_livePos.1 hkw').1 (mem_livePos.1 hkp').1 hw' hp')
    rw [remSClause_eq_clause] at hcl
    have hfalse := holds_clause_negD_false (I.consistent_asg hc hkw' hkp') hcl
    simp [hsk] at hfalse
  · rintro ⟨hk, hns⟩
    obtain ⟨m, hm⟩ := hcov s k hk ((I.forall_not_final_iff s k).2 hns)
    exact List.mem_map.2 ⟨_, hm, rfl⟩

/-- **The removed values of the items are exactly the unsupported values of their current
domains.** The direction "removed ⇒ unsupported" holds because the checker accepts the proof,
which derives `D ⇒ [xⱼ ≠ v]`; the converse is the exactness of the dynamic program. -/
public theorem mem_removed_iff {j k : ℕ} :
    (j, k) ∈ I.propagate.removed ↔ j < I.n ∧ k ∈ livePos (I.dom j) ∧ ¬ I.SupportedN j k := by
  rw [I.mem_removed_iff', I.supportedN_iff]
  constructor
  · rintro ⟨hj, hk, hn⟩; exact ⟨hj, hk, fun h => hn h.2⟩
  · rintro ⟨hj, hk, hn⟩; exact ⟨hj, hk, fun h => hn ⟨hj, h⟩⟩

private theorem mem_removedS_iff (s : Bool) {k : ℕ} :
    k ∈ (if s then I.propagate.removedP else I.propagate.removedW) ↔
      k ∈ livePos (I.sDom s) ∧ ¬ I.SupportedS s k := by
  rw [I.mem_removedS_iff', I.supportedS_iff]
  constructor
  · rintro ⟨hk, hn⟩; exact ⟨hk, fun h => hn h.2⟩
  · rintro ⟨hk, hn⟩; exact ⟨hk, fun h => hn ⟨hk, h⟩⟩

/-- **The removed values of the weight are exactly the unsupported values of its current
domain**: the remaining ones are the weights of the feasible states of the last layer. -/
public theorem mem_removedW_iff {k : ℕ} :
    k ∈ I.propagate.removedW ↔ k ∈ livePos I.wDom ∧ ¬ I.SupportedS false k :=
  I.mem_removedS_iff false

/-- **The removed values of the profit are exactly the unsupported values of its current
domain.** -/
public theorem mem_removedP_iff {k : ℕ} :
    k ∈ I.propagate.removedP ↔ k ∈ livePos I.pDom ∧ ¬ I.SupportedS true k :=
  I.mem_removedS_iff true

end Inst

end Cslib.Logic.PL.VeriPB.Knapsack.Trick
