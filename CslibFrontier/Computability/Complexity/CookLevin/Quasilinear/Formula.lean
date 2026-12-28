/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Clause
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Structure
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
import CslibFrontier.Foundations.Data.List.GetD

/-!
# The quasilinear formula of a layout

The formula of a layout (`Cslib.Complexity.CookLevin.Quasilinear.Layout.formula`) consists of its
first `2 ^ addressBits` clauses (`Layout.clauseAt`). Every clause has three literals, every
variable is below `2 ^ variableBits`, and an assignment satisfies the formula exactly when it
meets every constraint (`Layout.eval_formula_iff`).

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.formula`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.eval_formula_iff`.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.satisfiable_formula_iff`.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.length_of_mem_formula`,
  `Layout.lt_of_mem_formula`, `Layout.length_formula`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.Logic.PL

namespace Layout

variable (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)

/-- The formula of a layout: its first `2 ^ addressBits` clauses. -/
@[expose] def formula : CNF ℕ :=
  (List.range (2 ^ Λ.addressBits D.pairs.length)).map (Λ.clauseAt D X)

/-- The formula has `2 ^ addressBits` clauses. -/
@[simp] theorem length_formula : (Λ.formula D X).length = 2 ^ Λ.addressBits D.pairs.length := by
  simp [formula]

/-- Every clause of a gate has three literals. -/
private theorem length_clause (g : Gate) (s : ℕ) : (g.clause s).length = 3 := by
  unfold Gate.clause
  split_ifs <;> rfl

/-- Every clause with an index has three literals. -/
theorem length_clauseAt (i : ℕ) : (Λ.clauseAt D X i).length = 3 := by
  unfold clauseAt blockClause
  split_ifs
  exacts [length_clause _ _, length_clause _ _, rfl]

/-- Every clause of the formula has three literals. -/
theorem length_of_mem_formula {d : Clause ℕ} (hd : d ∈ Λ.formula D X) : d.length = 3 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
  exact Λ.length_clauseAt D X i

/-- The tautology is satisfied by every assignment. -/
private theorem eval_tautClause (σ : ℕ → Bool) : Clause.eval σ tautClause = true := by
  cases h : σ 0 <;> simp [tautClause, Clause.eval, Literal.eval, h]

/-- A constraint has at most `G` gates. -/
private theorem length_famGates_le (hD : D.Fits Λ) (fam : Family) (inst : ℕ) :
    (Λ.famGates D X fam inst).length ≤ Λ.G D.pairs.length := by
  unfold famGates G
  rw [List.length_append]
  have := Λ.length_famDefs_le D X hD fam inst
  have := Λ.length_famCons_le D X fam inst
  omega

/-- A switch has one gate. -/
private theorem length_famGates_switch (inst : ℕ) : (Λ.famGates D X .switch inst).length = 1 :=
  rfl

/-- Clause `4 · inst + s` is slot `s` of the gate of switch `inst`. -/
private theorem clauseAt_switch {inst s : ℕ} (hinst : inst < Λ.count .switch) (hs : s < 4) :
    Λ.clauseAt D X (4 * inst + s) = ((Λ.famGates D X .switch inst).getD 0 default).clause s := by
  have h1 : (4 * inst + s) / 4 = inst := by omega
  have h2 : (4 * inst + s) % 4 = s := by omega
  unfold clauseAt
  rw [countAt_index, ite_eq_left (by omega), h1, h2, famGatesAt_index]

/-- Clause `4 · count switch + ((fam · MAXI + inst) · G + j) · 4 + s` is slot `s` of gate `j` of a
constraint other than a switch. -/
private theorem clauseAt_index (hD : D.Fits Λ) {fam : Family} (hfam : fam ≠ .switch)
    {inst j s : ℕ} (hinst : inst < Λ.count fam) (hj : j < (Λ.famGates D X fam inst).length)
    (hs : s < 4) :
    Λ.clauseAt D X
        (4 * Λ.count .switch + (((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) * 4 + s)) =
      ((Λ.famGates D X fam inst).getD j default).clause s := by
  have hjG : j < Λ.G D.pairs.length := lt_of_lt_of_le hj (Λ.length_famGates_le D X hD _ _)
  have hM := Λ.count_le_MAXI hfam
  have h4 := And.intro
      (Nat.mul_add_div_of_lt ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) hs)
      (Nat.mul_add_mod_of_lt (a := (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) hs)
  have hG := And.intro (Nat.mul_add_div_of_lt (fam.index * Λ.MAXI + inst) hjG)
      (Nat.mul_add_mod_of_lt (a := fam.index * Λ.MAXI + inst) hjG)
  have hI := And.intro (Nat.mul_add_div_of_lt fam.index (show inst < Λ.MAXI by omega))
      (Nat.mul_add_mod_of_lt (a := fam.index) (show inst < Λ.MAXI by omega))
  unfold clauseAt
  rw [countAt_index, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold blockClause
  rw [h4.1, h4.2, hG.1, hG.2, hI.1, hI.2, countAt_index, famGatesAt_index,
    ite_eq_left ⟨hinst, hj⟩]

/-- The number of the clause of slot `s` of gate `j` of a constraint other than a switch is in
range. -/
private theorem index_lt {fam : Family} (hfam : fam ≠ .switch) {inst j s : ℕ}
    (hinst : inst < Λ.count fam) (hj : j < Λ.G D.pairs.length) (hs : s < 4) :
    4 * Λ.count .switch + (((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) * 4 + s) <
      2 ^ Λ.addressBits D.pairs.length := by
  have hM := Λ.count_le_MAXI hfam
  have hf : fam.index < 7 := by cases fam <;> first | decide | exact absurd rfl hfam
  have h1 : fam.index * Λ.MAXI + inst < 7 * Λ.MAXI :=
    (congrArg (· + inst) (Nat.mul_comm _ _)).trans_lt
      (Nat.mul_add_lt_mul_of_lt_of_lt hf (by omega))
  have h2 : (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j <
      7 * Λ.MAXI * Λ.G D.pairs.length :=
    (congrArg (· + j) (Nat.mul_comm _ _)).trans_lt (Nat.mul_add_lt_mul_of_lt_of_lt h1 hj)
  have h3 := Nat.mul_add_lt_mul_of_lt_of_lt h2 hs
  have h4 := Λ.le_two_pow_addressBits D.pairs.length
  have : 7 * Λ.MAXI * Λ.G D.pairs.length * 4 = 28 * Λ.MAXI * Λ.G D.pairs.length := by ring
  omega

/-- An assignment meeting all constraints satisfies every clause of the blocks. -/
private theorem eval_blockClause {σ : ℕ → Bool} (hσ : Λ.Sat D X σ) (i : ℕ) :
    Clause.eval σ (Λ.blockClause D X i) = true := by
  unfold blockClause
  split_ifs with hc
  · obtain ⟨hinst, hj⟩ := hc
    obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_eight_of_lt_countAt hinst)
    rw [← hfam, countAt_index] at hinst
    rw [← hfam, famGatesAt_index] at hj ⊢
    have hg := hσ _ _ hinst _ (List.getD_mem default hj)
    exact (Gate.forall_clause_iff σ _).2 hg _ (Nat.mod_lt _ (by omega))
  · exact eval_tautClause σ

/-- An assignment satisfies the formula exactly when that same assignment meets
every gate constraint of the layout. -/
theorem eval_formula_iff (hD : D.Fits Λ) (σ : ℕ → Bool) :
    CNF.eval σ (Λ.formula D X) = true ↔ Λ.Sat D X σ := by
  rw [formula, CNF.eval_map_eq_true_iff]
  constructor
  · intro hσ fam inst hinst g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [← Gate.forall_clause_iff]
    intro s hs
    have e : (Λ.famGates D X fam inst).getD j default = (Λ.famGates D X fam inst)[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [← e]
    by_cases hfam : fam = .switch
    · subst hfam
      have hj0 : j = 0 := by
        have := Λ.length_famGates_switch D X inst
        omega
      subst hj0
      rw [← Λ.clauseAt_switch D X hinst hs]
      refine hσ _ (List.mem_range.2 ?_)
      have := Λ.le_two_pow_addressBits D.pairs.length
      omega
    · rw [← Λ.clauseAt_index D X hD hfam hinst hj hs]
      exact hσ _ (List.mem_range.2 (Λ.index_lt D hfam hinst
        (lt_of_lt_of_le hj (Λ.length_famGates_le D X hD _ _)) hs))
  · intro hσ i _
    unfold clauseAt
    split_ifs with hc
    · rw [countAt_index] at hc
      have hi : i / 4 < Λ.count .switch := by omega
      rw [famGatesAt_index]
      have h0 : 0 < (Λ.famGates D X .switch (i / 4)).length := Nat.one_pos
      exact (Gate.forall_clause_iff σ _).2 (hσ _ _ hi _ (List.getD_mem default h0)) _
        (Nat.mod_lt _ (by omega))
    · exact Λ.eval_blockClause D X hσ _

/-- **The formula is satisfiable exactly when all constraints can be met.** -/
theorem satisfiable_formula_iff (hD : D.Fits Λ) :
    (Λ.formula D X).Satisfiable ↔ ∃ σ : ℕ → Bool, Λ.Sat D X σ :=
  exists_congr (Λ.eval_formula_iff D X hD)

/-- The variables of the clauses of a gate are among its output and arguments. -/
private theorem fst_mem_clause {g : Gate} {s : ℕ} {l : ℕ × Bool} (hl : l ∈ g.clause s) :
    l.1 = g.out ∨ l.1 = g.a ∨ l.1 = g.b ∨ l.1 = g.c := by
  unfold Gate.clause at hl
  dsimp only at hl
  split_ifs at hl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp

/-- The variables of the clauses of a gate of a constraint are below `2 ^ variableBits`. -/
private theorem lt_of_mem_gate (hD : D.Fits Λ) {fam : Family} {inst j s : ℕ}
    (hinst : inst < Λ.count fam) (hj : j < (Λ.famGates D X fam inst).length) {l : ℕ × Bool}
    (hl : l ∈ ((Λ.famGates D X fam inst).getD j default).clause s) :
    l.1 < 2 ^ Λ.variableBits D.pairs.length := by
  have hbound := Λ.lt_two_pow_variableBits D.pairs.length
  have hv := Λ.vars_famGates_lt D X hD hinst (List.getD_mem default hj)
  generalize (Λ.famGates D X fam inst).getD j default = g at hv hl
  rcases fst_mem_clause hl with h | h | h | h <;> rw [h] <;> omega

/-- The variables of every clause with an index are below `2 ^ variableBits`. -/
theorem lt_of_mem_clauseAt (hD : D.Fits Λ) {i : ℕ} {l : ℕ × Bool}
    (hl : l ∈ Λ.clauseAt D X i) : l.1 < 2 ^ Λ.variableBits D.pairs.length := by
  unfold clauseAt blockClause at hl
  split_ifs at hl with hc hb
  · rw [countAt_index] at hc
    have hi : i / 4 < Λ.count .switch := by omega
    rw [famGatesAt_index] at hl
    exact Λ.lt_of_mem_gate D X hD hi (show 0 < (Λ.famGates D X .switch (i / 4)).length from
      Nat.one_pos) hl
  · obtain ⟨hinst, hj⟩ := hb
    obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_eight_of_lt_countAt hinst)
    rw [← hfam, Λ.countAt_index fam] at hinst
    rw [← hfam, Λ.famGatesAt_index D X fam] at hj hl
    exact Λ.lt_of_mem_gate D X hD hinst hj hl
  · simp only [tautClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    have h0 : 0 < 2 ^ Λ.variableBits D.pairs.length := Nat.two_pow_pos _
    rcases hl with rfl | rfl | rfl <;> exact h0

/-- The variables of the formula are below `2 ^ variableBits`. -/
theorem lt_of_mem_formula (hD : D.Fits Λ) {d : Clause ℕ} (hd : d ∈ Λ.formula D X)
    {l : ℕ × Bool} (hl : l ∈ d) : l.1 < 2 ^ Λ.variableBits D.pairs.length := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
  exact Λ.lt_of_mem_clauseAt D X hD hl

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
