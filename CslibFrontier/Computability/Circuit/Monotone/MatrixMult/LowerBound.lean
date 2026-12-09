/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Exact `2 n³ - n²` monotone circuit lower bounds for Boolean matrix multiplication

Building on `CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic`, this module proves the
exact unconditional lower bounds of **Paterson (1975)** and **Mehlhorn and Galil (1976)** for
monotone Boolean circuits computing `m × p × q` Boolean matrix multiplication over
`Cslib.Circuits.Monotone` (arbitrary Boolean constants `false` and `true` allowed for free)
[Paterson1975], [MehlhornGalil1976]:

1. **Exact `m * p * q` AND-gate lower bound (`le_andCost_of_computes_boolMatMul`):**
   We prove the stronger invariant `S.card * q ≤ C.program.cost andCost` for the partial product
   `F_S(A, B)_{i, j} = (⋁_{(i, k) ∉ S} B_{k, j}) ∨ (⋁_{(i, k) ∈ S} (A_{i, k} ∧ B_{k, j}))` by
   induction on `|S|` and inner strong induction on `C.program.cost andCost`. Fixing `(i₀, k₀) ∈ S`,
   for each column `j : Fin q` tracing backwards along wires satisfying
   `w(x₁(j)) = true ∧ w(e_A) = false ∧ w(z(j)) = false` produces a minimal AND gate
   `g_j = u_j ∧ v_j` with `u_j(e_A) = true` (so `g_j` collapses to `v_j` when `A_{i₀, k₀} := true`).
   If `g_{j₁} = g_{j₂}` for `j₁ ≠ j₂`, a single-gate sandwich replacement replaces `g` directly by
   input `A_{i₀, k₀}` (preserving every minimal `1`-input via `g ≤ A_{i₀, k₀}` and every maximal
   `0`-input via `A_{i₀, k₀} ≤ g`), strictly reducing `andCost`. Hence all `q` gates `g_j` are
   distinct and collapse under `A_{i₀, k₀} := true`.
2. **Exact `m * q * (p - 1)` OR-gate lower bound (`le_orCost_of_computes_boolMatMul`):**
   We prove `q * ∑ i, (|{k | (i, k) ∈ S}| - 1) ≤ C.program.cost orCost` for
   `G_S(A, B)_{i, j} = ⋁_{(i, k) ∈ S} (A_{i, k} ∧ B_{k, j})` by induction on `|S|` and inner strong
   induction on `C.program.cost orCost`. Whenever row `i₀` has two active columns `k₀ ≠ k₁`, for
   each `j : Fin q` tracing backwards along wires satisfying
   `w(x₁(j)) = true ∧ w(t₀) = true ∧ w(z(j)) = false` (where `t₀` is all-`true` except
   `A_{i₀, k₀} = false`) produces a minimal OR gate `g_j = u_j ∨ v_j` with `u_j(t₀) = false`. The
   same single-gate sandwich replacement eliminates any collision `g_{j₁} = g_{j₂}` (`j₁ ≠ j₂`)
   while strictly reducing `orCost`, so all `q` gates `g_j` are distinct and collapse under
   `A_{i₀, k₀} := false`.
3. **Exact monotone complexity (`ecomplexity_boolMatMulFn`, `ecomplexity_boolMatMulFn_square`):**
   Summing the disjoint AND and OR lower bounds matches `boolMatMulCircuit` from
   `CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic`:
   `ecomplexity interpretation (boolMatMulFn m p q) = m * q * (2 * p - 1)` (`0 < p`), and
   `ecomplexity interpretation (boolMatMulFn n n n) = 2 * n ^ 3 - n ^ 2` (`0 < n`).

## Main results

* `Cslib.Circuits.Monotone.MatrixMult.le_andCost_of_computes_boolMatMul`:
  `m * p * q ≤ C.program.cost andCost`.
* `Cslib.Circuits.Monotone.MatrixMult.le_orCost_of_computes_boolMatMul`:
  `m * q * (p - 1) ≤ C.program.cost orCost`.
* `Cslib.Circuits.Monotone.MatrixMult.le_binaryCost_of_computes_boolMatMul`:
  `m * q * (2 * p - 1) ≤ C.program.cost binaryCost`.
* `Cslib.Circuits.Monotone.MatrixMult.le_size_of_computes_boolMatMul`:
  `m * q * (2 * p - 1) ≤ C.size`.
* `Cslib.Circuits.Monotone.MatrixMult.ecomplexity_boolMatMulFn`:
  `ecomplexity interpretation (boolMatMulFn m p q) = (m * q * (2 * p - 1) : ℕ)`.
* `Cslib.Circuits.Monotone.MatrixMult.ecomplexity_boolMatMulFn_square`:
  `ecomplexity interpretation (boolMatMulFn n n n) = (2 * n ^ 3 - n ^ 2 : ℕ)`.

## References

* [M. S. Paterson, *Complexity of monotone networks for Boolean matrix product*][Paterson1975]
* [K. Mehlhorn and Z. Galil, *Monotone switching circuits and Boolean matrix
  product*][MehlhornGalil1976]
-/

public section

namespace Cslib.Circuits.Monotone.MatrixMult

open Finset

/-! ### Gate evaluation, wire-bypass, and input-fixing helpers -/

section Helpers

private def wireRank {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate j => j.val + 1

private theorem wireRank_child_lt {n g : ℕ} (P : Program signature n g) (k : Fin g)
    (a : Fin (signature.Arity (P.lines k).op)) :
    wireRank ((P.lines k).wires a) < wireRank (Wire.gate (inputCount := n) k) := by
  cases hw : (P.lines k).wires a with
  | input _ => simp only [wireRank]; omega
  | gate j =>
    have hlt := P.lt_of_lines_wires_eq_gate k a j hw
    simp only [wireRank]
    omega

private def lowerWire {n g k : ℕ} : (w : Wire n g) → wireRank w ≤ k → Wire n k
  | .input i, _ => .input i
  | .gate j, h => .gate ⟨j.val, by simp only [wireRank] at h; omega⟩

private def castWire {n k g : ℕ} (h : k ≤ g) : Wire n k → Wire n g
  | .input i => .input i
  | .gate j => .gate (j.castLE h)

private theorem castWire_lowerWire {n g k : ℕ} (hkg : k ≤ g) (w : Wire n g) (hw : wireRank w ≤ k) :
    castWire hkg (lowerWire w hw) = w := by
  cases w with
  | input _ => rfl
  | gate j => rfl

private theorem castWire_comp_castSucc {n k g : ℕ} (h : k ≤ g) (w : Wire n k) :
    Wire.Renaming.castSucc (castWire h w) = castWire (Nat.le_succ_of_le h) w := by
  cases w <;> rfl

private def buildProgram {n : ℕ} :
    ∀ {g : ℕ}, (∀ k : Fin g, Line signature n k.val) → Program signature n g
  | 0, _ => .empty
  | _ + 1, f => (buildProgram fun k => f k.castSucc).gate (f (Fin.last _))

private theorem buildProgram_lines {n : ℕ} :
    ∀ {g : ℕ} (f : ∀ k : Fin g, Line signature n k.val) (k : Fin g),
      (buildProgram f).lines k = (f k).mapWires (castWire (Nat.le_of_lt k.isLt))
  | 0, _, k => Fin.elim0 k
  | g + 1, f, k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [buildProgram, Program.lines_gate_last]
      rcases h : f (Fin.last g) with ⟨op, wires⟩
      simp only [Line.mapWires, Wire.Renaming.castSucc, Line.mk.injEq, heq_eq_eq, true_and]
      funext a
      cases wires a <;> rfl
    · rw [buildProgram, Program.lines_gate_castSucc, buildProgram_lines (fun i => f i.castSucc) j]
      rcases h : f j.castSucc with ⟨op, wires⟩
      simp only [Line.mapWires, Line.mk.injEq, heq_eq_eq, true_and]
      funext a
      exact castWire_comp_castSucc (Nat.le_of_lt j.isLt) (wires a)

private def resolveWire {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k)) :
    Wire n g → Wire n g
  | .input i => .input i
  | .gate k =>
      match h : repl k with
      | none => .gate k
      | some w =>
        have _ : wireRank w < wireRank (Wire.gate (inputCount := n) k) := hrepl k w h
        resolveWire repl hrepl w
termination_by w => wireRank w

private theorem wireRank_resolveWire_le {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (w : Wire n g) : wireRank (resolveWire repl hrepl w) ≤ wireRank w := by
  induction hr : wireRank w using Nat.strong_induction_on generalizing w with
  | _ r ih =>
    subst hr
    cases w with
    | input _ => simp [resolveWire]
    | gate k =>
      rw [resolveWire]
      split
      · exact le_rfl
      · rename_i w' h
        have hlt := hrepl k w' h
        exact (ih _ hlt w' rfl).trans hlt.le

private def bypassProgram {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k)) :
    Program signature n g :=
  buildProgram fun k =>
    if (repl k).isSome then ⟨.const false, Fin.elim0⟩
    else ⟨(P.lines k).op, fun a =>
      lowerWire (resolveWire repl hrepl ((P.lines k).wires a)) (by
        have h1 := wireRank_resolveWire_le repl hrepl ((P.lines k).wires a)
        have h2 : wireRank ((P.lines k).wires a) < k.val + 1 := wireRank_child_lt P k a
        omega)⟩

private def bypassCircuit {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k)) :
    Circuit signature n o where
  size := C.size
  program := bypassProgram C.program repl hrepl
  outputs j := resolveWire repl hrepl (C.outputs j)

private theorem cost_bypassProgram_add {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (cost : Op → ℕ) (hfalse : cost (.const false) = 0) :
    (bypassProgram P repl hrepl).cost cost +
      ∑ k ∈ Finset.univ.filter (fun k : Fin g => (repl k).isSome), cost (P.lines k).op =
      P.cost cost := by
  rw [Program.cost_eq_sum, Program.cost_eq_sum]
  have hline (k : Fin g) :
      cost ((bypassProgram P repl hrepl).lines k).op =
        if (repl k).isSome then 0 else cost (P.lines k).op := by
    rw [bypassProgram, buildProgram_lines]
    by_cases h : (repl k).isSome <;> simp [h, Line.mapWires, hfalse]
  simp_rw [hline, ← Finset.sum_filter_not_add_sum_filter (s := Finset.univ)
    (p := fun k : Fin g => (repl k).isSome) (f := fun k => cost (P.lines k).op)]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (repl k).isSome <;> simp [h]

private theorem trace_bypassProgram_rel {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (R : Bool → Bool → Prop) (hR_refl : ∀ b, R b b)
    (hR_trans : ∀ {a b c}, R a b → R b c → R a c)
    (hR_op : ∀ op {u v : Fin (signature.Arity op) → Bool},
      (∀ a, R (u a) (v a)) → R (interpretation op u) (interpretation op v))
    (x : Fin n → Bool)
    (hstep : ∀ k w, repl k = some w →
      R (P.trace interpretation x (.gate k)) (P.trace interpretation x w))
    (w : Wire n g) :
    R (P.trace interpretation x w)
      ((bypassProgram P repl hrepl).trace interpretation x (resolveWire repl hrepl w)) := by
  induction hr : wireRank w using Nat.strong_induction_on generalizing w with
  | _ r ih =>
    cases w with
    | input i =>
      simp only [resolveWire, Program.trace_input]
      exact hR_refl (x i)
    | gate k =>
      rw [resolveWire]
      split
      · rename_i h
        rw [Program.trace_gate, Program.trace_gate]
        have hlin : (bypassProgram P repl hrepl).lines k =
            ⟨(P.lines k).op, fun a => resolveWire repl hrepl ((P.lines k).wires a)⟩ := by
          rw [bypassProgram, buildProgram_lines]
          simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          simp only [Line.mapWires, Line.mk.injEq, heq_eq_eq, true_and]
          funext a
          exact castWire_lowerWire (Nat.le_of_lt k.isLt) _ _
        rw [hlin]
        exact hR_op (P.lines k).op fun a => ih _ (hr ▸ wireRank_child_lt P k a) _ rfl
      · rename_i w' h
        exact hR_trans (hstep k w' h) (ih _ (hr ▸ hrepl k w' h) w' rfl)

private theorem le_eval_bypassCircuit {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (hstep : ∀ k w, repl k = some w →
      C.program.trace interpretation x (.gate k) ≤ C.program.trace interpretation x w)
    (j : Fin o) :
    C.eval interpretation x j ≤ (bypassCircuit C repl hrepl).eval interpretation x j :=
  trace_bypassProgram_rel C.program repl hrepl (· ≤ ·) Bool.le_refl le_trans
    (fun op _ _ h => interpretation_mono op h) x hstep (C.outputs j)

private theorem eval_bypassCircuit_le {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (hstep : ∀ k w, repl k = some w →
      C.program.trace interpretation x w ≤ C.program.trace interpretation x (.gate k))
    (j : Fin o) :
    (bypassCircuit C repl hrepl).eval interpretation x j ≤ C.eval interpretation x j :=
  trace_bypassProgram_rel C.program repl hrepl (fun a b => b ≤ a) Bool.le_refl
    (fun h₁ h₂ => le_trans h₂ h₁) (fun op _ _ h => interpretation_mono op h) x hstep (C.outputs j)

private theorem eval_bypassCircuit_eq_of_eq {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (x : Fin n → Bool)
    (hstep : ∀ k w, repl k = some w →
      C.program.trace interpretation x (.gate k) = C.program.trace interpretation x w) :
    (bypassCircuit C repl hrepl).eval interpretation x = C.eval interpretation x :=
  funext fun j =>
    (trace_bypassProgram_rel C.program repl hrepl (· = ·) (fun _ => rfl) Eq.trans
      (fun op _ _ h => by congr; exact funext h) x hstep (C.outputs j)).symm

private def fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool) :
    Circuit signature n o :=
  C.comp
    { size := 1
      program := Program.empty.gate ⟨.const b, Fin.elim0⟩
      outputs := fun v => if v = v₀ then .gate 0 else .input v }

private theorem eval_fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool)
    (x : Fin n → Bool) :
    (fixInputCircuit C v₀ b).eval interpretation x =
      C.eval interpretation (Function.update x v₀ b) := by
  rw [fixInputCircuit, Circuit.eval_comp]
  congr 1
  funext v
  by_cases hv : v = v₀
  · subst hv
    simp only [Circuit.eval, Function.comp_apply, ↓reduceIte, Function.update_self]
    change (Program.empty (σ := signature) |>.gate ⟨Op.const b, Fin.elim0⟩).trace
      interpretation x (.gate (Fin.last 0)) = b
    rw [Program.trace_gate, Program.lines_gate_last]
    rfl
  · simp [Circuit.eval, Program.trace_input, hv]

private theorem cost_fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool)
    (cost : Op → ℕ) (hconst : cost (.const b) = 0) :
    (fixInputCircuit C v₀ b).program.cost cost = C.program.cost cost := by
  rw [fixInputCircuit, Circuit.cost_program_comp, Program.cost_gate, Program.cost_empty, hconst]
  omega

private theorem trace_gate_const {N g : ℕ} (P : Program signature N g) (x : Fin N → Bool)
    {k : Fin g} {b : Bool} (hop : (P.lines k).op = .const b) :
    P.trace interpretation x (.gate k) = b := by
  rw [Program.trace_gate]
  have h : ∀ (l : Line signature N g), l.op = .const b →
      interpretation l.op (fun a => P.trace interpretation x (l.wires a)) = b := by
    rintro ⟨op, wires⟩ h
    dsimp only at h
    subst h
    rfl
  exact h (P.lines k) hop

private theorem trace_gate_and {N g : ℕ} (P : Program signature N g) (x : Fin N → Bool)
    {k : Fin g} (hop : (P.lines k).op = .and) {a_u a_v : Fin 2} (hne : a_u ≠ a_v) :
    P.trace interpretation x (.gate k) =
      (P.trace interpretation x ((P.lines k).wires (hop ▸ a_u)) &&
       P.trace interpretation x ((P.lines k).wires (hop ▸ a_v))) := by
  rw [Program.trace_gate]
  have h : ∀ (l : Line signature N g) (hl : l.op = .and),
      interpretation l.op (fun a => P.trace interpretation x (l.wires a)) =
        (P.trace interpretation x (l.wires (hl ▸ a_u)) &&
         P.trace interpretation x (l.wires (hl ▸ a_v))) := by
    rintro ⟨op, wires⟩ hl
    dsimp only at hl
    subst hl
    fin_cases a_u <;> fin_cases a_v
    · exact absurd rfl hne
    · rfl
    · exact Bool.and_comm _ _
    · exact absurd rfl hne
  exact h (P.lines k) hop

private theorem trace_gate_or {N g : ℕ} (P : Program signature N g) (x : Fin N → Bool)
    {k : Fin g} (hop : (P.lines k).op = .or) {a_u a_v : Fin 2} (hne : a_u ≠ a_v) :
    P.trace interpretation x (.gate k) =
      (P.trace interpretation x ((P.lines k).wires (hop ▸ a_u)) ||
       P.trace interpretation x ((P.lines k).wires (hop ▸ a_v))) := by
  rw [Program.trace_gate]
  have h : ∀ (l : Line signature N g) (hl : l.op = .or),
      interpretation l.op (fun a => P.trace interpretation x (l.wires a)) =
        (P.trace interpretation x (l.wires (hl ▸ a_u)) ||
         P.trace interpretation x (l.wires (hl ▸ a_v))) := by
    rintro ⟨op, wires⟩ hl
    dsimp only at hl
    subst hl
    fin_cases a_u <;> fin_cases a_v
    · exact absurd rfl hne
    · rfl
    · exact Bool.or_comm _ _
    · exact absurd rfl hne
  exact h (P.lines k) hop

end Helpers

/-! ### Test inputs, partial matrix products, and unified sandwich replacement -/

section PartialProducts

variable {m p q : ℕ}

/-- Input with only `A_{i, k}` set to `true`. -/
private def singleAInput (i : Fin m) (k : Fin p) : Fin (m * p + p * q) → Bool :=
  fun v => decide (v = idxA m p q i k)

/-- Input with only `B_{k, j}` set to `true`. -/
private def singleBInput (k : Fin p) (j : Fin q) : Fin (m * p + p * q) → Bool :=
  fun v => decide (v = idxB m p q k j)

/-- Input with only `A_{i, k}` and `B_{k, j}` set to `true`. -/
private def pairInput (i : Fin m) (k : Fin p) (j : Fin q) : Fin (m * p + p * q) → Bool :=
  fun v => decide (v = idxA m p q i k ∨ v = idxB m p q k j)

/-- Pivot zero input for `(i₀, k₀, j)`: `A_{i₀, k₀} = false`, all other `A` entries `true`,
`B_{k₀, j} = true`, `B_{k, j} = false` for `k ≠ k₀`, and all `B_{·, j'} = true` for `j' ≠ j`. -/
private def zeroPivotInput (i₀ : Fin m) (k₀ : Fin p) (j : Fin q) : Fin (m * p + p * q) → Bool :=
  mkBoolMatMulInput
    (fun i k => decide (¬(i = i₀ ∧ k = k₀)))
    (fun k j' => decide (j' ≠ j ∨ k = k₀))

/-- All-`true` input except `A_{i₀, k₀} = false`. -/
private def topWithoutA (i₀ : Fin m) (k₀ : Fin p) : Fin (m * p + p * q) → Bool :=
  fun v => decide (v ≠ idxA m p q i₀ k₀)

private theorem singleAInput_idxB (i₀ : Fin m) (k₀ k : Fin p) (j : Fin q) :
    singleAInput (q := q) i₀ k₀ (idxB m p q k j) = false := by
  simp only [singleAInput, decide_eq_false_iff_not]
  exact (idxA_ne_idxB i₀ k₀ k j).symm

private theorem singleAInput_le_of_eq_true {i₀ : Fin m} {k₀ : Fin p}
    {x : Fin (m * p + p * q) → Bool} (hx : x (idxA m p q i₀ k₀) = true) (v : Fin (m * p + p * q)) :
    singleAInput (q := q) i₀ k₀ v ≤ x v := by
  by_cases hv : v = idxA m p q i₀ k₀
  · subst hv
    simp [singleAInput, hx]
  · simp [singleAInput, hv]

private theorem le_topWithoutA_of_eq_false {i₀ : Fin m} {k₀ : Fin p}
    {x : Fin (m * p + p * q) → Bool} (hx : x (idxA m p q i₀ k₀) = false)
    (v : Fin (m * p + p * q)) :
    x v ≤ topWithoutA (q := q) i₀ k₀ v := by
  by_cases hv : v = idxA m p q i₀ k₀
  · subst hv
    simp [topWithoutA, hx]
  · simp [topWithoutA, hv]

private theorem singleBInput_le_zeroPivotInput {i₀ : Fin m} {k₀ k : Fin p} {j j' : Fin q}
    (hne : j' ≠ j) (v : Fin (m * p + p * q)) :
    singleBInput (m := m) k j' v ≤ zeroPivotInput i₀ k₀ j v := by
  by_cases hv : v = idxB m p q k j'
  · subst hv
    simp [singleBInput, zeroPivotInput, hne]
  · simp [singleBInput, hv]

private theorem pairInput_le_zeroPivotInput {i₀ i : Fin m} {k₀ k : Fin p} {j j' : Fin q}
    (hik : ¬(i = i₀ ∧ k = k₀)) (hjj : j' ≠ j) (v : Fin (m * p + p * q)) :
    pairInput i k j' v ≤ zeroPivotInput i₀ k₀ j v := by
  by_cases hvA : v = idxA m p q i k
  · subst hvA
    simp only [pairInput, zeroPivotInput, mkBoolMatMulInput_idxA, decide_eq_true hik, true_or,
      decide_true, le_refl]
  · by_cases hvB : v = idxB m p q k j'
    · subst hvB
      simp [pairInput, zeroPivotInput, hjj]
    · simp [pairInput, hvA, hvB]

/-- Unified partial matrix product after setting `A_{i, k} := b` for all `(i, k) ∉ S`.
For `b = true` this gives `F_S` (the AND-gate induction invariant); for `b = false` this gives
`G_S` (the OR-gate induction invariant). -/
private def partialFn (b : Bool) (S : Finset (Fin m × Fin p))
    (x : Fin (m * p + p * q) → Bool) : Fin (m * q) → Bool :=
  boolMatMulFn m p q
    (mkBoolMatMulInput (fun i k => if (i, k) ∈ S then x (idxA m p q i k) else b)
      (fun k j => x (idxB m p q k j)))

private theorem partialFn_outIdx (b : Bool) (S : Finset (Fin m × Fin p))
    (x : Fin (m * p + p * q) → Bool) (i : Fin m) (j : Fin q) :
    partialFn b S x (outIdx m q i j) =
      decide (∃ k : Fin p,
        ((if (i, k) ∈ S then x (idxA m p q i k) else b) = true) ∧
        x (idxB m p q k j) = true) := by
  simp only [partialFn, boolMatMulFn_outIdx, mkBoolMatMulInput_idxA, mkBoolMatMulInput_idxB]

private theorem partialFn_univ (b : Bool) :
    partialFn b (Finset.univ : Finset (Fin m × Fin p)) = boolMatMulFn m p q := by
  funext x out
  rcases hout : finProdFinEquiv.symm out with ⟨i, j⟩
  have hout' : out = outIdx m q i j := by rw [outIdx, ← hout, Equiv.apply_symm_apply]
  rw [hout', partialFn_outIdx, boolMatMulFn_outIdx]
  simp

private theorem partialFn_update (b : Bool) (S : Finset (Fin m × Fin p)) (i₀ : Fin m) (k₀ : Fin p)
    (x : Fin (m * p + p * q) → Bool) :
    partialFn b S (Function.update x (idxA m p q i₀ k₀) b) =
      partialFn b (S.erase (i₀, k₀)) x := by
  funext out
  rcases hout : finProdFinEquiv.symm out with ⟨i, j⟩
  have hout' : out = outIdx m q i j := by rw [outIdx, ← hout, Equiv.apply_symm_apply]
  rw [hout', partialFn_outIdx, partialFn_outIdx]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  refine exists_congr fun k => ?_
  have hB : Function.update x (idxA m p q i₀ k₀) b (idxB m p q k j) = x (idxB m p q k j) :=
    Function.update_of_ne (idxA_ne_idxB i₀ k₀ k j).symm _ _
  by_cases hik : i = i₀ ∧ k = k₀
  · rcases hik with ⟨rfl, rfl⟩
    simp [Function.update_self, hB]
  · have hne : idxA m p q i k ≠ idxA m p q i₀ k₀ := fun h => hik (idxA_injective h)
    have hA : Function.update x (idxA m p q i₀ k₀) b (idxA m p q i k) = x (idxA m p q i k) :=
      Function.update_of_ne hne _ _
    have hpair : (i, k) ≠ (i₀, k₀) := fun h => hik (Prod.mk.inj h)
    simp [hA, hB, hpair]

/-- Explicit maximal zero of `partialFn b S (·) (outIdx m q i j)` dominating `x`. -/
private def maxZeroPartial (b : Bool) (S : Finset (Fin m × Fin p)) (i : Fin m) (j : Fin q)
    (x : Fin (m * p + p * q) → Bool) : Fin (m * p + p * q) → Bool :=
  mkBoolMatMulInput
    (fun i' k' => decide (i' ≠ i ∨ (i, k') ∉ S ∨ x (idxA m p q i k') = true))
    (fun k' j' => decide (j' ≠ j ∨ (b = false ∧ (i, k') ∉ S) ∨
      ((i, k') ∈ S ∧ x (idxA m p q i k') = false)))

private theorem le_maxZeroPartial {b : Bool} {S : Finset (Fin m × Fin p)} {i : Fin m} {j : Fin q}
    {x : Fin (m * p + p * q) → Bool} (hx : partialFn b S x (outIdx m q i j) = false)
    (v : Fin (m * p + p * q)) :
    x v ≤ maxZeroPartial b S i j x v := by
  rw [partialFn_outIdx, decide_eq_false_iff_not] at hx
  rcases eq_idxA_or_eq_idxB v with ⟨i', k', rfl⟩ | ⟨k', j', rfl⟩
  · simp only [maxZeroPartial, mkBoolMatMulInput_idxA]
    by_cases hi' : i' = i
    · subst hi'
      cases x (idxA m p q i' k') <;> simp
    · simp [hi']
  · simp only [maxZeroPartial, mkBoolMatMulInput_idxB]
    by_cases hj' : j' = j
    · subst hj'
      cases hB : x (idxB m p q k' j') with
      | false => simp
      | true =>
        by_cases hS : (i, k') ∈ S
        · have hA : x (idxA m p q i k') = false := by
            cases hA' : x (idxA m p q i k') with
            | false => rfl
            | true => exact absurd ⟨k', by simp [hS, hA'], hB⟩ hx
          simp [hS, hA]
        · cases b with
          | false => simp [hS]
          | true => exact absurd ⟨k', by simp [hS], hB⟩ hx
    · simp [hj']

private theorem partialFn_maxZeroPartial_eq_false (b : Bool) (S : Finset (Fin m × Fin p))
    (i : Fin m) (j : Fin q) (x : Fin (m * p + p * q) → Bool) :
    partialFn b S (maxZeroPartial b S i j x) (outIdx m q i j) = false := by
  rw [partialFn_outIdx, decide_eq_false_iff_not]
  rintro ⟨k, hA, hB⟩
  simp only [maxZeroPartial, mkBoolMatMulInput_idxB, ne_eq, not_true_eq_false, false_or,
    decide_eq_true_eq] at hB
  by_cases hS : (i, k) ∈ S
  · simp only [hS, ↓reduceIte, maxZeroPartial, mkBoolMatMulInput_idxA, ne_eq, not_true_eq_false,
      false_or, not_true_eq_false, decide_eq_true_eq] at hA
    rcases hB with ⟨_, hnot⟩ | ⟨_, hA0⟩
    · exact hnot hS
    · rw [hA] at hA0
      exact Bool.noConfusion hA0
  · simp only [hS, ↓reduceIte] at hA
    rcases hB with ⟨hb0, _⟩ | ⟨hmem, _⟩
    · rw [hb0] at hA
      exact Bool.noConfusion hA
    · exact hS hmem

private theorem pairInput_le_maxZeroPartial {b : Bool} {S : Finset (Fin m × Fin p)}
    {i i₀ : Fin m} {k₀ : Fin p} {j j' : Fin q} {x : Fin (m * p + p * q) → Bool}
    (hA : maxZeroPartial b S i j x (idxA m p q i₀ k₀) = true) (hne : j' ≠ j)
    (v : Fin (m * p + p * q)) :
    pairInput i₀ k₀ j' v ≤ maxZeroPartial b S i j x v := by
  by_cases hvA : v = idxA m p q i₀ k₀
  · subst hvA
    simp [pairInput, hA]
  · by_cases hvB : v = idxB m p q k₀ j'
    · subst hvB
      simp [pairInput, maxZeroPartial, hne]
    · simp [pairInput, hvA, hvB]

private theorem pairInput_le_of_eq_true {i : Fin m} {k : Fin p} {j : Fin q}
    {x : Fin (m * p + p * q) → Bool}
    (hA : x (idxA m p q i k) = true) (hB : x (idxB m p q k j) = true)
    (w : Fin (m * p + p * q)) : pairInput i k j w ≤ x w := by
  by_cases hwA : w = idxA m p q i k
  · subst hwA; simp [pairInput, hA]
  · by_cases hwB : w = idxB m p q k j
    · subst hwB; simp [pairInput, hB]
    · simp [pairInput, hwA, hwB]

private theorem singleBInput_le_of_eq_true {k : Fin p} {j : Fin q}
    {x : Fin (m * p + p * q) → Bool} (hB : x (idxB m p q k j) = true)
    (w : Fin (m * p + p * q)) : singleBInput (m := m) k j w ≤ x w := by
  by_cases hw : w = idxB m p q k j
  · subst hw; simp [singleBInput, hB]
  · simp [singleBInput, hw]

private theorem trace_eq_false_of_le_zeroPivot {g : ℕ}
    {P : Program signature (m * p + p * q) g} {i₀ : Fin m} {k₀ : Fin p}
    {j j₁ j₂ : Fin q} (hne : j₁ ≠ j₂) {k : Fin g}
    {x₀ : Fin (m * p + p * q) → Bool}
    (hle : ∀ j', j ≠ j' → ∀ w, x₀ w ≤ zeroPivotInput i₀ k₀ j' w)
    (hz1 : P.trace interpretation (zeroPivotInput i₀ k₀ j₁) (.gate k) = false)
    (hz2 : P.trace interpretation (zeroPivotInput i₀ k₀ j₂) (.gate k) = false) :
    P.trace interpretation x₀ (.gate k) = false := by
  by_cases hj1 : j = j₁
  · have h := Program.trace_mono P (hle j₂ fun h => hne (hj1.symm.trans h)) (.gate k)
    rw [hz2] at h
    exact Bool.eq_false_of_le_false h
  · have h := Program.trace_mono P (hle j₁ hj1) (.gate k)
    rw [hz1] at h
    exact Bool.eq_false_of_le_false h

/-- **Unified single-gate sandwich replacement (Paterson 1975 / Mehlhorn–Galil 1976):**
if a gate `g` of positive `cost` (with `cost (.const false) = 0`) evaluates to `true` on both
`pairInput i₀ k₀ j₁` and `pairInput i₀ k₀ j₂` (`j₁ ≠ j₂`) and to `false` on both
`zeroPivotInput i₀ k₀ j₁` and `zeroPivotInput i₀ k₀ j₂`, then bypassing `g` directly to
`.input (idxA m p q i₀ k₀)` preserves `partialFn b S` while strictly decreasing
`C.program.cost cost`. -/
private theorem exists_lt_cost_of_collision {b : Bool} {S : Finset (Fin m × Fin p)}
    {C : Circuit signature (m * p + p * q) (m * q)}
    (hC : C.Computes interpretation (partialFn b S))
    {cost : Op → ℕ} (hfalse : cost (.const false) = 0)
    {i₀ : Fin m} {k₀ : Fin p} {j₁ j₂ : Fin q} (hne : j₁ ≠ j₂)
    {g : Fin C.size} (hpos : 1 ≤ cost (C.program.lines g).op)
    (hp1 : C.program.trace interpretation (pairInput i₀ k₀ j₁) (.gate g) = true)
    (hp2 : C.program.trace interpretation (pairInput i₀ k₀ j₂) (.gate g) = true)
    (hz1 : C.program.trace interpretation (zeroPivotInput i₀ k₀ j₁) (.gate g) = false)
    (hz2 : C.program.trace interpretation (zeroPivotInput i₀ k₀ j₂) (.gate g) = false) :
    ∃ C' : Circuit signature (m * p + p * q) (m * q),
      C'.Computes interpretation (partialFn b S) ∧
      C'.program.cost cost < C.program.cost cost := by
  let repl : Fin C.size → Option (Wire (m * p + p * q) C.size) :=
    fun k => if k = g then some (.input (idxA m p q i₀ k₀)) else none
  have hrepl : ∀ k w, repl k = some w →
      wireRank w < wireRank (Wire.gate (inputCount := m * p + p * q) k) := by
    intro k w h
    dsimp only [repl] at h
    split_ifs at h with hk
    · cases Option.some.inj h; simp [wireRank]
  let C' := bypassCircuit C repl hrepl
  have hcost : C'.program.cost cost < C.program.cost cost := by
    have hadd := cost_bypassProgram_add C.program repl hrepl cost hfalse
    change C'.program.cost cost + _ = C.program.cost cost at hadd
    have hge1 : 1 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin C.size => (repl k).isSome),
        cost (C.program.lines k).op :=
      hpos.trans (Finset.single_le_sum (f := fun k => cost (C.program.lines k).op)
        (fun _ _ => Nat.zero_le _) (by simp [repl]))
    omega
  refine ⟨C', fun x => funext fun out => ?_, hcost⟩
  rcases hout : finProdFinEquiv.symm out with ⟨i, j⟩
  have hout' : out = outIdx m q i j := by rw [outIdx, ← hout, Equiv.apply_symm_apply]
  rw [hout']
  cases hval : partialFn b S x (outIdx m q i j) with
  | true =>
    have htrue : ∀ x₀ : Fin (m * p + p * q) → Bool, (∀ w, x₀ w ≤ x w) →
        C.program.trace interpretation x₀ (.gate g) ≤ x₀ (idxA m p q i₀ k₀) →
        C.eval interpretation x₀ (outIdx m q i j) = true →
        C'.eval interpretation x (outIdx m q i j) = true := by
      intro x₀ hle_x hgle horig
      have hstep := le_eval_bypassCircuit C repl hrepl x₀ (fun r w h => by
        dsimp only [repl] at h
        split_ifs at h with hr
        · subst hr
          cases Option.some.inj h
          simpa [Program.trace_input] using hgle) (outIdx m q i j)
      rw [horig] at hstep
      exact Bool.eq_true_of_true_le (hstep.trans (Circuit.eval_mono C' hle_x (outIdx m q i j)))
    rw [partialFn_outIdx, decide_eq_true_eq] at hval
    rcases hval with ⟨k, hA, hB⟩
    by_cases hS : (i, k) ∈ S
    · simp only [hS, ↓reduceIte] at hA
      refine htrue (pairInput i k j) (pairInput_le_of_eq_true hA hB) ?_ ?_
      · by_cases hik : i = i₀ ∧ k = k₀
        · rcases hik with ⟨rfl, rfl⟩; simp [pairInput]
        · rw [trace_eq_false_of_le_zeroPivot hne
            (fun _ hj' => pairInput_le_zeroPivotInput hik hj') hz1 hz2]
          exact Bool.false_le _
      · rw [hC, partialFn_outIdx, decide_eq_true_eq]
        exact ⟨k, by simp [hS, pairInput], by simp [pairInput]⟩
    · simp only [hS, ↓reduceIte] at hA
      refine htrue (singleBInput (m := m) k j) (singleBInput_le_of_eq_true hB) ?_ ?_
      · rw [trace_eq_false_of_le_zeroPivot hne
          (fun _ hj' => singleBInput_le_zeroPivotInput (i₀ := i₀) (k₀ := k₀) (k := k) hj') hz1 hz2]
        exact Bool.false_le _
      · rw [hC, partialFn_outIdx, decide_eq_true_eq]
        exact ⟨k, by simp [hS, hA], by simp [singleBInput]⟩
  | false =>
    let z := maxZeroPartial b S i j x
    have hleg : z (idxA m p q i₀ k₀) ≤ C.program.trace interpretation z (.gate g) := by
      cases hAz : z (idxA m p q i₀ k₀) with
      | false => exact Bool.false_le _
      | true =>
        by_cases hj1 : j₁ = j
        · have hmono := Program.trace_mono C.program
            (pairInput_le_maxZeroPartial hAz fun h => hne (hj1.trans h.symm)) (.gate g)
          rwa [hp2] at hmono
        · have hmono := Program.trace_mono C.program
            (pairInput_le_maxZeroPartial hAz hj1) (.gate g)
          rwa [hp1] at hmono
    have hstep := eval_bypassCircuit_le C repl hrepl z (fun r w h => by
      dsimp only [repl] at h
      split_ifs at h with hr
      · subst hr; cases Option.some.inj h; simpa [Program.trace_input] using hleg) (outIdx m q i j)
    rw [hC, partialFn_maxZeroPartial_eq_false] at hstep
    exact Bool.eq_false_of_le_false
      ((Circuit.eval_mono C' (le_maxZeroPartial hval) (outIdx m q i j)).trans hstep)

/-- Bypassing `q` distinct unit-cost gates and fixing an input drops `cost` by at least `q`. -/
private theorem cost_fixInput_bypass_add_le {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → wireRank w < wireRank (Wire.gate (inputCount := n) k))
    (v₀ : Fin n) (b : Bool) (cost : Op → ℕ)
    (hconst_b : cost (.const b) = 0) (hconst_f : cost (.const false) = 0)
    (g : Fin q → Fin C.size) (hinj : Function.Injective g)
    (hmem : ∀ j, (repl (g j)).isSome = true)
    (hunit : ∀ j, cost (C.program.lines (g j)).op = 1) :
    (fixInputCircuit (bypassCircuit C repl hrepl) v₀ b).program.cost cost + q ≤
      C.program.cost cost := by
  rw [cost_fixInputCircuit _ _ _ cost hconst_b]
  have hadd := cost_bypassProgram_add C.program repl hrepl cost hconst_f
  change (bypassCircuit C repl hrepl).program.cost cost + _ = C.program.cost cost at hadd
  have hsub : Finset.univ.image g ⊆
      Finset.univ.filter (fun k : Fin C.size => (repl k).isSome) := by
    intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
    simp [hmem j]
  have hq_le : q ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin C.size => (repl k).isSome),
      cost (C.program.lines k).op := by
    calc q = (Finset.univ : Finset (Fin q)).card := (Fintype.card_fin q).symm
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
      _ = ∑ _k ∈ Finset.univ.image g, 1 := by simp
      _ = ∑ k ∈ Finset.univ.image g, cost (C.program.lines k).op := by
          refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
          exact (hunit j).symm
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin C.size => (repl k).isSome),
            cost (C.program.lines k).op :=
          Finset.sum_le_sum_of_subset hsub
  omega

/-- Injectively bypassing `q` unit-cost gates that collapse to lower-ranked wires once
`A_{i₀, k₀}` is fixed to `b` yields a circuit for `partialFn b (S.erase (i₀, k₀))` whose `cost`
drops by at least `q`. -/
private theorem exists_erased_of_injective_collapse {b : Bool} {S : Finset (Fin m × Fin p)}
    {C : Circuit signature (m * p + p * q) (m * q)}
    (hC : C.Computes interpretation (partialFn b S))
    {cost : Op → ℕ} (hconst_b : cost (.const b) = 0) (hconst_f : cost (.const false) = 0)
    {i₀ : Fin m} {k₀ : Fin p}
    {g : Fin q → Fin C.size} (hinj : Function.Injective g)
    (child : Fin q → Wire (m * p + p * q) C.size)
    (hrank : ∀ j, wireRank (child j) < wireRank (Wire.gate (inputCount := m * p + p * q) (g j)))
    (hunit : ∀ j, cost (C.program.lines (g j)).op = 1)
    (hcoll : ∀ (x : Fin (m * p + p * q) → Bool) (j : Fin q),
      C.program.trace interpretation (Function.update x (idxA m p q i₀ k₀) b) (.gate (g j)) =
        C.program.trace interpretation (Function.update x (idxA m p q i₀ k₀) b) (child j)) :
    ∃ C' : Circuit signature (m * p + p * q) (m * q),
      C'.Computes interpretation (partialFn b (S.erase (i₀, k₀))) ∧
      C'.program.cost cost + q ≤ C.program.cost cost := by
  let repl : Fin C.size → Option (Wire (m * p + p * q) C.size) :=
    Function.extend g (fun j => some (child j)) (fun _ => none)
  have hrepl_eq : ∀ k w, repl k = some w → ∃ j, g j = k ∧ w = child j := by
    intro k w h
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hk
      have hgj : repl (g j) = some (child j) := hinj.extend_apply _ _ j
      rw [hgj] at h
      exact ⟨j, rfl, (Option.some.inj h).symm⟩
    · have hnone : repl k = none := Function.extend_apply' _ _ _ hk
      rw [hnone] at h
      exact absurd h (by simp)
  have hrepl : ∀ k w, repl k = some w →
      wireRank w < wireRank (Wire.gate (inputCount := m * p + p * q) k) := by
    intro k w h
    obtain ⟨j, rfl, rfl⟩ := hrepl_eq k w h
    exact hrank j
  refine ⟨fixInputCircuit (bypassCircuit C repl hrepl) (idxA m p q i₀ k₀) b, fun x => ?_, ?_⟩
  · rw [eval_fixInputCircuit, ← partialFn_update b S i₀ k₀ x, ← hC]
    refine eval_bypassCircuit_eq_of_eq C repl hrepl _ fun k w h => ?_
    obtain ⟨j, rfl, rfl⟩ := hrepl_eq k w h
    exact hcoll x j
  · exact cost_fixInput_bypass_add_le C repl hrepl (idxA m p q i₀ k₀) b cost hconst_b hconst_f
      g hinj (fun j => by rw [show repl (g j) = some (child j) from hinj.extend_apply _ _ j]; rfl)
      hunit

end PartialProducts

/-! ### Part 1: Paterson / Mehlhorn–Galil exact `m * p * q` AND-gate lower bound -/

section AndLowerBound

variable {m p q : ℕ}

/-- Backward trace predicate for the AND-gate lower bound at pivot `(i₀, k₀, j)`. -/
private def AndWitness {g : ℕ} (P : Program signature (m * p + p * q) g)
    (i₀ : Fin m) (k₀ : Fin p) (j : Fin q) (w : Wire (m * p + p * q) g) : Prop :=
  P.trace interpretation (pairInput i₀ k₀ j) w = true ∧
  P.trace interpretation (singleAInput (q := q) i₀ k₀) w = false ∧
  P.trace interpretation (zeroPivotInput i₀ k₀ j) w = false

/-- Every wire satisfying `AndWitness` traces back to a minimal AND gate `g_j` whose child `u`
evaluates to `true` on `singleAInput i₀ k₀` (so `g_j` collapses to its other child `v` when
`A_{i₀, k₀} := true`). -/
private theorem exists_minimal_andGate {g : ℕ} (P : Program signature (m * p + p * q) g)
    (i₀ : Fin m) (k₀ : Fin p) (j : Fin q) {w : Wire (m * p + p * q) g}
    (hw : AndWitness P i₀ k₀ j w) :
    ∃ (k : Fin g) (hop : (P.lines k).op = .and) (a_u a_v : Fin 2),
      a_u ≠ a_v ∧
      AndWitness P i₀ k₀ j (.gate k) ∧
      P.trace interpretation (singleAInput (q := q) i₀ k₀)
        ((P.lines k).wires (hop ▸ a_u)) = true := by
  induction hr : wireRank w using Nat.strong_induction_on generalizing w with
  | _ r ih =>
    rcases hw with ⟨hp1, heA, hz⟩
    cases w with
    | input v =>
      simp only [Program.trace_input] at hp1 heA hz
      simp only [pairInput, decide_eq_true_eq] at hp1
      rcases hp1 with rfl | rfl
      · simp [singleAInput] at heA
      · simp [zeroPivotInput] at hz
    | gate k =>
      cases hop : (P.lines k).op with
      | const b =>
        cases b
        · rw [trace_gate_const P _ hop] at hp1
          exact Bool.noConfusion hp1
        · rw [trace_gate_const P _ hop] at hz
          exact Bool.noConfusion hz
      | or =>
        rw [trace_gate_or P _ hop (a_u := 0) (a_v := 1) (by decide)] at hp1 heA hz
        simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at hp1 heA hz
        rcases hp1 with h0 | h1
        · exact ih _ (hr ▸ wireRank_child_lt P k (hop ▸ 0)) ⟨h0, heA.1, hz.1⟩ rfl
        · exact ih _ (hr ▸ wireRank_child_lt P k (hop ▸ 1)) ⟨h1, heA.2, hz.2⟩ rfl
      | and =>
        have hp1' := hp1
        have heA' := heA
        have hz' := hz
        rw [trace_gate_and P _ hop (a_u := 0) (a_v := 1) (by decide)] at hp1' heA' hz'
        simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at hp1' heA' hz'
        by_cases hw₀ : AndWitness P i₀ k₀ j ((P.lines k).wires (hop ▸ (0 : Fin 2)))
        · exact ih _ (hr ▸ wireRank_child_lt P k (hop ▸ 0)) hw₀ rfl
        · by_cases hw₁ : AndWitness P i₀ k₀ j ((P.lines k).wires (hop ▸ (1 : Fin 2)))
          · exact ih _ (hr ▸ wireRank_child_lt P k (hop ▸ 1)) hw₁ rfl
          · cases h0A : P.trace interpretation (singleAInput (q := q) i₀ k₀)
                ((P.lines k).wires (hop ▸ (0 : Fin 2))) with
            | true =>
              exact ⟨k, hop, 0, 1, by decide, ⟨hp1, heA, hz⟩, h0A⟩
            | false =>
              cases h1A : P.trace interpretation (singleAInput (q := q) i₀ k₀)
                  ((P.lines k).wires (hop ▸ (1 : Fin 2))) with
              | true =>
                exact ⟨k, hop, 1, 0, by decide, ⟨hp1, heA, hz⟩, h1A⟩
              | false =>
                rcases hz' with h0 | h1
                · exact absurd ⟨hp1'.1, h0A, h0⟩ hw₀
                · exact absurd ⟨hp1'.2, h1A, h1⟩ hw₁

/-- General inductive AND-gate lower bound for `partialFn true S`. -/
private theorem card_mul_le_andCost_of_computes_partialFn :
    ∀ (s : ℕ) (S : Finset (Fin m × Fin p)), S.card = s →
      ∀ (a : ℕ) (C : Circuit signature (m * p + p * q) (m * q)),
        C.program.cost andCost = a →
        C.Computes interpretation (partialFn true S) →
        s * q ≤ a := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihS =>
    intro S hS a
    induction a using Nat.strong_induction_on with
    | _ a ihA =>
      intro C hcost hC
      by_cases hEmpty : S = ∅
      · subst hEmpty
        simp only [Finset.card_empty] at hS
        subst hS
        simp
      · obtain ⟨⟨i₀, k₀⟩, hik⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
        have hex : ∀ j : Fin q,
            ∃ (g : Fin C.size) (hop : (C.program.lines g).op = .and) (a_u a_v : Fin 2),
              a_u ≠ a_v ∧
              AndWitness C.program i₀ k₀ j (.gate g) ∧
              C.program.trace interpretation (singleAInput (q := q) i₀ k₀)
                ((C.program.lines g).wires (hop ▸ a_u)) = true := by
          intro j
          refine exists_minimal_andGate C.program i₀ k₀ j (w := C.outputs (outIdx m q i₀ j)) ?_
          refine ⟨?_, ?_, ?_⟩
          · change C.eval interpretation (pairInput i₀ k₀ j) (outIdx m q i₀ j) = true
            rw [hC, partialFn_outIdx, decide_eq_true_eq]
            exact ⟨k₀, by simp [hik, pairInput], by simp [pairInput]⟩
          · change C.eval interpretation (singleAInput (q := q) i₀ k₀) (outIdx m q i₀ j) = false
            rw [hC, partialFn_outIdx, decide_eq_false_iff_not]
            rintro ⟨k, _, hB⟩
            rw [singleAInput_idxB] at hB
            exact Bool.noConfusion hB
          · change C.eval interpretation (zeroPivotInput i₀ k₀ j) (outIdx m q i₀ j) = false
            rw [hC, partialFn_outIdx, decide_eq_false_iff_not]
            rintro ⟨k, hA, hB⟩
            simp only [zeroPivotInput, mkBoolMatMulInput_idxB, ne_eq, not_true_eq_false, false_or,
              decide_eq_true_eq] at hB
            subst hB
            simp [hik, zeroPivotInput] at hA
        choose g hop a_u a_v hauv hwit huA using hex
        by_cases hinj : Function.Injective g
        · obtain ⟨C_next, hC_next, hcost_next⟩ :=
            exists_erased_of_injective_collapse hC (cost := andCost) rfl rfl (i₀ := i₀) (k₀ := k₀)
              hinj (fun j => (C.program.lines (g j)).wires (hop j ▸ a_v j))
              (fun j => wireRank_child_lt C.program (g j) _)
              (fun j => by rw [hop j]; rfl)
              (fun x j => by
                have hu1 : C.program.trace interpretation
                    (Function.update x (idxA m p q i₀ k₀) true)
                    ((C.program.lines (g j)).wires (hop j ▸ a_u j)) = true := by
                  have hmono := Program.trace_mono C.program
                    (singleAInput_le_of_eq_true (i₀ := i₀) (k₀ := k₀)
                      (Function.update_self (idxA m p q i₀ k₀) true x))
                    ((C.program.lines (g j)).wires (hop j ▸ a_u j))
                  rw [huA j] at hmono
                  exact Bool.eq_true_of_true_le hmono
                rw [trace_gate_and C.program _ (hop j) (hauv j), hu1, Bool.true_and])
          have hcard_er : (S.erase (i₀, k₀)).card = s - 1 := by
            rw [Finset.card_erase_of_mem hik, hS]
          have hs_pos : 0 < s := by
            rw [← hS]
            exact Finset.card_pos.mpr ⟨(i₀, k₀), hik⟩
          have hih := ihS (s - 1) (by omega) (S.erase (i₀, k₀)) hcard_er
            (C_next.program.cost andCost) C_next rfl hC_next
          have halg : s * q = (s - 1) * q + q := by
            cases s with
            | zero => omega
            | succ s' => simp [Nat.add_mul]
          omega
        · unfold Function.Injective at hinj
          push Not at hinj
          obtain ⟨j₁, j₂, hgeq, hne⟩ := hinj
          have hw2' : AndWitness C.program i₀ k₀ j₂ (.gate (g j₁)) := by
            rw [hgeq]
            exact hwit j₂
          obtain ⟨C', hC', hlt⟩ := exists_lt_cost_of_collision hC (cost := andCost) rfl hne
            (by rw [hop j₁]; decide) (hwit j₁).1 hw2'.1 (hwit j₁).2.2 hw2'.2.2
          have hih := ihA (C'.program.cost andCost) (hcost ▸ hlt) C' rfl hC'
          omega

/-- **Paterson (1975) / Mehlhorn–Galil (1976) exact AND-gate lower bound** [Paterson1975],
[MehlhornGalil1976]: every monotone Boolean circuit computing `m × p × q` Boolean matrix
multiplication (with Boolean constants allowed for free) contains at least `m * p * q` binary AND
gates (`n ^ 3` for `n × n`). -/
theorem le_andCost_of_computes_boolMatMul {m p q : ℕ}
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (boolMatMulFn m p q)) :
    m * p * q ≤ C.program.cost andCost := by
  have hS : (Finset.univ : Finset (Fin m × Fin p)).card = m * p := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← partialFn_univ true] at hC
  exact card_mul_le_andCost_of_computes_partialFn (m * p) Finset.univ hS
    (C.program.cost andCost) C rfl hC

end AndLowerBound

/-! ### Part 2: Paterson / Mehlhorn–Galil exact `m * q * (p - 1)` OR-gate lower bound -/

section OrLowerBound

variable {m p q : ℕ}

/-- Backward trace predicate for the OR-gate lower bound at pivot `(i₀, k₀, j)`. -/
private def OrWitness {g : ℕ} (P : Program signature (m * p + p * q) g)
    (i₀ : Fin m) (k₀ : Fin p) (j : Fin q) (w : Wire (m * p + p * q) g) : Prop :=
  P.trace interpretation (pairInput i₀ k₀ j) w = true ∧
  P.trace interpretation (topWithoutA (q := q) i₀ k₀) w = true ∧
  P.trace interpretation (zeroPivotInput i₀ k₀ j) w = false

/-- Every wire satisfying `OrWitness` traces back to a minimal OR gate `g_j` with a child `u`
vanishing on `topWithoutA i₀ k₀` (so `g_j` collapses when `A_{i₀, k₀} := false`). -/
private theorem exists_minimal_orGate {g : ℕ} (P : Program signature (m * p + p * q) g)
    (i₀ : Fin m) (k₀ : Fin p) (j : Fin q) {w : Wire (m * p + p * q) g}
    (hw : OrWitness P i₀ k₀ j w) :
    ∃ (k : Fin g) (hop : (P.lines k).op = .or) (a_u a_v : Fin 2),
      a_u ≠ a_v ∧
      OrWitness P i₀ k₀ j (.gate k) ∧
      P.trace interpretation (topWithoutA (q := q) i₀ k₀)
        ((P.lines k).wires (hop ▸ a_u)) = false := by
  induction hr : wireRank w using Nat.strong_induction_on generalizing w with
  | _ r ih =>
    rcases hw with ⟨hp1, ht0, hz⟩
    cases w with
    | input v =>
      simp only [Program.trace_input] at hp1 ht0 hz
      simp only [pairInput, decide_eq_true_eq] at hp1
      rcases hp1 with rfl | rfl
      · simp [topWithoutA] at ht0
      · simp [zeroPivotInput] at hz
    | gate k =>
      cases hop : (P.lines k).op with
      | const b =>
        cases b
        · rw [trace_gate_const P _ hop] at hp1
          exact Bool.noConfusion hp1
        · rw [trace_gate_const P _ hop] at hz
          exact Bool.noConfusion hz
      | and =>
        rw [trace_gate_and P _ hop (a_u := 0) (a_v := 1) (by decide)] at hp1 ht0 hz
        simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at hp1 ht0 hz
        rcases hz with h0 | h1
        · exact ih _ (hr ▸ wireRank_child_lt P k (hop ▸ 0)) ⟨hp1.1, ht0.1, h0⟩ rfl
        · exact ih _ (hr ▸ wireRank_child_lt P k (hop ▸ 1)) ⟨hp1.2, ht0.2, h1⟩ rfl
      | or =>
        have hp1' := hp1
        have ht0' := ht0
        have hz' := hz
        rw [trace_gate_or P _ hop (a_u := 0) (a_v := 1) (by decide)] at hp1' ht0' hz'
        simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at hp1' ht0' hz'
        by_cases hw₀ : OrWitness P i₀ k₀ j ((P.lines k).wires (hop ▸ (0 : Fin 2)))
        · exact ih _ (hr ▸ wireRank_child_lt P k (hop ▸ 0)) hw₀ rfl
        · by_cases hw₁ : OrWitness P i₀ k₀ j ((P.lines k).wires (hop ▸ (1 : Fin 2)))
          · exact ih _ (hr ▸ wireRank_child_lt P k (hop ▸ 1)) hw₁ rfl
          · cases h0t : P.trace interpretation (topWithoutA (q := q) i₀ k₀)
                ((P.lines k).wires (hop ▸ (0 : Fin 2))) with
            | false =>
              exact ⟨k, hop, 0, 1, by decide, ⟨hp1, ht0, hz⟩, h0t⟩
            | true =>
              cases h1t : P.trace interpretation (topWithoutA (q := q) i₀ k₀)
                  ((P.lines k).wires (hop ▸ (1 : Fin 2))) with
              | false =>
                exact ⟨k, hop, 1, 0, by decide, ⟨hp1, ht0, hz⟩, h1t⟩
              | true =>
                rcases hp1' with h0 | h1
                · exact absurd ⟨h0, h0t, hz'.1⟩ hw₀
                · exact absurd ⟨h1, h1t, hz'.2⟩ hw₁

/-- Row-wise OR-gate potential `∑ i : Fin m, (|{k | (i, k) ∈ S}| - 1)`. -/
private def orPotential (S : Finset (Fin m × Fin p)) : ℕ :=
  ∑ i : Fin m, ((Finset.univ.filter fun k : Fin p => (i, k) ∈ S).card - 1)

private theorem orPotential_erase_of_two_le {S : Finset (Fin m × Fin p)}
    {i₀ : Fin m} {k₀ : Fin p} (hk₀ : (i₀, k₀) ∈ S)
    (hi₀ : 2 ≤ (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S).card) :
    orPotential S = orPotential (S.erase (i₀, k₀)) + 1 := by
  unfold orPotential
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest :
      ∑ i ∈ Finset.univ.erase i₀,
        ((Finset.univ.filter fun k : Fin p => (i, k) ∈ S).card - 1) =
      ∑ i ∈ Finset.univ.erase i₀,
        ((Finset.univ.filter fun k : Fin p => (i, k) ∈ S.erase (i₀, k₀)).card - 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    congr 2; ext k; simp [Finset.mem_erase, hne]
  have hrow_eq :
      (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S.erase (i₀, k₀)) =
        (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S).erase k₀ := by
    ext k; simp [Finset.mem_erase]
  have hrow_card :
      (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S.erase (i₀, k₀)).card =
        (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S).card - 1 := by
    rw [hrow_eq, Finset.card_erase_of_mem (by simp [hk₀])]
  rw [hrest, hrow_card]
  omega

/-- General inductive OR-gate lower bound for `partialFn false S`. -/
private theorem orPotential_mul_le_orCost_of_computes_partialFn :
    ∀ (s : ℕ) (S : Finset (Fin m × Fin p)), S.card = s →
      ∀ (o : ℕ) (C : Circuit signature (m * p + p * q) (m * q)),
        C.program.cost orCost = o →
        C.Computes interpretation (partialFn false S) →
        orPotential S * q ≤ o := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihS =>
    intro S hS o
    induction o using Nat.strong_induction_on with
    | _ o ihO =>
      intro C hcost hC
      by_cases hrow : ∃ i₀ : Fin m, 2 ≤ (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S).card
      · obtain ⟨i₀, hi₀⟩ := hrow
        obtain ⟨k₀, hk₀, k₁, hk₁, hk01⟩ :=
          Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hi₀)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀ hk₁
        have hex : ∀ j : Fin q,
            ∃ (g : Fin C.size) (hop : (C.program.lines g).op = .or) (a_u a_v : Fin 2),
              a_u ≠ a_v ∧
              OrWitness C.program i₀ k₀ j (.gate g) ∧
              C.program.trace interpretation (topWithoutA (q := q) i₀ k₀)
                ((C.program.lines g).wires (hop ▸ a_u)) = false := by
          intro j
          refine exists_minimal_orGate C.program i₀ k₀ j (w := C.outputs (outIdx m q i₀ j)) ?_
          refine ⟨?_, ?_, ?_⟩
          · change C.eval interpretation (pairInput i₀ k₀ j) (outIdx m q i₀ j) = true
            rw [hC, partialFn_outIdx, decide_eq_true_eq]
            exact ⟨k₀, by simp [hk₀, pairInput], by simp [pairInput]⟩
          · change C.eval interpretation (topWithoutA (q := q) i₀ k₀) (outIdx m q i₀ j) = true
            rw [hC, partialFn_outIdx, decide_eq_true_eq]
            refine ⟨k₁, ?_, ?_⟩
            · simp only [hk₁, ↓reduceIte, topWithoutA, decide_eq_true_eq]
              exact fun h => hk01 (idxA_injective h).2.symm
            · simp only [topWithoutA, decide_eq_true_eq]
              exact (idxA_ne_idxB i₀ k₀ k₁ j).symm
          · change C.eval interpretation (zeroPivotInput i₀ k₀ j) (outIdx m q i₀ j) = false
            rw [hC, partialFn_outIdx, decide_eq_false_iff_not]
            rintro ⟨k, hA, hB⟩
            simp only [zeroPivotInput, mkBoolMatMulInput_idxB, ne_eq, not_true_eq_false, false_or,
              decide_eq_true_eq] at hB
            subst hB
            simp [hk₀, zeroPivotInput] at hA
        choose g hop a_u a_v hauv hwit hu0 using hex
        by_cases hinj : Function.Injective g
        · obtain ⟨C_next, hC_next, hcost_next⟩ :=
            exists_erased_of_injective_collapse hC (cost := orCost) rfl rfl (i₀ := i₀) (k₀ := k₀)
              hinj (fun j => (C.program.lines (g j)).wires (hop j ▸ a_v j))
              (fun j => wireRank_child_lt C.program (g j) _)
              (fun j => by rw [hop j]; rfl)
              (fun x j => by
                have hu_false : C.program.trace interpretation
                    (Function.update x (idxA m p q i₀ k₀) false)
                    ((C.program.lines (g j)).wires (hop j ▸ a_u j)) = false := by
                  have hmono := Program.trace_mono C.program
                    (le_topWithoutA_of_eq_false (i₀ := i₀) (k₀ := k₀)
                      (Function.update_self (idxA m p q i₀ k₀) false x))
                    ((C.program.lines (g j)).wires (hop j ▸ a_u j))
                  rw [hu0 j] at hmono
                  exact Bool.eq_false_of_le_false hmono
                rw [trace_gate_or C.program _ (hop j) (hauv j), hu_false, Bool.false_or])
          have hcard_er : (S.erase (i₀, k₀)).card = s - 1 := by
            rw [Finset.card_erase_of_mem hk₀, hS]
          have hs_pos : 0 < s := by
            rw [← hS]
            exact Finset.card_pos.mpr ⟨(i₀, k₀), hk₀⟩
          have hih := ihS (s - 1) (by omega) (S.erase (i₀, k₀)) hcard_er
            (C_next.program.cost orCost) C_next rfl hC_next
          rw [orPotential_erase_of_two_le hk₀ hi₀, Nat.add_mul, one_mul]
          omega
        · unfold Function.Injective at hinj
          push Not at hinj
          obtain ⟨j₁, j₂, hgeq, hne⟩ := hinj
          have hw2' : OrWitness C.program i₀ k₀ j₂ (.gate (g j₁)) := by
            rw [hgeq]
            exact hwit j₂
          obtain ⟨C', hC', hlt⟩ := exists_lt_cost_of_collision hC (cost := orCost) rfl hne
            (by rw [hop j₁]; decide) (hwit j₁).1 hw2'.1 (hwit j₁).2.2 hw2'.2.2
          have hih := ihO (C'.program.cost orCost) (hcost ▸ hlt) C' rfl hC'
          omega
      · push Not at hrow
        have hzero : orPotential S = 0 :=
          Finset.sum_eq_zero fun i _ => by have hi := hrow i; omega
        rw [hzero, zero_mul]
        exact Nat.zero_le _

/-- **Paterson (1975) / Mehlhorn–Galil (1976) exact OR-gate lower bound** [Paterson1975],
[MehlhornGalil1976]: every monotone Boolean circuit computing `m × p × q` Boolean matrix
multiplication (with Boolean constants allowed for free) contains at least `m * q * (p - 1)` binary
OR gates (`n ^ 3 - n ^ 2` for `n × n`). -/
theorem le_orCost_of_computes_boolMatMul {m p q : ℕ}
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (boolMatMulFn m p q)) :
    m * q * (p - 1) ≤ C.program.cost orCost := by
  have hpot : orPotential (Finset.univ : Finset (Fin m × Fin p)) = m * (p - 1) := by
    unfold orPotential
    simp [Finset.sum_const, Fintype.card_fin]
  rw [← partialFn_univ false] at hC
  have h := orPotential_mul_le_orCost_of_computes_partialFn _ Finset.univ rfl
    (C.program.cost orCost) C rfl hC
  rw [hpot] at h
  have hmul : m * q * (p - 1) = m * (p - 1) * q := by ring
  rwa [hmul]

end OrLowerBound

/-! ### Part 3: Combined exact monotone circuit complexity `m * q * (2 * p - 1)` and `2 n³ - n²` -/

section ExactComplexity

private theorem two_mul_cube_sub_sq_eq (n : ℕ) (hn : 0 < n) :
    2 * n ^ 3 - n ^ 2 = n * n * (2 * n - 1) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h2]
    have hge : (k + 1) ^ 2 ≤ 2 * (k + 1) ^ 3 := by
      have : 1 ≤ 2 * (k + 1) := by omega
      calc (k + 1) ^ 2 = (k + 1) ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ (k + 1) ^ 2 * (2 * (k + 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * (k + 1) ^ 3 := by ring
    zify [hge]
    ring

/-- Every monotone circuit computing `m × p × q` Boolean matrix multiplication uses at least
`m * q * (2 * p - 1)` binary (`AND` + `OR`) gates, even when Boolean constants are free. -/
theorem le_binaryCost_of_computes_boolMatMul {m p q : ℕ}
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (boolMatMulFn m p q)) :
    m * q * (2 * p - 1) ≤ C.program.cost binaryCost := by
  have hand := le_andCost_of_computes_boolMatMul C hC
  have hor := le_orCost_of_computes_boolMatMul C hC
  rw [← Circuit.cost_andCost_add_cost_orCost]
  cases p with
  | zero => simp
  | succ p' =>
    have halg : m * q * (2 * (p' + 1) - 1) = m * (p' + 1) * q + m * q * (p' + 1 - 1) := by
      have h2 : 2 * (p' + 1) - 1 = (p' + 1) + p' := by omega
      rw [h2, Nat.add_sub_cancel]
      ring
    omega

/-- Every monotone circuit computing `m × p × q` Boolean matrix multiplication has total size at
least `m * q * (2 * p - 1)`. -/
theorem le_size_of_computes_boolMatMul {m p q : ℕ}
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (boolMatMulFn m p q)) :
    m * q * (2 * p - 1) ≤ C.size :=
  (le_binaryCost_of_computes_boolMatMul C hC).trans (Circuit.cost_binaryCost_le_size C)

/-- **Paterson (1975) / Mehlhorn–Galil (1976) exact monotone circuit complexity theorem**
[Paterson1975], [MehlhornGalil1976]: the exact monotone circuit complexity of `m × p × q` Boolean
matrix multiplication (`0 < p`) is `m * q * (2 * p - 1)`. -/
theorem ecomplexity_boolMatMulFn (m p q : ℕ) (hp : 0 < p) :
    ecomplexity interpretation (boolMatMulFn m p q) = (m * q * (2 * p - 1) : ℕ) := by
  apply le_antisymm (ecomplexity_boolMatMulFn_le m p q hp)
  refine le_ecomplexity_iff.mpr fun C hC => ?_
  exact_mod_cast le_size_of_computes_boolMatMul C hC

/-- **Square exact monotone circuit complexity:** the exact monotone circuit complexity of `n × n`
Boolean matrix multiplication (`0 < n`) is `2 * n ^ 3 - n ^ 2`. -/
theorem ecomplexity_boolMatMulFn_square (n : ℕ) (hn : 0 < n) :
    ecomplexity interpretation (boolMatMulFn n n n) = (2 * n ^ 3 - n ^ 2 : ℕ) := by
  rw [ecomplexity_boolMatMulFn n n n hn, ← two_mul_cube_sub_sq_eq n hn]

end ExactComplexity

end Cslib.Circuits.Monotone.MatrixMult
