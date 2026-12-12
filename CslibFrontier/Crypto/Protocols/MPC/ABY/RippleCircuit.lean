/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Computability.Circuit.Topology
import CslibFrontier.Computability.Circuit.CompositionLines
import CslibFrontier.Tactic.FinIndex

/-!
# Explicit Kolesnikov–Schneider `k`-Bit Ripple-Carry Adder and `Y2A` Circuits

Constructs explicit straight-line Boolean circuits over `Cslib.Circuits.fullSignature 2 Bool`
(`fullInterpretation`) for the ABY garbled-circuit share conversions of Demmler, Schneider, and
Zohner [DemmlerSchneiderZohner2015] (NDSS 2015, Sections IV-C, IV-D, IV-F, pp. 7–8; addresses
#13261), reusing `Cslib.Circuits.Program.append` and `Cslib.Circuits.Circuit.comp`:

1. **Kolesnikov–Schneider 1-AND-gate full-adder stage (`fullAdderStageProg`)**: fixed 3-input,
   5-gate program (`1` binary AND gate + `4` binary XOR gates) with sum on terminal gate `2` and
   carry-out on gate `4`.
2. **Ripple-carry adder (`rippleAddCircuit k`)**: `5 * k + 1` gates (`1` initial `false` carry
   gate plus `k` uniform `fullAdderStageProg` stages appended via `Program.append`, giving `k`
   binary AND gates total), evaluating to `ABY.rippleAdd a b` on `Fin.append a b`
   (`eval_rippleAddCircuit`) and computing addition in `ZMod (2 ^ k)` under
   `Cslib.BitString.equivZModPow2` (`equivZModPow2_eval_rippleAddCircuit`).
3. **Garbled `Y2A` decode-and-add circuit (`y2aAdderCircuit k`)**: `Circuit.comp` of
   `rippleAddCircuit k` after a `k`-gate XOR decoding layer recovering `p₀ + c₁` from `P₀`'s
   permutation bits `p₀` and `P₁`'s active colour bits `c₁` and forwarding `P₀`'s mask bits `r`
   (`k + (5 * k + 1) = 6 * k + 1` gates total, `k` AND gates; `eval_y2aAdderCircuit`).
4. **Output-wire invariants for non-decoding Yao privacy**: both circuits have pairwise distinct
   output wires (`injective_outputs_rippleAddCircuit`, `injective_outputs_y2aAdderCircuit`) that
   are terminal — never read as inputs to any gate (`terminal_outputs_rippleAddCircuit`,
   `terminal_outputs_y2aAdderCircuit`).

## Scope

* Pure deterministic Boolean circuit construction over `Cslib.Circuits.fullSignature 2 Bool`
  (`fullInterpretation`), matching the `Circuit` signature used by `Cslib.Crypto.Garbling` and
  `Cslib.Crypto.Protocols.MPC.Yao`.
* **`andGateCount` scope**: `andGateCount` counts literal binary `&&` gates in a
  `fullSignature 2 Bool` program (it does not independently certify Free-XOR cost for arbitrary
  programs, though every non-AND gate in `fullAdderStageProg`, `rippleAddCircuit`, and
  `y2aAdderCircuit` is by construction binary XOR or the single initial `false` constant gate).
* **Uniform stages vs. [KolesnikovSchneider2008]**: `rippleAddCircuit k` uses `k` uniform 5-gate
  stages fed from an initial `false` carry gate and discards the MSB carry-out, yielding `k` AND
  gates for all `k : ℕ` (including `k = 0`) rather than `k - 1` from a special-cased LSB
  half-adder.
* **Sign convention & XOR decoding vs. [DemmlerSchneiderZohner2015] §IV-F**: `y2aAdderCircuit k`
  computes `rippleAdd (p₀ + c₁) r` (matching the additive-share sign convention `(-r, x + r)` of
  `CslibFrontier.Crypto.Protocols.MPC.ABY.GarbledConversions`'s `y2aGarbledFunctionality`, where
  `(-r) + (x + r) = x` in `ZMod (2 ^ k)`) and includes `k` explicit XOR decoding gates on `(p₀, c₁)`
  so the circuit accepts plain Boolean inputs in `MPC.Yao` rather than reusing `YShare` wire keys
  directly.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.isAndOp`, `Cslib.Crypto.Protocols.MPC.ABY.andGateCount`:
  binary AND gate predicate and counter on `fullSignature 2 Bool` programs.
* `Cslib.Crypto.Protocols.MPC.ABY.fullAdderStageProg`: fixed 3-input, 5-gate Kolesnikov–Schneider
  full-adder stage (`1` binary AND gate, `4` binary XOR gates).
* `Cslib.Crypto.Protocols.MPC.ABY.rippleAddCircuit`: explicit `k`-bit ripple-carry adder circuit
  (`5 * k + 1` gates, `k` AND gates).
* `Cslib.Crypto.Protocols.MPC.ABY.y2aAdderCircuit`: explicit `k`-bit decode-and-add circuit for
  garbled `Y2A` (`6 * k + 1` gates, `k` AND gates).

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.eval_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.equivZModPow2_eval_rippleAddCircuit`: functional correctness of
  `rippleAddCircuit`.
* `Cslib.Crypto.Protocols.MPC.ABY.injective_outputs_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.terminal_outputs_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.andGateCount_rippleAddCircuit`: output-wire invariants and
  exact AND-gate count of `rippleAddCircuit`.
* `Cslib.Crypto.Protocols.MPC.ABY.eval_y2aAdderCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.injective_outputs_y2aAdderCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.terminal_outputs_y2aAdderCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.andGateCount_y2aAdderCircuit`: correctness, output-wire
  invariants, and AND-gate count of `y2aAdderCircuit`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections IV-C, IV-D,
  and IV-F (pp. 7–8).
* [V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008], ICALP 2008.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Circuits

/-- Decidable check whether an operation in `fullSignature 2 Bool` is binary conjunction (`&&`). -/
@[expose] def isAndOp : (fullSignature 2 Bool).Op → Bool
  | .con _ => false
  | .fn f => decide (f ![false, false] = false ∧ f ![false, true] = false ∧
      f ![true, false] = false ∧ f ![true, true] = true)

/-- Number of binary AND gates in a `fullSignature 2 Bool` straight-line program. -/
@[expose] def andGateCount {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) : ℕ :=
  p.foldl (fun acc line => acc + if isAndOp line.op then 1 else 0) 0

private theorem andGateCount_append {n k g₁ g₂ : ℕ} (p : Program (fullSignature 2 Bool) n g₁)
    (feed : Fin k → Wire n g₁) (q : Program (fullSignature 2 Bool) k g₂) :
    andGateCount (p.append feed q) = andGateCount p + andGateCount q := by
  induction q with
  | empty => rfl
  | gate q line ih =>
    simp only [Program.append, andGateCount, Program.foldl_gate, Line.mapWires] at ih ⊢
    omega

/-- Fixed 3-input, 5-gate Kolesnikov–Schneider full-adder stage on `(a, b, c)`:
* gate `0`: `t₁ = a ⊕ c`
* gate `1`: `t₂ = b ⊕ c`
* gate `2`: `sum = t₁ ⊕ b = a ⊕ b ⊕ c` (terminal sum output)
* gate `3`: `t₃ = t₁ ∧ t₂` (single binary AND gate)
* gate `4`: `carry = c ⊕ t₃ = fullAdderCarry a b c` -/
@[expose] def fullAdderStageProg : Program (fullSignature 2 Bool) 3 5 :=
  let xorOp : (fullSignature 2 Bool).Op := .fn fun v => xor (v 0) (v 1)
  let andOp : (fullSignature 2 Bool).Op := .fn fun v => v 0 && v 1
  ((((Program.empty.gate ⟨xorOp, ![.input 0, .input 2]⟩).gate
      ⟨xorOp, ![.input 1, .input 2]⟩).gate
      ⟨xorOp, ![.gate 0, .input 1]⟩).gate
      ⟨andOp, ![.gate 0, .gate 1]⟩).gate
      ⟨xorOp, ![.input 2, .gate 3]⟩

private theorem trace_fullAdderStageProg_sum (x : Fin 3 → Bool) :
    fullAdderStageProg.trace (fullInterpretation (k := 2)) x (.gate 2) =
      fullAdderSum (x 0) (x 1) (x 2) := by
  have h : ∀ a b c : Bool,
      fullAdderStageProg.trace (fullInterpretation (k := 2)) ![a, b, c] (.gate 2) =
        fullAdderSum a b c := by decide
  have hx : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact h (x 0) (x 1) (x 2)

private theorem trace_fullAdderStageProg_carry (x : Fin 3 → Bool) :
    fullAdderStageProg.trace (fullInterpretation (k := 2)) x (.gate 4) =
      fullAdderCarry (x 0) (x 1) (x 2) := by
  have h : ∀ a b c : Bool,
      fullAdderStageProg.trace (fullInterpretation (k := 2)) ![a, b, c] (.gate 4) =
        fullAdderCarry a b c := by decide
  have hx : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact h (x 0) (x 1) (x 2)

private theorem fullAdderStageProg_lines_ne_sum (g : Fin 5)
    (s : Fin ((fullSignature 2 Bool).Arity (fullAdderStageProg.lines g).op)) :
    (fullAdderStageProg.lines g).wires s ≠ .gate 2 := by
  fin_cases g <;> fin_cases s <;> decide

private theorem andGateCount_fullAdderStageProg : andGateCount fullAdderStageProg = 1 := rfl

private def rippleStagesProg (k : ℕ) :
    (m : ℕ) → m ≤ k → Program (fullSignature 2 Bool) (k + k) (5 * m + 1)
  | 0, _ => Program.empty.gate ⟨.con false, Fin.elim0⟩
  | m + 1, hm =>
    (rippleStagesProg k m (Nat.le_of_succ_le hm)).append
      ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩), .gate (Fin.last (5 * m))]
      fullAdderStageProg

/-- Explicit `k`-bit Kolesnikov–Schneider ripple-carry adder circuit over `fullSignature 2 Bool`:
takes `Fin.append a b` (`a, b : BitString k`), uses `5 * k + 1` gates (`k` binary AND gates), and
outputs the `k` sum bits on dedicated terminal gates `5 * j + 3`. -/
@[expose] def rippleAddCircuit (k : ℕ) : Circuit (fullSignature 2 Bool) (k + k) k where
  size := 5 * k + 1
  program :=
    Nat.rec (motive := fun m => m ≤ k → Program (fullSignature 2 Bool) (k + k) (5 * m + 1))
      (fun _ => Program.empty.gate ⟨.con false, Fin.elim0⟩)
      (fun m ih hm =>
        (ih (Nat.le_of_succ_le hm)).append
          ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
            .gate (Fin.last (5 * m))]
          fullAdderStageProg)
      k le_rfl
  outputs j := .gate ⟨5 * j.val + 3, by omega⟩

private theorem rippleAddCircuit_program_eq (k : ℕ) :
    (rippleAddCircuit k).program = rippleStagesProg k k le_rfl := by
  suffices ∀ (m : ℕ) (hm : m ≤ k),
      Nat.rec (motive := fun m => m ≤ k → Program (fullSignature 2 Bool) (k + k) (5 * m + 1))
        (fun _ => Program.empty.gate ⟨.con false, Fin.elim0⟩)
        (fun m ih hm =>
          (ih (Nat.le_of_succ_le hm)).append
            ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
              .gate (Fin.last (5 * m))]
            fullAdderStageProg)
        m hm = rippleStagesProg k m hm from this k le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro hm
    exact congrArg (fun p => Program.append p _ fullAdderStageProg) (ih (Nat.le_of_succ_le hm))

private theorem trace_rippleStagesProg_carry {k : ℕ} (a b : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (rippleStagesProg k m hm).trace (fullInterpretation (k := 2)) (Fin.append a b)
          (.gate (Fin.last (5 * m))) =
        rippleCarry a b m
  | 0, _ => rfl
  | m + 1, hm => by
    have hlast : (Wire.gate (Fin.last (5 * (m + 1))) : Wire (k + k) (5 * (m + 1) + 1)) =
        Program.appendedWire (g₂ := 5)
          ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
            .gate (Fin.last (5 * m))]
          (.gate 4) := rfl
    rw [rippleStagesProg, hlast, Program.trace_append_appendedWire, trace_fullAdderStageProg_carry]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Program.trace_input, Fin.append_left, Fin.append_right,
      trace_rippleStagesProg_carry a b m (Nat.le_of_succ_le hm), rippleCarry,
      dite_eq_left (Nat.lt_of_succ_le hm)]

private theorem trace_rippleStagesProg_sum {k : ℕ} (a b : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin k) (hj : j.val < m),
      (rippleStagesProg k m hm).trace (fullInterpretation (k := 2)) (Fin.append a b)
          (.gate ⟨5 * j.val + 3, by omega⟩) =
        rippleAdd a b j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, j, hj => by
    by_cases hjm : j.val = m
    · have hsum : (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * (m + 1) + 1)) =
          Program.appendedWire (g₂ := 5)
            ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
              .gate (Fin.last (5 * m))]
            (.gate 2) := by
        congr 1
        ext
        simp only [Fin.val_natAdd, Fin.val_two]
        omega
      rw [rippleStagesProg, hsum, Program.trace_append_appendedWire, trace_fullAdderStageProg_sum]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Program.trace_input, Fin.append_left, Fin.append_right,
        trace_rippleStagesProg_carry a b m (Nat.le_of_succ_le hm), ← hjm, Fin.eta, rippleAdd]
    · have hlt : j.val < m := by omega
      have hcast : (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * (m + 1) + 1)) =
          (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * m + 1)).castAdd 5 := rfl
      rw [rippleStagesProg, hcast, Program.trace_append_castAdd]
      exact trace_rippleStagesProg_sum a b m (Nat.le_of_succ_le hm) j hlt

/-- Functional correctness of `rippleAddCircuit k`: evaluating it on `Fin.append a b` computes
`ABY.rippleAdd a b`. -/
theorem eval_rippleAddCircuit {k : ℕ} (a b : BitString k) :
    (rippleAddCircuit k).eval (fullInterpretation (k := 2)) (Fin.append a b) = rippleAdd a b := by
  funext j
  simp only [Circuit.eval, rippleAddCircuit_program_eq]
  exact trace_rippleStagesProg_sum a b k le_rfl j j.isLt

/-- Modular arithmetic correctness of `rippleAddCircuit k` over `ZMod (2 ^ k)`. -/
theorem equivZModPow2_eval_rippleAddCircuit {k : ℕ} (a b : ZMod (2 ^ k)) :
    BitString.equivZModPow2 k
        ((rippleAddCircuit k).eval (fullInterpretation (k := 2))
          (Fin.append ((BitString.equivZModPow2 k).symm a)
            ((BitString.equivZModPow2 k).symm b))) =
      a + b := by
  rw [eval_rippleAddCircuit, equivZModPow2_rippleAdd, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The `k` output wires of `rippleAddCircuit k` are pairwise distinct. -/
theorem injective_outputs_rippleAddCircuit (k : ℕ) :
    Function.Injective (rippleAddCircuit k).outputs := by
  intro i j hij
  simp only [rippleAddCircuit, Wire.gate.injEq, Fin.mk.injEq] at hij
  exact Fin.ext (by omega)

private theorem lines_wires_ne_sum_rippleStagesProg {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin k) (hj : j.val < m) (g : Fin (5 * m + 1))
      (s : Fin ((fullSignature 2 Bool).Arity ((rippleStagesProg k m hm).lines g).op)),
      ((rippleStagesProg k m hm).lines g).wires s ≠ .gate ⟨5 * j.val + 3, by omega⟩
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, j, hj, g, s => by
    revert s
    refine Fin.addCases (m := 5 * m + 1) (n := 5) (fun g₁ => ?_) (fun g₂ => ?_) g
    · rw [rippleStagesProg, Program.lines_append_castAdd]
      intro s h
      simp only [Line.mapWires] at s h
      dsimp only [Function.comp_apply] at h
      cases hw : ((rippleStagesProg k m (Nat.le_of_succ_le hm)).lines g₁).wires s with
      | input _ =>
        rw [hw] at h
        cases h
      | gate w =>
        rw [hw] at h
        change Wire.gate (Fin.castAdd 5 w) = _ at h
        simp only [Wire.gate.injEq, Fin.ext_iff, Fin.val_castAdd] at h
        have hlt : j.val < m := by
          have := w.isLt
          omega
        refine lines_wires_ne_sum_rippleStagesProg m (Nat.le_of_succ_le hm) j hlt g₁ s ?_
        rw [hw]
        exact congrArg Wire.gate (Fin.ext h)
    · rw [rippleStagesProg, Program.lines_append_natAdd]
      intro s h
      simp only [Line.mapWires] at s h
      dsimp only [Function.comp_apply] at h
      cases hw : (fullAdderStageProg.lines g₂).wires s with
      | input idx =>
        rw [hw] at h
        simp only [Program.appendedWire_input] at h
        fin_cases idx
        · cases h
        · cases h
        · change Wire.gate (Fin.castAdd 5 (Fin.last (5 * m))) = _ at h
          have hfin := Wire.gate.inj h
          fin_index
      | gate w =>
        rw [hw] at h
        simp only [Program.appendedWire_gate, Wire.gate.injEq, Fin.ext_iff, Fin.val_natAdd] at h
        have hw2 : w = 2 := Fin.ext (by omega)
        exact fullAdderStageProg_lines_ne_sum g₂ s (hw.trans (congrArg Wire.gate hw2))

/-- Every output wire of `rippleAddCircuit k` is terminal (never read as an input to any gate). -/
theorem terminal_outputs_rippleAddCircuit (k : ℕ) (g : Fin (rippleAddCircuit k).size)
    (s : Fin ((rippleAddCircuit k).topology.arity g)) (o : Fin k) :
    (rippleAddCircuit k).topology.wires g s ≠ (rippleAddCircuit k).outputs o := by
  dsimp only [Circuit.topology] at s ⊢
  revert s
  rw [rippleAddCircuit_program_eq]
  intro s
  exact lines_wires_ne_sum_rippleStagesProg k le_rfl o o.isLt g s

private theorem andGateCount_rippleStagesProg (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k), andGateCount (rippleStagesProg k m hm) = m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [rippleStagesProg, andGateCount_append,
      andGateCount_rippleStagesProg k m (Nat.le_of_succ_le hm), andGateCount_fullAdderStageProg]

/-- `rippleAddCircuit k` contains exactly `k` binary AND gates. -/
theorem andGateCount_rippleAddCircuit (k : ℕ) :
    andGateCount (rippleAddCircuit k).program = k := by
  rw [rippleAddCircuit_program_eq]
  exact andGateCount_rippleStagesProg k k le_rfl

private def y2aDecodeProg (k : ℕ) :
    (m : ℕ) → m ≤ k → Program (fullSignature 2 Bool) ((k + k) + k) m
  | 0, _ => Program.empty
  | m + 1, hm =>
    (y2aDecodeProg k m (Nat.le_of_succ_le hm)).gate
      ⟨.fn fun v => xor (v 0) (v 1),
        ![.input (Fin.castAdd k (Fin.castAdd k ⟨m, hm⟩)), .input (Fin.natAdd (k + k) ⟨m, hm⟩)]⟩

/-- Explicit `k`-bit decode-and-add circuit for garbled `Y2A` over `fullSignature 2 Bool`, formed
as `(rippleAddCircuit k).comp decodeCircuit` via `Circuit.comp`: takes
`Fin.append (Fin.append p₀ r) c₁` where `P₀` supplies `(p₀, r)` and `P₁` supplies active colour
bits `c₁`, decodes `x = p₀ + c₁` in `k` XOR gates, and runs `rippleAddCircuit k` on `(x, r)`
(`k + (5 * k + 1) = 6 * k + 1` gates total, `k` binary AND gates). -/
@[expose] def y2aAdderCircuit (k : ℕ) : Circuit (fullSignature 2 Bool) ((k + k) + k) k :=
  let xorOp : (fullSignature 2 Bool).Op := .fn fun v => xor (v 0) (v 1)
  let decodeProg : (m : ℕ) → m ≤ k → Program (fullSignature 2 Bool) ((k + k) + k) m :=
    Nat.rec (motive := fun m => m ≤ k → Program (fullSignature 2 Bool) ((k + k) + k) m)
      (fun _ => Program.empty)
      (fun m ih hm =>
        (ih (Nat.le_of_succ_le hm)).gate
          ⟨xorOp,
            ![.input (Fin.castAdd k (Fin.castAdd k ⟨m, hm⟩)),
              .input (Fin.natAdd (k + k) ⟨m, hm⟩)]⟩)
  let decodeCircuit : Circuit (fullSignature 2 Bool) ((k + k) + k) (k + k) :=
    { size := k
      program := decodeProg k le_rfl
      outputs := Fin.append (fun j => .gate j) (fun j => .input (Fin.castAdd k (Fin.natAdd k j))) }
  (rippleAddCircuit k).comp decodeCircuit

private theorem y2aAdderCircuit_eq_comp (k : ℕ) :
    y2aAdderCircuit k =
      (rippleAddCircuit k).comp
        { size := k
          program := y2aDecodeProg k k le_rfl
          outputs :=
            Fin.append (fun j => .gate j) (fun j => .input (Fin.castAdd k (Fin.natAdd k j))) } := by
  suffices ∀ (m : ℕ) (hm : m ≤ k),
      Nat.rec (motive := fun m => m ≤ k → Program (fullSignature 2 Bool) ((k + k) + k) m)
        (fun _ => Program.empty)
        (fun m ih hm =>
          (ih (Nat.le_of_succ_le hm)).gate
            ⟨.fn fun v => xor (v 0) (v 1),
              ![.input (Fin.castAdd k (Fin.castAdd k ⟨m, hm⟩)),
                .input (Fin.natAdd (k + k) ⟨m, hm⟩)]⟩)
        m hm = y2aDecodeProg k m hm by
    simp only [y2aAdderCircuit, this k le_rfl]
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro hm
    exact congrArg (fun p => Program.gate p _) (ih (Nat.le_of_succ_le hm))

private theorem trace_y2aDecodeProg {k : ℕ} (p₀ r c₁ : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin m),
      (y2aDecodeProg k m hm).trace (fullInterpretation (k := 2))
          (Fin.append (Fin.append p₀ r) c₁) (.gate j) =
        p₀ ⟨j.val, j.isLt.trans_le hm⟩ + c₁ ⟨j.val, j.isLt.trans_le hm⟩
  | 0, _, j => j.elim0
  | m + 1, hm, j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [y2aDecodeProg, Program.trace_gate_last]
      simp only [fullInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Program.trace_input, Fin.append_left, Fin.append_right]
      rfl
    · rw [y2aDecodeProg, show Wire.gate j.castSucc = (Wire.gate j).castSucc from rfl,
        Program.trace_gate_castSucc]
      exact trace_y2aDecodeProg p₀ r c₁ m (Nat.le_of_succ_le hm) j

private theorem andGateCount_y2aDecodeProg (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k), andGateCount (y2aDecodeProg k m hm) = 0
  | 0, _ => rfl
  | m + 1, hm => by
    rw [y2aDecodeProg, andGateCount, Program.foldl_gate]
    change andGateCount (y2aDecodeProg k m (Nat.le_of_succ_le hm)) +
      (if isAndOp (.fn fun v => xor (v 0) (v 1)) then 1 else 0) = 0
    rw [andGateCount_y2aDecodeProg k m (Nat.le_of_succ_le hm)]
    rfl

/-- Functional correctness of `y2aAdderCircuit k`: on `P₀`'s `(p₀, r)` and `P₁`'s colour bits `c₁`,
it outputs `ABY.rippleAdd (p₀ + c₁) r`. -/
theorem eval_y2aAdderCircuit {k : ℕ} (p₀ r c₁ : BitString k) :
    (y2aAdderCircuit k).eval (fullInterpretation (k := 2)) (Fin.append (Fin.append p₀ r) c₁) =
      rippleAdd (p₀ + c₁) r := by
  rw [y2aAdderCircuit_eq_comp, Circuit.eval_comp]
  have hdec :
      ({ size := k
         program := y2aDecodeProg k k le_rfl
         outputs :=
           Fin.append (fun j => .gate j) (fun j => .input (Fin.castAdd k (Fin.natAdd k j))) } :
        Circuit (fullSignature 2 Bool) ((k + k) + k) (k + k)).eval
          (fullInterpretation (k := 2)) (Fin.append (Fin.append p₀ r) c₁) =
        Fin.append (p₀ + c₁) r := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Circuit.eval, Function.comp_apply, Fin.append_left]
      exact trace_y2aDecodeProg p₀ r c₁ k le_rfl j
    · simp only [Circuit.eval, Function.comp_apply, Fin.append_right, Program.trace_input,
        Fin.append_left]
  rw [hdec, eval_rippleAddCircuit]

/-- The `k` output wires of `y2aAdderCircuit k` are pairwise distinct. -/
theorem injective_outputs_y2aAdderCircuit (k : ℕ) :
    Function.Injective (y2aAdderCircuit k).outputs := by
  intro i j hij
  rw [y2aAdderCircuit_eq_comp] at hij
  change Wire.gate (Fin.natAdd k (⟨5 * i.val + 3, by omega⟩ : Fin (5 * k + 1))) =
    Wire.gate (Fin.natAdd k (⟨5 * j.val + 3, by omega⟩ : Fin (5 * k + 1))) at hij
  simp only [Wire.gate.injEq, Fin.ext_iff, Fin.val_natAdd] at hij
  exact Fin.ext (by omega)

/-- Every output wire of `y2aAdderCircuit k` is terminal (never read as an input to any gate). -/
theorem terminal_outputs_y2aAdderCircuit (k : ℕ) (g : Fin (y2aAdderCircuit k).size)
    (s : Fin ((y2aAdderCircuit k).topology.arity g)) (o : Fin k) :
    (y2aAdderCircuit k).topology.wires g s ≠ (y2aAdderCircuit k).outputs o := by
  dsimp only [Circuit.topology] at s ⊢
  have ho : 5 * o.val + 3 < (rippleAddCircuit k).size := by
    change 5 * o.val + 3 < 5 * k + 1
    omega
  revert g s
  rw [y2aAdderCircuit_eq_comp]
  dsimp only [Circuit.comp]
  intro g
  refine Fin.addCases (m := k) (n := (rippleAddCircuit k).size) (fun g₁ => ?_) (fun g₂ => ?_) g
  · rw [Program.lines_append_castAdd]
    intro s h
    simp only [Line.mapWires] at s h
    dsimp only [Function.comp_apply] at h
    change Wire.castAdd (rippleAddCircuit k).size (((y2aDecodeProg k k le_rfl).lines g₁).wires s) =
      Wire.gate (Fin.natAdd k (⟨5 * o.val + 3, ho⟩ : Fin (rippleAddCircuit k).size)) at h
    cases hw : ((y2aDecodeProg k k le_rfl).lines g₁).wires s with
    | input _ =>
      rw [hw] at h
      cases h
    | gate w =>
      rw [hw] at h
      change Wire.gate (Fin.castAdd (rippleAddCircuit k).size w) = _ at h
      have hfin := Wire.gate.inj h
      fin_index
  · rw [Program.lines_append_natAdd]
    intro s h
    simp only [Line.mapWires] at s h
    dsimp only [Function.comp_apply] at h
    change Program.appendedWire
        (Fin.append (fun j => .gate j) (fun j => .input (Fin.castAdd k (Fin.natAdd k j))))
        (((rippleAddCircuit k).program.lines g₂).wires s) =
      Wire.gate (Fin.natAdd k (⟨5 * o.val + 3, ho⟩ : Fin (rippleAddCircuit k).size)) at h
    cases hw : ((rippleAddCircuit k).program.lines g₂).wires s with
    | input idx =>
      rw [hw] at h
      simp only [Program.appendedWire_input] at h
      revert h
      refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
      · intro h
        simp only [Fin.append_left] at h
        change Wire.gate (Fin.castAdd (rippleAddCircuit k).size j) = _ at h
        have hfin := Wire.gate.inj h
        fin_index
      · intro h
        simp only [Fin.append_right] at h
        cases h
    | gate w =>
      rw [hw] at h
      simp only [Program.appendedWire_gate, Wire.gate.injEq, Fin.ext_iff, Fin.val_natAdd] at h
      refine terminal_outputs_rippleAddCircuit k g₂ s o ?_
      change ((rippleAddCircuit k).program.lines g₂).wires s =
        Wire.gate (⟨5 * o.val + 3, ho⟩ : Fin (rippleAddCircuit k).size)
      rw [hw]
      exact congrArg Wire.gate (Fin.ext (Nat.add_left_cancel h))

/-- `y2aAdderCircuit k` contains exactly `k` binary AND gates. -/
theorem andGateCount_y2aAdderCircuit (k : ℕ) :
    andGateCount (y2aAdderCircuit k).program = k := by
  rw [y2aAdderCircuit_eq_comp]
  change andGateCount
    ((y2aDecodeProg k k le_rfl).append
      (Fin.append (fun j => .gate j) (fun j => .input (Fin.castAdd k (Fin.natAdd k j))))
      (rippleAddCircuit k).program) = k
  rw [andGateCount_append, andGateCount_y2aDecodeProg k k le_rfl,
    andGateCount_rippleAddCircuit, zero_add]

/-! ### Non-Vacuity & Boundary Witnesses (`k = 0`, `k = 1`, `k = 4`) -/

private example :
    (rippleAddCircuit 0).size = 1 ∧ andGateCount (rippleAddCircuit 0).program = 0 ∧
    (y2aAdderCircuit 0).size = 1 ∧ andGateCount (y2aAdderCircuit 0).program = 0 ∧
    (rippleAddCircuit 1).eval (fullInterpretation (k := 2)) (Fin.append ![true] ![true]) =
      ![false] ∧
    (rippleAddCircuit 4).size = 21 ∧ andGateCount (rippleAddCircuit 4).program = 4 ∧
    (rippleAddCircuit 4).eval (fullInterpretation (k := 2))
        (Fin.append ((BitString.equivZModPow2 4).symm (11 : ZMod 16))
          ((BitString.equivZModPow2 4).symm (7 : ZMod 16))) =
      (BitString.equivZModPow2 4).symm (2 : ZMod 16) ∧
    (y2aAdderCircuit 4).size = 25 ∧ andGateCount (y2aAdderCircuit 4).program = 4 ∧
    (y2aAdderCircuit 4).eval (fullInterpretation (k := 2))
        (Fin.append
          (Fin.append ![true, false, true, false]
            ((BitString.equivZModPow2 4).symm (7 : ZMod 16)))
          ![false, true, true, true]) =
      (BitString.equivZModPow2 4).symm (2 : ZMod 16) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide, rfl, rfl, by decide⟩

end Cslib.Crypto.Protocols.MPC.ABY
