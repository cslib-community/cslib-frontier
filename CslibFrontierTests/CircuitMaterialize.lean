/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Computability.Circuit.Evaluation
public import Cslib.Computability.Circuit.Boolean.Basic
import Batteries.Data.Vector.Lemmas

/-!
# Materialized and 64-lane compiled circuits for exhaustive tests

Composition maps every wire of the inner circuit through the outer wiring, so compiled code for
a deeply composed circuit resolves a chain of wire maps each time it reads a wire. `materialize`
stores each line's wires and the outputs in arrays once; `materialize_eq` proves the circuit is
unchanged.

For exhaustive `#eval` checks over Boolean circuits, `compileBoolCircuit` flattens a circuit into
indexed arrays and `CompiledBoolCircuit.eval64` evaluates 64 packed input vectors simultaneously
using bitwise `UInt64` operations. `eval64_laneBit_eq_eval` proves each lane matches
`Circuit.eval Boolean.interpretation`, and `chunkInputs64_laneBit` proves `chunkInputs64` packs
64 consecutive binary inputs `64 * chunk + lane`.
-/

@[expose] public section

namespace CslibFrontierTests.CircuitMaterialize

open Cslib Cslib.Circuits

universe v

variable {σ : Signature.{v}} {n m : ℕ}

private theorem get_ofFn {α : Type*} {k : ℕ} (f : Fin k → α) : (Vector.ofFn f).get = f :=
  funext (Vector.get_ofFn f)

/-- Rebuild a program, storing the argument wires of each line in an array. -/
def materializeProgram : {g : ℕ} → Program σ n g → Program σ n g
  | _, .empty => .empty
  | _, .gate p line =>
    let wires := Vector.ofFn line.wires
    .gate (materializeProgram p) ⟨line.op, wires.get⟩

@[simp] theorem materializeProgram_eq {g : ℕ} (p : Program σ n g) : materializeProgram p = p := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [materializeProgram, ih, get_ofFn]

/-- Rebuild a circuit, storing its line wires and outputs in arrays. -/
def materialize (c : Circuit σ n m) : Circuit σ n m :=
  let outputs := Vector.ofFn c.outputs
  ⟨materializeProgram c.program, outputs.get⟩

@[simp] theorem materialize_eq (c : Circuit σ n m) : materialize c = c := by
  simp only [materialize, materializeProgram_eq, get_ofFn]

/-- A flattened De Morgan gate whose wire indices refer to a flat `inputs ++ gates` table. -/
inductive CompiledGate where
  /-- Constant `false` across all 64 lanes. -/
  | constFalse
  /-- Constant `true` across all 64 lanes. -/
  | constTrue
  /-- Bitwise negation of wire `w`. -/
  | not (w : Nat)
  /-- Bitwise conjunction of wires `w₀` and `w₁`. -/
  | and (w₀ w₁ : Nat)
  /-- Bitwise disjunction of wires `w₀` and `w₁`. -/
  | or (w₀ w₁ : Nat)

/-- Map a circuit wire into the flat index space `0, …, n + g - 1`. -/
def wireIdx (n : Nat) {g : Nat} : Wire n g → Nat
  | .input i => i.val
  | .gate j => n + j.val

/-- Compile one Boolean gate line into flat-index form. -/
def compileLine (n : Nat) {g : Nat} (line : Line Boolean.signature n g) : CompiledGate :=
  match line.op, line.wires with
  | .const false, _ => .constFalse
  | .const true, _ => .constTrue
  | .not, w => .not (wireIdx n (w 0))
  | .and, w => .and (wireIdx n (w 0)) (wireIdx n (w 1))
  | .or, w => .or (wireIdx n (w 0)) (wireIdx n (w 1))

/-- Flatten a Boolean program into an array of `CompiledGate`s in topological order. -/
def compileProgram {g : Nat} (p : Program Boolean.signature n g) : Array CompiledGate :=
  p.foldl (fun acc line => acc.push (compileLine n line)) #[]

/-- A Boolean circuit compiled into flat gate and output index arrays for 64-lane evaluation. -/
structure CompiledBoolCircuit (n m : Nat) where
  /-- Flattened gates in topological execution order. -/
  gates : Array CompiledGate
  /-- Output wire indices into the `inputs ++ gates` table. -/
  outputs : Array Nat

/-- Compile a Boolean circuit for fast 64-lane bit-sliced evaluation. -/
def compileBoolCircuit (c : Circuit Boolean.signature n m) : CompiledBoolCircuit n m where
  gates := compileProgram c.program
  outputs := Array.ofFn fun j : Fin m => wireIdx n (c.outputs j)

/-- Evaluate one compiled gate across 64 lanes simultaneously. -/
@[inline] def CompiledGate.eval64 (vals : Array UInt64) : CompiledGate → UInt64
  | .constFalse => 0
  | .constTrue => ~~~0
  | .not w => ~~~vals[w]!
  | .and w₀ w₁ => vals[w₀]! &&& vals[w₁]!
  | .or w₀ w₁ => vals[w₀]! ||| vals[w₁]!

/-- Evaluate a compiled Boolean circuit on 64 packed input vectors simultaneously. -/
def CompiledBoolCircuit.eval64 (c : CompiledBoolCircuit n m)
    (inputs : Array UInt64) : Array UInt64 :=
  let vals := c.gates.foldl (fun acc gate => acc.push (gate.eval64 acc)) inputs
  c.outputs.map fun w => vals[w]!

/-- Read lane `lane` (`0 ≤ lane < 64`) of a 64-bit word as a `Bool`. -/
@[inline] def laneBit (w : UInt64) (lane : Nat) : Bool :=
  ((w >>> lane.toUInt64) &&& 1) == 1

/-- Bit masks for the low 6 input wires across lanes `0, …, 63`. -/
def lowLaneMasks : Array UInt64 :=
  #[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

/-- Build the 64-lane input word array for inputs `64 * chunk + lane` (`0 ≤ lane < 64`). -/
def chunkInputs64 (n chunk : Nat) : Array UInt64 :=
  Array.ofFn fun i : Fin n =>
    if h : i.val < 6 then lowLaneMasks[i.val]
    else if chunk.testBit (i.val - 6) then ~~~0 else 0

private theorem laneBit_eq_testBit (w : UInt64) {lane : Nat} (hlane : lane < 64) :
    laneBit w lane = w.toNat.testBit lane := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hlaneNat : lane.toUInt64.toNat % 64 = lane := by
    change (lane % 2 ^ 64) % 64 = lane
    have : lane < 2 ^ 64 := lt_trans hlane (by decide)
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt hlane]
  rw [laneBit, Bool.eq_iff_iff]
  simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
    h1, hlaneNat, Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two, bne_iff_ne, ne_eq]
  omega

private theorem laneBit_zero {lane : Nat} (hlane : lane < 64) : laneBit 0 lane = false := by
  rw [laneBit_eq_testBit _ hlane]
  simp

private theorem laneBit_complement (w : UInt64) {lane : Nat} (hlane : lane < 64) :
    laneBit (~~~w) lane = !laneBit w lane := by
  rw [laneBit_eq_testBit _ hlane, laneBit_eq_testBit _ hlane]
  change (~~~w).toBitVec.getLsbD lane = !(w.toBitVec.getLsbD lane)
  rw [UInt64.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hlane, Bool.true_and]

private theorem laneBit_and (a b : UInt64) {lane : Nat} (hlane : lane < 64) :
    laneBit (a &&& b) lane = (laneBit a lane && laneBit b lane) := by
  rw [laneBit_eq_testBit _ hlane, laneBit_eq_testBit _ hlane, laneBit_eq_testBit _ hlane,
    UInt64.toNat_and, Nat.testBit_and]

private theorem laneBit_or (a b : UInt64) {lane : Nat} (hlane : lane < 64) :
    laneBit (a ||| b) lane = (laneBit a lane || laneBit b lane) := by
  rw [laneBit_eq_testBit _ hlane, laneBit_eq_testBit _ hlane, laneBit_eq_testBit _ hlane,
    UInt64.toNat_or, Nat.testBit_or]

private theorem evalGates64_spec {g : Nat} (p : Program Boolean.signature n g)
    (inputs : Array UInt64) (hsize : inputs.size = n) (lane : Nat) (hlane : lane < 64) :
    let vals := (compileProgram p).foldl (fun acc gate => acc.push (gate.eval64 acc)) inputs
    vals.size = n + g ∧
      ∀ (w : Wire n g),
        laneBit vals[wireIdx n w]! lane =
          p.trace Boolean.interpretation (fun i => laneBit inputs[i.val]! lane) w := by
  induction p with
  | empty =>
    refine ⟨by simpa [compileProgram] using hsize, fun w => ?_⟩
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | @gate g' p line ih =>
    rcases ih with ⟨hsz, hval⟩
    set vals := (compileProgram p).foldl (fun acc gate => acc.push (gate.eval64 acc)) inputs
    have hstep :
        (compileProgram (p.gate line)).foldl (fun acc gate => acc.push (gate.eval64 acc)) inputs =
          vals.push ((compileLine n line).eval64 vals) := by
      simp only [compileProgram, Program.foldl_gate, Array.foldl_push, vals]
    rw [hstep]
    have hpushSz : (vals.push ((compileLine n line).eval64 vals)).size = n + (g' + 1) := by
      rw [Array.size_push, hsz]
      omega
    refine ⟨hpushSz, fun w => ?_⟩
    cases w with
    | input i =>
      have hi : i.val < vals.size := by omega
      rw [wireIdx, getElem!_pos _ _ (by omega),
        Array.getElem_push_lt hi, ← getElem!_pos vals i.val hi]
      exact hval (.input i)
    | gate j =>
      by_cases hj : j.val < g'
      · have hlt : n + j.val < vals.size := by omega
        rw [wireIdx, getElem!_pos _ _ (by omega),
          Array.getElem_push_lt hlt, ← getElem!_pos vals (n + j.val) hlt]
        have htr := hval (.gate ⟨j.val, hj⟩)
        have hj' : j = (⟨j.val, hj⟩ : Fin g').castSucc := Fin.ext rfl
        rw [hj']
        simpa only [Program.trace, Wire.elim_gate, Program.eval_gate_castSucc, Fin.val_castSucc,
          wireIdx] using htr
      · have hjeq : j.val = g' := by omega
        have heq : n + j.val = vals.size := by omega
        rw [wireIdx, getElem!_pos _ _ (by omega)]
        simp only [heq, Array.getElem_push_eq]
        have hlast : j = Fin.last g' := Fin.ext hjeq
        subst hlast
        simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
        rcases line with ⟨op, wires⟩
        cases op with
        | const b =>
          cases b
          · simp only [compileLine, CompiledGate.eval64, laneBit_zero hlane,
              Boolean.interpretation]
          · simp only [compileLine, CompiledGate.eval64, laneBit_complement _ hlane,
              laneBit_zero hlane, Bool.not_false, Boolean.interpretation]
        | not =>
          simp only [compileLine, CompiledGate.eval64, laneBit_complement _ hlane,
            Boolean.interpretation, Function.comp_apply]
          rw [hval (wires 0)]
          rfl
        | and =>
          simp only [compileLine, CompiledGate.eval64, laneBit_and _ _ hlane,
            Boolean.interpretation, Function.comp_apply]
          rw [hval (wires 0), hval (wires 1)]
          rfl
        | or =>
          simp only [compileLine, CompiledGate.eval64, laneBit_or _ _ hlane,
            Boolean.interpretation, Function.comp_apply]
          rw [hval (wires 0), hval (wires 1)]
          rfl

/-- Every lane of `CompiledBoolCircuit.eval64` agrees with `Circuit.eval Boolean.interpretation`. -/
theorem eval64_laneBit_eq_eval (c : Circuit Boolean.signature n m) (inputs : Array UInt64)
    (hsize : inputs.size = n) (j : Fin m) {lane : Nat} (hlane : lane < 64) :
    laneBit ((compileBoolCircuit c).eval64 inputs)[j.val]! lane =
      c.eval Boolean.interpretation (fun i => laneBit inputs[i.val]! lane) j := by
  have hj : j.val < ((compileBoolCircuit c).eval64 inputs).size := by
    simp [CompiledBoolCircuit.eval64, compileBoolCircuit]
  rw [getElem!_pos ((compileBoolCircuit c).eval64 inputs) j.val hj]
  simp only [CompiledBoolCircuit.eval64, compileBoolCircuit, Array.getElem_map,
    Array.getElem_ofFn]
  exact (evalGates64_spec c.program inputs hsize lane hlane).2 (c.outputs j)

/-- Lane `lane` of `chunkInputs64 n chunk` carries bit `i` of `64 * chunk + lane`. -/
theorem chunkInputs64_laneBit (n chunk : Nat) (i : Fin n) {lane : Nat} (hlane : lane < 64) :
    laneBit (chunkInputs64 n chunk)[i.val]! lane = (64 * chunk + lane).testBit i.val := by
  have hi : i.val < (chunkInputs64 n chunk).size := by simp [chunkInputs64]
  rw [getElem!_pos (chunkInputs64 n chunk) i.val hi]
  simp only [chunkInputs64, Array.getElem_ofFn]
  by_cases h6 : i.val < 6
  · simp only [h6, ↓reduceDIte]
    have hlow : (64 * chunk + lane).testBit i.val = lane.testBit i.val := by
      have hdiv : (64 * chunk + lane) / 2 ^ i.val =
          2 ^ (6 - i.val) * chunk + lane / 2 ^ i.val := by
        have hpow : 64 = 2 ^ i.val * 2 ^ (6 - i.val) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _)]
      have hge : 1 ≤ 6 - i.val := by omega
      have heven : 2 ∣ 2 ^ (6 - i.val) := Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1)
        (Nat.pow_dvd_pow 2 hge)
      obtain ⟨k, hk⟩ := heven
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hk, Nat.one_and_eq_mod_two,
        Nat.mul_assoc, Nat.mul_add_mod]
    rw [hlow]
    revert hlane
    have : ∀ (k : Fin 6) (l : Fin 64), laneBit lowLaneMasks[k.val] l.val = l.val.testBit k.val := by
      decide
    intro hlane
    exact this ⟨i.val, h6⟩ ⟨lane, hlane⟩
  · simp only [h6, ↓reduceDIte]
    have hhigh : (64 * chunk + lane).testBit i.val = chunk.testBit (i.val - 6) := by
      have hpow : 2 ^ i.val = 64 * 2 ^ (i.val - 6) := by
        calc 2 ^ i.val = 2 ^ (6 + (i.val - 6)) := by
              congr 1
              omega
        _ = 64 * 2 ^ (i.val - 6) := by rw [Nat.pow_add]
      have hdiv : (64 * chunk + lane) / 2 ^ i.val = chunk / 2 ^ (i.val - 6) := by
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < 64),
          Nat.div_eq_of_lt hlane, Nat.add_zero]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hhigh]
    cases hbit : chunk.testBit (i.val - 6)
    · simp only [Bool.false_eq_true, ↓reduceIte, laneBit_zero hlane]
    · simp only [↓reduceIte, laneBit_complement _ hlane, laneBit_zero hlane, Bool.not_false]

/-- Check `pred raw outs lane` across all `2 ^ n` binary inputs in 64-lane chunks, where
`outs = c.eval64 (chunkInputs64 n chunk)` and `raw = 64 * chunk + lane`. -/
def CompiledBoolCircuit.allInputs64 {n m : Nat} (c : CompiledBoolCircuit n m)
    (pred : Nat → Array UInt64 → Nat → Bool) : Bool :=
  let total := 1 <<< n
  if total ≤ 64 then
    let outs := c.eval64 (chunkInputs64 n 0)
    Nat.all total fun lane _ => pred lane outs lane
  else
    Nat.all (total / 64) fun chunk _ =>
      let outs := c.eval64 (chunkInputs64 n chunk)
      let base := 64 * chunk
      Nat.all 64 fun lane _ => pred (base + lane) outs lane

end CslibFrontierTests.CircuitMaterialize
