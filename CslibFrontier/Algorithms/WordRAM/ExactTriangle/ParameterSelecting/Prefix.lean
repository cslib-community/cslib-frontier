/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.ParameterSelecting.Exec
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Input
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.NatLog

/-!
# Initialized parameter-selecting entry, halting execution, and prefix bounds

Packages the initialized entry program (`entryHeader`, `entryProgram`) reading
`CountPrime.inputWords` (with the second scalar interpreted as the original magnitude bound `F`),
proves complete initialized halting execution (`runs_input`), and derives
physical-width-independent word and address-support bounds across all admitted caller and
initialized prefixes (`bounded_reachable_caller`, `bounded_reachable_input`).

## Main definitions

* `ParameterSelecting.entryHeader`, `ParameterSelecting.entryProgram`: initialized entry header and
  complete program from `CountPrime.inputWords`.
* `ParameterSelecting.inputWidth`: original-input width threshold for initialized execution.
* `ParameterSelecting.admissionWidth`, `ParameterSelecting.wordBound`: caller resource admission
  threshold and width-independent numerical word bound.

## Main results

* `ParameterSelecting.entryHeader_fixed`, `ParameterSelecting.entryProgram_fixed`: fixed code size
  and width-independence of the initialized program.
* `ParameterSelecting.exec_entryHeader`, `ParameterSelecting.input_fits`,
  `ParameterSelecting.runs_input`: initialized header execution, input fit, and halting execution.
* `ParameterSelecting.bounded_reachable_caller`, `ParameterSelecting.bounded_reachable_input`:
  width-independent prefix bounds for caller and initialized executions.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle

/-- Reuse the real nine-instruction header, then deliver the original six-word host protocol. -/
@[expose] def entryHeader : Code .standard 640 :=
  let bank := selectorBank ∘ PrimeSelection.counterRegisters
  let n := bank CountPrime.Reg.side
  let F := bank CountPrime.Reg.modulus
  let ab := bank CountPrime.Reg.inputAB
  let bc := bank CountPrime.Reg.inputBC
  let ac := bank CountPrime.Reg.inputAC
  let free := bank CountPrime.Reg.scratch
  .seq (CountPrime.input.rename bank) (ram[
    Reg.side ← n; Reg.bound ← F; Reg.ab ← ab; Reg.bc ← bc; Reg.ac ← ac; Reg.free ← free ])

/-- One fixed program from actual initialized original inputs, with all parameters computed. -/
@[expose] def entryProgram : Code .standard 640 := .seq entryHeader program

/-- All original-input header and pointer work uses exactly fifteen actual instructions. -/
theorem entryHeader_fixed : entryHeader.size = 15 ∧ ¬entryHeader.ReadsWidth := by decide +kernel

/-- Read original n,F, compute all original pointers and deliver the host protocol in15 steps. -/
theorem exec_entryHeader {W n F : ℕ} (x : Data 640) (hn : x.mem 1 = n) (hF : x.mem 2 = F)
    (hfit : Fits W (3 + 3 * (n * n) + 8)) :
    ∃ y, ExecWithin W entryHeader x y 15 ∧ y.mem = x.mem ∧
      y.regs Reg.side = n ∧ y.regs Reg.bound = F ∧ y.regs Reg.ab = 3 ∧
      y.regs Reg.bc = 3 + n * n ∧ y.regs Reg.ac = 3 + 2 * (n * n) ∧
      y.regs Reg.free = 3 + 3 * (n * n) := by
  let bank := selectorBank ∘ PrimeSelection.counterRegisters
  have inj : Function.Injective bank := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 640 → ℕ) h)
  wram_exec [entryHeader]
  wram_call (CountPrime.exec_header (x.comap bank) hn hF hfit) renamed inj with
    a ⟨⟨sm, an, aF, aa, ab, ac, af⟩, _⟩
  wram_exec [an, aF, aa, ab, ac, af]
  wram_simp [sm, Reg.side, Reg.bound, Reg.ab, Reg.bc, Reg.ac, Reg.free]
  exact ⟨an, aF, aa, ab, ac, af⟩

/-- Original scalar words and all original signed matrix words fit before the first instruction. -/
theorem input_fits {W n F : ℕ} (values : List ℤ) (hlen : values.length = 3 * (n * n))
    (hv : ∀ z ∈ values, z.natAbs ≤ F)
    (hW : executionWidth n F (3 + 3 * (n * n)) 3 (3 + n * n) (3 + 2 * (n * n)) values ≤ W) :
    InputFits W (CountPrime.inputWords n F values) := by
  have fit := envelope_fits values hW
  have := Nat.le_mul_self n
  refine ⟨?_, fun v hm => ?_⟩
  · simpa [CountPrime.inputWords, hlen] using fit.of_le (by dsimp only [envelope]; omega)
  · rcases List.mem_append.mp hm with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact fit.of_le (by dsimp only [envelope]; omega)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      have := hv z hz
      refine fit.of_le ?_
      unfold Signed.encode
      dsimp only [envelope]
      split_ifs <;> omega

/-- Numerical original-input threshold for the actual header and complete assembled program. -/
@[expose] def inputWidth (n F : ℕ) (values : List ℤ) : ℕ :=
  executionWidth n F (3 + 3 * (n * n)) 3 (3 + n * n) (3 + 2 * (n * n)) values

/-- One fixed initialized standard-native program; header, complete body and halt are included. -/
theorem entryProgram_fixed : (entryProgram.program Reg.result).length ≤ 434015 ∧
    ¬(entryProgram.program Reg.result).ReadsWidth := by
  have hlen (c : Code .standard 640) : (c.program Reg.result).length = c.size + 1 := by
    simp only [Code.program, List.length_append, Code.length_assemble, List.length_singleton]
  have hseq (a b : Code .standard 640) : (Code.seq a b).size = a.size + b.size := rfl
  have hnrw {a b : Code .standard 640} (ha : ¬a.ReadsWidth) (hb : ¬b.ReadsWidth) :
      ¬(Code.seq a b).ReadsWidth := not_or.mpr ⟨ha, hb⟩
  have hentry : entryProgram = .seq entryHeader program := rfl
  refine ⟨?_, Code.not_readsWidth_program
    (hentry ▸ hnrw entryHeader_fixed.2 program_not_readsWidth) _⟩
  rw [hlen, hentry, hseq, entryHeader_fixed.1, Nat.add_assoc]
  exact Nat.add_le_add_left (hlen program ▸ program_fixed.1) 15

/-- Actual initialized execution at every admitted width, including zero vertices and the
entire small regime. The returned prime is real selection on the fast branch and zero otherwise. -/
theorem runs_input {W n F : ℕ} (values : List ℤ) (hlen : values.length = 3 * (n * n))
    (hv : ∀ z ∈ values, z.natAbs ≤ F) (hW : inputWidth n F values ≤ W) :
    let V := fun q => values.getD q 0
    let A := fun i j : Fin n => V (pairIndex (i, j))
    let B := fun i j : Fin n => V (n * n + pairIndex (i, j))
    let C := fun i j : Fin n => V (2 * (n * n) + pairIndex (i, j))
    InputFits W (CountPrime.inputWords n F values) ∧
      ∃ (p : ℕ) (mem : ℕ → ℕ) (y : Data 640) (t : ℕ),
        t + 1 ≤ timeBound n p values mem + 16 ∧
        Runs W (entryProgram.program Reg.result) (State.init (CountPrime.inputWords n F values))
          ⟨entryProgram.size, y⟩ t ∧
        Executes W (entryProgram.program Reg.result)
          (State.init (CountPrime.inputWords n F values)) (y.regs Reg.result) (t + 1) ∧
        y.Bounded W ∧ (y.regs Reg.result = 0 ∨ y.regs Reg.result = 1) ∧
        (y.regs Reg.result = 1 ↔ HasZeroTriangle A B C) ∧
        (0 < ParameterChoice.blocks n → IsSelectedPrime A B C (ParameterChoice.window n) p) ∧
        (¬0 < ParameterChoice.blocks n → p = 0) ∧
        (∀ q, q < 3 + 3 * (n * n) ∨ workspaceEnd n (3 + 3 * (n * n)) values ≤ q →
          y.mem q = (Data.init (CountPrime.inputWords n F values) : Data 640).mem q) ∧
        y.regs Reg.side = n ∧ y.regs Reg.bound = F ∧ y.regs Reg.ab = 3 ∧
        y.regs Reg.bc = 3 + n * n ∧ y.regs Reg.ac = 3 + 2 * (n * n) ∧
        y.regs Reg.free = 3 + 3 * (n * n) := by
  have hi := input_fits values hlen hv hW
  obtain ⟨a, ha, am, an, aF, ab, ac, ad, af⟩ := exec_entryHeader (n := n) (F := F)
    (.init (CountPrime.inputWords n F values)) rfl rfl
    ((envelope_fits values hW).of_le (by dsimp only [envelope]; omega))
  obtain ⟨p, mem, y, hy, yf, yiff, yp, yz, frame, yn, yF, ya, yb, yc, yfree⟩ :=
    exec_at values hlen hv a an aF ab ac ad af (by omega) (by omega) (by omega)
      (fun q _ => (congrFun am _).trans (CountPrime.input_word n F values q))
      (fun q _ => (congrFun am _).trans (CountPrime.input_word_add n F values (n * n) q))
      (fun q _ => (congrFun am _).trans (CountPrime.input_word_add n F values (2 * (n * n)) q)) hW
  have he : ExecWithin W entryProgram (.init (CountPrime.inputWords n F values)) y
      (15 + timeBound n p values mem) := ha.seq hy
  obtain ⟨t, ht, hex⟩ := he
  refine ⟨hi, p, mem, y, t, (Nat.add_le_add_right ht 1).trans_eq (by omega), ?_, ?_,
    hex.bounded (.init hi), yf, yiff, yp, yz,
    fun q hq => (frame q hq).trans (congrFun am q), yn, yF, ya, yb, yc, yfree⟩
  · simpa only [State.init, Nat.zero_add] using hex.runs (pc := 0)
      (p := entryProgram.program Reg.result) (Program.Contains.self _).append_left
  · simpa only [State.init] using hex.executes Reg.result

/-- Resource admission includes the original caller's raw words, before normalization. -/
@[expose] def admissionWidth (n F b ap bp cp P : ℕ) (values : List ℤ) : ℕ :=
  Nat.clog 2 (envelope n F b ap bp cp values + P + 1) + 3

/-- A physical-width-independent numerical bound for all words and newly written addresses. -/
@[expose] def wordBound (n F b ap bp cp P : ℕ) (values : List ℤ) : ℕ :=
  16 * (envelope n F b ap bp cp values + P + 1)

/-- Caller resource admission is positive, including empty inputs and zero bounds. -/
theorem admissionWidth_pos (n F b ap bp cp P : ℕ) (values : List ℤ) :
    0 < admissionWidth n F b ap bp cp P values := by unfold admissionWidth; omega

/-- Resource admission implies the weaker semantic execution admission. -/
theorem executionWidth_le_admissionWidth (n F b ap bp cp P : ℕ) (values : List ℤ) :
    executionWidth n F b ap bp cp values ≤ admissionWidth n F b ap bp cp P values := by
  unfold executionWidth admissionWidth
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 3

/-- Powers of the resource threshold stay within the original-data envelope. -/
theorem pow_admissionWidth_le (n F b ap bp cp P : ℕ) (values : List ℤ) :
    2 ^ admissionWidth n F b ap bp cp P values ≤ wordBound n F b ap bp cp P values := by
  unfold admissionWidth wordBound
  nat_log

/-- Raw caller data fit at the resource threshold, before any actual remainder instruction. -/
theorem original_bounded {W n F b ap bp cp P : ℕ} (values : List ℤ) (x : Data 640)
    (hregs : ∀ i, x.regs i ≤ P) (hmem : ∀ q, x.mem q ≤ P)
    (hW : admissionWidth n F b ap bp cp P values ≤ W) : x.Bounded W := by
  have hp : P < 2 ^ W := fits_of_lt_clog_le (Nat.lt_succ_of_le (Nat.le_add_left P _))
    ((Nat.le_add_right _ 3).trans hW)
  exact ⟨fun i => (hregs i).trans_lt hp, fun q => (hmem q).trans_lt hp⟩

/-- Every actual caller prefix has a width-independent bound. The semantic solver proves
the comparison run itself; arbitrary unused old words are bounded only in this theorem. -/
theorem bounded_reachable_caller {W n F ap bp cp b P k : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ F)
    (x : Data 640) (xn : x.regs Reg.side = n) (xF : x.regs Reg.bound = F)
    (xap : x.regs Reg.ab = ap) (xbp : x.regs Reg.bc = bp)
    (xcp : x.regs Reg.ac = cp) (xb : x.regs Reg.free = b)
    (hab : ap + n * n ≤ b) (hbc : bp + n * n ≤ b) (hac : cp + n * n ≤ b)
    (vab : ∀ q < n * n, x.mem (ap + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, x.mem (bp + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, x.mem (cp + q) = Signed.encode (values.getD (2 * (n * n) + q) 0))
    (hregs : ∀ i, x.regs i ≤ P) (hmem : ∀ q, x.mem q ≤ P)
    (hW : admissionWidth n F b ap bp cp P values ≤ W)
    {s : State 640} (hr : Runs W (program.program Reg.result) ⟨0, x⟩ s k) :
    (∀ i, s.data.regs i < wordBound n F b ap bp cp P values) ∧
      (∀ q, s.data.mem q < wordBound n F b ap bp cp P values) ∧
      ∀ q, wordBound n F b ap bp cp P values ≤ q → s.data.mem q = x.mem q := by
  obtain ⟨_, _, _, ⟨_, _, hex⟩, _⟩ := exec_at values hlen hv x xn xF xap xbp xcp xb
    hab hbc hac vab vbc vac (executionWidth_le_admissionWidth n F b ap bp cp P values)
  exact hr.prefix_bounds program_fixed.2 hW (original_bounded values x hregs hmem le_rfl)
    (hex.executes Reg.result) (pow_admissionWidth_le n F b ap bp cp P values)

/-- The initialized program has no physical-width-dependent word or address support. -/
theorem bounded_reachable_input {W n F k : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ F)
    (hW : inputWidth n F values ≤ W) {s : State 640}
    (hr : Runs W (entryProgram.program Reg.result)
      (State.init (CountPrime.inputWords n F values)) s k) :
    let E := envelope n F (3 + 3 * (n * n)) 3 (3 + n * n) (3 + 2 * (n * n)) values
    (∀ i, s.data.regs i < 16 * E) ∧ (∀ q, s.data.mem q < 16 * E) ∧
      ∀ q, 16 * E ≤ q → s.data.mem q = 0 := by
  obtain ⟨hi, _, _, _, _, _, _, he, _⟩ := runs_input values hlen hv le_rfl
  let E := envelope n F (3 + 3 * (n * n)) 3 (3 + n * n) (3 + 2 * (n * n)) values
  refine hr.prefix_bounds_init entryProgram_fixed.2 hW hi he ?_
  have hE : E ≠ 0 := by
    dsimp only [E, envelope]
    omega
  have := Nat.pow_log_le_self 2 hE
  change 2 ^ (Nat.clog 2 E + 3) ≤ 16 * E
  nat_log

end Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting
