/-
Copyright (c) 2026 Ryan Anderson, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.FamilyCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.RunCode
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterSearch
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# The packed `4n - 9d` refuter as one uniform Word-RAM program

For a uniform framed evaluator `ev : FramedEvaluator f r` of a Boolean function family
`f : ∀ n, BooleanFunction n`, `refuterCode ev` is one fixed standard-basis Word-RAM program
uniform across all input lengths `n`, dimensions `d`, and circuits `C`: it unpacks `d` from
`encodeInput d C := encode C ++ [d]`, runs the gate-elimination loop `runCode` on `encode C`, and
then searches the `2 ^ d` candidates of the terminal affine family for an input on which `C` and
`f n` disagree. The program is an explicit `Code` term built from `ev` alone; it depends on
neither `n`, `d`, nor `C`. All statements are in the library's Word-RAM cost model
(`Cslib.WordRAM.ExecWithin`: every instruction is charged), for the packed table-based
implementation proved equal to the search of `refute`.

**One result word.** The runner returns one word. `resultWord` is `0` when the search finds no
point, and `2 * pointWord x + 1` for the point `x`: bit `0` is the success flag, the bits above it
are the packed point (`testBit_zero_resultWord`, `resultWord_shiftRight_one`). The result word of
the program is always that of the search `refuteSearch` of the refuter (`exec_refuterCode`, with
no hypothesis on `f` or on the size of the circuit); a set flag comes with an actual disagreement
(`refuter_result_of_flag`), and under the refuter hypotheses the flag is set
(`refuter_result_of_disperser`).

**Input and prelude.** `encodeInput d C := encode C ++ [d]` places `d` immediately past `encode C`,
at cell `4 + 3 * C.size = (encodeInput d C).length`. An 8-instruction prelude (`unpackDimCode`)
loads `d` into register `48` (`savedDim r`), zeroes cell `4 + 3 * C.size`, decrements cell `0` to
`(encode C).length = 3 + 3 * C.size`, and zeroes its scratch registers, leaving memory identical to
`Data.init (encode C)` so `runCode` runs unchanged.

**Program.** The register file has `49 + r` registers: the search in the first `48`
(`searchBank`), `d` saved in register `48` (`savedDim`), and the evaluator in the last `r`
(`evalBank`). After `runCode` and `familyCode`, `searchSetup` copies `d` into `SReg.dim`, computes
`SReg.limit := 1 <<< d = 2 ^ d` and the evaluator window base `runEnd C`, and runs `2 ^ d`
iterations of: `candidateCode`, the three loads of the call (input length, point word, and window
base), the evaluator, the copy of its value, and the comparison with a latch. The loop does not
stop at the first disagreement: the latch keeps it, so later iterations change nothing.

**Preservation.** The loop is `FramedEvaluator.exec_loop`. A call keeps every register outside
the bank of the evaluator and every memory cell outside its window (`FramedEvaluator.CallPost`),
so the image of the terminal state, the input, and the registers of the search survive each call.

**Admitted widths.** `RefuterFits d ev C w` is `FitsWidth C w` (the run), `d < w` (the shift
`1 <<< d = 2 ^ d` and the index of a candidate), and `Fits w (runEnd C + ev.space n)`. Every
`(d, C)` has such a width (`inputAdmissible_refuter`).

**Bound.** `refuterTime d ev C = refuterOverhead C + 2 ^ d * (ev.cost n + perCandidate C)`: the
instructions charged once (the 8-instruction prelude, the run with every step and choice, the
family, the 22 instructions of `searchSetup`, and the 2 of the last loop test), plus, for each of
the `2 ^ d` indices, one evaluator call and its setup (`pointTime`, `circuitEvalTime`, 3 loads,
11 copy+latch, and 2 loop test).

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.RefuterInstance`: a uniform refuter input `(n, d, C)`.
* `Cslib.Algorithms.WordRAM.Refuter4n.encodeInput`: the uniform input words `encode C ++ [d]`.
* `Cslib.Algorithms.WordRAM.Refuter4n.resultWord`: the result word of a search.
* `Cslib.Algorithms.WordRAM.Refuter4n.searchBank`, `SReg.result`: the bank of the search and its
  result register.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuterCode`: the uniform program.
* `Cslib.Algorithms.WordRAM.Refuter4n.RefuterFits`: the admitted widths.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuterOverhead`, `perCandidate`, `refuterTime`: the
  instruction bounds.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.encodeInput_injective`,
  `Cslib.Algorithms.WordRAM.Refuter4n.inputFits_encodeInput`: injectivity and word fit of the
  uniform input layout.
* `Cslib.Algorithms.WordRAM.Refuter4n.testBit_zero_resultWord`, `resultWord_shiftRight_one`: the
  result word.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_refuterCode`: the uniform program leaves the result word
  of `refuteSearch` within `refuterTime d ev C` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.computesInTime_refuter`: the uniform runner across all
  `n`, `d`, and `C`, through `Code.computesInTime_program`.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuter_result_of_flag`: a set flag comes with a point of
  disagreement, for every `f` and `C`.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuter_result_of_disperser`: under the refuter hypotheses
  the result word holds a point of disagreement.
* `Cslib.Algorithms.WordRAM.Refuter4n.inputAdmissible_refuter`: every `(d, C)` has an admitted
  width.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit Cslib.BitString

/-! ### Uniform input layout -/

/-- The uniform Word-RAM input for dimension `d` and circuit `C`: the circuit words `encode C`
followed by `d`. -/
@[expose] def encodeInput {n : ℕ} (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) : List ℕ :=
  encode C ++ [d]

/-- Length of `encode C`: header `n, s`, `3 * C.size` line words, and output wire. -/
theorem length_encode {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) :
    (encode C).length = 3 + 3 * C.size := by
  have hl := length_progWords C.program
  have hf : ((progWords C.program).flatMap fun t => [t.tag, t.left, t.right]).length =
      3 * (progWords C.program).length := by
    simp [List.length_flatMap, Nat.mul_comm]
  change (n :: C.size :: ((progWords C.program).flatMap fun t => [t.tag, t.left, t.right]) ++
    [(C.outputs 0).toNat]).length = 3 + 3 * C.size
  simp only [List.length_cons, List.length_append, List.length_nil, hf, hl]
  omega

/-- Length of `encodeInput d C`. -/
theorem length_encodeInput {n : ℕ} (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) :
    (encodeInput d C).length = 4 + 3 * C.size := by
  rw [encodeInput, List.length_append, List.length_singleton, length_encode]
  omega

/-- An input instance to the uniform `4n - 9d` refuter: an input arity `arity`, an affine
dimension `dim`, and a single-output full-basis `B₂` circuit `circuit`. -/
structure RefuterInstance where
  /-- Number of circuit inputs `n`. -/
  arity : ℕ
  /-- Affine disperser dimension `d`. -/
  dim : ℕ
  /-- Candidate single-output full-basis `B₂` circuit `C`. -/
  circuit : Circuit (fullSignature 2 Bool) arity 1

/-- **Faithful uniform input layout.** The input words determine `(n, d, C)`. -/
theorem encodeInput_injective :
    Function.Injective (fun a : RefuterInstance => encodeInput a.dim a.circuit) := by
  rintro ⟨n₁, d₁, C₁⟩ ⟨n₂, d₂, C₂⟩ h
  simp only [encodeInput] at h
  have henc : encode C₁ = encode C₂ := List.append_inj_left' h rfl
  have hd : [d₁] = [d₂] := List.append_inj_right' h rfl
  have hd' : d₁ = d₂ := (List.cons.inj hd).1
  have hn : n₁ = n₂ := by
    have hhead := congrArg List.head? henc
    simpa [encode] using hhead
  subst hn
  subst hd'
  exact congrArg (RefuterInstance.mk n₁ d₁) (encode_injective henc)

/-- At an admitted width (`FitsWidth C w` and `d < w`), `encodeInput d C` fits in `w`-bit words. -/
theorem inputFits_encodeInput {n : ℕ} (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ}
    (hw : FitsWidth C w) (hdw : d < w) : InputFits w (encodeInput d C) := by
  have hi := inputFits_encode C hw
  have hwe := fits_workEnd C hw
  refine ⟨?_, fun v hv => ?_⟩
  · change (encodeInput d C).length < 2 ^ w
    rw [length_encodeInput]
    have : 4 + 3 * C.size ≤ workEnd C := by
      simp only [workEnd, layout, Layout.top, nameBound, eqnBound]; omega
    exact lt_of_le_of_lt this hwe
  · rw [encodeInput, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hi.2 v hv
    · exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right Nat.zero_lt_two hdw.le)

/-! ### The result word -/

/-- **One result word**: `0` when the search finds no point, and `2 * pointWord x + 1` for the
point `x`. Bit `0` is the success flag and the bits above it are the packed point. -/
@[expose] def resultWord {n : ℕ} : Option (BitString n) → ℕ
  | none => 0
  | some x => 2 * pointWord x + 1

private theorem resultWord_lt {n : ℕ} (o : Option (BitString n)) : resultWord o < 2 ^ (n + 1) := by
  cases o with
  | none => exact Nat.two_pow_pos _
  | some x =>
    have : pointWord x < 2 ^ n := (equivFin n x).isLt
    rw [resultWord, pow_succ]
    omega

/-- Bit `0` of the result word is the success flag. -/
theorem testBit_zero_resultWord {n : ℕ} (o : Option (BitString n)) :
    (resultWord o).testBit 0 = o.isSome := by
  cases o with
  | none => simp [resultWord]
  | some x => simp [resultWord, Nat.testBit_zero]

/-- The bits above the flag are the packed point. -/
theorem resultWord_shiftRight_one {n : ℕ} (x : BitString n) :
    resultWord (some x) >>> 1 = pointWord x := by
  rw [resultWord, Nat.shiftRight_eq_div_pow]
  omega

/-! ### Registers -/

namespace SReg

/-- The base address of the evaluator window. -/
private abbrev evalBase : Fin 48 := 38
/-- Whether a disagreement was found. -/
private abbrev found : Fin 48 := 41
/-- The result word. -/
abbrev result : Fin 48 := 42
/-- The value of the evaluator at the candidate. -/
private abbrev evalOut : Fin 48 := 45

end SReg

/-- The bank of the search in the register file of the refuter: the first `48` registers. -/
@[expose] def searchBank (r : ℕ) : Fin 48 → Fin (49 + r) := Fin.castLE (by omega)

/-- The register holding the unpacked dimension `d` across `runCode` and `familyCode`. -/
private abbrev savedDim (r : ℕ) : Fin (49 + r) := ⟨48, by omega⟩

/-- The bank of the evaluator in the register file of the refuter: the last `r` registers. -/
private def evalBank (r : ℕ) : Fin r → Fin (49 + r) := Fin.natAdd 49

private theorem searchBank_injective (r : ℕ) : Function.Injective (searchBank r) :=
  Fin.castLE_injective _

private theorem searchBank_ne_savedDim {r : ℕ} (j : Fin 48) : searchBank r j ≠ savedDim r := by
  intro h
  have := congrArg Fin.val h
  simp only [searchBank, Fin.val_castLE] at this
  omega

private theorem searchBank_ne_evalBank {r : ℕ} (j : Fin 48) (k : Fin r) :
    searchBank r j ≠ evalBank r k := by
  intro h
  have := congrArg Fin.val h
  simp only [searchBank, evalBank, Fin.val_castLE, Fin.val_natAdd] at this
  omega

private theorem savedDim_ne_evalBank {r : ℕ} (k : Fin r) : savedDim r ≠ evalBank r k := by
  intro h
  have := congrArg Fin.val h
  simp only [evalBank, Fin.val_natAdd] at this
  omega

private abbrev q0 : Fin 48 := 0
private abbrev q1 : Fin 48 := 1
private abbrev q2 : Fin 48 := 2
private abbrev q3 : Fin 48 := 3

/-! ### The uniform programs -/

/-- Unpack `d` from cell `4 + 3 * C.size` into `savedDim r`, zero cell `4 + 3 * C.size`, restore
cell `0` to `(encode C).length = 3 + 3 * C.size`, and zero scratch registers `0..2`. -/
private def unpackDimCode (r : ℕ) : Code .standard (49 + r) :=
  let u0 := searchBank r 0
  let u1 := searchBank r 1
  let u2 := searchBank r 2
  .seq (.op (.load u1 u0)) <|
  .seq (.op (.load (savedDim r) u1)) <|
  .seq (.op (.store u1 u0)) <|
  .seq (.op (.const u2 1)) <|
  .seq (.op (.bin .sub u1 u1 u2)) <|
  .seq (.op (.store u0 u1)) <|
  .seq (.op (.const u1 0)) <|
  .op (.const u2 0)

open SReg in
/-- The base of the evaluator window (`runEnd C`), the index `0`, the empty result, and `q1 = 1`
for computing `limit = 1 <<< dim`. -/
private def searchSetupBase : Code .standard 48 := ram[
  q0 ← numE + argN; q1 ← #1; q0 ← q0 + q1; q1 ← #11;
  if q0 < q1 then [ q0 ← q1 ] else [ q0 ← q0 ];
  q2 ← argN + argN; q2 ← q2 + q2; q2 ← q2 + argN; q1 ← #5; q2 ← q2 + q1; q2 ← base + q2;
  q2 ← q2 + numE; q2 ← q2 + numIn; evalBase ← q2 + q0;
  index ← #0; found ← #0; result ← #0; q1 ← #1 ]

/-- Load `SReg.dim` from `savedDim r` and compute `SReg.limit := 1 <<< SReg.dim = 2 ^ d`. -/
private def searchSetupDim (r : ℕ) : Code .standard (49 + r) :=
  .seq (.op (.copy (searchBank r SReg.dim) (savedDim r)))
    (.op (.bin .shiftLeft (searchBank r SReg.limit) (searchBank r q1) (searchBank r SReg.dim)))

/-- The family, then the uniform setup of the search loop. -/
private def searchInit (r : ℕ) : Code .standard (49 + r) :=
  .seq ((Code.seq familyCode searchSetupBase).rename (searchBank r)) (searchSetupDim r)

open SReg in
/-- The comparison of the two values, and the latch: the first disagreement sets the result word
`2 * point + 1` and the flag; later ones change nothing. Then the next index. -/
private def latchCode : Code .standard 48 := ram[
  q0 ← value ^^^ evalOut; q1 ← #1; q2 ← q1 - found; q0 ← q0 &&& q2; q3 ← point + point;
  q3 ← q3 + q1; q3 ← q0 * q3; result ← result + q3; found ← found ||| q0; index ← index + q1 ]

/-- The three loads of an evaluator call: input length `n`, point word, and window base. -/
private def loadCode {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r) :
    Code .standard (49 + r) :=
  .seq (.op (.copy (evalBank r ev.len) (searchBank r SReg.numIn))) <|
  .seq (.op (.copy (evalBank r ev.inp) (searchBank r SReg.point)))
    (.op (.copy (evalBank r ev.base) (searchBank r SReg.evalBase)))

/-- The uniform code of one candidate, then the three loads of the call. -/
private def prepCode {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r) :
    Code .standard (49 + r) :=
  .seq (candidateCode.rename (searchBank r)) (loadCode ev)

/-- The copy of the value of the evaluator, then the latch. -/
private def contCode {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r) :
    Code .standard (49 + r) :=
  .seq (.op (.copy (searchBank r SReg.evalOut) (evalBank r ev.out)))
    (latchCode.rename (searchBank r))

/-- **The uniform search as code**, for the evaluator `ev`: the family of the terminal state and
the setup of the loop, then, for each of the `2 ^ d` indices, `candidateCode`, the three loads of
the call, the evaluator in its own bank, the copy of its value and the latch. -/
private def searchCode {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r) :
    Code .standard (49 + r) :=
  .seq (searchInit r)
    (.loop (.lt (searchBank r SReg.index) (searchBank r SReg.limit))
      (.seq (prepCode ev) (.seq (ev.code.rename (evalBank r)) (contCode ev))))

/-- **The uniform refuter as code**, one explicit program for the evaluator `ev`, independent of
`n`, `d`, and `C`: unpack `d`, run `runCode` in the first `32` registers, then run the search. -/
def refuterCode {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r) :
    Code .standard (49 + r) :=
  .seq (unpackDimCode r)
    (.seq (runCode.rename (searchBank r ∘ stepBank)) (searchCode ev))

/-- **Admitted widths** of the refuter for `(d, C)`: the widths of the run (`FitsWidth`:
`w ≥ n + C.size + 2` and `w ≥ 7`), more than `d` bits (the shift `1 <<< d = 2 ^ d` and the index
of a candidate), and the address of the end of the evaluator window `runEnd C + ev.space n`. -/
@[expose] def RefuterFits {n r : ℕ} {f : ∀ n, BooleanFunction n} (d : ℕ) (ev : FramedEvaluator f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w : ℕ) : Prop :=
  FitsWidth C w ∧ d < w ∧ Fits w (runEnd C + ev.space n)

/-- **The instructions charged once**, in the library's Word-RAM cost model: the `8`-instruction
prelude unpacking `d`, reading the circuit and the run of the refuter (`runTime`), the family of
the terminal state (`familyTime`), the `22` instructions of `searchSetup` (base of the evaluator
window, index, `dim`, `limit = 1 <<< dim`, and empty result) and the `2` of the last loop test. -/
@[expose] def refuterOverhead {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  runTime C + familyTime (nameBound C) (eqnBound C) + 32

/-- **The instructions charged per candidate besides the evaluator call**: the point word
(`pointTime`), the value of the circuit at the point (`circuitEvalTime`), and `16` more: the three
loads of the call (`3`), the copy of the value with the comparison, the latch and the next index
(`11`), and the loop test (`2`). -/
@[expose] def perCandidate {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  pointTime (nameBound C) n + circuitEvalTime C.size + 16

/-- **The instruction bound of `refuterCode ev`**, in the library's Word-RAM cost model: the
overhead, plus the number `2 ^ d` of evaluator calls times the cost of one call and its setup. -/
@[expose] def refuterTime {n r : ℕ} {f : ∀ n, BooleanFunction n} (d : ℕ) (ev : FramedEvaluator f r)
    (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  refuterOverhead C + 2 ^ d * (ev.cost n + perCandidate C)

/-! ### The prelude, setup, and latch -/

/-- Unpacking `d` from `Data.init (encodeInput d C)` leaves `d` in `savedDim r`, zeroes every
register in `searchBank r`, and turns memory into `(Data.init (encode C)).mem`. -/
private theorem exec_unpackDimCode (r : ℕ) {n : ℕ} (d : ℕ)
    (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : FitsWidth C w) :
    ∃ y, ExecWithin w (unpackDimCode r) (.init (encodeInput d C)) y 8 ∧
      y.mem = (Data.init (encode C) : Data (49 + r)).mem ∧
      y.regs (savedDim r) = d ∧
      ∀ j : Fin 48, y.regs (searchBank r j) = 0 := by
  have hwe := fits_workEnd C hw
  have h1 : Fits w 1 := fits_one (by have := hw.2; omega)
  have hlen : (encode C).length = 3 + 3 * C.size := length_encode C
  have hlenI : (encodeInput d C).length = 4 + 3 * C.size := length_encodeInput d C
  have hfit3 : Fits w (3 + 3 * C.size) := hwe.of_le (by
    simp only [workEnd, layout, Layout.top, nameBound, eqnBound]; omega)
  let x₀ : Data (49 + r) := .init (encodeInput d C)
  have hm0 : x₀.mem 0 = 4 + 3 * C.size := by simp [x₀, hlenI]
  have hmd : x₀.mem (4 + 3 * C.size) = d := by
    rw [show 4 + 3 * C.size = (3 + 3 * C.size) + 1 by omega]
    simp [x₀, encodeInput, ← hlen]
  have hne : ∀ (a b : Fin (49 + r)), a.val ≠ b.val → a ≠ b :=
    fun _ _ h he => h (congrArg Fin.val he)
  let u0 := searchBank r 0
  let u1 := searchBank r 1
  let u2 := searchBank r 2
  let x₁ := x₀.set u1 (4 + 3 * C.size)
  let x₂ := x₁.set (savedDim r) d
  let x₃ := x₂.write (4 + 3 * C.size) 0
  let x₄ := x₃.set u2 1
  let x₅ := x₄.set u1 (3 + 3 * C.size)
  let x₆ := x₅.write 0 (3 + 3 * C.size)
  let x₇ := x₆.set u1 0
  let x₈ := x₇.set u2 0
  have e₁ : ExecWithin (B := .standard) w (.op (.load u1 u0)) x₀ x₁ 1 := by
    have hr : x₀.regs u0 = 0 := rfl
    simpa [x₁, hr, hm0] using (Exec.load (B := .standard) (d := u1) (a := u0) (x := x₀)).within
  have e₂ : ExecWithin (B := .standard) w (.op (.load (savedDim r) u1)) x₁ x₂ 1 := by
    have hr : x₁.regs u1 = 4 + 3 * C.size := by simp [x₁]
    simpa [x₂, hr, x₁, hmd] using
      (Exec.load (B := .standard) (d := savedDim r) (a := u1) (x := x₁)).within
  have e₃ : ExecWithin (B := .standard) w (.op (.store u1 u0)) x₂ x₃ 1 := by
    have ha : x₂.regs u1 = 4 + 3 * C.size := by
      simp only [x₂, x₁, Data.set_regs]
      rw [Function.update_of_ne (hne _ _ (by simp [u1, searchBank])), Function.update_self]
    have hv : x₂.regs u0 = 0 := by
      simp only [x₂, x₁, Data.set_regs]
      rw [Function.update_of_ne (hne _ _ (by simp [u0, searchBank])),
        Function.update_of_ne (hne _ _ (by simp [u0, u1, searchBank]))]
      rfl
    simpa [x₃, ha, hv] using (Exec.store (B := .standard) (a := u1) (s := u0) (x := x₂)).within
  have e₄ : ExecWithin (B := .standard) w (.op (.const u2 1)) x₃ x₄ 1 := (Exec.const h1).within
  have e₅ : ExecWithin (B := .standard) w (.op (.bin .sub u1 u1 u2)) x₄ x₅ 1 := by
    have hsub : x₄.regs u1 - x₄.regs u2 = 3 + 3 * C.size := by
      simp only [x₄, x₃, x₂, x₁, Data.set_regs, Data.write_regs, Function.update_self]
      rw [Function.update_of_ne (hne _ _ (by simp [u1, u2, searchBank])),
        Function.update_of_ne (hne _ _ (by simp [u1, searchBank])), Function.update_self]
      omega
    simpa [x₅, hsub] using (Exec.bin (f := .sub) (d := u1) (i := u1) (j := u2)
      (x := x₄) (by rw [BinOp.eval, hsub]; exact hfit3)).within
  have e₆ : ExecWithin (B := .standard) w (.op (.store u0 u1)) x₅ x₆ 1 := by
    have ha : x₅.regs u0 = 0 := by
      simp only [x₅, x₄, x₃, x₂, x₁, Data.set_regs, Data.write_regs]
      rw [Function.update_of_ne (hne _ _ (by simp [u0, u1, searchBank])),
        Function.update_of_ne (hne _ _ (by simp [u0, u2, searchBank])),
        Function.update_of_ne (hne _ _ (by simp [u0, searchBank])),
        Function.update_of_ne (hne _ _ (by simp [u0, u1, searchBank]))]
      rfl
    have hv : x₅.regs u1 = 3 + 3 * C.size := by simp [x₅]
    simpa [x₆, ha, hv] using (Exec.store (B := .standard) (a := u0) (s := u1) (x := x₅)).within
  have e₇ : ExecWithin (B := .standard) w (.op (.const u1 0)) x₆ x₇ 1 :=
    (Exec.const (fits_zero w)).within
  have e₈ : ExecWithin (B := .standard) w (.op (.const u2 0)) x₇ x₈ 1 :=
    (Exec.const (fits_zero w)).within
  refine ⟨x₈, e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))), ?_, ?_, fun j => ?_⟩
  · funext a
    simp only [x₈, x₇, x₆, x₅, x₄, x₃, x₂, x₁, Data.set_mem, Data.write_mem]
    rcases a with _ | a
    · simp [hlen]
    · rw [Function.update_of_ne (Nat.succ_ne_zero a)]
      by_cases ha : a = 3 + 3 * C.size
      · subst ha
        rw [show (3 + 3 * C.size).succ = 4 + 3 * C.size by omega, Function.update_self,
          Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      · rw [Function.update_of_ne (by omega)]
        simp only [x₀, Data.init_mem_succ, encodeInput, List.getD_eq_getElem?_getD]
        by_cases hlt : a < 3 + 3 * C.size
        · rw [List.getElem?_append_left (by omega)]
        · rw [List.getElem?_eq_none
              (by rw [List.length_append, List.length_singleton, hlen]; omega),
            List.getElem?_eq_none (by omega)]
  · simp only [x₈, x₇, x₆, x₅, x₄, x₃, x₂, Data.set_regs, Data.write_regs]
    rw [Function.update_of_ne (hne _ _ (by simp [u2, searchBank])),
      Function.update_of_ne (hne _ _ (by simp [u1, searchBank])),
      Function.update_of_ne (hne _ _ (by simp [u1, searchBank])),
      Function.update_of_ne (hne _ _ (by simp [u2, searchBank])), Function.update_self]
  · simp only [x₈, x₇, x₆, x₅, x₄, x₃, x₂, x₁, Data.set_regs, Data.write_regs]
    by_cases h2 : j = 2
    · subst h2; simp [u2]
    · rw [Function.update_of_ne (fun h => h2 (searchBank_injective r h))]
      by_cases h1 : j = 1
      · subst h1; simp [u1]
      · rw [Function.update_of_ne (fun h => h1 (searchBank_injective r h)),
          Function.update_of_ne (fun h => h1 (searchBank_injective r h)),
          Function.update_of_ne (fun h => h2 (searchBank_injective r h)),
          Function.update_of_ne (searchBank_ne_savedDim j),
          Function.update_of_ne (fun h => h1 (searchBank_injective r h))]
        rfl

/-- The family of the terminal state, then the uniform setup of the search loop. -/
private theorem exec_searchInit (r : ℕ) {n : ℕ} (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1)
    {w : ℕ} (hw : FitsWidth C w) (hdw : d < w) (x : Data (49 + r)) {P : PackedState}
    {S : Boolean.AffineDisperser4n.State n}
    (hI : Stored (layout C) P x.mem) (hR : Rep (nameBound C) (eqnBound C) P S)
    (hS : S.Valid fun x => C.eval fullInterpretation x 0) (hterm : chooseStep? S = none)
    (hb : x.regs (searchBank r SReg.base) = (layout C).base)
    (hN : x.regs (searchBank r SReg.argN) = nameBound C)
    (hE : x.regs (searchBank r SReg.numE) = eqnBound C)
    (hn : x.regs (searchBank r SReg.numIn) = n)
    (hdim : x.regs (savedDim r) = d) :
    ∃ y, ExecWithin w (searchInit r) x y (familyTime (nameBound C) (eqnBound C) + 22) ∧
      Stored (layout C) P y.mem ∧ (∀ a < (layout C).base, y.mem a = x.mem a) ∧
      (⟨y.regs (searchBank r SReg.free), y.regs (searchBank r SReg.fixed),
        y.regs (searchBank r SReg.pin₁), y.regs (searchBank r SReg.row₁),
        y.regs (searchBank r SReg.pin₂), y.regs (searchBank r SReg.row₂)⟩ : FamilyWords) =
          pFamilyWords (nameBound C) (eqnBound C) P ∧
      y.regs (searchBank r SReg.free) < 2 ^ nameBound C ∧
      y.regs (searchBank r SReg.fixed) < 2 ^ nameBound C ∧
      y.regs (searchBank r SReg.pin₁) < 2 ^ nameBound C ∧
      y.regs (searchBank r SReg.pin₂) < 2 ^ nameBound C ∧
      y.regs (searchBank r SReg.base) = (layout C).base ∧
      y.regs (searchBank r SReg.argN) = nameBound C ∧
      y.regs (searchBank r SReg.numE) = eqnBound C ∧
      y.regs (searchBank r SReg.numIn) = n ∧
      y.regs (searchBank r SReg.evalBase) = runEnd C ∧
      y.regs (searchBank r SReg.index) = 0 ∧
      y.regs (searchBank r SReg.dim) = d ∧
      y.regs (searchBank r SReg.limit) = 2 ^ d ∧
      y.regs (searchBank r SReg.found) = 0 ∧
      y.regs (searchBank r SReg.result) = 0 := by
  have hinj := searchBank_injective r
  have hfe := fits_runEnd C hw
  have hre : runEnd C = (layout C).base + 5 + 5 * nameBound C + eqnBound C + n +
      max (eqnBound C + nameBound C + 1) 11 := rfl
  rw [hre] at hfe
  obtain ⟨y₁, e₁, I₁, m₁, W₁, lf, lx, lp₁, lp₂, b₁, N₁, E₁, n₁⟩ :=
    exec_familyCode (w := w) (x.comap (searchBank r)) hb hN hE hn hw.1 (by fits) hI hR hS hterm
  obtain ⟨y₂', e₂', m₂', B₂', i₂', f₂', R₂', q1₂'⟩ : ∃ y, ExecWithin w searchSetupBase y₁ y 20 ∧
      y.mem = y₁.mem ∧ y.regs SReg.evalBase = runEnd C ∧ y.regs SReg.index = 0 ∧
      y.regs SReg.found = 0 ∧ y.regs SReg.result = 0 ∧ y.regs q1 = 1 := by
    wram_exec * [searchSetupBase, b₁, N₁, E₁, n₁]
    all_goals exact ⟨rfl, by wram_simp; rw [hre]; omega, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  have hbase : ∃ y, ExecWithin w (Code.seq familyCode searchSetupBase) (x.comap (searchBank r)) y
        (familyTime (nameBound C) (eqnBound C) + 20) ∧
      Stored (layout C) P y.mem ∧ (∀ a < (layout C).base, y.mem a = x.mem a) ∧
      (⟨y.regs SReg.free, y.regs SReg.fixed, y.regs SReg.pin₁, y.regs SReg.row₁,
        y.regs SReg.pin₂, y.regs SReg.row₂⟩ : FamilyWords) =
          pFamilyWords (nameBound C) (eqnBound C) P ∧
      y.regs SReg.free < 2 ^ nameBound C ∧ y.regs SReg.fixed < 2 ^ nameBound C ∧
      y.regs SReg.pin₁ < 2 ^ nameBound C ∧ y.regs SReg.pin₂ < 2 ^ nameBound C ∧
      y.regs SReg.base = (layout C).base ∧ y.regs SReg.argN = nameBound C ∧
      y.regs SReg.numE = eqnBound C ∧ y.regs SReg.numIn = n ∧
      y.regs SReg.evalBase = runEnd C ∧ y.regs SReg.index = 0 ∧
      y.regs SReg.found = 0 ∧ y.regs SReg.result = 0 ∧ y.regs q1 = 1 :=
    ⟨y₂', e₁.seq e₂', m₂' ▸ I₁, fun a ha => by rw [m₂']; exact m₁ a (.inl (by omega)),
      by rw [← W₁]; congr 1 <;> regs_frame, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      B₂', i₂', f₂', R₂', q1₂'⟩
  obtain ⟨y₂, e₂, ⟨I₂, m₂, W₂, lf₂, lx₂, lp₁₂, lp₂₂, b₂, N₂, E₂, n₂, B₂, i₂, f₂, R₂, q1₂⟩, hfr₂⟩ :=
    ExecWithin.rename_post hinj hbase
  have hdim₂ : y₂.regs (savedDim r) = d :=
    (hfr₂ (savedDim r) fun j => searchBank_ne_savedDim j).trans hdim
  have hpowFit : Fits w (2 ^ d) := Nat.pow_lt_pow_right (by decide) hdw
  let y₃ := y₂.set (searchBank r SReg.dim) d
  have e₃a : ExecWithin (B := .standard) w
      (.op (.copy (searchBank r SReg.dim) (savedDim r))) y₂ y₃ 1 := by
    simpa [y₃, hdim₂] using
      (Exec.copy (B := .standard) (d := searchBank r SReg.dim) (s := savedDim r) (x := y₂)).within
  let y₄ := y₃.set (searchBank r SReg.limit) (2 ^ d)
  have e₃b : ExecWithin (B := .standard) w
      (.op (.bin .shiftLeft (searchBank r SReg.limit) (searchBank r q1) (searchBank r SReg.dim)))
      y₃ y₄ 1 := by
    have hq : y₃.regs (searchBank r q1) = 1 := by
      simp only [y₃, Data.set_regs]
      rw [Function.update_of_ne (hinj.ne (by decide))]
      exact q1₂
    have hd : y₃.regs (searchBank r SReg.dim) = d := by simp [y₃]
    have hshl : y₃.regs (searchBank r q1) <<< y₃.regs (searchBank r SReg.dim) = 2 ^ d := by
      rw [hq, hd, Nat.one_shiftLeft]
    simpa [y₄, hshl] using (Exec.bin (f := .shiftLeft) (d := searchBank r SReg.limit)
      (i := searchBank r q1) (j := searchBank r SReg.dim) (x := y₃)
      (by rw [BinOp.eval, hshl]; exact hpowFit)).within
  have keep4 : ∀ j : Fin 48, j ≠ SReg.dim → j ≠ SReg.limit →
      y₄.regs (searchBank r j) = y₂.regs (searchBank r j) := fun j hd hl => by
    simp only [y₄, y₃, Data.set_regs]
    rw [Function.update_of_ne (hinj.ne hl), Function.update_of_ne (hinj.ne hd)]
  refine ⟨y₄, (e₂.seq (e₃a.seq e₃b)).mono (by omega), I₂, m₂, ?_,
    (keep4 SReg.free (by decide) (by decide)).symm ▸ lf₂,
    (keep4 SReg.fixed (by decide) (by decide)).symm ▸ lx₂,
    (keep4 SReg.pin₁ (by decide) (by decide)).symm ▸ lp₁₂,
    (keep4 SReg.pin₂ (by decide) (by decide)).symm ▸ lp₂₂,
    (keep4 _ (by decide) (by decide)).trans b₂,
    (keep4 _ (by decide) (by decide)).trans N₂,
    (keep4 _ (by decide) (by decide)).trans E₂,
    (keep4 _ (by decide) (by decide)).trans n₂,
    (keep4 _ (by decide) (by decide)).trans B₂,
    (keep4 _ (by decide) (by decide)).trans i₂,
    by simp only [y₄, y₃, Data.set_regs,
      Function.update_of_ne (hinj.ne (by decide : SReg.dim ≠ SReg.limit)), Function.update_self],
    by simp [y₄],
    (keep4 _ (by decide) (by decide)).trans f₂,
    (keep4 _ (by decide) (by decide)).trans R₂⟩
  rw [← W₂]
  congr 1

/-- The comparison, the latch and the next index. -/
private theorem exec_latchCode {w R pt i : ℕ} {v o fd : Bool} (x : Data 48)
    (hv : x.regs SReg.value = v.toNat) (ho : x.regs SReg.evalOut = o.toNat)
    (hf : x.regs SReg.found = fd.toNat) (hR : x.regs SReg.result = R)
    (hp : x.regs SReg.point = pt) (hi : x.regs SReg.index = i)
    (hfR : Fits w (R + (pt + pt + 1))) (hfi : Fits w (i + 1)) :
    ∃ y, ExecWithin w latchCode x y 10 ∧ y.mem = x.mem ∧
      y.regs SReg.result = R + ((v != o) && !fd).toNat * (2 * pt + 1) ∧
      y.regs SReg.found = (fd || (v != o)).toNat ∧ y.regs SReg.index = i + 1 ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.result → j ≠ SReg.found → j ≠ SReg.index →
        y.regs j = x.regs j := by
  have hc : ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.result → j ≠ SReg.found → j ≠ SReg.index →
      latchCode.Preserves j := by decide
  obtain ⟨y, hy, hm, hR', hf', hi'⟩ : ∃ y, ExecWithin w latchCode x y 10 ∧ y.mem = x.mem ∧
      y.regs SReg.result = R + ((v != o) && !fd).toNat * (2 * pt + 1) ∧
      y.regs SReg.found = (fd || (v != o)).toNat ∧ y.regs SReg.index = i + 1 := by
    cases v <;> cases o <;> cases fd <;>
    · simp only [Bool.toNat_true, Bool.toNat_false] at hv ho hf
      wram_exec * [latchCode, hv, ho, hf, hR, hp, hi, Nat.zero_xor, Nat.xor_zero,
        Nat.xor_self, Nat.zero_and, Nat.and_zero, Nat.and_self, Nat.zero_or, Nat.or_zero,
        Nat.or_self, Nat.zero_mul, Nat.one_mul, Nat.add_zero]
      exact ⟨rfl, by
        wram_simp
        first
          | (change _ = R + 1 * (2 * pt + 1); omega)
          | (change _ = R + 0 * (2 * pt + 1); omega), by wram_simp; rfl, by wram_simp⟩
  exact ⟨y, hy, hm, hR', hf', hi', fun j h₁ h₂ h₃ h₄ => hy.regs_eq (hc j h₁ h₂ h₃ h₄)⟩

/-- The three loads of a call. -/
private theorem exec_loadCode {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r)
    {w : ℕ} (x : Data (49 + r)) :
    ∃ y, ExecWithin w (loadCode ev) x y 3 ∧ y.mem = x.mem ∧
      y.regs (evalBank r ev.len) = x.regs (searchBank r SReg.numIn) ∧
      y.regs (evalBank r ev.inp) = x.regs (searchBank r SReg.point) ∧
      y.regs (evalBank r ev.base) = x.regs (searchBank r SReg.evalBase) ∧
      ∀ j : Fin 48, y.regs (searchBank r j) = x.regs (searchBank r j) := by
  have hsb := searchBank_ne_evalBank (r := r)
  have hli : evalBank r ev.len ≠ evalBank r ev.inp := fun h =>
    ev.len_ne_inp (Fin.natAdd_injective r 49 h)
  have hlb : evalBank r ev.len ≠ evalBank r ev.base := fun h =>
    ev.len_ne_base (Fin.natAdd_injective r 49 h)
  have hib : evalBank r ev.inp ≠ evalBank r ev.base := fun h =>
    ev.inp_ne_base (Fin.natAdd_injective r 49 h)
  refine ⟨_, ExecWithin.copy.seq (ExecWithin.copy.seq ExecWithin.copy), rfl, ?_, ?_, ?_,
    fun j => ?_⟩ <;>
    simp only [Data.set_regs, Function.update_apply, hli, hlb, hib, hsb, ↓reduceIte]

/-- The copy of the value of the evaluator, then the latch. -/
private theorem exec_contCode {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r)
    {n w R pt i : ℕ} {v o fd : Bool}
    (t : Data (49 + r)) (hv : t.regs (searchBank r SReg.value) = v.toNat)
    (ho : t.regs (evalBank r ev.out) = o.toNat)
    (hf : t.regs (searchBank r SReg.found) = fd.toNat)
    (hR : t.regs (searchBank r SReg.result) = R) (hp : t.regs (searchBank r SReg.point) = pt)
    (hi : t.regs (searchBank r SReg.index) = i) (hRn : R < 2 ^ (n + 1)) (hpn : pt < 2 ^ n)
    (hw : n + 2 ≤ w) (hfi : Fits w (i + 1)) :
    ∃ z, ExecWithin w (contCode ev) t z 11 ∧ z.mem = t.mem ∧
      z.regs (searchBank r SReg.result) = R + ((v != o) && !fd).toNat * (2 * pt + 1) ∧
      z.regs (searchBank r SReg.found) = (fd || (v != o)).toNat ∧
      z.regs (searchBank r SReg.index) = i + 1 ∧
      ∀ j : Fin 48, SReg.Kept j → (j.val ≤ 40 ∨ j = SReg.dim) → j ≠ SReg.index →
        z.regs (searchBank r j) = t.regs (searchBank r j) := by
  have hinj := searchBank_injective r
  have hfR : Fits w (R + (pt + pt + 1)) := by
    have h₁ : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have h₂ : 2 ^ (n + 2) = 2 ^ n * 4 := by rw [pow_add]; rfl
    have h₃ : (2 : ℕ) ^ (n + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    change _ < 2 ^ w
    omega
  let z₁ := t.set (searchBank r SReg.evalOut) (t.regs (evalBank r ev.out))
  have hz₁ : ∀ j : Fin 48, j ≠ SReg.evalOut →
      z₁.regs (searchBank r j) = t.regs (searchBank r j) := fun j hj => by
    wram_simp [z₁, hinj.ne hj]
  obtain ⟨z, g, ⟨m, R', f', i', k⟩, -⟩ := ExecWithin.rename_post hinj
    (exec_latchCode (w := w) (o := o) (z₁.comap (searchBank r)) ((hz₁ _ (by decide)).trans hv)
      (by simp [z₁, Data.comap, ho])
      ((hz₁ _ (by decide)).trans hf) ((hz₁ _ (by decide)).trans hR)
      ((hz₁ _ (by decide)).trans hp) ((hz₁ _ (by decide)).trans hi) hfR hfi)
  refine ⟨z, ExecWithin.copy.seq g, m, R', f', i', fun j h₁ h₂ h₃ => ?_⟩
  rcases h₂ with h₂ | rfl
  · have ne : ∀ k : Fin 48, 40 < k.val → j ≠ k := fun k hk h => by subst h; omega
    exact (k j h₁ (ne _ (by decide)) (ne _ (by decide)) h₃).trans (hz₁ j (ne _ (by decide)))
  · exact (k SReg.dim h₁ (by decide) (by decide) h₃).trans (hz₁ SReg.dim (by decide))

/-! ### The search -/

private theorem find?_take_succ {α : Type*} (p : α → Bool) (l : List α) {i : ℕ}
    (hi : i < l.length) :
    (l.take (i + 1)).find? p = ((l.take i).find? p).or (if p l[i] then some l[i] else none) := by
  rw [List.take_add_one, List.find?_append, List.getElem?_eq_getElem hi]
  cases (l.take i).find? p <;> by_cases h : p l[i] = true <;> simp [h]

/-- **The uniform search on the Word-RAM.** From data whose memory holds the image of a packed
state that represents a valid terminal state `S` of the refuter on `C`, with the input `encode C`
below it, the four registers of the image set, and `d` in `savedDim r`, at every admitted width
`searchCode ev` leaves in `searchBank r SReg.result` the result word of
`findCounterexample C (f n) d S`. -/
private theorem exec_searchCode {n r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r)
    (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : RefuterFits d ev C w)
    (x : Data (49 + r)) {P : PackedState} {S : Boolean.AffineDisperser4n.State n}
    (hI : Stored (layout C) P x.mem) (hR : Rep (nameBound C) (eqnBound C) P S)
    (hS : S.Valid fun x => C.eval fullInterpretation x 0) (hterm : chooseStep? S = none)
    (hb : x.regs (searchBank r SReg.base) = (layout C).base)
    (hN : x.regs (searchBank r SReg.argN) = nameBound C)
    (hE : x.regs (searchBank r SReg.numE) = eqnBound C)
    (hn : x.regs (searchBank r SReg.numIn) = n)
    (hdim : x.regs (savedDim r) = d)
    (hin : ∀ a < (layout C).base, x.mem a = (Data.init (encode C) : Data 48).mem a) :
    ∃ y, ExecWithin w (searchCode ev) x y
        (familyTime (nameBound C) (eqnBound C) + 24 + 2 ^ d * (ev.cost n + perCandidate C)) ∧
      y.regs (searchBank r SReg.result) = resultWord (findCounterexample C (f n) d S) := by
  obtain ⟨hwC, hdw, hspace⟩ := hw
  have hinj := searchBank_injective r
  have hP := hR.codeOK hS
  -- the family and the setup
  obtain ⟨y₂, e₂, I₂, m₂, W₂, lf, lx, lp₁, lp₂, b₂, N₂, E₂, n₂, B₂, i₂, d₂, L₂, f₂, R₂⟩ :=
    exec_searchInit r d C hwC hdw x hI hR hS hterm hb hN hE hn hdim
  -- the candidates
  let cands := candidates d S
  let p : BitString n → Bool := fun x => C.eval fullInterpretation x 0 != f n x
  have hcand := hR.candidates_eq hS hterm d
  have hlen : cands.length = 2 ^ d := by simpa using congrArg List.length hcand
  have hpoint : ∀ i (hi : i < 2 ^ d), pCandidateWord (nameBound C) P
      ((pFamilyWords (nameBound C) (eqnBound C) P).assign (nameBound C) d i) =
        pointWord (cands[i]'(hlen ▸ hi)) := fun i hi => by
    have h := List.getElem_of_eq hcand (i := i) (by rw [List.length_map]; exact hlen ▸ hi)
    simp only [List.getElem_map, List.getElem_range] at h
    exact h.symm
  -- the loop
  let Inv (i : ℕ) (y : Data (49 + r)) : Prop :=
    Stored (layout C) P y.mem ∧ (∀ a < (layout C).base, y.mem a = x.mem a) ∧
      (∀ j : Fin 48, SReg.Kept j ∧ (j.val ≤ 40 ∨ j = SReg.dim) ∧ j ≠ SReg.index →
        y.regs (searchBank r j) = y₂.regs (searchBank r j)) ∧
      y.regs (searchBank r SReg.found) = ((cands.take i).find? p).isSome.toNat ∧
      y.regs (searchBank r SReg.result) = resultWord ((cands.take i).find? p)
  obtain ⟨y₃, e₃, ⟨-, -, -, -, R₃⟩, -⟩ := ev.exec_loop (n := n) (g := evalBank r)
    (Fin.natAdd_injective r 49) (w := w) (N := 2 ^ d)
    (tPrep := pointTime (nameBound C) n + circuitEvalTime C.size + 3) (tCont := 11)
    (by have := hwC.1; simp only [nameBound] at this; omega) Inv
    (fun y hy => (hy.2.2.1 SReg.limit (by decide)).trans L₂)
    (fun y hy hlt => by
      obtain ⟨Iy, iny, ky, fy, Ry⟩ := hy
      generalize hi : y.regs (searchBank r SReg.index) = i at hlt fy Ry ⊢
      have hil : i < cands.length := hlen ▸ hlt
      -- the candidate, then the three loads
      obtain ⟨a₁, g₁, ⟨ma, pa, va, ka⟩, -⟩ := ExecWithin.rename_post hinj
        (exec_candidateCode d C (y.comap (searchBank r)) cands[i] hwC hdw hlt
          ((ky _ (by decide)).trans b₂) ((ky _ (by decide)).trans N₂)
          ((ky _ (by decide)).trans E₂) ((ky _ (by decide)).trans n₂)
          ((ky _ (by decide)).trans (congrArg FamilyWords.free W₂))
          ((ky _ (by decide)).trans (congrArg FamilyWords.fixed W₂))
          ((ky _ (by decide)).trans (congrArg FamilyWords.pin₁ W₂))
          ((ky _ (by decide)).trans (congrArg FamilyWords.row₁ W₂))
          ((ky _ (by decide)).trans (congrArg FamilyWords.pin₂ W₂))
          ((ky _ (by decide)).trans (congrArg FamilyWords.row₂ W₂)) hi
          ((ky _ (by decide)).trans d₂) ((ky _ (by decide)).trans L₂)
          (congrArg FamilyWords.free W₂ ▸ lf) (congrArg FamilyWords.fixed W₂ ▸ lx)
          (congrArg FamilyWords.pin₁ W₂ ▸ lp₁) (congrArg FamilyWords.pin₂ W₂ ▸ lp₂) Iy hP
          (fun a ha => (iny a ha).trans (hin a ha)) (hpoint i hlt))
      obtain ⟨a₃, g₃, m₃, len₃, inp₃, base₃, s₃⟩ := exec_loadCode ev (w := w) a₁
      have hb₃ : a₃.regs (evalBank r ev.base) = runEnd C := base₃.trans
        ((ka _ (by decide) (by decide) (by decide)).trans ((ky _ (by decide)).trans B₂))
      have hlen₃ : a₃.regs (evalBank r ev.len) = n := len₃.trans
        ((ka _ (by decide) (by decide) (by decide)).trans ((ky _ (by decide)).trans n₂))
      refine ⟨a₃, cands[i], g₁.seq g₃, hb₃ ▸ hspace, hlen₃, inp₃.trans pa, fun t ht => ?_⟩
      -- after the call: the copy of the value, then the latch
      have hts : ∀ j : Fin 48, t.regs (searchBank r j) = a₁.regs (searchBank r j) := fun j =>
        (ht.regs_eq _ fun k h => searchBank_ne_evalBank j k h.symm).trans (s₃ j)
      have hmt : ∀ c < runEnd C, t.mem c = y.mem c := fun c hc =>
        ((Modifies.block_iff.1 ht.mem_eq c (.inl (by
          change c < a₃.regs (evalBank r ev.base)
          rw [hb₃]
          exact hc))).trans (congrFun m₃ c)).trans (congrFun ma c)
      obtain ⟨z, gz, mz, Rz, fz, iz, kz⟩ := exec_contCode ev (n := n) (w := w) t ((hts _).trans va)
        ht.result ((hts _).trans ((ka _ (by decide) (by decide) (by decide)).trans fy))
        ((hts _).trans ((ka _ (by decide) (by decide) (by decide)).trans Ry)) ((hts _).trans pa)
        ((hts _).trans ((ka _ (by decide) (by decide) (by decide)).trans hi))
        (resultWord_lt _) (equivFin n cands[i]).isLt
        (by have := hwC.1; simp only [nameBound] at this; omega)
        (Nat.lt_of_le_of_lt hlt (Nat.pow_lt_pow_right (by decide) hdw))
      refine ⟨z, gz, ⟨?_, fun a ha => ?_, fun j hj => ?_, ?_, ?_⟩, iz⟩
      · exact Iy.of_eq_below_of_codeOK hP (hR.length_pairs_le hS) fun c hc =>
          (congrFun mz c).trans (hmt c (by simp only [runEnd]; omega))
      · exact (congrFun mz a).trans
          ((hmt a (by simp only [runEnd, Layout.top]; omega)).trans (iny a ha))
      · have hnePV : j ≠ SReg.point ∧ j ≠ SReg.value := by
          rcases hj.2.1 with h40 | rfl
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · subst h
              exact absurd h40 (by decide)
            · subst h
              exact absurd h40 (by decide)
          · decide
        exact (kz j hj.1 hj.2.1 hj.2.2).trans ((hts j).trans
          ((ka j hj.1 hnePV.1 hnePV.2).trans (ky j hj)))
      · rw [fz, find?_take_succ p cands hil]
        cases (cands.take i).find? p <;> by_cases hp : p cands[i] = true <;> simp_all [p]
      · rw [Rz, find?_take_succ p cands hil]
        cases (cands.take i).find? p <;> by_cases hp : p cands[i] = true <;>
          simp_all [p, resultWord])
    (s := y₂) (by rw [show y₂.regs (searchBank r SReg.index) = 0 from i₂]; exact Nat.zero_le _)
    ⟨I₂, m₂, fun _ _ => rfl, by rw [show y₂.regs (searchBank r SReg.index) = 0 from i₂,
      show y₂.regs (searchBank r SReg.found) = 0 from f₂]; rfl,
      by rw [show y₂.regs (searchBank r SReg.index) = 0 from i₂,
        show y₂.regs (searchBank r SReg.result) = 0 from R₂]; rfl⟩
  refine ⟨y₃, (e₂.seq e₃).mono ?_, ?_⟩
  · rw [show y₂.regs (searchBank r SReg.index) = 0 from i₂, Nat.sub_zero]
    have : pointTime (nameBound C) n + circuitEvalTime C.size + 3 + ev.cost n + 11 + 2 =
        ev.cost n + perCandidate C := by
      simp only [perCandidate]
      omega
    rw [this]
    omega
  · rw [R₃, findCounterexample_eq_find?, ← hlen, List.take_length]

/-! ### The uniform refuter -/

/-- **The uniform refuter on the Word-RAM.** At every admitted width, the single fixed program
`refuterCode ev` (independent of `n`, `d`, and `C`) runs from the input `encodeInput d C` in at
most `refuterTime d ev C` instructions, in the library's Word-RAM cost model, and leaves in
`searchBank r SReg.result` the result word of `refuteSearch C (f n) d`: `0` if it finds no point,
and `2 * pointWord x + 1` for the point `x` it returns. No hypothesis on `f` or on the size of `C`
is needed for this. -/
theorem exec_refuterCode {n r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r)
    (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : RefuterFits d ev C w) :
    ∃ y, ExecWithin w (refuterCode ev) (.init (encodeInput d C)) y (refuterTime d ev C) ∧
      y.regs (searchBank r SReg.result) = resultWord (refuteSearch C (f n) d) := by
  have hinj : Function.Injective (searchBank r ∘ stepBank) :=
    (searchBank_injective r).comp stepBank_injective
  obtain ⟨y₀, e₀, hm₀, hdim₀, hregs₀⟩ := exec_unpackDimCode r d C hw.1
  have hcomap : y₀.comap (searchBank r ∘ stepBank) = Data.init (encode C) := by
    refine Data.ext ?_ hm₀
    funext j
    exact hregs₀ (stepBank j)
  obtain ⟨y₁', P, ey₁', hI, hR, hb, hN, hE, hn, hin, -⟩ := exec_runCode C hw.1
  have ey₁'₀ : ExecWithin w runCode (y₀.comap (searchBank r ∘ stepBank)) y₁' (runTime C) := by
    rw [hcomap]
    exact ey₁'
  obtain ⟨y₁, e₁, ⟨hI₁, hR₁, hb₁, hN₁, hE₁, hn₁, hin₁⟩, hfr₁⟩ :=
    ExecWithin.rename_post hinj
      (Q := fun z => Stored (layout C) P z.mem ∧
        Rep (nameBound C) (eqnBound C) P
          (refuterLoop (initialState C) (refuterMeasure (initialState C))) ∧
        z.regs Reg.base = (layout C).base ∧ z.regs Reg.argN = nameBound C ∧
        z.regs Reg.numE = eqnBound C ∧ z.regs Reg.numIn = n ∧
        ∀ a < (layout C).base, z.mem a = (Data.init (encode C) : Data 32).mem a)
      ⟨y₁', ey₁'₀, hI, hR, hb, hN, hE, hn, hin⟩
  have hdim₁ : y₁.regs (savedDim r) = d :=
    (hfr₁ (savedDim r) fun j => searchBank_ne_savedDim (stepBank j)).trans hdim₀
  obtain ⟨hterm, hV, -, -⟩ := refuterLoop_valid (initialState_valid fun x => funext fun i =>
    congrArg (C.eval fullInterpretation x) (Fin.eq_zero i)) (refuterMeasure (initialState C)) le_rfl
  obtain ⟨y₂, e₂, hres⟩ := exec_searchCode ev d C hw y₁ hI₁ hR₁ hV hterm hb₁ hN₁ hE₁ hn₁ hdim₁ hin₁
  exact ⟨y₂, (e₀.seq (e₁.seq e₂)).mono (by simp only [refuterTime, refuterOverhead]; omega), hres⟩

/-- **The uniform refuter as a Word-RAM program with one result word.** For a uniform framed
evaluator `ev` of `f`, `(refuterCode ev).program (searchBank r SReg.result)` computes, across all
`n`, `d`, and `C` on input `encodeInput d C` at every admitted width, the result word of
`refuteSearch C (f n) d` within `refuterTime d ev C + 1` instructions (the `+ 1` is the final
halt). -/
theorem computesInTime_refuter {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r) :
    ((refuterCode ev).program (searchBank r SReg.result)).ComputesInTime
      (α := RefuterInstance)
      (fun _ a => encodeInput a.dim a.circuit)
      (fun a _ => refuterTime a.dim ev a.circuit + 1)
      (fun a w => RefuterFits a.dim ev a.circuit w)
      (fun a => resultWord (refuteSearch a.circuit (f a.arity) a.dim)) :=
  (refuterCode ev).computesInTime_program (searchBank r SReg.result)
    fun a _ hw _ => exec_refuterCode ev a.dim a.circuit hw

/-- **A set flag comes with a disagreement.** Whatever `f` and `C` are, if bit `0` of the result
word of the search is set, the word holds a point on which `C` and `f` disagree. -/
theorem refuter_result_of_flag {n d : ℕ} {f : BooleanFunction n}
    (C : Circuit (fullSignature 2 Bool) n 1)
    (h : (resultWord (refuteSearch C f d)).testBit 0 = true) :
    ∃ x, resultWord (refuteSearch C f d) = 2 * pointWord x + 1 ∧
      C.eval fullInterpretation x 0 ≠ f x := by
  rw [testBit_zero_resultWord] at h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact ⟨x, by rw [hx, resultWord], refuteSearch_spec hx⟩

/-- **Success under the refuter hypotheses, read off the result word.** For a `d`-affine disperser
`f` and a circuit with `C.size + 9 d < 4 n`, the result word of the search has its flag set and
holds a point on which `C` and `f` disagree. -/
theorem refuter_result_of_disperser {n d : ℕ} {f : BooleanFunction n}
    (hf : IsAffineDisperser f d)
    (C : Circuit (fullSignature 2 Bool) n 1) (hC : C.size + 9 * d < 4 * n) :
    ∃ x, resultWord (refuteSearch C f d) = 2 * pointWord x + 1 ∧
      C.eval fullInterpretation x 0 ≠ f x :=
  refuter_result_of_flag C ((testBit_zero_resultWord _).trans (refuteSearch_isSome C f hf hC))

/-- Every `(n, d, C)` has an admitted width at which its input fits. -/
theorem inputAdmissible_refuter {r : ℕ} {f : ∀ n, BooleanFunction n} (ev : FramedEvaluator f r) :
    InputAdmissible (α := RefuterInstance)
      (fun _ a => encodeInput a.dim a.circuit) (fun a w => RefuterFits a.dim ev a.circuit w) := by
  rintro ⟨n, d, C⟩
  have h1 : FitsWidth C (nameBound C + 7 + d + (runEnd C + ev.space n)) := ⟨by omega, by omega⟩
  have h2 : d < nameBound C + 7 + d + (runEnd C + ev.space n) := by omega
  refine ⟨nameBound C + 7 + d + (runEnd C + ev.space n), ⟨h1, h2, ?_⟩,
    inputFits_encodeInput d C h1 h2⟩
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self

end Cslib.Algorithms.WordRAM.Refuter4n
