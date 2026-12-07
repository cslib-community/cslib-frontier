/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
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
# The packed `4n - 9d` refuter as one Word-RAM program

For a framed evaluator `ev` of a function `f : BooleanFunction n` (`FramedEvaluator`) and a number
`d`, `refuterCode d ev` is one fixed standard-basis Word-RAM program: the run of the refuter of
issue `#4322` (Milestone 4) on the input words of a circuit (`runCode` of `RunCode`), then the
search of an input on which the circuit and `f` disagree. The program is an
explicit `Code` term built from `ev` and `d`; it is fixed before a circuit is chosen, and reads
the circuit, with its sizes, from the input in the format `encode` of `InputLayout`. All
statements are in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every instruction
is charged), for the packed table-based implementation proved equal to the search of `refute`.

**One result word.** The runner returns one word. `resultWord` is `0` when the search finds no
point, and `2 * pointWord x + 1` for the point `x`: bit `0` is the success flag, the bits above it
are the packed point (`testBit_zero_resultWord`, `resultWord_shiftRight_one`). The result word of
the program is always that of the search `refuteSearch` of the refuter (`exec_refuterCode`, with
no hypothesis on `f` or on the size of the circuit); a set flag comes with an actual disagreement
(`refuter_result_of_flag`), and under the refuter hypotheses the flag is set
(`refuter_result_of_disperser`).

**Program.** The register file has `48 + r` registers: the search in the first `48`
(`searchBank`), the evaluator in the last `r`. The search computes the family of the terminal
state (`familyCode`), sets up the loop, and runs `2 ^ d` iterations of: the code of the
candidate (`candidateCode d`), the two loads of the call (the point word and the base of the
window), the evaluator, the copy of its value, and the comparison with a latch. The loop does not
stop at the first disagreement: the latch keeps it, so later iterations change nothing. The
evaluator window starts at the end `runEnd C` of the workspace of the run, an address that the
program computes from the sizes in the input.

**Preservation.** The loop is `FramedEvaluator.exec_loop`. A call keeps every register outside
the bank of the evaluator and every memory cell outside its window (`FramedEvaluator.CallPost`),
so the image of the terminal state, the input and the registers of the search survive each call.

**Admitted widths.** `RefuterFits d ev C w` is `FitsWidth C w` (the run), `d < w` (the immediates
`d - 1`, `2 ^ d - 1` and `2 ^ d`, and the index of a candidate) and the fit of the address
`runEnd C + ev.space` of the end of the evaluator window. Every circuit has such a width
(`inputAdmissible_refuter`).

**Bound.** `refuterTime d ev C = refuterOverhead C + 2 ^ d * (ev.cost + perCandidate C)`: the
instructions charged once (the run with every step and choice, the family, the setup of the
loop, the last loop test), plus, for each of the `2 ^ d` indices, one evaluator call and its
setup (the point, the value of the circuit, the two loads, the copy, the comparison and latch,
the loop test). `ev.cost` is a parameter: no polynomial-time evaluator is claimed here, and the
program is one per `n`, `f`, evaluator and `d`.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.resultWord`: the result word of a search.
* `Cslib.Algorithms.WordRAM.Refuter4n.searchBank`, `SReg.result`: the bank of the search and its
  result register.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuterCode`: the program.
* `Cslib.Algorithms.WordRAM.Refuter4n.RefuterFits`: the admitted widths.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuterOverhead`, `perCandidate`, `refuterTime`: the
  instruction bounds.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.testBit_zero_resultWord`, `resultWord_shiftRight_one`: the
  result word.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_refuterCode`: the program leaves the result word of
  `refuteSearch` within `refuterTime d ev C` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.computesInTime_refuter`: the runner, through
  `Code.computesInTime_program`.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuter_result_of_flag`: a set flag comes with a point of
  disagreement, for every `f` and `C`.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuter_result_of_disperser`: under the refuter hypotheses
  the result word holds a point of disagreement.
* `Cslib.Algorithms.WordRAM.Refuter4n.inputAdmissible_refuter`: every circuit has an admitted
  width.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit Cslib.BitString

variable {n r : ℕ} {f : BooleanFunction n}

/-! ### The result word -/

/-- **One result word**: `0` when the search finds no point, and `2 * pointWord x + 1` for the
point `x`. Bit `0` is the success flag and the bits above it are the packed point. -/
@[expose] def resultWord : Option (BitString n) → ℕ
  | none => 0
  | some x => 2 * pointWord x + 1

private theorem resultWord_lt (o : Option (BitString n)) : resultWord o < 2 ^ (n + 1) := by
  cases o with
  | none => exact Nat.two_pow_pos _
  | some x =>
    have : pointWord x < 2 ^ n := (equivFin n x).isLt
    rw [resultWord, pow_succ]
    omega

/-- Bit `0` of the result word is the success flag. -/
theorem testBit_zero_resultWord (o : Option (BitString n)) :
    (resultWord o).testBit 0 = o.isSome := by
  cases o with
  | none => simp [resultWord]
  | some x => simp [resultWord, Nat.testBit_zero]

/-- The bits above the flag are the packed point. -/
theorem resultWord_shiftRight_one (x : BitString n) : resultWord (some x) >>> 1 = pointWord x := by
  rw [resultWord, Nat.shiftRight_eq_div_pow]
  omega

/-! ### Registers -/

namespace SReg

/-- The base address of the evaluator window. -/
private abbrev evalBase : Fin 48 := 38
/-- The number of candidates. -/
private abbrev limit : Fin 48 := 40
/-- Whether a disagreement was found. -/
private abbrev found : Fin 48 := 41
/-- The result word. -/
abbrev result : Fin 48 := 42
/-- The value of the evaluator at the candidate. -/
private abbrev evalOut : Fin 48 := 45

end SReg

/-- The bank of the search in the register file of the refuter: the first `48` registers. -/
@[expose] def searchBank (r : ℕ) : Fin 48 → Fin (48 + r) := Fin.castAdd r

/-- The bank of the evaluator in the register file of the refuter: the last `r` registers. -/
private def evalBank (r : ℕ) : Fin r → Fin (48 + r) := Fin.natAdd 48

private theorem searchBank_ne_evalBank (j : Fin 48) (k : Fin r) :
    searchBank r j ≠ evalBank r k :=
  Fin.castAdd_ne_natAdd j k

private abbrev q0 : Fin 48 := 0
private abbrev q1 : Fin 48 := 1
private abbrev q2 : Fin 48 := 2
private abbrev q3 : Fin 48 := 3

/-! ### The programs -/

open SReg in
/-- The base of the evaluator window (the end of the workspace of the run), the index `0`, the
number `2 ^ d` of candidates, and the empty result. -/
private def searchSetup (d : ℕ) : Code .standard 48 := ram[
  q0 ← numE + argN; q1 ← #1; q0 ← q0 + q1; q1 ← #11;
  if q0 < q1 then [ q0 ← q1 ] else [ q0 ← q0 ];
  q2 ← argN + argN; q2 ← q2 + q2; q2 ← q2 + argN; q1 ← #5; q2 ← q2 + q1; q2 ← base + q2;
  q2 ← q2 + numE; q2 ← q2 + numIn; evalBase ← q2 + q0;
  index ← #0; limit ← #(2 ^ d); found ← #0; result ← #0 ]

/-- The family, then the setup of the search loop. -/
private def searchInit (d : ℕ) : Code .standard 48 := .seq familyCode (searchSetup d)

open SReg in
/-- The comparison of the two values, and the latch: the first disagreement sets the result word
`2 * point + 1` and the flag; later ones change nothing. Then the next index. -/
private def latchCode : Code .standard 48 := ram[
  q0 ← value ^^^ evalOut; q1 ← #1; q2 ← q1 - found; q0 ← q0 &&& q2; q3 ← point + point;
  q3 ← q3 + q1; q3 ← q0 * q3; result ← result + q3; found ← found ||| q0; index ← index + q1 ]

/-- The two loads of a call: the point word and the base of the window. -/
private def loadCode (ev : FramedEvaluator n f r) : Code .standard (48 + r) :=
  .seq (.op (.copy (evalBank r ev.inp) (searchBank r SReg.point)))
    (.op (.copy (evalBank r ev.base) (searchBank r SReg.evalBase)))

/-- The code of the candidate, then the two loads of the call. -/
private def prepCode (d : ℕ) (ev : FramedEvaluator n f r) : Code .standard (48 + r) :=
  .seq ((candidateCode d).rename (searchBank r)) (loadCode ev)

/-- The copy of the value of the evaluator, then the latch. -/
private def contCode (ev : FramedEvaluator n f r) : Code .standard (48 + r) :=
  .seq (.op (.copy (searchBank r SReg.evalOut) (evalBank r ev.out)))
    (latchCode.rename (searchBank r))

/-- **The search as code**, for the evaluator `ev` and the number `d`: the family of the terminal
state and the setup of the loop, then, for each of the `2 ^ d` indices, the code of the
candidate, the two loads of the call, the evaluator in its own bank, the copy of its value and
the latch. The loop does not stop at the first disagreement: it keeps it. -/
private def searchCode (d : ℕ) (ev : FramedEvaluator n f r) : Code .standard (48 + r) :=
  .seq ((searchInit d).rename (searchBank r))
    (.loop (.lt (searchBank r SReg.index) (searchBank r SReg.limit))
      (.seq (prepCode d ev) (.seq (ev.code.rename (evalBank r)) (contCode ev))))

/-- **The refuter as code**, one explicit program for the evaluator `ev` and the number `d`: the
run `runCode` of the refuter in the first `32` registers, then the search. -/
def refuterCode (d : ℕ) (ev : FramedEvaluator n f r) : Code .standard (48 + r) :=
  .seq (runCode.rename (searchBank r ∘ stepBank)) (searchCode d ev)

/-- **Admitted widths** of the refuter for the circuit `C`: the widths of the run (`FitsWidth`:
`w ≥ n + C.size + 2` and `w ≥ 7`), more than `d` bits (the immediates `d - 1`, `2 ^ d - 1` and
`2 ^ d`, and the index of a candidate), and the address of the end of the evaluator window, which
starts at the end `runEnd C` of the workspace of the run. -/
@[expose] def RefuterFits (d : ℕ) (ev : FramedEvaluator n f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w : ℕ) : Prop :=
  FitsWidth C w ∧ d < w ∧ Fits w (runEnd C + ev.space)

/-- **The instructions charged once**, in the library's Word-RAM cost model: reading the circuit
and the run of the refuter with every step and choice (`runTime`), the family of the terminal
state (`familyTime`), the `20` instructions of the setup of the search loop (the base of the
evaluator window, the index, the limit `2 ^ d` and the empty result) and the `2` of the last
loop test. -/
@[expose] def refuterOverhead (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  runTime C + familyTime (nameBound C) (eqnBound C) + 22

/-- **The instructions charged per candidate besides the evaluator call**: the point word
(`pointTime`), the value of the circuit at the point (`circuitEvalTime`), and `15` more: the two
loads of the call (`2`), the copy of the value with the comparison, the latch and the next index
(`11`), and the loop test (`2`). -/
@[expose] def perCandidate (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  pointTime (nameBound C) n + circuitEvalTime C.size + 15

/-- **The instruction bound of `refuterCode d ev`**, in the library's Word-RAM cost model: the
overhead, plus the number `2 ^ d` of evaluator calls times the cost of one call and its setup. -/
@[expose] def refuterTime (d : ℕ) (ev : FramedEvaluator n f r)
    (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  refuterOverhead C + 2 ^ d * (ev.cost + perCandidate C)

/-! ### The setup and the latch -/

/-- The family of the terminal state, then the setup of the search loop. -/
private theorem exec_searchInit (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ}
    (hw : FitsWidth C w) (hdw : d < w) (x : Data 48) {P : PackedState}
    {S : Boolean.AffineDisperser4n.State n}
    (hI : Stored (layout C) P x.mem) (hR : Rep (nameBound C) (eqnBound C) P S)
    (hS : S.Valid fun x => C.eval fullInterpretation x 0) (hterm : chooseStep? S = none)
    (hb : x.regs SReg.base = (layout C).base) (hN : x.regs SReg.argN = nameBound C)
    (hE : x.regs SReg.numE = eqnBound C) (hn : x.regs SReg.numIn = n) :
    ∃ y, ExecWithin w (searchInit d) x y (familyTime (nameBound C) (eqnBound C) + 20) ∧
      Stored (layout C) P y.mem ∧ (∀ a < (layout C).base, y.mem a = x.mem a) ∧
      (⟨y.regs SReg.free, y.regs SReg.fixed, y.regs SReg.pin₁, y.regs SReg.row₁,
        y.regs SReg.pin₂, y.regs SReg.row₂⟩ : FamilyWords) =
          pFamilyWords (nameBound C) (eqnBound C) P ∧
      y.regs SReg.free < 2 ^ nameBound C ∧ y.regs SReg.fixed < 2 ^ nameBound C ∧
      y.regs SReg.pin₁ < 2 ^ nameBound C ∧ y.regs SReg.pin₂ < 2 ^ nameBound C ∧
      y.regs SReg.base = (layout C).base ∧ y.regs SReg.argN = nameBound C ∧
      y.regs SReg.numE = eqnBound C ∧ y.regs SReg.numIn = n ∧
      y.regs SReg.evalBase = runEnd C ∧ y.regs SReg.index = 0 ∧ y.regs SReg.limit = 2 ^ d ∧
      y.regs SReg.found = 0 ∧ y.regs SReg.result = 0 := by
  have hfe := fits_runEnd C hw
  have hre : runEnd C = (layout C).base + 5 + 5 * nameBound C + eqnBound C + n +
      max (eqnBound C + nameBound C + 1) 11 := rfl
  have hfit : ∀ v, v ≤ runEnd C → Fits w v := fun v hv => hfe.of_le hv
  obtain ⟨y₁, e₁, I₁, m₁, W₁, lf, lx, lp₁, lp₂, b₁, N₁, E₁, n₁⟩ := exec_familyCode (w := w) x hb hN
    hE hn hw.1 (hfit _ (by rw [hre]; omega)) hI hR hS hterm
  have f₄ : Fits w (2 ^ d) := Nat.pow_lt_pow_right (by decide) hdw
  obtain ⟨y₂, e₂, m₂, B₂, i₂, L₂, f₂, R₂⟩ : ∃ y, ExecWithin w (searchSetup d) y₁ y 20 ∧
      y.mem = y₁.mem ∧ y.regs SReg.evalBase = runEnd C ∧ y.regs SReg.index = 0 ∧
      y.regs SReg.limit = 2 ^ d ∧ y.regs SReg.found = 0 ∧ y.regs SReg.result = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [searchSetup, b₁, N₁, E₁, n₁, f₄, hfit]
    all_goals exact ⟨rfl, by wram_simp; rw [hre]; omega, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  -- `searchSetup` writes the registers `0` to `2` and `38` to `42` only, so `regs_frame` reads
  -- the family and the image registers of `y₂` off `y₁` through `e₂`
  refine ⟨y₂, e₁.seq e₂, m₂ ▸ I₁, fun a ha => by rw [m₂]; exact m₁ a (.inl (by omega)),
    by rw [← W₁]; congr 1 <;> regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, B₂, i₂, L₂, f₂,
    R₂⟩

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
  have hfit : ∀ u, u ≤ R + (pt + pt + 1) → Fits w u := fun u hu => hfR.of_le hu
  have hc : ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.result → j ≠ SReg.found → j ≠ SReg.index →
      latchCode.Preserves j := by decide
  obtain ⟨y, hy, hm, hR', hf', hi'⟩ : ∃ y, ExecWithin w latchCode x y 10 ∧ y.mem = x.mem ∧
      y.regs SReg.result = R + ((v != o) && !fd).toNat * (2 * pt + 1) ∧
      y.regs SReg.found = (fd || (v != o)).toNat ∧ y.regs SReg.index = i + 1 := by
    refine WP.exists_execWithin ?_
    cases v <;> cases o <;> cases fd <;>
    · simp only [Bool.toNat_true, Bool.toNat_false] at hv ho hf
      wram_exec [latchCode, hv, ho, hf, hR, hp, hi, hfit, hfi, Nat.zero_xor, Nat.xor_zero,
        Nat.xor_self, Nat.zero_and, Nat.and_zero, Nat.and_self, Nat.zero_or, Nat.or_zero,
        Nat.or_self, Nat.zero_mul, Nat.one_mul, Nat.add_zero]
      exact ⟨rfl, by
        wram_simp
        first
          | (change _ = R + 1 * (2 * pt + 1); omega)
          | (change _ = R + 0 * (2 * pt + 1); omega), by wram_simp; rfl, by wram_simp⟩
  exact ⟨y, hy, hm, hR', hf', hi', fun j h₁ h₂ h₃ h₄ => hy.regs_eq (hc j h₁ h₂ h₃ h₄)⟩

/-- The two loads of a call. -/
private theorem exec_loadCode (ev : FramedEvaluator n f r) {w : ℕ} (x : Data (48 + r)) :
    ∃ y, ExecWithin w (loadCode ev) x y 2 ∧ y.mem = x.mem ∧
      y.regs (evalBank r ev.inp) = x.regs (searchBank r SReg.point) ∧
      y.regs (evalBank r ev.base) = x.regs (searchBank r SReg.evalBase) ∧
      ∀ j : Fin 48, y.regs (searchBank r j) = x.regs (searchBank r j) := by
  have hsb := searchBank_ne_evalBank (r := r)
  have hne : evalBank r ev.inp ≠ evalBank r ev.base := fun h =>
    ev.inp_ne_base (Fin.natAdd_injective r 48 h)
  refine ⟨_, ExecWithin.copy.seq ExecWithin.copy, rfl, ?_, ?_, fun j => ?_⟩ <;>
    simp only [Data.set_regs, Function.update_apply, hne, hsb, ↓reduceIte]

/-- The copy of the value of the evaluator, then the latch. -/
private theorem exec_contCode (ev : FramedEvaluator n f r) {w R pt i : ℕ} {v o fd : Bool}
    (t : Data (48 + r)) (hv : t.regs (searchBank r SReg.value) = v.toNat)
    (ho : t.regs (evalBank r ev.out) = o.toNat)
    (hf : t.regs (searchBank r SReg.found) = fd.toNat)
    (hR : t.regs (searchBank r SReg.result) = R) (hp : t.regs (searchBank r SReg.point) = pt)
    (hi : t.regs (searchBank r SReg.index) = i) (hRn : R < 2 ^ (n + 1)) (hpn : pt < 2 ^ n)
    (hw : n + 2 ≤ w) (hfi : Fits w (i + 1)) :
    ∃ z, ExecWithin w (contCode ev) t z 11 ∧ z.mem = t.mem ∧
      z.regs (searchBank r SReg.result) = R + ((v != o) && !fd).toNat * (2 * pt + 1) ∧
      z.regs (searchBank r SReg.found) = (fd || (v != o)).toNat ∧
      z.regs (searchBank r SReg.index) = i + 1 ∧
      ∀ j : Fin 48, SReg.Kept j → j.val ≤ 40 → j ≠ SReg.index →
        z.regs (searchBank r j) = t.regs (searchBank r j) := by
  have hinj : Function.Injective (searchBank r) := Fin.castAdd_injective 48 r
  have hfR : Fits w (R + (pt + pt + 1)) := by
    have h₁ : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have h₂ : 2 ^ (n + 2) = 2 ^ n * 4 := by rw [pow_add]; rfl
    have h₃ : (2 : ℕ) ^ (n + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    change _ < 2 ^ w
    omega
  let z₁ := t.set (searchBank r SReg.evalOut) (t.regs (evalBank r ev.out))
  have hz₁ : ∀ j : Fin 48, j ≠ SReg.evalOut →
      z₁.regs (searchBank r j) = t.regs (searchBank r j) := fun j hj => by
    simp only [z₁, Data.set_regs, Function.update_of_ne (hinj.ne hj)]
  obtain ⟨z, g, ⟨m, R', f', i', k⟩, -⟩ := ExecWithin.rename_post hinj
    (exec_latchCode (w := w) (z₁.comap (searchBank r)) ((hz₁ _ (by decide)).trans hv)
      (by simp only [Data.comap_regs, z₁, Data.set_regs, Function.update_self]; exact ho)
      ((hz₁ _ (by decide)).trans hf) ((hz₁ _ (by decide)).trans hR)
      ((hz₁ _ (by decide)).trans hp) ((hz₁ _ (by decide)).trans hi) hfR hfi)
  refine ⟨z, ExecWithin.copy.seq g, m, R', f', i', fun j h₁ h₂ h₃ => ?_⟩
  have ne : ∀ k : Fin 48, 40 < k.val → j ≠ k := fun k hk h => by subst h; omega
  exact (k j h₁ (ne _ (by decide)) (ne _ (by decide)) h₃).trans (hz₁ j (ne _ (by decide)))

/-! ### The search -/

private theorem find?_take_succ {α : Type*} (p : α → Bool) (l : List α) {i : ℕ}
    (hi : i < l.length) :
    (l.take (i + 1)).find? p = ((l.take i).find? p).or (if p l[i] then some l[i] else none) := by
  rw [List.take_add_one, List.find?_append, List.getElem?_eq_getElem hi]
  cases (l.take i).find? p <;> by_cases h : p l[i] = true <;> simp [h]

/-- **The search on the Word-RAM.** From data whose memory holds the image of a packed state that
represents a valid terminal state `S` of the refuter on `C`, with the input `encode C` below it
and the four registers of the image set, at every admitted width `searchCode d ev` leaves in
the register `searchBank r SReg.result` the result word of `findCounterexample C f d S`. -/
private theorem exec_searchCode (ev : FramedEvaluator n f r) (d : ℕ)
    (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : RefuterFits d ev C w)
    (x : Data (48 + r)) {P : PackedState} {S : Boolean.AffineDisperser4n.State n}
    (hI : Stored (layout C) P x.mem) (hR : Rep (nameBound C) (eqnBound C) P S)
    (hS : S.Valid fun x => C.eval fullInterpretation x 0) (hterm : chooseStep? S = none)
    (hb : x.regs (searchBank r SReg.base) = (layout C).base)
    (hN : x.regs (searchBank r SReg.argN) = nameBound C)
    (hE : x.regs (searchBank r SReg.numE) = eqnBound C)
    (hn : x.regs (searchBank r SReg.numIn) = n)
    (hin : ∀ a < (layout C).base, x.mem a = (Data.init (encode C) : Data 48).mem a) :
    ∃ y, ExecWithin w (searchCode d ev) x y
        (familyTime (nameBound C) (eqnBound C) + 22 + 2 ^ d * (ev.cost + perCandidate C)) ∧
      y.regs (searchBank r SReg.result) = resultWord (findCounterexample C f d S) := by
  obtain ⟨hwC, hdw, hspace⟩ := hw
  have hinj : Function.Injective (searchBank r) := Fin.castAdd_injective 48 r
  have hP := hR.codeOK hS
  -- the family and the setup
  obtain ⟨y₂, e₂, ⟨I₂, m₂, W₂, lf, lx, lp₁, lp₂, b₂, N₂, E₂, n₂, B₂, i₂, L₂, f₂, R₂⟩, -⟩ :=
    ExecWithin.rename_post hinj
      (exec_searchInit d C hwC hdw (x.comap (searchBank r)) hI hR hS hterm hb hN hE hn)
  -- the candidates
  let cands := candidates d S
  let p : BitString n → Bool := fun x => C.eval fullInterpretation x 0 != f x
  have hcand := hR.candidates_eq hS hterm d
  have hlen : cands.length = 2 ^ d := by simpa using congrArg List.length hcand
  have hpoint : ∀ i (hi : i < 2 ^ d), pCandidateWord (nameBound C) P
      ((pFamilyWords (nameBound C) (eqnBound C) P).assign (nameBound C) d i) =
        pointWord (cands[i]'(hlen ▸ hi)) := fun i hi => by
    have h := List.getElem_of_eq hcand (i := i) (by rw [List.length_map]; exact hlen ▸ hi)
    simp only [List.getElem_map, List.getElem_range] at h
    exact h.symm
  -- the loop
  let Inv (i : ℕ) (y : Data (48 + r)) : Prop :=
    Stored (layout C) P y.mem ∧ (∀ a < (layout C).base, y.mem a = x.mem a) ∧
      (∀ j : Fin 48, SReg.Kept j ∧ j.val ≤ 40 ∧ j ≠ SReg.index →
        y.regs (searchBank r j) = y₂.regs (searchBank r j)) ∧
      y.regs (searchBank r SReg.found) = ((cands.take i).find? p).isSome.toNat ∧
      y.regs (searchBank r SReg.result) = resultWord ((cands.take i).find? p)
  obtain ⟨y₃, e₃, ⟨-, -, -, -, R₃⟩, -⟩ := ev.exec_loop (g := evalBank r)
    (Fin.natAdd_injective r 48) (w := w) (N := 2 ^ d)
    (tPrep := pointTime (nameBound C) n + circuitEvalTime C.size + 2) (tCont := 11)
    (by have := hwC.1; simp only [nameBound] at this; omega) Inv
    (fun y hy => (hy.2.2.1 SReg.limit (by decide)).trans L₂)
    (fun y hy hlt => by
      obtain ⟨Iy, iny, ky, fy, Ry⟩ := hy
      generalize hi : y.regs (searchBank r SReg.index) = i at hlt fy Ry ⊢
      have hil : i < cands.length := hlen ▸ hlt
      -- the candidate, then the two loads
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
          (congrArg FamilyWords.free W₂ ▸ lf) (congrArg FamilyWords.fixed W₂ ▸ lx)
          (congrArg FamilyWords.pin₁ W₂ ▸ lp₁) (congrArg FamilyWords.pin₂ W₂ ▸ lp₂) Iy hP
          (fun a ha => (iny a ha).trans (hin a ha)) (hpoint i hlt))
      obtain ⟨a₃, g₃, m₃, inp₃, base₃, s₃⟩ := exec_loadCode ev (w := w) a₁
      have hb₃ : a₃.regs (evalBank r ev.base) = runEnd C := base₃.trans
        ((ka _ (by decide) (by decide) (by decide)).trans ((ky _ (by decide)).trans B₂))
      refine ⟨a₃, cands[i], g₁.seq g₃, hb₃ ▸ hspace, inp₃.trans pa, fun t ht => ?_⟩
      -- after the call: the copy of the value, then the latch
      have hts : ∀ j : Fin 48, t.regs (searchBank r j) = a₁.regs (searchBank r j) := fun j =>
        (ht.regs_eq _ fun k h => searchBank_ne_evalBank j k h.symm).trans (s₃ j)
      have hmt : ∀ c < runEnd C, t.mem c = y.mem c := fun c hc =>
        ((Modifies.block_iff.1 ht.mem_eq c (.inl (by
          change c < a₃.regs (evalBank r ev.base)
          rw [hb₃]
          exact hc))).trans (congrFun m₃ c)).trans (congrFun ma c)
      obtain ⟨z, gz, mz, Rz, fz, iz, kz⟩ := exec_contCode ev (w := w) t ((hts _).trans va)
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
      · have ne : ∀ k : Fin 48, 40 < k.val → j ≠ k := fun k hk h => by subst h; omega
        exact (kz j hj.1 hj.2.1 hj.2.2).trans ((hts j).trans
          ((ka j hj.1 (ne _ (by decide)) (ne _ (by decide))).trans (ky j hj)))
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
    have : pointTime (nameBound C) n + circuitEvalTime C.size + 2 + ev.cost + 11 + 2 =
        ev.cost + perCandidate C := by
      simp only [perCandidate]
      omega
    rw [this]
    omega
  · rw [R₃, findCounterexample_eq_find?, ← hlen, List.take_length]

/-! ### The refuter -/

/-- **The refuter on the Word-RAM.** At every admitted width, the fixed program `refuterCode d ev`
runs from the input `encode C` in at most `refuterTime d ev C` instructions, in the library's
Word-RAM cost model, and leaves in the register `searchBank r SReg.result` the result word of the
search `refuteSearch` of the refuter: `0` if it finds no point, and `2 * pointWord x + 1` for the
point `x` it returns. No hypothesis on `f` or on the size of `C` is needed for this. -/
theorem exec_refuterCode (ev : FramedEvaluator n f r) (d : ℕ)
    (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : RefuterFits d ev C w) :
    ∃ y, ExecWithin w (refuterCode d ev) (.init (encode C)) y (refuterTime d ev C) ∧
      y.regs (searchBank r SReg.result) = resultWord (refuteSearch C f d) := by
  have hinj : Function.Injective (searchBank r ∘ stepBank) :=
    (Fin.castAdd_injective 48 r).comp stepBank_injective
  obtain ⟨y, P, ey, hI, hR, hb, hN, hE, hn, hin, -⟩ := exec_runCode C hw.1
  have hy := Data.comap_extend hinj y (.init (encode C))
  rw [← hy] at hb hN hE hn
  obtain ⟨hterm, hV, -, -⟩ := refuterLoop_valid (initialState_valid fun x => funext fun i =>
    congrArg (C.eval fullInterpretation x) (Fin.eq_zero i)) (refuterMeasure (initialState C)) le_rfl
  obtain ⟨y₂, e₂, hres⟩ := exec_searchCode ev d C hw
    (y.extend (searchBank r ∘ stepBank) (.init (encode C))) hI hR hV hterm hb hN hE hn hin
  exact ⟨y₂, ((ey.rename hinj).seq e₂).mono (by simp only [refuterTime, refuterOverhead]; omega),
    hres⟩

/-- **The refuter as a Word-RAM program with one result word.** For a framed evaluator `ev` of `f`
and a number `d`, the fixed program `(refuterCode d ev).program` computes, on the input `encode C`
of every circuit `C` and at every admitted width, the result word of the search of the refuter
within `refuterTime d ev C + 1` instructions, in the library's Word-RAM cost model (the `+ 1` is
the final halt). The program is fixed before the circuit is chosen. -/
theorem computesInTime_refuter (ev : FramedEvaluator n f r) (d : ℕ) :
    ((refuterCode d ev).program (searchBank r SReg.result)).ComputesInTime (fun _ => encode)
      (fun C _ => refuterTime d ev C + 1) (RefuterFits d ev)
      (fun C => resultWord (refuteSearch C f d)) :=
  (refuterCode d ev).computesInTime_program (searchBank r SReg.result)
    fun C _ hw _ => exec_refuterCode ev d C hw

/-- **A set flag comes with a disagreement.** Whatever `f` and `C` are, if bit `0` of the result
word of the search is set, the word holds a point on which `C` and `f` disagree. -/
theorem refuter_result_of_flag {d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (h : (resultWord (refuteSearch C f d)).testBit 0 = true) :
    ∃ x, resultWord (refuteSearch C f d) = 2 * pointWord x + 1 ∧
      C.eval fullInterpretation x 0 ≠ f x := by
  rw [testBit_zero_resultWord] at h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact ⟨x, by rw [hx, resultWord], refuteSearch_spec hx⟩

/-- **Success under the refuter hypotheses, read off the result word.** For a `d`-affine disperser
`f` and a circuit with `C.size + 9 d < 4 n`, the result word of the search has its flag set and
holds a point on which `C` and `f` disagree. -/
theorem refuter_result_of_disperser {d : ℕ} (hf : IsAffineDisperser f d)
    (C : Circuit (fullSignature 2 Bool) n 1) (hC : C.size + 9 * d < 4 * n) :
    ∃ x, resultWord (refuteSearch C f d) = 2 * pointWord x + 1 ∧
      C.eval fullInterpretation x 0 ≠ f x :=
  refuter_result_of_flag C ((testBit_zero_resultWord _).trans (refuteSearch_isSome C f hf hC))

/-- Every circuit has an admitted width at which its input fits. -/
theorem inputAdmissible_refuter (ev : FramedEvaluator n f r) (d : ℕ) :
    InputAdmissible (fun _ => encode) (RefuterFits d ev) := fun C => by
  refine ⟨nameBound C + 7 + d + (runEnd C + ev.space), ⟨⟨by omega, by omega⟩, by omega, ?_⟩,
    inputFits_encode C ⟨by omega, by omega⟩⟩
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self

end Cslib.Algorithms.WordRAM.Refuter4n
