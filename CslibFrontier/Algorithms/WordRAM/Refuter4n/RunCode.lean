/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.InputLayout
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedChooseCode
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Word-RAM code for the run of the packed `4n - 9d` refuter

`runCode` is one fixed standard-basis Word-RAM program that runs the loop of the refuter of issue
`#4322` (Milestone 4) on the input words `encode C` of a circuit: the charged decoding `initCode`
of `InputLayout`, a short entry block, and the loop of the step program `stepCode` of
`PackedDispatchCode` around the step choice `chooseCode` of `PackedChooseCode`. Its execution
theorem `exec_runCode` is stated in the library's Word-RAM cost model
(`Cslib.WordRAM.ExecWithin`: every instruction is charged) for the packed table-based
implementation: its final memory is proved to hold the image (`Stored`, at the addresses of
`layout C`) of a packed state that represents (`Rep`) the terminal state of the run
`refuterLoop` of the refuter. The search of a disagreeing input on that state is not here, so
this file claims no running time for the refuter as a whole.

**Program.** `runCode` is `initCode` in the first `24` registers of a bank of `32`, then
`enterCode`, then `chooseCode`, then the loop `while Reg.argA < chooseLimit do stepCode;
chooseCode`. `enterCode` reads `n` and the number `s` of lines from the input header and loads
the four registers that the step programs keep: `Reg.numIn = n`, `Reg.argN = n + s`,
`Reg.numE = 5 n + 7 s` and `Reg.base = 4 + 3 s`. `chooseCode` leaves the tag of the chosen step
in `Reg.argA` (below `11`) or the tag `11` when there is none, and `11` in `chooseLimit`, so the
loop needs no counter.

**Invariant.** `RunInv C k x` holds of the data `x` at the loop test after `k` steps: the memory
holds the image of a packed state that represents the `k`-th state `loopStep^[k] (initialState C)`
of the run, the four registers hold the sizes of the layout, the tag and argument registers hold
the choice for the `k`-th state, the input is intact, and no cell from `runEnd C` on was written.

**Workspace.** The run writes only the cells `[(layout C).base, runEnd C)`: the image and, past
it, the scratch cells of `initCode` and of the step programs. At an admitted width (`FitsWidth`)
every address below `runEnd C` fits (`fits_runEnd`), so the theorem needs no further width
hypothesis.

**Bound.** `runTime C` is the bound of `initCode`, the `14` instructions of `enterCode`, one
choice, at most `5 n + 7 s` iterations (`refuterMeasure_initialState_le`) of a step, a choice
and the two instructions of the loop test, each at the largest number `n + s` of pair records,
and the two instructions of the last loop test.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.enterCode`, `enterTime`: the entry block.
* `Cslib.Algorithms.WordRAM.Refuter4n.runCode`: the program.
* `Cslib.Algorithms.WordRAM.Refuter4n.runEnd`, `runTime`: the end of the workspace and the
  instruction bound.
* `Cslib.Algorithms.WordRAM.Refuter4n.RunInv`: the loop invariant.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_runCode_inv`: the run ends at a terminal iterate, with
  the invariant.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_runCode`: the run ends with the image of a packed state
  that represents the terminal state of `refuterLoop`.

Supporting lemma, not a result: `fits_runEnd` (the workspace of the run fits at the admitted
widths).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.SemiCircuit

variable {n : ℕ}

/-! ### The entry block -/

/-- A scratch register of the entry block. -/
private abbrev eT : Fin 32 := 0
/-- The number of lines. -/
private abbrev eS : Fin 32 := 1
/-- A scratch register of the entry block. -/
private abbrev eU : Fin 32 := 2

/-- The entry block of the run: read `n` (cell `1`) and the number `s` of lines (cell `2`) from
the input header and load the registers that the step programs keep: `Reg.numIn = n`,
`Reg.argN = n + s`, `Reg.numE = 5 n + 7 s`, `Reg.base = 4 + 3 s`. -/
def enterCode : Code .standard 32 := ram[
  eT ← #1; Reg.numIn ← *eT; eT ← #2; eS ← *eT; Reg.argN ← Reg.numIn + eS;
  eT ← #5; Reg.numE ← Reg.numIn * eT; eT ← #7; eU ← eS * eT; Reg.numE ← Reg.numE + eU;
  eT ← #3; Reg.base ← eS * eT; eT ← #4; Reg.base ← Reg.base + eT ]

/-- The number of instructions of `enterCode`. -/
@[expose] def enterTime : ℕ := 14

/-- **The entry block.** With `n` in cell `1` and `s` in cell `2`, at every width at which
`5 n + 7 s` and `4 + 3 s` fit, `enterCode` loads `Reg.numIn = n`, `Reg.argN = n + s`,
`Reg.numE = 5 n + 7 s` and `Reg.base = 4 + 3 s` in `enterTime = 14` instructions and keeps the
memory. -/
private theorem exec_enterCode {w n s : ℕ} (x : Data 32) (h1 : x.mem 1 = n) (h2 : x.mem 2 = s)
    (hE : Fits w (5 * n + 7 * s)) (hb : Fits w (4 + 3 * s)) :
    ∃ y, ExecWithin w enterCode x y enterTime ∧ y.mem = x.mem ∧ y.regs Reg.numIn = n ∧
      y.regs Reg.argN = n + s ∧ y.regs Reg.numE = 5 * n + 7 * s ∧
      y.regs Reg.base = 4 + 3 * s := by
  -- `4 < 2 ^ w`, so `2 ^ w ≥ 8`
  have h3 : 3 ≤ w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have : (2 : ℕ) ^ 2 = 4 := rfl
    have : 4 + 3 * s < 2 ^ w := hb
    omega
  have f7 : Fits w 7 := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h3)
  have f1 : Fits w 1 := f7.of_le (by decide)
  have f2 : Fits w 2 := f7.of_le (by decide)
  have f3 : Fits w 3 := f7.of_le (by decide)
  have f4 : Fits w 4 := f7.of_le (by decide)
  have f5 : Fits w 5 := f7.of_le (by decide)
  have g1 : Fits w (n + s) := hE.of_le (by omega)
  have g2 : Fits w (n * 5) := hE.of_le (by omega)
  have g3 : Fits w (s * 7) := hE.of_le (by omega)
  have g4 : Fits w (n * 5 + s * 7) := hE.of_le (by omega)
  have g5 : Fits w (s * 3) := hb.of_le (by omega)
  have g6 : Fits w (s * 3 + 4) := hb.of_le (by omega)
  unfold enterCode enterTime
  refine WP.exists_execWithin ?_
  wram_exec [h1, h2, f1, f2, f3, f4, f5, f7, g1, g2, g3, g4, g5, g6]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp; omega⟩

/-! ### The program -/

/-- The register bank of `initCode` in the bank of the run: the first `24` registers. -/
private def initBank : Fin 24 → Fin 32 := Fin.castLE (by decide)

private theorem initBank_injective : Function.Injective initBank :=
  Fin.castLE_injective _

/-- **The run of the refuter as code.** Decode the input and build the packed initial state
(`initCode`), load the registers of the step programs (`enterCode`), choose a step
(`chooseCode`), and while there is one (the tag `Reg.argA` is below the `11` in `chooseLimit`),
apply it (`stepCode`) and choose again. -/
def runCode : Code .standard 32 :=
  .seq (initCode.rename initBank) (.seq enterCode (.seq chooseCode
    (.loop (.lt Reg.argA chooseLimit) (.seq stepCode chooseCode))))

/-- The end of the workspace of the run: the image and, past it, the scratch cells of the step
programs (`eqnBound C + nameBound C + 1` cells, at least `11`), which contain the scratch cells of
`initCode`. -/
@[expose] def runEnd (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  (layout C).top + max (eqnBound C + nameBound C + 1) 11

/-- The instruction bound of `runCode`, in the library's Word-RAM cost model: the decoding, the
entry block, one choice, and `5 n + 7 C.size` iterations of a step, a choice and the loop test,
each at the largest number `nameBound C` of pair records, plus the last loop test. -/
@[expose] def runTime (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  initTime C + enterTime + chooseTime (nameBound C) (eqnBound C) (nameBound C) +
    (5 * n + 7 * C.size) * (stepTimeBound (nameBound C) (eqnBound C) n (nameBound C) +
      chooseTime (nameBound C) (eqnBound C) (nameBound C) + 2) + 2

private theorem runEnd_eq (C : Circuit (fullSignature 2 Bool) n 1) :
    runEnd C = (layout C).base + 5 + 5 * nameBound C + eqnBound C + n +
      max (eqnBound C + nameBound C + 1) 11 := rfl

/-- **Fit of the workspace of the run.** At an admitted width every address of the run, up to
`runEnd C`, fits in a word. -/
theorem fits_runEnd (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : FitsWidth C w) :
    Fits w (runEnd C) :=
  fits_of_fitsWidth C hw (by simp only [runEnd, layout, Layout.top, nameBound, eqnBound]; omega)
    (fun h => by simp only [runEnd, layout, Layout.top, nameBound, eqnBound] at h ⊢; omega)

/-! ### The input in memory -/

/-- The initial data of the bank of `initCode` inside the initial data of the run. -/
private theorem init_comap (l : List ℕ) :
    (Data.init l : Data 32).comap initBank = (Data.init l : Data 24) := rfl

/-! ### The loop invariant -/

/-- **The invariant of the run**, at the loop test after `k` steps. -/
structure RunInv (C : Circuit (fullSignature 2 Bool) n 1) (k : ℕ) (x : Data 32) : Prop where
  /-- The memory holds the image of a packed state that represents the `k`-th state of the
  run. -/
  rep : ∃ P, Stored (layout C) P x.mem ∧
    Rep (nameBound C) (eqnBound C) P (loopStep^[k] (initialState C))
  /-- The base address of the image. -/
  base : x.regs Reg.base = (layout C).base
  /-- The name bound. -/
  argN : x.regs Reg.argN = nameBound C
  /-- The number of equation words. -/
  numE : x.regs Reg.numE = eqnBound C
  /-- The number of parameter rows. -/
  numIn : x.regs Reg.numIn = n
  /-- The choice for the `k`-th state is in the tag and argument registers. -/
  choice : ChoiceRegs x.regs (chooseStep? (loopStep^[k] (initialState C)))
  /-- The limit of the loop test. -/
  limit : x.regs chooseLimit = 11
  /-- The input is intact. -/
  input : ∀ a < (layout C).base, x.mem a = (Data.init (encode C) : Data 32).mem a
  /-- No cell from the end of the workspace on was written. -/
  above : ∀ a, runEnd C ≤ a → x.mem a = 0

/-- The time of one iteration of the loop of `runCode`, without the loop test. -/
private abbrev iterTime (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  stepTimeBound (nameBound C) (eqnBound C) n (nameBound C) +
    chooseTime (nameBound C) (eqnBound C) (nameBound C)

/-- One iteration of the loop: the chosen step, then the choice for the next state. The measure
of the refuter drops. -/
private theorem RunInv.step {C : Circuit (fullSignature 2 Bool) n 1} {w k : ℕ} {x : Data 32}
    (hw : FitsWidth C w) (h : RunInv C k x) (hc : (Cond.lt Reg.argA chooseLimit).Holds x) :
    ∃ y, ExecWithin w (.seq stepCode chooseCode) x y (iterTime C) ∧ RunInv C (k + 1) y ∧
      refuterMeasure (loopStep^[k + 1] (initialState C)) <
        refuterMeasure (loopStep^[k] (initialState C)) := by
  have hfe := fits_runEnd C hw
  have hre := runEnd_eq C
  have htop : Layout.top ⟨(layout C).base, nameBound C, eqnBound C, n⟩ =
      (layout C).base + 5 + 5 * nameBound C + eqnBound C + n := rfl
  obtain ⟨hwN, hw7⟩ := hw
  obtain ⟨P, hI, hR⟩ := h.rep
  have hV := (valid_iterate C k).1
  have hV' := (valid_iterate C (k + 1)).1
  have hlt : x.regs Reg.argA < 11 := by
    have := Cond.holds_lt.1 hc
    rwa [h.limit] at this
  obtain ⟨c, hch⟩ := Option.isSome_iff_exists.1 (h.choice.argA_lt_iff.1 hlt)
  have hstep : loopStep^[k + 1] (initialState C) =
      applyStep (loopStep^[k] (initialState C)) c := by
    rw [Function.iterate_succ_apply', loopStep, hch]
  have hfresh : (loopStep^[k] (initialState C)).freshEqn < eqnBound C := freshEqn_iterate_lt C hch
  have hdrop := (applyStep_valid hV c hch).1
  have hr : StepRegs x.regs c := by
    have := h.choice
    rwa [hch] at this
  obtain ⟨y, P', ey, Iy, Ry, yb, yN, yE, yn, fy⟩ := hR.exec_stepCode x hV hch hfresh h.base h.argN
    h.numE h.numIn hr hwN (hfe.of_le (by omega)) (hfe.of_le (by omega)) hI
  rw [← hstep] at Ry hdrop
  have hk' := Ry.length_pairs_le hV'
  obtain ⟨z, ez, mz, cz, lz, zb, zN, zE, zn⟩ := Ry.exec_chooseCode hV' y yb yN yE yn (by omega) hwN
    (hfe.of_le (by omega)) Iy
  refine ⟨z, (ey.seq ez).mono (Nat.add_le_add
      ((stepTime_le _ _ _ _ c).trans (stepTimeBound_mono _ _ _ (hR.length_pairs_le hV)))
      (chooseTime_mono _ _ hk')),
    ⟨⟨P', mz ▸ Iy, Ry⟩, zb, zN, zE, zn, cz, lz, fun a ha => ?_, fun a ha => ?_⟩, hdrop⟩
  · rw [mz, fy a (Or.inl ha)]
    exact h.input a ha
  · rw [mz, fy a (Or.inr ⟨by omega, by omega⟩)]
    exact h.above a ha

/-! ### The run -/

/-- **The run of the refuter on the Word-RAM, with its invariant.** At every admitted width,
`runCode` runs from the input `encode C` in at most `runTime C` instructions, in the library's
Word-RAM cost model, and ends with the invariant `RunInv C k` at an iterate `k` of the run at
which the refuter chooses no step. -/
theorem exec_runCode_inv (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : FitsWidth C w) :
    ∃ k y, ExecWithin w runCode (.init (encode C)) y (runTime C) ∧ RunInv C k y ∧
      chooseStep? (loopStep^[k] (initialState C)) = none := by
  have hfe := fits_runEnd C hw
  have hre := runEnd_eq C
  have hwN := hw.1
  have hw7 := hw.2
  obtain ⟨hn₀, hs₀, hz₀⟩ := init_encode_header C
  have hR₀ := rep_initialPacked C
  have hV₀ := (valid_iterate C 0).1
  have hbase : (layout C).base = 4 + 3 * C.size := rfl
  have hNE : nameBound C = n + C.size ∧ eqnBound C = 5 * n + 7 * C.size := ⟨rfl, rfl⟩
  have hwe : workEnd C ≤ runEnd C := by
    simp only [workEnd, runEnd, eqnBound, nameBound]
    omega
  -- the decoding, in the bank of the run
  obtain ⟨y₁, e₁, ⟨hst, hfr⟩, -⟩ := ExecWithin.rename_post initBank_injective
    (x := (Data.init (encode C) : Data 32))
    (Q := fun y => Stored (layout C) (initialPacked C) y.mem ∧
      ∀ a, (a < (layout C).base ∨ workEnd C ≤ a) →
        y.mem a = (Data.init (encode C) : Data 24).mem a)
    (by rw [init_comap]; exact exec_initCode C hw)
  rw [Data.comap_mem] at hst hfr
  have hI₁ : Stored (layout C) (initialPacked C) y₁.mem := hst
  -- the entry block
  obtain ⟨y₂, e₂, m₂, yn, yN, yE, yb⟩ := exec_enterCode (w := w) y₁
    ((hfr 1 (Or.inl (by omega))).trans hn₀) ((hfr 2 (Or.inl (by omega))).trans hs₀)
    (hfe.of_le (by omega)) (hfe.of_le (by omega))
  -- the first choice
  have hk₀ := hR₀.length_pairs_le hV₀
  obtain ⟨y₃, e₃, m₃, c₃, l₃, zb, zN, zE, zn⟩ := hR₀.exec_chooseCode hV₀ y₂ (yb.trans hbase.symm)
    (yN.trans hNE.1.symm) (yE.trans hNE.2.symm) yn (by omega) hwN (hfe.of_le (by omega))
    (m₂ ▸ hI₁)
  have hinv : RunInv C 0 y₃ :=
    ⟨⟨_, by rw [m₃, m₂]; exact hI₁, hR₀⟩, zb, zN, zE, zn, c₃, l₃,
      fun a ha => by rw [m₃, m₂]; exact hfr a (Or.inl ha),
      fun a ha => by
        rw [m₃, m₂, hfr a (Or.inr (hwe.trans ha))]
        exact hz₀ a (by omega)⟩
  -- the loop
  obtain ⟨k, y, e₄, hy, hnc⟩ := ExecWithin.loop_invariant_state (w := w) (T := iterTime C)
    (fun k x => RunInv C k x) (fun k => refuterMeasure (loopStep^[k] (initialState C)))
    (fun k x hx hc => by
      obtain ⟨y, ey, hy, hlt⟩ := hx.step hw hc
      exact ⟨k + 1, y, ey, hy, hlt⟩) hinv
  have hterm : chooseStep? (loopStep^[k] (initialState C)) = none := by
    have h11 : ¬ y.regs Reg.argA < 11 := by
      rw [← hy.limit]
      exact hnc
    rw [hy.choice.argA_lt_iff] at h11
    exact Option.not_isSome_iff_eq_none.1 h11
  refine ⟨k, y, (e₁.seq (e₂.seq ((e₃.mono (chooseTime_mono _ _ hk₀)).seq e₄))).mono ?_, hy, hterm⟩
  have hm := Nat.mul_le_mul_right (iterTime C + 2) (refuterMeasure_initialState_le C)
  simp only [runTime, iterTime] at hm ⊢
  rw [Function.iterate_zero, id_eq]
  omega

/-- **The run of the refuter on the Word-RAM.** At every admitted width, `runCode` runs from the
input `encode C` in at most `runTime C` instructions, in the library's Word-RAM cost model, and
leaves in memory, at the addresses of `layout C`, the image of a packed state that represents the
terminal state of the run `refuterLoop` of the refuter. The registers `Reg.base`, `Reg.argN`,
`Reg.numE` and `Reg.numIn` hold the base address and the sizes of the layout, the input is
intact, and every cell from `runEnd C` on is zero. -/
theorem exec_runCode (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : FitsWidth C w) :
    ∃ y P, ExecWithin w runCode (.init (encode C)) y (runTime C) ∧
      Stored (layout C) P y.mem ∧ Rep (nameBound C) (eqnBound C) P
        (refuterLoop (initialState C) (refuterMeasure (initialState C))) ∧
      y.regs Reg.base = (layout C).base ∧ y.regs Reg.argN = nameBound C ∧
      y.regs Reg.numE = eqnBound C ∧ y.regs Reg.numIn = n ∧
      (∀ a < (layout C).base, y.mem a = (Data.init (encode C) : Data 32).mem a) ∧
      ∀ a, runEnd C ≤ a → y.mem a = 0 := by
  obtain ⟨k, y, ey, hy, hterm⟩ := exec_runCode_inv C hw
  obtain ⟨P, hI, hR⟩ := hy.rep
  have hV₀ : (initialState C).Valid fun x => C.eval fullInterpretation x 0 := (valid_iterate C 0).1
  rw [← refuterLoop_eq_iterate_of_terminal hV₀ hterm le_rfl] at hR
  exact ⟨y, P, ey, hI, hR, hy.base, hy.argN, hy.numE, hy.numIn, hy.input, hy.above⟩

end Cslib.Algorithms.WordRAM.Refuter4n
