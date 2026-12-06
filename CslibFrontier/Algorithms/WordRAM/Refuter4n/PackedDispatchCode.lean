/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCase5aCode
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Word-RAM code for one step of the packed `4n - 9d` refuter

`stepCode` is one fixed standard-basis Word-RAM program that performs any step `pApplyStep` of the
packed refuter on the memory image `Stored` of a packed state: it branches on a tag of the step
choice `StepChoice` and runs the step program for that choice (`PackedStepCode` to
`PackedCase5aCode`). Its execution theorem `exec_stepCode` is stated in the library's Word-RAM cost
model (`Cslib.WordRAM.ExecWithin`: every instruction is charged), with an instruction bound
`stepTime` that depends on the step. This file continues `PackedCase5aCode` (issue `#4322`,
Milestone 4); it claims no running time for the refuter: the choice of the step, the loop and the
input layout are not here.

**Interface.** The tag of the step is in `Reg.argA` (`0` to `10`, in the order of the constructors
of `StepChoice`), its first argument in `Reg.passVar` and, for `.deleteUnitParam x e` and
`.andOnPair G p`, its second argument in `Reg.argQ` (`StepRegs`). The base address, the name
bound and the numbers of equation words and parameter rows are in `Reg.base`, `Reg.argN`,
`Reg.numE` and `Reg.numIn`, and the program keeps these four registers.

**Memory.** With `Z = top` (`Layout.top`) the address past the room for `N` pair records,
the program may write the image, the scratch window `[Z, Z + E + N + 1)` of the evaluation oracle
and the spill cells `[Z, Z + 11)` of Case 5a; it changes no cell below `b` and no cell from
`Z + max (E + N + 1) 11` on.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.StepRegs`: the registers hold the tag and the arguments of
  a step choice.
* `Cslib.Algorithms.WordRAM.Refuter4n.stepCode`: the step program, a fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.stepTime`: its instruction bound for a step choice, the
  bound of the step program of that choice plus the instructions of the dispatch.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_stepCode`: for a step `c` with arguments within range
  (`StepArgsOK`), on the image of `P` with `CodeOK` and at most `N` pair records, at the widths of
  the theorem, `stepCode` turns the image of `P` into the image of `pApplyStep N E P c` within
  `stepTime N E n k c` instructions, `k` the number of pair records.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.exec_stepCode`: on the image of a packed state that
  represents a valid state `S`, at a step `c` chosen by `chooseStep?`, `stepCode` reaches the
  image of a packed state that represents `applyStep S c`, under the same width hypotheses and
  with the fresh equation name of `S` below `E`.

Supporting lemmas, not results:
`stepTimeBound` (one bound for every step choice), `stepTime_le` (`stepTime N E n k c ≤
stepTimeBound N E n k`) and `stepTimeBound_mono` (monotone in the number of pair records).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n

/-! ### The interface of the step program -/

/-- The registers hold the step `c`: its tag in `Reg.argA` (the index of its constructor), its
first argument in `Reg.passVar` and, for the two steps with two arguments, the second argument in
`Reg.argQ`. -/
@[expose] def StepRegs (regs : Fin 32 → ℕ) : StepChoice → Prop
  | .deleteConstantGate J => regs Reg.argA = 0 ∧ regs Reg.passVar = J
  | .deleteDeadGate J => regs Reg.argA = 1 ∧ regs Reg.passVar = J
  | .deleteShortEqn e => regs Reg.argA = 2 ∧ regs Reg.passVar = e
  | .deleteUnitParam x e => regs Reg.argA = 3 ∧ regs Reg.passVar = x ∧ regs Reg.argQ = e
  | .moveAffine J => regs Reg.argA = 4 ∧ regs Reg.passVar = J
  | .degeneratePair p => regs Reg.argA = 5 ∧ regs Reg.passVar = p
  | .partnersShareChild p => regs Reg.argA = 6 ∧ regs Reg.passVar = p
  | .pairInSystem p => regs Reg.argA = 7 ∧ regs Reg.passVar = p
  | .andOnPair G p => regs Reg.argA = 8 ∧ regs Reg.passVar = G ∧ regs Reg.argQ = p
  | .swapAuxIn G => regs Reg.argA = 9 ∧ regs Reg.passVar = G
  | .pairCreation G => regs Reg.argA = 10 ∧ regs Reg.passVar = G

/-- The instruction bound of `stepCode` for the step `c` on a state with `k` pair records, in the
library's Word-RAM cost model: the bound of the step program of `c` plus the instructions of the
dispatch (three for every tag test that fails, two for the one that holds, and the copies of the
arguments). -/
@[expose] def stepTime (N E n k : ℕ) : StepChoice → ℕ
  | .deleteConstantGate _ => deleteConstraintTime N E + 3
  | .deleteDeadGate _ => 37 * N + 14 * E + 62 + 5
  | .deleteShortEqn _ => deleteConstraintTime N E + 9
  | .deleteUnitParam _ _ => pUnitDeleteTime N E n + 12
  | .moveAffine _ => 13 * E + 87 + 14
  | .degeneratePair _ => degeneratePairTime N E n k + 17
  | .partnersShareChild _ => partnersShareChildTime N E n k + 20
  | .pairInSystem _ => pairInSystemTime N E n k + 23
  | .andOnPair _ _ => andOnPairTime N E n k + 29
  | .swapAuxIn _ => swapAuxInTime N E n + 29
  | .pairCreation _ => pairCreationTime N E + 30

/-- One instruction bound for every step choice on a state with `k` pair records. -/
@[expose] def stepTimeBound (N E n k : ℕ) : ℕ :=
  2 * (8 * N * (12 * k + 32)) + 183 * (N + E) + 310 * N + 98 * E + 42 * n + 60 * k +
    pUnitDeleteTime N E n + 1030

/-- Every step is within `stepTimeBound`. -/
theorem stepTime_le (N E n k : ℕ) (c : StepChoice) :
    stepTime N E n k c ≤ stepTimeBound N E n k := by
  have h : findAffineRepTime N E ≤ (N + 1) * (findAffineRepTime N E + 17) :=
    (Nat.le_add_right _ 17).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))
  cases c <;>
    simp only [stepTime, stepTimeBound, deleteConstraintTime, pDeleteEqnTime, pUnitDeleteTime,
      degeneratePairTime, partnersShareChildTime, pairInSystemTime, andOnPairTime, swapAuxInTime,
      pairCreationTime] at h ⊢ <;>
    omega

/-- `stepTimeBound` is monotone in the number of pair records. -/
theorem stepTimeBound_mono (N E n : ℕ) {k k' : ℕ} (h : k ≤ k') :
    stepTimeBound N E n k ≤ stepTimeBound N E n k' := by
  have h₁ : 8 * N * (12 * k + 32) ≤ 8 * N * (12 * k' + 32) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold stepTimeBound
  omega

/-! ### The dispatch -/

/-- The scratch register of the dispatch. -/
private abbrev dT : Fin 32 := 0

/-- The data `x` has the memory of `x₀` and its registers except the scratch register. -/
private structure Same (x₀ x : Data 32) : Prop where
  mem : x.mem = x₀.mem
  regs : ∀ i : Fin 32, i ≠ dT → x.regs i = x₀.regs i

open Reg in
/-- Run `pos` if the tag `Reg.argA` is `k`, else `neg`. -/
private def tagTest (k : ℕ) (pos neg : Code .standard 32) : Code .standard 32 :=
  .seq (ram[ dT ← #k ]) (.branch (.eq argA dT) pos neg)

private theorem exec_loadTag {w k : ℕ} (x : Data 32) (hk : Fits w k) :
    ∃ y, ExecWithin w (ram[ dT ← #k ] : Code .standard 32) x y 1 ∧ y.mem = x.mem ∧
      y.regs dT = k ∧ ∀ i : Fin 32, i ≠ dT → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  wram_exec [hk]
  exact ⟨rfl, by wram_simp, fun i h₁ => by
    fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩

/-- The tag test that holds: two instructions, then `pos`. -/
private theorem exec_tagTest_pos {w k t T : ℕ} {pos neg : Code .standard 32} {x₀ x : Data 32}
    {Q : Data 32 → Prop} (hS : Same x₀ x) (ht : x₀.regs Reg.argA = t) (hk : Fits w k)
    (htk : t = k) (hT : 2 ≤ T)
    (h : ∀ x', Same x₀ x' → ∃ y, ExecWithin w pos x' y (T - 2) ∧ Q y) :
    ∃ y, ExecWithin w (tagTest k pos neg) x y T ∧ Q y := by
  obtain ⟨x₁, e₁, m₁, v₁, r₁⟩ := exec_loadTag x hk
  have hS₁ : Same x₀ x₁ := ⟨m₁.trans hS.mem, fun i hi => (r₁ i hi).trans (hS.regs i hi)⟩
  have hc : (Cond.eq Reg.argA dT).Holds x₁ := by
    rw [Cond.holds_eq, v₁, hS₁.regs _ (by decide), ht]
    exact htk
  obtain ⟨y, ey, hy⟩ := h x₁ hS₁
  exact ⟨y, (e₁.seq (ExecWithin.branch_pos hc ey)).mono (by omega), hy⟩

/-- A tag test that fails: three instructions, then `neg`. -/
private theorem exec_tagTest_neg {w k t T : ℕ} {pos neg : Code .standard 32} {x₀ x : Data 32}
    {Q : Data 32 → Prop} (hS : Same x₀ x) (ht : x₀.regs Reg.argA = t) (hk : Fits w k)
    (htk : t ≠ k) (hT : 3 ≤ T)
    (h : ∀ x', Same x₀ x' → ∃ y, ExecWithin w neg x' y (T - 3) ∧ Q y) :
    ∃ y, ExecWithin w (tagTest k pos neg) x y T ∧ Q y := by
  obtain ⟨x₁, e₁, m₁, v₁, r₁⟩ := exec_loadTag x hk
  have hS₁ : Same x₀ x₁ := ⟨m₁.trans hS.mem, fun i hi => (r₁ i hi).trans (hS.regs i hi)⟩
  have hc : ¬ (Cond.eq Reg.argA dT).Holds x₁ := by
    rw [Cond.holds_eq, v₁, hS₁.regs _ (by decide), ht]
    exact htk
  obtain ⟨y, ey, hy⟩ := h x₁ hS₁
  exact ⟨y, (e₁.seq (ExecWithin.branch_neg hc ey)).mono (by omega), hy⟩

open Reg in
/-- The child code of a gate: the name in `Reg.passVar`, copied to `Reg.tmp₁`. -/
private def gateArg : Code .standard 32 := ram[ tmp₁ ← passVar ]

open Reg in
/-- The child code `N + e` of the equation `Reg.passVar`, into `Reg.tmp₁`. -/
private def eqnArg : Code .standard 32 := ram[ tmp₁ ← argN + passVar ]

open Reg in
/-- The second argument `Reg.argQ` as the equation name `Reg.eqnIdx` of `pUnitDeleteCode`. -/
private def unitArg : Code .standard 32 := ram[ eqnIdx ← argQ ]

open Reg in
/-- Exchange `Reg.passVar` and `Reg.argQ`: `andOnPairCode` takes the parameter first. -/
private def pairArgs : Code .standard 32 := ram[ dT ← passVar; passVar ← argQ; argQ ← dT ]

private theorem exec_eqnArg {w N e : ℕ} (x : Data 32) (hN : x.regs Reg.argN = N)
    (hv : x.regs Reg.passVar = e) (hf : Fits w (N + e)) :
    ∃ y, ExecWithin w eqnArg x y 1 ∧ y.mem = x.mem ∧ y.regs Reg.tmp₁ = N + e ∧
      ∀ i : Fin 32, i ≠ Reg.tmp₁ → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  wram_exec [eqnArg, hN, hv, hf]
  exact ⟨rfl, by wram_simp, fun i h₁ => by
    fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩

private theorem exec_pairArgs {w G p : ℕ} (x : Data 32) (hv : x.regs Reg.passVar = G)
    (hq : x.regs Reg.argQ = p) :
    ∃ y, ExecWithin w pairArgs x y 3 ∧ y.mem = x.mem ∧ y.regs Reg.passVar = p ∧
      y.regs Reg.argQ = G ∧
      ∀ i : Fin 32, i ≠ dT → i ≠ Reg.passVar → i ≠ Reg.argQ → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  wram_exec [pairArgs, hv, hq]
  exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ h₃ => by
    fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ |
      wram_simp⟩

/-- The branch of the step program for the tag `k`: the step program of that choice after its
arguments are put where that program reads them; tags from `10` on are pair creation. -/
private def branchAt : ℕ → Code .standard 32
  | 0 => .seq gateArg deleteConstraintCode
  | 1 => deleteDeadGateCode
  | 2 => .seq eqnArg deleteConstraintCode
  | 3 => .seq unitArg pUnitDeleteCode
  | 4 => moveAffineStepCode
  | 5 => degeneratePairCode
  | 6 => partnersShareChildCode
  | 7 => pairInSystemCode
  | 8 => .seq pairArgs andOnPairCode
  | 9 => swapAuxInCode
  | _ => pairCreationCode

/-- The step program: a chain of tests of the tag `Reg.argA` against `0` to `9`, each followed by
its branch; the last alternative is pair creation (`exec_stepCode`). -/
def stepCode : Code .standard 32 :=
  tagTest 0 (branchAt 0) <| tagTest 1 (branchAt 1) <| tagTest 2 (branchAt 2) <|
  tagTest 3 (branchAt 3) <| tagTest 4 (branchAt 4) <| tagTest 5 (branchAt 5) <|
  tagTest 6 (branchAt 6) <| tagTest 7 (branchAt 7) <| tagTest 8 (branchAt 8) <|
  tagTest 9 (branchAt 9) (branchAt 10)

/-- The tag of a step choice: the index of its constructor (`StepRegs`). -/
private def stepTag : StepChoice → ℕ
  | .deleteConstantGate _ => 0 | .deleteDeadGate _ => 1 | .deleteShortEqn _ => 2
  | .deleteUnitParam _ _ => 3 | .moveAffine _ => 4 | .degeneratePair _ => 5
  | .partnersShareChild _ => 6 | .pairInSystem _ => 7 | .andOnPair _ _ => 8 | .swapAuxIn _ => 9
  | .pairCreation _ => 10

/-- The instructions of the dispatch before the branch of a step: three for every tag test that
fails and two for the one that holds. -/
private def dispatchTime : StepChoice → ℕ
  | .deleteConstantGate _ => 2 | .deleteDeadGate _ => 5 | .deleteShortEqn _ => 8
  | .deleteUnitParam _ _ => 11 | .moveAffine _ => 14 | .degeneratePair _ => 17
  | .partnersShareChild _ => 20 | .pairInSystem _ => 23 | .andOnPair _ _ => 26
  | .swapAuxIn _ => 29 | .pairCreation _ => 30

private theorem dispatchTime_le (N E n k : ℕ) (c : StepChoice) :
    dispatchTime c ≤ stepTime N E n k c := by
  cases c <;> simp only [dispatchTime, stepTime] <;> omega

/-- The dispatch: with the tag of `c` in `Reg.argA`, `stepCode` runs the tag tests before the
branch of `c` (`dispatchTime c` instructions), then that branch from a state that differs from
`x` only in the scratch register. -/
private theorem exec_dispatch {w T : ℕ} {c : StepChoice} {Q : Data 32 → Prop} (x : Data 32)
    (hr : StepRegs x.regs c) (h4 : 4 ≤ w)
    (h : ∀ x', Same x x' → ∃ y, ExecWithin w (branchAt (stepTag c)) x' y T ∧ Q y) :
    ∃ y, ExecWithin w stepCode x y (T + dispatchTime c) ∧ Q y := by
  have hS : Same x x := ⟨rfl, fun _ _ => rfl⟩
  have hf : ∀ k, k < 16 → Fits w k := fun k hk => Fits.mono (show Fits 4 k from hk) h4
  unfold stepCode
  cases c <;> simp only [StepRegs, dispatchTime, stepTag, branchAt] at hr h ⊢ <;>
    obtain ⟨ht, -⟩ := hr <;>
    repeat (first
      | refine exec_tagTest_pos hS ht (hf _ (by omega)) rfl (by omega) fun x' hS => ?_
      | refine exec_tagTest_neg hS ht (hf _ (by omega)) (by omega) (by omega) fun x' hS => ?_)
  all_goals obtain ⟨y, ey, hy⟩ := h _ hS; exact ⟨y, ey.mono (by omega), hy⟩

/-- The branch of the step `c` from a state `x` that differs from `x₀` only in the scratch
register: the image of `pApplyStep N E P c`, the four registers kept, and the cells kept. -/
private theorem exec_branchCode {w b N E n : ℕ} {P : PackedState} {c : StepChoice} {x₀ : Data 32}
    (x : Data 32) (hS : Same x₀ x) (hb : x₀.regs Reg.base = b) (hN : x₀.regs Reg.argN = N)
    (hE : x₀.regs Reg.numE = E) (hn : x₀.regs Reg.numIn = n) (hr : StepRegs x₀.regs c)
    (hc : StepArgsOK N E P c) (h4 : 4 ≤ w) (hw : N + 2 ≤ w) (h8 : Fits w (8 * N + 1))
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * N + E + N + 1))
    (hspill : Fits w (b + 5 + 3 * N + E + n + 2 * N + 11)) (hI : Stored ⟨b, N, E, n⟩ P x₀.mem)
    (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w (branchAt (stepTag c)) x y
        (stepTime N E n P.pairs.length c - dispatchTime c) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P c) y.mem ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n ∧
      ∀ a, (a < b ∨ (b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ a ∧
        b + 5 + 3 * N + E + n + 2 * N + 11 ≤ a)) → y.mem a = x₀.mem a := by
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  have r₀ := hS.regs
  have hI' : Stored ⟨b, N, E, n⟩ P x.mem := by rw [hS.mem]; exact hI
  cases c <;> simp only [StepRegs, StepArgsOK, stepTag, branchAt, stepTime, dispatchTime] at hr hc ⊢
  case deleteConstantGate J =>
    obtain ⟨x₁, e₁, m₁, v₁, r₁⟩ := exec_copyReg (w := w) (v := J) Reg.tmp₁ Reg.passVar x
      (by regs_frame)
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) x₁ (by regs_frame)
      (by regs_frame) (by regs_frame) v₁ (by dsimp only; omega) h4 hw
      (haddr.of_le (by dsimp only [Layout.phiAddr]; omega)) (by rw [m₁]; exact hI') hP
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    exact ⟨y, (e₁.seq ey).mono (by omega), by rw [pApplyStep_deleteConstantGate P hc]; exact Iy,
      (ry (by decide)).trans (by regs_frame), (ry (by decide)).trans (by regs_frame),
      (ry (by decide)).trans (by regs_frame), (ry (by decide)).trans (by regs_frame),
      fun a ha => by rw [my a (by omega), m₁, hS.mem]⟩
  case deleteDeadGate J =>
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteDeadGateCode (L := ⟨b, N, E, n⟩) x (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) hc h4 hw
      (haddr.of_le (by dsimp only [Layout.phiAddr]; omega)) hI' hP
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    exact ⟨y, ey.mono (by omega), Iy, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      fun a ha => by rw [my a (by omega), hS.mem]⟩
  case deleteShortEqn e =>
    obtain ⟨x₁, e₁, m₁, v₁, r₁⟩ := exec_eqnArg (N := N) (e := e) x (by regs_frame) (by regs_frame)
      (haddr.of_le (by omega))
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) x₁ (by regs_frame)
      (by regs_frame) (by regs_frame) v₁ (by dsimp only; omega) h4 hw
      (haddr.of_le (by dsimp only [Layout.phiAddr]; omega)) (by rw [m₁]; exact hI') hP
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    exact ⟨y, (e₁.seq ey).mono (by omega), by rw [pApplyStep_deleteShortEqn P]; exact Iy,
      (ry (by decide)).trans (by regs_frame), (ry (by decide)).trans (by regs_frame),
      (ry (by decide)).trans (by regs_frame), (ry (by decide)).trans (by regs_frame),
      fun a ha => by rw [my a (by omega), m₁, hS.mem]⟩
  case deleteUnitParam p e =>
    obtain ⟨x₁, e₁, m₁, v₁, r₁⟩ := exec_copyReg (w := w) (v := e) Reg.eqnIdx Reg.argQ x
      (by regs_frame)
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_pUnitDeleteCode (L := ⟨b, N, E, n⟩) x₁ (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) v₁ hc.1 hc.2 hw
      (htop ▸ haddr) (by rw [m₁]; exact hI') hP hk
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    rw [htop] at my
    exact ⟨y, (e₁.seq ey).mono (by omega), Iy, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame, fun a ha => by rw [my a (by omega), m₁, hS.mem]⟩
  case moveAffine J =>
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_moveAffineStepCode (L := ⟨b, N, E, n⟩) x (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) hc.1 hc.2 h4 hw
      (haddr.of_le (by dsimp only [Layout.phiAddr]; omega)) hI' hP
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    exact ⟨y, ey.mono (by omega), Iy, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      fun a ha => by rw [my a (by omega), hS.mem]⟩
  case degeneratePair p =>
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_degeneratePairCode (L := ⟨b, N, E, n⟩) x (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hc h4 hw h8
      (haddr.of_le (by dsimp only [Layout.pairAddr]; omega)) hI' hP
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    exact ⟨y, ey.mono (by omega), Iy, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      fun a ha => by rw [my a (by omega), hS.mem]⟩
  case partnersShareChild p =>
    obtain ⟨y, ey, Iy, yb, yN, yE, yn, my⟩ := exec_partnersShareChildCode (L := ⟨b, N, E, n⟩) x
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hc h4 hw h8
      (haddr.of_le (by dsimp only [Layout.pairAddr]; omega)) hI' hP
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy my
    exact ⟨y, ey.mono (by omega), Iy, yb, yN, yE, yn, fun a ha => by rw [my a (by omega), hS.mem]⟩
  case pairInSystem p =>
    obtain ⟨y, ey, Iy, yb, yN, yE, yn, my⟩ := exec_pairInSystemCode (L := ⟨b, N, E, n⟩) x
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hc h4 hw h8
      (htop ▸ haddr) hI' hP hk
    dsimp only at ey my
    rw [htop] at my
    exact ⟨y, ey.mono (by omega), Iy, yb, yN, yE, yn, fun a ha => by rw [my a (by omega), hS.mem]⟩
  case andOnPair G p =>
    obtain ⟨x₁, e₁, m₁, v₁, q₁, r₁⟩ := exec_pairArgs (w := w) (G := G) (p := p) x (by regs_frame)
      (by regs_frame)
    obtain ⟨y, ey, Iy, yb, yN, yE, yn, my⟩ := exec_andOnPairCode (L := ⟨b, N, E, n⟩) x₁
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) v₁ q₁ hc.2 hc.1 h4 hw h8
      (htop ▸ hspill) (by rw [m₁]; exact hI') hP hk
    dsimp only at ey my
    rw [htop] at my
    exact ⟨y, (e₁.seq ey).mono (by omega), Iy, yb, yN, yE, yn,
      fun a ha => by rw [my a (by omega), m₁, hS.mem]⟩
  case swapAuxIn G =>
    obtain ⟨y, ey, Iy, yb, yN, yE, yn, my⟩ := exec_swapAuxInCode (L := ⟨b, N, E, n⟩) x
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hc h4 hw
      haddr hI' hP hk
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey my
    exact ⟨y, ey.mono (by omega), Iy, yb, yN, yE, yn, fun a ha => by rw [my a (by omega), hS.mem]⟩
  case pairCreation G =>
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_pairCreationCode (L := ⟨b, N, E, n⟩) x (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) hc h4 hw
      (hspill.of_le (by dsimp only [Layout.pairAddr]; omega)) hI' hP
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    exact ⟨y, ey.mono (by omega), Iy, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      fun a ha => by rw [my a (by omega), hS.mem]⟩

/-- **One step of the packed refuter on the memory image.** With the base address `b`, the name
bound `N` and the numbers `E` and `n` of equation words and parameter rows in `Reg.base`,
`Reg.argN`, `Reg.numE` and `Reg.numIn`, and the tag and the arguments of a step `c` in `Reg.argA`,
`Reg.passVar` and `Reg.argQ` (`StepRegs`), for the image of `P` at `b` with `CodeOK N E n P`, at
most `N` pair records and the arguments of `c` within range (`StepArgsOK`), `stepCode` turns the
image of `P` into the image of `pApplyStep N E P c` within `stepTime N E n k c` instructions, `k`
the number of pair records, at every width `w ≥ N + 2` at which the end `Z + E + N + 1` of the
scratch window of the oracle and the end `Z + 11` of the spill cells of Case 5a fit, `Z = top`
(`Layout.top`, the first address past the image); the word bounds `4 ≤ w` and `8 N + 1 < 2 ^ w`
of the step programs follow from these. It keeps `Reg.base`, `Reg.argN`, `Reg.numE` and
`Reg.numIn`, and every cell below `b` or from both ends on. -/
theorem exec_stepCode {w b N E n : ℕ} {P : PackedState} {c : StepChoice} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hr : StepRegs x.regs c) (hc : StepArgsOK N E P c)
    (hw : N + 2 ≤ w) (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hspill : Fits w (Layout.top ⟨b, N, E, n⟩ + 11)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w stepCode x y (stepTime N E n P.pairs.length c) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P c) y.mem ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n ∧
      ∀ a, (a < b ∨ (Layout.top ⟨b, N, E, n⟩ + E + N + 1 ≤ a ∧
        Layout.top ⟨b, N, E, n⟩ + 11 ≤ a)) → y.mem a = x.mem a := by
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  rw [htop] at haddr hspill ⊢
  -- the word bounds `4 ≤ w` and `8 N + 1` follow from `N + 2 ≤ w` and the end of the spill cells
  have h4 : 4 ≤ w := by
    have h16 : 16 < 2 ^ w := hspill.of_le (by omega)
    by_contra h
    have : 2 ^ w ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h8 : Fits w (8 * N + 1) := by
    rcases Nat.lt_or_ge N 6 with hN6 | hN6
    · exact hspill.of_le (by omega)
    · have h1 : N - 3 < 2 ^ (N - 3) := Nat.lt_two_pow_self
      have h2 : 2 ^ (N + 2) = 2 ^ (N - 3) * 32 := by
        rw [show N + 2 = N - 3 + 5 by omega, Nat.pow_add]
      exact Fits.mono (show 8 * N + 1 < 2 ^ (N + 2) by rw [h2]; omega) hw
  obtain ⟨y, ey, hy⟩ := exec_dispatch (T := stepTime N E n P.pairs.length c - dispatchTime c) x hr
    h4 fun x' hS => exec_branchCode x' hS hb hN hE hn hr hc h4 hw h8 haddr hspill hI hP hk
  exact ⟨y, ey.mono (Nat.sub_add_cancel (dispatchTime_le N E n _ c)).le, hy⟩

/-- **One step of the refuter on the memory image of a represented state.** On the image of a
packed state `P` that represents a valid state `S` (`Rep`), at a step `c` chosen by `chooseStep?`
whose tag and arguments are in the registers (`StepRegs`), when the fresh equation name of `S` is
below `E`, `stepCode` reaches within `stepTime N E n k c` instructions (`k` the number of pair
records, in the library's Word-RAM cost model) the image of a packed state that represents
`applyStep S c`, under the width and register hypotheses of `exec_stepCode`, keeping the same
registers and cells. -/
theorem Rep.exec_stepCode {w b N E n : ℕ} {P : PackedState}
    {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n} {f : BooleanFunction n}
    {c : StepChoice} (x : Data 32) (hR : Rep N E P S)
    (hS : S.Valid f) (hch : chooseStep? S = some c) (hfresh : S.freshEqn < E)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hr : StepRegs x.regs c) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hspill : Fits w (Layout.top ⟨b, N, E, n⟩ + 11)) (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y P', ExecWithin w stepCode x y (stepTime N E n P.pairs.length c) ∧
      Stored ⟨b, N, E, n⟩ P' y.mem ∧ Rep N E P' (applyStep S c) ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n ∧
      ∀ a, (a < b ∨ (Layout.top ⟨b, N, E, n⟩ + E + N + 1 ≤ a ∧
        Layout.top ⟨b, N, E, n⟩ + 11 ≤ a)) → y.mem a = x.mem a := by
  obtain ⟨y, ey, Iy, hy⟩ := Refuter4n.exec_stepCode x hb hN hE hn hr
    (hR.stepArgsOK hS hch hfresh) hw haddr hspill hI (hR.codeOK hS)
    (hR.length_pairs_le hS)
  exact ⟨y, _, ey, Iy, hR.pApplyStep hS hch hfresh, hy⟩

end Cslib.Algorithms.WordRAM.Refuter4n
