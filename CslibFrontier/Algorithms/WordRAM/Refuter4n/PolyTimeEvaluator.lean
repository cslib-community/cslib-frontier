/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.Evaluator
public import CslibFrontier.Computability.WordRAM.MapOp
public import CslibFrontier.Computability.WordRAM.MemoryWindow
public import CslibFrontier.Computability.WordRAM.OfTuring
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.WordRAM.BoundedExecReplay
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Polynomial-time framed Word-RAM evaluators from multi-tape Turing machines

This module resolves the polynomial-time evaluator adapter of issue `#4322` (Milestone 4): any
polynomial-time Boolean function family `f : ∀ n, BooleanFunction n`
(`Turing.MultiTapeTM.ComputableInPolyTime` on `encBits → encBool`) yields one uniform
`FramedEvaluator f (OfTuring.regs k + 8)` whose workspace `space n` and per-call instruction bound
`cost n` are both `Cslib.PolynomiallyBounded` (`exists_framedEvaluator_of_computableInPolyTime`).

**Construction.** Given a `k`-tape machine `tm` with `m = Fintype.card Q` states halting within
`D * (n + 1) ^ deg` steps (`1 ≤ D`), the single fixed standard-basis program `tmEvalCode` works
uniformly for every input length `n` from arbitrary dirty memory and registers:
1. `spanCode` computes `S = evalSpan k m D deg n`, i.e.
   `n + 1 + (2 k + 1) * (D * (n + 1)^deg + 1) + m + 3`, in `deg + 11` instructions;
2. `pow2Code` computes the virtual window size `M = evalWindow k m D deg n = 2 ^ ⌈log₂ S⌉`
   (which satisfies `S ≤ M < 2 * S`, so `M` is polynomial in `n`) by doubling in `3 * ⌈log₂ S⌉ + 3`
   instructions;
3. `zeroWinCode` zeroes the caller window `[b, b + M)` in `5 * M + 5` instructions;
4. `unpackCode` writes `n` at `b` and unpacks the `n` bits of `pointWord x` into `[b + 1, b + n]`
   in `8 * n + 5` instructions;
5. `zeroBankCode` zeroes the `OfTuring.regs k` simulator registers in `OfTuring.regs k`
   instructions;
6. `MemoryWindow.compile ((OfTuring.simCode tm.tr tm.q₀ e).mapOp Basis.additiveHomStandard)` runs
   the Turing-machine simulator inside `[b, b + M)` at virtual width `w₀ = ⌈log₂ S⌉` in at most
   `3 * OfTuring.simTime k m (D * (n + 1) ^ deg)` instructions, using `ExecBoundedExact.replay` to
   replace the unzeroed suffix beyond `2 ^ w₀` and `MemoryWindow.execWithin` to rebase all memory
   accesses into `[b, b + M)` while preserving every memory cell outside `[b, b + M)`.

Because `Fits w (b + M)` implies `M < 2 ^ w` and hence `w₀ < w` and `S < 2 ^ w`, every constant,
intermediate polynomial value, virtual width, and simulator address fits automatically at every
width `w ≥ n + 1` admitted by `FramedEvaluator`.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.evalSpan`,
  `Cslib.Algorithms.WordRAM.Refuter4n.evalWindow`,
  `Cslib.Algorithms.WordRAM.Refuter4n.evalCost`: polynomial workspace and per-call cost bounds.
* `Cslib.Algorithms.WordRAM.Refuter4n.tmEvalCode`: one uniform standard-basis Word-RAM evaluator
  program for a multi-tape Turing machine.
* `Cslib.Algorithms.WordRAM.Refuter4n.tmFramedEvaluator`: the uniform `FramedEvaluator` built from
  a polynomial-time multi-tape Turing machine.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.polynomiallyBounded_evalWindow`,
  `Cslib.Algorithms.WordRAM.Refuter4n.polynomiallyBounded_evalCost`: both the workspace and the
  per-call instruction bound are polynomially bounded in `n`.
* `Cslib.Algorithms.WordRAM.Refuter4n.exists_framedEvaluator_of_computableInPolyTime`: every
  polynomial-time Boolean function family has a uniform `FramedEvaluator` with polynomially bounded
  workspace and per-call cost.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.BitString Turing

/-! ### Workspace and cost bounds -/

/-- Upper bound strictly exceeding `OfTuring.simBound k m n (D * (n + 1) ^ deg)` and every
intermediate arithmetic value used to compute it. -/
@[expose] def evalSpan (k m D deg n : ℕ) : ℕ :=
  n + 1 + (2 * k + 1) * (D * (n + 1) ^ deg + 1) + m + 3

/-- Power-of-two virtual memory window size `2 ^ ⌈log₂ (evalSpan k m D deg n)⌉`. -/
@[expose] def evalWindow (k m D deg n : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (evalSpan k m D deg n)

/-- Per-call Word-RAM instruction bound of `tmEvalCode`. -/
@[expose] def evalCost (k m D deg n : ℕ) : ℕ :=
  deg + 11 + (3 * evalWindow k m D deg n + 3) + (5 * evalWindow k m D deg n + 5) +
    (8 * n + 5) + OfTuring.regs k + 3 * OfTuring.simTime k m (D * (n + 1) ^ deg)

private theorem six_le_evalSpan (k m D deg n : ℕ) (hD : 1 ≤ D) :
    6 ≤ evalSpan k m D deg n := by
  have hpow : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 : 1 ≤ D * (n + 1) ^ deg := Nat.mul_le_mul hD hpow
  have h2 : 2 ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) := by
    have hmul : 1 * 2 ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold evalSpan
  omega

private theorem evalSpan_le_evalWindow (k m D deg n : ℕ) :
    evalSpan k m D deg n ≤ evalWindow k m D deg n :=
  Nat.le_pow_clog Nat.one_lt_two _

private theorem evalWindow_lt_two_mul_evalSpan (k m D deg n : ℕ) (hD : 1 ≤ D) :
    evalWindow k m D deg n < 2 * evalSpan k m D deg n := by
  have hs : 2 ≤ evalSpan k m D deg n := by have := six_le_evalSpan k m D deg n hD; omega
  set c := Nat.clog 2 (evalSpan k m D deg n)
  have hcpos : 1 ≤ c := Nat.clog_pos Nat.one_lt_two (by omega)
  have hlt : 2 ^ (c - 1) < evalSpan k m D deg n := by
    by_contra h
    have hle : evalSpan k m D deg n ≤ 2 ^ (c - 1) := Nat.le_of_not_lt h
    have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 hle
    omega
  change 2 ^ c < 2 * evalSpan k m D deg n
  have hpow : 2 ^ c = 2 * 2 ^ (c - 1) := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ, mul_comm]
  omega

private theorem three_le_clog_evalSpan (k m D deg n : ℕ) (hD : 1 ≤ D) :
    3 ≤ Nat.clog 2 (evalSpan k m D deg n) := by
  have hs := six_le_evalSpan k m D deg n hD
  by_contra h
  have hle : Nat.clog 2 (evalSpan k m D deg n) ≤ 2 := by omega
  have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).1 hle
  omega

private theorem simBound_lt_evalSpan {k m D deg n t : ℕ} (ht : t ≤ D * (n + 1) ^ deg) :
    OfTuring.simBound k m n t < evalSpan k m D deg n := by
  have hmul : 2 * k * (t + 1) ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold OfTuring.simBound evalSpan
  omega

private theorem evalWindow_le_evalCost (k m D deg n : ℕ) :
    evalWindow k m D deg n ≤ evalCost k m D deg n := by
  unfold evalCost
  omega

/-- `evalWindow k m D deg` is polynomially bounded in `n`. -/
theorem polynomiallyBounded_evalWindow (k m D deg : ℕ) (hD : 1 ≤ D) :
    PolynomiallyBounded (evalWindow k m D deg) := by
  have hspan : PolynomiallyBounded (evalSpan k m D deg) := by
    unfold evalSpan
    exact ((((PolynomiallyBounded.id.add (.const 1)).add
      ((PolynomiallyBounded.const (2 * k + 1)).mul
        (((PolynomiallyBounded.const D).mul
          ((PolynomiallyBounded.id.add (.const 1)).pow deg)).add (.const 1)))).add
      (.const m)).add (.const 3))
  exact ((PolynomiallyBounded.const 2).mul hspan).mono_of_le
    fun n => (evalWindow_lt_two_mul_evalSpan k m D deg n hD).le

/-- `evalCost k m D deg` is polynomially bounded in `n`. -/
theorem polynomiallyBounded_evalCost (k m D deg : ℕ) (hD : 1 ≤ D) :
    PolynomiallyBounded (evalCost k m D deg) := by
  have hw := polynomiallyBounded_evalWindow k m D deg hD
  have hsim : PolynomiallyBounded (fun n => OfTuring.simTime k m (D * (n + 1) ^ deg)) := by
    unfold OfTuring.simTime
    exact (PolynomiallyBounded.const (2 * k + 13)).add
      ((((PolynomiallyBounded.const D).mul
        ((PolynomiallyBounded.id.add (.const 1)).pow deg)).mul
        (.const (OfTuring.stepCost k m + 2))))
  unfold evalCost
  exact ((((((PolynomiallyBounded.const (deg + 11)).add
    (((PolynomiallyBounded.const 3).mul hw).add (.const 3))).add
    (((PolynomiallyBounded.const 5).mul hw).add (.const 5))).add
    (((PolynomiallyBounded.const 8).mul PolynomiallyBounded.id).add (.const 5))).add
    (.const (OfTuring.regs k))).add ((PolynomiallyBounded.const 3).mul hsim))

/-! ### Registers and subprograms -/

section Program

/-- Register bank of the `MemoryWindow`-compiled Turing-machine simulator (`OfTuring.regs k + 3`
registers) inside `OfTuring.regs k + 8`. -/
private abbrev winBank (k : ℕ) : Fin (OfTuring.regs k + 3) → Fin (OfTuring.regs k + 8) :=
  Fin.castAdd 5

/-- Workspace base address register (`MemoryWindow.Reg.base`). -/
private abbrev eBase (k : ℕ) : Fin (OfTuring.regs k + 8) := winBank k MemoryWindow.Reg.base

/-- Virtual word modulus register (`MemoryWindow.Reg.modulus`). -/
private abbrev eMod (k : ℕ) : Fin (OfTuring.regs k + 8) := winBank k MemoryWindow.Reg.modulus

/-- Address temporary register (`MemoryWindow.Reg.address`). -/
private abbrev eAddr (k : ℕ) : Fin (OfTuring.regs k + 8) := winBank k MemoryWindow.Reg.address

/-- Input length register `n`. -/
private abbrev eLen (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 3, by omega⟩

/-- Packed point register `pointWord x`. -/
private abbrev eInp (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 4, by omega⟩

/-- Scratch register `1`. -/
private abbrev eTmp1 (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 5, by omega⟩

/-- Scratch register `2`. -/
private abbrev eTmp2 (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 6, by omega⟩

/-- Scratch register `3`. -/
private abbrev eTmp3 (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 7, by omega⟩

/-- Result register (`OfTuring.rVal` inside the simulator bank). -/
private abbrev eOut (k : ℕ) : Fin (OfTuring.regs k + 8) := winBank k (OfTuring.rVal.castAdd 3)

private theorem eBase_val (k : ℕ) : (eBase k).val = OfTuring.regs k := rfl
private theorem eMod_val (k : ℕ) : (eMod k).val = OfTuring.regs k + 1 := rfl
private theorem eAddr_val (k : ℕ) : (eAddr k).val = OfTuring.regs k + 2 := rfl

private theorem fin_ne_of_val {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun he => h (congrArg Fin.val he)

/-- Multiply `eTmp1` by `eTmp2` `d` times (`eTmp1 ← eTmp1 * eTmp2 ^ d`). -/
private def powCode (k : ℕ) : ℕ → Code .standard (OfTuring.regs k + 8)
  | 0 => .skip
  | d + 1 => .seq (powCode k d) (.op (.bin .mul (eTmp1 k) (eTmp1 k) (eTmp2 k)))

private theorem exec_powCode {k w baseVal : ℕ} (d : ℕ) (x : Data (OfTuring.regs k + 8))
    (h1 : x.regs (eTmp1 k) = 1) (h2 : x.regs (eTmp2 k) = baseVal)
    (hfit : ∀ j ≤ d, Fits w (baseVal ^ j)) :
    ∃ y, ExecWithin w (powCode k d) x y d ∧ y.mem = x.mem ∧
      y.regs (eTmp1 k) = baseVal ^ d ∧ y.regs (eTmp2 k) = baseVal ∧
      y.regs (eBase k) = x.regs (eBase k) ∧ y.regs (eLen k) = x.regs (eLen k) ∧
      y.regs (eInp k) = x.regs (eInp k) := by
  induction d with
  | zero => exact ⟨x, ⟨0, le_rfl, .skip⟩, rfl, h1, h2, rfl, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨y₁, e₁, m₁, t₁, t₂, hb, hl, hi⟩ := ih fun j hj => hfit j (by omega)
    have hf : Fits w (y₁.regs (eTmp1 k) * y₁.regs (eTmp2 k)) := by
      rw [t₁, t₂, ← pow_succ]; exact hfit (d + 1) le_rfl
    refine ⟨y₁.set (eTmp1 k) (y₁.regs (eTmp1 k) * y₁.regs (eTmp2 k)),
      e₁.seq (Exec.bin hf).within, m₁, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Data.set_regs, Function.update_self, t₁, t₂, pow_succ]
    · rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by simp)), t₂]
    · rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by rw [eBase_val]; simp)), hb]
    · rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by simp)), hl]
    · rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by simp)), hi]

/-- Compute `evalSpan k m D deg n` into `eTmp1` from `n` in `eLen`. -/
private def spanCode (k m D deg : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (.op (.const (eTmp1 k) 1)) <|
  .seq (.op (.bin .add (eTmp2 k) (eLen k) (eTmp1 k))) <|
  .seq (powCode k deg) <|
  .seq (.op (.const (eTmp3 k) D)) <|
  .seq (.op (.bin .mul (eTmp1 k) (eTmp3 k) (eTmp1 k))) <|
  .seq (.op (.const (eTmp3 k) 1)) <|
  .seq (.op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) <|
  .seq (.op (.const (eTmp3 k) (2 * k + 1))) <|
  .seq (.op (.bin .mul (eTmp1 k) (eTmp3 k) (eTmp1 k))) <|
  .seq (.op (.bin .add (eTmp1 k) (eTmp2 k) (eTmp1 k))) <|
  .seq (.op (.const (eTmp3 k) (m + 3))) <|
  .op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))

private theorem exec_spanCode {k m D deg w n : ℕ} (hD : 1 ≤ D)
    (x : Data (OfTuring.regs k + 8)) (hlen : x.regs (eLen k) = n)
    (hfit : Fits w (evalSpan k m D deg n)) :
    ∃ y, ExecWithin w (spanCode k m D deg) x y (deg + 11) ∧ y.mem = x.mem ∧
      y.regs (eTmp1 k) = evalSpan k m D deg n ∧
      y.regs (eBase k) = x.regs (eBase k) ∧ y.regs (eLen k) = n ∧
      y.regs (eInp k) = x.regs (eInp k) := by
  have hpow1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hDpow : D * (n + 1) ^ deg ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hfit1 : Fits w 1 := hfit.of_le (by unfold evalSpan; omega)
  have hfitn1 : Fits w (n + 1) := hfit.of_le (by unfold evalSpan; omega)
  have hfitPow : ∀ j ≤ deg, Fits w ((n + 1) ^ j) := fun j hj =>
    hfit.of_le (by
      have h1 : (n + 1) ^ j ≤ (n + 1) ^ deg := Nat.pow_le_pow_right (Nat.succ_pos _) hj
      have h2 : (n + 1) ^ deg ≤ D * (n + 1) ^ deg := Nat.le_mul_of_pos_left _ hD
      unfold evalSpan; omega)
  have hfitD : Fits w D := hfit.of_le (by
    have : D ≤ D * (n + 1) ^ deg := Nat.le_mul_of_pos_right _ hpow1
    unfold evalSpan; omega)
  have hfitDP : Fits w (D * (n + 1) ^ deg) := hfit.of_le (by unfold evalSpan; omega)
  have hfitDP1 : Fits w (D * (n + 1) ^ deg + 1) :=
    hfit.of_le (by
      have : D * (n + 1) ^ deg + 1 ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      unfold evalSpan; omega)
  have hfit2k : Fits w (2 * k + 1) :=
    hfit.of_le (by
      have : 2 * k + 1 ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      unfold evalSpan; omega)
  have hfitProd : Fits w ((2 * k + 1) * (D * (n + 1) ^ deg + 1)) :=
    hfit.of_le (by unfold evalSpan; omega)
  have hfitMid : Fits w (n + 1 + (2 * k + 1) * (D * (n + 1) ^ deg + 1)) :=
    hfit.of_le (by unfold evalSpan; omega)
  have hfitM3 : Fits w (m + 3) := hfit.of_le (by unfold evalSpan; omega)
  let x₁ := x.set (eTmp1 k) 1
  have e₁ : ExecWithin (B := .standard) w (.op (.const (eTmp1 k) 1)) x x₁ 1 :=
    (Exec.const hfit1).within
  have hl₁ : x₁.regs (eLen k) = n := by
    rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by simp)), hlen]
  have ht₁ : x₁.regs (eTmp1 k) = 1 := by simp [x₁]
  let x₂ := x₁.set (eTmp2 k) (n + 1)
  have e₂ : ExecWithin (B := .standard) w
      (.op (.bin .add (eTmp2 k) (eLen k) (eTmp1 k))) x₁ x₂ 1 := by
    have : x₁.regs (eLen k) + x₁.regs (eTmp1 k) = n + 1 := by rw [hl₁, ht₁]
    simpa [x₂, this] using (Exec.bin (f := .add) (d := eTmp2 k)
      (i := eLen k) (j := eTmp1 k) (x := x₁) (by rw [BinOp.eval, this]; exact hfitn1)).within
  have ht₁' : x₂.regs (eTmp1 k) = 1 := by
    rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by simp)), ht₁]
  have ht₂' : x₂.regs (eTmp2 k) = n + 1 := by simp [x₂]
  obtain ⟨y, ey, my, yt₁, yt₂, yb, yl, yi⟩ := exec_powCode deg x₂ ht₁' ht₂' hfitPow
  have hb₂ : x₂.regs (eBase k) = x.regs (eBase k) := by
    simp only [x₂, x₁, Data.set_regs]
    rw [Function.update_of_ne (fin_ne_of_val (by rw [eBase_val]; simp)),
      Function.update_of_ne (fin_ne_of_val (by rw [eBase_val]; simp))]
  have hl₂ : x₂.regs (eLen k) = n := by
    simp only [x₂, Data.set_regs]
    rw [Function.update_of_ne (fin_ne_of_val (by simp)), hl₁]
  have hi₂ : x₂.regs (eInp k) = x.regs (eInp k) := by
    simp only [x₂, x₁, Data.set_regs]
    rw [Function.update_of_ne (fin_ne_of_val (by simp)),
      Function.update_of_ne (fin_ne_of_val (by simp))]
  have hne : ∀ (a b : Fin (OfTuring.regs k + 8)), a.val ≠ b.val → a ≠ b := fun _ _ => fin_ne_of_val
  let y₁ := y.set (eTmp3 k) D
  let y₂ := y₁.set (eTmp1 k) (D * (n + 1) ^ deg)
  let y₃ := y₂.set (eTmp3 k) 1
  let y₄ := y₃.set (eTmp1 k) (D * (n + 1) ^ deg + 1)
  let y₅ := y₄.set (eTmp3 k) (2 * k + 1)
  let y₆ := y₅.set (eTmp1 k) ((2 * k + 1) * (D * (n + 1) ^ deg + 1))
  let y₇ := y₆.set (eTmp1 k) (n + 1 + (2 * k + 1) * (D * (n + 1) ^ deg + 1))
  let y₈ := y₇.set (eTmp3 k) (m + 3)
  let y₉ := y₈.set (eTmp1 k) (evalSpan k m D deg n)
  have g₁ : ExecWithin (B := .standard) w (.op (.const (eTmp3 k) D)) y y₁ 1 :=
    (Exec.const hfitD).within
  have g₂ : ExecWithin (B := .standard) w
      (.op (.bin .mul (eTmp1 k) (eTmp3 k) (eTmp1 k))) y₁ y₂ 1 := by
    have hv : y₁.regs (eTmp3 k) * y₁.regs (eTmp1 k) = D * (n + 1) ^ deg := by
      simp only [y₁, Data.set_regs, Function.update_self]
      rw [Function.update_of_ne (hne _ _ (by simp)), yt₁]
    simpa [y₂, hv] using (Exec.bin (f := .mul) (d := eTmp1 k) (i := eTmp3 k) (j := eTmp1 k)
      (x := y₁) (by rw [BinOp.eval, hv]; exact hfitDP)).within
  have g₃ : ExecWithin (B := .standard) w (.op (.const (eTmp3 k) 1)) y₂ y₃ 1 :=
    (Exec.const hfit1).within
  have g₄ : ExecWithin (B := .standard) w
      (.op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) y₃ y₄ 1 := by
    have hv : y₃.regs (eTmp1 k) + y₃.regs (eTmp3 k) = D * (n + 1) ^ deg + 1 := by
      simp only [y₃, y₂, Data.set_regs, Function.update_self]
      rw [Function.update_of_ne (hne _ _ (by simp)), Function.update_self]
    simpa [y₄, hv] using (Exec.bin (f := .add) (d := eTmp1 k) (i := eTmp1 k) (j := eTmp3 k)
      (x := y₃) (by rw [BinOp.eval, hv]; exact hfitDP1)).within
  have g₅ : ExecWithin (B := .standard) w (.op (.const (eTmp3 k) (2 * k + 1))) y₄ y₅ 1 :=
    (Exec.const hfit2k).within
  have g₆ : ExecWithin (B := .standard) w
      (.op (.bin .mul (eTmp1 k) (eTmp3 k) (eTmp1 k))) y₅ y₆ 1 := by
    have hv : y₅.regs (eTmp3 k) * y₅.regs (eTmp1 k) = (2 * k + 1) * (D * (n + 1) ^ deg + 1) := by
      simp only [y₅, y₄, Data.set_regs, Function.update_self]
      rw [Function.update_of_ne (hne _ _ (by simp)), Function.update_self]
    simpa [y₆, hv] using (Exec.bin (f := .mul) (d := eTmp1 k) (i := eTmp3 k) (j := eTmp1 k)
      (x := y₅) (by rw [BinOp.eval, hv]; exact hfitProd)).within
  have g₇ : ExecWithin (B := .standard) w
      (.op (.bin .add (eTmp1 k) (eTmp2 k) (eTmp1 k))) y₆ y₇ 1 := by
    have ht2₆ : y₆.regs (eTmp2 k) = n + 1 := by
      simp only [y₆, y₅, y₄, y₃, y₂, y₁, Data.set_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by simp))]
      exact yt₂
    have hv : y₆.regs (eTmp2 k) + y₆.regs (eTmp1 k) =
        n + 1 + (2 * k + 1) * (D * (n + 1) ^ deg + 1) := by
      rw [ht2₆]; simp [y₆]
    simpa [y₇, hv] using (Exec.bin (f := .add) (d := eTmp1 k) (i := eTmp2 k) (j := eTmp1 k)
      (x := y₆) (by rw [BinOp.eval, hv]; exact hfitMid)).within
  have g₈ : ExecWithin (B := .standard) w (.op (.const (eTmp3 k) (m + 3))) y₇ y₈ 1 :=
    (Exec.const hfitM3).within
  have g₉ : ExecWithin (B := .standard) w
      (.op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) y₈ y₉ 1 := by
    have hv : y₈.regs (eTmp1 k) + y₈.regs (eTmp3 k) = evalSpan k m D deg n := by
      simp only [y₈, y₇, Data.set_regs, Function.update_self]
      rw [Function.update_of_ne (hne _ _ (by simp)), Function.update_self]
      unfold evalSpan; omega
    simpa [y₉, hv] using (Exec.bin (f := .add) (d := eTmp1 k) (i := eTmp1 k) (j := eTmp3 k)
      (x := y₈) (by rw [BinOp.eval, hv]; exact hfit)).within
  have hall := e₁.seq (e₂.seq (ey.seq (g₁.seq (g₂.seq (g₃.seq (g₄.seq
    (g₅.seq (g₆.seq (g₇.seq (g₈.seq g₉))))))))))
  refine ⟨y₉, hall.mono (by omega), my, by simp [y₉], ?_, ?_, ?_⟩
  · simp only [y₉, y₈, y₇, y₆, y₅, y₄, y₃, y₂, y₁, Data.set_regs]
    repeat rw [Function.update_of_ne (hne _ _ (by rw [eBase_val]; simp))]
    exact yb.trans hb₂
  · simp only [y₉, y₈, y₇, y₆, y₅, y₄, y₃, y₂, y₁, Data.set_regs]
    repeat rw [Function.update_of_ne (hne _ _ (by simp))]
    exact yl.trans hl₂
  · simp only [y₉, y₈, y₇, y₆, y₅, y₄, y₃, y₂, y₁, Data.set_regs]
    repeat rw [Function.update_of_ne (hne _ _ (by simp))]
    exact yi.trans hi₂

/-- Compute `2 ^ ⌈log₂ s⌉` into `eMod` from `s` in `eTmp1`. -/
private def pow2Code (k : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (.op (.const (eMod k) 1))
    (.loop (.lt (eMod k) (eTmp1 k)) (.op (.bin .add (eMod k) (eMod k) (eMod k))))

private theorem exec_pow2Loop {k w s : ℕ} (hfit : Fits w (2 ^ Nat.clog 2 s)) :
    ∀ d j (x : Data (OfTuring.regs k + 8)), j + d = Nat.clog 2 s →
      x.regs (eTmp1 k) = s → x.regs (eMod k) = 2 ^ j →
      ∃ y, ExecWithin w (.loop (.lt (eMod k) (eTmp1 k))
            (.op (.bin .add (eMod k) (eMod k) (eMod k)))) x y (3 * d + 2) ∧
        y.mem = x.mem ∧ y.regs (eMod k) = 2 ^ Nat.clog 2 s ∧
        ∀ r : Fin (OfTuring.regs k + 8), r ≠ eMod k → y.regs r = x.regs r := by
  intro d
  induction d with
  | zero =>
    intro j x hj ht hm
    have hjeq : j = Nat.clog 2 s := by omega
    subst hjeq
    have hge : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog Nat.one_lt_two s
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), rfl, hm, fun _ _ => rfl⟩
    simp only [Cond.holds_lt, hm, ht]; omega
  | succ d ih =>
    intro j x hj ht hm
    have hlt : 2 ^ j < s := by
      by_contra h
      have hle : s ≤ 2 ^ j := Nat.le_of_not_lt h
      have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 hle
      omega
    have hstepFit : Fits w (x.regs (eMod k) + x.regs (eMod k)) := by
      rw [hm, ← two_mul, ← pow_succ']
      exact hfit.of_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    let x₁ := x.set (eMod k) (x.regs (eMod k) + x.regs (eMod k))
    have e₁ : ExecWithin w (.op (.bin .add (eMod k) (eMod k) (eMod k))) x x₁ 1 :=
      (Exec.bin hstepFit).within
    have hm₁ : x₁.regs (eMod k) = 2 ^ (j + 1) := by
      simp only [x₁, Data.set_regs, Function.update_self, hm, ← two_mul, pow_succ']
    have ht₁ : x₁.regs (eTmp1 k) = s := by
      rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by rw [eMod_val]; simp)), ht]
    obtain ⟨y, e₂, my, ym, yr⟩ := ih (j + 1) x₁ (by omega) ht₁ hm₁
    have hcond : (Cond.lt (eMod k) (eTmp1 k)).Holds x := by
      simp only [Cond.holds_lt, hm, ht]; exact hlt
    refine ⟨y, (ExecWithin.loop_iter hcond e₁ e₂).mono (by omega), my, ym, fun r hr => ?_⟩
    rw [yr r hr, Data.set_regs, Function.update_of_ne hr]

private theorem exec_pow2Code {k w s : ℕ} (x : Data (OfTuring.regs k + 8))
    (hs : x.regs (eTmp1 k) = s) (hfit : Fits w (2 ^ Nat.clog 2 s)) :
    ∃ y, ExecWithin w (pow2Code k) x y (3 * 2 ^ Nat.clog 2 s + 3) ∧ y.mem = x.mem ∧
      y.regs (eMod k) = 2 ^ Nat.clog 2 s ∧
      ∀ r : Fin (OfTuring.regs k + 8), r ≠ eMod k → y.regs r = x.regs r := by
  have h1 : Fits w 1 := hfit.of_le (Nat.one_le_pow _ _ Nat.zero_lt_two)
  let x₁ := x.set (eMod k) 1
  have e₁ : ExecWithin (B := .standard) w (.op (.const (eMod k) 1)) x x₁ 1 :=
    (Exec.const h1).within
  have hs₁ : x₁.regs (eTmp1 k) = s := by
    rw [Data.set_regs, Function.update_of_ne (fin_ne_of_val (by rw [eMod_val]; simp)), hs]
  obtain ⟨y, e₂, my, ym, yr⟩ :=
    exec_pow2Loop hfit (Nat.clog 2 s) 0 x₁ (Nat.zero_add _) hs₁ (by simp [x₁])
  have hcl : Nat.clog 2 s < 2 ^ Nat.clog 2 s := Nat.lt_two_pow_self
  refine ⟨y, (e₁.seq e₂).mono (by omega), my, ym, fun r hr => ?_⟩
  rw [yr r hr, Data.set_regs, Function.update_of_ne hr]

/-- Zero-fill `[eBase, eBase + eMod)`. -/
private def zeroWinCode (k : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (.op (.const (eTmp1 k) 0)) <|
  .seq (.op (.const (eTmp2 k) 0)) <|
  .seq (.op (.const (eTmp3 k) 1)) <|
  .loop (.lt (eTmp1 k) (eMod k))
    (.seq (.op (.bin .add (eAddr k) (eBase k) (eTmp1 k))) <|
     .seq (.op (.store (eAddr k) (eTmp2 k))) <|
     .op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k)))

private theorem exec_zeroWinCode {k w b M : ℕ} (x : Data (OfTuring.regs k + 8))
    (hb : x.regs (eBase k) = b) (hM : x.regs (eMod k) = M) (h1 : Fits w 1)
    (hfit : Fits w (b + M)) :
    ∃ y, ExecWithin w (zeroWinCode k) x y (5 * M + 5) ∧
      (∀ a < M, y.mem (b + a) = 0) ∧
      Modifies (Block.mk b M).footprint x.mem y.mem ∧
      y.regs (eBase k) = b ∧ y.regs (eMod k) = M ∧
      y.regs (eLen k) = x.regs (eLen k) ∧ y.regs (eInp k) = x.regs (eInp k) := by
  have hne : ∀ (a b : Fin (OfTuring.regs k + 8)), a.val ≠ b.val → a ≠ b := fun _ _ => fin_ne_of_val
  let x₀₁ := x.set (eTmp1 k) 0
  let x₀₂ := x₀₁.set (eTmp2 k) 0
  let x₁ := x₀₂.set (eTmp3 k) 1
  have e₁a : ExecWithin (B := .standard) w (.op (.const (eTmp1 k) 0)) x x₀₁ 1 :=
    (Exec.const (fits_zero w)).within
  have e₁b : ExecWithin (B := .standard) w (.op (.const (eTmp2 k) 0)) x₀₁ x₀₂ 1 :=
    (Exec.const (fits_zero w)).within
  have e₁c : ExecWithin (B := .standard) w (.op (.const (eTmp3 k) 1)) x₀₂ x₁ 1 :=
    (Exec.const h1).within
  let P (i : ℕ) (z : Data (OfTuring.regs k + 8)) : Prop :=
    z.regs (eBase k) = b ∧ z.regs (eMod k) = M ∧ z.regs (eTmp2 k) = 0 ∧ z.regs (eTmp3 k) = 1 ∧
      z.regs (eLen k) = x.regs (eLen k) ∧ z.regs (eInp k) = x.regs (eInp k) ∧
      (∀ a < i, z.mem (b + a) = 0) ∧ Modifies (Block.mk b M).footprint x.mem z.mem
  have hP₀ : P (x₁.regs (eTmp1 k)) x₁ := by
    have hi0 : x₁.regs (eTmp1 k) = 0 := by
      simp only [x₁, x₀₂, x₀₁, Data.set_regs]
      rw [Function.update_of_ne (hne _ _ (by simp)),
        Function.update_of_ne (hne _ _ (by simp)), Function.update_self]
    rw [hi0]
    refine ⟨?_, ?_, ?_, by simp [x₁], ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _),
      Modifies.refl _ _⟩
    · simp only [x₁, x₀₂, x₀₁, Data.set_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by rw [eBase_val]; simp))]
      exact hb
    · simp only [x₁, x₀₂, x₀₁, Data.set_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by rw [eMod_val]; simp))]
      exact hM
    · simp only [x₁, x₀₂, x₀₁, Data.set_regs]
      rw [Function.update_of_ne (hne _ _ (by simp)), Function.update_self]
    · simp only [x₁, x₀₂, x₀₁, Data.set_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by simp))]
    · simp only [x₁, x₀₂, x₀₁, Data.set_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by simp))]
  have hbody (z : Data (OfTuring.regs k + 8)) (hz : P (z.regs (eTmp1 k)) z)
      (hlt : z.regs (eTmp1 k) < M) :
      ∃ z', ExecWithin w
          (.seq (.op (.bin .add (eAddr k) (eBase k) (eTmp1 k))) <|
           .seq (.op (.store (eAddr k) (eTmp2 k))) <|
           .op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) z z' 3 ∧
        P (z.regs (eTmp1 k) + 1) z' ∧ z'.regs (eTmp1 k) = z.regs (eTmp1 k) + 1 := by
    obtain ⟨zb, zM, z2, z3, zl, zi, zzero, zmod⟩ := hz
    set i := z.regs (eTmp1 k)
    have hfa : Fits w (z.regs (eBase k) + z.regs (eTmp1 k)) := by
      rw [zb]; exact hfit.of_le (by omega)
    let z₁ := z.set (eAddr k) (b + i)
    have ez₁ : ExecWithin (B := .standard) w
        (.op (.bin .add (eAddr k) (eBase k) (eTmp1 k))) z z₁ 1 := by
      simpa [z₁, zb, i] using (Exec.bin (f := .add) (d := eAddr k) (i := eBase k) (j := eTmp1 k)
        (x := z) hfa).within
    let z₂ := z₁.write (b + i) 0
    have ez₂ : ExecWithin (B := .standard) w (.op (.store (eAddr k) (eTmp2 k))) z₁ z₂ 1 := by
      have ha : z₁.regs (eAddr k) = b + i := by simp [z₁]
      have hv : z₁.regs (eTmp2 k) = 0 := by
        rw [Data.set_regs, Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)), z2]
      simpa [z₂, ha, hv] using
        (Exec.store (B := .standard) (a := eAddr k) (s := eTmp2 k) (x := z₁)).within
    have hfi : Fits w (z₂.regs (eTmp1 k) + z₂.regs (eTmp3 k)) := by
      have hi1 : z₂.regs (eTmp1 k) = i := by
        simp only [z₂, z₁, Data.write_regs, Data.set_regs]
        rw [Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp))]
      have h31 : z₂.regs (eTmp3 k) = 1 := by
        simp only [z₂, z₁, Data.write_regs, Data.set_regs]
        rw [Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)), z3]
      rw [hi1, h31]; exact hfit.of_le (by omega)
    let z₃ := z₂.set (eTmp1 k) (i + 1)
    have ez₃ : ExecWithin (B := .standard) w
        (.op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) z₂ z₃ 1 := by
      have hv : z₂.regs (eTmp1 k) + z₂.regs (eTmp3 k) = i + 1 := by
        simp only [z₂, z₁, Data.write_regs, Data.set_regs]
        rw [Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)),
          Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)), z3]
      simpa [z₃, hv] using (Exec.bin (f := .add) (d := eTmp1 k) (i := eTmp1 k) (j := eTmp3 k)
        (x := z₂) hfi).within
    refine ⟨z₃, ez₁.seq (ez₂.seq ez₃), ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_⟩, by simp [z₃]⟩
    · simp only [z₃, z₂, z₁, Data.set_regs, Data.write_regs]
      rw [Function.update_of_ne (hne _ _ (by rw [eBase_val]; simp)),
        Function.update_of_ne (hne _ _ (by rw [eBase_val, eAddr_val]; omega)), zb]
    · simp only [z₃, z₂, z₁, Data.set_regs, Data.write_regs]
      rw [Function.update_of_ne (hne _ _ (by rw [eMod_val]; simp)),
        Function.update_of_ne (hne _ _ (by rw [eMod_val, eAddr_val]; omega)), zM]
    · simp only [z₃, z₂, z₁, Data.set_regs, Data.write_regs]
      rw [Function.update_of_ne (hne _ _ (by simp)),
        Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)), z2]
    · simp only [z₃, z₂, z₁, Data.set_regs, Data.write_regs]
      rw [Function.update_of_ne (hne _ _ (by simp)),
        Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)), z3]
    · simp only [z₃, z₂, z₁, Data.set_regs, Data.write_regs]
      rw [Function.update_of_ne (hne _ _ (by simp)),
        Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)), zl]
    · simp only [z₃, z₂, z₁, Data.set_regs, Data.write_regs]
      rw [Function.update_of_ne (hne _ _ (by simp)),
        Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)), zi]
    · simp only [z₃, z₂, z₁, Data.set_mem, Data.write_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · rw [Function.update_of_ne (by omega)]; exact zzero a ha
      · rw [Function.update_self]
    · refine Modifies.block_iff.2 fun a ha => ?_
      simp only [z₃, z₂, z₁, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by dsimp only at ha; omega)]
      exact Modifies.block_iff.1 zmod a ha
  have hi0 : x₁.regs (eTmp1 k) = 0 := by
    simp only [x₁, x₀₂, x₀₁, Data.set_regs]
    rw [Function.update_of_ne (hne _ _ (by simp)),
      Function.update_of_ne (hne _ _ (by simp)), Function.update_self]
  obtain ⟨y, e₂, ⟨yb, yM, -, -, yl, yi, yzero, ymod⟩, -⟩ :=
    ExecWithin.loop_count P (fun _ h => h.2.1) hbody (by rw [hi0]; exact Nat.zero_le _) hP₀
  refine ⟨y, (e₁a.seq (e₁b.seq (e₁c.seq e₂))).mono (by rw [hi0, Nat.sub_zero]; omega),
    yzero, ymod, yb, yM, yl, yi⟩

/-- Write `n` at `mem[b]` and unpack the `n` bits of `pointWord x` into `mem[b + 1 .. b + n]`. -/
private def unpackCode (k : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (.op (.store (eBase k) (eLen k))) <|
  .seq (.op (.const (eTmp1 k) 0)) <|
  .seq (.op (.const (eTmp3 k) 1)) <|
  .loop (.lt (eTmp1 k) (eLen k))
    (.seq (.op (.bin .shiftRight (eTmp2 k) (eInp k) (eTmp1 k))) <|
     .seq (.op (.bin .and (eTmp2 k) (eTmp2 k) (eTmp3 k))) <|
     .seq (.op (.bin .add (eAddr k) (eBase k) (eTmp1 k))) <|
     .seq (.op (.bin .add (eAddr k) (eAddr k) (eTmp3 k))) <|
     .seq (.op (.store (eAddr k) (eTmp2 k))) <|
     .op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k)))

private theorem exec_unpackCode {k w b M n : ℕ} (pt : BitString n)
    (x : Data (OfTuring.regs k + 8)) (hb : x.regs (eBase k) = b) (hM : x.regs (eMod k) = M)
    (hlen : x.regs (eLen k) = n) (hinp : x.regs (eInp k) = pointWord pt)
    (hw : n + 1 ≤ w) (hnM : n + 1 ≤ M) (hfit : Fits w (b + M))
    (hzero : ∀ a < M, x.mem (b + a) = 0) :
    ∃ y, ExecWithin w (unpackCode k) x y (8 * n + 5) ∧
      (∀ a < M, y.mem (b + a) = (Data.init ((List.ofFn pt).map Bool.toNat) : Data 1).mem a) ∧
      Modifies (Block.mk b M).footprint x.mem y.mem ∧
      y.regs (eBase k) = b ∧ y.regs (eMod k) = M ∧
      y.regs (eLen k) = n ∧ y.regs (eInp k) = pointWord pt := by
  have hne : ∀ (a b : Fin (OfTuring.regs k + 8)), a.val ≠ b.val → a ≠ b := fun _ _ => fin_ne_of_val
  have h1 : Fits w 1 := fits_one (by omega)
  have hptFit : Fits w (pointWord pt) := Fits.mono (equivFin n pt).isLt (by omega)
  let x₀ := x.write b n
  have e₀ : ExecWithin (B := .standard) w (.op (.store (eBase k) (eLen k))) x x₀ 1 := by
    simpa [x₀, hb, hlen] using
      (Exec.store (B := .standard) (a := eBase k) (s := eLen k) (x := x)).within
  let x₀₁ := x₀.set (eTmp1 k) 0
  let x₁ := x₀₁.set (eTmp3 k) 1
  have e₁a : ExecWithin (B := .standard) w (.op (.const (eTmp1 k) 0)) x₀ x₀₁ 1 :=
    (Exec.const (fits_zero w)).within
  have e₁b : ExecWithin (B := .standard) w (.op (.const (eTmp3 k) 1)) x₀₁ x₁ 1 :=
    (Exec.const h1).within
  let P (j : ℕ) (z : Data (OfTuring.regs k + 8)) : Prop :=
    z.regs (eBase k) = b ∧ z.regs (eMod k) = M ∧ z.regs (eLen k) = n ∧
      z.regs (eInp k) = pointWord pt ∧ z.regs (eTmp3 k) = 1 ∧
      z.mem b = n ∧
      (∀ i (hi : i < j), ∀ (hin : i < n), z.mem (b + (i + 1)) = (pt ⟨i, hin⟩).toNat) ∧
      (∀ a, j < a → a < M → z.mem (b + a) = 0) ∧
      Modifies (Block.mk b M).footprint x.mem z.mem
  have hi0 : x₁.regs (eTmp1 k) = 0 := by
    simp only [x₁, x₀₁, Data.set_regs]
    rw [Function.update_of_ne (hne _ _ (by simp)), Function.update_self]
  have hP₀ : P (x₁.regs (eTmp1 k)) x₁ := by
    rw [hi0]
    refine ⟨?_, ?_, ?_, ?_, by simp [x₁], by simp [x₁, x₀₁, x₀],
      fun _ h => absurd h (Nat.not_lt_zero _), fun a ha haM => ?_, ?_⟩
    · simp only [x₁, x₀₁, x₀, Data.set_regs, Data.write_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by rw [eBase_val]; simp))]
      exact hb
    · simp only [x₁, x₀₁, x₀, Data.set_regs, Data.write_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by rw [eMod_val]; simp))]
      exact hM
    · simp only [x₁, x₀₁, x₀, Data.set_regs, Data.write_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by simp))]
      exact hlen
    · simp only [x₁, x₀₁, x₀, Data.set_regs, Data.write_regs]
      repeat rw [Function.update_of_ne (hne _ _ (by simp))]
      exact hinp
    · simp only [x₁, x₀₁, x₀, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hzero a haM
    · refine Modifies.block_iff.2 fun a ha => ?_
      simp only [x₁, x₀₁, x₀, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by dsimp only at ha; omega)]
  have hbody (z : Data (OfTuring.regs k + 8)) (hz : P (z.regs (eTmp1 k)) z)
      (hlt : z.regs (eTmp1 k) < n) :
      ∃ z', ExecWithin w
          (.seq (.op (.bin .shiftRight (eTmp2 k) (eInp k) (eTmp1 k))) <|
           .seq (.op (.bin .and (eTmp2 k) (eTmp2 k) (eTmp3 k))) <|
           .seq (.op (.bin .add (eAddr k) (eBase k) (eTmp1 k))) <|
           .seq (.op (.bin .add (eAddr k) (eAddr k) (eTmp3 k))) <|
           .seq (.op (.store (eAddr k) (eTmp2 k))) <|
           .op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) z z' 6 ∧
        P (z.regs (eTmp1 k) + 1) z' ∧ z'.regs (eTmp1 k) = z.regs (eTmp1 k) + 1 := by
    obtain ⟨zb, zM, zl, zi, z3, zmb, zbits, zrest, zmod⟩ := hz
    set j := z.regs (eTmp1 k)
    have hshrFit : Fits w (pointWord pt >>> j) := hptFit.of_le (Nat.shiftRight_le _ _)
    have hbit : (pointWord pt >>> j) &&& 1 = (pt ⟨j, hlt⟩).toNat := by
      rw [Nat.shiftRight_and_one, testBit_equivFin pt ⟨j, hlt⟩]
    have hbitFit : Fits w ((pt ⟨j, hlt⟩).toNat) := h1.of_le (Bool.toNat_le _)
    have hbjFit : Fits w (b + j) := hfit.of_le (by omega)
    have hbj1Fit : Fits w (b + (j + 1)) := hfit.of_le (by omega)
    have hj1Fit : Fits w (j + 1) := hfit.of_le (by omega)
    let z₁ := z.set (eTmp2 k) (pointWord pt >>> j)
    let z₂ := z₁.set (eTmp2 k) (pt ⟨j, hlt⟩).toNat
    let z₃ := z₂.set (eAddr k) (b + j)
    let z₄ := z₃.set (eAddr k) (b + (j + 1))
    let z₅ := z₄.write (b + (j + 1)) (pt ⟨j, hlt⟩).toNat
    let z₆ := z₅.set (eTmp1 k) (j + 1)
    have g₁ : ExecWithin (B := .standard) w
        (.op (.bin .shiftRight (eTmp2 k) (eInp k) (eTmp1 k))) z z₁ 1 := by
      simpa [z₁, zi, j] using (Exec.bin (f := .shiftRight) (d := eTmp2 k) (i := eInp k)
        (j := eTmp1 k) (x := z) (by rw [zi]; exact hshrFit)).within
    have g₂ : ExecWithin (B := .standard) w
        (.op (.bin .and (eTmp2 k) (eTmp2 k) (eTmp3 k))) z₁ z₂ 1 := by
      have hv : z₁.regs (eTmp2 k) &&& z₁.regs (eTmp3 k) = (pt ⟨j, hlt⟩).toNat := by
        simp only [z₁, Data.set_regs, Function.update_self]
        rw [Function.update_of_ne (hne _ _ (by simp)), z3, hbit]
      simpa [z₂, hv] using (Exec.bin (f := .and) (d := eTmp2 k) (i := eTmp2 k) (j := eTmp3 k)
        (x := z₁) (by rw [BinOp.eval, hv]; exact hbitFit)).within
    have g₃ : ExecWithin (B := .standard) w
        (.op (.bin .add (eAddr k) (eBase k) (eTmp1 k))) z₂ z₃ 1 := by
      have hv : z₂.regs (eBase k) + z₂.regs (eTmp1 k) = b + j := by
        simp only [z₂, z₁, Data.set_regs]
        rw [Function.update_of_ne (hne _ _ (by rw [eBase_val]; simp)),
          Function.update_of_ne (hne _ _ (by rw [eBase_val]; simp)),
          Function.update_of_ne (hne _ _ (by simp)),
          Function.update_of_ne (hne _ _ (by simp)), zb]
      simpa [z₃, hv] using (Exec.bin (f := .add) (d := eAddr k) (i := eBase k) (j := eTmp1 k)
        (x := z₂) (by rw [BinOp.eval, hv]; exact hbjFit)).within
    have g₄ : ExecWithin (B := .standard) w
        (.op (.bin .add (eAddr k) (eAddr k) (eTmp3 k))) z₃ z₄ 1 := by
      have hv : z₃.regs (eAddr k) + z₃.regs (eTmp3 k) = b + (j + 1) := by
        simp only [z₃, z₂, z₁, Data.set_regs, Function.update_self]
        rw [Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)),
          Function.update_of_ne (hne _ _ (by simp)),
          Function.update_of_ne (hne _ _ (by simp)), z3]
        omega
      simpa [z₄, hv] using (Exec.bin (f := .add) (d := eAddr k) (i := eAddr k) (j := eTmp3 k)
        (x := z₃) (by rw [BinOp.eval, hv]; exact hbj1Fit)).within
    have g₅ : ExecWithin (B := .standard) w (.op (.store (eAddr k) (eTmp2 k))) z₄ z₅ 1 := by
      have ha : z₄.regs (eAddr k) = b + (j + 1) := by simp [z₄]
      have hv : z₄.regs (eTmp2 k) = (pt ⟨j, hlt⟩).toNat := by
        simp only [z₄, z₃, z₂, Data.set_regs]
        rw [Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)),
          Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)), Function.update_self]
      simpa [z₅, ha, hv] using
        (Exec.store (B := .standard) (a := eAddr k) (s := eTmp2 k) (x := z₄)).within
    have g₆ : ExecWithin (B := .standard) w
        (.op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) z₅ z₆ 1 := by
      have hv : z₅.regs (eTmp1 k) + z₅.regs (eTmp3 k) = j + 1 := by
        simp only [z₅, z₄, z₃, z₂, z₁, Data.write_regs, Data.set_regs]
        rw [Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)),
          Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)),
          Function.update_of_ne (hne _ _ (by simp)),
          Function.update_of_ne (hne _ _ (by simp)),
          Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)),
          Function.update_of_ne (hne _ _ (by rw [eAddr_val]; simp)),
          Function.update_of_ne (hne _ _ (by simp)),
          Function.update_of_ne (hne _ _ (by simp)), z3]
      simpa [z₆, hv] using (Exec.bin (f := .add) (d := eTmp1 k) (i := eTmp1 k) (j := eTmp3 k)
        (x := z₅) (by rw [BinOp.eval, hv]; exact hj1Fit)).within
    have hkeep (r : Fin (OfTuring.regs k + 8)) (h1 : r ≠ eTmp1 k) (h2 : r ≠ eAddr k)
        (h3 : r ≠ eTmp2 k) : z₆.regs r = z.regs r := by
      simp only [z₆, z₅, z₄, z₃, z₂, z₁, Data.set_regs, Data.write_regs,
        Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    refine ⟨z₆, g₁.seq (g₂.seq (g₃.seq (g₄.seq (g₅.seq g₆)))),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i hi hin => ?_, fun a ha haM => ?_, ?_⟩, by simp [z₆]⟩
    · exact (hkeep _ (hne _ _ (by rw [eBase_val]; simp))
        (hne _ _ (by rw [eBase_val, eAddr_val]; omega))
        (hne _ _ (by rw [eBase_val]; simp))).trans zb
    · exact (hkeep _ (hne _ _ (by rw [eMod_val]; simp))
        (hne _ _ (by rw [eMod_val, eAddr_val]; omega)) (hne _ _ (by rw [eMod_val]; simp))).trans zM
    · exact (hkeep _ (hne _ _ (by simp)) (hne _ _ (by rw [eAddr_val]; simp))
        (hne _ _ (by simp))).trans zl
    · exact (hkeep _ (hne _ _ (by simp)) (hne _ _ (by rw [eAddr_val]; simp))
        (hne _ _ (by simp))).trans zi
    · exact (hkeep _ (hne _ _ (by simp)) (hne _ _ (by rw [eAddr_val]; simp))
        (hne _ _ (by simp))).trans z3
    · simp only [z₆, z₅, z₄, z₃, z₂, z₁, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]; exact zmb
    · simp only [z₆, z₅, z₄, z₃, z₂, z₁, Data.set_mem, Data.write_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne (by omega)]; exact zbits i hi hin
      · rw [Function.update_self]
    · simp only [z₆, z₅, z₄, z₃, z₂, z₁, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]; exact zrest a (by omega) haM
    · refine Modifies.block_iff.2 fun a ha => ?_
      simp only [z₆, z₅, z₄, z₃, z₂, z₁, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by dsimp only at ha; omega)]
      exact Modifies.block_iff.1 zmod a ha
  obtain ⟨y, e₂, ⟨yb, yM, yl, yi, -, ymb, ybits, yrest, ymod⟩, -⟩ :=
    ExecWithin.loop_count P (fun _ h => h.2.2.1) hbody (by rw [hi0]; exact Nat.zero_le _) hP₀
  refine ⟨y, (e₀.seq (e₁a.seq (e₁b.seq e₂))).mono (by rw [hi0, Nat.sub_zero]; omega),
    fun a ha => ?_, ymod, yb, yM, yl, yi⟩
  rcases a with _ | a
  · simp [ymb]
  · rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    by_cases han : a < n
    · simp only [List.getElem?_map, List.getElem?_ofFn, han, ↓reduceDIte, Option.map_some,
        Option.getD_some]
      exact ybits a han han
    · rw [List.getElem?_eq_none (by simp; omega)]
      exact yrest (a + 1) (by omega) ha

/-- Zero the registers of `L` in the simulator bank `winBank k ∘ Fin.castAdd 3`. -/
private def zeroBankList (k : ℕ) :
    List (Fin (OfTuring.regs k)) → Code .standard (OfTuring.regs k + 8)
  | [] => .skip
  | i :: is => .seq (.op (.const (winBank k (i.castAdd 3)) 0)) (zeroBankList k is)

private theorem exec_zeroBankList {k w : ℕ} (L : List (Fin (OfTuring.regs k)))
    (x : Data (OfTuring.regs k + 8)) :
    ∃ y, ExecWithin w (zeroBankList k L) x y L.length ∧ y.mem = x.mem ∧
      (∀ i : Fin (OfTuring.regs k),
        y.regs (winBank k (i.castAdd 3)) = if i ∈ L then 0 else x.regs (winBank k (i.castAdd 3))) ∧
      ∀ r : Fin (OfTuring.regs k + 8), OfTuring.regs k ≤ r.val → y.regs r = x.regs r := by
  induction L generalizing x with
  | nil =>
    exact ⟨x, ⟨0, le_rfl, .skip⟩, rfl, fun _ => by simp, fun _ _ => rfl⟩
  | cons i is ih =>
    let x₁ := x.set (winBank k (i.castAdd 3)) 0
    have e₁ : ExecWithin (B := .standard) w (.op (.const (winBank k (i.castAdd 3)) 0)) x x₁ 1 :=
      (Exec.const (fits_zero w)).within
    obtain ⟨y, e₂, my, hy0, hyr⟩ := ih x₁
    refine ⟨y, (e₁.seq e₂).mono (by simp; omega), my, fun j => ?_, fun r hr => ?_⟩
    · rw [hy0 j]
      by_cases hj : j ∈ is
      · simp [hj]
      · simp only [hj, ↓reduceIte, List.mem_cons, or_false]
        by_cases hji : j = i
        · subst hji; simp [x₁]
        · simp only [hji, ↓reduceIte, x₁, Data.set_regs]
          rw [Function.update_of_ne (fun h => hji (Fin.ext (by
            have := congrArg Fin.val h
            simpa [winBank] using this)))]
    · rw [hyr r hr, Data.set_regs, Function.update_of_ne (fin_ne_of_val (by
        have := i.isLt; simp [winBank]; omega))]

private theorem not_readsWidth_additive {k : ℕ} (c : Code .additive (OfTuring.regs k)) :
    ¬ c.ReadsWidth := by
  induction c with
  | skip => exact id
  | op o =>
    cases o with
    | const | copy | load | store => exact id
    | alu f _ _ =>
      rcases f with ⟨f, hf⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;>
        simp [Code.ReadsWidth, Op.ReadsWidth, Basis.additive, Basis.restrict, Basis.standard]
  | seq _ _ ih₁ ih₂ => exact fun h => h.elim ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ => exact fun h => h.elim ih₁ ih₂
  | loop _ _ ih | loopUntil _ _ ih => exact ih
  | rand => exact id

private theorem not_readsWidth_additive_mapOp {k : ℕ} (c : Code .additive (OfTuring.regs k)) :
    ¬ (c.mapOp Basis.additiveHomStandard).ReadsWidth :=
  fun h => not_readsWidth_additive c (Code.readsWidth_of_mapOp Basis.additiveHomStandard h)

private theorem exec_ofTuring_simCode {k m : ℕ} {Q : Type} {tm : MultiTapeTM k Bool Q}
    {inp : List Bool} {δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q}
    (hδ : ∀ q a s, tm.tr q a s = δ q a s) (e : Q ≃ Fin m) {t : ℕ}
    (ht : (tm.runFrom (tm.initCfg inp) t).state = none) {w : ℕ}
    (hw : OfTuring.simBound k m inp.length t < 2 ^ w)
    (hout : (tm.runFrom (tm.initCfg inp) t).output.length < w) :
    ∃ y, ExecWithin w (OfTuring.simCode δ tm.q₀ e) (Data.init (inp.map Bool.toNat)) y
        (OfTuring.simTime k m t) ∧
      y.regs OfTuring.rVal = BitString.lsbValue (tm.runFrom (tm.initCfg inp) t).output := by
  obtain ⟨t₀, ht₀, hhalts⟩ := MultiTapeTM.exists_haltsAt ht
  have hk : 2 * k ≤ 2 * k * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbound : inp.length + 2 * k + m + 2 < 2 ^ w := by wram_omega [hw]
  have hfit : ∀ j ≤ t₀, ∀ i,
      Fits w (OfTuring.tapeAddr k inp.length i
        ((tm.runFrom (tm.initCfg inp) j).workTapePos i)) := by
    intro j hj i
    have habs := abs_le.1 (MultiTapeTM.abs_workTapePos_runFrom_le (tm := tm) inp j i)
    have h1 := OfTuring.tapeAddr_lt (n := inp.length) i
      (z := (tm.runFrom (tm.initCfg inp) j).workTapePos i) (d := t) (by omega)
    wram_omega [hw]
  have hout' : ∀ j ≤ t₀, (tm.runFrom (tm.initCfg inp) j).output.length < w :=
    fun j hj => lt_of_le_of_lt (OfTuring.length_output_runFrom_mono _ (hj.trans ht₀)) hout
  obtain ⟨x, hx₁, hsx⟩ := OfTuring.setupCode_spec (e := e) (w := w) tm.q₀ inp hbound
  obtain ⟨y, hy₁, hsy⟩ := OfTuring.loop_spec (δ := δ) hδ e (fun _ => hhalts.not_halted)
    hhalts.halted hfit hbound hout' t₀ 0 x (by omega) hsx
  refine ⟨y, (hx₁.seq hy₁).mono ?_, ?_⟩
  · unfold OfTuring.simTime; stride_omega
  · rw [hsy.val, ← hhalts.runFrom_eq ht₀]

/-- **One uniform standard-basis Word-RAM evaluator program** for a `k`-tape Turing machine `tm`
with `m` states and polynomial time bound `D * (n + 1) ^ deg`. -/
def tmEvalCode {k m : ℕ} {Q : Type}
    (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q) (q₀ : Q) (e : Q ≃ Fin m)
    (D deg : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (spanCode k m D deg) <|
  .seq (pow2Code k) <|
  .seq (zeroWinCode k) <|
  .seq (unpackCode k) <|
  .seq (zeroBankList k (List.finRange (OfTuring.regs k))) <|
  (MemoryWindow.compile
    ((OfTuring.simCode δ q₀ e).mapOp Basis.additiveHomStandard)).rename (winBank k)

/-- **Uniform framed Word-RAM evaluator from a polynomial-time multi-tape Turing machine.**
Given a `k`-tape machine `tm` with finite state space `Q` (`m = Fintype.card Q`, `e : Q ≃ Fin m`)
computing the Boolean function family `f : ∀ n, BooleanFunction n` on `encBits → encBool` within
`D * (n + 1) ^ deg` steps (`1 ≤ D`), `tmFramedEvaluator` packages `tmEvalCode` as a uniform
`FramedEvaluator f (OfTuring.regs k + 8)` with workspace `evalWindow k m D deg` and per-call
instruction bound `evalCost k m D deg`. -/
noncomputable def tmFramedEvaluator {k m : ℕ} {Q : Type} {f : ∀ n, BooleanFunction n}
    (tm : MultiTapeTM k Bool Q) (e : Q ≃ Fin m) (D deg : ℕ) (hD : 1 ≤ D)
    (htm : ∀ (n : ℕ) (x : BitString n),
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).state = none ∧
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).output = [f n x]) :
    FramedEvaluator f (OfTuring.regs k + 8) where
  code := tmEvalCode tm.tr tm.q₀ e D deg
  len := eLen k
  inp := eInp k
  base := eBase k
  out := eOut k
  space := evalWindow k m D deg
  cost := evalCost k m D deg
  len_ne_inp := fin_ne_of_val (by simp)
  len_ne_base := fin_ne_of_val (by rw [eBase_val]; simp)
  inp_ne_base := fin_ne_of_val (by rw [eBase_val]; simp)
  space_le_cost := evalWindow_le_evalCost k m D deg
  exec := @fun w n x s hw hfit hlen hinp => by
    set b := s.regs (eBase k)
    set S := evalSpan k m D deg n
    set w₀ := Nat.clog 2 S
    set M := evalWindow k m D deg n
    have hM_eq : M = 2 ^ w₀ := rfl
    have hS6 : 6 ≤ S := six_le_evalSpan k m D deg n hD
    have hSM : S ≤ M := evalSpan_le_evalWindow k m D deg n
    have hw₀3 : 3 ≤ w₀ := three_le_clog_evalSpan k m D deg n hD
    have hMfit : Fits w M := hfit.of_le (Nat.le_add_left M b)
    have hSfit : Fits w S := hMfit.of_le hSM
    have hw₀_le : w₀ ≤ w := by
      by_contra h
      have h1 : 2 ^ w ≤ 2 ^ w₀ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      change M < 2 ^ w at hMfit
      rw [hM_eq] at hMfit
      omega
    have h1fit : Fits w 1 := fits_one (by omega)
    -- Phase 1: span
    obtain ⟨s₁, e₁, m₁, st₁, sb₁, sl₁, si₁⟩ := exec_spanCode hD s hlen hSfit
    -- Phase 2: power of two `M = 2 ^ w₀`
    obtain ⟨s₂, e₂, m₂, sm₂, sr₂⟩ := exec_pow2Code s₁ st₁ hMfit
    have sb₂ : s₂.regs (eBase k) = b :=
      (sr₂ _ (fin_ne_of_val (by rw [eBase_val, eMod_val]; omega))).trans sb₁
    have sl₂ : s₂.regs (eLen k) = n :=
      (sr₂ _ (fin_ne_of_val (by rw [eMod_val]; simp))).trans sl₁
    have si₂ : s₂.regs (eInp k) = pointWord x :=
      (sr₂ _ (fin_ne_of_val (by rw [eMod_val]; simp))).trans (si₁.trans hinp)
    -- Phase 3: zero-fill `[b, b + M)`
    obtain ⟨s₃, e₃, hzero₃, hmod₃, sb₃, sm₃, sl₃, si₃⟩ := exec_zeroWinCode s₂ sb₂ sm₂ h1fit hfit
    -- Phase 4: unpack `n` and `pointWord x` into `[b, b + n]`
    have hnM : n + 1 ≤ M := le_trans (by unfold S evalSpan; omega) hSM
    obtain ⟨s₄, e₄, hmem₄, hmod₄, sb₄, sm₄, sl₄, si₄⟩ :=
      exec_unpackCode x s₃ sb₃ sm₃ (sl₃.trans sl₂) (si₃.trans si₂) hw hnM hfit hzero₃
    -- Phase 5: zero simulator source registers
    obtain ⟨s₅, e₅, m₅, hregs₅, hhi₅⟩ := exec_zeroBankList (List.finRange (OfTuring.regs k)) s₄
    have sb₅ : s₅.regs (eBase k) = b := (hhi₅ _ (by rw [eBase_val])).trans sb₄
    have sm₅ : s₅.regs (eMod k) = 2 ^ w₀ := (hhi₅ _ (by rw [eMod_val]; omega)).trans sm₄
    have sl₅ : s₅.regs (eLen k) = n := (hhi₅ _ (by simp)).trans sl₄
    have si₅ : s₅.regs (eInp k) = pointWord x := (hhi₅ _ (by simp)).trans si₄
    have hmem₅ : ∀ a < 2 ^ w₀,
        s₅.mem (b + a) = (Data.init ((List.ofFn x).map Bool.toNat) : Data 1).mem a := fun a ha => by
      rw [m₅]; exact hmem₄ a ha
    -- Phase 6: simulate `tm` in `MemoryWindow`
    obtain ⟨hhalt, hout⟩ := htm n x
    have hsimBound : OfTuring.simBound k m (List.ofFn x).length (D * (n + 1) ^ deg) < 2 ^ w₀ := by
      rw [List.length_ofFn]
      exact (simBound_lt_evalSpan le_rfl).trans_le hSM
    have houtLen :
        (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).output.length < w₀ := by
      rw [hout]; simp; omega
    obtain ⟨ySim, eSim, hyVal⟩ :=
      exec_ofTuring_simCode (fun _ _ _ => rfl) e hhalt hsimBound houtLen
    obtain ⟨steps, hsteps, eSimExact⟩ := eSim.mapOp Basis.additiveHomStandard
    have hInpFits : InputFits w₀ ((List.ofFn x).map Bool.toNat) := by
      refine ⟨?_, fun v hv => ?_⟩
      · change ((List.ofFn x).map Bool.toNat).length < 2 ^ w₀
        rw [List.length_map, List.length_ofFn]
        have : n < S := by unfold S evalSpan; omega
        exact this.trans_le hSM
      · obtain ⟨bit, -, rfl⟩ := List.mem_map.1 hv
        change bit.toNat < 2 ^ w₀
        have : bit.toNat ≤ 1 := Bool.toNat_le bit
        have : 2 ^ 3 ≤ 2 ^ w₀ := Nat.pow_le_pow_right Nat.zero_lt_two hw₀3
        omega
    have hInitBounded :
        (Data.init ((List.ofFn x).map Bool.toNat) : Data (OfTuring.regs k)).Bounded w₀ :=
      Data.Bounded.init hInpFits
    have eBounded := ExecBoundedExact.of_exec_bounded hInitBounded eSimExact
    let s₅Win : Data (OfTuring.regs k + 3) := s₅.comap (winBank k)
    let v₅ : Data (OfTuring.regs k) := MemoryWindow.view w₀ b s₅Win
    have hv₅_regs :
        v₅.regs = (Data.init ((List.ofFn x).map Bool.toNat) : Data (OfTuring.regs k)).regs := by
      funext i
      change s₅.regs (winBank k (i.castAdd 3)) = 0
      simpa using hregs₅ i
    have hv₅_mem : ∀ a < 2 ^ w₀,
        v₅.mem a = (Data.init ((List.ofFn x).map Bool.toNat) : Data (OfTuring.regs k)).mem a := by
      intro a ha
      change s₅.mem (b + a) % 2 ^ w₀ = _
      rw [hmem₅ a ha]
      have hlt :
          (Data.init ((List.ofFn x).map Bool.toNat) : Data (OfTuring.regs k)).mem a < 2 ^ w₀ :=
        hInitBounded.2 a
      have heq : (Data.init ((List.ofFn x).map Bool.toNat) : Data 1).mem a =
          (Data.init ((List.ofFn x).map Bool.toNat) : Data (OfTuring.regs k)).mem a := rfl
      rw [heq, Nat.mod_eq_of_lt hlt]
    obtain ⟨v₆, eReplay, hv₆_regs, -⟩ := eBounded.replay hv₅_regs hv₅_mem
    have hMatches : MemoryWindow.Matches w₀ b v₅ s₅Win := ⟨rfl, sb₅, sm₅⟩
    have hv₅_bounded : v₅.Bounded w₀ :=
      MemoryWindow.view_bounded w₀ b s₅Win fun i => by
        have : v₅.regs i = 0 := congrFun hv₅_regs i
        change Fits w₀ (s₅Win.regs (i.castAdd 3))
        change s₅Win.regs (i.castAdd 3) = 0 at this
        rw [this]
        exact fits_zero w₀
    obtain ⟨yWin, eWin, hMatch₆, hMemWin⟩ := MemoryWindow.execWithin
      ⟨steps, hsteps, eReplay.toExec⟩ (not_readsWidth_additive_mapOp _) hv₅_bounded hMatches
      hw₀_le hfit
    obtain ⟨s₆, e₆, ⟨hMatch₆', hMemWin'⟩, hFrame₆⟩ :=
      ExecWithin.rename_post (Fin.castAdd_injective (OfTuring.regs k + 3) 5)
        (Q := fun z => MemoryWindow.Matches w₀ b v₆ z ∧
          ∀ a, a < b ∨ b + 2 ^ w₀ ≤ a → z.mem a = s₅Win.mem a)
        ⟨yWin, eWin, hMatch₆, hMemWin⟩
    refine ⟨s₆, (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆))))).mono ?_, ?_⟩
    · simp only [evalCost, List.length_finRange, evalWindow]
      omega
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hr : s₆.regs (eOut k) = v₆.regs OfTuring.rVal := hMatch₆'.regs OfTuring.rVal
        rw [hr, hv₆_regs, hyVal, hout, lsbValue_singleton]
      · have hne : ∀ j : Fin (OfTuring.regs k + 3), winBank k j ≠ eLen k := fun j =>
          fin_ne_of_val (by have := j.isLt; simp [winBank]; omega)
        exact (hFrame₆ (eLen k) hne).trans (sl₅.trans hlen.symm)
      · have hne : ∀ j : Fin (OfTuring.regs k + 3), winBank k j ≠ eInp k := fun j =>
          fin_ne_of_val (by have := j.isLt; simp [winBank]; omega)
        exact (hFrame₆ (eInp k) hne).trans (si₅.trans hinp.symm)
      · exact hMatch₆'.base_eq
      · refine Modifies.block_iff.2 fun a ha => ?_
        have h6 : s₆.mem a = s₅.mem a := hMemWin' a ha
        have h4 : s₄.mem a = s₃.mem a := Modifies.block_iff.1 hmod₄ a ha
        have h3 : s₃.mem a = s₂.mem a := Modifies.block_iff.1 hmod₃ a ha
        rw [h6, m₅, h4, h3, m₂, m₁]

/-- **Polynomial-time evaluator adapter** (issue `#4322`, Milestone 4): every Boolean function
family `f : ∀ n, BooleanFunction n` computable in polynomial time by a multi-tape Turing machine
(`encBits → encBool`) has a uniform `FramedEvaluator f r` whose workspace `ev.space` and per-call
instruction bound `ev.cost` are both polynomially bounded in `n`. -/
theorem exists_framedEvaluator_of_computableInPolyTime {f : ∀ n, BooleanFunction n}
    (hf : MultiTapeTM.ComputableInPolyTime
      (fun x : List Bool => f x.length (BitString.ofList x.length x))
      MultiTapeTM.encBits MultiTapeTM.encBool) :
    ∃ (r : ℕ) (ev : FramedEvaluator f r),
      PolynomiallyBounded ev.space ∧ PolynomiallyBounded ev.cost := by
  obtain ⟨t, s, ht, -, k, Q, hfin, tm, htm⟩ := hf.exists_bounds
  have : Fintype Q := Fintype.ofFinite Q
  obtain ⟨D₀, deg, hD₀⟩ := polynomiallyBounded_iff_le.1 ht
  set D := max D₀ 1
  have hD : 1 ≤ D := le_max_right D₀ 1
  have hrun : ∀ (n : ℕ) (x : BitString n),
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).state = none ∧
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).output = [f n x] := by
    intro n x
    have hle : t (MultiTapeTM.encBits (List.ofFn x)).length ≤ D * (n + 1) ^ deg := by
      simp only [MultiTapeTM.encBits_apply, List.length_ofFn]
      exact (hD₀ n).trans (Nat.mul_le_mul_right _ (le_max_left D₀ 1))
    obtain ⟨hhalt, hout⟩ := (htm (List.ofFn x)).runFrom_of_le hle
    have hf_eq : ∀ {m : ℕ} (_ : m = n) (l : List Bool) (_ : l = List.ofFn x),
        f m (BitString.ofList m l) = f n x := by
      rintro _ rfl _ rfl
      congr 1
      funext i
      simp [BitString.ofList]
    refine ⟨hhalt, ?_⟩
    exact hout.trans (by
      rw [MultiTapeTM.encBool_apply]
      exact congrArg List.singleton (hf_eq List.length_ofFn (List.ofFn x) rfl))
  exact ⟨OfTuring.regs k + 8, tmFramedEvaluator tm (Fintype.equivFin Q) D deg hD hrun,
    polynomiallyBounded_evalWindow k (Fintype.card Q) D deg hD,
    polynomiallyBounded_evalCost k (Fintype.card Q) D deg hD⟩

end Program

end Cslib.Algorithms.WordRAM.Refuter4n
