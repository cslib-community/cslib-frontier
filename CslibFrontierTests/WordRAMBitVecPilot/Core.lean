/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Init
import Cslib.Foundations.Relation.RelatesInSteps
import Mathlib.Data.Fin.VecNotation

/-!
# Pilot: Syntactically Word-Bounded (`BitVec w`) Word-RAM Core

Self-contained prototype of a word RAM whose registers, memory cells, and memory addresses have
syntactic type `BitVec w` rather than `ℕ` with an extrinsic `Data.Bounded w` invariant.

This mirrors the proposed `leanprover/cslib#1313` core (`Signature`, `Semantics`, `WidthMono`,
`Refines`, `BinOp`, `StandardOp`, `Semantics.exact`, `Semantics.totalNat`, flat `Program`, `step`,
`Next`, `Runs`, `HaltsState`, `Halts`, `Faults`, `runState`, `run`) together with structured `Code`,
`Exec`, and `ExecWithin` (mirroring `CslibFrontier/Computability/WordRAM/Structured.lean`) so that
real `cslib-frontier` proofs can be ported and compared head-to-head against the existing `ℕ`-based
model.

## Key differences from the `ℕ`-based model

* `Data w r` stores `regs : Fin r → BitVec w` and `mem : BitVec w → BitVec w`.
* `Data.Bounded`, `InputFits`, `Data.trySetReg`, `Runs.bounded`, `Exec.bounded`, and `Halts.fits`
  are deleted: every register, cell, address, and halting output is syntactically a `w`-bit word.
* `Semantics.interp` returns `Option (BitVec w)`; overflow faulting lives inside `add`, `mul`,
  `shiftLeft`, and `const`, while `sub` (truncated under `totalNat`), `div`, `mod`, `and`, `or`,
  `xor`, `shiftRight`, `copy`, `load`, `store`, and `width` never overflow.
* `Semantics.WidthMono` and `HaltsState.mono_width` widen states via `Data.setWidth w'` (zero
  extension on registers and cells `< 2 ^ w`, `0` on newly addressable cells `≥ 2 ^ w`) with no
  `Data.Bounded` premise.
* `Semantics.Refines` and `HaltsState.of_refines` require no `Data.Bounded` or `InputFits` premise.
-/

namespace CslibFrontierTests.WordRAMBitVecPilot

/-- Simp set for `bv_wram_exec` and `bv_wram_simp`. -/
register_simp_attr bv_wram_simps

universe u

/-! ## `BitVec` widening helpers -/

/-- Zero-extending a `w`-bit word to `w' ≥ w` preserves `toNat`. -/
theorem toNat_setWidth_of_le {w w' : ℕ} (x : BitVec w) (hw : w ≤ w') :
    (x.setWidth w').toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos hw))

/-- Zero-extending `BitVec.ofNat w v` to `w' ≥ w` when `v < 2 ^ w` gives `BitVec.ofNat w' v`. -/
theorem setWidth_ofNat_of_lt {w w' v : ℕ} (hv : v < 2 ^ w) (hw : w ≤ w') :
    (BitVec.ofNat w v).setWidth w' = BitVec.ofNat w' v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_setWidth_of_le _ hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (hv.trans_le (Nat.pow_le_pow_right Nat.two_pos hw))]

/-- Zero-extending to `w' ≥ w` is injective. -/
theorem setWidth_injective_of_le {w w' : ℕ} (hw : w ≤ w') :
    Function.Injective (BitVec.setWidth w' : BitVec w → BitVec w') := by
  intro x y h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  rwa [toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw] at this

/-- Zero-extending to `w' ≥ w` reflects `<`. -/
theorem setWidth_lt_setWidth_iff {w w' : ℕ} {x y : BitVec w} (hw : w ≤ w') :
    x.setWidth w' < y.setWidth w' ↔ x < y := by
  simp only [BitVec.lt_def, toNat_setWidth_of_le _ hw]

/-- Zero-extending to `w' ≥ w` reflects `≤`. -/
theorem setWidth_le_setWidth_iff {w w' : ℕ} {x y : BitVec w} (hw : w ≤ w') :
    x.setWidth w' ≤ y.setWidth w' ↔ x ≤ y := by
  simp only [BitVec.le_def, toNat_setWidth_of_le _ hw]

/-- `BitVec.ofNat w w` faithfully represents `w` since `w < 2 ^ w`. -/
theorem toNat_ofNat_self (w : ℕ) : (BitVec.ofNat w w).toNat = w := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt Nat.lt_two_pow_self]

/-! ## Operation signatures and semantics -/

/-- A signature of primitive word-RAM operation symbols with fixed finite arities. -/
structure Signature where
  /-- Primitive operation symbols. -/
  Op : Type u
  /-- Number of register arguments taken by each operation symbol. -/
  arity : Op → ℕ

/-- Per-width operational semantics for a `Signature`, operating syntactically on `BitVec w`. -/
@[ext]
structure Semantics (σ : Signature.{u}) where
  /-- Partial evaluation of an operation at word width `w`; `none` signals a fault. -/
  interp : (w : ℕ) → (f : σ.Op) → (Fin (σ.arity f) → BitVec w) → Option (BitVec w)

/-- Operation `f` is width-monotonic under `S`: whenever `f` produces `val` at word width `w`, it
produces `val.setWidth w'` on zero-extended arguments at every larger word width `w'`. -/
def Semantics.WidthMono {σ : Signature.{u}} (S : Semantics σ) (f : σ.Op) : Prop :=
  ∀ ⦃w w' : ℕ⦄ ⦃args : Fin (σ.arity f) → BitVec w⦄ ⦃val : BitVec w⦄,
    S.interp w f args = some val → w ≤ w' →
    S.interp w' f (fun i => (args i).setWidth w') = some (val.setWidth w')

/-- `S₁.Refines S₂`: every defined evaluation under `S₁` evaluates identically under `S₂`, with no
extrinsic `Fits` hypotheses. -/
def Semantics.Refines {σ : Signature.{u}} (S₁ S₂ : Semantics σ) : Prop :=
  ∀ ⦃w : ℕ⦄ ⦃f : σ.Op⦄ ⦃args : Fin (σ.arity f) → BitVec w⦄ ⦃val : BitVec w⦄,
    S₁.interp w f args = some val → S₂.interp w f args = some val

@[refl]
theorem Semantics.Refines.refl {σ : Signature.{u}} (S : Semantics σ) : S.Refines S :=
  fun _ _ _ _ h => h

@[trans]
theorem Semantics.Refines.trans {σ : Signature.{u}} {S₁ S₂ S₃ : Semantics σ}
    (h₁ : S₁.Refines S₂) (h₂ : S₂.Refines S₃) : S₁.Refines S₃ :=
  fun _ _ _ _ h => h₂ (h₁ h)

/-! ## Binary and standard operations -/

/-- Binary arithmetic, bitwise, and shift operations of `standardSignature`. -/
inductive BinOp where
  | add | sub | mul | div | mod | and | or | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- Width-guarded exact left shift on `BitVec w`: returns `none` immediately when `x ≠ 0` and
`w ≤ y.toNat` without allocating `x.toNat <<< y.toNat`. -/
def shiftLeftChecked {w : ℕ} (x y : BitVec w) : Option (BitVec w) :=
  if x = 0 then some 0
  else if y.toNat < w then
    if x.toNat <<< y.toNat < 2 ^ w then some (x <<< y) else none
  else none

/-- Exact characterization of `shiftLeftChecked`. -/
theorem shiftLeftChecked_eq_some_iff {w : ℕ} {x y val : BitVec w} :
    shiftLeftChecked x y = some val ↔ x.toNat <<< y.toNat < 2 ^ w ∧ val = x <<< y := by
  unfold shiftLeftChecked
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨by simp, ?_⟩
      apply BitVec.eq_of_toNat_eq; simp
    · rintro ⟨_, rfl⟩
      apply BitVec.eq_of_toNat_eq; simp
  · simp only [hx, ↓reduceIte]
    constructor
    · intro h
      split at h
      · split at h
        · next _ hlt => exact ⟨hlt, (Option.some.inj h).symm⟩
        · cases h
      · cases h
    · rintro ⟨hlt, rfl⟩
      have hxpos : 0 < x.toNat := Nat.pos_of_ne_zero fun h0 =>
        hx (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hpow : 2 ^ y.toNat ≤ x.toNat <<< y.toNat := by
        rw [Nat.shiftLeft_eq]
        exact Nat.le_mul_of_pos_left (2 ^ y.toNat) hxpos
      have hyw : y.toNat < w := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hpow.trans_lt hlt)
      simp [hyw, hlt]

/-- `shiftLeftChecked` is width-monotonic under zero extension. -/
theorem shiftLeftChecked_mono {w w' : ℕ} {x y val : BitVec w}
    (h : shiftLeftChecked x y = some val) (hw : w ≤ w') :
    shiftLeftChecked (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  obtain ⟨hlt, rfl⟩ := shiftLeftChecked_eq_some_iff.1 h
  rw [shiftLeftChecked_eq_some_iff]
  have hlt' : x.toNat <<< y.toNat < 2 ^ w' := hlt.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)
  refine ⟨by rwa [toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw], ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_setWidth_of_le _ hw]
  simp [toNat_setWidth_of_le _ hw, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt']

/-- Exact partial evaluation of a binary operation on `w`-bit words: addition, multiplication, and
left shift fault on overflow; subtraction faults on underflow; division and remainder fault on zero
divisors. Bitwise operations and right shift are total and never overflow. -/
def BinOp.evalExact (f : BinOp) {w : ℕ} (x y : BitVec w) : Option (BitVec w) :=
  match f with
  | .add => if x.toNat + y.toNat < 2 ^ w then some (x + y) else none
  | .sub => if y ≤ x then some (x - y) else none
  | .mul => if x.toNat * y.toNat < 2 ^ w then some (x * y) else none
  | .div => if y = 0 then none else some (x / y)
  | .mod => if y = 0 then none else some (x % y)
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shiftLeft => shiftLeftChecked x y
  | .shiftRight => some (x >>> y)

/-- Lean-`Nat` evaluation of a binary operation on `w`-bit words: subtraction clamps to `0` on
underflow and division/remainder by zero follow Lean's `x / 0 = 0`, `x % 0 = x`. Overflow on
addition, multiplication, and left shift still faults. -/
def BinOp.evalTotalNat (f : BinOp) {w : ℕ} (x y : BitVec w) : Option (BitVec w) :=
  match f with
  | .add => if x.toNat + y.toNat < 2 ^ w then some (x + y) else none
  | .sub => some (if y ≤ x then x - y else 0)
  | .mul => if x.toNat * y.toNat < 2 ^ w then some (x * y) else none
  | .div => some (x / y)
  | .mod => some (x % y)
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shiftLeft => shiftLeftChecked x y
  | .shiftRight => some (x >>> y)

theorem BinOp.evalTotalNat_of_evalExact_eq_some {w : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalExact x y = some val) : f.evalTotalNat x y = some val := by
  cases f with
  | sub =>
    simp only [evalExact, evalTotalNat] at h ⊢
    split at h
    · next hle => simp only [hle, ↓reduceIte, Option.some.injEq] at h ⊢; exact h
    · cases h
  | div =>
    simp only [evalExact, evalTotalNat] at h ⊢
    split at h
    · cases h
    · exact h
  | mod =>
    simp only [evalExact, evalTotalNat] at h ⊢
    split at h
    · cases h
    · exact h
  | add | mul | and | or | xor | shiftLeft | shiftRight => exact h

theorem BinOp.evalExact_mono {w w' : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalExact x y = some val) (hw : w ≤ w') :
    f.evalExact (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  have hpow : 2 ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right Nat.two_pos hw
  cases f with
  | add =>
    simp only [evalExact] at h ⊢
    split at h
    · next hlt =>
      cases h
      have hlt' : (x.setWidth w').toNat + (y.setWidth w').toNat < 2 ^ w' := by
        rw [toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw]; omega
      simp only [hlt', ↓reduceIte, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
        toNat_setWidth_of_le _ hw, BitVec.toNat_add, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (hlt.trans_le hpow)]
    · cases h
  | sub =>
    simp only [evalExact] at h ⊢
    split at h
    · next hle =>
      cases h
      have hle' : y.setWidth w' ≤ x.setWidth w' := (setWidth_le_setWidth_iff hw).2 hle
      simp only [hle', ↓reduceIte, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hle', toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
        toNat_setWidth_of_le _ hw, BitVec.toNat_sub_of_le hle]
    · cases h
  | mul =>
    simp only [evalExact] at h ⊢
    split at h
    · next hlt =>
      cases h
      have hlt' : (x.setWidth w').toNat * (y.setWidth w').toNat < 2 ^ w' := by
        rw [toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw]; exact hlt.trans_le hpow
      simp only [hlt', ↓reduceIte, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
        toNat_setWidth_of_le _ hw, BitVec.toNat_mul, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (hlt.trans_le hpow)]
    · cases h
  | div =>
    simp only [evalExact] at h ⊢
    split at h
    · cases h
    · next hne =>
      cases h
      have hne' : y.setWidth w' ≠ 0 := fun h0 =>
        hne (setWidth_injective_of_le hw (h0.trans (by apply BitVec.eq_of_toNat_eq; simp)))
      simp only [hne', ↓reduceIte, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
        toNat_setWidth_of_le _ hw, BitVec.toNat_udiv]
  | mod =>
    simp only [evalExact] at h ⊢
    split at h
    · cases h
    · next hne =>
      cases h
      have hne' : y.setWidth w' ≠ 0 := fun h0 =>
        hne (setWidth_injective_of_le hw (h0.trans (by apply BitVec.eq_of_toNat_eq; simp)))
      simp only [hne', ↓reduceIte, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
        toNat_setWidth_of_le _ hw, BitVec.toNat_umod]
  | and =>
    cases h
    simp only [evalExact, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
      toNat_setWidth_of_le _ hw, BitVec.toNat_and]
  | or =>
    cases h
    simp only [evalExact, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
      toNat_setWidth_of_le _ hw, BitVec.toNat_or]
  | xor =>
    cases h
    simp only [evalExact, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
      toNat_setWidth_of_le _ hw, BitVec.toNat_xor]
  | shiftLeft => exact shiftLeftChecked_mono h hw
  | shiftRight =>
    cases h
    simp only [evalExact, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_setWidth_of_le _ hw]
    simp [toNat_setWidth_of_le _ hw]

theorem BinOp.evalTotalNat_mono {w w' : ℕ} {f : BinOp} {x y val : BitVec w}
    (h : f.evalTotalNat x y = some val) (hw : w ≤ w') :
    f.evalTotalNat (x.setWidth w') (y.setWidth w') = some (val.setWidth w') := by
  cases f with
  | sub =>
    simp only [evalTotalNat, Option.some.injEq] at h ⊢
    subst h
    by_cases hle : y ≤ x
    · have hle' : y.setWidth w' ≤ x.setWidth w' := (setWidth_le_setWidth_iff hw).2 hle
      simp only [hle, hle', ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hle', toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
        toNat_setWidth_of_le _ hw, BitVec.toNat_sub_of_le hle]
    · have hle' : ¬y.setWidth w' ≤ x.setWidth w' := by rwa [setWidth_le_setWidth_iff hw]
      simp only [hle, hle', ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp
  | div =>
    cases h
    simp only [evalTotalNat, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
      toNat_setWidth_of_le _ hw, BitVec.toNat_udiv]
  | mod =>
    cases h
    simp only [evalTotalNat, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, toNat_setWidth_of_le _ hw, toNat_setWidth_of_le _ hw,
      toNat_setWidth_of_le _ hw, BitVec.toNat_umod]
  | add => exact BinOp.evalExact_mono (f := .add) h hw
  | mul => exact BinOp.evalExact_mono (f := .mul) h hw
  | and => exact BinOp.evalExact_mono (f := .and) h hw
  | or => exact BinOp.evalExact_mono (f := .or) h hw
  | xor => exact BinOp.evalExact_mono (f := .xor) h hw
  | shiftLeft => exact BinOp.evalExact_mono (f := .shiftLeft) h hw
  | shiftRight => exact BinOp.evalExact_mono (f := .shiftRight) h hw

/-- Operation symbols of `standardSignature`. -/
inductive StandardOp where
  | bin (f : BinOp)
  | width
  deriving DecidableEq, Repr

abbrev StandardOp.arity : StandardOp → ℕ
  | .bin _ => 2
  | .width => 0

abbrev standardSignature : Signature.{0} where
  Op := StandardOp
  arity := StandardOp.arity

/-- Exact word-RAM semantics for `standardSignature`. -/
def Semantics.exact : Semantics standardSignature where
  interp w
    | .bin f, args => f.evalExact (args 0) (args 1)
    | .width, _ => some (BitVec.ofNat w w)

/-- Lean-`Nat` semantics for `standardSignature`. -/
def Semantics.totalNat : Semantics standardSignature where
  interp w
    | .bin f, args => f.evalTotalNat (args 0) (args 1)
    | .width, _ => some (BitVec.ofNat w w)

@[simp]
theorem Semantics.exact_widthMono_iff {f : StandardOp} :
    Semantics.exact.WidthMono f ↔ f ≠ .width := by
  constructor
  · rintro h rfl
    have h01 := h (w := 0) (w' := 1) (args := Fin.elim0) (val := BitVec.ofNat 0 0) rfl
      (Nat.zero_le 1)
    simp [Semantics.exact] at h01
  · intro hf _ _ _ _ h hw
    cases f with
    | bin _ => exact BinOp.evalExact_mono h hw
    | width => exact absurd rfl hf

@[simp]
theorem Semantics.totalNat_widthMono_iff {f : StandardOp} :
    Semantics.totalNat.WidthMono f ↔ f ≠ .width := by
  constructor
  · rintro h rfl
    have h01 := h (w := 0) (w' := 1) (args := Fin.elim0) (val := BitVec.ofNat 0 0) rfl
      (Nat.zero_le 1)
    simp [Semantics.totalNat] at h01
  · intro hf _ _ _ _ h hw
    cases f with
    | bin _ => exact BinOp.evalTotalNat_mono h hw
    | width => exact absurd rfl hf

theorem Semantics.exact_refines_totalNat : Semantics.exact.Refines Semantics.totalNat := by
  intro w f args val h
  cases f with
  | bin _ => exact BinOp.evalTotalNat_of_evalExact_eq_some h
  | width => exact h

/-! ## Branch conditions, instructions, flat programs, and structured `Code` -/

inductive Cond (r : ℕ) where
  | eq (i j : Fin r)
  | lt (i j : Fin r)
  deriving DecidableEq, Repr

/-- Data instructions (matching `Cslib.WordRAM.Op` for structured code). -/
inductive Op (σ : Signature.{u}) (r : ℕ) where
  | const (dst : Fin r) (val : ℕ)
  | copy (dst src : Fin r)
  | alu (op : σ.Op) (dst : Fin r) (args : Fin (σ.arity op) → Fin r)
  | load (dst addr : Fin r)
  | store (addr src : Fin r)

abbrev Op.bin {r : ℕ} (f : BinOp) (dst i j : Fin r) : Op standardSignature r :=
  .alu (.bin f) dst ![i, j]

abbrev Op.width {r : ℕ} (dst : Fin r) : Op standardSignature r :=
  .alu .width dst ![]

inductive Instr (σ : Signature.{u}) (r : ℕ) where
  | op (o : Op σ r)
  | jump (target : ℕ)
  | branch (cond : Cond r) (target : ℕ)
  | halt (reg : Fin r)

abbrev Program (σ : Signature.{u}) (r : ℕ) := List (Instr σ r)

/-- Structured word-RAM programs (width-independent). -/
inductive Code (σ : Signature.{u}) (r : ℕ) where
  | op (o : Op σ r)
  | seq (c₁ c₂ : Code σ r)
  | branch (c : Cond r) (pos neg : Code σ r)
  | loop (c : Cond r) (body : Code σ r)

/-! ## Syntactically word-bounded `Data w r` and `State w r` -/

/-- Register file and `2 ^ w`-cell memory of a `w`-bit word RAM with `r` registers.
Word bounds are enforced syntactically by `BitVec w`; no `Data.Bounded` invariant is needed. -/
@[ext]
structure Data (w r : ℕ) where
  regs : Fin r → BitVec w
  mem : BitVec w → BitVec w

namespace Data

variable {w r : ℕ}

def zero : Data w r where
  regs _ := 0
  mem _ := 0

def setReg (x : Data w r) (i : Fin r) (val : BitVec w) : Data w r :=
  ⟨Function.update x.regs i val, x.mem⟩

def setMem (x : Data w r) (addr val : BitVec w) : Data w r :=
  ⟨x.regs, Function.update x.mem addr val⟩

@[simp] theorem zero_regs (i : Fin r) : (zero (w := w)).regs i = 0 := rfl
@[simp] theorem zero_mem (a : BitVec w) : (zero (r := r)).mem a = 0 := rfl

@[simp] theorem setReg_regs_self (x : Data w r) (i : Fin r) (val : BitVec w) :
    (x.setReg i val).regs i = val := by simp [setReg]
@[simp] theorem setReg_regs_of_ne {x : Data w r} {i j : Fin r} {val : BitVec w} (h : j ≠ i) :
    (x.setReg i val).regs j = x.regs j := by simp [setReg, h]
theorem setReg_regs_of_eq {x : Data w r} {i j : Fin r} (h : j = i) (val : BitVec w) :
    (x.setReg i val).regs j = val := h ▸ setReg_regs_self x i val
@[simp] theorem setReg_mem (x : Data w r) (i : Fin r) (val : BitVec w) :
    (x.setReg i val).mem = x.mem := rfl
theorem setReg_mem_apply (x : Data w r) (i : Fin r) (val b : BitVec w) :
    (x.setReg i val).mem b = x.mem b := rfl

@[simp] theorem setMem_mem_self (x : Data w r) (addr val : BitVec w) :
    (x.setMem addr val).mem addr = val := by simp [setMem]
@[simp] theorem setMem_mem_of_ne {x : Data w r} {addr b val : BitVec w} (h : b ≠ addr) :
    (x.setMem addr val).mem b = x.mem b := by simp [setMem, h]
theorem setMem_mem_of_eq {x : Data w r} {addr b : BitVec w} (h : b = addr) (val : BitVec w) :
    (x.setMem addr val).mem b = val := h ▸ setMem_mem_self x addr val
@[simp] theorem setMem_mem (x : Data w r) (addr val : BitVec w) :
    (x.setMem addr val).mem = Function.update x.mem addr val := rfl
@[simp] theorem setMem_regs (x : Data w r) (addr val : BitVec w) :
    (x.setMem addr val).regs = x.regs := rfl
theorem setMem_regs_apply (x : Data w r) (addr val : BitVec w) (j : Fin r) :
    (x.setMem addr val).regs j = x.regs j := rfl

@[simp] theorem setReg_eq_self (x : Data w r) (i : Fin r) : x.setReg i (x.regs i) = x :=
  Data.ext (Function.update_eq_self i x.regs) rfl
@[simp] theorem setReg_setReg (x : Data w r) (i : Fin r) (u val : BitVec w) :
    (x.setReg i u).setReg i val = x.setReg i val :=
  Data.ext (Function.update_idem ..) rfl

/-- Initial data for a list of `w`-bit input words whose length fits in `w` bits. -/
def init (input : List (BitVec w)) (_hlen : input.length < 2 ^ w) : Data w r where
  regs _ := 0
  mem a := if a = 0 then BitVec.ofNat w input.length else input[a.toNat - 1]?.getD 0

instance : Inhabited (Data w r) := ⟨zero⟩

@[simp] theorem init_regs (input : List (BitVec w)) (hlen : input.length < 2 ^ w) (i : Fin r) :
    (init input hlen).regs i = 0 := rfl

theorem init_mem_zero (input : List (BitVec w)) (hlen : input.length < 2 ^ w) :
    (init (r := r) input hlen).mem 0 = BitVec.ofNat w input.length := rfl

theorem init_mem_of_ne_zero (input : List (BitVec w)) (hlen : input.length < 2 ^ w)
    {a : BitVec w} (ha : a ≠ 0) :
    (init (r := r) input hlen).mem a = input[a.toNat - 1]?.getD 0 := by
  simp only [init, ha, ↓reduceIte]

theorem init_mem_ofNat_succ (input : List (BitVec w)) (hlen : input.length < 2 ^ w)
    {a : ℕ} (ha : a + 1 < 2 ^ w) :
    (init (r := r) input hlen).mem (BitVec.ofNat w (a + 1)) = input[a]?.getD 0 := by
  have hne : BitVec.ofNat w (a + 1) ≠ 0 := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
    simp at this
  rw [init_mem_of_ne_zero input hlen hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  simp

/-- Zero-extend registers and memory from width `w` to width `w'`, filling addresses `≥ 2 ^ w` with
`0`. -/
def setWidth (x : Data w r) (w' : ℕ) : Data w' r where
  regs i := (x.regs i).setWidth w'
  mem a := if a.toNat < 2 ^ w then (x.mem (BitVec.ofNat w a.toNat)).setWidth w' else 0

@[simp] theorem setWidth_regs (x : Data w r) (w' : ℕ) (i : Fin r) :
    (x.setWidth w').regs i = (x.regs i).setWidth w' := rfl

theorem setWidth_mem_setWidth {x : Data w r} {w' : ℕ} (hw : w ≤ w') (a : BitVec w) :
    (x.setWidth w').mem (a.setWidth w') = (x.mem a).setWidth w' := by
  have hlt : (a.setWidth w').toNat < 2 ^ w := by rw [toNat_setWidth_of_le _ hw]; exact a.isLt
  simp only [setWidth, hlt, ↓reduceIte]
  have ha : BitVec.ofNat w (a.setWidth w').toNat = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, toNat_setWidth_of_le _ hw, Nat.mod_eq_of_lt a.isLt]
  rw [ha]

theorem setWidth_setReg (x : Data w r) (w' : ℕ) (i : Fin r) (val : BitVec w) :
    (x.setReg i val).setWidth w' = (x.setWidth w').setReg i (val.setWidth w') := by
  ext j : 2
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · rfl

theorem setWidth_setMem {x : Data w r} {w' : ℕ} (hw : w ≤ w') (addr val : BitVec w) :
    (x.setMem addr val).setWidth w' =
      (x.setWidth w').setMem (addr.setWidth w') (val.setWidth w') := by
  ext j : 2
  · rfl
  · by_cases h : j = addr.setWidth w'
    · subst h
      rw [setWidth_mem_setWidth hw, setMem_mem_self, setMem_mem_self]
    · rw [setMem_mem_of_ne h]
      simp only [setWidth]
      split
      · next hlt =>
        have hne : BitVec.ofNat w j.toNat ≠ addr := by
          intro heq
          apply h
          apply BitVec.eq_of_toNat_eq
          rw [toNat_setWidth_of_le _ hw]
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
          exact this
        rw [setMem_mem_of_ne hne]
      · rfl

theorem setWidth_init {w' : ℕ} (hw : w ≤ w') (input : List (BitVec w))
    (hlen : input.length < 2 ^ w)
    (hlen' : (input.map (BitVec.setWidth w')).length < 2 ^ w') :
    (init (r := r) input hlen).setWidth w' = init (input.map (BitVec.setWidth w')) hlen' := by
  ext a : 2
  · simp [setWidth, init]
  · by_cases ha0 : a = 0
    · subst ha0
      have h0 : (0 : BitVec w').toNat < 2 ^ w := by simp
      simp only [setWidth, h0, ↓reduceIte, init_mem_zero, List.length_map]
      have hz : BitVec.ofNat w (0 : BitVec w').toNat = 0 := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hz, init_mem_zero, setWidth_ofNat_of_lt hlen hw]
    · rw [init_mem_of_ne_zero _ _ ha0]
      simp only [setWidth]
      split
      · next hlt =>
        have hne : BitVec.ofNat w a.toNat ≠ 0 := by
          intro h0; apply ha0; apply BitVec.eq_of_toNat_eq
          have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
          simpa using this
        rw [init_mem_of_ne_zero _ _ hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          List.getElem?_map]
        cases input[a.toNat - 1]? with
        | none => simp
        | some v => simp
      · next hge =>
        have hge' : input.length ≤ a.toNat - 1 := by omega
        simp [List.getElem?_eq_none (by simpa using hge')]

end Data

/-- Machine state: program counter and `w`-bit register/memory data. -/
@[ext]
structure State (w r : ℕ) where
  pc : ℕ
  data : Data w r

@[simps] def State.zero {w r : ℕ} : State w r := ⟨0, .zero⟩
@[simps] def State.init {w r : ℕ} (input : List (BitVec w)) (hlen : input.length < 2 ^ w) :
    State w r := ⟨0, .init input hlen⟩
@[simps] def State.setWidth {w r : ℕ} (s : State w r) (w' : ℕ) : State w' r :=
  ⟨s.pc, s.data.setWidth w'⟩

def Cond.Holds {w r : ℕ} : Cond r → Data w r → Prop
  | .eq i j, x => x.regs i = x.regs j
  | .lt i j, x => x.regs i < x.regs j

instance {w r : ℕ} (c : Cond r) (x : Data w r) : Decidable (c.Holds x) :=
  match c with
  | .eq i j => inferInstanceAs (Decidable (x.regs i = x.regs j))
  | .lt i j => inferInstanceAs (Decidable (x.regs i < x.regs j))

@[simp] theorem Cond.holds_eq {w r : ℕ} {i j : Fin r} {x : Data w r} :
    (Cond.eq i j).Holds x ↔ x.regs i = x.regs j := Iff.rfl
@[simp] theorem Cond.holds_lt {w r : ℕ} {i j : Fin r} {x : Data w r} :
    (Cond.lt i j).Holds x ↔ x.regs i < x.regs j := Iff.rfl

theorem Cond.holds_setWidth_iff {w w' r : ℕ} {c : Cond r} {x : Data w r} (hw : w ≤ w') :
    c.Holds (x.setWidth w') ↔ c.Holds x := by
  cases c with
  | eq i j => exact (setWidth_injective_of_le hw).eq_iff
  | lt i j => exact setWidth_lt_setWidth_iff hw

/-! ## Operational semantics (data ops, flat steps, and structured `Exec`/`ExecWithin`) -/

def Op.eval {σ : Signature.{u}} {r : ℕ} (S : Semantics σ) (w : ℕ) :
    Op σ r → Data w r → Option (Data w r)
  | .const dst val, x =>
    if val < 2 ^ w then some (x.setReg dst (BitVec.ofNat w val)) else none
  | .copy dst src, x => some (x.setReg dst (x.regs src))
  | .alu f dst args, x =>
    match S.interp w f (x.regs ∘ args) with
    | some val => some (x.setReg dst val)
    | none => none
  | .load dst addr, x => some (x.setReg dst (x.mem (x.regs addr)))
  | .store addr src, x => some (x.setMem (x.regs addr) (x.regs src))

inductive Outcome (w r : ℕ) where
  | next (s : State w r)
  | halt (data : Data w r) (val : BitVec w)
  | fault

def step {σ : Signature.{u}} {r : ℕ} (S : Semantics σ) (w : ℕ) (p : Program σ r)
    (s : State w r) : Outcome w r :=
  match p[s.pc]? with
  | none => .fault
  | some (.op o) =>
    match o.eval S w s.data with
    | some x => .next ⟨s.pc + 1, x⟩
    | none => .fault
  | some (.jump target) => .next ⟨target, s.data⟩
  | some (.branch c target) => .next ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩
  | some (.halt i) => .halt s.data (s.data.regs i)

def Next {σ : Signature.{u}} {r : ℕ} (S : Semantics σ) (w : ℕ) (p : Program σ r)
    (s t : State w r) : Prop :=
  step S w p s = .next t

abbrev Runs {σ : Signature.{u}} {r : ℕ} (S : Semantics σ) (w : ℕ) (p : Program σ r) :
    State w r → State w r → ℕ → Prop :=
  Relation.RelatesInSteps (Next S w p)

def HaltsState {σ : Signature.{u}} {r : ℕ} (S : Semantics σ) (w : ℕ) (p : Program σ r)
    (s : State w r) (d : Data w r) (val : BitVec w) (n : ℕ) : Prop :=
  ∃ t m, Runs S w p s t m ∧ step S w p t = .halt d val ∧ n = m + 1

def Halts {σ : Signature.{u}} {r : ℕ} (S : Semantics σ) (w : ℕ) (p : Program σ r)
    (s : State w r) (val : BitVec w) (n : ℕ) : Prop :=
  ∃ d, HaltsState S w p s d val n

/-- Structured exact-step execution relation (no `Bounded` invariant needed!). -/
inductive Exec {σ : Signature.{u}} {r : ℕ} (S : Semantics σ) (w : ℕ) :
    Code σ r → Data w r → Data w r → ℕ → Prop where
  | op {o : Op σ r} {x y : Data w r} : o.eval S w x = some y → Exec S w (.op o) x y 1
  | seq {c₁ c₂ : Code σ r} {x y z : Data w r} {m n : ℕ} :
      Exec S w c₁ x y m → Exec S w c₂ y z n → Exec S w (.seq c₁ c₂) x z (m + n)
  | branch_pos {c : Cond r} {pos neg : Code σ r} {x y : Data w r} {n : ℕ} :
      c.Holds x → Exec S w pos x y n → Exec S w (.branch c pos neg) x y (n + 1)
  | branch_neg {c : Cond r} {pos neg : Code σ r} {x y : Data w r} {n : ℕ} :
      ¬c.Holds x → Exec S w neg x y n → Exec S w (.branch c pos neg) x y (n + 2)
  | loop_exit {c : Cond r} {body : Code σ r} {x : Data w r} :
      ¬c.Holds x → Exec S w (.loop c body) x x 2
  | loop_iter {c : Cond r} {body : Code σ r} {x y z : Data w r} {m n : ℕ} :
      c.Holds x → Exec S w body x y m → Exec S w (.loop c body) y z n →
      Exec S w (.loop c body) x z (m + n + 2)

/-- Structured bounded-step execution relation. -/
def ExecWithin {σ : Signature.{u}} {r : ℕ} (S : Semantics σ) (w : ℕ) (c : Code σ r)
    (x y : Data w r) (T : ℕ) : Prop :=
  ∃ n ≤ T, Exec S w c x y n

namespace Exec

variable {σ : Signature.{u}} {r w : ℕ} {S S₁ S₂ : Semantics σ} {c c₁ c₂ pos neg body : Code σ r}
  {cond : Cond r} {x y z : Data w r} {m n : ℕ}

theorem within (h : Exec S w c x y n) : ExecWithin S w c x y n := ⟨n, le_rfl, h⟩

/-- Semantic refinement lifts `Exec` unconditionally (zero `Bounded` premises). -/
theorem of_refines (h : Exec S₁ w c x y n) (href : S₁.Refines S₂) : Exec S₂ w c x y n := by
  induction h with
  | op ho =>
    apply Exec.op
    rename_i o x' y'
    cases o with
    | alu f d args =>
      simp only [Op.eval] at ho ⊢
      cases hf : S₁.interp w f (x'.regs ∘ args) with
      | none => simp [hf] at ho
      | some v => simp only [hf, Option.some.injEq] at ho; simp only [href hf, ho]
    | const _ _ | copy _ _ | load _ _ | store _ _ => exact ho
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hc => exact .loop_exit hc
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl

/-- Register preservation predicate. -/
def _root_.CslibFrontierTests.WordRAMBitVecPilot.Op.dest {σ : Signature.{u}} {r : ℕ} :
    Op σ r → Option (Fin r)
  | .const d _ | .copy d _ | .alu _ d _ | .load d _ => some d
  | .store _ _ => none

def _root_.CslibFrontierTests.WordRAMBitVecPilot.Code.Preserves {σ : Signature.{u}} {r : ℕ}
    (c : Code σ r) (reg : Fin r) : Prop :=
  match c with
  | .op o => o.dest ≠ some reg
  | .seq c₁ c₂ => c₁.Preserves reg ∧ c₂.Preserves reg
  | .branch _ pos neg => pos.Preserves reg ∧ neg.Preserves reg
  | .loop _ body => body.Preserves reg

theorem regs_eq {reg : Fin r} (h : Exec S w c x y n) (hp : c.Preserves reg) :
    y.regs reg = x.regs reg := by
  induction h with
  | op ho =>
    rename_i o x' y'
    cases o with
    | const d v =>
      simp only [Op.eval] at ho
      split at ho
      · cases ho; exact Data.setReg_regs_of_ne (fun he => hp (congrArg some he.symm))
      · cases ho
    | copy d s => cases ho; exact Data.setReg_regs_of_ne (fun he => hp (congrArg some he.symm))
    | alu f d args =>
      simp only [Op.eval] at ho
      cases hf : S.interp w f (x'.regs ∘ args) with
      | none => simp [hf] at ho
      | some v =>
        simp only [hf, Option.some.injEq] at ho; subst ho
        exact Data.setReg_regs_of_ne (fun he => hp (congrArg some he.symm))
    | load d a => cases ho; exact Data.setReg_regs_of_ne (fun he => hp (congrArg some he.symm))
    | store a s => cases ho; rfl
  | seq _ _ ih₁ ih₂ => exact (ih₂ hp.2).trans (ih₁ hp.1)
  | branch_pos _ _ ih => exact ih hp.1
  | branch_neg _ _ ih => exact ih hp.2
  | loop_exit _ => rfl
  | loop_iter _ _ _ ihb ihl => exact (ihl hp).trans (ihb hp)

end Exec

namespace ExecWithin

variable {σ : Signature.{u}} {r w : ℕ} {S S₁ S₂ : Semantics σ} {c c₁ c₂ pos neg body : Code σ r}
  {cond : Cond r} {x y z : Data w r} {T T₁ T₂ : ℕ}

theorem mono (h : ExecWithin S w c x y T₁) (hT : T₁ ≤ T₂) : ExecWithin S w c x y T₂ :=
  let ⟨n, hn, he⟩ := h; ⟨n, hn.trans hT, he⟩

theorem seq (h₁ : ExecWithin S w c₁ x y T₁) (h₂ : ExecWithin S w c₂ y z T₂) :
    ExecWithin S w (.seq c₁ c₂) x z (T₁ + T₂) :=
  let ⟨m, hm, he₁⟩ := h₁; let ⟨n, hn, he₂⟩ := h₂
  ⟨m + n, Nat.add_le_add hm hn, .seq he₁ he₂⟩

theorem branch_pos (hc : cond.Holds x) (h : ExecWithin S w pos x y T) :
    ExecWithin S w (.branch cond pos neg) x y (T + 1) :=
  let ⟨n, hn, he⟩ := h; ⟨n + 1, Nat.add_le_add_right hn 1, .branch_pos hc he⟩

theorem branch_neg (hc : ¬cond.Holds x) (h : ExecWithin S w neg x y T) :
    ExecWithin S w (.branch cond pos neg) x y (T + 2) :=
  let ⟨n, hn, he⟩ := h; ⟨n + 2, Nat.add_le_add_right hn 2, .branch_neg hc he⟩

theorem loop_exit (hc : ¬cond.Holds x) : ExecWithin S w (.loop cond body) x x 2 :=
  (Exec.loop_exit hc).within

theorem loop_iter (hc : cond.Holds x) (h₁ : ExecWithin S w body x y T₁)
    (h₂ : ExecWithin S w (.loop cond body) y z T₂) :
    ExecWithin S w (.loop cond body) x z (T₁ + T₂ + 2) :=
  let ⟨m, hm, he₁⟩ := h₁; let ⟨n, hn, he₂⟩ := h₂
  ⟨m + n + 2, by omega, .loop_iter hc he₁ he₂⟩

theorem of_refines (h : ExecWithin S₁ w c x y T) (href : S₁.Refines S₂) :
    ExecWithin S₂ w c x y T :=
  let ⟨n, hn, he⟩ := h; ⟨n, hn, he.of_refines href⟩

theorem regs_eq {reg : Fin r} (h : ExecWithin S w c x y T) (hp : c.Preserves reg) :
    y.regs reg = x.regs reg :=
  let ⟨_, _, he⟩ := h; he.regs_eq hp

end ExecWithin

/-! ## Word-size monotonicity and semantic refinement for flat `Next`/`Runs`/`HaltsState` -/

def Op.WidthMono {σ : Signature.{u}} {r : ℕ} (o : Op σ r) (S : Semantics σ) : Prop :=
  match o with
  | .alu f _ _ => S.WidthMono f
  | _ => True

def Instr.WidthMono {σ : Signature.{u}} {r : ℕ} (i : Instr σ r) (S : Semantics σ) : Prop :=
  match i with
  | .op o => o.WidthMono S
  | _ => True

def Program.WidthMono {σ : Signature.{u}} {r : ℕ} (p : Program σ r) (S : Semantics σ) : Prop :=
  ∀ i ∈ p, i.WidthMono S

/-- Widening a single data op under `w ≤ w'` (no `Data.Bounded` premise!). -/
theorem Op.eval_mono_width {σ : Signature.{u}} {r w w' : ℕ} {S : Semantics σ} {o : Op σ r}
    {x y : Data w r} (h : o.eval S w x = some y) (ho : o.WidthMono S) (hw : w ≤ w') :
    o.eval S w' (x.setWidth w') = some (y.setWidth w') := by
  cases o with
  | const d v =>
    simp only [Op.eval] at h ⊢
    split at h
    · next hv =>
      cases h
      have hv' : v < 2 ^ w' := hv.trans_le (Nat.pow_le_pow_right Nat.two_pos hw)
      simp only [hv', ↓reduceIte, Data.setWidth_setReg, setWidth_ofNat_of_lt hv hw]
    · cases h
  | copy d s =>
    cases h; simp only [Op.eval, Data.setWidth_setReg, Data.setWidth_regs]
  | alu f d args =>
    simp only [Op.eval] at h ⊢
    cases hf : S.interp w f (x.regs ∘ args) with
    | none => simp [hf] at h
    | some val =>
      simp only [hf, Option.some.injEq] at h; subst h
      have hf' : S.interp w' f ((x.setWidth w').regs ∘ args) = some (val.setWidth w') :=
        ho hf hw
      rw [hf', Data.setWidth_setReg]
  | load d a =>
    cases h
    simp only [Op.eval, Data.setWidth_setReg, Data.setWidth_regs, Data.setWidth_mem_setWidth hw]
  | store a s =>
    cases h
    simp only [Op.eval, Data.setWidth_setMem hw, Data.setWidth_regs]

/-- Widening a continuing flat step (no `Data.Bounded` premise!). -/
theorem Next.mono_width {σ : Signature.{u}} {r w w' : ℕ} {S : Semantics σ} {p : Program σ r}
    {s t : State w r} (h : Next S w p s t) (hp : p.WidthMono S) (hw : w ≤ w') :
    Next S w' p (s.setWidth w') (t.setWidth w') := by
  unfold Next step at h ⊢
  cases hpc : p[s.pc]? with
  | none => simp [hpc] at h
  | some instr =>
    simp only [State.setWidth_pc, hpc] at h ⊢
    cases instr with
    | op o =>
      cases ho : o.eval S w s.data with
      | none => simp [ho] at h
      | some y =>
        simp only [ho, Outcome.next.injEq] at h
        subst h
        have hm : o.WidthMono S := hp _ (List.mem_of_getElem? hpc)
        simp only [Op.eval_mono_width ho hm hw, State.setWidth]
    | jump target =>
      simp only [Outcome.next.injEq] at h; subst h; rfl
    | branch c target =>
      simp only [Outcome.next.injEq] at h; subst h
      simp only [Cond.holds_setWidth_iff hw, State.setWidth]
    | halt _ => cases h

/-- Multi-step widening is a one-liner via `RelatesInSteps.map`. -/
theorem Runs.mono_width {σ : Signature.{u}} {r w w' n : ℕ} {S : Semantics σ} {p : Program σ r}
    {s t : State w r} (h : Runs S w p s t n) (hp : p.WidthMono S) (hw : w ≤ w') :
    Runs S w' p (s.setWidth w') (t.setWidth w') n :=
  h.map (fun u => u.setWidth w') (fun _ _ hstep => hstep.mono_width hp hw)

/-- Semantic refinement of a flat step (no `Data.Bounded` premise!). -/
theorem Next.of_refines {σ : Signature.{u}} {r w : ℕ} {S₁ S₂ : Semantics σ} {p : Program σ r}
    {s t : State w r} (h : Next S₁ w p s t) (href : S₁.Refines S₂) : Next S₂ w p s t := by
  unfold Next step at h ⊢
  cases hpc : p[s.pc]? with
  | none => simp [hpc] at h
  | some instr =>
    simp only [hpc] at h ⊢
    cases instr with
    | op o =>
      cases ho : o.eval S₁ w s.data with
      | none => simp [ho] at h
      | some y =>
        simp only [ho] at h
        have ho₂ : o.eval S₂ w s.data = some y := by
          cases o with
          | alu f d args =>
            simp only [Op.eval] at ho ⊢
            cases hf : S₁.interp w f (s.data.regs ∘ args) with
            | none => simp [hf] at ho
            | some v => simp only [hf, Option.some.injEq] at ho; simp only [href hf, ho]
          | const _ _ | copy _ _ | load _ _ | store _ _ => exact ho
        simp only [ho₂, h]
    | jump _ | branch _ _ | halt _ => exact h

/-- Multi-step refinement is a one-liner via `RelatesInSteps.map`. -/
theorem Runs.of_refines {σ : Signature.{u}} {r w n : ℕ} {S₁ S₂ : Semantics σ} {p : Program σ r}
    {s t : State w r} (h : Runs S₁ w p s t n) (href : S₁.Refines S₂) : Runs S₂ w p s t n :=
  h.map id (fun _ _ hstep => hstep.of_refines href)

end CslibFrontierTests.WordRAMBitVecPilot
