/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Ops
public import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Loops
public import CslibFrontier.Computability.WordRAM.Function

/-!
# End-to-end compilation of `CostedIR.Expr` to flat `Cslib.WordRAM.Program`

Assembles the per-constructor execution lemmas of
`CslibFrontier.Computability.CostedIR.WordRAM.Compile.Core`,
`CslibFrontier.Computability.CostedIR.WordRAM.Compile.Ops`, and
`CslibFrontier.Computability.CostedIR.WordRAM.Compile.Loops` into the structural induction
theorem `compileExpr_spec`, then packages compiled `CostedIR` expressions — including unclamped
list traversals, `caseList`, and runtime-bounded `whileB` loops — into flat, deterministic,
width-blind `Cslib.WordRAM.Program .standard` programs:

* `compileNatProgram` for `Expr O [.nat] .nat`: computes `fun n => e.eval OI (.cons n .nil)` from
  `State.init [n]` (`WordRAM.Program.ComputesInTime` and `WordRAM.UniformComputableInTime`) at
  word widths satisfying `w ≥ e.widthAt OI (RAM.bitLength n) (.cons n .nil)` and the arena
  headroom requirement.
* `compileListProgram` for `Expr O [.list .nat] t`: loads `State.init xs` via `loadInputListCode`
  and evaluates `e`, yielding `WordRAM.Program.ComputesInTime` / `WordRAM.UniformComputableInTime`
  when `t = .nat`, `WordRAM.Program.DecidesInTime` / `WordRAM.UniformDecidableInTime` when
  `t = .bool`, and transdichotomous logarithmic-width `WordRAM.UniformComputableInPolyTime` on
  bitstring inputs `List Bool` (`compileBitListProgram_uniformComputableInPolyTime`) for any
  expression with polynomially bounded `e.costAt OI` and logarithmic `e.widthAt OI`.

## Main definitions

- `listInputBitWidth`: maximum bit length of `xs.length` and every element of `xs : List ℕ`.
- `compileNatCode`, `compileNatProgram`: structured and flat Word-RAM programs for
  `Expr O [.nat] .nat`.
- `compileListCode`, `compileListProgram`: structured and flat Word-RAM programs for
  `Expr O [.list .nat] t`.
- `bitsToWords`: encodes a bitstring `List Bool` as `0`/`1` machine words.

## Main results

- `compileExpr_spec`: every `CostedIR.Expr` satisfying `UsesKeyOrd` satisfies `CompileSpec`.
- `compileNatProgram_not_readsWidth`, `compileNatProgram_isRandFree`,
  `compileNatProgram_computesInTime`, `compileNatProgram_uniformComputableInTime`: width-blind,
  deterministic flat Word-RAM compilation for scalar inputs.
- `compileListProgram_not_readsWidth`, `compileListProgram_isRandFree`,
  `compileListProgram_computesInTime`, `compileListProgram_uniformComputableInTime`,
  `compileListProgram_decidesInTime`, `compileListProgram_uniformDecidableInTime`: width-blind,
  deterministic flat Word-RAM compilation for word-list functions and deciders.
- `compileBitListProgram_uniformComputableInPolyTime`: transdichotomous logarithmic-width
  `WordRAM.UniformComputableInPolyTime` on bitstring inputs when the specialized cost annotation
  is polynomially bounded and the width annotation is logarithmically bounded.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

/-! ## 1. Full Structural Induction (`compileExpr_spec`) -/

section Induction

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
  {rOp rMap totalSlots : ℕ}

/-- **Full `CostedIR` expression compiler correctness.** Every expression `e` satisfying
`UsesKeyOrd keyOrd` compiles to deterministic, width-blind structured Word-RAM code satisfying
`CompileSpec` under any size-honest, `OpsMapCompatible` interpretation `OI`, lawful key-equality
family `keyOrd`, `OpsMapValid` codomain preservation, uniform atomic-op realization `R`, and
persistent map realization `M`. -/
theorem compileExpr_spec (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (hu : UsesKeyOrd keyOrd e)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + e.regSlots ≤ totalSlots) :
    CompileSpec R M e hu env next h := by
  induction e generalizing next with
  | var v => exact compile_var R M v hu env next h
  | unit => exact compile_unit R M hu env next h
  | bool b => exact compile_bool R M b hu env next h
  | nat n => exact compile_nat R M n hu env next h
  | add a b iha ihb =>
    exact compile_add R M a b hu env next h (iha hu.1 env next _) (ihb hu.2 env (next + 1) _)
  | sub a b iha ihb =>
    exact compile_sub R M a b hu env next h (iha hu.1 env next _) (ihb hu.2 env (next + 1) _)
  | mulK k a iha => exact compile_mulK R M k a hu env next h (iha hu env next _)
  | divK k a iha => exact compile_divK R M k a hu env next h (iha hu env next _)
  | modK k a iha => exact compile_modK R M k a hu env next h (iha hu env next _)
  | lt a b iha ihb =>
    exact compile_lt R M a b hu env next h (iha hu.1 env next _) (ihb hu.2 env (next + 1) _)
  | eqN a b iha ihb =>
    exact compile_eqN R M a b hu env next h (iha hu.1 env next _) (ihb hu.2 env (next + 1) _)
  | not a iha => exact compile_not R M a hu env next h (iha hu env next _)
  | and a b iha ihb =>
    exact compile_and R M a b hu env next h (iha hu.1 env next _) (ihb hu.2 env next _)
  | ite c a b ihc iha ihb =>
    exact compile_ite R M c a b hu env next h
      (ihc hu.1 env next _) (iha hu.2.1 env next _) (ihb hu.2.2 env next _)
  | pair a b iha ihb =>
    exact compile_pair R M a b hu env next h (iha hu.1 env next _) (ihb hu.2 env (next + 1) _)
  | fst a iha => exact compile_fst R M a hu env next h (iha hu env next _)
  | snd a iha => exact compile_snd R M a hu env next h (iha hu env next _)
  | inl a iha => exact compile_inl R M a hu env next h (iha hu env next _)
  | inr a iha => exact compile_inr R M a hu env next h (iha hu env next _)
  | none => exact compile_none R M hu env next h
  | some a iha => exact compile_some R M a hu env next h (iha hu env next _)
  | caseOpt e n s ihe ihn ihs =>
    exact compile_caseOpt R M hord hresp e n s hu env next h
      (ihe hu.1 env next _) (ihn hu.2.1 env next _) (ihs hu.2.2 _ (next + 1) _)
  | caseSum e l r ihe ihl ihr =>
    exact compile_caseSum R M hord hresp e l r hu env next h
      (ihe hu.1 env next _) (ihl hu.2.1 _ (next + 1) _) (ihr hu.2.2 _ (next + 1) _)
  | caseList e n c ihe ihn ihc =>
    exact compile_caseList R M hord hresp e n c hu env next h
      (ihe hu.1 env next _) (ihn hu.2.1 env next _) (ihc hu.2.2 _ (next + 2) _)
  | letE e b ihe ihb =>
    exact compile_letE R M hord hresp e b hu env next h
      (ihe hu.1 env next _) (ihb hu.2 _ (next + 1) _)
  | op o a iha =>
    exact compile_op R M hO hord hresp hOpValid o a hu env next h (iha hu env next _)
  | nil => exact compile_nil R M hu env next h
  | cons a l iha ihl =>
    exact compile_cons R M a l hu env next h (iha hu.1 env next _) (ihl hu.2 env (next + 1) _)
  | len l ihl => exact compile_len R M l hu env next h (ihl hu env next _)
  | take n l ihn ihl =>
    exact compile_take R M n l hu env next h (ihn hu.1 env next _) (ihl hu.2 env (next + 1) _)
  | appendL a b iha ihb =>
    exact compile_appendL R M a b hu env next h (iha hu.1 env next _) (ihb hu.2 env (next + 1) _)
  | findB l p ihl ihp =>
    exact compile_findB R M hord hresp l p hu env next h
      (ihl hu.1 env next _) (ihp hu.2 _ (next + 2) _)
  | anyB l p ihl ihp =>
    exact compile_anyB R M hord hresp l p hu env next h
      (ihl hu.1 env next _) (ihp hu.2 _ (next + 2) _)
  | mapB l f ihl ihf =>
    exact compile_mapB R M hord hresp l f hu env next h
      (ihl hu.1 env next _) (ihf hu.2 _ (next + 3) _)
  | foldrB l z f ihl ihz ihf =>
    exact compile_foldrB R M hord hresp l z f hu env next h
      (ihl hu.1 env next _) (ihz hu.2.1 env (next + 1) _) (ihf hu.2.2 _ (next + 3) _)
  | whileB b init step ihb ihi ihs =>
    exact compile_whileB R M hord hresp b init step hu env next h
      (ihb hu.1 env next _) (ihi hu.2.1 env (next + 1) _) (ihs hu.2.2 _ (next + 2) _)
  | mEmpty => exact compile_mEmpty R M hu env next h
  | mGet eqE ltE m key _ _ ihm ihk =>
    exact compile_mGet R M hord hresp eqE ltE m key hu env next h
      (ihm hu.right.right.right.left env next _) (ihk hu.right.right.right.right env (next + 1) _)
  | mSet eqE ltE m key val _ _ ihm ihk ihv =>
    exact compile_mSet R M hord hresp eqE ltE m key val hu env next h
      (ihm hu.right.right.right.left env next _)
      (ihk hu.right.right.right.right.left env (next + 1) _)
      (ihv hu.right.right.right.right.right env (next + 2) _)

end Induction

/-! ## 2. Input Bit Width -/

/-- The maximum of one, the bit length of the entry count, and the bit lengths of the entries.
The count contributes logarithmically in the list length. The entries can dominate the bound. -/
@[expose] def listInputBitWidth (xs : List ℕ) : ℕ :=
  max (RAM.bitLength xs.length) (xs.foldr (fun x m => max (RAM.bitLength x) m) 1)

/-- `RAM.bitLength xs.length ≤ listInputBitWidth xs`. -/
theorem bitLength_length_le_listInputBitWidth (xs : List ℕ) :
    RAM.bitLength xs.length ≤ listInputBitWidth xs :=
  le_max_left ..

private theorem bitLength_le_foldr_max {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    RAM.bitLength x ≤ xs.foldr (fun y m => max (RAM.bitLength y) m) 1 := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left ..
    · exact (ih hx).trans (le_max_right ..)

/-- Every element's bit length is bounded by `listInputBitWidth xs`. -/
theorem bitLength_le_listInputBitWidth {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    RAM.bitLength x ≤ listInputBitWidth xs :=
  (bitLength_le_foldr_max hx).trans (le_max_right ..)

/-- Any `xs : List ℕ` satisfies `(Ty.list .nat).Fits S (listInputBitWidth xs) xs`. -/
theorem listInputBitWidth_fits {B : Type} {S : SortInterp B} (xs : List ℕ) :
    (Ty.list .nat).Fits S (listInputBitWidth xs) xs :=
  ⟨bitLength_length_le_listInputBitWidth xs, fun _ hx => bitLength_le_listInputBitWidth hx⟩

/-! ## 3. Flat Word-RAM Programs for Scalar Inputs (`Expr O [.nat] .nat`) -/

section ScalarProgram

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {rOp rMap : ℕ}

/-- Preamble of `compileNatCode`: initialize `rZero ← 0`, `rOne ← 1`, `rHp ← 2`, and load `n`
from `mem[1]` into slot `0`. -/
@[expose] def compileNatInit {rOp rMap totalSlots : ℕ} (h0 : 0 < totalSlots) :
    Code .standard (totalRegs rOp rMap totalSlots) :=
  let sIn := slotReg (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) 0 h0
  ram[ rZero ← #0; rOne ← #1; rHp ← #2; sIn ← *rOne ]

/-- Structured Word-RAM code loading `n` from `Data.init [n]` into slot `0` and executing `e`. -/
@[expose] def compileNatCode (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (e : Expr O [.nat] .nat)
    (hu : UsesKeyOrd keyOrd e) :
    Code .standard (totalRegs rOp rMap (1 + e.regSlots)) :=
  let sIn := slotReg (rOp := rOp) (rMap := rMap) (totalSlots := 1 + e.regSlots) 0 (by omega)
  ram[ ⟪compileNatInit (rOp := rOp) (rMap := rMap) (totalSlots := 1 + e.regSlots) (by omega)⟫;
       ⟪compileExpr R M e hu (RegEnv.cons sIn RegEnv.nil) 1 (by omega)⟫ ]

/-- Flat `Cslib.WordRAM.Program .standard` compiled from `e : Expr O [.nat] .nat`. -/
@[expose] def compileNatProgram (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (e : Expr O [.nat] .nat)
    (hu : UsesKeyOrd keyOrd e) :
    Program .standard (totalRegs rOp rMap (1 + e.regSlots)) :=
  (compileNatCode R M e hu).program rRes

/-- `compileNatProgram` never reads the physical word width `w`. -/
theorem compileNatProgram_not_readsWidth (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (e : Expr O [.nat] .nat)
    (hu : UsesKeyOrd keyOrd e) :
    ¬(compileNatProgram R M e hu).ReadsWidth := by
  apply Code.not_readsWidth_program
  simp only [compileNatCode, compileNatInit, Code.ReadsWidth, Op.ReadsWidth, or_false, false_or]
  exact compileExpr_not_readsWidth R M e hu _ 1 _

/-- `compileNatProgram` is deterministic (`rand`-free). -/
theorem compileNatProgram_isRandFree (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (e : Expr O [.nat] .nat)
    (hu : UsesKeyOrd keyOrd e) :
    (compileNatProgram R M e hu).IsRandFree :=
  Code.isRandFree_program.2
    ⟨⟨trivial, trivial, trivial, trivial⟩, compileExpr_isRandFree R M e hu _ 1 _⟩

private theorem compileNatInit_exec {rOp rMap totalSlots w : ℕ} (h0 : 0 < totalSlots) (n : ℕ)
    (hin : InputFits w [n]) (hfit2 : Fits w 2) :
    let sIn := slotReg (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) 0 h0
    ∃ x₄, ExecWithin (B := .standard) w
        (compileNatInit (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) h0)
        (Data.init [n]) x₄ 4 ∧
      x₄.Bounded w ∧ x₄.regs rZero = 0 ∧ x₄.regs rOne = 1 ∧ x₄.regs rHp = 2 ∧
      x₄.regs sIn = n := by
  intro sIn
  set x₀ : Data (totalRegs rOp rMap totalSlots) := Data.init [n]
  set x₁ := x₀.set rZero 0
  set x₂ := x₁.set rOne 1
  set x₃ := x₂.set rHp 2
  set x₄ := x₃.set sIn (x₃.mem (x₃.regs rOne))
  have hx₃o : x₃.regs rOne = 1 := by
    simp only [x₃, x₂, Data.set_regs]
    rw [Function.update_of_ne (fin_ne_of_val_ne (by simp)), Function.update_self]
  have hx₃mem : x₃.mem (x₃.regs rOne) = n := by rw [hx₃o]; rfl
  have hfit1 : Fits w 1 := hfit2.of_le (by omega)
  have hbdd4 : x₄.Bounded w := by
    have hb0 : x₀.Bounded w := Data.Bounded.init hin
    have hbn : Fits w n := hin.2 n List.mem_cons_self
    exact (((hb0.set (fits_zero w)).set hfit1).set hfit2).set (hx₃mem ▸ hbn)
  refine ⟨x₄, (ExecWithin.const (fits_zero w)).seq
    ((ExecWithin.const hfit1).seq ((ExecWithin.const hfit2).seq ExecWithin.load)),
    hbdd4, ?_, ?_, ?_, by simp only [x₄, Data.set_regs, Function.update_self, hx₃mem]⟩
  · simp only [x₄, x₃, x₂, x₁, Data.set_regs]
    rw [Function.update_of_ne (lt_ten_ne_slot (by simp) 0 h0),
      Function.update_of_ne (fin_ne_of_val_ne (by simp)),
      Function.update_of_ne (fin_ne_of_val_ne (by simp)), Function.update_self]
  · simp only [x₄, Data.set_regs]
    rw [Function.update_of_ne (lt_ten_ne_slot (by simp) 0 h0), hx₃o]
  · simp only [x₄, x₃, Data.set_regs]
    rw [Function.update_of_ne (lt_ten_ne_slot (by simp) 0 h0), Function.update_self]

/-- **Compiled scalar `CostedIR` program certifies `WordRAM.Program.ComputesInTime`.** -/
theorem compileNatProgram_computesInTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.nat] .nat) (hu : UsesKeyOrd keyOrd e) :
    (compileNatProgram R M e hu).ComputesInTime
      (fun _ n => [n])
      (fun n _ => compileTimeFactor R M * e.costAt OI (.cons n .nil) + 5)
      (fun n w => e.widthAt OI (RAM.bitLength n) (.cons n .nil) ≤ w ∧
        Fits w (2 + compileSpaceFactor R M * e.costAt OI (.cons n .nil)))
      (fun n => e.eval OI (.cons n .nil)) := by
  refine (compileNatCode R M e hu).computesInTime_program rRes fun n w ⟨hW, hSp⟩ hin => ?_
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hcPos : 1 ≤ e.costAt OI (.cons n .nil) := e.costAt_pos (.cons n .nil)
  let sIn := slotReg (rOp := rOp) (rMap := rMap) (totalSlots := 1 + e.regSlots) 0 (by omega)
  obtain ⟨x₄, he4, hbdd4, hz4, ho4, hhp4, hsIn4⟩ :=
    compileNatInit_exec (rOp := rOp) (rMap := rMap) (totalSlots := 1 + e.regSlots) (by omega)
      n hin (hSp.of_le (by omega))
  have hbelow : (RegEnv.cons (B := B) (t := .nat) sIn RegEnv.nil).Below 1 :=
    RegEnv.Below.cons (env := RegEnv.nil (B := B)) (fun {_} v => nomatch v) (by omega)
  have hrep4 : EnvRep OI keyOrd (BRep w) (x₄.regs rHp) x₄.mem
      (RegEnv.cons (t := .nat) sIn RegEnv.nil) x₄.regs (.cons n .nil) :=
    EnvRep.cons (t := .nat) (env := RegEnv.nil) (ρ := .nil)
      ⟨hsIn4, hin.2 n List.mem_cons_self⟩ trivial (fun {_} v => nomatch v)
  obtain ⟨y, v', heE, -, -, -, hvEq, -, hrepY, -⟩ :=
    compileExpr_spec R M hO hord hresp hOpValid e hu (RegEnv.cons sIn RegEnv.nil) 1 (by omega)
      w (RAM.bitLength n) x₄ (.cons n .nil) hbelow hbdd4 (by omega) hz4 ho4
      ⟨trivial, trivial⟩ ⟨le_rfl, trivial⟩ hrep4 hW (by rw [hhp4]; exact hSp)
  dsimp only [SemEquiv] at hvEq
  subst hvEq
  exact ⟨y, (he4.seq heE).mono (by omega), hrepY.1⟩

/-- **Compiled scalar `CostedIR` program certifies `WordRAM.UniformComputableInTime`.** -/
theorem compileNatProgram_uniformComputableInTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.nat] .nat) (hu : UsesKeyOrd keyOrd e) :
    UniformComputableInTime .standard (fun n => e.eval OI (.cons n .nil))
      (fun _ n => [n])
      (fun n _ => compileTimeFactor R M * e.costAt OI (.cons n .nil) + 5)
      (fun n w => e.widthAt OI (RAM.bitLength n) (.cons n .nil) ≤ w ∧
        Fits w (2 + compileSpaceFactor R M * e.costAt OI (.cons n .nil))) := by
  refine ⟨_, compileNatProgram R M e hu,
    compileNatProgram_computesInTime R M hO hord hresp hOpValid e hu, fun n => ?_⟩
  let lower := e.widthAt OI (RAM.bitLength n) (.cons n .nil) +
    (2 + compileSpaceFactor R M * e.costAt OI (.cons n .nil))
  obtain ⟨w, hle, hfit⟩ := InputFits.exists_width [n] lower
  exact ⟨w, ⟨by omega, fits_of_le_width (by omega)⟩, hfit⟩

end ScalarProgram

/-! ## 4. Flat Word-RAM Programs for Word-List Inputs (`Expr O [.list .nat] t`) -/

section ListProgram

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {rOp rMap : ℕ}

/-- Structured Word-RAM code loading `Data.init xs` into a `ListRep` in slot `0` and executing
`e : Expr O [.list .nat] t`. -/
@[expose] def compileListCode (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) {t : Ty B} (e : Expr O [.list .nat] t)
    (hu : UsesKeyOrd keyOrd e) :
    Code .standard (totalRegs rOp rMap (1 + e.regSlots)) :=
  let sIn := slotReg (rOp := rOp) (rMap := rMap) (totalSlots := 1 + e.regSlots) 0 (by omega)
  ram[ ⟪loadInputListCode rHp sIn rTmp0 rTmp1 rTmp2 rTmp3 rZero rOne⟫;
       ⟪compileExpr R M e hu (RegEnv.cons sIn RegEnv.nil) 1 (by omega)⟫ ]

/-- Flat `Cslib.WordRAM.Program .standard` compiled from `e : Expr O [.list .nat] t`. -/
@[expose] def compileListProgram (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) {t : Ty B} (e : Expr O [.list .nat] t)
    (hu : UsesKeyOrd keyOrd e) :
    Program .standard (totalRegs rOp rMap (1 + e.regSlots)) :=
  (compileListCode R M e hu).program rRes

/-- `compileListProgram` never reads the physical word width `w`. -/
theorem compileListProgram_not_readsWidth (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) {t : Ty B} (e : Expr O [.list .nat] t)
    (hu : UsesKeyOrd keyOrd e) :
    ¬(compileListProgram R M e hu).ReadsWidth := by
  apply Code.not_readsWidth_program
  simp only [compileListCode, Code.ReadsWidth, loadInputListCode_not_readsWidth, false_or]
  exact compileExpr_not_readsWidth R M e hu _ 1 _

/-- `compileListProgram` is deterministic (`rand`-free). -/
theorem compileListProgram_isRandFree (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) {t : Ty B} (e : Expr O [.list .nat] t)
    (hu : UsesKeyOrd keyOrd e) :
    (compileListProgram R M e hu).IsRandFree :=
  Code.isRandFree_program.2
    ⟨loadInputListCode_isRandFree .., compileExpr_isRandFree R M e hu _ 1 _⟩

private theorem nodup_loadInput {rOp rMap totalSlots : ℕ} (h0 : 0 < totalSlots) :
    List.Nodup [rHp (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots),
      slotReg 0 h0, rTmp0, rTmp1, rTmp2, rTmp3, rZero, rOne] := by
  simp [List.nodup_cons, slotReg, Fin.ext_iff]
  omega

/-- Shared execution lemma for `compileListCode` at any output type `t`. -/
theorem compileListCode_execWithin (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    {t : Ty B} (e : Expr O [.list .nat] t) (hu : UsesKeyOrd keyOrd e)
    (xs : List ℕ) (w : ℕ)
    (hW : e.widthAt OI (listInputBitWidth xs) (.cons xs .nil) ≤ w)
    (hSp : Fits w (4 * xs.length + 1 + compileSpaceFactor R M * e.costAt OI (.cons xs .nil)))
    (hin : InputFits w xs) :
    ∃ y v',
      ExecWithin w (compileListCode R M e hu) (Data.init xs) y
        (19 * xs.length + 7 + compileTimeFactor R M * e.costAt OI (.cons xs .nil)) ∧
      SemEquiv OI keyOrd t v' (e.eval OI (.cons xs .nil)) ∧
      ValRep (BRep w) (y.regs rHp) y.mem t v' (y.regs rRes) := by
  let sIn := slotReg (rOp := rOp) (rMap := rMap) (totalSlots := 1 + e.regSlots) 0 (by omega)
  obtain ⟨x₁, heLoad, hx₁hp, hx₁z, hx₁o, hx₁rep⟩ :=
    loadInputListCode_execWithin (BRep := BRep w) rHp sIn rTmp0 rTmp1 rTmp2 rTmp3 rZero rOne
      (nodup_loadInput (by omega)) xs hin (hSp.of_le (by omega))
  have hbdd1 : x₁.Bounded w := heLoad.bounded (Data.Bounded.init hin)
  have hbelow : (RegEnv.cons (B := B) (t := .list .nat) sIn RegEnv.nil).Below 1 :=
    RegEnv.Below.cons (env := RegEnv.nil (B := B)) (fun {_} v => nomatch v) (by omega)
  have hrep1 : EnvRep OI keyOrd (BRep w) (x₁.regs rHp) x₁.mem
      (RegEnv.cons (t := .list .nat) sIn RegEnv.nil) x₁.regs (.cons xs .nil) :=
    EnvRep.cons (t := .list .nat) (env := RegEnv.nil) (ρ := .nil) hx₁rep
      (ValMapValid.of_mapFree (t := .list .nat) rfl xs (x₁.regs sIn)) (fun {_} v => nomatch v)
  obtain ⟨y, v', heE, -, -, -, hvEq, -, hrepY, -⟩ :=
    compileExpr_spec R M hO hord hresp hOpValid e hu (RegEnv.cons sIn RegEnv.nil) 1 (by omega)
      w (listInputBitWidth xs) x₁ (.cons xs .nil) hbelow hbdd1 (by omega) hx₁z hx₁o
      ⟨fun _ _ => trivial, trivial⟩ ⟨listInputBitWidth_fits xs, trivial⟩ hrep1 hW
      (by rw [hx₁hp]; exact hSp)
  exact ⟨y, v', heLoad.seq heE, hvEq, hrepY⟩

/-- **Compiled word-list `CostedIR` program certifies `WordRAM.Program.ComputesInTime`.** -/
theorem compileListProgram_computesInTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .nat) (hu : UsesKeyOrd keyOrd e) :
    (compileListProgram R M e hu).ComputesInTime
      (fun _ xs => xs)
      (fun xs _ => 19 * xs.length + 7 + compileTimeFactor R M * e.costAt OI (.cons xs .nil) + 1)
      (fun xs w => e.widthAt OI (listInputBitWidth xs) (.cons xs .nil) ≤ w ∧
        Fits w (4 * xs.length + 1 + compileSpaceFactor R M * e.costAt OI (.cons xs .nil)))
      (fun xs => e.eval OI (.cons xs .nil)) := by
  refine (compileListCode R M e hu).computesInTime_program rRes fun xs w ⟨hW, hSp⟩ hin => ?_
  obtain ⟨y, v', he, hvEq, hrepY⟩ :=
    compileListCode_execWithin R M hO hord hresp hOpValid e hu xs w hW hSp hin
  dsimp only [SemEquiv] at hvEq
  subst hvEq
  exact ⟨y, he, hrepY.1⟩

private theorem listInputAdmissible (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) {t : Ty B} (e : Expr O [.list .nat] t) :
    InputAdmissible (fun _ (xs : List ℕ) => xs)
      (fun xs w => e.widthAt OI (listInputBitWidth xs) (.cons xs .nil) ≤ w ∧
        Fits w (4 * xs.length + 1 + compileSpaceFactor R M * e.costAt OI (.cons xs .nil))) := by
  intro xs
  let lower := e.widthAt OI (listInputBitWidth xs) (.cons xs .nil) +
    (4 * xs.length + 1 + compileSpaceFactor R M * e.costAt OI (.cons xs .nil))
  obtain ⟨w, hle, hfit⟩ := InputFits.exists_width xs lower
  exact ⟨w, ⟨by omega, fits_of_le_width (by omega)⟩, hfit⟩

/-- **Compiled word-list `CostedIR` program certifies `WordRAM.UniformComputableInTime`.** -/
theorem compileListProgram_uniformComputableInTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .nat) (hu : UsesKeyOrd keyOrd e) :
    UniformComputableInTime .standard (fun xs => e.eval OI (.cons xs .nil))
      (fun _ xs => xs)
      (fun xs _ => 19 * xs.length + 7 + compileTimeFactor R M * e.costAt OI (.cons xs .nil) + 1)
      (fun xs w => e.widthAt OI (listInputBitWidth xs) (.cons xs .nil) ≤ w ∧
        Fits w (4 * xs.length + 1 + compileSpaceFactor R M * e.costAt OI (.cons xs .nil))) :=
  ⟨_, compileListProgram R M e hu,
    compileListProgram_computesInTime R M hO hord hresp hOpValid e hu,
    listInputAdmissible R M e⟩

/-- **Compiled boolean `CostedIR` program certifies `WordRAM.Program.DecidesInTime`.** -/
theorem compileListProgram_decidesInTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .bool) (hu : UsesKeyOrd keyOrd e) :
    (compileListProgram R M e hu).DecidesInTime
      (fun _ xs => xs)
      {xs | e.eval OI (.cons xs .nil) = true}
      (fun xs _ => 19 * xs.length + 7 + compileTimeFactor R M * e.costAt OI (.cons xs .nil) + 1)
      (fun xs w => e.widthAt OI (listInputBitWidth xs) (.cons xs .nil) ≤ w ∧
        Fits w (4 * xs.length + 1 + compileSpaceFactor R M * e.costAt OI (.cons xs .nil))) := by
  refine (compileListCode R M e hu).decidesInTime_program rRes fun xs w ⟨hW, hSp⟩ hin => ?_
  obtain ⟨y, b', he, hbEq, hrepY⟩ :=
    compileListCode_execWithin R M hO hord hresp hOpValid e hu xs w hW hSp hin
  dsimp only [SemEquiv] at hbEq
  subst hbEq
  refine ⟨y, he, ?_, ?_⟩
  · cases h : e.eval OI (.cons xs .nil) <;> simp [ValRep, h] at hrepY <;> omega
  · cases h : e.eval OI (.cons xs .nil) <;> simp [ValRep, h] at hrepY ⊢ <;> omega

/-- **Compiled boolean `CostedIR` program certifies `WordRAM.UniformDecidableInTime`.** -/
theorem compileListProgram_uniformDecidableInTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .bool) (hu : UsesKeyOrd keyOrd e) :
    UniformDecidableInTime .standard {xs | e.eval OI (.cons xs .nil) = true}
      (fun _ xs => xs)
      (fun xs _ => 19 * xs.length + 7 + compileTimeFactor R M * e.costAt OI (.cons xs .nil) + 1)
      (fun xs w => e.widthAt OI (listInputBitWidth xs) (.cons xs .nil) ≤ w ∧
        Fits w (4 * xs.length + 1 + compileSpaceFactor R M * e.costAt OI (.cons xs .nil))) :=
  ⟨_, compileListProgram R M e hu,
    compileListProgram_decidesInTime R M hO hord hresp hOpValid e hu,
    listInputAdmissible R M e⟩

/-! ## 5. Transdichotomous Logarithmic-Width Compilation on Bitstring Inputs -/

/-- Encode a bitstring `bs : List Bool` as `0`/`1` machine words. -/
@[expose] def bitsToWords (bs : List Bool) : List ℕ :=
  bs.map fun b => if b then 1 else 0

/-- Bit width of `bitsToWords bs` is `Nat.log 2 bs.length + 1`. -/
theorem listInputBitWidth_bitsToWords (bs : List Bool) :
    listInputBitWidth (bitsToWords bs) = Nat.log 2 bs.length + 1 := by
  have hfold : (bitsToWords bs).foldr (fun x m => max (RAM.bitLength x) m) 1 = 1 := by
    induction bs with
    | nil => rfl
    | cons b tl ih =>
      have hmap : bitsToWords (b :: tl) = (if b then 1 else 0) :: bitsToWords tl := rfl
      rw [hmap, List.foldr_cons, ih]
      cases b <;> decide
  have hlen : RAM.bitLength (bitsToWords bs).length = Nat.log 2 bs.length + 1 := by
    simp only [bitsToWords, List.length_map, RAM.bitLength]
  simp only [listInputBitWidth, hfold, hlen]
  omega

/-- **Transdichotomous logarithmic-width Word-RAM polynomial time from `CostedIR`.**
An expression `e : Expr O [.list .nat] .nat` whose specialized cost annotation is polynomially
bounded and whose width annotation is logarithmically bounded on bitstring inputs compiles to
`WordRAM.UniformComputableInPolyTime .standard` at word widths `w ≥ logWidth k bs.length`. -/
theorem compileBitListProgram_uniformComputableInPolyTime (R : UniformOpsRealization OI BRep rOp)
    (M : MapOpsRealization OI BRep keyOrd rMap) (hO : OI.SizeHonest)
    (hord : LawfulMapEqFamily OI keyOrd) (hresp : OpsMapCompatible OI keyOrd)
    (hOpValid : OpsMapValid OI keyOrd BRep)
    (e : Expr O [.list .nat] .nat) (hu : UsesKeyOrd keyOrd e)
    {C : ℕ → ℕ} (hCPoly : PolynomiallyBounded C)
    (hC : ∀ bs : List Bool, e.costAt OI (.cons (bitsToWords bs) .nil) ≤ C bs.length)
    (kW : ℕ)
    (hW : ∀ bs : List Bool,
      e.widthAt OI (listInputBitWidth (bitsToWords bs)) (.cons (bitsToWords bs) .nil) ≤
        kW * (Nat.log 2 bs.length + 1)) :
    UniformComputableInPolyTime .standard
      (fun bs : List Bool => e.eval OI (.cons (bitsToWords bs) .nil))
      (fun _ => bitsToWords) List.length := by
  obtain ⟨c, d, hcPoly⟩ := Cslib.polynomiallyBounded_iff_le.mp hCPoly
  let S := compileSpaceFactor R M
  let D := max 1 d
  let Mconst := 5 + S * c
  let k := max 1 (max kW (Mconst + D))
  have hT : PolynomiallyBounded (fun n => 19 * n + 7 + compileTimeFactor R M * C n + 1) := by
    have hlin : PolynomiallyBounded (fun n => 19 * n) :=
      (PolynomiallyBounded.const 19).mul PolynomiallyBounded.id
    have hcostP : PolynomiallyBounded (fun n => compileTimeFactor R M * C n) :=
      (PolynomiallyBounded.const (compileTimeFactor R M)).mul hCPoly
    exact ((hlin.add (.const 7)).add hcostP).add (.const 1)
  have hallow : ∀ (bs : List Bool) (w : ℕ), logWidth k bs.length ≤ w →
      e.widthAt OI (listInputBitWidth (bitsToWords bs)) (.cons (bitsToWords bs) .nil) ≤ w ∧
      Fits w (4 * (bitsToWords bs).length + 1 +
        S * e.costAt OI (.cons (bitsToWords bs) .nil)) := by
    intro bs w hw
    have hw' : k * (Nat.log 2 bs.length + 1) ≤ w := hw
    refine ⟨(hW bs).trans ((Nat.mul_le_mul_right _ (by omega : kW ≤ k)).trans hw'), ?_⟩
    have hlen : (bitsToWords bs).length = bs.length := List.length_map ..
    have hcost : e.costAt OI (.cons (bitsToWords bs) .nil) ≤ c * (bs.length + 1) ^ d :=
      (hC bs).trans (hcPoly bs.length)
    have hpow_d : (bs.length + 1) ^ d ≤ (bs.length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 d)
    have hpow_1 : bs.length + 1 ≤ (bs.length + 1) ^ D := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos bs.length) (le_max_left 1 d)
    have hSc : S * e.costAt OI (.cons (bitsToWords bs) .nil) ≤ S * c * (bs.length + 1) ^ D := by
      calc S * e.costAt OI (.cons (bitsToWords bs) .nil)
          ≤ S * (c * (bs.length + 1) ^ d) := Nat.mul_le_mul_left S hcost
        _ = S * c * (bs.length + 1) ^ d := (Nat.mul_assoc S c _).symm
        _ ≤ S * c * (bs.length + 1) ^ D := Nat.mul_le_mul_left (S * c) hpow_d
    have hlt1 : 4 * (bitsToWords bs).length + 1 + S * e.costAt OI (.cons (bitsToWords bs) .nil) ≤
        Mconst * (bs.length + 1) ^ D := by
      rw [hlen]
      have h1 : 1 ≤ (bs.length + 1) ^ D := Nat.one_le_pow D (bs.length + 1) (Nat.succ_pos _)
      dsimp only [Mconst]
      nlinarith
    have hN1 : bs.length + 1 ≤ 2 ^ (Nat.log 2 bs.length + 1) :=
      Nat.lt_pow_succ_log_self Nat.one_lt_two bs.length
    have hNpow : (bs.length + 1) ^ D ≤ 2 ^ (D * (Nat.log 2 bs.length + 1)) := by
      calc (bs.length + 1) ^ D
          ≤ (2 ^ (Nat.log 2 bs.length + 1)) ^ D := Nat.pow_le_pow_left hN1 D
        _ = 2 ^ ((Nat.log 2 bs.length + 1) * D) := (pow_mul 2 _ D).symm
        _ = 2 ^ (D * (Nat.log 2 bs.length + 1)) := by rw [Nat.mul_comm]
    have hlt2 : Mconst * (bs.length + 1) ^ D <
        2 ^ Mconst * 2 ^ (D * (Nat.log 2 bs.length + 1)) :=
      calc Mconst * (bs.length + 1) ^ D
          < 2 ^ Mconst * (bs.length + 1) ^ D :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (Nat.succ_pos _))
        _ ≤ 2 ^ Mconst * 2 ^ (D * (Nat.log 2 bs.length + 1)) :=
            Nat.mul_le_mul_left _ hNpow
    have hexp : Mconst + D * (Nat.log 2 bs.length + 1) ≤ w := by
      have hlog : 1 ≤ Nat.log 2 bs.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hMmul : Mconst ≤ Mconst * (Nat.log 2 bs.length + 1) :=
        Nat.le_mul_of_pos_right _ hlog
      have hkmul : (Mconst + D) * (Nat.log 2 bs.length + 1) ≤ w :=
        (Nat.mul_le_mul_right _ (by omega : Mconst + D ≤ k)).trans hw'
      rw [Nat.add_mul] at hkmul
      omega
    exact lt_of_le_of_lt hlt1 (lt_of_lt_of_le hlt2 (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hexp))
  have hadmit : InputAdmissible (fun _ => bitsToWords) (fun bs w => logWidth k bs.length ≤ w) := by
    intro bs
    refine ⟨logWidth k bs.length, le_rfl, ?_, ?_⟩
    · have h1 : (bitsToWords bs).length < 2 ^ (Nat.log 2 bs.length + 1) := by
        simpa [bitsToWords] using Nat.lt_pow_succ_log_self Nat.one_lt_two bs.length
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by
        change Nat.log 2 bs.length + 1 ≤ k * (Nat.log 2 bs.length + 1)
        exact Nat.le_mul_of_pos_left _ (by omega)))
    · intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      have h2 : (if b then 1 else 0) < 2 ^ 1 := by cases b <;> decide
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by
        change 1 ≤ k * (Nat.log 2 bs.length + 1)
        exact Nat.mul_pos (by omega) (Nat.succ_pos _)))
  refine UniformComputableInPolyTime.of_program (compileListProgram R M e hu) hT k (by omega)
    hadmit ?_
  refine (compileListProgram_computesInTime R M hO hord hresp hOpValid e hu).recode bitsToWords
    (fun _ _ => rfl) (fun _ => rfl) (fun bs _ => ?_) hallow
  have hc := hC bs
  have hm := Nat.mul_le_mul_left (compileTimeFactor R M) hc
  have hlen : (bitsToWords bs).length = bs.length := List.length_map ..
  rw [hlen]
  omega

end ListProgram

end Cslib.Computability.CostedIR
