/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Ops
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-!
# Checked clients for `CostedIR` Word-RAM list routines and non-loop compiler contracts

This file is a `module` client with ordinary imports: every check is an `example` (zero public
declarations). The examples exercise the public API of `WordRAM/Compile/{ListOps,Core,Ops}.lean`
directly without loops or whole-expression induction:

1. **Scalar composite with a `by realize` `Memory.Prog` op:**
   composes `compile_letE`, `compile_op`, `compile_pair`, `compile_fst`, `compile_snd`,
   `compile_mulK`, `compile_some`, `compile_caseOpt`, `compile_inl`, `compile_caseSum`,
   `compile_ite`, `compile_lt`, `compile_add`, `compile_nat`, and `compile_var` into a checked
   `CompileSpec` and executes it on a concrete initial `Data` state (`n = 2`, result `8`).
2. **`ListOps` routines (`loadInputListCode`, `revIntoCode`, `revTakeIntoCode`):**
   loads `[3, 7]` from `Data.init [3, 7]` and checks reversal (`[7, 3]`) and bounded reverse-take
   of `1` (`[3]`).
3. **Non-loop list constructors (`caseList`, `cons`, `len`):**
   composes `compile_caseList`, `compile_cons`, `compile_len`, `compile_add`, `compile_nat`, and
   `compile_var` into `CompileSpec` and executes it from `loadInputListCode` on `[3, 7]`
   (result `5`).
4. **Persistent map contracts (`mEmpty`, `mSet`, `mGet`):**
   composes `compile_mEmpty`, `compile_mSet`, and `compile_mGet` into a checked `CompileSpec`
   through `Compile/Ops.lean`'s public module boundary.
-/

set_option linter.privateModule false

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM
  Cslib.WordRAM.Realization

/-! ## Shared Test Fixtures -/

private abbrev S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }

private abbrev O₀ : OpSig Empty :=
  { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }

private abbrev OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }

private def BRep₀ (w : ℕ) : BaseRepr S₀ w :=
  { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
    unique := fun {b} => b.elim }

private def R₀ := UniformOpsRealization.empty (inferInstanceAs (IsEmpty Empty)) OI₀ BRep₀

private def M₀ := MapOpsRealization.empty OI₀ BRep₀

private theorem hord₀ : LawfulMapEqFamily OI₀ (fun _ => none) := fun _ _ h => absurd h (by simp)

private theorem hresp₀ : OpsMapCompatible OI₀ (fun _ => none) :=
  OpsMapCompatible.of_mapFree OI₀ (fun _ => none) fun o => o.elim

/-! ## 1. Scalar Composite with a `by realize` `Memory.Prog` Op -/

private abbrev O_inc : OpSig Empty :=
  { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 1 }

private abbrev OI_inc : OpsInterp S₀ O_inc := { eval := fun _ n => n + 1 }

private def eScalar : Expr O_inc [.nat] .nat :=
  .letE (.op () .v0)
    (.letE (.pair .v0 (.mulK 2 .v1))
      (.caseOpt (.some (.fst .v0)) (.nat 0)
        (.caseSum (.inl (.add .v0 (.snd .v1)))
          (.ite (.lt .v0 (.nat 10)) (.add .v0 (.nat 1)) .v0)
          .v0)))

private theorem incUniformOps : ∃ r, Nonempty (UniformOpsRealization OI_inc BRep₀ r) := by
  let prog : Unit → ℕ → Memory.Prog ℕ := fun _ d => do
    let p ← Memory.allocDirty 1
    Memory.write p (d + 1)
    Memory.read p
  let safe : Unit → ℕ → ℕ → Memory.State → Prop := fun _ w d s =>
    Fits w (d + 1) ∧ Fits w (s.frontier + 1)
  have hreal : ∀ o : O_inc.Op, Realizes .exact (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (safe o) (fun _ _ => 0) := fun _ => by
    realize
    · exact h.2.of_le (by omega)
    · exact h.1
  refine UniformOpsRealization.ofRealizesExact OI_inc BRep₀ prog safe (fun _ _ _ => 0) 4 1 hreal ?_
  intro w _ s ptr a W _ _ haFits hW ⟨hptr, _⟩ hSp
  subst hptr
  have hbit : RAM.bitLength (ptr + 1) ≤ W + 1 :=
    (RAM.bitLength_add_le_max ptr 1).trans (by
      have h1 : RAM.bitLength 1 = 1 := rfl
      have hle : RAM.bitLength ptr ≤ W := haFits
      have hge : 1 ≤ RAM.bitLength ptr := RAM.one_le_bitLength ptr
      omega)
  have hfitA1 : Fits w (ptr + 1) := fits_of_bitLength_le (hbit.trans hW)
  have hfitF1 : Fits w (s.frontier + 1) := hSp.of_le (by omega)
  simp only [prog, memoryCost, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
    StateTransitionSpec.totalCost, StateTransitionSpec.clientHistory,
    StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient, StateTransitionSpec.ofFn, StateTransitionSpec.ValidHistory,
    Memory.charge, Memory.step, Memory.valid, PFunctor.FreeM.lift, Bind.bind,
    PFunctor.FreeM.bind, Pure.pure, O_inc, Function.update_self]
  exact ⟨⟨hfitA1, hfitF1⟩, ⟨hfitF1, ⟨Nat.lt_succ_self _, hfitA1⟩, Nat.lt_succ_self _, trivial⟩,
    by omega, ⟨le_rfl, Nat.le_succ _, fun _ ha => Function.update_of_ne (by omega) _ _⟩,
    by omega, ⟨rfl, hfitA1⟩⟩

private theorem eScalar_spec {rOp : ℕ} (R : UniformOpsRealization OI_inc BRep₀ rOp)
    (hu : UsesKeyOrd (fun _ => none) eScalar) :
    let M := MapOpsRealization.empty OI_inc BRep₀
    let totalSlots := 1 + eScalar.regSlots
    let env : RegEnv (B := Empty) [.nat] (totalRegs rOp 7 totalSlots) :=
      RegEnv.cons (slotReg 0 (by omega)) RegEnv.nil
    CompileSpec R M eScalar hu env 1 le_rfl := by
  let M := MapOpsRealization.empty OI_inc BRep₀
  have hO : OI_inc.SizeHonest := fun _ a W ha =>
    (RAM.bitLength_add_le_max a 1).trans (by
      have h1 : RAM.bitLength 1 = 1 := rfl
      have hle : RAM.bitLength a ≤ W := ha
      have hge : 1 ≤ RAM.bitLength a := RAM.one_le_bitLength a
      change _ ≤ W + 1
      omega)
  have hord : LawfulMapEqFamily OI_inc (fun _ => none) := fun _ _ h => absurd h (by simp)
  have hresp : OpsMapCompatible OI_inc (fun _ => none) :=
    OpsMapCompatible.of_mapFree OI_inc (fun _ => none) fun _ => ⟨rfl, rfl⟩
  have hOpValid : OpsMapValid OI_inc (fun _ => none) BRep₀ :=
    OpsMapValid.of_mapFree OI_inc (fun _ => none) BRep₀ fun _ => rfl
  exact compile_letE R M hord hresp _ _ hu _ 1 le_rfl
    (compile_op R M hO hord hresp hOpValid () .v0 hu.left _ 1 _
      (compile_var R M .zero _ _ 1 _))
    (compile_letE R M hord hresp _ _ hu.right _ 2 _
      (compile_pair R M .v0 (.mulK 2 .v1) _ _ 2 _
        (compile_var R M .zero _ _ 2 _)
        (compile_mulK R M 2 .v1 _ _ 3 _ (compile_var R M (.succ .zero) _ _ 3 _)))
      (compile_caseOpt R M hord hresp _ _ _ _ _ 3 _
        (compile_some R M (.fst .v0) _ _ 3 _
          (compile_fst R M .v0 _ _ 3 _ (compile_var R M .zero _ _ 3 _)))
        (compile_nat R M 0 _ _ 3 _)
        (compile_caseSum R M hord hresp _ _ _ _ _ 4 _
          (compile_inl R M (.add .v0 (.snd .v1)) _ _ 4 _
            (compile_add R M .v0 (.snd .v1) _ _ 4 _
              (compile_var R M .zero _ _ 4 _)
              (compile_snd R M .v1 _ _ 5 _ (compile_var R M (.succ .zero) _ _ 5 _))))
          (compile_ite R M _ _ _ _ _ 5 _
            (compile_lt R M .v0 (.nat 10) _ _ 5 _
              (compile_var R M .zero _ _ 5 _)
              (compile_nat R M 10 _ _ 6 _))
            (compile_add R M .v0 (.nat 1) _ _ 5 _
              (compile_var R M .zero _ _ 5 _)
              (compile_nat R M 1 _ _ 6 _))
            (compile_var R M .zero _ _ 5 _))
          (compile_var R M .zero _ _ 5 _))))

/-- Executing `eScalar_spec` on a concrete initial `Data` state (`n = 2`) yields deterministic,
width-blind compiled code producing `8` in `rRes` with `CompilePost`. -/
example :
    ∃ (rOp : ℕ) (R : UniformOpsRealization OI_inc BRep₀ rOp)
      (hu : UsesKeyOrd (fun _ => none) eScalar),
      let M := MapOpsRealization.empty OI_inc BRep₀
      let totalSlots := 1 + eScalar.regSlots
      let env : RegEnv (B := Empty) [.nat] (totalRegs rOp 7 totalSlots) :=
        RegEnv.cons (slotReg 0 (by omega)) RegEnv.nil
      let h : 1 + eScalar.regSlots ≤ totalSlots := le_rfl
      ¬(compileExpr R M eScalar hu env 1 h).ReadsWidth ∧
        (compileExpr R M eScalar hu env 1 h).IsRandFree ∧
        ∃ (w : ℕ) (x y : Data (totalRegs rOp 7 totalSlots)),
          ExecWithin w (compileExpr R M eScalar hu env 1 h) x y
            (compileTimeFactor R M * eScalar.costAt OI_inc (.cons 2 .nil)) ∧
          CompilePost R M eScalar w (RAM.bitLength 2) x y (.cons 2 .nil) ∧
          y.regs rRes = 8 := by
  obtain ⟨rOp, ⟨R⟩⟩ := incUniformOps
  let M := MapOpsRealization.empty OI_inc BRep₀
  have hu : UsesKeyOrd (fun _ => none) eScalar :=
    ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩
  let totalSlots := 1 + eScalar.regSlots
  let env : RegEnv (B := Empty) [.nat] (totalRegs rOp 7 totalSlots) :=
    RegEnv.cons (slotReg 0 (by omega)) RegEnv.nil
  let w : ℕ :=
    max (eScalar.widthAt OI_inc (RAM.bitLength 2) (.cons 2 .nil))
      (1 + compileSpaceFactor R M * eScalar.costAt OI_inc (.cons 2 .nil) + 4)
  let x : Data (totalRegs rOp 7 totalSlots) :=
    (((Data.init []).set rHp 1).set rOne 1).set (slotReg 0 (by omega)) 2
  have h2 : Fits w 2 := fits_of_bitLength_le (by
    have hbl2 : RAM.bitLength 2 = 2 := rfl
    have h4 : 4 ≤ w := le_trans (by omega) (le_max_right ..)
    omega)
  have h1 : Fits w 1 := h2.of_le (by omega)
  have hbdd : x.Bounded w :=
    (((Data.Bounded.init (⟨fits_zero w, by simp⟩ : InputFits w [])).set h1).set h1).set h2
  have hneS : ∀ (i : Fin (totalRegs rOp 7 totalSlots)), i.val < 10 →
      i ≠ slotReg 0 (by omega) := fun _ hi => lt_ten_ne_slot hi 0 (by omega)
  have hxHp : x.regs rHp = 1 := by
    simp only [x, Data.set_regs, Function.update_of_ne (hneS rHp (by simp)),
      Function.update_of_ne (show (rHp : Fin _) ≠ rOne by simp [rHp, rOne, Fin.ext_iff]),
      Function.update_self]
  have hxZ : x.regs rZero = 0 := by
    simp only [x, Data.set_regs, Data.init, Function.update_of_ne (hneS rZero (by simp)),
      Function.update_of_ne (show (rZero : Fin _) ≠ rOne by simp [rZero, rOne, Fin.ext_iff]),
      Function.update_of_ne (show (rZero : Fin _) ≠ rHp by simp [rZero, rHp, Fin.ext_iff])]
  have hxO : x.regs rOne = 1 := by
    simp only [x, Data.set_regs, Function.update_of_ne (hneS rOne (by simp)),
      Function.update_self]
  have hrep : EnvRep OI_inc (fun _ => none) (BRep₀ w) (x.regs rHp) x.mem env x.regs
      (Env.cons (t := .nat) 2 .nil) :=
    EnvRep.cons (t := .nat) (a := 2) (env := RegEnv.nil (B := Empty)) (ρ := Env.nil)
      (by simp only [ValRep, x, Data.set_regs, Function.update_self]; exact ⟨trivial, h2⟩)
      trivial (fun {_} v => nomatch v)
  have hSp : Fits w
      (x.regs rHp + compileSpaceFactor R M * eScalar.costAt OI_inc (.cons 2 .nil)) := by
    rw [hxHp]
    exact lt_of_le_of_lt (le_trans (by omega) (le_max_right ..)) Nat.lt_two_pow_self
  obtain ⟨y, hy, hpost⟩ := eScalar_spec R hu w (RAM.bitLength 2) x (.cons 2 .nil)
    (RegEnv.Below.cons (env := RegEnv.nil (B := Empty)) (fun {_} v => nomatch v) (by omega)
      Nat.zero_lt_one)
    hbdd (by omega) hxZ hxO ⟨trivial, trivial⟩ ⟨le_rfl, trivial⟩ hrep (le_max_left ..) hSp
  rcases hpost with ⟨v', hpf, hsp, hwfv, heq, hfv, hrepY, hmv⟩
  have hv8 : v' = 8 := by
    have heval : eScalar.eval OI_inc (.cons 2 .nil) = 8 := rfl
    rw [heval] at heq
    exact heq
  exact ⟨rOp, R, hu,
    compileExpr_not_readsWidth R M eScalar hu env 1 le_rfl,
    compileExpr_isRandFree R M eScalar hu env 1 le_rfl,
    w, x, y, hy, ⟨v', hpf, hsp, hwfv, heq, hfv, hrepY, hmv⟩, by subst hv8; exact hrepY.1⟩

/-! ## 2. `ListOps` Subroutines (`loadInputListCode`, `revIntoCode`, `revTakeIntoCode`) -/

/-- Loading `[3, 7]` via `loadInputListCode`, reversing via `revIntoCode` gives `[7, 3]`, and
bounded reverse-take of `1` via `revTakeIntoCode` gives `[3]`. -/
example :
    (∃ yRev : Data (totalRegs 0 0 0),
      ExecWithin 16 (ram[ ⟪loadInputListCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne⟫;
        rTmp5 ← #0;
        ⟪revIntoCode rHp rTmp0 rTmp5 rTmp1 rTmp2 rTmp3 rZero rOne⟫ ])
        (Data.init [3, 7]) yRev (19 * 2 + 7 + (1 + (20 * 2 + 2))) ∧
      ValRep (BRep₀ 16) (yRev.regs rHp) yRev.mem (.list .nat) [7, 3] (yRev.regs rTmp5)) ∧
    (∃ yTake : Data (totalRegs 0 0 0),
      ExecWithin 16 (ram[ ⟪loadInputListCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne⟫;
        rTmp5 ← #0; rTmp4 ← #1;
        ⟪revTakeIntoCode rHp rTmp0 rTmp4 rTmp5 rTmp1 rTmp2 rTmp3 rZero rOne⟫ ])
        (Data.init [3, 7]) yTake (19 * 2 + 7 + (1 + (1 + (23 * 1 + 6)))) ∧
      ValRep (BRep₀ 16) (yTake.regs rHp) yTake.mem (.list .nat) [3] (yTake.regs rTmp5)) := by
  have hin : InputFits 16 [3, 7] := ⟨by decide, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide⟩
  obtain ⟨xL, heL, hxLhp, hxLz, hxLo, hxLrep⟩ :=
    loadInputListCode_execWithin (r := totalRegs 0 0 0) (BRep := BRep₀ 16)
      rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne (by decide) [3, 7] hin (by decide)
  let x1 : Data (totalRegs 0 0 0) := xL.set rTmp5 0
  have he1 : ExecWithin (B := .standard) 16 (ram[ rTmp5 ← #0 ]) xL x1 1 :=
    (Exec.const (fits_zero 16)).within
  have hx1hp : x1.regs rHp = 9 := by simpa [x1, Data.set_regs] using hxLhp
  have hx1z : x1.regs rZero = 0 := by simpa [x1, Data.set_regs] using hxLz
  have hx1o : x1.regs rOne = 1 := by simpa [x1, Data.set_regs] using hxLo
  have hx1src : x1.regs rTmp0 = xL.regs rTmp0 := by simp [x1, Data.set_regs]
  obtain ⟨yRev, heRev, -, -, -, -, hyRevRep, -⟩ :=
    revIntoCode_execWithin (BRep := BRep₀ 16) (P := fun _ _ _ _ => True)
      (fun _ _ _ => trivial) rHp rTmp0 rTmp5 rTmp1 rTmp2 rTmp3 rZero rOne (by decide) x1
      (by omega) hx1z hx1o (by simpa [x1, hx1hp, hx1src] using hxLrep)
      (by simpa [ValRep, x1, Data.set_regs] using ListRep.nil)
      (by simp [ListMapValid]) (by simp [ListMapValid]) (by rw [hx1hp]; decide) (by decide)
  let x2 : Data (totalRegs 0 0 0) := x1.set rTmp4 1
  have he2 : ExecWithin (B := .standard) 16 (ram[ rTmp4 ← #1 ]) x1 x2 1 :=
    (Exec.const (w := 16) (by decide)).within
  have hx2hp : x2.regs rHp = 9 := by simpa [x2, Data.set_regs] using hx1hp
  have hx2z : x2.regs rZero = 0 := by simpa [x2, Data.set_regs] using hx1z
  have hx2o : x2.regs rOne = 1 := by simpa [x2, Data.set_regs] using hx1o
  have hx2src : x2.regs rTmp0 = xL.regs rTmp0 := by simpa [x2, Data.set_regs] using hx1src
  obtain ⟨yTake, heTake, -, -, -, -, -, hyTakeRep, -⟩ :=
    revTakeIntoCode_execWithin (BRep := BRep₀ 16) (P := fun _ _ _ _ => True)
      (fun _ _ _ => trivial) (k := 1) rHp rTmp0 rTmp4 rTmp5 rTmp1 rTmp2 rTmp3 rZero rOne
      (by decide) x2 (by omega) hx2z hx2o (by simp [x2, Data.set_regs]) (by decide)
      (by simpa [x2, x1, hx2hp, hx2src] using hxLrep)
      (by simpa [ValRep, x2, x1, Data.set_regs] using ListRep.nil)
      (by simp [ListMapValid]) (by simp [ListMapValid]) (by rw [hx2hp]; decide) (by decide)
  exact ⟨⟨yRev, ExecWithin.seq heL (ExecWithin.seq he1 heRev), by simpa using hyRevRep⟩,
    ⟨yTake, ExecWithin.seq heL (ExecWithin.seq he1 (ExecWithin.seq he2 heTake)),
      by simpa using hyTakeRep⟩⟩

/-! ## 3. Non-Loop List Constructors (`caseList`, `cons`, `len`) -/

private def eListStep : Expr O₀ [.list .nat] .nat :=
  .caseList .v0 (.nat 0) (.add .v0 (.len (.cons .v0 .v1)))

/-- Composing `compile_caseList`, `compile_cons`, `compile_len`, `compile_add`, `compile_nat`, and
`compile_var` compiles `eListStep` and executes it on `[3, 7]` loaded via `loadInputListCode` to
produce `3 + 2 = 5` in `rRes`. -/
example :
    let totalSlots := 1 + eListStep.regSlots
    let r := totalRegs 4 7 totalSlots
    let env : RegEnv (B := Empty) [.list .nat] r :=
      RegEnv.cons (slotReg 0 (by omega)) RegEnv.nil
    let hu : UsesKeyOrd (fun _ => none) eListStep :=
      ⟨trivial, trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
    ∃ xLoaded yEval : Data r,
      ExecWithin 16
        (loadInputListCode rHp (slotReg 0 (by omega)) rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne)
        (Data.init [3, 7]) xLoaded (19 * 2 + 7) ∧
      ExecWithin 16 (compileExpr R₀ M₀ eListStep hu env 1 le_rfl) xLoaded yEval
        (compileTimeFactor R₀ M₀ * eListStep.costAt OI₀ (.cons [3, 7] .nil)) ∧
      yEval.regs rRes = 5 := by
  let totalSlots := 1 + eListStep.regSlots
  let r := totalRegs 4 7 totalSlots
  let s0 : Fin r := slotReg 0 (by omega)
  let env : RegEnv (B := Empty) [.list .nat] r := RegEnv.cons s0 RegEnv.nil
  let hu : UsesKeyOrd (fun _ => none) eListStep :=
    ⟨trivial, trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
  have hin : InputFits 16 [3, 7] := ⟨by decide, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide⟩
  obtain ⟨xLoaded, heLoaded, hxHp, hxZ, hxO, hxRep⟩ :=
    loadInputListCode_execWithin (BRep := BRep₀ 16)
      rHp s0 rTmp1 rTmp2 rTmp3 rTmp4 rZero rOne (by decide) [3, 7] hin (by decide)
  have hspec : CompileSpec R₀ M₀ eListStep hu env 1 le_rfl :=
    compile_caseList R₀ M₀ hord₀ hresp₀ .v0 (.nat 0) (.add .v0 (.len (.cons .v0 .v1))) hu env 1
      le_rfl (compile_var R₀ M₀ .zero _ env 1 _) (compile_nat R₀ M₀ 0 _ env 1 _)
      (compile_add R₀ M₀ .v0 (.len (.cons .v0 .v1)) _ _ 3 _
        (compile_var R₀ M₀ .zero _ _ 3 _)
        (compile_len R₀ M₀ (.cons .v0 .v1) _ _ 4 _
          (compile_cons R₀ M₀ .v0 .v1 _ _ 4 _
            (compile_var R₀ M₀ .zero _ _ 4 _)
            (compile_var R₀ M₀ (.succ .zero) _ _ 5 _))))
  have hfit : Env.Fits S₀ 4 (Env.cons (t := .list .nat) [3, 7] .nil) :=
    ⟨⟨by decide, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp only [Ty.Fits] <;> decide⟩, trivial⟩
  have hSp : Fits 16
      (xLoaded.regs rHp +
        compileSpaceFactor R₀ M₀ *
          eListStep.costAt OI₀ (Env.cons (t := .list .nat) [3, 7] .nil)) := by
    rw [hxHp]
    have hS : compileSpaceFactor R₀ M₀ = 6 := rfl
    rw [hS]
    simp only [eListStep, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, List.length_cons,
      List.length_nil]
    decide
  obtain ⟨yEval, heEval, v', -, -, -, heq, -, hrepY, -⟩ :=
    hspec 16 4 xLoaded (Env.cons (t := .list .nat) [3, 7] .nil)
      (RegEnv.Below.cons (env := RegEnv.nil (B := Empty)) (fun {_} v => nomatch v) (by omega)
        Nat.zero_lt_one)
      (heLoaded.bounded (Data.Bounded.init hin)) (by omega) hxZ hxO
      ⟨by intro _ _; trivial, trivial⟩ hfit
      (EnvRep.cons (t := .list .nat) (a := [3, 7]) (env := RegEnv.nil (B := Empty)) (ρ := Env.nil)
        hxRep (by simp [ValMapValid, ListMapValid]) (fun {_} v => nomatch v))
      (by decide) hSp
  have hv5 : v' = 5 := by
    have heval : eListStep.eval OI₀ (Env.cons (t := .list .nat) [3, 7] .nil) = 5 := rfl
    rw [heval] at heq
    exact heq
  exact ⟨xLoaded, yEval, heLoaded, heEval, by subst hv5; exact hrepY.1⟩

/-! ## 4. Persistent Map Contract Composition (`mEmpty`, `mSet`, `mGet`) -/

/-- The public `compile_mEmpty`, `compile_mSet`, and `compile_mGet` contracts compose through the
`Compile/Ops.lean` module boundary for any `MapOpsRealization` providing `.nat` key order. -/
example {keyOrd : (k : Ty Empty) → Option (MapKeyOrd O₀ k)} {rMap : ℕ}
    (M : MapOpsRealization OI₀ BRep₀ keyOrd rMap)
    (ord : MapKeyOrd O₀ .nat) (hko : keyOrd .nat = some ord)
    (hord : LawfulMapEqFamily OI₀ keyOrd) :
    let e : Expr O₀ [] (.opt .nat) :=
      .mGet ord.eqE ord.ltE (.mSet ord.eqE ord.ltE (.mEmpty (cap := 4)) (.nat 1) (.nat 42)) (.nat 1)
    ∃ (hu : UsesKeyOrd keyOrd e),
      CompileSpec R₀ M e hu RegEnv.nil 0 le_rfl := by
  have hresp : OpsMapCompatible OI₀ keyOrd :=
    OpsMapCompatible.of_mapFree OI₀ keyOrd fun o => o.elim
  let e : Expr O₀ [] (.opt .nat) :=
    .mGet ord.eqE ord.ltE (.mSet ord.eqE ord.ltE (.mEmpty (cap := 4)) (.nat 1) (.nat 42)) (.nat 1)
  have hu : UsesKeyOrd keyOrd e :=
    ⟨⟨ord, hko, rfl, rfl⟩, rfl, rfl,
      ⟨⟨ord, hko, rfl, rfl⟩, rfl, rfl, ⟨by simp [hko], rfl, rfl⟩, trivial, trivial⟩, trivial⟩
  refine ⟨hu, compile_mGet R₀ M hord hresp ord.eqE ord.ltE _ (.nat 1) hu RegEnv.nil 0 le_rfl ?_ ?_⟩
  · exact compile_mSet R₀ M hord hresp ord.eqE ord.ltE .mEmpty (.nat 1) (.nat 42)
      hu.right.right.right.left RegEnv.nil 0 _
      (compile_mEmpty R₀ M _ RegEnv.nil 0 _)
      (compile_nat R₀ M 1 _ RegEnv.nil 1 _)
      (compile_nat R₀ M 42 _ RegEnv.nil 2 _)
  · exact compile_nat R₀ M 1 _ RegEnv.nil 1 _
