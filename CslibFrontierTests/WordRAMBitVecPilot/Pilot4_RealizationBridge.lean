/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontierTests.WordRAMBitVecPilot.Core
import CslibFrontier.DataStructure.Memory.Spec
import Mathlib.Tactic.FinCases

/-!
# Pilot 4: `Realization` / `Memory.Prog` Bridge under Syntactic `BitVec w`

Tests whether the `Realization` layer (`334` files in `cslib-frontier`, `232` using `realize`) can
switch its machine backend to syntactic `Data w r` (`BitVec w`) while keeping
`Cslib.DataStructure.Memory.State` and `Memory.Prog` **100% unchanged**.

## What this pilot proves

* `wellFormed_memoryState`: `Memory.WellFormed w (memoryState frontier x)` holds **unconditionally**
  for every `x : Data w r` (no `x.Bounded w` hypothesis!).
* `memoryState_setMem`: writing a `BitVec w` at address `a < 2 ^ w` matches `Memory.step (.write)`
  on `memoryState` with no extra boundedness assumptions.
* `Realizes.Spec`: drops `x.Bounded w` AND drops `∀ i, Fits w (input d i)` (which now follows
  automatically from `fun i => (x.regs (src i)).toNat = input d`).
* `Realizes.read` and `Realizes.write`: certified directly against `Memory.spec w` without touching
  `Memory.Prog` or any of the 334 downstream `Memory.Prog` clients.
* `inputPrefix_exec`: drops `y.Bounded w` and `InputFits w words` — only `words.length + 1 < 2 ^ w`
  is needed.
-/

namespace CslibFrontierTests.WordRAMBitVecPilot.Pilot4_RealizationBridge

open Cslib.DataStructure

/-- Bridge `Data w r` (`BitVec w`) to the unchanged width-independent `Memory.State` (`ℕ`). -/
def memoryState {w r : ℕ} (frontier : Fin r) (x : Data w r) : Memory.State where
  mem a := if a < 2 ^ w then (x.mem (BitVec.ofNat w a)).toNat else 0
  frontier := (x.regs frontier).toNat

/-- **Headline simplification:** `Memory.WellFormed w (memoryState frontier x)` holds
unconditionally — `x.Bounded w` is completely eliminated! -/
theorem wellFormed_memoryState {w r : ℕ} (frontier : Fin r) (x : Data w r) :
    Memory.WellFormed w (memoryState frontier x) := by
  refine ⟨(x.regs frontier).isLt, fun a => ?_⟩
  simp only [memoryState]
  split
  · exact (x.mem _).isLt
  · exact Nat.two_pow_pos w

theorem memoryState_setReg_of_ne {w r : ℕ} {frontier i : Fin r} (h : i ≠ frontier)
    (x : Data w r) (v : BitVec w) :
    memoryState frontier (x.setReg i v) = memoryState frontier x := by
  ext a
  · rfl
  · simp [memoryState, h.symm]

theorem memoryState_setMem {w r : ℕ} (frontier : Fin r) (x : Data w r)
    (addr val : BitVec w) :
    memoryState frontier (x.setMem addr val) =
      ⟨Function.update (memoryState frontier x).mem addr.toNat val.toNat,
        (memoryState frontier x).frontier⟩ := by
  ext a
  · simp only [memoryState, Data.setMem_mem, Function.update_apply]
    by_cases ha : a = addr.toNat
    · subst ha
      have hlt : addr.toNat < 2 ^ w := addr.isLt
      simp only [hlt, ↓reduceIte]
      have heq : BitVec.ofNat w addr.toNat = addr := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [heq]; simp
    · simp only [ha, ↓reduceIte]
      split
      · next hlt =>
        have hne : BitVec.ofNat w a ≠ addr := fun h =>
          ha (by
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
            exact this)
        simp [hne]
      · rfl
  · rfl

theorem memoryState_init {w r : ℕ} (frontier : Fin r) (words : List (BitVec w))
    (hlen : words.length + 1 < 2 ^ w) :
    memoryState frontier ((Data.init (r := r) words (by omega)).setReg frontier
      (BitVec.ofNat w (words.length + 1))) =
      Memory.State.init (words.map BitVec.toNat) := by
  ext a
  · simp only [memoryState, Data.setReg_mem, Memory.State.init]
    by_cases ha : a < 2 ^ w
    · simp only [ha, ↓reduceIte]
      cases a with
      | zero =>
        have hz : BitVec.ofNat w 0 = 0 := rfl
        rw [hz, Data.init_mem_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp
      | succ k =>
        have hne : BitVec.ofNat w (k + 1) ≠ 0 := by
          intro h0
          have h := congrArg BitVec.toNat h0
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h
          have hz : (0 : BitVec w).toNat = 0 := rfl
          omega
        rw [Data.init_mem_of_ne_zero _ _ hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
        simp only [Nat.add_sub_cancel]
        cases h : words[k]? with
        | none => simp [h]
        | some v => simp [h]
    · simp only [ha, ↓reduceIte]
      cases a with
      | zero => exact absurd (Nat.two_pow_pos w) ha
      | succ k =>
        simp [List.getElem?_eq_none (show words.length ≤ k by omega)]
  · simp only [memoryState, Data.setReg_regs_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
      Memory.State.init, List.length_map]

/-- Uniform realization contract over syntactic `Data w r`: notice BOTH `x.Bounded w` AND
`∀ i, Fits w (input d i)` disappear from the entry contract! -/
def RealizesSpec {k l : ℕ} {δ α : Type} (S : Semantics standardSignature)
    (p : δ → Memory.Prog α)
    (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    (safe : ℕ → δ → Memory.State → Prop) (work : δ → Memory.State → ℕ) (n C : ℕ)
    (emit : ∀ {r : ℕ}, (frontier : Fin r) → (Fin k → Fin r) →
      (Fin (l + n + 1) → Fin r) → Code standardSignature r) : Prop :=
  ∀ {r : ℕ} (frontier : Fin r) (src : Fin k → Fin r) (tmp : Fin (l + n + 1) → Fin r),
    Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
    (∀ j, tmp j ≠ frontier) → (∀ i, src i ≠ frontier) →
    ∀ (w : ℕ) (d : δ) (x : Data w r),
      (fun i => (x.regs (src i)).toNat) = input d →
      safe w d (memoryState frontier x) →
      (Memory.spec w).ValidHistory (memoryState frontier x)
        ((Memory.spec w).clientHistory (memoryState frontier x) (p d)) →
      ∃ y, ExecWithin S w (emit frontier src tmp) x y
          (C * (1 + work d (memoryState frontier x))) ∧
        memoryState frontier y = (Memory.spec w).clientState (memoryState frontier x) (p d) ∧
        (∀ i : Fin l, (y.regs (tmp (Fin.castAdd (n + 1) i))).toNat =
          output ((Memory.spec w).clientResult (memoryState frontier x) (p d)) i) ∧
        ∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i

/-- `Realizes.read` directly against the unchanged `Memory.read`, with zero `x.Bounded w`! -/
theorem realizes_read :
    RealizesSpec (k := 1) (l := 1) .exact (fun a : ℕ => Memory.read a)
      ⟨fun a _ => a, fun _ _ h => congrFun h 0⟩
      ⟨fun a _ => a, fun _ _ h => congrFun h 0⟩
      (fun _ _ _ => True) (fun _ _ => 0) 0 1
      (fun _ src tmp => .op (.load (tmp 0) (src 0))) := by
  intro r frontier src tmp _ _ hf _ w a x hin _ _
  have hsrc : (x.regs (src 0)).toNat = a := congrFun hin 0
  have ha : a < 2 ^ w := hsrc ▸ (x.regs (src 0)).isLt
  have hreg : BitVec.ofNat w a = x.regs (src 0) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hsrc]
  refine ⟨x.setReg (tmp 0) (x.mem (x.regs (src 0))), (Exec.op rfl).within,
    memoryState_setReg_of_ne (hf 0) _ _, fun i => ?_, fun j _ htmp => ?_⟩
  · fin_cases i
    simp [StateTransitionSpec.clientResult, Memory.spec, Memory.read, memoryState, ha, hreg]
    rfl
  · exact Data.setReg_regs_of_ne (htmp 0).symm

/-- `Realizes.write` directly against the unchanged `Memory.write`, with zero `x.Bounded w`! -/
theorem realizes_write :
    RealizesSpec (k := 2) (l := 0) .exact (fun av : ℕ × ℕ => Memory.write av.1 av.2)
      ⟨fun av i => if i.val = 0 then av.1 else av.2,
        fun ⟨a₁, v₁⟩ ⟨a₂, v₂⟩ h =>
          Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)⟩
      ⟨fun _ => Fin.elim0, fun _ _ _ => rfl⟩
      (fun _ _ _ => True) (fun _ _ => 0) 0 1
      (fun _ src _ => .op (.store (src 0) (src 1))) := by
  intro r frontier src tmp _ _ _ _ w ⟨a, v⟩ x hin _ _
  have ha : (x.regs (src 0)).toNat = a := congrFun hin 0
  have hv : (x.regs (src 1)).toNat = v := congrFun hin 1
  refine ⟨x.setMem (x.regs (src 0)) (x.regs (src 1)), (Exec.op rfl).within, ?_,
    fun i => i.elim0, fun _ _ _ => rfl⟩
  rw [memoryState_setMem, ha, hv]
  rfl

/-- Native input-loading prefix (port of `Realization/Program.lean` `inputPrefix_exec`):
drops `y.Bounded w` and `InputFits w words`! -/
def inputLoads {r : ℕ} (ptr : Fin r) :
    {k : ℕ} → (Fin k → Fin r) → ℕ → Code standardSignature r
  | 0, _, _ => .op (.copy ptr ptr)
  | _ + 1, src, offset =>
    .seq (.op (.const ptr (offset + 1)))
      (.seq (.op (.load (src 0) ptr)) (inputLoads ptr (fun i => src i.succ) (offset + 1)))

private theorem inputLoads_exec {r k w : ℕ} (ptr : Fin r) (src : Fin k → Fin r)
    (offset : ℕ) (x : Data w r) (hi : Function.Injective src)
    (hd : ∀ i, src i ≠ ptr) (hfit : ∀ i : Fin k, offset + i.val + 1 < 2 ^ w) :
    ∃ y, ExecWithin .exact w (inputLoads ptr src offset) x y (2 * k + 1) ∧
      y.mem = x.mem ∧
      (∀ i, y.regs (src i) = x.mem (BitVec.ofNat w (offset + i.val + 1))) ∧
      ∀ j, j ≠ ptr → (∀ i, src i ≠ j) → y.regs j = x.regs j := by
  induction k generalizing offset x with
  | zero =>
    exact ⟨x, by simpa [inputLoads] using (Exec.op (S := .exact) (w := w) (o := .copy ptr ptr)
      (x := x) (y := x) (by simp [Op.eval])).within, rfl, fun i => i.elim0, fun _ _ _ => rfl⟩
  | succ k ih =>
    let x₁ := x.setReg ptr (BitVec.ofNat w (offset + 1))
    let x₂ := x₁.setReg (src 0) (x.mem (BitVec.ofNat w (offset + 1)))
    have e₁ : ExecWithin .exact w (.op (.const ptr (offset + 1))) x x₁ 1 :=
      (Exec.op (by simp [Op.eval, show offset + 1 < 2 ^ w by simpa using hfit 0, x₁])).within
    have e₂ : ExecWithin .exact w (.op (.load (src 0) ptr)) x₁ x₂ 1 :=
      (Exec.op (by simp [Op.eval, x₂, x₁])).within
    obtain ⟨y, ey, hm, ho, hf⟩ := ih (fun i => src i.succ) (offset + 1) x₂
      (hi.comp (Fin.succ_injective _)) (fun i => hd i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfit i.succ)
    refine ⟨y, (e₁.seq (e₂.seq ey)).mono (by omega), hm, ?_, fun j hj hs => ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hf (src 0) (hd 0) fun j h => Fin.succ_ne_zero j (hi h)]
        simp [x₂]
      · simpa [x₂, x₁, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ho j
    · rw [hf j hj fun i => hs i.succ]
      simp [x₂, x₁, (hs 0).symm, hj]

def inputPrefix {r k : ℕ} (frontier ptr : Fin r) (src : Fin k → Fin r) :
    Code standardSignature r :=
  .seq (.op (.const ptr 0))
    (.seq (.op (.load frontier ptr))
      (.seq (.op (.const ptr 1))
        (.seq (.op (.bin .add frontier frontier ptr)) (inputLoads ptr src 0))))

/-- Compare with `Realization/Program.lean` `inputPrefix_exec`:
no `hin : InputFits w words` premise and no `y.Bounded w` postcondition! -/
theorem inputPrefix_exec {r k w : ℕ} (frontier ptr : Fin r) (src : Fin k → Fin r)
    (words : List (BitVec w)) (hi : Function.Injective src) (hp : ptr ≠ frontier)
    (hd : ∀ i, src i ≠ ptr) (hf : ∀ i, src i ≠ frontier)
    (hk : k ≤ words.length) (hw : words.length + 1 < 2 ^ w) :
    ∃ y, ExecWithin .exact w (inputPrefix frontier ptr src)
        (Data.init words (by omega)) y (2 * k + 5) ∧
      memoryState frontier y = Memory.State.init (words.map BitVec.toNat) ∧
      (∀ i, y.regs (src i) = words[i.val]?.getD 0) ∧
      ∀ j, j ≠ frontier → j ≠ ptr → (∀ i, src i ≠ j) → y.regs j = 0 := by
  let x : Data w r := Data.init words (by omega)
  let x₁ := x.setReg ptr 0
  let x₂ := x₁.setReg frontier (BitVec.ofNat w words.length)
  let x₃ := x₂.setReg ptr 1
  let x₄ := x₃.setReg frontier (BitVec.ofNat w (words.length + 1))
  have e₁ : ExecWithin .exact w (.op (.const ptr 0)) x x₁ 1 :=
    (Exec.op (by simp [Op.eval, Nat.two_pow_pos w, x₁])).within
  have e₂ : ExecWithin .exact w (.op (.load frontier ptr)) x₁ x₂ 1 :=
    (Exec.op (by
      simp only [Op.eval, x₂, x₁, x, Data.setReg_regs_self, Data.setReg_mem,
        Data.init_mem_zero])).within
  have e₃ : ExecWithin .exact w (.op (.const ptr 1)) x₂ x₃ 1 :=
    (Exec.op (by simp [Op.eval, show 1 < 2 ^ w by omega, x₃])).within
  have h1_toNat : (1 : BitVec w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd_ov : (BitVec.ofNat w words.length).toNat + (1 : BitVec w).toNat < 2 ^ w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h1_toNat]; exact hw
  have hadd_eq : BitVec.ofNat w words.length + (1 : BitVec w) =
      BitVec.ofNat w (words.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    have hlen_lt : words.length < 2 ^ w := by omega
    rw [BitVec.toNat_add, h1_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlen_lt, Nat.mod_eq_of_lt hw]
  have e₄ : ExecWithin .exact w (.op (.bin .add frontier frontier ptr)) x₃ x₄ 1 :=
    (Exec.op (by
      simp only [Op.eval, Semantics.exact, BinOp.evalExact, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, x₄, x₃, x₂, Data.setReg_regs_self,
        Data.setReg_regs_of_ne hp.symm, hadd_ov, ↓reduceIte, hadd_eq])).within
  obtain ⟨y, ey, hm, ho, hframe⟩ := inputLoads_exec ptr src 0 x₄ hi hd fun i => by omega
  have he : ExecWithin .exact w (inputPrefix frontier ptr src) x y (2 * k + 5) :=
    (e₁.seq (e₂.seq (e₃.seq (e₄.seq ey)))).mono (by omega)
  refine ⟨y, he, ?_, fun i => ?_, fun j hj hptr hs => ?_⟩
  · have hm' : y.mem = x.mem := hm
    have hfr' : y.regs frontier = BitVec.ofNat w (words.length + 1) := by
      rw [hframe frontier hp.symm hf]; simp [x₄]
    have hst : memoryState frontier y =
        memoryState frontier (x.setReg frontier (BitVec.ofNat w (words.length + 1))) := by
      ext a
      · simp [memoryState, hm']
      · simp [memoryState, hfr']
    rw [hst]
    exact memoryState_init frontier words hw
  · rw [ho i]
    simpa [x₄, x₃, x₂, x₁, x] using
      Data.init_mem_ofNat_succ words (by omega) (a := i.val) (by omega)
  · rw [hframe j hptr hs]
    simp [x₄, x₃, x₂, x₁, x, hj, hptr]

end CslibFrontierTests.WordRAMBitVecPilot.Pilot4_RealizationBridge
