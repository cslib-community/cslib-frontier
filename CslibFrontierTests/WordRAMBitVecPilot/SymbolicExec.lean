/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontierTests.WordRAMBitVecPilot.Core

/-!
# Pilot: Weakest Preconditions and Symbolic Execution for `BitVec w` Word RAMs

Tests the automation impact of syntactic `BitVec w` word bounds on `WP` / `WP.Exact` and symbolic
execution (`bv_wram_exec`, `bv_wram_simp`).

## Structural comparison with `CslibFrontier/Computability/WordRAM/SymbolicExec.lean` + `Fits.lean`

* **Eliminated side conditions:** `and`, `or`, `xor`, `shiftRight` (under both `exact` and
  `totalNat`), and `sub`/`div`/`mod` (under `totalNat`) generate **zero** overflow side conditions.
  Under `exact`, `sub`/`div`/`mod` generate only their domain check (`b ≤ a`, `b ≠ 0`) and **no**
  `Fits w` check. Only `const`, `add`, `mul`, and `shiftLeft` generate overflow obligations.
* **Eliminated tactics/rules:** `WP.bounded`, `WP.Exact.bounded`, `wram_bounded`, `fitsOfBounded?`,
  and the entire dominance-fact machinery in `Fits.lean` for `/`, `%`, `&&&`, `|||`, `^^^`, `>>>`,
  and `Data.Bounded` register/memory reads are unnecessary.
* **New consideration (measured in Pilots 1–4):** `reduceMem` compares `BitVec w` addresses (not
  `ℕ`), so address disequality requires no-wrap bounds when addresses are formed from `ℕ` offsets,
  and `toNat` / `ofNat` normalization appears at the boundary with `ℕ`-level specifications.
-/

namespace CslibFrontierTests.WordRAMBitVecPilot

open Lean Meta Elab Tactic

/-! ## `WP` and `WP.Exact` -/

/-- Weakest precondition for `ExecWithin S w c x y T`. -/
def WP {σ : Signature} {r : ℕ} (S : Semantics σ) (w : ℕ) (c : Code σ r) (x : Data w r)
    (Q : Data w r → ℕ → Prop) : Prop :=
  ∃ y T, ExecWithin S w c x y T ∧ Q y T

/-- Exact-count weakest precondition for `Exec S w c x y T`. -/
def WP.Exact {σ : Signature} {r : ℕ} (S : Semantics σ) (w : ℕ) (c : Code σ r) (x : Data w r)
    (Q : Data w r → ℕ → Prop) : Prop :=
  ∃ y T, Exec S w c x y T ∧ Q y T

namespace WP

variable {σ : Signature} {r w : ℕ} {S : Semantics σ} {c c₁ c₂ pos neg body : Code σ r}
  {cond : Cond r} {x y : Data w r} {T : ℕ} {Q Q' : Data w r → ℕ → Prop}

theorem of_execWithin (h : ExecWithin S w c x y T) (hQ : Q y T) : WP S w c x Q := ⟨y, T, h, hQ⟩

theorem exists_execWithin {P : Data w r → Prop} (h : WP S w c x fun y t => t ≤ T ∧ P y) :
    ∃ y, ExecWithin S w c x y T ∧ P y :=
  let ⟨y, _, he, ht, hy⟩ := h; ⟨y, he.mono ht, hy⟩

theorem execWithin (h : WP S w c x fun y' t => t ≤ T ∧ y' = y) : ExecWithin S w c x y T :=
  let ⟨_, _, he, ht, hy⟩ := h; hy ▸ he.mono ht

theorem seq (h : WP S w c₁ x fun y T₁ => WP S w c₂ y fun z T₂ => Q z (T₂ + T₁)) :
    WP S w (.seq c₁ c₂) x Q :=
  let ⟨_, T₁, he₁, _, T₂, he₂, hz⟩ := h
  ⟨_, T₁ + T₂, he₁.seq he₂, Nat.add_comm T₁ T₂ ▸ hz⟩

theorem branch (hpos : cond.Holds x → WP S w pos x fun y T => Q y (T + 1))
    (hneg : ¬cond.Holds x → WP S w neg x fun y T => Q y (T + 2)) :
    WP S w (.branch cond pos neg) x Q := by
  by_cases hc : cond.Holds x
  · obtain ⟨y, T, he, hy⟩ := hpos hc; exact ⟨y, T + 1, he.branch_pos hc, hy⟩
  · obtain ⟨y, T, he, hy⟩ := hneg hc; exact ⟨y, T + 2, he.branch_neg hc, hy⟩

theorem branch_lt {i j : Fin r} {a b : BitVec w} (hi : x.regs i = a) (hj : x.regs j = b)
    (hpos : a < b → WP S w pos x fun y T => Q y (T + 1))
    (hneg : ¬a < b → WP S w neg x fun y T => Q y (T + 2)) :
    WP S w (.branch (.lt i j) pos neg) x Q :=
  branch (fun hc => hpos (hi ▸ hj ▸ hc)) (fun hc => hneg (hi ▸ hj ▸ hc))

theorem branch_eq {i j : Fin r} {a b : BitVec w} (hi : x.regs i = a) (hj : x.regs j = b)
    (hpos : a = b → WP S w pos x fun y T => Q y (T + 1))
    (hneg : ¬a = b → WP S w neg x fun y T => Q y (T + 2)) :
    WP S w (.branch (.eq i j) pos neg) x Q :=
  branch (fun hc => hpos (hi ▸ hj ▸ hc)) (fun hc => hneg (hi ▸ hj ▸ hc))

section Ops

variable {d s a i j : Fin r} {u v b' : BitVec w}

theorem const {k : ℕ} (hv : k < 2 ^ w) (h : Q (x.setReg d (BitVec.ofNat w k)) 1) :
    WP S w (.op (.const d k)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, hv])).within h

theorem copy (hs : x.regs s = v) (h : Q (x.setReg d v) 1) :
    WP S w (.op (.copy d s)) x Q :=
  of_execWithin (Exec.op rfl).within (hs ▸ h)

theorem load (ha : x.regs a = u) (hv : x.mem u = v) (h : Q (x.setReg d v) 1) :
    WP S w (.op (.load d a)) x Q :=
  of_execWithin (Exec.op rfl).within (ha ▸ hv ▸ h)

theorem store (ha : x.regs a = u) (hs : x.regs s = v) (h : Q (x.setMem u v) 1) :
    WP S w (.op (.store a s)) x Q :=
  of_execWithin (Exec.op rfl).within (ha ▸ hs ▸ h)

theorem widthExact (h : Q (x.setReg d (BitVec.ofNat w w)) 1) :
    WP .exact w (.op (.width d)) x Q :=
  of_execWithin (Exec.op rfl).within h

theorem widthTotal (h : Q (x.setReg d (BitVec.ofNat w w)) 1) :
    WP .totalNat w (.op (.width d)) x Q :=
  of_execWithin (Exec.op rfl).within h

-- Overflow-checked binary ops (shared shape for `exact` and `totalNat`).
theorem addExact (hi : x.regs i = u) (hj : x.regs j = b') (hov : u.toNat + b'.toNat < 2 ^ w)
    (hv : u + b' = v) (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .add d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj, hov])).within
    (hv ▸ h)

theorem addTotal (hi : x.regs i = u) (hj : x.regs j = b') (hov : u.toNat + b'.toNat < 2 ^ w)
    (hv : u + b' = v) (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .add d i j)) x Q :=
  of_execWithin
    (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj, hov])).within
    (hv ▸ h)

theorem mulExact (hi : x.regs i = u) (hj : x.regs j = b') (hov : u.toNat * b'.toNat < 2 ^ w)
    (hv : u * b' = v) (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .mul d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj, hov])).within
    (hv ▸ h)

theorem mulTotal (hi : x.regs i = u) (hj : x.regs j = b') (hov : u.toNat * b'.toNat < 2 ^ w)
    (hv : u * b' = v) (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .mul d i j)) x Q :=
  of_execWithin
    (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj, hov])).within
    (hv ▸ h)

-- Domain-checked only (ZERO overflow check!) under `exact`:
theorem subExact (hi : x.regs i = u) (hj : x.regs j = b') (hle : b' ≤ u) (hv : u - b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .sub d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj, hle])).within
    (hv ▸ h)

theorem divExact (hi : x.regs i = u) (hj : x.regs j = b') (hb : b' ≠ 0) (hv : u / b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .div d i j)) x Q :=
  of_execWithin (Exec.op (by
    simp only [Op.eval, Semantics.exact, BinOp.evalExact, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hi, hj, hb, ↓reduceIte])).within
    (hv ▸ h)

theorem modExact (hi : x.regs i = u) (hj : x.regs j = b') (hb : b' ≠ 0) (hv : u % b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .mod d i j)) x Q :=
  of_execWithin (Exec.op (by
    simp only [Op.eval, Semantics.exact, BinOp.evalExact, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hi, hj, hb, ↓reduceIte])).within
    (hv ▸ h)

-- Completely total (ZERO side conditions!) under `totalNat` and bitwise/shiftRight under both:
theorem subTotal (hi : x.regs i = u) (hj : x.regs j = b')
    (hv : (if b' ≤ u then u - b' else 0) = v) (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .sub d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])).within
    (hv ▸ h)

theorem divTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u / b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .div d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])).within
    (hv ▸ h)

theorem modTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u % b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .mod d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])).within
    (hv ▸ h)

theorem andExact (hi : x.regs i = u) (hj : x.regs j = b') (hv : u &&& b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .and d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj])).within
    (hv ▸ h)

theorem andTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u &&& b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .and d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])).within
    (hv ▸ h)

theorem orExact (hi : x.regs i = u) (hj : x.regs j = b') (hv : u ||| b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .or d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj])).within
    (hv ▸ h)

theorem orTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u ||| b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .or d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])).within
    (hv ▸ h)

theorem xorExact (hi : x.regs i = u) (hj : x.regs j = b') (hv : u ^^^ b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .xor d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj])).within
    (hv ▸ h)

theorem xorTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u ^^^ b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .xor d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])).within
    (hv ▸ h)

theorem shiftRightExact (hi : x.regs i = u) (hj : x.regs j = b') (hv : u >>> b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .exact w (.op (.bin .shiftRight d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj])).within
    (hv ▸ h)

theorem shiftRightTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u >>> b' = v)
    (h : Q (x.setReg d v) 1) :
    WP .totalNat w (.op (.bin .shiftRight d i j)) x Q :=
  of_execWithin (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])).within
    (hv ▸ h)

end Ops

end WP

namespace WP.Exact

variable {σ : Signature} {r w : ℕ} {S : Semantics σ} {c c₁ c₂ pos neg body : Code σ r}
  {cond : Cond r} {x y : Data w r} {T : ℕ} {Q : Data w r → ℕ → Prop}

theorem of_exec (h : Exec S w c x y T) (hQ : Q y T) : WP.Exact S w c x Q := ⟨y, T, h, hQ⟩

theorem exists_exec {P : Data w r → Prop} (h : WP.Exact S w c x fun y t => t = T ∧ P y) :
    ∃ y, Exec S w c x y T ∧ P y :=
  let ⟨y, _, he, ht, hy⟩ := h; ⟨y, ht ▸ he, hy⟩

theorem exec (h : WP.Exact S w c x fun y' t => t = T ∧ y' = y) : Exec S w c x y T :=
  let ⟨_, _, he, ht, hy⟩ := h; hy ▸ ht ▸ he

theorem seq (h : WP.Exact S w c₁ x fun y T₁ => WP.Exact S w c₂ y fun z T₂ => Q z (T₂ + T₁)) :
    WP.Exact S w (.seq c₁ c₂) x Q :=
  let ⟨_, T₁, he₁, _, T₂, he₂, hz⟩ := h
  ⟨_, T₁ + T₂, he₁.seq he₂, Nat.add_comm T₁ T₂ ▸ hz⟩

theorem branch (hpos : cond.Holds x → WP.Exact S w pos x fun y T => Q y (T + 1))
    (hneg : ¬cond.Holds x → WP.Exact S w neg x fun y T => Q y (T + 2)) :
    WP.Exact S w (.branch cond pos neg) x Q := by
  by_cases hc : cond.Holds x
  · obtain ⟨y, T, he, hy⟩ := hpos hc; exact ⟨y, T + 1, .branch_pos hc he, hy⟩
  · obtain ⟨y, T, he, hy⟩ := hneg hc; exact ⟨y, T + 2, .branch_neg hc he, hy⟩

theorem branch_lt {i j : Fin r} {a b : BitVec w} (hi : x.regs i = a) (hj : x.regs j = b)
    (hpos : a < b → WP.Exact S w pos x fun y T => Q y (T + 1))
    (hneg : ¬a < b → WP.Exact S w neg x fun y T => Q y (T + 2)) :
    WP.Exact S w (.branch (.lt i j) pos neg) x Q :=
  branch (fun hc => hpos (hi ▸ hj ▸ hc)) (fun hc => hneg (hi ▸ hj ▸ hc))

theorem branch_eq {i j : Fin r} {a b : BitVec w} (hi : x.regs i = a) (hj : x.regs j = b)
    (hpos : a = b → WP.Exact S w pos x fun y T => Q y (T + 1))
    (hneg : ¬a = b → WP.Exact S w neg x fun y T => Q y (T + 2)) :
    WP.Exact S w (.branch (.eq i j) pos neg) x Q :=
  branch (fun hc => hpos (hi ▸ hj ▸ hc)) (fun hc => hneg (hi ▸ hj ▸ hc))

section Ops

variable {d s a i j : Fin r} {u v b' : BitVec w}

theorem const {k : ℕ} (hv : k < 2 ^ w) (h : Q (x.setReg d (BitVec.ofNat w k)) 1) :
    WP.Exact S w (.op (.const d k)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, hv])) h

theorem copy (hs : x.regs s = v) (h : Q (x.setReg d v) 1) :
    WP.Exact S w (.op (.copy d s)) x Q :=
  of_exec (Exec.op rfl) (hs ▸ h)

theorem load (ha : x.regs a = u) (hv : x.mem u = v) (h : Q (x.setReg d v) 1) :
    WP.Exact S w (.op (.load d a)) x Q :=
  of_exec (Exec.op rfl) (ha ▸ hv ▸ h)

theorem store (ha : x.regs a = u) (hs : x.regs s = v) (h : Q (x.setMem u v) 1) :
    WP.Exact S w (.op (.store a s)) x Q :=
  of_exec (Exec.op rfl) (ha ▸ hs ▸ h)

theorem widthExact (h : Q (x.setReg d (BitVec.ofNat w w)) 1) :
    WP.Exact .exact w (.op (.width d)) x Q := of_exec (Exec.op rfl) h

theorem widthTotal (h : Q (x.setReg d (BitVec.ofNat w w)) 1) :
    WP.Exact .totalNat w (.op (.width d)) x Q := of_exec (Exec.op rfl) h

theorem addExact (hi : x.regs i = u) (hj : x.regs j = b') (hov : u.toNat + b'.toNat < 2 ^ w)
    (hv : u + b' = v) (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .add d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj, hov])) (hv ▸ h)

theorem addTotal (hi : x.regs i = u) (hj : x.regs j = b') (hov : u.toNat + b'.toNat < 2 ^ w)
    (hv : u + b' = v) (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .add d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj, hov]))
    (hv ▸ h)

theorem mulExact (hi : x.regs i = u) (hj : x.regs j = b') (hov : u.toNat * b'.toNat < 2 ^ w)
    (hv : u * b' = v) (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .mul d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj, hov])) (hv ▸ h)

theorem mulTotal (hi : x.regs i = u) (hj : x.regs j = b') (hov : u.toNat * b'.toNat < 2 ^ w)
    (hv : u * b' = v) (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .mul d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj, hov]))
    (hv ▸ h)

theorem subExact (hi : x.regs i = u) (hj : x.regs j = b') (hle : b' ≤ u) (hv : u - b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .sub d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj, hle])) (hv ▸ h)

theorem divExact (hi : x.regs i = u) (hj : x.regs j = b') (hb : b' ≠ 0) (hv : u / b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .div d i j)) x Q :=
  of_exec (Exec.op (by
    simp only [Op.eval, Semantics.exact, BinOp.evalExact, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hi, hj, hb, ↓reduceIte])) (hv ▸ h)

theorem modExact (hi : x.regs i = u) (hj : x.regs j = b') (hb : b' ≠ 0) (hv : u % b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .mod d i j)) x Q :=
  of_exec (Exec.op (by
    simp only [Op.eval, Semantics.exact, BinOp.evalExact, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hi, hj, hb, ↓reduceIte])) (hv ▸ h)

theorem subTotal (hi : x.regs i = u) (hj : x.regs j = b')
    (hv : (if b' ≤ u then u - b' else 0) = v) (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .sub d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])) (hv ▸ h)

theorem divTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u / b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .div d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])) (hv ▸ h)

theorem modTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u % b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .mod d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])) (hv ▸ h)

theorem andExact (hi : x.regs i = u) (hj : x.regs j = b') (hv : u &&& b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .and d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj])) (hv ▸ h)

theorem andTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u &&& b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .and d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])) (hv ▸ h)

theorem orExact (hi : x.regs i = u) (hj : x.regs j = b') (hv : u ||| b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .or d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj])) (hv ▸ h)

theorem orTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u ||| b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .or d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])) (hv ▸ h)

theorem xorExact (hi : x.regs i = u) (hj : x.regs j = b') (hv : u ^^^ b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .xor d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj])) (hv ▸ h)

theorem xorTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u ^^^ b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .xor d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])) (hv ▸ h)

theorem shiftRightExact (hi : x.regs i = u) (hj : x.regs j = b') (hv : u >>> b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .exact w (.op (.bin .shiftRight d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.exact, BinOp.evalExact, hi, hj])) (hv ▸ h)

theorem shiftRightTotal (hi : x.regs i = u) (hj : x.regs j = b') (hv : u >>> b' = v)
    (h : Q (x.setReg d v) 1) :
    WP.Exact .totalNat w (.op (.bin .shiftRight d i j)) x Q :=
  of_exec (Exec.op (by simp [Op.eval, Semantics.totalNat, BinOp.evalTotalNat, hi, hj])) (hv ▸ h)

end Ops

end WP.Exact

/-! ## Lightweight `bv_wram_exec` and `bv_wram_simp` automation (~140 lines, no `Fits.lean`!) -/

namespace BVExec

private def regValue? (r i : Expr) : MetaM (Option ℕ) := do
  let i ← instantiateMVars i
  if i.hasFVar || i.hasMVar then return none
  match ← whnfD (mkApp2 (mkConst ``Fin.val) r i) with
  | .lit (.natVal k) => return some k
  | v => getNatValue? v

private def decideClosed? (p : Expr) : MetaM (Option (Option Expr)) := do
  if p.hasFVar || p.hasMVar then return none
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
  let v ← withAtLeastTransparency .default <| whnf (mkApp2 (mkConst ``Decidable.decide) p inst)
  if v.isConstOf ``Bool.true then
    return some (some (mkApp3 (mkConst ``of_decide_eq_true) p inst
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))))
  if v.isConstOf ``Bool.false then return some none
  return none

private def assumption? (p : Expr) : MetaM (Option Expr) := do
  let p := p.cleanupAnnotations
  (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    if (← instantiateMVars d.type).cleanupAnnotations == p then return some d.toExpr
    return none

private def discharge (tac : Simp.Discharge) (p : Expr) : SimpM (Option Expr) := do
  let p ← instantiateMVars p
  if let some r ← decideClosed? p then return r
  if let some h ← assumption? p then return some h
  tac p

private def reduceRegsStep (e : Expr) : SimpM Simp.Step := do
  let_expr Data.regs w r d j := e | return .continue
  let read x := mkAppN (mkConst ``Data.regs) #[w, r, x, j]
  match_expr d with
  | Data.setMem _ _ x a v =>
    return .visit
      { expr := read x, proof? := mkAppN (mkConst ``Data.setMem_regs_apply) #[w, r, x, a, v, j] }
  | Data.setReg _ _ x i v =>
    let same (h : Expr) : Simp.Step := .visit
      { expr := v, proof? := mkAppN (mkConst ``Data.setReg_regs_of_eq) #[w, r, x, i, j, h, v] }
    let other (h : Expr) : Simp.Step := .visit
      { expr := read x,
        proof? := mkAppN (mkConst ``Data.setReg_regs_of_ne) #[w, r, x, i, j, v, h] }
    if let (some iv, some jv) := (← regValue? r i, ← regValue? r j) then
      if iv = jv then return same (← mkDecideProof (← mkEq j i))
      return other (← mkDecideProof (mkNot (← mkEq j i)))
    let i ← instantiateMVars i
    let j ← instantiateMVars j
    if i == j then return same (← mkEqRefl i)
    let disch := (← Simp.getMethods).discharge?
    if let some h ← Simp.withPreservedCache <| disch (mkNot (← mkEq j i)) then
      return other h
    return .continue
  | _ => return .continue

private def reduceMemStep (e : Expr) : SimpM Simp.Step := do
  let_expr Data.mem w r d b := e | return .continue
  let read x := mkAppN (mkConst ``Data.mem) #[w, r, x, b]
  match_expr d with
  | Data.setReg _ _ x i v =>
    return .visit
      { expr := read x, proof? := mkAppN (mkConst ``Data.setReg_mem_apply) #[w, r, x, i, v, b] }
  | Data.setMem _ _ x a v =>
    let a ← instantiateMVars a
    let b ← instantiateMVars b
    if a == b then
      return .visit
        { expr := v, proof? := mkAppN (mkConst ``Data.setMem_mem_self) #[w, r, x, a, v] }
    let disch := (← Simp.getMethods).discharge?
    if let some h ← Simp.withPreservedCache <| disch (mkNot (← mkEq b a)) then
      return .visit
        { expr := read x,
          proof? := mkAppN (mkConst ``Data.setMem_mem_of_ne) #[w, r, x, a, b, v, h] }
    if let some h ← Simp.withPreservedCache <| disch (← mkEq b a) then
      return .visit
        { expr := v, proof? := mkAppN (mkConst ``Data.setMem_mem_of_eq) #[w, r, x, a, b, h, v] }
    return .done { expr := e }
  | _ => return .continue

end BVExec

simproc ↓ [bv_wram_simps] reduceBVRegs (Data.regs _ _) := BVExec.reduceRegsStep
simproc [bv_wram_simps] reduceBVMem (Data.mem _ _) := BVExec.reduceMemStep

attribute [bv_wram_simps]
  Data.setReg_regs_self Data.setReg_regs_of_ne Data.setReg_mem
  Data.setMem_regs Data.setMem_mem Data.setMem_mem_self Data.setMem_mem_of_ne
  not_true_eq_false not_false_eq_true and_self and_true true_and

/-! ### `BitVec.ofNat ↔ ℕ` bridge rules for `bv_wram_simps`

Because abstract algorithm specifications (`FenwickTree ℕ`, `PTrie`, `PBFS`, `List ℕ`) live over
`ℕ`, Word-RAM proofs frequently hold `BitVec.ofNat w n` in registers or compute `BitVec w`
addresses from `ℕ` offsets. Adding these ~12 push-through lemmas to `bv_wram_simps` lets
`bv_wram_exec` discharge overflow checks, branch conditions, and `ofNat` normalizations directly
via `omega` without manual per-step bridge `have`s. -/

section OfNatBridge

@[bv_wram_simps] theorem bv_toNat_zero {w : ℕ} : (0 : BitVec w).toNat = 0 := rfl

@[bv_wram_simps] theorem bv_toNat_one_of_lt {w : ℕ} (h : 1 < 2 ^ w) : (1 : BitVec w).toNat = 1 := by
  change (BitVec.ofNat w 1).toNat = 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

@[bv_wram_simps] theorem bv_toNat_ofNat_zero {w : ℕ} : (BitVec.ofNat w 0).toNat = 0 := rfl

@[bv_wram_simps] theorem bv_toNat_ofNat_of_lt {w a : ℕ} (ha : a < 2 ^ w) :
    (BitVec.ofNat w a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

@[bv_wram_simps high] theorem bv_ofNat_add {w a b : ℕ} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

@[bv_wram_simps low] theorem bv_ofNat_add_bv {w a : ℕ} {b : BitVec w} :
    BitVec.ofNat w a + b = BitVec.ofNat w (a + b.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

@[bv_wram_simps low] theorem bv_add_ofNat {w b : ℕ} {a : BitVec w} :
    a + BitVec.ofNat w b = BitVec.ofNat w (a.toNat + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

@[bv_wram_simps high] theorem bv_ofNat_mul {w a b : ℕ} :
    BitVec.ofNat w a * BitVec.ofNat w b = BitVec.ofNat w (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

@[bv_wram_simps low] theorem bv_ofNat_mul_bv {w a : ℕ} {b : BitVec w} :
    BitVec.ofNat w a * b = BitVec.ofNat w (a * b.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

@[bv_wram_simps low] theorem bv_mul_ofNat {w b : ℕ} {a : BitVec w} :
    a * BitVec.ofNat w b = BitVec.ofNat w (a.toNat * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

@[bv_wram_simps] theorem bv_ofNat_sub_of_le {w a b : ℕ} (hab : b ≤ a) (ha : a < 2 ^ w) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  have hb : b < 2 ^ w := hab.trans_lt ha
  have hle : BitVec.ofNat w b ≤ BitVec.ofNat w a := by
    rw [BitVec.le_def, bv_toNat_ofNat_of_lt ha, bv_toNat_ofNat_of_lt hb]; exact hab
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle, bv_toNat_ofNat_of_lt ha, bv_toNat_ofNat_of_lt hb,
    bv_toNat_ofNat_of_lt ((Nat.sub_le a b).trans_lt ha)]

@[bv_wram_simps] theorem bv_ofNat_and_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    BitVec.ofNat w a &&& BitVec.ofNat w b = BitVec.ofNat w (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_toNat_ofNat_of_lt ha, bv_toNat_ofNat_of_lt hb,
    bv_toNat_ofNat_of_lt ((Nat.and_le_left (n := a) (m := b)).trans_lt ha)]

@[bv_wram_simps] theorem bv_lt_iff_toNat_lt {w : ℕ} {a b : BitVec w} :
    a < b ↔ a.toNat < b.toNat := BitVec.lt_def

@[bv_wram_simps] theorem bv_le_iff_toNat_le {w : ℕ} {a b : BitVec w} :
    a ≤ b ↔ a.toNat ≤ b.toNat := BitVec.le_def

end OfNatBridge

namespace BVExec

private partial def headBetaAll (e : Expr) : Expr :=
  if e.getAppFn.isLambda then headBetaAll e.headBeta else e

private structure Config where
  ctx : Simp.Context
  simprocs : Simp.SimprocsArray
  simpDischarge : Simp.Discharge
  disch : TSyntax `tactic
  sideGoals : IO.Ref (Array MVarId)
  steps : IO.Ref ℕ

private def closesWith (tac : TSyntax `tactic) (g : MVarId) : TacticM Bool := do
  let s ← saveState
  try
    if (← evalTacticAt tac g).isEmpty then return true
    s.restore; return false
  catch _ => s.restore; return false

private def simpExpr (cfg : Config) (e : Expr) : MetaM Simp.Result :=
  (·.1) <$> Lean.Meta.simp e cfg.ctx cfg.simprocs (some cfg.simpDischarge)

private def tryProve (cfg : Config) (prove : MVarId → TacticM Bool) (p : Expr) :
    TacticM (Option Expr × Simp.Result) := do
  let res ← simpExpr cfg p
  if res.expr.isTrue then return (some (← mkOfEqTrue (← res.getProof)), res)
  if res.expr.isFalse then return (none, res)
  let close (h : Expr) : TacticM (Option Expr × Simp.Result) :=
    return (some (← mkEqMPR (← res.getProof) h), res)
  match ← decideClosed? res.expr with
  | some (some h) => return ← close h
  | some none => return (none, res)
  | none => pure ()
  if let some h ← assumption? res.expr then return ← close h
  let g ← mkFreshExprSyntheticOpaqueMVar res.expr
  if ← prove g.mvarId! then return ← close g
  return (none, res)

private partial def opRule? (isExactSem : Bool) (o : Expr) : MetaM (Option Name) := do
  match o.getAppFn.constName? with
  | some ``Op.const => return some ``WP.const
  | some ``Op.copy => return some ``WP.copy
  | some ``Op.load => return some ``WP.load
  | some ``Op.store => return some ``WP.store
  | some ``Op.width => return some (if isExactSem then ``WP.widthExact else ``WP.widthTotal)
  | some ``Op.bin =>
    match (o.getArg! 1).constName? with
    | some ``BinOp.add => return some (if isExactSem then ``WP.addExact else ``WP.addTotal)
    | some ``BinOp.mul => return some (if isExactSem then ``WP.mulExact else ``WP.mulTotal)
    | some ``BinOp.sub => return some (if isExactSem then ``WP.subExact else ``WP.subTotal)
    | some ``BinOp.div => return some (if isExactSem then ``WP.divExact else ``WP.divTotal)
    | some ``BinOp.mod => return some (if isExactSem then ``WP.modExact else ``WP.modTotal)
    | some ``BinOp.and => return some (if isExactSem then ``WP.andExact else ``WP.andTotal)
    | some ``BinOp.or => return some (if isExactSem then ``WP.orExact else ``WP.orTotal)
    | some ``BinOp.xor => return some (if isExactSem then ``WP.xorExact else ``WP.xorTotal)
    | some ``BinOp.shiftRight =>
      return some (if isExactSem then ``WP.shiftRightExact else ``WP.shiftRightTotal)
    | _ => return none
  | _ =>
    let some o ← unfoldDefinition? o | return none
    opRule? isExactSem o

private def exactRule (rule : Name) : Name := .str ``WP.Exact rule.getString!

private def applyRule (cfg : Config) (g : MVarId) (rule : Name) : MetaM (Array (Name × Expr)) := do
  let c ← mkConstWithFreshMVarLevels rule
  let ty ← inferType c
  let (args, _, concl) ← forallMetaTelescope ty
  unless ← isDefEq concl (← g.getType) do
    throwError "bv_wram_exec: `{rule}` does not apply to{indentExpr (← g.getType)}"
  g.assign (mkAppN c args)
  cfg.steps.modify (· + 1)
  let names ← forallTelescope ty fun xs _ => xs.mapM (·.fvarId!.getUserName)
  return names.zip args

private def evalPremise (cfg : Config) (arg lhs rhs : Expr) : MetaM Unit := do
  let res ← simpExpr cfg lhs
  unless ← isDefEq rhs res.expr do
    throwError "bv_wram_exec: could not evaluate{indentExpr lhs}\nto{indentExpr rhs}"
  arg.mvarId!.assign (← res.getProof)

private def sidePremise (cfg : Config) (tag : Name) (arg : Expr) : TacticM Unit := do
  let ty ← instantiateMVars (← inferType arg)
  let (prf?, res) ← tryProve cfg (closesWith cfg.disch) ty
  match prf? with
  | some prf => arg.mvarId!.assign prf
  | none =>
    let g ← mkFreshExprSyntheticOpaqueMVar res.expr tag
    arg.mvarId!.assign (← mkEqMPR (← res.getProof) g)
    cfg.sideGoals.modify (·.push g.mvarId!)

private def premiseGoal (arg : Expr) (tag : Name) : MetaM MVarId := do
  let ty ← instantiateMVars (← inferType arg)
  let g ← mkFreshExprSyntheticOpaqueMVar (headBetaAll ty) tag
  arg.mvarId!.assign g
  return g.mvarId!

mutual

private partial def walk (cfg : Config) (g : MVarId) : TacticM (Array MVarId) := g.withContext do
  let tgt := headBetaAll (← instantiateMVars (← g.getType))
  let g ← g.replaceTargetDefEq tgt
  let tgt := tgt.consumeMData
  let isExactCount := tgt.isAppOfArity ``WP.Exact 7
  unless isExactCount || tgt.isAppOfArity ``WP 7 do return #[g]
  let sem := tgt.getArg! 2
  let isExactSem := sem.isConstOf ``Semantics.exact
  let rule (r : Name) := if isExactCount then exactRule r else r
  let code ← whnfR (tgt.getArg! 4)
  match code.getAppFn.constName? with
  | some ``Code.seq => step cfg g (rule ``WP.seq)
  | some ``Code.op =>
    match ← opRule? isExactSem (code.getArg! 2) with
    | some r => step cfg g (rule r)
    | none => return #[g]
  | some ``Code.branch =>
    match (code.getArg! 2).getAppFn.constName? with
    | some ``Cond.lt => branch cfg g (rule ``WP.branch_lt)
    | some ``Cond.eq => branch cfg g (rule ``WP.branch_eq)
    | _ => return #[g]
  | some c =>
    unless cfg.ctx.simpTheorems.isDeclToUnfold c do return #[g]
    let some code ← unfoldDefinition? code | return #[g]
    walk cfg (← g.replaceTargetDefEq (mkAppN tgt.getAppFn (tgt.getAppArgs.set! 4 code)))
  | none => return #[g]

private partial def step (cfg : Config) (g : MVarId) (rule : Name) : TacticM (Array MVarId) := do
  let tag ← g.getTag
  let args ← applyRule cfg g rule
  let mut cont := none
  for (n, arg) in args do
    if ← arg.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType arg)
    unless ← isProp ty do continue
    if n == `h then cont := some arg
    else if let some (_, lhs, rhs) := ty.eq? then
      if rhs.hasExprMVar then evalPremise cfg arg lhs rhs else sidePremise cfg n arg
    else sidePremise cfg n arg
  let some arg := cont | throwError "bv_wram_exec: `{rule}` has no continuation"
  walk cfg (← premiseGoal arg tag)

private partial def branch (cfg : Config) (g : MVarId) (rule : Name) :
    TacticM (Array MVarId) := do
  let tag ← g.getTag
  let args ← applyRule cfg g rule
  for (n, arg) in args do
    if n == `hi || n == `hj then
      let ty ← instantiateMVars (← inferType arg)
      let some (_, lhs, rhs) := ty.eq? | throwError "bv_wram_exec: bad branch premise"
      evalPremise cfg arg lhs rhs
  let some hpos := args.find? (·.1 == `hpos) |>.map (·.2) | throwError "bv_wram_exec: no hpos"
  let some hneg := args.find? (·.1 == `hneg) |>.map (·.2) | throwError "bv_wram_exec: no hneg"
  let .forallE _ cond _ _ ← instantiateMVars (← inferType hpos) | throwError "bv_wram_exec: bad"
  let take (keep drop : Expr) (contra : Expr → Expr) : TacticM (Array MVarId) := do
    let .forallE _ dom body _ ← instantiateMVars (← inferType keep) | throwError "bad"
    let .forallE _ ndom nbody _ ← instantiateMVars (← inferType drop) | throwError "bad"
    drop.mvarId!.assign (← withLocalDeclD `hc ndom fun hc => do
      mkLambdaFVars #[hc] (← mkFalseElim nbody (contra hc)))
    let k ← mkFreshExprSyntheticOpaqueMVar (headBetaAll body) tag
    keep.mvarId!.assign (.lam `hc dom k .default)
    walk cfg k.mvarId!
  let (prf?, res) ← tryProve cfg (closesWith cfg.disch) cond
  match prf? with
  | some p => take hpos hneg fun hc => mkApp hc p
  | none =>
    match (← tryProve cfg (closesWith cfg.disch) (mkNot res.expr)).1 with
    | some np =>
      let np' ← withLocalDeclD `hc cond fun hc => do
        mkLambdaFVars #[hc] (mkApp np (← mkEqMP (← res.getProof) hc))
      take hneg hpos fun hc => mkApp np' hc
    | none =>
      let (fpos, gpos) ← (← premiseGoal hpos (tag ++ `pos)).intro `hc_raw
      let (fneg, gneg) ← (← premiseGoal hneg (tag ++ `neg)).intro `hc_raw
      let gpos ← gpos.withContext do
        let gpos ← gpos.assert `hc res.expr (← mkEqMP (← res.getProof) (mkFVar fpos))
        let (_, gpos) ← gpos.intro1P
        return gpos
      let gneg ← gneg.withContext do
        let prf ← withLocalDeclD `h res.expr fun h => do
          mkLambdaFVars #[h] (mkApp (mkFVar fneg) (← mkEqMPR (← res.getProof) h))
        let gneg ← gneg.assert `hc (mkNot res.expr) prf
        let (_, gneg) ← gneg.intro1P
        return gneg
      return (← walk cfg gpos) ++ (← walk cfg gneg)

end

private def toWP (g : MVarId) : MetaM (MVarId × Bool × Bool) := g.withContext do
  let tgt := (headBetaAll (← instantiateMVars (← g.getType))).consumeMData
  if tgt.isAppOfArity ``WP 7 then return (g, false, false)
  if tgt.isAppOfArity ``WP.Exact 7 then return (g, false, true)
  let s ← saveState
  for (rule, eq, exact) in [(``WP.exists_execWithin, false, false), (``WP.execWithin, true, false),
      (``WP.Exact.exists_exec, false, true), (``WP.Exact.exec, true, true)] do
    try
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels rule) | failure
      return (g', eq, exact)
    catch _ => s.restore
  throwError "bv_wram_exec: unexpected goal{indentExpr tgt}"

private def closeBound (cfg : Config) (eq exact : Bool) (g : MVarId) :
    TacticM (Option MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let some (A, B) := tgt.and? | return some g
  let count := exact && A.isAppOfArity ``Eq 3 && (A.getArg! 0).isConstOf ``Nat
  unless A.isAppOfArity ``LE.le 4 || count do return some g
  let some prf := (← tryProve cfg (closesWith (← `(tactic| omega))) A).1 | return some g
  let g' ← mkFreshExprSyntheticOpaqueMVar B (← g.getTag)
  g.assign (← mkAppM ``And.intro #[prf, g'])
  if eq then
    try withReducible g'.mvarId!.refl; return none catch _ => pure ()
  return some g'.mvarId!

private def simpCall (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (args : Array Syntax) :
    MacroM (TSyntax `tactic) := do
  let args : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma] "," := ⟨(Syntax.mkSep args (mkAtom ",")).getArgs⟩
  `(tactic| simp (disch := $disch) only [bv_wram_simps, ↓reduceIte, $args,*])

private def withSimpContext {α : Type} (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq)
    (args : Array Syntax) (k : Simp.Context → Simp.SimprocsArray → Simp.Discharge → TacticM α) :
    TacticM α := do
  let stx ← liftMacroM <| simpCall disch args
  let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext stx (eraseLocal := false)
  dischargeWrapper.with fun tac? =>
    k ctx simprocs (discharge (tac?.getD fun _ => pure none))

end BVExec

/-- Default discharger for `bv_wram_exec` / `bv_wram_simp`: pure `assumption` + `omega` — no
862-line `Fits.lean` dominance engine. -/
macro "bv_wram_disch" : tactic =>
  `(tactic| first | assumption | exact Nat.two_pow_pos _ | omega)

syntax (name := bvWramExec) "bv_wram_exec" (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? : tactic

syntax (name := bvWramSimp) "bv_wram_simp" (Lean.Parser.Tactic.discharger)?
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic

elab_rules : tactic
  | `(tactic| bv_wram_simp $[$d?:discharger]? $[[$args,*]]? $[$loc?:location]?) => do
    let userDisch : TSyntax ``Lean.Parser.Tactic.tacticSeq ← match d? with
      | some d => pure ⟨d.raw[3]⟩
      | none => `(Lean.Parser.Tactic.tacticSeq| bv_wram_disch)
    let args := args.map (·.getElems.map (·.raw)) |>.getD #[]
    BVExec.withSimpContext userDisch args fun ctx simprocs disch =>
      discard <| simpLocation ctx simprocs disch (expandOptLocation (mkOptionalNode loc?))

elab_rules : tactic
  | `(tactic| bv_wram_exec $[$d?:discharger]? $[[$args,*]]?) => withMainContext do
    let userDisch : TSyntax ``Lean.Parser.Tactic.tacticSeq ← match d? with
      | some d => pure ⟨d.raw[3]⟩
      | none => `(Lean.Parser.Tactic.tacticSeq| bv_wram_disch)
    let disch ← `(tactic| ($userDisch))
    let args := args.map (·.getElems.map (·.raw)) |>.getD #[]
    BVExec.withSimpContext userDisch args fun ctx simprocs simpDischarge => do
      let sideGoals ← IO.mkRef #[]
      let steps ← IO.mkRef 0
      let cfg : BVExec.Config := { ctx, simprocs, simpDischarge, disch, sideGoals, steps }
      let (g, eq, exact) ← BVExec.toWP (← getMainGoal)
      let mains ← BVExec.walk cfg g
      let mains ← mains.filterMapM (BVExec.closeBound cfg eq exact)
      replaceMainGoal (mains ++ (← cfg.sideGoals.get)).toList

end CslibFrontierTests.WordRAMBitVecPilot
