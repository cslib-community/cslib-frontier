/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.WordRAM.ToList
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Folds over ropes on the word RAM

`foldlCode s` and `foldrCode s` fold a rope stored in memory, as described in
`Rope.WordRAM.Encoding`, with a step program `s`. A `Step` runs on its own bank of registers and
reads each element from its register `s.arg`. Its contract, `Step.Spec`, is stated for a state of
any type `σ` and a relation `R b x`, which says that the step's registers and memory in `x` hold
the state `b`. The contract gives:

* the state that one call computes, `g b a`, from the state `b` and an element `a` that satisfies
  `Q`;
* its effect on memory: it writes only in a block `[S, S + len)`, and the state is read only from
  the block and from the registers other than `s.arg`;
* its instruction bound `c`.

A step that keeps a number in one register is the special case `Step.InReg`, and
`Step.Spec.of_reg` proves its contract from the register's value and an invariant.

Both programs first write `t.toList` to a buffer with `toListCode`, then call the step once per
buffered element: from left to right for `foldlCode`, and from right to left for `foldrCode`.
With `m = t.toList.length`, the bound is `21 * records t + (c + 11) * m + 15`. It covers the
traversal, which takes `21 * records t + 7 * m + 10`, then `c` for each call and `4` for loading
its element and moving to the next. The step's block must not overlap the traversal's stack or the
buffer. Memory changes only in the stack, the buffer and the block. Writing the rope into memory,
loading the three address registers and setting up the initial state are not charged.

## Main definitions

* `Rope.WordRAM.Step`: a step program with its element register.
* `Rope.WordRAM.Step.Spec`: the contract of a step.
* `Rope.WordRAM.Step.InReg`: the state of a step that keeps a number in one register.
* `Rope.WordRAM.foldlCode`, `Rope.WordRAM.foldrCode`: folds over `Basis.standard` with
  `17 + r` registers for an `r`-register step. The step's bank is `FoldReg.bank`, and the root,
  stack base and buffer are in `FoldReg.rCur`, `FoldReg.rStack` and `FoldReg.rOut`.

## Main results

* `Rope.WordRAM.Step.Spec.of_reg`: the contract of a step that keeps its state in a register.
* `Rope.WordRAM.Step.Spec.call`: one call of a step in an injective bank of a larger register
  file. `Step.Spec.load_call` loads the element from memory first. `Step.Spec.set` and
  `Step.Spec.frame` carry the step's state across the caller's instructions.
* `Rope.WordRAM.foldlCode_spec`: the state ends as `t.foldl g z`.
* `Rope.WordRAM.foldrCode_spec`: the state ends as `t.foldr (fun a b => g b a) z`.
-/

public section

namespace Cslib.DataStructure.Rope.WordRAM

open Cslib.WordRAM

/-- One step of a fold: a program on its own `r` registers that reads an element from `arg`. -/
structure Step (r : ℕ) where
  /-- The program. -/
  code : Code .standard r
  /-- The element. -/
  arg : Fin r

/-- The contract of a step whose state has type `σ`. `R b x` says that the registers and memory of
`x` hold the state `b`. From every state `b` and every element `a` that satisfies `Q`, the program
moves to the state `g b a` within `c` instructions and writes memory only in `[S, S + len)`. The
state may depend on every register except `arg`, and on the block. -/
structure Step.Spec {r : ℕ} {σ : Type*} (s : Step r) (w : ℕ) (g : σ → ℕ → σ)
    (R : σ → Data r → Prop) (Q : ℕ → Prop) (c S len : ℕ) : Prop where
  /-- The new state, the cost and the memory effect of one call. -/
  exec : ∀ (x : Data r) b a, R b x → Q a → x.regs s.arg = a →
    ∃ y, ExecWithin w s.code x y c ∧ R (g b a) y ∧ ∀ m, m < S ∨ S + len ≤ m → y.mem m = x.mem m
  /-- The state is read from the registers other than `arg` and from the block. -/
  congr : ∀ b (x x' : Data r), R b x → (∀ i, i ≠ s.arg → x'.regs i = x.regs i) →
    (∀ m, S ≤ m → m < S + len → x'.mem m = x.mem m) → R b x'

/-- The state of a step that keeps a number in the register `acc`, with the invariant `P`. -/
@[expose] def Step.InReg {r : ℕ} (acc : Fin r) (P : ℕ → Prop) (b : ℕ) (x : Data r) : Prop :=
  x.regs acc = b ∧ P b

/-- A step that keeps its state in a register other than `arg` satisfies the contract with
`Step.InReg`, given its effect on that register and the invariant. -/
theorem Step.Spec.of_reg {r w c S len : ℕ} {s : Step r} {acc : Fin r} (hacc : acc ≠ s.arg)
    {g : ℕ → ℕ → ℕ} {P Q : ℕ → Prop}
    (exec : ∀ (x : Data r) b a, P b → Q a → x.regs acc = b → x.regs s.arg = a →
      ∃ y, ExecWithin w s.code x y c ∧ y.regs acc = g b a ∧
        ∀ m, m < S ∨ S + len ≤ m → y.mem m = x.mem m)
    (inv : ∀ b a, P b → Q a → P (g b a)) : s.Spec w g (Step.InReg acc P) Q c S len where
  exec x b a hb ha harg := by
    obtain ⟨y, hy, hres, hm⟩ := exec x b a hb.2 ha hb.1 harg
    exact ⟨y, hy, ⟨hres, inv b a hb.2 ha⟩, hm⟩
  congr _ _ _ hb hr _ := ⟨(hr _ hacc).trans hb.1, hb.2⟩

section Bank

variable {r n w c S len : ℕ} {σ : Type*} {g : σ → ℕ → σ} {R : σ → Data r → Prop}
  {Q : ℕ → Prop} {s : Step r} {f : Fin r → Fin n} {b : σ}

/-- The step's state in the bank `f` survives a state that agrees with `x` on the bank and on the
step's block. -/
theorem Step.Spec.frame (hs : s.Spec w g R Q c S len) {x y : Data n} (hb : R b (x.comap f))
    (hr : ∀ j, y.regs (f j) = x.regs (f j))
    (hm : ∀ m, S ≤ m → m < S + len → y.mem m = x.mem m) : R b (y.comap f) :=
  hs.congr b _ _ hb (fun j _ => hr j) hm

/-- Setting a register that holds no part of the step's state keeps the state. -/
theorem Step.Spec.set (hs : s.Spec w g R Q c S len) {x : Data n} (hb : R b (x.comap f))
    {i : Fin n} (hi : ∀ j, j ≠ s.arg → f j ≠ i) (v : ℕ) : R b ((x.set i v).comap f) :=
  hs.congr b _ _ hb (fun j hj => by
    simp only [Data.comap, Data.set_regs, Function.comp_apply]
    rw [Function.update_of_ne (hi j hj)]) fun _ _ _ => rfl

/-- One call of the step in the injective bank `f`, on the element in `f s.arg`. -/
theorem Step.Spec.call (hs : s.Spec w g R Q c S len) (hf : f.Injective) {x : Data n} {a : ℕ}
    (hb : R b (x.comap f)) (hQ : Q a) (harg : x.regs (f s.arg) = a) :
    ∃ y, ExecWithin w (s.code.rename f) x y c ∧ R (g b a) (y.comap f) ∧
      (∀ m, m < S ∨ S + len ≤ m → y.mem m = x.mem m) ∧
      ∀ i, (∀ j, f j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨hres, hmem⟩, hfr⟩ := ExecWithin.rename_post hf (hs.exec _ b a hb hQ harg)
  exact ⟨y, hy, hres, hmem, hfr⟩

/-- Load an element from the address in `i` into `f s.arg`, then call the step. -/
theorem Step.Spec.load_call (hs : s.Spec w g R Q c S len) (hf : f.Injective) {x : Data n}
    {i : Fin n} {p a : ℕ} (hi : x.regs i = p) (hm : x.mem p = a) (hb : R b (x.comap f))
    (hQ : Q a) :
    ∃ y, ExecWithin w (.seq (.op (.load (f s.arg) i)) (s.code.rename f)) x y (c + 1) ∧
      R (g b a) (y.comap f) ∧ (∀ m, m < S ∨ S + len ≤ m → y.mem m = x.mem m) ∧
      ∀ j, (∀ k, f k ≠ j) → y.regs j = x.regs j := by
  have hl : ExecWithin w (Code.op (B := .standard) (.load (f s.arg) i)) x
      (x.set (f s.arg) a) 1 := by
    wram_exec [hi, hm]
  obtain ⟨y, hy, hres, hmem, hfr⟩ := hs.call hf (hs.set hb (fun _ hj => hf.ne hj) a) hQ
    (by simp [Data.set_regs])
  refine ⟨y, (hl.seq hy).mono (by omega), hres, hmem, fun j hj => ?_⟩
  rw [hfr j hj, Data.set_regs, Function.update_of_ne (hj s.arg).symm]

end Bank

namespace FoldReg
/-- The registers of the traversal, below the step's bank. -/
private def own {r : ℕ} (k : Fin 17) : Fin (17 + r) := Fin.castAdd r k
/-- The step's bank. -/
@[expose] def bank {r : ℕ} : Fin r → Fin (17 + r) := Fin.natAdd 17
/-- The traversal's bank. -/
@[expose] def tl {r : ℕ} (i : Fin 14) : Fin (17 + r) := Fin.castAdd r (Fin.castAdd 3 i)
/-- The root of the rope. -/
@[expose] def rCur {r : ℕ} : Fin (17 + r) := tl ToListReg.rCur
/-- The start of the buffer that receives the elements. -/
@[expose] def rOut {r : ℕ} : Fin (17 + r) := tl ToListReg.rOut
/-- The base of the traversal's stack. -/
@[expose] def rStack {r : ℕ} : Fin (17 + r) := tl ToListReg.rStack
/-- The address of the next element. -/
private def rPos {r : ℕ} : Fin (17 + r) := own 14
/-- The other end of the buffer. -/
private def rEnd {r : ℕ} : Fin (17 + r) := own 15
/-- The constant `1`. -/
private def rOne {r : ℕ} : Fin (17 + r) := own 16
end FoldReg

open FoldReg

/-- Call the step on the element at `rPos`. -/
private def visit {r : ℕ} (s : Step r) : Code .standard (17 + r) :=
  .seq (.op (.load (bank s.arg) rPos)) (s.code.rename bank)

private def foldlLoop {r : ℕ} (s : Step r) : Code .standard (17 + r) :=
  .loop (.lt rPos rEnd) (.seq (visit s) (ram[ rPos ← rPos + rOne ]))

private def foldrLoop {r : ℕ} (s : Step r) : Code .standard (17 + r) :=
  .loop (.lt rEnd rPos) (.seq (ram[ rPos ← rPos - rOne ]) (visit s))

/-- `Rope.foldl` with the step `s`: write the elements to the buffer at `rOut`, then call `s` on
each from left to right. The step runs on the registers `bank`. -/
def foldlCode {r : ℕ} (s : Step r) : Code .standard (17 + r) :=
  .seq (ram[ rPos ← rOut ]) <| .seq (toListCode.rename tl) <|
    .seq (ram[ rEnd ← rOut; rOne ← #1 ]) (foldlLoop s)

/-- `Rope.foldr` with the step `s`: write the elements to the buffer at `rOut`, then call `s` on
each from right to left. The step runs on the registers `bank`. -/
def foldrCode {r : ℕ} (s : Step r) : Code .standard (17 + r) :=
  .seq (ram[ rEnd ← rOut ]) <| .seq (toListCode.rename tl) <|
    .seq (ram[ rPos ← rOut; rOne ← #1 ]) (foldrLoop s)

private theorem bank_injective {r : ℕ} : (bank : Fin r → Fin (17 + r)).Injective :=
  fun i j h => by simpa [bank, Fin.ext_iff] using h

private theorem own_not_bank {r : ℕ} (k : Fin 17) : ∀ j : Fin r, bank j ≠ own k := fun j h => by
  simp [bank, own, Fin.ext_iff] at h; omega

private theorem own_free {r : ℕ} {s : Step r} (k : Fin 17) :
    ∀ j, j ≠ s.arg → bank j ≠ (own k : Fin (17 + r)) := fun j _ => own_not_bank k j

private theorem own_ne {r : ℕ} {k k' : Fin 17} (h : k ≠ k') : (own k : Fin (17 + r)) ≠ own k' :=
  fun e => h (by simpa [own, Fin.ext_iff] using e)

private theorem rEnd_ne_rPos {r : ℕ} : (rEnd : Fin (17 + r)) ≠ rPos := own_ne (by decide)

private theorem rOne_ne_rPos {r : ℕ} : (rOne : Fin (17 + r)) ≠ rPos := own_ne (by decide)

private theorem bank_ne_rPos {r : ℕ} (j : Fin r) : bank j ≠ (rPos : Fin (17 + r)) :=
  own_not_bank 14 j

private theorem bank_ne_rEnd {r : ℕ} (j : Fin r) : bank j ≠ (rEnd : Fin (17 + r)) :=
  own_not_bank 15 j

private theorem tl_not_own {r : ℕ} (k : Fin 17) (hk : 14 ≤ k.val) :
    ∀ j : Fin 14, (tl j : Fin (17 + r)) ≠ own k := fun j h => by
  simp [tl, own, Fin.ext_iff] at h; omega

private theorem tl_not_bank {r : ℕ} (i : Fin r) : ∀ j : Fin 14, tl j ≠ bank i := fun j h => by
  simp [tl, bank, Fin.ext_iff] at h; omega

private theorem tl_injective {r : ℕ} : (tl : Fin 14 → Fin (17 + r)).Injective :=
  fun i j h => by simpa [tl, Fin.ext_iff] using h

/-- One call of the step on the element at `rPos`, with the load charged. -/
private theorem visit_spec {r w c S len p a : ℕ} {σ : Type*} {g : σ → ℕ → σ}
    {R : σ → Data r → Prop} {Q : ℕ → Prop} {s : Step r} (hs : s.Spec w g R Q c S len) {b : σ}
    {x : Data (17 + r)} (hpos : x.regs rPos = p) (hm : x.mem p = a) (hb : R b (x.comap bank))
    (hQ : Q a) :
    ∃ y, ExecWithin w (visit s) x y (c + 1) ∧ R (g b a) (y.comap bank) ∧
      (∀ m, m < S ∨ S + len ≤ m → y.mem m = x.mem m) ∧
      ∀ k, y.regs (own k) = x.regs (own k) := by
  obtain ⟨y, hy, hres, hmem, hfr⟩ := hs.load_call bank_injective hpos hm hb hQ
  exact ⟨y, hy, hres, hmem, fun k => hfr _ (own_not_bank k)⟩

/-- The elements `xs` lie in the buffer at `O`, outside the step's scratch block. -/
private structure Buffer (S len O : ℕ) (xs : List ℕ) (m : ℕ → ℕ) : Prop where
  holds : ∀ q (h : q < xs.length), m (O + q) = xs[q]
  sep : S + len ≤ O ∨ O + xs.length ≤ S

private theorem Buffer.keep {S len O : ℕ} {xs : List ℕ} {m m' : ℕ → ℕ} (h : Buffer S len O xs m)
    (hm : ∀ a, a < S ∨ S + len ≤ a → m' a = m a) : Buffer S len O xs m' :=
  ⟨fun q hq => by rw [hm _ (by rcases h.sep with h | h <;> omega)]; exact h.holds q hq, h.sep⟩

private theorem foldlLoop_spec {r w c S len O : ℕ} {σ : Type*} {g : σ → ℕ → σ}
    {R : σ → Data r → Prop} {Q : ℕ → Prop} {s : Step r} (hs : s.Spec w g R Q c S len)
    {xs : List ℕ} (hQ : ∀ a ∈ xs, Q a) (hfit : Fits w (O + xs.length)) :
    ∀ j (x : Data (17 + r)) b, j ≤ xs.length → x.regs rPos = O + j →
      x.regs rEnd = O + xs.length → x.regs rOne = 1 → R b (x.comap bank) →
      Buffer S len O xs x.mem →
      ∃ y, ExecWithin w (foldlLoop s) x y ((xs.length - j) * (c + 4) + 2) ∧
        R ((xs.drop j).foldl g b) (y.comap bank) ∧
        ∀ m, m < S ∨ S + len ≤ m → y.mem m = x.mem m := by
  intro j x b hj
  induction h : xs.length - j generalizing j x b with
  | zero =>
    intro hpos hend _ hb _
    have hjn : j = xs.length := by omega
    subst hjn
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), by simpa using hb, fun _ _ => rfl⟩
    simp [Cond.holds_lt, hpos, hend]
  | succ k ih =>
    intro hpos hend hone hb hbuf
    have hj' : j < xs.length := by omega
    obtain ⟨y₁, h₁, hres₁, hm₁, ho₁⟩ := visit_spec hs hpos (hbuf.holds j hj') hb
      (hQ _ (List.getElem_mem hj'))
    have p₁ : y₁.regs rPos = O + j := (ho₁ 14).trans hpos
    have o₁ : y₁.regs rOne = 1 := (ho₁ 16).trans hone
    have fj : Fits w (O + j + 1) := hfit.of_le (by omega)
    have hinc : ExecWithin w (ram[ rPos ← rPos + rOne ]) y₁ (y₁.set rPos (O + j + 1)) 1 := by
      wram_exec [p₁, o₁]
    have e₂ : (y₁.set rPos (O + j + 1)).regs rEnd = O + xs.length := by
      rw [Data.set_regs, Function.update_of_ne rEnd_ne_rPos]; exact (ho₁ 15).trans hend
    have o₂ : (y₁.set rPos (O + j + 1)).regs rOne = 1 := by
      rw [Data.set_regs, Function.update_of_ne rOne_ne_rPos]; exact o₁
    obtain ⟨z, hz, hres, hmz⟩ := ih (j + 1) (y₁.set rPos (O + j + 1)) (g b xs[j]) (by omega)
      (by omega) (by wram_simp; omega) e₂ o₂ (hs.set hres₁ (own_free 14) _) (hbuf.keep hm₁)
    refine ⟨z, ((h₁.seq hinc).loop_iter (by simp [Cond.holds_lt, hpos, hend]; omega) hz).mono
      (by rw [Nat.succ_mul]; omega), ?_,
      fun m hm => by rw [hmz m hm]; exact hm₁ m hm⟩
    rwa [List.drop_eq_getElem_cons hj', List.foldl_cons]

private theorem foldrLoop_spec {r w c S len O : ℕ} {σ : Type*} {g : σ → ℕ → σ}
    {R : σ → Data r → Prop} {Q : ℕ → Prop} {s : Step r} (hs : s.Spec w g R Q c S len)
    {xs : List ℕ} (hQ : ∀ a ∈ xs, Q a) (hfit : Fits w (O + xs.length)) :
    ∀ j (x : Data (17 + r)) b, j ≤ xs.length → x.regs rPos = O + j → x.regs rEnd = O →
      x.regs rOne = 1 → R b (x.comap bank) → Buffer S len O xs x.mem →
      ∃ y, ExecWithin w (foldrLoop s) x y (j * (c + 4) + 2) ∧
        R ((xs.take j).reverse.foldl g b) (y.comap bank) ∧
        ∀ m, m < S ∨ S + len ≤ m → y.mem m = x.mem m := by
  intro j
  induction j with
  | zero =>
    intro x b _ hpos hend _ hb _
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), by simpa using hb, fun _ _ => rfl⟩
    simp [Cond.holds_lt, hpos, hend]
  | succ k ih =>
    intro x b hk hpos hend hone hb hbuf
    have hk' : k < xs.length := by omega
    have hdec : ExecWithin w (ram[ rPos ← rPos - rOne ]) x (x.set rPos (O + k)) 1 := by
      have : O + (k + 1) - 1 = O + k := by omega
      have fk : Fits w (O + k) := hfit.of_le (by omega)
      wram_exec [hpos, hone, this, fk]
    have p₁ : (x.set rPos (O + k)).regs rPos = O + k := by wram_simp
    obtain ⟨y, hy, hres, hm, ho⟩ := visit_spec hs p₁ (hbuf.holds k hk') (hs.set hb (own_free 14) _)
      (hQ _ (List.getElem_mem hk'))
    have e₂ : y.regs rEnd = O := (ho 15).trans (by
      change (x.set rPos (O + k)).regs rEnd = O
      rw [Data.set_regs, Function.update_of_ne rEnd_ne_rPos]; exact hend)
    have o₂ : y.regs rOne = 1 := (ho 16).trans (by
      change (x.set rPos (O + k)).regs rOne = 1
      rw [Data.set_regs, Function.update_of_ne rOne_ne_rPos]; exact hone)
    obtain ⟨z, hz, hres', hmz⟩ := ih y (g b xs[k]) (by omega) ((ho 14).trans p₁) e₂ o₂ hres
      (hbuf.keep hm)
    refine ⟨z, ((hdec.seq hy).loop_iter (by simp [Cond.holds_lt, hpos, hend]) hz).mono
      (by rw [Nat.succ_mul]; omega), ?_, fun m hm' => by rw [hmz m hm', hm m hm']; rfl⟩
    rw [List.take_succ_eq_append_getElem hk', List.reverse_append]
    simpa using hres'

/-- The traversal writes `t.toList` to the buffer and leaves the other banks alone. -/
private theorem toList_phase {r w L S₀ O a : ℕ} {t : Rope ℕ} {x : Data (17 + r)} (hLS : L ≤ S₀)
    (hSO : S₀ + t.structuralHeight + 1 ≤ O) (hfit : Fits w (O + t.toList.length))
    (he : Encodes L x.mem a t) (hcur : x.regs rCur = a) (hstack : x.regs rStack = S₀)
    (hout : x.regs rOut = O) :
    ∃ y, ExecWithin w (toListCode.rename tl) x y (21 * records t + 7 * t.toList.length + 10) ∧
      y.regs rOut = O + t.toList.length ∧ Buffer 0 0 O t.toList y.mem ∧
      (∀ m, m < S₀ ∨ S₀ + t.structuralHeight + 1 ≤ m ∧ m < O ∨ O + t.toList.length ≤ m →
        y.mem m = x.mem m) ∧ ∀ i, (∀ j, tl j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨hout', hw, hfr⟩, hregs⟩ := ExecWithin.rename_post tl_injective
    (toListCode_spec (x := x.comap tl) hLS hSO hfit he hcur hstack hout)
  exact ⟨y, hy, hout', ⟨hw, .inl (by omega)⟩, hfr, hregs⟩

/-- The step's state survives the traversal when the step's block avoids the stack and the
buffer. -/
private theorem Step.Spec.of_toList {r w c S len S₀ h O n : ℕ} {σ : Type*} {g : σ → ℕ → σ}
    {R : σ → Data r → Prop} {Q : ℕ → Prop} {s : Step r} (hs : s.Spec w g R Q c S len) {b : σ}
    {x y : Data (17 + r)} (hb : R b (x.comap bank)) (hSO : S₀ + h + 1 ≤ O)
    (hsep : S + len ≤ O ∨ O + n ≤ S) (hstk : S + len ≤ S₀ ∨ S₀ + h + 1 ≤ S)
    (hr : ∀ i, y.regs (bank i) = x.regs (bank i))
    (hm : ∀ m, m < S₀ ∨ S₀ + h + 1 ≤ m ∧ m < O ∨ O + n ≤ m → y.mem m = x.mem m) :
    R b (y.comap bank) :=
  hs.frame hb hr fun m h₁ h₂ => hm m (by omega)

/-- On any encoded rope whose elements satisfy `Q`, `foldlCode s` moves the step's state from `z`
to `t.foldl g z` within `21 * records t + (c + 11) * t.toList.length + 15` instructions. -/
theorem foldlCode_spec {r w c S len L S₀ O a : ℕ} {σ : Type*} {g : σ → ℕ → σ}
    {R : σ → Data r → Prop} {Q : ℕ → Prop} {z : σ} {s : Step r} {t : Rope ℕ}
    {x : Data (17 + r)} (hs : s.Spec w g R Q c S len) (hLS : L ≤ S₀)
    (hSO : S₀ + t.structuralHeight + 1 ≤ O) (hfit : Fits w (O + t.toList.length))
    (hsep : S + len ≤ O ∨ O + t.toList.length ≤ S)
    (hstk : S + len ≤ S₀ ∨ S₀ + t.structuralHeight + 1 ≤ S) (he : Encodes L x.mem a t)
    (hQ : ∀ v ∈ t.toList, Q v) (hcur : x.regs rCur = a) (hstack : x.regs rStack = S₀)
    (hout : x.regs rOut = O) (hz : R z (x.comap bank)) :
    ∃ y, ExecWithin w (foldlCode s) x y (21 * records t + (c + 11) * t.toList.length + 15) ∧
      R (t.foldl g z) (y.comap bank) ∧
      ∀ m, (m < S₀ ∨ S₀ + t.structuralHeight + 1 ≤ m ∧ m < O ∨ O + t.toList.length ≤ m) →
        (m < S ∨ S + len ≤ m) → y.mem m = x.mem m := by
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fO : Fits w O := hfit.of_le (by omega)
  wram_exec [foldlCode, hout]
  wram_call (toList_phase (x := x.set rPos O) hLS hSO hfit he (by wram_simp [hcur])
    (by wram_simp [hstack]) (by wram_simp [hout])) with y₁ ⟨hout₁, hbuf, hfr₁, hr₁⟩
  have p₁ : y₁.regs rPos = O := (hr₁ rPos (tl_not_own 14 (by decide))).trans (by wram_simp)
  have z₁ : R z (y₁.comap bank) := hs.of_toList (hs.set hz (own_free 14) O) hSO hsep hstk
    (fun i => hr₁ _ (tl_not_bank i)) hfr₁
  have fn : Fits w (O + t.toList.length) := hfit
  wram_exec [hout₁, fn]
  wram_call (foldlLoop_spec hs hQ hfit 0 _ z (by omega) (by wram_simp [p₁]) (by wram_simp)
    (by wram_simp) (hs.set (hs.set z₁ (own_free 15) _)
      (own_free 16) _) ⟨hbuf.holds, hsep⟩) with y ⟨hres, hm⟩
  have hc := Nat.mul_comm t.toList.length (c + 4)
  have hc' : (c + 11) * t.toList.length = (c + 4) * t.toList.length + 7 * t.toList.length := by
    rw [show c + 11 = (c + 4) + 7 by omega, Nat.add_mul]
  refine ⟨by rw [Nat.sub_zero] at *; omega, by rwa [foldl_eq], fun m h₁ h₂ => ?_⟩
  rw [hm m h₂]
  exact hfr₁ m h₁

/-- On any encoded rope whose elements satisfy `Q`, `foldrCode s` moves the step's state from `z`
to `t.foldr (fun a b => g b a) z` within the same bound as `foldlCode_spec`. -/
theorem foldrCode_spec {r w c S len L S₀ O a : ℕ} {σ : Type*} {g : σ → ℕ → σ}
    {R : σ → Data r → Prop} {Q : ℕ → Prop} {z : σ} {s : Step r} {t : Rope ℕ}
    {x : Data (17 + r)} (hs : s.Spec w g R Q c S len) (hLS : L ≤ S₀)
    (hSO : S₀ + t.structuralHeight + 1 ≤ O) (hfit : Fits w (O + t.toList.length))
    (hsep : S + len ≤ O ∨ O + t.toList.length ≤ S)
    (hstk : S + len ≤ S₀ ∨ S₀ + t.structuralHeight + 1 ≤ S) (he : Encodes L x.mem a t)
    (hQ : ∀ v ∈ t.toList, Q v) (hcur : x.regs rCur = a) (hstack : x.regs rStack = S₀)
    (hout : x.regs rOut = O) (hz : R z (x.comap bank)) :
    ∃ y, ExecWithin w (foldrCode s) x y (21 * records t + (c + 11) * t.toList.length + 15) ∧
      R (t.foldr (fun a b => g b a) z) (y.comap bank) ∧
      ∀ m, (m < S₀ ∨ S₀ + t.structuralHeight + 1 ≤ m ∧ m < O ∨ O + t.toList.length ≤ m) →
        (m < S ∨ S + len ≤ m) → y.mem m = x.mem m := by
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fO : Fits w O := hfit.of_le (by omega)
  wram_exec [foldrCode, hout]
  wram_call (toList_phase (x := x.set rEnd O) hLS hSO hfit he (by wram_simp [hcur])
    (by wram_simp [hstack]) (by wram_simp [hout])) with y₁ ⟨hout₁, hbuf, hfr₁, hr₁⟩
  have e₁ : y₁.regs rEnd = O := (hr₁ rEnd (tl_not_own 15 (by decide))).trans (by wram_simp)
  have z₁ : R z (y₁.comap bank) := hs.of_toList (hs.set hz (own_free 15) O) hSO hsep hstk
    (fun i => hr₁ _ (tl_not_bank i)) hfr₁
  have fn : Fits w (O + t.toList.length) := hfit
  wram_exec [hout₁, fn]
  wram_call (foldrLoop_spec hs hQ hfit t.toList.length _ z le_rfl (by wram_simp)
    (by wram_simp [e₁]) (by wram_simp) (hs.set (hs.set z₁ (own_free 14) _)
      (own_free 16) _)
    ⟨hbuf.holds, hsep⟩) with y ⟨hres, hm⟩
  have hc := Nat.mul_comm t.toList.length (c + 4)
  have hc' : (c + 11) * t.toList.length = (c + 4) * t.toList.length + 7 * t.toList.length := by
    rw [show c + 11 = (c + 4) + 7 by omega, Nat.add_mul]
  refine ⟨by omega, by rwa [foldr_eq, ← List.foldl_reverse, ← List.take_length (l := t.toList)],
    fun m h₁ h₂ => ?_⟩
  rw [hm m h₂]
  exact hfr₁ m h₁

end Cslib.DataStructure.Rope.WordRAM
