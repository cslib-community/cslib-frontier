/-
Copyright (c) 2026 Christian Reitwiessner, Ryan Anderson, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Ryan Anderson, Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Algorithms.WordRAM.Refuter4n.Evaluator
meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.Evaluator
import CslibFrontier.Foundations.Data.BitString.Parity
meta import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Tests for uniform framed Word-RAM evaluators

* `evalMany E`: a generic caller of a uniform framed evaluator `E`. It evaluates `f n` on `k`
  packed points stored at `[src, src + k)` and writes the results to `[dst, dst + k)`, through
  `FramedEvaluator.exec_loop`, within `k * (E.cost n + 7) + 4` instructions: every call charged.
  Memory outside the window and the output block is kept (`exec_evalMany`).
* `parityEvaluator`: one uniform evaluator for `Cslib.parity` across all lengths `n` by a
  shift-and-mask loop over the `n` bits of the packed point, with no workspace, at the widths
  `w ≥ n + 1`, within `6 n + 5` instructions.
* `windowEvaluator`: one uniform evaluator with a one-cell window that it writes before reading,
  with interpreter runs from a dirty window.
* Runs of the interpreter `Code.eval` on `parityCode` and on `evalMany parityEvaluator` for
  concrete points, with dirty memory and registers: results and instruction counts within the
  proved bounds.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nEvaluator

open Cslib Cslib.BitString Cslib.WordRAM Cslib.Algorithms.WordRAM.Refuter4n

variable {r : ℕ} {f : ∀ n, BooleanFunction n}

/-! ### A generic caller: evaluate `f n` on `k` stored points -/

/-- The caller's registers `r + 0, …, r + 5`: index, count, source base, destination base,
address scratch and the constant one. The evaluator runs in registers `0, …, r - 1`. -/
@[simp] abbrev cK (r : ℕ) : Fin (r + 6) := Fin.natAdd r 0
@[simp] abbrev cCnt (r : ℕ) : Fin (r + 6) := Fin.natAdd r 1
@[simp] abbrev cSrc (r : ℕ) : Fin (r + 6) := Fin.natAdd r 2
@[simp] abbrev cDst (r : ℕ) : Fin (r + 6) := Fin.natAdd r 3
@[simp] abbrev cA (r : ℕ) : Fin (r + 6) := Fin.natAdd r 4
@[simp] abbrev cOne (r : ℕ) : Fin (r + 6) := Fin.natAdd r 5

/-- The evaluator's bank in the caller. -/
abbrev bank (r : ℕ) : Fin r → Fin (r + 6) := Fin.castAdd 6

/-- Load point `k` into the evaluator's input register. -/
def evalPrep (E : FramedEvaluator f r) : Code .standard (r + 6) :=
  .seq (.op (.bin .add (cA r) (cSrc r) (cK r))) (.op (.load (bank r E.inp) (cA r)))

/-- Store the result at `dst + k` and advance `k`. -/
def evalCont (E : FramedEvaluator f r) : Code .standard (r + 6) :=
  .seq (.op (.bin .add (cA r) (cDst r) (cK r)))
    (.seq (.op (.store (cA r) (bank r E.out))) (.op (.bin .add (cK r) (cK r) (cOne r))))

/-- Evaluate `f n` on the `k` points at `[src, src + k)` into `[dst, dst + k)`. -/
def evalMany (E : FramedEvaluator f r) : Code .standard (r + 6) :=
  .seq (.seq (.op (.const (cK r) 0)) (.op (.const (cOne r) 1)))
    (.loop (.lt (cK r) (cCnt r)) (.seq (evalPrep E) (.seq (E.code.rename (bank r)) (evalCont E))))

@[simp] private theorem bank_ne (i : Fin r) (j : Fin 6) : bank r i ≠ Fin.natAdd r j :=
  fun h => by
    have := congrArg Fin.val h
    simp only [bank, Fin.val_castAdd, Fin.val_natAdd] at this
    omega

@[simp] private theorem ne_bank (i : Fin r) (j : Fin 6) : Fin.natAdd r j ≠ bank r i :=
  (bank_ne i j).symm

/-- **A generic caller charges every call.** Let the caller's data hold `k` in its count
register, `src` and `dst` in its base registers, `n` in the evaluator's length register and `b` in
the evaluator's base register, with the packed point `xs[j]` at `src + j`. If the source block,
the output block and the window `[b, b + space n)` are pairwise disjoint and all addresses fit,
then `evalMany E` writes `(f n xs[j]).toNat` at `dst + j` for every `j < k` within
`k * (E.cost n + 7) + 4` instructions, and keeps every cell outside the window and the output
block. -/
theorem exec_evalMany (E : FramedEvaluator f r) {n w b src dst : ℕ} (xs : List (BitString n))
    (s : Data (r + 6)) (hw : n + 1 ≤ w) (hcnt : s.regs (cCnt r) = xs.length)
    (hsrc : s.regs (cSrc r) = src) (hdst : s.regs (cDst r) = dst)
    (hlen : s.regs (bank r E.len) = n) (hb : s.regs (bank r E.base) = b)
    (hpts : ∀ (j : ℕ) (hj : j < xs.length), s.mem (src + j) = pointWord xs[j])
    (hfb : Fits w (b + E.space n)) (hfs : Fits w (src + xs.length))
    (hfd : Fits w (dst + xs.length))
    (hsw : ∀ j < xs.length, (src + j < b ∨ b + E.space n ≤ src + j))
    (hdw : ∀ j < xs.length, (dst + j < b ∨ b + E.space n ≤ dst + j))
    (hsd : ∀ i < xs.length, ∀ j < xs.length, dst + i ≠ src + j) :
    ∃ t, ExecWithin w (evalMany E) s t (xs.length * (E.cost n + 7) + 4) ∧
      (∀ (j : ℕ) (hj : j < xs.length), t.mem (dst + j) = (f n xs[j]).toNat) ∧
      ∀ a, (a < b ∨ b + E.space n ≤ a) → (a < dst ∨ dst + xs.length ≤ a) →
        t.mem a = s.mem a := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hib := E.inp_ne_base
  have hli := E.len_ne_inp
  let P (k : ℕ) (z : Data (r + 6)) : Prop :=
    z.regs (cCnt r) = xs.length ∧ z.regs (cSrc r) = src ∧ z.regs (cDst r) = dst ∧
      z.regs (cOne r) = 1 ∧ z.regs (bank r E.len) = n ∧ z.regs (bank r E.base) = b ∧
      (∀ (j : ℕ) (hj : j < xs.length), j < k → z.mem (dst + j) = (f n xs[j]).toNat) ∧
      ∀ a, (a < b ∨ b + E.space n ≤ a) → (a < dst ∨ dst + k ≤ a) → z.mem a = s.mem a
  -- setup
  let s₀ : Data (r + 6) := (s.set (cK r) 0).set (cOne r) 1
  have he₀ : ExecWithin (B := .standard) w
      (.seq (.op (.const (cK r) 0)) (.op (.const (cOne r) 1))) s s₀ 2 :=
    (Exec.const (fits_zero w)).within.seq (Exec.const h1).within
  have hk₀ : s₀.regs (cK r) = 0 := by simp [s₀]
  have hP₀ : P (s₀.regs (cK r)) s₀ := by
    rw [hk₀]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j _ hj => absurd hj (Nat.not_lt_zero j),
        fun a _ _ => rfl⟩ <;>
      simp [s₀, hcnt, hsrc, hdst, hlen, hb]
  have hstep (y : Data (r + 6)) (hy : P (y.regs (cK r)) y) (hlt : y.regs (cK r) < xs.length) :
      ∃ (a : Data (r + 6)) (x : BitString n), ExecWithin w (evalPrep E) y a 2 ∧
        Fits w (a.regs (bank r E.base) + E.space n) ∧ a.regs (bank r E.len) = n ∧
        a.regs (bank r E.inp) = pointWord x ∧
        ∀ t, E.CallPost (bank r) x a t → ∃ z, ExecWithin w (evalCont E) t z 3 ∧
          P (y.regs (cK r) + 1) z ∧ z.regs (cK r) = y.regs (cK r) + 1 := by
    obtain ⟨hyc, hys, hyd, hyo, hyl, hyb, hyres, hyfr⟩ := hy
    obtain ⟨k, hk⟩ : ∃ k, y.regs (cK r) = k := ⟨_, rfl⟩
    rw [hk] at hlt hyres hyfr ⊢
    have hsrcf : Fits w (y.regs (cSrc r) + y.regs (cK r)) := by
      rw [hys, hk]; exact hfs.of_le (by omega)
    have hsk : y.mem (src + k) = pointWord xs[k] := by
      rw [hyfr _ (hsw k hlt) ?_, hpts k hlt]
      by_contra hc
      exact hsd (src + k - dst) (by omega) k hlt (by omega)
    refine ⟨_, xs[k], ((Exec.bin hsrcf).within.seq Exec.load.within), ?_, ?_, ?_, ?_⟩
    · simpa [Function.update_apply, Ne.symm hib, hyb] using hfb
    · simp [hli, hyl]
    · simp [hys, hk, hsk]
    intro t ⟨⟨hout, hlen', _, hbase, hmem⟩, hregs⟩
    simp only [Data.comap_regs, Data.comap_mem] at hout hlen' hbase hmem
    replace hmem := Modifies.block_iff.1 hmem
    have hta (i : Fin 6) (hi : i ≠ 4) : t.regs (Fin.natAdd r i) = y.regs (Fin.natAdd r i) := by
      rw [hregs _ fun j => bank_ne j i]
      simp [hi]
    have htl : t.regs (bank r E.len) = n := by
      rw [hlen']
      simpa [Function.update_apply, hli] using hyl
    have htb : t.regs (bank r E.base) = b := by
      rw [hbase]
      simpa [Function.update_apply, Ne.symm hib] using hyb
    have htm : ∀ a, (a < b ∨ b + E.space n ≤ a) → t.mem a = y.mem a := fun a ha => by
      rw [hmem a (by simpa [Function.update_apply, Ne.symm hib, hyb] using ha)]
      rfl
    have htd : t.regs (cDst r) = dst := (hta 3 (by decide)).trans hyd
    have htk : t.regs (cK r) = k := (hta 0 (by decide)).trans hk
    have hto : t.regs (cOne r) = 1 := (hta 5 (by decide)).trans hyo
    have htc : t.regs (cCnt r) = xs.length := (hta 1 (by decide)).trans hyc
    have hts : t.regs (cSrc r) = src := (hta 2 (by decide)).trans hys
    have hdk : Fits w (t.regs (cDst r) + t.regs (cK r)) := by
      rw [htd, htk]; exact hfd.of_le (by omega)
    have hk1 : Fits w (k + 1) := hfs.of_le (by omega)
    refine ⟨_, (Exec.bin hdk).within.seq (Exec.store.within.seq (Exec.bin ?_).within),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj hjk => ?_, fun a ha had => ?_⟩, ?_⟩
    · simpa [Function.update_apply, htk, hto] using hk1
    · simpa [Function.update_apply] using htc
    · simpa [Function.update_apply] using hts
    · simpa [Function.update_apply] using htd
    · simpa [Function.update_apply] using hto
    · simpa [Function.update_apply] using htl
    · simpa [Function.update_apply] using htb
    · simp only [Data.set_mem, Data.write_mem, Data.set_regs, Function.update_self, cA,
        BinOp.eval, htd, htk]
      by_cases hjk' : j = k
      · subst hjk'
        simpa [Function.update_apply] using hout
      · rw [Function.update_of_ne (by omega), htm _ (hdw j hj), hyres j hj (by omega)]
    · simp only [Data.set_mem, Data.write_mem, Data.set_regs, Function.update_self, cA,
        BinOp.eval, htd, htk]
      rw [Function.update_of_ne (by omega), htm a ha, hyfr a ha (by omega)]
    · simp [htk, hto]
  obtain ⟨y, hy, hP, -⟩ := E.exec_loop (g := bank r) (Fin.castAdd_injective r 6) hw
    (tPrep := 2) (tCont := 3) (index := cK r) (limit := cCnt r) (prep := evalPrep E)
    (cont := evalCont E) P (fun y hy => hy.1) hstep (by rw [hk₀]; omega) hP₀
  obtain ⟨-, -, -, -, -, -, hres, hfr⟩ := hP
  refine ⟨y, (he₀.seq hy).mono (le_of_eq ?_), fun j hj => hres j hj hj, hfr⟩
  rw [hk₀, Nat.sub_zero]
  ring

/-! ### The uniform parity instance -/

section Parity

/-- Input register: the packed point. -/
private abbrev pInp : Fin 7 := 0
/-- Workspace base register (unused: the parity code has no workspace). -/
private abbrev pBase : Fin 7 := 1
/-- Result register: the running parity. -/
private abbrev pOut : Fin 7 := 2
/-- Bit counter. -/
private abbrev pI : Fin 7 := 3
/-- Bit count `n` (length register). -/
private abbrev pLim : Fin 7 := 4
/-- Scratch register. -/
private abbrev pT : Fin 7 := 5
/-- Constant one. -/
private abbrev pOne : Fin 7 := 6

/-- One loop iteration: exclusive-or bit `i` of the input into the result. -/
private def parityBody : Code .standard 7 := ram[
  pT ← pInp >>> pI; pT ← pT &&& pOne; pOut ← pOut ^^^ pT; pI ← pI + pOne ]

/-- The uniform parity evaluator's program: the exclusive or of bits `0, …, pLim - 1` of register
`0` into register `2`, with registers `3, 5, 6` as scratch. -/
def parityCode : Code .standard 7 :=
  .seq (ram[ pOut ← #0; pI ← #0; pOne ← #1 ]) (.loop (.lt pI pLim) parityBody)

private theorem toNat_xor (a b : Bool) : a.toNat ^^^ b.toNat = (a ^^ b).toNat := by
  cases a <;> cases b <;> rfl

private theorem exec_parityBody {w : ℕ} (y : Data 7) (hone : y.regs pOne = 1)
    (hi : Fits w (y.regs pI + 1)) (hinp : Fits w (y.regs pInp)) (h1 : Fits w 1) (b : Bool)
    (hout : y.regs pOut = b.toNat) :
    ∃ z, ExecWithin w parityBody y z 4 ∧ z.mem = y.mem ∧
      z.regs pI = y.regs pI + 1 ∧
      z.regs pOut = (b ^^ (y.regs pInp).testBit (y.regs pI)).toNat ∧
      z.regs pInp = y.regs pInp ∧ z.regs pBase = y.regs pBase ∧ z.regs pLim = y.regs pLim ∧
      z.regs pOne = y.regs pOne := by
  have hs : Fits w (y.regs pInp >>> y.regs pI) := hinp.of_le (Nat.shiftRight_le _ _)
  have hb : ∀ c : Bool, Fits w c.toNat := fun c => h1.of_le (Bool.toNat_le c)
  refine WP.exists_execWithin ?_
  unfold parityBody
  wram_exec [hone, hout, hs, hi, Nat.shiftRight_and_one, toNat_xor, hb]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp⟩

/-- **The uniform parity evaluator's certificate.** At every length `n` and width `w ≥ n + 1`, from
any data with `n` in register `4` and the packed point `pointWord x` in register `0`, `parityCode`
leaves `(parity n x).toNat` in register `2` within `6 n + 5` instructions, keeps registers `0`,
`1` and `4`, and keeps all memory. -/
private theorem exec_parityCode {n w : ℕ} (x : BitString n) (s : Data 7) (hw : n + 1 ≤ w)
    (hlen : s.regs 4 = n) (hx : s.regs 0 = pointWord x) :
    ∃ t, ExecWithin w parityCode s t (6 * n + 5) ∧ t.regs 2 = (parity n x).toNat ∧
      t.regs 4 = s.regs 4 ∧ t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.mem = s.mem := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hn : Fits w n := (fits_self w).of_le (by omega)
  have hinp : Fits w (s.regs pInp) := hx ▸ Fits.mono (equivFin n x).isLt (by omega)
  let P (k : ℕ) (z : Data 7) : Prop :=
    z.regs pInp = s.regs pInp ∧ z.regs pBase = s.regs pBase ∧ z.regs pLim = n ∧
      z.regs pOne = 1 ∧ z.mem = s.mem ∧
        z.regs pOut = (wordParity ((List.ofFn x).take k)).toNat
  have hbody (y : Data 7) (hy : P (y.regs pI) y) (hlt : y.regs pI < n) :
      ∃ z, ExecWithin w parityBody y z 4 ∧ P (y.regs pI + 1) z ∧
        z.regs pI = y.regs pI + 1 := by
    obtain ⟨hyi, hyb, hyl, hyo, hym, hyout⟩ := hy
    obtain ⟨z, he, hzm, hzi, hzout, hzinp, hzb, hzl, hzo⟩ := exec_parityBody y hyo
      (hn.of_le (by omega)) (hyi ▸ hinp) h1 _ hyout
    refine ⟨z, he, ⟨hzinp.trans hyi, hzb.trans hyb, hzl.trans hyl, hzo.trans hyo,
      hzm.trans hym, ?_⟩, hzi⟩
    rw [hzout, hyi, hx, testBit_equivFin x ⟨_, hlt⟩, List.take_add_one, List.getElem?_ofFn,
      wordParity_eq_sum, wordParity_eq_sum, List.sum_append]
    simp [hlt, Bool.add_eq_xor]
  refine WP.exists_execWithin ?_
  unfold parityCode
  wram_exec [h1]
  wram_call (ExecWithin.loop_count P (fun _ ⟨_, _, hl, _⟩ => hl) hbody (by wram_simp; omega)
    ⟨by wram_simp, by wram_simp, by wram_simp [hlen], by wram_simp, by wram_simp,
      by wram_simp; simp⟩)
    with z ⟨⟨hzi, hzb, hzl, -, hzm, hzout⟩, -⟩
  refine ⟨by wram_simp; omega, ?_, hzl.trans hlen.symm, hzi, hzb, hzm⟩
  rw [hzout, List.take_of_length_le (by simp), wordParity_ofFn]
  rfl

/-- **The uniform parity evaluator**: `parityCode` as a uniform framed evaluator for `Cslib.parity`,
with the length in register `4`, the point in register `0`, the (unused) base in register `1`, the
result in register `2`, no workspace, at widths `w ≥ n + 1`, within `6 n + 5` instructions per
call. -/
def parityEvaluator : FramedEvaluator parity 7 where
  code := parityCode
  len := 4
  inp := 0
  base := 1
  out := 2
  space _ := 0
  cost n := 6 * n + 5
  len_ne_inp := by decide
  len_ne_base := by decide
  inp_ne_base := by decide
  space_le_cost _ := Nat.zero_le _
  exec x s hw _ hlen hx := by
    obtain ⟨t, ht, hout, hlen', hinp, hbase, hmem⟩ := exec_parityCode x s hw hlen hx
    exact ⟨t, ht, ⟨hout, hlen', hinp, hbase, hmem ▸ Modifies.refl _ _⟩⟩

end Parity

/-! ### An evaluator with a workspace

`windowEvaluator` reads bit `0` of a point (or `false` when `n = 0`) through its one-cell window:
it stores the packed point at the base address, loads it back and masks it. It writes its window
before reading it, so the dirty window contents never matter, and it keeps every other cell. -/

/-- The family `x ↦ x 0` for `n > 0` and `false` for `n = 0`. -/
def firstBit : ∀ n, BooleanFunction n
  | 0, _ => false
  | _ + 1, x => x 0

/-- The window evaluator's program on registers `0` (point), `1` (base), `2` (result), `3`
(constant one) and `4` (length, unused). -/
def windowCode : Code .standard 5 :=
  .seq (.op (.const 3 1)) (.seq (.op (.store 1 0)) (.seq (.op (.load 2 1)) (.op (.bin .and 2 2 3))))

/-- The window evaluator's certificate: at every length `n` and width `w ≥ n + 1`, from any data
with the packed point in register `0`, `windowCode` leaves `(firstBit n x).toNat` in register `2`
within four instructions, keeps registers `0`, `1` and `4`, and keeps every cell but the one at the
base. -/
theorem exec_windowCode {n w : ℕ} (x : BitString n) (s : Data 5) (hw : n + 1 ≤ w)
    (hx : s.regs 0 = pointWord x) :
    ∃ t, ExecWithin w windowCode s t 4 ∧ EvalPost (firstBit n) 4 0 1 2 1 x s t := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hbit : pointWord x &&& 1 = (firstBit n x).toNat := by
    cases n with
    | zero =>
      have h0 : pointWord x < 1 := (equivFin 0 x).isLt
      have : pointWord x = 0 := by omega
      simp [firstBit]
    | succ m =>
      rw [← Nat.shiftRight_zero (n := pointWord x), Nat.shiftRight_and_one]
      exact congrArg Bool.toNat (testBit_equivFin x 0)
  refine ⟨_, (Exec.const h1).within.seq (Exec.store.within.seq (Exec.load.within.seq
    (Exec.bin (h1.of_le Nat.and_le_right)).within)),
    ⟨?_, ?_, ?_, ?_, Modifies.block_iff.2 fun a ha => ?_⟩⟩
  · simp [hx, hbit, BinOp.eval]
  · simp
  · simp
  · simp
  · dsimp only at ha
    have hne : a ≠ s.regs 1 := by omega
    simp [hne]

/-- The window evaluator: `firstBit`, a one-cell window, four instructions. -/
def windowEvaluator : FramedEvaluator firstBit 5 where
  code := windowCode
  len := 4
  inp := 0
  base := 1
  out := 2
  space _ := 1
  cost _ := 4
  len_ne_inp := by decide
  len_ne_base := by decide
  inp_ne_base := by decide
  space_le_cost _ := by decide
  exec x s hw _ _ hx := exec_windowCode x s hw hx

/-- A point of `BitString n` from the low bits of `v`. -/
def ofWord (n v : ℕ) : BitString n := fun i => v.testBit i

/-- Dirty data: the packed point `v` in register `0`, base `20` in register `1`, length `n` in
register `4`, junk elsewhere. -/
def dirty (n v : ℕ) : Data 7 :=
  ⟨fun i => if i = 0 then v else if i = 1 then 20 else if i = 4 then n else 17 * i.val + 3,
    fun a => 7 * a + 1⟩

/-- Run `parityCode` at width `n + 1` on `ofWord n v`: the result is the parity, registers `0`,
`1` and `4` are kept, memory is kept at a few addresses, and the count is within `6 n + 5`. -/
def parityOk (n v : ℕ) : Bool :=
  let x := ofWord n v
  match parityCode.eval (n + 1) 1000 (dirty n (pointWord x)) with
  | some (y, t) =>
    y.regs 2 == (parity n x).toNat && y.regs 0 == pointWord x && y.regs 1 == 20 &&
      y.regs 4 == n && ((List.range 30).all fun a => y.mem a == 7 * a + 1) && t ≤ 6 * n + 5
  | none => false

#guard (List.range 2).all (parityOk 0)
#guard (List.range 8).all (parityOk 3)
#guard (List.range 64).all (parityOk 6)

/-- Caller data for `evalMany parityEvaluator`: `k` points from `vs` at `src = 40`, output at
`dst = 60`, length `n` in register `4`, base `0`, junk elsewhere. -/
def callerData (n : ℕ) (vs : List ℕ) : Data 13 :=
  ⟨fun i => if i = 8 then vs.length else if i = 9 then 40 else if i = 10 then 60
      else if i = 4 then n else if i = 1 then 0 else 5 * i.val + 2,
    fun a => if 40 ≤ a ∧ a < 40 + vs.length then pointWord (ofWord n (vs.getD (a - 40) 0))
      else 3 * a + 11⟩

/-- Run `evalMany parityEvaluator` at width `12`: every output is the parity of its point,
memory outside the output block is kept, and the count is within `k * (cost n + 7) + 4`. -/
def manyOk (n : ℕ) (vs : List ℕ) : Bool :=
  let s := callerData n vs
  match (evalMany parityEvaluator).eval 12 1000 s with
  | some (y, t) =>
    ((List.range vs.length).all fun j =>
        y.mem (60 + j) == (parity n (ofWord n (vs.getD j 0))).toNat) &&
      ((List.range 100).all fun a => (60 ≤ a ∧ a < 60 + vs.length) || y.mem a == s.mem a) &&
      t ≤ vs.length * (parityEvaluator.cost n + 7) + 4
  | none => false

#guard manyOk 3 []
#guard manyOk 3 [0, 1, 2, 3, 4, 5, 6, 7]
#guard manyOk 5 [31, 17, 8, 0, 21]

/-- Caller data for `evalMany windowEvaluator`: one-bit points `vs` at `src = 40`, output at
`dst = 60`, length `1` in register `4`, window base `30`, junk elsewhere (the window cell
included). -/
def windowCallerData (vs : List ℕ) : Data 11 :=
  ⟨fun i => if i = 6 then vs.length else if i = 7 then 40 else if i = 8 then 60
      else if i = 4 then 1 else if i = 1 then 30 else 5 * i.val + 2,
    fun a => if 40 ≤ a ∧ a < 40 + vs.length then vs.getD (a - 40) 0 % 2 else 3 * a + 11⟩

/-- Run `evalMany windowEvaluator` at width `8`: every output is the point's bit, memory outside
the window cell `30` and the output block is kept, and the count is within `k * 11 + 4`. -/
def windowManyOk (vs : List ℕ) : Bool :=
  let s := windowCallerData vs
  match (evalMany windowEvaluator).eval 8 1000 s with
  | some (y, t) =>
    ((List.range vs.length).all fun j => y.mem (60 + j) == vs.getD j 0 % 2) &&
      ((List.range 100).all fun a =>
        a == 30 || (60 ≤ a ∧ a < 60 + vs.length) || y.mem a == s.mem a) &&
      t ≤ vs.length * (windowEvaluator.cost 1 + 7) + 4
  | none => false

#guard windowManyOk [1, 0, 1, 1]
#guard windowManyOk []

end CslibFrontierTests.Refuter4nEvaluator
