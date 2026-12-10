/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Producer
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBox.Pointer.Exec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.InputSpec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Prepare
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBox.Width
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.InputLevel
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native prepared-record box products via physical pointer gather

Scalar preparation (`prepare`) decodes a selected Exact Triangle record, writes the five scalar
header words, and applies the sixteen-instruction threshold patch (`patchInput`) replacing the
level (`21 * m`), length and appended threshold (`m / 9`) without copying raw matrices or query
coordinates. `invoke` delivers physical source pointers to `PointerBoxProduct.program`, which
gathers the external matrices and interleaved queries directly into its computed protected
snapshot.

## Main definitions

* `RecordBoxProduct.patchInput`: sixteen-instruction level, length and threshold patch.
* `RecordBoxProduct.prepare`: record decoding, logarithm, header initialization and threshold patch.
* `RecordBoxProduct.invoke`: physical pointer delivery, pointer-gather box call and result copy.
* `RecordBoxProduct.program`: complete per-record preparation, patch and native box product call.
* `RecordBoxProduct.timeBound`: conservative per-record charge envelope retained by callers.
* `RecordBoxProduct.gatherTimeBound`: per-record gather allowance covering `prepare` and `invoke`.
* `RecordBoxProduct.backend`: `RecordProduct.RecordBackend` instance at tensor level `21 * m`.

## Main results

* `RecordBoxProduct.program_fixed`: constant code size and physical-width independence.
* `RecordBoxProduct.gatherTimeBound_le_timeBound`: `gatherTimeBound` is bounded by `timeBound`.
* `RecordBoxProduct.exec`: per-record execution from descriptor and source-span premises.
* `RecordBoxProduct.thin_timeBound`: finite `D^(-8/125)` saving at `m = 9 * k`.
* `RecordBoxProduct.exec_of_output`: occupied record execution from a genuine `Instances.Output`.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordBoxProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open RecordProduct

namespace PatchReg
/-- Scratch slot holding the new level multiplier. -/
abbrev factor : Fin 320 := 84
/-- Scratch slot holding the threshold divisor. -/
abbrev divisor : Fin 320 := 85
end PatchReg

/-- Rewrite the actual level and length headers, and store the ordinary threshold. -/
@[expose] def patchInput : Code .standard 320 := ram[
  Reg.one ← #1; Reg.two ← #2; PatchReg.divisor ← #9; PatchReg.factor ← #21;
  Reg.address ← Reg.base + Reg.two; Reg.depth ← *Reg.address;
  Reg.level ← Reg.depth * PatchReg.factor;
  Reg.address ← Reg.base + Reg.one; *Reg.address ← Reg.level;
  Reg.address ← Reg.base; Reg.payloadLength ← *Reg.address;
  Reg.payloadLength ← Reg.payloadLength + Reg.one; *Reg.address ← Reg.payloadLength;
  Reg.address ← Reg.base + Reg.payloadLength;
  Reg.depth ← Reg.depth / PatchReg.divisor; *Reg.address ← Reg.depth ]

private theorem patchInput_preserves : ∀ j : Fin 320, j.val < 65 → patchInput.Preserves j := by
  decide +kernel

/-- The patch executes sixteen instructions and writes exactly three original words. -/
theorem exec_patchInput {W b m I : ℕ} (x : Data 320)
    (hb : x.regs Reg.base = b) (hm : x.mem (b + 2) = m)
    (hlen : x.mem b = I - 1) (hI : 5 ≤ I)
    (hfit : Fits W (b + I + 21 * m + 32)) :
    ∃ y, ExecWithin W patchInput x y 16 ∧
      y.mem = Function.update (Function.update (Function.update x.mem (b + 1) (21 * m))
        b I) (b + I) (m / 9) ∧
      y.regs Reg.base = b ∧
      ∀ j : Fin 320, j.val < 65 → y.regs j = x.regs j := by
  refine WP.exists_execWithin_preserves (fun j hj => patchInput_preserves j hj) ?_
  wram_exec [patchInput, hb, hm, hlen, show I - 1 + 1 = I by omega, show b ≠ b + 1 by omega]
  refine fun hpres => ⟨?_, by wram_simp [hb], hpres⟩
  change Function.update (Function.update (Function.update x.mem (b + 1) (m * 21))
    b I) (b + I) (m / 9) = _
  rw [Nat.mul_comm m 21]

/-- Patched memory realizes the complete new input, including the appended threshold. -/
theorem patch_input_readback {b m n : ℕ}
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) (x : Data 320)
    (hin : ∀ a, a < QueriedProduct.inputEnd m n qs.length → x.mem (b + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a)
    (a : ℕ) (ha : a < QueriedProduct.inputEnd m n qs.length + 1) :
    (Function.update (Function.update (Function.update x.mem (b + 1) (21 * m))
        b (QueriedProduct.inputEnd m n qs.length))
      (b + QueriedProduct.inputEnd m n qs.length) (m / 9)) (b + a) =
        (State.init (BoxProduct.input true (21 * m) (m / 9) X Y qs) : State 160).data.mem a := by
  have hI : 5 ≤ QueriedProduct.inputEnd m n qs.length := by unfold QueriedProduct.inputEnd; omega
  by_cases he : a = QueriedProduct.inputEnd m n qs.length
  · rw [he, Function.update_self, BoxProduct.input_threshold]
  · rw [Function.update_of_ne (by omega)]
    by_cases h0 : a = 0
    · simp only [h0, Nat.add_zero, Function.update_self, State.init, Data.init_mem_zero,
        BoxProduct.input_length]
    · rw [Function.update_of_ne (by omega)]
      by_cases h1 : a = 1
      · rw [h1, Function.update_self]
        rfl
      · rw [Function.update_of_ne (by omega), hin a (by omega)]
        exact (QueriedProduct.input_change_level true (19 * m) (21 * m) X Y qs a h1).trans
          (BoxProduct.input_prefix true X Y qs a (by omega) (by omega)).symm

/-- Read and decode an actual record, then initialize only the scalar header and threshold. -/
@[expose] def prepare : Code .standard 320 :=
  .seq readRecord (.seq logarithm (.seq writeHeader patchInput))

/-- Actual pointer preparation has no matrix or coordinate copying stage. -/
theorem exec_prepare {W b m n i out rho piece s t q : ℕ}
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) (x : Data 320)
    (hD : x.mem 1 = D m) (hn : x.mem 3 = n)
    (hi : x.regs Reg.ordinal = i) (hout : x.regs 39 = out) (hb : x.regs 42 = b)
    (hrec : out + i * (6 + 2 * (n * D m)) + 6 ≤ b)
    (hrecord : (Block.mk (out + i * (6 + 2 * (n * D m))) 6).Realizes x.mem
      ![rho, piece, q, qs.length, s, t])
    (hfit : Fits W (2 * b + 2 * (n * D m) + 2 * qs.length + 20 * m + D m + n + 256)) :
    ∃ y, ExecWithin W prepare x y (8 * m + 64) ∧
      y.regs Reg.base = b ∧ y.regs Reg.left = s ∧ y.regs Reg.right = t ∧
      y.regs Reg.queries = q ∧
      (∀ a < 5, y.mem (b + a) =
        (State.init (BoxProduct.input true (21 * m) (m / 9) X Y qs) : State 160).data.mem a) ∧
      y.mem (b + QueriedProduct.inputEnd m n qs.length) = m / 9 ∧
      (∀ a, a < b ∨ b + QueriedProduct.inputEnd m n qs.length + 1 ≤ a →
        y.mem a = x.mem a) ∧
      ∀ j : Fin 320, j.val < 65 → y.regs j = x.regs j := by
  obtain ⟨h, hrun, hhead, hb', _, _, hs, ht, hq, hframe, hregs⟩ :=
    exec_readLogHeader x hD hn hi hout hb hrec hrecord hfit
  have hI : 5 ≤ QueriedProduct.inputEnd m n qs.length := by
    unfold QueriedProduct.inputEnd; omega
  have hlen : h.mem b = QueriedProduct.inputEnd m n qs.length - 1 := by
    have hh := hhead (0 : Fin 5)
    change h.mem (b + 0) = 4 + 2 * (n * D m) + 2 * qs.length at hh
    simp only [Nat.add_zero] at hh
    unfold QueriedProduct.inputEnd
    omega
  have hm : h.mem (b + 2) = m := hhead (2 : Fin 5)
  have hmD : m ≤ D m := (Nat.lt_pow_self (by decide : 1 < (4 : ℕ))).le
  obtain ⟨y, hy, ym, yb, yr⟩ := exec_patchInput h hb' hm hlen hI
    (hfit.of_le (by unfold QueriedProduct.inputEnd; omega))
  refine ⟨y, (hrun hy).mono (by omega), yb,
    by regs_frame, by regs_frame, by regs_frame, ?_, ?_, ?_,
    fun j hj => (yr j hj).trans (hregs j hj)⟩
  · rintro (_ | _ | a) ha
    · update_simp [ym]
      exact (BoxProduct.input_length true (21 * m) (m / 9) X Y qs).symm
    · update_simp [ym]
    · update_simp [ym]
      rw [header_readback X Y qs h.mem hhead ha]
      exact (QueriedProduct.input_change_level true (19 * m) (21 * m) X Y qs (a + 2)
        (by omega)).trans (BoxProduct.input_prefix true X Y qs (a + 2) (by omega) (by omega)).symm
  · update_simp [ym]
  · intro a ha
    update_simp [ym]
    exact hframe a (by omega)

/-- Source bank plus separate physical-pointer/copy registers fit the existing outer budget. -/
@[expose] def pointerBank (i : Fin 173) : Fin 320 := ⟨128 + i.val, by omega⟩

/-- Deliver physical pointers once, invoke the gather front and copy its absolute result. -/
@[expose] def invoke : Code .standard 320 :=
  .seq (ram[
    ⟪Code.op (.copy (pointerBank PointerBoxProduct.Reg.base) Reg.base)⟫;
    ⟪Code.op (.copy (pointerBank PointerBoxProduct.Reg.left) Reg.left)⟫;
    ⟪Code.op (.copy (pointerBank PointerBoxProduct.Reg.right) Reg.right)⟫;
    ⟪Code.op (.copy (pointerBank PointerBoxProduct.Reg.queries) Reg.queries)⟫ ])
    (.seq (PointerBoxProduct.program.rename pointerBank)
      (.op (.copy Reg.result (pointerBank
        (PointerBoxProduct.callableBank CallableProduct.Reg.result)))))

/-- One actual selected record, including all preparation, patch and native product work. -/
@[expose] def program : Code .standard 320 := .seq prepare invoke

/-- Constant native record-consumer size and physical-width independence. -/
theorem program_fixed : program.size ≤ 131584 ∧ ¬program.ReadsWidth :=
  ⟨by decide +kernel, Code.not_readsWidth_of_readsWidthBool rfl⟩

private theorem pointerBank_injective : Function.Injective pointerBank := by
  intro i j h
  have hv := congrArg Fin.val h
  apply Fin.ext
  change 128 + i.val = 128 + j.val at hv
  omega

/-- Invoke the actual pointer product with physically exact answers and the caller frame. -/
theorem exec_invoke {W b m t N s r q : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 320)
    (hb : x.regs Reg.base = b) (hs : x.regs Reg.left = s)
    (hr : x.regs Reg.right = r) (hq : x.regs Reg.queries = q)
    (hheader : ∀ a < 5, x.mem (b + a) =
      (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem a)
    (hthreshold : x.mem (b + QueriedProduct.inputEnd m N qs.length) = t)
    (hsb : s + N * D m ≤ b) (hrb : r + N * D m ≤ b) (hqb : q + 2 * qs.length ≤ b)
    (hleft : ∀ a < N * D m, x.mem (s + a) =
      (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem (5 + a))
    (hright : ∀ a < N * D m, x.mem (r + a) =
      (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem
        (5 + N * D m + a))
    (hqueries : ∀ a < 2 * qs.length, x.mem (q + a) =
      (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem
        (5 + 2 * (N * D m) + a))
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (ht : t ≤ m) (hN : D m ^ 18 ≤ N)
    (hfit : Fits W (2 * b + 4 * CallableProduct.windowSize N qs.length + 1024)) :
    ∃ y, ExecWithin W invoke x y (PointerBoxProduct.timeBound m t qs + 5) ∧
      y.regs Reg.result = b + QueriedProduct.outputBase (21 * m) m N qs.length ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (21 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < b ∨ b + CallableProduct.windowSize N qs.length ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 320, i.val < 128 → i ≠ Reg.result → y.regs i = x.regs i := by
  wram_exec [invoke, hb, hs, hr, hq]
  wram_call (PointerBoxProduct.exec X Y qs _
    rfl rfl rfl rfl
    hheader hthreshold hsb hrb hqb hleft hright hqueries hX hY ht hN hfit)
    renamed pointerBank_injective with c ⟨⟨cr, cv, -, cf, -, -, -⟩, hframe⟩
  change c.regs (pointerBank (PointerBoxProduct.callableBank CallableProduct.Reg.result)) = _ at cr
  wram_exec [cr]
  wram_simp
  refine ⟨cv, cf, fun i hi hne => ?_⟩
  have hbank (j) : pointerBank j ≠ i := fun hj => by
    have hv := congrArg Fin.val hj
    change 128 + j.val = i.val at hv
    omega
  wram_simp [hne, hframe i hbank]

/-- Conservative per-record instruction upper bound, expressed in terms of
`CallableBoxProduct.timeBound` and linear staging terms. -/
@[expose] def timeBound {m n : ℕ} (qs : List (Fin n × Fin n)) : ℕ :=
  CallableBoxProduct.timeBound m (m / 9) qs + 8 * m + 14 * (n * D m) + 14 * qs.length + 87

/-- Per-record gather allowance covering scalar preparation (`prepare`), four pointer deliveries,
`PointerBoxProduct.program`, and copying the returned physical pointer; bounded above by
`timeBound`. -/
@[expose] def gatherTimeBound {m n : ℕ} (qs : List (Fin n × Fin n)) : ℕ :=
  PointerBoxProduct.timeBound m (m / 9) qs + 8 * m + 69

section

attribute [local wram_arith] timeBound gatherTimeBound
  PointerBoxProduct.gatherTime QueriedProduct.inputEnd

/-- Exact ledger relating `timeBound` plus `PointerBoxProduct.gatherTime` and three pointer-delivery
steps to `gatherTimeBound` plus the `RecordProduct.prepare` array-copy term and the translated
snapshot-copy term. -/
theorem gatherTimeBound_ledger {m n : ℕ} (qs : List (Fin n × Fin n)) :
    timeBound (m := m) qs + PointerBoxProduct.gatherTime (n * D m) qs.length + 3 =
      gatherTimeBound (m := m) qs + (14 * (n * D m) + 14 * qs.length + 21) +
        3 * (7 * QueriedProduct.inputEnd m n qs.length + 10) := by
  wram_omega [PointerBoxProduct.timeBound_ledger m (m / 9) qs]

/-- `gatherTimeBound` is at most the conservative `timeBound` envelope. This compares proved upper
bounds, and does not measure the difference of execution times. -/
theorem gatherTimeBound_le_timeBound {m n : ℕ} (qs : List (Fin n × Fin n)) :
    gatherTimeBound (m := m) qs ≤ timeBound (m := m) qs := by
  wram_omega [gatherTimeBound_ledger (m := m) qs]

/-- Actual record-to-product execution, with only original input/readback premises and no
solver/run/time oracle. The final initialized client derives these premises from the producer. -/
theorem exec {W b m n i out rho piece s t q : ℕ}
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) (x : Data 320)
    (hD : x.mem 1 = D m) (hn : x.mem 3 = n)
    (hi : x.regs Reg.ordinal = i) (hout : x.regs 39 = out) (hb : x.regs 42 = b)
    (hrec : out + i * (6 + 2 * (n * D m)) + 6 ≤ b)
    (hrecord : (Block.mk (out + i * (6 + 2 * (n * D m))) 6).Realizes x.mem
      ![rho, piece, q, qs.length, s, t])
    (hsb : s + n * D m ≤ b) (htb : t + n * D m ≤ b)
    (hqb : q + 2 * qs.length ≤ b)
    (hleft : ∀ a < n * D m, x.mem (s + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem (5 + a))
    (hright : ∀ a < n * D m, x.mem (t + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + n * D m + a))
    (hqueries : ∀ a < 2 * qs.length, x.mem (q + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + 2 * (n * D m) + a))
    (hX : ∀ a k, 0 ≤ X a k ∧ X a k ≤ 1) (hY : ∀ k a, 0 ≤ Y k a ∧ Y k a ≤ 1)
    (hN : D m ^ 18 ≤ n)
    (hfit : Fits W (2 * b + 4 * CallableProduct.windowSize n qs.length + 1024)) :
    ExecPost program (21 * m) W b (timeBound (m := m) qs) X Y qs x := by
  have hmargin := preparation_margin (Q := qs.length) hN
  obtain ⟨a, ha, ab, as, aright, aq, ahead, athreshold, af, ar⟩ := exec_prepare X Y qs x
    hD hn hi hout hb hrec hrecord (hfit.of_le (by omega))
  have hread (j : ℕ) (hj : j < b) : a.mem j = x.mem j := af j (Or.inl hj)
  have word (j : ℕ) (hj : 5 ≤ j) (hj' : j < QueriedProduct.inputEnd m n qs.length) :
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem j =
        (State.init (BoxProduct.input true (21 * m) (m / 9) X Y qs) : State 160).data.mem j :=
    (QueriedProduct.input_change_level true (19 * m) (21 * m) X Y qs j (by omega)).trans
      (BoxProduct.input_prefix true X Y qs j (by omega) hj').symm
  obtain ⟨y, hy, yr, yv, yf, yg⟩ := exec_invoke X Y qs a ab as aright aq ahead athreshold
    hsb htb hqb
    (fun j hj => (hread _ (by omega)).trans <| (hleft j hj).trans
      (word _ (by omega) (by wram_omega)))
    (fun j hj => (hread _ (by omega)).trans <| (hright j hj).trans
      (word _ (by omega) (by wram_omega)))
    (fun j hj => (hread _ (by omega)).trans <| (hqueries j hj).trans
      (word _ (by omega) (by wram_omega)))
    hX hY (Nat.div_le_self _ _) hN hfit
  have hI : 5 ≤ QueriedProduct.inputEnd m n qs.length := by wram_omega
  have hIwindow : QueriedProduct.inputEnd m n qs.length + 1 <
      CallableProduct.windowSize n qs.length := by wram_omega
  refine ⟨y, (ha.seq hy).mono ?_, yr, yv, fun j hj => (yf j hj).trans (af j (by omega)),
    fun j hj => ?_⟩
  · exact (show 8 * m + 64 + (PointerBoxProduct.timeBound m (m / 9) qs + 5) ≤
        gatherTimeBound (m := m) qs by wram_omega).trans
      (gatherTimeBound_le_timeBound qs)
  · have hne : j ≠ Reg.result := by intro h; subst j; simp [Reg.result] at hj
    exact (yg j (by omega) hne).trans (ar j hj)

end

/-- The `RecordBoxProduct` backend at tensor level `21 * m`. -/
abbrev backend : RecordBackend where
  program := program
  level m := 21 * m
  timeBound m {_n} qs := timeBound (m := m) qs
  program_fixed := program_fixed
  exec := @exec

/-- Actual record adaptation is absorbed by a constant times the complete callable ledger.
The original size assumption supplies the depth/input comparison. -/
theorem timeBound_le_three_callable {m n : ℕ} (qs : List (Fin n × Fin n))
    (hN : D m ^ 18 ≤ n) :
    timeBound (m := m) qs + 1 ≤ 3 * (CallableBoxProduct.timeBound m (m / 9) qs + 3) := by
  have hn : 1 ≤ n := (Nat.pow_pos (Nat.pow_pos (by decide : 0 < (4 : ℕ)))).trans_le hN
  have hmD : m ≤ D m := (Nat.lt_pow_self (by decide : 1 < (4 : ℕ))).le
  have hm : m ≤ n * D m := hmD.trans (Nat.le_mul_of_pos_left _ hn)
  unfold timeBound CallableBoxProduct.timeBound CallableBoxProduct.coreTime
    QueriedProduct.inputEnd
  omega

/-- The real record consumer has finite `D^(-0.064)` saving under original-occurrence
sparsity, including standalone halt and every adapter instruction. -/
theorem thin_timeBound {k n : ℕ} (qs : List (Fin n × Fin n))
    (hN : D (9 * k) ^ 18 ≤ n) (hQ : qs.length * 2 ^ (9 * k) ≤ n ^ 2) :
    ((timeBound (m := 9 * k) qs + 1 : ℕ) : ℝ) ≤
      31457280 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
        (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (n : ℝ) ^ 2 := by
  have hnat := timeBound_le_three_callable qs hN
  rw [show 9 * k / 9 = k by omega] at hnat
  have hc : ((timeBound (m := 9 * k) qs + 1 : ℕ) : ℝ) ≤
      3 * ((CallableBoxProduct.timeBound (9 * k) k qs + 3 : ℕ) : ℝ) := by exact_mod_cast hnat
  have h := hc.trans (mul_le_mul_of_nonneg_left
    (CallableBoxProduct.thin_timeBound k n qs hN hQ) (by norm_num))
  convert h using 1; ring

section

open Cslib.Algorithms.ExactTriangle Cslib.Matrix

/-- Full adapter execution over a genuine producer output. Every descriptor and source-span
premise of `exec` is derived here from the actual output; none remains an independent caller
certificate. A following initialized client obtains this output by executing the producer. -/
theorem exec_of_output {W m n g p : ℕ} (values : ℕ → ℤ)
    (initial : Data 64) (x : Data 320)
    (h : Instances.Output n (D m) g p values initial (x.comap producerBank))
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ≠ 0) (hN : D m ^ 18 ≤ n)
    (hheaderD : initial.mem 1 = D m) (hheaderN : initial.mem 3 = n)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) (D m) g p)
    (hi : x.regs Reg.ordinal = recordOrdinal n (D m) g p values idx)
    (hfit : Fits W (2 * x.regs 42 +
      4 * CallableProduct.windowSize n (recordQueryCount n (D m) p values idx) + 1024)) :
    backend.OutputPost (W := W) (g := g) hD hN values x idx :=
  backend.exec_of_output values initial x h hD hg hp hN hheaderD hheaderN idx hidx hi hfit

end

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordBoxProduct
