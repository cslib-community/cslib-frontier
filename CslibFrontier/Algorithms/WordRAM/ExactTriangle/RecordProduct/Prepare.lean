/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationInput
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Program
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Bounds
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Record-to-original-input preparation and numerical admission bounds

Composes record descriptor decoding, binary logarithm recovery, five-word header stores, and
three native array copies (`exec_readLogHeader`, `exec_prepare`), and provides the original-input
physical width and word envelopes (`admissionWidth`, `wordBound`) for per-record product callers.

## Main definitions

* `RecordProduct.admissionWidth`: original-input physical width covering producer and product.
* `RecordProduct.wordBound`: original-input prefix word and address envelope.

## Main results

* `RecordProduct.read_preserves`: `readRecord` preserves the producer bank and ordinal register.
* `RecordProduct.exec_readLogHeader`: shared `readRecord → logarithm → writeHeader` prefix.
* `RecordProduct.exec_prepare`: complete native preparation from a selected record and spans.
* `RecordProduct.admissionWidth_pos`, `RecordProduct.physical_fits`: positivity and physical fit.
* `RecordProduct.admissionWidth_le_log`, `RecordProduct.wordBound_le_pow`: logarithmic width and
  polynomial prefix word bounds.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle Cslib.Matrix
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

/-- `readRecord` preserves the 64-register producer bank and the ordinal register `64`. -/
theorem read_preserves : ∀ i : Fin 320, i.val < 65 → readRecord.Preserves i :=
  Code.preserves_of_preservesAllPred rfl

/-- Execute the shared `readRecord → logarithm → writeHeader` prefix before a continuation
`tail`, returning the five-word header state, preserved pointers, memory frame outside
`[b, b + 5)`, and producer-bank register frame. -/
theorem exec_readLogHeader {W b m n i out rho piece s t q Q : ℕ} (x : Data 320)
    (hD : x.mem 1 = D m) (hn : x.mem 3 = n)
    (hi : x.regs Reg.ordinal = i) (hout : x.regs 39 = out) (hb : x.regs 42 = b)
    (hrec : out + i * (6 + 2 * (n * D m)) + 6 ≤ b)
    (hrecord : (Block.mk (out + i * (6 + 2 * (n * D m))) 6).Realizes x.mem
      ![rho, piece, q, Q, s, t])
    (hfit : Fits W (2 * b + 2 * (n * D m) + 2 * Q + 20 * m + D m + n + 256)) :
    ∃ h,
      (∀ {tail y T}, ExecWithin W tail h y T →
        ExecWithin W (.seq readRecord (.seq logarithm (.seq writeHeader tail))) x y
          (8 * m + 48 + T)) ∧
      (Block.mk b 5).Realizes h.mem ![4 + 2 * (n * D m) + 2 * Q, 19 * m, m, n, Q] ∧
      h.regs Reg.base = b ∧ h.regs Reg.area = n * D m ∧ h.regs Reg.count = Q ∧
      h.regs Reg.left = s ∧ h.regs Reg.right = t ∧ h.regs Reg.queries = q ∧
      (∀ a, a < b ∨ b + 5 ≤ a → h.mem a = x.mem a) ∧
      ∀ j : Fin 320, j.val < 65 → h.regs j = x.regs j := by
  obtain ⟨r, hr, rm, _, rn, rA, rAA, rb, _, _, _, rq, rQ, rs, rt,
    rarg, r1, r2, r19, r4⟩ := exec_readRecord x ![rho, piece, q, Q, s, t]
      hD hn hi hout hb hrec hrecord (hfit.of_le (by omega))
  have rq' : r.regs Reg.queries = q := by simpa +decide using rq
  have rQ' : r.regs Reg.count = Q := by simpa +decide using rQ
  have rs' : r.regs Reg.left = s := by simpa +decide using rs
  have rt' : r.regs Reg.right = t := by simpa +decide using rt
  obtain ⟨l, hl, lmDepth, lm, lr⟩ := exec_logarithm r rarg (hfit.of_le (by
    change D m + 2 * m + 3 ≤ _
    omega))
  have lb : l.regs Reg.base = b := by regs_frame
  obtain ⟨h, hh, hhead, hframe, hregs⟩ := exec_writeHeader l lb lmDepth
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
    (by regs_frame) (hfit.of_le (by omega))
  refine ⟨h, fun hy => (hr.seq (hl.seq (hh.seq hy))).mono (by omega), hhead,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    fun a ha => (hframe a ha).trans ((congrFun lm a).trans (congrFun rm a)),
    fun j hj => (hregs _ (by omega)).trans
      ((lr _ (Or.inl (by omega))).trans (hr.regs_eq (read_preserves j hj)))⟩

/-- Complete native preparation from a selected record and its actual three source spans.
No source execution, encoded matrix or routing table is supplied. -/
theorem exec_prepare {W b m n i out rho piece s t q : ℕ}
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
    (hfit : Fits W (2 * b + 2 * (n * D m) + 2 * qs.length + 20 * m + D m + n + 256)) :
    ∃ y, ExecWithin W prepare x y (8 * m + 14 * (n * D m) + 14 * qs.length + 69) ∧
      y.regs Reg.base = b ∧
      (∀ a, a < QueriedProduct.inputEnd m n qs.length → y.mem (b + a) =
        (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a) ∧
      (∀ a, a < b ∨ b + QueriedProduct.inputEnd m n qs.length ≤ a → y.mem a = x.mem a) ∧
      ∀ j : Fin 320, j.val < 65 → y.regs j = x.regs j := by
  obtain ⟨h, hrun, hhead, hb', hA, hQ, hs, ht, hq, hframe, hregs⟩ :=
    exec_readLogHeader x hD hn hi hout hb hrec hrecord hfit
  obtain ⟨y, hy, yleft, yright, yqueries, yframe, yregs⟩ :=
    exec_copyInputs h hb' hA hQ hs ht hq hsb htb hqb (hfit.of_le (by omega))
  refine ⟨y, (hrun hy).mono (by omega),
    by regs_frame, ?_, ?_, ?_⟩
  · apply local_input X Y qs y.mem
    · intro j
      have hj : j.val < 5 := j.isLt
      change y.mem (b + j.val) = _
      exact (yframe _ (Or.inl (by omega))).trans (hhead j)
    · exact fun a ha => (yleft a ha).trans ((hframe _ (Or.inl (by omega))).trans (hleft a ha))
    · exact fun a ha => (yright a ha).trans ((hframe _ (Or.inl (by omega))).trans (hright a ha))
    · exact fun a ha => (yqueries a ha).trans ((hframe _ (Or.inl (by omega))).trans (hqueries a ha))
  · intro a ha
    have hI : QueriedProduct.inputEnd m n qs.length =
        5 + 2 * (n * D m) + 2 * qs.length := rfl
    exact (yframe _ (by rw [hI] at ha; omega)).trans (hframe _ (by rw [hI] at ha; omega))
  · intro j hj
    have jne : j ≠ Reg.address := by intro heq; subst j; simp [Reg.address] at hj
    exact (yregs _ (by omega) jne).trans (hregs j hj)

/-- Original-input physical width covering the actual producer, every dirty producer word
before normalization, and all relocated product addresses. -/
@[expose] def admissionWidth (n D g p A : ℕ) : ℕ :=
  PreparationInput.width n D g p A +
    256 * Nat.clog 2 (2 * PreparationInput.wordBound n D g p A + n + n ^ 2 + 5)

/-- Physical admission is positive, including parameter boundary cases. -/
theorem admissionWidth_pos (n D g p A : ℕ) : 0 < admissionWidth n D g p A := by
  unfold admissionWidth PreparationInput.width
  omega

/-- Actual producer word/address bounds and the computed chunk size discharge the physical
fit numerically; neither a window nor an intermediate arithmetic certificate is an input. -/
theorem physical_fits {W n D g p A b Q : ℕ}
    (hb : b ≤ PreparationInput.wordBound n D g p A) (hQ : Q ≤ n ^ 2)
    (hW : admissionWidth n D g p A ≤ W) :
    Fits W (2 * b + 4 * CallableProduct.windowSize n Q + 1024) := by
  have hw : 256 * Nat.clog 2 (2 * PreparationInput.wordBound n D g p A + n + n ^ 2 + 5) ≤ W :=
    by unfold admissionWidth at hW; omega
  have hfit := CallableProduct.physical_fits hw
  have hM : CallableProduct.windowSize n Q ≤ CallableProduct.windowSize n (n ^ 2) :=
    CallableProduct.windowSize_mono_right n hQ
  exact hfit.of_le (by omega)

/-- The final threshold is logarithmic in the original outer dimension under the producer's
standard polynomial original-header/weight hypotheses. The constant is positive for every κ. -/
theorem admissionWidth_le_log {n D g p A κ : ℕ} (hn : 1 ≤ n)
    (hD : D ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    admissionWidth n D g p A ≤ (257 * κ + 5906) * Nat.clog 2 (n + 2) := by
  let b := n + 2
  have hb : 2 ≤ b := by dsimp only [b]; omega
  have hP := PreparationInput.wordBound_le_pow hn hD hg hp hA
  change PreparationInput.wordBound n D g p A ≤ b ^ (κ + 19) at hP
  have hunit : 1 ≤ b ^ (κ + 19) := Nat.one_le_pow _ _ (by omega)
  have hnpow : n ≤ b ^ (κ + 19) := (show n ≤ b by dsimp only [b]; omega).trans
    (Nat.le_self_pow (by omega) b)
  have hn2 : n ^ 2 ≤ b ^ (κ + 19) :=
    (Nat.pow_le_pow_left (by dsimp only [b]; omega : n ≤ b) 2).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ b) (by omega : 2 ≤ κ + 19))
  have harg : 2 * PreparationInput.wordBound n D g p A + n + n ^ 2 + 5 ≤ b ^ (κ + 23) := by
    have hsum : 2 * PreparationInput.wordBound n D g p A + n + n ^ 2 + 5 ≤
        9 * b ^ (κ + 19) := by omega
    have hc : 9 ≤ b ^ 4 := (show 9 ≤ 2 ^ 4 by decide).trans (Nat.pow_le_pow_left hb 4)
    calc
      _ ≤ 9 * b ^ (κ + 19) := hsum
      _ ≤ b ^ 4 * b ^ (κ + 19) := Nat.mul_le_mul_right _ hc
      _ = b ^ (κ + 23) := by rw [← Nat.pow_add]; congr 1; omega
  have hbase := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) b
  have hlogBound := harg.trans (Nat.pow_le_pow_left hbase (κ + 23))
  rw [← Nat.pow_mul] at hlogBound
  have hlog := Nat.clog_le_of_le_pow hlogBound
  have hprep := PreparationInput.width_le_log hn hD hg hp hA
  change Nat.clog 2 (2 * PreparationInput.wordBound n D g p A + n + n ^ 2 + 5) ≤
    Nat.clog 2 b * (κ + 23) at hlog
  unfold admissionWidth
  dsimp only [b] at hlog
  nlinarith only [hlog, hprep]

/-- Explicit input-derived bound for all prefix words and the address support, independent
of any larger admitted physical width. This is a reservation, not a bulk initialization. -/
@[expose] def wordBound (n D g p A : ℕ) : ℕ := 2 ^ admissionWidth n D g p A

/-- The prefix bound is polynomial in original size for the usual original scalar/weight
envelopes, with an explicit fixed exponent for each magnitude exponent κ. -/
theorem wordBound_le_pow {n D g p A κ : ℕ} (hn : 1 ≤ n)
    (hD : D ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    wordBound n D g p A ≤ (n + 2) ^ (514 * κ + 11812) := by
  let b := n + 2
  have hb : 1 < b := by dsimp only [b]; omega
  have hc := Nat.clog_pos (by decide : 1 < (2 : ℕ)) hb
  have hp2 := Nat.pow_pred_clog_lt_self 2 hb
  have he : Nat.clog 2 b = (Nat.clog 2 b).pred + 1 := (Nat.succ_pred_eq_of_pos hc).symm
  have hbase : 2 ^ Nat.clog 2 b ≤ b ^ 2 := by
    rw [he, pow_succ]
    nlinarith only [hp2, show 2 ≤ b by omega]
  have hw := admissionWidth_le_log hn hD hg hp hA
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hw
  change 2 ^ admissionWidth n D g p A ≤ _
  calc
    _ ≤ 2 ^ ((257 * κ + 5906) * Nat.clog 2 b) := hpow
    _ = (2 ^ Nat.clog 2 b) ^ (257 * κ + 5906) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (b ^ 2) ^ (257 * κ + 5906) := Nat.pow_le_pow_left hbase _
    _ = b ^ (514 * κ + 11812) := by
      rw [← Nat.pow_mul]
      exact congrArg (fun k : ℕ => b ^ k) (by omega : 2 * (257 * κ + 5906) = 514 * κ + 11812)

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct
