/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBox.Program
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.FrontProgram
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Exec
public import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Bounds
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Front
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Flat
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Setup
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.WramOmega

/-!
# Exact physical pointer-input box products

Source offsets remain in registers 0–159; base/modulus/compiler scratch remain in 160–162.
Three external physical pointers occupy 163–165, outside the normalized source bank. A disjoint
seven-register native copy bank gathers the scalar header, both raw matrices and every interleaved
query occurrence directly into the runtime-computed protected snapshot. The continuation starts at
`BoxProduct.programFromSnapshot` after the gather; `CallableBoxProduct.program` provides the
contiguous-input entry.

The public endpoint accepts actual external raw arrays and interleaved query occurrences,
including duplicates. It computes its own layout, gathers directly into the snapshot, executes
the unchanged mathematical back end and returns physically exact signed answers. The private
low payload may be dirty; the five scalar words and appended threshold are original input data.

## Main definitions

* `PointerInput.setupLayout`, `PointerInput.prefixTime`: source layout prefix and time allowance.
* `PointerBoxProduct.gather`, `PointerBoxProduct.program`: physical gather and complete
  pointer code.
* `PointerBoxProduct.timeBound`: full charge including input and answer normalization.
* `PointerBoxProduct.nativeCode`: fixed flat native instruction list returning the answer pointer.

## Main results

* `PointerInput.exec_setupLayout`, `PointerInput.source_ledger`: runtime layout prefix and ledger.
* `PointerBoxProduct.exec_gather`, `PointerBoxProduct.exec_setupLayout`,
  `PointerBoxProduct.exec_core`: charged setup, physical gather and snapshot continuation.
* `PointerBoxProduct.exec`: complete fixed pointer-code execution from external readback.
* `PointerBoxProduct.timeBound_ledger`, `PointerBoxProduct.nativeCode_fixed`: cost ledger and
  fixed width-independent code size.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PointerInput

open Cslib.WordRAM

/-! ### Scalar and layout prefix before physical snapshot gathering -/

/-- Compute the original threshold and every layout parameter before native gathering. -/
@[expose] def setupLayout : Code .standard 160 :=
  .seq BoxProduct.loadThreshold (.seq QueriedProduct.parameters QueriedProduct.layout)

/-- Charge the ordinary runtime parameter and layout calculations. -/
@[expose] def prefixTime (L : ℕ) : ℕ :=
  BoxProduct.thresholdTime L +
    ((16 * L + 49) + ((6 * L + 16) * 2 ^ L + 16)) + 50

/-! ### Runtime-computed pointer-front layout -/

/-- Compute layout and retain threshold without reading the dirty low matrix/query payload. -/
theorem exec_setupLayout {W L m t N Q : ℕ} (hm : m ≤ L) (x : Data 160)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N)
    (hQ : x.mem 4 = Q) (ht : x.mem (QueriedProduct.inputEnd m N Q) = t)
    (hfit : Fits W (BoxProduct.wordBudget L m t N Q)) :
    ∃ y, ExecWithin W setupLayout x y (prefixTime L) ∧
      QueriedProduct.Parameters L m N Q y ∧ y.regs BoxProduct.Reg.threshold = t ∧
      y.mem = x.mem := by
  obtain ⟨u, hu, ut, um⟩ := BoxProduct.exec_loadThreshold hm x hL hmemory hN hQ ht hfit
  obtain ⟨p, hp, pp, pm, _⟩ := QueriedProduct.exec_parameters hm u
    (by rw [um]; exact hL) (by rw [um]; exact hmemory) (by rw [um]; exact hN)
    (BoxProduct.old_fits hfit)
  obtain ⟨y, hy, yp, ym⟩ := QueriedProduct.exec_layout p pp
    (by rw [pm, um]; exact hQ) (BoxProduct.old_fits hfit)
  refine ⟨y, (hu.seq (hp.seq hy)).mono (by unfold prefixTime; omega), yp, ?_,
    ym.trans (pm.trans um)⟩
  regs_frame

/-- Exact identity between the source allowances; only the original snapshot pass is omitted. -/
theorem source_ledger (L m t : ℕ) {N : ℕ} (qs : List (Fin N × Fin N)) :
    prefixTime L + (7 * QueriedProduct.inputEnd m N qs.length + 10) +
      BoxProduct.snapshotTimeBound L m t qs = BoxProduct.timeBound L m t qs := by
  unfold prefixTime BoxProduct.snapshotTimeBound BoxProduct.snapshotFrontTime
    QueriedProduct.routingFromSnapshotTime BoxProduct.timeBound BoxProduct.frontTime
    QueriedProduct.routingTimeBound
  omega

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PointerInput

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PointerBoxProduct

open Cslib.WordRAM

/-! ### Exact physical normalization -/

section
open CallableProduct

/-- The unchanged charged threshold adjustment and original span-normalization loops. -/
@[expose] def finish : Code .standard 163 :=
  .seq CallableBoxProduct.includeThreshold (.seq restoreInput returnOutput)

/-- Normalize only the restored private input and returned answers, preserving outside memory. -/
theorem exec_finish {W b I Q O M : ℕ} (x : Data 163)
    (hb : x.regs Reg.base = b) (hI : x.regs Reg.inputSize = I)
    (hQ : x.regs Reg.queryCount = Q) (hO : x.regs Reg.output = O)
    (hmod : x.regs Reg.modulus = M) (hM : 0 < M) (hsep : I + 1 ≤ O)
    (original : ℕ → ℕ) (answers : Fin Q → ℕ)
    (hi : ∀ a < I + 1, x.mem (b + a) % M = original a)
    (hv : ∀ i : Fin Q, x.mem (b + (O + i.val)) % M = answers i)
    (hfit : Fits W (b + (I + 1) + O + Q + M + 8)) :
    ∃ y, ExecWithin W finish x y (2 + 7 * (I + 1) + 7 * Q + 14) ∧
      y.regs Reg.result = b + O ∧
      (∀ a < I + 1, y.mem (b + a) = original a) ∧
      (∀ i : Fin Q, y.mem (b + (O + i.val)) = answers i) ∧
      ∀ a, (a < b ∨ b + (I + 1) ≤ a) → (a < b + O ∨ b + O + Q ≤ a) →
        y.mem a = x.mem a := by
  wram_exec * [finish, CallableBoxProduct.includeThreshold]
  wram_call exec_restoreInput with s ⟨sm, sf⟩
  wram_call exec_returnOutput with y ⟨ym, yr, _⟩
  refine ⟨by omega, yr, ?_, ?_, ?_⟩
  · intro a ha
    rw [ym, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega), sm,
      ArrayNormalize.normalizePrefix_read _ _ _ _ _ ha]
    exact hi a ha
  · intro i
    rw [ym, show b + (O + i.val) = (b + O) + i.val by omega,
      ArrayNormalize.normalizePrefix_read _ _ _ _ _ i.isLt, sm,
      ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega)]
    simpa only [Data.set_mem, Nat.add_assoc] using hv i
  · intro a ha ho
    rw [ym, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega), sm,
      ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega)]
    rfl

end

/-! ### Physical pointer entry code -/

/-- Existing callable registers, without interpreting their values as external pointers. -/
@[expose] def callableBank (i : Fin 163) : Fin 173 := i.castAdd 10
/-- Original source register bank. -/
@[expose] def sourceBank (i : Fin 160) : Fin 173 := i.castAdd 13
/-- Separate native copying registers; never normalized or rebased by the source compiler. -/
@[expose] def copyBank (i : Fin 7) : Fin 173 := ⟨166 + i.val, by omega⟩

namespace Reg
/-- Absolute left raw-matrix pointer. -/
abbrev left : Fin 173 := 163
/-- Absolute right raw-matrix pointer. -/
abbrev right : Fin 173 := 164
/-- Absolute interleaved occurrence pointer. -/
abbrev queries : Fin 173 := 165
/-- Actual source-memory base. -/
abbrev base : Fin 173 := callableBank CallableProduct.Reg.base
/-- Native copy source, independent of the compiler address temporary. -/
abbrev source : Fin 173 := copyBank ArrayCopy.src
/-- Native copy destination. -/
abbrev destination : Fin 173 := copyBank ArrayCopy.dst
/-- Native copy word count. -/
abbrev length : Fin 173 := copyBank ArrayCopy.len
end Reg

/-- Gather the actual five scalar/header words before the three external arrays. -/
@[expose] def headerArguments : Code .standard 173 :=
  let snapshot := sourceBank QueriedProduct.Reg.snapshot
  let five := sourceBank QueriedProduct.Reg.five
  ram[
  Reg.source ← Reg.base;
  Reg.destination ← Reg.base + snapshot;
  Reg.length ← five ]

/-- First external matrix begins immediately after the snapshot header. -/
@[expose] def leftArguments : Code .standard 173 :=
  let five := sourceBank QueriedProduct.Reg.five
  let matrixWords := sourceBank QueriedProduct.Reg.matrixWords
  let two := sourceBank QueriedProduct.Reg.two
  ram[
  Reg.source ← Reg.left;
  Reg.destination ← Reg.destination + five;
  Reg.length ← matrixWords / two ]

/-- Second external matrix begins immediately after the first. -/
@[expose] def rightArguments : Code .standard 173 := ram[
  Reg.source ← Reg.right; Reg.destination ← Reg.destination + Reg.length ]

/-- Keep the caller's original interleaved query layout and occurrence order. -/
@[expose] def queryArguments : Code .standard 173 :=
  let queryCount := sourceBank QueriedProduct.Reg.queryCount
  let two := sourceBank QueriedProduct.Reg.two
  ram[
  Reg.source ← Reg.queries; Reg.destination ← Reg.destination + Reg.length;
  Reg.length ← queryCount * two ]

/-- All four physical copies are actual standard native code. -/
@[expose] def copy : Code .standard 173 := ArrayCopy.program.rename copyBank

/-- Gather straight into the protected snapshot, without a contiguous low payload staging pass. -/
@[expose] def gather : Code .standard 173 :=
  .seq headerArguments <| .seq copy <| .seq leftArguments <| .seq copy <|
    .seq rightArguments <| .seq copy <| .seq queryArguments copy

/-- Setup and source layout execute before the physical gather reads the computed offset. -/
@[expose] def setupLayout : Code .standard 173 :=
  .seq (CallableProduct.setup.rename callableBank)
    ((MemoryWindow.compile PointerInput.setupLayout).rename callableBank)

/-- Computed layout, physical gather and the unchanged source continuation. -/
@[expose] def core : Code .standard 173 :=
  .seq setupLayout <| .seq gather <|
    ((MemoryWindow.compile (BoxProduct.programFromSnapshot true)).rename callableBank)

/-- Complete pointer front with the existing exact physical input/answer normalization. -/
@[expose] def program : Code .standard 173 :=
  .seq core <| (Code.seq CallableBoxProduct.includeThreshold
    (.seq CallableProduct.restoreInput CallableProduct.returnOutput)).rename callableBank

/-- Four native copies plus all eleven actual argument/address instructions. -/
@[expose] def gatherTime (A Q : ℕ) : ℕ := 14 * A + 14 * Q + 62

/-! ### Charged physical gathering into the product snapshot -/

/-- Every native copy register has a distinct physical register. -/
theorem copyBank_injective : Function.Injective copyBank := by
  intro i j h
  have hv : 166 + i.val = 166 + j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Native copy execution with its disjoint physical scratch bank. -/
theorem exec_copy {W s d k : ℕ} (x : Data 173)
    (hs : x.regs Reg.source = s) (hd : x.regs Reg.destination = d)
    (hk : x.regs Reg.length = k) (hsep : s + k ≤ d)
    (hfit : Fits W (s + k + d + k + 1)) :
    ∃ y, ExecWithin W copy x y (7 * k + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d k ∧
      y.regs Reg.source = s ∧ y.regs Reg.destination = d ∧ y.regs Reg.length = k ∧
      ∀ i : Fin 173, i.val < 166 → y.regs i = x.regs i := by
  obtain ⟨y, he, ⟨ym, ys, yd, yk⟩, yf⟩ := ExecWithin.rename_post copyBank_injective
    (ArrayCopy.exec (x.comap copyBank) (hfit.of_le (by omega))
      (by change Fits W (x.regs Reg.source + x.regs Reg.length)
          rw [hs, hk]; exact hfit.of_le (by omega))
      (by change Fits W (x.regs Reg.destination + x.regs Reg.length)
          rw [hd, hk]; exact hfit.of_le (by omega))
      (by change x.regs Reg.source + x.regs Reg.length ≤ x.regs Reg.destination; omega))
  refine ⟨y,
    by simpa only [hk] using (show ExecWithin W copy x y (7 * x.regs Reg.length + 4) from he),
    by simpa only [hs, hd, hk] using
      (show y.mem = ArrayCopy.copyPrefix x.mem (x.regs Reg.source)
        (x.regs Reg.destination) (x.regs Reg.length) from ym),
    (show y.regs Reg.source = _ from ys).trans hs,
    (show y.regs Reg.destination = _ from yd).trans hd,
    (show y.regs Reg.length = _ from yk).trans hk, fun i hi => yf i fun j hj => ?_⟩
  have hv : 166 + j.val = i.val := congrArg Fin.val hj
  omega

/-- The actual memory meaning of the four destination blocks. -/
@[expose] def gatherMemory (mem : ℕ → ℕ) (b S A Q s t q : ℕ) : ℕ → ℕ :=
  let h := ArrayCopy.copyPrefix mem b (b + S) 5
  let l := ArrayCopy.copyPrefix h s (b + S + 5) A
  let r := ArrayCopy.copyPrefix l t (b + S + 5 + A) A
  ArrayCopy.copyPrefix r q (b + S + 5 + 2 * A) (2 * Q)

/-- Every physical header, address, load/store and loop step is included in the native charge. -/
theorem exec_gather {W b S A Q s t q : ℕ} (x : Data 173)
    (hb : x.regs Reg.base = b)
    (hS : x.regs (sourceBank QueriedProduct.Reg.snapshot) = S)
    (hA : x.regs (sourceBank QueriedProduct.Reg.matrixWords) = 2 * A)
    (hQ : x.regs (sourceBank QueriedProduct.Reg.queryCount) = Q)
    (h2 : x.regs (sourceBank QueriedProduct.Reg.two) = 2)
    (h5 : x.regs (sourceBank QueriedProduct.Reg.five) = 5)
    (hs : x.regs Reg.left = s) (ht : x.regs Reg.right = t)
    (hq : x.regs Reg.queries = q)
    (hS5 : 5 ≤ S) (hsb : s + A ≤ b) (htb : t + A ≤ b) (hqb : q + 2 * Q ≤ b)
    (hfit : Fits W (2 * b + 2 * S + 4 * A + 4 * Q + 32)) :
    ∃ y, ExecWithin W gather x y (gatherTime A Q) ∧
      y.mem = gatherMemory x.mem b S A Q s t q ∧
      ∀ i : Fin 173, i.val < 166 → y.regs i = x.regs i := by
  unfold gather headerArguments leftArguments rightArguments queryArguments
  wram_exec *
  wram_call exec_copy with a ⟨am, _, adst, _, ar⟩
  wram_exec *
  wram_call exec_copy with c ⟨cm, _, cdst, clen, cr⟩
  wram_exec *
  wram_call exec_copy with d ⟨dm, _, ddst, dlen, dr⟩
  wram_exec *
  wram_call exec_copy with y ⟨ym, _, _, _, yr⟩
  wram_simp at am cm dm ym
  refine ⟨by unfold gatherTime; omega, ?_, ?_⟩
  · simpa only [gatherMemory, Nat.mul_comm Q 2, Nat.mul_div_cancel_left A (by decide : 0 < 2),
      show b + S + 5 + A + A = b + S + 5 + 2 * A by omega, dm, cm, am] using ym
  · intro i hi
    have hs' : i ≠ Reg.source := fun h => by subst h; exact absurd hi (by decide)
    have hd' : i ≠ Reg.destination := fun h => by subst h; exact absurd hi (by decide)
    have hl' : i ≠ Reg.length := fun h => by subst h; exact absurd hi (by decide)
    rw [yr i hi]
    wram_simp
    rw [dr i hi]
    wram_simp
    rw [cr i hi]
    wram_simp
    rw [ar i hi]
    wram_simp

/-! ### Physical snapshot readback and exact gather frame -/

/-- The physical gather writes only the complete snapshot interval. -/
theorem gatherMemory_outside (mem : ℕ → ℕ) (b S A Q s t q a : ℕ)
    (ha : a < b + S ∨ b + S + 5 + 2 * A + 2 * Q ≤ a) :
    gatherMemory mem b S A Q s t q a = mem a := by
  unfold gatherMemory
  iterate 4 rw [ArrayCopy.copyPrefix_outside (by omega)]

/-- Actual source readback determines every gathered word, including repeated coordinates. -/
theorem gatherMemory_readback (mem original : ℕ → ℕ) (b S A Q s t q : ℕ)
    (hS : 5 ≤ S) (hs : s + A ≤ b) (ht : t + A ≤ b) (hq : q + 2 * Q ≤ b)
    (hheader : ∀ j < 5, mem (b + j) = original j)
    (hleft : ∀ j < A, mem (s + j) = original (5 + j))
    (hright : ∀ j < A, mem (t + j) = original (5 + A + j))
    (hqueries : ∀ j < 2 * Q, mem (q + j) = original (5 + 2 * A + j))
    (j : ℕ) (hj : j < 5 + 2 * A + 2 * Q) :
    gatherMemory mem b S A Q s t q (b + S + j) = original j := by
  unfold gatherMemory
  by_cases h0 : j < 5
  · iterate 3 rw [ArrayCopy.copyPrefix_outside (by omega)]
    rw [ArrayCopy.copyPrefix_read h0]
    exact hheader j h0
  · by_cases h1 : j < 5 + A
    · iterate 2 rw [ArrayCopy.copyPrefix_outside (by omega)]
      rw [show b + S + j = b + S + 5 + (j - 5) by omega,
        ArrayCopy.copyPrefix_read (by omega), ArrayCopy.copyPrefix_outside (by omega)]
      simpa only [show 5 + (j - 5) = j by omega] using hleft (j - 5) (by omega)
    · by_cases h2 : j < 5 + 2 * A
      · rw [ArrayCopy.copyPrefix_outside (by omega),
          show b + S + j = b + S + 5 + A + (j - (5 + A)) by omega,
          ArrayCopy.copyPrefix_read (by omega)]
        iterate 2 rw [ArrayCopy.copyPrefix_outside (by omega)]
        simpa only [show 5 + A + (j - (5 + A)) = j by omega] using hright (j - (5 + A)) (by omega)
      · rw [show b + S + j = b + S + 5 + 2 * A + (j - (5 + 2 * A)) by omega,
          ArrayCopy.copyPrefix_read (by omega)]
        iterate 3 rw [ArrayCopy.copyPrefix_outside (by omega)]
        simpa only [show 5 + 2 * A + (j - (5 + 2 * A)) = j by omega] using
          hqueries (j - (5 + 2 * A)) (by omega)

/-! ### Physical setup before external-pointer gathering -/

section
open Cslib.Algorithms.MatrixMultiplication.Schonhage

attribute [local wram_arith] BoxProduct.wordBudget QueriedProduct.wordBudget

/-- The original callable register bank retains its distinct register identities. -/
theorem callableBank_injective : Function.Injective callableBank :=
  fun _ _ h => Fin.ext (congrArg (Fin.val (n := 173)) h)

/-- Registers at or above `163` lie outside the `163`-register callable bank. -/
theorem callableBank_ne_of_le {i : Fin 173} (hi : 163 ≤ i.val) (j : Fin 163) :
    callableBank j ≠ i :=
  fun hj => Nat.ne_of_lt (lt_of_lt_of_le j.isLt hi) (congrArg Fin.val hj)

/-- The original source data represented in the native pointer front. -/
@[expose] def view (w b : ℕ) (x : Data 173) : Data 160 :=
  MemoryWindow.view w b (x.comap callableBank)

/-- Reuse the existing single-window compiler, preserving the separate external-pointer bank. -/
theorem exec_source {w W b T : ℕ} {c : Code .standard 160} {v v' : Data 160}
    (he : ExecWithin w c v v' T) (hc : ¬c.ReadsWidth) (hv : v.Bounded w)
    (x : Data 173) (hmatch : MemoryWindow.Matches w b v (x.comap callableBank))
    (hw : w ≤ W) (hfit : Fits W (b + 2 ^ w)) :
    ∃ y, ExecWithin W ((MemoryWindow.compile c).rename callableBank) x y (3 * T) ∧
      MemoryWindow.Matches w b v' (y.comap callableBank) ∧
      (∀ a, a < b ∨ b + 2 ^ w ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 173, 163 ≤ i.val → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨ym, yf⟩, yr⟩ := ExecWithin.rename_post callableBank_injective
    (MemoryWindow.execWithin he hc hv hmatch hw hfit)
  exact ⟨y, hy, ym, yf, fun i hi => yr i (callableBank_ne_of_le hi)⟩

/-- Actual translated setup computes parameters and retains every external physical pointer. -/
theorem exec_setupLayout {W b m t N Q : ℕ} (x : Data 173)
    (hb : x.regs Reg.base = b)
    (hL : x.mem (b + 1) = 21 * m) (hm : x.mem (b + 2) = m)
    (hN : x.mem (b + 3) = N) (hQ : x.mem (b + 4) = Q)
    (ht : x.mem (b + QueriedProduct.inputEnd m N Q) = t)
    (htm : t ≤ m) (hgeom : D m ^ 18 ≤ N)
    (hfit : Fits W (b + 4 * CallableProduct.windowSize N Q + 1024)) :
    ∃ y, ExecWithin W setupLayout x y
        (517 * Nat.clog 2 (N + Q + 3) + 184 + 3 * PointerInput.prefixTime (21 * m)) ∧
      QueriedProduct.Parameters (21 * m) m N Q (view (CallableProduct.sourceWidth N Q) b y) ∧
      (view (CallableProduct.sourceWidth N Q) b y).regs BoxProduct.Reg.threshold = t ∧
      y.regs Reg.base = b ∧
      y.regs (callableBank CallableProduct.Reg.modulus) = CallableProduct.windowSize N Q ∧
      (view (CallableProduct.sourceWidth N Q) b y).Bounded (CallableProduct.sourceWidth N Q) ∧
      y.mem = x.mem ∧
      ∀ i : Fin 173, 163 ≤ i.val → y.regs i = x.regs i := by
  obtain ⟨s, hs, ⟨sm, smatch, sbound⟩, sf⟩ := ExecWithin.rename_post callableBank_injective
    (CallableProduct.exec_setup (x.comap callableBank) hb hN hQ hfit)
  change s.mem = x.mem at sm
  obtain ⟨_, _, hbudget⟩ := CallableBoxProduct.source_admission (Q := Q) htm hgeom
  let v := view (CallableProduct.sourceWidth N Q) b s
  have vread {a k : ℕ} (hk : x.mem (b + a) = k)
      (hle : k ≤ BoxProduct.wordBudget (21 * m) m t N Q) : v.mem a = k := by
    change s.mem (b + a) % _ = k
    rw [sm, hk, Nat.mod_eq_of_lt (hbudget.of_le hle)]
  have hwb : 21 * m + N + Q + t ≤ BoxProduct.wordBudget (21 * m) m t N Q := by wram_omega
  obtain ⟨p, hp, pp, pt, pm⟩ := PointerInput.exec_setupLayout (by omega) v
    (vread hL (by omega)) (vread hm (by omega)) (vread hN (by omega))
    (vread hQ (by omega)) (vread ht (by omega)) hbudget
  obtain ⟨y, hy, ym, _, yf⟩ := exec_source hp (by decide) sbound s smatch
    (CallableProduct.setup_fits hfit).1 (show Fits W (b + CallableProduct.windowSize N Q) by fits)
  have yview : view (CallableProduct.sourceWidth N Q) b y = p := ym.view_eq
  refine ⟨y, hs.seq hy, yview.symm ▸ pp, yview.symm ▸ pt, ym.base_eq, ym.modulus_eq,
    yview.symm ▸ hp.bounded sbound, ?_,
    fun i hi => (yf i hi).trans (sf i (callableBank_ne_of_le hi))⟩
  exact ExecWithin.mem_eq (hs.seq hy) (by decide)

end

/-! ### Pointer-gather product core -/

section
open Cslib.Algorithms.MatrixMultiplication.Schonhage CallableProduct

attribute [local wram_arith] QueriedProduct.outputBase QueriedProduct.groupedBase
  QueriedProduct.originalBase QueriedProduct.codeBase QueriedProduct.offsetBase
  QueriedProduct.snapshotBase QueriedProduct.inputEnd

/-- Setup, source layout, native gather, and the remaining translated source instructions. -/
@[expose] def coreTime (m t : ℕ) {N : ℕ} (qs : List (Fin N × Fin N)) : ℕ :=
  517 * Nat.clog 2 (N + qs.length + 3) + 184 + 3 * PointerInput.prefixTime (21 * m) +
    gatherTime (N * D m) qs.length + 3 * BoxProduct.snapshotTimeBound (21 * m) m t qs

attribute [local wram_arith] coreTime

/-- Execute the pointer-gather front and the snapshot-based box-product continuation
`BoxProduct.programFromSnapshot`. -/
theorem exec_core {W b m t N s r q : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 173)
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
    (hfit : Fits W (2 * b + 4 * windowSize N qs.length + 1024)) :
    ∃ y, ExecWithin W core x y (coreTime m t qs) ∧
      y.regs Reg.base = b ∧
      y.regs (callableBank CallableProduct.Reg.modulus) = windowSize N qs.length ∧
      y.regs (sourceBank QueriedProduct.Reg.inputSize) = QueriedProduct.inputEnd m N qs.length ∧
      y.regs (sourceBank QueriedProduct.Reg.queryCount) = qs.length ∧
      y.regs (sourceBank QueriedProduct.Reg.output) =
        QueriedProduct.outputBase (21 * m) m N qs.length ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (21 * m) m N qs.length + i.val)) %
          windowSize N qs.length = Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a < QueriedProduct.inputEnd m N qs.length + 1,
        y.mem (b + a) % windowSize N qs.length =
          (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem a) ∧
      (∀ a, a < b ∨ b + windowSize N qs.length ≤ a → y.mem a = x.mem a) := by
  let original := (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem
  have hsource (a : ℕ) (ha : 0 < a) (ha' : a < QueriedProduct.inputEnd m N qs.length) :
      original a =
        (State.init (QueriedProduct.input true (21 * m) X Y qs) : State 160).data.mem a :=
    BoxProduct.input_prefix true X Y qs a ha ha'
  have hXabs (i k) : |X i k| ≤ (1 : ℤ) := (abs_of_nonneg (hX i k).1).trans_le (hX i k).2
  have hYabs (k j) : |Y k j| ≤ (1 : ℤ) := (abs_of_nonneg (hY k j).1).trans_le (hY k j).2
  obtain ⟨hw, hmag, hbudget⟩ := CallableBoxProduct.source_admission (Q := qs.length) ht hN
  have htwo : sourceWidth N qs.length - 2 + 2 = sourceWidth N qs.length := by omega
  have hbudget' : Fits (sourceWidth N qs.length - 2 + 2)
      (BoxProduct.wordBudget (21 * m) m t N qs.length) := by simpa only [htwo] using hbudget
  have hi := BoxProduct.input_fits hw (show m ≤ 21 * m by omega) true X Y qs
    hXabs hYabs hmag hbudget'
  have hi' : (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.Bounded
      (sourceWidth N qs.length) := by
    simpa only [htwo, State.init] using (Data.Bounded.init (r := 160) hi)
  have head (a : ℕ) (ha : 0 < a) (ha5 : a < 5) :
      x.mem (b + a) = (State.init (QueriedProduct.input true (21 * m) X Y qs) :
        State 160).data.mem a :=
    (hheader a ha5).trans (hsource a ha (by wram_omega))
  obtain ⟨u, hu, up, ut, ub, uM, ubound, um, uf⟩ := exec_setupLayout (W := W) x hb
    (by rw [head 1 (by decide) (by decide)]; rfl)
    (by rw [head 2 (by decide) (by decide)]; rfl)
    (by rw [head 3 (by decide) (by decide)]; rfl)
    (by rw [head 4 (by decide) (by decide)]; rfl)
    hthreshold ht hN (by fits)
  have hspan : QueriedProduct.snapshotBase (21 * m) m N qs.length +
      QueriedProduct.inputEnd m N qs.length < windowSize N qs.length :=
    (by wram_omega [(CallableBoxProduct.spans_le_budget (21 * m) m t N qs.length).2] :
      _ ≤ BoxProduct.wordBudget (21 * m) m t N qs.length).trans_lt hbudget
  have hS : 5 ≤ QueriedProduct.snapshotBase (21 * m) m N qs.length := by wram_omega
  obtain ⟨us, ur, uq⟩ : u.regs Reg.left = s ∧ u.regs Reg.right = r ∧ u.regs Reg.queries = q := by
    regs_frame
  dsimp only [QueriedProduct.inputEnd] at hspan
  obtain ⟨g, hg, gm, gf⟩ := exec_gather (W := W) u ub up.snapshot up.matrixWords up.queryCount
    up.two up.five us ur uq hS hsb hrb hqb (by fits)
  obtain ⟨gb, gM⟩ :
      g.regs Reg.base = b ∧
      g.regs (callableBank CallableProduct.Reg.modulus) = windowSize N qs.length := by regs_frame
  have gvbound : (view (sourceWidth N qs.length) b g).Bounded (sourceWidth N qs.length) :=
    ⟨fun i => (gf (sourceBank i) (by change i.val < 166; omega)).symm ▸ ubound.1 i,
     fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have gp : QueriedProduct.Parameters (21 * m) m N qs.length
      (view (sourceWidth N qs.length) b g) :=
    up.of_frame fun i _ => gf (sourceBank i) (by change i.val < 166; omega)
  have gt : (view (sourceWidth N qs.length) b g).regs BoxProduct.Reg.threshold = t :=
    (gf _ (by decide)).trans ut
  have gframe (a : ℕ) (ha : a < b ∨ b + windowSize N qs.length ≤ a) : g.mem a = x.mem a := by
    rw [gm, gatherMemory_outside _ _ _ _ _ _ _ _ _ (by wram_omega), um]
  have gsnapshot (a : ℕ) (ha : a < QueriedProduct.inputEnd m N qs.length) :
      (view (sourceWidth N qs.length) b g).mem
        (QueriedProduct.snapshotBase (21 * m) m N qs.length + a) = original a := by
    change g.mem (b + (_ + a)) % _ = _
    rw [gm, ← Nat.add_assoc b, gatherMemory_readback u.mem original b _ (N * D m) qs.length
      s r q hS hsb hrb hqb (um ▸ hheader) (um ▸ hleft) (um ▸ hright) (um ▸ hqueries) a ha,
      Nat.mod_eq_of_lt (hi'.2 a)]
  have gheader (a : ℕ) (ha : 0 < a) (ha5 : a < 5) :
      (view (sourceWidth N qs.length) b g).mem a =
        (State.init (QueriedProduct.input true (21 * m) X Y qs) : State 160).data.mem a := by
    change g.mem (b + a) % _ = _
    rw [gm, gatherMemory_outside _ _ _ _ _ _ _ _ _ (Or.inl (by omega)), um,
      hheader a ha5, Nat.mod_eq_of_lt (hi'.2 a)]
    exact hsource a ha (by wram_omega)
  obtain ⟨p, hp, pp, _, pv, pi, pt, _⟩ := BoxProduct.exec_fromSnapshot hw (show m ≤ 21 * m by omega)
    ht true X Y qs original (view (sourceWidth N qs.length) b g) hsource gp gt gheader gsnapshot
    hXabs hYabs (fun _ => ⟨fun i k => (hX i k).1, fun k j => (hY k j).1⟩) hmag hbudget'
  obtain ⟨y, hy, ym, yf, _⟩ := exec_source (by simpa only [htwo] using hp) (by decide) gvbound g
    ⟨rfl, gb, gM⟩ (setup_fits (by fits)).1 (show Fits W (b + windowSize N qs.length) by fits)
  refine ⟨y, (hu.seq (hg.seq hy)).mono (by wram_omega),
    ym.base_eq, ym.modulus_eq, ym.regs _ |>.trans pp.inputSize,
    ym.regs _ |>.trans pp.queryCount, ym.regs _ |>.trans pp.output,
    fun i => (ym.mem _).trans (pv i), ?_, fun a ha => (yf a ha).trans (gframe a ha)⟩
  intro a ha
  refine (ym.mem a).trans ?_
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hai | rfl
  · exact pi a hai
  · exact pt.trans (BoxProduct.input_threshold true X Y qs).symm

end

/-! ### Complete physical pointer-input box-product execution -/

section
open Cslib.Algorithms.MatrixMultiplication.Schonhage CallableProduct

/-- Full charge including conservative original-input and answer normalization. -/
@[expose] def timeBound (m t : ℕ) {N : ℕ} (qs : List (Fin N × Fin N)) : ℕ :=
  coreTime m t qs + 2 + 7 * (QueriedProduct.inputEnd m N qs.length + 1) + 7 * qs.length + 14

attribute [local wram_arith] CallableBoxProduct.timeBound CallableBoxProduct.coreTime
  timeBound coreTime

private theorem pointer_registers_preserved :
    program.Preserves Reg.left ∧ program.Preserves Reg.right ∧ program.Preserves Reg.queries := by
  have hp : ∀ i : Fin 173, (i = Reg.left ∨ i = Reg.right ∨ i = Reg.queries) →
      program.Preserves i := by
    apply Code.preserves_of_preservesAllPred
    simp (disch := decide +kernel) only [program, core, setupLayout, Code.preservesAll,
      Code.preservesAll_rename_of_false]
    rfl
  exact ⟨hp _ (.inl rfl), hp _ (.inr (.inl rfl)), hp _ (.inr (.inr rfl))⟩

/-- Execute fixed pointer code from actual external readback, without a solver certificate. -/
theorem exec {W b m t N s r q : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 173)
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
    (hfit : Fits W (2 * b + 4 * windowSize N qs.length + 1024)) :
    ∃ y, ExecWithin W program x y (timeBound m t qs) ∧
      y.regs (callableBank CallableProduct.Reg.result) =
        b + QueriedProduct.outputBase (21 * m) m N qs.length ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (21 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a < QueriedProduct.inputEnd m N qs.length + 1,
        y.mem (b + a) =
          (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem a) ∧
      (∀ a, a < b ∨ b + windowSize N qs.length ≤ a → y.mem a = x.mem a) ∧
      y.regs Reg.left = s ∧ y.regs Reg.right = r ∧ y.regs Reg.queries = q := by
  obtain ⟨c, hc, cb, cM, cI, cQ, cO, cv, ci, cf⟩ := exec_core X Y qs x hb hs hr hq
    hheader hthreshold hsb hrb hqb hleft hright hqueries hX hY ht hN hfit
  obtain ⟨hsep, hspan⟩ := CallableBoxProduct.spans_le_budget (21 * m) m t N qs.length
  have hbudget := (CallableBoxProduct.source_admission (Q := qs.length) ht hN).2.2
  have hbound : QueriedProduct.inputEnd m N qs.length + 1 +
      QueriedProduct.outputBase (21 * m) m N qs.length + qs.length + 2 <
        windowSize N qs.length := hspan.trans_lt hbudget
  obtain ⟨y, hy, ⟨yr, yi, yv, yf⟩, _⟩ := ExecWithin.rename_post callableBank_injective
    (exec_finish (W := W) (c.comap callableBank) cb cI cQ cO cM (Nat.two_pow_pos _) hsep
      (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem
      (fun i => Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ci cv (by wram_omega))
  have he : ExecWithin W program x y _ := hc.seq hy
  refine ⟨y, he.mono (by wram_omega), yr, yv, yi,
    fun a ha => (yf a (by omega) (by omega)).trans (cf a ha),
    (he.regs_eq pointer_registers_preserved.1).trans hs,
    (he.regs_eq pointer_registers_preserved.2.1).trans hr,
    (he.regs_eq pointer_registers_preserved.2.2).trans hq⟩

/-- Allowance identity relating `CallableBoxProduct.timeBound` plus `gatherTime` to `timeBound`
plus the translated snapshot-copy term. -/
theorem timeBound_ledger (m t : ℕ) {N : ℕ} (qs : List (Fin N × Fin N)) :
    CallableBoxProduct.timeBound m t qs + gatherTime (N * D m) qs.length =
      timeBound m t qs + 3 * (7 * QueriedProduct.inputEnd m N qs.length + 10) := by
  have hs := PointerInput.source_ledger (21 * m) m t qs
  wram_omega

/-- One fixed flat native instruction list, returning the physical answer pointer. -/
@[expose] def nativeCode : Program .standard 173 :=
  program.program (callableBank CallableProduct.Reg.result)

/-- Pointer gathering retains fixed code and does not inspect the physical word width. -/
theorem nativeCode_fixed : nativeCode.length ≤ 131584 ∧ ¬nativeCode.ReadsWidth := by
  refine ⟨?_, Code.not_readsWidth_program (Code.not_readsWidth_of_readsWidthBool rfl) _⟩
  have hsnap_size : (BoxProduct.programFromSnapshot true).size + 1 ≤ 32768 := by
    refine le_trans ?_ (BoxProduct.program_size_le true)
    simp only [BoxProduct.programFromSnapshot, BoxProduct.program,
      BoxProduct.frontFromSnapshot, BoxProduct.front, QueriedProduct.prepareRouting,
      QueriedProduct.routingFromSnapshot, Cslib.Program.Code.size]
    omega
  have hcs := MemoryWindow.size_compile (BoxProduct.programFromSnapshot true)
  have hcp := MemoryWindow.size_compile PointerInput.setupLayout
  have hs := CallableProduct.setup_size
  have hps : PointerInput.setupLayout.size ≤ 512 := by decide +kernel
  have hgs : gather.size ≤ 128 := by decide +kernel
  have hts : (Code.seq CallableBoxProduct.includeThreshold
      (.seq CallableProduct.restoreInput CallableProduct.returnOutput)).size ≤ 64 := by
    decide +kernel
  simp only [nativeCode, Code.program, List.length_append, Code.length_assemble,
    List.length_singleton, program, core, setupLayout, Cslib.Program.Code.size,
    Code.size_rename, Code.size] at hsnap_size hcs hcp hs hps hgs hts ⊢
  omega

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PointerBoxProduct
