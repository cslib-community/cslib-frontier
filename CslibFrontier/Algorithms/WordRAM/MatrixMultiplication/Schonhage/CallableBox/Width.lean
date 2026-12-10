/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBox.Program
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Resources
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Input
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Width
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Bounds
import CslibFrontier.Tactic.WramOmega

/-!
# Callable box-product bounds, initialized inputs and every-wide-width execution

All source translations, computed setup, the threshold-span adjustment and physical span
normalization are charged. The width threshold depends only on original row/occurrence counts
and the length/word bound of the protected caller prefix. The actual program never reads
physical width. Generic execution does not assume query sparsity; only the final quantitative
saving does.

## Main definitions

* `CallableBoxProduct.input`: runtime base pointer, caller prefix and original `BoxProduct.input`.

## Main results

* `CallableBoxProduct.thin_timeBound`: complete callable finite saving including base load and halt.
* `CallableBoxProduct.runs`: initialized flat callable execution with restored input and
  caller frame.
* `CallableBoxProduct.runs_caller`: dirty-workspace callable execution at every admitted width.
* `CallableBoxProduct.runs_wide`, `CallableBoxProduct.runs_thin`: every-wide-width initialized runs.
* `CallableBoxProduct.program_length_le`, `CallableBoxProduct.not_readsWidth`: fixed width-free
  code bounds.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBoxProduct

open Cslib.WordRAM CallableProduct
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Callable instruction bounds -/

section

attribute [local wram_arith] timeBound coreTime QueriedProduct.inputEnd BoxProduct.workShape

/-- All real adaptation work is linear in original input size, plus source execution. -/
theorem timeBound_le (m t : ℕ) {N : ℕ} (qs : List (Fin N × Fin N)) :
    timeBound m t qs + 3 ≤ 3 * (BoxProduct.timeBound (21 * m) m t qs + 1) +
      2048 * (N * D m + qs.length + 1) := by
  have hlog : Nat.clog 2 (N + qs.length + 3) ≤ N + qs.length + 3 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hD : 0 < D m := Nat.pow_pos (by decide)
  have hND : N ≤ N * D m := Nat.le_mul_of_pos_right N hD
  wram_omega

/-- The complete standalone charge is controlled by the same finite native work shape. -/
theorem timeBound_le_shape (m t : ℕ) {N : ℕ} (qs : List (Fin N × Fin N)) :
    timeBound m t qs + 3 ≤
      131072 * (21 * m + 1) ^ 2 * BoxProduct.workShape (21 * m) m t N qs.length := by
  let G := (21 * m + 1) ^ 2
  let S := BoxProduct.workShape (21 * m) m t N qs.length
  have hG : 1 ≤ G := by dsimp only [G]; nlinarith only [Nat.zero_le m]
  have hS : N * D m + qs.length + 1 ≤ S := by wram_omega
  have hlin := (Nat.mul_le_mul_left 2048 hS).trans
    (Nat.mul_le_mul_right S (show 2048 ≤ 2048 * G by omega))
  have hbase := BoxProduct.timeBound_le (L := 21 * m) (m := m) (by omega) t qs
  have h := timeBound_le m t qs
  change BoxProduct.timeBound (21 * m) m t qs + 1 ≤ 32768 * G * S at hbase
  simp only [Nat.mul_assoc] at hbase hlin ⊢
  change _ ≤ 131072 * (G * S)
  omega

/-- Complete callable finite saving, including base loading and halt. Original occurrences,
shared preparation, all translated source accesses and all normalization work are included. -/
theorem thin_timeBound (k N : ℕ) (qs : List (Fin N × Fin N))
    (hN : D (9 * k) ^ 18 ≤ N) (hQ : qs.length * 2 ^ (9 * k) ≤ N ^ 2) :
    ((timeBound (9 * k) k qs + 3 : ℕ) : ℝ) ≤
      10485760 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
        (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (N : ℝ) ^ 2 := by
  have hc : ((timeBound (9 * k) k qs + 3 : ℕ) : ℝ) ≤
      131072 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 *
        (BoxProduct.workShape (189 * k) (9 * k) k N qs.length : ℝ) := by
    have h := timeBound_le_shape (9 * k) k qs
    rw [show 21 * (9 * k) = 189 * k by omega] at h
    exact_mod_cast h
  have hs : (BoxProduct.workShape (189 * k) (9 * k) k N qs.length : ℝ) ≤
      80 * ((9 * k + 1 : ℕ) : ℝ) * (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) *
        (N : ℝ) ^ 2 := by
    simpa only [BoxProduct.workShape, Nat.cast_add, Nat.cast_one] using
      BoxTradeoff.nativeShape_ninth_blocks_rpow k N qs.length hN hQ
  have h := hc.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  convert h using 1; ring

end

/-! ### Ordinary initialized input -/

/-- Original scalar headers, raw matrices, request pairs and the final threshold word `t`, above
a protected caller prefix. -/
@[expose] def input {m N : ℕ} (t : ℕ) (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) : List ℕ :=
  let payload := BoxProduct.input true (21 * m) t X Y qs
  [inputBase caller] ++ caller ++ payload.length :: payload

/-- Every local original input word has its actual initialized meaning at the runtime base. -/
theorem input_word {m N : ℕ} (t : ℕ) (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (a : ℕ) :
    (State.init (input t caller X Y qs) : State 163).data.mem (inputBase caller + a) =
      (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem a :=
  block_word caller _ a

/-- Original caller words and admitted original product words suffice for the global input fit. -/
theorem input_fits {W m N : ℕ} (t : ℕ) (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (ht : t ≤ m) (hN : D m ^ 18 ≤ N)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hcaller : ∀ v ∈ caller, Fits W v)
    (hfit : Fits W (inputBase caller + 4 * windowSize N qs.length + 1024)) :
    InputFits W (input t caller X Y qs) := by
  have hXabs (i k) : |X i k| ≤ (1 : ℤ) := by rw [abs_of_nonneg (hX i k).1]; exact (hX i k).2
  have hYabs (k j) : |Y k j| ≤ (1 : ℤ) := by rw [abs_of_nonneg (hY k j).1]; exact (hY k j).2
  obtain ⟨hw, hmag, hbudget⟩ := source_admission (Q := qs.length) ht hN
  have htwo : sourceWidth N qs.length - 2 + 2 = sourceWidth N qs.length := by omega
  have hi := BoxProduct.input_fits hw (show m ≤ 21 * m by omega)
    true X Y qs hXabs hYabs hmag (by simpa only [htwo] using hbudget)
  exact inputFits_wrap caller _ hcaller hfit (by simpa only [htwo] using hi)

/-! ### Initialized flat callable products -/

/-- Actual initialized execution with no computed-layout, bounded-scratch or execution premise.
Every original duplicate request has its own exact physical answer cell. The `n+1` charge
includes the halt reached by the same final data `y` in the prefix `Runs`. -/
theorem runs {W m N : ℕ} (t : ℕ) (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (ht : t ≤ m) (hN : D m ^ 18 ≤ N)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hcaller : ∀ v ∈ caller, Fits W v)
    (hfit : Fits W (inputBase caller + 4 * windowSize N qs.length + 1024)) :
    InputFits W (input t caller X Y qs) ∧
    ∃ y n, n ≤ timeBound m t qs + 2 ∧
      Runs W (entryProgram.program Reg.result) (State.init (input t caller X Y qs))
        ⟨entryProgram.size, y⟩ n ∧
      Executes W (entryProgram.program Reg.result) (State.init (input t caller X Y qs))
        (inputBase caller + QueriedProduct.outputBase (21 * m) m N qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (inputBase caller + (QueriedProduct.outputBase (21 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length + 1 →
        y.mem (inputBase caller + a) =
          (State.init (input t caller X Y qs) : State 163).data.mem (inputBase caller + a)) ∧
      (∀ a, a < inputBase caller ∨ inputBase caller + windowSize N qs.length ≤ a →
        y.mem a = (State.init (input t caller X Y qs) : State 163).data.mem a) := by
  have hi := input_fits t caller X Y qs ht hN hX hY hcaller hfit
  obtain ⟨y, hy, yr, _, _, yv, yi, yf⟩ := exec X Y qs
    (((State.init (input t caller X Y qs) : State 163).data.set Reg.address 1).set Reg.base
      (inputBase caller))
    (by simp) (fun a _ => input_word t caller X Y qs a) hX hY ht hN hfit
  obtain ⟨n, hn, hruns, hexec, ybound⟩ := entry_runs hi (hfit.of_le (by omega))
    (by simp [input, State.init, Data.init]) hy yr
  exact ⟨hi, y, n, hn, hruns, hexec, ybound, yv, yi, yf⟩

/-- The complete standalone caller has a fixed finite flat program, including halt. -/
theorem program_length_le : (entryProgram.program Reg.result).length ≤ 131072 := by
  have hp := BoxProduct.program_size_le true
  simp only [Code.program, List.length_append, Code.length_assemble,
    List.length_singleton] at hp ⊢
  have hc := MemoryWindow.size_compile (BoxProduct.program true)
  have hs := setup_size
  have hi : restoreInput.size = 13 := by decide +kernel
  have ho : returnOutput.size = 13 := by decide +kernel
  have ht : includeThreshold.size = 2 := by decide +kernel
  simp only [entryProgram, program, core, Code.size, Cslib.Program.Code.size] at *
  omega

/-- The width-independent code computes its own virtual modulus without reading physical width. -/
theorem not_readsWidth : ¬entryProgram.ReadsWidth := by
  have hr : ¬restoreInput.ReadsWidth := by decide +kernel
  have ho : ¬returnOutput.ReadsWidth := by decide +kernel
  have ht : ¬includeThreshold.ReadsWidth := by decide +kernel
  simp only [entryProgram, program, core, Code.ReadsWidth, Op.ReadsWidth,
    MemoryWindow.readsWidth_compile, BoxProduct.not_readsWidth, setup_not_readsWidth,
    hr, ho, ht, not_false_eq_true, or_self]

/-! ### Every-wide-width initialized callable products -/

/-- Every native caller prefix is physically word-bounded, including a loaded dirty word
before the following remainder. Here `P` bounds every initial register and memory word,
not merely the source input or normalized values. It is an initial-data bound, not a bound
on intermediates supplied by the caller. -/
theorem caller_prefix_bounded {W b N Q P k : ℕ} {x : Data 163} {z : State 163}
    (hregs : ∀ i, x.regs i ≤ P) (hmem : ∀ a, x.mem a ≤ P)
    (hW : 256 * Nat.clog 2 (b + N + Q + P + 5) ≤ W)
    (hr : Runs W (program.program Reg.result) ⟨0, x⟩ z k) : z.data.Bounded W :=
  hr.bounded (context_bounded hregs hmem hW)

/-- Actual callable flat runs at every admitted physical width, with arbitrary dirty initial
workspace bounded by `P`. This is the interface for a real producer's reachable caller state:
`P` bounds all its initial words, including dirty pre-modulo loads. Original local input words
derive the concrete source execution; no solver, run, time, routing or layout certificate is
assumed. The same final `y` contains exact answers, restored input and the caller frame. -/
theorem runs_caller {W b m t N P : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 163) (hb : x.regs Reg.base = b)
    (hinput : ∀ a, a < QueriedProduct.inputEnd m N qs.length + 1 →
      x.mem (b + a) =
        (State.init (BoxProduct.input true (21 * m) t X Y qs) : State 160).data.mem a)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (ht : t ≤ m) (hN : D m ^ 18 ≤ N) (hregs : ∀ i, x.regs i ≤ P) (hmem : ∀ a, x.mem a ≤ P)
    (hW : 256 * Nat.clog 2 (b + N + qs.length + P + 5) ≤ W) :
    ∃ y n, n ≤ timeBound m t qs ∧
      Runs W (program.program Reg.result) ⟨0, x⟩ ⟨program.size, y⟩ n ∧
      Executes W (program.program Reg.result) ⟨0, x⟩
        (b + QueriedProduct.outputBase (21 * m) m N qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (21 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length + 1 → y.mem (b + a) = x.mem (b + a)) ∧
      (∀ a, a < b ∨ b + windowSize N qs.length ≤ a → y.mem a = x.mem a) := by
  have hfit : Fits W (b + 4 * windowSize N qs.length + 1024) := context_window_fits hW
  obtain ⟨y, hy, yr, yb, yM, hv, hi, hf⟩ := exec X Y qs x hb hinput hX hY ht hN hfit
  have ybound := hy.bounded (context_bounded hregs hmem hW)
  obtain ⟨n, hn, hy⟩ := hy
  refine ⟨y, n, hn, ?_, ?_, ybound, hv, hi, hf⟩
  · simpa only [Nat.zero_add] using hy.runs (pc := 0)
      (p := program.program Reg.result) (Program.Contains.self _).append_left
  · simpa only [yr] using hy.executes Reg.result

/-- At every admitted physical width, the initialized callable program returns all requested
exact product words and preserves caller/local-input memory. No sparsity premise is used. -/
theorem runs_wide {W m N P : ℕ} (t : ℕ) (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (ht : t ≤ m) (hN : D m ^ 18 ≤ N)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hP : ∀ v ∈ caller, v ≤ P) (hW : admissionWidth caller N qs.length P ≤ W) :
    InputFits W (input t caller X Y qs) ∧
    ∃ y n, n + 1 ≤ timeBound m t qs + 3 ∧
      Runs W (entryProgram.program Reg.result) (State.init (input t caller X Y qs))
        ⟨entryProgram.size, y⟩ n ∧
      Executes W (entryProgram.program Reg.result) (State.init (input t caller X Y qs))
        (inputBase caller + QueriedProduct.outputBase (21 * m) m N qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (inputBase caller + (QueriedProduct.outputBase (21 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length + 1 →
        y.mem (inputBase caller + a) =
          (State.init (input t caller X Y qs) : State 163).data.mem (inputBase caller + a)) ∧
      (∀ a, a < inputBase caller ∨ inputBase caller + windowSize N qs.length ≤ a →
        y.mem a = (State.init (input t caller X Y qs) : State 163).data.mem a) := by
  obtain ⟨hfit, hcaller⟩ := admission_bounds caller hP hW
  obtain ⟨hi, y, n, hn, hr, he, hy, hv, hin, hf⟩ := runs t caller X Y qs ht hN hX hY hcaller hfit
  exact ⟨hi, y, n, by omega, hr, he, hy, hv, hin, hf⟩

/-- Every initialized prefix, including raw dirty loads before normalization, fits the admitted
physical width. Outside the explicit original input the initialized memory is zero. Thus `P`
in this initialized interface need only bound the protected caller prefix. -/
theorem bounded_reachable {W m N P k : ℕ} (t : ℕ) (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (ht : t ≤ m) (hN : D m ^ 18 ≤ N)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hP : ∀ v ∈ caller, v ≤ P) (hW : admissionWidth caller N qs.length P ≤ W)
    {z : State 163}
    (hz : Runs W (entryProgram.program Reg.result) (State.init (input t caller X Y qs)) z k) :
    z.data.Bounded W := by
  obtain ⟨hfit, hcaller⟩ := admission_bounds caller hP hW
  exact hz.bounded_init (input_fits t caller X Y qs ht hN hX hY hcaller hfit)

/-- Initialized callable execution with the finite `D^(-0.064)` saving and charged halt.
The same final state contains exact products, restored threshold/input and the caller frame. -/
theorem runs_thin {W k N P : ℕ} (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D (9 * k))) ℤ)
    (Y : Matrix (Fin (D (9 * k))) (Fin N) ℤ) (qs : List (Fin N × Fin N))
    (hN : D (9 * k) ^ 18 ≤ N) (hQ : qs.length * 2 ^ (9 * k) ≤ N ^ 2)
    (hX : ∀ i j, 0 ≤ X i j ∧ X i j ≤ 1) (hY : ∀ i j, 0 ≤ Y i j ∧ Y i j ≤ 1)
    (hP : ∀ v ∈ caller, v ≤ P) (hW : admissionWidth caller N qs.length P ≤ W) :
    InputFits W (input k caller X Y qs) ∧ ∃ y n,
      Runs W (entryProgram.program Reg.result) (State.init (input k caller X Y qs))
        ⟨entryProgram.size, y⟩ n ∧
      Executes W (entryProgram.program Reg.result) (State.init (input k caller X Y qs))
        (inputBase caller + QueriedProduct.outputBase (21 * (9 * k)) (9 * k) N qs.length) (n + 1) ∧
      ((n + 1 : ℕ) : ℝ) ≤
        10485760 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
          (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (N : ℝ) ^ 2 ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (inputBase caller +
          (QueriedProduct.outputBase (21 * (9 * k)) (9 * k) N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd (9 * k) N qs.length + 1 →
        y.mem (inputBase caller + a) =
          (State.init (input k caller X Y qs) : State 163).data.mem (inputBase caller + a)) ∧
      (∀ a, a < inputBase caller ∨ inputBase caller + windowSize N qs.length ≤ a →
        y.mem a = (State.init (input k caller X Y qs) : State 163).data.mem a) := by
  obtain ⟨hi, y, n, hn, hr, he, hy, hv, hin, hf⟩ :=
    runs_wide k caller X Y qs (by omega) hN hX hY hP hW
  have hnR : ((n + 1 : ℕ) : ℝ) ≤ (timeBound (9 * k) k qs + 3 : ℕ) := by exact_mod_cast hn
  exact ⟨hi, y, n, hr, he, hnR.trans (thin_timeBound k N qs hN hQ), hy, hv, hin, hf⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBoxProduct
