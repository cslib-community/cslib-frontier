/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Program
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BandBounds
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.ThinProduct
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.ThinWidth
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Computability.WordRAM.MemoryWindow.Dynamic
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD

/-!
# Initialized inputs, flat execution, width bounds and wide runs for callable products

Packages a protected caller prefix with the original product input, proves flat initialized
execution and fixed width-free code size, bounds the callable charge and width threshold in terms
of original parameters, and proves every-wide-width and thin-regime initialized runs.

## Main definitions

* `CallableProduct.inputBase`, `CallableProduct.input`, `CallableProduct.entryProgram`:
  standalone initialized input wrapper and base-loading entry program.
* `CallableProduct.admissionWidth`: sufficient physical width from caller and problem parameters.

## Main results

* `CallableProduct.input_fits`, `CallableProduct.entry_runs`, `CallableProduct.runs`: initialized
  flat callable execution with restored input and caller frame.
* `CallableProduct.setup_size`, `CallableProduct.program_length_le`,
  `CallableProduct.not_readsWidth`: constant width-free code bounds.
* `CallableProduct.thin_timeBound_sparse`, `CallableProduct.admission_bounds`,
  `CallableProduct.physical_fits`: finite thin-regime charge and physical fit bounds.
* `CallableProduct.runs_caller`, `CallableProduct.runs_wide`, `CallableProduct.runs_thin`:
  every-wide-width and thin-regime callable execution.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Ordinary initialized input for a callable product -/

/-- Runtime location of the local length word after an arbitrary caller prefix. -/
@[expose] def inputBase (caller : List ℕ) : ℕ := caller.length + 2

/-- Original scalar headers, raw matrices and request pairs above a protected caller prefix. -/
@[expose] def input {m N : ℕ} (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) : List ℕ :=
  let payload := QueriedProduct.input true (19 * m) X Y qs
  [inputBase caller] ++ caller ++ payload.length :: payload

/-- The initialized client loads the supplied runtime base before invoking the real kernel. -/
@[expose] def entryProgram : Code .standard 163 :=
  .seq (ram[ Reg.address ← #1; Reg.base ← *Reg.address ]) program

/-- The wrapped input stores the payload's initialized memory from the runtime base on. -/
theorem block_word (caller payload : List ℕ) (a : ℕ) :
    (Data.init ([inputBase caller] ++ caller ++ payload.length :: payload) : Data 163).mem
        (inputBase caller + a) = (Data.init payload : Data 160).mem a := by
  change (Data.init _ : Data 163).mem (caller.length + 2 + a) = _
  rw [show caller.length + 2 + a = (caller.length + 1 + a) + 1 by omega, Data.init_mem_succ,
    List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_append, List.length_singleton,
    show caller.length + 1 + a - (1 + caller.length) = a by omega]
  cases a with
  | zero => simp [Data.init]
  | succ a => simp [Data.init_mem_succ, List.getD_eq_getElem?_getD]

/-- A caller prefix of fitting words and a payload admitted at the source width fit the wrapped
input, given room for the runtime base, both windows and the setup constants. -/
theorem inputFits_wrap {W N Q : ℕ} (caller payload : List ℕ)
    (hcaller : ∀ v ∈ caller, Fits W v)
    (hfit : Fits W (inputBase caller + 4 * windowSize N Q + 1024))
    (hpayload : InputFits (sourceWidth N Q) payload) :
    InputFits W ([inputBase caller] ++ caller ++ payload.length :: payload) := by
  have hlen : payload.length < windowSize N Q := hpayload.1
  refine ⟨hfit.of_le ?_, fun v hv => ?_⟩
  · unfold inputBase at hfit ⊢
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rcases by simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] using hv
      with ((rfl | hv) | rfl | hv)
    exacts [hfit.of_le (by omega), hcaller _ hv, hpayload.1.mono (setup_fits hfit).1,
      (hpayload.2 v hv).mono (setup_fits hfit).1]

/-- Every local original input word has its actual initialized meaning at the runtime base. -/
theorem input_word {m N : ℕ} (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (a : ℕ) :
    (State.init (input caller X Y qs) : State 163).data.mem (inputBase caller + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a :=
  block_word caller _ a

/-- Original caller words and admitted original product words suffice for the global input fit. -/
theorem input_fits {W m N : ℕ} (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hcaller : ∀ v ∈ caller, Fits W v)
    (hfit : Fits W (inputBase caller + 4 * windowSize N qs.length + 1024)) :
    InputFits W (input caller X Y qs) := by
  have hXabs (i k) : |X i k| ≤ (1 : ℤ) := by rw [abs_of_nonneg (hX i k).1]; exact (hX i k).2
  have hYabs (k j) : |Y k j| ≤ (1 : ℤ) := by rw [abs_of_nonneg (hY k j).1]; exact (hY k j).2
  obtain ⟨hw, hmag, hbudget⟩ := source_admission (Q := qs.length) hN
  have htwo : sourceWidth N qs.length - 2 + 2 = sourceWidth N qs.length := by omega
  have hi := QueriedProduct.input_fits hw (show m ≤ 19 * m by omega)
    true X Y qs hXabs hYabs hmag (by simpa only [htwo] using hbudget)
  exact inputFits_wrap caller _ hcaller hfit (by simpa only [htwo] using hi)

/-! ### Initialized flat callable products and code bounds -/

/-- Prepend the two-instruction runtime-base loader to a callable kernel execution and package
the initialized `Runs`, `Executes` and `Data.Bounded` witnesses at the same final state `y`. -/
theorem entry_runs {W b out T : ℕ} {body : Code .standard 163} {inp : List ℕ} {y : Data 163}
    (hi : InputFits W inp) (h1 : Fits W 1)
    (hread : (State.init inp : State 163).data.mem 1 = b)
    (hy : ExecWithin W body
      (((State.init inp : State 163).data.set Reg.address 1).set Reg.base b) y T)
    (hyr : y.regs Reg.result = out) :
    let c : Code .standard 163 :=
      .seq (ram[ Reg.address ← #1; Reg.base ← *Reg.address ]) body
    ∃ n, n ≤ T + 2 ∧
      Runs W (c.program Reg.result) (State.init inp) ⟨c.size, y⟩ n ∧
      Executes W (c.program Reg.result) (State.init inp) out (n + 1) ∧
      y.Bounded W := by
  intro c
  let x : Data 163 := .init inp
  have hload : ExecWithin (B := .standard) W (.op (.load Reg.base Reg.address))
      (x.set Reg.address 1) ((x.set Reg.address 1).set Reg.base b) 1 := by
    rw [← (congrArg x.mem (Function.update_self Reg.address 1 x.regs)).trans hread]
    exact ExecWithin.load
  obtain ⟨n, hn, hruns, hexec, ybound⟩ :=
    (((ExecWithin.const (x := x) h1).seq hload).seq hy).to_program_init hi Reg.result
  exact ⟨n, by omega, hruns, hyr ▸ hexec, ybound⟩

/-- Actual initialized execution with no computed-layout, bounded-scratch or execution premise.
Every original duplicate request has its own exact physical answer cell. The `n+1` charge
includes the halt reached by the same final data `y` in the prefix `Runs`. -/
theorem runs {W m N : ℕ} (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hcaller : ∀ v ∈ caller, Fits W v)
    (hfit : Fits W (inputBase caller + 4 * windowSize N qs.length + 1024)) :
    InputFits W (input caller X Y qs) ∧
    ∃ y n, n ≤ timeBound (m := m) qs + 2 ∧
      Runs W (entryProgram.program Reg.result) (State.init (input caller X Y qs))
        ⟨entryProgram.size, y⟩ n ∧
      Executes W (entryProgram.program Reg.result) (State.init (input caller X Y qs))
        (inputBase caller + QueriedProduct.outputBase (19 * m) m N qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (inputBase caller + (QueriedProduct.outputBase (19 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length →
        y.mem (inputBase caller + a) =
          (State.init (input caller X Y qs) : State 163).data.mem (inputBase caller + a)) ∧
      (∀ a, a < inputBase caller ∨ inputBase caller + windowSize N qs.length ≤ a →
        y.mem a = (State.init (input caller X Y qs) : State 163).data.mem a) := by
  have hi := input_fits caller X Y qs hN hX hY hcaller hfit
  obtain ⟨y, hy, yr, _, _, yv, yi, yf⟩ := exec X Y qs
    (((State.init (input caller X Y qs) : State 163).data.set Reg.address 1).set Reg.base
      (inputBase caller))
    (by simp) (fun a _ => input_word caller X Y qs a) hX hY hN hfit
  obtain ⟨n, hn, hruns, hexec, ybound⟩ := entry_runs hi (hfit.of_le (by omega))
    (by simp [input, State.init, Data.init]) hy yr
  exact ⟨hi, y, n, hn, hruns, hexec, ybound, yv, yi, yf⟩

/-- The setup normalization sequence fits within `1024` flat instructions. -/
theorem setup_size : setup.size ≤ 1024 := by
  change (.seq readSize (MemoryWindow.dynamicSetup (r := 160) powerBank 128) :
    Code .standard 163).size ≤ 1024
  have hr : readSize.size = 9 := rfl
  have hd := MemoryWindow.size_dynamicSetup (r := 160) powerBank 128
  simp only [Code.size] at hr hd
  simp only [Code.size, Cslib.Program.Code.size, hr, hd]
  omega

/-- The setup normalization sequence never inspects the physical word width. -/
theorem setup_not_readsWidth : ¬setup.ReadsWidth :=
  Code.not_readsWidth_of_readsWidthBool rfl

/-- The complete standalone caller has a fixed finite flat program, including halt. -/
theorem program_length_le : (entryProgram.program Reg.result).length ≤ 131072 := by
  have hp := QueriedProduct.program_length_le true
  have hc := MemoryWindow.size_compile (QueriedProduct.program true)
  have hs := setup_size
  simp only [Code.length_program, entryProgram, program, Cslib.Program.Code.size,
    show restoreInput.size = 13 by decide +kernel,
    show returnOutput.size = 13 by decide +kernel] at hp ⊢
  simp only [Code.size] at hp hc hs ⊢
  omega

/-- The width-independent code computes its own virtual modulus without reading physical width. -/
theorem not_readsWidth : ¬entryProgram.ReadsWidth := by
  simp only [entryProgram, program, Code.ReadsWidth, Op.ReadsWidth,
    MemoryWindow.readsWidth_compile, QueriedProduct.not_readsWidth, setup_not_readsWidth,
    Code.not_readsWidth_of_readsWidthBool (c := restoreInput) rfl,
    Code.not_readsWidth_of_readsWidthBool (c := returnOutput) rfl, not_false_eq_true, or_self]

/-! ### Original-parameter width, space and charge bounds -/

/-- The reserved window has a fixed polynomial size in original dimensions and query count. -/
theorem windowSize_le (N Q : ℕ) : windowSize N Q ≤ (2 * (N + Q + 3)) ^ 128 := by
  have hc := Nat.clog_pos (by decide : 1 < (2 : ℕ)) (by omega : 1 < N + Q + 3)
  have hp := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < N + Q + 3)
  have he : Nat.clog 2 (N + Q + 3) = (Nat.clog 2 (N + Q + 3)).pred + 1 :=
    (Nat.succ_pred_eq_of_pos hc).symm
  have hceil : 2 ^ Nat.clog 2 (N + Q + 3) ≤ 2 * (N + Q + 3) := by
    rw [he, pow_succ]
    omega
  have h := Nat.pow_le_pow_left hceil 128
  simpa only [windowSize, sourceWidth, ← pow_mul, Nat.mul_comm 128] using h

/-- The reserved window grows monotonically with the row and query occurrence counts. -/
theorem windowSize_mono {N N' Q Q' : ℕ} (hN : N ≤ N') (hQ : Q ≤ Q') :
    windowSize N Q ≤ windowSize N' Q' :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 128 (Nat.clog_mono_right 2 (by omega)))

/-- The reserved window grows monotonically with the query occurrence count. -/
theorem windowSize_mono_right (N : ℕ) : Monotone (windowSize N) := fun _ _ hQ =>
  windowSize_mono le_rfl hQ

/-- Every physical width at least a positive logarithmic threshold admits the complete runtime
window and all setup/return addresses. No intermediate-fit certificate is needed. -/
theorem physical_fits {W b N Q : ℕ}
    (hW : 256 * Nat.clog 2 (b + N + Q + 5) ≤ W) :
    Fits W (b + 4 * windowSize N Q + 1024) := by
  let c := Nat.clog 2 (b + N + Q + 5)
  have hc : 0 < c := Nat.clog_pos (by decide) (by omega)
  have hceil := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (b + N + Q + 5)
  change b + N + Q + 5 ≤ 2 ^ c at hceil
  have hm : windowSize N Q ≤ 2 ^ (128 * c) := by
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_left 128
    exact Nat.clog_mono_right 2 (by omega)
  have hb : b ≤ 2 ^ (128 * c) := by
    have he : c ≤ 128 * c := by omega
    exact (show b ≤ 2 ^ c by omega).trans (Nat.pow_le_pow_right (by decide) he)
  have hpos : 1 ≤ 2 ^ (128 * c) := Nat.one_le_pow _ _ (by decide)
  have hsum : b + 4 * windowSize N Q + 1024 < 2 ^ (128 * c + 11) := by
    rw [pow_add]
    norm_num only [Nat.reducePow]
    omega
  exact hsum.trans_le (Nat.pow_le_pow_right (by decide) (by change 256 * c ≤ W at hW; omega))

/-- Full standalone charge (including its base load and halt): constant-factor actual product
cost plus linear adaptation. No bulk-window or caller-catalogue copy is hidden in this bound. -/
theorem timeBound_le {m N : ℕ} (qs : List (Fin N × Fin N)) :
    timeBound (m := m) qs + 3 ≤
      3 * (QueriedProduct.timeBound (show m ≤ 19 * m by omega) qs + 1) +
        2048 * (N * D m + qs.length + 1) := by
  have hlog : Nat.clog 2 (N + qs.length + 3) ≤ N + qs.length + 3 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hD : 0 < D m := Nat.pow_pos (by decide)
  have hND : N ≤ N * D m := Nat.le_mul_of_pos_right N hD
  unfold timeBound coreTime QueriedProduct.inputEnd
  omega

/-- Under distinct-position sparsity, every duplicate occurrence retains its additive charge.
This quantitative saving bounds the real callable program, including initialization and halt. -/
theorem thin_timeBound {m N : ℕ} (qs : List (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hQ : qs.toFinset.card * 2 ^ m ≤ N ^ 2) :
    ((timeBound (m := m) qs + 3 : ℕ) : ℝ) ≤
      262144 * ((19 * m + 1 : ℕ) : ℝ) *
        (65 * ((D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) + qs.length) := by
  have hNpos : 0 < N := (Nat.pow_pos (Nat.pow_pos (by decide : 0 < (4 : ℕ)))).trans_le hN
  have hp := ((Nat.le_add_right (1 + N * D m) (2 ^ (19 * m))).trans
    (Nat.le_add_right _ (2 * numBands (19 * m) m N * 10 ^ (19 * m)))).trans
    (preparation_shape_le (show m ≤ 19 * m by omega) hNpos)
  have he := encodings_total_le m N hN
  have hlinear : ((N * D m + qs.length + 1 : ℕ) : ℝ) ≤
      10 * ((D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) + qs.length := by
    cast_linarith only [hp, he]
  have hbase := QueriedProduct.thin_timeBound m N qs hN hQ
  have hL : (1 : ℝ) ≤ ((19 * m + 1 : ℕ) : ℝ) := by norm_cast; omega
  have hG : 0 ≤ (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by positivity
  cast_nlinarith only [timeBound_le (m := m) qs, hbase, hlinear, mul_nonneg (sub_nonneg.mpr hL) hG,
    mul_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg (α := ℝ) qs.length), hG]

/-- Occurrence sparsity absorbs the duplicate charge and yields the complete charged saving. -/
theorem thin_timeBound_sparse {m N : ℕ} (qs : List (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hQ : qs.length * 2 ^ m ≤ N ^ 2) :
    ((timeBound (m := m) qs + 3 : ℕ) : ℝ) ≤
      17301504 * ((19 * m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by
  have hset : qs.toFinset.card * 2 ^ m ≤ N ^ 2 :=
    (Nat.mul_le_mul_right _ (List.toFinset_card_le qs)).trans hQ
  have h := thin_timeBound qs hN hset
  have hQr : (qs.length : ℝ) * (2 : ℝ) ^ m ≤ (N : ℝ) ^ 2 := by exact_mod_cast hQ
  have hlen := mul_le_mul_of_nonneg_left hQr (saving_pos m).le
  have hpow : 1 ≤ saving m * (2 : ℝ) ^ m := by
    rw [← saving_mul_two_rpow m]
    apply mul_le_mul_of_nonneg_left _ (saving_pos m).le
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hlen' : (qs.length : ℝ) ≤
      (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
    rw [← saving_eq_D_rpow]
    nlinarith only [hlen, mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg qs.length :
      (0 : ℝ) ≤ qs.length)]
  have hL : 0 ≤ ((19 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfinal : ((timeBound (m := m) qs + 3 : ℕ) : ℝ) ≤
      17301504 * ((19 * m + 1 : ℕ) : ℝ) *
        ((D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) := by
    nlinarith only [h, mul_nonneg hL (sub_nonneg.mpr hlen')]
  rw [Real.rpow_neg (by positivity)] at hfinal
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hfinal

/-! ### Every-wide-width initialized callable products -/

/-- Positive logarithmic physical width derived entirely from original input and caller data. -/
@[expose] def admissionWidth (caller : List ℕ) (N Q P : ℕ) : ℕ :=
  256 * Nat.clog 2 (inputBase caller + N + Q + P + 5)

/-- The concrete threshold remains positive at all boundary parameters. -/
theorem admissionWidth_pos (caller : List ℕ) (N Q P : ℕ) : 0 < admissionWidth caller N Q P :=
  Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))

/-- Under the caller-context width threshold, initial data whose registers and memory words are
all bounded by `P` is physically bounded. -/
theorem context_bounded {W b N Q P : ℕ} {x : Data 163}
    (hregs : ∀ i, x.regs i ≤ P) (hmem : ∀ a, x.mem a ≤ P)
    (hW : 256 * Nat.clog 2 (b + N + Q + P + 5) ≤ W) : x.Bounded W := by
  have hP : Fits W P := fits_of_lt_clog_le (by omega : P < b + N + Q + P + 5) (by omega)
  exact ⟨fun i => hP.of_le (hregs i), fun a => hP.of_le (hmem a)⟩

/-- The caller-context width threshold also admits the runtime window at base `b`. -/
theorem context_window_fits {W b N Q P : ℕ}
    (hW : 256 * Nat.clog 2 (b + N + Q + P + 5) ≤ W) :
    Fits W (b + 4 * windowSize N Q + 1024) := by
  apply physical_fits
  have h := Nat.clog_mono_right 2 (by omega : b + N + Q + 5 ≤ b + N + Q + P + 5)
  omega

/-- Physical admission covers both the computed virtual window and all caller-prefix words. -/
theorem admission_bounds {W N Q P : ℕ} (caller : List ℕ)
    (hP : ∀ v ∈ caller, v ≤ P) (hW : admissionWidth caller N Q P ≤ W) :
    Fits W (inputBase caller + 4 * windowSize N Q + 1024) ∧
      ∀ v ∈ caller, Fits W v := by
  refine ⟨context_window_fits hW, ?_⟩
  intro v hv
  exact fits_of_lt_clog_le (by have := hP v hv; omega :
    v < inputBase caller + N + Q + P + 5) (by unfold admissionWidth at hW; omega)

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
theorem runs_caller {W b m N P : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 163) (hb : x.regs Reg.base = b)
    (hinput : ∀ a, a < QueriedProduct.inputEnd m N qs.length →
      x.mem (b + a) =
        (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hN : D m ^ 18 ≤ N) (hregs : ∀ i, x.regs i ≤ P) (hmem : ∀ a, x.mem a ≤ P)
    (hW : 256 * Nat.clog 2 (b + N + qs.length + P + 5) ≤ W) :
    ∃ y n, n ≤ timeBound (m := m) qs ∧
      Runs W (program.program Reg.result) ⟨0, x⟩ ⟨program.size, y⟩ n ∧
      Executes W (program.program Reg.result) ⟨0, x⟩
        (b + QueriedProduct.outputBase (19 * m) m N qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (19 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length → y.mem (b + a) = x.mem (b + a)) ∧
      (∀ a, a < b ∨ b + windowSize N qs.length ≤ a → y.mem a = x.mem a) := by
  have hfit : Fits W (b + 4 * windowSize N qs.length + 1024) := context_window_fits hW
  obtain ⟨y, hy, yr, yb, yM, hv, hi, hf⟩ := exec X Y qs x hb hinput hX hY hN hfit
  have ybound := hy.bounded (context_bounded hregs hmem hW)
  obtain ⟨n, hn, hy⟩ := hy
  refine ⟨y, n, hn, ?_, ?_, ybound, hv, hi, hf⟩
  · simpa only [Nat.zero_add] using hy.runs (pc := 0)
      (p := program.program Reg.result) (Program.Contains.self _).append_left
  · simpa only [yr] using hy.executes Reg.result

/-- At every admitted physical width, the initialized callable program returns all requested
exact product words and preserves caller/local-input memory. No sparsity premise is used. -/
theorem runs_wide {W m N P : ℕ} (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hP : ∀ v ∈ caller, v ≤ P) (hW : admissionWidth caller N qs.length P ≤ W) :
    InputFits W (input caller X Y qs) ∧
    ∃ y n, n + 1 ≤ timeBound (m := m) qs + 3 ∧
      Runs W (entryProgram.program Reg.result) (State.init (input caller X Y qs))
        ⟨entryProgram.size, y⟩ n ∧
      Executes W (entryProgram.program Reg.result) (State.init (input caller X Y qs))
        (inputBase caller + QueriedProduct.outputBase (19 * m) m N qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (inputBase caller + (QueriedProduct.outputBase (19 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length →
        y.mem (inputBase caller + a) =
          (State.init (input caller X Y qs) : State 163).data.mem (inputBase caller + a)) ∧
      (∀ a, a < inputBase caller ∨ inputBase caller + windowSize N qs.length ≤ a →
        y.mem a = (State.init (input caller X Y qs) : State 163).data.mem a) := by
  obtain ⟨hfit, hcaller⟩ := admission_bounds caller hP hW
  obtain ⟨hi, y, n, hn, hr, he, hy, hv, hin, hf⟩ := runs caller X Y qs hN hX hY hcaller hfit
  exact ⟨hi, y, n, by omega, hr, he, hy, hv, hin, hf⟩

/-- Every initialized prefix, including raw dirty loads before normalization, fits the admitted
physical width. Outside the explicit original input the initialized memory is zero. Thus `P`
in this initialized interface need only bound the protected caller prefix. -/
theorem bounded_reachable {W m N P k : ℕ} (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hP : ∀ v ∈ caller, v ≤ P) (hW : admissionWidth caller N qs.length P ≤ W)
    {z : State 163}
    (hz : Runs W (entryProgram.program Reg.result) (State.init (input caller X Y qs)) z k) :
    z.data.Bounded W := by
  obtain ⟨hfit, hcaller⟩ := admission_bounds caller hP hW
  exact hz.bounded_init (input_fits caller X Y qs hN hX hY hcaller hfit)

/-- Complete actual initialized thin saving, including base loading, all translated memory
accesses, span normalization and halt. The occurrence bound is explicit and stronger than a
distinct-set bound for lists containing duplicate requests. -/
theorem runs_thin {W m N P : ℕ} (caller : List ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hN : D m ^ 18 ≤ N) (hQ : qs.length * 2 ^ m ≤ N ^ 2)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hP : ∀ v ∈ caller, v ≤ P) (hW : admissionWidth caller N qs.length P ≤ W) :
    InputFits W (input caller X Y qs) ∧
    ∃ y n,
      Runs W (entryProgram.program Reg.result) (State.init (input caller X Y qs))
        ⟨entryProgram.size, y⟩ n ∧
      Executes W (entryProgram.program Reg.result) (State.init (input caller X Y qs))
        (inputBase caller + QueriedProduct.outputBase (19 * m) m N qs.length) (n + 1) ∧
      ((n + 1 : ℕ) : ℝ) ≤
        17301504 * ((19 * m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (inputBase caller + (QueriedProduct.outputBase (19 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length →
        y.mem (inputBase caller + a) =
          (State.init (input caller X Y qs) : State 163).data.mem (inputBase caller + a)) ∧
      (∀ a, a < inputBase caller ∨ inputBase caller + windowSize N qs.length ≤ a →
        y.mem a = (State.init (input caller X Y qs) : State 163).data.mem a) := by
  obtain ⟨hi, y, n, hn, hr, he, hy, hv, hin, hf⟩ := runs_wide caller X Y qs hN hX hY hP hW
  have hnR : ((n + 1 : ℕ) : ℝ) ≤ (timeBound (m := m) qs + 3 : ℕ) := by exact_mod_cast hn
  exact ⟨hi, y, n, hr, he, hnR.trans (thin_timeBound_sparse qs hN hQ), hy, hv, hin, hf⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableProduct
