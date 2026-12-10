/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Exec
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BandBounds
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Magnitude
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.RealLog

/-!
# Flat execution, width admission and thin-regime bounds for queried products

Establishes polynomial thin-regime layout envelopes at levels `m ≤ L ≤ 21 * m`, flat initialized
execution with constant width-independent code size, positive original-input width admission, and
the finite `N² / D^(1/18)` thin-product saving.

## Main definitions

* `QueriedProduct.admissionWidth`: sufficient physical width derived from original parameters.

## Main results

* `QueriedProduct.thin_base_bounds`, `QueriedProduct.thin_envelopes_of_le`: polynomial magnitude,
  word-budget and memory-end envelopes for `m ≤ L ≤ 21 * m` in the thin regime.
* `QueriedProduct.runs`, `QueriedProduct.runs_wide`: initialized flat execution at every admitted
  width, with constant width-free code (`QueriedProduct.program_length_le`,
  `QueriedProduct.not_readsWidth`).
* `QueriedProduct.thin_timeBound`, `QueriedProduct.thin_timeBound_sparse`: finite thin-regime
  instruction savings.
* `QueriedProduct.thin_envelopes`, `QueriedProduct.thin_admissionWidth_le`,
  `QueriedProduct.runs_thin`: logarithmic width admission and initialized thin execution.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Thin-regime layout envelopes -/

private theorem thin_envelopes_of_bounds {L m N Q A Z : ℕ}
    (hz : 1 ≤ Z) (hN0 : N ≤ Z) (hQ0 : Q ≤ Z) (hA0 : A ≤ Z)
    (h10 : 10 ^ L ≤ Z) (h2 : 2 ^ L ≤ Z) (h7 : 7 ^ L ≤ Z) (hL : L ≤ Z)
    (hD : D m ≤ Z) (hB : numBands L m N ≤ Z) (hall : PrunedQuery.epochAllowance L ≤ 2 * Z) :
    magnitudeBound L A + wordBudget L m N Q + 1 ≤ 2 ^ 40 * Z ^ 5 ∧
      memoryEnd L m N Q ≤ 128 * Z ^ 2 := by
  have hz1 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hz
  have hz2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by decide) _
  have hz23 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hz (by decide)
  have hz35 : Z ^ 3 ≤ Z ^ 5 := Nat.pow_le_pow_right hz (by decide)
  have hZ1 : (Z + 1) * Z = Z ^ 2 + Z := by rw [Nat.add_mul, Nat.one_mul, ← sq]
  have hii : inputEnd m N Q ≤ 9 * Z ^ 2 := by
    calc inputEnd m N Q ≤ 5 + 2 * (Z * Z) + 2 * Z := by dsimp only [inputEnd]; gcongr
      _ ≤ 9 * Z ^ 2 := by rw [← sq]; omega
  have hbe : BandPreparation.memoryEnd L m N ≤ 21 * Z ^ 2 := by
    calc BandPreparation.memoryEnd L m N
        ≤ ((4 + 2 * (Z * Z) + (2 + Z + Z) + Z) + (4 + 2 * (Z * Z)) + Z + Z) + 2 * Z * Z := by
          simp only [BandPreparation.memoryEnd, BandPreparation.catalogueBase,
            BandPreparation.tableBase, BandPreparation.inverseBase, BandPreparation.snapshotBase,
            BandPreparation.inputEnd, Encoding.scratchBase, Encoding.outputBase]
          gcongr
      _ ≤ 21 * Z ^ 2 := by rw [mul_assoc 2 Z Z, ← sq]; omega
  have hwe : Wanted.memoryLimit L m N Q ≤ 15 * Z ^ 2 := by
    calc Wanted.memoryLimit L m N Q ≤ 6 + 4 * Z + 2 * Z + 3 * Z ^ 2 := by
          rw [Wanted.memoryLimit_eq]; gcongr
      _ ≤ 15 * Z ^ 2 := by omega
  have hcc : codeBase L m N Q ≤ 56 * Z ^ 2 := by
    calc codeBase L m N Q ≤ (21 * Z ^ 2 + 15 * Z ^ 2 + 9 * Z ^ 2) + 9 * Z ^ 2 + Z ^ 2 + 1 := by
          dsimp only [codeBase, offsetBase, snapshotBase]; gcongr
      _ ≤ 56 * Z ^ 2 := by omega
  have hou : outputBase L m N Q ≤ 59 * Z ^ 2 := by
    calc outputBase L m N Q ≤ 56 * Z ^ 2 + Z + Z + Z := by
          dsimp only [outputBase, groupedBase, originalBase]; gcongr
      _ ≤ 59 * Z ^ 2 := by omega
  have hff : scratchBase L m N Q ≤ 60 * Z ^ 2 := by
    calc scratchBase L m N Q ≤ 59 * Z ^ 2 + Z := by dsimp only [scratchBase]; gcongr
      _ ≤ 60 * Z ^ 2 := by omega
  have hee : memoryEnd L m N Q ≤ 128 * Z ^ 2 := by
    calc memoryEnd L m N Q ≤ 60 * Z ^ 2 + 4 * (Z + 1) + 2 * (Z + 1) * Z + Z := by
          dsimp only [memoryEnd, stampBase]; gcongr
      _ ≤ 128 * Z ^ 2 := by rw [Nat.mul_assoc 2, hZ1]; omega
  have hep : epochBound L m N ≤ 3 * Z ^ 3 := by
    calc epochBound L m N ≤ Z ^ 2 * (1 + 2 * Z) := by dsimp only [epochBound]; gcongr
      _ = Z ^ 2 + 2 * Z ^ 3 := by ring
      _ ≤ 3 * Z ^ 3 := by omega
  have hbb : BandPreparation.wordBudget L m N ≤ 2048 * Z ^ 2 := by
    calc BandPreparation.wordBudget L m N
        ≤ 256 * (Z + Z + Z * Z + Z + Z + 2 * Z * Z + 1) := by
          dsimp only [BandPreparation.wordBudget]; gcongr
      _ ≤ 2048 * Z ^ 2 := by rw [mul_assoc 2 Z Z, ← sq]; omega
  have hwb : Wanted.wordBudget L m N Q ≤ 2 ^ 20 * Z ^ 2 := by
    have hrb : Wanted.routeBudget L m N (Wanted.tableAddress L Q) ≤ 1024 * Z ^ 2 := by
      calc Wanted.routeBudget L m N (Wanted.tableAddress L Q)
          ≤ 64 * (Z + Z + (Z * 2 + 5 + Z) + Z ^ 2 + Z + Z + 1) := by
            dsimp only [Wanted.routeBudget, Wanted.tableAddress, Wanted.inputLimit]; gcongr
        _ ≤ 1024 * Z ^ 2 := by omega
    calc Wanted.wordBudget L m N Q
        ≤ 256 * (2048 * Z ^ 2 + 1024 * Z ^ 2 + 15 * Z ^ 2 + Z + Z + Z + Z ^ 2 + Z + Z + 16) := by
          dsimp only [Wanted.wordBudget]; gcongr
      _ ≤ 2 ^ 20 * Z ^ 2 := by omega
  have hkb : PrunedQuery.kernelBudget L (scratchBase L m N Q)
      (BandPreparation.memoryEnd L m N) (BandPreparation.memoryEnd L m N)
      (codeBase L m N Q) (outputBase L m N Q) Q (epochBound L m N) ≤ 4096 * Z ^ 3 := by
    calc PrunedQuery.kernelBudget L (scratchBase L m N Q)
          (BandPreparation.memoryEnd L m N) (BandPreparation.memoryEnd L m N)
          (codeBase L m N Q) (outputBase L m N Q) Q (epochBound L m N)
        ≤ (256 * (Z + 1) * Z + 32 * Z + 512) +
            ((8 * (60 * Z ^ 2) + 64 * (Z + 1) * Z + 21 * Z ^ 2 + 21 * Z ^ 2 + 2 * Z +
              (3 * Z ^ 3 + 1) + 2 * Z + 128) + 4 * (56 * Z ^ 2 + 59 * Z ^ 2 + Z + 1)) := by
          dsimp only [PrunedQuery.kernelBudget, PrunedQuery.addressBound,
            PrunedQuery.evaluationBudget, PrunedQuery.nodeBudget]
          gcongr
      _ ≤ 4096 * Z ^ 3 := by rw [Nat.mul_assoc 256, Nat.mul_assoc 64, hZ1]; omega
  have hab : wordBudget L m N Q ≤ 2 ^ 32 * Z ^ 3 := by
    calc wordBudget L m N Q
        ≤ 1024 * (2048 * Z ^ 2 + 2 ^ 20 * Z ^ 2 + 4096 * Z ^ 3 + 128 * Z ^ 2 +
            9 * Z ^ 2 + Z + Z + Z + 16) := by
          dsimp only [wordBudget]; gcongr
      _ ≤ 2 ^ 32 * Z ^ 3 := by omega
  have hmg : magnitudeBound L A ≤ 4 * Z ^ 5 := by
    calc magnitudeBound L A ≤ Z * Z + Z * Z + Z * ((Z * Z) * (Z * Z)) + Z := by
          dsimp only [magnitudeBound, PrunedQuery.magnitudeBound]; gcongr
      _ ≤ 4 * Z ^ 5 := by
          ring_nf
          omega
  exact ⟨by omega, hee⟩

/-- Common base bounds for `Z = (N + Q + A + 2) ^ 2` in the thin regime `D m ^ 18 ≤ N` at any
level `L ≤ 21 * m`. -/
public theorem thin_base_bounds {L m N Q A : ℕ} (hL21 : L ≤ 21 * m) (hN : D m ^ 18 ≤ N) :
    let Z := (N + Q + A + 2) ^ 2
    1 ≤ Z ∧ N ≤ Z ∧ Q ≤ Z ∧ A ≤ Z ∧ 10 ^ L ≤ Z ∧ 7 ^ L ≤ Z ∧ L ≤ Z := by
  let S := N + Q + A + 2
  let Z := S ^ 2
  have hs : 2 ≤ S := by dsimp only [S]; omega
  have hz : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hsz : S ≤ Z := Nat.le_self_pow (by decide) _
  have hNN : N ≤ S := by dsimp only [S]; omega
  have hp : 10 ^ L ≤ N ^ 2 := by
    calc 10 ^ L ≤ 10 ^ (21 * m) := Nat.pow_le_pow_right (by decide) hL21
      _ = (10 ^ 21) ^ m := by rw [pow_mul]
      _ ≤ (4 ^ 36) ^ m := Nat.pow_le_pow_left (by decide) m
      _ = (D m ^ 18) ^ 2 := by simp only [D, ← pow_mul]; exact congrArg _ (by ring)
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  have h10 : 10 ^ L ≤ Z := hp.trans (Nat.pow_le_pow_left hNN 2)
  exact ⟨hz, hNN.trans hsz, (show Q ≤ S by dsimp only [S]; omega).trans hsz,
    (show A ≤ S by dsimp only [S]; omega).trans hsz, h10,
    (Nat.pow_le_pow_left (by decide : 7 ≤ 10) _).trans h10,
    (Nat.lt_pow_self (by decide : 1 < 10)).le.trans h10⟩

/-- **Thin-regime envelopes at any level up to `21 * m`.** In the source regime
`D m ^ 18 ≤ N`, at every level `L` with `m ≤ L ≤ 21 * m`, the layout's magnitude, word budget
and memory end are bounded by explicit polynomials in `N + Q + A + 2`. The deliberately loose
integer constants leave a uniform logarithmic-width margin. -/
public theorem thin_envelopes_of_le (L m N Q A : ℕ) (hm : m ≤ L) (hL21 : L ≤ 21 * m)
    (hN : D m ^ 18 ≤ N) :
    magnitudeBound L A + wordBudget L m N Q + 1 ≤ 2 ^ 40 * (N + Q + A + 2) ^ 10 ∧
      memoryEnd L m N Q ≤ 128 * (N + Q + A + 2) ^ 4 := by
  let Z := (N + Q + A + 2) ^ 2
  obtain ⟨hz, hN0, hQ0, hA0, h10, h7, hL⟩ := thin_base_bounds (Q := Q) (A := A) hL21 hN
  have h2 : 2 ^ L ≤ Z := (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _).trans h10
  have hD : D m ≤ Z := ((Nat.le_self_pow (by decide : 18 ≠ 0) _).trans hN).trans hN0
  have hbandpos : 0 < bandSize L m := Nat.mul_pos (K0_pos hm) (N0_pos _ _)
  have hB : numBands L m N ≤ Z := by
    refine (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hbandpos).mpr ?_)).trans hN0
    have := Nat.le_mul_of_pos_right N hbandpos
    rw [Nat.succ_mul]
    omega
  have hall : PrunedQuery.epochAllowance L ≤ 2 * Z := by
    unfold PrunedQuery.epochAllowance
    omega
  simpa only [Z, ← pow_mul, Nat.reduceMul] using
    thin_envelopes_of_bounds hz hN0 hQ0 hA0 h10 h2 h7 hL hD hB hall

/-! ### Initialized flat execution and code bounds -/

/-- The full flattened instruction list, including halt, is fixed independently of the input. -/
public theorem program_length_le (bits : Bool) :
    (program bits |>.program Reg.output).length ≤ 32768 := by
  simp only [Code.program, List.length_append, Code.length_assemble, List.length_singleton]
  cases bits <;> decide +kernel

/-- Neither mode reads the physical width; the same fixed code runs at every admitted width. -/
public theorem not_readsWidth (bits : Bool) : ¬(program bits).ReadsWidth := by
  cases bits <;> exact Code.not_readsWidth_of_readsWidthBool rfl

/-- Original matrices and coordinates initialize the real native run. The charged prefix
reaches the same memory that contains all product values, and its next instruction halts. -/
public theorem runs {w L m N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N qs.length)) :
    InputFits (w + 2) (input bits L X Y qs) ∧
    ∃ y n, n ≤ timeBound hm qs ∧
      Runs (w + 2) ((program bits).program Reg.output) (State.init (input bits L X Y qs))
        ⟨(program bits).size, y⟩ n ∧
      Executes (w + 2) ((program bits).program Reg.output) (State.init (input bits L X Y qs))
        (outputBase L m N qs.length) (n + 1) ∧ y.Bounded (w + 2) ∧
      (∀ i : Fin qs.length, y.mem (outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, ¬(inputEnd m N qs.length ≤ a ∧ a < memoryEnd L m N qs.length) →
        y.mem a = (State.init (input bits L X Y qs) : State 160).data.mem a) := by
  have hi := input_fits hw hm bits X Y qs hX hY hmag hfit
  obtain ⟨y, he, hp, hv, hf⟩ := exec hw hm bits X Y qs
    (State.init (input bits L X Y qs)).data (by intro _ _ _; rfl) hX hY hbits hmag hfit
  have hy := he.bounded (Data.Bounded.init hi)
  obtain ⟨n, hn, he⟩ := he
  refine ⟨hi, y, n, hn, ?_, ?_, hy, hv, hf⟩
  · simpa only [Nat.zero_add, State.init] using he.runs (pc := 0)
      (p := (program bits).program Reg.output) (Program.Contains.self _).append_left
  · simpa only [hp.output, State.init] using he.executes Reg.output

/-- Every reachable initialized prefix is bounded at the same physical width. -/
public theorem bounded_reachable {w L m N A n : ℕ} (hw : 0 < w) (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ)) (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N qs.length)) {y : State 160}
    (hy :
      Runs (w + 2) ((program bits).program Reg.output) (State.init (input bits L X Y qs)) y n) :
    y.data.Bounded (w + 2) := hy.bounded_init (input_fits hw hm bits X Y qs hX hY hmag hfit)

/-! ### Positive original-input width admission -/

/-- An original-input-derived sufficient physical width, including the existing two-bit
native signed-kernel margin. It is not read by the native program. -/
@[expose] public def admissionWidth (L m N Q A : ℕ) : ℕ :=
  Nat.clog 2 (magnitudeBound L A + wordBudget L m N Q + 1) + 3

/-- The physical threshold is strictly positive even for empty and zero-magnitude inputs. -/
public theorem admissionWidth_pos (L m N Q A : ℕ) : 0 < admissionWidth L m N Q A := by
  unfold admissionWidth
  omega

/-- Mathlib's ceiling logarithm supplies both numerical admission hypotheses. -/
public theorem admission_bounds {W L m N Q A : ℕ} (hW : admissionWidth L m N Q A ≤ W) :
    0 < W - 2 ∧ magnitudeBound L A < 2 ^ ((W - 2) - 1) ∧ Fits W (wordBudget L m N Q) := by
  unfold admissionWidth at hW
  have hs : Nat.clog 2 (magnitudeBound L A + wordBudget L m N Q + 1) ≤ (W - 2) - 1 := by omega
  exact ⟨by omega, fits_of_lt_clog_le (by omega) hs,
    fits_of_lt_clog_le (by omega) (hs.trans (by omega))⟩

/-- Both real input modes run at every sufficiently wide physical width. All product values,
the charged halt and complete restored-input/outside frame refer to the same actual run. -/
public theorem runs_wide {W L m N A : ℕ} (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hW : admissionWidth L m N qs.length A ≤ W) :
    InputFits W (input bits L X Y qs) ∧
    ∃ y n, n ≤ timeBound hm qs ∧
      Runs W ((program bits).program Reg.output) (State.init (input bits L X Y qs))
        ⟨(program bits).size, y⟩ n ∧
      Executes W ((program bits).program Reg.output) (State.init (input bits L X Y qs))
        (outputBase L m N qs.length) (n + 1) ∧ y.Bounded W ∧
      (∀ i : Fin qs.length, y.mem (outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, ¬(inputEnd m N qs.length ≤ a ∧ a < memoryEnd L m N qs.length) →
        y.mem a = (State.init (input bits L X Y qs) : State 160).data.mem a) := by
  obtain ⟨hw, hmagnitude, haddress⟩ := admission_bounds hW
  have htwo : W - 2 + 2 = W := by unfold admissionWidth at hW; omega
  simpa only [htwo] using
    runs hw hm bits X Y qs hX hY hbits hmagnitude (by simpa only [htwo] using haddress)

/-! ### Quantitative saving for queried products -/

/-- The source's distinct-position sparsity condition retains an explicit charge for list
multiplicity. Every actual copy, conversion, producer, tile, epoch and report is included. -/
public theorem thin_timeBound (m N : ℕ) (qs : List (Fin N × Fin N))
    (hN : D m ^ 18 ≤ N) (hW : qs.toFinset.card * 2 ^ m ≤ N ^ 2) :
    ((timeBound (show m ≤ 19 * m by omega) qs + 1 : ℕ) : ℝ) ≤
      65536 * ((19 * m + 1 : ℕ) : ℝ) *
        (65 * ((D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) + qs.length) := by
  have hm : m ≤ 19 * m := by omega
  have hNpos : 0 < N := (Nat.pow_pos (show 0 < D m from Nat.pow_pos (by decide))).trans_le hN
  have henc := encodings_total_le m N hN
  have htiles := minutiae_total_le m N qs.toFinset hN hW
  have hleaves := total_leaves_le (MaskTable.layout hm) qs.toFinset hN hW
  have hc : (tiles (19 * m) m N).card = numBands (19 * m) m N ^ 2 := by
    simp only [tiles, Finset.card_product, Finset.card_range, pow_two]
  rw [hc] at htiles
  have hshape : ((1 + N * D m + qs.length + 2 ^ (19 * m) +
      (numBands (19 * m) m N + 1) * 10 ^ (19 * m) + numBands (19 * m) m N ^ 2 +
        ∑ T ∈ tiles (19 * m) m N,
          (leaves (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)).card : ℕ) : ℝ) ≤
      65 * ((D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) + qs.length := by
    have hnonneg : 0 ≤ (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by positivity
    cast_nlinarith only [preparation_shape_le hm hNpos,
      Nat.le_mul_of_pos_left (10 ^ (19 * m)) (numBands_pos hm hNpos),
      henc, htiles, hleaves, hnonneg]
  refine (Nat.cast_le.mpr (timeBound_le hm qs)).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hshape (by positivity)

/-- A bound on all original occurrences, rather than only distinct coordinates, absorbs
the actual list-input/reporting charge. The final halt is included. -/
public theorem thin_timeBound_sparse (m N : ℕ) (qs : List (Fin N × Fin N))
    (hN : D m ^ 18 ≤ N) (hQ : qs.length * 2 ^ m ≤ N ^ 2) :
    ((timeBound (show m ≤ 19 * m by omega) qs + 1 : ℕ) : ℝ) ≤
      4325376 * ((19 * m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by
  have hW : qs.toFinset.card * 2 ^ m ≤ N ^ 2 :=
    (Nat.mul_le_mul_right _ (List.toFinset_card_le qs)).trans hQ
  have hQ' : (qs.length : ℝ) * (2 : ℝ) ^ m ≤ (N : ℝ) ^ 2 := by exact_mod_cast hQ
  have hlen : (qs.length : ℝ) ≤ (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos qs.length with h0 | hq0
    · rw [h0, Nat.cast_zero]
      positivity
    · have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (lt_of_lt_of_le (by rw [D]; positivity) hN)
      rw [D]
      real_log [hQ', (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h := thin_timeBound m N qs hN hW
  have hfinal : ((timeBound (show m ≤ 19 * m by omega) qs + 1 : ℕ) : ℝ) ≤
      4325376 * ((19 * m + 1 : ℕ) : ℝ) *
        ((D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) := by
    have hL : 0 ≤ ((19 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h, hlen, mul_nonneg hL (sub_nonneg.mpr hlen)]
  rw [Real.rpow_neg (by positivity)] at hfinal
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hfinal

/-! ### Source-regime logarithmic width and thin execution -/

/-- The source regime controls every original power, computed band count and address term.
This is the level-`19 * m` case of `thin_envelopes_of_le`. -/
public theorem thin_envelopes (m N Q A : ℕ) (hN : D m ^ 18 ≤ N) :
    magnitudeBound (19 * m) A + wordBudget (19 * m) m N Q + 1 ≤
        2 ^ 40 * (N + Q + A + 2) ^ 10 ∧
      memoryEnd (19 * m) m N Q ≤ 128 * (N + Q + A + 2) ^ 4 :=
  thin_envelopes_of_le (19 * m) m N Q A (by omega) (by omega) hN

/-- A fixed positive logarithmic-width coefficient suffices throughout the thin regime. -/
public theorem thin_admissionWidth_le (m N Q A : ℕ) (hN : D m ^ 18 ≤ N) :
    admissionWidth (19 * m) m N Q A ≤ 128 * Nat.clog 2 (N + Q + A + 2) := by
  have hpow : magnitudeBound (19 * m) A + wordBudget (19 * m) m N Q + 1 ≤
      2 ^ (40 + 10 * Nat.clog 2 (N + Q + A + 2)) :=
    (thin_envelopes m N Q A hN).1.trans (by nat_log)
  have hc : Nat.clog 2 (magnitudeBound (19 * m) A + wordBudget (19 * m) m N Q + 1) ≤
      40 + 10 * Nat.clog 2 (N + Q + A + 2) := by nat_log
  have hl : 0 < Nat.clog 2 (N + Q + A + 2) := by nat_log
  unfold admissionWidth
  omega

/-- Complete initialized native thin-product execution at a fixed positive logarithmic-width
threshold. Every original occurrence is answered, including duplicates, and halt is charged.
The occurrence-count condition is stated explicitly rather than replaced by set cardinality. -/
public theorem runs_thin {W m N A : ℕ} (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hN : D m ^ 18 ≤ N) (hQ : qs.length * 2 ^ m ≤ N ^ 2)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hW : 128 * Nat.clog 2 (N + qs.length + A + 2) ≤ W) :
    InputFits W (input bits (19 * m) X Y qs) ∧
    ∃ y n,
      Runs W ((program bits).program Reg.output) (State.init (input bits (19 * m) X Y qs))
        ⟨(program bits).size, y⟩ n ∧
      Executes W ((program bits).program Reg.output) (State.init (input bits (19 * m) X Y qs))
        (outputBase (19 * m) m N qs.length) (n + 1) ∧
      ((n + 1 : ℕ) : ℝ) ≤ 4325376 * ((19 * m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 /
        (D m : ℝ) ^ (1 / 18 : ℝ) ∧ y.Bounded W ∧
      (∀ i : Fin qs.length, y.mem (outputBase (19 * m) m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, ¬(inputEnd m N qs.length ≤ a ∧ a < memoryEnd (19 * m) m N qs.length) →
        y.mem a = (State.init (input bits (19 * m) X Y qs) : State 160).data.mem a) := by
  obtain ⟨hi, y, n, hn, hr, he, hy, hv, hf⟩ := runs_wide (show m ≤ 19 * m by omega)
    bits X Y qs hX hY hbits ((thin_admissionWidth_le m N qs.length A hN).trans hW)
  have hnR : ((n + 1 : ℕ) : ℝ) ≤ (timeBound (show m ≤ 19 * m by omega) qs + 1 : ℕ) := by
    exact_mod_cast Nat.add_le_add_right hn 1
  exact ⟨hi, y, n, hr, he, hnR.trans (thin_timeBound_sparse m N qs hN hQ), hy, hv, hf⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
