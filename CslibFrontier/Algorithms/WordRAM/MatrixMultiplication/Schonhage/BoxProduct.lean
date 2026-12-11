/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.FrontProgram
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BoxTradeoffEncoding
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BoxTradeoffExponent
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Exec
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.ThinWidth
import CslibFrontier.Computability.WordRAM.Width
import Mathlib.Tactic.Linarith

/-!
# Routed native box products with one shared geometry

Provides the thin-regime logarithmic width bounds, complete finite work bounds, initialized flat
execution at every admitted width, prefix bounds, and the finite `D^(-8/125)` saving for routed
native box products.

## Main definitions

* `BoxProduct.workShape`: original finite work shape covering routing, bands, retained boxes and
  sparse query occurrences.

## Main results

* `BoxProduct.thin_envelopes`, `BoxProduct.thin_admissionWidth_le`: polynomial magnitude/allocation
  envelopes and logarithmic width at level `21 * m`.
* `BoxProduct.timeBound_le`, `BoxProduct.thin_timeBound`, `BoxProduct.thin_timeBound_rpow`:
  complete work bound and finite `D^(-8/125)` saving at block parameters.
* `BoxProduct.runs`, `BoxProduct.runs_wide`, `BoxProduct.prefix_bounded`: initialized execution
  and width-independent prefix bounds.
* `BoxProduct.runs_thin`: initialized thin-product execution with the finite `D^(-8/125)` saving.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Original-data logarithmic width in the 21m regime -/

/-- Polynomial magnitude/address envelopes at total depth21m. -/
theorem thin_envelopes (m t N Q A : ℕ) (ht : t ≤ m) (hN : D m ^ 18 ≤ N) :
    magnitudeBound (21 * m) A + wordBudget (21 * m) m t N Q + 1 ≤
      2 ^ 60 * (N + Q + A + 2) ^ 12 ∧
    memoryEnd (21 * m) m t N Q ≤ 256 * (N + Q + A + 2) ^ 4 := by
  obtain ⟨hz, hN0, hQ0, hA0, h10, h7, hL⟩ :=
    QueriedProduct.thin_base_bounds (Q := Q) (A := A) le_rfl hN
  set Z := (N + Q + A + 2) ^ 2
  have h0 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hz
  have h1 : Z ≤ Z ^ 2 := Nat.le_self_pow (by decide) _
  have h5 : Z ^ 5 ≤ Z ^ 6 := Nat.pow_le_pow_right hz (by decide)
  have h2 : Z ^ 2 ≤ Z ^ 6 := Nat.pow_le_pow_right hz (by decide)
  have hOld := QueriedProduct.thin_envelopes_of_le (21 * m) m N Q A (by omega) le_rfl hN
  have hOldTotal : QueriedProduct.magnitudeBound (21 * m) A +
      QueriedProduct.wordBudget (21 * m) m N Q + 1 ≤ 2 ^ 40 * Z ^ 5 := by
    simpa only [Z, ← pow_mul, Nat.reduceMul] using hOld.1
  have hOldEnd : QueriedProduct.memoryEnd (21 * m) m N Q ≤ 128 * Z ^ 2 := by
    simpa only [Z, ← pow_mul, Nat.reduceMul] using hOld.2
  have hSlot : (m - t + 1) * 10 ^ (21 * m) ≤ (Z + 1) * Z := Nat.mul_le_mul (by omega) h10
  have hLC : (21 * m + 1) * 10 ^ (21 * m) ≤ (Z + 1) * Z := Nat.mul_le_mul (by omega) h10
  have hK := Nat.count_le (BoxTable.Eligible (21 * m) (m - t))
    (n := (m - t + 1) * 10 ^ (21 * m))
  rw [BoxTable.count_eligible_eq_card_boxes] at hK
  have hDir : directoryBase (21 * m) m N Q ≤ 128 * Z ^ 2 := hOldEnd
  have hRec : recordBase (21 * m) m t N Q ≤ 128 * Z ^ 2 + (Z + 1) * Z := Nat.add_le_add hDir hSlot
  have hVal : valueBase (21 * m) m t N Q ≤ 128 * Z ^ 2 + 4 * ((Z + 1) * Z) := by
    unfold valueBase
    nlinarith only [hRec, hK.trans hSlot]
  have hEnd : memoryEnd (21 * m) m t N Q ≤ 256 * Z ^ 2 := by
    unfold memoryEnd resultBase stackBase BoxQuery.stackCapacity
    nlinarith only [hVal, hK.trans hSlot, hLC, hQ0, h0, h1]
  have hBudget : wordBudget (21 * m) m t N Q ≤
      10000 * (QueriedProduct.wordBudget (21 * m) m N Q + 1024 * Z ^ 2) := by
    unfold wordBudget
    nlinarith only [hEnd, hDir, hRec, hVal, hSlot, hLC, hL, ht, hN0, hQ0, h0, h1]
  have hEnc : encodedBound (21 * m) A ≤ Z * Z := Nat.mul_le_mul h7 hA0
  have h10twice : 10 ^ (2 * (21 * m)) ≤ Z * Z := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul h10 h10
  have hMag : magnitudeBound (21 * m) A ≤
      QueriedProduct.magnitudeBound (21 * m) A + 2 * Z ^ 2 + Z ^ 6 := by
    have hBox : BoxQuery.magnitudeBound (21 * m) (encodedBound (21 * m) A)
        (encodedBound (21 * m) A) ≤ Z * Z + Z * Z + (Z * Z) * ((Z * Z) * (Z * Z)) :=
      Nat.add_le_add (Nat.add_le_add hEnc hEnc) (Nat.mul_le_mul h10twice (Nat.mul_le_mul hEnc hEnc))
    unfold magnitudeBound
    nlinarith only [hBox]
  refine ⟨?_, by simpa only [Z, ← pow_mul, Nat.reduceMul] using hEnd⟩
  have hTotal : magnitudeBound (21 * m) A + wordBudget (21 * m) m t N Q + 1 ≤ 2 ^ 60 * Z ^ 6 := by
    nlinarith only [hOldTotal, hMag, hBudget, h5, h2]
  simpa only [Z, ← pow_mul, Nat.reduceMul] using hTotal

/-- Original-data logarithmic width suffices in the `21*m` box-product regime. -/
theorem thin_admissionWidth_le (m t N Q A : ℕ) (ht : t ≤ m)
    (hN : D m ^ 18 ≤ N) :
    admissionWidth (21 * m) m t N Q A ≤ 128 * Nat.clog 2 (N + Q + A + 2) := by
  let S := N + Q + A + 2
  have hs : 1 < S := by dsimp only [S]; omega
  have hl := Nat.clog_pos (by decide : 1 < (2 : ℕ)) hs
  have hp := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) S
  have he := (thin_envelopes m t N Q A ht hN).1
  have hpow : magnitudeBound (21 * m) A + wordBudget (21 * m) m t N Q + 1 ≤
      2 ^ (60 + 12 * Nat.clog 2 S) := by
    calc _ ≤ 2 ^ 60 * S ^ 12 := he
      _ ≤ 2 ^ 60 * (2 ^ Nat.clog 2 S) ^ 12 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hp 12)
      _ = _ := by rw [pow_add, ← pow_mul, Nat.mul_comm (Nat.clog 2 S) 12]
  have hc := (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).mpr hpow
  unfold admissionWidth
  dsimp only [S] at hc hl
  omega

/-! ### Complete finite work bound for the box-product ledger -/

/-- Original finite work of input/routing, shared encodings, all retained tiles and queries. -/
@[expose] def workShape (L m t N Q : ℕ) : ℕ :=
  1 + N * D m + Q + 2 ^ L + (numBands L m N + 1) * 10 ^ L +
    numBands L m N ^ 2 * ((boxes L m t).card + 1) +
    Q * (∑ d ∈ Finset.range (t + 1), alpha m d)

private theorem frontTime_le (L m N Q : ℕ) :
    frontTime L m N Q + (9 * Q + 3) + (7 * QueriedProduct.inputEnd m N Q + 12) + 1 ≤
      16384 * (L + 1) *
        (1 + N * D m + Q + 2 ^ L + (numBands L m N + 1) * 10 ^ L + numBands L m N ^ 2) := by
  unfold frontTime thresholdTime QueriedProduct.routingTimeBound Wanted.timeBound
    BandPreparation.timeBound QueriedProduct.inputEnd
  nlinarith only [Nat.zero_le L, Nat.zero_le (2 ^ L), Nat.zero_le (10 ^ L),
    Nat.zero_le (L * 10 ^ L), Nat.zero_le (N * D m), Nat.zero_le (L * (N * D m)),
    Nat.zero_le Q, Nat.zero_le (L * Q), Nat.zero_le (L * 2 ^ L),
    Nat.zero_le (numBands L m N * 10 ^ L), Nat.zero_le (L * (numBands L m N * 10 ^ L)),
    Nat.zero_le (numBands L m N ^ 2), Nat.zero_le (L * numBands L m N ^ 2)]

/-- The complete native ledger, including halt, has one shared preparation term and
occurrence-sensitive sparse work. No source running-time law is assumed. -/
theorem timeBound_le {L m N : ℕ} (hm : m ≤ L) (t : ℕ) (qs : List (Fin N × Fin N)) :
    timeBound L m t qs + 1 ≤ 32768 * (L + 1) ^ 2 * workShape L m t N qs.length := by
  let S := workShape L m t N qs.length
  let G := (L + 1) ^ 2
  have hG : 1 ≤ G := by dsimp only [G]; nlinarith only [Nat.zero_le L]
  have hLG : L + 1 ≤ G := by dsimp only [G]; nlinarith only [Nat.zero_le L]
  have hS : 0 < S := by dsimp only [S, workShape]; positivity
  have hF : 1 + N * D m + qs.length + 2 ^ L + (numBands L m N + 1) * 10 ^ L +
      numBands L m N ^ 2 ≤ S := by
    have := Nat.le_mul_of_pos_right (numBands L m N ^ 2) (by omega : 0 < (boxes L m t).card + 1)
    dsimp only [S, workShape]
    omega
  have hQ : qs.length ≤ S :=
    le_add_right (le_add_right (le_add_right (le_add_right (Nat.le_add_left _ _))))
  have hA : qs.length * (∑ d ∈ Finset.range (t + 1), alpha m d) ≤ S :=
    Nat.le_add_left _ _
  have hf := (frontTime_le L m N qs.length).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hLG) hF)
  have hg := (BoxTable.geometryTime_le L m t hm).trans (Nat.mul_le_mul_left (64 * G)
    (show 10 ^ L ≤ S from
      le_add_right (le_add_right (le_add_left (Nat.le_mul_of_pos_left _ (by omega))))))
  have ht : numBands L m N ^ 2 * (328 * (boxes L m t).card + 65) ≤ 328 * G * S := by
    calc _ ≤ 328 * (numBands L m N ^ 2 * ((boxes L m t).card + 1)) := by
              nlinarith only [Nat.zero_le (numBands L m N ^ 2)]
         _ ≤ 328 * S := Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
         _ ≤ 328 * G * S := by nlinarith only [Nat.mul_le_mul_right (328 * S) hG]
  have hqa : qs.length * (batchUnit L m t + 7) ≤ 299 * G * S := by
    unfold batchUnit
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul_left 258 hLG) hA,
      Nat.mul_le_mul_left 41 hQ, Nat.mul_le_mul_right (41 * S) hG]
  have hunit : 1 ≤ G * S := Nat.mul_pos hG hS
  unfold timeBound
  rw [sum_tileCharge hm t qs]
  change _ ≤ 32768 * G * S
  simp only [Nat.mul_assoc] at hf hg ht hqa ⊢
  omega

/-- Complete native work, including halt, at the algebraic block parameters. The saving
charges every original occurrence and includes all routing, encodings and shared preparation. -/
theorem thin_timeBound (k N : ℕ) (qs : List (Fin N × Fin N))
    (hN : D (9 * k) ^ 18 ≤ N) (hQ : qs.length * 2 ^ (9 * k) ≤ N ^ 2) :
    ((timeBound (189 * k) (9 * k) k qs + 1 : ℕ) : ℝ) ≤
      2621440 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
        (9 / 20 : ℝ) ^ k * (N : ℝ) ^ 2 := by
  have hc : ((timeBound (189 * k) (9 * k) k qs + 1 : ℕ) : ℝ) ≤
      32768 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 *
        (workShape (189 * k) (9 * k) k N qs.length : ℝ) := by
    exact_mod_cast timeBound_le (L := 189 * k) (m := 9 * k) (by omega) k qs
  have hs : (workShape (189 * k) (9 * k) k N qs.length : ℝ) ≤
      80 * ((9 * k + 1 : ℕ) : ℝ) * (9 / 20 : ℝ) ^ k * (N : ℝ) ^ 2 := by
    simpa only [workShape, Nat.cast_add, Nat.cast_one] using
      BoxTradeoff.nativeShape_ninth_blocks k N qs.length hN hQ
  convert hc.trans (mul_le_mul_of_nonneg_left hs (by positivity)) using 1
  ring

/-- The same actual native ledger has finite thin-dimension exponent `8/125 = 0.064`,
with polynomial depth factors explicit. This is not an end-to-end 3SUM time bound. -/
theorem thin_timeBound_rpow (k N : ℕ) (qs : List (Fin N × Fin N))
    (hN : D (9 * k) ^ 18 ≤ N) (hQ : qs.length * 2 ^ (9 * k) ≤ N ^ 2) :
    ((timeBound (189 * k) (9 * k) k qs + 1 : ℕ) : ℝ) ≤
      2621440 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
        (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (N : ℝ) ^ 2 := by
  have hd := mul_le_mul_of_nonneg_left (BoxTradeoff.decay_le_rpow k)
    (show (0 : ℝ) ≤ 2621440 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 *
      ((9 * k + 1 : ℕ) : ℝ) by positivity)
  exact (thin_timeBound k N qs hN hQ).trans (mul_le_mul_of_nonneg_right hd (by positivity))

/-! ### Initialized box products and wider execution prefixes -/

/-- Actual initialized execution of both original input modes, with one charged halt
and the same final state containing every matrix-product answer in request order. -/
theorem runs {w L m t N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (ht : t ≤ m) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    InputFits (w + 2) (input bits L t X Y qs) ∧
    ∃ y n, n + 1 ≤ timeBound L m t qs + 1 ∧
      Runs (w + 2) ((program bits).program QueriedProduct.Reg.output)
        (State.init (input bits L t X Y qs)) ⟨(program bits).size, y⟩ n ∧
      Executes (w + 2) ((program bits).program QueriedProduct.Reg.output)
        (State.init (input bits L t X Y qs)) (QueriedProduct.outputBase L m N qs.length) (n + 1) ∧
      y.Bounded (w + 2) ∧
      (∀ i : Fin qs.length, y.mem (QueriedProduct.outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(QueriedProduct.inputEnd m N qs.length + 1 ≤ p ∧
        p < memoryEnd L m t N qs.length) →
        y.mem p = (State.init (input bits L t X Y qs) : State 160).data.mem p) := by
  have hi := input_fits hw hm bits X Y qs hX hY hmag hfit
  obtain ⟨y, he, hp, _, hv, hf⟩ := exec hw hm ht bits X Y qs
    (State.init (input bits L t X Y qs)).data
    (fun p hp hb => input_prefix bits X Y qs p hp hb)
    (input_threshold bits X Y qs) hX hY hbits hmag hfit
  have hy := he.bounded (Data.Bounded.init hi)
  obtain ⟨n, hn, he⟩ := he
  refine ⟨hi, y, n, by omega, ?_, ?_, hy, hv, hf⟩
  · simpa only [Nat.zero_add, State.init] using he.runs (pc := 0)
      (p := (program bits).program QueriedProduct.Reg.output) (Program.Contains.self _).append_left
  · simpa only [hp.output, State.init] using he.executes QueriedProduct.Reg.output

/-- Both native input modes run at every sufficiently wide original-input admission.
The scalar return is the first address of the complete original-order answer array. -/
theorem runs_wide {W L m t N A : ℕ} (hm : m ≤ L) (ht : t ≤ m) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hW : admissionWidth L m t N qs.length A ≤ W) :
    InputFits W (input bits L t X Y qs) ∧
    ∃ y n, n + 1 ≤ timeBound L m t qs + 1 ∧
      Runs W ((program bits).program QueriedProduct.Reg.output)
        (State.init (input bits L t X Y qs)) ⟨(program bits).size, y⟩ n ∧
      Executes W ((program bits).program QueriedProduct.Reg.output)
        (State.init (input bits L t X Y qs)) (QueriedProduct.outputBase L m N qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length, y.mem (QueriedProduct.outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(QueriedProduct.inputEnd m N qs.length + 1 ≤ p ∧
        p < memoryEnd L m t N qs.length) →
        y.mem p = (State.init (input bits L t X Y qs) : State 160).data.mem p) := by
  obtain ⟨hw, hmag, hfit⟩ := admission_bounds hW
  have htwo : W - 2 + 2 = W := by unfold admissionWidth at hW; omega
  simpa only [htwo] using
    runs hw hm ht bits X Y qs hX hY hbits hmag (by simpa only [htwo] using hfit)

/-- Original-input bounds on every successful prefix, independent of any larger admitted width. -/
theorem prefix_bounded {W L m t N A : ℕ} (hm : m ≤ L) (ht : t ≤ m) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hW : admissionWidth L m t N qs.length A ≤ W) (s : State 160) (steps : ℕ)
    (hr : Runs W ((program bits).program QueriedProduct.Reg.output)
      (State.init (input bits L t X Y qs)) s steps) :
    (∀ i, s.data.regs i < wordBound L m t N qs.length A) ∧
      (∀ p, s.data.mem p < wordBound L m t N qs.length A) ∧
      ∀ p, wordBound L m t N qs.length A ≤ p → s.data.mem p = 0 := by
  obtain ⟨hi, _, _, _, _, halt, _⟩ := runs_wide hm ht bits X Y qs hX hY hbits le_rfl
  exact hr.prefix_bounds_init
    (Code.not_readsWidth_program (not_readsWidth bits) QueriedProduct.Reg.output)
    hW hi halt (pow_admissionWidth_lt_wordBound L m t N qs.length A).le

/-! ### Initialized thin-product execution with finite saving -/

/-- One actual initialized native product with finite `0.064` thin-dimension saving,
including the charged halt, raw conversion when selected, and complete input restoration. -/
theorem runs_thin {W k N A : ℕ} (bits : Bool)
    (X : Matrix (Fin N) (Fin (D (9 * k))) ℤ)
    (Y : Matrix (Fin (D (9 * k))) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i j, |X i j| ≤ (A : ℤ))
    (hY : ∀ i j, |Y i j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i j, 0 ≤ X i j) ∧ (∀ i j, 0 ≤ Y i j))
    (hN : D (9 * k) ^ 18 ≤ N) (hQ : qs.length * 2 ^ (9 * k) ≤ N ^ 2)
    (hW : admissionWidth (189 * k) (9 * k) k N qs.length A ≤ W) :
    InputFits W (input bits (189 * k) k X Y qs) ∧
    ∃ y n, ((n + 1 : ℕ) : ℝ) ≤
        2621440 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
          (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (N : ℝ) ^ 2 ∧
      Runs W ((program bits).program QueriedProduct.Reg.output)
        (State.init (input bits (189 * k) k X Y qs)) ⟨(program bits).size, y⟩ n ∧
      Executes W ((program bits).program QueriedProduct.Reg.output)
        (State.init (input bits (189 * k) k X Y qs))
        (QueriedProduct.outputBase (189 * k) (9 * k) N qs.length) (n + 1) ∧
      y.Bounded W ∧
      (∀ i : Fin qs.length,
        y.mem (QueriedProduct.outputBase (189 * k) (9 * k) N qs.length + i.val) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(QueriedProduct.inputEnd (9 * k) N qs.length + 1 ≤ p ∧
        p < memoryEnd (189 * k) (9 * k) k N qs.length) →
        y.mem p = (State.init (input bits (189 * k) k X Y qs) : State 160).data.mem p) := by
  obtain ⟨hi, y, n, hn, hp, he, hy, hv, hf⟩ :=
    runs_wide (L := 189 * k) (m := 9 * k) (t := k)
      (by omega) (by omega) bits X Y qs hX hY hbits hW
  have hn' : ((n + 1 : ℕ) : ℝ) ≤ (timeBound (189 * k) (9 * k) k qs + 1 : ℕ) := by
    exact_mod_cast hn
  exact ⟨hi, y, n, hn'.trans (thin_timeBound_rpow k N qs hN hQ), hp, he, hy, hv, hf⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
