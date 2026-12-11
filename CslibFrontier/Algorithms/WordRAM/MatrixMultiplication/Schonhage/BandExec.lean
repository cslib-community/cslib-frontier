/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandRead
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BandBounds
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.ThinProduct
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.WramOmega
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Complete native shared-band encoding, cost bounds and flat execution

This module proves per-band array preparation, catalogue collection, shared encoder invocation,
all-band iteration, numerical thin-regime cost bounds, complete native execution from real
headers and signed matrix words, and the flat `State.init` entrypoint.

This is a bounded preparation component under the ordinary native 3SUM objective, not a
whole 3SUM algorithm or a pruned-query evaluation theorem.

## Main definitions

* `BandPreparation.catalogueValue`: flat shared-transform values for a padded band array.
* `BandPreparation.timeBound`: uniform instruction budget for the full band-preparation program.
* `BandPreparation.matrixValues`: zero extension of the two original finite matrices.

## Main results

* `BandPreparation.exec_prepareBand`: initialize and fill every cell of one band array.
* `BandPreparation.exec_collectBand`: copy encoder output into a disjoint catalogue block.
* `BandPreparation.exec_band`, `BandPreparation.exec_encodeBands`: single-band and full-side
  preparation, encoding and collection.
* `BandPreparation.thin_timeBound`: explicit finite thin-regime bound at `L = 19m`.
* `BandPreparation.exec`, `BandPreparation.exec_input`, `BandPreparation.runs`: full charged
  native execution from arbitrary memory and from `State.init`.
* `BandPreparation.program_length_le`: one fixed finite program, independent of every parameter.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.BandDigits

/-! ### Padded-band preparation -/

/-- Every prepared-band cell is below the protected original input. -/
theorem band_input_le_snapshot (L m N : ℕ) : 2 + 7 ^ L ≤ snapshotBase L m N := by
  have h := workspace_le_snapshot L m N
  unfold Encoding.scratchBase Encoding.outputBase at h
  have := Nat.zero_le (10 ^ L)
  omega

/-- The entire input band is materialized with charged initialization, digit/index work,
padding and loop control. No cell outside the depth header and the band input is changed. -/
theorem exec_prepareBand {w L m N : ℕ} (side : Bool) (β : ℕ) (x : Data 96)
    (hx : BandParameters L m N x) (hβ : β < numBands L m N) (hb : x.regs band = β)
    (htable : ∀ t < 2 ^ L, x.mem (inverseBase L m N + t) = MaskTable.lookup L m t)
    (matrix : ℕ → ℕ → ℤ)
    (hmat : ∀ r < N, ∀ k < D m,
      x.mem (matrixAddress L m N side r k) = encode (matrix r k))
    (hfit : Fits w (wordBudget L m N)) :
    ∃ y, ExecWithin w (prepareBand side) x y ((13 * L + 39) * 7 ^ L + 5) ∧
      BandParameters L m N y ∧ y.regs band = β ∧ y.mem 1 = L ∧
      (∀ a < 7 ^ L, y.mem (2 + a) = encode (bandValue L m N β side matrix a)) ∧
      (∀ b, ¬(1 ≤ b ∧ b < 2 + 7 ^ L) → y.mem b = x.mem b) := by
  have hL : Fits w L := by fits [local_fits hfit]
  have h1fit : Fits w 1 := small_fits hfit (by decide)
  let P (j : ℕ) (y : Data 96) : Prop := BandParameters L m N y ∧ y.regs band = β ∧
    y.mem 1 = L ∧
    (∀ a < j, y.mem (2 + a) = encode (bandValue L m N β side matrix a)) ∧
    (∀ b, ¬(1 ≤ b ∧ b < 2 + 7 ^ L) → y.mem b = x.mem b)
  have hbody (y : Data 96) (hy : P (y.regs index) y) (hc : y.regs index < 7 ^ L) :
      ∃ z, ExecWithin w (prepareBody side) y z (13 * L + 37) ∧
        P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1 := by
    obtain ⟨hyp, hyb, hym1, hyin, hyout⟩ := hy
    let i := y.regs index
    have hi : i < 7 ^ L := hc
    have hlow := band_input_le_snapshot L m N
    have hadd : Fits w (i + 2) :=
      ((memory_fits hfit).of_le (snapshot_le_memoryEnd L m N)).of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold prepareBody
    wram_call (exec_split L i y ⟨hyp.fixed.levels, hyp.fixed.one, hyp.fixed.two,
      hyp.fixed.three, hyp.fixed.four, hyp.fixed.seven⟩ rfl (split_fits hfit hi))
      with s ⟨_, hmask, houter, hinner, hsmem⟩
    have htable' (t : ℕ) (ht : t < 2 ^ L) :
        s.mem (inverseBase L m N + t) = MaskTable.lookup L m t := by
      rw [hsmem, hyout _ (by unfold inverseBase; omega)]
      exact htable t ht
    have hmat' (r : ℕ) (hr : r < N) (k : ℕ) (hk : k < D m) :
        s.mem (matrixAddress L m N side r k) = encode (matrix r k) := by
      rw [hsmem, hyout _ (by unfold matrixAddress; omega)]
      exact hmat r hr k hk
    wram_call (exec_readCell side ⟨i, hi⟩ β s (by regs_frame) hβ (by regs_frame)
      hmask houter hinner htable' matrix hmat' hfit) with t ⟨hv, htmem⟩
    have htindex : t.regs index = i := by cases side <;> regs_frame
    have htone : t.regs one = 1 := by cases side <;> regs_frame
    have httwo : t.regs two = 2 := by cases side <;> regs_frame
    wram_exec [htindex, htone, httwo, hv]
    refine ⟨⟨by cases side <;> regs_frame, by cases side <;> regs_frame, ?_, ?_, ?_⟩,
      by wram_simp; rfl⟩
    · wram_simp [htmem, hsmem, hym1]
    · intro a ha
      by_cases hai : a = i
      · subst a; wram_simp
      · wram_simp [htmem, hsmem]
        exact hyin a (by omega)
    · intro b hbb
      wram_simp [htmem, hsmem]
      exact hyout b hbb
  wram_exec * [prepareBand, prepareHead]
  wram_call (ExecWithin.loop_count P (fun _ hy => hy.1.cells) hbody
    (by wram_simp; exact Nat.zero_le _) ?_)
    with y ⟨⟨hyp, hyb, hym1, hyin, hyout⟩, hidx⟩
  · refine ⟨by wram_simp [hidx]; nlinarith only [Nat.zero_le (7 ^ L)],
      hyp, hyb, hym1, ?_, hyout⟩
    simpa only [hidx] using hyin
  · refine ⟨by regs_frame, by regs_frame, by wram_simp, by wram_simp; nofun, ?_⟩
    intro b hbb
    have := Nat.one_le_pow L 7 (by decide)
    wram_simp

/-! ### Copies into the shared band catalogue -/

section

attribute [local wram_arith] catalogueAddress Encoding.scratchBase Encoding.outputBase
  catalogueBase tableBase inverseBase

/-- Every complete band block lies in the catalogue allocation. -/
theorem catalogue_block_le {L m N β : ℕ} (side : Bool) (hβ : β < numBands L m N) :
    catalogueAddress L m N side β 0 + 10 ^ L ≤ memoryEnd L m N := by
  have ht : 0 < 10 ^ L := Nat.pow_pos (by decide)
  unfold catalogueAddress memoryEnd
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
  all_goals nlinarith only [hβ, ht]

/-- The left block of row band `β` and the right block of column band `γ`, at the pointers a
tile loads, lie in the catalogue allocation. -/
theorem tile_blocks_le {L m N β γ : ℕ} (hβ : β < numBands L m N) (hγ : γ < numBands L m N) :
    catalogueBase L m N + β * 10 ^ L + 10 ^ L ≤ memoryEnd L m N ∧
      catalogueBase L m N + (numBands L m N + γ) * 10 ^ L + 10 ^ L ≤ memoryEnd L m N := by
  simpa only [catalogueAddress, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] using
    And.intro (catalogue_block_le false hβ) (catalogue_block_le true hγ)

/-- No band output is placed in the protected snapshot, tables or native workspace. -/
theorem catalogue_le_address (L m N β : ℕ) (side : Bool) :
    catalogueBase L m N ≤ catalogueAddress L m N side β 0 := by wram_omega

/-- Address arithmetic and the full copy are charged. The copy's source and destination are
disjoint by the concrete allocation; arbitrary words outside its destination are retained. -/
theorem exec_collectBand {w L m N : ℕ} (side : Bool) (β : ℕ) (x : Data 96)
    (hx : BandParameters L m N x) (hβ : β < numBands L m N) (hb : x.regs band = β)
    (hfit : Fits w (wordBudget L m N)) :
    ∃ y, ExecWithin w (collectBand side) x y (7 * 10 ^ L + 10) ∧
      y.mem = ArrayCopy.copyPrefix x.mem (Encoding.outputBase L)
        (catalogueAddress L m N side β 0) (10 ^ L) ∧
      BandParameters L m N y ∧ y.regs band = β := by
  let b := (if side then numBands L m N else 0) + β
  let dest := catalogueAddress L m N side β 0
  have hdest : Fits w (dest + 10 ^ L) := (memory_fits hfit).of_le (catalogue_block_le side hβ)
  have h10pos : 0 < 10 ^ L := Nat.pow_pos (by decide)
  have hbmul : b ≤ b * 10 ^ L := Nat.le_mul_of_pos_right _ h10pos
  have hs : Fits w (7 ^ L + 2) := (encoder_fits hfit).of_le (by
    have h7 := Nat.pow_le_pow_left (by decide : 7 ≤ 10) L
    unfold Encoding.addressBound
    nlinarith only [h7, Nat.zero_le L, Nat.zero_le (10 ^ L)])
  have hws : 7 ^ L + 2 + 10 ^ L ≤ snapshotBase L m N := by
    wram_omega [workspace_le_snapshot L m N]
  have hsrc : Fits w (7 ^ L + 2 + 10 ^ L) :=
    ((memory_fits hfit).of_le (snapshot_le_memoryEnd L m N)).of_le hws
  have hsep : 7 ^ L + 2 + 10 ^ L ≤ dest := by wram_omega [catalogue_le_address L m N β side]
  dsimp only [dest, catalogueAddress, b] at hdest hbmul hsep ⊢
  unfold collectBand collectHead
  cases side <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hdest hbmul hsep ⊢
    wram_exec *
    wram_call (exec_copyKernel _ (small_fits hfit (by decide)) (by wram_simp; exact hsrc)
      (by wram_simp; exact hdest) (Or.inl (by wram_simp; exact hsep))) with y ⟨hm, hf⟩
    refine ⟨by wram_simp; omega, ?_, by regs_frame, by regs_frame⟩
    wram_simp at hm
    simpa only [Encoding.outputBase, Nat.add_comm 2 (7 ^ L)] using hm)

end

/-! ### Native encoder calls on prepared bands -/

/-- The shared catalogue uses exactly the existing flat coordinate-transform values.
`Encoding.value_final_left/right` and `bandValue_left/right` identify these with the public
`encodingL/R` of the original mathematical `bandArrayL/R`. -/
@[expose] def catalogueValue (L m N : ℕ) (side : Bool) (matrix : ℕ → ℕ → ℤ) (β p : ℕ) : ℤ :=
  CoordinateTransform.value (CoordinateTransform.table (DigitCodes.coefficients side))
    L 0 (bandValue L m N β side matrix) p 0

/-- The guarded band only reads real bounded matrix entries; all other entries are zero. -/
theorem abs_bandValue_le {L m N β : ℕ} (side : Bool) (matrix : ℕ → ℕ → ℤ)
    (A : ℤ) (hA : 0 ≤ A) (hmat : ∀ r < N, ∀ k < D m, |matrix r k| ≤ A)
    (a : Fin (7 ^ L)) : |bandValue L m N β side matrix a.val| ≤ A := by
  cases side <;> unfold bandValue <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    split_ifs with hq hr <;>
      first | simpa only [abs_zero] using hA | exact hmat _ hr _ (selected_parts_bounds a hq).2

/-- A real call of the unchanged encoder in its low 32-register bank. Parameters in the
other registers, arbitrary input headers and arbitrary outside memory are preserved. -/
theorem exec_encoderKernel {w L m N : ℕ} (hw : 0 < w) (side : Bool)
    (arr : ℕ → ℤ) (x : Data 96) (hheader : x.mem 1 = L)
    (hinput : ∀ i < 7 ^ L, x.mem (2 + i) = encode (arr i))
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ i < 7 ^ L, |arr i| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N)) :
    ∃ y, ExecWithin (w + 2) ((Encoding.program side).rename encoderRegisters) x y
        (Encoding.timeBound L) ∧
      (∀ p < 10 ^ L, y.mem (Encoding.outputBase L + p) = encode
        (CoordinateTransform.value (CoordinateTransform.table (DigitCodes.coefficients side))
          L 0 arr p 0)) ∧
      (∀ b, ¬(Encoding.outputBase L ≤ b ∧ b < Encoding.scratchBase L + 10 ^ L) →
        y.mem b = x.mem b) ∧ (∀ i, 32 ≤ i.val → y.regs i = x.regs i) := by
  obtain ⟨y, hy, ⟨hv, hf, _, _⟩, hframe⟩ := ExecWithin.rename_post encoderRegisters_injective
    (Encoding.exec hw side arr (x.comap encoderRegisters) hheader hinput A hA ha hmag
      (encoder_fits hfit))
  refine ⟨y, hy, hv, hf, fun i hi => hframe i fun j hj => ?_⟩
  have hv : j.val = i.val := congrArg Fin.val hj
  omega

/-- Native cost of preparing, encoding and collecting one shared band. -/
@[expose] def bandTime (L : ℕ) : ℕ :=
  (13 * L + 39) * 7 ^ L + 5 + Encoding.timeBound L + (7 * 10 ^ L + 10)

/-- Every band invokes the actual encoder code and copies its complete output. Only the low
workspace and this single shared catalogue block can change. Original matrix/table data and
arbitrary caller query regions outside those blocks remain untouched. -/
theorem exec_band {w L m N : ℕ} (hw : 0 < w) (side : Bool) (β : ℕ) (x : Data 96)
    (hx : BandParameters L m N x) (hβ : β < numBands L m N) (hb : x.regs band = β)
    (htable : ∀ t < 2 ^ L, x.mem (inverseBase L m N + t) = MaskTable.lookup L m t)
    (matrix : ℕ → ℕ → ℤ)
    (hmat : ∀ r < N, ∀ k < D m,
      x.mem (matrixAddress L m N side r k) = encode (matrix r k))
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ r < N, ∀ k < D m, |matrix r k| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N)) :
    ∃ y, ExecWithin (w + 2)
        (.seq (prepareBand side) (.seq ((Encoding.program side).rename encoderRegisters)
          (collectBand side))) x y (bandTime L) ∧
      BandParameters L m N y ∧ y.regs band = β ∧
      (∀ p < 10 ^ L, y.mem (catalogueAddress L m N side β p) =
        encode (catalogueValue L m N side matrix β p)) ∧
      (∀ b, ¬(1 ≤ b ∧ b < Encoding.scratchBase L + 10 ^ L) →
        ¬(catalogueAddress L m N side β 0 ≤ b ∧
          b < catalogueAddress L m N side β 0 + 10 ^ L) → y.mem b = x.mem b) := by
  obtain ⟨p, hep, hpp, hpb, hheader, hinput, hpf⟩ :=
    exec_prepareBand side β x hx hβ hb htable matrix hmat hfit
  obtain ⟨e, hee, hev, hef, her⟩ := exec_encoderKernel hw side
    (bandValue L m N β side matrix) p hheader hinput A hA
    (fun i hi => abs_bandValue_le side matrix A hA ha ⟨i, hi⟩) hmag hfit
  have hep' : BandParameters L m N e := by regs_frame
  have heb : e.regs band = β := by regs_frame
  obtain ⟨y, hec, hmem, hyp, hyb⟩ := exec_collectBand side β e hep' hβ heb hfit
  refine ⟨y, ?_, hyp, hyb, ?_, ?_⟩
  · simpa only [bandTime, Nat.add_assoc] using hep.seq (hee.seq hec)
  · intro p hp
    have heq : catalogueAddress L m N side β p = catalogueAddress L m N side β 0 + p := by
      simp [catalogueAddress]
    simpa only [heq, hmem, ArrayCopy.copyPrefix_read hp, catalogueValue] using hev p hp
  · intro b hb hc
    rw [hmem, ArrayCopy.copyPrefix_outside hc]
    calc
      e.mem b = p.mem b := hef b (by
        unfold Encoding.outputBase
        have := Nat.zero_le (7 ^ L)
        omega)
      _ = x.mem b := hpf b (by
        unfold Encoding.scratchBase Encoding.outputBase at hb
        have := Nat.zero_le (10 ^ L)
        omega)

/-! ### Encoding every shared band of one side -/

section

attribute [local wram_arith] inverseBase catalogueBase tableBase matrixAddress catalogueAddress

/-- Catalogue blocks are ordered by band index, without duplicating them per tile. -/
theorem catalogue_address_lt {L m N β γ p : ℕ} (side : Bool) (hβγ : β < γ)
    (hp : p < 10 ^ L) :
    catalogueAddress L m N side β p < catalogueAddress L m N side γ 0 := by
  have ht : 0 < 10 ^ L := Nat.pow_pos (by decide)
  unfold catalogueAddress
  nlinarith only [hβγ, hp, ht]

/-- The full one-side catalogue interval ends at the block immediately after its last band. -/
theorem catalogue_block_inside {L m N β : ℕ} (side : Bool) (hβ : β < numBands L m N) :
    catalogueAddress L m N side 0 0 ≤ catalogueAddress L m N side β 0 ∧
    catalogueAddress L m N side β 0 + 10 ^ L ≤
      catalogueAddress L m N side (numBands L m N) 0 := by
  have ht : 0 < 10 ^ L := Nat.pow_pos (by decide)
  unfold catalogueAddress
  constructor <;> nlinarith only [hβ, ht, Nat.zero_le β]

/-- All ordinary band counters fit from the original explicit allocation budget. -/
theorem bands_fits {w L m N : ℕ} (hfit : Fits w (wordBudget L m N)) :
    Fits w (numBands L m N) := by
  apply hfit.of_le
  unfold wordBudget
  have ht : 0 < 10 ^ L := Nat.pow_pos (by decide)
  nlinarith only [ht, Nat.zero_le L, Nat.zero_le N, Nat.zero_le (N * D m),
    Nat.zero_le (2 ^ L), Nat.zero_le (numBands L m N)]

/-- The actual native loop calls the complete encoder once for every shared band, charges
all loop control and counter increments, and preserves any outside caller memory. -/
theorem exec_encodeBands {w L m N : ℕ} (hw : 0 < w) (side : Bool) (x : Data 96)
    (hx : BandParameters L m N x)
    (htable : ∀ t < 2 ^ L, x.mem (inverseBase L m N + t) = MaskTable.lookup L m t)
    (matrix : ℕ → ℕ → ℤ)
    (hmat : ∀ r < N, ∀ k < D m,
      x.mem (matrixAddress L m N side r k) = encode (matrix r k))
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ r < N, ∀ k < D m, |matrix r k| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N)) :
    ∃ y, ExecWithin (w + 2) (encodeBands side) x y
        (numBands L m N * (bandTime L + 3) + 3) ∧
      BandParameters L m N y ∧
      (∀ β < numBands L m N, ∀ p < 10 ^ L,
        y.mem (catalogueAddress L m N side β p) =
          encode (catalogueValue L m N side matrix β p)) ∧
      (∀ b, ¬(1 ≤ b ∧ b < Encoding.scratchBase L + 10 ^ L) →
        ¬(catalogueAddress L m N side 0 0 ≤ b ∧
          b < catalogueAddress L m N side (numBands L m N) 0) →
        y.mem b = x.mem b) := by
  have hbfit : Fits (w + 2) (numBands L m N) := bands_fits hfit
  wram_exec * [encodeBands]
  wram_loop_count
    (fun j y => BandParameters L m N y ∧
      (∀ β < j, ∀ p < 10 ^ L,
        y.mem (catalogueAddress L m N side β p) =
          encode (catalogueValue L m N side matrix β p)) ∧
      ∀ b, ¬(1 ≤ b ∧ b < Encoding.scratchBase L + 10 ^ L) →
        ¬(catalogueAddress L m N side 0 0 ≤ b ∧
          b < catalogueAddress L m N side (numBands L m N) 0) →
        y.mem b = x.mem b)
    limit (numBands L m N) cost (bandTime L + 1) [hx.bands]
  · cases side <;> decide
  · exact by regs_frame
  · intro β hβ v mem hband ⟨hyp, hyval, hyframe⟩
    have hlow := workspace_le_snapshot L m N
    have hcat := catalogue_le_address L m N 0 side
    have htable' (t : ℕ) (ht : t < 2 ^ L) :
        mem (inverseBase L m N + t) = MaskTable.lookup L m t := by
      rw [hyframe _ (by wram_omega) (by wram_omega)]
      exact htable t ht
    have hmat' (r : ℕ) (hr : r < N) (k : ℕ) (hk : k < D m) :
        mem (matrixAddress L m N side r k) = encode (matrix r k) := by
      have hbound := matrixAddress_lt_inverse (L := L) side hr hk
      rw [hyframe _ (by wram_omega) (by wram_omega)]
      exact hmat r hr k hk
    unfold bandBody
    wram_call (exec_band hw side β _ hyp hβ (by wram_simp [hband])
        (fun t ht => by wram_simp [htable' t ht]) matrix
        (fun r hr k hk => by wram_simp [hmat' r hr k hk]) A hA ha hmag hfit)
      with t ⟨htp, htb, hvalues, hframe⟩
    wram_simp at hframe
    wram_exec *
    refine ⟨by wram_simp, by regs_frame, fun γ hγ p hp' => ?_, fun b hb hc' => ?_⟩
    · wram_simp
      by_cases hγβ : γ = β
      · subst γ
        exact hvalues p hp'
      · have hγlt : γ < β := by omega
        have hprior := catalogue_address_lt (m := m) (N := N) side hγlt hp'
        rw [hframe _ ?_ (by omega)]
        · exact hyval γ hγlt p hp'
        · have haddr := catalogue_le_address L m N γ side
          wram_omega
    · wram_simp
      have hinside := catalogue_block_inside side hβ
      rw [hframe b hb (by omega)]
      exact hyframe b hb hc'
  · intro v mem _ ⟨hyp, hyval, hyframe⟩
    exact ⟨le_rfl, hyp, hyval, hyframe⟩

end

/-! ### Numerical cost bounds -/

/-- Generic numerical instruction budget; a final halt is charged separately. -/
@[expose] def timeBound (L m N : ℕ) : ℕ :=
  4096 * (L + 1) * (1 + N * D m + 2 ^ L + 2 * numBands L m N * 10 ^ L)

/-- At `L=19m`, all original input and table overhead is absorbed by the saving for shared
encodings. The displayed constants and polynomial exponent are fixed and positive. -/
theorem thin_timeBound (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    (timeBound (19 * m) m N : ℝ) ≤
      40960 * ((19 * m + 1 : ℕ) : ℝ) * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  have hNpos : 0 < N := (Nat.pow_pos (show 0 < D m from Nat.pow_pos (by decide))).trans_le hN
  have hs := preparation_shape_le (show m ≤ 19 * m by omega) hNpos
  have he := encodings_total_le m N hN
  have hshape : ((1 + N * D m + 2 ^ (19 * m) +
      2 * numBands (19 * m) m N * 10 ^ (19 * m) : ℕ) : ℝ) ≤
      10 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
    cast_linarith only [hs, he]
  calc (timeBound (19 * m) m N : ℝ)
      = 4096 * ((19 * m + 1 : ℕ) : ℝ) * ((1 + N * D m + 2 ^ (19 * m) +
          2 * numBands (19 * m) m N * 10 ^ (19 * m) : ℕ) : ℝ) := by
        simp only [timeBound, Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ 4096 * ((19 * m + 1 : ℕ) : ℝ) *
        (10 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

/-- Equivalent division form of the thin-regime bound requested by the matrix algorithm. -/
theorem thin_timeBound_div (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    (timeBound (19 * m) m N : ℝ) ≤
      40960 * ((19 * m + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by
  have h := thin_timeBound m N hN
  rw [Real.rpow_neg (by positivity)] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-! ### Complete native shared-band execution -/

section

attribute [local wram_arith] catalogueBase tableBase inverseBase matrixAddress catalogueAddress

/-- The two tables and the protected input all precede the output catalogue. -/
theorem snapshot_le_catalogue (L m N : ℕ) : snapshotBase L m N ≤ catalogueBase L m N := by
  wram_omega

/-- The one-side catalogue end is within the complete allocation. -/
theorem catalogue_side_end_le (L m N : ℕ) (side : Bool) :
    catalogueAddress L m N side (numBands L m N) 0 ≤ memoryEnd L m N := by
  unfold catalogueAddress memoryEnd
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
  all_goals nlinarith only [Nat.zero_le (numBands L m N * 10 ^ L)]

private theorem band_frame_protected {L m N : ℕ} {side : Bool} {μ ν : ℕ → ℕ}
    (h : ∀ b, ¬(1 ≤ b ∧ b < Encoding.scratchBase L + 10 ^ L) →
      ¬(catalogueAddress L m N side 0 0 ≤ b ∧
        b < catalogueAddress L m N side (numBands L m N) 0) → ν b = μ b)
    (a : ℕ) (ha : snapshotBase L m N ≤ a ∧ a < catalogueBase L m N) : ν a = μ a := by
  apply h
  · have := workspace_le_snapshot L m N
    omega
  · have := catalogue_le_address L m N 0 side
    omega

private theorem band_frame_above {L m N : ℕ} {side : Bool} {μ ν : ℕ → ℕ}
    (h : ∀ b, ¬(1 ≤ b ∧ b < Encoding.scratchBase L + 10 ^ L) →
      ¬(catalogueAddress L m N side 0 0 ≤ b ∧
        b < catalogueAddress L m N side (numBands L m N) 0) → ν b = μ b)
    (a : ℕ) (ha : memoryEnd L m N ≤ a) : ν a = μ a := by
  apply h
  · have := workspace_le_snapshot L m N
    have := (snapshot_le_catalogue L m N).trans (catalogue_le_memoryEnd L m N)
    omega
  · have := catalogue_side_end_le L m N side
    omega

/-- A coarse uniform bound for one actual shared-band call and its outer loop control. -/
theorem bandTime_le (L : ℕ) : bandTime L + 3 ≤ 512 * (L + 1) * 10 ^ L := by
  have h7 : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  have ht : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  have hs := Nat.mul_le_mul_left (13 * L + 39) h7
  unfold bandTime Encoding.timeBound
  nlinarith only [hs, ht, Nat.zero_le L, Nat.zero_le (L * 10 ^ L)]

/-- The sum of the previously proved native component charges fits the generic bound. -/
theorem execution_time_le (L m N : ℕ) :
    (16 * L + 49) + ((7 * inputEnd m N + 7) +
      (((6 * L + 16) * 2 ^ L + 16) + (((6 * L + 17) * 2 ^ L + 4) +
        ((numBands L m N * (bandTime L + 3) + 3) +
          ((numBands L m N * (bandTime L + 3) + 3) + (7 * inputEnd m N + 7)))))) ≤
      timeBound L m N := by
  have hb := Nat.mul_le_mul_left (numBands L m N) (bandTime_le L)
  have h2 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  unfold timeBound inputEnd
  nlinarith only [hb, h2, Nat.zero_le L, Nat.zero_le (N * D m),
    Nat.zero_le (L * (N * D m)), Nat.zero_le (L * 2 ^ L),
    Nat.zero_le (numBands L m N * 10 ^ L),
    Nat.zero_le (L * (numBands L m N * 10 ^ L))]

/-- The full fixed native program. The caller supplies only ordinary `L,m,N` headers and
signed matrix words; both tables and every padded/encoded band are computed. Header zero
and arbitrary outside memory need not be zero or describe a standalone input list. -/
theorem exec {w L m N : ℕ} (hw : 0 < w) (hm : m ≤ L) (x : Data 96)
    (hL : x.mem 1 = L) (hm' : x.mem 2 = m) (hN : x.mem 3 = N)
    (matrix : Bool → ℕ → ℕ → ℤ)
    (hmat : ∀ side r, r < N → ∀ k, k < D m →
      x.mem (matrixOffset m N side r k + 4) = encode (matrix side r k))
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ side r, r < N → ∀ k, k < D m → |matrix side r k| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N)) :
    ∃ y, ExecWithin (w + 2) program x y (timeBound L m N) ∧
      BandParameters L m N y ∧
      (∀ side β, β < numBands L m N → ∀ p, p < 10 ^ L →
        y.mem (catalogueAddress L m N side β p) =
          encode (catalogueValue L m N side (matrix side) β p)) ∧
      (∀ a < 2 ^ L, y.mem (inverseBase L m N + a) = MaskTable.lookup L m a) ∧
      (∀ gh : Fin (K0 L m) × Fin (K0 L m),
        y.mem (tableBase L m N + (MaskTable.pairRank gh).val) =
          (MaskTable.selectedMask gh).val) ∧
      (∀ b, ¬(inputEnd m N ≤ b ∧ b < memoryEnd L m N) → y.mem b = x.mem b) := by
  obtain ⟨h, heh, hhp, hhmem⟩ := exec_header hm x hL hm' hN hfit
  obtain ⟨s, hes, hsmem, hsr⟩ := exec_saveInput h hhp hfit
  have hsp : HeaderPost L m N s := by regs_frame
  obtain ⟨c, hec, hcp, hcmem⟩ := exec_countCode s hsp hfit
  obtain ⟨t, het, _, hlookup, hforward, htframe⟩ := exec_tables L m
    (inverseBase L m N) (tableBase L m N) c (by regs_frame) (Nat.le_refl _) (tables_fit hfit)
  have htp : BandParameters L m N t := by regs_frame
  have hinv : inverseBase L m N ≤ catalogueBase L m N := by wram_omega
  have hsnapshot (a : ℕ) (ha : a < inputEnd m N) :
      t.mem (snapshotBase L m N + a) = x.mem a := by
    rw [htframe _ (by wram_omega) (by wram_omega),
      hcmem, hsmem, ArrayCopy.copyPrefix_read ha, hhmem, Nat.zero_add]
  have hmatrix (side : Bool) (r : ℕ) (hr : r < N) (k : ℕ) (hk : k < D m) :
      t.mem (matrixAddress L m N side r k) = encode (matrix side r k) := by
    have hb := matrixAddress_lt_inverse (L := L) side hr hk
    rw [matrixAddress, hsnapshot _ (by wram_omega)]
    exact hmat side r hr k hk
  obtain ⟨l, hel, hlp, hlvalues, hlframe⟩ := exec_encodeBands hw false t htp
    hlookup (matrix false) (hmatrix false) A hA (ha false) hmag hfit
  have hlprotected := band_frame_protected hlframe
  have hinverse (a : ℕ) (ha : a < 2 ^ L) :
      snapshotBase L m N ≤ inverseBase L m N + a ∧
        inverseBase L m N + a < catalogueBase L m N := by wram_omega
  obtain ⟨r, her, hrp, hrvalues, hrframe⟩ := exec_encodeBands hw true l hlp
    (fun a ha => (hlprotected _ (hinverse a ha)).trans (hlookup a ha))
    (matrix true)
    (fun r' hr k hk => (hlprotected _ ⟨Nat.le_add_right _ _,
      (matrixAddress_lt_inverse true hr hk).trans_le hinv⟩).trans (hmatrix true r' hr k hk))
    A hA (ha true) hmag hfit
  obtain ⟨y, hey, hymem, hyr⟩ := exec_restoreInput r hrp.toHeaderPost hfit
  have hyp : BandParameters L m N y := by regs_frame
  have hrestore (a : ℕ) (ha : inputEnd m N ≤ a) : y.mem a = r.mem a := by
    rw [hymem, ArrayCopy.copyPrefix_outside (by omega)]
  have hprotected (a : ℕ) (ha : snapshotBase L m N ≤ a ∧ a < catalogueBase L m N) :
      r.mem a = t.mem a := (band_frame_protected hrframe a ha).trans (hlprotected a ha)
  have hyprotected (a : ℕ) (ha : snapshotBase L m N ≤ a ∧ a < catalogueBase L m N) :
      y.mem a = t.mem a :=
    (hrestore a ((input_le_snapshot L m N).trans ha.1)).trans (hprotected a ha)
  have hcatlow := (workspace_le_snapshot L m N).trans (snapshot_le_catalogue L m N)
  have hinputcat := (input_le_snapshot L m N).trans (snapshot_le_catalogue L m N)
  refine ⟨y, (heh.seq (hes.seq (hec.seq (het.seq (hel.seq (her.seq hey)))))).mono
    (execution_time_le L m N), hyp, ?_,
    fun a ha => (hyprotected _ (hinverse a ha)).trans (hlookup a ha), ?_, ?_⟩
  · intro side β hβ p hp
    have := catalogue_le_address L m N β side
    rw [hrestore _ (by wram_omega)]
    cases side
    · have : β * 10 ^ L + p < numBands L m N * 10 ^ L := by
        nlinarith only [hβ, hp, Nat.one_le_pow L 10 (by decide)]
      refine (hrframe _ ?_ ?_).trans (hlvalues β hβ p hp) <;>
        simp only [catalogueAddress, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] <;>
        omega
    · exact hrvalues β hβ p hp
  · intro gh
    have hK : K L m ≤ 2 ^ L := Nat.choose_le_two_pow _ _
    exact (hyprotected _ (by wram_omega [(MaskTable.pairRank gh).isLt])).trans (hforward gh)
  · intro b hb
    by_cases hbin : b < inputEnd m N
    · rw [← hsnapshot b hbin, ← hprotected (snapshotBase L m N + b) (by wram_omega), hymem]
      simpa only [Nat.zero_add] using ArrayCopy.copyPrefix_read (mem := r.mem) (dst := 0) hbin
    · have hbig : memoryEnd L m N ≤ b := by omega
      have h1 : snapshotBase L m N + inputEnd m N ≤ memoryEnd L m N := inverse_le_memoryEnd L m N
      have h2 : inverseBase L m N + 2 ^ L ≤ memoryEnd L m N := table_le_memoryEnd L m N
      have h3 : tableBase L m N + 2 ^ L ≤ memoryEnd L m N := catalogue_le_memoryEnd L m N
      rw [hrestore b (by omega), band_frame_above hrframe b hbig,
        band_frame_above hlframe b hbig, htframe b (by omega) (by omega), hcmem, hsmem,
        ArrayCopy.copyPrefix_outside (by omega), hhmem]

end

/-! ### Initialized header and signed-matrix inputs -/

/-- Original matrix entries, zero extended to natural indices. Right-side `r` denotes a
column of `Y`. This is only the mathematical memory specification; the program loads the
concrete row-major input words, after its actual bounds guard. -/
@[expose] def matrixValues {m N : ℕ} (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (side : Bool) (r k : ℕ) : ℤ :=
  if hr : r < N then if hk : k < D m then
    if side then Y ⟨k, hk⟩ ⟨r, hr⟩ else X ⟨r, hr⟩ ⟨k, hk⟩ else 0 else 0

/-- The input prefix consists of the native length header, three scalar words and both
original matrices, with no powers, tables or precomputed outputs. -/
theorem input_length {m N : ℕ} (L : ℕ) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) : (input L m N X Y).length + 1 = inputEnd m N := by
  simp only [input, List.flatMap_ofFn_prod, List.length_append, List.length_ofFn,
    List.length_cons, List.length_nil, inputEnd]
  ring

private theorem init_matrix {L m N : ℕ} (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (side : Bool) (r : ℕ) (hr : r < N)
    (k : ℕ) (hk : k < D m) :
    (State.init (input L m N X Y) : State 96).data.mem (matrixOffset m N side r k + 4) =
      encode (matrixValues X Y side r k) := by
  let xs := (List.finRange N).flatMap (fun i => List.ofFn fun k => encode (X i k))
  let ys := (List.finRange (D m)).flatMap (fun k => List.ofFn fun j => encode (Y k j))
  have hxs : xs.length = N * D m := by
    simp only [xs, List.flatMap_ofFn_prod, List.length_ofFn]
  change (Data.init (input L m N X Y) : Data 96).mem _ = _
  rw [show matrixOffset m N side r k + 4 = (matrixOffset m N side r k + 3) + 1 by omega,
    Data.init_mem_succ]
  change ((L :: m :: N :: (xs ++ ys)).getD (matrixOffset m N side r k + 3) 0) = _
  rw [show matrixOffset m N side r k + 3 =
      ((matrixOffset m N side r k + 1) + 1) + 1 by omega]
  simp only [List.getD_cons_succ]
  cases side
  · have hi : r * D m + k < N * D m := by
      simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_comm, Nat.mul_comm] using
        (finProdFinEquiv (⟨r, hr⟩, ⟨k, hk⟩)).isLt
    simp only [matrixOffset, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by simpa only [hxs] using hi)]
    simpa only [xs, matrixValues, dite_eq_left hr, dite_eq_left hk,
      Bool.false_eq_true, ↓reduceIte] using
      List.getD_flatMap_ofFn (fun i k => encode (X i k)) 0 ⟨r, hr⟩ ⟨k, hk⟩
  · simp only [matrixOffset, ↓reduceIte]
    rw [List.getD_append_right _ _ _ _ (by rw [hxs]; omega), hxs,
      Nat.add_sub_cancel_right]
    simpa only [ys, matrixValues, dite_eq_left hr, dite_eq_left hk, ↓reduceIte] using
      List.getD_flatMap_ofFn (fun k j => encode (Y k j)) 0 ⟨k, hk⟩ ⟨r, hr⟩

/-- The sign/magnitude input encoding uses at most `w+1` bits; the actual native program
uses `w+2` bits for its signed arithmetic kernels. Every input word is covered. -/
theorem input_fits {w L m N : ℕ} (hw : 0 < w) (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (A : ℤ) (hA : 0 ≤ A) (hX : ∀ i k, |X i k| ≤ A) (hY : ∀ k j, |Y k j| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N)) : InputFits (w + 2) (input L m N X Y) := by
  have hscalar : Fits (w + 2) (L + N) := by fits [local_fits hfit]
  have hpow : (1 : ℤ) ≤ (7 ^ L : ℕ) := by
    exact_mod_cast Nat.one_le_pow L 7 (by decide)
  have hAfit : A < (2 : ℤ) ^ (w - 1) := by nlinarith only [hpow, hA, hmag]
  have hvalue (z : ℤ) (hz : |z| ≤ A) : Fits (w + 2) (encode z) :=
    let hb := abs_lt.mp (hz.trans_lt hAfit)
    (encode_fits (show GenericRAM.Signed.Fits w z from ⟨hw, hb.1.le, hb.2⟩)).mono (by omega)
  refine ⟨((memory_fits hfit).of_le (input_le_memoryEnd L m N)).of_le
    (by have := input_length L X Y; omega), fun v hv => ?_⟩
  simp only [input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (hv | hv) | hv
  · rcases hv with rfl | rfl | rfl <;> exact hscalar.of_le (by omega)
  · obtain ⟨i, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    exact hvalue _ (hX i k)
  · obtain ⟨k, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact hvalue _ (hY k j)

/-- Complete actual `State.init` execution, with both encoded catalogues, computed tables,
preserved input and outside frame, bounded final state and the complete charged time bound. -/
theorem exec_input {w L m N : ℕ} (hw : 0 < w) (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (A : ℤ) (hA : 0 ≤ A) (hX : ∀ i k, |X i k| ≤ A) (hY : ∀ k j, |Y k j| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N)) :
    InputFits (w + 2) (input L m N X Y) ∧
    ∃ y, ExecWithin (w + 2) program (State.init (input L m N X Y)).data y (timeBound L m N) ∧
      y.Bounded (w + 2) ∧ BandParameters L m N y ∧
      (∀ side β, β < numBands L m N → ∀ p, p < 10 ^ L →
        y.mem (catalogueAddress L m N side β p) =
          encode (catalogueValue L m N side (matrixValues X Y side) β p)) ∧
      (∀ a < 2 ^ L, y.mem (inverseBase L m N + a) = MaskTable.lookup L m a) ∧
      (∀ gh : Fin (K0 L m) × Fin (K0 L m),
        y.mem (tableBase L m N + (MaskTable.pairRank gh).val) =
          (MaskTable.selectedMask gh).val) ∧
      (∀ b, ¬(inputEnd m N ≤ b ∧ b < memoryEnd L m N) →
        y.mem b = (State.init (input L m N X Y) : State 96).data.mem b) := by
  have hi := input_fits hw hm X Y A hA hX hY hmag hfit
  let x : Data 96 := (State.init (input L m N X Y)).data
  obtain ⟨y, he, hp, hv, ht, hf, hframe⟩ := exec hw hm x
    (by simp [x, State.init, Data.init, input]) (by simp [x, State.init, Data.init, input])
    (by simp [x, State.init, Data.init, input]) (matrixValues X Y) (init_matrix X Y) A hA
    (fun side _ hr _ hk => by
      cases side <;> simp only [matrixValues, dite_eq_left hr, dite_eq_left hk,
        Bool.false_eq_true, ↓reduceIte]
      · exact hX _ _
      · exact hY _ _) hmag hfit
  exact ⟨hi, y, he, he.bounded (Data.Bounded.init hi), hp, hv, ht, hf, hframe⟩

/-! ### Flat native preparation of every public band encoding -/

/-- The left catalogue retains the original mathematical band and leaf interfaces. -/
theorem catalogueValue_left {L m N : ℕ} (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (matrix : ℕ → ℕ → ℤ)
    (hX : ∀ i k, matrix i.val k.val = X i k) (β : ℕ) (τ : Leaf L) :
    catalogueValue L m N false matrix β (Encoding.leafIndex τ).val =
      encodingL (bandArrayL (MaskTable.layout hm) X β) τ := by
  apply Encoding.value_final_left
  exact fun u => by simpa only [Equiv.symm_apply_apply] using
    (bandValue_left hm X matrix hX β (finFunctionFinEquiv u))

/-- The right catalogue uses the same original flat leaf order. -/
theorem catalogueValue_right {L m N : ℕ} (hm : m ≤ L)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (matrix : ℕ → ℕ → ℤ)
    (hY : ∀ k i, matrix i.val k.val = Y k i) (β : ℕ) (τ : Leaf L) :
    catalogueValue L m N true matrix β (Encoding.leafIndex τ).val =
      encodingR (bandArrayR (MaskTable.layout hm) Y β) τ := by
  apply Encoding.value_final_right
  exact fun u => by simpa only [Equiv.symm_apply_apply] using
    (bandValue_right hm Y matrix (fun i k => hY k i) β (finFunctionFinEquiv u))

/-- One finite code-size bound for the 96-register program and its final halt. -/
theorem program_length_le : (program.program catalogue).length ≤ 16384 := by
  simp only [Code.program, List.length_append, Code.length_assemble, List.length_singleton]
  decide +kernel

/-- The uniform program does not inspect its target word width. -/
theorem not_readsWidth : ¬program.ReadsWidth :=
  Code.not_readsWidth_of_readsWidthBool rfl

/-- Every row and column band is encoded exactly once into its shared flat block. The
actual input contains only the three scalar parameters and signed matrices. `w` is the signed
source magnitude width and `w+2` is the target width used by the existing native kernels.
The prefix run exposes the actual final memory; its next instruction is the charged halt.
No unrelated caller memory or header is required to be zero in the general `exec` theorem. -/
theorem runs {w L m N : ℕ} (hw : 0 < w) (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (A : ℤ) (hA : 0 ≤ A) (hX : ∀ i k, |X i k| ≤ A) (hY : ∀ k j, |Y k j| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N)) :
    InputFits (w + 2) (input L m N X Y) ∧
    ∃ y n, n ≤ timeBound L m N ∧
      Runs (w + 2) (program.program catalogue) (State.init (input L m N X Y))
        ⟨program.size, y⟩ n ∧
      Executes (w + 2) (program.program catalogue) (State.init (input L m N X Y))
        (catalogueBase L m N) (n + 1) ∧
      y.Bounded (w + 2) ∧
      (∀ β < numBands L m N, ∀ τ,
        y.mem (catalogueAddress L m N false β (Encoding.leafIndex τ).val) =
          encode (encodingL (bandArrayL (MaskTable.layout hm) X β) τ)) ∧
      (∀ β < numBands L m N, ∀ τ,
        y.mem (catalogueAddress L m N true β (Encoding.leafIndex τ).val) =
          encode (encodingR (bandArrayR (MaskTable.layout hm) Y β) τ)) ∧
      (∀ a < 2 ^ L, y.mem (inverseBase L m N + a) = MaskTable.lookup L m a) ∧
      (∀ gh : Fin (K0 L m) × Fin (K0 L m),
        y.mem (tableBase L m N + (MaskTable.pairRank gh).val) =
          (MaskTable.selectedMask gh).val) ∧
      (∀ b, ¬(inputEnd m N ≤ b ∧ b < memoryEnd L m N) →
        y.mem b = (State.init (input L m N X Y) : State 96).data.mem b) := by
  obtain ⟨hi, y, ⟨n, hn, he⟩, hb, hp, hv, ht, hf, hframe⟩ :=
    exec_input hw hm X Y A hA hX hY hmag hfit
  refine ⟨hi, y, n, hn, ?_, ?_, hb, ?_, ?_, ht, hf, hframe⟩
  · simpa only [Nat.zero_add, State.init] using he.runs (pc := 0)
      (p := program.program catalogue) (Program.Contains.self _).append_left
  · simpa only [hp.catalogue, State.init] using he.executes catalogue
  · exact fun β hβ τ => (hv false β hβ _ (Encoding.leafIndex τ).isLt).trans
      (congrArg encode (catalogueValue_left hm X _ (fun i k => by simp [matrixValues]) β τ))
  · exact fun β hβ τ => (hv true β hβ _ (Encoding.leafIndex τ).isLt).trans
      (congrArg encode (catalogueValue_right hm Y _ (fun k i => by simp [matrixValues]) β τ))

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation
