/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandEncode

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.WramOmega

/-!
# Every shared band, computed once

## Main results

* `BandPreparation.exec_encodeBands`: the complete native loop prepares, encodes and collects
  all bands of one matrix side. Catalogue cells retain the existing flat leaf numbering.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage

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

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation
