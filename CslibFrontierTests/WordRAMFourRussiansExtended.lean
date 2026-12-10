/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses

/-!
# Concrete Lowering and `FullWordFriendly` Witness Tests

Concrete witnesses exercising `LookupTableFriendly.toLookupTableCompatible`,
`MixedOpFamily.exists_lowering`, `FullWordFriendly`, and `MixedOpFamily.exists_lowering_widthOne`
on explicit `BitOp` families (`popcountBitOp`, `countZerosBitOp`, and constant `1`) over
`StorageBackend.wordAligned`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansExtended

open Cslib.WordRAM Cslib.WordRAM.FourRussians

private def sampleMixedFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 1
  compat := ![countZerosBitOp]
  friendly := ![popcountBitOp]
  compat_ok i := by
    fin_cases i
    exact countZerosBitOp_lookupTableCompatible
  friendly_ok j := by
    fin_cases j
    exact popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly

example :
    (sampleMixedFamily.toBasis .standard (some 4) (some 4)).interp 16
        (.inr ⟨0, by simp [sampleMixedFamily]⟩) ![4, 13] =
      some 1 ∧
      (sampleMixedFamily.toBasis .standard (some 4) (some 4)).interp 16
        (.inr ⟨1, by simp [sampleMixedFamily]⟩) ![4, 13] =
      some 3 := by
  simp only [sampleMixedFamily, MixedOpFamily.toBasis, extendBitOps]
  decide

private theorem constOne_fullWordFriendly : FullWordFriendly (fun _ _ => 1) := by
  refine ⟨0, Fin.elim0, fun i => i.elim0, fun _ _ => ?_⟩
  refine ⟨0, 1, 2, 3, 0, 1, 2, .op (.const 2 1), by decide, trivial,
    by simp [Code.ReadsWidth, Op.ReadsWidth], fun L w x d hw _ _ _ => ?_⟩
  have h1w : Fits w 1 := Nat.one_lt_two_pow (by omega)
  exact ⟨d.set 2 1, ExecWithin.const h1w, rfl⟩

private def constMixedFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 1
  compat := ![countZerosBitOp]
  friendly := ![fun _ _ => 1]
  compat_ok i := by
    fin_cases i
    exact countZerosBitOp_lookupTableCompatible
  friendly_ok j := by
    fin_cases j
    have hna : NonAdaptiveFriendly (fun _ _ => 1) := by
      refine ⟨1, 0, Fin.elim0, le_rfl, fun i => i.elim0, fun _ _ => ?_⟩
      refine ⟨0, 0, 0, 1, 1, 3, Fin.elim0, 0, 1, 2, Fin.elim0, Fin.elim0, Fin.elim0, .skip,
        .op (.const 2 1), by decide, fun a _ _ => a.elim0, fun j₁ => j₁.elim0,
        trivial, by simp [Code.ReadsWidth], trivial, by simp [Code.ReadsWidth, Op.ReadsWidth], ?_⟩
      intro L w _ d hw _ _ _
      have h1w : Fits w 1 := Nat.one_lt_two_pow (by omega)
      refine ⟨d, ⟨0, le_rfl, .skip⟩, fun j => j.elim0, fun d₂ _ _ _ => ?_⟩
      exact ⟨d₂.set 2 1, ExecWithin.const h1w, rfl⟩
    exact hna.toLookupTableFriendly

example : LookupTableCompatible popcountBitOp :=
  popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly.toLookupTableCompatible

example :
    ∃ (aMax qTab cMax nScr K w₀ rSplit : ℕ) (subOps : Fin qTab → BitOp) (isCompat : Fin qTab → Bool)
      (slack : Fin qTab → ℕ) (subCap : ℕ → ℕ → Fin qTab → ℕ)
      (emitOp : ∀ {r : ℕ}, (env : Fin (4 * qTab + 1) → Fin r) →
        Fin 2 → Fin r → Fin r → Fin r → (Fin nScr → Fin r) → Code .standard r),
      1 ≤ aMax ∧ 2 ≤ cMax ∧ 1 ≤ K ∧ 1 ≤ rSplit ∧ rSplit < w₀ ∧ (∀ t, slack t < w₀) ∧
      (∀ Lc Lf t, subCap Lc Lf t = if isCompat t then Lc else Lf / rSplit + slack t) ∧
      (∀ t, CompatibleAt cMax (subOps t)) ∧
      (∀ {r} env i rk rx dst scr, ¬(emitOp (r := r) env i rk rx dst scr).ReadsWidth) := by
  obtain ⟨aMax, qTab, cMax, nScr, K, w₀, rSplit, subOps, isCompat, slack, subCap, emitOp,
      ha, hc, hK, hr1, hrw, hsl, hcap, _, hsub, _, hnw, _⟩ :=
    sampleMixedFamily.exists_lowering StorageBackend.wordAligned (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨aMax, qTab, cMax, nScr, K, w₀, rSplit, subOps, isCompat, slack, subCap, emitOp,
    ha, hc, hK, hr1, hrw, hsl, hcap, hsub, hnw⟩

example :
    ∃ (qTab cMax nScr K w₀ rSplit : ℕ) (subOps : Fin qTab → BitOp) (isCompat : Fin qTab → Bool)
      (slack : Fin qTab → ℕ) (subCap : ℕ → ℕ → Fin qTab → ℕ)
      (emitOp : ∀ {r : ℕ}, (env : Fin (4 * qTab + 1) → Fin r) →
        Fin 2 → Fin r → Fin r → Fin r → (Fin nScr → Fin r) → Code .standard r),
      2 ≤ cMax ∧ 1 ≤ K ∧ 1 ≤ rSplit ∧ rSplit < w₀ ∧ (∀ t, slack t < w₀) ∧
      (∀ Lc Lf t, subCap Lc Lf t = if isCompat t then Lc else Lf / rSplit + slack t) ∧
      (∀ Lc Lf w t, max Lf w₀ ≤ w → cMax * (Lc + 1) < w → cMax * (subCap Lc Lf t + 1) < w) ∧
      (∀ t, CompatibleAt cMax (subOps t)) ∧
      (∀ {r} env i rk rx dst scr, ¬(emitOp (r := r) env i rk rx dst scr).ReadsWidth) := by
  have hfull : ∀ j : Fin 1, FullWordFriendly (constMixedFamily.friendly j) := fun j => by
    fin_cases j
    exact constOne_fullWordFriendly
  obtain ⟨qTab, cMax, nScr, K, w₀, rSplit, subOps, isCompat, slack, subCap, emitOp,
      hc, hK, hr1, hrw, hsl, hcap, hbd, hsub, _, hnw, _⟩ :=
    constMixedFamily.exists_lowering_widthOne StorageBackend.wordAligned hfull
      (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨qTab, cMax, nScr, K, w₀, rSplit, subOps, isCompat, slack, subCap, emitOp,
    hc, hK, hr1, hrw, hsl, hcap, hbd, hsub, hnw⟩

end CslibFrontierTests.WordRAMFourRussiansExtended
