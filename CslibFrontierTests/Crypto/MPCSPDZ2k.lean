/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.SPDZ2k
import CslibFrontier.Languages.Probabilistic.Notation

/-!
# Concrete Tests for $\mathsf{SPD}\mathbb{Z}_{2^k}$ Authentication and Ring `MACCheck`

Non-vacuous concrete witnesses over `k = 4, s = 4` (`ZMod 256` authenticated domain projecting to
`ZMod 16` plaintexts, `ZMod 16` keys and batch weights) exercising
`CslibFrontier.Crypto.Protocols.MPC.SPDZ2k`:

1. **Authenticated sharing, high-bit carries, and honest `macCheckProtocol`:** linear operations,
   Beaver multiplication `mulOnline` tolerating `2 ^ 4` carries (`d + 16`, `e + 32`, `sc + 48`),
   and honest acceptance of `SPDZ.macCheckProtocol` over `ZMod 256`.
2. **Worst-case zero-divisor forgery (`e = 2 ^ 3 = 8`) and high-bit boundary (`e = 2 ^ 4 = 16`,
   `e = 2 ^ 7 = 128`):** single-opening uniqueness `≤ 1` and `≤ 1 / 16` soundness at `e = 8`, versus
   `plaintextHom 4 4 e = 0` at `e = 16` and `2 ^ 3 = 8` accepting keys (`1 / 2` probability) at
   `e = 128`.
3. **Sharp batch `MACCheck` soundness (`≤ 9 / 64`) and authentic residual bridge:** exact
   `(4 + 5) * 16 = 4 * 36` constant-shift `(α, χ)` sharpness witness at `e = 8`, concrete
   `PartyCheckInput.AuthenticFor` non-vacuity check for `eval_ringMacCheck_of_authentic_le`, and
   external `module` unfolding checks for the three exposed game definitions.
-/

public section

namespace CslibFrontierTests.Crypto.MPCSPDZ2k

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.SPDZ
open Cslib.Crypto.Protocols.MPC.SPDZ2k
open scoped Finset ENNReal

/-! ### 1. Authenticated operations over `ZMod 256` projecting to `ZMod 16` -/

/-- Lifted 4-bit MAC key `α = 11` inside `ZMod (2 ^ (4 + 4))`. -/
private def testKey : ZMod (2 ^ 4) := 11

/-- Authenticated share of `x = 19` (`plaintext = 3 mod 16`, `delta = 1`) under `α = 11`:
`macSum = 11 * (19 + 1) = 220` (`macShares = ![100, 120]`). -/
private def authX : AuthShare (2 ^ (4 + 4)) 2 where
  delta := 1
  valShares := ![7, 12]
  macShares := ![100, 120]

/-- Authenticated share of `y = 21` (`plaintext = 5 mod 16`, `delta = 0`) under `α = 11`:
`macSum = 11 * 21 = 231` (`macShares = ![101, 130]`). -/
private def authY : AuthShare (2 ^ (4 + 4)) 2 where
  delta := 0
  valShares := ![10, 11]
  macShares := ![101, 130]

/-- Authenticated Beaver triple `(a = 6, b = 7, c = 42)` under `α = 11`:
`macSum(a) = 66`, `macSum(b) = 77`, `macSum(c) = 462 ≡ 206 (mod 256)`. -/
private def authA : AuthShare (2 ^ (4 + 4)) 2 := ⟨0, ![2, 4], ![30, 36]⟩
private def authB : AuthShare (2 ^ (4 + 4)) 2 := ⟨0, ![3, 4], ![40, 37]⟩
private def authC : AuthShare (2 ^ (4 + 4)) 2 := ⟨0, ![20, 22], ![100, 106]⟩

private theorem all_shares_valid :
    authX.Valid (testKey.cast : ZMod (2 ^ (4 + 4))) ∧
      authY.Valid (testKey.cast : ZMod (2 ^ (4 + 4))) ∧
      authA.Valid (testKey.cast : ZMod (2 ^ (4 + 4))) ∧
      authB.Valid (testKey.cast : ZMod (2 ^ (4 + 4))) ∧
      authC.Valid (testKey.cast : ZMod (2 ^ (4 + 4))) := by
  decide

/-- Linear operations preserve `AuthShare.Valid` and project to exact `ZMod (2 ^ 4)` plaintexts:
`3 * 3 - 5 + 2 = 6 (mod 16)`. -/
private theorem linear_ops_correct :
    let lin := AuthShare.addConst 2 ((3 : ZMod (2 ^ (4 + 4))) • authX - authY)
    AuthShare.plaintext (k := 4) (s := 4) lin = (6 : ZMod (2 ^ 4)) ∧
      lin.Valid (testKey.cast : ZMod (2 ^ (4 + 4))) := by
  refine ⟨by decide, ?_⟩
  exact AuthShare.Valid.addConst 2
    ((AuthShare.Valid.smul 3 all_shares_valid.left).sub all_shares_valid.right.left)

/-- Carry-shifted Beaver product share `sc'` matching `authC` modulo `16` (`42 + 48 = 90`,
with MAC share `100 + 11 * 48 ≡ 116 (mod 256)`). -/
private def authCShifted : AuthShare (2 ^ (4 + 4)) 2 := ⟨0, ![68, 22], ![116, 106]⟩

/-- High-bit-shifted Beaver multiplication (`d' = d + 16`, `e' = e + 32`, `sc' = sc + 48`) still
computes `3 * 5 = 15 (mod 16)` via `AuthShare.plaintext_mulOnline_eq_mul` and preserves
`AuthShare.Valid` in `ZMod (2 ^ (4 + 4))`. -/
private theorem mulOnline_carry_tolerant :
    let d : ZMod (2 ^ (4 + 4)) := (authX - authA).secret + 16
    let e : ZMod (2 ^ (4 + 4)) := (authY - authB).secret + 32
    let prod := AuthShare.mulOnline authA authB authCShifted d e
    AuthShare.plaintext (k := 4) (s := 4) prod =
        AuthShare.plaintext (k := 4) (s := 4) authX *
          AuthShare.plaintext (k := 4) (s := 4) authY ∧
      AuthShare.plaintext (k := 4) (s := 4) prod = (15 : ZMod (2 ^ 4)) ∧
      prod.Valid (testKey.cast : ZMod (2 ^ (4 + 4))) := by
  have hsc' : authCShifted.Valid (testKey.cast : ZMod (2 ^ (4 + 4))) := by decide
  have hmul :
      AuthShare.plaintext (k := 4) (s := 4)
          (AuthShare.mulOnline authA authB authCShifted ((authX - authA).secret + 16)
            ((authY - authB).secret + 32)) =
        AuthShare.plaintext (k := 4) (s := 4) authX *
          AuthShare.plaintext (k := 4) (s := 4) authY :=
    AuthShare.plaintext_mulOnline_eq_mul authX authY authA authB authCShifted
      ((authX - authA).secret + 16) ((authY - authB).secret + 32)
      (by decide) (by decide) (by decide)
  refine ⟨hmul, ?_, AuthShare.Valid.mulOnline ((authX - authA).secret + 16)
    ((authY - authB).secret + 32) all_shares_valid.right.right.left
    all_shares_valid.right.right.right.left hsc'⟩
  rw [hmul]
  decide

/-- Honest `SPDZ.macCheckProtocol` over `ZMod (2 ^ (4 + 4))` (`n = 2`, `T = 2`) with lifted 4-bit
weights `![5, 13]` and key shares `![4, 7]` (`sum = 11`) accepts with probability `1`. -/
private def honestBatch : Fin 2 → PartyCheckInput (2 ^ (4 + 4)) 2 := fun i =>
  { opened := ![⟨authX.secret, authX.delta⟩, ⟨authY.secret, authY.delta⟩]
    macShares := ![authX.macShares i, authY.macShares i]
    keyShare := ![4, 7] i
    weights := fun l => ((![5, 13] l : ZMod (2 ^ 4)).cast : ZMod (2 ^ (4 + 4))) }

private theorem honestBatch_honest :
    PartyCheckInput.Honest (testKey.cast : ZMod (2 ^ (4 + 4))) ![authX, authY]
      ![⟨authX.secret, authX.delta⟩, ⟨authY.secret, authY.delta⟩]
      (fun l => ((![5, 13] l : ZMod (2 ^ 4)).cast : ZMod (2 ^ (4 + 4)))) honestBatch := by
  exact ⟨⟨fun _ => rfl, fun _ => rfl, by decide, by decide, by decide, by decide⟩, by decide⟩

private theorem honest_macCheckProtocol_accepts :
    ((macCheckProtocol (2 ^ (4 + 4)) 2 2 (ProbComp.uniform (ZMod (2 ^ (4 + 4))))
        (· + ·)).evalWith
      noOracleWorld honestBatch).map Prod.snd = PMF.pure (fun _ => true) :=
  eval_snd_macCheckProtocol_eq_pure_true _ _ honestBatch_honest

/-! ### 2. Zero-divisor single-opening soundness and high-bit boundaries -/

/-- Worst-case plaintext-changing zero divisor `e = 2 ^ 3 = 8 : ZMod 256`:
`plaintextHom 4 4 8 ≠ 0`, `card_filter_mul_cast_eq_le_one` gives `≤ 1` (attained at `δ = 56`), and
`ringSingleOpeningGame` cheating probability is at most `1 / 16`. -/
private theorem zero_divisor_single_opening_sound :
    plaintextHom 4 4 (8 : ZMod 256) ≠ 0 ∧
      #{α : ZMod 16 | (8 : ZMod 256) * (α.cast : ZMod 256) = 56} = 1 ∧
      (ProbComp.eval (ringSingleOpeningGame 4 4 8 56)) true ≤ (2 ^ 4 : ℝ≥0∞)⁻¹ ∧
      Pr[ringSingleOpeningGame 4 4 8 56] ≤ 1 / (2 ^ 4 : ℝ) :=
  ⟨by decide, by decide, eval_ringSingleOpeningGame_le (by decide) 56,
    probability_ringSingleOpeningGame_le (by decide) 56⟩

/-- Negative / tightness witnesses for high-bit errors:
`e = 2 ^ 4 = 16` and `e = 2 ^ 7 = 128` both vanish in `ZMod 16` (`plaintextHom 4 4 e = 0`), and
`e = 128` accepts `2 ^ 3 = 8` keys out of `16` (probability `1 / 2`). -/
theorem high_bit_errors_boundary :
    plaintextHom 4 4 (16 : ZMod (2 ^ (4 + 4))) = 0 ∧
      plaintextHom 4 4 (128 : ZMod (2 ^ (4 + 4))) = 0 ∧
      #{α : ZMod (2 ^ 4) | (128 : ZMod (2 ^ (4 + 4))) * (α.cast : ZMod (2 ^ (4 + 4))) = 0} =
        2 ^ 3 ∧
      #{α : ZMod (2 ^ 1) | (1 : ZMod (2 ^ (0 + 1))) * (α.cast : ZMod (2 ^ (0 + 1))) = 0} =
        2 ^ 0 := by
  have h := card_filter_mul_cast_eq_half (k := 4) (s := 4) (by omega)
  have he : ((2 ^ (4 + 4 - 1) : ℕ) : ZMod (2 ^ (4 + 4))) = 128 := by decide
  rw [he] at h
  have h0 := card_filter_mul_cast_eq_half (k := 0) (s := 1) le_rfl
  exact ⟨by decide, h.left, h.right, h0.right⟩

/-! ### 3. Sharp batch `MACCheck` soundness and authentic residual bridge -/

/-- Exactness check for `card_filter_batch_mul_cast_le` at `k = 4, s = 4`:
with `err₀ = 8`, `R = 0`, and the constant (non-adaptive) shift `δ(χ₀) = 0`, exactly `36` pairs
`(α, χ₀)` satisfy `(χ₀.cast * 8) * α.cast = 0 (mod 256)`, matching `4 * 36 = (4 + 5) * 16` with
equality. -/
theorem batch_bound_sharp_witness :
    #{p : ZMod 16 × ZMod 16 |
        ((p.snd.cast : ZMod 256) * 8 + 0) * p.fst.cast = 0} = 36 ∧
      4 * #{p : ZMod 16 × ZMod 16 |
        ((p.snd.cast : ZMod 256) * 8 + 0) * p.fst.cast = 0} = (4 + 5) * 2 ^ 4 := by
  have h36 :
      #{p : ZMod 16 × ZMod 16 |
          ((p.snd.cast : ZMod 256) * 8 + 0) * p.fst.cast = 0} = 36 := by
    decide
  exact ⟨h36, by rw [h36]; norm_num⟩

/-- End-to-end authentic residual check bridge (`eval_ringMacCheck_of_authentic_le`):
with corrupt party key share `corrKey = 17` and honest party key share `alpha : ZMod 16`
(`val = alpha.cast`), tampering with `authX`'s opened value by `+8` yields acceptance probability
at most `9 / 64`. -/
private def forgedAuthenticInp (alpha : ZMod (2 ^ 4)) (chi : Fin 2 → ZMod (2 ^ 4)) :
    Fin 2 → PartyCheckInput (2 ^ (4 + 4)) 2
  | ⟨0, _⟩ =>
    { opened := ![⟨authX.secret + 8, authX.delta⟩, ⟨authY.secret, authY.delta⟩]
      macShares := ![authX.macShares 0 + 17 * (authX.secret + authX.delta) -
        testKey.cast * (authX.secret + authX.delta) + alpha.cast * (authX.secret + authX.delta),
        authY.macShares 0 + 17 * (authY.secret + authY.delta) -
        testKey.cast * (authY.secret + authY.delta) + alpha.cast * (authY.secret + authY.delta)]
      keyShare := alpha.cast
      weights := fun l => ((chi l).cast : ZMod (2 ^ (4 + 4))) }
  | ⟨1, _⟩ =>
    { opened := ![⟨authX.secret + 8, authX.delta⟩, ⟨authY.secret, authY.delta⟩]
      macShares := ![authX.macShares 1, authY.macShares 1]
      keyShare := 17
      weights := fun l => ((chi l).cast : ZMod (2 ^ (4 + 4))) }

private theorem forgedAuthenticInp_sound :
    (ProbComp.eval do
        let alpha ← $ᵗ ZMod (2 ^ 4)
        let chi ← $ᵗ (Fin 2 → ZMod (2 ^ 4))
        return decide ((∑ i : Fin 2, checkResidual (forgedAuthenticInp alpha chi i)) + 0 = 0))
      true ≤ ((4 : ℝ≥0∞) + 5) / (4 * (2 ^ 4 : ℝ≥0∞)) := by
  let shares : ZMod (2 ^ 4) → Fin 2 → AuthShare (2 ^ (4 + 4)) 2
    | alpha, ⟨0, _⟩ =>
      ⟨authX.delta, authX.valShares,
        ![authX.macShares 0 + 17 * (authX.secret + authX.delta) -
          testKey.cast * (authX.secret + authX.delta) + alpha.cast * (authX.secret + authX.delta),
          authX.macShares 1]⟩
    | alpha, ⟨1, _⟩ =>
      ⟨authY.delta, authY.valShares,
        ![authY.macShares 0 + 17 * (authY.secret + authY.delta) -
          testKey.cast * (authY.secret + authY.delta) + alpha.cast * (authY.secret + authY.delta),
          authY.macShares 1]⟩
  refine eval_ringMacCheck_of_authentic_le (k := 4) (s := 4) (n := 2) (T := 2)
    (corrKey := 17) (trueSecrets := ![authX.secret, authY.secret]) shares ?_
    (opened := ![⟨authX.secret + 8, authX.delta⟩, ⟨authY.secret, authY.delta⟩])
    forgedAuthenticInp ?_ ⟨0, by decide⟩ (fun _ => 0)
  · intro alpha l
    fin_cases l <;> rfl
  · intro alpha chi
    refine
      { opened_eq := fun i => by fin_cases i <;> rfl
        weights_eq := fun i => by fin_cases i <;> rfl
        macShares_eq := fun i l => by fin_cases i <;> fin_cases l <;> rfl
        delta_eq := fun l => by fin_cases l <;> rfl
        sum_keyShare := by simp [Fin.sum_univ_two, forgedAuthenticInp]
        valid_shares := fun l => by
          fin_cases l
          · have hv := all_shares_valid.left
            simp only [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, shares] at hv ⊢
            linear_combination hv
          · have hv := all_shares_valid.right.left
            simp only [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, shares] at hv ⊢
            linear_combination hv }

/-- External `module` clients can unfold all three exposed SPDZ2k game definitions directly. -/
private theorem exposed_games_unfold_externally :
    ringSingleOpeningGame 4 4 0 0 =
        (do let alpha ← $ᵗ ZMod (2 ^ 4)
            return decide ((0 : ZMod (2 ^ (4 + 4))) * alpha.cast = 0)) ∧
      ringMacCheckSoundnessGame 4 4 1 (fun _ => 0) (fun _ => 0) =
        (do let alpha ← $ᵗ ZMod (2 ^ 4)
            let chi ← $ᵗ (Fin 1 → ZMod (2 ^ 4))
            return decide ((alpha.cast : ZMod (2 ^ (4 + 4))) *
              (∑ l : Fin 1, (chi l).cast * 0) = 0)) ∧
      ringMacCheckSoundnessAdvGame 4 4 1 (pure ()) (fun _ _ => 0) (fun _ _ => 0) =
        (do let _ ← pure ()
            let alpha ← $ᵗ ZMod (2 ^ 4)
            let chi ← $ᵗ (Fin 1 → ZMod (2 ^ 4))
            return decide ((∃ _ : Fin 1, plaintextHom 4 4 (0 : ZMod (2 ^ (4 + 4))) ≠ 0) ∧
              (alpha.cast : ZMod (2 ^ (4 + 4))) *
                (∑ l : Fin 1, (chi l).cast * 0) = 0)) :=
  ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.MPCSPDZ2k
