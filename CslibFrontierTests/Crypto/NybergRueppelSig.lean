/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.NybergRueppelSig

/-!
# Concrete Tests for Nyberg–Rueppel Message-Recovery Signatures

Non-vacuous concrete evaluations and boundary checks for `Cslib.Crypto.Protocols.NybergRueppelSig`
over `ZMod 7` and degenerate/composite boundaries over `ZMod 7` (`g = 0`, `f = id`) and `ZMod 6`:

1. **Positive `ZMod 7` checks:** `DecidableEq`/`Fintype`/`Nonempty` on `Signature 7` (`card = 49`),
   concrete `sign`/`recover` evaluation with nonlinear mask `u ↦ u ^ 5 + 1`, and concrete
   non-honest two-fork extraction (`forkSig7` sharing the reconstructed commitment of `sig7`).
2. **Degenerate and composite boundaries:** fixed-message `s` collapse at `f = id`
   (`PMF.pure 0 ≠ uniformOfFintype (ZMod 7)`), `g = 0` concrete key-blindness checks, and
   composite `ZMod 6` where recovery still holds, distinct keys `4 ≠ 1` collide on `pk = 1 • 2`,
   and `extractSK` fails on zero-divisor difference `2`.
-/

public section

namespace CslibFrontierTests.Crypto.NybergRueppelSig

open Cslib.Crypto.Protocols.NybergRueppelSig Cslib.Probability

/-! ### 1. Positive Prime-Order Checks (`ZMod 7`) -/

/-- Nonlinear injective mask `u ↦ u ^ 5 + 1` on `ZMod 7`. -/
@[expose] def mask7 (u : ZMod 7) : ZMod 7 := u ^ 5 + 1

/-- Concrete signature fixture over `ZMod 7` (`g = 2`, `sk = 3`, `m = 4`, `k = 5`). -/
@[expose] def sig7 : Signature 7 := sign (2 : ZMod 7) mask7 3 4 5

/-- Distinct forked signature sharing the reconstructed commitment of `sig7`. -/
@[expose] def forkSig7 : Signature 7 := ⟨1, 2⟩

/-- `DecidableEq`, `Nonempty`, and `Fintype` on `Signature 7` (`card = 49`). -/
example : sig7 = ⟨3, 3⟩ ∧ sig7 ≠ forkSig7 ∧
    Fintype.card (Signature 7) = 49 ∧ Nonempty (Signature 7) := by
  refine ⟨by decide, by decide, ?_, inferInstance⟩
  rw [Fintype.card_congr
    { toFun := fun sig => (sig.r, sig.s)
      invFun := fun p => match p with | (r₀, s₀) => ⟨r₀, s₀⟩
      left_inv := fun sig => by cases sig; rfl
      right_inv := fun p => by cases p; rfl }]
  simp

/-- Concrete commitment reconstruction, exact recovery, and non-honest two-fork extraction on
`ZMod 7`. -/
example :
    sig7.s • (2 : ZMod 7) + sig7.r • ((3 : ZMod 7) • (2 : ZMod 7)) = (5 : ZMod 7) • (2 : ZMod 7) ∧
      recover (2 : ZMod 7) mask7 ((3 : ZMod 7) • (2 : ZMod 7)) sig7 = 4 ∧
      sig7.s • (2 : ZMod 7) + sig7.r • ((3 : ZMod 7) • (2 : ZMod 7)) =
        forkSig7.s • (2 : ZMod 7) + forkSig7.r • ((3 : ZMod 7) • (2 : ZMod 7)) ∧
      sig7.r ≠ forkSig7.r ∧
      extractSK sig7 forkSig7 • (2 : ZMod 7) = (3 : ZMod 7) • (2 : ZMod 7) ∧
      extractSK sig7 forkSig7 = 3 := by
  have hinv : (sig7.r - forkSig7.r)⁻¹ = 4 := by
    have hr : sig7.r - forkSig7.r = ((2 : ℕ) : ZMod 7) := by decide
    have hmul : ((2 : ℕ) : ZMod 7) * 4 = 1 := by decide
    rw [hr]
    calc
      ((2 : ℕ) : ZMod 7)⁻¹ = ((2 : ℕ) : ZMod 7)⁻¹ * (((2 : ℕ) : ZMod 7) * 4) := by
        rw [hmul, mul_one]
      _ = (((2 : ℕ) : ZMod 7) * ((2 : ℕ) : ZMod 7)⁻¹) * 4 := by
        rw [← mul_assoc, mul_comm ((2 : ℕ) : ZMod 7)⁻¹]
      _ = 4 := by rw [ZMod.coe_mul_inv_eq_one 2 (by decide), one_mul]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  all_goals
    simp only [extractSK, hinv]
    decide

/-! ### 2. Degenerate and Composite-Modulus Boundaries -/

/-- Fixed-message `s` collapses to point mass `0` (distinct from uniform on `ZMod 7`) when
`f = id`, `g = 1`, `sk = 1`, `m = 0`. -/
example :
    (PMF.uniformOfFintype (ZMod 7)).map (fun k => (sign (1 : ZMod 7) id 1 0 k).s) =
        _root_.PMF.pure (0 : ZMod 7) ∧
      (PMF.uniformOfFintype (ZMod 7)).map (fun k => (sign (1 : ZMod 7) id 1 0 k).s) ≠
        PMF.uniformOfFintype (ZMod 7) := by
  have hconst : (fun k : ZMod 7 => (sign (1 : ZMod 7) id 1 0 k).s) = fun _ => 0 := by
    ext k
    simp [sign]
  have hcol :
      (PMF.uniformOfFintype (ZMod 7)).map (fun k => (sign (1 : ZMod 7) id 1 0 k).s) =
        _root_.PMF.pure (0 : ZMod 7) := by
    rw [hconst]
    exact PMF.map_const _ 0
  refine ⟨hcol, ?_⟩
  intro heq
  have hval := congrArg (fun d : PMF (ZMod 7) => d 0) (hcol.symm.trans heq)
  simp only [PMF.pure_apply, ite_true, PMF.uniformOfFintype_apply, ZMod.card,
    Nat.cast_ofNat] at hval
  have hmul := congrArg (· * (7 : ENNReal)) hval
  rw [one_mul, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top] at hmul
  norm_num at hmul

/-- With `g = 0`, `r` ignores the nonce and every candidate `sk'` matches `pk = 0` and recovers
the signed message. -/
example :
    (sign (0 : ZMod 7) mask7 3 4 5).r = 4 + mask7 0 ∧
      (sign (0 : ZMod 7) mask7 3 4 5).r = (sign (0 : ZMod 7) mask7 3 4 2).r ∧
      recover (0 : ZMod 7) mask7 ((5 : ZMod 7) • 0) (sign 0 mask7 3 4 2) = 4 := by
  decide

/-- Over composite `ZMod 6`, recovery still holds, distinct key `4 ≠ 1` shares `pk = 1 • 2`
and also recovers `5`, and same-nonce extraction fails on the zero divisor `r₁ - r₂ = 2`. -/
example :
    recover (2 : ZMod 6) id ((1 : ZMod 6) • 2) (sign (2 : ZMod 6) id 1 5 3) = 5 ∧
      (∃ sk' : ZMod 6, sk' ≠ 1 ∧ sk' • (2 : ZMod 6) = (1 : ZMod 6) • 2 ∧
        recover (2 : ZMod 6) id (sk' • 2) (sign (2 : ZMod 6) id 1 5 3) = 5) ∧
      (sign (1 : ZMod 6) id 5 3 2).r - (sign (1 : ZMod 6) id 5 1 2).r = 2 ∧
      extractSK (sign (1 : ZMod 6) id 5 3 2) (sign (1 : ZMod 6) id 5 1 2) ≠ 5 := by
  refine ⟨by decide, ⟨4, by decide, by decide, by decide⟩, by decide, ?_⟩
  · intro h
    have hmul := congrArg ((2 : ZMod 6) * ·) h
    have hg : (2 : ZMod 6) * (2 : ZMod 6)⁻¹ = 2 := by
      rw [ZMod.mul_inv_eq_gcd]
      decide
    have hr : (sign (1 : ZMod 6) id 5 3 2).r - (sign (1 : ZMod 6) id 5 1 2).r = 2 := by decide
    have hs : (sign (1 : ZMod 6) id 5 1 2).s - (sign (1 : ZMod 6) id 5 3 2).s = 4 := by decide
    rw [extractSK, hr, hs, ← mul_assoc, hg] at hmul
    exact absurd hmul (by decide)

end CslibFrontierTests.Crypto.NybergRueppelSig
