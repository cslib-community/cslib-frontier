/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CBCMode.Uniform
public import CslibFrontier.Crypto.Computational.Encryption.IVStream.Concrete
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security for random-IV CBC mode

This module equips random-IV CBC mode (`Cslib.Crypto.BlockCipher.cbcEncrypt`,
`CslibFrontier/Crypto/Computational/Encryption/CBCMode/Uniform.lean`) with concrete `(t, q, ε)`
security bounds over `Cslib.Crypto.Game.IndistinguishableWithin` and
`Cslib.Crypto.Game.WithinTimeAndQueries`.

Reusing `Cslib.Crypto.BlockCipher.cbcToPrpDistinguisher`,
`Cslib.Crypto.BlockCipher.advantage_cbcEncrypt_le`, and the concrete simulator certificate in
`CslibFrontier/Crypto/Computational/Encryption/IVStream/Concrete.lean`, we obtain:

1. Concrete `(t, q)` resource preservation for `BlockCipher.cbcToPrpDistinguisher`, mapping an
   adversary budget `(t, q)` to
   `(ivModeReductionTime cH dH cW dW n (t, q), q * (t / E.blockLen n))` with zero dependence on the
   target adversary's tape count or state space size.
2. Concrete many-query left-or-right IND-CPA security from concrete `(t, q, ε)` PRP security
   (`BlockCipher.indistinguishableWithin_cbcEncrypt_of_prp`), with explicit birthday-style collision
   loss `4 * ((q * t).choose 2 / 2 ^ E.blockLen n)`.
3. Concrete PRP/PRF switching (`advantage_prpIdealGame_prfIdealGame_concrete_le` and
   `BlockCipher.indistinguishableWithin_prpRealGame_of_prf`), yielding concrete CBC IND-CPA security
   directly from concrete PRF security of `E`
   (`BlockCipher.indistinguishableWithin_cbcEncrypt_of_prf`).
4. Direct recovery of asymptotic `SymmetricINDCPAOn` via
   `Cslib.Crypto.Game.Indistinguishable.of_timeAndQueryBounded`.

## Main results

* `Cslib.Crypto.BlockCipher.withinTimeAndQueries_cbcToPrpDistinguisher`: concrete `(t, q)` resource
  preservation for `BlockCipher.cbcToPrpDistinguisher`.
* `Cslib.Crypto.BlockCipher.indistinguishableWithin_cbcEncrypt_of_prp`: concrete `(t, q, ε)`
  IND-CPA bound for random-IV CBC mode from concrete PRP security.
* `Cslib.Crypto.advantage_prpIdealGame_prfIdealGame_concrete_le`,
  `Cslib.Crypto.BlockCipher.indistinguishableWithin_prpRealGame_of_prf`: concrete PRP/PRF
  switching over `Game.WithinTimeAndQueries`.
* `Cslib.Crypto.BlockCipher.indistinguishableWithin_cbcEncrypt_of_prf`: concrete `(t, q, ε)`
  IND-CPA bound for random-IV CBC mode from concrete PRF security.
* `Cslib.Crypto.BlockCipher.PRP.indcpa_cbcEncrypt_of_concrete`: asymptotic `SymmetricINDCPAOn`
  recovered from concrete PRP security.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.6, Corollary 4.5, and Section 5.4.3 (Theorem 5.4).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace BlockCipher

/-- **Concrete `(t, q)` resource preservation for the CBC-to-PRP reduction.** Every `(t, q)`
CPA adversary is transformed into an
`(ivModeReductionTime cH dH cW dW n (t, q), ivModeReductionQueries q t (E.blockLen n))` PRP
distinguisher, with constants independent of the adversary's machine size. -/
theorem withinTimeAndQueries_cbcToPrpDistinguisher (E : BlockCipher) :
    ∃ cH dH cW dW : ℕ, ∀ (bit : Bool) (adversary : OracleDistinguisher) (n t q : ℕ),
      Game.WithinTimeAndQueries encBool n (t, q) adversary →
      Game.WithinTimeAndQueries encBool n
        (ivModeReductionTime cH dH cW dW n (t, q), ivModeReductionQueries q t (E.blockLen n))
        (E.cbcToPrpDistinguisher adversary bit) := by
  obtain ⟨cH, dH, cW, dW, h⟩ := withinTimeAndQueries_ivModeToPrfDistinguisher_blockLen
    E.blockLen_polyTime isQueryBounded_cbcBodyQueries isOraclePPTOn_cbcBodyQueries
  refine ⟨cH, dH, cW, dW, fun bit adversary n t q hw => ?_⟩
  have hred := h bit adversary n t q hw
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hTn, hTcomp⟩ := Game.withinOracleTime_iff.mp hred.1
    refine Game.withinOracleTime_iff.mpr
      ⟨T, hTn, hTcomp.congr fun n' aux State oracle s => ?_⟩
    simp only [BlockCipher.cbcToPrpDistinguisher_eq]
  · simpa only [BlockCipher.cbcToPrpDistinguisher_eq] using hred.2

/-- **Concrete IND-CPA security for random-IV CBC mode from concrete PRP security.** If `E` is
concretely `(WithinTimeAndQueries, ε)`-secure as a PRP, then `E.cbcEncrypt` is concretely
IND-CPA secure at budget `(t, q)` with advantage at most `2 * ε n r' + 4 * ((q * t).choose 2 /
2 ^ E.blockLen n)` where
`r' = (ivModeReductionTime cH dH cW dW n (t, q), ivModeReductionQueries q t (E.blockLen n))`. -/
theorem indistinguishableWithin_cbcEncrypt_of_prp (E : BlockCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hprp : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (Game.WithinTimeAndQueries encBool) ε) :
    ∃ cH dH cW dW : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (symmetricCPAGameOn
          (fun m => blockPairValid (E.blockLen m))
          (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary false n))
        (fun adversary n => ProbComp.eval (symmetricCPAGameOn
          (fun m => blockPairValid (E.blockLen m))
          (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary true n))
        (Game.WithinTimeAndQueries encBool)
        fun n r =>
          let r' := (ivModeReductionTime cH dH cW dW n r,
            ivModeReductionQueries r.2 r.1 (E.blockLen n))
          2 * ε n r' + 4 * (((r.2 * r.1).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ E.blockLen n) := by
  obtain ⟨cH, dH, cW, dW, hred⟩ := E.withinTimeAndQueries_cbcToPrpDistinguisher
  refine ⟨cH, dH, cW, dW, fun n r adversary hw => ?_⟩
  obtain ⟨T, hTn, hTcomp⟩ := Game.withinOracleTime_iff.mp hw.1
  have hsat : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ r.1 :=
    (hTcomp.on.query_bounds (n, [])).2.mono fun _ h => h.trans hTn
  have hadv := E.advantage_cbcEncrypt_le adversary hw.2 hsat
  let r' := (ivModeReductionTime cH dH cW dW n r,
    ivModeReductionQueries r.2 r.1 (E.blockLen n))
  have hprp₀ :
      (Game.advantage
        (ProbComp.eval (E.prpRealGame (E.cbcToPrpDistinguisher adversary false) n))
        (ProbComp.eval
          (prpIdealGame E.blockLen (E.cbcToPrpDistinguisher adversary false) n)) : ℝ) ≤
        ε n r' :=
    NNReal.coe_le_coe.mpr (hprp n r' _ (hred false adversary n r.1 r.2 hw))
  have hprp₁ :
      (Game.advantage
        (ProbComp.eval (E.prpRealGame (E.cbcToPrpDistinguisher adversary true) n))
        (ProbComp.eval
          (prpIdealGame E.blockLen (E.cbcToPrpDistinguisher adversary true) n)) : ℝ) ≤
        ε n r' :=
    NNReal.coe_le_coe.mpr (hprp n r' _ (hred true adversary n r.1 r.2 hw))
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  linarith

end BlockCipher

/-- **Concrete ideal-experiment PRP/PRF switching lemma** over `Game.WithinTimeAndQueries`: any
`(t, q)` distinguisher tells a uniform permutation on `blockLen n`-bit blocks from a uniform
random function on them with advantage at most `q.choose 2 / 2 ^ blockLen n`. -/
theorem advantage_prpIdealGame_prfIdealGame_concrete_le (blockLen : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prpIdealGame blockLen adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame blockLen blockLen adversary n))
      (Game.WithinTimeAndQueries encBool)
      fun n r => (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ blockLen n)⁻¹ := by
  intro n r adversary hw
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_prpIdealGame_prfIdealGame_le blockLen adversary n r.2 hw.2

namespace BlockCipher

/-- **Concrete PRP security from concrete PRF security.** If `E.prpRealGame` is concretely
`(WithinTimeAndQueries, ε)`-indistinguishable from `prfIdealGame E.blockLen E.blockLen`, then
`E` is concretely PRP-secure with switching loss `q.choose 2 / 2 ^ E.blockLen n`. -/
theorem indistinguishableWithin_prpRealGame_of_prf (E : BlockCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary n))
      (Game.WithinTimeAndQueries encBool) ε) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (Game.WithinTimeAndQueries encBool)
      fun n r => ε n r + (r.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ E.blockLen n)⁻¹ := by
  intro n r adversary hw
  refine (Game.advantage_triangle _
    (ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary n)) _).trans ?_
  refine add_le_add (hprf n r adversary hw) ?_
  rw [Game.advantage_comm]
  exact advantage_prpIdealGame_prfIdealGame_concrete_le E.blockLen n r adversary hw

/-- **Concrete IND-CPA security for random-IV CBC mode from concrete PRF security.** Composes
concrete PRP/PRF switching with `indistinguishableWithin_cbcEncrypt_of_prp`. -/
theorem indistinguishableWithin_cbcEncrypt_of_prf (E : BlockCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame E.blockLen E.blockLen adversary n))
      (Game.WithinTimeAndQueries encBool) ε) :
    ∃ cH dH cW dW : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (symmetricCPAGameOn
          (fun m => blockPairValid (E.blockLen m))
          (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary false n))
        (fun adversary n => ProbComp.eval (symmetricCPAGameOn
          (fun m => blockPairValid (E.blockLen m))
          (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary true n))
        (Game.WithinTimeAndQueries encBool)
        fun n r =>
          let r' := (ivModeReductionTime cH dH cW dW n r,
            ivModeReductionQueries r.2 r.1 (E.blockLen n))
          2 * ε n r' + 2 * ((r'.2.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ E.blockLen n)⁻¹) +
            4 * (((r.2 * r.1).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ E.blockLen n) := by
  obtain ⟨cH, dH, cW, dW, h⟩ :=
    E.indistinguishableWithin_cbcEncrypt_of_prp (E.indistinguishableWithin_prpRealGame_of_prf hprf)
  refine ⟨cH, dH, cW, dW, ?_⟩
  simpa only [mul_add, add_assoc] using h

/-- **Asymptotic recovery for random-IV CBC mode:** concrete `(t, q, ε)` PRP security with
super-polynomial block width `E.blockLen` implies asymptotic `SymmetricINDCPAOn` via
`Game.Indistinguishable.of_timeAndQueryBounded`. -/
theorem PRP.indcpa_cbcEncrypt_of_concrete {E : BlockCipher} {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hprp : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg_prp : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n))
    (hneg_blk : Negligible fun n => ((2 : ℝ≥0) ^ E.blockLen n)⁻¹) :
    SymmetricINDCPAOn (fun n => blockPairValid (E.blockLen n))
      (fun n => BitString.sampleList (E.keyLen n)) E.cbcEncrypt := by
  obtain ⟨cH, dH, cW, dW, hconc⟩ := E.indistinguishableWithin_cbcEncrypt_of_prp hprp
  refine Game.Indistinguishable.of_timeAndQueryBounded _ hconc fun T Q hT hQ => ?_
  have hTred := polynomiallyBounded_ivModeReductionTime cH dH cW dW hT hQ
  have hQred : PolynomiallyBounded fun n => ivModeReductionQueries (Q n) (T n) (E.blockLen n) :=
    (hQ.mul hT).mono_of_le fun n => Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have hprp_neg := hneg_prp _ _ hTred hQred
  have hcol_neg : Negligible fun n =>
      4 * (((Q n * T n).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ E.blockLen n) := by
    have hpoly : PolynomiallyBounded fun n => 4 * (Q n * T n * (Q n * T n)) :=
      (PolynomiallyBounded.const 4).mul ((hQ.mul hT).mul (hQ.mul hT))
    refine negligible_of_le (hneg_blk.polynomiallyBounded_mul hpoly) fun n => ?_
    rw [div_eq_mul_inv, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [show (4 : ℝ≥0) = ((4 : ℕ) : ℝ≥0) from by norm_num, ← Nat.cast_mul]
    refine Nat.cast_le.mpr (Nat.mul_le_mul_left 4 ?_)
    rw [Nat.choose_two_right]
    refine (Nat.div_le_self _ 2).trans ?_
    simpa [mul_assoc] using Nat.mul_le_mul_left (Q n * T n) (Nat.sub_le (Q n * T n) 1)
  have htwo_prp : Negligible fun n =>
      2 * ε n (ivModeReductionTime cH dH cW dW n (T n, Q n),
        ivModeReductionQueries (Q n) (T n) (E.blockLen n)) := by
    simpa only [Nat.cast_ofNat] using hprp_neg.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  exact htwo_prp.add hcol_neg

end BlockCipher

end Cslib.Crypto
