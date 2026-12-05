/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IVStream.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.OFBMode.Uniform
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security for output feedback (OFB) mode

This module equips OFB mode (`Cslib.Crypto.ofbWordEncrypt`,
`CslibFrontier/Crypto/Computational/Encryption/OFBMode/Uniform.lean`) with concrete `(t, q, ε)`
security bounds over `Cslib.Crypto.Game.IndistinguishableWithin` and
`Cslib.Crypto.Game.WithinTimeAndQueries`.

Reusing `Cslib.Crypto.ofbToPrfDistinguisher`, `Cslib.Crypto.advantage_ofbWordCPAGame_le`, and the
concrete simulator certificate in
`CslibFrontier/Crypto/Computational/Encryption/IVStream/Concrete.lean`, we obtain:

1. Concrete `(t, q)` resource preservation for `ofbToPrfDistinguisher`, mapping a `(t, q)` CPA
   adversary to `(ivModeReductionTime cH dH cW dW n (t, q), q * (t / n))` with zero dependence
   on the target adversary's tape count or state space size.
2. Concrete many-query left-or-right IND-CPA security for `ofbWordEncrypt family` from concrete
   `(t, q, ε)` PRF security (`indistinguishableWithin_ofbWordEncrypt_of_prf`), with explicit
   chain-collision loss `2 * (q * t) * (q * t + t) / 2 ^ n`.
3. Direct recovery of asymptotic `SymmetricINDCPAOn` via
   `Cslib.Crypto.Game.Indistinguishable.of_timeAndQueryBounded`.

## Main results

* `Cslib.Crypto.withinTimeAndQueries_ofbToPrfDistinguisher`: concrete `(t, q)` resource
  preservation for `ofbToPrfDistinguisher`.
* `Cslib.Crypto.indistinguishableWithin_ofbWordEncrypt_of_prf`: concrete `(t, q, ε)` IND-CPA
  bound for OFB mode from concrete PRF security.
* `Cslib.Crypto.PseudorandomFunction.indcpa_ofbWordEncrypt_of_concrete`: asymptotic
  `SymmetricINDCPAOn` recovered from concrete PRF security.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.3 (Attack Game 5.2) and Exercise 5.15(b).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- **Concrete `(t, q)` resource preservation for the OFB-to-PRF reduction.** Every `(t, q)`
CPA adversary is transformed into an `(ivModeReductionTime cH dH cW dW n (t, q),
ivModeReductionQueries q t n)` PRF distinguisher, with constants independent of the target
adversary's machine size. -/
theorem withinTimeAndQueries_ofbToPrfDistinguisher :
    ∃ cH dH cW dW : ℕ, ∀ (bit : Bool) (adversary : OracleDistinguisher) (n t q : ℕ),
      Game.WithinTimeAndQueries encBool n (t, q) adversary →
      Game.WithinTimeAndQueries encBool n
        (ivModeReductionTime cH dH cW dW n (t, q), ivModeReductionQueries q t n)
        (ofbToPrfDistinguisher adversary bit) := by
  have hb : ∀ (w : ℕ) (iv msg : List Bool),
      ((fun ks => List.zipWith xor ks msg) <$>
        ofbKeystreamQueries w iv (msg.length / w)).IsQueryBounded (msg.length / w) :=
    fun w iv msg =>
      isQueryBounded_map_word _ (isQueryBounded_ofbKeystreamQueries w iv (msg.length / w))
  have hbody := isOraclePPTOn_ivStreamBodyQueries
    (isOraclePPTOn_ofbKeystreamQueries (by fun_prop) (by fun_prop) (by fun_prop))
  obtain ⟨cH, dH, cW, dW, h⟩ := withinTimeAndQueries_ivModeToPrfDistinguisher hb hbody
  refine ⟨cH, dH, cW, dW, fun bit adversary n t q hw => ?_⟩
  have hred := h bit adversary n t q hw
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hTn, hTcomp⟩ := Game.withinOracleTime_iff.mp hred.1
    refine Game.withinOracleTime_iff.mpr
      ⟨T, hTn, hTcomp.congr fun n' aux State oracle s => ?_⟩
    simp only [ofbToPrfDistinguisher, ivStreamToPrfDistinguisher_eq]
  · simpa only [ofbToPrfDistinguisher, ivStreamToPrfDistinguisher_eq] using hred.2

/-- **Concrete IND-CPA security for OFB mode from concrete PRF security.** If `family` is
concretely `(WithinTimeAndQueries, ε)`-secure as a PRF and preserves `n`-bit block lengths, then
`ofbWordEncrypt family` is concretely IND-CPA secure at budget `(t, q)` with advantage at most
`2 * ε n r' + 2 * (q * t) * (q * t + t) / 2 ^ n` where
`r' = (ivModeReductionTime cH dH cW dW n (t, q), ivModeReductionQueries q t n)`. -/
theorem indistinguishableWithin_ofbWordEncrypt_of_prf
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      (Game.WithinTimeAndQueries encBool) ε) :
    ∃ cH dH cW dW : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt family) adversary false n))
        (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt family) adversary true n))
        (Game.WithinTimeAndQueries encBool)
        fun n r =>
          let r' := (ivModeReductionTime cH dH cW dW n r, ivModeReductionQueries r.2 r.1 n)
          2 * ε n r' +
            2 * ((r.2 : ℝ≥0) * r.1) * ((r.2 : ℝ≥0) * r.1 + r.1) / (2 : ℝ≥0) ^ n := by
  obtain ⟨cH, dH, cW, dW, hred⟩ := withinTimeAndQueries_ofbToPrfDistinguisher
  refine ⟨cH, dH, cW, dW, fun n r adversary hw => ?_⟩
  obtain ⟨T, hTn, hTcomp⟩ := Game.withinOracleTime_iff.mp hw.1
  have hsat : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ r.1 :=
    (hTcomp.on.query_bounds (n, [])).2.mono fun _ h => h.trans hTn
  have hadv := advantage_ofbWordCPAGame_le hlen adversary hw.2 hsat
  let r' := (ivModeReductionTime cH dH cW dW n r, ivModeReductionQueries r.2 r.1 n)
  have hprf₀ :
      (Game.advantage
        (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary false) n))
        (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary false) n)) : ℝ) ≤
        ε n r' :=
    NNReal.coe_le_coe.mpr (hprf n r' _ (hred false adversary n r.1 r.2 hw))
  have hprf₁ :
      (Game.advantage
        (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary true) n))
        (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary true) n)) : ℝ) ≤
        ε n r' :=
    NNReal.coe_le_coe.mpr (hprf n r' _ (hred true adversary n r.1 r.2 hw))
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  linarith

/-- **Asymptotic recovery for OFB mode:** concrete `(t, q, ε)` PRF security implies asymptotic
`SymmetricINDCPAOn` via `Game.Indistinguishable.of_timeAndQueryBounded`. -/
theorem PseudorandomFunction.indcpa_ofbWordEncrypt_of_concrete
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ofbWordEncrypt family) := by
  obtain ⟨cH, dH, cW, dW, hconc⟩ := indistinguishableWithin_ofbWordEncrypt_of_prf hlen hprf
  refine Game.Indistinguishable.of_timeAndQueryBounded _ hconc fun T Q hT hQ => ?_
  have hTred := polynomiallyBounded_ivModeReductionTime cH dH cW dW hT hQ
  have hQred : PolynomiallyBounded fun n => ivModeReductionQueries (Q n) (T n) n :=
    (hQ.mul hT).mono_of_le fun n => Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have hprf_neg := hneg _ _ hTred hQred
  negligible

end Cslib.Crypto
