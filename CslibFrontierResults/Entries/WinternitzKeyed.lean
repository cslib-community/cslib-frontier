/-
Copyright (c) 2026 Gabriel Larotonda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Larotonda
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.WinternitzKeyed

/-!
# Collected results: Winternitz one-time signatures for a keyed chain family
-/

register_result "winternitz-keyed-one-time-signature" where
  title := "Concrete one-time security of keyed Winternitz signatures: a forger yields a \
    chain-step inverter or a collision finder"
  topic := "cryptography"
  original := true
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 14.4 (background)",
      locator := "v0.6, Section 14.3, printed p. 592; Attack Game 14.1 and Definition 14.5, \
        printed p. 591" },
    { paper := DodsSmartStam2005, theorem := "Theorem 1 (background)",
      locator := "Section 4.3, p. 105" }
  ]
  theorems := [
    Cslib.Crypto.WinternitzKeyed.succProbability_eufOneTimeGame_le,
    Cslib.Crypto.WinternitzKeyed.succProbability_eufOneTimeGame_le_mix
  ]
  corollaries := [
    Cslib.Crypto.WinternitzKeyed.succProbability_eufOneTimeGame_le_mix_two_pow,
    Cslib.Crypto.WinternitzKeyed.verify_sign
  ]
  scope := "Concrete bound (succProbability_eufOneTimeGame_le), for n ≥ 1: the forger's success \
    is at most dyadicSize (P.len n) times the sum over the levels c < P.d n of the inverter's \
    successes, plus the finder's success; the position guess uses fair coins over \
    dyadicSize (P.len n) slots, where the source's loss is n·d. \
    succProbability_eufOneTimeGame_le_mix replaces the sum by dyadicSize (P.d n - 1) times one \
    success, against a level with the exact law of sampleLevel: fair coins below \
    dyadicSize (P.d n - 1), capped at P.d n - 1, so the top level is heavier in general (for \
    d = 3 the levels have probabilities 1/4, 1/4, 1/2) and the level is uniform when P.d n is a \
    power of two (succProbability_eufOneTimeGame_le_mix_two_pow, with the factor P.d n). These \
    bounds assume nothing about H beyond polynomial time and length preservation. \
    Independent formulation; it does not claim Theorem 14.4 of the source. Scheme: plain \
    Winternitz (no masks, no tweaks) over a keyed family H k : {0,1}^n → {0,1}^n, polynomial \
    time and length preserving. The key k is uniform, part of the public key, and known to the \
    adversary. The secret words are sampled directly and the public key lists every chain top; \
    the source takes one unkeyed f, expands the secret key with a PRG and hashes the chain tops \
    with a collision-resistant H. The parameters (Params) are functions of n computable in \
    polynomial time in unary: chains of P.d n steps and P.n0 n + P.n1 n digits of \
    winternitzDigitList, with the bounds that winternitzDigits_dominationFree needs (Lemma \
    14.5, entry winternitz-domination-free). Params.const, Params.base and Params.baseShort are \
    instances; baseShort has the checksum length ⌈log_(d+1)(d·n0)⌉ + 1 of the formula of \
    Section 14.3.1 (printed p. 593). The module also derives asymptotic one-time EUF-CMA \
    security from these bounds, without using uniformity of the level. Those steps rest on \
    OneWayFrom, an assumption novel to this library, so they are not listed as results here: \
    oneTimeEUFCMA_of_oneWayFrom, oneTimeEUFCMA_of_levels_oneWayFrom and \
    oneTimeEUFCMA_const_oneWayFrom. Their hypotheses: (a) one step of the chain, stepFn on framed \
    triples (k, c, y), \
    is one-way (OneWayFrom) against the source chainSource H c, which gives a fresh key and the \
    value c steps up a fresh chain; the inverter is given the value one step higher and wins \
    with any preimage under H k. oneTimeEUFCMA_of_levels_oneWayFrom asks this at every level \
    c < d for a constant number of steps d, the keyed counterpart of one-wayness on d iterates \
    (Definition 14.5) with the level fixed in advance; oneTimeEUFCMA_of_oneWayFrom asks it \
    against chainSourceMix, a level from sampleLevel, and allows P.d n to grow polynomially. \
    (b) H is \
    collision resistant on n-bit words (CollisionResistantOn H crValid), a hypothesis on the \
    chain function that the source's theorem does not make; here it covers a forged word whose \
    walk leaves the honest chain. Whether (b) can be removed is open here. \
    Collision resistance of the chain function is also assumed by Theorem 1 of Dods, Smart \
    and Stam (p. 105), which covers Winternitz and asks that the function be one-way, \
    collision resistant and undetectable; undetectability is not assumed here, and \
    one-wayness is asked on chain values in place of uniform inputs. \
    Neither hypothesis is derived from one-wayness of H k on uniform inputs. \
    The supported and polyTime fields of (a) hold for every length-preserving polynomial-time \
    H (stepValid_of_mem_support_chainSourceMix, stepValid_of_mem_support_chainSource, \
    computableInPolyTime_stepFn); only its security field is assumed. \
    Adversaries: uniform strict oracle-PPT forgers with at most one signing query \
    (SignatureScheme.OneTimeEUFCMA); the inverter and the collision finder are certified strict \
    PPT (isPPT_inverter, isPPT_finder). \
    verify_sign is correctness for honest keys and messages of n bits."
