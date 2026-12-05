/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.ThresholdRSA.Security
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import Mathlib.Data.ZMod.Basic

/-!
# Tests for computational security of Shoup's `2Δ`-scaled threshold RSA

Executable word-level witnesses, negative boundary checks, simulator congruence over `(ZMod 253)ˣ`,
asymptotic reduction instantiation, and an unconditional fixed-key non-vacuity refutation for
`CslibFrontier.Crypto.Computational.ThresholdRSA.Security`:

1. **Concrete safe-prime key witness (`N = 11 * 23 = 253`)**: `p' = 5`, `q' = 11`, `m = 55`,
   `parties = 3`, `threshold = 2`, `e = 7`, `d = 63` satisfy `SafePrimeRSAWitness 3 2 desc253`,
   and word-level `thresholdPartialSignWord`, `thresholdCombineWord`, `thresholdExtractSigWord`,
   and `thresholdVerifyWord` round-trip over `(ZMod 253)ˣ` across `{0, 2}`.
2. **Negative boundaries**: missing `threshold = 0`, over-threshold `threshold = 4 > 3`,
   undersized safe prime `parties = 5 = p'`, non-coprime `e = 3` (failing `Nat.Coprime 3 144` and
   extraction on `(ZMod 253)ˣ`), tampered partial signatures, and padded coalitions
   `padCoalition`.
3. **Word simulator congruence**: `thresholdSimPartialWord` agrees with `thresholdPartialSignWord`
   on `(ZMod 253)ˣ` both by executable evaluation (`decide +kernel`) and matching
   `partialSigShoup`.
4. **Fixed-key non-vacuity & asymptotic security**: `break253Forger` is a strict `ThresholdForger`
   (`IsPPT`) that breaks the fixed-key distribution `fun _ => PMF.pure desc253` in
   `thresholdRSAEufCmaGame` with probability `1` (showing `¬ ThresholdRSASecure` when `w.p'` and
   `w.q'` do not grow with `2 ^ n`), contrasting with `RSAOneWay.thresholdRSA_eufCma`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ThresholdRSASecurity

open Cslib Cslib.Crypto Cslib.Crypto.ThresholdRSA Cslib.Crypto.Protocols.ThresholdRSA
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete safe-prime witness and word-level signing (`N = 253`) -/

private def desc253 : RSADesc where
  p := 11
  q := 23
  e := 7
  d := 63
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

private def pk253 : ThresholdRSAPublicKey :=
  ⟨desc253.publicKey, 3, 2⟩

private def w253 : SafePrimeRSAWitness 3 2 desc253 where
  p' := 5
  q' := 11
  hp' := by decide
  hq' := by decide
  hp_eq := by decide
  hq_eq := by decide
  hparties_lt_p' := by decide
  hparties_lt_q' := by decide
  hthreshold_pos := by decide
  hthreshold_le := by decide
  he_coprime := by decide

-- End-to-end word-level Shoup threshold signing and verification on `(ZMod 253)ˣ`
-- (`f(X) = 63 + 17X`).
example :
    let x : (ZMod 253)ˣ := ⟨2, 127, by decide, by decide⟩
    let xVal : ℕ := (x : ZMod 253).val
    let s0 : ThresholdKeyShare := ⟨0, 63 + 17 * 1⟩
    let s1 : ThresholdKeyShare := ⟨1, 63 + 17 * 2⟩
    let s2 : ThresholdKeyShare := ⟨2, 63 + 17 * 3⟩
    let partials := [
      thresholdPartialSignWord pk253 s0 xVal,
      thresholdPartialSignWord pk253 s1 xVal,
      thresholdPartialSignWord pk253 s2 xVal
    ]
    let sig := thresholdExtractSigWord pk253
      (thresholdCombineWord pk253 ⟨[0, 2]⟩ partials) xVal
    safePrimeM desc253 = 55 ∧
      Nat.Coprime (Nat.factorial 3) 55 ∧
      thresholdVerifyWord pk253 xVal sig = true ∧
      sig.value = ((x ^ 63 : (ZMod 253)ˣ) : ZMod 253).val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [w253] using w253.m_eq
  · simpa [w253] using w253.coprime_factorial_m
  · decide +kernel
  · decide +kernel

/-! ### 2. Negative boundaries and parameter guards -/

example : IsEmpty (SafePrimeRSAWitness 3 0 desc253) :=
  ⟨fun w => Nat.not_lt_zero _ w.hthreshold_pos⟩

example : IsEmpty (SafePrimeRSAWitness 3 4 desc253) :=
  ⟨fun w => by have := w.hthreshold_le; omega⟩

example : IsEmpty (SafePrimeRSAWitness 5 2 desc253) :=
  ⟨fun w => by
    have hp := w.hp_eq
    have hlt := w.hparties_lt_p'
    change 11 = 2 * w.p' + 1 at hp
    omega⟩

-- Tampered share, non-coprime `e = 3` (`3 ∣ 4 * 3!^2 = 144`), and `padCoalition` boundaries.
example :
    let x : (ZMod 253)ˣ := ⟨2, 127, by decide, by decide⟩
    let xVal : ℕ := (x : ZMod 253).val
    let good0 := thresholdPartialSignWord pk253 ⟨0, 80⟩ xVal
    let bad2 : ThresholdPartialSig :=
      ⟨2, (thresholdPartialSignWord pk253 ⟨2, 114⟩ xVal).value + 1⟩
    let sigBad := thresholdExtractSigWord pk253
      (thresholdCombineWord pk253 ⟨[0, 2]⟩ [good0, bad2]) xVal
    let pkBadE : ThresholdRSAPublicKey := ⟨⟨253, 3⟩, 3, 2⟩
    let sigBadE := thresholdExtractSigWord pkBadE (powMod 253 xVal 144) xVal
    thresholdVerifyWord pk253 xVal sigBad = false ∧
      ¬ Nat.Coprime 3 (4 * Nat.factorial 3 ^ 2) ∧
      thresholdVerifyWord pkBadE xVal sigBadE = false ∧
      padCoalition 3 1 [] = [0] ∧
      padCoalition 3 1 [0] = [0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### 3. Word simulator congruence on `(ZMod 253)ˣ` -/

example :
    let u : (ZMod 253)ˣ := ⟨2, 127, by decide, by decide⟩
    let x : (ZMod 253)ˣ := u ^ 7
    let shares : List ThresholdKeyShare := [⟨0, 25⟩]
    let sim := thresholdSimPartialWord pk253 shares (x : ZMod 253).val (u : ZMod 253).val 1
    let real := thresholdPartialSignWord pk253 ⟨1, 42⟩ (x : ZMod 253).val
    sim.index = real.index ∧ sim.value = real.value ∧
      sim.value = ((partialSigShoup 3 x (63 + 17 * 2 : ℤ) : (ZMod 253)ˣ) : ZMod 253).val := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ### 4. Unconditional fixed-key non-vacuity and asymptotic instantiation -/

private def break253Interaction : WordOracleComp Bool (List Bool × ThresholdRSASig) := do
  let digestBits ← List.take 8 <$> ProbOracleComp.query (true, ([] : List Bool))
  return ([], ⟨powMod 253 (Decoder.nat.decode digestBits) 63⟩)

private def break253Forger : ThresholdForger where
  corrupt _ _ := pure ⟨[]⟩
  forge _ _ := break253Interaction

private theorem isPPT_break253Forger : break253Forger.IsPPT := by
  refine ⟨(ComputableInPolyTime.const (⟨[]⟩ : ThresholdCoalition)).isPPTOn, ?_⟩
  apply IsOraclePPTOn.isOraclePPT
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · exact IsOraclePPTOn.query_take true (ComputableInPolyTime.const ([] : List Bool))
      (ComputableInPolyTime.const 8)
  · let E := encProd (encProd encUnary encBits) encBits
    have hdec : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        Decoder.nat.decode p.2) E encNat :=
      Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have hpow := ComputableInPolyTime.binary_powMod hdec (.const 63) (.const 253)
      (fun _ => by decide)
    have hsig : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (⟨powMod 253 (Decoder.nat.decode p.2) 63⟩ : ThresholdRSASig)) E encThresholdRSASig :=
      encThresholdRSASig_mk_polyTime hpow
    exact ((ComputableInPolyTime.const ([] : List Bool)).prod hsig).isOraclePPTOn

private theorem thresholdVerifyWord_desc253 (d : (ZMod 253)ˣ) :
    thresholdVerifyWord pk253 (d : ZMod 253).val ⟨powMod 253 (d : ZMod 253).val 63⟩ = true := by
  unfold thresholdVerifyWord rsaEval
  rw [decide_eq_true_eq]
  refine ⟨by decide, ?_, ?_⟩
  · rw [powMod_of_ne_zero (by decide)]
    exact Nat.mod_lt _ (by decide)
  · change ((d : ZMod 253).val ^ 63 % 253) ^ 7 % 253 = (d : ZMod 253).val % 253
    rw [← Nat.pow_mod, ← pow_mul, mul_comm 63 7]
    exact rsa_pow_mul_modEq desc253 (d : ZMod 253).val

private theorem fixedKey_desc253_eval (n : ℕ) :
    thresholdRSAEufCmaGame (fun _ => PMF.pure desc253) 3 2 break253Forger n = PMF.pure true := by
  have hm0 : safePrimeM desc253 ≠ 0 := by decide
  simp only [thresholdRSAEufCmaGame, break253Forger, break253Interaction,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    List.nodup_nil, List.all_nil, List.length_nil]
  rw [ite_eq_right (by decide), dite_eq_right hm0]
  have h1 : (fun coeffs : Fin (2 - 1) → ZMod (safePrimeM desc253) =>
      PMF.bind
        (ProbOracleComp.runWith
          (fun req st => realThresholdOracle ⟨desc253.publicKey, 3, 2⟩ []
            (shamirPoly desc253.d coeffs) (safePrimeM desc253) req st)
          (do
            let digestBits ← List.take 8 <$> ProbOracleComp.query (true, ([] : List Bool))
            return ([], ⟨powMod 253 (Decoder.nat.decode digestBits) 63⟩)) ([], []))
        fun x => PMF.bind (realHashLookup x.1.1 x.2.1) fun digest =>
          PMF.pure (thresholdVerifyWord ⟨desc253.publicKey, 3, 2⟩
            (digest.1 : ZMod desc253.modulus).val x.1.2 && !x.2.2.contains x.1.1)) =
      fun _ => PMF.pure true := by
    funext coeffs
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      realThresholdOracle, realHashLookup, List.find?_nil,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.pure_bind,
      PMF.bind_bind]
    refine (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod desc253.modulus)ˣ))
      (funext fun d => ?_)).trans (PMF.bind_const _ _)
    have hlen : (encNat (d : ZMod desc253.modulus).val).length ≤ 8 :=
      length_encNat_le_of_lt_two_pow ((ZMod.val_lt _).trans (by decide))
    dsimp only [Function.comp_apply, Prod.map, id]
    rw [List.take_of_length_le hlen, Decoder.nat.decode_enc]
    simp only [PMF.pure_bind, List.find?_cons, beq_self_eq_true,
      List.contains_nil, Bool.not_false, Bool.and_true]
    exact congrArg PMF.pure (thresholdVerifyWord_desc253 d)
  simp only [h1, PMF.bind_const]

-- Fixed-key `desc253` violates `ThresholdRSASecure` despite satisfying `SafePrimeRSAWitness`
-- for all `n`: showing `2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q'` is essential in the reduction.
example : ¬ ThresholdRSASecure (fun _ => PMF.pure desc253) 3 2 := by
  intro hsec
  have hneg := hsec break253Forger isPPT_break253Forger
  have hone : (fun n => Game.succProbability
      (thresholdRSAEufCmaGame (fun _ => PMF.pure desc253) 3 2 break253Forger n)) =
      fun _ => (1 : ℝ≥0) := by
    funext n
    simp [Game.succProbability, fixedKey_desc253_eval]
  rw [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

-- Contrast: when safe-prime witnesses grow as `2 ^ n ≤ w.p', w.q'` and key length is
-- polynomially bounded under `RSAOneWay`, `RSAOneWay.thresholdRSA_eufCma` secures `parties = 3,
-- threshold = 2` against every PPT `ThresholdForger` (including `break253Forger`).
example {gen : RSAGen} (hrsa : RSAOneWay gen)
    (hw : ∀ n, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness 3 2 desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ n, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    Negligible (fun n =>
      Game.succProbability (thresholdRSAEufCmaGame gen 3 2 break253Forger n)) :=
  RSAOneWay.thresholdRSA_eufCma hrsa hw hkey break253Forger isPPT_break253Forger

end CslibFrontierTests.Crypto.ThresholdRSASecurity
