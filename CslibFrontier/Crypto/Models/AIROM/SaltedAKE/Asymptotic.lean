/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` Session-Key Security for Salted NAXOS-Style AKE

This module lifts the concrete `(S, T)`-`AI-ROM` and pure-ROM session-key bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security` to `Negligible` statements via
`Cslib.Crypto.AIROM.negligible_of_airom_poly`, over the polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)` with `slack := n + 1`.

The exact positive sufficient hypotheses are: `T` polynomially bounded;
`S n / (|Salt n| * q n ^ 4)` negligible (only needed when `S n >= 1`); `A n` eventually `T n`-query
bounded; and, for every `d`, eventually every `P_d(n)`-bit-fixing oracle and advice string give the
salted `CDH` experiment on `akeToCDH` success at most `eps d n` with `eps d` negligible. For zero
advice the salt-size hypothesis is dropped entirely.

## Main results

* `Cslib.Crypto.AIROM.SaltedAKE.negligible_airom_saltedAKE`: asymptotic `AI-ROM` security.
* `Cslib.Crypto.AIROM.SaltedAKE.negligible_rom_saltedAKE`: asymptotic pure-ROM (`S = 0`) security.
-/

namespace Cslib.Crypto.AIROM.SaltedAKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section Asymptotic

variable {Salt Pid G : ℕ → Type} {q kLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Pid n)] [∀ n, DecidableEq (Pid n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)]

/-- **Asymptotic `AI-ROM` Salted AKE Session-Key Security.** For polynomially bounded `T`, advice
`S` with `S n / (|Salt n| * q n ^ 4)` negligible, eventually `T n`-query bounded adversaries, and a
`CDH` hypothesis bounding the salted `CDH` experiment on `akeToCDH` by `eps d n` (negligible for
each `d`) against every `P_d(n)`-bit-fixing oracle with
`P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`, the session-key advantage is negligible
for every reveal pattern `rev`. -/
public theorem negligible_airom_saltedAKE
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (rev : AKEReveal) (idA idB : ∀ n, Pid n) (hT : PolynomiallyBounded T)
    (hSN : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 4))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCDH : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedAKEDomain (Salt n) (Pid n) (G n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (evalAgainstOracle O.toPMF (saltedAKEExtractCDHExperiment (q n) (g n)
          rev (idA n) (idB n) (T n) ((A n).online σ))) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) (A n))
        (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) (A n)) := by
  refine negligible_of_airom_poly
    (T_exp := fun n => T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 4)
    (ε := fun d n => (T n : ℝ≥0) * ε d n) (c := 1)
    (by fun_prop) (fun n => Nat.succ_pos (T n)) hSN
    (fun d => (hε d).polynomiallyBounded_mul hT) (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hCDH d] with n hAn hCn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) s)
        (hAn' : An.IsQueryBounded (T n))
        (hH : ∀ (O : BitFixingOracle (SaltedAKEDomain (Salt n) (Pid n) (G n))
            (BitString (kLen n)) ((n + 1) ^ (d + 1) * (s + n + 1) * (T n + 1)))
          (σ : BitString s),
          Game.succProbability (evalAgainstOracle O.toPMF (saltedAKEExtractCDHExperiment (q n)
            (g n) rev (idA n) (idB n) (T n) (An.online σ))) ≤ ε d n) :
        (Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) An)
          (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) An) : ℝ) ≤
          ((1 : ℝ≥0) : ℝ) * (((T n : ℝ≥0) * ε d n : ℝ≥0) : ℝ) := by
      subst hs
      rw [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast]
      refine rom_saltedAKE_le (g n) (hg n) rev (idA n) (idB n) An hAn' ?_
      have hh := NNReal.coe_le_coe.mpr (hH ⟨∅, Nat.zero_le _, fun _ _ => false⟩ fun _ => false)
      simpa only [BitFixingOracle.toPMF_empty_eq_uniformOracle] using hh
    exact hstep hS0 (A n) hAn hCn
  · filter_upwards [hA, hCDH d] with n hAn hCn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using
      airom_saltedAKE_le (g n) (hg n) rev (idA n) (idB n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hCn O σ)

/-- **Asymptotic Pure-ROM (`S = 0`) Salted AKE Session-Key Security.** For polynomially bounded `T`
and zero-advice adversaries that are eventually `T n`-query bounded, if the salted `CDH` experiment
on `akeToCDH` against a uniform random oracle eventually has success at most a negligible `eps n`,
the session-key advantage is negligible; no salt-size hypothesis is required. -/
public theorem negligible_rom_saltedAKE
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (rev : AKEReveal) (idA idB : ∀ n, Pid n) (hT : PolynomiallyBounded T)
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) 0)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCDH : ∀ᶠ n in Filter.atTop,
      Game.succProbability (evalAgainstOracle
        (uniformOracle (SaltedAKEDomain (Salt n) (Pid n) (G n)) (BitString (kLen n)))
        (saltedAKEExtractCDHExperiment (q n) (g n) rev (idA n) (idB n) (T n)
          ((A n).online fun _ => false))) ≤ ε n) :
    Negligible fun n =>
      Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) (A n))
        (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) (A n)) := by
  refine negligible_of_eventually_le (hε.polynomiallyBounded_mul hT) ?_
  filter_upwards [hA, hCDH] with n hAn hCn
  refine NNReal.coe_le_coe.mp ?_
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
    rom_saltedAKE_le (g n) (hg n) rev (idA n) (idB n) (A n) hAn (NNReal.coe_le_coe.mpr hCn)

end Asymptotic

end Cslib.Crypto.AIROM.SaltedAKE
