/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWayToSignature
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete `(t, ε)` one-time security of Lamport signatures

This module lifts the slot-guessing reduction of
`CslibFrontier.Crypto.Computational.OneWayToSignature` (`succProbability_eufOneTimeGame_lamport_le`)
from one-time forging of Lamport's scheme `lamportScheme f hf` to inverting `f` on a declared domain
into the concrete `Game.SuccWithin` framework of `CslibFrontier.Crypto.Game.Concrete`, without
modifying existing source files or introducing new hardness assumption predicates.

The inverter `lamportInverter f hf adversary` receives the challenge `f x` as its auxiliary input,
so concrete one-wayness is stated against inverters running within `t` steps on every challenge of
length at most `auxLen n` (`Game.WithinTimeUpTo encBits auxLen`); for a meaningful assumption
`auxLen n` should bound the length of `f` on `n`-bit inputs. The reduction guesses the forged slot
among the `2 * n` public-key blocks and loses the dyadic factor `dyadicSize (2 * n)`, at most
`2 * (2 * n + 1)` ([BonehShoup2023], Section 14.1 and Theorem 14.2). Concrete one-wayness whose
error is negligible along polynomial time schedules gives `OneWayOn` and, through
`OneWayOn.oneTimeEUFCMA_lamport`, one-time EUF-CMA security.

Only the basic Lamport scheme is treated: the Winternitz and containment-free encodings of
`CslibFrontier.Crypto.Computational.OneTimeSignature.DominationFree` and
`CslibFrontier.Crypto.Computational.OneTimeSignature.ContainmentFree` have no signature scheme or
security experiment in the library to lift.

## Main results

* `Cslib.Crypto.succProbability_eufOneTimeGame_lamport_le_of_withinTimeUpTo`,
  `Cslib.Crypto.succProbability_eufOneTimeGame_lamport_le_linear_of_withinTimeUpTo`:
  per-forger concrete bounds `dyadicSize (2 * n) * ε n t` and `2 * (2 * n + 1) * ε n t` from the
  time `t` of `lamportInverter`.
* `Cslib.Crypto.succWithin_eufOneTimeGame_lamport`: the concrete `Game.SuccWithin` form against
  one-time forgers running within `t` oracle steps on public keys of length at most `pkLen n`, with
  the reduction schedule `redTime` explicit.
* `Cslib.Crypto.oneWayOn_of_succWithinTimeUpTo`: concrete one-wayness with negligible error gives
  `OneWayOn`.
* `Cslib.Crypto.oneTimeEUFCMA_lamport_of_succWithinTimeUpTo`: asymptotic recovery of one-time
  EUF-CMA security of `lamportScheme f hf` from concrete one-wayness.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 8.11.1
  (Definition 8.6), Section 14.1 and Theorem 14.2.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- **Concrete slot-guessing bound for Lamport signatures.** If `f` is concretely
`(Game.WithinTimeUpTo encBits auxLen, ε)`-one-way on a domain `valid` containing every `n`-bit word
and the induced inverter `lamportInverter f hf adversary` runs within `t` steps on challenges of
length at most `auxLen n`, then `adversary` forges against `lamportScheme f hf` at `n` with
probability at most `dyadicSize (2 * n) * ε n t`. -/
theorem succProbability_eufOneTimeGame_lamport_le_of_withinTimeUpTo
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} {auxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (adversary : Forger) {n t : ℕ}
    (ht : Game.WithinTimeUpTo encBits auxLen n t (lamportInverter f hf adversary)) :
    Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame adversary n)) ≤
      (dyadicSize (2 * n) : ℝ≥0) * ε n t :=
  (succProbability_eufOneTimeGame_lamport_le hf (hvalid n) adversary).trans
    (mul_le_mul_of_nonneg_left (hOW n t _ ht) zero_le)

/-- **Linear concrete loss for Lamport signatures.** The dyadic slot-guessing loss of
`succProbability_eufOneTimeGame_lamport_le_of_withinTimeUpTo` is at most `2 * (2 * n + 1)`. -/
theorem succProbability_eufOneTimeGame_lamport_le_linear_of_withinTimeUpTo
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} {auxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (adversary : Forger) {n t : ℕ}
    (ht : Game.WithinTimeUpTo encBits auxLen n t (lamportInverter f hf adversary)) :
    Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame adversary n)) ≤
      (2 * (2 * n + 1) : ℕ) * ε n t :=
  (succProbability_eufOneTimeGame_lamport_le_of_withinTimeUpTo hf hOW hvalid adversary ht).trans
    (mul_le_mul_of_nonneg_right (mod_cast dyadicSize_le (2 * n)) zero_le)

/-- **Concrete `(t, ε)` one-time security of Lamport signatures.** Against one-time forgers running
within `t` oracle steps on public keys of length at most `pkLen n` whose induced inverter runs
within `redTime n t` steps on challenges of length at most `auxLen n`, the forging probability is
at most `dyadicSize (2 * n) * ε n (redTime n t)`. -/
theorem succWithin_eufOneTimeGame_lamport
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} {auxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (pkLen : ℕ → ℕ) (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A n))
      (fun n t A => Game.WithinOracleTimeUpTo (encProd encBits encBits) pkLen n t A ∧
        Game.WithinTimeUpTo encBits auxLen n (redTime n t) (lamportInverter f hf A))
      (fun n t => (dyadicSize (2 * n) : ℝ≥0) * ε n (redTime n t)) :=
  fun _ _ adversary ⟨_, hred⟩ =>
    succProbability_eufOneTimeGame_lamport_le_of_withinTimeUpTo hf hOW hvalid adversary hred

/-- **Concrete-to-asymptotic one-wayness.** A polynomial-time function that is concretely one-way
on `valid` against inverters running within `t` steps on challenges of length at most `auxLen n`,
for a polynomially bounded `auxLen` and an error negligible along every polynomial time schedule,
is `OneWayOn f valid`. -/
theorem oneWayOn_of_succWithinTimeUpTo {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {valid : ℕ → List Bool → Bool}
    {auxLen : ℕ → ℕ} (haux : PolynomiallyBounded auxLen) {ε : ℕ → ℕ → ℝ≥0}
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    OneWayOn f valid :=
  ⟨hf, Game.Indistinguishable.of_timeBounded_upTo auxLen haux ε
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr hOW) hneg⟩

/-- **Asymptotic one-time security of Lamport signatures from concrete one-wayness.** Concrete
one-wayness of `f` on a domain containing every `n`-bit word, with a polynomially bounded challenge
length and an error negligible along every polynomial time schedule, makes `lamportScheme f hf`
one-time EUF-CMA secure. -/
theorem oneTimeEUFCMA_lamport_of_succWithinTimeUpTo {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {valid : ℕ → List Bool → Bool}
    {auxLen : ℕ → ℕ} (haux : PolynomiallyBounded auxLen) {ε : ℕ → ℕ → ℝ≥0}
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n)))
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true) :
    (lamportScheme f hf).OneTimeEUFCMA :=
  (oneWayOn_of_succWithinTimeUpTo hf haux hOW hneg).oneTimeEUFCMA_lamport hvalid

end Cslib.Crypto
