/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RabinFactoring
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Concrete `(t, ε)` security of Rabin squaring and Blum integer factoring

This module lifts the bidirectional polynomial-time reductions
`Cslib.Crypto.rabinToFactor` and `Cslib.Crypto.factorToRabin` of
`CslibFrontier.Crypto.Computational.RabinFactoring` into the resource-indexed concrete security
framework of `CslibFrontier.Crypto.Game.Concrete` (`Game.SuccWithin`), alongside concrete
`ModulusFactoringHard` transfer, fixed-modulus non-vacuity witnesses, and concrete-to-asymptotic
recovery.

Key features:
* **Non-degenerate length bounds:** factoring and Rabin adversaries are parameterized either by
  full encoded-input length schedules (`WithinFactoringTime`, `WithinRabinTime`) or by explicit
  caller-supplied upper bounds `maxLen : ℕ → ℕ` (`WithinFactoringTimeUpTo`, `WithinRabinTimeUpTo`),
  with explicit bit-length bounds `factoringInputLenBound` and `rabinInputLenBound` tied to the
  modulus bit-length `modBits n`.
* **Exact concrete bidirectional bounds:** `succWithin_rabinInversion_of_factoring` transfers
  concrete factoring security `(WithinFactoringTimeUpTo maxLen, ε_fac)` to concrete Rabin
  one-wayness with the exact multiplicative loss `3` from `succProbability_rabinInversionGame_le`,
  while `succWithin_factoring_of_rabinInversion` transfers concrete Rabin one-wayness back to
  concrete factoring security with factor `1` from `succProbability_factoringGame_le`.
* **Concrete polynomial halting schedules:** `exists_withinFactoringTime_rabinToFactor`,
  `exists_withinFactoringTimeUpTo_rabinToFactor`, `exists_withinRabinTime_factorToRabin`, and
  `exists_withinRabinTimeUpTo_factorToRabin` extract monotone polynomially bounded halting step
  schedules from `isPPTOn_rabinToFactor` and `isPPTOn_factorToRabin`.
* **Non-vacuity & asymptotic recovery:** `constBlumFactorizer` demonstrates that no bound `ε < 1`
  holds on a fixed Blum modulus `PMF.pure desc`, while `factoringHard_of_withinFactoringTime`,
  `rabinOneWay_of_withinRabinTime`, `rabinOneWay_of_withinFactoringTime`, and
  `factoringHard_of_withinRabinTime` recover the asymptotic assumptions `FactoringHard` and
  `RabinOneWay`.

## Main definitions

* `Cslib.Crypto.RabinFactoring.encFactoringInput`, `Cslib.Crypto.RabinFactoring.encFactorPair`:
  named encodings for factoring inputs `(1^n, N)` and factor pairs `(a, b)`.
* `Cslib.Crypto.RabinFactoring.WithinFactoringTime`,
  `Cslib.Crypto.RabinFactoring.WithinFactoringTimeUpTo`,
  `Cslib.Crypto.RabinFactoring.WithinRabinTime`,
  `Cslib.Crypto.RabinFactoring.WithinRabinTimeUpTo`: schedule and scalar halting-step predicates.
* `Cslib.Crypto.RabinFactoring.factoringInputLenBound`,
  `Cslib.Crypto.RabinFactoring.rabinInputLenBound`: non-degenerate encoded input bit-length bounds
  from a modulus bit-length bound `modBits n`.
* `Cslib.Crypto.RabinFactoring.constBlumFactorizer`: fixed-modulus non-vacuity factorizer.

## Main results

* `Cslib.Crypto.RabinFactoring.length_encFactoringInput_le`,
  `Cslib.Crypto.RabinFactoring.length_encModulusChallengeInput_le`: encoded input length bounds.
* `Cslib.Crypto.RabinFactoring.exists_withinFactoringTime_rabinToFactor`,
  `Cslib.Crypto.RabinFactoring.exists_withinFactoringTimeUpTo_rabinToFactor`,
  `Cslib.Crypto.RabinFactoring.exists_withinRabinTime_factorToRabin`,
  `Cslib.Crypto.RabinFactoring.exists_withinRabinTimeUpTo_factorToRabin`: monotone polynomial
  halting step schedules for the two reductions.
* `Cslib.Crypto.RabinFactoring.succWithin_rabinInversion_of_factoring`,
  `Cslib.Crypto.RabinFactoring.succWithin_factoring_of_rabinInversion`,
  `Cslib.Crypto.RabinFactoring.succProbability_rabinInversion_le_of_factoringWithinTimeUpTo`,
  `Cslib.Crypto.RabinFactoring.succProbability_factoring_le_of_rabinWithinTimeUpTo`: concrete
  `(t, ε)` bidirectional equivalence between Blum factoring and Rabin inversion.
* `Cslib.Crypto.RabinFactoring.succWithin_factoring_iff_modulusFactoring`: concrete equivalence
  between `factoringGame` and `modulusFactoringGame`.
* `Cslib.Crypto.RabinFactoring.succProbability_factoringGame_constBlumFactorizer`,
  `Cslib.Crypto.RabinFactoring.not_succWithin_factoring_pure_lt_one`: fixed-modulus non-vacuity.
* `Cslib.Crypto.RabinFactoring.factoringHard_of_withinFactoringTime`,
  `Cslib.Crypto.RabinFactoring.rabinOneWay_of_withinRabinTime`,
  `Cslib.Crypto.RabinFactoring.rabinOneWay_of_withinFactoringTime`,
  `Cslib.Crypto.RabinFactoring.factoringHard_of_withinRabinTime`: concrete-to-asymptotic recovery.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2.3 (Definition 9.45) and Sections 15.5.1–15.5.2 (Theorem 15.36, Theorem 15.38).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 and Exercise 16.9(a), p. 709.
-/

public section

namespace Cslib.Crypto.RabinFactoring

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Named encodings and concrete resource predicates -/

/-- Named encoding for a factoring adversary input `(1^n, N)`. -/
abbrev encFactoringInput : (ℕ × ℕ) ↪ List Bool :=
  encProd encUnary encNat

/-- Named encoding for a factoring adversary output pair `(a, b)` in binary. -/
abbrev encFactorPair : (ℕ × ℕ) ↪ List Bool :=
  encProd encNat encNat

/-- Length-schedule halting step predicate on a factoring adversary `F`: one uniform halting
fair-coin machine realizes `F` within `T (encFactoringInput (n, N)).length` steps on every
`(n, N)`. -/
@[expose] def WithinFactoringTime (_n : ℕ) (T : ℕ → ℕ)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  ComputesInTimeOn encFactoringInput encFactorPair
    (fun input => T (encFactoringInput input).length)
    (fun input => F input.1 input.2)

/-- Scalar halting step predicate on a factoring adversary `F` up to encoded input bit length
`maxLen n` (non-degenerate, supplied by the caller). -/
@[expose] def WithinFactoringTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinFactoringTime n T F

/-- Length-schedule halting step predicate on a Rabin inverter `A`: one uniform halting fair-coin
machine realizes `A` within `T (encModulusChallengeInput (n, (N, y))).length` steps on every
`(n, (N, y))`. -/
@[expose] def WithinRabinTime (_n : ℕ) (T : ℕ → ℕ)
    (A : ℕ → ℕ × ℕ → ProbComp ℕ) : Prop :=
  ComputesInTimeOn encModulusChallengeInput encNat
    (fun input => T (encModulusChallengeInput input).length)
    (fun input => A input.1 input.2)

/-- Scalar halting step predicate on a Rabin inverter `A` up to encoded input bit length
`maxLen n` (non-degenerate, supplied by the caller). -/
@[expose] def WithinRabinTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ)
    (A : ℕ → ℕ × ℕ → ProbComp ℕ) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinRabinTime n T A

/-- Explicit non-zero upper bound on `(encFactoringInput (n, N)).length` when `N` has at most
`modBits n` binary digits (`N.size ≤ modBits n`). -/
@[expose] def factoringInputLenBound (modBits : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + modBits n + 1

/-- Explicit non-zero upper bound on `(encModulusChallengeInput (n, (N, y))).length` when `N` and
`y` each have at most `modBits n` binary digits. -/
@[expose] def rabinInputLenBound (modBits : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + 3 * modBits n + 2

/-- Every `(n, N)` with `N.size ≤ modBits n` has encoded factoring-input length at most
`factoringInputLenBound modBits n`. -/
theorem length_encFactoringInput_le (modBits : ℕ → ℕ) {n N : ℕ}
    (hN : N.size ≤ modBits n) :
    (encFactoringInput (n, N)).length ≤ factoringInputLenBound modBits n := by
  unfold factoringInputLenBound
  have hlen : (encNat N).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hN
  simp only [encFactoringInput, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- Every `(n, (N, y))` with `N.size ≤ modBits n` and `y.size ≤ modBits n` (in particular any
residue `y < N` with `N.size ≤ modBits n`) has encoded Rabin-input length at most
`rabinInputLenBound modBits n`. -/
theorem length_encModulusChallengeInput_le (modBits : ℕ → ℕ) {n N y : ℕ}
    (hN : N.size ≤ modBits n) (hy : y.size ≤ modBits n) :
    (encModulusChallengeInput (n, (N, y))).length ≤ rabinInputLenBound modBits n := by
  unfold rabinInputLenBound
  have hlenN : (encNat N).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hN
  have hleny : (encNat y).length ≤ modBits n := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hy
  simp only [encModulusChallengeInput, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-! ### Monotone polynomial halting step schedules -/

private theorem exists_monotone_withinFactoringTime {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn encFactoringInput encFactorPair (fun input => F input.1 input.2)) :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧ ∀ n, WithinFactoringTime n T F := by
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hF
  obtain ⟨c, d, hle⟩ := ht.exists_le
  exact ⟨fun m => c * (m + 1) ^ d,
    fun _ _ hm => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d),
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d),
    fun _ => hcomp.mono hle⟩

private theorem exists_monotone_withinRabinTime {A : ℕ → ℕ × ℕ → ProbComp ℕ}
    (hA : IsPPTOn encModulusChallengeInput encNat (fun input => A input.1 input.2)) :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧ ∀ n, WithinRabinTime n T A := by
  obtain ⟨t, ht, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA
  obtain ⟨c, d, hle⟩ := ht.exists_le
  exact ⟨fun m => c * (m + 1) ^ d,
    fun _ _ hm => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d),
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d),
    fun _ => hcomp.mono hle⟩

/-- Extract a monotone polynomial halting step schedule for `rabinToFactor A` whenever `A` is
uniform strict PPT. -/
theorem exists_withinFactoringTime_rabinToFactor {A : ℕ → ℕ × ℕ → ProbComp ℕ}
    (hA : IsPPTOn encModulusChallengeInput encNat (fun input => A input.1 input.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinFactoringTime n T_red (rabinToFactor A) :=
  exists_monotone_withinFactoringTime (isPPTOn_rabinToFactor hA)

/-- Extract a monotone polynomial scalar `WithinFactoringTimeUpTo maxLen` schedule for
`rabinToFactor A` whenever `A` is uniform strict PPT. -/
theorem exists_withinFactoringTimeUpTo_rabinToFactor (maxLen : ℕ → ℕ)
    {A : ℕ → ℕ × ℕ → ProbComp ℕ}
    (hA : IsPPTOn encModulusChallengeInput encNat (fun input => A input.1 input.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinFactoringTimeUpTo maxLen n (T_red (maxLen n)) (rabinToFactor A) := by
  obtain ⟨T_red, hmono, hpoly, hcomp⟩ := exists_withinFactoringTime_rabinToFactor hA
  exact ⟨T_red, hmono, hpoly, fun n => ⟨T_red, fun _ hm => hmono hm, hcomp n⟩⟩

/-- Extract a monotone polynomial halting step schedule for `factorToRabin F` whenever `F` is
uniform strict PPT. -/
theorem exists_withinRabinTime_factorToRabin {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn encFactoringInput encFactorPair (fun input => F input.1 input.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRabinTime n T_red (factorToRabin F) :=
  exists_monotone_withinRabinTime (isPPTOn_factorToRabin hF)

/-- Extract a monotone polynomial scalar `WithinRabinTimeUpTo maxLen` schedule for `factorToRabin F`
whenever `F` is uniform strict PPT. -/
theorem exists_withinRabinTimeUpTo_factorToRabin (maxLen : ℕ → ℕ)
    {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn encFactoringInput encFactorPair (fun input => F input.1 input.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinRabinTimeUpTo maxLen n (T_red (maxLen n)) (factorToRabin F) := by
  obtain ⟨T_red, hmono, hpoly, hcomp⟩ := exists_withinRabinTime_factorToRabin hF
  exact ⟨T_red, hmono, hpoly, fun n => ⟨T_red, fun _ hm => hmono hm, hcomp n⟩⟩

/-! ### Concrete bidirectional `Game.SuccWithin` equivalence -/

/-- **Concrete Rabin one-wayness from concrete factoring security (`Game.SuccWithin`):** from
scalar `WithinFactoringTimeUpTo maxFacLen` factoring security with error surface `ε_fac` and
explicit reduction clock `redTime`, every Rabin inverter `A` within `WithinRabinTimeUpTo
maxRabinLen` whose reduction `rabinToFactor A` halts within `redTime n t` steps has Rabin
inversion probability at most `3 * ε_fac n (redTime n t)`. -/
theorem succWithin_rabinInversion_of_factoring
    (gen : BlumGen) (maxFacLen maxRabinLen : ℕ → ℕ) {ε_fac : ℕ → ℕ → ℝ≥0}
    (hfac : Game.SuccWithin (factoringGame gen) (WithinFactoringTimeUpTo maxFacLen) ε_fac)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (rabinInversionGame gen)
      (fun n t A => WithinRabinTimeUpTo maxRabinLen n t A ∧
        WithinFactoringTimeUpTo maxFacLen n (redTime n t) (rabinToFactor A))
      (fun n t => 3 * ε_fac n (redTime n t)) := by
  rintro n t A ⟨_, hred⟩
  exact (succProbability_rabinInversionGame_le gen A n).trans
    (mul_le_mul_of_nonneg_left (hfac n (redTime n t) (rabinToFactor A) hred) zero_le)

/-- **Concrete factoring security from concrete Rabin one-wayness (`Game.SuccWithin`):** from
scalar `WithinRabinTimeUpTo maxRabinLen` Rabin security with error surface `ε_rabin` and explicit
reduction clock `redTime`, every factoring adversary `F` within `WithinFactoringTimeUpTo maxFacLen`
whose reduction `factorToRabin F` halts within `redTime n t` steps has factoring probability at
most `ε_rabin n (redTime n t)` (factor `1`). -/
theorem succWithin_factoring_of_rabinInversion
    (gen : BlumGen) (maxRabinLen maxFacLen : ℕ → ℕ) {ε_rabin : ℕ → ℕ → ℝ≥0}
    (hrabin : Game.SuccWithin (rabinInversionGame gen) (WithinRabinTimeUpTo maxRabinLen) ε_rabin)
    (redTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin (factoringGame gen)
      (fun n t F => WithinFactoringTimeUpTo maxFacLen n t F ∧
        WithinRabinTimeUpTo maxRabinLen n (redTime n t) (factorToRabin F))
      (fun n t => ε_rabin n (redTime n t)) := by
  rintro n t F ⟨_, hred⟩
  exact (succProbability_factoringGame_le gen F n).trans
    (hrabin n (redTime n t) (factorToRabin F) hred)

/-- **Scalar `(t, ε)` Rabin inversion bound for any uniform strict PPT inverter:** given concrete
factoring security `Game.SuccWithin (factoringGame gen) (WithinFactoringTimeUpTo maxLen) ε_fac`,
every uniform strict PPT Rabin inverter `A` has an explicit monotone polynomial schedule `T_red`
such that `succProbability (rabinInversionGame gen A n) ≤ 3 * ε_fac n (T_red (maxLen n))`. -/
theorem succProbability_rabinInversion_le_of_factoringWithinTimeUpTo
    (gen : BlumGen) (maxLen : ℕ → ℕ) {ε_fac : ℕ → ℕ → ℝ≥0}
    (hfac : Game.SuccWithin (factoringGame gen) (WithinFactoringTimeUpTo maxLen) ε_fac)
    {A : ℕ → ℕ × ℕ → ProbComp ℕ}
    (hA : IsPPTOn encModulusChallengeInput encNat (fun input => A input.1 input.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, Game.succProbability (rabinInversionGame gen A n) ≤
        3 * ε_fac n (T_red (maxLen n)) := by
  obtain ⟨T_red, hmono, hpoly, hwithin⟩ :=
    exists_withinFactoringTimeUpTo_rabinToFactor maxLen hA
  refine ⟨T_red, hmono, hpoly, fun n => ?_⟩
  exact (succProbability_rabinInversionGame_le gen A n).trans
    (mul_le_mul_of_nonneg_left (hfac n (T_red (maxLen n)) (rabinToFactor A) (hwithin n)) zero_le)

/-- **Scalar `(t, ε)` factoring bound for any uniform strict PPT factorizer:** given concrete Rabin
one-wayness `Game.SuccWithin (rabinInversionGame gen) (WithinRabinTimeUpTo maxLen) ε_rabin`, every
uniform strict PPT factorizer `F` has an explicit monotone polynomial schedule `T_red` such that
`succProbability (factoringGame gen F n) ≤ ε_rabin n (T_red (maxLen n))`. -/
theorem succProbability_factoring_le_of_rabinWithinTimeUpTo
    (gen : BlumGen) (maxLen : ℕ → ℕ) {ε_rabin : ℕ → ℕ → ℝ≥0}
    (hrabin : Game.SuccWithin (rabinInversionGame gen) (WithinRabinTimeUpTo maxLen) ε_rabin)
    {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn encFactoringInput encFactorPair (fun input => F input.1 input.2)) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, Game.succProbability (factoringGame gen F n) ≤
        ε_rabin n (T_red (maxLen n)) := by
  obtain ⟨T_red, hmono, hpoly, hwithin⟩ :=
    exists_withinRabinTimeUpTo_factorToRabin maxLen hF
  refine ⟨T_red, hmono, hpoly, fun n => ?_⟩
  exact (succProbability_factoringGame_le gen F n).trans
    (hrabin n (T_red (maxLen n)) (factorToRabin F) (hwithin n))

/-- Concrete `Game.SuccWithin` equivalence between `factoringGame gen` and `modulusFactoringGame`
on the pushed-forward Blum modulus distribution. -/
theorem succWithin_factoring_iff_modulusFactoring {Res : Type*}
    (gen : BlumGen)
    (Within : ℕ → Res → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop)
    (ε : ℕ → Res → ℝ≥0) :
    Game.SuccWithin (factoringGame gen) Within ε ↔
      Game.SuccWithin (modulusFactoringGame (fun n => (gen n).map BlumDesc.modulus))
        Within ε := by
  simp only [Game.SuccWithin, factoringGame_eq_modulusFactoringGame]

/-! ### Fixed-modulus non-vacuity witness -/

/-- Trivial non-vacuity factorizer for a fixed Blum modulus `desc`: returns `(desc.p, desc.q)`
directly. -/
@[expose] def constBlumFactorizer (desc : BlumDesc) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ _ => pure (desc.p, desc.q)

/-- `constBlumFactorizer desc` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_constBlumFactorizer (desc : BlumDesc) :
    IsPPTOn encFactoringInput encFactorPair
      (fun input => constBlumFactorizer desc input.1 input.2) := by
  unfold constBlumFactorizer
  exact (ComputableInPolyTime.const (desc.p, desc.q)).isPPTOn

/-- On the point-mass generator `fun _ => PMF.pure desc`, `constBlumFactorizer desc` wins
`factoringGame` with exact probability `1`. -/
theorem succProbability_factoringGame_constBlumFactorizer (desc : BlumDesc) (n : ℕ) :
    Game.succProbability
      (factoringGame (fun _ => PMF.pure desc) (constBlumFactorizer desc) n) = 1 := by
  have h1 : 1 < desc.p := desc.hp.one_lt
  have h2 : 1 < desc.q := desc.hq.one_lt
  have hgame : factoringGame (fun _ => PMF.pure desc) (constBlumFactorizer desc) n =
      PMF.pure true := by
    simp [factoringGame, constBlumFactorizer, BlumDesc.modulus, h1, h2]
  rw [hgame]
  simp [Game.succProbability]

/-- **Non-vacuity:** no concrete factoring bound `ε n (T (maxLen n)) < 1` can hold for a fixed
Blum modulus generator `fun _ => PMF.pure desc`. -/
theorem not_succWithin_factoring_pure_lt_one (desc : BlumDesc) (maxLen : ℕ → ℕ)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ n t, ε n t < 1) :
    ¬ Game.SuccWithin (factoringGame (fun _ => PMF.pure desc))
      (WithinFactoringTimeUpTo maxLen) ε := by
  intro hsec
  obtain ⟨T, hmono, _, hcomp⟩ :=
    exists_monotone_withinFactoringTime (isPPTOn_constBlumFactorizer desc)
  have h1 := succProbability_factoringGame_constBlumFactorizer desc 0
  have hle := hsec 0 (T (maxLen 0)) (constBlumFactorizer desc)
    ⟨T, fun _ hm => hmono hm, hcomp 0⟩
  rw [h1] at hle
  exact not_lt_of_ge hle (hε 0 (T (maxLen 0)))

/-! ### Concrete-to-asymptotic recovery -/

/-- Concrete `WithinFactoringTime` security recovers asymptotic `FactoringHard gen`. -/
theorem factoringHard_of_withinFactoringTime {gen : BlumGen}
    {ε_fac : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hfac : Game.SuccWithin (factoringGame gen) WithinFactoringTime ε_fac)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_fac n T)) :
    FactoringHard gen := by
  intro F hF
  obtain ⟨T, hmono, hpoly, hcomp⟩ := exists_monotone_withinFactoringTime hF
  exact negligible_of_le (hneg T hmono hpoly) fun n => hfac n T F (hcomp n)

/-- Concrete scalar `WithinFactoringTimeUpTo maxLen` security along a polynomially bounded length
schedule `maxLen` recovers asymptotic `FactoringHard gen`. -/
theorem factoringHard_of_withinFactoringTimeUpTo {gen : BlumGen}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen)
    {ε_fac : ℕ → ℕ → ℝ≥0}
    (hfac : Game.SuccWithin (factoringGame gen) (WithinFactoringTimeUpTo maxLen) ε_fac)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε_fac n (T n))) :
    FactoringHard gen := by
  intro F hF
  obtain ⟨T, hmono, hpoly, hcomp⟩ := exists_monotone_withinFactoringTime hF
  exact negligible_of_le (hneg (fun n => T (maxLen n)) (hpoly.comp hmax)) fun n =>
    hfac n (T (maxLen n)) F ⟨T, fun _ hm => hmono hm, hcomp n⟩

/-- Concrete `WithinRabinTime` security recovers asymptotic `RabinOneWay gen`. -/
theorem rabinOneWay_of_withinRabinTime {gen : BlumGen}
    {ε_rabin : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrabin : Game.SuccWithin (rabinInversionGame gen) WithinRabinTime ε_rabin)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rabin n T)) :
    RabinOneWay gen := by
  intro A hA
  obtain ⟨T, hmono, hpoly, hcomp⟩ := exists_monotone_withinRabinTime hA
  exact negligible_of_le (hneg T hmono hpoly) fun n => hrabin n T A (hcomp n)

/-- Concrete scalar `WithinRabinTimeUpTo maxLen` security along a polynomially bounded length
schedule `maxLen` recovers asymptotic `RabinOneWay gen`. -/
theorem rabinOneWay_of_withinRabinTimeUpTo {gen : BlumGen}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen)
    {ε_rabin : ℕ → ℕ → ℝ≥0}
    (hrabin : Game.SuccWithin (rabinInversionGame gen) (WithinRabinTimeUpTo maxLen) ε_rabin)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε_rabin n (T n))) :
    RabinOneWay gen := by
  intro A hA
  obtain ⟨T, hmono, hpoly, hcomp⟩ := exists_monotone_withinRabinTime hA
  exact negligible_of_le (hneg (fun n => T (maxLen n)) (hpoly.comp hmax)) fun n =>
    hrabin n (T (maxLen n)) A ⟨T, fun _ hm => hmono hm, hcomp n⟩

/-- Concrete factoring security recovers asymptotic `RabinOneWay gen`. -/
theorem rabinOneWay_of_withinFactoringTime {gen : BlumGen}
    {ε_fac : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hfac : Game.SuccWithin (factoringGame gen) WithinFactoringTime ε_fac)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_fac n T)) :
    RabinOneWay gen :=
  rabinOneWay_of_factoringHard (factoringHard_of_withinFactoringTime hfac hneg)

/-- Concrete Rabin one-wayness recovers asymptotic `FactoringHard gen`. -/
theorem factoringHard_of_withinRabinTime {gen : BlumGen}
    {ε_rabin : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hrabin : Game.SuccWithin (rabinInversionGame gen) WithinRabinTime ε_rabin)
    (hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => ε_rabin n T)) :
    FactoringHard gen :=
  factoringHard_of_rabinOneWay (rabinOneWay_of_withinRabinTime hrabin hneg)

end Cslib.Crypto.RabinFactoring
