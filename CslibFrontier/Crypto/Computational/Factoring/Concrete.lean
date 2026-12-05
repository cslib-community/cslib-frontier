/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.Factoring.LinearRelation
public import CslibFrontier.Crypto.Computational.Factoring.PollardRho
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.ModEq

/-!
# Concrete Factoring Bounds and Quantitative Weak-Modulus / Pollard-Rho Attacks

Resource-indexed `Game.SuccWithin` security bounds, explicit halting-time predicates
(`WithinModulusTime`, `WithinFactorTime`), concrete `Totient` ↔ `ModulusFactoring` reductions,
concrete-to-asymptotic `ModulusFactoringHard` bridges, and quantitative weak-modulus and
Pollard-rho factoring attacks building on `CslibFrontier.Crypto.Computational.Factoring`,
`CslibFrontier.Crypto.Computational.Factoring.WeakModuli`,
`CslibFrontier.Crypto.Computational.Factoring.LinearRelation`,
`CslibFrontier.Crypto.Computational.Factoring.PollardRho`, and
`CslibFrontier.Crypto.Computational.RSAAttacks`.

## Main definitions

* `Cslib.Crypto.WithinModulusTime`, `Cslib.Crypto.WithinFactorTime`: uniform halting step-budget
  predicates (`ComputesInTimeOn`) over unary security parameter `n` and binary modulus `N` up to
  bit-length bound `modBits n`.
* `Cslib.Crypto.sharedPrimeModuliGame`, `Cslib.Crypto.sharedPrimeGcdAdversary`,
  `Cslib.Crypto.knownCompanionGcdAdversary`: two-modulus and known-companion GCD attacks for
  shared-prime moduli.
* `Cslib.Crypto.fermatFactorAdversary`, `Cslib.Crypto.fermatFactorLinearAdversary`: deterministic
  polynomial-time factoring adversaries invoking `fermatFactor` and `fermatFactorLinear`.
* `Cslib.Crypto.rhoFactorAdversary`: `B n`-step Pollard's rho adversary running `rhoFactorLoop`.

## Main results

* `Cslib.Crypto.modulusFactoringHard_of_succWithin_withinFactorTime`: derives asymptotic
  `ModulusFactoringHard` from concrete `(WithinFactorTime modBits, ε)` `Game.SuccWithin` security
  along any polynomially bounded `modBits` schedule.
* `Cslib.Crypto.modulusFactoringGame_succWithin_of_totientGame`,
  `Cslib.Crypto.totientGame_succWithin_of_modulusFactoringGame`: concrete `Game.SuccWithin`
  reductions between `totientGame` and `modulusFactoringGame` via `factorToTotient` and
  `totientToFactor`.
* `Cslib.Crypto.succProbability_modulusFactoringGame_pure_ge_toOuterMeasure`,
  `Cslib.Crypto.succProbability_sharedPrimeModuliGame_gcd_eq_one`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_knownCompanionGcd_eq_one`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_fermatFactor_eq_one`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_fermatFactorLinear_eq_one`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_rho_eq_one_of_floyd`: exact partial-mass
  lower bounds and `= 1` attacks refuting `< 1` `Game.SuccWithin` bounds under any admitting
  `Within` (and specializing to `WithinFactorTime` and `¬ ModulusFactoringHard` for the
  polynomial-time GCD and Fermat attacks).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 9.2.3
  (Definition 9.45), Theorem 9.49, and Section 10.1.2 (Algorithm 10.2, pp. 368–369).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections
  16.4.2 and 16.4.2.1 (pp. 698–699), and Exercise 16.14 (p. 710).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Explicit halting-time predicates and concrete-to-asymptotic bridges -/

section ConcreteFactoring

/-- Uniform halting-time resource predicate on modulus-taking algorithms: at parameter `n` and
step budget `t`, one finite-control fair-coin machine realizes `A` in `ComputesInTimeOn` within `t`
steps for all moduli `N` whose binary encoding `(encNat N).length` is at most `modBits n`. -/
@[expose] def WithinModulusTime {β : Type} (output : β ↪ List Bool) (modBits : ℕ → ℕ)
    (n t : ℕ) (A : ℕ → ℕ → ProbComp β) : Prop :=
  ∃ T : ℕ × ℕ → ℕ, (∀ N, (encNat N).length ≤ modBits n → T (n, N) ≤ t) ∧
    ComputesInTimeOn (encProd encUnary encNat) output T fun input => A input.1 input.2

/-- Uniform halting-time resource predicate for `modulusFactoringGame` adversaries. -/
abbrev WithinFactorTime (modBits : ℕ → ℕ) : ℕ → ℕ → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop :=
  WithinModulusTime (encProd encNat encNat) modBits

/-- Monotonicity of `WithinModulusTime` in the step budget `t`. -/
theorem withinModulusTime_mono {β : Type} {output : β ↪ List Bool} {modBits : ℕ → ℕ}
    {n t₁ t₂ : ℕ} {A : ℕ → ℕ → ProbComp β} (hle : t₁ ≤ t₂)
    (h : WithinModulusTime output modBits n t₁ A) :
    WithinModulusTime output modBits n t₂ A := by
  obtain ⟨T, hT, hcomp⟩ := h
  exact ⟨T, fun N hN => (hT N hN).trans hle, hcomp⟩

/-- Any uniform strict `IsPPTOn` modulus-taking algorithm satisfies `WithinModulusTime` along an
explicit polynomially bounded step schedule `B` whenever `modBits` is polynomially bounded. -/
theorem isPPTOn_exists_withinModulusTime {β : Type} {output : β ↪ List Bool}
    {modBits : ℕ → ℕ} (hbits : PolynomiallyBounded modBits) {A : ℕ → ℕ → ProbComp β}
    (hA : IsPPTOn (encProd encUnary encNat) output fun input => A input.1 input.2) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧ ∀ n, WithinModulusTime output modBits n (B n) A := by
  obtain ⟨T, hT, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA
  obtain ⟨c, d, hle⟩ := hT.exists_le
  let B : ℕ → ℕ := fun n => c * (2 * (n + modBits n + 2)) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul
      (((PolynomiallyBounded.const 2).mul
        ((PolynomiallyBounded.id.add hbits).add (.const 2))).pow d)
  refine ⟨B, hB, fun n => ⟨T, fun N hN => (hle (n, N)).trans ?_, hcomp⟩⟩
  have hsize : (encProd encUnary encNat (n, N)).length + 1 ≤ 2 * (n + modBits n + 2) := by
    enc_len
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize d)

/-- Concrete-to-asymptotic factoring bridge: concrete `(WithinFactorTime modBits, ε)`
`Game.SuccWithin` security implies `ModulusFactoringHard modGen` whenever `modBits` is polynomially
bounded and `ε n (T n)` is negligible along every polynomially bounded step schedule `T`. -/
theorem modulusFactoringHard_of_succWithin_withinFactorTime {modGen : ℕ → PMF ℕ}
    {modBits : ℕ → ℕ} (hbits : PolynomiallyBounded modBits) {ε : ℕ → ℕ → ℝ≥0}
    (hsucc : Game.SuccWithin (modulusFactoringGame modGen) (WithinFactorTime modBits) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n (T n)) :
    ModulusFactoringHard modGen := by
  intro A hA
  obtain ⟨B, hB, hwithin⟩ := isPPTOn_exists_withinModulusTime hbits hA
  exact negligible_of_le (hneg B hB) fun n => hsucc n (B n) A (hwithin n)

/-- Pointwise equal modulus distributions share concrete `Game.SuccWithin` factoring bounds under
any resource predicate `Within`. -/
theorem modulusFactoringGame_congr_succWithin {Resource : Type*}
    {modGen₁ modGen₂ : ℕ → PMF ℕ}
    (Within : ℕ → Resource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (h : Game.SuccWithin (modulusFactoringGame modGen₁) Within ε)
    (heq : ∀ n, modGen₁ n = modGen₂ n) :
    Game.SuccWithin (modulusFactoringGame modGen₂) Within ε := by
  intro n r A hw
  have hgame : modulusFactoringGame modGen₁ A n = modulusFactoringGame modGen₂ A n := by
    simp [modulusFactoringGame, heq n]
  simpa [hgame] using h n r A hw

/-- Concrete reduction from `modulusFactoringGame` on RSA moduli to `totientGame`: any
`Game.SuccWithin` bound on `totientGame gen` under `TWithin` transfers along `factorToTotient` to
`modulusFactoringGame (fun k => (gen k).map RSADesc.modulus)` under `FWithin`. -/
theorem modulusFactoringGame_succWithin_of_totientGame {FResource TResource : Type*}
    (gen : RSAGen)
    {FWithin : ℕ → FResource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {TWithin : ℕ → TResource → (ℕ → ℕ → ProbComp ℕ) → Prop}
    {ε : ℕ → TResource → ℝ≥0}
    (hsource : Game.SuccWithin (totientGame gen) TWithin ε)
    (mapRes : ℕ → FResource → TResource)
    (hsub : ∀ n r F, FWithin n r F → TWithin n (mapRes n r) (factorToTotient F)) :
    Game.SuccWithin (modulusFactoringGame (fun k => (gen k).map RSADesc.modulus)) FWithin
      fun n r => ε n (mapRes n r) := by
  have hred := hsource.of_reduction factorToTotient mapRes (fun _ _ => 1) (fun _ _ => 0) hsub
    fun n _ F _ => by rw [one_mul, add_zero, totientGame_factorToTotient]
  exact hred.mono fun _ _ => by simp

/-- Concrete reduction from `totientGame` to `modulusFactoringGame` on RSA moduli: any
`Game.SuccWithin` bound on `modulusFactoringGame (fun k => (gen k).map RSADesc.modulus)` under
`FWithin` transfers along `totientToFactor` to `totientGame gen` under `TWithin`. -/
theorem totientGame_succWithin_of_modulusFactoringGame {TResource FResource : Type*}
    (gen : RSAGen)
    {TWithin : ℕ → TResource → (ℕ → ℕ → ProbComp ℕ) → Prop}
    {FWithin : ℕ → FResource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → FResource → ℝ≥0}
    (hsource :
      Game.SuccWithin (modulusFactoringGame (fun k => (gen k).map RSADesc.modulus)) FWithin ε)
    (mapRes : ℕ → TResource → FResource)
    (hsub : ∀ n r T, TWithin n r T → FWithin n (mapRes n r) (totientToFactor T)) :
    Game.SuccWithin (totientGame gen) TWithin fun n r => ε n (mapRes n r) := by
  refine (hsource.of_reduction totientToFactor mapRes (fun _ _ => 1) (fun _ _ => 0) hsub
    fun n _ T _ => by
      rw [one_mul, add_zero]
      exact succProbability_totientGame_le gen T n).mono fun _ _ => by simp

end ConcreteFactoring

/-! ### Generic pure-solver lower bounds in `modulusFactoringGame` -/

section PureAttackHelpers

/-- Any pure deterministic factoring solver `solver` whose outputs on `S` give valid nontrivial
factorizations `(a, b)` of `N` succeeds in `modulusFactoringGame` with probability at least the
`modGen n`-mass of `S`. -/
theorem succProbability_modulusFactoringGame_pure_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (solver : ℕ → ℕ → ℕ × ℕ) (n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S,
      1 < (solver n N).1 ∧ 1 < (solver n N).2 ∧ (solver n N).1 * (solver n N).2 = N) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen (fun k N => pure (solver k N)) n) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_apply]
  unfold modulusFactoringGame
  refine tsum_le_tsum fun N => ?_
  by_cases hNS : N ∈ S
  · simp [hNS, hS N hNS]
  · simp [hNS]

/-- If every `N ∈ (modGen n).support` is factored nontrivially by `solver n N`, then
`fun k N => pure (solver k N)` wins `modulusFactoringGame modGen` at parameter `n` with exact
probability `1`. -/
theorem succProbability_modulusFactoringGame_pure_eq_one
    (modGen : ℕ → PMF ℕ) (solver : ℕ → ℕ → ℕ × ℕ) (n : ℕ)
    (hS : ∀ N ∈ (modGen n).support,
      1 < (solver n N).1 ∧ 1 < (solver n N).2 ∧ (solver n N).1 * (solver n N).2 = N) :
    Game.succProbability (modulusFactoringGame modGen (fun k N => pure (solver k N)) n) = 1 := by
  refine le_antisymm (Game.succProbability_le_one _) ?_
  have hge := succProbability_modulusFactoringGame_pure_ge_toOuterMeasure
    modGen solver n (modGen n).support hS
  have hsupp : (modGen n).toOuterMeasure (modGen n).support = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr le_rfl
  simpa [hsupp] using hge

/-- Refute any `< δ` `Game.SuccWithin` bound when a pure deterministic solver `solver` factors at
least `(modGen n).toOuterMeasure S` mass nontrivially and `Within n r` admits `solver`. -/
private theorem not_modulusFactoring_succWithin_of_pure_ge {Resource : Type*}
    {modGen : ℕ → PMF ℕ} {Within : ℕ → Resource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (solver : ℕ → ℕ → ℕ × ℕ) (n : ℕ) (r : Resource) (S : Set ℕ)
    (hS : ∀ N ∈ S,
      1 < (solver n N).1 ∧ 1 < (solver n N).2 ∧ (solver n N).1 * (solver n N).2 = N)
    (hw : Within n r fun k N => pure (solver k N))
    (hε : ε n r < ((modGen n).toOuterMeasure S).toNNReal) :
    ¬ Game.SuccWithin (modulusFactoringGame modGen) Within ε := by
  intro hsucc
  have hbound := (succProbability_modulusFactoringGame_pure_ge_toOuterMeasure
    modGen solver n S hS).trans (hsucc n r (fun k N => pure (solver k N)) hw)
  exact absurd (hbound.trans_lt hε) (lt_irrefl _)

end PureAttackHelpers

/-! ### Weak moduli: shared primes and close primes -/

section WeakModuliAttacks

/-- Pairwise shared-prime factoring game: sample `(N₁, N₂) ← pairGen n`, run `A n (N₁, N₂)`,
and accept when `A` returns a nontrivial factor dividing both `N₁` and `N₂`. -/
noncomputable def sharedPrimeModuliGame (pairGen : ℕ → PMF (ℕ × ℕ))
    (A : ℕ → ℕ × ℕ → ProbComp ℕ) (n : ℕ) : Game := do
  let pair ← pairGen n
  let d ← ProbComp.eval (A n pair)
  return decide (IsNontrivialFactor pair.1 d ∧ IsNontrivialFactor pair.2 d)

/-- Polynomial-time GCD adversary taking a pair of moduli `(N₁, N₂)` and returning `Nat.gcd N₁ N₂`.
-/
@[expose] def sharedPrimeGcdAdversary : ℕ → ℕ × ℕ → ProbComp ℕ :=
  fun _ pair => pure (Nat.gcd pair.1 pair.2)

/-- `sharedPrimeGcdAdversary` is uniform strict `IsPPTOn`. -/
theorem isPPTOn_sharedPrimeGcdAdversary :
    IsPPTOn (encProd encUnary (encProd encNat encNat)) encNat
      fun input => sharedPrimeGcdAdversary input.1 input.2 :=
  (ComputableInPolyTime.binary_gcd.comp (by fun_prop)).isPPTOn

/-- Whenever `(N₁, N₂) ∈ S` share a factor `p > 1` with distinct primes `q₁ ≠ q₂`,
`sharedPrimeGcdAdversary` wins `sharedPrimeModuliGame pairGen` with probability at least the
`pairGen n`-mass of `S`. -/
theorem succProbability_sharedPrimeModuliGame_gcd_ge_toOuterMeasure
    (pairGen : ℕ → PMF (ℕ × ℕ)) (n : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ pair ∈ S, ∃ p q₁ q₂ : ℕ,
      1 < p ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ pair.1 = p * q₁ ∧ pair.2 = p * q₂) :
    ((pairGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (sharedPrimeModuliGame pairGen sharedPrimeGcdAdversary n) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_apply]
  unfold sharedPrimeModuliGame sharedPrimeGcdAdversary
  refine tsum_le_tsum fun pair => ?_
  by_cases hpair : pair ∈ S
  · obtain ⟨p, q₁, q₂, hp, hq₁, hq₂, hne, h1, h2⟩ := hS pair hpair
    have hgcd : Nat.gcd pair.1 pair.2 = p := h1 ▸ h2 ▸ gcd_mul_mul_of_prime_ne hq₁ hq₂ hne
    have hdiv1 : IsNontrivialFactor pair.1 p :=
      ⟨h1 ▸ dvd_mul_right p q₁, hp, h1 ▸ lt_mul_of_one_lt_right (by omega) hq₁.one_lt⟩
    have hdiv2 : IsNontrivialFactor pair.2 p :=
      ⟨h2 ▸ dvd_mul_right p q₂, hp, h2 ▸ lt_mul_of_one_lt_right (by omega) hq₂.one_lt⟩
    simp [hpair, hgcd, hdiv1, hdiv2]
  · simp [hpair]

/-- If every pair `(N₁, N₂) ∈ (pairGen n).support` shares a factor `p > 1` with distinct primes
`q₁ ≠ q₂`, then `sharedPrimeGcdAdversary` wins `sharedPrimeModuliGame pairGen` with probability
`1`. -/
theorem succProbability_sharedPrimeModuliGame_gcd_eq_one
    (pairGen : ℕ → PMF (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ pair ∈ (pairGen n).support, ∃ p q₁ q₂ : ℕ,
      1 < p ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ pair.1 = p * q₁ ∧ pair.2 = p * q₂) :
    Game.succProbability (sharedPrimeModuliGame pairGen sharedPrimeGcdAdversary n) = 1 := by
  refine le_antisymm (Game.succProbability_le_one _) ?_
  have hge := succProbability_sharedPrimeModuliGame_gcd_ge_toOuterMeasure
    pairGen n (pairGen n).support hS
  have hsupp : (pairGen n).toOuterMeasure (pairGen n).support = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr le_rfl
  simpa [hsupp] using hge

/-- Any `Game.SuccWithin (sharedPrimeModuliGame pairGen) Within ε` bound admitting
`sharedPrimeGcdAdversary` cannot satisfy `ε n r < 1` when all supported modulus pairs share a
prime factor. -/
theorem not_sharedPrimeModuli_succWithin_lt {Resource : Type*}
    {pairGen : ℕ → PMF (ℕ × ℕ)}
    {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp ℕ) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hS : ∀ pair ∈ (pairGen n).support, ∃ p q₁ q₂ : ℕ,
      1 < p ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ pair.1 = p * q₁ ∧ pair.2 = p * q₂)
    (hw : Within n r sharedPrimeGcdAdversary) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (sharedPrimeModuliGame pairGen) Within ε := by
  intro hsucc
  have hadv := hsucc n r sharedPrimeGcdAdversary hw
  rw [succProbability_sharedPrimeModuliGame_gcd_eq_one pairGen n hS] at hadv
  exact absurd (hadv.trans_lt hε) (lt_irrefl 1)

/-- Known-companion GCD factoring adversary against `modulusFactoringGame`: given a second
published modulus `M₀ n`, return `(Nat.gcd N (M₀ n), N / Nat.gcd N (M₀ n))`. -/
@[expose] def knownCompanionGcdAdversary (M₀ : ℕ → ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun n N =>
    let d := Nat.gcd N (M₀ n)
    pure (d, N / d)

/-- Whenever the companion modulus family `M₀ : ℕ → ℕ` is computable in polynomial time,
`knownCompanionGcdAdversary M₀` is uniform strict `IsPPTOn`. -/
theorem isPPTOn_knownCompanionGcdAdversary {M₀ : ℕ → ℕ}
    (hM : ComputableInPolyTime M₀ encUnary encNat) :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      fun input => knownCompanionGcdAdversary M₀ input.1 input.2 := by
  unfold knownCompanionGcdAdversary
  have hgcd : ComputableInPolyTime (fun input : ℕ × ℕ => Nat.gcd input.2 (M₀ input.1))
      (encProd encUnary encNat) encNat :=
    ComputableInPolyTime.binary_gcd' (by fun_prop) (hM.comp (by fun_prop))
  have hdiv : ComputableInPolyTime
      (fun input : ℕ × ℕ => input.2 / Nat.gcd input.2 (M₀ input.1))
      (encProd encUnary encNat) encNat :=
    ComputableInPolyTime.binary_div' (by fun_prop) hgcd
  exact (hgcd.prod hdiv).isPPTOn

/-- Under a polynomially bounded `modBits` schedule, `knownCompanionGcdAdversary M₀` satisfies
`WithinFactorTime modBits` along a polynomially bounded step schedule whenever `M₀` is
`ComputableInPolyTime`. -/
theorem exists_withinFactorTime_knownCompanionGcdAdversary {M₀ : ℕ → ℕ}
    (hM : ComputableInPolyTime M₀ encUnary encNat) {modBits : ℕ → ℕ}
    (hbits : PolynomiallyBounded modBits) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, WithinFactorTime modBits n (B n) (knownCompanionGcdAdversary M₀) :=
  isPPTOn_exists_withinModulusTime hbits (isPPTOn_knownCompanionGcdAdversary hM)

private theorem knownCompanionGcd_ok {N M p q₁ q₂ : ℕ} (hp : 1 < p) (hq₁ : 1 < q₁)
    (hpr₁ : q₁.Prime) (hpr₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hN : N = p * q₁) (hM : M = p * q₂) :
    let d := Nat.gcd N M
    1 < d ∧ 1 < N / d ∧ d * (N / d) = N := by
  have hgcd : Nat.gcd N M = p := hN ▸ hM ▸ gcd_mul_mul_of_prime_ne hpr₁ hpr₂ hne
  have hdiv : N / Nat.gcd N M = q₁ := by
    rw [hgcd, hN, Nat.mul_div_cancel_left q₁ (by omega)]
  exact ⟨by simpa [hgcd] using hp, by simpa [hdiv] using hq₁, by rw [hdiv, hgcd, hN]⟩

/-- When moduli in `S` share a prime factor `p > 1` with `M₀ n`, `knownCompanionGcdAdversary M₀`
factors them in `modulusFactoringGame` with probability at least `(modGen n).toOuterMeasure S`. -/
theorem succProbability_modulusFactoringGame_knownCompanionGcd_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S, ∃ p q₁ q₂ : ℕ,
      1 < p ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ N = p * q₁ ∧ M₀ n = p * q₂) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen (knownCompanionGcdAdversary M₀) n) :=
  succProbability_modulusFactoringGame_pure_ge_toOuterMeasure modGen
    (fun k N => (Nat.gcd N (M₀ k), N / Nat.gcd N (M₀ k))) n S fun N hN => by
      obtain ⟨p, q₁, q₂, hp, hpr₁, hpr₂, hne, hN', hM'⟩ := hS N hN
      exact knownCompanionGcd_ok hp hpr₁.one_lt hpr₁ hpr₂ hne hN' hM'

/-- If every `N ∈ (modGen n).support` shares a factor `p > 1` with `M₀ n`, then
`knownCompanionGcdAdversary M₀` wins `modulusFactoringGame modGen` with probability `1`. -/
theorem succProbability_modulusFactoringGame_knownCompanionGcd_eq_one
    (modGen : ℕ → PMF ℕ) (M₀ : ℕ → ℕ) (n : ℕ)
    (hS : ∀ N ∈ (modGen n).support, ∃ p q₁ q₂ : ℕ,
      1 < p ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ N = p * q₁ ∧ M₀ n = p * q₂) :
    Game.succProbability (modulusFactoringGame modGen (knownCompanionGcdAdversary M₀) n) = 1 :=
  succProbability_modulusFactoringGame_pure_eq_one modGen
    (fun k N => (Nat.gcd N (M₀ k), N / Nat.gcd N (M₀ k))) n fun N hN => by
      obtain ⟨p, q₁, q₂, hp, hpr₁, hpr₂, hne, hN', hM'⟩ := hS N hN
      exact knownCompanionGcd_ok hp hpr₁.one_lt hpr₁ hpr₂ hne hN' hM'

/-- Refutes `< δ` `Game.SuccWithin (modulusFactoringGame modGen)` bounds under any `Within`
admitting `knownCompanionGcdAdversary M₀` when moduli in `S` share a factor with `M₀ n`. -/
theorem not_modulusFactoring_succWithin_of_sharedPrime {Resource : Type*}
    {modGen : ℕ → PMF ℕ} {Within : ℕ → Resource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (M₀ : ℕ → ℕ) (n : ℕ) (r : Resource) (S : Set ℕ)
    (hS : ∀ N ∈ S, ∃ p q₁ q₂ : ℕ,
      1 < p ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ N = p * q₁ ∧ M₀ n = p * q₂)
    (hw : Within n r (knownCompanionGcdAdversary M₀))
    (hε : ε n r < ((modGen n).toOuterMeasure S).toNNReal) :
    ¬ Game.SuccWithin (modulusFactoringGame modGen) Within ε :=
  not_modulusFactoring_succWithin_of_pure_ge (fun k N => (Nat.gcd N (M₀ k), N / Nat.gcd N (M₀ k)))
    n r S
    (fun N hN => by
      obtain ⟨p, q₁, q₂, hp, hpr₁, hpr₂, hne, hN', hM'⟩ := hS N hN
      exact knownCompanionGcd_ok hp hpr₁.one_lt hpr₁ hpr₂ hne hN' hM')
    hw hε

/-- Polynomial-time shared-prime refutation of asymptotic `ModulusFactoringHard modGen`. -/
theorem not_modulusFactoringHard_of_sharedPrime {modGen : ℕ → PMF ℕ} {M₀ : ℕ → ℕ}
    (hM : ComputableInPolyTime M₀ encUnary encNat)
    (hS : ∀ n, ∀ N ∈ (modGen n).support, ∃ p q₁ q₂ : ℕ,
      1 < p ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ N = p * q₁ ∧ M₀ n = p * q₂) :
    ¬ ModulusFactoringHard modGen := by
  intro h
  have hneg := h (knownCompanionGcdAdversary M₀) (isPPTOn_knownCompanionGcdAdversary hM)
  have hprob : ∀ n, Game.succProbability
      (modulusFactoringGame modGen (knownCompanionGcdAdversary M₀) n) = 1 :=
    fun n => succProbability_modulusFactoringGame_knownCompanionGcd_eq_one modGen M₀ n (hS n)
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (hneg.congr hprob)

/-- Pure polynomial-time close-prime factoring adversary applying `fermatFactor` to `N`. -/
@[expose] def fermatFactorAdversary : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ N => pure (fermatFactor N)

/-- `fermatFactorAdversary` is uniform strict `IsPPTOn`. -/
theorem isPPTOn_fermatFactorAdversary :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      fun input => fermatFactorAdversary input.1 input.2 :=
  (computableInPolyTime_fermatFactor.comp (by fun_prop)).isPPTOn

/-- `fermatFactorAdversary` satisfies `WithinFactorTime modBits` along an explicit polynomially
bounded step schedule for any polynomially bounded `modBits`. -/
theorem exists_withinFactorTime_fermatFactorAdversary {modBits : ℕ → ℕ}
    (hbits : PolynomiallyBounded modBits) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, WithinFactorTime modBits n (B n) fermatFactorAdversary :=
  isPPTOn_exists_withinModulusTime hbits isPPTOn_fermatFactorAdversary

private theorem fermatFactor_ok {N p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hpq : Even (p + q))
    (hclose : |(p : ℝ) - q| < 2 * ((p : ℝ) * q) ^ (1 / 4 : ℝ)) (hN : N = p * q) :
    1 < (fermatFactor N).1 ∧ 1 < (fermatFactor N).2 ∧
      (fermatFactor N).1 * (fermatFactor N).2 = N := by
  rcases le_total q p with hqp | hpq'
  · rw [hN, fermatFactor_mul_eq hqp hpq hclose]
    exact ⟨hp, hq, rfl⟩
  · rw [hN, mul_comm] at *
    rw [abs_sub_comm, mul_comm (p : ℝ)] at hclose
    have hclose' : |(q : ℝ) - p| < 2 * ((q : ℝ) * p) ^ (1 / 4 : ℝ) := by
      simpa [mul_comm (2 : ℝ)] using hclose
    rw [fermatFactor_mul_eq hpq' (add_comm p q ▸ hpq) hclose']
    exact ⟨hq, hp, rfl⟩

/-- When moduli in `S` split into close factors `p, q > 1` with `Even (p + q)` and
`|p - q| < 2 * (p * q) ^ (1 / 4)`, `fermatFactorAdversary` wins `modulusFactoringGame modGen`
with probability at least `(modGen n).toOuterMeasure S`. -/
theorem succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S, ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ Even (p + q) ∧
      |(p : ℝ) - q| < 2 * ((p : ℝ) * q) ^ (1 / 4 : ℝ) ∧ N = p * q) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen fermatFactorAdversary n) :=
  succProbability_modulusFactoringGame_pure_ge_toOuterMeasure modGen (fun _ N => fermatFactor N) n S
    fun N hN => by
      obtain ⟨p, q, hp, hq, hev, hclose, hN'⟩ := hS N hN
      exact fermatFactor_ok hp hq hev hclose hN'

/-- If every `N ∈ (modGen n).support` splits into close factors `p, q > 1` with `Even (p + q)`
and `|p - q| < 2 * (p * q) ^ (1 / 4)`, then `fermatFactorAdversary` wins
`modulusFactoringGame modGen` with exact probability `1`. -/
theorem succProbability_modulusFactoringGame_fermatFactor_eq_one
    (modGen : ℕ → PMF ℕ) (n : ℕ)
    (hS : ∀ N ∈ (modGen n).support, ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ Even (p + q) ∧
      |(p : ℝ) - q| < 2 * ((p : ℝ) * q) ^ (1 / 4 : ℝ) ∧ N = p * q) :
    Game.succProbability (modulusFactoringGame modGen fermatFactorAdversary n) = 1 :=
  succProbability_modulusFactoringGame_pure_eq_one modGen (fun _ N => fermatFactor N) n
    fun N hN => by
      obtain ⟨p, q, hp, hq, hev, hclose, hN'⟩ := hS N hN
      exact fermatFactor_ok hp hq hev hclose hN'

/-- Refutes `< δ` `Game.SuccWithin (modulusFactoringGame modGen)` bounds under any `Within`
admitting `fermatFactorAdversary` when moduli in `S` have close factors. -/
theorem not_modulusFactoring_succWithin_of_closePrimes {Resource : Type*}
    {modGen : ℕ → PMF ℕ} {Within : ℕ → Resource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (S : Set ℕ)
    (hS : ∀ N ∈ S, ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ Even (p + q) ∧
      |(p : ℝ) - q| < 2 * ((p : ℝ) * q) ^ (1 / 4 : ℝ) ∧ N = p * q)
    (hw : Within n r fermatFactorAdversary)
    (hε : ε n r < ((modGen n).toOuterMeasure S).toNNReal) :
    ¬ Game.SuccWithin (modulusFactoringGame modGen) Within ε :=
  not_modulusFactoring_succWithin_of_pure_ge (fun _ N => fermatFactor N) n r S
    (fun N hN => by
      obtain ⟨p, q, hp, hq, hev, hclose, hN'⟩ := hS N hN
      exact fermatFactor_ok hp hq hev hclose hN')
    hw hε

/-- Close-prime refutation of asymptotic `ModulusFactoringHard modGen`. -/
theorem not_modulusFactoringHard_of_closePrimes {modGen : ℕ → PMF ℕ}
    (hS : ∀ n, ∀ N ∈ (modGen n).support, ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ Even (p + q) ∧
      |(p : ℝ) - q| < 2 * ((p : ℝ) * q) ^ (1 / 4 : ℝ) ∧ N = p * q) :
    ¬ ModulusFactoringHard modGen := by
  intro h
  have hneg := h fermatFactorAdversary isPPTOn_fermatFactorAdversary
  have hprob : ∀ n, Game.succProbability (modulusFactoringGame modGen fermatFactorAdversary n) =
      1 :=
    fun n => succProbability_modulusFactoringGame_fermatFactor_eq_one modGen n (hS n)
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (hneg.congr hprob)

end WeakModuliAttacks

/-! ### Linear-relation Fermat factoring attacks -/

section LinearRelationAttacks

/-- Pure polynomial-time factoring adversary applying `fermatFactorLinear a b` to `N`. -/
@[expose] def fermatFactorLinearAdversary (a b : ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ N => pure (fermatFactorLinear a b N)

/-- `fermatFactorLinearAdversary a b` is uniform strict `IsPPTOn`. -/
theorem isPPTOn_fermatFactorLinearAdversary (a b : ℕ) :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      fun input => fermatFactorLinearAdversary a b input.1 input.2 :=
  (computableInPolyTime_fermatFactorLinear (by fun_prop) (by fun_prop) (by fun_prop)).isPPTOn

/-- `fermatFactorLinearAdversary a b` satisfies `WithinFactorTime modBits` along an explicit
polynomially bounded step schedule for any polynomially bounded `modBits`. -/
theorem exists_withinFactorTime_fermatFactorLinearAdversary (a b : ℕ) {modBits : ℕ → ℕ}
    (hbits : PolynomiallyBounded modBits) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, WithinFactorTime modBits n (B n) (fermatFactorLinearAdversary a b) :=
  isPPTOn_exists_withinModulusTime hbits (isPPTOn_fermatFactorLinearAdversary a b)

private theorem fermatFactorLinear_ok {a b N p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop_a : Nat.Coprime (2 * a) q) (hcop_b : Nat.Coprime (2 * b) p)
    (hclose : |(a : ℝ) * p - b * q| < (4 * (a : ℝ) * b * p * q) ^ (1 / 4 : ℝ)) (hN : N = p * q) :
    1 < (fermatFactorLinear a b N).1 ∧ 1 < (fermatFactorLinear a b N).2 ∧
      (fermatFactorLinear a b N).1 * (fermatFactorLinear a b N).2 = N := by
  rw [hN, fermatFactorLinear_mul_eq hcop_a hcop_b hclose]
  split_ifs
  · exact ⟨hp, hq, rfl⟩
  · exact ⟨hq, hp, mul_comm q p⟩

/-- Under a known linear relation `|(a : ℝ) * p - b * q| < (4 * a * b * p * q) ^ (1 / 4)` with
`Nat.Coprime (2 * a) q` and `Nat.Coprime (2 * b) p` on `S`, `fermatFactorLinearAdversary a b`
succeeds with probability at least `(modGen n).toOuterMeasure S`. -/
theorem succProbability_modulusFactoringGame_fermatFactorLinear_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (a b n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S, ∃ p q : ℕ, 1 < p ∧ 1 < q ∧
      Nat.Coprime (2 * a) q ∧ Nat.Coprime (2 * b) p ∧
      |(a : ℝ) * p - b * q| < (4 * (a : ℝ) * b * p * q) ^ (1 / 4 : ℝ) ∧ N = p * q) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen (fermatFactorLinearAdversary a b) n) :=
  succProbability_modulusFactoringGame_pure_ge_toOuterMeasure modGen
    (fun _ N => fermatFactorLinear a b N) n S fun N hN => by
      obtain ⟨p, q, hp, hq, ha, hb, hclose, hN'⟩ := hS N hN
      exact fermatFactorLinear_ok hp hq ha hb hclose hN'

/-- Exact `= 1` factoring probability for `fermatFactorLinearAdversary a b` under the linear
relation on `(modGen n).support`. -/
theorem succProbability_modulusFactoringGame_fermatFactorLinear_eq_one
    (modGen : ℕ → PMF ℕ) (a b n : ℕ)
    (hS : ∀ N ∈ (modGen n).support, ∃ p q : ℕ, 1 < p ∧ 1 < q ∧
      Nat.Coprime (2 * a) q ∧ Nat.Coprime (2 * b) p ∧
      |(a : ℝ) * p - b * q| < (4 * (a : ℝ) * b * p * q) ^ (1 / 4 : ℝ) ∧ N = p * q) :
    Game.succProbability (modulusFactoringGame modGen (fermatFactorLinearAdversary a b) n) = 1 :=
  succProbability_modulusFactoringGame_pure_eq_one modGen
    (fun _ N => fermatFactorLinear a b N) n fun N hN => by
      obtain ⟨p, q, hp, hq, ha, hb, hclose, hN'⟩ := hS N hN
      exact fermatFactorLinear_ok hp hq ha hb hclose hN'

/-- Refutes `< δ` `Game.SuccWithin (modulusFactoringGame modGen)` bounds under any `Within`
admitting `fermatFactorLinearAdversary a b` when moduli in `S` satisfy the linear closeness bound.
-/
theorem not_modulusFactoring_succWithin_of_linearRelation {Resource : Type*}
    {modGen : ℕ → PMF ℕ} {Within : ℕ → Resource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (a b n : ℕ) (r : Resource) (S : Set ℕ)
    (hS : ∀ N ∈ S, ∃ p q : ℕ, 1 < p ∧ 1 < q ∧
      Nat.Coprime (2 * a) q ∧ Nat.Coprime (2 * b) p ∧
      |(a : ℝ) * p - b * q| < (4 * (a : ℝ) * b * p * q) ^ (1 / 4 : ℝ) ∧ N = p * q)
    (hw : Within n r (fermatFactorLinearAdversary a b))
    (hε : ε n r < ((modGen n).toOuterMeasure S).toNNReal) :
    ¬ Game.SuccWithin (modulusFactoringGame modGen) Within ε :=
  not_modulusFactoring_succWithin_of_pure_ge (fun _ N => fermatFactorLinear a b N) n r S
    (fun N hN => by
      obtain ⟨p, q, hp, hq, ha, hb, hclose, hN'⟩ := hS N hN
      exact fermatFactorLinear_ok hp hq ha hb hclose hN')
    hw hε

/-- Linear-relation Fermat refutation of asymptotic `ModulusFactoringHard modGen`. -/
theorem not_modulusFactoringHard_of_linearRelation {modGen : ℕ → PMF ℕ} (a b : ℕ)
    (hS : ∀ n, ∀ N ∈ (modGen n).support, ∃ p q : ℕ, 1 < p ∧ 1 < q ∧
      Nat.Coprime (2 * a) q ∧ Nat.Coprime (2 * b) p ∧
      |(a : ℝ) * p - b * q| < (4 * (a : ℝ) * b * p * q) ^ (1 / 4 : ℝ) ∧ N = p * q) :
    ¬ ModulusFactoringHard modGen := by
  intro h
  have hneg := h (fermatFactorLinearAdversary a b) (isPPTOn_fermatFactorLinearAdversary a b)
  have hprob : ∀ n,
      Game.succProbability (modulusFactoringGame modGen (fermatFactorLinearAdversary a b) n) =
        1 :=
    fun n => succProbability_modulusFactoringGame_fermatFactorLinear_eq_one modGen a b n (hS n)
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (hneg.congr hprob)

end LinearRelationAttacks

/-! ### Pollard's rho and Floyd cycle-detection attacks -/

section PollardRhoAttacks

/-- Pure `B n`-step Pollard's rho adversary helper on `ZMod N`: returns `(d, N / d)` when
`rhoFactorLoop N (step N) (B n) (start N) (start N)` yields `some d`, and `(1, N)` otherwise.
Evaluates `rhoFactorLoop` purely as a `ProbComp` adversary without proving a Turing-machine
runtime certificate. -/
@[expose] noncomputable def rhoFactorPure (step : ∀ N : ℕ, (ZMod N)ˣ → (ZMod N)ˣ)
    (start : ∀ N : ℕ, (ZMod N)ˣ) (B : ℕ → ℕ) (n N : ℕ) : ℕ × ℕ :=
  match rhoFactorLoop N (step N) (B n) (start N) (start N) with
  | some d => (d, N / d)
  | none => (1, N)

/-- `rhoFactorLoop`-based factoring adversary for `modulusFactoringGame`. -/
@[expose] noncomputable def rhoFactorAdversary (step : ∀ N : ℕ, (ZMod N)ˣ → (ZMod N)ˣ)
    (start : ∀ N : ℕ, (ZMod N)ˣ) (B : ℕ → ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun n N => pure (rhoFactorPure step start B n N)

/-- Any `some d` output of `rhoFactorLoop` gives a nontrivial factorization `(d, N / d)`. -/
theorem rhoFactor_nontrivial_of_eq_some {N B : ℕ} {F : (ZMod N)ˣ → (ZMod N)ˣ}
    {x y : (ZMod N)ˣ} {d : ℕ} (h : rhoFactorLoop N F B x y = some d) :
    1 < d ∧ 1 < N / d ∧ d * (N / d) = N := by
  obtain ⟨hd, hd1, hdN⟩ := isNontrivialFactor_of_rhoFactorLoop_eq_some h
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hq : 1 < N / d := by
    by_contra hle
    have : N / d ≤ 1 := Nat.le_of_not_lt hle
    have hmul_le : d * (N / d) ≤ d := by simpa using Nat.mul_le_mul_left d this
    omega
  exact ⟨hd1, hq, hmul⟩

private theorem rhoFactorPure_ok {step : ∀ N : ℕ, (ZMod N)ˣ → (ZMod N)ˣ}
    {start : ∀ N : ℕ, (ZMod N)ˣ} {B : ℕ → ℕ} {n N d : ℕ}
    (h : rhoFactorLoop N (step N) (B n) (start N) (start N) = some d) :
    1 < (rhoFactorPure step start B n N).1 ∧ 1 < (rhoFactorPure step start B n N).2 ∧
      (rhoFactorPure step start B n N).1 * (rhoFactorPure step start B n N).2 = N := by
  simpa [rhoFactorPure, h] using rhoFactor_nontrivial_of_eq_some h

/-- Floyd cycle-detection guarantee for `rhoFactorLoop`: if `p ∣ N` (`1 < p`), `step N` is
congruence-compatible modulo `p`, `step N` hits a modulo-`p` collision at `i < j ≤ B`, and no
step `1 ≤ t ≤ B` collapses modulo `N` at a modulo-`p` collision between `F^[t] x₀` and
`F^[2 * t] x₀`, then `rhoFactorLoop N (step N) B x₀ x₀` returns `some d`. -/
theorem floyd_rhoFactorLoop_isSome {N p B : ℕ} [NeZero N] (hpN : p ∣ N) (hp1 : 1 < p)
    {F : (ZMod N)ˣ → (ZMod N)ˣ}
    (hF : ∀ u v : (ZMod N)ˣ,
      (u : ZMod N).val ≡ (v : ZMod N).val [MOD p] →
        (F u : ZMod N).val ≡ (F v : ZMod N).val [MOD p])
    {x₀ : (ZMod N)ˣ} {i j : ℕ} (hij : i < j) (hjB : j ≤ B)
    (hcoll : (F^[i] x₀ : ZMod N).val ≡ (F^[j] x₀ : ZMod N).val [MOD p])
    (hneq : ∀ t, 1 ≤ t → t ≤ B →
      (F^[t] x₀ : ZMod N).val ≡ (F^[2 * t] x₀ : ZMod N).val [MOD p] → F^[t] x₀ ≠ F^[2 * t] x₀) :
    ∃ d : ℕ, rhoFactorLoop N F B x₀ x₀ = some d := by
  obtain ⟨t, ht1, htj, htmod⟩ := floyd_cycle_modEq hF hij hcoll
  have htB : t ≤ B := htj.trans hjB
  have hgood := isNontrivialFactor_rhoGcd_of_modEq hpN hp1 (hneq t ht1 htB htmod) htmod
  by_cases hnone : rhoFactorLoop N F B x₀ x₀ = none
  · exact absurd hgood ((rhoFactorLoop_start_eq_none_iff N F B x₀).mp hnone t ht1 htB)
  · cases hres : rhoFactorLoop N F B x₀ x₀ with
    | none => exact absurd hres hnone
    | some d => exact ⟨d, rfl⟩

/-- When moduli in `S` satisfy the Floyd mod-`p` cycle-detection hypothesis within `B n` steps,
`rhoFactorAdversary step start B` wins `modulusFactoringGame modGen` with probability at least
`(modGen n).toOuterMeasure S`. -/
theorem succProbability_modulusFactoringGame_rho_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (step : ∀ N : ℕ, (ZMod N)ˣ → (ZMod N)ˣ)
    (start : ∀ N : ℕ, (ZMod N)ˣ) (B : ℕ → ℕ) (n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S, ∃ (_hne : NeZero N) (p i j : ℕ),
      p ∣ N ∧ 1 < p ∧ i < j ∧ j ≤ B n ∧
      (∀ u v : (ZMod N)ˣ,
        (u : ZMod N).val ≡ (v : ZMod N).val [MOD p] →
          (step N u : ZMod N).val ≡ (step N v : ZMod N).val [MOD p]) ∧
      ((step N)^[i] (start N) : ZMod N).val ≡ ((step N)^[j] (start N) : ZMod N).val [MOD p] ∧
      (∀ t, 1 ≤ t → t ≤ B n →
        ((step N)^[t] (start N) : ZMod N).val ≡
          ((step N)^[2 * t] (start N) : ZMod N).val [MOD p] →
          (step N)^[t] (start N) ≠ (step N)^[2 * t] (start N))) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen (rhoFactorAdversary step start B) n) :=
  succProbability_modulusFactoringGame_pure_ge_toOuterMeasure modGen
    (rhoFactorPure step start B) n S fun N hN => by
      obtain ⟨hne, p, i, j, hpN, hp1, hij, hjB, hF, hcoll, hneq⟩ := hS N hN
      have : NeZero N := hne
      obtain ⟨d, hd⟩ := floyd_rhoFactorLoop_isSome hpN hp1 hF hij hjB hcoll hneq
      exact rhoFactorPure_ok hd

/-- If every `N ∈ (modGen n).support` satisfies the Floyd mod-`p` cycle-detection hypothesis within
`B n` steps, `rhoFactorAdversary step start B` wins `modulusFactoringGame modGen` with exact
probability `1`. -/
theorem succProbability_modulusFactoringGame_rho_eq_one_of_floyd
    (modGen : ℕ → PMF ℕ) (step : ∀ N : ℕ, (ZMod N)ˣ → (ZMod N)ˣ)
    (start : ∀ N : ℕ, (ZMod N)ˣ) (B : ℕ → ℕ) (n : ℕ)
    (hS : ∀ N ∈ (modGen n).support, ∃ (_hne : NeZero N) (p i j : ℕ),
      p ∣ N ∧ 1 < p ∧ i < j ∧ j ≤ B n ∧
      (∀ u v : (ZMod N)ˣ,
        (u : ZMod N).val ≡ (v : ZMod N).val [MOD p] →
          (step N u : ZMod N).val ≡ (step N v : ZMod N).val [MOD p]) ∧
      ((step N)^[i] (start N) : ZMod N).val ≡ ((step N)^[j] (start N) : ZMod N).val [MOD p] ∧
      (∀ t, 1 ≤ t → t ≤ B n →
        ((step N)^[t] (start N) : ZMod N).val ≡
          ((step N)^[2 * t] (start N) : ZMod N).val [MOD p] →
          (step N)^[t] (start N) ≠ (step N)^[2 * t] (start N))) :
    Game.succProbability (modulusFactoringGame modGen (rhoFactorAdversary step start B) n) = 1 :=
  succProbability_modulusFactoringGame_pure_eq_one modGen (rhoFactorPure step start B) n
    fun N hN => by
      obtain ⟨hne, p, i, j, hpN, hp1, hij, hjB, hF, hcoll, hneq⟩ := hS N hN
      have : NeZero N := hne
      obtain ⟨d, hd⟩ := floyd_rhoFactorLoop_isSome hpN hp1 hF hij hjB hcoll hneq
      exact rhoFactorPure_ok hd

/-- Refutes `< δ` `Game.SuccWithin (modulusFactoringGame modGen)` bounds under any `Within`
admitting `rhoFactorAdversary step start B` when moduli in `S` hit a Floyd mod-`p` collision. -/
theorem not_modulusFactoring_succWithin_of_floyd {Resource : Type*}
    {modGen : ℕ → PMF ℕ} {Within : ℕ → Resource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (step : ∀ N : ℕ, (ZMod N)ˣ → (ZMod N)ˣ)
    (start : ∀ N : ℕ, (ZMod N)ˣ) (B : ℕ → ℕ) (n : ℕ) (r : Resource) (S : Set ℕ)
    (hS : ∀ N ∈ S, ∃ (_hne : NeZero N) (p i j : ℕ),
      p ∣ N ∧ 1 < p ∧ i < j ∧ j ≤ B n ∧
      (∀ u v : (ZMod N)ˣ,
        (u : ZMod N).val ≡ (v : ZMod N).val [MOD p] →
          (step N u : ZMod N).val ≡ (step N v : ZMod N).val [MOD p]) ∧
      ((step N)^[i] (start N) : ZMod N).val ≡ ((step N)^[j] (start N) : ZMod N).val [MOD p] ∧
      (∀ t, 1 ≤ t → t ≤ B n →
        ((step N)^[t] (start N) : ZMod N).val ≡
          ((step N)^[2 * t] (start N) : ZMod N).val [MOD p] →
          (step N)^[t] (start N) ≠ (step N)^[2 * t] (start N)))
    (hw : Within n r (rhoFactorAdversary step start B))
    (hε : ε n r < ((modGen n).toOuterMeasure S).toNNReal) :
    ¬ Game.SuccWithin (modulusFactoringGame modGen) Within ε :=
  not_modulusFactoring_succWithin_of_pure_ge (rhoFactorPure step start B) n r S
    (fun N hN => by
      obtain ⟨hne, p, i, j, hpN, hp1, hij, hjB, hF, hcoll, hneq⟩ := hS N hN
      have : NeZero N := hne
      obtain ⟨d, hd⟩ := floyd_rhoFactorLoop_isSome hpN hp1 hF hij hjB hcoll hneq
      exact rhoFactorPure_ok hd)
    hw hε

end PollardRhoAttacks

end Cslib.Crypto
