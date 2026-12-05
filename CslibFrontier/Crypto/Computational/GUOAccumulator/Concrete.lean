/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GUOAccumulator.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.FieldTheory.Finite.Basic

/-!
# Concrete Runtime Reductions and Known-Order Forgeries for the GUO Accumulator

Packages the strong-RSA reduction of
`CslibFrontier/Crypto/Computational/GUOAccumulator/Security.lean` (`[BonehShoup2023]`, §10.9,
p. 422) into explicit halting fair-coin machine step budgets
(`WithinGUOTime`, `WithinStrongRSATime`, `Game.SuccWithin`) and pairs it with a uniform strict-PPT
known-order accumulator forger (`guoKnownOrderForger`) refuting any sub-`1` `Game.SuccWithin` bound
whenever a multiple of `base`'s order modulo `modulus` is efficiently computable.

## Model and scope (`#5285`, `#11120`)

* `WithinGUOTime` and `WithinStrongRSATime` require a single halting fair-coin Turing machine
  (`ComputesInTimeOn`) taking at most `t` steps on encoded inputs `(n, p)` of length `L`, without
  bounding machine description sizes across adversaries.
* `succWithin_guoAccumulatorGame_of_reduction_le` and
  `succWithin_guoAccumulatorGame_of_strongRSA` are concrete finite-parameter transfer helpers
  reusing `succProbability_guoAccumulatorGame_le` and `isPPT_guoToStrongRSA`;
  `guoAccumulator_negligible_of_strongRSA_succWithin` recovers asymptotic security from any
  polynomial-time-negligible `Game.SuccWithin` bound on `strongRSAGame`.
* `not_succWithin_guoAccumulatorGame_of_knownOrder` and
  `not_succWithin_guoAccumulatorGame_of_rsaTotient` are unconditional `¬ Game.SuccWithin`
  refutations witnessing `1`-probability forging whenever an order multiple `u` and coprime
  hash input `x` are efficiently computable.

## Main definitions

* `Cslib.Crypto.WithinGUOTime`, `Cslib.Crypto.WithinStrongRSATime`: explicit halting step-budget
  predicates for `GUOForger` and `StrongRSAAdversary`.
* `Cslib.Crypto.guoKnownOrderForger`: known-order accumulator forger outputting
  `(1, x, 1, knownOrderRoot N u (H x) g, 0)`.

## Main results

* `Cslib.Crypto.withinStrongRSATime_guoToStrongRSA_of_isPPT`,
  `Cslib.Crypto.withinStrongRSATime_guoToStrongRSA`: halting step schedules for `guoToStrongRSA`.
* `Cslib.Crypto.succWithin_guoAccumulatorGame_of_reduction_le`,
  `Cslib.Crypto.succWithin_guoAccumulatorGame_of_strongRSA`,
  `Cslib.Crypto.guoAccumulator_negligible_of_strongRSA_succWithin`: concrete and asymptotic
  transfers.
* `Cslib.Crypto.isValid_guoKnownOrderForger`, `Cslib.Crypto.isPPT_guoKnownOrderForger`,
  `Cslib.Crypto.exists_withinGUOTime_guoKnownOrderForger`,
  `Cslib.Crypto.succProbability_guoAccumulatorGame_knownOrder_eq_one`,
  `Cslib.Crypto.not_succWithin_guoAccumulatorGame_of_knownOrder`,
  `Cslib.Crypto.not_succWithin_guoAccumulatorGame_of_rsaTotient`: known-order concrete attack.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.9, pp. 420–422.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Explicit halting step-budget predicates and `StrongRSA` transfers -/

section ConcreteReductions

/-- Halting fair-coin machine step-budget predicate for GUO accumulator forgers, indexed by a
schedule `t : ℕ → ℕ` over the encoded `(n, p)` input length. -/
@[expose] def WithinGUOTime (_ : ℕ) (t : ℕ → ℕ) (A : GUOForger) : Prop :=
  ComputesInTimeOn (encProd encUnary encGUOParams) encGUOForgery
    (fun q => t (encProd encUnary encGUOParams q).length) (fun q => A q.1 q.2)

/-- Halting fair-coin machine step-budget predicate for strong-RSA adversaries, indexed by a
schedule `t : ℕ → ℕ` over the encoded `(n, p)` input length. -/
@[expose] def WithinStrongRSATime (_ : ℕ) (t : ℕ → ℕ) (A : StrongRSAAdversary) : Prop :=
  ComputesInTimeOn (encProd encUnary encGUOParams) (encProd encNat encNat)
    (fun q => t (encProd encUnary encGUOParams q).length) (fun q => A q.1 q.2)

private theorem exists_guo_poly_schedule {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → ProbComp β} (hf : IsPPTOn encIn encOut f) :
    ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
      ComputesInTimeOn encIn encOut (fun a => t (encIn a).length) f := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hf
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  exact ⟨fun m => c * (m + 1) ^ d,
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d),
    hcomp.mono hle⟩

/-- Every uniform strict-PPT GUO forger induces a polynomially bounded halting step schedule
for `guoToStrongRSA H A` when `H` is computable in polynomial time. -/
theorem withinStrongRSATime_guoToStrongRSA_of_isPPT {H : List Bool → ℕ}
    (hH : ComputableInPolyTime H encBits encNat) {A : GUOForger} (hA : A.IsPPT) :
    ∃ t' : ℕ → ℕ, PolynomiallyBounded t' ∧
      ∀ n, WithinStrongRSATime n t' (guoToStrongRSA H A) := by
  obtain ⟨t', ht', hcomp⟩ := exists_guo_poly_schedule (isPPT_guoToStrongRSA hH hA)
  exact ⟨t', ht', fun _ => hcomp⟩

/-- Any `WithinGUOTime` forger with a polynomially bounded halting schedule induces a polynomially
bounded halting `WithinStrongRSATime` schedule for `guoToStrongRSA H A`. -/
theorem withinStrongRSATime_guoToStrongRSA {H : List Bool → ℕ}
    (hH : ComputableInPolyTime H encBits encNat) {t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    {A : GUOForger} (n₀ : ℕ) (hA : WithinGUOTime n₀ t A) :
    ∃ t' : ℕ → ℕ, PolynomiallyBounded t' ∧
      ∀ n, WithinStrongRSATime n t' (guoToStrongRSA H A) :=
  withinStrongRSATime_guoToStrongRSA_of_isPPT hH
    (hA.isPPTOn (.of_polynomiallyBounded _ ht))

/-- Conditional concrete reduction step helper (`#5285`, `#11120`): if `H` never returns `1` and
`εRSA n t` bounds `strongRSAGame setup (guoToStrongRSA H A) n` for all `WithinGUOTime n t` forgers,
then `guoAccumulatorGame setup H` satisfies `Game.SuccWithin` with the same bound `εRSA`. -/
theorem succWithin_guoAccumulatorGame_of_reduction_le (setup : ℕ → PMF GUOParams)
    {H : List Bool → ℕ} (hH : ∀ x, H x ≠ 1) (εRSA : ℕ → (ℕ → ℕ) → ℝ≥0)
    (hred : ∀ n t (A : GUOForger), WithinGUOTime n t A →
      Game.succProbability (strongRSAGame setup (guoToStrongRSA H A) n) ≤ εRSA n t) :
    Game.SuccWithin (guoAccumulatorGame setup H) WithinGUOTime εRSA :=
  fun n t A hA => (succProbability_guoAccumulatorGame_le setup hH A n).trans (hred n t A hA)

/-- Concrete transfer from any `Game.SuccWithin` strong-RSA security bound (`#5285`, `#11120`): if
`strongRSAGame setup` is concretely `(WithinStrongRSATime, εRSA)`-secure and `H` is computable in
polynomial time without ever outputting `1`, then every `WithinGUOTime` forger with a polynomially
bounded schedule `t` admits a polynomially bounded `t'` whose strong-RSA bound `εRSA n t'` bounds
its GUO accumulator forging probability. -/
theorem succWithin_guoAccumulatorGame_of_strongRSA (setup : ℕ → PMF GUOParams)
    {H : List Bool → ℕ} (hH : ∀ x, H x ≠ 1) (hHc : ComputableInPolyTime H encBits encNat)
    {εRSA : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hstrong : Game.SuccWithin (strongRSAGame setup) WithinStrongRSATime εRSA)
    {t : ℕ → ℕ} (ht : PolynomiallyBounded t) {A : GUOForger} {n₀ : ℕ}
    (hA : WithinGUOTime n₀ t A) :
    ∃ t' : ℕ → ℕ, PolynomiallyBounded t' ∧ ∀ n,
      Game.succProbability (guoAccumulatorGame setup H A n) ≤ εRSA n t' := by
  obtain ⟨t', ht', hcomp⟩ := withinStrongRSATime_guoToStrongRSA hHc ht n₀ hA
  refine ⟨t', ht', fun n => ?_⟩
  exact (succProbability_guoAccumulatorGame_le setup hH A n).trans (hstrong n t' _ (hcomp n))

/-- Every `Game.SuccWithin` bound over `WithinStrongRSATime` whose error is negligible along every
polynomially bounded schedule establishes asymptotic `StrongRSA setup`. -/
theorem strongRSA_of_concreteSuccWithin {setup : ℕ → PMF GUOParams}
    {εRSA : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hstrong : Game.SuccWithin (strongRSAGame setup) WithinStrongRSATime εRSA)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible (fun n => εRSA n t)) :
    StrongRSA setup := by
  intro A hA
  obtain ⟨t, ht, hcomp⟩ := exists_guo_poly_schedule hA
  exact negligible_of_le (hneg t ht) fun n => hstrong n t A hcomp

/-- Concrete-to-asymptotic accumulator security bridge: combines any polynomial-negligible concrete
`StrongRSA` bound with `succWithin_guoAccumulatorGame_of_strongRSA`. -/
theorem guoAccumulator_negligible_of_strongRSA_succWithin {setup : ℕ → PMF GUOParams}
    {H : List Bool → ℕ} (hH : ∀ x, H x ≠ 1) (hHc : ComputableInPolyTime H encBits encNat)
    {εRSA : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hstrong : Game.SuccWithin (strongRSAGame setup) WithinStrongRSATime εRSA)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible (fun n => εRSA n t))
    {A : GUOForger} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (guoAccumulatorGame setup H A n) :=
  (strongRSA_of_concreteSuccWithin hstrong hneg).negligible_guoAccumulatorGame hH hHc hA

end ConcreteReductions

/-! ### Known-order accumulator attack and concrete `Game.SuccWithin` refutations -/

section KnownOrderAttack

/-- Uniform known-order GUO accumulator forger ([BonehShoup2023], §10.9, pp. 421–422): given a
candidate order multiple `u n p` and element `x n p`, outputs the commitment `c = 1`, membership
proof `a = 1`, and non-membership proof `(b, γ) = (knownOrderRoot N u (H x) g, 0)`. Whenever
`1 < N`, `0 < u`, `g ^ u ≡ 1 [MOD N]`, and `Nat.Coprime (H x) u`, both checks accept. -/
def guoKnownOrderForger (H : List Bool → ℕ) (u : ℕ → GUOParams → ℕ)
    (x : ℕ → GUOParams → List Bool) : GUOForger := fun n p =>
  pure ⟨1, x n p, 1, knownOrderRoot p.modulus (u n p) (H (x n p)) p.base, 0⟩

/-- Correctness of `guoKnownOrderForger`: whenever `1 < p.modulus`, `0 < u`, `g ^ u ≡ 1 [MOD N]`,
and `Nat.Coprime (H x) u`, Bob accepts the output forgery. -/
theorem isValid_guoKnownOrderForger {H : List Bool → ℕ} {u x : ℕ → GUOParams → _}
    {n : ℕ} {p : GUOParams} (hN : 1 < p.modulus) (hu : 0 < u n p)
    (hg : p.base ^ u n p ≡ 1 [MOD p.modulus])
    (hcop : Nat.Coprime (H (x n p)) (u n p)) :
    GUOForgery.isValid H p
      ⟨1, x n p, 1, knownOrderRoot p.modulus (u n p) (H (x n p)) p.base, 0⟩ = true := by
  have h1 : 1 % p.modulus = 1 := Nat.mod_eq_of_lt hN
  have hpow : powMod p.modulus (knownOrderRoot p.modulus (u n p) (H (x n p)) p.base) (H (x n p)) =
      p.base % p.modulus := powMod_knownOrderRoot hu hg hcop
  have hsub : guoVerifySubset p.modulus 1 (H (x n p)) 1 = true := by
    simp [guoVerifySubset, powMod_of_ne_zero (by omega : p.modulus ≠ 0), h1]
  have hnon : guoVerifyNonMem p.modulus p.base 1 (H (x n p))
      (knownOrderRoot p.modulus (u n p) (H (x n p)) p.base) 0 = true := by
    simp [guoVerifyNonMem, hpow, powMod_of_ne_zero (by omega : p.modulus ≠ 0), h1]
  exact (Bool.and_eq_true _ _).mpr ⟨hsub, hnon⟩

/-- `guoKnownOrderForger H u x` is uniformly strict PPT whenever `H`, `u`, and `x` are computable
in polynomial time. -/
theorem isPPT_guoKnownOrderForger {H : List Bool → ℕ} {u : ℕ → GUOParams → ℕ}
    {x : ℕ → GUOParams → List Bool}
    (hH : ComputableInPolyTime H encBits encNat)
    (hu : ComputableInPolyTime (fun p : ℕ × GUOParams => u p.1 p.2)
      (encProd encUnary encGUOParams) encNat)
    (hx : ComputableInPolyTime (fun p : ℕ × GUOParams => x p.1 p.2)
      (encProd encUnary encGUOParams) encBits) :
    (guoKnownOrderForger H u x).IsPPT := by
  have hMod : ComputableInPolyTime (fun p : ℕ × GUOParams => p.2.modulus)
      (encProd encUnary encGUOParams) encNat := by fun_prop
  have hBase : ComputableInPolyTime (fun p : ℕ × GUOParams => p.2.base)
      (encProd encUnary encGUOParams) encNat := by fun_prop
  have hHx : ComputableInPolyTime (fun p : ℕ × GUOParams => H (x p.1 p.2))
      (encProd encUnary encGUOParams) encNat := hH.comp hx
  have hRoot : ComputableInPolyTime
      (fun p : ℕ × GUOParams => knownOrderRoot p.2.modulus (u p.1 p.2) (H (x p.1 p.2)) p.2.base)
      (encProd encUnary encGUOParams) encNat := by
    unfold knownOrderRoot
    exact computableInPolyTime_powMod hMod hBase (ComputableInPolyTime.binary_modInv' hHx hu)
  have hOut : ComputableInPolyTime
      (fun p : ℕ × GUOParams =>
        (⟨1, x p.1 p.2, 1,
          knownOrderRoot p.2.modulus (u p.1 p.2) (H (x p.1 p.2)) p.2.base, 0⟩ : GUOForgery))
      (encProd encUnary encGUOParams) encGUOForgery := by
    have he : ComputableInPolyTime (fun _ : ℕ × GUOParams => (1 : ℕ))
        (encProd encUnary encGUOParams) encNat := ComputableInPolyTime.const _
    have h0 : ComputableInPolyTime (fun _ : ℕ × GUOParams => (0 : ℤ))
        (encProd encUnary encGUOParams) encIntBin := ComputableInPolyTime.const _
    fun_prop [GUOForgery.mk]
  exact hOut.isPPTOn

/-- `guoKnownOrderForger H u x` admits a polynomially bounded halting step schedule
`WithinGUOTime` whenever `H`, `u`, and `x` are computable in polynomial time. -/
theorem exists_withinGUOTime_guoKnownOrderForger {H : List Bool → ℕ} {u : ℕ → GUOParams → ℕ}
    {x : ℕ → GUOParams → List Bool}
    (hH : ComputableInPolyTime H encBits encNat)
    (hu : ComputableInPolyTime (fun p : ℕ × GUOParams => u p.1 p.2)
      (encProd encUnary encGUOParams) encNat)
    (hx : ComputableInPolyTime (fun p : ℕ × GUOParams => x p.1 p.2)
      (encProd encUnary encGUOParams) encBits) :
    ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
      ∀ n, WithinGUOTime n t (guoKnownOrderForger H u x) := by
  obtain ⟨t, ht, hcomp⟩ := exists_guo_poly_schedule (isPPT_guoKnownOrderForger hH hu hx)
  exact ⟨t, ht, fun _ => hcomp⟩

/-- **Exact winning probability `1` of `guoKnownOrderForger`** at any security parameter `n` where
every supported `(N, g)` satisfies `1 < N`, `0 < u`, `g ^ u ≡ 1 [MOD N]`, and
`Nat.Coprime (H x) u`. -/
theorem succProbability_guoAccumulatorGame_knownOrder_eq_one (setup : ℕ → PMF GUOParams)
    (H : List Bool → ℕ) (u : ℕ → GUOParams → ℕ) (x : ℕ → GUOParams → List Bool) (n : ℕ)
    (h : ∀ p ∈ (setup n).support,
      1 < p.modulus ∧ 0 < u n p ∧ p.base ^ u n p ≡ 1 [MOD p.modulus] ∧
        Nat.Coprime (H (x n p)) (u n p)) :
    Game.succProbability (guoAccumulatorGame setup H (guoKnownOrderForger H u x) n) = 1 := by
  have heq : guoAccumulatorGame setup H (guoKnownOrderForger H u x) n = PMF.pure true := by
    refine (_root_.Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨hN, hu, hg, hcop⟩ := h p hp
    simp [guoKnownOrderForger, isValid_guoKnownOrderForger hN hu hg hcop]
  simp [Game.succProbability, heq]

/-- **Concrete `Game.SuccWithin` refutation under known-order multiple `u`**: if `H`, `u`, and `x`
are computable in polynomial time and every supported `(N, g)` at parameter `n₀` satisfies `1 < N`,
`0 < u`, `g ^ u ≡ 1 [MOD N]`, and `Nat.Coprime (H x) u`, then there is a polynomially bounded
halting step schedule `t₀` refuting any `< 1` `Game.SuccWithin` bound at `(n₀, t₀)`. -/
theorem not_succWithin_guoAccumulatorGame_of_knownOrder (setup : ℕ → PMF GUOParams)
    {H : List Bool → ℕ} {u : ℕ → GUOParams → ℕ} {x : ℕ → GUOParams → List Bool}
    (hH : ComputableInPolyTime H encBits encNat)
    (hu : ComputableInPolyTime (fun p : ℕ × GUOParams => u p.1 p.2)
      (encProd encUnary encGUOParams) encNat)
    (hx : ComputableInPolyTime (fun p : ℕ × GUOParams => x p.1 p.2)
      (encProd encUnary encGUOParams) encBits)
    {n₀ : ℕ}
    (h : ∀ p ∈ (setup n₀).support,
      1 < p.modulus ∧ 0 < u n₀ p ∧ p.base ^ u n₀ p ≡ 1 [MOD p.modulus] ∧
        Nat.Coprime (H (x n₀ p)) (u n₀ p)) :
    ∃ t₀ : ℕ → ℕ, PolynomiallyBounded t₀ ∧ ∀ {ε : ℕ → (ℕ → ℕ) → ℝ≥0},
      ε n₀ t₀ < 1 → ¬ Game.SuccWithin (guoAccumulatorGame setup H) WithinGUOTime ε := by
  obtain ⟨t₀, ht₀, hwithin⟩ := exists_withinGUOTime_guoKnownOrderForger hH hu hx
  refine ⟨t₀, ht₀, fun {ε} hε hsucc => ?_⟩
  have h1 := succProbability_guoAccumulatorGame_knownOrder_eq_one setup H u x n₀ h
  exact not_lt_of_ge (h1 ▸ hsucc n₀ t₀ _ (hwithin n₀)) hε

/-- **Concrete `Game.SuccWithin` refutation on `rsaGUOSetup gen`** whenever an efficiently
computable totient oracle `tot` agrees with `p.modulus.totient` (`φ(N)`) and `H (x n₀ p)` is
coprime to `φ(N)` on keys with `1 < N`. -/
theorem not_succWithin_guoAccumulatorGame_of_rsaTotient (gen : RSAGen)
    {H : List Bool → ℕ} {tot : ℕ → GUOParams → ℕ} {x : ℕ → GUOParams → List Bool}
    (hH : ComputableInPolyTime H encBits encNat)
    (htot : ComputableInPolyTime (fun p : ℕ × GUOParams => tot p.1 p.2)
      (encProd encUnary encGUOParams) encNat)
    (hx : ComputableInPolyTime (fun p : ℕ × GUOParams => x p.1 p.2)
      (encProd encUnary encGUOParams) encBits)
    {n₀ : ℕ}
    (hkey : ∀ d ∈ (gen n₀).support, 1 < d.modulus)
    (htot_eq : ∀ p ∈ (rsaGUOSetup gen n₀).support,
      tot n₀ p = p.modulus.totient ∧ Nat.Coprime (H (x n₀ p)) p.modulus.totient) :
    ∃ t₀ : ℕ → ℕ, PolynomiallyBounded t₀ ∧ ∀ {ε : ℕ → (ℕ → ℕ) → ℝ≥0},
      ε n₀ t₀ < 1 →
      ¬ Game.SuccWithin (guoAccumulatorGame (rsaGUOSetup gen) H) WithinGUOTime ε := by
  refine not_succWithin_guoAccumulatorGame_of_knownOrder (rsaGUOSetup gen) hH htot hx ?_
  intro p hp
  obtain ⟨d, hd, hmod, hgcop⟩ := exists_of_mem_support_rsaGUOSetup hp
  have hN : 1 < p.modulus := hmod ▸ hkey d hd
  obtain ⟨hteq, hxcop⟩ := htot_eq p hp
  refine ⟨hN, hteq.symm ▸ Nat.totient_pos.mpr (by omega), ?_, hteq.symm ▸ hxcop⟩
  rw [hteq]
  exact Nat.ModEq.pow_totient hgcop

end KnownOrderAttack

end Cslib.Crypto
