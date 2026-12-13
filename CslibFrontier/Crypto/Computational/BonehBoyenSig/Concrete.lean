/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Conditional intermediate concrete steps, degree/query bounds, and refutations for Boneh–Boyen

Packages the Weak and Full Boneh–Boyen signature reductions of
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Security` and
`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity` into finite-control `q`-SDH
predicates, degree/query-cap instantiations, conditional intermediate concrete reduction steps,
and `0`-query sharpness/refutation results ([BonehShoup2023]):

* **Conditional intermediate reduction steps (`#4088`, `#5285`)**:
  `weakCma_succWithin_of_reduction_le`, `fullSufCma_succWithin_of_reduction_le`, and
  `fullEufCma_succWithin_of_reduction_le` are **conditional intermediate reduction steps** and NOT
  self-contained concrete Boneh–Boyen security theorems or [BonehShoup2023], Section 13.1.1
  (Attack Game 13.1). `WithinWeakControlResources` and `WithinFullControlResources` are
  type-(iv) caller-supplied predicates assuming `WithinQSDHControl` directly on the proof's
  constructed `q`-SDH reductions (`qsdhAdversary`, `fullType1QSDHAdversary`,
  `fullType2QSDHAdversary`) rather than lifting a finite-control budget on the forger (`#4088`,
  `#5285`).
* **Finite-control `q`-SDH predicate and asymptotic recovery**: `WithinQSDHControl` and
  `qsdhHard_of_controlWithin`, plus `not_qsdh_succWithin_of_guessGen` from `qsdhGuessGen`.
* **Weak Boneh–Boyen degree-cap instantiation and asymptotic recovery**: `weakCommitInputLen`,
  `weakCmaConcreteSlack`, `weakCmaConcreteSlack_lt_one`,
  `succProbability_weakCmaGame_le_of_computesInTimeOn` (a degree-cap instantiation of
  `succProbability_weakCmaGame_le`; it does not bound the running time of `qsdhAdversary`),
  `WithinWeakControlResources`, `weakCmaConcreteError`, `weakCma_succWithin_of_reduction_le`,
  and asymptotic recovery `weakCma_of_controlWithin`.
* **Full Boneh–Boyen degree/query-cap instantiations and asymptotic recovery**:
  `fullForgerInputLen`, `fullCmaConcreteSlack`, `fullCmaConcreteSlack_lt_one`,
  `succProbability_fullSufCmaWordGame_le_of_queryBounded` and
  `succProbability_fullSufCmaWordGame_le_of_computesOracleInTimeOn` (degree/query-cap
  instantiations of `succProbability_fullSufCmaWordGame_le`; neither bounds the running time of
  `fullType1QSDHAdversary` or `fullType2QSDHAdversary`), `WithinFullControlResources`,
  `fullCmaConcreteError`, `fullSufCma_succWithin_of_reduction_le`,
  `fullEufCma_succWithin_of_reduction_le`, `exists_withinQSDHControl_fullTypeQSDHAdversary`, and
  asymptotic recovery `fullSufCma_of_controlWithin` / `fullEufCma_of_controlWithin`.
* **`0`-query uniform strict-PPT `G₁` exponent-decoding refutation witnesses**:
  `weakZeroQueryDLogForger` and `fullZeroQueryDLogForger`, winning `weakCmaGame`,
  `fullSufCmaWordGame`, and `fullEufCmaWordGame` with exact probability `1` and zero queries
  whenever `G₁` exponents are efficiently decodable, refuting concrete `Game.SuccWithin`,
  asymptotic `WeakCMA` / `FullEUFCMA`, and `QSDHHard`.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.WithinQSDHControl`: finite-control concrete predicate for
  `QSDHAdversary` over `encProd encUnary (encQSDHInput P)`.
* `Cslib.Crypto.BonehBoyenSig.weakCommitInputLen`,
  `Cslib.Crypto.BonehBoyenSig.weakCmaConcreteSlack`,
  `Cslib.Crypto.BonehBoyenSig.WithinWeakControlResources`,
  `Cslib.Crypto.BonehBoyenSig.weakCmaConcreteError`: Weak-CMA input envelope, slack, type-(iv)
  reduction-side finite-control resource predicate, and error surface.
* `Cslib.Crypto.BonehBoyenSig.fullForgerInputLen`,
  `Cslib.Crypto.BonehBoyenSig.fullCmaConcreteSlack`,
  `Cslib.Crypto.BonehBoyenSig.WithinFullControlResources`,
  `Cslib.Crypto.BonehBoyenSig.fullCmaConcreteError`: Full Boneh–Boyen public-key input envelope,
  statistical slack, type-(iv) reduction-side finite-control resource predicate, and error surface.
* `Cslib.Crypto.BonehBoyenSig.weakZeroQueryDLogForger`,
  `Cslib.Crypto.BonehBoyenSig.fullZeroQueryDLogForger`: `0`-query uniform strict-PPT forgers
  exploiting efficiently decodable `G₁` generator exponents.

## Main results

* `Cslib.Crypto.BonehBoyenSig.qsdhHard_of_controlWithin`,
  `Cslib.Crypto.BonehBoyenSig.not_qsdh_succWithin_of_guessGen`: asymptotic `QSDHHard` recovery and
  trivial generator-guessing refutation.
* `Cslib.Crypto.BonehBoyenSig.succProbability_weakCmaGame_le_of_computesInTimeOn`,
  `Cslib.Crypto.BonehBoyenSig.weakCma_succWithin_of_reduction_le`,
  `Cslib.Crypto.BonehBoyenSig.weakCma_of_controlWithin`: Weak-CMA degree-cap instantiation,
  conditional intermediate finite-control reduction step, and asymptotic recovery.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaWordGame_le_of_queryBounded`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaWordGame_le_of_computesOracleInTimeOn`,
  `Cslib.Crypto.BonehBoyenSig.fullSufCma_succWithin_of_reduction_le`,
  `Cslib.Crypto.BonehBoyenSig.fullEufCma_succWithin_of_reduction_le`,
  `Cslib.Crypto.BonehBoyenSig.exists_withinQSDHControl_fullTypeQSDHAdversary`,
  `Cslib.Crypto.BonehBoyenSig.fullSufCma_of_controlWithin`,
  `Cslib.Crypto.BonehBoyenSig.fullEufCma_of_controlWithin`: Full Boneh–Boyen query-cap
  instantiations, conditional intermediate finite-control reduction steps, and asymptotic recovery.
* `Cslib.Crypto.BonehBoyenSig.weakCmaConcreteSlack_lt_one`,
  `Cslib.Crypto.BonehBoyenSig.fullCmaConcreteSlack_lt_one`,
  `Cslib.Crypto.BonehBoyenSig.weakCmaGame_weakZeroQueryDLogForger_eq_pure_true`,
  `Cslib.Crypto.BonehBoyenSig.not_weakCma_succWithin_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenSig.not_weakCma_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenSig.not_qsdhHard_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenSig.fullEufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true`,
  `Cslib.Crypto.BonehBoyenSig.fullSufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true`,
  `Cslib.Crypto.BonehBoyenSig.not_fullEufCma_succWithin_of_zeroQueryDLog`,
  `Cslib.Crypto.BonehBoyenSig.not_fullEufCma_of_zeroQueryDLog`: concrete `< 1` regime criteria
  and `0`-query sharpness/refutation witnesses.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73; expanded version in *Journal of Cryptology* 21(2), pp. 149–177, 2008.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 13.1.1 (Attack Game 13.1).
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control `q`-SDH predicate, recovery, and generator-guess refutation -/

/-- Finite-control concrete predicate on `q`-SDH adversaries over
`encProd encUnary (encQSDHInput P)`. -/
abbrev WithinQSDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : QSDHAdversary P) : Prop :=
  WithinControlProfile (encProd encUnary (encQSDHInput P)) (encProd encNat encBits) n B
    fun x => adversary x.1 x.2

/-- Recover asymptotic `QSDHHard` from concrete finite-control `WithinQSDHControl` bounds that are
negligible along every polynomially bounded degree and step profile. -/
theorem qsdhHard_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hQSDH : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      Game.SuccWithin (qsdhGame P deg setup) (WithinQSDHControl P) (ε deg))
    (hneg : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε deg n B) :
    QSDHHard P setup := by
  intro deg hdeg adversary hadv
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg deg hdeg B hB) fun n => hQSDH deg hdeg n B adversary (hw n)

/-- Any concrete resource predicate `Within` admitting `qsdhGuessGen P` at `(n, r)` cannot satisfy
`Game.SuccWithin (qsdhGame P deg setup) Within ε` below `E_{d ← setup n}[(order d)⁻¹]`. -/
theorem not_qsdh_succWithin_of_guessGen (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) {Resource : Type*}
    {Within : ℕ → Resource → QSDHAdversary P → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : Within n r (qsdhGuessGen P))
    (hε : ε n r < (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal) :
    ¬ Game.SuccWithin (qsdhGame P deg setup) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (qsdhGuessGen P) hw ?_
  rwa [Game.succProbability, qsdhGame_qsdhGuessGen_apply_true]

/-! ### Weak Boneh–Boyen concrete `(t, ε)` and finite-control reductions -/

/-- Encoded input-length envelope passed to `WeakForger.commit` given group-parameter encoding
length `≤ LD`. -/
@[expose] def weakCommitInputLen (n LD : ℕ) : ℕ :=
  2 * n + 1 + LD

private theorem length_weakCommitInput_le (P : PairingGroupFamily) (n : ℕ) {LD : ℕ}
    {d : P.G₀.Desc} (hd : (P.G₀.encDesc d).length ≤ LD) :
    (encProd encUnary P.G₀.encDesc (n, d)).length ≤ weakCommitInputLen n LD := by
  dsimp only [weakCommitInputLen]
  enc_len

/-- Concrete fair-coin sampling slack `3 / 2 ^ n` for Weak Boneh–Boyen (`weakCmaGame`). -/
@[expose] noncomputable def weakCmaConcreteSlack (n : ℕ) : ℝ≥0 :=
  3 / 2 ^ n

/-- Concrete `< 1` regime criterion for `weakCmaConcreteSlack`: `3 < 2 ^ n` (i.e. `2 ≤ n`). -/
theorem weakCmaConcreteSlack_lt_one {n : ℕ} (hn : 2 ≤ n) : weakCmaConcreteSlack n < 1 := by
  unfold weakCmaConcreteSlack
  rw [div_lt_one (by positivity)]
  have hpow : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast (by omega : 3 < 2 ^ n)

/-- Degree-cap instantiation of `succProbability_weakCmaGame_le`: derives `deg := stepEnvelope
t₁ (weakCommitInputLen n LD)` from a halting `ComputesInTimeOn` commit clock `t₁` without
existential schedule unpacking (this does not bound the running time of `qsdhAdversary`). -/
theorem succProbability_weakCmaGame_le_of_computesInTimeOn
    (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) {LD : ℕ} {t₁ : ℕ → ℕ}
    (hGroup : ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ LD)
    (hCommit : ComputesInTimeOn (encProd encUnary P.G₀.encDesc)
      (encProd (encList encNat) A.encState)
      (fun x => t₁ (encProd encUnary P.G₀.encDesc x).length) (fun x => A.commit x.1 x.2)) :
    let deg := fun _ : ℕ => stepEnvelope t₁ (weakCommitInputLen n LD)
    Game.succProbability (weakCmaGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (qsdhAdversary P.toPairingGroupFamily deg A) n) + weakCmaConcreteSlack n := by
  intro deg
  refine succProbability_weakCmaGame_le P deg setup A n fun d hd res hres => ?_
  have hlen1 := length_le_length_encList encNat res.1
  have hlen2 := length_le_encProd_left (encList encNat) A.encState res
  have hlen3 := hCommit.length_le (n, d) hres
  have hlenIn := length_weakCommitInput_le P.toPairingGroupFamily n (hGroup d hd)
  exact hlen1.trans (hlen2.trans (hlen3.trans (le_stepEnvelope t₁ hlenIn)))

/-- Type-(iv) caller-supplied reduction-side finite-control admissibility predicate for a Weak-CMA
forger `A` relative to degree schedule `deg` and `ControlProfile` `B`: bounds `A.commit` message
list length by `deg n` on supported descriptors and assumes `WithinQSDHControl` directly on the
constructed reduction `qsdhAdversary P deg A` (`#4088`, `#5285`). -/
@[expose] def WithinWeakControlResources (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) (B : ControlProfile) (A : WeakForger P) : Prop :=
  (∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
    res.1.length ≤ deg n) ∧
    WithinQSDHControl P n B (qsdhAdversary P deg A)

/-- Concrete Weak-CMA error bound from a `q`-SDH error surface `εQSDH`:
`εQSDH n B + weakCmaConcreteSlack n`. -/
@[expose] noncomputable def weakCmaConcreteError (εQSDH : ℕ → ControlProfile → ℝ≥0)
    (n : ℕ) (B : ControlProfile) : ℝ≥0 :=
  εQSDH n B + weakCmaConcreteSlack n

/-- Conditional intermediate concrete step for Weak-CMA (`Game.SuccWithin`; not a self-contained
concrete Weak-CMA security theorem or [BonehShoup2023], Section 13.1.1). Assumes caller-supplied
type-(iv) `WithinWeakControlResources` finite-control bounds directly on the constructed reduction
`qsdhAdversary P deg A` rather than lifting a control budget on `A` (`#4088`, `#5285`). -/
theorem weakCma_succWithin_of_reduction_le (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) {εQSDH : ℕ → ControlProfile → ℝ≥0}
    (hQSDH : Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
      (WithinQSDHControl P.toPairingGroupFamily) εQSDH) :
    Game.SuccWithin (weakCmaGame P setup)
      (WithinWeakControlResources P.toPairingGroupFamily deg setup)
      (weakCmaConcreteError εQSDH) := by
  intro n B A ⟨hbound, hctrl⟩
  have h1 := succProbability_weakCmaGame_le P deg setup A n hbound
  have h2 := hQSDH n B _ hctrl
  exact h1.trans (add_le_add h2 le_rfl)

/-- **Asymptotic Weak-CMA recovery from concrete finite-control `q`-SDH**: delegates to
`QSDHHard.weakCma` and `qsdhHard_of_controlWithin` when concrete `q`-SDH success against
`WithinQSDHControl P` is negligible along every polynomially bounded degree and step profile. -/
theorem weakCma_of_controlWithin (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {εQSDH : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hQSDH : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
        (WithinQSDHControl P.toPairingGroupFamily) (εQSDH deg))
    (hneg : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εQSDH deg n B)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    WeakCMA P setup :=
  QSDHHard.weakCma P setup (qsdhHard_of_controlWithin hQSDH hneg) hsetup

/-! ### Full Boneh–Boyen concrete `(t, q, ε)`, `(t, ε)`, and finite-control reductions -/

/-- Encoded input-length envelope passed to `FullForger` given group-parameter encoding length
`≤ LD`, `G₀` element encoding length `≤ LE₀`, and `G₁` element encoding length `≤ LE₁`. -/
@[expose] def fullForgerInputLen (n LD LE₀ LE₁ : ℕ) : ℕ :=
  2 * n + 1 + (2 * LD + 1 + (2 * LE₀ + 1 + (2 * LE₁ + 1 + LE₁)))

private theorem length_fullForgerInput_le (P : PairingGroupFamily) (n : ℕ) {LD LE₀ LE₁ : ℕ}
    {d : P.G₀.Desc} {g₀ : P.G₀.Carrier d} {u v : P.G₁.Carrier d}
    (hd : (P.G₀.encDesc d).length ≤ LD) (hg₀ : (P.G₀.encode d g₀).length ≤ LE₀)
    (hu : (P.G₁.encode d u).length ≤ LE₁) (hv : (P.G₁.encode d v).length ≤ LE₁) :
    (encProd encUnary (encFullPublicKeyWord P)
      (n, ⟨d, P.G₀.encode d g₀, P.G₁.encode d u, P.G₁.encode d v⟩)).length ≤
      fullForgerInputLen n LD LE₀ LE₁ := by
  dsimp only [fullForgerInputLen]
  enc_len [encFullPublicKeyWord_apply]

/-- Concrete statistical slack for `fullSufCmaWordGame` and `fullEufCmaWordGame` at query cap `qₛ`,
expected inverse group order `invOrderExp = (∑' d, setup n d * (order d)⁻¹).toNNReal`, and
security parameter `n`: `(4 * qₛ) * invOrderExp + (3 * qₛ + 7) / 2 ^ n`. -/
@[expose] noncomputable def fullCmaConcreteSlack (qₛ : ℕ) (invOrderExp : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ((4 * qₛ : ℕ) : ℝ≥0) * invOrderExp + ((3 * qₛ + 7 : ℕ) : ℝ≥0) / 2 ^ n

/-- Concrete `< 1` regime criterion for `fullCmaConcreteSlack`: if `invOrderExp ≤ invDenom⁻¹` with
`8 * qₛ < invDenom` and `2 * (3 * qₛ + 7) < 2 ^ n`, then
`fullCmaConcreteSlack qₛ invOrderExp n < 1`. -/
theorem fullCmaConcreteSlack_lt_one {qₛ invDenom n : ℕ} {invOrderExp : ℝ≥0}
    (hinv : invOrderExp ≤ (invDenom : ℝ≥0)⁻¹)
    (hq : 8 * qₛ < invDenom) (hn : 2 * (3 * qₛ + 7) < 2 ^ n) :
    fullCmaConcreteSlack qₛ invOrderExp n < 1 := by
  unfold fullCmaConcreteSlack
  have hinvPos : 0 < invDenom := by omega
  have h1 : ((4 * qₛ : ℕ) : ℝ≥0) * invOrderExp < (1 / 2 : ℝ≥0) := by
    refine (mul_le_mul_of_nonneg_left hinv zero_le).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ≥0) < invDenom)]
    calc
      ((4 * qₛ : ℕ) : ℝ≥0) < (1 / 2 : ℝ≥0) * (invDenom : ℝ≥0) := by
        rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
        exact_mod_cast (by omega : 4 * qₛ * 2 < invDenom)
      _ = (1 / 2 : ℝ≥0) * invDenom := rfl
  have h2 : ((3 * qₛ + 7 : ℕ) : ℝ≥0) / 2 ^ n < (1 / 2 : ℝ≥0) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ n), one_div, ← div_eq_inv_mul,
      lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
    exact_mod_cast (by omega : (3 * qₛ + 7) * 2 < 2 ^ n)
  calc
    ((4 * qₛ : ℕ) : ℝ≥0) * invOrderExp + ((3 * qₛ + 7 : ℕ) : ℝ≥0) / 2 ^ n <
        (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) := add_lt_add h1 h2
    _ = 1 := by norm_num

/-- Degree/query-cap instantiation of `succProbability_fullSufCmaWordGame_le` from any
length-indexed query bound `qₐ` via `fullForgerInputLen`: tracks the explicit signing-query cap
`Qₛ` without existential schedule unpacking (this does not bound the running time of
`fullType1QSDHAdversary` or `fullType2QSDHAdversary`). -/
theorem succProbability_fullSufCmaWordGame_le_of_queryBounded
    (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) {LD LE₀ LE₁ : ℕ} {qₐ : ℕ → ℕ}
    (hGroup : ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ LE₀) ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁))
    (hA : ∀ x : ℕ × FullPublicKeyWord P.toPairingGroupFamily,
      (A x.1 x.2).IsQueryBounded
        (qₐ (encProd encUnary (encFullPublicKeyWord P.toPairingGroupFamily) x).length))
    (hdeg : stepEnvelope qₐ (fullForgerInputLen n LD LE₀ LE₁) ≤ deg n) :
    let Qₛ := fun _ : ℕ => stepEnvelope qₐ (fullForgerInputLen n LD LE₀ LE₁)
    Game.succProbability (fullSufCmaWordGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType1QSDHAdversary P.toPairingGroupFamily Qₛ A) n) +
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType2QSDHAdversary P Qₛ A) n) +
      fullCmaConcreteSlack (Qₛ n)
        (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal n := by
  intro Qₛ
  have hqb : ∀ d ∈ (setup n).support, ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded
        (Qₛ n) := by
    intro d hd pk
    obtain ⟨hdLen, hE₀, hE₁⟩ := hGroup d hd
    have hlen := length_fullForgerInput_le P.toPairingGroupFamily n hdLen
      (hE₀ pk.g₀') (hE₁ pk.u) (hE₁ pk.v)
    exact (hA (n, ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩)).mono
      (le_stepEnvelope qₐ hlen)
  simpa only [fullCmaConcreteSlack, add_assoc] using
    succProbability_fullSufCmaWordGame_le P deg Qₛ setup A n hdeg hqb

/-- Degree/query-cap instantiation of `succProbability_fullSufCmaWordGame_le` deriving the
signing-query cap `Qₛ := stepEnvelope tₐ (fullForgerInputLen n LD LE₀ LE₁)` from
`ComputesOracleInTimeOn.isQueryBounded` (this does not bound the running time of
`fullType1QSDHAdversary` or `fullType2QSDHAdversary`). -/
theorem succProbability_fullSufCmaWordGame_le_of_computesOracleInTimeOn
    (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) {LD LE₀ LE₁ : ℕ} {tₐ : ℕ → ℕ}
    (hGroup : ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ LD ∧
        (∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ LE₀) ∧
        (∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ LE₁))
    (hA : ComputesOracleInTimeOn
      (encProd encUnary (encFullPublicKeyWord P.toPairingGroupFamily))
      (encProd encNat encFullSigWord)
      (fun x => tₐ (encProd encUnary (encFullPublicKeyWord P.toPairingGroupFamily) x).length)
      (fun input => A input.1 input.2))
    (hdeg : stepEnvelope tₐ (fullForgerInputLen n LD LE₀ LE₁) ≤ deg n) :
    let Qₛ := fun _ : ℕ => stepEnvelope tₐ (fullForgerInputLen n LD LE₀ LE₁)
    Game.succProbability (fullSufCmaWordGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType1QSDHAdversary P.toPairingGroupFamily Qₛ A) n) +
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (fullType2QSDHAdversary P Qₛ A) n) +
      fullCmaConcreteSlack (Qₛ n)
        (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal n :=
  succProbability_fullSufCmaWordGame_le_of_queryBounded
    P deg setup A n hGroup (fun _ => hA.isQueryBounded _) hdeg

/-- Type-(iv) caller-supplied reduction-side finite-control admissibility predicate for an adaptive
`FullForger` relative to query bound `qₛ` and `ControlProfile` `B`: requires `A` to be
`qₛ n`-query-bounded on supported canonical keys and assumes `WithinQSDHControl` directly on both
constructed reductions `fullType1QSDHAdversary` and `fullType2QSDHAdversary` (`#4088`, `#5285`). -/
@[expose] def WithinFullControlResources (P : DecodablePairingGroupFamily) (qₛ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) (B : ControlProfile)
    (A : FullForger P.toPairingGroupFamily) : Prop :=
  (∀ d ∈ (setup n).support, ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded
        (qₛ n)) ∧
    WithinQSDHControl P.toPairingGroupFamily n B
      (fullType1QSDHAdversary P.toPairingGroupFamily qₛ A) ∧
    WithinQSDHControl P.toPairingGroupFamily n B (fullType2QSDHAdversary P qₛ A)

/-- Concrete Full Boneh–Boyen error bound from a `q`-SDH error surface `εQSDH` and setup law
`setup`: `2 * εQSDH n B + fullCmaConcreteSlack (qₛ n) invOrderExp n`. -/
@[expose] noncomputable def fullCmaConcreteError (P : PairingGroupFamily) (qₛ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (εQSDH : ℕ → ControlProfile → ℝ≥0)
    (n : ℕ) (B : ControlProfile) : ℝ≥0 :=
  2 * εQSDH n B +
    fullCmaConcreteSlack (qₛ n)
      (∑' d : P.G₀.Desc, setup n d * ((P.G₀.order d : ℝ≥0∞)⁻¹)).toNNReal n

/-- Conditional intermediate concrete step for Full `sEUF-CMA` (`Game.SuccWithin`; not a
self-contained concrete Boneh–Boyen security theorem or [BonehShoup2023], Section 13.1.1). Assumes
caller-supplied type-(iv) `WithinFullControlResources` finite-control bounds directly on
`fullType1QSDHAdversary` and `fullType2QSDHAdversary` rather than lifting a control budget on `A`
(`#4088`, `#5285`). -/
theorem fullSufCma_succWithin_of_reduction_le (P : DecodablePairingGroupFamily) (deg qₛ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) {εQSDH : ℕ → ControlProfile → ℝ≥0}
    (hqdeg : ∀ n, qₛ n ≤ deg n)
    (hQSDH : Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
      (WithinQSDHControl P.toPairingGroupFamily) εQSDH) :
    Game.SuccWithin (fullSufCmaWordGame P setup) (WithinFullControlResources P qₛ setup)
      (fullCmaConcreteError P.toPairingGroupFamily qₛ setup εQSDH) := by
  intro n B A ⟨hqb, hc1, hc2⟩
  refine (succProbability_fullSufCmaWordGame_le P deg qₛ setup A n (hqdeg n) hqb).trans ?_
  have hq1 := hQSDH n B _ hc1
  have hq2 := hQSDH n B _ hc2
  dsimp only [fullCmaConcreteError, fullCmaConcreteSlack]
  rw [two_mul, add_assoc (Game.succProbability _ + _)]
  gcongr

/-- Conditional intermediate concrete step for Full `EUF-CMA` (`Game.SuccWithin`; not a
self-contained concrete Boneh–Boyen security theorem or [BonehShoup2023], Section 13.1.1). Assumes
caller-supplied type-(iv) `WithinFullControlResources` finite-control bounds directly on
`fullType1QSDHAdversary` and `fullType2QSDHAdversary` rather than lifting a control budget on `A`
(`#4088`, `#5285`). -/
theorem fullEufCma_succWithin_of_reduction_le (P : DecodablePairingGroupFamily) (deg qₛ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) {εQSDH : ℕ → ControlProfile → ℝ≥0}
    (hqdeg : ∀ n, qₛ n ≤ deg n)
    (hQSDH : Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
      (WithinQSDHControl P.toPairingGroupFamily) εQSDH) :
    Game.SuccWithin (fullEufCmaWordGame P setup) (WithinFullControlResources P qₛ setup)
      (fullCmaConcreteError P.toPairingGroupFamily qₛ setup εQSDH) :=
  fun n B A hw => (succProbability_fullEufCmaWordGame_le_sufCma P setup A n).trans
    (fullSufCma_succWithin_of_reduction_le P deg qₛ setup hqdeg hQSDH n B A hw)

/-- Every uniform strict oracle-PPT `FullForger` and polynomial-time query schedule `qₛ` yield one
polynomially bounded finite-control `ControlProfile` covering both `fullType1QSDHAdversary` and
`fullType2QSDHAdversary` across all `n`. -/
theorem exists_withinQSDHControl_fullTypeQSDHAdversary (P : DecodablePairingGroupFamily)
    {qₛ : ℕ → ℕ} (hqₛ : ComputableInPolyTime qₛ encUnary encUnary)
    {A : FullForger P.toPairingGroupFamily} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n,
        WithinQSDHControl P.toPairingGroupFamily n B
          (fullType1QSDHAdversary P.toPairingGroupFamily qₛ A) ∧
        WithinQSDHControl P.toPairingGroupFamily n B (fullType2QSDHAdversary P qₛ A) := by
  obtain ⟨b₁, hb₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_fullType1QSDHAdversary P.toPairingGroupFamily hqₛ hA)
  obtain ⟨b₂, hb₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_fullType2QSDHAdversary P hqₛ hA)
  let B : ControlProfile :=
    ⟨max b₁.tapes b₂.tapes, max b₁.states b₂.states, fun m => b₁.profile m + b₂.profile m⟩
  refine ⟨B, hb₁.add hb₂, fun n => ⟨?_, ?_⟩⟩
  · exact (hw₁ n).mono (le_max_left _ _) (le_max_left _ _) fun _ => Nat.le_add_right _ _
  · exact (hw₂ n).mono (le_max_right _ _) (le_max_right _ _) fun _ => Nat.le_add_left _ _

/-- **Asymptotic Full `sEUF-CMA` recovery from concrete finite-control `q`-SDH**: delegates to
`QSDHHard.fullSufCma` and `qsdhHard_of_controlWithin`. -/
theorem fullSufCma_of_controlWithin (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {εQSDH : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hQSDH : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
        (WithinQSDHControl P.toPairingGroupFamily) (εQSDH deg))
    (hneg : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εQSDH deg n B)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    FullSUFCMA P setup :=
  QSDHHard.fullSufCma P setup (qsdhHard_of_controlWithin hQSDH hneg) hsetup

/-- **Asymptotic Full `EUF-CMA` recovery from concrete finite-control `q`-SDH**: delegates to
`QSDHHard.fullEufCma` and `qsdhHard_of_controlWithin`. -/
theorem fullEufCma_of_controlWithin (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {εQSDH : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hQSDH : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
        (WithinQSDHControl P.toPairingGroupFamily) (εQSDH deg))
    (hneg : ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εQSDH deg n B)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    FullEUFCMA P setup :=
  QSDHHard.fullEufCma P setup (qsdhHard_of_controlWithin hQSDH hneg) hsetup

/-! ### `0`-query uniform strict-PPT `G₁` exponent-decoding refutation witnesses -/

/-- A `0`-message uniform strict-PPT Weak Boneh–Boyen forger exploiting any deterministic `G₁`
exponent extractor `decodeG1Exp`: commits to `[]`, recovers `x` from `pk.uWord`, sets
`mStar = (q - x % q + 1) % q` so `x + mStar = 1 (mod q)`, and outputs `(mStar, pk.g₀Word)`. -/
@[expose] def weakZeroQueryDLogForger (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : WeakForger P where
  State := List Bool
  encState := encBits
  commit _ _ := pure ([], [])
  forge _ pk _ _ :=
    let q := P.G₀.order pk.desc
    let x := decodeG1Exp (pk.desc, pk.uWord)
    let mStar := (q - x % q + 1) % q
    pure (mStar, pk.g₀Word)

/-- `weakZeroQueryDLogForger` is uniformly strict PPT whenever `decodeG1Exp` is computable in
polynomial time. -/
theorem isPPT_weakZeroQueryDLogForger (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (weakZeroQueryDLogForger P decodeG1Exp).IsPPT := by
  refine ⟨by realize_ppt [weakZeroQueryDLogForger], ?_⟩
  realize_ppt [weakZeroQueryDLogForger]

private theorem verify_zeroQueryDLog_scalar {q : ℕ} (hq : q.Prime) (xNat x : ℕ)
    (hx : (xNat : ZMod q) = (x : ZMod q)) :
    (x : ZMod q) + (((q - xNat % q + 1) % q : ℕ) : ZMod q) = 1 := by
  have hlt : xNat % q < q := Nat.mod_lt _ hq.pos
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_mod,
    Nat.cast_one, ← hx]
  ring

/-- `weakZeroQueryDLogForger` wins `weakCmaGame` with exact law `PMF.pure true` (`0` messages). -/
theorem weakCmaGame_weakZeroQueryDLogForger_eq_pure_true (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ) :
    weakCmaGame P setup (weakZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp) n =
      PMF.pure true := by
  simp only [weakCmaGame, weakZeroQueryDLogForger, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  obtain ⟨hpkd, -, -, -, hg₀, hu⟩ := mem_support_weakKeyGen P.toPairingGroupFamily n d hkeys
  rcases pk with ⟨d', g₀W, uW⟩
  dsimp only at hpkd hg₀ hu
  subst d' g₀W uW
  have hq : (P.G₀.order d).Prime := P.G₀.prime_order d
  let q := P.G₀.order d
  let xNat := decodeG1Exp (d, P.G₁.encode d ((sk.xNat : ZMod q) • P.G₁.generator d))
  let mStar := (q - xNat % q + 1) % q
  have hxm : (sk.xNat : ZMod q) + (mStar : ZMod q) = 1 :=
    verify_zeroQueryDLog_scalar hq xNat sk.xNat (hExp d (sk.xNat : ZMod q))
  have hver : weakVerifyWord P ⟨d, P.G₀.encode d ((sk.αNat : ZMod q) • P.G₀.generator d),
      P.G₁.encode d ((sk.xNat : ZMod q) • P.G₁.generator d)⟩ mStar
      (P.G₀.encode d ((sk.αNat : ZMod q) • P.G₀.generator d)) = true := by
    rw [weakVerifyWord_eq_true_iff]
    refine ⟨P.toDecodableG₀.isElem_encode d _, P.toDecodableG₀.isElem_encode d _, ?_⟩
    rw [P.G₁.smul_encode, P.G₁.add_encode, ← add_smul, hxm, one_smul]
  dsimp only [mStar, xNat, q] at hver
  exact congrArg PMF.pure hver

/-- Any concrete resource predicate `Within` admitting `weakZeroQueryDLogForger P decodeG1Exp`
at `(n, r)` cannot satisfy `Game.SuccWithin (weakCmaGame P setup) Within ε` below `1` when `G₁`
generator exponents are decodable by `decodeG1Exp`. -/
theorem not_weakCma_succWithin_of_zeroQueryDLog (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    {Resource : Type*} {Within : ℕ → Resource → WeakForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (weakZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (weakCmaGame P setup) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (weakZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp)
    hw ?_
  rw [weakCmaGame_weakZeroQueryDLogForger_eq_pure_true P setup hExp n]
  simpa [Game.succProbability] using hε

/-- Asymptotic `WeakCMA` refutation whenever `G₁` generator exponents are efficiently decodable. -/
theorem not_weakCma_of_zeroQueryDLog (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ WeakCMA P setup := by
  intro hWeak
  have hneg := hWeak _ (isPPT_weakZeroQueryDLogForger P.toPairingGroupFamily hExpPoly)
  simp only [weakCmaGame_weakZeroQueryDLogForger_eq_pure_true P setup hExp,
    Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hneg
  exact not_negligible_const (c := 1) one_ne_zero hneg

private def qsdhZeroQueryDLogAdversary (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : QSDHAdversary P :=
  fun _ inp =>
    let q := P.G₀.order inp.desc
    let x := decodeG1Exp (inp.desc, inp.uWord)
    pure ((q - x % q + 1) % q, P.G₀.encode inp.desc (P.G₀.generator inp.desc))

private theorem isPPT_qsdhZeroQueryDLogAdversary (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (qsdhZeroQueryDLogAdversary P decodeG1Exp).IsPPT := by
  rw [QSDHAdversary.IsPPT]
  realize_ppt [qsdhZeroQueryDLogAdversary]

/-- Asymptotic `QSDHHard` refutation whenever `G₁` generator exponents are efficiently decodable
(directly via `qsdhZeroQueryDLogAdversary`, without requiring `DecodablePairingGroupFamily` or a
polynomial-length setup hypothesis). -/
theorem not_qsdhHard_of_zeroQueryDLog (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ QSDHHard P setup := by
  intro hQSDH
  have hneg := hQSDH (fun _ => 0) (PolynomiallyBounded.const 0)
    (qsdhZeroQueryDLogAdversary P decodeG1Exp) (isPPT_qsdhZeroQueryDLogAdversary P hExpPoly)
  have hwin : ∀ n, qsdhGame P (fun _ => 0) setup
      (qsdhZeroQueryDLogAdversary P decodeG1Exp) n = PMF.pure true := fun n => by
    simp only [qsdhGame, qsdhZeroQueryDLogAdversary, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    have hq : (P.G₀.order d).Prime := P.G₀.prime_order d
    have : Fact (P.G₀.order d).Prime := ⟨hq⟩
    have hxm : x + (((P.G₀.order d -
        decodeG1Exp (d, P.G₁.encode d (x • P.G₁.generator d)) % P.G₀.order d + 1) %
        P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) = 1 := by
      simpa only [ZMod.natCast_zmod_val] using
        verify_zeroQueryDLog_scalar hq _ x.val
          (by simpa only [ZMod.natCast_zmod_val] using hExp d x)
    rw [hxm]
    simp
  simp only [hwin, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hneg
  exact not_negligible_const (c := 1) one_ne_zero hneg

/-- A `0`-query uniform strict-PPT adaptive `FullForger` exploiting any deterministic `G₁` exponent
extractor `decodeG1Exp`: recovers `x` from `pk.uWord`, sets `mStar = (q - x % q + 1) % q`, and
outputs `(mStar, ⟨pk.g₀Word, 0⟩)`. -/
@[expose] def fullZeroQueryDLogForger (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : FullForger P :=
  fun _ pk =>
    let q := P.G₀.order pk.desc
    let x := decodeG1Exp (pk.desc, pk.uWord)
    let mStar := (q - x % q + 1) % q
    pure (mStar, ⟨pk.g₀Word, 0⟩)

/-- `fullZeroQueryDLogForger` makes `0` signing queries on every input. -/
theorem isQueryBounded_fullZeroQueryDLogForger (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) (n : ℕ) (pk : FullPublicKeyWord P) :
    (fullZeroQueryDLogForger P decodeG1Exp n pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `fullZeroQueryDLogForger` is uniformly strict oracle PPT whenever `decodeG1Exp` is computable
in polynomial time. -/
theorem isPPT_fullZeroQueryDLogForger (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (fullZeroQueryDLogForger P decodeG1Exp).IsPPT := by
  rw [FullForger.IsPPT]
  realize_ppt [fullZeroQueryDLogForger]

private theorem fullVerifyWord_zeroQueryDLog (P : DecodablePairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ) (d : P.G₀.Desc) {pk : FullPublicKeyWord P.toPairingGroupFamily}
    {sk : FullSecretKeyWord P.toPairingGroupFamily}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (fullKeyGenWord P.toPairingGroupFamily n d)).support) :
    let q := P.G₀.order pk.desc
    let x := decodeG1Exp (pk.desc, pk.uWord)
    let mStar := (q - x % q + 1) % q
    fullVerifyWord P pk mStar ⟨pk.g₀Word, 0⟩ = true := by
  supp_cases hkeys [fullKeyGenWord] with ⟨γ, -, x, -, y, -, rfl, rfl⟩
  have hq : (P.G₀.order d).Prime := P.G₀.prime_order d
  let q := P.G₀.order d
  let xNat := decodeG1Exp (d, P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d)))
  let mStar := (q - xNat % q + 1) % q
  have hxEq : xNat = decodeG1Exp (d, P.G₁.encode d ((x : ZMod q) • P.G₁.generator d)) := by
    dsimp only [xNat]
    rw [P.G₁.smul_encode]
  have hxm : (x : ZMod q) + (mStar : ZMod q) = 1 :=
    verify_zeroQueryDLog_scalar hq xNat x (hxEq ▸ hExp d (x : ZMod q))
  have he0 : P.isElem₀ (d, P.G₀.encode d ((γ : ZMod q) • P.G₀.generator d)) = true :=
    P.toDecodableG₀.isElem_encode d _
  dsimp only [mStar] at hxm
  rw [hxEq] at hxm
  dsimp only [q] at hxm
  dsimp only
  simp only [fullVerifyWord, hq.pos, decide_true, P.G₀.smul_encode, he0, P.G₁.smul_encode,
    P.G₁.add_encode, Bool.true_and, Nat.cast_zero, zero_smul, add_zero]
  rw [← add_smul, hxm, one_smul, beq_self_eq_true]

/-- `fullZeroQueryDLogForger` wins `fullEufCmaWordGame` with exact law `PMF.pure true`. -/
theorem fullEufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ) :
    fullEufCmaWordGame P setup (fullZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp) n =
      PMF.pure true := by
  simp only [fullEufCmaWordGame, fullZeroQueryDLogForger,
    ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  simp [fullVerifyWord_zeroQueryDLog P hExp n d hkeys]

/-- `fullZeroQueryDLogForger` wins `fullSufCmaWordGame` with exact law `PMF.pure true`. -/
theorem fullSufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (n : ℕ) :
    fullSufCmaWordGame P setup (fullZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp) n =
      PMF.pure true := by
  simp only [fullSufCmaWordGame, fullSufCmaWordGameAt, fullZeroQueryDLogForger,
    ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  simp [fullVerifyWord_zeroQueryDLog P hExp n d hkeys]

/-- Any concrete resource predicate `Within` admitting `fullZeroQueryDLogForger P decodeG1Exp`
at `(n, r)` cannot satisfy `Game.SuccWithin (fullEufCmaWordGame P setup) Within ε` below `1` when
`G₁` generator exponents are decodable by `decodeG1Exp`. -/
theorem not_fullEufCma_succWithin_of_zeroQueryDLog (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    {Resource : Type*} {Within : ℕ → Resource → FullForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (fullZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fullEufCmaWordGame P setup) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (fullZeroQueryDLogForger P.toPairingGroupFamily decodeG1Exp)
    hw ?_
  rw [fullEufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true P setup hExp n]
  simpa [Game.succProbability] using hε

/-- Asymptotic `FullEUFCMA` refutation whenever `G₁` generator exponents are efficiently decodable
(which also rules out `FullSUFCMA` via `succProbability_fullEufCmaWordGame_le_sufCma`). -/
theorem not_fullEufCma_of_zeroQueryDLog (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ FullEUFCMA P setup := by
  intro hFull
  have hneg := hFull _ (isPPT_fullZeroQueryDLogForger P.toPairingGroupFamily hExpPoly)
  simp only [fullEufCmaWordGame_fullZeroQueryDLogForger_eq_pure_true P setup hExp,
    Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hneg
  exact not_negligible_const (c := 1) one_ne_zero hneg

end Cslib.Crypto.BonehBoyenSig
