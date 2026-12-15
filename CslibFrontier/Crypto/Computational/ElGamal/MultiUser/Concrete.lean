/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and sharpness witnesses for batch multi-user ElGamal

Provides resource-indexed finite-control concrete security bounds (`Game.IndistinguishableWithin`)
and matching concrete refutation witnesses for two-parameter $(n, m)$ Multi-DDH (I) and executable
`ProbComp` batch multi-user, multi-challenge group-element ElGamal over
`PrimeOrderGroupFamily` / `DecodablePrimeOrderGroupFamily`
(`CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH` and
`CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch`, `#4088`, `#5285`, `#11120`):

* **Finite-control Multi-DDH (`WithinMultiDDHControl`, `multiDDH_of_controlWithin`,
  `exists_withinControlProfile_multiDDHToDDHDistinguisher`, `multiDDHControlWithin_of_ddh`)**:
  tracks finite work-tape counts, control-state cardinalities, and step schedules (`ControlProfile`)
  for `MultiDDHDistinguisher`s, transfers any concrete `WithinDDHControl` bound to
  `WithinMultiDDHControl` via `ControlTime.exists_withinControlProfile_samplePrepare`, and recovers
  uniform strict-PPT `PrimeOrderGroupFamily.MultiDDH`.
* **Finite-control batch multi-user ElGamal IND-CPA (`WithinMultiUserBatchControl`,
  `multiUserBatchProb_of_controlWithin`, `exists_withinControlProfile_batchToMultiDDH`,
  `multiUserBatchProbControlWithin_of_multiDDH`, `multiUserBatchProbControlWithin_of_ddh`,
  `multiUserBatchProb_indcpa_of_ddhControlWithin`)**: reuses `Encryption.StageControlProfile`
  for two-stage `MultiUserBatchAdversary` attackers, gives adversary-independent two-stage wrapper
  overheads for `batchToMultiDDH` (uniform across challenge bits), proves tight factor-`2` concrete
  transfers from `multiUserBatchProbGame` to `WithinMultiDDHControl` and `WithinDDHControl` with
  zero `users n * challenges n` hybrid loss, establishes explicit `< 1` regime criteria
  (`batchConcreteErr_lt_one`, `multiUserBatchProb_concrete_lt_one`), and recovers uniform
  strict-PPT IND-CPA.
* **Sharpness and refutation witnesses (`multiDDHZeroBlockDistinguisher`,
  `batchZeroExpAdversary`)**:
  - `multiDDHZeroBlockDistinguisher` detects `(u = 0, w = 0)` on the first secret block, achieving
    advantage `((F.order (d n) : ℝ≥0) - 1) / (F.order (d n) : ℝ≥0) ^ 2` for deterministic group
    schedules when `1 ≤ secretCount n` and `1 ≤ pairCount n`, refuting tighter
    `WithinMultiDDHControl` bounds and asymptotic `MultiDDH` for bounded-order group schedules.
  - `batchZeroExpAdversary` detects zero key or ephemeral exponents (`u₀ = 0` or `v₀ = 0`) on
    one challenge query `[0, g]`, achieving advantage at least `(F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n`
    for any schedule `d` with `1 ≤ users n` and `1 ≤ challenges n`, refuting tighter
    `WithinMultiUserBatchControl` bounds and asymptotic batch multi-user IND-CPA on bounded-order
    group schedules.

## Scope

* Focuses on finite-control resource accounting for `MultiDDH` and the closed two-stage batch
  multi-user ElGamal game `multiUserBatchProbGame` over `DecodablePrimeOrderGroupFamily`
  (adaptive LR-oracle bounds remain in
  `CslibFrontier/Crypto/Computational/ElGamal/MultiUser.lean`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinMultiDDHControl`: finite-control `ControlProfile`
  admissibility predicate on `MultiDDHDistinguisher`s.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WithinMultiUserBatchControl`: finite-control
  `StageControlProfile` admissibility predicate on `MultiUserBatchAdversary` attackers.
* `Cslib.Crypto.PrimeOrderGroupFamily.batchConcreteErr`: additive inverse-order and fair-coin
  sampling error incurred by the tight batch reduction to `DDH`.
* `Cslib.Crypto.PrimeOrderGroupFamily.multiDDHZeroBlockDistinguisher`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchZeroExpAdversary`: zero-exponent sharpness and
  refutation attackers for `MultiDDH` and `multiUserBatchProbGame`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.multiDDH_of_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_multiDDHToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.multiDDHControlWithin_of_ddh`: finite-control Multi-DDH (I)
  transfer from `DDH` and asymptotic recovery.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProb_of_controlWithin`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_withinControlProfile_batchToMultiDDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbControlWithin_of_multiDDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbControlWithin_of_ddh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProb_indcpa_of_ddhControlWithin`:
  finite-control batch multi-user ElGamal IND-CPA transfers to `MultiDDH` and `DDH` and asymptotic
  recovery.
* `Cslib.Crypto.PrimeOrderGroupFamily.batchConcreteErr_lt_one`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProb_concrete_lt_one`: explicit
  non-trivial `< 1` concrete advantage regime criteria.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_multiDDHControlWithin_zeroBlock`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_multiDDH_of_order_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_multiUserBatchProbControlWithin_zeroExp`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_indcpa_multiUserBatchProb_of_order_le`:
  concrete `Game.IndistinguishableWithin.not_of_lt` and asymptotic bounded-order refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.11 (Exercise 10.11, p. 426), Section 11.5 (Exercise 11.5(a), p. 459; Exercise 11.11,
  pp. 461–462).
* [M. Bellare, A. Boldyreva, S. Micali, *Public-Key Encryption in a Multi-User Setting: Security
  Proofs and Improvements*, EUROCRYPT 2000][BellareBoldyrevaMicali2000].
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Encryption Game Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace PrimeOrderGroupFamily

/-! ### Finite-control Multi-DDH bounds -/

section MultiDDHControl

/-- A `MultiDDHDistinguisher` over `F` runs within finite-control profile `B` on
`F.encMultiDDHInput`. -/
abbrev WithinMultiDDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : F.MultiDDHDistinguisher) : Prop :=
  WithinControlProfile F.encMultiDDHInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.blocks

/-- Recover asymptotic `PrimeOrderGroupFamily.MultiDDH` from finite-control concrete
`WithinMultiDDHControl` bounds that are negligible for every polynomially bounded step profile. -/
theorem multiDDH_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {secretCount pairCount : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hMDDH : Game.IndistinguishableWithin (F.multiDDHRealGame setup secretCount pairCount)
      (F.multiDDHRandomGame setup secretCount pairCount) (WithinMultiDDHControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.MultiDDH setup secretCount pairCount := by
  intro distinguisher hD
  rw [MultiDDHDistinguisher.isPPT_iff] at hD
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg B hB) fun n => hMDDH n B distinguisher (hw n)

/-- Explicit adversary-independent finite-control lift for `F.multiDDHToDDHDistinguisher`:
fixed overheads `(kGlue, sGlue, c, d)` depending only on `(secretCount, pairCount)` lift every
`WithinMultiDDHControl` distinguisher to `WithinDDHControl F`. -/
theorem exists_withinControlProfile_multiDDHToDDHDistinguisher (F : PrimeOrderGroupFamily)
    {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : F.MultiDDHDistinguisher),
        WithinMultiDDHControl F n B distinguisher →
        WithinDDHControl F n (samplePrepareControlProfile kGlue sGlue c d B)
          (F.multiDDHToDDHDistinguisher secretCount pairCount distinguisher) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_samplePrepare (F.isPPTOn_sampleMultiDDHInput hsecret hpair)
      (ComputableInPolyTime.snd F.encDDHInput F.encMultiDDHInput)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B distinguisher hD => ?_⟩
  exact (hwrap n B _ hD).congr fun x => by
    simp only [multiDDHToDDHDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]

/-- **Finite-control concrete Multi-DDH (I) transfer from `WithinDDHControl`** (formal
finite-control analogue of [BonehShoup2023], Exercise 10.11, p. 426). -/
theorem multiDDHControlWithin_of_ddh (F : PrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} {secretCount pairCount : ℕ → ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin (F.multiDDHRealGame setup secretCount pairCount)
        (F.multiDDHRandomGame setup secretCount pairCount) (WithinMultiDDHControl F)
        fun n B =>
          ε n (samplePrepareControlProfile kGlue sGlue c d B) +
            (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
            (2 * secretCount n * (1 + 2 * pairCount n) : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    F.exists_withinControlProfile_multiDDHToDDHDistinguisher hsecret hpair
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B distinguisher hD => ?_⟩
  refine (F.advantage_multiDDHGame_le setup secretCount pairCount distinguisher n).trans ?_
  exact add_le_add
    (add_le_add (hDDH n _ _ (htime n B distinguisher hD)) le_rfl) le_rfl

end MultiDDHControl

/-! ### Batch reduction additive error regime -/

section BatchErr

/-- Total concrete inverse-order and fair-coin sampling error incurred by reducing executable
`multiUserBatchProbGame` (with deterministic group schedule `desc`, `u` users, `q` challenges) to
single-instance `DDH`. -/
@[expose] noncomputable def batchConcreteErr (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (u q n : ℕ) : ℝ≥0 :=
  2 * ((F.order desc : ℝ≥0)⁻¹ + (2 * u * (1 + 2 * q) : ℝ≥0) / 2 ^ n) +
    2 * ((u + q : ℝ≥0) / 2 ^ n)

/-- Explicit `< 1` regime criterion for `batchConcreteErr`: any group of prime order `≥ 3` together
with `12 * u * (1 + 2 * q) + 6 * (u + q) < 2 ^ n` keeps the total reduction sampling error strictly
below `1`. -/
theorem batchConcreteErr_lt_one (F : PrimeOrderGroupFamily) {desc : F.Desc} {u q n : ℕ}
    (hord : 3 ≤ F.order desc) (hn : 12 * u * (1 + 2 * q) + 6 * (u + q) < 2 ^ n) :
    batchConcreteErr F desc u q n < 1 := by
  have hqpos : (0 : ℝ≥0) < F.order desc := Nat.cast_pos.mpr (by omega)
  have hord_le : (2 : ℝ≥0) * (F.order desc : ℝ≥0)⁻¹ ≤ 2 / 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ≥0) < 3)]
    exact_mod_cast (by omega : 2 * 3 ≤ 2 * F.order desc)
  have hpow : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
  have hsamp_lt :
      2 * ((2 * u * (1 + 2 * q) : ℝ≥0) / 2 ^ n) + 2 * ((u + q : ℝ≥0) / 2 ^ n) < 1 / 3 := by
    have hnum_nat : 3 * (4 * u * (1 + 2 * q) + 2 * (u + q)) < 2 ^ n := by
      calc 3 * (4 * u * (1 + 2 * q) + 2 * (u + q))
          = 12 * u * (1 + 2 * q) + 6 * (u + q) := by ring
        _ < 2 ^ n := hn
    have hnum : (3 : ℝ≥0) * (4 * u * (1 + 2 * q) + 2 * (u + q)) < 2 ^ n := by
      exact_mod_cast hnum_nat
    have hdiv : (4 * u * (1 + 2 * q) + 2 * (u + q) : ℝ≥0) / 2 ^ n < 1 / 3 := by
      rw [div_lt_div_iff₀ hpow (by norm_num : (0 : ℝ≥0) < 3)]
      simpa [mul_comm, one_mul] using hnum
    calc 2 * ((2 * u * (1 + 2 * q) : ℝ≥0) / 2 ^ n) + 2 * ((u + q : ℝ≥0) / 2 ^ n)
        = (4 * u * (1 + 2 * q) + 2 * (u + q) : ℝ≥0) / 2 ^ n := by ring
      _ < 1 / 3 := hdiv
  calc batchConcreteErr F desc u q n
      = 2 * (F.order desc : ℝ≥0)⁻¹ +
          (2 * ((2 * u * (1 + 2 * q) : ℝ≥0) / 2 ^ n) + 2 * ((u + q : ℝ≥0) / 2 ^ n)) := by
          simp only [batchConcreteErr]; ring
    _ < 2 / 3 + 1 / 3 := add_lt_add_of_le_of_lt hord_le hsamp_lt
    _ = 1 := by norm_num

end BatchErr

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

/-! ### Finite-control batch multi-user, multi-challenge ElGamal IND-CPA bounds -/

section BatchControl

/-- A two-stage `MultiUserBatchAdversary` over `F` satisfies finite-control `StageControlProfile`
`B` at security parameter `n` when `choose` runs within `B.choose` on `encMultiUserPKInput F` and
`guess` runs within `B.guess` on `encMultiUserGuessInput`. -/
@[expose] def WithinMultiUserBatchControl (F : PrimeOrderGroupFamily) (_n : ℕ)
    (B : StageControlProfile) (A : MultiUserBatchAdversary F) : Prop :=
  WithinControlProfile (encMultiUserPKInput F) encMultiUserChoiceOut _n B.choose
      (fun x => A.choose x.secParam x.groupParameters x.publicKeys) ∧
    WithinControlProfile encMultiUserGuessInput encBool _n B.guess
      (fun x => A.guess x.secParam x.advState x.ciphertexts)

/-- Recover uniform strict-PPT IND-CPA security for executable `multiUserBatchProbGame` from
finite-control `WithinMultiUserBatchControl` bounds whose error surface is negligible for every
polynomially bounded `StageControlProfile`. -/
theorem multiUserBatchProb_of_controlWithin {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {ε : ℕ → StageControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
      (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) := by
  intro A hA
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact negligible_of_le (hneg ⟨B₁, B₂⟩ hB₁ hB₂) fun n =>
    hconc n ⟨B₁, B₂⟩ A ⟨hw₁ n, hw₂ n⟩

private theorem exists_withinControlProfile_batchToMultiDDH_bit
    (F : DecodablePrimeOrderGroupFamily) {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
        (B : StageControlProfile),
        WithinMultiUserBatchControl F.toPrimeOrderGroupFamily n B A →
        WithinMultiDDHControl F.toPrimeOrderGroupFamily n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.batchToMultiDDH users challenges A bit) := by
  let encX := F.encMultiDDHInput
  let encC₁ := encMultiUserChoiceOut
  let encΓ := encFinEnum Unit
  let encPair := encProd encX encC₁
  let encIn₂ := encProd encPair encΓ
  let prep₁ : F.MultiDDHInput → MultiUserPKInput F.toPrimeOrderGroupFamily :=
    F.multiDDHPKInput
  let glue : F.MultiDDHInput × MultiUserChoiceOut → ProbComp Unit := fun _ => pure ()
  let toRawPair : (F.MultiDDHInput × MultiUserChoiceOut) × Unit →
      RawBatchPostIn F.toPrimeOrderGroupFamily :=
    fun w => ⟨rawMultiDDHInput F w.1.1, w.1.2⟩
  let prep₂ : (F.MultiDDHInput × MultiUserChoiceOut) × Unit → MultiUserGuessInput :=
    fun w => (F.batchPostChooseDet users challenges bit (toRawPair w)).2
  let post : ((F.MultiDDHInput × MultiUserChoiceOut) × Unit) × Bool → Bool :=
    fun w => (F.batchPostChooseDet users challenges bit (toRawPair w.1)).1 && w.2
  have hprep₁ := F.computableInPolyTime_multiDDHPKInput
  have hglue : IsPPTOn encPair encΓ glue := by realize_ppt [glue]
  have hdet := F.computableInPolyTime_batchPostChooseDet husers hchallenges bit
  have hrawPair : ComputableInPolyTime toRawPair encIn₂
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) := by
    have hr := (F.computableInPolyTime_rawMultiDDHInput).comp
      ((ComputableInPolyTime.fst encX encC₁).comp (ComputableInPolyTime.fst encPair encΓ))
    have hc := (ComputableInPolyTime.snd encX encC₁).comp
      (ComputableInPolyTime.fst encPair encΓ)
    exact encRawBatchPostIn_mk_polyTime F.toPrimeOrderGroupFamily hr hc
  have hprep₂ : ComputableInPolyTime prep₂ encIn₂ encMultiUserGuessInput :=
    (hdet.comp hrawPair).snd'
  have hpostL : ComputableInPolyTime
      (fun w : ((F.MultiDDHInput × MultiUserChoiceOut) × Unit) × Bool =>
        (F.batchPostChooseDet users challenges bit (toRawPair w.1)).1)
      (encProd encIn₂ encBool) encBool :=
    (hdet.comp (hrawPair.comp (ComputableInPolyTime.fst encIn₂ encBool))).fst'
  have hpost : ComputableInPolyTime post (encProd encIn₂ encBool) encBool :=
    ComputableInPolyTime.bool_and.comp (hpostL.prod (ComputableInPolyTime.snd encIn₂ encBool))
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_twoStage_controlTime hprep₁ hglue hprep₂ hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n A B hA => ?_⟩
  exact (hwrap n B _ _ hA.1 hA.2).congr fun x => by
    simp [batchToMultiDDH, rawMultiDDHInput, glue, toRawPair, prep₂, post, multiDDHPKInput,
      pmf_norm, PMF.map]

/-- Explicit adversary-independent finite-control lift for `F.batchToMultiDDH`: fixed
overheads `(kGlue, sGlue, c, d)` (depending only on `(users, challenges)`, uniform across `n`,
`A`, `B`, and `bit`) lift any `WithinMultiUserBatchControl` adversary to
`WithinMultiDDHControl`. -/
theorem exists_withinControlProfile_batchToMultiDDH (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
        (B : StageControlProfile) (bit : Bool),
        WithinMultiUserBatchControl F.toPrimeOrderGroupFamily n B A →
        WithinMultiDDHControl F.toPrimeOrderGroupFamily n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.batchToMultiDDH users challenges A bit) := by
  obtain ⟨k0, s0, c0, d0, hc0, hd0, h0⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH_bit husers hchallenges false
  obtain ⟨k1, s1, c1, d1, hc1, hd1, h1⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH_bit husers hchallenges true
  let kGlue := max k0 k1
  let sGlue := max s0 s1
  let c := max c0 c1
  let d := max d0 d1
  refine ⟨kGlue, sGlue, c, d, le_trans hc0 (le_max_left _ _), le_trans hd0 (le_max_left _ _),
    fun n A B bit hA => ?_⟩
  cases bit
  · exact (h0 n A B hA).mono
      (by simp only [twoStageWrapperControlProfile]; omega)
      (by simp only [twoStageWrapperControlProfile]; omega)
      fun _ => twoStageWrapperSteps_le (le_max_left _ _) (le_max_left _ _)
        (fun _ => le_rfl) (fun _ => le_rfl) _
  · exact (h1 n A B hA).mono
      (by simp only [twoStageWrapperControlProfile]; omega)
      (by simp only [twoStageWrapperControlProfile]; omega)
      fun _ => twoStageWrapperSteps_le (le_max_right _ _) (le_max_right _ _)
        (fun _ => le_rfl) (fun _ => le_rfl) _

/-- **Finite-control concrete batch multi-user ElGamal IND-CPA transfer to
`WithinMultiDDHControl`**: tight factor-`2` two-world reduction with zero `users n * challenges n`
hybrid loss and explicit fair-coin sampling error `2 * ((users n + challenges n : ℝ≥0) / 2 ^ n)`. -/
theorem multiUserBatchProbControlWithin_of_multiDDH (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hMDDH : Game.IndistinguishableWithin
      (F.multiDDHRealGame (PMF.pure ∘ d) users challenges)
      (F.multiDDHRandomGame (PMF.pure ∘ d) users challenges)
      (WithinMultiDDHControl F.toPrimeOrderGroupFamily) ε)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
        (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily)
        fun n B =>
          2 * ε n (twoStageWrapperControlProfile kGlue sGlue c dGlue B) +
            2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, htime⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH husers hchallenges
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun n B A hA => ?_⟩
  refine (F.advantage_multiUserBatchProbGame_le_multiDDH d users challenges A n).trans ?_
  refine add_le_add ?_ le_rfl
  rw [two_mul]
  exact add_le_add (hMDDH n _ _ (htime n A B false hA)) (hMDDH n _ _ (htime n A B true hA))

/-- **Finite-control concrete batch multi-user ElGamal IND-CPA transfer to `WithinDDHControl`**
(formal finite-control adaptation of [BonehShoup2023], Exercise 11.11, pp. 461–462, and
[BellareBoldyrevaMicali2000]): combines `batchToMultiDDH` and `multiDDHToDDHDistinguisher` with
fixed reduction overheads `(kGlue, sGlue, c, dGlue)` and `(kSamp, sSamp, cSamp, dSamp)`, yielding
factor `2` on `εDDH` and additive sampling/inverse-order loss `batchConcreteErr`. -/
theorem multiUserBatchProbControlWithin_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (PMF.pure ∘ d)) (F.ddhRandomGame (PMF.pure ∘ d))
      (WithinDDHControl F.toPrimeOrderGroupFamily) ε)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c dGlue kSamp sSamp cSamp dSamp : ℕ,
      1 ≤ c ∧ 1 ≤ dGlue ∧ 1 ≤ cSamp ∧ 1 ≤ dSamp ∧
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
        (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
        (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily)
        fun n B =>
          2 * ε n (samplePrepareControlProfile kSamp sSamp cSamp dSamp
            (twoStageWrapperControlProfile kGlue sGlue c dGlue B)) +
            batchConcreteErr F.toPrimeOrderGroupFamily (d n) (users n) (challenges n) n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hbatch⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH husers hchallenges
  obtain ⟨kSamp, sSamp, cSamp, dSamp, hcSamp, hdSamp, hsamp⟩ :=
    F.toPrimeOrderGroupFamily.exists_withinControlProfile_multiDDHToDDHDistinguisher
      husers hchallenges
  refine ⟨kGlue, sGlue, c, dGlue, kSamp, sSamp, cSamp, dSamp, hc, hdGlue, hcSamp, hdSamp,
    fun n B A hA => ?_⟩
  have hbound := F.advantage_multiUserBatchProbGame_le_ddh d users challenges A n
  have h0 := hDDH n _ _ (hsamp n _ _ (hbatch n A B false hA))
  have h1 := hDDH n _ _ (hsamp n _ _ (hbatch n A B true hA))
  refine hbound.trans ?_
  calc _ ≤ _ + _ +
          (2 * ((F.order (d n) : ℝ≥0)⁻¹ +
            (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n)) +
          2 * ((users n + challenges n : ℝ≥0) / 2 ^ n) :=
          add_le_add (add_le_add (add_le_add h0 h1) le_rfl) le_rfl
    _ = _ := by
          simp only [batchConcreteErr]
          ring

/-- Non-trivial `< 1` concrete advantage regime for `multiUserBatchProbControlWithin_of_ddh`:
under `3 ≤ F.order (d n)`,
`12 * users n * (1 + 2 * challenges n) + 6 * (users n + challenges n) < 2 ^ n`, and
`2 * εDDH + batchConcreteErr ... < 1`, the concrete advantage bound is strictly below `1`. -/
theorem multiUserBatchProb_concrete_lt_one (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {εDDH : ℝ≥0} {n : ℕ}
    (hord : 3 ≤ F.order (d n))
    (hn : 12 * users n * (1 + 2 * challenges n) + 6 * (users n + challenges n) < 2 ^ n)
    (hε : 2 * εDDH +
      batchConcreteErr F.toPrimeOrderGroupFamily (d n) (users n) (challenges n) n < 1) :
    let err := batchConcreteErr F.toPrimeOrderGroupFamily (d n) (users n) (challenges n) n
    err < 1 ∧ 2 * εDDH + err < 1 :=
  ⟨F.toPrimeOrderGroupFamily.batchConcreteErr_lt_one hord hn, hε⟩

/-- Recover uniform strict-PPT asymptotic IND-CPA security for executable `multiUserBatchProbGame`
directly from finite-control `WithinDDHControl` bounds whose error surface is negligible for every
polynomially bounded step profile. -/
theorem multiUserBatchProb_indcpa_of_ddhControlWithin (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (PMF.pure ∘ d)) (F.ddhRandomGame (PMF.pure ∘ d))
      (WithinDDHControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) := by
  have hDDH_asymp : F.DDH (PMF.pure ∘ d) := ddh_of_controlWithin hDDH hneg
  exact DDH.multiUserBatchProb_indcpa hDDH_asymp husers hchallenges

end BatchControl

end DecodablePrimeOrderGroupFamily

/-! ### Sharpness and refutation witnesses -/

namespace PrimeOrderGroupFamily

section Refutations

/-- Multi-DDH (I) distinguisher checking whether the first secret block `(u, (v, w) :: _)` has
`u = 0` and `w = 0`. In `multiDDHRealGame`, `w = (α₀ * β₀) • g` vanishes whenever `u = 0`,
whereas in `multiDDHRandomGame`, `w` vanishes independently with probability `(F.order d)⁻¹`. -/
@[expose] def multiDDHZeroBlockDistinguisher (F : PrimeOrderGroupFamily) :
    F.MultiDDHDistinguisher :=
  fun _ _ blocks =>
    pure <| !blocks.isEmpty && !(blocks.headD (0, [])).2.isEmpty &&
      decide ((blocks.headD (0, [])).1 = 0) &&
      decide (((blocks.headD (0, [])).2.headD (0, 0)).2 = 0)

/-- `multiDDHZeroBlockDistinguisher F` is uniform strict PPT. -/
theorem isPPT_multiDDHZeroBlockDistinguisher (F : PrimeOrderGroupFamily) :
    F.multiDDHZeroBlockDistinguisher.IsPPT := by
  rw [MultiDDHDistinguisher.isPPT_iff]
  let encRaw := encProd encUnary (encProd F.encDesc
    (encList (encProd encBits (encList (encProd encBits encBits)))))
  let toRaw : F.MultiDDHInput →
      ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) :=
    fun x => (x.secParam, x.groupParameters, x.blocks.map fun b =>
      (F.encode x.groupParameters b.1,
        b.2.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)))
  have htoRaw : ComputableInPolyTime toRaw F.encMultiDDHInput encRaw :=
    ComputableInPolyTime.of_eq fun x => by
      simp [toRaw, encRaw, F.encMultiDDHInput_apply, encProd_apply, F.encList_encMultiDDHBlock]
  let rawCheck : ℕ × F.Desc × List (List Bool × List (List Bool × List Bool)) → Bool :=
    fun r =>
      let z := F.encode r.2.1 0
      let b0 := r.2.2.headD ([], [])
      !r.2.2.isEmpty && !b0.2.isEmpty &&
        decide (b0.1 = z) && decide ((b0.2.headD ([], [])).2 = z)
  have hraw : ComputableInPolyTime rawCheck encRaw encBool := by
    polytime
  have hprog : ComputableInPolyTime (fun x => rawCheck (toRaw x)) F.encMultiDDHInput encBool :=
    hraw.comp htoRaw
  refine hprog.isPPTOn.congr fun x => congrArg PMF.pure ?_
  rcases x with ⟨n, d, blocks⟩
  rcases blocks with _ | ⟨⟨u, pairs⟩, tl⟩
  · dsimp only [multiDDHZeroBlockDistinguisher, rawCheck, toRaw]
    simp
  · rcases pairs with _ | ⟨⟨v, w⟩, ptl⟩
    · simp [rawCheck, toRaw]
    · simp [rawCheck, toRaw, (F.encode_injective d).eq_iff]

private theorem bind_iid_multiDDHZeroBlock (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n u : ℕ) (blockLaw : PMF (F.Carrier d × List (F.Carrier d × F.Carrier d))) :
    (PMF.iid blockLaw (u + 1)).bind
        (fun blocks => ProbComp.eval (F.multiDDHZeroBlockDistinguisher n d (List.ofFn blocks))) =
      blockLaw.bind fun blk =>
        PMF.pure (!blk.2.isEmpty && decide (blk.1 = 0) &&
          decide ((blk.2.headD (0, 0)).2 = 0)) := by
  have hfirst := Probability.PMF.piFin_map_eval (fun _ : Fin (u + 1) => blockLaw) 0
  rw [Probability.PMF.piFin_const] at hfirst
  conv_rhs => rw [← hfirst]
  rw [PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun blocks _ => ?_
  simp [multiDDHZeroBlockDistinguisher, List.ofFn_succ, ProbComp.eval_pure]

private theorem prob_multiDDHRealGame_zeroBlock (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {secretCount pairCount : ℕ → ℕ} {n : ℕ}
    (hs : 1 ≤ secretCount n) (hp : 1 ≤ pairCount n) :
    F.multiDDHRealGame (PMF.pure ∘ d) secretCount pairCount F.multiDDHZeroBlockDistinguisher n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).map (fun α => decide (α = 0)) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : secretCount n ≠ 0)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pairCount n ≠ 0)
  unfold multiDDHRealGame
  rw [hu, hq]
  simp only [Function.comp_apply, PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [F.bind_iid_multiDDHZeroBlock (d n) n u]
  simp only [multiDDHRealBlockLaw, multiDDHRealTupleLaw, PMF.monad_bind_eq_bind, pmf_norm,
    Function.comp_def, List.ofFn_succ]
  rw [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  have hzero : α • F.generator (d n) = 0 ↔ α = 0 := by
    simpa [zero_smul] using (F.smul_generator_bijective (d n)).injective.eq_iff (b := 0)
  by_cases hα : α = 0
  · simp [hα, PMF.bind_const]
  · simp [hα, hzero, PMF.bind_const]

private theorem prob_multiDDHRandomGame_zeroBlock (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {secretCount pairCount : ℕ → ℕ} {n : ℕ}
    (hs : 1 ≤ secretCount n) (hp : 1 ≤ pairCount n) :
    F.multiDDHRandomGame (PMF.pure ∘ d) secretCount pairCount F.multiDDHZeroBlockDistinguisher n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)) × ZMod (F.order (d n)))).map fun bg =>
          decide (α = 0) && decide (bg.2 = 0) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : secretCount n ≠ 0)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pairCount n ≠ 0)
  unfold multiDDHRandomGame
  rw [hu, hq]
  simp only [Function.comp_apply, PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [F.bind_iid_multiDDHZeroBlock (d n) n u]
  simp only [multiDDHRandomBlockLaw, multiDDHRandomTupleLaw, PMF.monad_bind_eq_bind, pmf_norm,
    Function.comp_def]
  simp only [List.ofFn_succ]
  simp_rw [← Probability.PMF.iid_uniformOfFintype]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  have hg₀ := Probability.PMF.piFin_map_eval
    (fun _ : Fin (q + 1) =>
      PMF.uniformOfFintype (ZMod (F.order (d n)) × ZMod (F.order (d n)))) 0
  rw [Probability.PMF.piFin_const] at hg₀
  have hzero (c : ZMod (F.order (d n))) : c • F.generator (d n) = 0 ↔ c = 0 := by
    simpa [zero_smul] using (F.smul_generator_bijective (d n)).injective.eq_iff (b := 0)
  conv_rhs => rw [← hg₀, PMF.map_comp]
  rw [PMF.map]
  simp [Function.comp_def, hzero]

/-- For any deterministic group schedule `d` with `1 ≤ secretCount n` and `1 ≤ pairCount n`,
`multiDDHZeroBlockDistinguisher F` achieves exact advantage
`(F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹` in `MultiDDH`. -/
theorem advantage_multiDDHGame_zeroBlock (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {secretCount pairCount : ℕ → ℕ} {n : ℕ}
    (hs : 1 ≤ secretCount n) (hp : 1 ≤ pairCount n) :
    Game.advantage
        (F.multiDDHRealGame (PMF.pure ∘ d) secretCount pairCount
          F.multiDDHZeroBlockDistinguisher n)
        (F.multiDDHRandomGame (PMF.pure ∘ d) secretCount pairCount
          F.multiDDHZeroBlockDistinguisher n) =
      (F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹ := by
  rw [F.prob_multiDDHRealGame_zeroBlock d hs hp, F.prob_multiDDHRandomGame_zeroBlock d hs hp]
  have hp1 : (((PMF.uniformOfFintype (ZMod (F.order (d n)))).map
      (fun α => decide (α = 0))) true).toNNReal = (F.order (d n) : ℝ≥0)⁻¹ := by
    rw [Probability.PMF.map_decide_eq_apply_true]
    simp [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv]
  have hq_ne : (F.order (d n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (F.prime_order (d n)).ne_zero
  have hp2 : (((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)) × ZMod (F.order (d n)))).map fun bg =>
        decide (α = 0) && decide (bg.2 = 0)) true).toNNReal =
      ((F.order (d n) : ℝ≥0) ^ 2)⁻¹ := by
    have hmap : ((PMF.uniformOfFintype (ZMod (F.order (d n)) × ZMod (F.order (d n)))).map
        fun bg => decide (bg.2 = 0)) true = (F.order (d n) : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ZMod.card, Nat.cast_mul,
        eq_comm (a := true), decide_eq_true_eq, Fintype.sum_prod_type, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [ENNReal.mul_inv (Or.inl hq_ne) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
        ENNReal.mul_inv_cancel hq_ne (ENNReal.natCast_ne_top _), one_mul]
    have hbind : (((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)) × ZMod (F.order (d n)))).map fun bg =>
          decide (α = 0) && decide (bg.2 = 0)) true) = ((F.order (d n) : ℝ≥0∞) ^ 2)⁻¹ := by
      rw [PMF.bind_apply, tsum_fintype]
      have hterm (α : ZMod (F.order (d n))) :
          (PMF.uniformOfFintype (ZMod (F.order (d n))) α *
            ((PMF.uniformOfFintype (ZMod (F.order (d n)) × ZMod (F.order (d n)))).map fun bg =>
              decide (α = 0) && decide (bg.2 = 0)) true) =
          if α = 0 then ((F.order (d n) : ℝ≥0∞) ^ 2)⁻¹ else 0 := by
        by_cases hα : α = 0
        · subst hα
          simp [PMF.uniformOfFintype_apply, ZMod.card, hmap, sq, ENNReal.mul_inv, hq_ne]
        · simp [hα, PMF.map_apply]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hbind]
    ennreal_to_nnreal
  have hle : ((F.order (d n) : ℝ≥0) ^ 2)⁻¹ ≤ (F.order (d n) : ℝ≥0)⁻¹ := by
    have hge1 : (1 : ℝ≥0) ≤ F.order (d n) := by
      exact_mod_cast (F.prime_order (d n)).one_lt.le
    exact inv_anti₀ (Nat.cast_pos.mpr (F.prime_order (d n)).pos)
      (by simpa [sq] using mul_le_mul_of_nonneg_left hge1 zero_le)
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability, hp1, hp2,
    NNReal.coe_sub hle, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]

/-- Refute every `WithinMultiDDHControl` concrete bound strictly below
`(F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹` when `1 ≤ secretCount n` and
`1 ≤ pairCount n`. -/
theorem not_multiDDHControlWithin_zeroBlock (F : PrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {secretCount pairCount : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (n : ℕ) (B : ControlProfile)
    (hs : 1 ≤ secretCount n) (hp : 1 ≤ pairCount n)
    (hw : WithinMultiDDHControl F n B F.multiDDHZeroBlockDistinguisher)
    (hlt : ε n B < (F.order (d n) : ℝ≥0)⁻¹ - ((F.order (d n) : ℝ≥0) ^ 2)⁻¹) :
    ¬ Game.IndistinguishableWithin (F.multiDDHRealGame (PMF.pure ∘ d) secretCount pairCount)
        (F.multiDDHRandomGame (PMF.pure ∘ d) secretCount pairCount)
        (WithinMultiDDHControl F) ε :=
  Game.IndistinguishableWithin.not_of_lt n B F.multiDDHZeroBlockDistinguisher hw
    (hlt.trans_eq (F.advantage_multiDDHGame_zeroBlock d hs hp).symm)

/-- Bounded-order group schedules (`∀ n, F.order (d n) ≤ M`) cannot satisfy `F.MultiDDH` whenever
`∀ n, 1 ≤ secretCount n` and `∀ n, 1 ≤ pairCount n`. -/
theorem not_multiDDH_of_order_le (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {secretCount pairCount : ℕ → ℕ} {M : ℕ}
    (hord : ∀ n, F.order (d n) ≤ M) (hs : ∀ n, 1 ≤ secretCount n)
    (hp : ∀ n, 1 ≤ pairCount n) :
    ¬ F.MultiDDH (PMF.pure ∘ d) secretCount pairCount := by
  intro hMDDH
  have hneg := hMDDH F.multiDDHZeroBlockDistinguisher F.isPPT_multiDDHZeroBlockDistinguisher
  let M' := max M 2
  let δ : ℝ≥0 := (1 : ℝ≥0) / (2 * (M' : ℝ≥0))
  have hδpos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hneg 0) (δ : ℝ) (by exact_mod_cast hδpos)
  have hN' : Game.advantage
      (F.multiDDHRealGame (PMF.pure ∘ d) secretCount pairCount
        F.multiDDHZeroBlockDistinguisher N)
      (F.multiDDHRandomGame (PMF.pure ∘ d) secretCount pairCount
        F.multiDDHZeroBlockDistinguisher N) < δ := by
    have hlt := hN N le_rfl
    dsimp only at hlt
    rw [pow_zero, one_mul, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
    exact_mod_cast hlt
  have hadv := F.advantage_multiDDHGame_zeroBlock d (hs N) (hp N)
  have hq_ge2 : (2 : ℝ≥0) ≤ F.order (d N) := by
    exact_mod_cast (F.prime_order (d N)).two_le
  have hq_le : (F.order (d N) : ℝ≥0) ≤ (M' : ℝ≥0) := by
    exact_mod_cast le_trans (hord N) (le_max_left M 2)
  have hqpos : (0 : ℝ≥0) < F.order (d N) := by positivity
  have hhalf : (1 : ℝ≥0) / 2 ≤ 1 - (F.order (d N) : ℝ≥0)⁻¹ := by
    have hinv : (F.order (d N) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hqpos (by norm_num)]
      simpa using hq_ge2
    have hsum : (1 : ℝ≥0) / 2 + (F.order (d N) : ℝ≥0)⁻¹ ≤ 1 := by
      calc (1 : ℝ≥0) / 2 + (F.order (d N) : ℝ≥0)⁻¹
          ≤ 1 / 2 + 1 / 2 := by gcongr
        _ = 1 := by norm_num
    rw [add_comm] at hsum
    exact le_tsub_of_add_le_left hsum
  have hlower : δ ≤ (F.order (d N) : ℝ≥0)⁻¹ - ((F.order (d N) : ℝ≥0) ^ 2)⁻¹ := by
    have hfac :
        (F.order (d N) : ℝ≥0)⁻¹ - ((F.order (d N) : ℝ≥0) ^ 2)⁻¹ =
          (F.order (d N) : ℝ≥0)⁻¹ * (1 - (F.order (d N) : ℝ≥0)⁻¹) := by
      rw [mul_tsub, mul_one, sq, mul_inv]
    rw [hfac]
    have h1 : (M' : ℝ≥0)⁻¹ ≤ (F.order (d N) : ℝ≥0)⁻¹ := inv_anti₀ hqpos hq_le
    calc δ = (M' : ℝ≥0)⁻¹ * (1 / 2) := by
            simp only [δ]; ring
      _ ≤ (F.order (d N) : ℝ≥0)⁻¹ * (1 - (F.order (d N) : ℝ≥0)⁻¹) :=
            mul_le_mul h1 hhalf (by norm_num) zero_le
  exact lt_irrefl δ (hlower.trans_lt (hadv ▸ hN'))

end Refutations

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

section Refutations

/-- Explicit batch multi-user ElGamal adversary testing whether user `0`'s public key or the first
challenge ciphertext's ephemeral element is the group identity `0`: when either exponent vanishes,
the challenge ciphertext mask vanishes and `(0, g)` reveals the challenge bit. -/
@[expose] def batchZeroExpAdversary (F : PrimeOrderGroupFamily) :
    MultiUserBatchAdversary F where
  choose _ d pks := pure
    ⟨[⟨0, F.encode d 0, F.encode d (F.generator d)⟩],
      encProd encBool (encProd encBits encBits)
        (decide (pks.headD 0 = 0), (F.encode d 0, F.encode d (F.generator d)))⟩
  guess _ st cts := pure <|
    let isZeroPK := decide (undelimit st = encBool true)
    let rest := dropDelimited st
    let encZero := undelimit rest
    let encGen := dropDelimited rest
    let ct := cts.headD []
    (isZeroPK || decide (undelimit ct = encZero)) && decide (dropDelimited ct = encGen)

/-- `batchZeroExpAdversary F` is uniform strict PPT unconditionally for any
`PrimeOrderGroupFamily`. -/
theorem isPPT_batchZeroExpAdversary (F : PrimeOrderGroupFamily) :
    (batchZeroExpAdversary F).IsPPT := by
  constructor
  · let encRaw := encProd encUnary (encProd F.encDesc (encList encBits))
    let toRaw : MultiUserPKInput F → ℕ × F.Desc × List (List Bool) :=
      fun x => (x.secParam, x.groupParameters, x.publicKeys.map (F.encode x.groupParameters))
    have htoRaw : ComputableInPolyTime toRaw (encMultiUserPKInput F) encRaw :=
      ComputableInPolyTime.of_eq fun x => by
        simp only [toRaw, encRaw, encMultiUserPKInput_apply, encProd_apply]
        conv_rhs => rw [encList_eq_encList_bits_map]
        rfl
    let rawChoose : ℕ × F.Desc × List (List Bool) → MultiUserChoiceOut := fun r =>
      let z := F.encode r.2.1 0
      let g := F.encode r.2.1 (F.generator r.2.1)
      let pk0 := r.2.2.headD z
      ⟨[⟨0, z, g⟩], encProd encBool (encProd encBits encBits) (decide (pk0 = z), (z, g))⟩
    have hraw : ComputableInPolyTime rawChoose encRaw encMultiUserChoiceOut := by
      polytime
    have hprog : ComputableInPolyTime (fun x => rawChoose (toRaw x))
        (encMultiUserPKInput F) encMultiUserChoiceOut := hraw.comp htoRaw
    refine hprog.isPPTOn.congr fun x => congrArg PMF.pure ?_
    rcases x with ⟨n, d, pks⟩
    cases pks with
    | nil => simp [rawChoose, toRaw]
    | cons pk₀ _ =>
      simp [rawChoose, toRaw, (F.encode_injective d).eq_iff]
  · have hg : ComputableInPolyTime
        (fun x : MultiUserGuessInput =>
          let isZeroPK := decide (undelimit x.advState = encBool true)
          let rest := dropDelimited x.advState
          let encZero := undelimit rest
          let encGen := dropDelimited rest
          let ct := x.ciphertexts.headD []
          (isZeroPK || decide (undelimit ct = encZero)) && decide (dropDelimited ct = encGen))
        encMultiUserGuessInput encBool := by
      polytime
    exact hg.isPPTOn.congr fun _ => rfl

private theorem list_bind_pure_natCast {m : ℕ} (xs : List ℕ) :
    (do let a ← xs; pure (a : ZMod m)) = xs.map Nat.cast := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simpa [Bind.bind, List.flatMap_cons] using congrArg ((hd : ZMod m) :: ·) ih

private theorem prob_multiUserBatchProbGame_zeroExp_false (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ) (n : ℕ) :
    ProbComp.eval
        (F.multiUserBatchProbGame d users challenges
          (batchZeroExpAdversary F.toPrimeOrderGroupFamily) false n) =
      PMF.pure false := by
  simp only [multiUserBatchProbGame, batchZeroExpAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, undelimit_encProd,
    encBool.injective.eq_iff, decide_eq_true_eq]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ => ?_).trans
    (PMF.bind_const _ _)
  by_cases hval : F.batchQueriesValid (users n) (challenges n) (d n)
      [⟨0, F.encode (d n) 0, F.encode (d n) (F.generator (d n))⟩] = true
  · simp only [hval, ↓reduceIte, List.mapM_cons, List.mapM_nil, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    have hget : ∀ xs : List (F.Carrier (d n)), xs.getD 0 0 = xs.headD 0 := fun xs => by
      cases xs <;> rfl
    rw [list_bind_pure_natCast, hget]
    simp only [F.eval_elGamalEncryptProb_encode, elGamalExplicitCoinPKEWith,
      Protocols.ExplicitCoinPKE.encrypt, add_zero, pmf_norm, Function.comp_def, List.headD_cons]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun k _ => ?_).trans
      (PMF.bind_const _ _)
    refine congrArg PMF.pure (Bool.eq_false_iff.mpr fun h => ?_)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      dropDelimited_encProd, undelimit_encProd_encBits] at h
    obtain ⟨α, hα⟩ := F.smul_generator_surjective (d n)
      (((a.map Nat.cast).map fun j : ZMod (F.order (d n)) => j • F.generator (d n)).headD 0)
    rw [← hα] at h
    rcases h with ⟨h0 | h0, hgen⟩ <;> have hgen' := F.encode_injective (d n) hgen
    · exact F.generator_ne_zero (d n) (by rw [h0, smul_zero] at hgen'; exact hgen'.symm)
    · rw [smul_smul, mul_comm, ← smul_smul, F.encode_injective (d n) h0, smul_zero] at hgen'
      exact F.generator_ne_zero (d n) hgen'.symm
  · simp [Bool.eq_false_iff.mpr hval]

private theorem prob_multiUserBatchProbGame_zeroExp_true (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {users challenges : ℕ → ℕ} {n : ℕ}
    (hu : 1 ≤ users n) (hc : 1 ≤ challenges n) :
    ProbComp.eval (F.multiUserBatchProbGame d users challenges
      (batchZeroExpAdversary F.toPrimeOrderGroupFamily) true n) =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun a₀ =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun b₀ =>
          PMF.pure (decide ((a₀ : ZMod (F.order (d n))) = 0 ∨
            (b₀ : ZMod (F.order (d n))) = 0)) := by
  obtain ⟨u, hu'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : users n ≠ 0)
  have hval : F.batchQueriesValid (users n) (challenges n) (d n)
      [⟨0, F.encode (d n) 0, F.encode (d n) (F.generator (d n))⟩] = true := by
    simp [batchQueriesValid, (by omega : 0 < users n), hc, F.isElem_encode]
  have hhead : (ProbComp.eval (OracleComp.replicate (users n) (F.sampleExp n (d n)))).map
      (fun xs => xs.headD 0) = ProbComp.eval (F.sampleExp n (d n)) := by
    rw [hu', ProbComp.eval_replicate_iid]
    simpa [Probability.PMF.piFin_const, PMF.map_comp, Function.comp_def, List.ofFn_succ] using
      Probability.PMF.piFin_map_eval (fun _ : Fin (u + 1) => ProbComp.eval (F.sampleExp n (d n))) 0
  simp only [multiUserBatchProbGame, batchZeroExpAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, hval, ↓reduceIte, List.mapM_cons, List.mapM_nil,
    undelimit_encProd, encBool.injective.eq_iff, decide_eq_true_eq]
  refine (PMF.bind_congr_on_support _ _
    (fun xs => (ProbComp.eval (F.sampleExp n (d n))).bind fun b₀ => PMF.pure
      (decide ((xs.headD 0 : ZMod (F.order (d n))) = 0 ∨ (b₀ : ZMod (F.order (d n))) = 0)))
    fun xs hxs => ?_).trans ?_
  · cases xs with
    | nil =>
      rcases (PMF.mem_support_map_iff _ _ _).mp
        (by rw [← ProbComp.eval_replicate_iid]; exact hxs) with ⟨f, _, hf⟩
      simp [hu'] at hf
    | cons a₀ tl =>
      rw [list_bind_pure_natCast]
      simp only [List.map_cons, List.getD_cons_zero, F.eval_elGamalEncryptProb_encode,
        elGamalExplicitCoinPKEWith, Protocols.ExplicitCoinPKE.encrypt, pmf_norm, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun b₀ _ => congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.headD_cons,
        dropDelimited_encProd, undelimit_encProd_encBits]
      have hzero (c : ZMod (F.order (d n))) : c • F.generator (d n) = 0 ↔ c = 0 := by
        simpa [zero_smul] using (F.smul_generator_bijective (d n)).injective.eq_iff (b := 0)
      by_cases ha : (a₀ : ZMod (F.order (d n))) = 0
      · simp [ha]
      · by_cases hb : (b₀ : ZMod (F.order (d n))) = 0
        · simp [hb]
        · simp only [hzero, ha, hb, decide_eq_true_eq, false_or, or_self, iff_false, not_and]
          exact fun h0 _ => hb ((hzero _).mp (F.encode_injective (d n) h0))
  · conv_rhs => arg 1; rw [← hhead]
    rw [PMF.bind_map]; rfl

/-- In executable `multiUserBatchProbGame` for any schedule `d` with `1 ≤ users n` and
`1 ≤ challenges n`, `batchZeroExpAdversary F.toPrimeOrderGroupFamily` achieves distinguishing
advantage at least `(F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n` (independent of `users n` and
`challenges n`). -/
theorem inv_order_sub_le_advantage_multiUserBatchProbGame_zeroExp
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {users challenges : ℕ → ℕ}
    {n : ℕ} (hu : 1 ≤ users n) (hc : 1 ≤ challenges n) :
    (F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n ≤
      Game.advantage
        (ProbComp.eval
          (F.multiUserBatchProbGame d users challenges
            (batchZeroExpAdversary F.toPrimeOrderGroupFamily) false n))
        (ProbComp.eval
          (F.multiUserBatchProbGame d users challenges
            (batchZeroExpAdversary F.toPrimeOrderGroupFamily) true n)) := by
  rw [F.prob_multiUserBatchProbGame_zeroExp_false d users challenges n, Game.advantage_comm,
    Game.advantage_pure_false]
  let idealTrue : Game := (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β => PMF.pure (decide (α = 0 ∨ β = 0))
  have hid_ge : (F.order (d n) : ℝ≥0)⁻¹ ≤ Game.succProbability idealTrue := by
    rw [Game.succProbability]; dsimp only [idealTrue]
    rw [Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal, ZMod.card,
      inv_eq_one_div, ← mul_div_mul_left 1 _ (Nat.cast_ne_zero.mpr (F.prime_order (d n)).ne_zero),
      mul_one, ← sq]
    exact div_le_div_of_nonneg_right (le_tsub_of_add_le_left
      ((add_le_add_left (by exact_mod_cast (F.prime_order (d n)).one_lt.le :
        (1 : ℝ≥0) ≤ F.order (d n)) _).trans_eq (two_mul _).symm)) (sq_nonneg _)
  have hclose : Game.advantage (ProbComp.eval (F.multiUserBatchProbGame d users challenges
      (batchZeroExpAdversary F.toPrimeOrderGroupFamily) true n)) idealTrue ≤ 2 / 2 ^ n := by
    rw [F.prob_multiUserBatchProbGame_zeroExp_true d hu hc,
      show (2 : ℝ≥0) / 2 ^ n = 1 / 2 ^ n + 1 / 2 ^ n by ring]
    have h1 := F.advantage_bind_sampleExp_le n (d n) fun α =>
      (ProbComp.eval (F.sampleExp n (d n))).bind fun b₀ =>
        PMF.pure (decide (α = 0 ∨ (b₀ : ZMod (F.order (d n))) = 0))
    have h2 : Game.advantage ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun b₀ =>
          PMF.pure (decide (α = 0 ∨ (b₀ : ZMod (F.order (d n))) = 0))) idealTrue ≤ 1 / 2 ^ n := by
      peel_binds α
      exact F.advantage_bind_sampleExp_le n (d n) fun β => PMF.pure (decide (α = 0 ∨ β = 0))
    game_trans using [h1, h2]
  refine tsub_le_iff_right.mpr (hid_ge.trans ?_)
  rw [← Game.advantage_pure_false, ← Game.advantage_pure_false, add_comm _ (2 / 2 ^ n)]
  game_trans using [(Game.advantage_comm _ _).trans_le hclose, le_rfl]

/-- Concrete refutation for executable `multiUserBatchProbGame`: for any schedule `d` with
`1 ≤ users n` and `1 ≤ challenges n`, no finite-control IND-CPA bound strictly below
`(F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n` can hold on any `StageControlProfile` `B` covering
`batchZeroExpAdversary`. -/
theorem not_multiUserBatchProbControlWithin_zeroExp (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {ε : ℕ → StageControlProfile → ℝ≥0}
    (n : ℕ) (B : StageControlProfile) (hu : 1 ≤ users n) (hc : 1 ≤ challenges n)
    (hw : WithinMultiUserBatchControl F.toPrimeOrderGroupFamily n B
      (batchZeroExpAdversary F.toPrimeOrderGroupFamily))
    (hlt : ε n B < (F.order (d n) : ℝ≥0)⁻¹ - 2 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false k))
        (fun A k => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true k))
        (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily) ε :=
  Game.IndistinguishableWithin.not_of_lt n B (batchZeroExpAdversary F.toPrimeOrderGroupFamily) hw
    (hlt.trans_le (F.inv_order_sub_le_advantage_multiUserBatchProbGame_zeroExp d hu hc))

/-- Bounded-order group schedules (`∀ n, F.order (d n) ≤ M`) cannot satisfy batch multi-user
ElGamal IND-CPA whenever `∀ n, 1 ≤ users n` and `∀ n, 1 ≤ challenges n`. -/
theorem not_indcpa_multiUserBatchProb_of_order_le (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {M : ℕ}
    (hord : ∀ n, F.order (d n) ≤ M) (hu : ∀ n, 1 ≤ users n)
    (hc : ∀ n, 1 ≤ challenges n) :
    ¬ ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
        Negligible fun n =>
          Game.advantage
            (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
            (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) := by
  intro hind
  have hneg := hind (batchZeroExpAdversary F.toPrimeOrderGroupFamily)
    (isPPT_batchZeroExpAdversary F.toPrimeOrderGroupFamily)
  let M' := max M 2
  let δ : ℝ≥0 := (1 : ℝ≥0) / (2 * (M' : ℝ≥0))
  have hδpos : 0 < δ := by positivity
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (hneg 0) (δ : ℝ) (by exact_mod_cast hδpos)
  let K := max N0 (4 * M')
  have hK_ge : N0 ≤ K := le_max_left _ _
  have hpow_ge : 4 * M' ≤ 2 ^ K := by
    have h4 : 4 * M' ≤ K := le_max_right _ _
    have hpow : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  have hMpos : (0 : ℝ≥0) < M' := by positivity
  have h2K : 2 / (2 ^ K : ℝ≥0) ≤ δ := by
    have h1 : (2 : ℝ≥0) * (2 * (M' : ℝ≥0)) ≤ 2 ^ K := by
      exact_mod_cast (by omega : 2 * (2 * M') ≤ 2 ^ K)
    have h2 : (0 : ℝ≥0) < 2 ^ K := pow_pos (by norm_num) K
    rw [div_le_iff₀ h2]
    calc (2 : ℝ≥0) = (2 * (2 * (M' : ℝ≥0))) * δ := by
            simp only [δ, div_eq_mul_inv, one_mul]
            rw [mul_assoc (2 : ℝ≥0) (2 * (M' : ℝ≥0)),
              mul_inv_cancel₀ (mul_ne_zero two_ne_zero hMpos.ne'), mul_one]
      _ ≤ 2 ^ K * δ := mul_le_mul_of_nonneg_right h1 zero_le
      _ = δ * 2 ^ K := mul_comm _ _
  have hinv_ge : 2 * δ ≤ (F.order (d K) : ℝ≥0)⁻¹ := by
    have hq_le : (F.order (d K) : ℝ≥0) ≤ (M' : ℝ≥0) := by
      exact_mod_cast le_trans (hord K) (le_max_left M 2)
    have hqpos : (0 : ℝ≥0) < F.order (d K) :=
      Nat.cast_pos.mpr (F.prime_order (d K)).pos
    calc 2 * δ = 2 * (2⁻¹ * (M' : ℝ≥0)⁻¹) := by
            simp only [δ, div_eq_mul_inv, one_mul, mul_inv]
      _ = (2 * 2⁻¹) * (M' : ℝ≥0)⁻¹ := (mul_assoc _ _ _).symm
      _ = (M' : ℝ≥0)⁻¹ := by rw [mul_inv_cancel₀ two_ne_zero, one_mul]
      _ ≤ (F.order (d K) : ℝ≥0)⁻¹ := inv_anti₀ hqpos hq_le
  have hlower := F.inv_order_sub_le_advantage_multiUserBatchProbGame_zeroExp d (hu K) (hc K)
  have hN' : Game.advantage
      (ProbComp.eval (F.multiUserBatchProbGame d users challenges
        (batchZeroExpAdversary F.toPrimeOrderGroupFamily) false K))
      (ProbComp.eval (F.multiUserBatchProbGame d users challenges
        (batchZeroExpAdversary F.toPrimeOrderGroupFamily) true K)) < δ := by
    have hlt := hN0 K hK_ge
    dsimp only at hlt
    rw [pow_zero, one_mul, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
    exact_mod_cast hlt
  have hδ_le : δ ≤ (F.order (d K) : ℝ≥0)⁻¹ - 2 / (2 ^ K : ℝ≥0) :=
    le_tsub_of_add_le_left
      ((add_le_add_left h2K δ).trans_eq (two_mul δ).symm |>.trans hinv_ge)
  exact lt_irrefl δ (hδ_le.trans_lt (hlower.trans_lt hN'))

end Refutations

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
