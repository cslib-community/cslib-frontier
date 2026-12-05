/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.SelectiveFailure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete Selective-Failure Immunity and Attacks in PIR

This module wraps the PIR selective-failure framework of
`CslibFrontier/Crypto/Protocols/PIR/SelectiveFailure.lean` into concrete resource-indexed
`Game.IndistinguishableWithin` and `Game.SuccWithin` theorems over arbitrary adversary predicates
`{Within}`:

* **Concrete selective-failure immunity (`pirSelectiveFailureDistGame`,
  `pirSelectiveFailureGuessGame`):** whenever the failure distributions at `i₀` and `i₁` match
  (`indistinguishableWithin_of_failureGame_eq`,
  `pirSelectiveFailureGuess_succWithin_of_failureGame_eq`), in particular for any 1-bit XOR-sum
  scheme (`HasXorReconstruct`), `PIR.twoServer`, `PIR.evenTwoServer`, `PIR.cube`, and
  `Scheme.sumChunks`, every distinguisher observing the failure signal gains advantage `0` and every
  predictor guesses a hidden choice between `i₀` and `i₁` with probability at most `1 / 2`.
* **Explicit `= 1` selective-failure attacks over arbitrary `{Within}`:** `failBitDistinguisher`
  recovers the secret bit with advantage `1` and guess probability `1` whenever a deterministic
  selective-failure attack exists (`not_pirSelectiveFailureDist_indistinguishableWithin_lt`,
  `not_pirSelectiveFailureGuess_succWithin_lt`), specializing to:
  - matrix-balanced `Scheme.rows` (`not_rows_selectiveFailure_indistinguishableWithin_lt`);
  - block-lifted `(P.toBlock κ).toBitScheme`
    (`not_toBlock_toBitScheme_selectiveFailure_indistinguishableWithin_lt`);
  - covering-code emulation `RadiusOneCover.scheme`
    (`not_radiusOneCover_selectiveFailure_indistinguishableWithin_lt`);
  - Lagrange-reconstructed Shamir PIR `PIR.shamir` and `PIR.shamirCube`
    (`not_lagrange_selectiveFailure_indistinguishableWithin_lt`,
    `not_shamir_selectiveFailure_indistinguishableWithin_lt`,
    `not_shamirCube_selectiveFailure_indistinguishableWithin_lt`).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PIR.Scheme

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.ProbComp Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete selective-failure games and immunity bounds -/

section ConcreteGames

variable {ι S R Q A β : Type} [DecidableEq S] [DecidableEq β]

/-- Concrete selective-failure distinguishing game on database `x`, deviating server `s₀`, attack
`malAns`, and queried index `i`: distinguisher `D` observes `decide (out ≠ x i)`. -/
noncomputable def pirSelectiveFailureDistGame (P : Scheme ι S R Q A β) (x : ι → β) (s₀ : S)
    (malAns : Q → A) (i : ι) (D : Bool → ProbComp Bool) (_n : ℕ) : Game :=
  (P.failureGame x s₀ malAns i).bind fun fail => ProbComp.eval (D fail)

/-- Concrete binary selective-failure guessing game: picks `b ← ProbComp.uniform Bool`, runs
`P.runWithServer` on `if b then i₁ else i₀`, hands `decide (out ≠ x idx)` to `D`, and tests
`b' = b`. -/
noncomputable def pirSelectiveFailureGuessGame (P : Scheme ι S R Q A β) (x : ι → β) (s₀ : S)
    (malAns : Q → A) (i₀ i₁ : ι) (D : Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval do
    let b ← ProbComp.uniform Bool
    let out ← P.runWithServer x s₀ malAns (if b then i₁ else i₀)
    let b' ← D (decide (out ≠ x (if b then i₁ else i₀)))
    return decide (b' = b)

/-- Deterministic observer outputting the failure flag unchanged. -/
def failBitDistinguisher : Bool → ProbComp Bool :=
  fun fail => pure fail

/-- Equal failure distributions at `i₀` and `i₁` give `0`-error concrete
`Game.IndistinguishableWithin` between `i₀` and `i₁` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_of_failureGame_eq {P : Scheme ι S R Q A β}
    {x : ι → β} {s₀ : S} {malAns : Q → A} {i₀ i₁ : ι}
    (heq : P.failureGame x s₀ malAns i₀ = P.failureGame x s₀ malAns i₁)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirSelectiveFailureDistGame P x s₀ malAns i₀)
      (pirSelectiveFailureDistGame P x s₀ malAns i₁) Within (fun _ _ => 0) := by
  intro _ _ D _
  simp [pirSelectiveFailureDistGame, heq]

/-- Equal failure distributions at `i₀` and `i₁` bound `pirSelectiveFailureGuessGame` success by
`1 / 2` over arbitrary `{Within}`. -/
theorem pirSelectiveFailureGuess_succWithin_of_failureGame_eq {P : Scheme ι S R Q A β}
    {x : ι → β} {s₀ : S} {malAns : Q → A} {i₀ i₁ : ι}
    (heq : P.failureGame x s₀ malAns i₀ = P.failureGame x s₀ malAns i₁)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (pirSelectiveFailureGuessGame P x s₀ malAns i₀ i₁) Within
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro _ _ D _
  let μF : Game := P.failureGame x s₀ malAns i₀
  have hbranch : ∀ b : Bool,
      ((ProbComp.eval (P.runWithServer x s₀ malAns (if b then i₁ else i₀))).bind fun out =>
        (ProbComp.eval (D (decide (out ≠ x (if b then i₁ else i₀))))).bind fun b' =>
          PMF.pure (decide (b' = b))) =
      μF.bind fun fail => (ProbComp.eval (D fail)).bind fun b' => PMF.pure (decide (b' = b)) := by
    intro b
    have hmap : μF = (ProbComp.eval (P.runWithServer x s₀ malAns (if b then i₁ else i₀))).map
        (fun out => decide (out ≠ x (if b then i₁ else i₀))) := by
      have h0 : μF = P.failureGame x s₀ malAns (if b then i₁ else i₀) := by
        cases b
        · simp only [μF, Bool.false_eq_true, ↓reduceIte]
        · simpa only [μF, ↓reduceIte] using heq
      rw [h0, failureGame, SelectiveFailure.Model.failureGame, SelectiveFailure.Model.failureRun,
        selectiveFailureModel, ProbComp.eval_map]
    rw [hmap, PMF.bind_map]
    rfl
  have hlaw : (pirSelectiveFailureGuessGame P x s₀ malAns i₀ i₁ D 0) true = (2 : ℝ≥0∞)⁻¹ := by
    simp only [pirSelectiveFailureGuessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    have hfun : (PMF.uniformOfFintype Bool).bind (fun b =>
        (ProbComp.eval (P.runWithServer x s₀ malAns (if b then i₁ else i₀))).bind fun out =>
          (ProbComp.eval (D (decide (out ≠ x (if b then i₁ else i₀))))).bind fun b' =>
            PMF.pure (decide (b' = b))) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          μF.bind fun fail => (ProbComp.eval (D fail)).bind fun b' => PMF.pure (decide (b' = b)) :=
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => hbranch b
    have hinner : ∀ fail : Bool,
        (((PMF.uniformOfFintype Bool).bind fun b =>
          (ProbComp.eval (D fail)).bind fun b' => PMF.pure (decide (b' = b))) true) =
          (2 : ℝ≥0∞)⁻¹ := by
      intro fail
      rw [PMF.bind_comm, PMF.bind_apply]
      have hb' : ∀ b' : Bool,
          ((PMF.uniformOfFintype Bool).bind fun b => PMF.pure (decide (b' = b))) true =
            (2 : ℝ≥0∞)⁻¹ := by
        intro b'
        rw [PMF.bind_apply, tsum_bool]
        cases b' <;> simp [PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool]
      simp only [hb', ENNReal.tsum_mul_right, (ProbComp.eval (D fail)).tsum_coe, one_mul]
    rw [hfun, PMF.bind_comm, PMF.bind_apply]
    simp only [hinner, ENNReal.tsum_mul_right, μF.tsum_coe, one_mul]
  have hsp : (Game.succProbability (pirSelectiveFailureGuessGame P x s₀ malAns i₀ i₁ D 0) : ℝ) =
      1 / 2 := by
    rw [Game.coe_succProbability, hlaw]
    norm_num
  exact le_of_eq (NNReal.coe_injective hsp)

/-- Concrete `0`-error selective-failure immunity for any correct, 1-private, XOR-reconstructing
one-bit PIR scheme. -/
theorem indistinguishableWithin_selectiveFailure_of_hasXorReconstruct [Fintype S]
    {P : Scheme ι S R Q Bool}
    (hcorrect : P.IsCorrect) (hpriv : P.IsPrivate) (hxor : P.HasXorReconstruct)
    (x : ι → Bool) (s₀ : S) (malAns : Q → Bool) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirSelectiveFailureDistGame P x s₀ malAns i₀)
      (pirSelectiveFailureDistGame P x s₀ malAns i₁) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_failureGame_eq
    ((isSelectiveFailureFree_iff P).mp
      (isSelectiveFailureFree_of_hasXorReconstruct hcorrect hpriv hxor) x s₀ malAns i₀ i₁)
    Within

/-- Concrete `1 / 2` selective-failure guessing bound for any correct, 1-private,
XOR-reconstructing one-bit PIR scheme. -/
theorem pirSelectiveFailureGuess_succWithin_of_hasXorReconstruct [Fintype S]
    {P : Scheme ι S R Q Bool}
    (hcorrect : P.IsCorrect) (hpriv : P.IsPrivate) (hxor : P.HasXorReconstruct)
    (x : ι → Bool) (s₀ : S) (malAns : Q → Bool) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (pirSelectiveFailureGuessGame P x s₀ malAns i₀ i₁) Within
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  pirSelectiveFailureGuess_succWithin_of_failureGame_eq
    ((isSelectiveFailureFree_iff P).mp
      (isSelectiveFailureFree_of_hasXorReconstruct hcorrect hpriv hxor) x s₀ malAns i₀ i₁)
    Within

end ConcreteGames

section FamilyImmunity

/-- Concrete `0`-error selective-failure immunity for `PIR.twoServer`. -/
theorem indistinguishableWithin_selectiveFailure_twoServer (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) (s₀ : Bool) (malAns : (ι → Bool) → Bool) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirSelectiveFailureDistGame (PIR.twoServer ι) x s₀ malAns i₀)
      (pirSelectiveFailureDistGame (PIR.twoServer ι) x s₀ malAns i₁) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_failureGame_eq
    ((isSelectiveFailureFree_iff (PIR.twoServer ι)).mp isSelectiveFailureFree_twoServer
      x s₀ malAns i₀ i₁) Within

/-- Concrete `1 / 2` selective-failure guessing bound for `PIR.twoServer`. -/
theorem pirSelectiveFailureGuess_succWithin_twoServer (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) (s₀ : Bool) (malAns : (ι → Bool) → Bool) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (pirSelectiveFailureGuessGame (PIR.twoServer ι) x s₀ malAns i₀ i₁) Within
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  pirSelectiveFailureGuess_succWithin_of_failureGame_eq
    ((isSelectiveFailureFree_iff (PIR.twoServer ι)).mp isSelectiveFailureFree_twoServer
      x s₀ malAns i₀ i₁) Within

/-- Concrete `0`-error selective-failure immunity for `PIR.evenTwoServer`. -/
theorem indistinguishableWithin_selectiveFailure_evenTwoServer {ι : Type} [Fintype ι]
    [DecidableEq ι] (h₀ : ι) (x : ι → Bool) (s₀ : Bool) (malAns : (ι → Bool) → Bool)
    (i₀ i₁ : ι) {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (pirSelectiveFailureDistGame (PIR.evenTwoServer h₀) x s₀ malAns i₀)
      (pirSelectiveFailureDistGame (PIR.evenTwoServer h₀) x s₀ malAns i₁) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_failureGame_eq
    ((isSelectiveFailureFree_iff (PIR.evenTwoServer h₀)).mp
      (isSelectiveFailureFree_evenTwoServer h₀) x s₀ malAns i₀ i₁) Within

/-- Concrete `0`-error selective-failure immunity for `PIR.cube`. -/
theorem indistinguishableWithin_selectiveFailure_cube (D ι : Type) [Fintype D] [DecidableEq D]
    [Fintype ι] [DecidableEq ι] (x : (D → ι) → Bool) (s₀ : D → Bool)
    (malAns : (D → ι → Bool) → Bool) (i₀ i₁ : D → ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirSelectiveFailureDistGame (PIR.cube D ι) x s₀ malAns i₀)
      (pirSelectiveFailureDistGame (PIR.cube D ι) x s₀ malAns i₁) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_failureGame_eq
    ((isSelectiveFailureFree_iff (PIR.cube D ι)).mp isSelectiveFailureFree_cube
      x s₀ malAns i₀ i₁) Within

/-- Concrete `0`-error selective-failure immunity for answer-compressed `Scheme.sumChunks`. -/
theorem indistinguishableWithin_selectiveFailure_sumChunks {ι S R Q : Type} [Fintype S]
    [DecidableEq S] (m : ℕ) {P : Scheme (Option ι) S R Q Bool}
    (hcorrect : P.IsCorrect) (hprivate : P.IsPrivate) (hxor : P.HasXorReconstruct)
    (x : Fin m × ι → Bool) (s₀ : S) (malAns : (Fin m → Q) → Bool) (i₀ i₁ : Fin m × ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirSelectiveFailureDistGame (P.sumChunks m) x s₀ malAns i₀)
      (pirSelectiveFailureDistGame (P.sumChunks m) x s₀ malAns i₁) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_failureGame_eq
    ((isSelectiveFailureFree_iff (P.sumChunks m)).mp
      (IsSelectiveFailureFree.sumChunks m hcorrect hprivate hxor) x s₀ malAns i₀ i₁) Within

end FamilyImmunity

/-! ### 2. Exact `= 1` deterministic selective-failure attacks across PIR families -/

section DeterministicAttacks

variable {ι S R Q A β : Type} [DecidableEq S] [DecidableEq β]

private theorem failureGame_eq_pure_of_isDeterministicAttack {P : Scheme ι S R Q A β}
    {x : ι → β} {s₀ : S} {malAns : Q → A} {pred : ι → Bool}
    (hatt : P.IsDeterministicAttack x s₀ malAns pred) (i : ι) :
    P.failureGame x s₀ malAns i = PMF.pure (pred i) := by
  have hp := SelectiveFailure.Model.IsDeterministicAttack.failureProb_eq hatt i
  have hts := (P.failureGame x s₀ malAns i).tsum_coe
  rw [tsum_bool] at hts
  have hcoe_true : ((P.failureGame x s₀ malAns i) true).toReal = if pred i then 1 else 0 := by
    apply_fun ((↑) : ℝ≥0 → ℝ) at hp
    rw [SelectiveFailure.Model.failureProb, Game.coe_succProbability] at hp
    cases hpi : pred i
    · rw [hpi] at hp
      simpa only [failureGame, Bool.false_eq_true, ↓reduceIte, NNReal.coe_zero] using hp
    · rw [hpi] at hp
      simpa only [failureGame, ↓reduceIte, NNReal.coe_one] using hp
  have htrue : (P.failureGame x s₀ malAns i) true = if pred i then 1 else 0 := by
    rw [← ENNReal.ofReal_toReal ((P.failureGame x s₀ malAns i).apply_ne_top true), hcoe_true]
    cases pred i <;> simp
  ext b
  cases b <;> cases hpi : pred i <;> simp_all [PMF.pure_apply]

/-- Any deterministic selective-failure attack refutes `Game.IndistinguishableWithin` for `< 1`
error over arbitrary `{Within}` admitting `failBitDistinguisher`. -/
theorem not_pirSelectiveFailureDist_indistinguishableWithin_lt {P : Scheme ι S R Q A β}
    {x : ι → β} {s₀ : S} {malAns : Q → A} {pred : ι → Bool}
    (hatt : P.IsDeterministicAttack x s₀ malAns pred) {i₀ i₁ : ι} (hne : pred i₀ ≠ pred i₁)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r failBitDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (pirSelectiveFailureDistGame P x s₀ malAns i₀)
        (pirSelectiveFailureDistGame P x s₀ malAns i₁) Within ε := by
  intro hsec
  have hadv : Game.advantage (pirSelectiveFailureDistGame P x s₀ malAns i₀ failBitDistinguisher n)
      (pirSelectiveFailureDistGame P x s₀ malAns i₁ failBitDistinguisher n) = 1 := by
    simpa [pirSelectiveFailureDistGame, failBitDistinguisher, ProbComp.eval_pure,
        selectiveFailureAdvantage, SelectiveFailure.Model.advantage, failureGame]
      using hatt.selectiveFailureAdvantage_eq_one hne
  exact absurd (hadv.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- When `pred i₀ = false` and `pred i₁ = true`, `failBitDistinguisher` achieves success probability
`1` in `pirSelectiveFailureGuessGame`, refuting `< 1` `Game.SuccWithin` bounds over arbitrary
`{Within}`. -/
theorem not_pirSelectiveFailureGuess_succWithin_lt {P : Scheme ι S R Q A β}
    {x : ι → β} {s₀ : S} {malAns : Q → A} {pred : ι → Bool}
    (hatt : P.IsDeterministicAttack x s₀ malAns pred) {i₀ i₁ : ι}
    (h0 : pred i₀ = false) (h1 : pred i₁ = true)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r failBitDistinguisher) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (pirSelectiveFailureGuessGame P x s₀ malAns i₀ i₁) Within ε := by
  intro hsec
  have hfp := failureGame_eq_pure_of_isDeterministicAttack hatt
  have hsuc : Game.succProbability
      (pirSelectiveFailureGuessGame P x s₀ malAns i₀ i₁ failBitDistinguisher n) = 1 := by
    have hev : pirSelectiveFailureGuessGame P x s₀ malAns i₀ i₁ failBitDistinguisher n =
        PMF.pure true := by
      simp only [pirSelectiveFailureGuessGame, failBitDistinguisher, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
      have hbr : ∀ b : Bool,
          ((ProbComp.eval (P.runWithServer x s₀ malAns (if b then i₁ else i₀))).bind fun out =>
            PMF.pure (decide (decide (out ≠ x (if b then i₁ else i₀)) = b))) = PMF.pure true := by
        intro b
        have hfg : ((ProbComp.eval (P.runWithServer x s₀ malAns (if b then i₁ else i₀))).map
            fun out => decide (out ≠ x (if b then i₁ else i₀))) =
            PMF.pure (pred (if b then i₁ else i₀)) := by
          have h := hfp (if b then i₁ else i₀)
          simp only [failureGame, SelectiveFailure.Model.failureGame,
            SelectiveFailure.Model.failureRun, selectiveFailureModel, ProbComp.eval_map] at h
          exact h
        have : ((ProbComp.eval (P.runWithServer x s₀ malAns (if b then i₁ else i₀))).bind fun out =>
            PMF.pure (decide (decide (out ≠ x (if b then i₁ else i₀)) = b))) =
            (PMF.pure (pred (if b then i₁ else i₀))).bind fun fail =>
              PMF.pure (decide (fail = b)) := by
          rw [← hfg, PMF.bind_map]
          rfl
        rw [this, PMF.pure_bind]
        cases b <;> simp [h0, h1]
      rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => hbr b]
      exact PMF.bind_const _ _
    simp [Game.succProbability, hev]
  exact absurd (hsuc.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- Matrix-balanced `P.rows ρ` fails concrete selective-failure indistinguishability (`< 1` error)
for `P.rowsFlipAttack` over arbitrary `{Within}`. -/
theorem not_rows_selectiveFailure_indistinguishableWithin_lt {P : Scheme ι S R Q Bool}
    {ρ : Type} [Fintype S] [DecidableEq ρ] (hcorrect : P.IsCorrect) (hxor : P.HasXorReconstruct)
    (x : ρ × ι → Bool) (s₀ : S) {j₀ j₁ : ρ} (hj : j₀ ≠ j₁) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r failBitDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (pirSelectiveFailureDistGame (P.rows ρ) x s₀ (P.rowsFlipAttack x s₀ j₀) (j₀, i₀))
        (pirSelectiveFailureDistGame (P.rows ρ) x s₀ (P.rowsFlipAttack x s₀ j₀) (j₁, i₁))
        Within ε :=
  not_pirSelectiveFailureDist_indistinguishableWithin_lt
    (isDeterministicAttack_rows hcorrect hxor x s₀ j₀) (by simp [hj.symm]) Within n r hw hε

/-- Block-lifted `(P.toBlock κ).toBitScheme` fails concrete selective-failure indistinguishability
(`< 1` error) under `P.toBlockBitFlipAttack` over arbitrary `{Within}`. -/
theorem not_toBlock_toBitScheme_selectiveFailure_indistinguishableWithin_lt
    {P : Scheme ι S R Q Bool} {κ : Type} [Fintype S] [DecidableEq κ] (hcorrect : P.IsCorrect)
    (hxor : P.HasXorReconstruct) (x : ι × κ → Bool) (s₀ : S) {b₀ b₁ : κ} (hb : b₀ ≠ b₁)
    (i₀ i₁ : ι) {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r failBitDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (pirSelectiveFailureDistGame (P.toBlock κ).toBitScheme x s₀
          (P.toBlockBitFlipAttack x s₀ b₀) (i₀, b₀))
        (pirSelectiveFailureDistGame (P.toBlock κ).toBitScheme x s₀
          (P.toBlockBitFlipAttack x s₀ b₀) (i₁, b₁))
        Within ε :=
  not_pirSelectiveFailureDist_indistinguishableWithin_lt
    (isDeterministicAttack_toBlock_toBitScheme hcorrect hxor x s₀ b₀) (by simp [hb.symm])
    Within n r hw hε

end DeterministicAttacks

section FamilyAttacks

/-- Covering-code emulation `K.scheme ι` fails concrete selective-failure indistinguishability
(`< 1`) under `K.coverFlipAttack` over arbitrary `{Within}`. -/
theorem not_radiusOneCover_selectiveFailure_indistinguishableWithin_lt {S D M ι : Type}
    [DecidableEq S] [Fintype D] [DecidableEq D] [DecidableEq M]
    [Fintype ι] [DecidableEq ι] (K : RadiusOneCover S D M)
    (x : (D → ι) → Bool) {w₀ : D → Bool} {s₀ : S} {r₀ : M} (k₀ : ι)
    (hcov : K.cover w₀ = (s₀, some r₀)) {i₀ i₁ : D → ι}
    (hi : i₀ (K.dir s₀ r₀) = k₀) (hi' : i₁ (K.dir s₀ r₀) ≠ k₀)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r failBitDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (pirSelectiveFailureDistGame (K.scheme ι) x s₀ (K.coverFlipAttack x s₀ r₀ k₀) i₀)
        (pirSelectiveFailureDistGame (K.scheme ι) x s₀ (K.coverFlipAttack x s₀ r₀ k₀) i₁)
        Within ε :=
  not_pirSelectiveFailureDist_indistinguishableWithin_lt
    (RadiusOneCover.isDeterministicAttack_scheme K x hcov k₀) (by simp [hi, hi']) Within n r hw hε

/-- Lagrange-reconstructed Shamir PIR fails concrete selective-failure indistinguishability (`< 1`)
under `P.lagrangeShiftAttack` whenever `Δ ≠ 0` and `Δ ≠ 1` and `x i₀ ≠ x i₁`. -/
theorem not_lagrange_selectiveFailure_indistinguishableWithin_lt {F ι S R Q : Type} [Field F]
    [Fintype S] [DecidableEq S] {params : Shamir.Params F S} {P : Scheme ι S R Q F}
    (hP : P.HasLagrangeReconstruct params) (x : ι → Bool) (s₀ : S) {Δ : F} (hΔ0 : Δ ≠ 0)
    (hΔ1 : Δ ≠ 1) {i₀ i₁ : ι} (hx : x i₀ ≠ x i₁)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r failBitDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (pirSelectiveFailureDistGame P x s₀ (P.lagrangeShiftAttack params x s₀ Δ) i₀)
        (pirSelectiveFailureDistGame P x s₀ (P.lagrangeShiftAttack params x s₀ Δ) i₁)
        Within ε :=
  not_pirSelectiveFailureDist_indistinguishableWithin_lt
    (hP.isDeterministicAttack x s₀ hΔ0 hΔ1) hx Within n r hw hε

/-- Concrete `= 1` selective-failure attack specialization for `PIR.shamir`. -/
theorem not_shamir_selectiveFailure_indistinguishableWithin_lt {F ι S : Type} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    (params : Shamir.Params F S) (x : ι → Bool) (s₀ : S) {Δ : F} (hΔ0 : Δ ≠ 0) (hΔ1 : Δ ≠ 1)
    {i₀ i₁ : ι} (hx : x i₀ ≠ x i₁)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r failBitDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (pirSelectiveFailureDistGame (PIR.shamir ι params) x s₀
          ((PIR.shamir ι params).lagrangeShiftAttack params x s₀ Δ) i₀)
        (pirSelectiveFailureDistGame (PIR.shamir ι params) x s₀
          ((PIR.shamir ι params).lagrangeShiftAttack params x s₀ Δ) i₁)
        Within ε :=
  not_lagrange_selectiveFailure_indistinguishableWithin_lt
    (hasLagrangeReconstruct_shamir params) x s₀ hΔ0 hΔ1 hx Within n r hw hε

/-- Concrete `= 1` selective-failure attack specialization for `PIR.shamirCube`. -/
theorem not_shamirCube_selectiveFailure_indistinguishableWithin_lt {F D ι S : Type} [Field F]
    [Fintype F] [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] (params : Shamir.Params F S)
    (hdeg : Fintype.card D * params.threshold < Fintype.card S) (x : (D → ι) → Bool) (s₀ : S)
    {Δ : F} (hΔ0 : Δ ≠ 0) (hΔ1 : Δ ≠ 1) {i₀ i₁ : D → ι} (hx : x i₀ ≠ x i₁)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r failBitDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (pirSelectiveFailureDistGame (PIR.shamirCube D ι params) x s₀
          ((PIR.shamirCube D ι params).lagrangeShiftAttack params x s₀ Δ) i₀)
        (pirSelectiveFailureDistGame (PIR.shamirCube D ι params) x s₀
          ((PIR.shamirCube D ι params).lagrangeShiftAttack params x s₀ Δ) i₁)
        Within ε := by
  exact not_lagrange_selectiveFailure_indistinguishableWithin_lt
    (hasLagrangeReconstruct_shamirCube params hdeg) x s₀ hΔ0 hΔ1 hx Within n r hw hε

end FamilyAttacks

end Cslib.Crypto.Protocols.PIR.Scheme
