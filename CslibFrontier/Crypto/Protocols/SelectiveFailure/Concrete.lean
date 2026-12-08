/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Protocols.SelectiveFailure

/-!
# Concrete-security games for selective failure

This module packages original library infrastructure connecting the abstract single-deviation
selective-failure model `Cslib.Crypto.Protocols.SelectiveFailure.Model` to the resource-indexed
concrete security predicates `Game.IndistinguishableWithin` and `Game.SuccWithin` (and was not
copied from an existing cslib PR).

For a fixed deviation `dev : Dev` and candidate secrets `w, w₀, w₁ : Secret`:
* `Model.selectiveFailureDistGame M dev w D _n` exposes the Boolean reconstruction-failure bit
  from `M.failureRun dev w` directly to a distinguisher `D : Bool → ProbComp Bool`;
* `Model.selectiveFailureGuessGame M dev w₀ w₁ D _n` wraps `Experiment.guessBit` around
  `M.failureRun dev (if b then w₁ else w₀) >>= D` to score hidden-bit prediction.

Both games ignore the trailing security-parameter argument `_n : ℕ` so that fixed-instance
selective-failure models plug directly into `Game.IndistinguishableWithin` and `Game.SuccWithin`.
Immunity results work uniformly across arbitrary `SelectiveFailure.Model` instances and via dot
notation on `Model.IsSelectiveFailureFree` (including `PIR.Scheme.IsSelectiveFailureFree`
instances `P.selectiveFailureModel x`). Quantitative refutations lower-bound distinguishing
advantage by `M.advantage dev w₀ w₁` and hidden-bit guessing probability via
`Game.succProbability_uniform_bool_beq`.

## Main definitions

* `Cslib.Crypto.Protocols.SelectiveFailure.Model.selectiveFailureDistGame`: concrete
  selective-failure distinguishing experiment.
* `Cslib.Crypto.Protocols.SelectiveFailure.Model.selectiveFailureGuessGame`: concrete hidden-bit
  guessing experiment built via `Experiment.guessBit` and `Model.failureRun`.

## Main results

* `Cslib.Crypto.Protocols.SelectiveFailure.Model.indistinguishableWithin_of_failureGame_eq`,
  `Cslib.Crypto.Protocols.SelectiveFailure.Model.guess_succWithin_of_failureGame_eq`: concrete
  `0`-advantage and `1 / 2`-guessing bounds whenever `M.failureGame dev w₀ = M.failureGame dev w₁`.
* `Cslib.Crypto.Protocols.SelectiveFailure.Model.IsSelectiveFailureFree.indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SelectiveFailure.Model.IsSelectiveFailureFree.guess_succWithin`: concrete
  selective-failure immunity bounds for any `IsSelectiveFailureFree` model.
* `Model.not_selectiveFailureDist_indistinguishableWithin_lt`,
  `Model.IsDeterministicAttack.not_selectiveFailureDist_indistinguishableWithin_lt`:
  quantitative and deterministic distinguishing refutations.
* `Model.coe_succProbability_selectiveFailureGuessGame_pure`,
  `Model.coe_succProbability_selectiveFailureGuessGame_not`,
  `Model.not_selectiveFailureGuess_succWithin_lt`,
  `Model.IsDeterministicAttack.not_selectiveFailureGuess_succWithin_lt`:
  exact guessing formulas and refutations for arbitrary `failureProb` and both bit orientations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  4.1.
* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval*][ChorGoldreichKushilevitzSudan1998], Sections 3–4.
* [O. Goldreich, *Foundations of Cryptography, Vol. 2: Basic Applications*][Goldreich2004],
  Chapter 7.
* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009], Section 2.
-/

public section

namespace Cslib.Crypto.Protocols.SelectiveFailure

open Cslib.Probability Cslib.Crypto
open scoped NNReal

section ConcreteGames

variable {Secret Dev Out : Type} [DecidableEq Out] (M : Model Secret Dev Out)

/-- Concrete selective-failure distinguishing experiment (`Game`) in which distinguisher
`D : Bool → ProbComp Bool` receives the Boolean reconstruction-failure bit
`decide (out ≠ M.target w)` produced by `M.failureRun dev w`.

Note that the trailing security-parameter argument `_n : ℕ` is ignored so fixed-instance models
plug directly into `Game.IndistinguishableWithin`. -/
@[expose] noncomputable def Model.selectiveFailureDistGame
    (dev : Dev) (w : Secret) (D : Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (M.failureRun dev w >>= D)

/-- Concrete selective-failure hidden-bit guessing experiment (`Game`) for candidate secrets
`w₀, w₁ : Secret`, defined via `Experiment.guessBit` and `M.failureRun`: a uniform bit `b` selects
`w₁` (`b = true`) or `w₀` (`b = false`), `D` receives the resulting failure indicator bit, and the
adversary wins iff its guess equals `b`.

Note that the trailing security-parameter argument `_n : ℕ` is ignored so fixed-instance models
plug directly into `Game.SuccWithin`. -/
@[expose] noncomputable def Model.selectiveFailureGuessGame
    (dev : Dev) (w₀ w₁ : Secret) (D : Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (Experiment.guessBit fun b => M.failureRun dev (if b then w₁ else w₀) >>= D)

/-- Unfold `Model.selectiveFailureDistGame` into a `PMF.bind` from `M.failureGame`. -/
theorem Model.selectiveFailureDistGame_eq_bind
    (dev : Dev) (w : Secret) (D : Bool → ProbComp Bool) (n : ℕ) :
    M.selectiveFailureDistGame dev w D n =
      (M.failureGame dev w).bind fun fail => ProbComp.eval (D fail) := by
  rw [Model.selectiveFailureDistGame, ProbComp.eval_bind, Model.failureGame]

/-- Passing the identity distinguisher `pure` to `selectiveFailureDistGame` yields `M.failureGame`
verbatim. -/
@[simp] theorem Model.selectiveFailureDistGame_pure (dev : Dev) (w : Secret) (n : ℕ) :
    M.selectiveFailureDistGame dev w pure n = M.failureGame dev w := by
  simp [Model.selectiveFailureDistGame_eq_bind]

/-- Passing negation `fun fail => pure (!fail)` to `selectiveFailureDistGame` complements
`M.failureGame`. -/
@[simp] theorem Model.selectiveFailureDistGame_not (dev : Dev) (w : Secret) (n : ℕ) :
    M.selectiveFailureDistGame dev w (fun fail => pure (!fail)) n =
      (M.failureGame dev w).map Bool.not := by
  simp only [Model.selectiveFailureDistGame_eq_bind, ProbComp.eval_pure]
  rfl

/-- Express `Model.selectiveFailureGuessGame` as the hidden-bit `PMF.bind` over
`Model.selectiveFailureDistGame`. -/
theorem Model.selectiveFailureGuessGame_eq_bind
    (dev : Dev) (w₀ w₁ : Secret) (D : Bool → ProbComp Bool) (n : ℕ) :
    M.selectiveFailureGuessGame dev w₀ w₁ D n =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (M.selectiveFailureDistGame dev (if bit then w₁ else w₀) D 0).map (· == bit) := by
  rw [Model.selectiveFailureGuessGame, Experiment.eval_guessBit]
  rfl

/-- If `M.failureGame dev w₀ = M.failureGame dev w₁`, then every distinguisher
`D : Bool → ProbComp Bool` achieves concrete advantage `0` between `w₀` and `w₁`. -/
theorem Model.indistinguishableWithin_of_failureGame_eq {dev : Dev} {w₀ w₁ : Secret}
    (heq : M.failureGame dev w₀ = M.failureGame dev w₁)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (M.selectiveFailureDistGame dev w₀)
      (M.selectiveFailureDistGame dev w₁) Within (fun _ _ => 0) := by
  intro n r D _
  simp [M.selectiveFailureDistGame_eq_bind, heq]

/-- If `M.failureGame dev w₀ = M.failureGame dev w₁`, then every distinguisher `D` predicts the
hidden secret bit with probability `1 / 2`. -/
theorem Model.guess_succWithin_of_failureGame_eq {dev : Dev} {w₀ w₁ : Secret}
    (heq : M.failureGame dev w₀ = M.failureGame dev w₁)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (M.selectiveFailureGuessGame dev w₀ w₁) Within
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro n r D _
  have hdist : ∀ bit : Bool,
      M.selectiveFailureDistGame dev (if bit then w₁ else w₀) D 0 =
        M.selectiveFailureDistGame dev w₀ D 0 := fun bit => by
    cases bit <;> simp [M.selectiveFailureDistGame_eq_bind, heq]
  rw [M.selectiveFailureGuessGame_eq_bind]
  simp only [hdist, Game.uniform_bool_bind_map_beq_const]
  norm_num [Game.succProbability, ENNReal.toNNReal_ofNat]

/-- Any `IsSelectiveFailureFree` model satisfies concrete `0`-error selective-failure
indistinguishability for every deviation `dev` and pair of secrets `w₀, w₁`. -/
theorem Model.IsSelectiveFailureFree.indistinguishableWithin
    {M : Model Secret Dev Out} (hfree : M.IsSelectiveFailureFree)
    (dev : Dev) (w₀ w₁ : Secret)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (M.selectiveFailureDistGame dev w₀)
      (M.selectiveFailureDistGame dev w₁) Within (fun _ _ => 0) :=
  M.indistinguishableWithin_of_failureGame_eq
    ((M.isSelectiveFailureFree_iff).mp hfree dev w₀ w₁) Within

/-- Any `IsSelectiveFailureFree` model bounds hidden-bit guessing probability by `1 / 2` for every
deviation `dev` and pair of secrets `w₀, w₁`. -/
theorem Model.IsSelectiveFailureFree.guess_succWithin
    {M : Model Secret Dev Out} (hfree : M.IsSelectiveFailureFree)
    (dev : Dev) (w₀ w₁ : Secret)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (M.selectiveFailureGuessGame dev w₀ w₁) Within
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  M.guess_succWithin_of_failureGame_eq
    ((M.isSelectiveFailureFree_iff).mp hfree dev w₀ w₁) Within

/-- Exact hidden-bit guessing success probability when passing the failure bit `fail ^^ flip` back
as the guess. -/
private theorem coe_succProbability_selectiveFailureGuessGame_xor
    (dev : Dev) (w₀ w₁ : Secret) (flip : Bool) (n : ℕ) :
    (Game.succProbability
        (M.selectiveFailureGuessGame dev w₀ w₁ (fun fail => pure (xor fail flip)) n) : ℝ) =
      (1 - (if flip then 1 - (M.failureProb dev w₀ : ℝ) else M.failureProb dev w₀) +
        (if flip then 1 - (M.failureProb dev w₁ : ℝ) else M.failureProb dev w₁)) / 2 := by
  have hprob : ∀ w : Secret,
      (Game.succProbability
          (M.selectiveFailureDistGame dev w (fun fail => pure (xor fail flip)) 0) : ℝ) =
        if flip then 1 - (M.failureProb dev w : ℝ) else M.failureProb dev w := by
    intro w
    cases flip
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      change (Game.succProbability (M.selectiveFailureDistGame dev w pure 0) : ℝ) =
        M.failureProb dev w
      rw [M.selectiveFailureDistGame_pure, Model.failureProb]
    · simp only [Bool.xor_true, ↓reduceIte]
      rw [M.selectiveFailureDistGame_not, Game.succProbability_not, Game.failProbability_eq,
        NNReal.coe_sub (Game.succProbability_le_one _), NNReal.coe_one, Model.failureProb]
  rw [M.selectiveFailureGuessGame_eq_bind, Game.succProbability_uniform_bool_beq]
  simp [hprob]

/-- Exact hidden-bit guessing probability of the direct distinguisher `pure`:
`(1 - M.failureProb dev w₀ + M.failureProb dev w₁) / 2`. -/
theorem Model.coe_succProbability_selectiveFailureGuessGame_pure
    (dev : Dev) (w₀ w₁ : Secret) (n : ℕ) :
    (Game.succProbability (M.selectiveFailureGuessGame dev w₀ w₁ pure n) : ℝ) =
      (1 - M.failureProb dev w₀ + M.failureProb dev w₁) / 2 := by
  simpa using coe_succProbability_selectiveFailureGuessGame_xor M dev w₀ w₁ false n

/-- Exact hidden-bit guessing probability of the negated distinguisher `fun fail => pure (!fail)`:
`(1 + M.failureProb dev w₀ - M.failureProb dev w₁) / 2`. -/
theorem Model.coe_succProbability_selectiveFailureGuessGame_not
    (dev : Dev) (w₀ w₁ : Secret) (n : ℕ) :
    (Game.succProbability
        (M.selectiveFailureGuessGame dev w₀ w₁ (fun fail => pure (!fail)) n) : ℝ) =
      (1 + M.failureProb dev w₀ - M.failureProb dev w₁) / 2 := by
  have h := coe_succProbability_selectiveFailureGuessGame_xor M dev w₀ w₁ true n
  simp only [Bool.xor_true, ↓reduceIte] at h
  rw [h]
  ring

/-- **Quantitative selective-failure distinguishing refutation.** Whenever `Within n r pure` and
`ε n r < M.advantage dev w₀ w₁`, `pure` refutes concrete `(Within, ε)`-indistinguishability. -/
theorem Model.not_selectiveFailureDist_indistinguishableWithin_lt
    {dev : Dev} {w₀ w₁ : Secret}
    {Resource : Type*} {Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r pure) (hε : ε n r < M.advantage dev w₀ w₁) :
    ¬ Game.IndistinguishableWithin (M.selectiveFailureDistGame dev w₀)
      (M.selectiveFailureDistGame dev w₁) Within ε := by
  intro h
  have hle := h n r pure hw
  rw [Model.selectiveFailureDistGame_pure, Model.selectiveFailureDistGame_pure] at hle
  exact absurd hε (not_lt_of_ge hle)

/-- Any deterministic selective failure attack with `pred w₀ ≠ pred w₁` refutes concrete
`Game.IndistinguishableWithin` for any bound `ε n r < 1` whenever `Within n r pure`. -/
theorem Model.IsDeterministicAttack.not_selectiveFailureDist_indistinguishableWithin_lt
    {M : Model Secret Dev Out} {dev : Dev} {pred : Secret → Bool}
    (hdet : M.IsDeterministicAttack dev pred) {w₀ w₁ : Secret} (hne : pred w₀ ≠ pred w₁)
    {Resource : Type*} {Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r pure) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (M.selectiveFailureDistGame dev w₀)
      (M.selectiveFailureDistGame dev w₁) Within ε :=
  M.not_selectiveFailureDist_indistinguishableWithin_lt hw (hdet.advantage_eq_one hne ▸ hε)

/-- **Quantitative selective-failure guessing refutation.** For arbitrary failure probabilities and
either orientation between `w₀` and `w₁`, whenever both `pure` and `fun fail => pure (!fail)` are
admissible at `(n, r)` and `ε n r < (1 + M.advantage dev w₀ w₁) / 2`, concrete
`(Within, ε)`-guessing security fails. -/
theorem Model.not_selectiveFailureGuess_succWithin_lt
    {dev : Dev} {w₀ w₁ : Secret}
    {Resource : Type*} {Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hpure : Within n r pure) (hnot : Within n r (fun fail => pure (!fail)))
    (hε : ε n r < (1 + M.advantage dev w₀ w₁) / 2) :
    ¬ Game.SuccWithin (M.selectiveFailureGuessGame dev w₀ w₁) Within ε := by
  intro h
  have hlt : (ε n r : ℝ) < (1 + (M.advantage dev w₀ w₁ : ℝ)) / 2 := by
    exact_mod_cast hε
  rw [Model.advantage, Game.coe_advantage] at hlt
  rcases le_total (Game.succProbability (M.failureGame dev w₀) : ℝ)
      (Game.succProbability (M.failureGame dev w₁) : ℝ) with hle | hle
  · have hsucc : (Game.succProbability (M.selectiveFailureGuessGame dev w₀ w₁ pure n) : ℝ) ≤
        ε n r := by
      exact_mod_cast h n r pure hpure
    rw [M.coe_succProbability_selectiveFailureGuessGame_pure, Model.failureProb,
      Model.failureProb] at hsucc
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlt
    linarith
  · have hsucc : (Game.succProbability
        (M.selectiveFailureGuessGame dev w₀ w₁ (fun fail => pure (!fail)) n) : ℝ) ≤ ε n r := by
      exact_mod_cast h n r (fun fail => pure (!fail)) hnot
    rw [M.coe_succProbability_selectiveFailureGuessGame_not, Model.failureProb,
      Model.failureProb] at hsucc
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt
    linarith

/-- Any deterministic selective failure attack with `pred w₀ ≠ pred w₁` refutes concrete
`Game.SuccWithin` for any bound `ε n r < 1` in either orientation (`pred w₀ = false, pred w₁ = true`
via `pure`, or `pred w₀ = true, pred w₁ = false` via `fun fail => pure (!fail)`). -/
theorem Model.IsDeterministicAttack.not_selectiveFailureGuess_succWithin_lt
    {M : Model Secret Dev Out} {dev : Dev} {pred : Secret → Bool}
    (hdet : M.IsDeterministicAttack dev pred) {w₀ w₁ : Secret} (hne : pred w₀ ≠ pred w₁)
    {Resource : Type*} {Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (if pred w₁ then pure else fun fail => pure (!fail)))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (M.selectiveFailureGuessGame dev w₀ w₁) Within ε := by
  intro h
  have hlt : (ε n r : ℝ) < 1 := by exact_mod_cast hε
  have hsucc : (Game.succProbability
      (M.selectiveFailureGuessGame dev w₀ w₁
        (if pred w₁ then pure else fun fail => pure (!fail)) n) : ℝ) ≤ ε n r := by
    exact_mod_cast h n r (if pred w₁ then pure else fun fail => pure (!fail)) hw
  cases hp₀ : pred w₀ <;> cases hp₁ : pred w₁
  · exact hne (hp₀.trans hp₁.symm)
  · simp only [hp₁, ↓reduceIte, M.coe_succProbability_selectiveFailureGuessGame_pure,
      hdet.failureProb_eq_zero hp₀, hdet.failureProb_eq_one hp₁] at hsucc
    norm_num at hsucc
    exact not_le_of_gt hε hsucc
  · simp only [hp₁, Bool.false_eq_true, ↓reduceIte,
      M.coe_succProbability_selectiveFailureGuessGame_not, hdet.failureProb_eq_one hp₀,
      hdet.failureProb_eq_zero hp₁] at hsucc
    norm_num at hsucc
    exact not_le_of_gt hε hsucc
  · exact hne (hp₀.trans hp₁.symm)

end ConcreteGames

end Cslib.Crypto.Protocols.SelectiveFailure
