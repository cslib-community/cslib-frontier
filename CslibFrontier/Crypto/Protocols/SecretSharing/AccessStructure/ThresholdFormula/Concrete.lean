/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete security for threshold-formula linear secret sharing

This module wraps `ThresholdFormula.toMonotoneSpanProgram` and linear secret sharing in concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` games, `0`-error privacy and reconstruction
theorems, exact `= 1` authorized-coalition distinguishing and guessing attacks, and the invalid
`k = 0` threshold compiler boundary:

* **Coalition view privacy (`formulaSourcePrivacyGame`, `formulaViewPrivacyGame`,
  `formulaSecretGuessGame`)**: for any valid threshold formula `φ`, injective nonzero evaluation
  points `pts`, and unauthorized coalition `U` (`(φ k).eval (U k) = false`), coalition views under
  any translation-invariant key source `Q k ∈ SourceClass.translationInvariant _` (in particular
  `PMF.uniformOfFintype`) have exact `0` distinguishing advantage
  (`formulaSourcePrivacy_indistinguishableWithin`, `formulaViewPrivacy_indistinguishableWithin`)
  and exact `1 / 2` bit-guessing probability (`formulaSecretGuess_unauthorized_succWithin`) across
  arbitrary distinguisher predicates `Within`.
* **Reconstruction soundness (`formulaReconstruct_eq_secret`, `formulaReconstructFailGame`)**:
  every valid authorized coalition `S` (`(φ k).eval S = true`) reconstructs `secret` via
  `linearReconstruct` (`formulaReconstruct_eq_secret`) or explicit row weights
  (`mspReconstructWeight_eq_secret`), giving exact `0` failure probability against arbitrary
  coalition-selecting adversaries (`formulaReconstructFail_succWithin`).
* **Exact `= 1` authorized-coalition breaks and invalid `k = 0` boundary**: on any authorized
  coalition `S` with `secret₀ k ≠ secret₁ k`, both `formulaReconstructDistinguisher` and the
  computable explicit-weight attacker `formulaWeightDistinguisher` achieve distinguishing
  advantage `1` (`not_formulaSourcePrivacy_indistinguishableWithin_of_authorized`,
  `not_formulaViewPrivacy_indistinguishableWithin_of_weight`) and guessing probability `1`
  (`not_formulaSecretGuess_succWithin_of_authorized`), while invalid `threshold 0 args` gates
  evaluate to `true` on `∅` yet compile to programs that leak `0` on `∅`
  (`threshold_zero_empty_privacy`).

Notice this module stays in the concrete fixed-parameter `Within` setting matching
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula` and makes no
machine-clock claims.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits
open Cslib.Probability
open scoped ENNReal NNReal Matrix

section Helpers

private theorem uniformBool_bind_decide_eq (b' : Bool) :
    (PMF.uniformOfFintype Bool).bind (fun b => PMF.pure (decide (b' = b))) =
      PMF.uniformOfFintype Bool := by
  ext x
  cases b' <;> cases x <;>
    simp [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]

private theorem bind_uniformBool_decide_const {α : Type*} (v : PMF α)
    (D : α → ProbComp Bool) :
    ((PMF.uniformOfFintype Bool).bind fun b =>
      v.bind fun x => (ProbComp.eval (D x)).map fun guess => decide (guess = b)) =
    PMF.uniformOfFintype Bool := by
  have hswap :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        v.bind fun x => (ProbComp.eval (D x)).map fun guess => decide (guess = b)) =
      (v.bind fun x => (ProbComp.eval (D x)).bind fun guess =>
        (PMF.uniformOfFintype Bool).bind fun b => PMF.pure (decide (guess = b))) := by
    rw [PMF.bind_comm]
    refine congrArg (v.bind ·) (funext fun x => ?_)
    dsimp only [PMF.map]
    rw [PMF.bind_comm]
    rfl
  rw [hswap]
  simp_rw [uniformBool_bind_decide_eq, PMF.bind_const]

end Helpers

section ConcretePrivacyGames

/-- Coalition view privacy game for a `MonotoneSpanProgram` family `P` under key source `Q`. -/
noncomputable def mspSourcePrivacyGame
    {F Party : ℕ → Type*} [∀ k, Field (F k)]
    (P : ∀ k, MonotoneSpanProgram (F k) (Party k))
    (Q : ∀ k, PMF (LinearKey (P k)))
    (s : ∀ k, Finset (Party k))
    (secret : ∀ k, F k)
    (D : ∀ k, ((i : s k) → LinearShare (P k) i.val) → ProbComp Bool)
    (k : ℕ) : Game :=
  (AccessStructure.viewDistOf (Q k) (linearShare (P k)) (s k) (secret k)).bind
    fun v => ProbComp.eval (D k v)

/-- Coalition view privacy game for `ThresholdFormula.toMonotoneSpanProgram` under source `Q`. -/
noncomputable def formulaSourcePrivacyGame
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (φ : ∀ k, ThresholdFormula (Party k))
    (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (Q : ∀ k, PMF (LinearKey ((φ k).toMonotoneSpanProgram (pts k) (hφ k))))
    (s : ∀ k, Finset (Party k)) (secret : ∀ k, F k)
    (D : ∀ k, ((i : s k) →
      LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
      ProbComp Bool)
    (k : ℕ) : Game :=
  mspSourcePrivacyGame (fun j => (φ j).toMonotoneSpanProgram (pts j) (hφ j)) Q s secret D k

/-- Coalition view privacy game for `ThresholdFormula.toMonotoneSpanProgram` under uniform keys
over finite fields. -/
noncomputable def formulaViewPrivacyGame
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)] [∀ k, DecidableEq (Party k)]
    {n : ℕ → ℕ} (pts : ∀ k, Fin (n k) → F k) (φ : ∀ k, ThresholdFormula (Party k))
    (hφ : ∀ k, (φ k).maxFanin ≤ n k) (s : ∀ k, Finset (Party k)) (secret : ∀ k, F k)
    (D : ∀ k, ((i : s k) →
      LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
      ProbComp Bool)
    (k : ℕ) : Game :=
  formulaSourcePrivacyGame pts φ hφ (fun _ => PMF.uniformOfFintype _) s secret D k

/-- Two-secret bit-guessing game for a `MonotoneSpanProgram` family `P` under key source `Q`. -/
noncomputable def mspSecretGuessGame
    {F Party : ℕ → Type*} [∀ k, Field (F k)]
    (P : ∀ k, MonotoneSpanProgram (F k) (Party k))
    (Q : ∀ k, PMF (LinearKey (P k)))
    (s : ∀ k, Finset (Party k))
    (secret₀ secret₁ : ∀ k, F k)
    (D : ∀ k, ((i : s k) → LinearShare (P k) i.val) → ProbComp Bool)
    (k : ℕ) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (AccessStructure.viewDistOf (Q k) (linearShare (P k)) (s k)
      (if b then secret₁ k else secret₀ k)).bind fun v =>
        (ProbComp.eval (D k v)).map fun guess => decide (guess = b)

/-- Two-secret bit-guessing game for `ThresholdFormula.toMonotoneSpanProgram` under uniform keys
over finite fields. -/
noncomputable def formulaSecretGuessGame
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)] [∀ k, DecidableEq (Party k)]
    {n : ℕ → ℕ} (pts : ∀ k, Fin (n k) → F k) (φ : ∀ k, ThresholdFormula (Party k))
    (hφ : ∀ k, (φ k).maxFanin ≤ n k) (s : ∀ k, Finset (Party k)) (secret₀ secret₁ : ∀ k, F k)
    (D : ∀ k, ((i : s k) →
      LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
      ProbComp Bool)
    (k : ℕ) : Game :=
  mspSecretGuessGame (fun j => (φ j).toMonotoneSpanProgram (pts j) (hφ j))
    (fun _ => PMF.uniformOfFintype _) s secret₀ secret₁ D k

/-- **Concrete `0`-error linear span-program view privacy (`Game.IndistinguishableWithin`, error
`0`)**: for any non-accepted coalition `s k` and translation-invariant key source `Q k`, views of
`secret₀` and `secret₁` have distinguishing advantage `0` across arbitrary `Within`. -/
theorem mspSourcePrivacy_indistinguishableWithin
    {F Party : ℕ → Type*} [∀ k, Field (F k)]
    (P : ∀ k, MonotoneSpanProgram (F k) (Party k))
    (Q : ∀ k, PMF (LinearKey (P k)))
    (hQ : ∀ k, Q k ∈ SourceClass.translationInvariant (LinearKey (P k)))
    (s : ∀ k, Finset (Party k)) (hs : ∀ k, ¬ (P k).Accepts (s k))
    (secret₀ secret₁ : ∀ k, F k)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ k, ((i : s k) → LinearShare (P k) i.val) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (mspSourcePrivacyGame P Q s secret₀)
      (mspSourcePrivacyGame P Q s secret₁)
      Within (fun _ _ => 0) := by
  intro k _ D _
  have hview :=
    linearView_eq_of_not_accepts (P k) (hQ k) (hs k) (secret₀ k) (secret₁ k)
  change Game.advantage
    ((AccessStructure.viewDistOf (Q k) (linearShare (P k)) (s k) (secret₀ k)).bind
      fun v => ProbComp.eval (D k v))
    ((AccessStructure.viewDistOf (Q k) (linearShare (P k)) (s k) (secret₁ k)).bind
      fun v => ProbComp.eval (D k v)) ≤ 0
  rw [hview, Game.advantage_self]

/-- **Concrete `0`-error threshold-formula privacy over translation-invariant sources
(`Game.IndistinguishableWithin`, error `0`)**. -/
theorem formulaSourcePrivacy_indistinguishableWithin
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (hpts_inj : ∀ k, Function.Injective (pts k))
    (hpts_nz : ∀ k i, pts k i ≠ 0) (φ : ∀ k, ThresholdFormula (Party k))
    (hvalid : ∀ k, (φ k).IsValid) (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (Q : ∀ k, PMF (LinearKey ((φ k).toMonotoneSpanProgram (pts k) (hφ k))))
    (hQ : ∀ k, Q k ∈ SourceClass.translationInvariant
      (LinearKey ((φ k).toMonotoneSpanProgram (pts k) (hφ k))))
    (U : ∀ k, Finset (Party k)) (hU : ∀ k, (φ k).eval (U k) = false)
    (secret₀ secret₁ : ∀ k, F k)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ k, ((i : U k) →
        LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (formulaSourcePrivacyGame pts φ hφ Q U secret₀)
      (formulaSourcePrivacyGame pts φ hφ Q U secret₁)
      Within (fun _ _ => 0) := by
  refine mspSourcePrivacy_indistinguishableWithin
    (fun k => (φ k).toMonotoneSpanProgram (pts k) (hφ k)) Q hQ U (fun k hacc => ?_)
    secret₀ secret₁ Within
  have hev := (ThresholdFormula.accepts_toMonotoneSpanProgram_iff
    (hpts_inj k) (hpts_nz k) (φ k) (hvalid k) (hφ k) (U k)).mp hacc
  rw [hU k] at hev
  exact Bool.false_ne_true hev

/-- **Concrete `0`-error threshold-formula uniform-key privacy (`Game.IndistinguishableWithin`,
error `0`)**. -/
theorem formulaViewPrivacy_indistinguishableWithin
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)] [∀ k, DecidableEq (Party k)]
    {n : ℕ → ℕ} (pts : ∀ k, Fin (n k) → F k) (hpts_inj : ∀ k, Function.Injective (pts k))
    (hpts_nz : ∀ k i, pts k i ≠ 0) (φ : ∀ k, ThresholdFormula (Party k))
    (hvalid : ∀ k, (φ k).IsValid) (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (U : ∀ k, Finset (Party k)) (hU : ∀ k, (φ k).eval (U k) = false)
    (secret₀ secret₁ : ∀ k, F k)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ k, ((i : U k) →
        LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (formulaViewPrivacyGame pts φ hφ U secret₀)
      (formulaViewPrivacyGame pts φ hφ U secret₁)
      Within (fun _ _ => 0) :=
  formulaSourcePrivacy_indistinguishableWithin pts hpts_inj hpts_nz φ hvalid hφ
    (fun _ => PMF.uniformOfFintype _)
    (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
    U hU secret₀ secret₁ Within

/-- **Concrete exact-`1 / 2` bit-guessing bound for unauthorized coalitions (`Game.SuccWithin`,
bound `1 / 2`)**. -/
theorem formulaSecretGuess_unauthorized_succWithin
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)] [∀ k, DecidableEq (Party k)]
    {n : ℕ → ℕ} (pts : ∀ k, Fin (n k) → F k) (hpts_inj : ∀ k, Function.Injective (pts k))
    (hpts_nz : ∀ k i, pts k i ≠ 0) (φ : ∀ k, ThresholdFormula (Party k))
    (hvalid : ∀ k, (φ k).IsValid) (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (U : ∀ k, Finset (Party k)) (hU : ∀ k, (φ k).eval (U k) = false)
    (secret₀ secret₁ : ∀ k, F k)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ k, ((i : U k) →
        LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
        ProbComp Bool) → Prop) :
    Game.SuccWithin
      (formulaSecretGuessGame pts φ hφ U secret₀ secret₁)
      Within (fun _ _ => 1 / 2) := by
  intro k _ D _
  let P := (φ k).toMonotoneSpanProgram (pts k) (hφ k)
  have hnot : ¬ P.Accepts (U k) := by
    intro hacc
    have hev := (ThresholdFormula.accepts_toMonotoneSpanProgram_iff
      (hpts_inj k) (hpts_nz k) (φ k) (hvalid k) (hφ k) (U k)).mp hacc
    rw [hU k] at hev
    exact Bool.false_ne_true hev
  have hview :
      AccessStructure.viewDistOf (PMF.uniformOfFintype (LinearKey P))
        (linearShare P) (U k) (secret₁ k) =
      AccessStructure.viewDistOf (PMF.uniformOfFintype (LinearKey P))
        (linearShare P) (U k) (secret₀ k) :=
    linearView_eq_of_not_accepts P
      (SourceClass.uniformOfFintype_mem_translationInvariant _) hnot (secret₁ k) (secret₀ k)
  have hgame : formulaSecretGuessGame pts φ hφ U secret₀ secret₁ D k =
      PMF.uniformOfFintype Bool := by
    dsimp only [formulaSecretGuessGame, mspSecretGuessGame]
    have hbranch :
        (fun b : Bool =>
          (AccessStructure.viewDistOf (PMF.uniformOfFintype (LinearKey P))
            (linearShare P) (U k)
            (if b then secret₁ k else secret₀ k)).bind fun v =>
              (ProbComp.eval (D k v)).map fun guess => decide (guess = b)) =
        (fun b : Bool =>
          (AccessStructure.viewDistOf (PMF.uniformOfFintype (LinearKey P))
            (linearShare P) (U k) (secret₀ k)).bind fun v =>
              (ProbComp.eval (D k v)).map fun guess => decide (guess = b)) := by
      funext b
      cases b
      · rfl
      · exact congrArg (PMF.bind · _) hview
    rw [hbranch]
    exact bind_uniformBool_decide_const _ (D k)
  rw [hgame, Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
  simp only [Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  exact le_rfl

end ConcretePrivacyGames

section ReconstructionSoundness

/-- For any valid `φ` with injective nonzero `pts`, any authorized coalition `S` recovers `secret`
via `linearReconstruct`. -/
theorem formulaReconstruct_eq_secret
    {F Party : Type*} [Field F] [DecidableEq Party] {n : ℕ}
    (pts : Fin n → F) (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n)
    (S : Finset Party) (hs : φ.eval S = true)
    (key : LinearKey (φ.toMonotoneSpanProgram pts hφ)) (secret : F) :
    linearReconstruct (φ.toMonotoneSpanProgram pts hφ) S
      (fun i : S => linearShare (φ.toMonotoneSpanProgram pts hφ) key secret i.val) =
      secret := by
  have hacc := (ThresholdFormula.accepts_toMonotoneSpanProgram_iff hpts_inj hpts_nz φ
    hvalid hφ S).mpr hs
  exact linearReconstruct_linearShare (φ.toMonotoneSpanProgram pts hφ) key secret hacc

/-- Explicit row-weight reconstruction for any valid `MonotoneSpanProgram` witness `w` summing to
`P.target`. -/
theorem mspReconstructWeight_eq_secret
    {F Party : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) {S : Finset Party}
    (w : (i : S) → Fin (P.rowDim i.val) → F)
    (hw : ∑ i : S, Matrix.vecMul (w i) (P.matrix i.val) = P.target)
    (key : LinearKey P) (secret : F) :
    ∑ i : S, dotProduct (w i) (linearShare P key secret i.val) = secret :=
  sum_dotProduct_linearShare_eq_secret P key secret w hw

/-- Coalition-selection reconstruction failure game over an arbitrary key source `Q`. -/
noncomputable def formulaReconstructFailGame
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)]
    [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (φ : ∀ k, ThresholdFormula (Party k))
    (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (Q : ∀ k, PMF (LinearKey ((φ k).toMonotoneSpanProgram (pts k) (hφ k))))
    (secret : ∀ k, F k)
    (A : ∀ k, ProbComp (Finset (Party k)))
    (k : ℕ) : Game :=
  let P := (φ k).toMonotoneSpanProgram (pts k) (hφ k)
  (Q k).bind fun key =>
    (ProbComp.eval (A k)).map fun (S : Finset (Party k)) =>
      let v : (i : S) → LinearShare P i.val := fun i => linearShare P key (secret k) i.val
      decide ((φ k).eval S = true ∧ linearReconstruct P S v ≠ secret k)

/-- **Concrete `0`-error threshold-formula reconstruction soundness (`Game.SuccWithin`, error
`0`)**: no adversary selecting an authorized coalition `S` (`(φ k).eval S = true`) can cause
`linearReconstruct` to fail over any key source `Q` and resource predicate `Within`. -/
theorem formulaReconstructFail_succWithin
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)]
    [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (hpts_inj : ∀ k, Function.Injective (pts k))
    (hpts_nz : ∀ k i, pts k i ≠ 0) (φ : ∀ k, ThresholdFormula (Party k))
    (hvalid : ∀ k, (φ k).IsValid) (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (Q : ∀ k, PMF (LinearKey ((φ k).toMonotoneSpanProgram (pts k) (hφ k))))
    (secret : ∀ k, F k)
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, ProbComp (Finset (Party k))) → Prop) :
    Game.SuccWithin (formulaReconstructFailGame pts φ hφ Q secret) Within (fun _ _ => 0) := by
  intro k _ A _
  have hzero : formulaReconstructFailGame pts φ hφ Q secret A k = PMF.pure false := by
    dsimp only [formulaReconstructFailGame]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun S _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    exact congrArg PMF.pure (decide_eq_false_iff_not.mpr fun ⟨hs, hne⟩ =>
      hne (formulaReconstruct_eq_secret (pts k) (hpts_inj k) (hpts_nz k) (φ k)
        (hvalid k) (hφ k) S hs key (secret k)))
  rw [hzero]
  simp [Game.succProbability]

end ReconstructionSoundness

section ConcreteAuthorizedBreaksAndBoundary

/-- Noncomputable authorized-coalition distinguisher using `linearReconstruct`. -/
noncomputable def mspReconstructDistinguisher
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)]
    (P : ∀ k, MonotoneSpanProgram (F k) (Party k))
    (S : ∀ k, Finset (Party k)) (secret₀ : ∀ k, F k) :
    ∀ k, ((i : S k) → LinearShare (P k) i.val) → ProbComp Bool :=
  fun k v => pure (decide (linearReconstruct (P k) (S k) v = secret₀ k))

/-- Noncomputable authorized-coalition bit-guessing attacker using `linearReconstruct`. -/
noncomputable def mspSecretGuessDistinguisher
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)]
    (P : ∀ k, MonotoneSpanProgram (F k) (Party k))
    (S : ∀ k, Finset (Party k)) (secret₀ : ∀ k, F k) :
    ∀ k, ((i : S k) → LinearShare (P k) i.val) → ProbComp Bool :=
  fun k v => pure (!decide (linearReconstruct (P k) (S k) v = secret₀ k))

/-- Computable authorized-coalition distinguisher using explicit row weights `w`. -/
def mspWeightDistinguisher
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)]
    (P : ∀ k, MonotoneSpanProgram (F k) (Party k))
    (S : ∀ k, Finset (Party k))
    (w : ∀ k, (i : S k) → Fin ((P k).rowDim i.val) → F k)
    (secret₀ : ∀ k, F k) :
    ∀ k, ((i : S k) → LinearShare (P k) i.val) → ProbComp Bool :=
  fun k v => pure (decide (∑ i : S k, dotProduct (w k i) (v i) = secret₀ k))

/-- Computable authorized-coalition bit-guessing attacker using explicit row weights `w`. -/
def mspWeightGuessDistinguisher
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)]
    (P : ∀ k, MonotoneSpanProgram (F k) (Party k))
    (S : ∀ k, Finset (Party k))
    (w : ∀ k, (i : S k) → Fin ((P k).rowDim i.val) → F k)
    (secret₀ : ∀ k, F k) :
    ∀ k, ((i : S k) → LinearShare (P k) i.val) → ProbComp Bool :=
  fun k v => pure (!decide (∑ i : S k, dotProduct (w k i) (v i) = secret₀ k))

/-- Noncomputable authorized-coalition distinguisher specialized to
`ThresholdFormula.toMonotoneSpanProgram`. -/
noncomputable def formulaReconstructDistinguisher
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)]
    [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (φ : ∀ k, ThresholdFormula (Party k))
    (hφ : ∀ k, (φ k).maxFanin ≤ n k) (S : ∀ k, Finset (Party k)) (secret₀ : ∀ k, F k) :
    ∀ k, ((i : S k) →
      LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
      ProbComp Bool :=
  mspReconstructDistinguisher (fun j => (φ j).toMonotoneSpanProgram (pts j) (hφ j)) S secret₀

/-- Computable authorized-coalition distinguisher with explicit row weights `w`, specialized to
`ThresholdFormula.toMonotoneSpanProgram`. -/
def formulaWeightDistinguisher
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)] [∀ k, DecidableEq (Party k)]
    {n : ℕ → ℕ} (pts : ∀ k, Fin (n k) → F k) (φ : ∀ k, ThresholdFormula (Party k))
    (hφ : ∀ k, (φ k).maxFanin ≤ n k) (S : ∀ k, Finset (Party k))
    (w : ∀ k, (i : S k) →
      Fin (((φ k).toMonotoneSpanProgram (pts k) (hφ k)).rowDim i.val) → F k)
    (secret₀ : ∀ k, F k) :
    ∀ k, ((i : S k) →
      LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
      ProbComp Bool :=
  mspWeightDistinguisher (fun j => (φ j).toMonotoneSpanProgram (pts j) (hφ j)) S w secret₀

/-- **Exact `= 1` authorized-coalition break over arbitrary key source `Q`**: any valid authorized
coalition `S k` (`(φ k).eval (S k) = true`) with `secret₀ k ≠ secret₁ k` distinguishes secrets
with advantage `= 1`, refuting `Game.IndistinguishableWithin` for any bound `< 1`. -/
theorem not_formulaSourcePrivacy_indistinguishableWithin_of_authorized
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (F k)]
    [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (hpts_inj : ∀ k, Function.Injective (pts k))
    (hpts_nz : ∀ k i, pts k i ≠ 0) (φ : ∀ k, ThresholdFormula (Party k))
    (hvalid : ∀ k, (φ k).IsValid) (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (Q : ∀ k, PMF (LinearKey ((φ k).toMonotoneSpanProgram (pts k) (hφ k))))
    (S : ∀ k, Finset (Party k)) (secret₀ secret₁ : ∀ k, F k)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ k, ((i : S k) →
        LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
        ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ k r, (φ k).eval (S k) = true ∧ secret₀ k ≠ secret₁ k ∧ ε k r < 1 ∧
      Within k r (formulaReconstructDistinguisher pts φ hφ S secret₀)) :
    ¬ Game.IndistinguishableWithin
        (formulaSourcePrivacyGame pts φ hφ Q S secret₀)
        (formulaSourcePrivacyGame pts φ hφ Q S secret₁) Within ε := by
  intro hsec
  obtain ⟨k, r, hs, hne, hε, hw⟩ := hwitness
  have h0 : formulaSourcePrivacyGame pts φ hφ Q S secret₀
      (formulaReconstructDistinguisher pts φ hφ S secret₀) k = PMF.pure true := by
    dsimp only [formulaSourcePrivacyGame, mspSourcePrivacyGame, formulaReconstructDistinguisher,
      mspReconstructDistinguisher, AccessStructure.viewDistOf]
    rw [PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    simp [formulaReconstruct_eq_secret (pts k) (hpts_inj k) (hpts_nz k) (φ k)
      (hvalid k) (hφ k) (S k) hs key (secret₀ k)]
  have h1 : formulaSourcePrivacyGame pts φ hφ Q S secret₁
      (formulaReconstructDistinguisher pts φ hφ S secret₀) k = PMF.pure false := by
    dsimp only [formulaSourcePrivacyGame, mspSourcePrivacyGame, formulaReconstructDistinguisher,
      mspReconstructDistinguisher, AccessStructure.viewDistOf]
    rw [PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    simp [formulaReconstruct_eq_secret (pts k) (hpts_inj k) (hpts_nz k) (φ k)
      (hvalid k) (hφ k) (S k) hs key (secret₁ k), hne.symm]
  have hadv := hsec k r (formulaReconstructDistinguisher pts φ hφ S secret₀) hw
  rw [h0, h1, Game.advantage_pure_false] at hadv
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hadv
  exact (not_le_of_gt hε) hadv

/-- **Exact `= 1` authorized-coalition break using explicit computable row weights `w`**: any
witness `w` summing to `(toMonotoneSpanProgram ...).target` distinguishes `secret₀ k` from
`secret₁ k` with advantage `= 1`. -/
theorem not_formulaViewPrivacy_indistinguishableWithin_of_weight
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (φ : ∀ k, ThresholdFormula (Party k))
    (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (S : ∀ k, Finset (Party k))
    (w : ∀ k, (i : S k) →
      Fin (((φ k).toMonotoneSpanProgram (pts k) (hφ k)).rowDim i.val) → F k)
    (secret₀ secret₁ : ∀ k, F k)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ k, ((i : S k) →
        LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
        ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ k r,
      ∑ i : S k, Matrix.vecMul (w k i)
        (((φ k).toMonotoneSpanProgram (pts k) (hφ k)).matrix i.val) =
        ((φ k).toMonotoneSpanProgram (pts k) (hφ k)).target ∧
      secret₀ k ≠ secret₁ k ∧ ε k r < 1 ∧
      Within k r (formulaWeightDistinguisher pts φ hφ S w secret₀)) :
    ¬ Game.IndistinguishableWithin
        (formulaViewPrivacyGame pts φ hφ S secret₀)
        (formulaViewPrivacyGame pts φ hφ S secret₁) Within ε := by
  intro hsec
  obtain ⟨k, r, hsum, hne, hε, hw⟩ := hwitness
  have h0 : formulaViewPrivacyGame pts φ hφ S secret₀
      (formulaWeightDistinguisher pts φ hφ S w secret₀) k = PMF.pure true := by
    dsimp only [formulaViewPrivacyGame, formulaSourcePrivacyGame, mspSourcePrivacyGame,
      formulaWeightDistinguisher, mspWeightDistinguisher, AccessStructure.viewDistOf]
    rw [PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    rw [ProbComp.eval_pure, mspReconstructWeight_eq_secret _ (w k) hsum key (secret₀ k)]
    simp
  have h1 : formulaViewPrivacyGame pts φ hφ S secret₁
      (formulaWeightDistinguisher pts φ hφ S w secret₀) k = PMF.pure false := by
    dsimp only [formulaViewPrivacyGame, formulaSourcePrivacyGame, mspSourcePrivacyGame,
      formulaWeightDistinguisher, mspWeightDistinguisher, AccessStructure.viewDistOf]
    rw [PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    rw [ProbComp.eval_pure, mspReconstructWeight_eq_secret _ (w k) hsum key (secret₁ k)]
    simp [hne.symm]
  have hadv := hsec k r (formulaWeightDistinguisher pts φ hφ S w secret₀) hw
  rw [h0, h1, Game.advantage_pure_false] at hadv
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hadv
  exact (not_le_of_gt hε) hadv

/-- **Exact `= 1` authorized-coalition secret-guessing break (`Game.SuccWithin`)**: on any valid
authorized coalition `S k` with `secret₀ k ≠ secret₁ k`, `mspSecretGuessDistinguisher` guesses `b`
with probability `= 1`, refuting `Game.SuccWithin` for any bound `< 1`. -/
theorem not_formulaSecretGuess_succWithin_of_authorized
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (hpts_inj : ∀ k, Function.Injective (pts k))
    (hpts_nz : ∀ k i, pts k i ≠ 0) (φ : ∀ k, ThresholdFormula (Party k))
    (hvalid : ∀ k, (φ k).IsValid) (hφ : ∀ k, (φ k).maxFanin ≤ n k)
    (S : ∀ k, Finset (Party k)) (secret₀ secret₁ : ∀ k, F k)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ k, ((i : S k) →
        LinearShare ((φ k).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
        ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ k r, (φ k).eval (S k) = true ∧ secret₀ k ≠ secret₁ k ∧ ε k r < 1 ∧
      Within k r (mspSecretGuessDistinguisher
        (fun j => (φ j).toMonotoneSpanProgram (pts j) (hφ j)) S secret₀)) :
    ¬ Game.SuccWithin (formulaSecretGuessGame pts φ hφ S secret₀ secret₁) Within ε := by
  intro hsec
  obtain ⟨k, r, hs, hne, hε, hw⟩ := hwitness
  let D := mspSecretGuessDistinguisher
    (fun j => (φ j).toMonotoneSpanProgram (pts j) (hφ j)) S secret₀
  have hgame : formulaSecretGuessGame pts φ hφ S secret₀ secret₁ D k = PMF.pure true := by
    dsimp only [formulaSecretGuessGame, mspSecretGuessGame, D, mspSecretGuessDistinguisher,
      AccessStructure.viewDistOf]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans
      (PMF.bind_const _ _)
    rw [PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun key _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    cases b
    · have hrec := formulaReconstruct_eq_secret (pts k) (hpts_inj k) (hpts_nz k) (φ k)
        (hvalid k) (hφ k) (S k) hs key (secret₀ k)
      simp [hrec]
    · have hrec := formulaReconstruct_eq_secret (pts k) (hpts_inj k) (hpts_nz k) (φ k)
        (hvalid k) (hφ k) (S k) hs key (secret₁ k)
      simp [hrec, hne.symm]
  have hprob := hsec k r D hw
  rw [hgame] at hprob
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hprob
  exact (not_le_of_gt hε) hprob

/-- An invalid `k = 0` threshold gate always evaluates to `true` on `∅`. -/
theorem threshold_zero_eval_empty {Party : Type*} [DecidableEq Party]
    (args : List (ThresholdFormula Party)) :
    (ThresholdFormula.threshold 0 args).eval ∅ = true := by
  simp [ThresholdFormula.eval_threshold]

/-- An invalid `k = 0` threshold gate fails `ThresholdFormula.IsValid`. -/
theorem threshold_zero_not_isValid {Party : Type*} (args : List (ThresholdFormula Party)) :
    ¬ (ThresholdFormula.threshold 0 args).IsValid := by
  simp [ThresholdFormula.isValid_threshold_iff]

/-- **Invalid `k = 0` compiler boundary**: although `(threshold 0 args).eval ∅ = true`, the
compiled span program still rejects `∅` and therefore has `0` distinguishing advantage on `∅` over
any translation-invariant key source `Q`. -/
theorem threshold_zero_empty_privacy
    {F Party : ℕ → Type*} [∀ k, Field (F k)] [∀ k, DecidableEq (Party k)] {n : ℕ → ℕ}
    (pts : ∀ k, Fin (n k) → F k) (args : ∀ k, List (ThresholdFormula (Party k)))
    (hφ : ∀ k, (ThresholdFormula.threshold 0 (args k)).maxFanin ≤ n k)
    (Q : ∀ k, PMF (LinearKey
      ((ThresholdFormula.threshold 0 (args k)).toMonotoneSpanProgram (pts k) (hφ k))))
    (hQ : ∀ k, Q k ∈ SourceClass.translationInvariant
      (LinearKey
        ((ThresholdFormula.threshold 0 (args k)).toMonotoneSpanProgram (pts k) (hφ k))))
    (secret₀ secret₁ : ∀ k, F k)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ k, ((i : (∅ : Finset (Party k))) →
        LinearShare
          ((ThresholdFormula.threshold 0 (args k)).toMonotoneSpanProgram (pts k) (hφ k)) i.val) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (formulaSourcePrivacyGame pts (fun k => .threshold 0 (args k)) hφ Q (fun _ => ∅) secret₀)
      (formulaSourcePrivacyGame pts (fun k => .threshold 0 (args k)) hφ Q (fun _ => ∅) secret₁)
      Within (fun _ _ => 0) :=
  mspSourcePrivacy_indistinguishableWithin
    (fun k => (ThresholdFormula.threshold 0 (args k)).toMonotoneSpanProgram (pts k) (hφ k))
    Q hQ (fun _ => ∅) (fun _ => MonotoneSpanProgram.not_accepts_empty _) secret₀ secret₁ Within

end ConcreteAuthorizedBreaksAndBoundary

end Cslib.Crypto.Protocols.SecretSharing
