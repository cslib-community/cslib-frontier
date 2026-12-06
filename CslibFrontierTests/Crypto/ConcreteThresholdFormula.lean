/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontierTests.Crypto.ThresholdFormulaMSP
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Concrete Security Tests for ThresholdFormula Linear Secret Sharing

End-to-end concrete `Game.IndistinguishableWithin` privacy bounds, hidden-bit guessing checks,
authorized reconstruction separations, and invalid `k = 0` boundary checks exercising
`ThresholdFormula.toMonotoneSpanProgram` via `linearAccessScheme` / `linearUniformAccessScheme`,
`Cslib.Crypto.Protocols.SecretSharing.AccessStructure.Concrete`,
`Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt`, `Cslib.Crypto.Game.HiddenBit`, and the
shared fixtures from `CslibFrontierTests.Crypto.ThresholdFormulaMSP`.
-/

namespace CslibFrontierTests.Crypto.ConcreteThresholdFormula

open Cslib
open Cslib.Circuits
open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open CslibFrontierTests.Crypto.ThresholdFormulaMSP
open scoped NNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def nestedScheme :
    AccessScheme (ZMod 5) (LinearKey nestedMSP5) (Fin 4) (LinearShare nestedMSP5) :=
  linearAccessScheme nestedMSP5

private noncomputable def nestedUniformScheme :
    AccessScheme (ZMod 5) (LinearKey nestedMSP5) (Fin 4) (LinearShare nestedMSP5) :=
  linearUniformAccessScheme nestedMSP5

private def nestedWeights01Reconstruct
    (v : (i : authSet01) → LinearShare nestedMSP5 i.val) : ZMod 5 :=
  ∑ i : authSet01, dotProduct (weights01 i) (v i)

/-- Unauthorized repeated-party coalition `unauthSet13` achieves zero `accessSchemeViewGame`
advantage under every translation-invariant key distribution and every `Within`. -/
private theorem nestedFormula_unauth13_zero_advantage
    (P : ∀ _ : ℕ, PMF (LinearKey nestedMSP5))
    (hP : ∀ κ, P κ ∈ SourceClass.translationInvariant (LinearKey nestedMSP5))
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ _ : ℕ, ((i : unauthSet13) → LinearShare nestedMSP5 i.val) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => nestedScheme) P (fun _ => unauthSet13)
        (fun _ => 1) (fun _ => 3) false)
      (accessSchemeViewGame (fun _ => nestedScheme) P (fun _ => unauthSet13)
        (fun _ => 1) (fun _ => 3) true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin (fun _ => nestedScheme) P (fun _ => unauthSet13)
    hP (fun _ => by rw [nestedScheme, linearAccessScheme_access]; exact nestedMSP5_not_accepts_13)
    (fun _ => 1) (fun _ => 3) Within

/-- Unauthorized coalition `unauthSet02` has zero `accessSchemeViewGame` advantage over
`nestedUniformScheme`. -/
private theorem nestedFormula_unauth02_zero_advantage {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ _ : ℕ, ((i : unauthSet02) → LinearShare nestedMSP5 i.val) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
        (fun _ => unauthSet02) (fun _ => 1) (fun _ => 3) false)
      (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
        (fun _ => unauthSet02) (fun _ => 1) (fun _ => 3) true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin (fun _ => nestedUniformScheme)
    (fun _ => PMF.uniformOfFintype _) (fun _ => unauthSet02)
    (fun _ => Set.mem_singleton _)
    (fun _ => by
      rw [nestedUniformScheme, linearUniformAccessScheme_access]
      exact nestedMSP5_not_accepts_02)
    (fun _ => 1) (fun _ => 3) Within

/-- Guessing a uniform hidden bit from `unauthSet13`'s view succeeds with probability exact `1 / 2`
for any translation-invariant key distribution `P`. -/
private theorem nestedFormula_unauth13_guessBit_eq_half
    (P : ∀ _ : ℕ, PMF (LinearKey nestedMSP5))
    (hP : ∀ κ, P κ ∈ SourceClass.translationInvariant (LinearKey nestedMSP5))
    (D : ∀ _ : ℕ, ((i : unauthSet13) → LinearShare nestedMSP5 i.val) → Game) (κ : ℕ) :
    (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun b =>
      (accessSchemeViewGame (fun _ => nestedScheme) P (fun _ => unauthSet13)
        (fun _ => 1) (fun _ => 3) b D κ).map (· == b)) : ℝ) = 1 / 2 := by
  have hview :
      accessSchemeViewGame (fun _ => nestedScheme) P (fun _ => unauthSet13)
          (fun _ => 1) (fun _ => 3) false D κ =
        accessSchemeViewGame (fun _ => nestedScheme) P (fun _ => unauthSet13)
          (fun _ => 1) (fun _ => 3) true D κ := by
    have hnot : ¬ nestedScheme.access.authorized unauthSet13 := by
      rw [nestedScheme, linearAccessScheme_access]
      exact nestedMSP5_not_accepts_13
    simpa only [accessSchemeViewGame, Bool.false_eq_true, ↓reduceIte] using
      congrArg (·.bind (D κ)) (nestedScheme.viewDist_eq_of_not_authorized (hP κ) hnot 1 3)
  rw [Game.succProbability_uniform_bool_beq, hview]
  ring

private theorem nestedFormula_unauth13_guessBit_succWithin
    (P : ∀ _ : ℕ, PMF (LinearKey nestedMSP5))
    (hP : ∀ κ, P κ ∈ SourceClass.translationInvariant (LinearKey nestedMSP5))
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ _ : ℕ, ((i : unauthSet13) → LinearShare nestedMSP5 i.val) → Game) → Prop) :
    Game.SuccWithin
      (fun D κ => (PMF.uniformOfFintype Bool).bind fun b =>
        (accessSchemeViewGame (fun _ => nestedScheme) P (fun _ => unauthSet13)
          (fun _ => 1) (fun _ => 3) b D κ).map (· == b))
      Within (fun _ _ => 1 / 2) := by
  intro κ _ D _
  have heq :
      ((Game.succProbability ((PMF.uniformOfFintype Bool).bind fun b =>
        (accessSchemeViewGame (fun _ => nestedScheme) P (fun _ => unauthSet13)
          (fun _ => 1) (fun _ => 3) b D κ).map (· == b)) : ℝ)) = ((1 / 2 : ℝ≥0) : ℝ) := by
    simpa [NNReal.coe_div, NNReal.coe_ofNat] using
      nestedFormula_unauth13_guessBit_eq_half P hP D κ
  exact le_of_eq (NNReal.coe_injective heq)

private theorem nestedAuth01_weights_eval (b : Bool) :
    accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
      (fun _ => authSet01) (fun _ => 1) (fun _ => 3) b
      (fun _ v => ProbComp.eval
        (accessSchemeReconstructDistinguisher nestedWeights01Reconstruct (3 : ZMod 5) v)) 0 =
      PMF.pure b := by
  simp only [accessSchemeViewGame, AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.bind_map]
  refine PMF.bind_eq_pure_of_forall_mem_support fun key _ => ?_
  have hrec : nestedWeights01Reconstruct (nestedUniformScheme.view authSet01 key
      (if b then (3 : ZMod 5) else 1)) = if b then (3 : ZMod 5) else 1 :=
    sum_dotProduct_linearShare_eq_secret nestedMSP5 key (if b then (3 : ZMod 5) else 1)
      weights01 nestedMSP5_explicit_vecMul_01
  change ProbComp.eval (accessSchemeReconstructDistinguisher nestedWeights01Reconstruct
    (3 : ZMod 5) (nestedUniformScheme.view authSet01 key (if b then (3 : ZMod 5) else 1))) =
      PMF.pure b
  rw [accessSchemeReconstructDistinguisher, ProbComp.eval_pure, hrec]
  cases b <;> exact congrArg PMF.pure (by decide)

/-- Explicit computable weight vector `weights01` on repeated-party coalition `authSet01` achieves
distinguishing advantage `1` via `advantage_accessSchemeViewGame_reconstruct` and refutes
`< 1 / 2` via `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem nestedFormula_auth01_weights_break_half :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
        (fun _ => authSet01) (fun _ => 1) (fun _ => 3) false)
      (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
        (fun _ => authSet01) (fun _ => 1) (fun _ => 3) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  let D : ∀ _ : ℕ, ((i : authSet01) → LinearShare nestedMSP5 i.val) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher nestedWeights01Reconstruct (3 : ZMod 5) v)
  refine Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_
  have hadv :
      Game.advantage
        (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
          (fun _ => authSet01) (fun _ => 1) (fun _ => 3) false D 0)
        (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
          (fun _ => authSet01) (fun _ => 1) (fun _ => 3) true D 0) = 1 :=
    advantage_accessSchemeViewGame_reconstruct (fun _ => nestedUniformScheme)
      (fun _ => PMF.uniformOfFintype _) (fun _ => authSet01) (fun _ => 1) (fun _ => 3) 0
      nestedWeights01Reconstruct D (fun _ => rfl) (by decide)
      (fun key _ => sum_dotProduct_linearShare_eq_secret nestedMSP5 key 1 weights01
        nestedMSP5_explicit_vecMul_01)
      (fun key _ => sum_dotProduct_linearShare_eq_secret nestedMSP5 key 3 weights01
        nestedMSP5_explicit_vecMul_01)
  rw [hadv]
  norm_num

/-- Authorized hidden-bit guessing on `authSet01` via `weights01` achieves probability `1`, refuting
any `< 3 / 4` `Game.SuccWithin` bound. -/
private theorem nestedFormula_auth01_weights_guessBit_breaks :
    ¬ Game.SuccWithin
      (fun (D : ∀ _ : ℕ, ((i : authSet01) → LinearShare nestedMSP5 i.val) → Game) κ =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
            (fun _ => authSet01) (fun _ => 1) (fun _ => 3) b D κ).map (· == b))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro hsec
  let D : ∀ _ : ℕ, ((i : authSet01) → LinearShare nestedMSP5 i.val) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher nestedWeights01Reconstruct (3 : ZMod 5) v)
  have hprob :
      (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun b =>
        (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
          (fun _ => authSet01) (fun _ => 1) (fun _ => 3) b D 0).map (· == b)) : ℝ) = 1 := by
    rw [Game.succProbability_uniform_bool_beq,
      nestedAuth01_weights_eval false, nestedAuth01_weights_eval true]
    simp [Game.succProbability, PMF.pure_apply]
  have hle :
      ((Game.succProbability ((PMF.uniformOfFintype Bool).bind fun b =>
        (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
          (fun _ => authSet01) (fun _ => 1) (fun _ => 3) b D 0).map (· == b)) : ℝ≥0) : ℝ) ≤
      ((3 / 4 : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr (hsec 0 () D trivial)
  rw [hprob] at hle
  norm_num at hle

/-- Authorized coalition `authSet01` also achieves distinguishing advantage `1` through
`advantage_accessSchemeViewGame_authorized`, refuting `< 1 / 2`. -/
private theorem nestedFormula_auth01_reconstruct_break_half :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
        (fun _ => authSet01) (fun _ => 1) (fun _ => 3) false)
      (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
        (fun _ => authSet01) (fun _ => 1) (fun _ => 3) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  let D : ∀ _ : ℕ, ((i : authSet01) → LinearShare nestedMSP5 i.val) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher
      (nestedUniformScheme.reconstruct authSet01) (3 : ZMod 5) v)
  refine Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_
  have hadv :
      Game.advantage
        (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
          (fun _ => authSet01) (fun _ => 1) (fun _ => 3) false D 0)
        (accessSchemeViewGame (fun _ => nestedUniformScheme) (fun _ => PMF.uniformOfFintype _)
          (fun _ => authSet01) (fun _ => 1) (fun _ => 3) true D 0) = 1 :=
    advantage_accessSchemeViewGame_authorized (fun _ => nestedUniformScheme)
      (fun _ => PMF.uniformOfFintype _) (fun _ => authSet01) (fun _ => 1) (fun _ => 3) 0 D
      (fun _ => rfl) (by decide) (by
        rw [nestedUniformScheme, linearUniformAccessScheme_access]
        exact nestedMSP5_accepts_01_witness)
  rw [hadv]
  norm_num

/-- Invalid `k = 0` boundary (`zeroThreshold`): `zeroThreshold.eval ∅ = true`,
`¬ zeroThreshold.IsValid`, no `MonotoneSpanProgram` over `ℚ` realizes `zeroThreshold`, and the
empty coalition `∅` has zero view advantage over *any* key distribution `Q` (without requiring
`translationInvariant`, which would be vacuous over `ℚ` when `tailDim ≥ 1`). -/
private theorem zeroThreshold_empty_boundary {F : ℕ → Type*} [∀ κ, Field (F κ)]
    (P₀ : ∀ κ, MonotoneSpanProgram (F κ) (Fin 1))
    (Q : ∀ κ, PMF (LinearKey (P₀ κ)))
    (m₀ m₁ : ∀ κ, F κ) {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ κ, ((i : (∅ : Finset (Fin 1))) → LinearShare (P₀ κ) i.val) → Game) → Prop) :
    zeroThreshold.eval ∅ = true ∧ ¬ zeroThreshold.IsValid ∧
    (∀ P : MonotoneSpanProgram ℚ (Fin 1),
      P.accessStructure ≠ zeroThreshold.accessStructure) ∧
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun κ => linearAccessScheme (P₀ κ)) Q (fun _ => ∅) m₀ m₁ false)
      (accessSchemeViewGame (fun κ => linearAccessScheme (P₀ κ)) Q (fun _ => ∅) m₀ m₁ true)
      Within (fun _ _ => 0) := by
  refine ⟨zeroThreshold_eval_empty, zeroThreshold_not_valid, no_msp_realizes_zeroThreshold ℚ, ?_⟩
  intro κ _ D _
  have hview :
      (linearAccessScheme (P₀ κ)).viewDist (Q κ) ∅ (m₀ κ) =
        (linearAccessScheme (P₀ κ)).viewDist (Q κ) ∅ (m₁ κ) := by
    simp only [AccessScheme.viewDist, AccessStructure.viewDistOf]
    refine congrArg ((Q κ).map ·) (funext fun key => funext fun i => ?_)
    exact False.elim (Finset.notMem_empty i.val i.property)
  simp only [accessSchemeViewGame, Bool.false_eq_true, ↓reduceIte, hview, Game.advantage_self,
    le_refl]

end CslibFrontierTests.Crypto.ConcreteThresholdFormula
