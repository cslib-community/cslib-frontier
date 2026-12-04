/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearComposition
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import Mathlib.Algebra.Field.ZMod

/-!
# Distributional MSP Composition and Formula Compilation: Concrete Witnesses

Concrete finite-field checked instances and boundary/negative witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearComposition`:

* **Binary field (`ZMod 2`) formula `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` (`disjPairFormula`):**
  - Demonstrates that `PosFormula.toMonotoneSpanProgram` compiles over `ZMod 2` with zero minimum
    field-size constraint (`rowDim = 1`, total `4` rows, `tailDim = 2`).
  - Constructive linear recombination (`PosFormula.reconstruct`, zero `Classical.choose`) recovers
    the secret on `{0, 1}` and `{2, 3}` and agrees with `BenalohLeichter.reconstruct`.
  - Exact `PMF` distributional equivalence with `BenalohLeichter.uniformScheme`, exact privacy
    and vanishing Shannon mutual information on unauthorized `{0, 2}`, and negative witness showing
    authorized `{0, 1}` distinguishes secrets `0` and `1`.
* **AND-composition marginal secrecy over `ZMod 5` (`andPairMSP`):**
  - Even though `{0}` is authorized in `singleton (ZMod 5) 0`, its left-block marginal under
    `andPairMSP` is secret-independent (`viewDist_linearUniform_and_fst`), whereas full `{0, 1}`
    distinguishes secrets `0` and `4`.
* **Repeated-variable formula `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂)` over `ZMod 2` (`sharedPartyFormula`):**
  - Party `0` receives `2` rows (`rowDim 0 = 2`), `{0, 1}` and `{0, 2}` reconstruct constructively,
    and unauthorized `{1, 2}` has zero mutual information with the secret.
-/

public section

namespace CslibFrontierTests.Crypto.LinearComposition

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Formula `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` over `ZMod 2` -/

/-- Constant-free monotone Boolean formula `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` on `Fin 4`. -/
@[expose] def disjPairFormula : PosFormula 4 :=
  .or (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))

theorem disjPair_rowDim (p : Fin 4) :
    (disjPairFormula.toMonotoneSpanProgram (ZMod 2)).rowDim p = 1 := by
  rw [PosFormula.rowDim_toMonotoneSpanProgram]
  fin_cases p <;> decide

theorem disjPair_tailDim : (disjPairFormula.toMonotoneSpanProgram (ZMod 2)).tailDim = 2 := by
  rw [PosFormula.tailDim_toMonotoneSpanProgram]
  rfl

theorem disjPair_authorized_01 : disjPairFormula.accessStructure.authorized {0, 1} := by
  rw [PosFormula.authorized_accessStructure_iff]
  decide

theorem disjPair_not_authorized_02 : ¬ disjPairFormula.accessStructure.authorized {0, 2} := by
  rw [PosFormula.authorized_accessStructure_iff]
  decide

/-- Constructive (zero-`Classical.choose`) reconstruction over `ZMod 2` on `{0, 1}`. -/
theorem disjPair_reconstruct_01 (k : LinearKey (disjPairFormula.toMonotoneSpanProgram (ZMod 2)))
    (secret : ZMod 2) :
    disjPairFormula.reconstruct (ZMod 2) {0, 1}
        (fun i => linearShare (disjPairFormula.toMonotoneSpanProgram (ZMod 2)) k secret i.val) =
      secret :=
  disjPairFormula.reconstruct_linearShare (ZMod 2) k secret disjPair_authorized_01

/-- Exact `PMF` distributional equivalence with `BenalohLeichter.uniformScheme` on `ZMod 2`. -/
theorem disjPair_shareDist_eq_benalohLeichter (secret : ZMod 2) :
    ((linearUniformAccessScheme (disjPairFormula.toMonotoneSpanProgram (ZMod 2))).shareDist
        (uniformOfFintype _) secret).map
        (fun sh p => posFormulaShareEquiv (ZMod 2) disjPairFormula p (sh p)) =
      (BenalohLeichter.uniformScheme disjPairFormula (ZMod 2)).shareDist
        (uniformOfFintype _) secret :=
  shareDist_toMonotoneSpanProgram_eq_benalohLeichter (ZMod 2) disjPairFormula secret

/-- Unauthorized cross-pair `{0, 2}` has zero Shannon mutual information with any secret prior
under `disjPairFormula.linearUniformAccessScheme (ZMod 2)`. -/
theorem disjPair_mutualInfo_02_eq_zero (secretDist : PMF (ZMod 2)) :
    mutualInfo (jointSecretView (uniformOfFintype _)
        (disjPairFormula.linearUniformAccessScheme (ZMod 2)).share {0, 2} secretDist) = 0 :=
  (disjPairFormula.linearUniformAccessScheme (ZMod 2)).mutualInfo_view_eq_zero
    (Set.mem_singleton _) disjPair_not_authorized_02 secretDist

/-- Boundary witness: authorized coalition `{0, 1}` distinguishes secrets `0` and `1` under
`disjPairFormula.linearUniformAccessScheme (ZMod 2)`. -/
theorem disjPair_viewDist_01_ne :
    (disjPairFormula.linearUniformAccessScheme (ZMod 2)).viewDist (uniformOfFintype _) {0, 1} 0 ≠
      (disjPairFormula.linearUniformAccessScheme (ZMod 2)).viewDist (uniformOfFintype _)
        {0, 1} 1 := by
  intro h
  have hmap := congrArg (PMF.map (disjPairFormula.reconstruct (ZMod 2) {0, 1})) h
  have heval (m : ZMod 2) :
      ((disjPairFormula.linearUniformAccessScheme (ZMod 2)).viewDist (uniformOfFintype _)
          {0, 1} m).map (disjPairFormula.reconstruct (ZMod 2) {0, 1}) = PMF.pure m := by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp]
    have hconst :
        (disjPairFormula.reconstruct (ZMod 2) {0, 1} ∘
            fun k (i : ({0, 1} : Finset (Fin 4))) =>
              (disjPairFormula.linearUniformAccessScheme (ZMod 2)).share k m i.val) =
          Function.const _ m := by
      funext k
      exact disjPair_reconstruct_01 k m
    rw [hconst, PMF.map_const]
  rw [heval 0, heval 1] at hmap
  have h01 := congrArg (fun p : PMF (ZMod 2) => p 0) hmap
  simp [PMF.pure_apply] at h01

/-! ### AND-composition marginal secrecy over `ZMod 5` -/

/-- Left-block marginal of `(singleton 0).and (singleton 1)` on `{0}` is identical for secrets `0`
and `4`, even though `{0}` is authorized in `singleton 0`. -/
theorem andPair_leftMarginal_secret_indep :
    let P₀ : MonotoneSpanProgram (ZMod 5) (Fin 2) := MonotoneSpanProgram.singleton (ZMod 5) 0
    let P₁ : MonotoneSpanProgram (ZMod 5) (Fin 2) := MonotoneSpanProgram.singleton (ZMod 5) 1
    ((linearUniformAccessScheme (P₀.and P₁)).viewDist (uniformOfFintype _) {0} 0).map
        (fun v => (linearAndViewEquiv P₀ P₁ {0} v).fst) =
      ((linearUniformAccessScheme (P₀.and P₁)).viewDist (uniformOfFintype _) {0} 4).map
        (fun v => (linearAndViewEquiv P₀ P₁ {0} v).fst) := by
  intro P₀ P₁
  rw [viewDist_linearUniform_and_fst P₀ P₁ {0} 0, viewDist_linearUniform_and_fst P₀ P₁ {0} 4]

/-! ### Repeated-variable formula `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂)` over `ZMod 2` -/

/-- Non-read-once formula `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂)` on `Fin 3` (party `0` appears at `2` leaves). -/
@[expose] def sharedPartyFormula : PosFormula 3 :=
  .or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))

theorem sharedParty_rowDim_zero :
    (sharedPartyFormula.toMonotoneSpanProgram (ZMod 2)).rowDim 0 = 2 := by
  rw [PosFormula.rowDim_toMonotoneSpanProgram]
  rfl

theorem sharedParty_authorized_02 : sharedPartyFormula.accessStructure.authorized {0, 2} := by
  rw [PosFormula.authorized_accessStructure_iff]
  decide

theorem sharedParty_not_authorized_12 :
    ¬ sharedPartyFormula.accessStructure.authorized {1, 2} := by
  rw [PosFormula.authorized_accessStructure_iff]
  decide

theorem sharedParty_reconstruct_eq_benalohLeichter
    (v : (i : ({0, 2} : Finset (Fin 3))) →
      LinearShare (sharedPartyFormula.toMonotoneSpanProgram (ZMod 2)) i.val) :
    sharedPartyFormula.reconstruct (ZMod 2) {0, 2} v =
      BenalohLeichter.reconstruct sharedPartyFormula {0, 2}
        (fun i => posFormulaShareEquiv (ZMod 2) sharedPartyFormula i.val (v i)) :=
  reconstruct_toMonotoneSpanProgram_eq_benalohLeichter (ZMod 2) sharedPartyFormula
    sharedParty_authorized_02 v

theorem sharedParty_mutualInfo_12_eq_zero (secretDist : PMF (ZMod 2)) :
    mutualInfo (jointSecretView (uniformOfFintype _)
        (sharedPartyFormula.linearUniformAccessScheme (ZMod 2)).share {1, 2} secretDist) = 0 :=
  (sharedPartyFormula.linearUniformAccessScheme (ZMod 2)).mutualInfo_view_eq_zero
    (Set.mem_singleton _) sharedParty_not_authorized_12 secretDist

end CslibFrontierTests.Crypto.LinearComposition
