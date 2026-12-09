/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearComposition
import CslibFrontier.Probability.PMF.Support
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Distributional AND Marginal Secrecy and Constructive Formula Recombination: Concrete Witnesses

Standalone private tests and boundary/negative witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearComposition`:

* **AND-composition block marginals vs joint recovery over `ZMod 5` (`andPair`):**
  - On the same authorized coalition `{0, 1}` of `(singleton 0).and (singleton 1)`, both nonempty
    block marginals (`viewDist_linearUniform_and_fst` and `viewDist_linearUniform_and_snd`) are
    identical for secrets `0` and `4`, while the joint view on `{0, 1}` distinguishes `0` and `4`.
* **Non-read-once formula `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂)` over `ZMod 2` (`sharedPartyFormula`):**
  - On authorized `{0, 2}` where party `0` holds two rows, concrete evaluation of
    `PosFormula.reconstruct` agrees with `BenalohLeichter.reconstruct` via
    `reconstruct_posFormulaMSP_eq_benalohLeichter`.
* **Materiality of authorization guard on `PosFormula.reconstruct`:**
  - On unauthorized `{0}` for `x₀ ∧ x₁` over `ZMod 2` with left share `1`,
    `PosFormula.reconstruct` returns `1` whereas `BenalohLeichter.reconstruct` returns `0`
    (`and_unauthorized_reconstruct_ne_benalohLeichter`), showing why
    `reconstruct_posFormulaMSP_eq_benalohLeichter` requires `φ.accessStructure.authorized S`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.LinearComposition

open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### AND-composition block marginals vs joint `{0, 1}` recovery over `ZMod 5` -/

private abbrev leftPartyMSP : MonotoneSpanProgram (ZMod 5) (Fin 2) :=
  MonotoneSpanProgram.singleton (ZMod 5) 0

private abbrev rightPartyMSP : MonotoneSpanProgram (ZMod 5) (Fin 2) :=
  MonotoneSpanProgram.singleton (ZMod 5) 1

private theorem andPair_marginals_secret_indep :
    ((linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0, 1} 0).map
        (fun v (i : ({0, 1} : Finset (Fin 2))) r₁ =>
          v i (Fin.castAdd (rightPartyMSP.rowDim i.val) r₁)) =
      ((linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0, 1} 4).map
        (fun v (i : ({0, 1} : Finset (Fin 2))) r₁ =>
          v i (Fin.castAdd (rightPartyMSP.rowDim i.val) r₁)) ∧
    ((linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0, 1} 0).map
        (fun v (i : ({0, 1} : Finset (Fin 2))) r₂ =>
          v i (Fin.natAdd (leftPartyMSP.rowDim i.val) r₂)) =
      ((linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0, 1} 4).map
        (fun v (i : ({0, 1} : Finset (Fin 2))) r₂ =>
          v i (Fin.natAdd (leftPartyMSP.rowDim i.val) r₂)) := by
  refine ⟨?_, ?_⟩
  · rw [viewDist_linearUniform_and_fst leftPartyMSP rightPartyMSP {0, 1} 0,
      viewDist_linearUniform_and_fst leftPartyMSP rightPartyMSP {0, 1} 4]
  · rw [viewDist_linearUniform_and_snd leftPartyMSP rightPartyMSP {0, 1} 0,
      viewDist_linearUniform_and_snd leftPartyMSP rightPartyMSP {0, 1} 4]

private theorem andPair_viewDist_01_ne :
    (linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0, 1} 0 ≠
      (linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0, 1} 4 := by
  let w := MonotoneSpanProgram.recombWeightsAnd leftPartyMSP rightPartyMSP
    (MonotoneSpanProgram.recombWeightsSingleton (ZMod 5) 0 {0, 1})
    (MonotoneSpanProgram.recombWeightsSingleton (ZMod 5) 1 {0, 1})
  have hw :
      ∑ i : ({0, 1} : Finset (Fin 2)),
          Matrix.vecMul (w i) ((leftPartyMSP.and rightPartyMSP).matrix i.val) =
        (leftPartyMSP.and rightPartyMSP).target :=
    MonotoneSpanProgram.sum_vecMul_recombWeightsAnd leftPartyMSP rightPartyMSP _ _
      (MonotoneSpanProgram.sum_vecMul_recombWeightsSingleton 0 (by decide))
      (MonotoneSpanProgram.sum_vecMul_recombWeightsSingleton 1 (by decide))
  let comb : ((i : ({0, 1} : Finset (Fin 2))) →
      LinearShare (leftPartyMSP.and rightPartyMSP) i.val) → ZMod 5 :=
    fun v => ∑ i : ({0, 1} : Finset (Fin 2)), dotProduct (w i) (v i)
  have heval (m : ZMod 5) :
      ((linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
          (uniformOfFintype _) {0, 1} m).map comb = PMF.pure m := by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp, map_eq_pure_iff]
    intro k _
    exact sum_dotProduct_linearShare_eq_secret (leftPartyMSP.and rightPartyMSP) k m w hw
  exact ne_of_map_eq_pure (heval 0) (heval 4) (by decide)

/-! ### Non-read-once formula `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂)` over `ZMod 2` -/

private def sharedPartyFormula : PosFormula 3 :=
  .or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))

private theorem sharedParty_authorized_02 :
    sharedPartyFormula.accessStructure.authorized {0, 2} := by
  rw [PosFormula.authorized_accessStructure_iff]
  decide

private theorem sharedParty_reconstruct_concrete :
    let v : (i : ({0, 2} : Finset (Fin 3))) →
        LinearShare (posFormulaMSP (ZMod 2) sharedPartyFormula) i.val :=
      fun i => match i with
        | ⟨0, _⟩ => ![0, 1]
        | ⟨2, _⟩ => ![0]
    sharedPartyFormula.reconstruct (ZMod 2) {0, 2} v =
        BenalohLeichter.reconstruct sharedPartyFormula {0, 2}
          (fun i => (posFormulaPartyShareEquiv (ZMod 2) sharedPartyFormula i.val).symm (v i)) ∧
      sharedPartyFormula.reconstruct (ZMod 2) {0, 2} v = 1 := by
  intro v
  refine ⟨reconstruct_posFormulaMSP_eq_benalohLeichter (ZMod 2) sharedPartyFormula
    sharedParty_authorized_02 v, ?_⟩
  decide

private theorem and_unauthorized_reconstruct_ne_benalohLeichter :
    let φ : PosFormula 2 := .and (.var 0) (.var 1)
    let v : (i : ({0} : Finset (Fin 2))) → LinearShare (posFormulaMSP (ZMod 2) φ) i.val :=
      fun i => match i with
        | ⟨0, _⟩ => ![1]
    ¬ φ.accessStructure.authorized {0} ∧
      φ.reconstruct (ZMod 2) {0} v = 1 ∧
      BenalohLeichter.reconstruct φ {0}
        (fun i => (posFormulaPartyShareEquiv (ZMod 2) φ i.val).symm (v i)) = 0 := by
  intro φ v
  refine ⟨?_, ?_, ?_⟩
  · rw [PosFormula.authorized_accessStructure_iff]
    decide
  · decide
  · simp only [φ, BenalohLeichter.reconstruct, BenalohLeichter.reconstruct?]
    decide

end CslibFrontierTests.Crypto.LinearComposition
