/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearComposition
import CslibFrontierTests.Crypto.Massey
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Distributional AND Marginal Secrecy and Constructive Formula Recombination: Concrete Witnesses

Standalone private tests and boundary/negative witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearComposition`:

* **Binary field (`ZMod 2`) formula `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` (`Massey.formulaBin`):**
  - Boundary witness showing authorized `{0, 1}` distinguishes secrets `0` and `1` via
    constructive recombination `PosFormula.reconstruct`.
* **AND-composition marginal secrecy vs joint recovery over `ZMod 5` (`andPair`):**
  - `{0}` is authorized in `singleton (ZMod 5) 0`, yet its left-block marginal under
    `(singleton 0).and (singleton 1)` is identical for secrets `0` and `4`
    (`viewDist_linearUniform_and_fst`), while `{0, 1}` distinguishes `0` and `4`.
* **Non-read-once formula `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂)` over `ZMod 2` (`sharedPartyFormula`):**
  - Party `0` holds `2` rows (`rowDim 0 = 2`), concrete share evaluation of
    `PosFormula.reconstruct` agrees identically with `BenalohLeichter.reconstruct` via
    `reconstruct_posFormulaMSP_eq_benalohLeichter`, and full sharing recovers the secret on
    `{0, 2}`.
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

/-! ### Binary-field formula `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` over `ZMod 2` -/

private theorem formulaBin_viewDist_01_ne :
    (linearUniformAccessScheme (posFormulaMSP (ZMod 2) Massey.formulaBin)).viewDist
        (uniformOfFintype _) {0, 1} 0 ≠
      (linearUniformAccessScheme (posFormulaMSP (ZMod 2) Massey.formulaBin)).viewDist
        (uniformOfFintype _) {0, 1} 1 := by
  intro h
  have hauth : Massey.formulaBin.accessStructure.authorized {0, 1} := by
    rw [PosFormula.authorized_accessStructure_iff]
    decide
  have hmap := congrArg (PMF.map (Massey.formulaBin.reconstruct (ZMod 2) {0, 1})) h
  have heval (m : ZMod 2) :
      ((linearUniformAccessScheme (posFormulaMSP (ZMod 2) Massey.formulaBin)).viewDist
          (uniformOfFintype _) {0, 1} m).map (Massey.formulaBin.reconstruct (ZMod 2) {0, 1}) =
        PMF.pure m := by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp]
    have hconst :
        (Massey.formulaBin.reconstruct (ZMod 2) {0, 1} ∘
            fun k (i : ({0, 1} : Finset (Fin 4))) =>
              (linearUniformAccessScheme (posFormulaMSP (ZMod 2) Massey.formulaBin)).share
                k m i.val) =
          Function.const _ m := by
      funext k
      exact Massey.formulaBin.reconstruct_linearShare (ZMod 2) k m hauth
    rw [hconst, PMF.map_const]
  rw [heval 0, heval 1] at hmap
  have h01 := congrArg (fun p : PMF (ZMod 2) => p 0) hmap
  simp [PMF.pure_apply] at h01

/-! ### AND-composition left-block marginal secrecy vs `{0, 1}` recovery over `ZMod 5` -/

private abbrev leftPartyMSP : MonotoneSpanProgram (ZMod 5) (Fin 2) :=
  MonotoneSpanProgram.singleton (ZMod 5) 0

private abbrev rightPartyMSP : MonotoneSpanProgram (ZMod 5) (Fin 2) :=
  MonotoneSpanProgram.singleton (ZMod 5) 1

private theorem andPair_leftMarginal_secret_indep :
    ((linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0} 0).map
        (fun v (i : ({0} : Finset (Fin 2))) r₁ =>
          v i (Fin.castAdd (rightPartyMSP.rowDim i.val) r₁)) =
      ((linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0} 4).map
        (fun v (i : ({0} : Finset (Fin 2))) r₁ =>
          v i (Fin.castAdd (rightPartyMSP.rowDim i.val) r₁)) := by
  rw [viewDist_linearUniform_and_fst leftPartyMSP rightPartyMSP {0} 0,
    viewDist_linearUniform_and_fst leftPartyMSP rightPartyMSP {0} 4]

private theorem andPair_viewDist_01_ne :
    (linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0, 1} 0 ≠
      (linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
        (uniformOfFintype _) {0, 1} 4 := by
  intro h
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
  have hmap := congrArg (PMF.map comb) h
  have heval (m : ZMod 5) :
      ((linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).viewDist
          (uniformOfFintype _) {0, 1} m).map comb = PMF.pure m := by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp]
    have hconst :
        (comb ∘ fun k (i : ({0, 1} : Finset (Fin 2))) =>
            (linearUniformAccessScheme (leftPartyMSP.and rightPartyMSP)).share k m i.val) =
          Function.const _ m := by
      funext k
      exact sum_dotProduct_linearShare_eq_secret (leftPartyMSP.and rightPartyMSP) k m w hw
    rw [hconst, PMF.map_const]
  rw [heval 0, heval 4] at hmap
  have h04 := congrArg (fun p : PMF (ZMod 5) => p 0) hmap
  rw [PMF.pure_apply, PMF.pure_apply] at h04
  split_ifs at h04 with h1 h2
  · exact absurd h2 (by decide)
  · exact one_ne_zero h04
  · exact absurd rfl h1
  · exact absurd rfl h1

/-! ### Non-read-once formula `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂)` over `ZMod 2` -/

private def sharedPartyFormula : PosFormula 3 :=
  .or (.and (.var 0) (.var 1)) (.and (.var 0) (.var 2))

private theorem sharedParty_rowDim_zero :
    (posFormulaMSP (ZMod 2) sharedPartyFormula).rowDim 0 = 2 := by
  rw [posFormulaMSP_rowDim]
  rfl

private theorem sharedParty_authorized_02 :
    sharedPartyFormula.accessStructure.authorized {0, 2} := by
  rw [PosFormula.authorized_accessStructure_iff]
  decide

private theorem sharedParty_not_authorized_12 :
    ¬ sharedPartyFormula.accessStructure.authorized {1, 2} := by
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

private theorem sharedParty_linearShare_reconstruct_concrete :
    let k : LinearKey (posFormulaMSP (ZMod 2) sharedPartyFormula) := ![1, 1]
    sharedPartyFormula.reconstruct (ZMod 2) {0, 2}
        (fun i => linearShare (posFormulaMSP (ZMod 2) sharedPartyFormula) k 1 i.val) = 1 :=
  sharedPartyFormula.reconstruct_linearShare (ZMod 2) ![1, 1] 1 sharedParty_authorized_02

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
