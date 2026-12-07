/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.Concrete
public import CslibFrontier.Crypto.Protocols.FRI.BatchJohnsonSoundness
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Concrete `(t, q, ε)` `Game.SuccWithin` Security for FRI, Batched FRI, and BCS-FRI

This module packages the `ℝ≥0∞` soundness bounds of `FRI.JohnsonSoundness` and
`FRI.BatchJohnsonSoundness` into `Cslib.Crypto.Game.SuccWithin` concrete security statements over
`ℝ≥0` using the generic BCS ROM concrete predicates, budget structures, and error formula
(`BCSBudget`, `BCSProverVerifierBudget`, `BCSWithinCost`, `BCSWithinProverVerifierCost`,
`bcsROMErrorNN` from `CslibFrontier/Crypto/Protocols/BCS/Concrete.lean`), together with
parameterized-family asymptotic `Game.Indistinguishable` recovery against `PMF.pure false` and a
non-vacuity query-round lower-bound separation (`not_friIOP_interactiveGame_succWithin_lt_half`).

## Main definitions

* `Cslib.Crypto.Protocols.FRI.oneRoundCheatParams`,
  `Cslib.Crypto.Protocols.FRI.oneRoundFarWord`: minimal `ZMod 3` one-round FRI non-vacuity
  instance (`d = 1, m = 0, q = 1, e = 0`).

## Main results

* `Cslib.Crypto.Protocols.FRI.friIOP_interactiveGame_succWithin_of_johnson`: concrete
  `Game.SuccWithin` Johnson interactive soundness bound for `friIOP`.
* `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_succWithin_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_prover_verifier_succWithin_of_johnson`: concrete
  `Game.SuccWithin` compiled BCS-FRI ROM soundness bounds indexed by Merkle digest length `σ`.
* `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_prover_verifier_succWithin_of_johnson`:
  concrete `Game.SuccWithin` bounds for compiled batched BCS-FRI (`friBatchIOP`).
* `Cslib.Crypto.Protocols.FRI.friIOP_family_interactiveGame_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_family_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friIOP_family_indistinguishable_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_family_indistinguishable_of_johnson`: `n`-indexed family
  concrete security and asymptotic `Game.Indistinguishable` recovery.
* `Cslib.Crypto.Protocols.FRI.oneRoundFarWord_not_mem`,
  `Cslib.Crypto.Protocols.FRI.not_friIOP_interactiveGame_succWithin_lt_half`: concrete
  non-vacuity separation witnessing a cheating prover succeeding with probability `1 / 2` on
  `d = 1, m = 0, q = 1, e = 0`, refuting every `Game.SuccWithin` bound `< 1 / 2`.
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open scoped BigOperators ENNReal NNReal
open Cslib.Code Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability

/-! ### Adapters from `ℝ≥0∞` soundness bounds to `Game.SuccWithin` -/

private theorem succWithin_of_apply_true_le_coe {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : ∀ n r adversary, Within n r adversary → game adversary n true ≤ (ε n r : ℝ≥0∞)) :
    Game.SuccWithin game Within ε := by
  intro n r adversary hw
  simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top (h n r adversary hw)

private theorem friRBRError_ne_top {F : Type} [Field F] [Fintype F]
    (params : FRIParams F) (e B : ℕ) :
    friRBRError params e B ≠ ⊤ := by
  rw [friRBRError, friSmoothRBRError]
  exact max_ne_top (by finiteness) (by finiteness)

/-! ### Single-word Binary FRI (`friIOP`, `bcsSoundnessGame`) `SuccWithin` -/

section SingleWord

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Explicit-constant Johnson concrete `Game.SuccWithin` interactive soundness of `friIOP`. -/
theorem friIOP_interactiveGame_succWithin_of_johnson {Resource : Type*}
    (params : FRIParams F) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => iopInteractiveGame (friIOP params) stmt P) Within
      (fun _ _ => Real.toNNReal (friJohnsonCommitError params mJ) +
        (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / 2 ^ params.d) ^ params.q) := by
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  have hd0 : ((2 : ℝ≥0) ^ params.d) ≠ 0 := by positivity
  simpa only [ENNReal.coe_add, ENNReal.ofNNReal_toNNReal, ENNReal.coe_pow,
    ENNReal.coe_div hd0, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat] using
    friIOP_interactiveGame_le_of_johnson params hmJ he hfar P

/-- Unconditional concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the
unique-decoding regime, indexed by Merkle digest length `σ` and `BCSBudget`. -/
theorem friBCS_romSoundness_succWithin_of_unique
    (params : FRIParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
          (OracleTable params.d F × BCSProof (params.m + 1) F)) σ =>
        bcsSoundnessGame (friIOP params) encSym (params.proximityLang e) P σ)
      (BCSWithinCost (friIOP params) encSym (params.proximityLang e))
      (fun σ r => bcsROMErrorNN (params.m + 1)
        ((friRBRError params e (2 ^ (params.d - 1))).toNNReal)
        (Fintype.card (FRIChal F params.d params.q)) r.tFS r.qMT σ) :=
  bcsROMSoundness_succWithin (friIOP_rbrSound_of_unique params huniq).1
    (friRBRError_ne_top params e _) (friIOP_rbrSound_of_unique params huniq).2 hdec 0

/-- Concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the Johnson-bound regime,
indexed by Merkle digest length `σ` and `BCSBudget`. -/
theorem friBCS_romSoundness_succWithin_of_johnson
    (params : FRIParams F) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
          (OracleTable params.d F × BCSProof (params.m + 1) F)) σ =>
        bcsSoundnessGame (friIOP params) encSym (params.proximityLang e) P σ)
      (BCSWithinCost (friIOP params) encSym (params.proximityLang e))
      (fun σ r => bcsROMErrorNN (params.m + 1)
        ((friRBRError params e (friJohnsonCommitBound params mJ)).toNNReal)
        (Fintype.card (FRIChal F params.d params.q)) r.tFS r.qMT σ) :=
  bcsROMSoundness_succWithin (friIOP_rbrSound_of_johnson params hmJ he).1
    (friRBRError_ne_top params e _) (friIOP_rbrSound_of_johnson params hmJ he).2 hdec 0

/-- Concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the Johnson-bound regime with
separate prover/verifier budgets `BCSProverVerifierBudget`. -/
theorem friBCS_romSoundness_prover_verifier_succWithin_of_johnson
    (params : FRIParams F) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
          (OracleTable params.d F × BCSProof (params.m + 1) F)) σ =>
        bcsSoundnessGame (friIOP params) encSym (params.proximityLang e) P σ)
      BCSWithinProverVerifierCost
      (fun σ bud => bcsROMErrorNN (params.m + 1)
        ((friRBRError params e (friJohnsonCommitBound params mJ)).toNNReal)
        (Fintype.card (FRIChal F params.d params.q))
        bud.tFS (bud.tMT + params.proofOracleQueries * (bud.pathLen + 1)) σ) :=
  bcsROMSoundness_prover_verifier_succWithin (friIOP_rbrSound_of_johnson params hmJ he).1
    (friRBRError_ne_top params e _) (friIOP_rbrSound_of_johnson params hmJ he).2 hdec 0
    fun x chals => (length_friIOP_queries params x chals).le

end SingleWord

/-! ### Batched FRI (`friBatchIOP`, `bcsSoundnessGame`) `SuccWithin` -/

private theorem friBatchRBRError_ne_top {F : Type} [Field F] [Fintype F]
    (params : FRIParams F) (e B : ℕ) (errB : ℝ) :
    friBatchRBRError params (ENNReal.ofReal errB) e B ≠ ⊤ := by
  rw [friBatchRBRError, friSmoothBatchRBRError]
  exact max_ne_top ENNReal.ofReal_ne_top (max_ne_top (by finiteness) (by finiteness))

section Batched

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem friBatchRBREscape_of_johnson
    (params : FRIParams F) (t : ℕ) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ))) :
    ∀ stmt ∉ params.batchProximityLang t e, ∀ pref π,
      friBatchDoomed params t (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIBatchChal F params.d params.q t)).toOuterMeasure
        {c | ¬ friBatchGoodStep params t (2 ^ params.d - e - 1) stmt pref π c} ≤
      friBatchRBRError params
        (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
          (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
        e (friJohnsonCommitBound params mJ) :=
  friBatchRBREscape_of_escape params t (batchRound0Escape_of_johnson params t hmJ he)
    (weightedLineGapBound_of_johnson params hmJ he)

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the Johnson-bound regime,
indexed by Merkle digest length `σ` and `BCSBudget`. -/
theorem friBatchBCS_romSoundness_succWithin_of_johnson
    (params : FRIParams F) (t : ℕ) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friBatchIOP params t) encSym (params.batchProximityLang t e) P σ)
      (BCSWithinCost (friBatchIOP params t) encSym (params.batchProximityLang t e))
      (fun σ r => bcsROMErrorNN (params.m + 2)
        ((friBatchRBRError params
          (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          e (friJohnsonCommitBound params mJ)).toNNReal)
        (Fintype.card (FRIBatchChal F params.d params.q t)) r.tFS r.qMT σ) :=
  bcsROMSoundness_succWithin (friBatchIOP_rbrSound params t e)
    (friBatchRBRError_ne_top params _ _ _) (friBatchRBREscape_of_johnson params t hmJ he) hdec 0

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the Johnson-bound regime
with separate prover/verifier budgets `BCSProverVerifierBudget`. -/
theorem friBatchBCS_romSoundness_prover_verifier_succWithin_of_johnson
    (params : FRIParams F) (t : ℕ) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friBatchIOP params t) encSym (params.batchProximityLang t e) P σ)
      BCSWithinProverVerifierCost
      (fun σ bud => bcsROMErrorNN (params.m + 2)
        ((friBatchRBRError params
          (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          e (friJohnsonCommitBound params mJ)).toNNReal)
        (Fintype.card (FRIBatchChal F params.d params.q t))
        bud.tFS (bud.tMT + params.proofOracleQueries * (bud.pathLen + 1)) σ) :=
  bcsROMSoundness_prover_verifier_succWithin (friBatchIOP_rbrSound params t e)
    (friBatchRBRError_ne_top params _ _ _) (friBatchRBREscape_of_johnson params t hmJ he)
    hdec 0 fun x chals => (length_friBatchIOP_queries params t x chals).le

end Batched

/-! ### `n`-Indexed FRI Families and Asymptotic `Game.Indistinguishable` Recovery -/

section AsymptoticFamily

/-- Concrete `Game.SuccWithin` interactive soundness for an `n`-indexed family of `friIOP`
instances in the Johnson-bound regime. -/
theorem friIOP_family_interactiveGame_succWithin_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Resource : Type*} (params : ∀ n, FRIParams (F n)) (e mJ : ℕ → ℕ)
    (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (stmt : ∀ n, OracleTable (params n).d (F n))
    (hfar : ∀ n, stmt n ∉ (params n).proximityLang (e n))
    (Within : ℕ → Resource →
      (∀ n, InteractiveIOPProver (params n).d (F n)
        (FRIChal (F n) (params n).d (params n).q)) → Prop) :
    Game.SuccWithin
      (fun (P : ∀ n, InteractiveIOPProver (params n).d (F n)
          (FRIChal (F n) (params n).d (params n).q)) n =>
        iopInteractiveGame (friIOP (params n)) (stmt n) (P n))
      Within
      (fun n _ => Real.toNNReal (friJohnsonCommitError (params n) (mJ n)) +
        (((2 ^ (params n).d - e n - 1 : ℕ) : ℝ≥0) / 2 ^ (params n).d) ^ (params n).q) := by
  refine succWithin_of_apply_true_le_coe fun n _ P _ => ?_
  have hd0 : ((2 : ℝ≥0) ^ (params n).d) ≠ 0 := by positivity
  simpa only [ENNReal.coe_add, ENNReal.ofNNReal_toNNReal, ENNReal.coe_pow,
    ENNReal.coe_div hd0, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat] using
    friIOP_interactiveGame_le_of_johnson (params n) (hmJ n) (he n) (hfar n) (P n)

/-- Asymptotic `Game.Indistinguishable` recovery against `PMF.pure false` for an `n`-indexed
`friIOP` family whenever the Johnson commit and query error terms decay negligibly in `n`. -/
theorem friIOP_family_indistinguishable_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRIParams (F n)) (e mJ : ℕ → ℕ)
    (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (stmt : ∀ n, OracleTable (params n).d (F n))
    (hfar : ∀ n, stmt n ∉ (params n).proximityLang (e n))
    (hneg : Negligible fun n =>
      Real.toNNReal (friJohnsonCommitError (params n) (mJ n)) +
        (((2 ^ (params n).d - e n - 1 : ℕ) : ℝ≥0) / 2 ^ (params n).d) ^ (params n).q) :
    Game.Indistinguishable
      (fun (P : ∀ n, InteractiveIOPProver (params n).d (F n)
          (FRIChal (F n) (params n).d (params n).q)) n =>
        iopInteractiveGame (friIOP (params n)) (stmt n) (P n))
      (fun _ _ => PMF.pure false) (fun _ => True) :=
  Game.SuccWithin.indistinguishable_pure_false (fun (_ : ℕ → Unit) => True)
    (friIOP_family_interactiveGame_succWithin_of_johnson params e mJ hmJ he stmt hfar
      (fun _ (_ : Unit) _ => True))
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ => hneg)

/-- Concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness for an `n`-indexed family of
`FRIParams` instances in the Johnson-bound regime. -/
theorem friBCS_family_romSoundness_succWithin_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRIParams (F n)) (e mJ σ : ℕ → ℕ) (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (encSym : ∀ n, F n → List Bool) (decSym : ∀ n, List Bool → F n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n)) :
    Game.SuccWithin
      (fun (P : ∀ n, OracleComp (BCSROMSpec (OracleTable (params n).d (F n))
            (FRIChal (F n) (params n).d (params n).q))
          (OracleTable (params n).d (F n) × BCSProof ((params n).m + 1) (F n))) n =>
        bcsSoundnessGame (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n))
      (fun n r P =>
        BCSWithinCost (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (σ n) r (P n))
      (fun n r => bcsROMErrorNN ((params n).m + 1)
        ((friRBRError (params n) (e n) (friJohnsonCommitBound (params n) (mJ n))).toNNReal)
        (Fintype.card (FRIChal (F n) (params n).d (params n).q)) r.tFS r.qMT (σ n)) := by
  exact fun n r P hP =>
    friBCS_romSoundness_succWithin_of_johnson (params n) (hmJ n) (he n) (hdec n) (σ n) r (P n) hP

/-- Asymptotic `Game.Indistinguishable` recovery against `PMF.pure false` for compiled
`n`-indexed BCS-FRI ROM provers with polynomially bounded Fiat–Shamir and Merkle query budgets. -/
theorem friBCS_family_indistinguishable_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRIParams (F n)) (e mJ σ : ℕ → ℕ) (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (encSym : ∀ n, F n → List Bool) (decSym : ∀ n, List Bool → F n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n))
    (Admissible : (∀ n, OracleComp (BCSROMSpec (OracleTable (params n).d (F n))
        (FRIChal (F n) (params n).d (params n).q))
      (OracleTable (params n).d (F n) × BCSProof ((params n).m + 1) (F n))) → Prop)
    (hsched : ∀ P, Admissible P → ∃ r : ℕ → BCSBudget,
      (PolynomiallyBounded (fun n => (r n).tFS) ∧ PolynomiallyBounded (fun n => (r n).qMT)) ∧
      ∀ n, BCSWithinCost (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
        (σ n) (r n) (P n))
    (hneg : ∀ t_FS Q_MT : ℕ → ℕ, PolynomiallyBounded t_FS → PolynomiallyBounded Q_MT →
      Negligible fun n => bcsROMErrorNN ((params n).m + 1)
        ((friRBRError (params n) (e n) (friJohnsonCommitBound (params n) (mJ n))).toNNReal)
        (Fintype.card (FRIChal (F n) (params n).d (params n).q)) (t_FS n) (Q_MT n) (σ n)) :
    Game.Indistinguishable
      (fun P n =>
        bcsSoundnessGame (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n))
      (fun _ _ => PMF.pure false) Admissible :=
  Game.SuccWithin.indistinguishable_pure_false
    (fun r : ℕ → BCSBudget =>
      PolynomiallyBounded (fun n => (r n).tFS) ∧ PolynomiallyBounded (fun n => (r n).qMT))
    (friBCS_family_romSoundness_succWithin_of_johnson params e mJ σ hmJ he encSym decSym hdec)
    hsched (fun _ ⟨ht, hq⟩ => hneg _ _ ht hq)

end AsymptoticFamily

/-! ### Non-vacuity lower-bound witness for `friIOP` (`q = 1`, probability `1 / 2`) -/

section NonVacuity

namespace NonVacuity
/-- Primality witness for `ZMod 3` in the one-round FRI non-vacuity example. -/
scoped instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
end NonVacuity

open scoped NonVacuity

/-- Toy `d = 1, m = 0, kFinal = 1, q = 1` FRI parameters over `ZMod 3` for non-vacuity. -/
@[expose] def oneRoundCheatParams : FRIParams (ZMod 3) where
  d := 1
  m := 0
  kFinal := 1
  q := 1
  g := 1
  ω := 2
  hm := by decide
  hkPos := by decide
  hkLe := by decide
  hg := by decide
  h2 := by decide
  hω := by
    rw [show (2 : ZMod 3) = -1 by decide]
    exact IsPrimitiveRoot.neg_one 3 (by decide)

/-- Non-constant two-point word `![0, 1]` over `ZMod 3` outside
`oneRoundCheatParams.proximityLang 0`. -/
@[expose] def oneRoundFarWord : OracleTable 1 (ZMod 3) :=
  fun i => if i.val = 0 then 0 else 1

/-- Proof that `oneRoundFarWord` is not in the radius-`0` proximity language of
`oneRoundCheatParams`. -/
theorem oneRoundFarWord_not_mem :
    oneRoundFarWord ∉ oneRoundCheatParams.proximityLang 0 := by
  rintro ⟨c, ⟨p, hpdeg, hpeval⟩, hdist⟩
  have heq : oneRoundFarWord = c := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hdist)
  have hp0 : p.degree ≤ 0 :=
    Order.le_of_lt_succ (Polynomial.mem_degreeLT.mp
      (by simpa [oneRoundCheatParams, FRIParams.dim] using hpdeg))
  rw [Polynomial.eq_C_of_degree_le_zero hp0] at hpeval
  have h0 := congrFun (heq ▸ hpeval) 0
  have h1 := congrFun (heq ▸ hpeval) 1
  simp only [FRIParams.eval, cosetEval, LinearMap.pi_apply, Polynomial.leval_apply,
    Polynomial.eval_C] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

private theorem oneRoundCheat_run_eq :
    iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => PMF.pure 0) =
      (PMF.uniformOfFintype (Fin 1 → FRIChal (ZMod 3) 1 1)).map fun chals =>
        iopVerify (friIOP oneRoundCheatParams) oneRoundFarWord chals (fun _ => 0) := by
  have hprover :
      iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => PMF.pure 0) =
        iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord
          (InteractiveIOPProver.ofCausal (r := 1) fun _ _ =>
            (0 : OracleTable oneRoundCheatParams.d (ZMod 3))) := by
    simp [iopInteractiveGame, oneRoundCheatParams, iopRunRounds, InteractiveIOPProver.ofCausal]
  have hcausal := iopInteractiveGame_ofCausal_eq (friIOP oneRoundCheatParams) oneRoundFarWord
    (fun (_ : Fin 1) _ => (0 : OracleTable oneRoundCheatParams.d (ZMod 3)))
  exact hprover.trans hcausal

private theorem oneRoundCheat_eval_true :
    iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => PMF.pure 0) true =
      (1 / 2 : ℝ≥0∞) := by
  let eval : (Fin 1 → FRIChal (ZMod 3) 1 1) → Bool := fun chals =>
    iopVerify (friIOP oneRoundCheatParams) oneRoundFarWord chals (fun _ => 0)
  have hcard : Fintype.card (Fin 1 → FRIChal (ZMod 3) 1 1) = 6 := by
    simp [Fintype.card_pi, card_friChal, ZMod.card]
  have hfilt : (Finset.univ.filter fun chals : Fin 1 → FRIChal (ZMod 3) 1 1 =>
      eval chals = true).card = 3 := by
    decide
  rw [oneRoundCheat_run_eq, ← PMF.toOuterMeasure_apply_singleton]
  refine (PMF.toOuterMeasure_map_apply eval _ {true}).trans ?_
  have hpre : eval ⁻¹' {true} = {chals | eval chals = true} := rfl
  rw [hpre, PMF.toOuterMeasure_uniformOfFintype, hcard]
  simpa [Set.mem_ofPred_eq, hfilt, div_eq_mul_inv]
    using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : ((3 : ℝ≥0) / 6 : ℝ≥0) = 1 / 2)

/-- Non-vacuity witness for `friIOP`: on `d = 1, m = 0, kFinal = 1, q = 1, e = 0` over `ZMod 3`,
the far word `![0, 1] ∉ proximityLang 0` admits a constant prover `fun _ => PMF.pure 0` passing
with probability `1 / 2`, refuting every concrete `Game.SuccWithin` bound `ε < 1 / 2`. -/
theorem not_friIOP_interactiveGame_succWithin_lt_half {ε : ℝ≥0} (hε : ε < 1 / 2) :
    ¬ Game.SuccWithin
      (fun (P : InteractiveIOPProver 1 (ZMod 3) (FRIChal (ZMod 3) 1 1)) (_ : ℕ) =>
        iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord P)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro h
  have hle : Game.succProbability
      (iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => PMF.pure 0)) ≤
      ε := h 0 () (fun _ => PMF.pure 0) trivial
  have hhalf : (Game.succProbability
      (iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord
        (fun _ => PMF.pure 0)) : ℝ) = 1 / 2 := by
    simp [Game.coe_succProbability, oneRoundCheat_eval_true]
  have hr : (1 / 2 : ℝ) ≤ ε := hhalf ▸ NNReal.coe_le_coe.mpr hle
  exact not_lt_of_ge hr (by exact_mod_cast hε)

end NonVacuity

end Cslib.Crypto.Protocols.FRI
