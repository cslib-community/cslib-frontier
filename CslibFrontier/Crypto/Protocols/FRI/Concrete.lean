/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete
public import CslibFrontier.Crypto.Protocols.FRI.BatchSoundness
public import CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness
public import Mathlib.Algebra.Field.ZMod

/-!
# Query-bounded concrete `Game.SuccWithin` soundness for FRI, Batched FRI, and BCS-FRI

This module packages the `ℝ≥0∞` soundness bounds of `FRI.JohnsonSoundness` and
`FRI.BatchSoundness` into `Cslib.Crypto.Game.SuccWithin` and
`Cslib.Crypto.Game.Indistinguishable` statements over `ℝ≥0` using the query-bounded BCS ROM
concrete interface (`BCSProverBudget`, `WithinBCSProverQueries`, `bcsROMError`, `bcsROMError_mono`,
`bcsROMSoundness_within`, and `negligible_bcsROMError` from
`CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete`), together with `n`-indexed family soundness and a
non-vacuity query-round lower-bound separation (`not_friIOP_interactiveGame_succWithin_lt_half`).

## Main definitions

* `Cslib.Crypto.Protocols.FRI.oneRoundCheatParams`,
  `Cslib.Crypto.Protocols.FRI.oneRoundFarWord`: minimal `ZMod 3` one-round FRI non-vacuity
  instance (`d = 1, m = 0, q = 1, e = 0`).

## Main results

* `Cslib.Crypto.Protocols.FRI.friIOP_interactiveGame_succWithin_of_johnson`: concrete
  `Game.SuccWithin` Johnson interactive soundness bound for `friIOP`.
* `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_succWithin_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_succWithin_of_johnson`: concrete `Game.SuccWithin`
  compiled BCS-FRI ROM soundness bounds indexed by Merkle digest length `σ` under
  `WithinBCSProverQueries`.
* `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_succWithin_of_johnson`: concrete
  `Game.SuccWithin` bound for compiled batched BCS-FRI (`friBatchIOP`) under
  `WithinBCSProverQueries`.
* `Cslib.Crypto.Protocols.FRI.friIOP_family_interactiveGame_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_family_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friIOP_family_indistinguishable_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_family_indistinguishable_of_johnson`: `n`-indexed family
  concrete security and asymptotic `Game.Indistinguishable` recovery.
* `Cslib.Crypto.Protocols.FRI.oneRoundFarWord_not_mem`,
  `Cslib.Crypto.Protocols.FRI.not_friIOP_interactiveGame_succWithin_lt_half`: concrete
  non-vacuity separation witnessing a constant prover succeeding with probability `1 / 2` on
  `d = 1, m = 0, q = 1, e = 0`, refuting every admissible `Game.SuccWithin` bound `< 1 / 2`.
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
    ENNReal.coe_div hd0, ENNReal.coe_natCast, ENNReal.coe_ofNat] using
    friIOP_interactiveGame_le_of_johnson params hmJ he hfar P

private theorem friBCS_family_romSoundness_of_rbr {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRIParams (F n)) (e B σ : ℕ → ℕ)
    (hrbr : ∀ n, IOPRoundByRoundSoundness (friIOP (params n)) ((params n).proximityLang (e n))
      (friDoomed (params n) (2 ^ (params n).d - e n - 1))
      (friGoodStep (params n) (2 ^ (params n).d - e n - 1)))
    (hescape : ∀ n, ∀ x ∉ (params n).proximityLang (e n), ∀ pref π,
      friDoomed (params n) (2 ^ (params n).d - e n - 1) x pref →
      (PMF.uniformOfFintype (FRIChal (F n) (params n).d (params n).q)).toOuterMeasure
        {c | ¬ friGoodStep (params n) (2 ^ (params n).d - e n - 1) x pref π c} ≤
      friRBRError (params n) (e n) (B n))
    (encSym : ∀ n, F n → List Bool) (decSym : ∀ n, List Bool → F n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n)) :
    Game.SuccWithin
      (fun (P : ∀ n, OracleComp (BCSROMSpec (OracleTable (params n).d (F n))
            (FRIChal (F n) (params n).d (params n).q))
          (OracleTable (params n).d (F n) × BCSProof ((params n).m + 1) (F n))) n =>
        bcsSoundnessGame (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n))
      (WithinBCSProverQueries (fun n => friIOP (params n)) encSym)
      (fun n b => bcsROMError ((params n).m + 1) (σ n)
        (Fintype.card (FRIChal (F n) (params n).d (params n).q)) b.fsQueries
        (b.mtQueries + b.verQueries) ((friRBRError (params n) (e n) (B n)).toNNReal)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mp <|
    bcsROMSoundness_within (fun n => friIOP (params n))
      (fun n => (params n).proximityLang (e n))
      (fun n => friDoomed (params n) (2 ^ (params n).d - e n - 1))
      (fun n => friGoodStep (params n) (2 ^ (params n).d - e n - 1))
      hrbr (fun n => (friRBRError (params n) (e n) (B n)).toNNReal)
      (fun n x hx pref π hd => by
        simpa only [ENNReal.coe_toNNReal (friRBRError_ne_top (params n) (e n) (B n))] using
          hescape n x hx pref π hd)
      encSym decSym hdec (fun _ => 0) σ

/-- Unconditional concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the
unique-decoding regime, indexed by Merkle digest length `σ` and `BCSProverBudget`. -/
theorem friBCS_romSoundness_succWithin_of_unique
    (params : FRIParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp
            (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
          (OracleTable params.d F × BCSProof (params.m + 1) F)) σ =>
        bcsSoundnessGame (friIOP params) encSym (params.proximityLang e) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friIOP params) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 1) σ
        (Fintype.card (FRIChal F params.d params.q)) b.fsQueries (b.mtQueries + b.verQueries)
        ((friRBRError params e (2 ^ (params.d - 1))).toNNReal)) :=
  friBCS_family_romSoundness_of_rbr (fun _ => params) (fun _ => e) (fun _ => 2 ^ (params.d - 1)) id
    (fun _ => (friIOP_rbrSound_of_unique params huniq).1)
    (fun _ => (friIOP_rbrSound_of_unique params huniq).2)
    (fun _ => encSym) (fun _ => decSym) (fun _ => hdec)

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
      (WithinBCSProverQueries (fun n => friIOP (params n)) encSym)
      (fun n b => bcsROMError ((params n).m + 1) (σ n)
        (Fintype.card (FRIChal (F n) (params n).d (params n).q)) b.fsQueries
        (b.mtQueries + b.verQueries)
        ((friRBRError (params n) (e n) (friJohnsonCommitBound (params n) (mJ n))).toNNReal)) :=
  friBCS_family_romSoundness_of_rbr params e (fun n => friJohnsonCommitBound (params n) (mJ n)) σ
    (fun n => (friIOP_rbrSound_of_johnson (params n) (hmJ n) (he n)).1)
    (fun n => (friIOP_rbrSound_of_johnson (params n) (hmJ n) (he n)).2) encSym decSym hdec

/-- Concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the Johnson-bound regime,
indexed by Merkle digest length `σ` and `BCSProverBudget`. -/
theorem friBCS_romSoundness_succWithin_of_johnson
    (params : FRIParams F) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp
            (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
          (OracleTable params.d F × BCSProof (params.m + 1) F)) σ =>
        bcsSoundnessGame (friIOP params) encSym (params.proximityLang e) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friIOP params) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 1) σ
        (Fintype.card (FRIChal F params.d params.q)) b.fsQueries (b.mtQueries + b.verQueries)
        ((friRBRError params e (friJohnsonCommitBound params mJ)).toNNReal)) :=
  friBCS_family_romSoundness_succWithin_of_johnson (fun _ => params) (fun _ => e) (fun _ => mJ) id
    (fun _ => hmJ) (fun _ => he) (fun _ => encSym) (fun _ => decSym) (fun _ => hdec)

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
indexed by Merkle digest length `σ` and `BCSProverBudget`. -/
theorem friBatchBCS_romSoundness_succWithin_of_johnson
    (params : FRIParams F) (t : ℕ) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friBatchIOP params t) encSym (params.batchProximityLang t e) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friBatchIOP params t) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 2) σ
        (Fintype.card (FRIBatchChal F params.d params.q t)) b.fsQueries (b.mtQueries + b.verQueries)
        ((friBatchRBRError params
          (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          e (friJohnsonCommitBound params mJ)).toNNReal)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mp <|
    bcsROMSoundness_within (fun _ => friBatchIOP params t) (fun _ => params.batchProximityLang t e)
      (fun _ => friBatchDoomed params t (2 ^ params.d - e - 1))
      (fun _ => friBatchGoodStep params t (2 ^ params.d - e - 1))
      (fun _ => friBatchIOP_rbrSound params t e)
      (fun _ => (friBatchRBRError params
        (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
          (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
        e (friJohnsonCommitBound params mJ)).toNNReal)
      (fun _ x hx pref π hd => by
        simpa only [ENNReal.coe_toNNReal (friBatchRBRError_ne_top params _ _ _)] using
          friBatchRBREscape_of_johnson params t hmJ he x hx pref π hd)
      (fun _ => encSym) (fun _ => decSym) (fun _ => hdec) (fun _ => 0) id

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
    ENNReal.coe_div hd0, ENNReal.coe_natCast, ENNReal.coe_ofNat] using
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

private theorem inv_card_friChal_le_friRBRError_toNNReal {F : Type} [Field F] [Fintype F]
    (params : FRIParams F) (e mJ : ℕ) :
    (Fintype.card (FRIChal F params.d params.q) : ℝ≥0)⁻¹ ≤
      (friRBRError params e (friJohnsonCommitBound params mJ)).toNNReal := by
  have hdim_pos : 0 < params.dim 0 := by
    simpa only [FRIParams.dim, Nat.sub_zero] using Nat.mul_pos params.hkPos (Nat.two_pow_pos _)
  have hdim_le : params.dim 0 ≤ 2 ^ params.d := by
    simp only [FRIParams.dim, Nat.sub_zero]
    calc params.kFinal * 2 ^ params.m
        ≤ 2 ^ (params.d - params.m) * 2 ^ params.m := Nat.mul_le_mul_right _ params.hkLe
      _ = 2 ^ params.d := by rw [← pow_add, Nat.sub_add_cancel params.hm]
  have hB : 1 ≤ friJohnsonCommitBound params mJ :=
    (Nat.le_div_iff_mul_le hdim_pos).mpr <| by
      rw [one_mul]
      calc params.dim 0 ≤ 2 ^ params.d := hdim_le
        _ ≤ (2 ^ params.d) ^ 3 := Nat.le_self_pow (by decide) _
        _ ≤ 900 * (mJ + 1) ^ 6 * (2 ^ params.d) ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
  have hcard : Fintype.card F ≤ Fintype.card (FRIChal F params.d params.q) := by
    rw [card_friChal]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hnn : (Fintype.card (FRIChal F params.d params.q) : ℝ≥0)⁻¹ ≤
      (friJohnsonCommitBound params mJ : ℝ≥0) / (Fintype.card F : ℝ≥0) := by
    rw [← one_div]
    exact div_le_div₀ (by positivity) (by exact_mod_cast hB) (by positivity)
      (by exact_mod_cast hcard)
  have h1 : (((Fintype.card (FRIChal F params.d params.q) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      friRBRError params e (friJohnsonCommitBound params mJ) := by
    refine (ENNReal.coe_le_coe.mpr hnn).trans ?_
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_natCast]
    exact le_max_left _ _
  simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono (friRBRError_ne_top params e _) h1

private theorem exists_isCostBounded_of_bind {ι : Type} {spec : OracleSpec ι}
    (hne : ∀ q, Nonempty (spec q)) {α β : Type} {cost : ι → ℕ}
    {p : OracleComp spec α} {next : α → OracleComp spec β} {B : ℕ}
    (h : IsCostBounded cost (p >>= next) B) :
    ∃ a : α, IsCostBounded cost (next a) B := by
  induction p generalizing B with
  | pure a => exact ⟨a, h⟩
  | liftBind q cont ih =>
    obtain ⟨_, hcont⟩ := IsCostBounded.liftBind_iff.mp h
    obtain ⟨d⟩ := hne q
    obtain ⟨a, ha⟩ := ih d (hcont d)
    exact ⟨a, ha.mono (Nat.sub_le _ _)⟩

private theorem isCostBounded_of_liftLeft {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {α : Type} {cost : ι₁ ⊕ ι₂ → ℕ}
    {program : OracleComp spec₁ α} {B : ℕ}
    (h : IsCostBounded cost (OracleComp.liftLeft (spec₂ := spec₂) program) B) :
    IsCostBounded (fun q => cost (.inl q)) program B := by
  induction program generalizing B with
  | pure a => exact .pure a B
  | liftBind q cont ih =>
    have hq : PFunctor.FreeM.liftBind q cont = OracleComp.query q >>= cont := rfl
    rw [hq, OracleComp.liftLeft_bind, OracleComp.liftLeft_query] at h
    have hq' : OracleComp.query (spec := spec₁ ⊕ₒ spec₂) (Sum.inl q) >>=
        (fun x => OracleComp.liftLeft (spec₂ := spec₂) (cont x)) =
        PFunctor.FreeM.liftBind (Sum.inl q : ι₁ ⊕ ι₂) fun x =>
          OracleComp.liftLeft (spec₂ := spec₂) (cont x) := rfl
    rw [hq'] at h
    obtain ⟨hle, hcont⟩ := IsCostBounded.liftBind_iff.mp h
    exact IsCostBounded.liftBind_iff.mpr ⟨hle, fun a => ih a (hcont a)⟩

private theorem isCostBounded_merkleVerifyProg_bind
    {d : ℕ} {root : List Bool} {i : ℕ} {leaf : List Bool} {path : List (List Bool)}
    {next : Bool → OracleComp MerkleHashSpec Bool} {B : ℕ}
    (h : IsCostBounded (fun _ => 1) (merkleVerifyProg d root i leaf path >>= next) B) :
    1 ≤ B ∧ ∃ b : Bool, IsCostBounded (fun _ => 1) (next b) (B - 1) := by
  unfold merkleVerifyProg merkleRootOfPathProg at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨inputs, hq⟩ := exists_isCostBounded_of_bind (fun _ => ⟨[]⟩) h
  change IsCostBounded (fun _ => 1) (PFunctor.FreeM.liftBind (inputs.headD []) fun x => _) B at hq
  obtain ⟨h1, hcont⟩ := IsCostBounded.liftBind_iff.mp hq
  exact ⟨h1, _, hcont []⟩

private theorem length_zip_le_of_isCostBounded_merkleVerify {r d : ℕ} {Sym : Type}
    (encSym : Sym → List Bool) (roots : Fin r → List Bool) :
    ∀ (qs : List (Fin r × Fin (2 ^ d))) (ops : List (MerkleOpening Sym))
      {next : List Bool → OracleComp MerkleHashSpec Bool} {B : ℕ},
      IsCostBounded (fun _ => 1)
        (((qs.zip ops).mapM fun ((j, idx), ⟨val, path⟩) =>
          merkleVerifyProg d (roots j) idx.val (encSym val) path) >>= next) B →
      (qs.zip ops).length ≤ B
  | [], _, _, _, _ => Nat.zero_le _
  | _ :: _, [], _, _, _ => Nat.zero_le _
  | q :: qs', op :: ops', next, B, h => by
    simp only [List.zip_cons_cons, List.mapM_cons, bind_assoc] at h
    obtain ⟨h1, b, hb⟩ := isCostBounded_merkleVerifyProg_bind h
    have hrest := length_zip_le_of_isCostBounded_merkleVerify encSym roots qs' ops' hb
    simp only [List.zip_cons_cons, List.length_cons]
    omega

private theorem length_openings_lt_of_isCostBounded_bcsVerifyROM {F : Type} [Field F]
    [DecidableEq F] (params : FRIParams F) (encSym : F → List Bool)
    (x : OracleTable params.d F) (prf : BCSProof (params.m + 1) F) {q_V : ℕ}
    (hV : IsCostBounded bcsMTCost (bcsVerifyROM (friIOP params) encSym x prf) q_V)
    (hq : q_V < params.proofOracleQueries) :
    prf.openings.length < params.proofOracleQueries := by
  have hne : ∀ q : List Bool ⊕ BCSFSQuery (OracleTable params.d F) (FRIChal F params.d params.q),
      Nonempty ((BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q)) q) :=
    fun | .inl _ => ⟨[]⟩ | .inr _ => ⟨Classical.arbitrary _⟩
  unfold bcsVerifyROM at hV
  obtain ⟨chals, hchals⟩ := exists_isCostBounded_of_bind hne hV
  have hopen := isCostBounded_of_liftLeft hchals
  have hunit : IsCostBounded (fun _ => 1)
      (bcsVerifyOpeningsProg (friIOP params) encSym x prf chals) q_V := by
    simpa [bcsMTCost] using hopen
  unfold bcsVerifyOpeningsProg at hunit
  have hzip := length_zip_le_of_isCostBounded_merkleVerify encSym prf.roots
    ((friIOP params).queries x chals) prf.openings hunit
  rw [List.length_zip, length_friIOP_queries] at hzip
  omega

private theorem bcsSoundnessGame_friIOP_eq_zero_of_lt {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (params : FRIParams F) (encSym : F → List Bool)
    (lang : Set (OracleTable params.d F))
    (P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
      (OracleTable params.d F × BCSProof (params.m + 1) F))
    (σ q_V : ℕ)
    (hP_V : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM (friIOP params) encSym x prf) q_V)
    (hq : q_V < params.proofOracleQueries) :
    bcsSoundnessGame (friIOP params) encSym lang P σ true = 0 := by
  by_contra hne
  have hsupp : true ∈ (bcsSoundnessGame (friIOP params) encSym lang P σ).support :=
    (PMF.mem_support_iff _ _).mpr hne
  rw [bcsSoundnessGame, PMF.mem_support_map_iff] at hsupp
  obtain ⟨⟨b, st'⟩, hrun, hb⟩ := hsupp
  dsimp only at hb
  subst hb
  have hprog := OracleComp.mem_supportWith_of_mem_support_runWith _
    (fun _ _ _ _ _ => Set.mem_univ _) hrun
  rw [bcsSoundnessProg, OracleComp.mem_supportWith_bind_iff] at hprog
  obtain ⟨⟨x, prf⟩, hP_mem, hbind⟩ := hprog
  rw [OracleComp.mem_supportWith_bind_iff] at hbind
  obtain ⟨ok, hV_supp, hret⟩ := hbind
  simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hret
  cases ok
  · simp only [Bool.and_false] at hret
    cases hret
  rw [bcsVerifyROM, OracleComp.mem_supportWith_bind_iff] at hV_supp
  obtain ⟨chals, _, hopen_supp⟩ := hV_supp
  change true ∈ OracleComp.support (OracleComp.liftLeft _) at hopen_supp
  rw [OracleComp.support_liftLeft] at hopen_supp
  rw [bcsVerifyOpeningsProg, OracleComp.mem_supportWith_bind_iff] at hopen_supp
  obtain ⟨checks, _, hdec⟩ := hopen_supp
  simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, length_friIOP_queries] at hdec
  have hlen : prf.openings.length = params.proofOracleQueries :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hdec.symm).1).1
  have hlt := length_openings_lt_of_isCostBounded_bcsVerifyROM params encSym x prf
    (hP_V x prf hP_mem) hq
  omega

/-- Universal asymptotic `Game.Indistinguishable` recovery against `PMF.pure false` for compiled
`n`-indexed BCS-FRI ROM provers with polynomially bounded Fiat–Shamir and Merkle query budgets. -/
theorem friBCS_family_indistinguishable_of_johnson {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, FRIParams (F n)) (e mJ σ : ℕ → ℕ) (hmJ : ∀ n, 1 ≤ mJ n)
    (he : ∀ n, (e n : ℝ) / (2 ^ (params n).d : ℝ) ≤
      1 - Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) -
        Real.sqrt (((params n).dim 0 : ℝ) / (2 ^ (params n).d : ℝ)) / (2 * (mJ n : ℝ)))
    (encSym : ∀ n, F n → List Bool) (decSym : ∀ n, List Bool → F n)
    (hdec : ∀ n, Function.LeftInverse (decSym n) (encSym n))
    (hε : Negligible fun n =>
      (friRBRError (params n) (e n) (friJohnsonCommitBound (params n) (mJ n))).toNNReal)
    (hσ : Negligible fun n => (((2 ^ σ n : ℕ) : ℝ≥0)⁻¹)) :
    Game.Indistinguishable
      (fun P n =>
        bcsSoundnessGame (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n))
      (fun _ _ => PMF.pure false)
      (fun P => ∃ t_FS t_MT q_V : ℕ → ℕ,
        PolynomiallyBounded t_FS ∧ PolynomiallyBounded t_MT ∧ PolynomiallyBounded q_V ∧
        ∀ n, WithinBCSProverQueries (fun k => friIOP (params k)) encSym n
          ⟨t_FS n, t_MT n, q_V n⟩ P) := by
  rw [Game.indistinguishable_pure_false_iff]
  rintro P ⟨t_FS, t_MT, q_V, hFS, hMT, hqV, hP⟩
  let ε_rbr : ℕ → ℝ≥0 := fun n =>
    (friRBRError (params n) (e n) (friJohnsonCommitBound (params n) (mJ n))).toNNReal
  have hlt1 : ∀ᶠ n in Filter.atTop, ε_rbr n < 1 := by
    have ht0 : Filter.Tendsto ε_rbr Filter.atTop (nhds 0) := by
      simpa [ε_rbr] using hε 0
    exact ht0.eventually (Iio_mem_nhds one_pos)
  have hq_pos : ∀ᶠ n in Filter.atTop, 1 ≤ (params n).q := by
    filter_upwards [hlt1] with n hn
    by_contra hq0
    have hqeq : (params n).q = 0 := by omega
    have h1 : (1 : ℝ≥0) ≤ ε_rbr n := by
      have hle : (1 : ℝ≥0∞) ≤
          friRBRError (params n) (e n) (friJohnsonCommitBound (params n) (mJ n)) := by
        dsimp only [friRBRError, friSmoothRBRError, FRIParams.toSmooth]
        rw [hqeq, pow_zero]
        exact le_max_right _ _
      simpa only [ε_rbr, ENNReal.toNNReal_one] using
        ENNReal.toNNReal_mono (friRBRError_ne_top (params n) (e n) _) hle
    exact not_le_of_gt hn h1
  have hbound : ∀ᶠ n in Filter.atTop,
      Game.succProbability
        (bcsSoundnessGame (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n)) ≤
      bcsROMError (q_V n) (σ n) (Fintype.card (FRIChal (F n) (params n).d (params n).q))
        (t_FS n) (t_MT n + q_V n) (ε_rbr n) := by
    filter_upwards [hq_pos] with n hqn
    by_cases hm_le : (params n).m + 1 ≤ q_V n
    · have hsucc := friBCS_family_romSoundness_succWithin_of_johnson params e mJ σ hmJ he encSym
        decSym hdec n ⟨t_FS n, t_MT n, q_V n⟩ P (hP n)
      exact hsucc.trans (bcsROMError_mono hm_le le_rfl Fintype.card_pos le_rfl le_rfl le_rfl le_rfl)
    · have hlt_q : q_V n < (params n).proofOracleQueries := by
        have hk := (params n).hkPos
        rw [FRIParams.proofOracleQueries]
        nlinarith
      have hzero : bcsSoundnessGame (friIOP (params n)) (encSym n)
          ((params n).proximityLang (e n)) (P n) (σ n) true = 0 :=
        bcsSoundnessGame_friIOP_eq_zero_of_lt (params n) (encSym n)
          ((params n).proximityLang (e n)) (P n) (σ n) (q_V n) (hP n).2.2 hlt_q
      simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, zero_le]
  exact negligible_of_eventually_le
    (negligible_bcsROMError (cardC := fun n =>
        ⟨Fintype.card (FRIChal (F n) (params n).d (params n).q), Fintype.card_pos⟩)
      hqV hFS (hMT.add hqV) hε
      (negligible_of_le hε fun n =>
        inv_card_friChal_le_friRBRError_toNNReal (params n) (e n) (mJ n))
      hσ)
    hbound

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
with probability `1 / 2`, refuting every concrete `Game.SuccWithin` bound admitting that prover at
`(n₀, r₀)` with `ε n₀ r₀ < 1 / 2`. -/
theorem not_friIOP_interactiveGame_succWithin_lt_half {Resource : Type*}
    (Within : ℕ → Resource →
      InteractiveIOPProver 1 (ZMod 3) (FRIChal (ZMod 3) 1 1) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (fun _ => PMF.pure 0)) (hε : ε n₀ r₀ < 1 / 2) :
    ¬ Game.SuccWithin
      (fun (P : InteractiveIOPProver 1 (ZMod 3) (FRIChal (ZMod 3) 1 1)) (_ : ℕ) =>
        iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord P)
      Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀ (fun _ => PMF.pure 0) hw ?_
  have hhalf : Game.succProbability
      (iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord
        (fun _ => PMF.pure 0)) = (1 / 2 : ℝ≥0) := by
    simp only [Game.succProbability, oneRoundCheat_eval_true, ENNReal.toNNReal_div,
      ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]
  exact hε.trans_eq hhalf.symm

end NonVacuity

end Cslib.Crypto.Protocols.FRI
