/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.FRI.DeepALI
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Concrete `(t, q, ε)` `Game.SuccWithin` Security for FRI, Batched FRI, BCS-FRI, and DEEP-ALI

This module packages the `ℝ≥0∞` soundness bounds of `FRI.Soundness`, `FRI.JohnsonSoundness`,
`FRI.BatchJohnsonSoundness`, and `FRI.DeepALI` into `Cslib.Crypto.Game.SuccWithin` concrete
security statements over `ℝ≥0`, together with explicit Fiat–Shamir / Merkle-tree cost resource
predicates (`BCSWithinCost`, `BCSWithinProverVerifierCost`), parameterized-family asymptotic
`Game.Indistinguishable` recovery against `PMF.pure false`, and a non-vacuity query-round
lower-bound separation (`not_friIOP_interactiveGame_succWithin_lt_half`).

## Main definitions

* `Cslib.Crypto.Protocols.FRI.BCSWithinCost`: combined Fiat–Shamir / soundness-Merkle cost
  budget predicate `(t_FS, Q_MT)` for `BCSROMSpec` provers.
* `Cslib.Crypto.Protocols.FRI.BCSWithinProverVerifierCost`: split prover/verifier Merkle budget
  predicate `(t_MT, t_FS, L_path)` accounting for committed path openings.
* `Cslib.Crypto.Protocols.FRI.friBCSROMErrorNN`: closed-form `ℝ≥0` BCS-FRI ROM error budget.

## Main results

* `Cslib.Crypto.Protocols.FRI.succWithin_of_apply_true_le`: finite-bound adapter from `ℝ≥0∞` game
  acceptance probability bounds (`≠ ⊤`) to `Game.SuccWithin`.
* `Cslib.Crypto.Protocols.FRI.friCommitGame_succWithin_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friCommitGame_succWithin_of_johnson_discrete`,
  `Cslib.Crypto.Protocols.FRI.friCommitGame_succWithin_of_johnson`: concrete `Game.SuccWithin`
  commit-phase bounds for `friCommitGame`.
* `Cslib.Crypto.Protocols.FRI.friIOP_interactiveGame_succWithin_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friIOP_interactiveGame_succWithin_of_johnson_discrete`,
  `Cslib.Crypto.Protocols.FRI.friIOP_interactiveGame_succWithin_of_johnson`: concrete
  `Game.SuccWithin` interactive soundness bounds for `friIOP`.
* `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_succWithin_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_romSoundness_prover_verifier_succWithin_of_johnson`: concrete
  `Game.SuccWithin` compiled BCS-FRI ROM soundness bounds indexed by Merkle digest length `σ`.
* `Cslib.Crypto.Protocols.FRI.friBatchCommitGame_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBatchIOP_interactiveGame_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_prover_verifier_succWithin_of_johnson`:
  concrete `Game.SuccWithin` bounds for batched FRI (`friBatchIOP`) and compiled batched BCS-FRI.
* `Cslib.Crypto.Protocols.FRI.deepALIGame_succWithin_of_unique`,
  `Cslib.Crypto.Protocols.FRI.deepALIGame_succWithin_of_johnson_eta`,
  `Cslib.Crypto.Protocols.FRI.deepALIGame_ofBinary_succWithin_of_johnson_eta`: concrete
  `Game.SuccWithin` bounds for DEEP-ALI + batched FRI.
* `Cslib.Crypto.Protocols.FRI.friIOP_family_interactiveGame_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_family_romSoundness_succWithin_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friIOP_family_indistinguishable_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friBCS_family_indistinguishable_of_johnson`: `n`-indexed family
  concrete security and asymptotic `Game.Indistinguishable` recovery.
* `Cslib.Crypto.Protocols.FRI.not_friIOP_interactiveGame_succWithin_lt_half`: concrete
  non-vacuity separation witnessing a cheating prover succeeding with probability `1 / 2` on
  `d = 1, m = 0, q = 1, e = 0`, refuting every `Game.SuccWithin` bound `< 1 / 2`.
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open scoped BigOperators ENNReal NNReal
open Cslib.Code Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability

/-! ### Adapters from `ℝ≥0∞` soundness bounds to `Game.SuccWithin` -/

/-- Lift a pointwise `ℝ≥0∞` upper bound `game adversary n true ≤ ub n r` (with `ub n r ≠ ⊤`)
directly into a `Game.SuccWithin` concrete security statement over `ℝ≥0`. -/
theorem succWithin_of_apply_true_le {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ub : ℕ → Resource → ℝ≥0∞}
    (hne : ∀ n r, ub n r ≠ ⊤)
    (h : ∀ n r adversary, Within n r adversary → game adversary n true ≤ ub n r) :
    Game.SuccWithin game Within (fun n r => (ub n r).toNNReal) :=
  fun n r adversary hw => ENNReal.toNNReal_mono (hne n r) (h n r adversary hw)

/-- Variant of `succWithin_of_apply_true_le` producing an explicit `ℝ≥0` bound `ε n r` from
`ub n r ≤ (ε n r : ℝ≥0∞)`. -/
theorem succWithin_of_apply_true_le_coe {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : ∀ n r adversary, Within n r adversary → game adversary n true ≤ (ε n r : ℝ≥0∞)) :
    Game.SuccWithin game Within ε := by
  intro n r adversary hw
  simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top (h n r adversary hw)

/-- Combined Fiat–Shamir query budget `t_FS` and soundness-verifier Merkle budget `Q_MT` for
compiled BCS ROM provers against a public-coin IOP `iop`. -/
@[expose] def BCSWithinCost {r d : ℕ} {Stmt Wit Sym Chal : Type}
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (lang : Set Stmt) (_σ : ℕ) (budget : ℕ × ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) : Prop :=
  IsCostBounded bcsFSCost P budget.1 ∧
    IsCostBounded bcsMTCost (bcsSoundnessProg iop encSym lang P) budget.2

/-- Split prover Merkle budget `t_MT`, Fiat–Shamir query budget `t_FS`, and Merkle opening path
length cap `L_path` for `BCSROMSpec` provers. -/
@[expose] def BCSWithinProverVerifierCost {Stmt Chal Sym : Type} {r : ℕ}
    (_σ : ℕ) (budget : ℕ × ℕ × ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) : Prop :=
  let (t_MT, t_FS, L_path) := budget
  IsCostBounded bcsMTCost P t_MT ∧
    IsCostBounded bcsFSCost P t_FS ∧
    ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path

/-- Closed-form `ℝ≥0` adaptive two-channel BCS-ROM soundness error for an `(r)`-oracle IOP with
per-round uniform RBR error `errRBR : ℝ≥0`, challenge cardinality `cardChal`, Fiat–Shamir queries
`t_FS`, Merkle queries `Q_MT`, and digest length `σ`. -/
@[expose] noncomputable def friBCSROMErrorNN (r : ℕ) (errRBR : ℝ≥0) (cardChal : ℕ)
    (t_FS Q_MT σ : ℕ) : ℝ≥0 :=
  ((t_FS + r : ℕ) : ℝ≥0) * (errRBR + ((t_FS + r : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / cardChal)) +
    (Q_MT : ℝ≥0) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ σ))

private theorem friBCSROMErrorNN_coe {r cardChal t_FS Q_MT σ : ℕ}
    (hcard : 0 < cardChal) (errRBR : ℝ≥0) :
    (friBCSROMErrorNN r errRBR cardChal t_FS Q_MT σ : ℝ≥0∞) =
      ((t_FS + r : ℕ) : ℝ≥0∞) *
          ((errRBR : ℝ≥0∞) + ((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / cardChal)) +
        (Q_MT : ℝ≥0∞) *
          (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hc0 : (cardChal : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have h20 : ((2 : ℝ≥0) ^ σ) ≠ 0 := by positivity
  simp only [friBCSROMErrorNN, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_div hc0, ENNReal.coe_div h20, ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]

private theorem card_friChal_pos {F : Type} [Field F] [Fintype F] (d q : ℕ) :
    0 < Fintype.card (FRIChal F d q) := by
  rw [Fintype.card_pos_iff]
  exact ⟨⟨0, fun _ => ⟨0, by positivity⟩⟩⟩

private theorem card_friBatchChal_pos {F : Type} [Field F] [Fintype F] (d q t : ℕ) :
    0 < Fintype.card (FRIBatchChal F d q t) := by
  rw [Fintype.card_pos_iff]
  exact ⟨⟨fun _ => 0, 0, fun _ => ⟨0, by positivity⟩⟩⟩

/-! ### Single-word Binary FRI (`friCommitGame`, `friIOP`, `bcsSoundnessGame`) `SuccWithin` -/

section SingleWord

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Concrete `Game.SuccWithin` commit-phase soundness of `friCommitGame` assuming
`WeightedLineEscapePerRound`. -/
theorem friCommitGame_succWithin_of_weightedLineEscapePerRound {Resource : Type*}
    (params : FRIParams F) {e : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hne : ∀ i : Fin params.m, ε_commit i ≠ ⊤)
    (hesc : WeightedLineEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => friCommitGame params (2 ^ params.d - e - 1) stmt P) Within
      (fun _ _ => (∑ i : Fin params.m, ε_commit i).toNNReal) :=
  succWithin_of_apply_true_le (fun _ _ => ENNReal.sum_ne_top.mpr fun i _ => hne i)
    fun _ _ P _ => friCommitGame_le_of_weightedLineEscapePerRound params hesc hfar P

/-- Unconditional concrete `Game.SuccWithin` commit-phase soundness of `friCommitGame` in the
unique-decoding regime (`2 * e + dim 0 ≤ 2 ^ d`). -/
theorem friCommitGame_succWithin_of_unique {Resource : Type*}
    (params : FRIParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => friCommitGame params (2 ^ params.d - e - 1) stmt P) Within
      (fun _ _ => ((2 ^ params.d - 2 ^ (params.d - params.m) : ℕ) : ℝ≥0) / Fintype.card F) := by
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  have hc0 : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [ENNReal.coe_div hc0, ENNReal.coe_natCast] using
    friCommitGame_le_of_unique params huniq hfar P

/-- Explicit Guruswami–Sudan concrete `Game.SuccWithin` commit-phase soundness of
`friCommitGame`. -/
theorem friCommitGame_succWithin_of_johnson_discrete {Resource : Type*}
    (params : FRIParams F) {e : ℕ} (he : e < 2 ^ params.d)
    (mRound DRound : Fin params.m → ℕ)
    (hm : ∀ i : Fin params.m, 1 ≤ mRound i)
    (hk_le : ∀ i : Fin params.m,
      params.dim (i.val + 1) ≤ 2 ^ (params.d - (i.val + 1)) - e / 2 ^ (i.val + 1))
    (hinterp : ∀ i : Fin params.m,
      2 ^ (params.d - (i.val + 1)) * (mRound i * (mRound i + 1) / 2) <
        (Sudan.monomials (params.dim (i.val + 1) - 1) (DRound i)).card)
    (hroot : ∀ i : Fin params.m,
      DRound i < mRound i * (2 ^ (params.d - (i.val + 1)) - e / 2 ^ (i.val + 1)))
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => friCommitGame params (2 ^ params.d - e - 1) stmt P) Within
      (fun _ _ => ((∑ i : Fin params.m,
        ProximityGap.johnsonCurveBound (2 ^ (params.d - (i.val + 1))) (mRound i)
          (params.dim (i.val + 1) - 1) (DRound i) 1 (2 ^ params.d) : ℕ) : ℝ≥0) /
        Fintype.card F) := by
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  have hc0 : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [ENNReal.coe_div hc0, ENNReal.coe_natCast] using
    friCommitGame_le_of_johnson_discrete params he mRound DRound hm hk_le hinterp hroot hfar P

/-- Explicit-constant Johnson concrete `Game.SuccWithin` commit-phase soundness of
`friCommitGame`. -/
theorem friCommitGame_succWithin_of_johnson {Resource : Type*}
    (params : FRIParams F) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => friCommitGame params (2 ^ params.d - e - 1) stmt P) Within
      (fun _ _ => Real.toNNReal (friJohnsonCommitError params mJ)) := by
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  simpa only [ENNReal.ofNNReal_toNNReal] using
    friCommitGame_le_of_johnson params hmJ he hfar P

/-- Concrete `Game.SuccWithin` interactive soundness of `friIOP` assuming
`WeightedLineEscapePerRound`. -/
theorem friIOP_interactiveGame_succWithin_of_weightedLineEscapePerRound {Resource : Type*}
    (params : FRIParams F) {e : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hne : ∀ i : Fin params.m, ε_commit i ≠ ⊤)
    (hesc : WeightedLineEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => iopInteractiveGame (friIOP params) stmt P) Within
      (fun _ _ => (friSumError params e ε_commit).toNNReal) := by
  refine succWithin_of_apply_true_le (fun _ _ => ?_)
    fun _ _ P _ => friIOP_interactiveGame_le_of_weightedLineEscapePerRound params hesc hfar P
  rw [friSumError, friSmoothSumError]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun i _ => hne i, by finiteness⟩

/-- Unconditional concrete `Game.SuccWithin` interactive soundness of `friIOP` in the
unique-decoding regime. -/
theorem friIOP_interactiveGame_succWithin_of_unique {Resource : Type*}
    (params : FRIParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => iopInteractiveGame (friIOP params) stmt P) Within
      (fun _ _ =>
        ((2 ^ params.d - 2 ^ (params.d - params.m) : ℕ) : ℝ≥0) / Fintype.card F +
          (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / 2 ^ params.d) ^ params.q) := by
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  have hc0 : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd0 : ((2 : ℝ≥0) ^ params.d) ≠ 0 := by positivity
  simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_div hc0, ENNReal.coe_div hd0,
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat] using
    friIOP_interactiveGame_le_of_unique params huniq hfar P

/-- Explicit Guruswami–Sudan concrete `Game.SuccWithin` interactive soundness of `friIOP`. -/
theorem friIOP_interactiveGame_succWithin_of_johnson_discrete {Resource : Type*}
    (params : FRIParams F) {e : ℕ} (he : e < 2 ^ params.d)
    (mRound DRound : Fin params.m → ℕ)
    (hm : ∀ i : Fin params.m, 1 ≤ mRound i)
    (hk_le : ∀ i : Fin params.m,
      params.dim (i.val + 1) ≤ 2 ^ (params.d - (i.val + 1)) - e / 2 ^ (i.val + 1))
    (hinterp : ∀ i : Fin params.m,
      2 ^ (params.d - (i.val + 1)) * (mRound i * (mRound i + 1) / 2) <
        (Sudan.monomials (params.dim (i.val + 1) - 1) (DRound i)).card)
    (hroot : ∀ i : Fin params.m,
      DRound i < mRound i * (2 ^ (params.d - (i.val + 1)) - e / 2 ^ (i.val + 1)))
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIChal F params.d params.q) → Prop) :
    Game.SuccWithin (fun P _ => iopInteractiveGame (friIOP params) stmt P) Within
      (fun _ _ =>
        ((∑ i : Fin params.m,
          ProximityGap.johnsonCurveBound (2 ^ (params.d - (i.val + 1))) (mRound i)
            (params.dim (i.val + 1) - 1) (DRound i) 1 (2 ^ params.d) : ℕ) : ℝ≥0) /
          Fintype.card F +
        (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / 2 ^ params.d) ^ params.q) := by
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  have hc0 : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd0 : ((2 : ℝ≥0) ^ params.d) ≠ 0 := by positivity
  simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_div hc0, ENNReal.coe_div hd0,
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat] using
    friIOP_interactiveGame_le_of_johnson_discrete params he mRound DRound hm hk_le hinterp hroot
      hfar P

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
unique-decoding regime, indexed by Merkle digest length `σ` and `(t_FS, Q_MT)` budget. -/
theorem friBCS_romSoundness_succWithin_of_unique
    (params : FRIParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    {encSym : F → List Bool} {decSym : List Bool → F} (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
          (OracleTable params.d F × BCSProof (params.m + 1) F)) σ =>
        bcsSoundnessGame (friIOP params) encSym (params.proximityLang e) P σ)
      (BCSWithinCost (friIOP params) encSym (params.proximityLang e))
      (fun σ r => friBCSROMErrorNN (params.m + 1)
        ((friRBRError params e (2 ^ (params.d - 1))).toNNReal)
        (Fintype.card (FRIChal F params.d params.q)) r.1 r.2 σ) := by
  refine succWithin_of_apply_true_le_coe fun σ r P ⟨hFS, hMT⟩ => ?_
  rw [friBCSROMErrorNN_coe (card_friChal_pos params.d params.q)]
  have hne : friRBRError params e (2 ^ (params.d - 1)) ≠ ⊤ := by
    rw [friRBRError, friSmoothRBRError]
    exact max_ne_top (by finiteness) (by finiteness)
  rw [ENNReal.coe_toNNReal hne]
  exact friBCS_romSoundness_bound_of_unique params huniq hdec σ hFS hMT

/-- Concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the Johnson-bound regime,
indexed by Merkle digest length `σ` and `(t_FS, Q_MT)` budget. -/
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
      (fun σ r => friBCSROMErrorNN (params.m + 1)
        ((friRBRError params e (friJohnsonCommitBound params mJ)).toNNReal)
        (Fintype.card (FRIChal F params.d params.q)) r.1 r.2 σ) := by
  refine succWithin_of_apply_true_le_coe fun σ r P ⟨hFS, hMT⟩ => ?_
  rw [friBCSROMErrorNN_coe (card_friChal_pos params.d params.q)]
  have hne : friRBRError params e (friJohnsonCommitBound params mJ) ≠ ⊤ := by
    rw [friRBRError, friSmoothRBRError]
    exact max_ne_top (by finiteness) (by finiteness)
  rw [ENNReal.coe_toNNReal hne]
  exact friBCS_romSoundness_bound_of_johnson params hmJ he hdec σ hFS hMT

/-- Concrete `Game.SuccWithin` compiled BCS-FRI ROM soundness in the Johnson-bound regime with
separate prover/verifier Merkle budgets `(t_MT, t_FS, L_path)`. -/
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
      (fun σ (t_MT, t_FS, L_path) => friBCSROMErrorNN (params.m + 1)
        ((friRBRError params e (friJohnsonCommitBound params mJ)).toNNReal)
        (Fintype.card (FRIChal F params.d params.q))
        t_FS (t_MT + params.proofOracleQueries * (L_path + 1)) σ) := by
  refine succWithin_of_apply_true_le_coe ?_
  rintro σ ⟨t_MT, t_FS, L_path⟩ P ⟨hMT, hFS, hops⟩
  rw [friBCSROMErrorNN_coe (card_friChal_pos params.d params.q)]
  have hne : friRBRError params e (friJohnsonCommitBound params mJ) ≠ ⊤ := by
    rw [friRBRError, friSmoothRBRError]
    exact max_ne_top (by finiteness) (by finiteness)
  rw [ENNReal.coe_toNNReal hne]
  exact friBCS_romSoundness_bound_of_prover_verifier_of_johnson params hmJ he hdec σ hMT hFS hops

end SingleWord

/-! ### Batched FRI (`friBatchIOP`, `bcsSoundnessGame`) `SuccWithin` -/

/-- Concrete `Game.SuccWithin` batched commit-phase soundness in the Johnson-bound regime. -/
theorem friBatchCommitGame_succWithin_of_johnson {Resource : Type*}
    {F : Type} [Field F] [Fintype F]
    (params : FRIParams F) (t : ℕ) {e mJ : ℕ} (hmJ : 1 ≤ mJ)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchProximityLang t e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t) → Prop) :
    Game.SuccWithin
      (fun P _ => friBatchCommitGame params t (2 ^ params.d - e - 1) stmt P) Within
      (fun _ _ => Real.toNNReal (friBatchJohnsonCommitError params mJ)) := by
  classical
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  simpa only [ENNReal.ofNNReal_toNNReal] using
    friBatchCommitGame_proximity_le_of_johnson params t hmJ he hfar P

/-- Concrete `Game.SuccWithin` batched commit-phase soundness in the `η`-gap Johnson regime. -/
theorem friBatchCommitGame_succWithin_of_johnson_eta {Resource : Type*}
    {F : Type} [Field F] [Fintype F]
    (params : FRIParams F) (t : ℕ) {e : ℕ} {η : ℝ} (hη : 0 < η)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) - η)
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchProximityLang t e)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t) → Prop) :
    Game.SuccWithin
      (fun P _ => friBatchCommitGame params t (2 ^ params.d - e - 1) stmt P) Within
      (fun _ _ => Real.toNNReal (friBatchJohnsonEtaCommitError params η)) := by
  classical
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  simpa only [ENNReal.ofNNReal_toNNReal] using
    friBatchCommitGame_proximity_le_of_johnson_eta params t hη he hfar P

section Batched

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Concrete `Game.SuccWithin` interactive soundness for `friBatchIOP` in the Johnson-bound
regime on `batchCorrAgreeLang`. -/
theorem friBatchIOP_interactiveGame_succWithin_of_johnson {Resource : Type*}
    (params : FRIParams F) (t : ℕ) {mJ : ℕ} (hmJ : 1 ≤ mJ) {α : ℝ}
    (hα : Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (1 + 1 / (2 * (mJ : ℝ))) ≤ α)
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchCorrAgreeLang t α)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t) → Prop) :
    Game.SuccWithin (fun P _ => iopInteractiveGame (friBatchIOP params t) stmt P) Within
      (fun _ _ => Real.toNNReal (friBatchJohnsonCommitError params mJ + α ^ params.q)) := by
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  simpa only [ENNReal.ofNNReal_toNNReal] using
    friBatchIOP_interactiveGame_le_of_johnson params t hmJ hα hfar P

/-- Concrete `Game.SuccWithin` interactive soundness for `friBatchIOP` in the `η`-gap Johnson
regime on `batchCorrAgreeLang`. -/
theorem friBatchIOP_interactiveGame_succWithin_of_johnson_eta {Resource : Type*}
    (params : FRIParams F) (t : ℕ) {η α : ℝ} (hη : 0 < η)
    (hα : Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) + η ≤ α)
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchCorrAgreeLang t α)
    (Within : ℕ → Resource →
      InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t) → Prop) :
    Game.SuccWithin (fun P _ => iopInteractiveGame (friBatchIOP params t) stmt P) Within
      (fun _ _ => Real.toNNReal (friBatchJohnsonEtaCommitError params η + α ^ params.q)) := by
  refine succWithin_of_apply_true_le_coe fun _ _ P _ => ?_
  simpa only [ENNReal.ofNNReal_toNNReal] using
    friBatchIOP_interactiveGame_le_of_johnson_eta params t hη hα hfar P

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the Johnson-bound regime,
indexed by Merkle digest length `σ` and `(t_FS, Q_MT)` budget. -/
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
      (fun σ r => friBCSROMErrorNN (params.m + 2)
        ((friBatchRBRError params
          (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          e (friJohnsonCommitBound params mJ)).toNNReal)
        (Fintype.card (FRIBatchChal F params.d params.q t)) r.1 r.2 σ) := by
  refine succWithin_of_apply_true_le_coe fun σ r P ⟨hFS, hMT⟩ => ?_
  rw [friBCSROMErrorNN_coe (card_friBatchChal_pos params.d params.q t)]
  have hne : friBatchRBRError params
      (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
        (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
      e (friJohnsonCommitBound params mJ) ≠ ⊤ := by
    rw [friBatchRBRError, friSmoothBatchRBRError]
    exact max_ne_top ENNReal.ofReal_ne_top (max_ne_top (by finiteness) (by finiteness))
  rw [ENNReal.coe_toNNReal hne]
  exact friBatchBCS_romSoundness_bound_of_johnson params t hmJ he hdec σ hFS hMT

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the Johnson-bound regime
with separate prover/verifier Merkle budgets `(t_MT, t_FS, L_path)`. -/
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
      (fun σ (t_MT, t_FS, L_path) => friBCSROMErrorNN (params.m + 2)
        ((friBatchRBRError params
          (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
          e (friJohnsonCommitBound params mJ)).toNNReal)
        (Fintype.card (FRIBatchChal F params.d params.q t))
        t_FS (t_MT + params.proofOracleQueries * (L_path + 1)) σ) := by
  refine succWithin_of_apply_true_le_coe ?_
  rintro σ ⟨t_MT, t_FS, L_path⟩ P ⟨hMT, hFS, hops⟩
  rw [friBCSROMErrorNN_coe (card_friBatchChal_pos params.d params.q t)]
  have hne : friBatchRBRError params
      (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
        (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
      e (friJohnsonCommitBound params mJ) ≠ ⊤ := by
    rw [friBatchRBRError, friSmoothBatchRBRError]
    exact max_ne_top ENNReal.ofReal_ne_top (max_ne_top (by finiteness) (by finiteness))
  rw [ENNReal.coe_toNNReal hne]
  exact friBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson params t hmJ he hdec σ
    hMT hFS hops

end Batched

/-! ### DEEP-ALI + Batched FRI `Game.SuccWithin` -/

section DeepALI

/-- Concrete `Game.SuccWithin` soundness of `deepALIGame` in the unique-decoding regime for any
unsatisfiable DEEP-ALI system `sys`. -/
theorem deepALIGame_succWithin_of_unique {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra e : ℕ} {Resource : Type*}
    (sys : DeepALISystem F w M c_num q_extra) (hunsat : ¬ sys.Satisfiable)
    (huniq : 2 * e + (sys.params.dim 0 + 1) ≤ 2 ^ sys.params.d)
    (Within : ℕ → Resource → DeepALIProver sys → Prop) :
    Game.SuccWithin (fun adv _ => deepALIGame sys adv) Within
      (fun _ _ =>
        (1 : ℝ≥0) / Fintype.card F + (sys.linkDegBound : ℝ≥0) / sys.oodDom.card +
          (((2 * 2 ^ sys.params.d - 2 ^ (sys.params.d - sys.params.totalLog) : ℕ) : ℝ≥0) /
              Fintype.card F +
            (((2 ^ sys.params.d - e - 1 : ℕ) : ℝ≥0) / 2 ^ sys.params.d) ^ sys.params.q)) := by
  refine succWithin_of_apply_true_le_coe fun _ _ adv _ => ?_
  have hc0 : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hood0 : (sys.oodDom.card : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr sys.hood_nonempty.card_ne_zero
  have hd0 : ((2 : ℝ≥0) ^ sys.params.d) ≠ 0 := by positivity
  simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_div hc0, ENNReal.coe_div hood0,
    ENNReal.coe_div hd0, ENNReal.coe_natCast, ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using deepALIGame_le_of_unique sys hunsat huniq adv

/-- Concrete `Game.SuccWithin` soundness of `deepALIGame` in the `η`-gap Johnson regime for any
unsatisfiable DEEP-ALI system `sys`. -/
theorem deepALIGame_succWithin_of_johnson_eta {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ} {η α : ℝ} {Resource : Type*}
    (sys : DeepALISystem F w M c_num q_extra) (hunsat : ¬ sys.Satisfiable) (hη : 0 < η)
    (hα_ge : Real.sqrt ((sys.params.dim 0 : ℝ) / (2 ^ sys.params.d : ℝ)) + η ≤ α)
    (hα_le : α ≤ 1)
    (hinterp_card : sys.params.dim 0 + 1 ≤ ⌈α * (2 ^ sys.params.d : ℝ)⌉₊)
    (hjohnson : 2 ^ sys.params.d * sys.params.dim 0 < ⌈α * (2 ^ sys.params.d : ℝ)⌉₊ ^ 2)
    (Within : ℕ → Resource → DeepALIProver sys → Prop) :
    let L := sys.johnsonListBound α
    Game.SuccWithin (fun adv _ => deepALIGame sys adv) Within
      (fun _ _ =>
        ((L ^ w : ℕ) : ℝ≥0) / Fintype.card F +
          ((L ^ (w + (q_extra + 1)) * sys.linkDegBound : ℕ) : ℝ≥0) / sys.oodDom.card +
          Real.toNNReal (friSmoothBatchJohnsonEtaCommitError sys.params η + α ^ sys.params.q)) := by
  intro L
  refine succWithin_of_apply_true_le_coe fun _ _ adv _ => ?_
  have hc0 : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hood0 : (sys.oodDom.card : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr sys.hood_nonempty.card_ne_zero
  simpa only [ENNReal.coe_add, ENNReal.coe_div hc0, ENNReal.coe_div hood0,
    ENNReal.coe_natCast, ENNReal.ofNNReal_toNNReal] using
    deepALIGame_le_of_johnson_eta sys hunsat hη hα_ge hα_le hinterp_card hjohnson adv

/-- Binary 2-to-1 `FRIParams` specialization of `deepALIGame_succWithin_of_johnson_eta`. -/
theorem deepALIGame_ofBinary_succWithin_of_johnson_eta
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ} {η α : ℝ} {Resource : Type*}
    (binParams : FRIParams F) (sys : DeepALISystem F w M c_num q_extra)
    (hsys : sys.params = binParams.toSmooth) (hunsat : ¬ sys.Satisfiable) (hη : 0 < η)
    (hα_ge : Real.sqrt ((binParams.dim 0 : ℝ) / (2 ^ binParams.d : ℝ)) + η ≤ α)
    (hα_le : α ≤ 1)
    (hinterp_card : binParams.dim 0 + 1 ≤ ⌈α * (2 ^ binParams.d : ℝ)⌉₊)
    (hjohnson : 2 ^ binParams.d * binParams.dim 0 < ⌈α * (2 ^ binParams.d : ℝ)⌉₊ ^ 2)
    (Within : ℕ → Resource → DeepALIProver sys → Prop) :
    let L := sys.johnsonListBound α
    Game.SuccWithin (fun adv _ => deepALIGame sys adv) Within
      (fun _ _ =>
        ((L ^ w : ℕ) : ℝ≥0) / Fintype.card F +
          ((L ^ (w + (q_extra + 1)) * sys.linkDegBound : ℕ) : ℝ≥0) / sys.oodDom.card +
          Real.toNNReal (friBatchJohnsonEtaCommitError binParams η + α ^ binParams.q)) := by
  intro L
  refine succWithin_of_apply_true_le_coe fun _ _ adv _ => ?_
  have hc0 : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hood0 : (sys.oodDom.card : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr sys.hood_nonempty.card_ne_zero
  simpa only [ENNReal.coe_add, ENNReal.coe_div hc0, ENNReal.coe_div hood0,
    ENNReal.coe_natCast, ENNReal.ofNNReal_toNNReal] using
    deepALIGame_ofBinary_le_of_johnson_eta binParams sys hsys hunsat hη hα_ge hα_le
      hinterp_card hjohnson adv

end DeepALI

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
      (fun n r => friBCSROMErrorNN ((params n).m + 1)
        ((friRBRError (params n) (e n) (friJohnsonCommitBound (params n) (mJ n))).toNNReal)
        (Fintype.card (FRIChal (F n) (params n).d (params n).q)) r.1 r.2 (σ n)) :=
  fun n r P hP =>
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
    (hsched : ∀ P, Admissible P → ∃ r : ℕ → ℕ × ℕ,
      (PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2)) ∧
      ∀ n, BCSWithinCost (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
        (σ n) (r n) (P n))
    (hneg : ∀ t_FS Q_MT : ℕ → ℕ, PolynomiallyBounded t_FS → PolynomiallyBounded Q_MT →
      Negligible fun n => friBCSROMErrorNN ((params n).m + 1)
        ((friRBRError (params n) (e n) (friJohnsonCommitBound (params n) (mJ n))).toNNReal)
        (Fintype.card (FRIChal (F n) (params n).d (params n).q)) (t_FS n) (Q_MT n) (σ n)) :
    Game.Indistinguishable
      (fun P n =>
        bcsSoundnessGame (friIOP (params n)) (encSym n) ((params n).proximityLang (e n))
          (P n) (σ n))
      (fun _ _ => PMF.pure false) Admissible :=
  Game.SuccWithin.indistinguishable_pure_false
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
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
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl => ?_⟩
    have hl2 : (2 : ZMod 3) ^ (l % 2) = 1 := by
      calc (2 : ZMod 3) ^ (l % 2)
          = (2 : ZMod 3) ^ (l % 2) * ((2 : ZMod 3) ^ 2) ^ (l / 2) := by
              rw [show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, mul_one]
        _ = (2 : ZMod 3) ^ (l % 2 + 2 * (l / 2)) := by rw [pow_add, pow_mul]
        _ = (2 : ZMod 3) ^ l := by rw [Nat.mod_add_div]
        _ = 1 := hl
    rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · rw [h1, pow_one] at hl2
      exact absurd hl2 (by decide)

/-- Non-constant two-point word `![0, 1]` over `ZMod 3` outside
`oneRoundCheatParams.proximityLang 0`. -/
@[expose] def oneRoundFarWord : OracleTable 1 (ZMod 3) :=
  fun i => if i.val = 0 then 0 else 1

/-- Proof that `oneRoundFarWord` is not in the radius-`0` proximity language of
`oneRoundCheatParams`. -/
theorem oneRoundFarWord_not_mem :
    oneRoundFarWord ∉ oneRoundCheatParams.proximityLang 0 := by
  rintro ⟨c, hc, hdist⟩
  have hle0 : hammingDist oneRoundFarWord c ≤ 0 := hdist
  have hzero : hammingDist oneRoundFarWord c = 0 := Nat.eq_zero_of_le_zero hle0
  have heq : oneRoundFarWord = c := hammingDist_eq_zero.mp hzero
  have hc01 : oneRoundFarWord 0 = oneRoundFarWord 1 := by
    rw [heq]
    obtain ⟨p, hpdeg, hpeval⟩ := hc
    have hp0 : p.degree < (1 : ℕ) :=
      Polynomial.mem_degreeLT.mp (by simpa [oneRoundCheatParams, FRIParams.dim] using hpdeg)
    have hconst : ∃ a : ZMod 3, p = Polynomial.C a := by
      by_cases hz : p = 0
      · exact ⟨0, by simp [hz]⟩
      · refine ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero ?_⟩
        rw [Polynomial.degree_eq_natDegree hz] at hp0
        exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hp0)
    obtain ⟨a, rfl⟩ := hconst
    have h0 := congrFun hpeval 0
    have h1 := congrFun hpeval 1
    simp only [FRIParams.eval, cosetEval, LinearMap.pi_apply, Polynomial.leval_apply,
      Polynomial.eval_C] at h0 h1
    exact h0.symm.trans h1
  exact absurd hc01 (by decide)

private lemma pmf_map_bind_pure {α β γ : Type} (p : PMF α) (f : α → β) (g : β → γ) :
    (p.bind fun a => PMF.pure (f a)).map g = p.map (fun a => g (f a)) := by
  rw [← Function.comp_def PMF.pure f, PMF.bind_pure_comp, PMF.map_comp]
  rfl

private theorem oneRoundCheat_run_eq :
    iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => PMF.pure 0) =
      (PMF.uniformOfFintype (FRIChal (ZMod 3) 1 1)).map fun c =>
        iopVerify (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => c)
          (fun _ => (0 : OracleTable 1 (ZMod 3))) := by
  unfold iopInteractiveGame
  change (iopRunRounds (fun _ => PMF.pure (0 : OracleTable 1 (ZMod 3))) 1 []).map _ = _
  simp only [iopRunRounds, PMF.pure_bind, List.nil_append]
  erw [pmf_map_bind_pure]
  refine congrArg (fun f => PMF.map f (PMF.uniformOfFintype (FRIChal (ZMod 3) 1 1)))
    (funext fun c => ?_)
  congr 1
  · funext j
    simp only [Fin.eq_zero j]
    rfl
  · funext j
    simp only [Fin.eq_zero j]
    rfl

private theorem oneRoundCheat_eval_true :
    iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => PMF.pure 0) true =
      (1 / 2 : ℝ≥0∞) := by
  have hcard : Fintype.card (FRIChal (ZMod 3) 1 1) = 6 := by
    change Fintype.card (ZMod 3 × (Fin 1 → Fin 2)) = 6
    simp [Fintype.card_prod, ZMod.card]
  have hfilt : (Finset.univ.filter fun c : FRIChal (ZMod 3) 1 1 =>
      iopVerify (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => c)
        (fun _ => (0 : OracleTable 1 (ZMod 3))) = true).card = 3 := by
    decide
  rw [oneRoundCheat_run_eq]
  erw [PMF.map_apply, tsum_fintype]
  calc _
      = ∑ b : FRIChal (ZMod 3) 1 1,
          if iopVerify (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => b)
              (fun _ => (0 : OracleTable 1 (ZMod 3))) = true
          then (6 : ℝ≥0∞)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : iopVerify (friIOP oneRoundCheatParams) oneRoundFarWord (fun _ => b)
            (fun _ => (0 : OracleTable 1 (ZMod 3))) = true
        · refine Eq.trans ?_ (ite_eq_left_iff.mpr fun h => absurd hb h).symm
          convert ite_eq_left_iff.mpr fun h => absurd hb.symm h
          erw [PMF.uniformOfFintype_apply, hcard]
          norm_num
        · exact Eq.trans (by convert ite_eq_right_iff.mpr fun h => absurd (Eq.symm h) hb)
            (ite_eq_right_iff.mpr fun h => absurd h hb).symm
    _ = ((3 : ℕ) : ℝ≥0∞) / 6 := by
        rw [← Finset.sum_filter, Finset.sum_const, hfilt, nsmul_eq_mul, div_eq_mul_inv]
    _ = (1 / 2 : ℝ≥0∞) := by
        simpa [ENNReal.coe_div (by norm_num : (6 : ℝ≥0) ≠ 0)] using
          congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : ((3 : ℝ≥0) / 6 : ℝ≥0) = 1 / 2)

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
