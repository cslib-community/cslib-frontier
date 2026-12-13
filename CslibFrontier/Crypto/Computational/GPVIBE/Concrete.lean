/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete
public import CslibFrontier.Crypto.Computational.GPVIBE.IBE
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen

/-!
# Concrete `(t, q, ε)` Security, Finite-Control LWE Bridges, and Sharpness for `GPVIBE`

Packages the idealized Dual-Regev IBE reduction (`gpvIBE_ideal_ind_id_cpa_advantage_le` in
`CslibFrontier.Crypto.Computational.GPVIBE.IBE`) and `Cslib.Crypto.DecisionLWE` into concrete
resource-indexed bounds (`Cslib.Crypto.Game.IndistinguishableWithin`, `WithinLWEControl`),
native `(t, q, ε)` stage-clock bounds (`GPVWordAdversary` via `ComputesOracleInTimeAndQueriesOn`
and `ComputesOracleInTimeOn`), `< 1` operating regimes, and sharpness/refutation witnesses
(without duplicating `IBE.lean`'s hybrid proof).

## Scope and honest security caveats

* `gpvIBEGame` and `gpvIBELWEAdv` (`IBESim.lean`, `IBEEager.lean`) are `noncomputable` `PMF` /
  `OracleComp` experiments parameterized by an abstract `DualRegev.GPVTrapdoor`. Accordingly,
  `gpvIBELWEProb` is not claimed directly in `WithinLWEControl`; instead:
  1. `WithinLWEControl` and `WithinLWETime` characterize concrete `LWE.Distinguisher`s over
     `LWE.encInput`, and recover asymptotic `DecisionLWEWithErrors` / `DecisionLWE`.
  2. `gpvIBELWEProb_le_of_closeTo_lweControl` bridges `gpvIBELWEProb` to any finite-control
     `LWE.Distinguisher` that approximates `gpvIBELWEAdv` within pointwise distance `δ`.
  3. `GPVWordAdversary` compiles concrete `(t, q)` `ComputesOracleInTimeAndQueriesOn` /
     `ComputesOracleInTimeOn` word-stage certificates directly to `GPVIBEAdversary` bounds.

## Main definitions

* `Cslib.Crypto.GPVIBE.lweEncInputLen`, `Cslib.Crypto.GPVIBE.WithinLWEControl`,
  `Cslib.Crypto.GPVIBE.WithinLWETime`: concrete finite-control and halting-time predicates for
  `LWE.Distinguisher`.
* `Cslib.Crypto.GPVIBE.gpvLWERealGame`, `Cslib.Crypto.GPVIBE.gpvLWEUniformGame`,
  `Cslib.Crypto.GPVIBE.gpvIBEConcreteError`, `Cslib.Crypto.GPVIBE.GPVIBEResources`,
  `Cslib.Crypto.GPVIBE.WithinGPVIBEResources`: concrete `(q₁, q₂, LWE)` game and error surface.
* `Cslib.Crypto.GPVIBE.GPVWordAdversary`, `Cslib.Crypto.GPVIBE.gpvChooseInputLen`,
  `Cslib.Crypto.GPVIBE.gpvGuessInputLen`: native `(t, q)` word-stage wrapper for `GPVIBE`.
* `Cslib.Crypto.GPVIBE.lweZeroNoiseRangeDist`, `Cslib.Crypto.GPVIBE.lweZeroNoiseFixedDist`,
  `Cslib.Crypto.GPVIBE.gpvZeroQueryNoiselessAdv`, `Cslib.Crypto.GPVIBE.gpvSelfExtractAdv`,
  `Cslib.Crypto.GPVIBE.gpvOneQueryNoiselessAdv`: explicit sharpness and refutation witnesses.

## Main results

* `Cslib.Crypto.GPVIBE.decisionLWEWithErrors_of_controlWithin`,
  `Cslib.Crypto.GPVIBE.decisionLWE_of_controlWithin`,
  `Cslib.Crypto.GPVIBE.decisionLWEWithErrors_of_withinTime`: concrete-to-asymptotic `DecisionLWE`
  recovery from finite-control and halting-time bounds.
* `Cslib.Crypto.GPVIBE.gpvIBELWEProb_le_of_closeTo_lweControl`,
  `Cslib.Crypto.GPVIBE.gpvIBE_indistinguishableWithin`,
  `Cslib.Crypto.GPVIBE.gpvIBE_indistinguishableWithin_of_lweControl`: concrete adaptive ROM
  IND-ID-CPA `Game.IndistinguishableWithin` bounds.
* `Cslib.Crypto.GPVIBE.advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.GPVIBE.advantage_gpvWordAdversary_le_of_computesOracleInTimeOn`: native `(t, q, ε)`
  stage bounds from `ComputesOracleInTimeAndQueriesOn` and `ComputesOracleInTimeOn`.
* `Cslib.Crypto.GPVIBE.gpvIBEConcreteError_lt_one`,
  `Cslib.Crypto.GPVIBE.succProbability_decryptionErrorGame_w_zero`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one`,
  `Cslib.Crypto.GPVIBE.not_decisionLWE_fixedZeroNoise`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvSelfExtractAdv_eq_zero`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one`: non-vacuous `< 1`
  criterion, `w = 0` correctness collapse, `kCache` self-query collapse, and noiseless `η = 0` LWE
  and IBE refutations.
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

/-! ### Concrete `(t, ε)` and Finite-Control Decision-LWE Bridges -/

section ConcreteLWE

/-- Exact encoded bit length of `LWE.encInput n m w x` at security parameter `κ = x.secParam`:
framed `encUnary κ` (`2 * κ + 1`) followed by row-major `[b | A]` (`m κ * (n κ + 1) * w κ`). -/
@[expose] def lweEncInputLen (n m w : ℕ → ℕ) (κ : ℕ) : ℕ :=
  2 * κ + 1 + m κ * (n κ + 1) * w κ

/-- Exact length formula for `LWE.encInput n m w x`. -/
theorem length_lweEncInput_eq {n m w : ℕ → ℕ} (x : LWE.Input n m w) :
    (LWE.encInput n m w x).length = lweEncInputLen n m w x.secParam := by
  rw [LWE.encInput_apply, lweEncInputLen]
  enc_len [Matrix.length_toBinary]

/-- Finite-control admissibility predicate for `LWE.Distinguisher n m w` over `LWE.encInput`. -/
abbrev WithinLWEControl (n m w : ℕ → ℕ) (κ : ℕ) (B : ControlProfile)
    (D : LWE.Distinguisher n m w) : Prop :=
  WithinControlProfile (LWE.encInput n m w) encBool κ B fun x => D x.secParam x.matrix x.target

/-- Halting-time admissibility predicate for `LWE.Distinguisher n m w` bounding `T x.secParam`
on `LWE.encInput n m w`. -/
@[expose] def WithinLWETime (n m w : ℕ → ℕ) (κ t : ℕ) (D : LWE.Distinguisher n m w) : Prop :=
  ∃ T : ℕ → ℕ, T κ ≤ t ∧
    ComputesInTimeOn (LWE.encInput n m w) encBool (fun x => T x.secParam)
      fun x => D x.secParam x.matrix x.target

/-- Recover asymptotic `DecisionLWEWithErrors` from finite-control `WithinLWEControl` bounds that
are negligible along every polynomially bounded step profile. -/
theorem decisionLWEWithErrors_of_controlWithin {n m w : ℕ → ℕ}
    {errors : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n m w) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ))) (errors κ) (D κ))
      (fun (D : LWE.Distinguisher n m w) κ => LWE.randomGame (D κ))
      (WithinLWEControl n m w) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionLWEWithErrors n m w errors := by
  intro D hD
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg B hB) fun κ => hconc κ B D (hw κ)

/-- Recover asymptotic `DecisionLWE` from finite-control `WithinLWEControl` bounds that are
negligible along every polynomially bounded step profile. -/
theorem decisionLWE_of_controlWithin {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n m w) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ))
      (fun (D : LWE.Distinguisher n m w) κ => LWE.randomGame (D κ))
      (WithinLWEControl n m w) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionLWE n m w noise :=
  decisionLWEWithErrors_of_controlWithin hconc hneg

/-- Recover asymptotic `DecisionLWEWithErrors` from `WithinLWETime` concrete bounds whenever input
dimensions `n, m, w` make `lweEncInputLen n m w` polynomially bounded. -/
theorem decisionLWEWithErrors_of_withinTime {n m w : ℕ → ℕ}
    {errors : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ))}
    {ε : ℕ → ℕ → ℝ≥0}
    (hlen : PolynomiallyBounded (lweEncInputLen n m w))
    (hconc : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n m w) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ))) (errors κ) (D κ))
      (fun (D : LWE.Distinguisher n m w) κ => LWE.randomGame (D κ))
      (WithinLWETime n m w) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun κ => ε κ (T κ)) :
    DecisionLWEWithErrors n m w errors := by
  intro D hD
  obtain ⟨T₀, hT₀, hc⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d, hle⟩ := hT₀.exists_le
  let T : ℕ → ℕ := fun κ => c * (lweEncInputLen n m w κ + 1) ^ d
  have hTpoly : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul ((hlen.add (.const 1)).pow d)
  have hc' : ComputesInTimeOn (LWE.encInput n m w) encBool (fun x => T x.secParam)
      (fun x => D x.secParam x.matrix x.target) :=
    hc.mono fun x => (hle x).trans_eq (by rw [length_lweEncInput_eq])
  exact negligible_of_le (hneg T hTpoly) fun κ =>
    hconc κ (T κ) D ⟨T, le_rfl, hc'⟩

end ConcreteLWE

/-! ### Concrete Resource-Indexed `GPVIBE` Security and `(t, q, ε)` Word Reduction -/

section ConcreteGPVIBE

/-- Real `(m + 1)`-sample Decision-LWE experiment induced by `gpvIBELWEAdv`. -/
@[expose] noncomputable def gpvLWERealGame {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (D : PMF (Fin m → ℤ)) (η q_1 : ℕ) (adv : GPVIBEAdversary n m w ID) (_κ : ℕ) : Game :=
  (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind (gpvIBELWEAdv q_1 D adv)

/-- Uniform `(m + 1)`-sample Decision-LWE experiment induced by `gpvIBELWEAdv`. -/
@[expose] noncomputable def gpvLWEUniformGame {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (D : PMF (Fin m → ℤ)) (q_1 : ℕ) (adv : GPVIBEAdversary n m w ID) (_κ : ℕ) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
    (gpvIBELWEAdv q_1 D adv)

/-- Unfolds `gpvIBELWEProb` to `Game.advantage` between `gpvLWERealGame` and
`gpvLWEUniformGame`. -/
theorem gpvIBELWEProb_eq_advantage {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (η q_1 : ℕ) (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID) (κ : ℕ) :
    gpvIBELWEProb η q_1 D adv =
      Game.advantage (gpvLWERealGame D η q_1 adv κ) (gpvLWEUniformGame D q_1 adv κ) :=
  rfl

/-- Concrete IND-ID-CPA error surface combining trapdoor regularity `ε_keyGen`, preimage distance
`ε_pre`, leftover-hash syndrome error `ε_syn`, query budgets `(q₁, q₂)`, and LWE distinguishing
advantage `ε_lwe`. -/
@[expose] noncomputable def gpvIBEConcreteError
    (q₁ q₂ : ℕ) (ε_keyGen ε_pre ε_syn ε_lwe : ℝ≥0) : ℝ≥0 :=
  2 * ε_keyGen +
    2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * ε_pre +
    2 * ((2 * q₁ + q₂ + 2 : ℕ) : ℝ≥0) * ε_syn +
    2 * ((q₁ + 1 : ℕ) : ℝ≥0) * ε_lwe

/-- Normalizes `gpvIBE_ideal_ind_id_cpa_advantage_le` in terms of `gpvIBEConcreteError`. -/
theorem gpvIBE_advantage_le_concreteError {n m w η q₁ q₂ : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q₁ q₂)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      gpvIBEConcreteError q₁ q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η q₁ D adv) := by
  refine (gpvIBE_ideal_ind_id_cpa_advantage_le T D adv hq hkey hpre hsyn).trans_eq ?_
  unfold gpvIBEConcreteError
  push_cast
  ring

private theorem advantage_le_of_closeTo {g₁ g₂ : Game} {δ : ℝ≥0} (h : CloseTo g₁ g₂ δ) :
    Game.advantage g₁ g₂ ≤ δ := by
  have hcoe := CloseTo.abs_toReal_sub_le δ.coe_nonneg (by simpa using h) {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hcoe
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simpa [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hcoe

private theorem gpvLWERealGame_eq_realGame_of_dist {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w))
    (κ : ℕ) {δ : ℝ≥0}
    (hclose : ∀ M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)),
      CloseTo (gpvIBELWEAdv q_1 D adv M)
        (ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0))) δ) :
    Game.advantage (gpvLWERealGame D η q_1 adv κ)
      (LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ)) ≤ δ := by
  have heq :
      LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ) =
        (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind fun M =>
          ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0)) := by
    simp only [LWE.realGame, LWE.eval_realExperiment, LWE.publicMatrixLaw,
      LWE.publicMatrix_eq_augmentedMatrix, PMF.monad_bind_eq_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun e _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun A _ => ?_
    simp only [PMF.monad_pure_eq_pure, PMF.pure_bind, LWE.augmentedMatrix, Fin.cons_zero,
      Fin.cons_succ]
  rw [heq, gpvLWERealGame]
  exact advantage_le_of_closeTo
    ((CloseTo.bind_right (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η))
      fun M _ => hclose M).mono (by simp))

private theorem gpvLWEUniformGame_eq_randomGame_of_dist {n m w q_1 : ℕ} {ID : Type}
    [DecidableEq ID] (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w))
    (κ : ℕ) {δ : ℝ≥0}
    (hclose : ∀ M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)),
      CloseTo (gpvIBELWEAdv q_1 D adv M)
        (ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0))) δ) :
    Game.advantage (gpvLWEUniformGame D q_1 adv κ) (LWE.randomGame (DLWE κ)) ≤ δ := by
  have heq :
      LWE.randomGame (DLWE κ) =
        (PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
          fun M => ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0)) := by
    rw [LWE.randomGame, LWE.eval_randomExperiment, ← LWE.uniformOfFintype_augmentedMatrix]
    simp only [PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun A _ => ?_
    rw [PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    simp [LWE.augmentedMatrix]
  rw [heq, gpvLWEUniformGame]
  exact advantage_le_of_closeTo
    ((CloseTo.bind_right (PMF.uniformOfFintype _) fun M _ => hclose M).mono (by simp))

/-- Transfers a finite-control `WithinLWEControl` bound on any `δ`-close computable `(m + 1)`-sample
`LWE.Distinguisher` `DLWE` directly to `gpvIBELWEProb η q_1 D adv`. -/
theorem gpvIBELWEProb_le_of_closeTo_lweControl {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ))
      (fun (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w)) κ =>
        LWE.randomGame (DLWE κ))
      (WithinLWEControl (fun _ => n) (fun _ => m + 1) (fun _ => w)) εLWE)
    (κ : ℕ) (B : ControlProfile)
    (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w))
    (hB : WithinLWEControl (fun _ => n) (fun _ => m + 1) (fun _ => w) κ B DLWE)
    {δ : ℝ≥0}
    (hclose : ∀ M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)),
      CloseTo (gpvIBELWEAdv q_1 D adv M)
        (ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0))) δ) :
    gpvIBELWEProb η q_1 D adv ≤ εLWE κ B + 2 * δ := by
  rw [gpvIBELWEProb_eq_advantage η q_1 D adv κ]
  have h1 := gpvLWERealGame_eq_realGame_of_dist (η := η) D adv DLWE κ hclose
  have h2 := hLWE κ B DLWE hB
  have h3 := (Game.advantage_comm _ _).trans_le (gpvLWEUniformGame_eq_randomGame_of_dist D adv DLWE
    κ hclose)
  have htri := (Game.advantage_triangle _ _ _).trans
    (add_le_add h1 ((Game.advantage_triangle _ _ _).trans (add_le_add h2 h3)))
  exact htri.trans_eq (by ring)

/-- Concrete resource bundle `(q₁, q₂, lwe)` for `GPVIBE` reductions. -/
structure GPVIBEResources (LweRes : Type*) where
  /-- Stage-1 (`choose`) oracle query bound. -/
  q₁ : ℕ
  /-- Stage-2 (`guess`) oracle query bound. -/
  q₂ : ℕ
  /-- Concrete `(m + 1)`-sample LWE resource budget for `gpvIBELWEAdv`. -/
  lwe : LweRes

/-- Admissibility predicate combining `adv.QueryBounded r.q₁ r.q₂` with concrete LWE resource
predicate `WithinLWE` on `gpvIBELWEAdv`. -/
@[expose] def WithinGPVIBEResources {n m w : ℕ} {ID : Type} [DecidableEq ID] {LweRes : Type*}
    (D : PMF (Fin m → ℤ))
    (WithinLWE : ℕ → LweRes →
      (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)) → PMF Bool) → Prop)
    (κ : ℕ) (r : GPVIBEResources LweRes) (adv : GPVIBEAdversary n m w ID) : Prop :=
  adv.QueryBounded r.q₁ r.q₂ ∧ WithinLWE κ r.lwe (gpvIBELWEAdv r.q₁ D adv)

/-- Concrete `Game.IndistinguishableWithin` adaptive ROM IND-ID-CPA theorem for `gpvIBEGame` under
arbitrary concrete `(WithinLWE, εLWE)`. -/
theorem gpvIBE_indistinguishableWithin {n m w η : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    {LweRes : Type*} (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn)
    {WithinLWE : ℕ → LweRes →
      (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)) → PMF Bool) → Prop}
    {εLWE : ℕ → LweRes → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun dist _ => (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind dist)
      (fun dist _ =>
        (PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
          dist)
      WithinLWE εLWE) :
    Game.IndistinguishableWithin
      (fun adv _ => gpvIBEGame T η adv false)
      (fun adv _ => gpvIBEGame T η adv true)
      (WithinGPVIBEResources (ID := ID) D WithinLWE)
      (fun κ r => gpvIBEConcreteError r.q₁ r.q₂ ε_keyGen ε_pre ε_syn (εLWE κ r.lwe)) := by
  intro κ r adv ⟨hq, hlwe⟩
  have hmain := gpvIBE_advantage_le_concreteError (η := η) T D adv hq hkey hpre hsyn
  have hl := hLWE κ r.lwe (gpvIBELWEAdv r.q₁ D adv) hlwe
  refine hmain.trans ?_
  dsimp only
  unfold gpvIBEConcreteError
  gcongr
  exact hl

/-- Finite-control specialization of `gpvIBE_indistinguishableWithin` using `WithinLWEControl`
for a `δ`-close computable `(m + 1)`-sample LWE witness `DLWE`. -/
theorem gpvIBE_indistinguishableWithin_of_lweControl {n m w η : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn)
    {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (PMF.pi fun _ : Fin (m + 1) => LWE.noiseLaw w η) (DLWE κ))
      (fun (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w)) κ =>
        LWE.randomGame (DLWE κ))
      (WithinLWEControl (fun _ => n) (fun _ => m + 1) (fun _ => w)) εLWE)
    (κ : ℕ) (r : GPVIBEResources ControlProfile) (δ : ℝ≥0)
    (adv : GPVIBEAdversary n m w ID)
    (hq : adv.QueryBounded r.q₁ r.q₂)
    (DLWE : LWE.Distinguisher (fun _ => n) (fun _ => m + 1) (fun _ => w))
    (hB : WithinLWEControl (fun _ => n) (fun _ => m + 1) (fun _ => w) κ r.lwe DLWE)
    (hclose : ∀ M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)),
      CloseTo (gpvIBELWEAdv r.q₁ D adv M)
        (ProbComp.eval (DLWE κ (fun i j => M i j.succ) (fun i => M i 0))) δ) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      gpvIBEConcreteError r.q₁ r.q₂ ε_keyGen ε_pre ε_syn (εLWE κ r.lwe + 2 * δ) := by
  refine (gpvIBE_advantage_le_concreteError T D adv hq hkey hpre hsyn).trans ?_
  have hl := gpvIBELWEProb_le_of_closeTo_lweControl D adv hLWE κ r.lwe DLWE hB hclose
  unfold gpvIBEConcreteError
  gcongr

/-! ### Native `(t, q, ε)` Stage Clocks via `ComputesOracleInTimeAndQueriesOn` -/

/-- Injection of `GPVIBEChallenge (List Bool)` into bit lists via framed products. -/
@[expose] def encGPVChallenge : GPVIBEChallenge (List Bool) ↪ List Bool where
  toFun c := encProd encBits (encProd encBool (encProd encBool encBits))
    (c.idStar, c.m₀, c.m₁, c.state)
  inj' a b h := by
    have h' := (encProd encBits (encProd encBool (encProd encBool encBits))).injective h
    rcases a with ⟨ia, m0a, m1a, sa⟩
    rcases b with ⟨ib, m0b, m1b, sb⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Injection of `DualRegev.Ciphertext m w` into fixed-width bit lists using
`DualRegev.serializeCiphertext`. -/
@[expose] def encGPVCiphertext (m w : ℕ) : DualRegev.Ciphertext m w ↪ List Bool where
  toFun := DualRegev.serializeCiphertext
  inj' a b h := by
    simpa [DualRegev.decodeCiphertext_serializeCiphertext] using
      congrArg (DualRegev.decodeCiphertext m w) h

/-- Exact `choose` stage encoded input length (`m * n * w`) over `Cslib.Matrix.encBinary m n w`. -/
@[expose] def gpvChooseInputLen (n m w : ℕ) : ℕ := m * n * w

/-- Exact `guess` stage encoded input length envelope given saved-state length `≤ LO`. -/
@[expose] def gpvGuessInputLen (m w LO : ℕ) : ℕ := 2 * LO + 1 + (m + 1) * w

/-- Word-level two-stage oracle adversary over `Operation := Bool` (`false` = `Extract`,
`true` = `H`) for `GPVIBE`. -/
structure GPVWordAdversary where
  /-- Stage 1: given encoded public matrix `A`, query `Extract`/`H` and output a challenge. -/
  choose : List Bool → FunctionOracleComp Bool (GPVIBEChallenge (List Bool))
  /-- Stage 2: given `(state, serialized ct)`, query `Extract`/`H` and output a bit. -/
  guess : List Bool → List Bool → FunctionOracleComp Bool Bool

/-- Compile a `GPVWordAdversary` to a typed `GPVIBEAdversary n m w (List Bool)` using preimage and
digest encoders (`encodePre`, `encodeH`) and a saved-state truncation cap `stateBound`. -/
@[expose] def GPVWordAdversary.toTyped (n m w stateBound : ℕ)
    (encodePre : (Fin m → ℤ) → List Bool)
    (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) : GPVIBEAdversary n m w (List Bool) where
  choose A := ProbOracleComp.simulate
    (fun (q : Bool × List Bool) =>
      if q.1 then
        encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
      else
        encodePre <$>
          ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2))
    (adv.choose (Cslib.Matrix.toBinary A))
  guess st ct := ProbOracleComp.simulate
    (fun (q : Bool × List Bool) =>
      if q.1 then
        encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
      else
        encodePre <$>
          ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2))
    (adv.guess (st.take stateBound) (DualRegev.serializeCiphertext ct))

private theorem length_gpvGuessInput_le {m w LO : ℕ} {st : List Bool}
    (ct : DualRegev.Ciphertext m w) (hst : st.length ≤ LO) :
    (encProd encBits encBits (st, DualRegev.serializeCiphertext ct)).length ≤
      gpvGuessInputLen m w LO := by
  dsimp only [gpvGuessInputLen]
  have hlen : (encProd encBits encBits (st, DualRegev.serializeCiphertext ct)).length =
      2 * st.length + 1 + (m + 1) * w := by
    enc_len [DualRegev.length_serializeCiphertext]
  rw [hlen]
  gcongr

/-- **Concrete `(t, q, ε)` GPVIBE advantage bound from native `ComputesOracleInTimeAndQueriesOn`**
certificates on `GPVWordAdversary`. -/
theorem advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn
    {n m w η : ℕ} {Trapdoor : Type} (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) {t₁ q₁ t₂ q₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeAndQueriesOn (Cslib.Matrix.encBinary m n w) encGPVChallenge
      (fun A => t₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => q₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => adv.choose (Cslib.Matrix.encBinary m n w A)))
    (hGuess : ComputesOracleInTimeAndQueriesOn (encProd encBits encBits) encBool
      (fun p => t₂ (encProd encBits encBits p).length)
      (fun p => q₂ (encProd encBits encBits p).length)
      (fun p => adv.guess p.1 p.2))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    let I₁ := gpvChooseInputLen n m w
    let Q₁ := stepEnvelope q₁ I₁
    let LO := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope q₂ (gpvGuessInputLen m w LO)
    let advT := adv.toTyped n m w LO encodePre encodeH
    Game.advantage (gpvIBEGame T η advT false) (gpvIBEGame T η advT true) ≤
      gpvIBEConcreteError Q₁ Q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η Q₁ D advT) := by
  intro I₁ Q₁ LO Q₂ advT
  have hstep : ∀ q : Bool × List Bool,
      ProbOracleComp.IsQueryBounded
        (if q.1 then
          encodeH <$>
            ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
        else
          encodePre <$>
            ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2)) 1 := by
    rintro ⟨isH, id⟩
    cases isH <;> exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)
  refine gpvIBE_advantage_le_concreteError T D advT ?_ hkey hpre hsyn
  refine ⟨fun A => ?_, fun st ct => ?_⟩
  · have hlen : (Cslib.Matrix.encBinary m n w A).length ≤ I₁ := by
      dsimp only [Cslib.Matrix.encBinary, Function.Embedding.coeFn_mk, I₁, gpvChooseInputLen]
      rw [Cslib.Matrix.length_toBinary]
    dsimp only [advT, GPVWordAdversary.toTyped]
    exact ProbOracleComp.IsQueryBounded.simulate hstep
      ((hChoose.2 A).mono (le_stepEnvelope q₁ hlen))
  · have hlen := length_gpvGuessInput_le ct (List.length_take_le (l := st) (i := LO))
    dsimp only [advT, GPVWordAdversary.toTyped]
    exact ProbOracleComp.IsQueryBounded.simulate hstep
      ((hGuess.2 (st.take LO, DualRegev.serializeCiphertext ct)).mono (le_stepEnvelope q₂ hlen))

/-- **Concrete `(t, ε)` GPVIBE advantage bound from native `ComputesOracleInTimeOn`** stage
clocks alone (deriving stage query caps from the step bounds via
`ComputesOracleInTimeOn.isQueryBounded`). -/
theorem advantage_gpvWordAdversary_le_of_computesOracleInTimeOn
    {n m w η : ℕ} {Trapdoor : Type} (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) {t₁ t₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeOn (Cslib.Matrix.encBinary m n w) encGPVChallenge
      (fun A => t₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => adv.choose (Cslib.Matrix.encBinary m n w A)))
    (hGuess : ComputesOracleInTimeOn (encProd encBits encBits) encBool
      (fun p => t₂ (encProd encBits encBits p).length)
      (fun p => adv.guess p.1 p.2))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    let I₁ := gpvChooseInputLen n m w
    let Q₁ := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope t₂ (gpvGuessInputLen m w Q₁)
    let advT := adv.toTyped n m w Q₁ encodePre encodeH
    Game.advantage (gpvIBEGame T η advT false) (gpvIBEGame T η advT true) ≤
      gpvIBEConcreteError Q₁ Q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η Q₁ D advT) :=
  advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn T D
    encodePre encodeH adv ⟨hChoose, fun _ => hChoose.isQueryBounded _⟩
    ⟨hGuess, fun _ => hGuess.isQueryBounded _⟩ hkey hpre hsyn

end ConcreteGPVIBE

/-! ### Non-Vacuous `< 1` Regime Criteria -/

section NonVacuity

/-- Concrete `< 1` operating regime criterion for `gpvIBEConcreteError`: whenever the four weighted
error terms sum strictly below `1`, the adaptive ROM IND-ID-CPA bound is non-vacuous (`< 1`). -/
theorem gpvIBEConcreteError_lt_one {q₁ q₂ : ℕ} {ε_keyGen ε_pre ε_syn ε_lwe : ℝ≥0}
    (hlt : 2 * ε_keyGen + 2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * ε_pre +
      2 * ((2 * q₁ + q₂ + 2 : ℕ) : ℝ≥0) * ε_syn +
      2 * ((q₁ + 1 : ℕ) : ℝ≥0) * ε_lwe < 1) :
    gpvIBEConcreteError q₁ q₂ ε_keyGen ε_pre ε_syn ε_lwe < 1 := by
  simpa only [gpvIBEConcreteError] using hlt

/-- Strict positivity of `gpvIBEConcreteError` whenever any concrete error component (`ε_syn` or
`ε_lwe` or `ε_keyGen`) is strictly positive. -/
theorem gpvIBEConcreteError_pos_of_lwe_pos {q₁ q₂ : ℕ} {ε_keyGen ε_pre ε_syn ε_lwe : ℝ≥0}
    (hlwe : 0 < ε_lwe) :
    0 < gpvIBEConcreteError q₁ q₂ ε_keyGen ε_pre ε_syn ε_lwe := by
  unfold gpvIBEConcreteError
  have hterm : 0 < 2 * ((q₁ + 1 : ℕ) : ℝ≥0) * ε_lwe := by positivity
  exact lt_of_lt_of_le hterm (le_add_self)

end NonVacuity

/-! ### Sharpness and Refutation Witnesses -/

section SharpnessAndRefutations

private theorem noiseLaw_zero_eq_pure (w : ℕ) :
    LWE.noiseLaw w 0 = PMF.pure 0 := by
  rw [← PMF.bind_pure (LWE.noiseLaw w 0)]
  refine PMF.bind_eq_pure_of_forall_mem_support fun z hz => ?_
  simp only [LWE.noiseLaw, PMF.mem_support_map_iff] at hz
  rcases hz with ⟨a, ha, rfl⟩
  have h := (ProbComp.mem_support_sampleCenteredBinomial_iff 0 a).mp ha
  have : a = 0 := by omega
  subst this
  simp

private theorem encodeBit_true_ne_zero {w : ℕ} (hw : 1 ≤ w) :
    LWE.encodeBit w true ≠ 0 := by
  have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (w - 1) := by positivity
  intro h
  have hval := congrArg ZMod.val h
  simp only [LWE.encodeBit, Bool.toNat_true, Nat.cast_one, one_mul, ZMod.val_zero] at hval
  have hcast : ((2 ^ (w - 1) : ZMod (2 ^ w)).val) = 2 ^ (w - 1) := by
    rw [show (2 ^ (w - 1) : ZMod (2 ^ w)) = ((2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) by push_cast; rfl,
      ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  omega

/-- **Width `w = 0` correctness refutation:** at modulus `2 ^ 0 = 1`, `gpvIBE.decrypt` collapses
every ciphertext to `some false`, so `IBE.decryptionErrorGame` wins with exact probability `1`. -/
theorem succProbability_decryptionErrorGame_w_zero {n m η : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) (id₀ : ID) :
    Game.succProbability
      ((gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true))) = 1 := by
  have heval :
      (gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true)) = PMF.pure true := by
    unfold IBE.decryptionErrorGame gpvIBE
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun keys _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun sk _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct _ => ?_
    have hzero : ∀ x : ZMod (2 ^ 0), x = 0 := fun x => by
      have hlt : x.val < 1 := by simpa using ZMod.val_lt x
      exact ZMod.val_injective _ (by simp [Nat.lt_one_iff.mp hlt])
    have hdec : DualRegev.decrypt sk ct = false := by
      simp [DualRegev.decrypt, hzero, LWE.decode]
    simp [hdec]
  rw [heval]
  simp [Game.succProbability]

/-- Any concrete `Game.SuccWithin` bound strictly below `1` on `decryptionErrorGame` at `w = 0`
is refuted. -/
theorem not_gpvIBE_decryptionError_succWithin_w_zero {n m η : ℕ} {Trapdoor ID Resource : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) (id₀ : ID)
    {Within : ℕ → Resource →
      (ℕ → _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ 0)) → ProbComp (ID × Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hadmit : Within κ r (fun _ _ => pure (id₀, true))) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (fun A _ => (gpvIBE T η H).decryptionErrorGame (A κ)) Within ε := by
  intro hsucc
  have h1 := succProbability_decryptionErrorGame_w_zero T H id₀ (η := η)
  exact not_lt_of_ge ((h1.symm.le).trans (hsucc κ r _ hadmit)) hlt

/-- `w = 0` sharpness: `gpvIBE T η H` fails `(gpvIBE T η H).Correct` whenever `w = 0`. -/
theorem not_gpvIBE_correct_w_zero {n m η : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) [Nonempty ID] :
    ¬ (gpvIBE T η H).Correct := by
  intro hcorr
  obtain ⟨id₀⟩ := ‹Nonempty ID›
  have h0 : Game.succProbability
      ((gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true))) = 0 :=
    (IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero _).mp hcorr _
  have h1 := succProbability_decryptionErrorGame_w_zero T H id₀ (η := η)
  exact absurd (h0.symm.trans h1) zero_ne_one

/-- Deterministic `0`-query adversary breaking `n = 0, η = 0` `gpvIBEGame` with exact advantage
`1` for any `w ≥ 1`. -/
@[expose] def gpvZeroQueryNoiselessAdv (m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary 0 m w ID where
  choose _ := pure ⟨id₀, false, true, []⟩
  guess _ ct := pure (decide (ct.scalar = LWE.encodeBit w true))

/-- `gpvZeroQueryNoiselessAdv` makes `0` queries in both phases. -/
theorem isQueryBounded_gpvZeroQueryNoiselessAdv (m w : ℕ) {ID : Type} (id₀ : ID) :
    (gpvZeroQueryNoiselessAdv m w id₀).QueryBounded 0 0 :=
  ⟨fun _ => .pure _ 0, fun _ _ => .pure _ 0⟩

/-- At dimension `n = 0` and noise `η = 0` (`1 ≤ w`), `gpvZeroQueryNoiselessAdv` achieves exact
advantage `1` in `gpvIBEGame` using `0` queries. -/
theorem advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one {m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor 0 m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w) :
    Game.advantage
      (gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) false)
      (gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) true) = 1 := by
  have heval (bit : Bool) :
      gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) bit = PMF.pure bit := by
    unfold gpvIBEGame gpvIBEGameCore gpvZeroQueryNoiselessAdv
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨A, tr⟩ _ => ?_
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, memoize, List.lookup_nil,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun uStar _ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
    have hx₀0 : x₀ = 0 := by omega
    have hdot : uStar ⬝ᵥ s = 0 := by simp [dotProduct]
    simp only [hx₀0, DualRegev.encryptWithCoins, LWE.encodeBit, hdot, Int.cast_zero, zero_add,
      add_zero, PMF.map, PMF.pure_bind, Function.comp_def, List.lookup_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero, zero_mul,
        Bool.toNat_true, Nat.cast_one, one_mul]
      exact congrArg PMF.pure (decide_eq_false (by
        simpa [LWE.encodeBit] using (encodeBit_true_ne_zero hw).symm))
    · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one, one_mul, decide_true]
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Concrete `0`-query IND-ID-CPA refutation at `n = 0, η = 0, 1 ≤ w`: no `IndistinguishableWithin`
bound admitting `gpvZeroQueryNoiselessAdv` can drop strictly below `1`. -/
theorem not_gpvIBE_indistinguishableWithin_n_zero {m w : ℕ} {Trapdoor ID Resource : Type}
    [DecidableEq ID] (T : GPVTrapdoor 0 m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    {Within : ℕ → Resource → GPVIBEAdversary 0 m w ID → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hadmit : Within κ r (gpvZeroQueryNoiselessAdv m w id₀)) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv _ => gpvIBEGame T 0 adv false)
      (fun adv _ => gpvIBEGame T 0 adv true) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r _ hadmit
    (by simpa [advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one T id₀ hw] using hlt)

/-- Parameterized `0`-query noiseless-LWE distinguisher checking `∃ s, A *ᵥ s = b`. -/
@[expose] noncomputable def lweZeroNoiseRangeDist (n m w : ℕ → ℕ) : LWE.Distinguisher n m w :=
  fun κ A b => by
    classical
    exact pure (decide (∃ s : Fin (n κ) → ZMod (2 ^ w κ), A *ᵥ s = b))

private theorem pi_pure_zero {m w : ℕ} :
    PMF.pi (fun _ : Fin m => PMF.pure (0 : ZMod (2 ^ w))) = PMF.pure 0 := by
  ext v
  by_cases hv : v = 0
  · subst hv; simp [PMF.pi_apply, PMF.pure_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hne : v i ≠ (0 : ZMod (2 ^ w)) := hi
    simp only [PMF.pi_apply, PMF.pure_apply, hv, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne])

private theorem realGame_lweZeroNoiseRangeDist_eq {n m w : ℕ → ℕ} (κ : ℕ) :
    LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0)
        (lweZeroNoiseRangeDist n m w κ) =
      PMF.pure true := by
  classical
  simp only [LWE.realGame, LWE.eval_realExperiment, noiseLaw_zero_eq_pure, pi_pure_zero,
    lweZeroNoiseRangeDist, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun A _ => ?_
  simp only [add_zero]
  exact congrArg PMF.pure (by simp only [decide_eq_true_eq]; exact ⟨s, rfl⟩)

private theorem succProbability_randomGame_lweZeroNoiseRangeDist_le {n m w : ℕ → ℕ} (κ : ℕ) :
    Game.succProbability (LWE.randomGame (lweZeroNoiseRangeDist n m w κ)) ≤
      (2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) := by
  classical
  let num : ℝ≥0 := (2 : ℝ≥0) ^ (w κ * n κ)
  let den : ℝ≥0 := (2 : ℝ≥0) ^ (w κ * m κ)
  have hcard_dom : Fintype.card (Fin (n κ) → ZMod (2 ^ w κ)) = 2 ^ (w κ * n κ) := by
    simp [ZMod.card, pow_mul]
  have hcard_cod : Fintype.card (Fin (m κ) → ZMod (2 ^ w κ)) = 2 ^ (w κ * m κ) := by
    simp [ZMod.card, pow_mul]
  have hle_enn :
      (LWE.randomGame (lweZeroNoiseRangeDist n m w κ)) true ≤ (num : ℝ≥0∞) / (den : ℝ≥0∞) := by
    rw [LWE.randomGame, LWE.eval_randomExperiment, PMF.bind_apply]
    calc ∑' A, (PMF.uniformOfFintype _) A *
            ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ w κ))).bind fun b =>
              ProbComp.eval (lweZeroNoiseRangeDist n m w κ A b)) true
        ≤ ∑' A, (PMF.uniformOfFintype _) A * ((num : ℝ≥0∞) / (den : ℝ≥0∞)) := by
          refine tsum_le_tsum fun A => ?_
          gcongr
          let S := Finset.univ.image fun s : Fin (n κ) → ZMod (2 ^ w κ) => A *ᵥ s
          have hS : S.card ≤ 2 ^ (w κ * n κ) := (Finset.card_image_le).trans (by simp [hcard_dom])
          have hsum : ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ w κ))).bind fun b =>
              ProbComp.eval (lweZeroNoiseRangeDist n m w κ A b)) true =
              (S.card : ℝ≥0∞) / (2 ^ (w κ * m κ) : ℝ≥0∞) := by
            simp only [lweZeroNoiseRangeDist, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply,
              PMF.uniformOfFintype_apply, hcard_cod, tsum_fintype]
            rw [Finset.sum_congr rfl (g := fun b =>
                if b ∈ S then ((2 ^ (w κ * m κ) : ℕ) : ℝ≥0∞)⁻¹ else 0) (fun b _ => by
              by_cases hb : b ∈ S
              · have hmem : ∃ s, A *ᵥ s = b := by simpa [S] using hb
                simp [hb, hmem]
              · have hmem : ¬ ∃ s, A *ᵥ s = b := by simpa [S] using hb
                simp [hb, hmem])]
            simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              div_eq_mul_inv]
            push_cast; rfl
          rw [hsum]
          exact ENNReal.div_le_div_right
            (by simpa [num] using (Nat.cast_le (α := ℝ≥0∞)).mpr hS) _
      _ = (num : ℝ≥0∞) / (den : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono (ENNReal.div_ne_top ENNReal.coe_ne_top (by positivity : (den : ℝ≥0∞) ≠ 0))
      hle_enn

/-- Exact noiseless-LWE advantage lower bound `1 - 2 ^ (w κ * n κ) / 2 ^ (w κ * m κ)` for
`lweZeroNoiseRangeDist`. -/
theorem one_sub_le_advantage_lweZeroNoiseRangeDist {n m w : ℕ → ℕ} (κ : ℕ)
    (hdim : w κ * n κ ≤ w κ * m κ) :
    (1 : ℝ≥0) - (2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) ≤
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0) (lweZeroNoiseRangeDist n m w κ) := by
  have hreal : Game.succProbability (LWE.realGame
      (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
      (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0) (lweZeroNoiseRangeDist n m w κ)) = 1 := by
    simp [realGame_lweZeroNoiseRangeDist_eq, Game.succProbability]
  have hrand : (Game.succProbability (LWE.randomGame (lweZeroNoiseRangeDist n m w κ)) : ℝ) ≤
      ((2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) : ℝ) := by
    exact_mod_cast succProbability_randomGame_lweZeroNoiseRangeDist_le (n := n) (m := m) (w := w) κ
  have hdiv : ((2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) : ℝ≥0) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hdim) (by positivity)
  rw [← NNReal.coe_le_coe, LWE.advantage, Game.coe_advantage, hreal, NNReal.coe_one,
    NNReal.coe_sub hdiv]
  push_cast at hrand ⊢
  exact le_trans (by linarith) (le_abs_self _)

/-- Concrete refutation of `lwe_indistinguishableWithin` under noiseless errors `LWE.noiseLaw w 0`
whenever `w κ * n κ ≤ w κ * m κ` and the error bound falls strictly below `1 - 2^(w*n)/2^(w*m)`. -/
theorem not_lwe_indistinguishableWithin_zeroNoise {n m w : ℕ → ℕ} {Resource : Type*}
    {Within : ℕ → Resource → LWE.Distinguisher n m w → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) (hdim : w κ * n κ ≤ w κ * m κ)
    (hadmit : Within κ r (lweZeroNoiseRangeDist n m w))
    (hlt : ε κ r < 1 - (2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ)) :
    ¬ Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n m w) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0) (D κ))
      (fun (D : LWE.Distinguisher n m w) κ => LWE.randomGame (D κ)) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r _ hadmit
    (lt_of_lt_of_le hlt (one_sub_le_advantage_lweZeroNoiseRangeDist κ hdim))

/-- Computable finite-control noiseless-LWE distinguisher for `(n, m, w) = (1, 2, 2)` checking
whether any `s : Fin 4` satisfies `A *ᵥ s = b` modulo `4`. -/
@[expose] def lweZeroNoiseFixedDist :
    LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2) := fun _ A b =>
  let hit (s : Fin 4) : Bool :=
    decide ((A 0 0).val * s.val % 4 = (b 0).val % 4 ∧ (A 1 0).val * s.val % 4 = (b 1).val % 4)
  pure (hit 0 || hit 1 || hit 2 || hit 3)

private theorem lweZeroNoiseFixedDist_eq_rangeDist (κ : ℕ)
    (A : _root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2))) (b : Fin 2 → ZMod (2 ^ 2)) :
    lweZeroNoiseFixedDist κ A b =
      lweZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) κ A b := by
  classical
  dsimp only [lweZeroNoiseFixedDist, lweZeroNoiseRangeDist]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hmem : ∃ s : Fin 4,
        (A 0 0).val * s.val % 4 = (b 0).val % 4 ∧
          (A 1 0).val * s.val % 4 = (b 1).val % 4 := by
      rcases h with ((h0 | h1) | h2) | h3
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    rcases hmem with ⟨s, h0, h1⟩
    refine ⟨fun _ => (s.val : ZMod (2 ^ 2)), ?_⟩
    ext i
    have hcast (x y : ZMod (2 ^ 2)) (hmod : x.val * s.val % 4 = y.val % 4) :
        x * (s.val : ZMod (2 ^ 2)) = y := by
      apply ZMod.val_injective
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast,
        ← Nat.mod_eq_of_lt (ZMod.val_lt y)]
      exact hmod
    fin_cases i
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      exact hcast (A 0 0) (b 0) h0
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      exact hcast (A 1 0) (b 1) h1
  · rintro ⟨sv, hsv⟩
    let sv0 : ℕ := (sv 0).val
    have hsv0 : sv0 < 4 := ZMod.val_lt _
    have hcheck (i : Fin 2) : (A i 0).val * sv0 % 4 = (b i).val % 4 := by
      have hi := congrFun hsv i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hi
      have hvm : (A i 0 * sv 0).val = (A i 0).val * sv0 % 4 := ZMod.val_mul _ _
      exact hvm.symm.trans
        ((congrArg ZMod.val hi).trans (Nat.mod_eq_of_lt (ZMod.val_lt (b i))).symm)
    have h0 := hcheck 0
    have h1 := hcheck 1
    interval_cases sv0 <;> simp_all

private theorem binaryEntry_augmented_target
    (x : LWE.Input (fun _ => 1) (fun _ => 2) (fun _ => 2)) (i : Fin 2) :
    Cslib.Matrix.binaryEntry 2 2
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) i.val 0 =
      (x.target i).val := by
  have h := LWE.binaryEntry_toBinary_augmentedMatrix_zero x.matrix x.target i
  have hlt := Cslib.Matrix.binaryEntry_lt 2 2
    (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) i.val 0
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using hlt)] using congrArg ZMod.val h

private theorem binaryEntry_augmented_matrix
    (x : LWE.Input (fun _ => 1) (fun _ => 2) (fun _ => 2)) (i : Fin 2) :
    Cslib.Matrix.binaryEntry 2 2
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) i.val 1 =
      (x.matrix i 0).val := by
  have h := LWE.binaryEntry_toBinary_augmentedMatrix_succ x.matrix x.target i 0
  have hlt := Cslib.Matrix.binaryEntry_lt 2 2
    (Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)) i.val 1
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using hlt)] using congrArg ZMod.val h

/-- `lweZeroNoiseFixedDist` is uniform strict PPT (`LWE.Distinguisher.IsPPT`) on `LWE.encInput`. -/
theorem isPPT_lweZeroNoiseFixedDist : lweZeroNoiseFixedDist.IsPPT := by
  let wordOf (x : LWE.Input (fun _ => 1) (fun _ => 2) (fun _ => 2)) : List Bool :=
    Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)
  let checkEntry (w : List Bool) (s : ℕ) : Bool :=
    decide (Cslib.Matrix.binaryEntry 2 2 w 0 1 * s % 4 = Cslib.Matrix.binaryEntry 2 2 w 0 0 % 4 ∧
      Cslib.Matrix.binaryEntry 2 2 w 1 1 * s % 4 = Cslib.Matrix.binaryEntry 2 2 w 1 0 % 4)
  have hcomp : ComputableInPolyTime
      (fun x : LWE.Input (fun _ => 1) (fun _ => 2) (fun _ => 2) =>
        checkEntry (wordOf x) 0 || checkEntry (wordOf x) 1 ||
          checkEntry (wordOf x) 2 || checkEntry (wordOf x) 3)
      (LWE.encInput (fun _ => 1) (fun _ => 2) (fun _ => 2)) encBool := by
    have hword : ComputableInPolyTime wordOf
        (LWE.encInput (fun _ => 1) (fun _ => 2) (fun _ => 2)) encBits :=
      LWE.computableInPolyTime_augmentedWord
    have hbe (r c : ℕ) : ComputableInPolyTime
        (fun x => Cslib.Matrix.binaryEntry 2 2 (wordOf x) r c)
        (LWE.encInput (fun _ => 1) (fun _ => 2) (fun _ => 2)) encNat :=
      ComputableInPolyTime.matrixBinaryEntry (.const 2) (.const 2) hword (.const r) (.const c)
    have hce (k : ℕ) : ComputableInPolyTime (fun x => checkEntry (wordOf x) k)
        (LWE.encInput (fun _ => 1) (fun _ => 2) (fun _ => 2)) encBool := by
      have hrow (r : ℕ) : ComputableInPolyTime
          (fun x => decide
            (Cslib.Matrix.binaryEntry 2 2 (wordOf x) r 1 * k % 4 =
              Cslib.Matrix.binaryEntry 2 2 (wordOf x) r 0 % 4))
          (LWE.encInput (fun _ => 1) (fun _ => 2) (fun _ => 2)) encBool := by
        have hl := (ComputableInPolyTime.binary_mul.comp
          ((hbe r 1).prod (.const k))).binary_mod_two_pow (.const (encOut := encUnary) 2)
        have hr := (hbe r 0).binary_mod_two_pow (.const (encOut := encUnary) 2)
        have hbeq := hl.beq hr
        rw [show (fun x =>
            ((fun p => p.1 * p.2) ∘ fun a => (Cslib.Matrix.binaryEntry 2 2 (wordOf a) r 1, k))
              x % 2 ^ 2 == Cslib.Matrix.binaryEntry 2 2 (wordOf x) r 0 % 2 ^ 2) =
            (fun x => decide
              (Cslib.Matrix.binaryEntry 2 2 (wordOf x) r 1 * k % 4 =
                Cslib.Matrix.binaryEntry 2 2 (wordOf x) r 0 % 4))
          from funext fun _ => by
            dsimp only [Function.comp_def]
            rw [show (2 : ℕ) ^ 2 = 4 from rfl]
            exact Bool.eq_iff_iff.mpr (by simp)] at hbeq
        exact hbeq
      simpa only [checkEntry, Bool.decide_and] using (hrow 0).bool_and' (hrow 1)
    exact (((hce 0).bool_or' (hce 1)).bool_or' (hce 2)).bool_or' (hce 3)
  refine hcomp.isPPTOn.congr fun x => ?_
  dsimp only [lweZeroNoiseFixedDist, checkEntry, wordOf]
  have ht0 := by simpa using binaryEntry_augmented_target x 0
  have ht1 := by simpa using binaryEntry_augmented_target x 1
  have hm0 := by simpa using binaryEntry_augmented_matrix x 0
  have hm1 := by simpa using binaryEntry_augmented_matrix x 1
  simp only [ht0, ht1, hm0, hm1, Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

/-- `lweZeroNoiseFixedDist` is admitted by a single polynomially bounded finite-control profile
`WithinLWEControl`. -/
theorem exists_withinLWEControl_lweZeroNoiseFixedDist :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinLWEControl (fun _ => 1) (fun _ => 2) (fun _ => 2) κ B lweZeroNoiseFixedDist :=
  exists_withinControlProfile_of_isPPTOn isPPT_lweZeroNoiseFixedDist

/-- Exact `3 / 4` advantage lower bound for `lweZeroNoiseFixedDist` under noiseless `η = 0`. -/
theorem three_quarters_le_advantage_lweZeroNoiseFixedDist (κ : ℕ) :
    (3 / 4 : ℝ≥0) ≤
      LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
        (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (lweZeroNoiseFixedDist κ) := by
  have heq :
      LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
          (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (lweZeroNoiseFixedDist κ) =
        LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
          (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0)
          (lweZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) κ) := by
    simp only [LWE.advantage, LWE.realGame, LWE.randomGame, LWE.eval_realExperiment,
      LWE.eval_randomExperiment, lweZeroNoiseFixedDist_eq_rangeDist]
  rw [heq]
  have h := one_sub_le_advantage_lweZeroNoiseRangeDist (n := fun _ => 1) (m := fun _ => 2)
    (w := fun _ => 2) κ (by decide)
  exact le_trans (le_tsub_of_add_le_right (by norm_num)) h

/-- Refutes concrete finite-control `WithinLWEControl` security whenever `ε κ B < 3 / 4`. -/
theorem not_lwe_indistinguishableWithin_fixedZeroNoise
    {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ) (B : ControlProfile)
    (hB : WithinLWEControl (fun _ => 1) (fun _ => 2) (fun _ => 2) κ B lweZeroNoiseFixedDist)
    (hlt : ε κ B < 3 / 4) :
    ¬ Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2)) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
          (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (D κ))
      (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2)) κ =>
        LWE.randomGame (D κ))
      (WithinLWEControl (fun _ => 1) (fun _ => 2) (fun _ => 2)) ε :=
  Game.IndistinguishableWithin.not_of_lt κ B _ hB
    (lt_of_lt_of_le hlt (three_quarters_le_advantage_lweZeroNoiseFixedDist κ))

/-- Unconditional refutation of asymptotic `DecisionLWE` at `(1, 2, 2)` under noiseless
`LWE.noiseLaw 2 0`. -/
theorem not_decisionLWE_fixedZeroNoise :
    ¬ DecisionLWE (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => LWE.noiseLaw 2 0) :=
  fun hdec => not_negligible_const (c := (3 / 4 : ℝ≥0)) (by norm_num)
    (negligible_of_le (hdec lweZeroNoiseFixedDist isPPT_lweZeroNoiseFixedDist)
      three_quarters_le_advantage_lweZeroNoiseFixedDist)

/-- Target-identity `Extract` self-query adversary `(q₁ = 0, q₂ = 1)` exercising the `kCache` log
guard. -/
@[expose] def gpvSelfExtractAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary n m w ID where
  choose _ := pure ⟨id₀, false, true, []⟩
  guess _ _ := do
    let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec n m w ID) (Sum.inl id₀)
    return true

/-- `gpvSelfExtractAdv` makes `(0, 1)` oracle queries. -/
theorem isQueryBounded_gpvSelfExtractAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    (gpvSelfExtractAdv n m w id₀).QueryBounded 0 1 :=
  ⟨fun _ => .pure _ 0, fun _ _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (Sum.inl id₀)).bind fun _ =>
      .pure _ 0⟩

/-- Querying `Extract id₀` voids the adversary's challenge output via the `kCache` guard, yielding
exact `0` advantage for all parameters. -/
theorem advantage_gpvIBEGame_gpvSelfExtractAdv_eq_zero {n m w η : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) :
    Game.advantage
      (gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) false)
      (gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) true) = 0 := by
  have heval (bit : Bool) :
      gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) bit = PMF.pure false := by
    simp [gpvIBEGame, gpvIBEGameCore, gpvSelfExtractAdv, gpvIBEHandler, memoize,
      Function.comp_def, PMF.map, PMF.bind_const]
  rw [heval false, heval true, Game.advantage_self]

/-- `(1, 0)`-query noiseless IBE adversary querying `H id₀`, forwarding `(u₀; A)` in its saved
state, and checking `∃ s, A *ᵥ s = ct.vector ∧ u₀ ⬝ᵥ s + LWE.encodeBit w true = ct.scalar`. -/
@[expose] noncomputable def gpvOneQueryNoiselessAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary n m w ID where
  choose A := do
    let u₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec n m w ID) (Sum.inr id₀)
    return ⟨id₀, false, true,
      Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i))⟩
  guess st ct := by
    classical
    let M := Cslib.Matrix.ofBinary (m + 1) n w st
    let A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) := fun i j => M i.succ j
    let u₀ : Fin n → ZMod (2 ^ w) := fun j => M 0 j
    exact pure (decide (∃ s : Fin n → ZMod (2 ^ w),
      A *ᵥ s = ct.vector ∧ u₀ ⬝ᵥ s + LWE.encodeBit w true = ct.scalar))

/-- `gpvOneQueryNoiselessAdv` makes `(1, 0)` oracle queries. -/
theorem isQueryBounded_gpvOneQueryNoiselessAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    (gpvOneQueryNoiselessAdv n m w id₀).QueryBounded 1 0 :=
  ⟨fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (Sum.inr id₀)).bind fun _ => .pure _ 0,
    fun _ _ => .pure _ 0⟩

/-- Under noiseless encryption `η = 0` (`1 ≤ w`), whenever every trapdoor-generated matrix `A`
has trivial right kernel (`∀ s, A *ᵥ s = 0 → s = 0`), `gpvOneQueryNoiselessAdv` breaks
`gpvIBEGame` with exact advantage `1` in `(1, 0)` queries. -/
theorem advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one {n m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    (hinj : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ s : Fin n → ZMod (2 ^ w), keys.1 *ᵥ s = 0 → s = 0) :
    Game.advantage
      (gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) false)
      (gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) true) = 1 := by
  classical
  have heval (bit : Bool) :
      gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) bit = PMF.pure bit := by
    unfold gpvIBEGame gpvIBEGameCore gpvOneQueryNoiselessAdv
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨A, tr⟩ hkeys => ?_
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, gpvIBEHandler, memoize, List.lookup,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.bind_bind,
      Function.comp_def, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun u₀ _ => ?_
    simp only [beq_self_eq_true, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
    have hx0 : x = 0 := funext fun i => Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hx i))
    have hx₀0 : x₀ = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hx₀)
    have hcast0 : DualRegev.castVector w (0 : Fin m → ℤ) = 0 := by
      ext i; simp [DualRegev.castVector]
    have hM : Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i))) =
        _root_.Matrix.of (Fin.cons u₀ fun i => A i) := Cslib.Matrix.ofBinary_toBinary _
    have hdecA : (fun i j => (Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i)))) i.succ j) = A := by
      ext i j; simp [hM]
    have hdecU : (fun j => (Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i)))) 0 j) = u₀ := by
      ext j; simp [hM]
    simp only [hx0, hx₀0, DualRegev.encryptWithCoins, hcast0, Int.cast_zero, add_zero, hdecA,
      hdecU, show (fun j => u₀ j) = u₀ from rfl, PMF.map, PMF.pure_bind, Function.comp_def,
      List.lookup_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, LWE.encodeBit, Bool.toNat_false, Nat.cast_zero,
        zero_mul, add_zero, Bool.toNat_true, Nat.cast_one, one_mul]
      have hno : ¬ ∃ s' : Fin n → ZMod (2 ^ w),
          A *ᵥ s' = A *ᵥ s ∧ u₀ ⬝ᵥ s' + LWE.encodeBit w true = u₀ ⬝ᵥ s := by
        rintro ⟨s', hvec, hsc⟩
        have hdiff : A *ᵥ (s' - s) = 0 := by
          rw [Matrix.mulVec_sub, hvec, sub_self]
        have hs' : s' = s := sub_eq_zero.mp (hinj ⟨A, tr⟩ hkeys (s' - s) hdiff)
        subst hs'
        exact encodeBit_true_ne_zero hw (by simpa using hsc)
      have hno' : ¬ ∃ s' : Fin n → ZMod (2 ^ w),
          A *ᵥ s' = A *ᵥ s ∧ u₀ ⬝ᵥ s' + 2 ^ (w - 1) = u₀ ⬝ᵥ s := by
        simpa [LWE.encodeBit] using hno
      exact congrArg PMF.pure (decide_eq_false hno')
    · simp only [↓reduceIte, LWE.encodeBit, Bool.toNat_true, Nat.cast_one, one_mul]
      exact congrArg PMF.pure (decide_eq_true ⟨s, rfl, rfl⟩)
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Concrete `(1, 0)`-query refutation under noiseless `η = 0` (`1 ≤ w`) for any full-column-rank
trapdoor generator `T`. -/
theorem not_gpvIBE_indistinguishableWithin_noiseless {n m w : ℕ} {Trapdoor ID Resource : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    (hinj : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ s : Fin n → ZMod (2 ^ w), keys.1 *ᵥ s = 0 → s = 0)
    {Within : ℕ → Resource → GPVIBEAdversary n m w ID → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hadmit : Within κ r (gpvOneQueryNoiselessAdv n m w id₀)) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv _ => gpvIBEGame T 0 adv false)
      (fun adv _ => gpvIBEGame T 0 adv true) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r _ hadmit
    (by simpa [advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one T id₀ hw hinj] using hlt)

end SharpnessAndRefutations

end Cslib.Crypto.GPVIBE
