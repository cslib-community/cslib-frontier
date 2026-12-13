/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.PietrzakVDF.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `(t, q, ε)` security, finite-control soundness, and sharpness for Pietrzak VDF

Packages the word-level signed-unit Pietrzak VDF Fiat–Shamir soundness reduction of
`CslibFrontier.Crypto.Computational.PietrzakVDF.Security` into explicit concrete `(t, q, ε)`
bounds, finite-control `ControlProfile` transfers, asymptotic recovery, and `0`-query low-order
sharpness/refutation witnesses ([Pietrzak2019], [BonehBunzFisch2018]):

* **Finite-control signed low-order assumption and witness refutation**:
  `WithinSignedLowOrderControl`, `signedLowOrderHard_of_controlWithin`,
  `not_signedLowOrder_succWithin_of_witness`, and `not_signedLowOrder_succWithin_const_15`.
* **Concrete Fiat–Shamir error surface and `< 1` regime criteria**: `pietrzakFSInputLen`,
  `pietrzakFSConcreteError`, `pietrzakFSConcreteError_lt_one`, and
  `pietrzakFSConcreteError_lt_one_of_inv`.
* **Saved-coin / finite-control Fiat–Shamir transfers and asymptotic recovery**:
  `PietrzakFSControlBudget`, `WithinPietrzakFSControl`, `pietrzakFS_succWithin_of_control`,
  `exists_withinSignedLowOrderControl_pietrzakFSForkingAdversary`,
  `succProbability_pietrzakFSGame_le_of_runOracle`,
  `withinPietrzakFSControl_of_computesOracleInTimeOn`,
  `succProbability_pietrzakFSGame_le_of_computesOracleInTimeOn`, and
  `pietrzakFSSoundness_of_controlWithin`.
* **`0`-query modulus-`15` sharpness witness**: `pietrzakZeroQueryMod15Forger`,
  `isQueryBounded_pietrzakZeroQueryMod15Forger`, `isPPT_pietrzakZeroQueryMod15Forger`,
  `succProbability_pietrzakFSGame_zeroQueryMod15_ge`, `not_pietrzakFS_succWithin_const_15`, and
  `not_pietrzakFSSoundness_const_15`.

## Main definitions

* `Cslib.Crypto.PietrzakVDF.WithinSignedLowOrderControl`: finite-control concrete predicate on
  `SignedLowOrderAdversary`.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSInputLen`,
  `Cslib.Crypto.PietrzakVDF.encPietrzakFSOutput`,
  `Cslib.Crypto.PietrzakVDF.pietrzakFSConcreteError`: encoded `(n, N)` length envelope, output
  encoding `ℕ × ℕ × VdfProof ↪ List Bool`, and explicit Fiat–Shamir soundness error
  `(Q : ℝ≥0) / 2 ^ w + NNReal.sqrt ((Q : ℝ≥0) * εLO)`.
* `Cslib.Crypto.PietrzakVDF.PietrzakFSControlBudget`,
  `Cslib.Crypto.PietrzakVDF.WithinPietrzakFSControl`: saved-coin and finite-control admissibility
  predicate for adaptive word-ROM `PietrzakFSAdversary`.
* `Cslib.Crypto.PietrzakVDF.pietrzakZeroQueryMod15Forger`: `0`-query uniform strict-PPT forger
  breaking `pietrzakFSGame` on modulus `15` for any `1 ≤ rounds n` and `1 ≤ challengeBits n`.

## Main results

* `Cslib.Crypto.PietrzakVDF.signedLowOrderHard_of_controlWithin`,
  `Cslib.Crypto.PietrzakVDF.not_signedLowOrder_succWithin_of_witness`: asymptotic low-order
  recovery from finite-control bounds and witness-based concrete refutation.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSConcreteError_lt_one`,
  `Cslib.Crypto.PietrzakVDF.pietrzakFSConcreteError_lt_one_of_inv`: concrete `< 1` regime criteria.
* `Cslib.Crypto.PietrzakVDF.pietrzakFS_succWithin_of_control`,
  `Cslib.Crypto.PietrzakVDF.pietrzakFSSoundness_of_controlWithin`: concrete Fiat–Shamir soundness
  transfer (`Game.SuccWithin`) and asymptotic `PietrzakFSSoundness` recovery.
* `Cslib.Crypto.PietrzakVDF.succProbability_pietrzakFSGame_le_of_runOracle`,
  `Cslib.Crypto.PietrzakVDF.withinPietrzakFSControl_of_computesOracleInTimeOn`,
  `Cslib.Crypto.PietrzakVDF.succProbability_pietrzakFSGame_le_of_computesOracleInTimeOn`: native
  halting-clock saved-coin concrete bounds and uniform resource-predicate extraction.
* `Cslib.Crypto.PietrzakVDF.succProbability_pietrzakFSGame_zeroQueryMod15_ge`,
  `Cslib.Crypto.PietrzakVDF.not_pietrzakFS_succWithin_const_15`,
  `Cslib.Crypto.PietrzakVDF.not_pietrzakFSSoundness_const_15`: exact `≥ 1 / 2` `0`-query
  forgery on `N = 15` and concrete/asymptotic soundness refutations.

## References

* [K. Pietrzak, *Simple Verifiable Delay Functions*][Pietrzak2019] (metadata checked; full PDF
  not inspected directly).
* [D. Boneh, B. Bünz, B. Fisch, *A Survey of Two Verifiable Delay Functions*][BonehBunzFisch2018]
  (metadata checked; full PDF not inspected directly).
-/

public section

namespace Cslib.Crypto.PietrzakVDF

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Protocols.PietrzakVDF
  Turing.MultiTapeTM Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Finite-control `SignedLowOrderHard` predicate, recovery, and sharpness -/

/-- Finite-control concrete predicate on `SignedLowOrderAdversary` over
`encProd encUnary encNat`. -/
abbrev WithinSignedLowOrderControl (n : ℕ) (B : ControlProfile)
    (adversary : SignedLowOrderAdversary) : Prop :=
  WithinControlProfile (encProd encUnary encNat) (encProd encNat encNat) n B
    fun p => adversary p.1 p.2

/-- Recover asymptotic `SignedLowOrderHard setup` from concrete finite-control
`WithinSignedLowOrderControl` bounds negligible along every polynomially bounded `ControlProfile`.
-/
theorem signedLowOrderHard_of_controlWithin {setup : ℕ → PMF ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLO : Game.SuccWithin (signedLowOrderGame setup) WithinSignedLowOrderControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    SignedLowOrderHard setup := by
  intro adversary hadv
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hLO n B adversary (hw n)

/-- Lower bound on `signedLowOrderGame` win probability for any explicit witness `(u, e)` at
modulus `N` under a general modulus distribution `setup`. -/
theorem succProbability_signedLowOrderGame_constWitness_ge (setup : ℕ → PMF ℕ)
    {N u e : ℕ} (hw : isSignedLowOrderSolution N (u, e) = true) (n : ℕ) :
    ((setup n N).toReal).toNNReal ≤
      Game.succProbability (signedLowOrderGame setup (fun _ _ => pure (u, e)) n) := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
    ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [signedLowOrderGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply]
  simpa [hw] using
    le_tsum (f := fun N' => setup n N' *
      (if true = isSignedLowOrderSolution N' (u, e) then 1 else 0)) N

/-- Any concrete resource predicate `Within` admitting all uniform strict-PPT low-order
adversaries at `(n, r)` cannot satisfy `Game.SuccWithin (signedLowOrderGame setup) Within ε`
strictly below `(setup n N).toReal.toNNReal` when `(u, e)` is a valid low-order witness for `N`.
-/
theorem not_signedLowOrder_succWithin_of_witness (setup : ℕ → PMF ℕ) {N u e : ℕ}
    (hwit : isSignedLowOrderSolution N (u, e) = true) {Resource : Type*}
    {Within : ℕ → Resource → SignedLowOrderAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : ∀ A : SignedLowOrderAdversary, A.IsPPT → Within n r A)
    (hε : ε n r < ((setup n N).toReal).toNNReal) :
    ¬ Game.SuccWithin (signedLowOrderGame setup) Within ε := by
  let A : SignedLowOrderAdversary := fun _ _ => pure (u, e)
  have hPPT : A.IsPPT := (ComputableInPolyTime.const (u, e)).isPPTOn
  refine Game.SuccWithin.not_of_lt n r A (hw A hPPT) ?_
  exact lt_of_lt_of_le hε (succProbability_signedLowOrderGame_constWitness_ge setup hwit n)

/-- Concrete refutation on `N = 15`: no concrete resource class admitting uniform strict-PPT
low-order adversaries at `(n, r)` can satisfy `Game.SuccWithin` on `fun _ => PMF.pure 15`
below `1`. -/
theorem not_signedLowOrder_succWithin_const_15 {Resource : Type*}
    {Within : ℕ → Resource → SignedLowOrderAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : ∀ A : SignedLowOrderAdversary, A.IsPPT → Within n r A)
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (signedLowOrderGame (fun _ => PMF.pure 15)) Within ε := by
  refine not_signedLowOrder_succWithin_of_witness (fun _ => PMF.pure 15)
    (by decide : isSignedLowOrderSolution 15 (4, 2) = true) hw ?_
  simpa using hε

/-! ### Concrete Fiat–Shamir error surface and `< 1` regime criteria -/

/-- Encoded input-length envelope passed to `PietrzakFSAdversary` given modulus encoding length
`≤ LN`. -/
@[expose] def pietrzakFSInputLen (n LN : ℕ) : ℕ :=
  2 * n + 1 + LN

private theorem length_pietrzakFSInput_le (n : ℕ) {LN N : ℕ} (hN : (encNat N).length ≤ LN) :
    (encProd encUnary encNat (n, N)).length ≤ pietrzakFSInputLen n LN := by
  dsimp only [pietrzakFSInputLen]
  enc_len

/-- Encoded `(y, steps, proof)` output-and-proof embedding passed out of `PietrzakFSAdversary`. -/
abbrev encPietrzakFSOutput : ℕ × ℕ × VdfProof ↪ List Bool :=
  encProd encNat (encProd encNat encVdfProof)

/-- Concrete Pietrzak Fiat–Shamir soundness error surface for query bound `Q`, challenge width
`w`, and low-order advantage bound `εLO`: `(Q : ℝ≥0) / 2 ^ w + NNReal.sqrt ((Q : ℝ≥0) * εLO)`. -/
@[expose] noncomputable def pietrzakFSConcreteError (Q w : ℕ) (εLO : ℝ≥0) : ℝ≥0 :=
  (Q : ℝ≥0) / 2 ^ w + NNReal.sqrt ((Q : ℝ≥0) * εLO)

/-- Concrete `< 1` regime criterion for `pietrzakFSConcreteError`: if `2 * Q < 2 ^ w` and
`4 * (Q : ℝ≥0) * εLO < 1`, then `pietrzakFSConcreteError Q w εLO < 1`. -/
theorem pietrzakFSConcreteError_lt_one {Q w : ℕ} {εLO : ℝ≥0}
    (hq : 2 * Q < 2 ^ w) (hε : 4 * (Q : ℝ≥0) * εLO < 1) :
    pietrzakFSConcreteError Q w εLO < 1 := by
  unfold pietrzakFSConcreteError
  have h1 : (Q : ℝ≥0) / 2 ^ w < (1 / 2 : ℝ≥0) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ w), one_div, ← div_eq_inv_mul,
      lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
    exact_mod_cast (by omega : Q * 2 < 2 ^ w)
  have h2 : NNReal.sqrt ((Q : ℝ≥0) * εLO) < (1 / 2 : ℝ≥0) := by
    rw [← NNReal.sqrt_sq (1 / 2 : ℝ≥0)]
    refine NNReal.sqrt_lt_sqrt.mpr ?_
    rw [div_pow, one_pow, show (2 : ℝ≥0) ^ 2 = 4 from by norm_num,
      lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 4)]
    simpa only [mul_assoc, mul_comm ((Q : ℝ≥0) * εLO) 4] using hε
  calc
    (Q : ℝ≥0) / 2 ^ w + NNReal.sqrt ((Q : ℝ≥0) * εLO) < (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) :=
      add_lt_add h1 h2
    _ = 1 := by norm_num

/-- Inverse-modulus `< 1` regime criterion for `pietrzakFSConcreteError`: if `2 * Q < 2 ^ w`,
`εLO ≤ (denom : ℝ≥0)⁻¹`, and `4 * Q < denom`, then `pietrzakFSConcreteError Q w εLO < 1`. -/
theorem pietrzakFSConcreteError_lt_one_of_inv {Q w denom : ℕ} {εLO : ℝ≥0}
    (hinv : εLO ≤ (denom : ℝ≥0)⁻¹) (hqw : 2 * Q < 2 ^ w) (hqd : 4 * Q < denom) :
    pietrzakFSConcreteError Q w εLO < 1 := by
  have hdenomPos : 0 < denom := by omega
  refine pietrzakFSConcreteError_lt_one hqw ?_
  have hmul : 4 * (Q : ℝ≥0) * εLO ≤ ((4 * Q : ℕ) : ℝ≥0) * (denom : ℝ≥0)⁻¹ := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
      mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ≥0) ≤ 4 * Q)
  refine hmul.trans_lt ?_
  rw [← div_eq_mul_inv, div_lt_one (by positivity : (0 : ℝ≥0) < denom)]
  exact_mod_cast hqd

/-! ### Saved-coin / finite-control Fiat–Shamir transfers and recovery -/

/-- Concrete resource budget for a saved-coin adaptive word-ROM `PietrzakFSAdversary`:
saved-coin polynomial parameters `(c, d)`, per-modulus query cap `queryBound`, and a finite-control
`ControlProfile` `lowOrderProfile` covering its two-pass forking reduction. -/
structure PietrzakFSControlBudget where
  /-- Saved-coin polynomial leading constant. -/
  c : ℕ
  /-- Saved-coin polynomial degree. -/
  d : ℕ
  /-- Total Fiat–Shamir random-oracle query bound (adversary coins + `rounds n + 1`). -/
  queryBound : ℕ
  /-- Finite-control profile covering `pietrzakFSForkingAdversary`. -/
  lowOrderProfile : ControlProfile

/-- Concrete finite-control and saved-coin admissibility predicate on `PietrzakFSAdversary`
for setup `setup`, round schedule `rounds`, and challenge bit-width `challengeBits`. -/
@[expose] def WithinPietrzakFSControl (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ)
    (n : ℕ) (r : PietrzakFSControlBudget) (A : PietrzakFSAdversary) : Prop :=
  ∃ (kTM : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM kTM Bool Control Unit),
    (∀ n' N' s, ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
        (encPietrzakFSOutput <$> A n' N') s =
      (BitString.uniformList (r.c * ((encProd encUnary encNat (n', N')).length + 1) ^ r.d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n', N'))) s) ∧
    (∀ N ∈ (setup n).support,
      r.c * ((encProd encUnary encNat (n, N)).length + 1) ^ r.d + rounds n + 1 ≤ r.queryBound) ∧
    WithinSignedLowOrderControl n r.lowOrderProfile
      (pietrzakFSForkingAdversary machine r.c r.d rounds challengeBits)

/-- **Concrete finite-control Fiat–Shamir soundness transfer (`Game.SuccWithin`)**: lifts a
concrete `SignedLowOrderHard` finite-control bound `εLO` across the native two-pass forking
reduction to `pietrzakFSGame`. -/
theorem pietrzakFS_succWithin_of_control (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ)
    {εLO : ℕ → ControlProfile → ℝ≥0}
    (hLO : Game.SuccWithin (signedLowOrderGame setup) WithinSignedLowOrderControl εLO) :
    Game.SuccWithin (pietrzakFSGame setup rounds challengeBits)
      (WithinPietrzakFSControl setup rounds challengeBits)
      (fun n r => pietrzakFSConcreteError r.queryBound (challengeBits n)
        (εLO n r.lowOrderProfile)) := by
  intro n r A ⟨kTM, Control, hfin, machine, hrep, hQ, hctrl⟩
  let := hfin
  have h1 := pietrzakFSGame_succProbability_le machine setup rounds challengeBits A r.c r.d
    hrep r.queryBound n hQ
  have h2 := hLO n r.lowOrderProfile _ hctrl
  refine h1.trans ?_
  dsimp only [pietrzakFSConcreteError]
  rw [one_div, ← div_eq_mul_inv]
  exact add_le_add le_rfl (NNReal.sqrt_le_sqrt.mpr (mul_le_mul_of_nonneg_left h2 zero_le))

/-- Every finite-control oracle machine and polynomial round/challenge schedules yield one
polynomially bounded finite-control `ControlProfile` covering `pietrzakFSForkingAdversary` across
all `n`. -/
theorem exists_withinSignedLowOrderControl_pietrzakFSForkingAdversary
    {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinSignedLowOrderControl n B
        (pietrzakFSForkingAdversary machine c d rounds challengeBits) :=
  exists_withinControlProfile_of_isPPTOn
    (isPPT_pietrzakFSForkingAdversary machine c d hrounds hbudget hchal)

private theorem runOracle_eq_bind_runCoins {kTM : ℕ} {Control Operation OracleState : Type}
    [DecidableEq Operation] (machine : Turing.MultiTapePTM kTM Bool Control Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (fuel : ℕ) (input : List Bool) (s : OracleState) :
    ProbOracleComp.runWith oracle (machine.runOracle fuel input) s =
      (BitString.uniformList fuel).bind (fun coins =>
        ProbOracleComp.runWith oracle
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input) s) := by
  have hc := machine.run_interpret_runConfigFrom_eq_coins
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    (fun _ => by simp only [ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform])
    fuel (machine.initialConfig input) s
  have hout := congrArg (PMF.map (fun result => (result.1.tapes.output, result.2))) hc
  rw [PMF.map_bind] at hout
  change ProbOracleComp.runWith oracle ((fun final :
        Turing.MultiTapeMachine.Config kTM Bool Control Operation input => final.tapes.output) <$>
      machine.runConfigFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query
          (spec := fun _ : Operation × List Bool => List Bool) (op, word))
        fuel (machine.initialConfig input)) s =
    (BitString.uniformList fuel).bind fun coins =>
      ProbOracleComp.runWith oracle ((fun final :
          Turing.MultiTapeMachine.Config kTM Bool Control Operation input => final.tapes.output) <$>
        machine.runConfigFromCoins (fun op word => ProbOracleComp.query
            (spec := fun _ : Operation × List Bool => List Bool) (op, word))
          coins (machine.initialConfig input)) s
  simp only [ProbOracleComp.runWith_map]
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  exact hout

private theorem queryBound_pietrzakFS_le (setup : ℕ → PMF ℕ) (rounds : ℕ → ℕ)
    (c d n LN : ℕ) (hGroup : ∀ N ∈ (setup n).support, (encNat N).length ≤ LN) :
    ∀ N ∈ (setup n).support,
      c * ((encProd encUnary encNat (n, N)).length + 1) ^ d + rounds n + 1 ≤
        c * (pietrzakFSInputLen n LN + 1) ^ d + rounds n + 1 := fun N hN => by
  have hlen := length_pietrzakFSInput_le n (hGroup N hN)
  have hpow := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  omega

/-- **Explicit oracle-machine concrete Fiat–Shamir bound**: any `PietrzakFSAdversary` realized via
`machine.runOracle` at step schedule `c * (|x| + 1) ^ d` satisfies the concrete error
`pietrzakFSConcreteError (c * (pietrzakFSInputLen n LN + 1) ^ d + rounds n + 1)` relative to
`pietrzakFSForkingAdversary machine`. -/
theorem succProbability_pietrzakFSGame_le_of_runOracle
    {kTM : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM kTM Bool Control Unit)
    (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ)
    (A : PietrzakFSAdversary) (c d n : ℕ) {LN : ℕ}
    (hrun : ∀ n' N' s, ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
        (encPietrzakFSOutput <$> A n' N') s =
      ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
        (machine.runOracle (c * ((encProd encUnary encNat (n', N')).length + 1) ^ d)
          (encProd encUnary encNat (n', N'))) s)
    (hGroup : ∀ N ∈ (setup n).support, (encNat N).length ≤ LN) :
    Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
      pietrzakFSConcreteError (c * (pietrzakFSInputLen n LN + 1) ^ d + rounds n + 1)
        (challengeBits n) (Game.succProbability (signedLowOrderGame setup
          (pietrzakFSForkingAdversary machine c d rounds challengeBits) n)) := by
  have hrep : ∀ n' N' s, ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
      (encPietrzakFSOutput <$> A n' N') s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n', N')).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n'))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n', N'))) s := fun n' N' s => by
    rw [hrun n' N' s]
    exact runOracle_eq_bind_runCoins machine (wordHashHandler (challengeBits n')) _ _ s
  have hle := pietrzakFSGame_succProbability_le machine setup rounds challengeBits A c d hrep
    (c * (pietrzakFSInputLen n LN + 1) ^ d + rounds n + 1) n
    (queryBound_pietrzakFS_le setup rounds c d n LN hGroup)
  simpa only [pietrzakFSConcreteError, one_div, ← div_eq_mul_inv] using hle

/-- **Resource extraction from `ComputesOracleInTimeOn`**: derives a single uniform polynomially
bounded `ControlProfile` and `WithinPietrzakFSControl` certificate directly from
`ComputesOracleInTimeOn` at polynomial clock `c * (|x| + 1) ^ d`. -/
theorem withinPietrzakFSControl_of_computesOracleInTimeOn
    (setup : ℕ → PMF ℕ) {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary)
    (A : PietrzakFSAdversary) {c d : ℕ}
    (hTime : ComputesOracleInTimeOn (encProd encUnary encNat)
      encPietrzakFSOutput
      (fun p => c * ((encProd encUnary encNat p).length + 1) ^ d)
      (fun p => A p.1 p.2)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n LN : ℕ, (∀ N ∈ (setup n).support, (encNat N).length ≤ LN) →
        WithinPietrzakFSControl setup rounds challengeBits n
          ⟨c, d, c * (pietrzakFSInputLen n LN + 1) ^ d + rounds n + 1, B⟩ A := by
  obtain ⟨_, kTM, Control, hfin, machine, hmach⟩ := hTime
  let := hfin
  obtain ⟨B, hBpoly, hB⟩ := exists_withinSignedLowOrderControl_pietrzakFSForkingAdversary
    machine c d hrounds hbudget hchal
  refine ⟨B, hBpoly, fun n LN hGroup =>
    ⟨kTM, Control, inferInstance, machine, fun n' N' s => ?_,
      queryBound_pietrzakFS_le setup rounds c d n LN hGroup, hB n⟩⟩
  rw [(hmach (n', N') _ (wordHashHandler (challengeBits n')) s).1]
  exact runOracle_eq_bind_runCoins machine (wordHashHandler (challengeBits n')) _ _ s

/-- **Native halting-clock concrete Fiat–Shamir bound**: combines
`withinPietrzakFSControl_of_computesOracleInTimeOn` and `pietrzakFS_succWithin_of_control` to bound
`pietrzakFSGame` for any `ComputesOracleInTimeOn` adversary given `Game.SuccWithin` on
`signedLowOrderGame`. -/
theorem succProbability_pietrzakFSGame_le_of_computesOracleInTimeOn
    (setup : ℕ → PMF ℕ) {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary)
    (A : PietrzakFSAdversary) {c d : ℕ}
    {εLO : ℕ → ControlProfile → ℝ≥0}
    (hLO : Game.SuccWithin (signedLowOrderGame setup) WithinSignedLowOrderControl εLO)
    (hTime : ComputesOracleInTimeOn (encProd encUnary encNat)
      encPietrzakFSOutput
      (fun p => c * ((encProd encUnary encNat p).length + 1) ^ d)
      (fun p => A p.1 p.2)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n LN : ℕ, (∀ N ∈ (setup n).support, (encNat N).length ≤ LN) →
        Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
          pietrzakFSConcreteError (c * (pietrzakFSInputLen n LN + 1) ^ d + rounds n + 1)
            (challengeBits n) (εLO n B) := by
  obtain ⟨B, hBpoly, hctrl⟩ :=
    withinPietrzakFSControl_of_computesOracleInTimeOn setup hrounds hbudget hchal A hTime
  have hsucc := pietrzakFS_succWithin_of_control setup rounds challengeBits hLO
  exact ⟨B, hBpoly, fun n LN hGroup =>
    hsucc n ⟨c, d, c * (pietrzakFSInputLen n LN + 1) ^ d + rounds n + 1, B⟩ A (hctrl n LN hGroup)⟩

/-- **Asymptotic Fiat–Shamir soundness recovery from concrete finite-control
`SignedLowOrderHard`**: whenever concrete `signedLowOrderGame` advantage against
`WithinSignedLowOrderControl` is negligible along every polynomially bounded `ControlProfile`,
`pietrzakFS_succWithin_of_control` recovers `PietrzakFSSoundness setup rounds challengeBits`. -/
theorem pietrzakFSSoundness_of_controlWithin {setup : ℕ → PMF ℕ} {rounds challengeBits : ℕ → ℕ}
    {εLO : ℕ → ControlProfile → ℝ≥0}
    (hLO : Game.SuccWithin (signedLowOrderGame setup) WithinSignedLowOrderControl εLO)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εLO n B)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support, (encNat N).length ≤ cN * (n + 1) ^ dN)
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary)
    (hchal_neg : Negligible fun n => (1 : ℝ≥0) / 2 ^ challengeBits n) :
    PietrzakFSSoundness setup rounds challengeBits := by
  intro A hA
  obtain ⟨kTM, Control, hfin, machine, c, d, -, hrep⟩ := hA.exists_savedCoins
  let := hfin
  obtain ⟨cN, dN, hsetup_le⟩ := hsetup
  obtain ⟨cr, dr, hr_le⟩ := hrounds.polyBounded.exists_le
  let Qbound : ℕ → ℕ := fun n =>
    c * (2 * n + 2 + cN * (n + 1) ^ dN) ^ d + cr * (n + 1) ^ dr + 1
  have hQ_poly : PolynomiallyBounded Qbound := by dsimp only [Qbound]; fun_prop
  obtain ⟨B, hBpoly, hB⟩ := exists_withinSignedLowOrderControl_pietrzakFSForkingAdversary
    machine c d hrounds hbudget hchal
  have hε := hneg B hBpoly
  have hconc := pietrzakFS_succWithin_of_control setup rounds challengeBits hLO
  have hbound : ∀ n, Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
      pietrzakFSConcreteError (Qbound n) (challengeBits n) (εLO n B) := fun n => by
    refine hconc n ⟨c, d, Qbound n, B⟩ A ⟨kTM, Control, inferInstance, machine, ?_, ?_, hB n⟩
    · intro n' N' s
      exact hrep (n', N') _ (wordHashHandler (challengeBits n')) s
    · intro N hN
      have hlenN := hsetup_le n N hN
      have hlenProd : (encProd encUnary encNat (n, N)).length ≤ 2 * n + 1 + cN * (n + 1) ^ dN := by
        enc_len
      have h1 : c * ((encProd encUnary encNat (n, N)).length + 1) ^ d ≤
          c * (2 * n + 2 + cN * (n + 1) ^ dN) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      have h2 : rounds n ≤ cr * (n + 1) ^ dr := by simpa [encUnary_apply] using hr_le n
      dsimp only [Qbound]
      omega
  negligible [pietrzakFSConcreteError] using hbound

/-! ### `0`-query modulus-`15` Fiat–Shamir forgery sharpness witness -/

/-- A `0`-query uniform strict-PPT `PietrzakFSAdversary` against modulus `N = 15`: outputs the
false claim `(x, y) = (1, 4)` (`wordEval 15 k 1 = 1 ≠ 4`) with midpoint list
`4 :: replicate (k-1) 1`, passing `wordFSVerify` whenever the round-`0` challenge is odd. -/
@[expose] def pietrzakZeroQueryMod15Forger (rounds : ℕ → ℕ) : PietrzakFSAdversary :=
  fun n _ => pure (1, 4, ⟨4 :: List.replicate (rounds n - 1) 1⟩)

/-- `pietrzakZeroQueryMod15Forger` makes `0` random-oracle queries on every input. -/
theorem isQueryBounded_pietrzakZeroQueryMod15Forger (rounds : ℕ → ℕ) (n N : ℕ) :
    (pietrzakZeroQueryMod15Forger rounds n N).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `pietrzakZeroQueryMod15Forger` is uniformly strict oracle PPT whenever `rounds` is computable
in unary polynomial time. -/
theorem isPPT_pietrzakZeroQueryMod15Forger {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary) :
    (pietrzakZeroQueryMod15Forger rounds).IsOraclePPT := by
  rw [PietrzakFSAdversary.IsOraclePPT]
  realize_ppt [pietrzakZeroQueryMod15Forger]

private theorem signedPow_15_one (r : ℕ) : signedPow 15 1 r = 1 := by
  have hu1 : isSignedUnit 15 1 = true := by decide
  exact signedUnitOf_inj (isSignedUnit_signedPow hu1 r) hu1
    (by rw [signedUnitOf_signedPow hu1 r, signedUnitOf_one (by decide), one_pow])

private theorem signedPow_15_four_add_two (r : ℕ) :
    signedPow 15 4 (r + 2) = signedPow 15 4 r := by
  have hu4 : isSignedUnit 15 4 = true := by decide
  have h2eq : signedPow 15 4 2 = 1 := by decide
  have h2sq : (signedUnitOf 15 4 hu4) ^ 2 = 1 := by
    rw [← signedUnitOf_signedPow hu4 2]
    exact (signedUnitOf_congr (isSignedUnit_signedPow hu4 2) (isSignedUnit_one (by decide))
      h2eq).trans (signedUnitOf_one (by decide))
  refine signedUnitOf_inj (isSignedUnit_signedPow hu4 _) (isSignedUnit_signedPow hu4 _) ?_
  rw [signedUnitOf_signedPow hu4 (r + 2), pow_add, h2sq, signedUnitOf_signedPow hu4 r]
  exact mul_one ((signedUnitOf 15 4 hu4) ^ r)

private theorem signedPow_15_four_odd {r : ℕ} (hr : r % 2 = 1) :
    signedPow 15 4 r = 4 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r'
    · simp at hr
    · decide
    · rw [signedPow_15_four_add_two]
      exact ih r' (by omega) (by omega)

private theorem signedPow_15_one_or_four {x : ℕ} (hx : x = 1 ∨ x = 4) (r : ℕ) :
    signedPow 15 x r = 1 ∨ signedPow 15 x r = 4 := by
  rcases hx with rfl | rfl
  · exact Or.inl (signedPow_15_one r)
  · induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases r with _ | _ | r'
      · left; decide
      · right; decide
      · rw [signedPow_15_four_add_two]
        exact ih r' (by omega)

private theorem wordEval_15_one (k : ℕ) : wordEval 15 k 1 = 1 := by
  have hu1 : isSignedUnit 15 1 = true := by decide
  rw [wordEval, wordIterSquare_eq_signedPow hu1 (2 ^ k)]
  exact signedPow_15_one (2 ^ 2 ^ k)

private theorem ofBits_listOfFn_mod_two {w : ℕ} (hw : 1 ≤ w) (bits : BitString w)
    (hb : bits ⟨0, hw⟩ = true) :
    Turing.MultiTapeTM.ofBits (List.ofFn bits) % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  rw [List.ofFn_succ]
  simp only [Turing.MultiTapeTM.ofBits, List.foldr_cons, Nat.bit]
  have hb0 : bits 0 = true := hb
  simp only [hb0, Bool.cond_true]
  omega

private theorem uniformOfFintype_bit0_eq_half {w : ℕ} (hw : 1 ≤ w) :
    (∑' bits : BitString w,
      if bits ⟨0, hw⟩ = true then PMF.uniformOfFintype (BitString w) bits else 0) =
      (1 : ℝ≥0∞) / 2 := by
  let flip (b : BitString w) : BitString w := Function.update b ⟨0, hw⟩ (!b ⟨0, hw⟩)
  have hflip_inv : ∀ b, flip (flip b) = b := fun b => by
    ext i
    by_cases hi : i = ⟨0, hw⟩
    · subst hi; simp [flip]
    · simp [flip, hi]
  let S₁ := Finset.univ.filter (fun b : BitString w => b ⟨0, hw⟩ = true)
  let S₀ := Finset.univ.filter (fun b : BitString w => b ⟨0, hw⟩ = false)
  have hcard_eq : S₁.card = S₀.card := by
    refine Finset.card_bij (fun b _ => flip b) ?_ ?_ ?_
    · intro b hb
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simp [flip, hb]
    · intro b₁ _ b₂ _ h
      have := congrArg flip h
      rwa [hflip_inv, hflip_inv] at this
    · intro b hb
      refine ⟨flip b, ?_, hflip_inv b⟩
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simp [flip, hb]
  have hdisj : Disjoint S₁ S₀ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext b; simp [S₁, S₀]
  have hsum_card : 2 * S₁.card = Fintype.card (BitString w) := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ← hcard_eq] at hu
    omega
  rw [tsum_eq_sum (s := S₁) fun b hb => by
    have hnb : b ⟨0, hw⟩ ≠ true := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    exact ite_eq_right_iff.mpr fun h => absurd h hnb]
  have hsum : (∑ b ∈ S₁, (if b ⟨0, hw⟩ = true then PMF.uniformOfFintype (BitString w) b else 0)) =
      (S₁.card : ℝ≥0∞) * (Fintype.card (BitString w) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_congr rfl fun b hb => by
      have hbt : b ⟨0, hw⟩ = true := (Finset.mem_filter.mp hb).2
      rw [ite_eq_left_iff.mpr fun h => absurd hbt h, PMF.uniformOfFintype_apply]]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < S₁.card := by
    have : 0 < Fintype.card (BitString w) := Fintype.card_pos
    omega
  rw [hsum, ← hsum_card, Nat.cast_mul, Nat.cast_ofNat,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, mul_comm (S₁.card : ℝ≥0∞) (2 : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _), mul_one, one_div]

private theorem runWith_wordFSVerifyStep_tail_inv (w k m j x : ℕ)
    (hj : 1 ≤ j) (hjm : j + m ≤ k + 1) (hx : x = 1 ∨ x = 4)
    (c : List (List Bool × BitString w)) :
    ∀ res ∈ (ProbOracleComp.runWith (wordHashHandler w)
        (OracleComp.iterate m (wordFSVerifyStep w 15 ⟨4 :: List.replicate k 1⟩)
          (j, (x, 1))) c).support,
      (res.1.2.1 = 1 ∨ res.1.2.1 = 4) ∧ res.1.2.2 = 1 := by
  induction m generalizing j x c with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff]
    rintro res rfl
    exact ⟨hx, rfl⟩
  | succ m ih =>
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind]
    intro res hres
    supp_cases hres with ⟨⟨st₁, c₁⟩, hstep, htail⟩
    simp only [wordFSVerifyStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] at hstep
    supp_cases hstep with ⟨⟨r, c₂⟩, -, hfold⟩
    rcases hfold with ⟨rfl, rfl⟩
    have hμ : (4 :: List.replicate k 1).getD j 0 = 1 := by
      rw [List.getD_eq_getElem?_getD]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp [show j' < k by omega]
    have hx' : (wordFold 15 (x, 1) 1 r).1 = 1 ∨ (wordFold 15 (x, 1) 1 r).1 = 4 := by
      rcases signedPow_15_one_or_four hx r with hp | hp
      · left; simp only [wordFold, signedMul, hp, Nat.mul_one]; decide
      · right; simp only [wordFold, signedMul, hp, Nat.mul_one]; decide
    have hy' : (wordFold 15 (x, 1) 1 r).2 = 1 := by
      simp only [wordFold, signedMul, signedPow_15_one, Nat.mul_one]
      decide
    dsimp only at htail
    rw [hμ, show wordFold 15 (x, 1) 1 r = ((wordFold 15 (x, 1) 1 r).1, 1) from Prod.ext rfl hy']
      at htail
    exact ih (j + 1) _ (by omega) (by omega) hx' c₁ res htail

private theorem runWith_wordFSVerify_mod15_tail_one (w k : ℕ) (bits : BitString w) :
    (∑' a, (ProbOracleComp.runWith (wordHashHandler w)
        (OracleComp.iterate k (wordFSVerifyStep w 15 ⟨4 :: List.replicate k 1⟩) (0 + 1, (4, 1)))
        [(encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩, bits)]) a *
      (PMF.pure (decide (a.1.2.2 = signedMul 15 a.1.2.1 a.1.2.1) &&
        decide ((4 : ℕ) ≠ wordEval 15 (k + 1) 1))) true) = 1 := by
  let prf : VdfProof := ⟨4 :: List.replicate k 1⟩
  let p_tail := ProbOracleComp.runWith (wordHashHandler w)
    (OracleComp.iterate k (wordFSVerifyStep w 15 prf) (0 + 1, (4, 1)))
    [(encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩, bits)]
  calc
    (∑' a, p_tail a * (PMF.pure (decide (a.1.2.2 = signedMul 15 a.1.2.1 a.1.2.1) &&
        decide ((4 : ℕ) ≠ wordEval 15 (k + 1) 1))) true) = ∑' a, p_tail a := by
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ p_tail.support
      · obtain ⟨hfx, hfy⟩ := runWith_wordFSVerifyStep_tail_inv w k k 1 4 le_rfl
          (by omega) (Or.inr rfl) _ a ha
        have hdec : decide (a.1.2.2 = signedMul 15 a.1.2.1 a.1.2.1) = true := by
          rw [hfy]
          rcases hfx with hx1 | hx4
          · rw [hx1]; decide
          · rw [hx4]; decide
        have hne : decide ((4 : ℕ) ≠ wordEval 15 (k + 1) 1) = true := by
          rw [wordEval_15_one]; decide
        rw [hdec, hne, Bool.and_self]
        simp only [PMF.pure_apply, ↓reduceIte, mul_one]
      · rw [PMF.mem_support_iff, not_not] at ha
        rw [ha, zero_mul]
    _ = 1 := PMF.tsum_coe _

private theorem wordFSVerify_zeroQueryMod15_ge (w k : ℕ) (hw : 1 ≤ w) :
    ((1 : ℝ≥0∞) / 2) ≤
      ((ProbOracleComp.runWith (wordHashHandler w)
          (wordFSVerify w (k + 1) ⟨15, 1, 4⟩ ⟨4 :: List.replicate k 1⟩) []).bind
        fun (acc, _) => PMF.pure (acc && decide ((4 : ℕ) ≠ wordEval 15 (k + 1) 1))) true := by
  let prf : VdfProof := ⟨4 :: List.replicate k 1⟩
  have hlen : prf.midpoints.length = k + 1 := by simp [prf]
  have hall : prf.midpoints.all (isSignedUnit 15) = true := by
    simp only [prf, List.all_cons, List.all_replicate, Bool.and_eq_true]
    exact ⟨by decide, by split_ifs <;> decide⟩
  have hcond : (isSignedUnit 15 1 && isSignedUnit 15 4 &&
      decide (prf.midpoints.length = k + 1) && prf.midpoints.all (isSignedUnit 15)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by decide, by decide⟩, hlen⟩, hall⟩
  rw [wordFSVerify, ite_eq_left_iff.mpr fun h => absurd hcond h, OracleComp.iterate_succ_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind]
  simp only [wordFSVerifyStep, challengeQueryWord, List.getD_cons_zero,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
    absMod, show min (1 % 15) (15 - 1 % 15) = 1 from by decide,
    show min (4 % 15) (15 - 4 % 15) = 4 from by decide]
  have hq_empty : ProbOracleComp.runWith (wordHashHandler w)
      (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩)) [] =
      (PMF.uniformOfFintype (BitString w)).map fun bits =>
        (List.ofFn bits, [(encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩, bits)]) := by
    rw [ProbOracleComp.runWith_query]
    change PMF.map (Prod.map List.ofFn id)
      ((Protocols.ROMSignature.oracle (BitString w)
        (encVdfChallengeQuery ⟨15, 0, 1, 4, 4⟩)).run []) = _
    rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_none rfl, PMF.map_bind]
    simp only [PMF.pure_map, Prod.map_apply, id_eq]
    rfl
  rw [hq_empty]
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply,
    Prod.map_apply, id_eq]
  change (1 : ℝ≥0∞) / 2 ≤ _
  rw [← uniformOfFintype_bit0_eq_half hw]
  refine tsum_le_tsum fun bits => ?_
  by_cases hb : bits ⟨0, hw⟩ = true
  · simp only [hb, ↓reduceIte]
    have htake : (List.ofFn bits).take w = List.ofFn bits := List.take_of_length_le (by simp)
    have hodd : ofBits ((List.ofFn bits).take w) % 2 = 1 := by
      rw [htake]; exact ofBits_listOfFn_mod_two hw bits hb
    have hfold : wordFold 15 (1, 4) 4 (ofBits ((List.ofFn bits).take w)) = (4, 1) := by
      have h1 : signedPow 15 1 (ofBits ((List.ofFn bits).take w)) = 1 := signedPow_15_one _
      have h4 : signedPow 15 4 (ofBits ((List.ofFn bits).take w)) = 4 := signedPow_15_four_odd hodd
      dsimp only [wordFold]
      rw [h1, h4]
      decide
    rw [hfold, runWith_wordFSVerify_mod15_tail_one w k bits, mul_one]
  · simp [hb]

/-- For any `1 ≤ rounds n` and `1 ≤ challengeBits n`, `pietrzakZeroQueryMod15Forger rounds` wins
`pietrzakFSGame setup rounds challengeBits` with probability at least
`(1 / 2 : ℝ≥0) * ((setup n 15).toReal).toNNReal`. -/
theorem succProbability_pietrzakFSGame_zeroQueryMod15_ge (setup : ℕ → PMF ℕ)
    (rounds challengeBits : ℕ → ℕ) (n : ℕ)
    (hr : 1 ≤ rounds n) (hw : 1 ≤ challengeBits n) :
    (1 / 2 : ℝ≥0) * ((setup n 15).toReal).toNNReal ≤
      Game.succProbability
        (pietrzakFSGame setup rounds challengeBits (pietrzakZeroQueryMod15Forger rounds) n) := by
  set k := rounds n - 1
  have hk : rounds n = k + 1 := by omega
  have hstep15 := wordFSVerify_zeroQueryMod15_ge (challengeBits n) k hw
  have hprob : ((1 : ℝ≥0∞) / 2) * setup n 15 ≤
      pietrzakFSGame setup rounds challengeBits (pietrzakZeroQueryMod15Forger rounds) n true := by
    simp only [pietrzakFSGame, pietrzakZeroQueryMod15Forger, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_apply]
    let f : ℕ → ℝ≥0∞ := fun N => setup n N *
      ∑' a, (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, 1, 4⟩
            ⟨4 :: List.replicate k 1⟩) []) a *
        (PMF.pure (a.1 && decide ((4 : ℕ) ≠ wordEval N (rounds n) 1))) true
    rw [← hk, PMF.bind_apply] at hstep15
    change (1 : ℝ≥0∞) / 2 * setup n 15 ≤ _
    calc
      (1 : ℝ≥0∞) / 2 * setup n 15 = setup n 15 * ((1 : ℝ≥0∞) / 2) := mul_comm _ _
      _ ≤ f 15 := mul_le_mul_of_nonneg_left hstep15 zero_le
      _ ≤ ∑' N, f N := le_tsum f 15
      _ = ∑' N, f N := rfl
  ennreal_to_real at hprob
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  push_cast
  rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  simpa only [one_div] using hprob

/-- Any concrete resource predicate `Within` admitting `0`-query uniform strict-PPT
`PietrzakFSAdversary`s at `(n, r)` cannot satisfy `Game.SuccWithin (pietrzakFSGame
(fun _ => PMF.pure 15) rounds challengeBits) Within ε` strictly below `1 / 2` when
`1 ≤ rounds n`, `1 ≤ challengeBits n`, and `rounds` is unary polynomial-time computable. -/
theorem not_pietrzakFS_succWithin_const_15 {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    {Resource : Type*} {Within : ℕ → Resource → PietrzakFSAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hr : 1 ≤ rounds n) (hw : 1 ≤ challengeBits n)
    (hadmit : ∀ A : PietrzakFSAdversary,
      A.IsOraclePPT → (∀ N, (A n N).IsQueryBounded 0) → Within n r A)
    (hε : ε n r < (1 / 2 : ℝ≥0)) :
    ¬ Game.SuccWithin (pietrzakFSGame (fun _ => PMF.pure 15) rounds challengeBits) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (pietrzakZeroQueryMod15Forger rounds)
    (hadmit _ (isPPT_pietrzakZeroQueryMod15Forger hrounds)
      (isQueryBounded_pietrzakZeroQueryMod15Forger rounds n)) ?_
  have hge := succProbability_pietrzakFSGame_zeroQueryMod15_ge (fun _ => PMF.pure 15)
    rounds challengeBits n hr hw
  have hhalf : (1 / 2 : ℝ≥0) ≤
      Game.succProbability (pietrzakFSGame (fun _ => PMF.pure 15) rounds challengeBits
        (pietrzakZeroQueryMod15Forger rounds) n) := by
    simpa using hge
  exact lt_of_lt_of_le hε hhalf

/-- Asymptotic `PietrzakFSSoundness` refutation on `fun _ => PMF.pure 15` whenever
`∀ᶠ n in atTop, 1 ≤ rounds n ∧ 1 ≤ challengeBits n` and `rounds` is unary polynomial-time. -/
theorem not_pietrzakFSSoundness_const_15 {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hge : ∀ᶠ n in Filter.atTop, 1 ≤ rounds n ∧ 1 ≤ challengeBits n) :
    ¬ PietrzakFSSoundness (fun _ => PMF.pure 15) rounds challengeBits := by
  intro hSound
  have hneg := hSound (pietrzakZeroQueryMod15Forger rounds)
    (isPPT_pietrzakZeroQueryMod15Forger hrounds)
  have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤
      Game.succProbability (pietrzakFSGame (fun _ => PMF.pure 15) rounds challengeBits
        (pietrzakZeroQueryMod15Forger rounds) n) :=
    hge.mono fun n ⟨hr, hw⟩ => by
      simpa using succProbability_pietrzakFSGame_zeroQueryMod15_ge (fun _ => PMF.pure 15)
        rounds challengeBits n hr hw
  exact not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_eventually_le hneg hev)

end Cslib.Crypto.PietrzakVDF
