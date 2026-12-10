/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.DamgardNielsen
-- `import all`: unfolds unexposed `sampleDoubleShare`, `dn07MulFunctionality`, and
-- `dn07MulProtocol` in support-membership and counterexample proofs.
import all CslibFrontier.Crypto.Protocols.MPC.DamgardNielsen
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security Bounds and Threshold Separations for Damgård–Nielsen MPC

This module lifts the Damgård–Nielsen double-sharing, Vandermonde extraction, and 1-round online
multiplication guarantees of `CslibFrontier.Crypto.Protocols.MPC.DamgardNielsen` to concrete,
resource-parameterized `Game.IndistinguishableWithin` and `Game.SuccWithin` statements over
arbitrary `{Resource : Type*}` and `{Within}`, together with matching lower bounds and sharp
threshold-violation breaks.

## Scope and gaps

* **Ideal-oracle hybrid model and uncertified simulator (`#5293`):**
  The positive `dn07MulProtocol` privacy statements run in the ideal `doubleShareWorld` oracle
  model with the uncertified `noncomputable` `ProbComp` simulator `dn07MulSim` (`#5293`), and the
  concrete guessing/indistinguishability bounds hold information-theoretically against arbitrary
  (including unbounded) `Within`-admissible adversaries (`#5285`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareRealJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareIdealJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareUniformSim`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareGuessGame`: single double-sharing joint
  and secret-guessing concrete games.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.sampleDoubleShareBatchRealJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.sampleDoubleShareBatchUniformJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.batchDoubleShareCoordGuessGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractCoordGuessGame`: batched
  double-sharing and Vandermonde-extraction games.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulOutputDist`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSharedInputRealGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSharedInputOutputSimGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSharedInputSim`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulReconFailureGame`: DN07 multiplication games.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareReconstructGuesser`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareJointReconstructTest`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulInput2ReconstructTest`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.paramsTwoOne`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.zeroDoubleShareWorld`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulTwoOneFailureGame`: threshold-violation
  distinguishers, guessers, and `m = 2, t = 1` failure witness.

## Main results

* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSchedule_length`: `dn07MulSchedule F m` has
  exact round/message schedule length `1 + m * m` (`1` `doubleShareSpec` call + `m * m`
  all-to-all point-to-point messages).
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.sampleDoubleShare_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.not_doubleShareGuess_succWithin_lt`: `0`-error joint
  indistinguishability and tight `(Fintype.card (F κ) : ℝ≥0)⁻¹` guessing security when
  `I.card ≤ threshold`.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtract_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.sampleDoubleShareBatch_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.batchDoubleShareCoordGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractCoordGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.not_vandermondeExtractCoordGuess_succWithin_lt`:
  `0`-error batch extraction equivalence and tight `(Fintype.card (F κ) : ℝ≥0)⁻¹` per-coordinate
  guessing bounds.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07Mul_of_shares_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07Mul_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSharedInput_sim_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSharedInput_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulReconFailure_succWithin`: `0`-error DN07
  privacy and `0`-error output reconstruction when `2 * threshold < m`.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.not_doubleShareGuess_succWithin_of_authorized`,
  `not_doubleShareSim_indistinguishableWithin_of_authorized`,
  `not_dn07MulSharedInputReal_indistinguishableWithin_of_authorized`,
  `not_dn07MulSharedInput_indistinguishableWithin_of_authorized`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.not_dn07MulTwoOneFailure_succWithin_lt`: sharp
  separations above corruption threshold (`I.card = threshold + 1`) and at `2 * threshold ≥ m`
  (`t = 1, m = 2`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.DamgardNielsen

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal

/-! ### 1. Communication schedule, round count, and protocol evaluation -/

/-- `dn07MulSchedule F m` consists of `1` `doubleShareSpec` oracle round followed by `m * m`
all-to-all point-to-point message rounds. -/
theorem dn07MulSchedule_length (F : Type) (m : ℕ) :
    (dn07MulSchedule F m).length = 1 + m * m := by
  simp [dn07MulSchedule, allToAllSchedule, msgSchedule, allPairs, List.length_flatMap,
    Nat.add_comm]

/-- Evaluating `dn07MulProtocol params` in any `doubleShareSpec` world `W` queries `W ()` once,
broadcasts `dn07MulStep` values, and finishes with `dn07MulFinish`. -/
theorem evalWith_dn07MulProtocol {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (W : MultiOracleWorld (doubleShareSpec F m))
    (xy : Fin m → F × F) :
    (dn07MulProtocol params).evalWith W xy =
      (ProbComp.eval (W () (fun _ => ()))).map fun ans =>
        let msgs : Fin m → F := fun j => dn07MulStep (xy j) (ans j).deg2T
        (fun i => oracleBroadcastView (spec := doubleShareSpec F m) () i (xy i) (ans i) msgs,
         fun i => dn07MulFinish params msgs (ans i).degT) := by
  rw [dn07MulProtocol, Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [Steps.evalWith_oracle, evalWith_broadcastSteps, PMF.map_bind, PMF.pure_map]
  rw [PMF.map]
  refine congrArg (PMF.bind (ProbComp.eval (W () (fun _ => ()))))
    (funext fun ans => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact PartyView.ext rfl rfl
      (Prod.ext (Round.deliverOracle_refl_eq (spec := doubleShareSpec F m) (op := ()) ans i) rfl)
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps]
    rfl

/-! ### Shared uniform-product guessing probability helper -/

private theorem uniformProd_guess_true {F V : Type} [Fintype F] [Nonempty F] [DecidableEq F]
    [Fintype V] [Nonempty V] (D : V → ProbComp F) :
    ((PMF.uniformOfFintype (F × V)).bind fun p =>
      (D p.2).eval.map fun guess => decide (guess = p.1)) true = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [← PMF.uniformOfFintype_prod F V, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  have hrow : ∀ v : V, ((PMF.uniformOfFintype F).bind fun s =>
      (D v).eval.map fun guess => decide (guess = s)) true = (Fintype.card F : ℝ≥0∞)⁻¹ := by
    intro v
    have hswap : ((PMF.uniformOfFintype F).bind fun s =>
        (D v).eval.map fun guess => decide (guess = s)) =
        ((D v).eval.bind fun guess =>
          (PMF.uniformOfFintype F).bind fun s => PMF.pure (decide (guess = s))) := by
      rw [PMF.bind_comm]
      rfl
    have hinner : ∀ guess : F, ((PMF.uniformOfFintype F).bind fun s =>
        PMF.pure (decide (guess = s))) true = (Fintype.card F : ℝ≥0∞)⁻¹ := by
      intro guess
      rw [PMF.bind_apply]
      have hsingle : (∑' s : F, (PMF.uniformOfFintype F) s * PMF.pure (decide (guess = s)) true) =
          (PMF.uniformOfFintype F) guess := by
        refine (tsum_eq_single guess ?_).trans (by simp)
        intro s hs
        have hf : decide (guess = s) = false := decide_eq_false (Ne.symm hs)
        simp [hf]
      rw [hsingle, PMF.uniformOfFintype_apply]
    rw [hswap, PMF.bind_apply]
    have htsum : (∑' guess : F, (D v).eval guess *
        ((PMF.uniformOfFintype F).bind fun s => PMF.pure (decide (guess = s))) true) =
        ∑' guess : F, (D v).eval guess * (Fintype.card F : ℝ≥0∞)⁻¹ :=
      tsum_congr fun guess => congrArg ((D v).eval guess * ·) (hinner guess)
    rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [PMF.bind_apply]
  have houter : (∑' v : V, (PMF.uniformOfFintype V) v *
      ((PMF.uniformOfFintype F).bind fun s =>
        (D v).eval.map fun guess => decide (guess = s)) true) =
      ∑' v : V, (PMF.uniformOfFintype V) v * (Fintype.card F : ℝ≥0∞)⁻¹ :=
    tsum_congr fun v => congrArg ((PMF.uniformOfFintype V) v * ·) (hrow v)
  rw [houter, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem eval_bind_uniformProd_guess_eq_inv {α F V : Type} [Fintype F] [Nonempty F]
    [DecidableEq F] [Fintype V] [Nonempty V] (μ : PMF α) (extract : α → F × V)
    (hunif : μ.map extract = PMF.uniformOfFintype (F × V)) (D : V → ProbComp F) :
    Game.succProbability
      (μ.bind fun a => (D (extract a).2).eval.map fun guess => decide (guess = (extract a).1)) =
      (Fintype.card F : ℝ≥0)⁻¹ := by
  have hprob : (μ.bind fun a =>
      (D (extract a).2).eval.map fun guess => decide (guess = (extract a).1)) true =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
    have hmap : (μ.bind fun a =>
        (D (extract a).2).eval.map fun guess => decide (guess = (extract a).1)) =
        ((μ.map extract).bind fun p =>
          (D p.2).eval.map fun guess => decide (guess = p.1)) := by
      rw [PMF.bind_map]
      rfl
    rw [hmap, hunif]
    exact uniformProd_guess_true D
  rw [Game.succProbability, hprob, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-! ### 2. Single double-sharing (`sampleDoubleShare`) concrete security -/

/-- Real `(secret, I.restrict sh)` joint experiment for `sampleDoubleShare`. -/
@[expose] noncomputable def doubleShareRealJointGame
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ))
    (D : ∀ κ, F κ × (I κ → DoubleShare (F κ)) → ProbComp Bool) (κ : ℕ) : Game :=
  (sampleDoubleShare (params κ) (h2t κ)).eval.bind fun sh =>
    (D κ (Shamir.Polynomial.reconstruct (params κ).point (degTShares sh),
      (I κ).restrict sh)).eval

/-- Simulated `(uniform secret, S)` joint experiment for `sampleDoubleShare` against an arbitrary
view simulator `S`. -/
@[expose] noncomputable def doubleShareIdealJointGame
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (I : ∀ κ, Finset (Party κ)) (S : ∀ κ, ProbComp (I κ → DoubleShare (F κ)))
    (D : ∀ κ, F κ × (I κ → DoubleShare (F κ)) → ProbComp Bool) (κ : ℕ) : Game :=
  (ProbComp.eval do
    let secret ← ProbComp.uniform (F κ)
    let view ← S κ
    return (secret, view)).bind fun p => (D κ p).eval

/-- Canonical uniform simulator for `I`-restricted `DoubleShare` tuples. -/
@[expose] noncomputable def doubleShareUniformSim
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (Party κ)]
    (I : ∀ κ, Finset (Party κ)) (κ : ℕ) : ProbComp (I κ → DoubleShare (F κ)) :=
  ProbComp.uniform (I κ → DoubleShare (F κ))

private theorem eval_doubleShareIdealJoint_uniform
    {F Party : Type} [Field F] [Fintype F] [DecidableEq Party] (I : Finset Party) :
    ProbComp.eval (do
      let secret ← ProbComp.uniform F
      let view ← ProbComp.uniform (I → DoubleShare F)
      return (secret, view)) =
      PMF.uniformOfFintype (F × (I → DoubleShare F)) := by
  simp only [bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform]
  exact PMF.uniformOfFintype_prod F (I → DoubleShare F)

/-- **Concrete `0`-error joint privacy of `sampleDoubleShare`:** whenever
`(I κ).card ≤ (params κ).threshold`, `doubleShareRealJointGame` and
`doubleShareIdealJointGame` with `doubleShareUniformSim` are `0`-indistinguishable over arbitrary
`{Resource}` and `{Within}`. -/
theorem sampleDoubleShare_indistinguishableWithin {Resource : Type*}
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (Within : ℕ → Resource →
      (∀ κ, F κ × (I κ → DoubleShare (F κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (doubleShareRealJointGame params h2t I)
      (doubleShareIdealJointGame I (doubleShareUniformSim I))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  have hreal : doubleShareRealJointGame params h2t I D κ =
      (PMF.uniformOfFintype (F κ × (I κ → DoubleShare (F κ)))).bind fun p => (D κ p).eval := by
    rw [doubleShareRealJointGame,
      ← eval_map_secret_and_restrict_sampleDoubleShare (params κ) (h2t κ) (I κ) (hI κ),
      PMF.bind_map]
    rfl
  have hideal : doubleShareIdealJointGame I (doubleShareUniformSim I) D κ =
      (PMF.uniformOfFintype (F κ × (I κ → DoubleShare (F κ)))).bind fun p => (D κ p).eval := by
    rw [doubleShareIdealJointGame, doubleShareUniformSim, eval_doubleShareIdealJoint_uniform]
  rw [hreal, hideal]
  exact (Game.advantage_self _).le

/-- Secret-guessing game for `sampleDoubleShare`: adversary `D κ` observes `(I κ).restrict sh`
and tries to output `Shamir.Polynomial.reconstruct (params κ).point (degTShares sh)`. -/
@[expose] noncomputable def doubleShareGuessGame
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ))
    (D : ∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ)) (κ : ℕ) : Game :=
  (sampleDoubleShare (params κ) (h2t κ)).eval.bind fun sh =>
    (D κ ((I κ).restrict sh)).eval.map fun guess =>
      decide (guess = Shamir.Polynomial.reconstruct (params κ).point (degTShares sh))

/-- Exact guessing probability `(Fintype.card (F κ) : ℝ≥0)⁻¹` for any guesser `D` when
`(I κ).card ≤ (params κ).threshold`. -/
theorem succProbability_doubleShareGuessGame_eq_inv
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (D : ∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ))
    (κ : ℕ) (hI : (I κ).card ≤ (params κ).threshold) :
    Game.succProbability (doubleShareGuessGame params h2t I D κ) =
      (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  classical
  exact eval_bind_uniformProd_guess_eq_inv (sampleDoubleShare (params κ) (h2t κ)).eval
    (fun sh => (Shamir.Polynomial.reconstruct (params κ).point (degTShares sh),
      (I κ).restrict sh))
    (eval_map_secret_and_restrict_sampleDoubleShare (params κ) (h2t κ) (I κ) hI) (D κ)

/-- **Concrete secret-guessing bound for `sampleDoubleShare`:** for `I.card ≤ threshold` and
arbitrary `{Resource}` / `{Within}`, every guesser succeeds with probability at most `|F κ|⁻¹`. -/
theorem doubleShareGuess_succWithin {Resource : Type*}
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (Within : ℕ → Resource → (∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin (doubleShareGuessGame params h2t I) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) := fun κ _ D _ =>
  (succProbability_doubleShareGuessGame_eq_inv params h2t I D κ (hI κ)).le

/-- **Tightness of the `|F|⁻¹` bound:** if `Within κ₀ r₀` admits any guesser `D₀` and
`(I κ₀).card ≤ (params κ₀).threshold`, no `Game.SuccWithin` bound strictly below
`(Fintype.card (F κ₀) : ℝ≥0)⁻¹` can hold. -/
theorem not_doubleShareGuess_succWithin_lt {Resource : Type*}
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ))
    (Within : ℕ → Resource → (∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : (I κ₀).card ≤ (params κ₀).threshold)
    (D₀ : ∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ)) (hD : Within κ₀ r₀ D₀)
    (hε : ε κ₀ r₀ < (Fintype.card (F κ₀) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (doubleShareGuessGame params h2t I) Within ε :=
  Game.SuccWithin.not_of_lt κ₀ r₀ D₀ hD (by
    rw [succProbability_doubleShareGuessGame_eq_inv params h2t I D₀ κ₀ hI]
    exact hε)

/-! ### 3. Batched double-sharing and Vandermonde extraction concrete security -/

/-- **Concrete `0`-error Vandermonde corruption extraction:** for `I.card ≤ threshold`
and arbitrary corrupted double-sharings `adv`, `vandermondeExtract` applied to `dealWithCorrupt`
is `0`-indistinguishable from honest `sampleDoubleShareBatch` over arbitrary
`{Resource, Within}`. -/
theorem vandermondeExtract_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (adv : ∀ κ, I κ → DealtDoubleShare (params κ)
      ((Fintype.card_fin (m κ)).symm ▸ h2t κ))
    (Within : ℕ → Resource →
      (∀ κ, (Fin (m κ - (params κ).threshold) → Fin (m κ) → DoubleShare (F κ)) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((dealWithCorrupt (params κ) (h2t κ) (I κ) (adv κ)).eval.map
          (vandermondeExtract (params κ))).bind fun sh => (D κ sh).eval)
      (fun D κ =>
        (sampleDoubleShareBatch (params κ) (h2t κ) (m κ - (params κ).threshold)).eval.bind
          fun sh => (D κ sh).eval)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [eval_map_vandermondeExtract_dealWithCorrupt (params κ) (h2t κ) (I κ) (hI κ) (adv κ)]
  exact (Game.advantage_self _).le

/-- Real batch `(secrets, coalition views)` experiment for `sampleDoubleShareBatch`. -/
@[expose] noncomputable def sampleDoubleShareBatchRealJointGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (k : ℕ → ℕ) (I : ∀ κ, Finset (Fin (m κ)))
    (D : ∀ κ, (Fin (k κ) → F κ) × (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp Bool)
    (κ : ℕ) : Game :=
  (sampleDoubleShareBatch (params κ) (h2t κ) (k κ)).eval.bind fun sh =>
    (D κ (fun l => Shamir.Polynomial.reconstruct (params κ).point (degTShares (sh l)),
      fun l => (I κ).restrict (sh l))).eval

/-- Uniform independent baseline for batch `(secrets, coalition views)`. -/
@[expose] noncomputable def sampleDoubleShareBatchUniformJointGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (k : ℕ → ℕ) (I : ∀ κ, Finset (Fin (m κ)))
    (D : ∀ κ, (Fin (k κ) → F κ) × (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp Bool)
    (κ : ℕ) : Game :=
  (PMF.uniformOfFintype ((Fin (k κ) → F κ) × (Fin (k κ) → I κ → DoubleShare (F κ)))).bind
    fun p => (D κ p).eval

/-- **Concrete `0`-error joint privacy of `sampleDoubleShareBatch`:** for `I.card ≤ threshold`,
all `k κ` degree-`t` secrets and coalition views are jointly uniform and independent with `0`
distinguishing error over arbitrary `{Resource, Within}`. -/
theorem sampleDoubleShareBatch_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (k : ℕ → ℕ) (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (Within : ℕ → Resource →
      (∀ κ, (Fin (k κ) → F κ) × (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp Bool) →
        Prop) :
    Game.IndistinguishableWithin
      (sampleDoubleShareBatchRealJointGame params h2t k I)
      (sampleDoubleShareBatchUniformJointGame k I)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  have hreal : sampleDoubleShareBatchRealJointGame params h2t k I D κ =
      sampleDoubleShareBatchUniformJointGame k I D κ := by
    rw [sampleDoubleShareBatchRealJointGame, sampleDoubleShareBatchUniformJointGame,
      ← eval_map_secrets_and_restrict_sampleDoubleShareBatch
        (params κ) (h2t κ) (I κ) (hI κ) (k := k κ),
      PMF.bind_map]
    rfl
  rw [hreal]
  exact (Game.advantage_self _).le

/-- Guessing game for slot `l₀ κ` of `sampleDoubleShareBatch` from all `k κ` coalition views. -/
@[expose] noncomputable def batchDoubleShareCoordGuessGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (k : ℕ → ℕ) (l₀ : ∀ κ, Fin (k κ)) (I : ∀ κ, Finset (Fin (m κ)))
    (D : ∀ κ, (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp (F κ)) (κ : ℕ) : Game :=
  (sampleDoubleShareBatch (params κ) (h2t κ) (k κ)).eval.bind fun sh =>
    (D κ (fun l => (I κ).restrict (sh l))).eval.map fun guess =>
      decide (guess = Shamir.Polynomial.reconstruct (params κ).point (degTShares (sh (l₀ κ))))

/-- End-to-end guessing game for slot `l₀ κ` of `vandermondeExtract (dealWithCorrupt ...)`. -/
@[expose] noncomputable def vandermondeExtractCoordGuessGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, I κ → DealtDoubleShare (params κ)
      ((Fintype.card_fin (m κ)).symm ▸ h2t κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold))
    (D : ∀ κ, (Fin (m κ - (params κ).threshold) → I κ → DoubleShare (F κ)) → ProbComp (F κ))
    (κ : ℕ) : Game :=
  ((dealWithCorrupt (params κ) (h2t κ) (I κ) (adv κ)).eval.map
    (vandermondeExtract (params κ))).bind fun sh =>
      (D κ (fun l => (I κ).restrict (sh l))).eval.map fun guess =>
        decide (guess = Shamir.Polynomial.reconstruct (params κ).point (degTShares (sh (l₀ κ))))

private theorem uniformOfFintype_map_coord {F : Type} [Field F] [Fintype F] {k : ℕ}
    (l₀ : Fin k) :
    (PMF.uniformOfFintype (Fin k → F)).map (fun f => f l₀) = PMF.uniformOfFintype F := by
  classical
  let e : (Fin k → F) ≃ F × ({l : Fin k // l ≠ l₀} → F) :=
    { toFun := fun f => (f l₀, fun l => f l.val)
      invFun := fun (x, g) l => if hl : l = l₀ then x else g ⟨l, hl⟩
      left_inv := fun f => funext fun l => by
        by_cases hl : l = l₀
        · subst hl
          simp
        · simp [hl]
      right_inv := fun (x, g) => Prod.ext (by simp) (funext fun ⟨l, hl⟩ => by simp [hl]) }
  trans (PMF.uniformOfFintype (F × ({l : Fin k // l ≠ l₀} → F))).map Prod.fst
  · relabel_uniform e
  · rw [← PMF.uniformOfFintype_prod F ({l : Fin k // l ≠ l₀} → F), PMF.map_bind]
    have hconst : ∀ a : F, PMF.map (fun _ : {l : Fin k // l ≠ l₀} → F => a)
        (PMF.uniformOfFintype ({l : Fin k // l ≠ l₀} → F)) = PMF.pure a :=
      fun a => PMF.map_const _ _
    simp_rw [PMF.map_comp, Function.comp_def, hconst]
    exact PMF.bind_pure _

private theorem eval_map_coord_and_restrict_batch {F : Type} [Field F] [Fintype F]
    {m k : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (l₀ : Fin k) (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) :
    ((sampleDoubleShareBatch params h2t k).eval.map fun sh =>
      (Shamir.Polynomial.reconstruct params.point (degTShares (sh l₀)),
        fun l => I.restrict (sh l))) =
      PMF.uniformOfFintype (F × (Fin k → I → DoubleShare F)) := by
  have hproj :
      ((sampleDoubleShareBatch params h2t k).eval.map fun sh =>
        (Shamir.Polynomial.reconstruct params.point (degTShares (sh l₀)),
          fun l => I.restrict (sh l))) =
        (PMF.uniformOfFintype ((Fin k → F) × (Fin k → I → DoubleShare F))).map
          fun p => (p.1 l₀, p.2) := by
    rw [← eval_map_secrets_and_restrict_sampleDoubleShareBatch params h2t I hI (k := k),
      PMF.map_comp]
    rfl
  rw [hproj, ← PMF.uniformOfFintype_prod (Fin k → F) (Fin k → I → DoubleShare F), PMF.map_bind]
  have hpush :
      ((PMF.uniformOfFintype (Fin k → F)).bind fun a =>
        PMF.map (fun p => (p.1 l₀, p.2))
          (PMF.map (fun b => (a, b)) (PMF.uniformOfFintype (Fin k → I → DoubleShare F)))) =
        ((PMF.uniformOfFintype (Fin k → F)).map (fun f => f l₀)).bind fun c =>
          PMF.map (fun b => (c, b)) (PMF.uniformOfFintype (Fin k → I → DoubleShare F)) := by
    simp only [PMF.map_comp, Function.comp_def, PMF.bind_map]
  rw [hpush, uniformOfFintype_map_coord l₀,
    PMF.uniformOfFintype_prod F (Fin k → I → DoubleShare F)]

/-- Exact guessing probability `(Fintype.card (F κ) : ℝ≥0)⁻¹` for slot `l₀ κ` of
`batchDoubleShareCoordGuessGame` when `(I κ).card ≤ (params κ).threshold`. -/
theorem succProbability_batchDoubleShareCoordGuessGame_eq_inv
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (k : ℕ → ℕ) (l₀ : ∀ κ, Fin (k κ))
    (I : ∀ κ, Finset (Fin (m κ)))
    (D : ∀ κ, (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp (F κ))
    (κ : ℕ) (hI : (I κ).card ≤ (params κ).threshold) :
    Game.succProbability (batchDoubleShareCoordGuessGame params h2t k l₀ I D κ) =
      (Fintype.card (F κ) : ℝ≥0)⁻¹ :=
  eval_bind_uniformProd_guess_eq_inv (sampleDoubleShareBatch (params κ) (h2t κ) (k κ)).eval
    (fun sh => (Shamir.Polynomial.reconstruct (params κ).point (degTShares (sh (l₀ κ))),
      fun l => (I κ).restrict (sh l)))
    (eval_map_coord_and_restrict_batch (params κ) (h2t κ) (l₀ κ) (I κ) hI) (D κ)

/-- Concrete `(Fintype.card (F κ) : ℝ≥0)⁻¹` bound for guessing coordinate `l₀ κ` of
`sampleDoubleShareBatch` over arbitrary `{Resource, Within}`. -/
theorem batchDoubleShareCoordGuess_succWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (k : ℕ → ℕ) (l₀ : ∀ κ, Fin (k κ))
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (Within : ℕ → Resource →
      (∀ κ, (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin (batchDoubleShareCoordGuessGame params h2t k l₀ I) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) := fun κ _ D _ =>
  (succProbability_batchDoubleShareCoordGuessGame_eq_inv
    params h2t k l₀ I D κ (hI κ)).le

/-- End-to-end exact guessing probability `(Fintype.card (F κ) : ℝ≥0)⁻¹` for slot `l₀ κ` of
`vandermondeExtract (dealWithCorrupt ...)` when `(I κ).card ≤ (params κ).threshold`. -/
theorem succProbability_vandermondeExtractCoordGuessGame_eq_inv
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, I κ → DealtDoubleShare (params κ)
      ((Fintype.card_fin (m κ)).symm ▸ h2t κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold))
    (D : ∀ κ, (Fin (m κ - (params κ).threshold) → I κ → DoubleShare (F κ)) → ProbComp (F κ))
    (κ : ℕ) (hI : (I κ).card ≤ (params κ).threshold) :
    Game.succProbability (vandermondeExtractCoordGuessGame params h2t I adv l₀ D κ) =
      (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  have heq :
      vandermondeExtractCoordGuessGame params h2t I adv l₀ D κ =
        batchDoubleShareCoordGuessGame params h2t (fun κ' => m κ' - (params κ').threshold)
          l₀ I D κ := by
    rw [vandermondeExtractCoordGuessGame, batchDoubleShareCoordGuessGame,
      eval_map_vandermondeExtract_dealWithCorrupt (params κ) (h2t κ) (I κ) hI (adv κ)]
  rw [heq]
  exact succProbability_batchDoubleShareCoordGuessGame_eq_inv
    params h2t (fun κ' => m κ' - (params κ').threshold) l₀ I D κ hI

/-- **Concrete `|F κ|⁻¹` guessing security after Vandermonde extraction:** for
`I.card ≤ threshold`, no `Within`-admissible adversary guesses any extracted double-share secret
with probability exceeding `(Fintype.card (F κ) : ℝ≥0)⁻¹`. -/
theorem vandermondeExtractCoordGuess_succWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (adv : ∀ κ, I κ → DealtDoubleShare (params κ)
      ((Fintype.card_fin (m κ)).symm ▸ h2t κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold))
    (Within : ℕ → Resource →
      (∀ κ, (Fin (m κ - (params κ).threshold) → I κ → DoubleShare (F κ)) → ProbComp (F κ)) →
        Prop) :
    Game.SuccWithin (vandermondeExtractCoordGuessGame params h2t I adv l₀) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) := fun κ _ D _ =>
  (succProbability_vandermondeExtractCoordGuessGame_eq_inv
    params h2t I adv l₀ D κ (hI κ)).le

/-- **Tightness after Vandermonde extraction:** any `Within κ₀ r₀`-admissible guesser `D₀`
refutes every `Game.SuccWithin` bound strictly below `(Fintype.card (F κ₀) : ℝ≥0)⁻¹`. -/
theorem not_vandermondeExtractCoordGuess_succWithin_lt {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, I κ → DealtDoubleShare (params κ)
      ((Fintype.card_fin (m κ)).symm ▸ h2t κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold))
    (Within : ℕ → Resource →
      (∀ κ, (Fin (m κ - (params κ).threshold) → I κ → DoubleShare (F κ)) → ProbComp (F κ)) →
        Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : (I κ₀).card ≤ (params κ₀).threshold)
    (D₀ : ∀ κ, (Fin (m κ - (params κ).threshold) → I κ → DoubleShare (F κ)) → ProbComp (F κ))
    (hD : Within κ₀ r₀ D₀) (hε : ε κ₀ r₀ < (Fintype.card (F κ₀) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (vandermondeExtractCoordGuessGame params h2t I adv l₀) Within ε :=
  Game.SuccWithin.not_of_lt κ₀ r₀ D₀ hD (by
    rw [succProbability_vandermondeExtractCoordGuessGame_eq_inv
      params h2t I adv l₀ D₀ κ₀ hI]
    exact hε)

/-! ### 4. DN07 Online Multiplication (`dn07MulProtocol`) concrete security -/

/-- **Concrete `0`-error privacy of `dn07MulProtocol` on degree-`t` shares:** whenever
`2 * (params κ).threshold < m κ` and inputs are degree-`t` Shamir sharings of `(a κ, b κ)`,
the ideal joint execution with `dn07MulSim` and real joint execution in `doubleShareWorld` are
`0`-indistinguishable over arbitrary `{Resource, Within}`. -/
theorem dn07Mul_of_shares_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (r₁ r₂ : ∀ κ, Shamir.Randomness (params κ)) (a b : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (dn07MulFunctionality (params κ)) (I κ)
          (dn07MulSim (params κ) (h2t κ) (I κ)) (fun j =>
            (Shamir.share (params κ) (r₁ κ) (a κ) j,
              Shamir.share (params κ) (r₂ κ) (b κ) j)) >>= D κ))
      (fun D κ =>
        ((dn07MulProtocol (params κ)).realJoint (doubleShareWorld (params κ) (h2t κ)) (I κ)
          fun j => (Shamir.share (params κ) (r₁ κ) (a κ) j,
            Shamir.share (params κ) (r₂ κ) (b κ) j)).bind
          fun res => (D κ res).eval)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  dsimp only
  rw [ProbComp.eval_bind,
    idealJoint_eq_realJoint_dn07MulProtocol_of_shares
      (params κ) (h2t κ) (I κ) (r₁ κ) (r₂ κ) (a κ) (b κ)]
  exact (Game.advantage_self _).le

/-- **Concrete `0`-error privacy of `dn07MulProtocol` at `2 * threshold + 1 = m`:** for arbitrary
inputs `xy` and coalitions `I κ`, the ideal and real joint distributions are `0`-indistinguishable
over arbitrary `{Resource, Within}`. -/
theorem dn07Mul_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (h2t1 : ∀ κ, 2 * (params κ).threshold + 1 = m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (xy : ∀ κ, Fin (m κ) → F κ × F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (dn07MulFunctionality (params κ)) (I κ)
          (dn07MulSim (params κ) (h2t κ) (I κ)) (xy κ) >>= D κ))
      (fun D κ =>
        ((dn07MulProtocol (params κ)).realJoint (doubleShareWorld (params κ) (h2t κ)) (I κ)
          (xy κ)).bind fun res => (D κ res).eval)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  dsimp only
  rw [ProbComp.eval_bind,
    perfectSemiHonestPrivate_dn07Mul (params κ) (h2t κ) (h2t1 κ) (I κ) (xy κ)]
  exact (Game.advantage_self _).le

/-- Ideal output-share distribution for multiplying `a` and `b`: uniformly shared `prod` under
degree-`t` Shamir randomness. -/
@[expose] noncomputable def dn07MulOutputDist {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (prod : F) : PMF (Fin m → F) :=
  (PMF.uniformOfFintype (Shamir.Randomness params)).map fun rOut => Shamir.share params rOut prod

/-- Real joint execution of `dn07MulProtocol` on freshly sampled degree-`t` Shamir sharings of
secret inputs `(a κ, b κ)`. -/
@[expose] noncomputable def dn07MulSharedInputRealGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (a b : ∀ κ, F κ)
    (D : ∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
      (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Shamir.Randomness (params κ))).bind fun r₁ =>
    (PMF.uniformOfFintype (Shamir.Randomness (params κ))).bind fun r₂ =>
      (dn07MulProtocol (params κ)).realJoint (doubleShareWorld (params κ) (h2t κ)) (I κ) fun j =>
        (Shamir.share (params κ) r₁ (a κ) j, Shamir.share (params κ) r₂ (b κ) j)).bind
    fun res => (D κ res).eval

/-- Secret-level simulation game against a simulator `S κ` receiving only the full ideal output
shares `out ← dn07MulOutputDist (params κ) (a κ * b κ)`. -/
@[expose] noncomputable def dn07MulSharedInputOutputSimGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ))) (I : ∀ κ, Finset (Fin (m κ)))
    (S : ∀ κ, (Fin (m κ) → F κ) → ProbComp ((i : I κ) → PartyView (fun _ => F κ × F κ)
      (fun _ => Unit) (dn07MulSchedule (F κ) (m κ)) i))
    (a b : ∀ κ, F κ)
    (D : ∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
      (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((dn07MulOutputDist (params κ) (a κ * b κ)).bind fun out =>
    (ProbComp.eval (S κ out)).map (·, out)).bind fun res => (D κ res).eval

private theorem dn07MulFunctionality_of_shares_eq {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (r₁ r₂ : Shamir.Randomness params) (a b : F) :
    ProbComp.eval (dn07MulFunctionality params fun j =>
        (Shamir.share params r₁ a j, Shamir.share params r₂ b j)) =
      dn07MulOutputDist params (a * b) := by
  have hmul : (fun j : Fin m => Shamir.share params r₁ a j * Shamir.share params r₂ b j) =
      fun j => Shamir.share (doubleParams params ((Fintype.card_fin m).symm ▸ h2t))
        (Shamir.mulTailCoeffs a r₁ b r₂) (a * b) j :=
    funext fun j => (Shamir.eval_sharingPolynomial_mul params r₁ r₂ a b j).symm
  have hrec : Shamir.Polynomial.reconstruct params.point
      (fun j => Shamir.share params r₁ a j * Shamir.share params r₂ b j) = a * b := by
    rw [hmul]
    exact Shamir.Polynomial.reconstruct_share_eq_secret
      (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)) (Shamir.mulTailCoeffs a r₁ b r₂)
      (a * b)
  simp only [dn07MulFunctionality, dn07MulOutputDist, hrec, bind_pure_comp, ProbComp.eval_map,
    ProbComp.eval_uniform]

private theorem realJoint_dn07Mul_sharedInput_eq_ideal {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) (a b : F) :
    ((PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r₁ =>
      (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r₂ =>
        (dn07MulProtocol params).realJoint (doubleShareWorld params h2t) I fun j =>
          (Shamir.share params r₁ a j, Shamir.share params r₂ b j)) =
      (dn07MulOutputDist params (a * b)).bind fun out =>
        (PMF.uniformOfFintype (I → F)).bind fun xI =>
          (PMF.uniformOfFintype (I → F)).bind fun yI =>
            (ProbComp.eval (dn07MulSim params h2t I (fun i => (xI i, yI i))
              (I.restrict out))).map (·, out) := by
  have hstep : ∀ (r₁ r₂ : Shamir.Randomness params),
      ((dn07MulProtocol params).realJoint (doubleShareWorld params h2t) I fun j =>
          (Shamir.share params r₁ a j, Shamir.share params r₂ b j)) =
        (dn07MulOutputDist params (a * b)).bind fun out =>
          (ProbComp.eval (dn07MulSim params h2t I
            (fun i => (Shamir.share params r₁ a i.val, Shamir.share params r₂ b i.val))
            (I.restrict out))).map (·, out) := fun r₁ r₂ => by
    rw [← idealJoint_eq_realJoint_dn07MulProtocol_of_shares params h2t I r₁ r₂ a b,
      eval_idealJoint, dn07MulFunctionality_of_shares_eq params h2t r₁ r₂ a b]
    rfl
  trans (dn07MulOutputDist params (a * b)).bind fun out =>
      (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r₁ =>
        (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r₂ =>
          (ProbComp.eval (dn07MulSim params h2t I
            (fun i => (Shamir.share params r₁ a i.val, Shamir.share params r₂ b i.val))
            (I.restrict out))).map (·, out)
  · simp_rw [hstep]
    pmf_swap
  refine congrArg (PMF.bind (dn07MulOutputDist params (a * b))) (funext fun out => ?_)
  have hx : PMF.map (fun r₁ (i : I) => Shamir.share params r₁ a i.val)
      (PMF.uniformOfFintype (Shamir.Randomness params)) = PMF.uniformOfFintype (I → F) :=
    Shamir.uniformOfFintype_map_restrict_share params I hI a
  have hy : PMF.map (fun r₂ (i : I) => Shamir.share params r₂ b i.val)
      (PMF.uniformOfFintype (Shamir.Randomness params)) = PMF.uniformOfFintype (I → F) :=
    Shamir.uniformOfFintype_map_restrict_share params I hI b
  have hyStep : ∀ xI : I → F,
      ((PMF.uniformOfFintype (I → F)).bind fun yI =>
        (ProbComp.eval (dn07MulSim params h2t I (fun i => (xI i, yI i)) (I.restrict out))).map
          (·, out)) =
        (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r₂ =>
          (ProbComp.eval (dn07MulSim params h2t I
            (fun i => (xI i, Shamir.share params r₂ b i.val)) (I.restrict out))).map
            (·, out) := fun xI => by
    rw [← hy, PMF.bind_map]
    rfl
  symm
  simp_rw [hyStep]
  rw [← hx, PMF.bind_map]
  rfl

/-- Canonical secret-level simulator when `(I κ).card ≤ (params κ).threshold`: samples uniform
coalition input shares `(xI, yI)` and delegates to `dn07MulSim`. -/
@[expose] noncomputable def dn07MulSharedInputSim {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (out : Fin m → F) :
    ProbComp ((i : I) → PartyView (fun _ => F × F) (fun _ => Unit)
      (dn07MulSchedule F m) i) := do
  let xI ← ProbComp.uniform (I → F)
  let yI ← ProbComp.uniform (I → F)
  dn07MulSim params h2t I (fun i => (xI i, yI i)) (I.restrict out)

/-- **Concrete `0`-error simulation below threshold for secret-shared DN07 multiplication:**
when `2 * threshold < m` and `I.card ≤ threshold`, `dn07MulSharedInputSim` achieves `0`-error
indistinguishability over arbitrary `{Resource, Within}`. -/
theorem dn07MulSharedInput_sim_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (a b : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame params h2t I a b)
      (dn07MulSharedInputOutputSimGame params I
        (fun κ => dn07MulSharedInputSim (params κ) (h2t κ) (I κ)) a b)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  have heq : dn07MulSharedInputRealGame params h2t I a b D κ =
      dn07MulSharedInputOutputSimGame params I
        (fun κ => dn07MulSharedInputSim (params κ) (h2t κ) (I κ)) a b D κ := by
    rw [dn07MulSharedInputRealGame, dn07MulSharedInputOutputSimGame,
      realJoint_dn07Mul_sharedInput_eq_ideal (params κ) (h2t κ) (I κ) (hI κ) (a κ) (b κ)]
    refine congrArg (fun (μ : PMF (((i : I κ) → PartyView (fun _ => F κ × F κ)
      (fun _ => Unit) (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ))) =>
      μ.bind fun res => (D κ res).eval) ?_
    refine congrArg (PMF.bind (dn07MulOutputDist (params κ) (a κ * b κ))) (funext fun out => ?_)
    simp_rw [dn07MulSharedInputSim, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind]
  rw [heq]
  exact (Game.advantage_self _).le

/-- **Concrete `0`-error shared-input indistinguishability below threshold:** for
`I.card ≤ threshold`, `2 * threshold < m`, and any input pairs `(a₀, b₀)` and `(a₁, b₁)` with
`a₀ κ * b₀ κ = a₁ κ * b₁ κ`, the real shared-input executions have `0` distinguishing
advantage. -/
theorem dn07MulSharedInput_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (a₀ b₀ a₁ b₁ : ∀ κ, F κ) (hprod : ∀ κ, a₀ κ * b₀ κ = a₁ κ * b₁ κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame params h2t I a₀ b₀)
      (dn07MulSharedInputRealGame params h2t I a₁ b₁)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  have h0 : dn07MulSharedInputRealGame params h2t I a₀ b₀ D κ =
      dn07MulSharedInputRealGame params h2t I a₁ b₁ D κ := by
    simp only [dn07MulSharedInputRealGame,
      realJoint_dn07Mul_sharedInput_eq_ideal (params κ) (h2t κ) (I κ) (hI κ), hprod κ]
  rw [h0]
  exact (Game.advantage_self _).le

/-- Reconstruction-failure game for `dn07MulProtocol` on degree-`t` input shares `(a, b)`:
succeeds (`true`) iff the reconstructed output does not equal `a * b`. -/
@[expose] noncomputable def dn07MulReconFailureGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (r₁ r₂ : ∀ κ, Shamir.Randomness (params κ)) (a b : ∀ κ, F κ) (κ : ℕ) : Game :=
  ((dn07MulProtocol (params κ)).evalWith (doubleShareWorld (params κ) (h2t κ)) fun j =>
    (Shamir.share (params κ) (r₁ κ) (a κ) j, Shamir.share (params κ) (r₂ κ) (b κ) j)).map
    fun res => decide (Shamir.Polynomial.reconstruct (params κ).point res.2 ≠ a κ * b κ)

/-- **Concrete `0`-error reconstruction correctness (`Game.SuccWithin` bound `0` on failure):**
when `2 * (params κ).threshold < m κ`, `dn07MulReconFailureGame` succeeds with probability `0` over
arbitrary `{Resource, Within}`. -/
theorem dn07MulReconFailure_succWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (r₁ r₂ : ∀ κ, Shamir.Randomness (params κ)) (a b : ∀ κ, F κ)
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (fun _ κ => dn07MulReconFailureGame params h2t r₁ r₂ a b κ) Within
      (fun _ _ => 0) := by
  intro κ _ _ _
  have hzero : (dn07MulReconFailureGame params h2t r₁ r₂ a b κ) true = 0 := by
    rw [dn07MulReconFailureGame, PMF.map_apply]
    rw [tsum_eq_zero_iff]
    intro res
    by_cases hmem : res ∈ ((dn07MulProtocol (params κ)).evalWith
        (doubleShareWorld (params κ) (h2t κ)) fun j =>
          (Shamir.share (params κ) (r₁ κ) (a κ) j,
            Shamir.share (params κ) (r₂ κ) (b κ) j)).support
    · have hrec := reconstruct_output_dn07MulProtocol
        (params κ) (h2t κ) (r₁ κ) (r₂ κ) (a κ) (b κ) hmem
      simp [hrec]
    · have hzero : ((dn07MulProtocol (params κ)).evalWith
          (doubleShareWorld (params κ) (h2t κ)) fun j =>
            (Shamir.share (params κ) (r₁ κ) (a κ) j,
              Shamir.share (params κ) (r₂ κ) (b κ) j)) res = 0 :=
        not_not.mp (mt (PMF.mem_support_iff _ res).mpr hmem)
      simp [hzero]
  simp [Game.succProbability, hzero]

/-! ### 5. Sharp concrete threshold-violation separations (`I.card = t + 1` and `2 * t ≥ m`) -/

/-- Reconstructing guesser for `sampleDoubleShare` that interpolates `(v i).degT` across an
authorized coalition `I`. -/
@[expose] noncomputable def doubleShareReconstructGuesser
    {F Party : Type} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) :
    (I → DoubleShare F) → ProbComp F :=
  fun v => pure (Shamir.reconstruct params I fun i => (v i).degT)

private theorem reconstruct_degT_eq_secret_on_support
    {F Party : Type} [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : Shamir.authorized params I)
    {sh : Party → DoubleShare F} (hsh : sh ∈ (sampleDoubleShare params h2t).eval.support) :
    Shamir.reconstruct params I (fun i => (I.restrict sh i).degT) =
      Shamir.Polynomial.reconstruct params.point (degTShares sh) := by
  simp only [sampleDoubleShare, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff] at hsh
  rcases hsh with ⟨dd, _, rfl⟩
  rw [dd.reconstruct_degT_deal]
  exact Shamir.reconstruct_share_eq_secret params dd.randT dd.secret hI

private theorem eval_sampleDoubleShare_bind_eq_one
    {F Party : Type} [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party)
    (f : (Party → DoubleShare F) → PMF Bool)
    (hf : ∀ sh ∈ (sampleDoubleShare params h2t).eval.support, (f sh) true = 1) :
    ((sampleDoubleShare params h2t).eval.bind f) true = 1 := by
  rw [PMF.bind_apply]
  have hconst :
      (∑' sh : Party → DoubleShare F, (sampleDoubleShare params h2t).eval sh * (f sh) true) =
        ∑' sh : Party → DoubleShare F, (sampleDoubleShare params h2t).eval sh := by
    refine tsum_congr fun sh => ?_
    by_cases hmem : sh ∈ (sampleDoubleShare params h2t).eval.support
    · simp [hf sh hmem]
    · simp [not_not.mp (mt (PMF.mem_support_iff _ sh).mpr hmem)]
  rw [hconst, PMF.tsum_coe]

/-- **Exact probability-`1` recovery above threshold for `sampleDoubleShare`:** whenever
`Shamir.authorized (params κ) (I κ)` (`threshold + 1 ≤ card`), `doubleShareReconstructGuesser` wins
`doubleShareGuessGame` with probability `1`. -/
theorem succProbability_doubleShareGuessGame_reconstruct_eq_one
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (κ : ℕ) (hI : Shamir.authorized (params κ) (I κ)) :
    Game.succProbability
      (doubleShareGuessGame params h2t I
        (fun κ' => doubleShareReconstructGuesser (params κ') (I κ')) κ) = 1 := by
  classical
  have heval :
      (doubleShareGuessGame params h2t I
        (fun κ' => doubleShareReconstructGuesser (params κ') (I κ')) κ) true = 1 := by
    refine eval_sampleDoubleShare_bind_eq_one (params κ) (h2t κ) _ fun sh hmem => ?_
    have hrec := reconstruct_degT_eq_secret_on_support (params κ) (h2t κ) hI hmem
    dsimp only [Finset.restrict] at hrec
    simp [doubleShareReconstructGuesser, hrec]
  simp [Game.succProbability, heval]

/-- **Refutation of secret-guessing security above threshold (`sampleDoubleShare`):** over
arbitrary `{Resource, Within, ε}` admitting `doubleShareReconstructGuesser`, no `ε κ₀ r₀ < 1`
bound holds when `Shamir.authorized (params κ₀) (I κ₀)`. -/
theorem not_doubleShareGuess_succWithin_of_authorized {Resource : Type*}
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ))
    (Within : ℕ → Resource → (∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : Shamir.authorized (params κ₀) (I κ₀))
    (hD : Within κ₀ r₀ fun κ => doubleShareReconstructGuesser (params κ) (I κ))
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (doubleShareGuessGame params h2t I) Within ε :=
  Game.SuccWithin.not_of_lt κ₀ r₀ _ hD (by
    rw [succProbability_doubleShareGuessGame_reconstruct_eq_one params h2t I κ₀ hI]
    exact hε)

/-- Joint-distribution test checking whether `(v i).degT` reconstructs `secret`. -/
@[expose] noncomputable def doubleShareJointReconstructTest
    {F Party : Type} [Field F] [Fintype Party] [DecidableEq F]
    (params : Shamir.Params F Party) (I : Finset Party) :
    F × (I → DoubleShare F) → ProbComp Bool :=
  fun (secret, v) => pure (decide (Shamir.reconstruct params I (fun i => (v i).degT) = secret))

/-- **Exact advantage `1 - |F|⁻¹` separation against any view simulator above threshold:** when
`Shamir.authorized (params κ) (I κ)`, `doubleShareJointReconstructTest` distinguishes real
`(secret, view)` from `(uniform, S κ)` for any independent simulator `S` with advantage
`1 - |F κ|⁻¹`. -/
theorem advantage_doubleShareJoint_reconstruct_of_authorized
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (S : ∀ κ, ProbComp (I κ → DoubleShare (F κ)))
    (κ : ℕ) (hI : Shamir.authorized (params κ) (I κ)) :
    Game.advantage
      (doubleShareRealJointGame params h2t I
        (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ)
      (doubleShareIdealJointGame I S
        (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ) =
      1 - (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  classical
  have hreal :
      Game.succProbability (doubleShareRealJointGame params h2t I
        (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ) = 1 := by
    have heval :
        (doubleShareRealJointGame params h2t I
          (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ) true = 1 := by
      refine eval_sampleDoubleShare_bind_eq_one (params κ) (h2t κ) _ fun sh hmem => ?_
      have hrec := reconstruct_degT_eq_secret_on_support (params κ) (h2t κ) hI hmem
      dsimp only [Finset.restrict] at hrec
      simp [doubleShareJointReconstructTest, hrec]
    simp [Game.succProbability, heval]
  have hideal :
      Game.succProbability (doubleShareIdealJointGame I S
        (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ) =
        (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
    have heval :
        (doubleShareIdealJointGame I S
          (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ) true =
          (Fintype.card (F κ) : ℝ≥0∞)⁻¹ := by
      simp only [doubleShareIdealJointGame, ProbComp.eval_uniform, doubleShareJointReconstructTest,
        pmf_norm]
      rw [PMF.bind_comm]
      have hinner : ∀ v : I κ → DoubleShare (F κ),
          ((PMF.uniformOfFintype (F κ)).bind fun s =>
            PMF.pure (decide (Shamir.reconstruct (params κ) (I κ)
              (fun i => (v i).degT) = s))) true = (Fintype.card (F κ) : ℝ≥0∞)⁻¹ := by
        intro v
        rw [PMF.bind_apply]
        let r := Shamir.reconstruct (params κ) (I κ) (fun i => (v i).degT)
        have hsingle : (∑' s : F κ, (PMF.uniformOfFintype (F κ)) s *
            PMF.pure (decide (r = s)) true) = (PMF.uniformOfFintype (F κ)) r := by
          refine (tsum_eq_single r ?_).trans (by simp)
          intro s hs
          have hf : decide (r = s) = false := decide_eq_false (Ne.symm hs)
          simp [hf]
        rw [hsingle, PMF.uniformOfFintype_apply]
      rw [PMF.bind_apply]
      have htsum : (∑' v : I κ → DoubleShare (F κ), (ProbComp.eval (S κ)) v *
          ((PMF.uniformOfFintype (F κ)).bind fun s =>
            PMF.pure (decide (Shamir.reconstruct (params κ) (I κ)
              (fun i => (v i).degT) = s))) true) =
          ∑' v : I κ → DoubleShare (F κ), (ProbComp.eval (S κ)) v *
            (Fintype.card (F κ) : ℝ≥0∞)⁻¹ :=
        tsum_congr fun v => congrArg ((ProbComp.eval (S κ)) v * ·) (hinner v)
      rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [Game.succProbability, heval, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have hle : (Fintype.card (F κ) : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  refine NNReal.coe_injective ?_
  rw [Game.coe_advantage, hreal, hideal,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)), ← NNReal.coe_sub hle]

/-- **Refutation of joint indistinguishability above threshold (`sampleDoubleShare`):** for
arbitrary `{Resource, Within, ε}`, `S`, and `Shamir.authorized (params κ₀) (I κ₀)`, no
`ε κ₀ r₀ < 1 - (Fintype.card (F κ₀) : ℝ≥0)⁻¹` simulation bound holds. -/
theorem not_doubleShareSim_indistinguishableWithin_of_authorized {Resource : Type*}
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (S : ∀ κ, ProbComp (I κ → DoubleShare (F κ)))
    (Within : ℕ → Resource → (∀ κ, F κ × (I κ → DoubleShare (F κ)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : Shamir.authorized (params κ₀) (I κ₀))
    (hD : Within κ₀ r₀ fun κ => doubleShareJointReconstructTest (params κ) (I κ))
    (hε : ε κ₀ r₀ < 1 - (Fintype.card (F κ₀) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (doubleShareRealJointGame params h2t I)
      (doubleShareIdealJointGame I S) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ _ hD (by
    rw [advantage_doubleShareJoint_reconstruct_of_authorized params h2t I S κ₀ hI]
    exact hε)

/-- Distinguisher for `dn07MulSharedInputRealGame` reconstructing the second shared input from
`I`'s views and comparing against `target`. -/
@[expose] noncomputable def dn07MulInput2ReconstructTest
    {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (I : Finset (Fin m)) (target : F) :
    ((i : I) → PartyView (fun _ => F × F) (fun _ => Unit) (dn07MulSchedule F m) i) ×
      (Fin m → F) → ProbComp Bool :=
  fun res => pure (decide (Shamir.reconstruct params I (fun i => (res.1 i).input.2) = target))

private theorem bind_dn07MulInput2ReconstructTest
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (a b target : ∀ κ, F κ) (κ : ℕ) (hI : Shamir.authorized (params κ) (I κ)) :
    dn07MulSharedInputRealGame params h2t I a b
      (fun κ' => dn07MulInput2ReconstructTest (params κ') (I κ') (target κ')) κ =
      PMF.pure (decide (b κ = target κ)) := by
  have hsingle : ∀ r₁ r₂ : Shamir.Randomness (params κ),
      ((dn07MulProtocol (params κ)).realJoint (doubleShareWorld (params κ) (h2t κ)) (I κ)
        fun j => (Shamir.share (params κ) r₁ (a κ) j, Shamir.share (params κ) r₂ (b κ) j)).bind
        (fun res => ProbComp.eval (dn07MulInput2ReconstructTest (params κ) (I κ) (target κ) res)) =
        PMF.pure (decide (b κ = target κ)) := fun r₁ r₂ => by
    rw [Protocol.realJoint, Protocol.evalWith_eq]
    simp only [dn07MulInput2ReconstructTest, PMF.map_bind, Prod.map_apply, Finset.restrict,
      Shamir.reconstruct_share_eq_secret (params κ) r₂ (b κ) hI, PMF.bind_const, pmf_norm]
  simp only [dn07MulSharedInputRealGame, PMF.bind_bind]
  simp_rw [hsingle]
  simp only [PMF.bind_const]

/-- **Exact advantage-`1` input recovery above threshold for `dn07MulSharedInputRealGame`:** when
`Shamir.authorized (params κ) (I κ)` (`threshold + 1 ≤ card`) and `b₀ κ ≠ b₁ κ`,
`dn07MulInput2ReconstructTest` separates real shared-input executions with advantage `1`. -/
theorem advantage_dn07MulSharedInputReal_eq_one
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (a₀ b₀ a₁ b₁ : ∀ κ, F κ) (κ : ℕ) (hI : Shamir.authorized (params κ) (I κ))
    (hne : b₀ κ ≠ b₁ κ) :
    Game.advantage
      (dn07MulSharedInputRealGame params h2t I a₀ b₀
        (fun κ' => dn07MulInput2ReconstructTest (params κ') (I κ') (b₀ κ')) κ)
      (dn07MulSharedInputRealGame params h2t I a₁ b₁
        (fun κ' => dn07MulInput2ReconstructTest (params κ') (I κ') (b₀ κ')) κ) = 1 := by
  rw [bind_dn07MulInput2ReconstructTest params h2t I a₀ b₀ b₀ κ hI,
    bind_dn07MulInput2ReconstructTest params h2t I a₁ b₁ b₀ κ hI]
  simp [Game.advantage, Game.succProbability, hne.symm]

/-- **Refutation of real shared-input indistinguishability above threshold (`dn07MulProtocol`):**
no `ε κ₀ r₀ < 1` bound holds when `Shamir.authorized (params κ₀) (I κ₀)` and `b₀ κ₀ ≠ b₁ κ₀`. -/
theorem not_dn07MulSharedInputReal_indistinguishableWithin_of_authorized {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (a₀ b₀ a₁ b₁ : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : Shamir.authorized (params κ₀) (I κ₀)) (hne : b₀ κ₀ ≠ b₁ κ₀)
    (hD : Within κ₀ r₀ fun κ => dn07MulInput2ReconstructTest (params κ) (I κ) (b₀ κ))
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame params h2t I a₀ b₀)
      (dn07MulSharedInputRealGame params h2t I a₁ b₁) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ _ hD (by
    rw [advantage_dn07MulSharedInputReal_eq_one params h2t I a₀ b₀ a₁ b₁ κ₀ hI hne]
    exact hε)

/-- **Simulator-universal impossibility above threshold for shared-input DN07 multiplication:**
when `Shamir.authorized (params κ₀) (I κ₀)` and `a₀ κ₀ * b₀ κ₀ = a₁ κ₀ * b₁ κ₀` while
`b₀ κ₀ ≠ b₁ κ₀`, no simulator `S` receiving only `out` can achieve `ε`-indistinguishability on
both `(a₀, b₀)` and `(a₁, b₁)` at any `ε κ₀ r₀ < 1 / 2`. -/
theorem not_dn07MulSharedInput_indistinguishableWithin_of_authorized {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (S : ∀ κ, (Fin (m κ) → F κ) → ProbComp ((i : I κ) → PartyView (fun _ => F κ × F κ)
      (fun _ => Unit) (dn07MulSchedule (F κ) (m κ)) i))
    (a₀ b₀ a₁ b₁ : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : Shamir.authorized (params κ₀) (I κ₀))
    (hprod : a₀ κ₀ * b₀ κ₀ = a₁ κ₀ * b₁ κ₀) (hne : b₀ κ₀ ≠ b₁ κ₀)
    (hD : Within κ₀ r₀ fun κ => dn07MulInput2ReconstructTest (params κ) (I κ) (b₀ κ))
    (hε : ε κ₀ r₀ < 1 / 2) :
    ¬ (Game.IndistinguishableWithin
        (dn07MulSharedInputOutputSimGame params I S a₀ b₀)
        (dn07MulSharedInputRealGame params h2t I a₀ b₀) Within ε ∧
      Game.IndistinguishableWithin
        (dn07MulSharedInputOutputSimGame params I S a₁ b₁)
        (dn07MulSharedInputRealGame params h2t I a₁ b₁) Within ε) := by
  refine Game.IndistinguishableWithin.not_of_agreeing_ideal_lt κ₀ r₀ _ hD ?_ ?_
  · simp [dn07MulSharedInputOutputSimGame, hprod]
  · rw [advantage_dn07MulSharedInputReal_eq_one params h2t I a₀ b₀ a₁ b₁ κ₀ hI hne]
    have h2 := add_lt_add hε hε
    norm_num at h2
    exact h2

/-- Minimal `(m = 2, t = 1)` Shamir parameter instance violating `2 * t < m`, over any field
`F` of characteristic different from `2` (`h2 : (2 : F) ≠ 0`). -/
@[expose] def paramsTwoOne (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : Shamir.Params F (Fin 2) where
  threshold := 1
  threshold_lt_card := by decide
  point i := if i.val = 0 then (1 : F) else 2
  point_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hij
      exact absurd (by linear_combination -hij : (1 : F) = 0) one_ne_zero
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hij
      exact absurd (by linear_combination hij : (1 : F) = 0) one_ne_zero
    · rfl
  point_nonzero := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact h2

/-- Trivial valid `(0, 0)` double-sharing oracle world for `m = 2`. -/
@[expose] def zeroDoubleShareWorld (F : Type) [Field F] :
    MultiOracleWorld (doubleShareSpec F 2) :=
  fun _ _ => pure fun _ => ⟨0, 0⟩

/-- Reconstruction-failure game at the `2 * t = m = 2` boundary (`a = 1, b = 1`). -/
@[expose] noncomputable def dn07MulTwoOneFailureGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (h2 : ∀ κ, (2 : F κ) ≠ 0) (κ : ℕ) : Game :=
  let p := paramsTwoOne (F κ) (h2 κ)
  ((dn07MulProtocol p).evalWith (zeroDoubleShareWorld (F κ)) fun j =>
    (Shamir.share p (fun _ => 1) 1 j, Shamir.share p (fun _ => 1) 1 j)).map
    fun res => decide (Shamir.Polynomial.reconstruct p.point res.2 ≠ (1 : F κ) * 1)

/-- **Exact probability-`1` multiplication error at `2 * t ≥ m` (`m = 2, t = 1`):** even with
valid `(0, 0)` double-shares, `dn07MulProtocol` reconstructs `-1 ≠ 1 * 1` when `(2 : F κ) ≠ 0`. -/
theorem succProbability_dn07MulTwoOneFailureGame_eq_one
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (h2 : ∀ κ, (2 : F κ) ≠ 0) (κ : ℕ) :
    Game.succProbability (dn07MulTwoOneFailureGame h2 κ) = 1 := by
  let p := paramsTwoOne (F κ) (h2 κ)
  let xy : Fin 2 → F κ × F κ := fun j =>
    (Shamir.share p (fun _ => 1) 1 j, Shamir.share p (fun _ => 1) 1 j)
  have htail : ∀ (c x : F κ),
      Polynomial.eval x (Shamir.Polynomial.tailPolynomial 1 (fun _ : Fin 1 => c)) = c := by
    intro c x
    have hdeg : (Shamir.Polynomial.tailPolynomial 1 (fun _ : Fin 1 => c)).degree ≤ 0 := by
      have hlt := Shamir.Polynomial.tailPolynomial_degree_lt 1 (fun _ : Fin 1 => c)
      cases hd : (Shamir.Polynomial.tailPolynomial 1 (fun _ : Fin 1 => c)).degree with
      | bot => exact bot_le
      | coe d =>
        rw [hd] at hlt
        exact WithBot.coe_le_coe.mpr (Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt) |>.le)
    rw [Polynomial.eq_C_of_degree_le_zero hdeg, Polynomial.eval_C,
      Shamir.Polynomial.tailPolynomial_coeff 1 _ ⟨0, by decide⟩]
  have hmsgs : (fun j : Fin 2 => dn07MulStep (xy j) (0 : F κ)) =
      fun j => Shamir.share p (fun _ => 5) (-1) j := by
    ext j
    fin_cases j
    · simp only [xy, dn07MulStep, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
        htail, p, paramsTwoOne, ↓reduceIte]
      ring
    · simp only [xy, dn07MulStep, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
        htail, p, paramsTwoOne, Nat.one_ne_zero, ↓reduceIte]
      ring
  have hrecMsgs : Shamir.Polynomial.reconstruct p.point
      (fun j : Fin 2 => dn07MulStep (xy j) (0 : F κ)) = (-1 : F κ) := by
    rw [hmsgs]
    exact Shamir.Polynomial.reconstruct_share_eq_secret p (fun _ => 5) (-1)
  have hout : (fun i : Fin 2 => dn07MulFinish p
      (fun j : Fin 2 => dn07MulStep (xy j) (0 : F κ)) (0 : F κ)) =
      fun i => Shamir.share p 0 (-1) i := by
    ext i
    simp [dn07MulFinish, hrecMsgs, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
  have hrec : Shamir.Polynomial.reconstruct p.point (fun i : Fin 2 => dn07MulFinish p
      (fun j : Fin 2 => dn07MulStep (xy j) (0 : F κ)) (0 : F κ)) = (-1 : F κ) := by
    rw [hout]
    exact Shamir.Polynomial.reconstruct_share_eq_secret p 0 (-1)
  have hne : (-1 : F κ) ≠ 1 * 1 := fun h => h2 κ (by linear_combination -h)
  have heval : dn07MulTwoOneFailureGame h2 κ = PMF.pure true := by
    rw [dn07MulTwoOneFailureGame]
    dsimp only
    rw [evalWith_dn07MulProtocol]
    simp only [zeroDoubleShareWorld, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
      Function.comp_def]
    change PMF.pure (decide (Shamir.Polynomial.reconstruct p.point (fun i : Fin 2 =>
      dn07MulFinish p (fun j : Fin 2 => dn07MulStep (xy j) (0 : F κ)) (0 : F κ)) ≠ 1 * 1)) =
      PMF.pure true
    exact congrArg PMF.pure (decide_eq_true (hrec.symm ▸ hne))
  rw [heval]
  simp [Game.succProbability]

/-- **Refutation of reconstruction correctness at `2 * t ≥ m` (`m = 2, t = 1`):** for arbitrary
`{Resource, Within, ε}` inhabited at `(κ₀, r₀)`, no `ε κ₀ r₀ < 1` failure bound holds on
`dn07MulTwoOneFailureGame`. -/
theorem not_dn07MulTwoOneFailure_succWithin_lt {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (h2 : ∀ κ, (2 : F κ) ≠ 0) (Within : ℕ → Resource → Unit → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource) (hw : Within κ₀ r₀ ())
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.SuccWithin (fun _ κ => dn07MulTwoOneFailureGame h2 κ) Within ε :=
  Game.SuccWithin.not_of_lt κ₀ r₀ () hw (by
    rw [succProbability_dn07MulTwoOneFailureGame_eq_one h2 κ₀]
    exact hε)

end Cslib.Crypto.Protocols.MPC.DamgardNielsen
