/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.LWE.Regev.Concrete
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Concrete
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

set_option linter.privateModule false

/-!
# Tests for finite step- and query-budget LWE, dual-Regev, and ML-KEM transfers

Exercises:

* `CslibFrontier.Crypto.Computational.LWE.Regev.Concrete`
* `CslibFrontier.Crypto.Computational.LWE.DualRegev.Concrete`
* `CslibFrontier.Crypto.Computational.SIS.MLKEM.Concrete`

Includes boundary (`q = 0`, `m = 0`) checks, an unconditional `m = 0` positive-advantage break
witness (`advantage = 1`), input-reading adversary runtime and schedule certificates via
`AdversaryWithinTime.of_isPPT` and `LoRAdversaryWithinTime.of_isPPT`,
`MLKEM.length_encodeSample_le`, FIPS 203 (`mlkem512`, `mlkem768`, `mlkem1024`) transfer
instantiations, and non-vacuous `< 1` arithmetic sanity checks on the error formulas.
-/

namespace CslibFrontierTests.Crypto.ConcreteLweMlkem

open Cslib Cslib.Crypto Cslib.Probability BitString Turing.MultiTapeTM
open scoped BigOperators NNReal

/-! ### Regev step-only transfer checks & boundaries -/

/-- Boundary check (`q = 0`): zero-query adaptive Regev LoR-CPA eliminates the `q * hidingError`
statistical term completely. Assumes `WithinTimeUpTo` decision-LWE `hLWE`. -/
theorem regev_lorIndCPAWithin_zeroQueries {n m w η : ℕ → ℕ} {ε_lwe : ℕ → ℕ → ℝ≥0}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hLWE : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame
          (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.uniformEnsemble n m w κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k)) ε_lwe) :
    ∃ C D : ℕ,
      Game.IndistinguishableWithin
        (fun (adversary : Encryption.LoRAdversary) κ =>
          ProbComp.eval (Regev.lorGameSerialized n m w η (fun _ => 0) adversary false κ))
        (fun (adversary : Encryption.LoRAdversary) κ =>
          ProbComp.eval (Regev.lorGameSerialized n m w η (fun _ => 0) adversary true κ))
        (fun κ (r : Encryption.LoRResource) adversary =>
          Encryption.LoRAdversaryWithinTime encBool (fun k => m k * (n k + 1) * w k)
            (fun k => (n k + 1) * w k) 0 κ r adversary)
        (fun κ r =>
          2 * ε_lwe κ
            (C * (κ + m κ * (n κ + 1) * w κ + r.start + r.query + r.guess + 1) ^ D)) := by
  obtain ⟨C, D, h⟩ := Regev.lorIndCPAWithin_of_withinTimeUpTo_step (Q := fun _ => 0) hn hm hw hLWE
  refine ⟨C, D, fun κ r adv hadv => ?_⟩
  simpa using h κ r adv hadv

/-- Boundary & positive-slack numerical comparison for `Regev.hidingError`: at `m = 0` (`n = 0,
w = 1`), `hidingError 0 0 1 = √2 > 1` (vacuous bound), whereas at `(n, m, w) = (1, 4, 1)` the
statistical error is `1 / 2`. -/
theorem regev_hidingError_mZero_and_slack :
    1 < Regev.hidingError 0 0 1 ∧ Regev.hidingError 1 4 1 = 1 / 2 := by
  constructor
  · rw [← NNReal.coe_lt_coe]
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [Regev.hidingError] using hsqrt
  · have hsq : ((2 : ℝ≥0) ^ ((1 + 1) * 1) / 2 ^ 4) = (1 / 2 : ℝ≥0) ^ 2 := by norm_num
    rw [Regev.hidingError, hsq, NNReal.sqrt_sq]

/-- Unconditional concrete break adversary for Regev at `m = 0, n = 0, w = 1`: reads the first bit
of the ciphertext. -/
def regevMZeroBreaker : Encryption.Adversary where
  choose := fun _ _ => pure ((false, true), [])
  guess := fun _ _ ct => pure (ct.headD false)

theorem regevMZeroBreaker_isPPT : Encryption.AdversaryOf.IsPPT encBool regevMZeroBreaker := by
  refine ⟨?_, ?_⟩
  · exact (ComputableInPolyTime.const (encIn := encBits)
      (encOut := Encryption.encChoiceOut encBool) ((false, true), [])).isPPT
  · have hhead : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.headD false)
        Encryption.encGuessInput encBool := by fun_prop
    exact hhead.isPPTOn

/-- Unconditional positive-advantage witness: when `m = 0`, `n = 0`, `w = 1`, serialized Regev
encryption is deterministic (`[b]`) so `regevMZeroBreaker` achieves advantage `1`. -/
theorem regev_insecure_mZero_advantage_one (κ : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.game
        (fun _ => LWE.keyGenSerialized 0 0 1 0)
        (fun _ => Regev.encryptSerialized 0 0 1) regevMZeroBreaker false κ))
      (ProbComp.eval (Encryption.game
        (fun _ => LWE.keyGenSerialized 0 0 1 0)
        (fun _ => Regev.encryptSerialized 0 0 1) regevMZeroBreaker true κ)) = 1 := by
  have henc (b : Bool) (pk : List Bool) :
      Regev.encryptSerialized 0 0 1 pk b = pure [b] := by
    cases b <;> simp [Regev.encryptSerialized, Regev.encryptWithCoinsSerialized,
      Regev.encryptEntry, lowBits]
  have hgame (b : Bool) :
      ProbComp.eval (Encryption.game
        (fun _ => LWE.keyGenSerialized 0 0 1 0)
        (fun _ => Regev.encryptSerialized 0 0 1) regevMZeroBreaker b κ) = PMF.pure b := by
    simp only [Encryption.eval_game, regevMZeroBreaker, Encryption.ChoiceOut.msg₀,
      Encryption.ChoiceOut.msg₁, ProbComp.eval_pure]
    cases b <;> simp [henc]
  rw [hgame false, hgame true]
  simp [Game.advantage, Game.succProbability]

/-- Non-vacuous `< 1` arithmetic check on Regev's step-transfer bound at `(n, m, w) = (1, 4, 1)`:
if `hLWE` holds with hypothetical constant error `1 / 8`, the output advantage bound equals
`2 * (1 / 8) + 1 / 2 = 3 / 4 < 1`. -/
theorem regev_nonvacuous_bound_lt_one (η : ℕ → ℕ)
    (hLWE : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.realEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 1)
          (fun k => LWE.noiseLaw 1 (η k)) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.uniformEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 1) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => 8)) (fun _ _ => (1 / 8 : ℝ≥0))) :
    Game.IndistinguishableWithin
      (fun (adversary : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game
          (fun k => LWE.keyGenSerialized 1 4 1 (η k))
          (fun _ => Regev.encryptSerialized 1 4 1) adversary false κ))
      (fun (adversary : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game
          (fun k => LWE.keyGenSerialized 1 4 1 (η k))
          (fun _ => Regev.encryptSerialized 1 4 1) adversary true κ))
      (Encryption.AdversaryWithinTime encBool (fun _ => 8) (fun _ => 2))
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  obtain ⟨_, _, h⟩ := Regev.indCPAWithin_of_withinTimeUpTo_step
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 4)
    (ComputableInPolyTime.const 1) hLWE
  intro κ r adv hadv
  have hb := h κ r adv hadv
  have hh : Regev.hidingError 1 4 1 = 1 / 2 := regev_hidingError_mZero_and_slack.2
  have hnum : 2 * (1 / 8 : ℝ≥0) + Regev.hidingError 1 4 1 = 3 / 4 := by
    rw [hh]
    norm_num
  change Game.advantage _ _ ≤ ↑(3 / 4 : ℝ≥0)
  rw [← hnum]
  exact hb

/-! ### Dual-Regev step-only transfer checks & boundaries -/

/-- Boundary & positive-slack numerical comparison for `DualRegev.hidingError`: at `m = 0` (`n = 1,
w = 1`), `hidingError 1 0 1 = √2 > 1` (vacuous regime), whereas at `(n, m, w) = (1, 4, 2)` it is
`1 / 2`. -/
theorem dualRegev_hidingError_mZero_and_slack :
    1 < DualRegev.hidingError 1 0 1 ∧ DualRegev.hidingError 1 4 2 = 1 / 2 := by
  constructor
  · rw [← NNReal.coe_lt_coe]
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [DualRegev.hidingError] using hsqrt
  · have hsq : ((2 : ℝ≥0) ^ (2 * 1) / 2 ^ 4) = (1 / 2 : ℝ≥0) ^ 2 := by norm_num
    rw [DualRegev.hidingError, hsq, NNReal.sqrt_sq]

/-- Non-vacuous `< 1` arithmetic check on dual-Regev's step-transfer bound at `(n, m, w) =
(1, 4, 2)`: if `hLWE` holds with hypothetical constant error `1 / 8`, the output advantage bound
equals `2 * (1 / 8) + 1 / 2 = 3 / 4 < 1`. -/
theorem dualRegev_nonvacuous_bound_lt_one (η : ℕ → ℕ)
    (hLWE : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.realEnsemble (fun _ => 1) (fun _ => 5) (fun _ => 2)
          (fun k => LWE.noiseLaw 2 (η k)) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.uniformEnsemble (fun _ => 1) (fun _ => 5) (fun _ => 2) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => 20)) (fun _ _ => (1 / 8 : ℝ≥0))) :
    Game.IndistinguishableWithin
      (fun (adversary : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game
          (fun _ => DualRegev.keyGenSerialized 1 4 2)
          (fun k => DualRegev.encryptSerialized 1 4 2 (η k)) adversary false κ))
      (fun (adversary : Encryption.Adversary) κ =>
        ProbComp.eval (Encryption.game
          (fun _ => DualRegev.keyGenSerialized 1 4 2)
          (fun k => DualRegev.encryptSerialized 1 4 2 (η k)) adversary true κ))
      (Encryption.AdversaryWithinTime encBool (fun _ => 10) (fun _ => 10))
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  obtain ⟨_, _, h⟩ := DualRegev.indCPAWithin_of_withinTimeUpTo_step
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 4)
    (ComputableInPolyTime.const 2) hLWE
  intro κ r adv hadv
  have hb := h κ r adv hadv
  have hh : DualRegev.hidingError 1 4 2 = 1 / 2 := dualRegev_hidingError_mZero_and_slack.2
  have hnum : 2 * (1 / 8 : ℝ≥0) + DualRegev.hidingError 1 4 2 = 3 / 4 := by
    rw [hh]
    norm_num
  change Game.advantage _ _ ≤ ↑(3 / 4 : ℝ≥0)
  rw [← hnum]
  exact hb

/-! ### FIPS 203 ML-KEM step-transfer instantiations & length bound -/

theorem mlkem512_length_encodeSample_le
    (A : Matrix (Fin 2) (Fin 2) (Fin 256 → ZMod 3329))
    (b : Fin 2 → Fin 256 → ZMod 3329) :
    (ModuleLWE.encodeSample (A, b)).length ≤ MLKEM.mlweSampleLen 2 2 256 3329 :=
  MLKEM.length_encodeSample_le A b

private theorem computableInPolyTime_const_params (p : MLKEM.Params) :
    ComputableInPolyTime (fun _ : ℕ => p) encUnary MLKEM.encParams :=
  ComputableInPolyTime.const (encIn := encUnary) (encOut := MLKEM.encParams) p

/-- Conditional step-only ideal-coin `mlkem512` (`k = 2, n = 256, q = 3329`) transfer from
`WithinTimeUpTo` `2 × 2` and `3 × 2` decision Module-LWE premises (`hkey`, `hct`). -/
theorem mlkem512_idealCoins_indCPAWithin {ε_key ε_ct : ℕ → ℕ → ℝ≥0}
    (hkey : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 2) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 2) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 2 2 256 3329)) ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 3) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 3) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 3 2 256 3329)) ε_ct) :
    ∃ C_key D_key C_ct D_ct : ℕ,
      Game.IndistinguishableWithin
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem512)).IsMessagePair
            (MLKEM.kpke (fun _ => MLKEM.mlkem512)).keyGen
            (MLKEM.kpke (fun _ => MLKEM.mlkem512)).encrypt A false κ))
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem512)).IsMessagePair
            (MLKEM.kpke (fun _ => MLKEM.mlkem512)).keyGen
            (MLKEM.kpke (fun _ => MLKEM.mlkem512)).encrypt A true κ))
        (Encryption.AdversaryWithinTime encBits (fun _ => MLKEM.kpkePkLen MLKEM.mlkem512)
          (fun _ => MLKEM.ctLength MLKEM.mlkem512))
        (fun κ r =>
          let t_key := C_key * (κ + MLKEM.mlweSampleLen 2 2 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem512 + r.1 + r.2 + 1) ^ D_key
          let t_ct := C_ct * (κ + MLKEM.mlweSampleLen 3 2 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem512 + r.1 + r.2 + 1) ^ D_ct
          (1024 : ℝ≥0) / 2 ^ κ + (2 * ε_key κ t_key + 2 * ε_ct κ t_ct) + (1024 : ℝ≥0) / 2 ^ κ) := by
  have h := @MLKEM.indCPAWithin_kpkeIdealCoins_of_withinTimeUpTo_step
    (fun _ => MLKEM.mlkem512) (fun _ => ⟨by decide⟩) ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem512) hkey hct
  simpa [MLKEM.mlkem512, show (2 : ℝ≥0) * 2 * 256 = 1024 by norm_num] using h

/-- Conditional step-only ideal-coin `mlkem768` (`k = 3, n = 256, q = 3329`) transfer from
`WithinTimeUpTo` `3 × 3` and `4 × 3` decision Module-LWE premises (`hkey`, `hct`). -/
theorem mlkem768_idealCoins_indCPAWithin {ε_key ε_ct : ℕ → ℕ → ℝ≥0}
    (hkey : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 3) (fun _ => 3)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 3) (fun _ => 3)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 3 3 256 3329)) ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 4) (fun _ => 3)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2)
          (fun _ => MLKEM.cbdLaw 4 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 4) (fun _ => 3)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 4 3 256 3329)) ε_ct) :
    ∃ C_key D_key C_ct D_ct : ℕ,
      Game.IndistinguishableWithin
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem768)).IsMessagePair
            (MLKEM.kpke (fun _ => MLKEM.mlkem768)).keyGen
            (MLKEM.kpke (fun _ => MLKEM.mlkem768)).encrypt A false κ))
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem768)).IsMessagePair
            (MLKEM.kpke (fun _ => MLKEM.mlkem768)).keyGen
            (MLKEM.kpke (fun _ => MLKEM.mlkem768)).encrypt A true κ))
        (Encryption.AdversaryWithinTime encBits (fun _ => MLKEM.kpkePkLen MLKEM.mlkem768)
          (fun _ => MLKEM.ctLength MLKEM.mlkem768))
        (fun κ r =>
          let t_key := C_key * (κ + MLKEM.mlweSampleLen 3 3 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem768 + r.1 + r.2 + 1) ^ D_key
          let t_ct := C_ct * (κ + MLKEM.mlweSampleLen 4 3 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem768 + r.1 + r.2 + 1) ^ D_ct
          (2304 : ℝ≥0) / 2 ^ κ + (2 * ε_key κ t_key + 2 * ε_ct κ t_ct) + (2304 : ℝ≥0) / 2 ^ κ) := by
  have h := @MLKEM.indCPAWithin_kpkeIdealCoins_of_withinTimeUpTo_step
    (fun _ => MLKEM.mlkem768) (fun _ => ⟨by decide⟩) ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem768) hkey hct
  simpa [MLKEM.mlkem768, show (3 : ℝ≥0) * 3 * 256 = 2304 by norm_num] using h

/-- Conditional step-only ideal-coin `mlkem1024` (`k = 4, n = 256, q = 3329`) transfer from
`WithinTimeUpTo` `4 × 4` and `5 × 4` decision Module-LWE premises (`hkey`, `hct`). -/
theorem mlkem1024_idealCoins_indCPAWithin {ε_key ε_ct : ℕ → ℕ → ℝ≥0}
    (hkey : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 4) (fun _ => 4)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 4 256 3329 2)
          (fun _ => MLKEM.cbdLaw 4 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 4) (fun _ => 4)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 4 4 256 3329)) ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 5) (fun _ => 4)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 4 256 3329 2)
          (fun _ => MLKEM.cbdLaw 5 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 5) (fun _ => 4)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 5 4 256 3329)) ε_ct) :
    ∃ C_key D_key C_ct D_ct : ℕ,
      Game.IndistinguishableWithin
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem1024)).IsMessagePair
            (MLKEM.kpke (fun _ => MLKEM.mlkem1024)).keyGen
            (MLKEM.kpke (fun _ => MLKEM.mlkem1024)).encrypt A false κ))
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem1024)).IsMessagePair
            (MLKEM.kpke (fun _ => MLKEM.mlkem1024)).keyGen
            (MLKEM.kpke (fun _ => MLKEM.mlkem1024)).encrypt A true κ))
        (Encryption.AdversaryWithinTime encBits (fun _ => MLKEM.kpkePkLen MLKEM.mlkem1024)
          (fun _ => MLKEM.ctLength MLKEM.mlkem1024))
        (fun κ r =>
          let t_key := C_key * (κ + MLKEM.mlweSampleLen 4 4 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem1024 + r.1 + r.2 + 1) ^ D_key
          let t_ct := C_ct * (κ + MLKEM.mlweSampleLen 5 4 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem1024 + r.1 + r.2 + 1) ^ D_ct
          (4096 : ℝ≥0) / 2 ^ κ + (2 * ε_key κ t_key + 2 * ε_ct κ t_ct) + (4096 : ℝ≥0) / 2 ^ κ) := by
  have h := @MLKEM.indCPAWithin_kpkeIdealCoins_of_withinTimeUpTo_step
    (fun _ => MLKEM.mlkem1024) (fun _ => ⟨by decide⟩) ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem1024) hkey hct
  simpa [MLKEM.mlkem1024, show (4 : ℝ≥0) * 4 * 256 = 4096 by norm_num] using h

/-- Conditional joint step- and query-budget PRF-expanded `mlkem512` transfer (`2 * k = 4`
key-generation PRF queries and `2 * k + 1 = 5` encryption PRF queries). -/
theorem mlkem512_prf_indCPAWithin {F : List Bool → List Bool → List Bool}
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0} {ε_key ε_ct : ℕ → ℕ → ℝ≥0}
    (hF : ComputableInPolyTime (fun pair : List Bool × List Bool => F pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hPRF : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prfRealGame (fun _ => MLKEM.nonceLen MLKEM.mlkem512) F D κ))
      (fun D κ => ProbComp.eval (prfIdealGame
        (fun _ => MLKEM.nonceLen MLKEM.mlkem512) (fun _ => MLKEM.prfLen MLKEM.mlkem512) D κ))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hkey : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 2) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 2) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 2 2 256 3329)) ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 3) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 3) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 3 2 256 3329)) ε_ct) :
    ∃ C_kprf D_kprf C_eprf D_eprf C_key D_key C_ct D_ct : ℕ,
      Game.IndistinguishableWithin
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpkePRF (fun _ => MLKEM.mlkem512) F).IsMessagePair
            (MLKEM.kpkePRF (fun _ => MLKEM.mlkem512) F).keyGen
            (MLKEM.kpkePRF (fun _ => MLKEM.mlkem512) F).encrypt A false κ))
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpkePRF (fun _ => MLKEM.mlkem512) F).IsMessagePair
            (MLKEM.kpkePRF (fun _ => MLKEM.mlkem512) F).keyGen
            (MLKEM.kpkePRF (fun _ => MLKEM.mlkem512) F).encrypt A true κ))
        (Encryption.AdversaryWithinTime encBits (fun _ => MLKEM.kpkePkLen MLKEM.mlkem512)
          (fun _ => MLKEM.ctLength MLKEM.mlkem512))
        (fun κ r =>
          let B := κ + MLKEM.kpkePkLen MLKEM.mlkem512 + MLKEM.ctLength MLKEM.mlkem512 +
            r.1 + r.2 + 1
          let t_key := C_key * (κ + MLKEM.mlweSampleLen 2 2 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem512 + r.1 + r.2 + 1) ^ D_key
          let t_ct := C_ct * (κ + MLKEM.mlweSampleLen 3 2 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem512 + r.1 + r.2 + 1) ^ D_ct
          2 * ε_prf κ (C_kprf * B ^ D_kprf, 4) + 2 * ε_prf κ (C_eprf * B ^ D_eprf, 5) +
            ((1024 : ℝ≥0) / 2 ^ κ + (2 * ε_key κ t_key + 2 * ε_ct κ t_ct) +
              (1024 : ℝ≥0) / 2 ^ κ)) := by
  have h := @MLKEM.indCPAWithin_kpkePRF_of_withinTimeUpTo_step
    (fun _ => MLKEM.mlkem512) (fun _ => ⟨by decide⟩) F ε_prf ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem512) hF hPRF hkey hct
  simpa [MLKEM.mlkem512, show (2 : ℝ≥0) * 2 * 256 = 1024 by norm_num] using h

/-- Conditional joint step- and query-budget PRF-expanded `mlkem768` transfer (`2 * k = 6`
key-generation PRF queries and `2 * k + 1 = 7` encryption PRF queries). -/
theorem mlkem768_prf_indCPAWithin {F : List Bool → List Bool → List Bool}
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0} {ε_key ε_ct : ℕ → ℕ → ℝ≥0}
    (hF : ComputableInPolyTime (fun pair : List Bool × List Bool => F pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hPRF : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prfRealGame (fun _ => MLKEM.nonceLen MLKEM.mlkem768) F D κ))
      (fun D κ => ProbComp.eval (prfIdealGame
        (fun _ => MLKEM.nonceLen MLKEM.mlkem768) (fun _ => MLKEM.prfLen MLKEM.mlkem768) D κ))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hkey : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 3) (fun _ => 3)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 3) (fun _ => 3)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 3 3 256 3329)) ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 4) (fun _ => 3)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2)
          (fun _ => MLKEM.cbdLaw 4 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 4) (fun _ => 3)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 4 3 256 3329)) ε_ct) :
    ∃ C_kprf D_kprf C_eprf D_eprf C_key D_key C_ct D_ct : ℕ,
      Game.IndistinguishableWithin
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpkePRF (fun _ => MLKEM.mlkem768) F).IsMessagePair
            (MLKEM.kpkePRF (fun _ => MLKEM.mlkem768) F).keyGen
            (MLKEM.kpkePRF (fun _ => MLKEM.mlkem768) F).encrypt A false κ))
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (MLKEM.kpkePRF (fun _ => MLKEM.mlkem768) F).IsMessagePair
            (MLKEM.kpkePRF (fun _ => MLKEM.mlkem768) F).keyGen
            (MLKEM.kpkePRF (fun _ => MLKEM.mlkem768) F).encrypt A true κ))
        (Encryption.AdversaryWithinTime encBits (fun _ => MLKEM.kpkePkLen MLKEM.mlkem768)
          (fun _ => MLKEM.ctLength MLKEM.mlkem768))
        (fun κ r =>
          let B := κ + MLKEM.kpkePkLen MLKEM.mlkem768 + MLKEM.ctLength MLKEM.mlkem768 +
            r.1 + r.2 + 1
          let t_key := C_key * (κ + MLKEM.mlweSampleLen 3 3 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem768 + r.1 + r.2 + 1) ^ D_key
          let t_ct := C_ct * (κ + MLKEM.mlweSampleLen 4 3 256 3329 +
            MLKEM.kpkePkLen MLKEM.mlkem768 + r.1 + r.2 + 1) ^ D_ct
          2 * ε_prf κ (C_kprf * B ^ D_kprf, 6) + 2 * ε_prf κ (C_eprf * B ^ D_eprf, 7) +
            ((2304 : ℝ≥0) / 2 ^ κ + (2 * ε_key κ t_key + 2 * ε_ct κ t_ct) +
              (2304 : ℝ≥0) / 2 ^ κ)) := by
  have h := @MLKEM.indCPAWithin_kpkePRF_of_withinTimeUpTo_step
    (fun _ => MLKEM.mlkem768) (fun _ => ⟨by decide⟩) F ε_prf ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem768) hF hPRF hkey hct
  simpa [MLKEM.mlkem768, show (3 : ℝ≥0) * 3 * 256 = 2304 by norm_num] using h

/-! ### Input-reading adversary schedule witnesses & non-vacuous ML-KEM check -/

/-- Input-reading two-stage boolean adversary: passes `pk.take 1` into `choose` state and
compares the saved state bit against `ct.headD false` in `guess`. -/
def headBoolAdv : Encryption.Adversary where
  choose := fun _ pk => pure ((false, true), pk.take 1)
  guess := fun _ st ct => pure (st.headD false != ct.headD false)

theorem headBoolAdv_isPPT : Encryption.AdversaryOf.IsPPT encBool headBoolAdv := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime
        (fun pk : List Bool => ((false, true), pk.take 1))
        encBits (Encryption.encChoiceOut encBool) := by fun_prop
    exact hch.isPPT
  · have hg : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.1.headD false != p.2.2.headD false)
        Encryption.encGuessInput encBool := by fun_prop
    exact hg.isPPTOn

/-- Input-reading word adversary for ML-KEM: stores `pk.take 1` in `state` and XORs it with
`ct.headD false`. -/
def headWordAdv : Encryption.WordAdversary where
  choose := fun _ pk => pure (([], []), pk.take 1)
  guess := fun _ st ct => pure (st.headD false != ct.headD false)

theorem headWordAdv_isPPT : Encryption.AdversaryOf.IsPPT encBits headWordAdv := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime
        (fun pk : List Bool => (([], []), pk.take 1))
        encBits (Encryption.encChoiceOut encBits) := by fun_prop
    exact hch.isPPT
  · have hg : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.1.headD false != p.2.2.headD false)
        Encryption.encGuessInput encBool := by fun_prop
    exact hg.isPPTOn

/-- Input-reading adaptive LoR adversary: saves `pk.take 1` in `start`, updates its bit state in
`query` from `st.headD false != (tr.getD 0 []).headD false`, and compares
`st.headD false != (tr.getD 0 []).headD false` in `guess`. -/
def headLoRAdv : Encryption.LoRAdversary where
  start := fun _ pk => pure (pk.take 1)
  query := fun _ st tr =>
    pure ((false, true), if st.headD false != (tr.getD 0 []).headD false then [true] else [false])
  guess := fun _ st tr => pure (st.headD false != (tr.getD 0 []).headD false)

theorem headLoRAdv_isPPT : Encryption.LoRAdversaryOf.IsPPT encBool headLoRAdv := by
  have htr0 : ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool) => p.2.2.getD 0 [])
      Encryption.encLoRStageInput encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) []
  have hbit : ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool) =>
        p.2.1.headD false != (p.2.2.getD 0 []).headD false)
      Encryption.encLoRStageInput encBool :=
    ComputableInPolyTime.bne (by fun_prop)
      ((by fun_prop :
          ComputableInPolyTime (fun l : List Bool => l.headD false) encBits encBool).comp
        htr0)
  have hst : ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool) =>
        if p.2.1.headD false != (p.2.2.getD 0 []).headD false then [true] else [false])
      Encryption.encLoRStageInput encBits := by fun_prop
  refine ⟨?_, ?_, hbit.isPPTOn, ?_, ?_⟩
  · exact (by fun_prop : ComputableInPolyTime (fun pk : List Bool => pk.take 1)
      encBits encBits).isPPT
  · exact ((ComputableInPolyTime.const (false, true)).prod hst).isPPTOn
  · refine ⟨fun _ => 1, PolynomiallyBounded.const 1, fun _ st _ _ h => ?_⟩
    simp only [headLoRAdv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    simp only [Encryption.ChoiceOut.state]
    split_ifs <;> simp
  · refine ⟨(encProd encBool encBool (false, true)).length, 0, fun _ _ _ _ h => ?_⟩
    simp only [headLoRAdv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    simp [Encryption.ChoiceOut.msgs]

/-- Unconditional schedule witness for `regevMZeroBreaker`: `AdversaryWithinTime.of_isPPT`
produces concrete `(r₁, r₂)` budgets admitted by `Regev.withinTimeUpTo_lweDistinguisher`. -/
theorem regevMZeroBreaker_withinTime {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ C D : ℕ, ∃ r₁ r₂ : ℕ → ℕ,
      ∀ κ, Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k) κ
        (C * (κ + m κ * (n κ + 1) * w κ + (n κ + 1) * w κ + r₁ κ + r₂ κ + 1) ^ D)
        (Regev.lweDistinguisher n m w regevMZeroBreaker) := by
  have hpk : PolyBounded id (fun k => m k * (n k + 1) * w k) := by
    have hcomp : ComputableInPolyTime (fun k => m k * (n k + 1) * w k) encUnary encUnary := by
      fun_prop
    exact (show PolyBounded (fun x => x) (fun k => m k * (n k + 1) * w k) from by
      simpa [encUnary_apply] using hcomp.polyBounded)
  have hct : PolyBounded id (fun k => (n k + 1) * w k) := by
    have hcomp : ComputableInPolyTime (fun k => (n k + 1) * w k) encUnary encUnary := by
      fun_prop
    exact (show PolyBounded (fun x => x) (fun k => (n k + 1) * w k) from by
      simpa [encUnary_apply] using hcomp.polyBounded)
  obtain ⟨r₁, r₂, _, _, hadv⟩ :=
    Encryption.AdversaryWithinTime.of_isPPT hpk hct regevMZeroBreaker_isPPT
  obtain ⟨C, D, hdist⟩ := Regev.withinTimeUpTo_lweDistinguisher hn hm hw
  exact ⟨C, D, r₁, r₂, fun κ => hdist κ (r₁ κ, r₂ κ) regevMZeroBreaker (hadv κ)⟩

/-- Unconditional runtime-schedule witness for input-reading `headBoolAdv` via
`AdversaryWithinTime.of_isPPT` and `Regev.withinTimeUpTo_lweDistinguisher`. -/
theorem regev_adversaryWithinTime_of_isPPT_witness {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ C D : ℕ, ∃ r₁ r₂ : ℕ → ℕ,
      ∀ κ, Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k) κ
        (C * (κ + m κ * (n κ + 1) * w κ + (n κ + 1) * w κ + r₁ κ + r₂ κ + 1) ^ D)
        (Regev.lweDistinguisher n m w headBoolAdv) := by
  have hpk : PolyBounded id (fun k => m k * (n k + 1) * w k) := by
    have hcomp : ComputableInPolyTime (fun k => m k * (n k + 1) * w k) encUnary encUnary := by
      fun_prop
    exact (show PolyBounded (fun x => x) (fun k => m k * (n k + 1) * w k) from by
      simpa [encUnary_apply] using hcomp.polyBounded)
  have hct : PolyBounded id (fun k => (n k + 1) * w k) := by
    have hcomp : ComputableInPolyTime (fun k => (n k + 1) * w k) encUnary encUnary := by
      fun_prop
    exact (show PolyBounded (fun x => x) (fun k => (n k + 1) * w k) from by
      simpa [encUnary_apply] using hcomp.polyBounded)
  obtain ⟨r₁, r₂, _, _, hadv⟩ := Encryption.AdversaryWithinTime.of_isPPT hpk hct headBoolAdv_isPPT
  obtain ⟨C, D, hdist⟩ := Regev.withinTimeUpTo_lweDistinguisher hn hm hw
  exact ⟨C, D, r₁, r₂, fun κ => hdist κ (r₁ κ, r₂ κ) headBoolAdv (hadv κ)⟩

/-- Unconditional runtime-schedule witness for adaptive input-reading `headLoRAdv` via
`LoRAdversaryWithinTime.of_isPPT` and `Regev.withinTimeUpTo_lorLweDistinguisher`. -/
theorem regev_lorAdversaryWithinTime_of_isPPT_witness {n m w Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hQ : PolynomiallyBounded Q) :
    ∃ C D : ℕ, ∃ rS rQ rG stGrow : ℕ → ℕ,
      ∀ κ, Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k) κ
        (C * (κ + m κ * (n κ + 1) * w κ + rS κ + rQ κ + rG κ +
          Q κ * (stGrow κ + (n κ + 1) * w κ + 1) + 1) ^ D)
        (Regev.lorLweDistinguisher n m w (fun _ => Q κ) headLoRAdv) := by
  have hpk : PolyBounded id (fun k => m k * (n k + 1) * w k) := by
    have hcomp : ComputableInPolyTime (fun k => m k * (n k + 1) * w k) encUnary encUnary := by
      fun_prop
    exact (show PolyBounded (fun x => x) (fun k => m k * (n k + 1) * w k) from by
      simpa [encUnary_apply] using hcomp.polyBounded)
  have hct : PolyBounded id (fun k => (n k + 1) * w k) := by
    have hcomp : ComputableInPolyTime (fun k => (n k + 1) * w k) encUnary encUnary := by
      fun_prop
    exact (show PolyBounded (fun x => x) (fun k => (n k + 1) * w k) from by
      simpa [encUnary_apply] using hcomp.polyBounded)
  obtain ⟨cQ, dQ, hcQ⟩ := polynomiallyBounded_iff_le.mp hQ
  have hQ_pb : PolyBounded id Q :=
    ((PolyBounded.const cQ).mul ((PolyBounded.self.add (PolyBounded.const 1)).pow dQ)).mono hcQ
  obtain ⟨rS, rQ, rG, stGrow, _, _, _, _, hadv⟩ :=
    Encryption.LoRAdversaryWithinTime.of_isPPT hpk hct hQ_pb headLoRAdv_isPPT
  obtain ⟨C, D, hdist⟩ := Regev.withinTimeUpTo_lorLweDistinguisher hn hm hw
  exact ⟨C, D, rS, rQ, rG, stGrow, fun κ => hdist (Q κ) κ
    ⟨rS κ, rQ κ, rG κ, stGrow κ⟩ headLoRAdv (hadv κ)⟩

/-- Input-reading word adversary schedule & non-vacuous `< 1` numerical check at `mlkem512`:
certifies `AdversaryWithinTime` for `headWordAdv`, and verifies that at `κ = 13` with
hypothetical `ε_key = ε_ct := 1 / 16`, `mlkem512_idealCoins_indCPAWithin` yields bound
`1 / 2 < 1`. -/
theorem mlkem512_headWordAdv_nonvacuous_lt_one
    (hkey : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 2) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 2) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 2 2 256 3329))
      (fun _ _ => (1 / 16 : ℝ≥0)))
    (hct : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun _ => 3) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329)
          (fun _ => MLKEM.cbdLaw 2 256 3329 3)
          (fun _ => MLKEM.cbdLaw 3 256 3329 2) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 3) (fun _ => 2)
          (fun _ => 256) (fun _ => 3329) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun _ => MLKEM.mlweSampleLen 3 2 256 3329))
      (fun _ _ => (1 / 16 : ℝ≥0))) :
    ∃ r : ℕ × ℕ,
      Encryption.AdversaryWithinTime encBits (fun _ => MLKEM.kpkePkLen MLKEM.mlkem512)
        (fun _ => MLKEM.ctLength MLKEM.mlkem512) 13 r headWordAdv ∧
      Game.advantage
        (ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem512)).IsMessagePair
          (MLKEM.kpke (fun _ => MLKEM.mlkem512)).keyGen
          (MLKEM.kpke (fun _ => MLKEM.mlkem512)).encrypt headWordAdv false 13))
        (ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem512)).IsMessagePair
          (MLKEM.kpke (fun _ => MLKEM.mlkem512)).keyGen
          (MLKEM.kpke (fun _ => MLKEM.mlkem512)).encrypt headWordAdv true 13)) ≤
        (1 / 2 : ℝ≥0) := by
  obtain ⟨r₁, r₂, _, _, hadv⟩ := Encryption.AdversaryWithinTime.of_isPPT
    (PolyBounded.const (MLKEM.kpkePkLen MLKEM.mlkem512))
    (PolyBounded.const (MLKEM.ctLength MLKEM.mlkem512)) headWordAdv_isPPT
  obtain ⟨_, _, _, _, hCPA⟩ := mlkem512_idealCoins_indCPAWithin hkey hct
  refine ⟨(r₁ 13, r₂ 13), hadv 13, ?_⟩
  have hb := hCPA 13 (r₁ 13, r₂ 13) headWordAdv (hadv 13)
  have hnum : (1024 : ℝ≥0) / 2 ^ 13 + (2 * (1 / 16 : ℝ≥0) + 2 * (1 / 16 : ℝ≥0)) +
      (1024 : ℝ≥0) / 2 ^ 13 = (1 / 2 : ℝ≥0) := by norm_num
  change Game.advantage _ _ ≤ ↑(1 / 2 : ℝ≥0)
  rw [← hnum]
  exact hb

end CslibFrontierTests.Crypto.ConcreteLweMlkem
