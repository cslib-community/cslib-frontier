/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.LWE.Regev.Concrete
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Concrete
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Concrete

/-!
# Concrete `(t, q, ε)` LWE, dual-Regev, and ML-KEM checks

Validates the concrete reductions in:

* `CslibFrontier.Crypto.Computational.LWE.Regev.Concrete`
* `CslibFrontier.Crypto.Computational.LWE.DualRegev.Concrete`
* `CslibFrontier.Crypto.Computational.SIS.MLKEM.Concrete`

Includes conditional concrete instantiations for Regev, dual-Regev, and all three FIPS 203
parameter sets (`mlkem512`, `mlkem768`, `mlkem1024`), `q = 0` and `m = 0` boundary checks,
unconditional `m = 0` insecure positive-advantage break witness (`advantage = 1`), explicit
schedule witnesses via `AdversaryWithinTime.of_isPPT` / `LoRAdversaryWithinTime.of_isPPT`, and
non-vacuous finite-premise evaluations with `ε = 1`.

**Instantiated vs assumed premises**: The conditional instantiation theorems accept explicit
concrete `(t, ε)` decision-LWE / decision-Module-LWE / PRF assumptions `(hLWE, hPRF, hkey, hct)`
as parameters (no unproved hardness axioms). The boundary, break, runtime-witness, and `ε = 1`
non-vacuity theorems establish all hypotheses unconditionally.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.ConcreteLweMlkem

open Cslib Cslib.Crypto Cslib.Probability BitString Turing.MultiTapeTM
open scoped BigOperators NNReal

/-! ### Regev concrete instantiations & boundaries -/

/-- Conditional concrete `(t, ε)` Regev IND-CPA instantiation for arbitrary polynomial parameter
families `(n, m, w)`. -/
theorem regev_indCPAWithin_concrete {n m w η : ℕ → ℕ} {ε_lwe : ℕ → ℕ → ℝ≥0}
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
        (fun (adversary : Encryption.Adversary) κ =>
          ProbComp.eval (Encryption.game
            (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
            (fun k => Regev.encryptSerialized (n k) (m k) (w k)) adversary false κ))
        (fun (adversary : Encryption.Adversary) κ =>
          ProbComp.eval (Encryption.game
            (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
            (fun k => Regev.encryptSerialized (n k) (m k) (w k)) adversary true κ))
        (Encryption.AdversaryWithinTime encBool (fun k => m k * (n k + 1) * w k)
          (fun k => (n k + 1) * w k))
        (fun κ r =>
          2 * ε_lwe κ (C * (κ + m κ * (n κ + 1) * w κ + (n κ + 1) * w κ + r.1 + r.2 + 1) ^ D) +
            Regev.hidingError (n κ) (m κ) (w κ)) :=
  Regev.indCPAWithin_of_decisionLWEWithin hn hm hw hLWE

/-- Boundary check (`q = 0`): zero-query adaptive Regev LoR-CPA eliminates the `q * hidingError`
statistical term completely. Assumes concrete decision-LWE `hLWE`. -/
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
  obtain ⟨C, D, h⟩ := Regev.lorIndCPAWithin_of_decisionLWEWithin (Q := fun _ => 0) hn hm hw hLWE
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

/-! ### Dual-Regev concrete instantiations & boundaries -/

/-- Conditional concrete `(t, ε)` dual-Regev IND-CPA instantiation for arbitrary polynomial
parameter families `(n, m, w)`. -/
theorem dualRegev_indCPAWithin_concrete {n m w η : ℕ → ℕ} {ε_lwe : ℕ → ℕ → ℝ≥0}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hLWE : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.realEnsemble n (fun k => m k + 1) w
          (fun k => LWE.noiseLaw (w k) (η k)) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => (m k + 1) * (n k + 1) * w k)) ε_lwe) :
    ∃ C D : ℕ,
      Game.IndistinguishableWithin
        (fun (adversary : Encryption.Adversary) κ =>
          ProbComp.eval (Encryption.game
            (fun k => DualRegev.keyGenSerialized (n k) (m k) (w k))
            (fun k => DualRegev.encryptSerialized (n k) (m k) (w k) (η k)) adversary false κ))
        (fun (adversary : Encryption.Adversary) κ =>
          ProbComp.eval (Encryption.game
            (fun k => DualRegev.keyGenSerialized (n k) (m k) (w k))
            (fun k => DualRegev.encryptSerialized (n k) (m k) (w k) (η k)) adversary true κ))
        (Encryption.AdversaryWithinTime encBool (fun k => (m k + 1) * n k * w k)
          (fun k => (m k + 1) * w k))
        (fun κ r =>
          2 * ε_lwe κ (C * (κ + (m κ + 1) * (n κ + 1) * w κ + r.1 + r.2 + 1) ^ D) +
            DualRegev.hidingError (n κ) (m κ) (w κ)) :=
  DualRegev.indCPAWithin_of_decisionLWEWithin hn hm hw hLWE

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

/-! ### FIPS 203 ML-KEM concrete instantiations (`mlkem512`, `mlkem768`, `mlkem1024`) -/

private theorem computableInPolyTime_const_params (p : MLKEM.Params) :
    ComputableInPolyTime (fun _ : ℕ => p) encUnary MLKEM.encParams :=
  ComputableInPolyTime.const (encIn := encUnary) (encOut := MLKEM.encParams) p

/-- Conditional concrete `(t, ε)` ideal-coin `mlkem512` (`k = 2, n = 256, q = 3329`) IND-CPA
instantiation from concrete `2 × 2` and `3 × 2` decision Module-LWE (`hkey`, `hct`). -/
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
  have h := @MLKEM.indCPAWithin_kpkeIdealCoins_of_decisionModuleLWEWithin
    (fun _ => MLKEM.mlkem512) (fun _ => ⟨by decide⟩) ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem512) hkey hct
  simpa [MLKEM.mlkem512, show (2 : ℝ≥0) * 2 * 256 = 1024 by norm_num] using h

/-- Conditional concrete `(t, ε)` ideal-coin `mlkem768` (`k = 3, n = 256, q = 3329`) IND-CPA
instantiation from concrete `3 × 3` and `4 × 3` decision Module-LWE (`hkey`, `hct`). -/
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
  have h := @MLKEM.indCPAWithin_kpkeIdealCoins_of_decisionModuleLWEWithin
    (fun _ => MLKEM.mlkem768) (fun _ => ⟨by decide⟩) ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem768) hkey hct
  simpa [MLKEM.mlkem768, show (3 : ℝ≥0) * 3 * 256 = 2304 by norm_num] using h

/-- Conditional concrete `(t, ε)` ideal-coin `mlkem1024` (`k = 4, n = 256, q = 3329`) IND-CPA
instantiation from concrete `4 × 4` and `5 × 4` decision Module-LWE (`hkey`, `hct`). -/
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
  have h := @MLKEM.indCPAWithin_kpkeIdealCoins_of_decisionModuleLWEWithin
    (fun _ => MLKEM.mlkem1024) (fun _ => ⟨by decide⟩) ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem1024) hkey hct
  simpa [MLKEM.mlkem1024, show (4 : ℝ≥0) * 4 * 256 = 4096 by norm_num] using h

/-- Conditional joint concrete `(t, q, ε)` PRF-expanded `mlkem512` instantiation (`2 * k = 4`
key-generation PRF queries and `2 * k + 1 = 5` encryption PRF queries). Assumes concrete PRF and
Module-LWE security (`hPRF`, `hkey`, `hct`). -/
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
  have h := @MLKEM.indCPAWithin_kpkePRF_of_concrete
    (fun _ => MLKEM.mlkem512) (fun _ => ⟨by decide⟩) F ε_prf ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem512) hF hPRF hkey hct
  simpa [MLKEM.mlkem512, show (2 : ℝ≥0) * 2 * 256 = 1024 by norm_num] using h

/-- Conditional joint concrete `(t, q, ε)` PRF-expanded `mlkem768` instantiation (`2 * k = 6`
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
  have h := @MLKEM.indCPAWithin_kpkePRF_of_concrete
    (fun _ => MLKEM.mlkem768) (fun _ => ⟨by decide⟩) F ε_prf ε_key ε_ct
    (computableInPolyTime_const_params MLKEM.mlkem768) hF hPRF hkey hct
  simpa [MLKEM.mlkem768, show (3 : ℝ≥0) * 3 * 256 = 2304 by norm_num] using h

/-! ### Adversary schedule witnesses & non-vacuous concrete transfers -/

/-- Constant two-stage boolean adversary used to witness concrete schedule inhabitation. -/
def dummyBoolAdv : Encryption.Adversary where
  choose := fun _ _ => pure ((false, true), [])
  guess := fun _ _ _ => pure false

theorem dummyBoolAdv_isPPT : Encryption.AdversaryOf.IsPPT encBool dummyBoolAdv := by
  refine ⟨?_, ?_⟩
  · exact (ComputableInPolyTime.const (encIn := encBits)
      (encOut := Encryption.encChoiceOut encBool) ((false, true), [])).isPPT
  · exact (ComputableInPolyTime.const (encIn := Encryption.encGuessInput)
      (encOut := encBool) false).isPPTOn

/-- Constant adaptive LoR adversary used to witness `LoRAdversaryWithinTime.of_isPPT`. -/
def dummyLoRAdv : Encryption.LoRAdversary where
  start := fun _ _ => pure []
  query := fun _ _ _ => pure ((false, true), [])
  guess := fun _ _ _ => pure false

theorem dummyLoRAdv_isPPT : Encryption.LoRAdversaryOf.IsPPT encBool dummyLoRAdv := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (ComputableInPolyTime.const (encIn := encBits) (encOut := encBits) []).isPPT
  · exact (ComputableInPolyTime.const (encIn := Encryption.encLoRStageInput)
      (encOut := Encryption.encChoiceOut encBool) ((false, true), [])).isPPTOn
  · exact (ComputableInPolyTime.const (encIn := Encryption.encLoRStageInput)
      (encOut := encBool) false).isPPTOn
  · refine ⟨0, PolynomiallyBounded.const 0, fun _ _ _ _ h => ?_⟩
    simp only [dummyLoRAdv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    simp [Encryption.ChoiceOut.state]
  · refine ⟨(encProd encBool encBool (false, true)).length, 0, fun _ _ _ _ h => ?_⟩
    simp only [dummyLoRAdv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    simp [Encryption.ChoiceOut.msgs]

/-- Unconditional runtime-schedule witness: `AdversaryWithinTime.of_isPPT` produces concrete
`(r₁, r₂)` budgets that feed directly into `Regev.withinTimeUpTo_lweDistinguisher`. -/
theorem regev_adversaryWithinTime_of_isPPT_witness {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ C D : ℕ, ∃ r₁ r₂ : ℕ → ℕ,
      ∀ κ, Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k) κ
        (C * (κ + m κ * (n κ + 1) * w κ + (n κ + 1) * w κ + r₁ κ + r₂ κ + 1) ^ D)
        (Regev.lweDistinguisher n m w dummyBoolAdv) := by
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
  obtain ⟨r₁, r₂, _, _, hadv⟩ := Encryption.AdversaryWithinTime.of_isPPT hpk hct dummyBoolAdv_isPPT
  obtain ⟨C, D, hdist⟩ := Regev.withinTimeUpTo_lweDistinguisher hn hm hw
  exact ⟨C, D, r₁, r₂, fun κ => hdist κ (r₁ κ, r₂ κ) dummyBoolAdv (hadv κ)⟩

/-- Unconditional runtime-schedule witness for adaptive LoR adversaries via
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
        (Regev.lorLweDistinguisher n m w (fun _ => Q κ) dummyLoRAdv) := by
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
    Encryption.LoRAdversaryWithinTime.of_isPPT hpk hct hQ_pb dummyLoRAdv_isPPT
  obtain ⟨C, D, hdist⟩ := Regev.withinTimeUpTo_lorLweDistinguisher hn hm hw
  exact ⟨C, D, rS, rQ, rG, stGrow, fun κ => hdist (Q κ) κ
    ⟨rS κ, rQ κ, rG κ, stGrow κ⟩ dummyLoRAdv (hadv κ)⟩

/-- Unconditional non-vacuity check: instantiates `mlkem512_idealCoins_indCPAWithin` on an
explicitly inhabited trivial error surface `ε _ _ := 1` (discharged via `Game.advantage_le_one`)
and applies the resulting concrete bound to a constant-time word adversary. -/
theorem mlkem512_unconditional_trivialSurface_eval (κ : ℕ) :
    ∃ r : ℕ × ℕ,
      let adv : Encryption.WordAdversary :=
        { choose := fun _ _ => pure (([], []), []), guess := fun _ _ _ => pure false }
      Encryption.AdversaryWithinTime encBits (fun _ => MLKEM.kpkePkLen MLKEM.mlkem512)
        (fun _ => MLKEM.ctLength MLKEM.mlkem512) κ r adv ∧
      Game.advantage
        (ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem512)).IsMessagePair
          (MLKEM.kpke (fun _ => MLKEM.mlkem512)).keyGen
          (MLKEM.kpke (fun _ => MLKEM.mlkem512)).encrypt adv false κ))
        (ProbComp.eval (Encryption.gameOn (MLKEM.kpke (fun _ => MLKEM.mlkem512)).IsMessagePair
          (MLKEM.kpke (fun _ => MLKEM.mlkem512)).keyGen
          (MLKEM.kpke (fun _ => MLKEM.mlkem512)).encrypt adv true κ)) ≤
        (1024 : ℝ≥0) / 2 ^ κ + (2 * 1 + 2 * 1) + (1024 : ℝ≥0) / 2 ^ κ := by
  let adv : Encryption.WordAdversary :=
    { choose := fun _ _ => pure (([], []), []), guess := fun _ _ _ => pure false }
  have hadvPPT : Encryption.AdversaryOf.IsPPT encBits adv :=
    ⟨(ComputableInPolyTime.const (encIn := encBits)
      (encOut := Encryption.encChoiceOut encBits) (([], []), [])).isPPT,
     (ComputableInPolyTime.const (encIn := Encryption.encGuessInput)
      (encOut := encBool) false).isPPTOn⟩
  obtain ⟨r₁, r₂, _, _, hadv⟩ := Encryption.AdversaryWithinTime.of_isPPT
    (PolyBounded.const (MLKEM.kpkePkLen MLKEM.mlkem512))
    (PolyBounded.const (MLKEM.ctLength MLKEM.mlkem512)) hadvPPT
  obtain ⟨C_key, D_key, C_ct, D_ct, hCPA⟩ :=
    mlkem512_idealCoins_indCPAWithin (ε_key := fun _ _ => 1) (ε_ct := fun _ _ => 1)
      (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ _ _ _ => Game.advantage_le_one _ _)
  refine ⟨(r₁ κ, r₂ κ), hadv κ, ?_⟩
  simpa using hCPA κ (r₁ κ, r₂ κ) adv (hadv κ)

end CslibFrontierTests.Crypto.ConcreteLweMlkem
