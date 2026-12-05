/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Crypto.Computational.Encryption.CCA.AssociatedData.Concrete
public import CslibFrontier.Crypto.Computational.ShoupComposition.Concrete
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Tests for concrete Shoup composition and concrete 1CCA-AD

Finite-parameter and concrete-security tests for:
1. `CslibFrontier.Crypto.Computational.ShoupComposition.Concrete`:
   concrete `Game.SuccWithin` transfers (`shoupCompose_succWithin_of_reduction_le`,
   `shoupCompose_succWithin_isPPT`, `targetCollisionResistantOn_shoupCompose_of_succWithin`),
   `shoupOverflowFinder` overflow break (`succProbability = 1`, PPT certificate, concrete
   `Game.SuccWithin` & asymptotic `TargetCollisionResistantOn` refutations), and exact `1 / 4`
   weak-key collision break via `shoupPrefixWeakStep` + `shoupPrefixFlipFinder`.
2. `CslibFrontier.Crypto.Computational.Encryption.CCA.AssociatedData.Concrete`:
   `ADCCA2WithinQueries` / `ADCCA2WithinPPTQueries` monotonicity & admissibility restriction,
   zero-loss `CCA2 → AD-CCA2` transfers (`toADUnit` at `0` queries and framed `1`-query
   `toADFramed` on an explicit `1`-query distinguisher), `AD-CCA2 → AD-CPA` (`ADCPAAdversaryOf`),
   and the certified `1`-query PPT `adIgnoreAdversary` break attaining exact advantage `1` on a
   correct scheme lifted without associated-data binding.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteShoupAead

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Shoup composition concrete transfers and sharpness attacks -/

/-- Trivially valid step function returning `2` bits of chaining prefix. -/
@[expose] def projStep (_n : ℕ) (_k w : List Bool) : List Bool :=
  BitString.listRow 2 0 w

theorem length_projStep (n : ℕ) (k w : List Bool) (_hk : k.length = 2)
    (_hw : w.length = 2 + 2) : (projStep n k w).length = 2 := by
  simp [projStep]

/-- At `outLen = 1, s = 1, t = 1, L = 3` (`1 + 1 * 1 = 2 < 3`), `shoupOverflowFinder` is PPT and
breaks `shoupComposeEval` with exact success probability `1` for every base step `h`. -/
theorem shoupOverflow_exact_one (h : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    (shoupOverflowFinder (fun _ => 3) (fun _ => 2)).IsPPT ∧
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 1) (fun _ => 1))
            (shoupComposeEval (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) h)
            (fun _ x => x.length == 3)
            (shoupOverflowFinder (fun _ => 3) (fun _ => 2)) n)) = 1 := by
  refine ⟨?_, ?_⟩
  · exact isPPT_shoupOverflowFinder (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 2)
  · exact succProbability_targetCollisionGame_shoupCompose_overflow_eq_one
      (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) h (by omega)

/-- Concrete `Game.SuccWithin` and asymptotic `TargetCollisionResistantOn` overflow refutations. -/
theorem not_shoupOverflow_projStep :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 1) (fun _ => 1))
            (shoupComposeEval (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) projStep)
            (fun _ x => x.length == 3) A m))
        (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => 1 / 2) ∧
      ¬ TargetCollisionResistantOn
        (shoupComposeKeyLen (fun _ => 2) (fun _ => 1) (fun _ => 1))
        (shoupComposeEval (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) projStep)
        (fun _ x => x.length == 3) := by
  refine ⟨?_, ?_⟩
  · exact not_shoupCompose_succWithin_overflow
      (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) projStep
      (n := 0) (r := ()) (by omega)
      (isPPT_shoupOverflowFinder (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 2))
      (by norm_num)
  · exact not_targetCollisionResistantOn_shoupCompose_overflow projStep
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 3) (fun _ => by omega)

/-- Concrete weak-key sharpness check: `d = 2 ≤ baseKeyLen = 2`, `outLen = 2 ≤ L = 4`, `t = 1`
yields exact collision probability `1 / 4` via `shoupPrefixWeakStep` and `shoupPrefixFlipFinder`. -/
theorem shoupPrefixWeakStep_exact_quarter (n : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        shoupPrefixWeakStep (fun _ => 2) (fun _ => 2) p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits ∧
    (shoupPrefixFlipFinder (fun _ => 4)).IsPPT ∧
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 1))
          (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 1)
            (shoupPrefixWeakStep (fun _ => 2) (fun _ => 2)))
          (fun _ x => x.length == 4) (shoupPrefixFlipFinder (fun _ => 4)) n)) =
      (1 : ℝ≥0) / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact computableInPolyTime_shoupPrefixWeakStep
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 2)
  · exact isPPT_shoupPrefixFlipFinder (ComputableInPolyTime.const 4)
  · rw [succProbability_targetCollisionGame_shoupCompose_prefixWeakStep_eq
      (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 4) (fun _ => 2)
      (by omega) (by omega) (by omega) (by omega)]
    norm_num

/-- Weak-key `Game.SuccWithin` refutation below `1 / 4` over strict PPT adversaries. -/
theorem not_shoupPrefixWeakStep_succWithin :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 1))
          (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 1)
            (shoupPrefixWeakStep (fun _ => 2) (fun _ => 2)))
          (fun _ x => x.length == 4) A m))
      (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => 1 / 5) :=
  not_shoupCompose_succWithin_prefixWeakStep
    (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 4) (fun _ => 2)
    (n := 0) (r := ()) (by omega) (by omega) (by omega) (by omega)
    (isPPT_shoupPrefixFlipFinder (ComputableInPolyTime.const 4)) (by norm_num)

/-- Unconditional finite-bound instantiation of `shoupCompose_succWithin_of_reduction_le` and
`shoupCompose_succWithin_isPPT` with trivial base bound `ε = 1`. -/
theorem shoupCompose_succWithin_unit_bound :
    Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 1))
          (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 1) projStep)
          (fun _ x => x.length == 4) A m))
      (fun _ (_ : Unit) A => A.IsPPT)
      (fun _n _ => (dyadicSize 1 : ℝ≥0) * 1) := by
  refine shoupCompose_succWithin_isPPT
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1) ?_
    (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) length_projStep ?_
  · have hp := ComputableInPolyTime.id' (encIn := encKeyedInput encBits)
    simpa [projStep] using
      ComputableInPolyTime.bitsRowWithInput (.const 2) (.const 0) hp.snd'.snd'
  · intro _ _ _ _
    exact Game.succProbability_le_one _

/-- Conditional asymptotic bridge check via `targetCollisionResistantOn_shoupCompose_of_succWithin`
for an arbitrary length-preserving compression function `h`. -/
theorem shoupCompose_tcr_of_concrete
    {h : ℕ → List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0}
    (hcpt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hlen : ∀ n k w, k.length = 2 → w.length = 2 + 2 → (h n k w).length = 2)
    (hBase : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun _ => 2) h (fun _ x => x.length == 4) A n))
      (fun _ (_ : Unit) A => A.IsPPT) (fun n _ => ε n))
    (hneg : Negligible ε) :
    TargetCollisionResistantOn (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 1))
      (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 1) h)
      (fun _ x => x.length == 4) :=
  targetCollisionResistantOn_shoupCompose_of_succWithin
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1) hcpt
    (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) hlen hBase hneg

/-! ### 2. Concrete 1CCA-AD transfers, zero-query collapses, and AD-ignoring attack -/

/-- Constant-ciphertext key generation. -/
def constKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])

/-- Constant-ciphertext associated-data encryption. -/
def constEncryptAD (_ : ℕ) (_ : List Bool) (_ : Bool) (_ : Bool) : ProbComp (List Bool) := pure []

/-- Rejecting associated-data decryption. -/
def constDecryptAD (_ : ℕ) (_ _ _ : List Bool) : Option Bool := none

/-- Constant-ciphertext encryption without associated data. -/
def constEncrypt (_ : ℕ) (_ : List Bool) (_ : Bool) : ProbComp (List Bool) := pure []

/-- Rejecting decryption without associated data. -/
def constDecrypt (_ : ℕ) (_ _ : List Bool) : Option Bool := none

/-- `constEncryptAD` satisfies unrestricted `(ADCCA2WithinPPTQueries, 0)` security unconditionally.
-/
theorem cca2AD_const_zero :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (cca2ADGame (encFinEnum Bool) encBool constKeyGen constEncryptAD constDecryptAD A false n))
      (fun A n => ProbComp.eval
        (cca2ADGame (encFinEnum Bool) encBool constKeyGen constEncryptAD constDecryptAD A true n))
      (ADCCA2WithinPPTQueries encBool (encFinEnum Bool)) (fun _ _ => 0) := by
  intro _ _ _ _
  simp [cca2ADGame, cca2ADGameOn, constEncryptAD]

/-- Combining `cca2ADGameOn_indistinguishableWithin_of_unrestricted`, `toADFramed`, and `AD-CPA`
transfers cleanly on `constEncryptAD`/`constDecryptAD`. -/
theorem cca2_and_cpaAD_from_constAD :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (cca2GameOn (fun _ _ (m₀ m₁ : Bool) => m₀ == m₁) encBool
          constKeyGen constEncrypt constDecrypt A false n))
      (fun A n => ProbComp.eval
        (cca2GameOn (fun _ _ (m₀ m₁ : Bool) => m₀ == m₁) encBool
          constKeyGen constEncrypt constDecrypt A true n))
      (fun n q A => A.IsPPT encBool ∧ CCA2QueryBudget Bool n q A) (fun _ _ => 0) ∧
    INDCPAADOn (fun _ _ (m₀ m₁ : Bool) => m₀ == m₁) encBool (encFinEnum Bool)
      constKeyGen constEncryptAD := by
  have hvalid : ComputableInPolyTime
      (fun ⟨_n, _pk, (m₀ : Bool), (m₁ : Bool)⟩ => m₀ == m₁)
      (encChallengePairInput encBool) encBool := by
    have hp := ComputableInPolyTime.id' (encIn := encChallengePairInput encBool)
    exact hp.snd'.snd'.fst'.beq hp.snd'.snd'.snd'
  have hon := cca2ADGameOn_indistinguishableWithin_of_unrestricted
    (valid := fun _ _ (m₀ m₁ : Bool) => m₀ == m₁) hvalid cca2AD_const_zero
  refine ⟨?_, ?_⟩
  · exact cca2_indistinguishableWithin_pptQueries_of_adCCA2 (encFinEnum Bool) false
      (replyBound := fun _ _ => 0) (ComputableInPolyTime.const 0)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => by simp [constDecrypt]) hon
  · refine indcpaADOn_of_cca2AD (encOut := encBool) (decrypt := constDecryptAD)
      fun adversary _ => ?_
    simpa only [cca2ADGameOn, constEncryptAD, Game.advantage_self] using negligible_zero

/-- Explicit `1`-query PPT `CCA2AdversaryOf Bool` lifted via `toADFramed` for query-budget and
exact framed-run verification. -/
def oneQueryBoolAdv : CCA2AdversaryOf Bool where
  choose _ _ := pure ((false, true), [])
  guess _ _ _ := do
    let _ ← List.take 0 <$> ProbOracleComp.query ((), [false])
    return true

theorem oneQueryBoolAdv_checks (n : ℕ) :
    ADCCA2WithinPPTQueries encBool (encFinEnum Bool) n (0, 1)
      (oneQueryBoolAdv.toADFramed (encFinEnum Bool) false (fun _ _ => 0)) ∧
    ProbComp.eval
      (cca2ADGame (encFinEnum Bool) encBool constKeyGen constEncryptAD constDecryptAD
        (oneQueryBoolAdv.toADFramed (encFinEnum Bool) false (fun _ _ => 0)) false n) =
      ProbComp.eval
        (cca2Game encBool constKeyGen constEncrypt constDecrypt oneQueryBoolAdv false n) := by
  have hq : CCA2QueryBudget Bool n (0, 1) oneQueryBoolAdv :=
    ⟨fun _ => .pure _ 0, fun _ _ =>
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0⟩
  have hppt : oneQueryBoolAdv.IsPPT encBool := by
    refine ⟨?_, ?_⟩
    · dsimp only [oneQueryBoolAdv]
      have hconst : IsPPTOn (encProd encUnary encBits) (encChoiceOut encBool)
          (fun _ => pure ((false, true), ([] : List Bool))) :=
        (ComputableInPolyTime.const ((false, true), ([] : List Bool))).isPPTOn
      exact hconst.isOraclePPTOn.isOraclePPT
    · dsimp only [oneQueryBoolAdv]
      exact (IsOraclePPTOn.query_take () (ComputableInPolyTime.const [false])
        (ComputableInPolyTime.const 0)).bind_with
        (ComputableInPolyTime.const true).isOraclePPTOn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact CCA2AdversaryOf.isPPT_toADFramed (encFinEnum Bool) false
      (ComputableInPolyTime.const 0) hppt
  · exact CCA2AdversaryOf.toADFramed_withinQueries (encFinEnum Bool) false (fun _ _ => 0) hq
  · exact eval_cca2ADGameOn_toADFramed (fun _ _ _ _ => true) (encFinEnum Bool) false encBool
      (fun _ _ => 0) constKeyGen constEncrypt constEncryptAD constDecrypt constDecryptAD
      oneQueryBoolAdv false n (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => by simp [constDecrypt])

/-- Monotonicity check on `ADCCA2WithinPPTQueries`. -/
theorem oneQueryBoolAdv_mono (n : ℕ) :
    ADCCA2WithinPPTQueries encBool (encFinEnum Bool) n (1, 2)
      (oneQueryBoolAdv.toADFramed (encFinEnum Bool) false (fun _ _ => 0)) :=
  (oneQueryBoolAdv_checks n).1.mono (by omega) (by omega)

/-- Correct `Bool` public-key encryption scheme ignoring keys (`enc m = [m]`, `dec ct = ct.head?`).
-/
def echoKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])

/-- Echo ciphertext encryption `[msg]`. -/
def echoEncrypt (_ : ℕ) (_ : List Bool) (msg : Bool) : ProbComp (List Bool) := pure [msg]

/-- Echo decryption reading `ct.head?`. -/
def echoDecrypt (_ : ℕ) (_ : List Bool) (ct : List Bool) : Option Bool := ct.head?

theorem echo_correct (n : ℕ) : (PKE.mk (echoKeyGen n) (echoEncrypt n) (echoDecrypt n)).Correct := by
  intro _ _ msg ct hct
  simp only [echoEncrypt, ProbComp.eval_pure, PMF.mem_support_iff, PMF.pure_apply] at hct
  have : ct = [msg] := by
    by_contra hne
    simp [hne] at hct
  subst this
  simp [echoDecrypt]

/-- Certified `1`-query PPT AD-ignoring attack against the `Bool` echo scheme lifted without
associated-data binding: exact advantage `1` and concrete/asymptotic 1CCA-AD refutations. -/
theorem echo_ignoreAD_broken :
    (adIgnoreAdversary encBool (fun _ _ => false) (fun _ _ => true)
      (fun _ _ => false) (fun _ _ => true)
      (fun _ _ => encSilentOption encBool (some true))).IsPPT encBool encBool ∧
    Game.advantage
      (ProbComp.eval (cca2ADGame encBool encBool echoKeyGen
        (fun m pk msg _ => echoEncrypt m pk msg) (fun m sk ct _ => echoDecrypt m sk ct)
        (adIgnoreAdversary encBool (fun _ _ => false) (fun _ _ => true)
          (fun _ _ => false) (fun _ _ => true)
          (fun _ _ => encSilentOption encBool (some true))) false 0))
      (ProbComp.eval (cca2ADGame encBool encBool echoKeyGen
        (fun m pk msg _ => echoEncrypt m pk msg) (fun m sk ct _ => echoDecrypt m sk ct)
        (adIgnoreAdversary encBool (fun _ _ => false) (fun _ _ => true)
          (fun _ _ => false) (fun _ _ => true)
          (fun _ _ => encSilentOption encBool (some true))) true 0)) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (cca2ADGame encBool encBool echoKeyGen
        (fun k pk msg _ => echoEncrypt k pk msg)
        (fun k sk ct _ => echoDecrypt k sk ct) A false m))
      (fun A m => ProbComp.eval (cca2ADGame encBool encBool echoKeyGen
        (fun k pk msg _ => echoEncrypt k pk msg)
        (fun k sk ct _ => echoDecrypt k sk ct) A true m))
      (ADCCA2WithinPPTQueries encBool encBool) (fun _ _ => 1 / 2) ∧
    ¬ INDCCA2AD encBool echoKeyGen
      (fun m pk msg _ => echoEncrypt m pk msg) (fun m sk ct _ => echoDecrypt m sk ct) := by
  have hppt : (adIgnoreAdversary encBool (fun _ _ => false) (fun _ _ => true)
      (fun _ _ => false) (fun _ _ => true)
      (fun _ _ => encSilentOption encBool (some true))).IsPPT encBool encBool :=
    isPPT_adIgnoreAdversary encBool (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const (encSilentOption encBool (some true)))
  refine ⟨hppt, ?_, ?_, ?_⟩
  · exact advantage_cca2ADGameOn_ignoreAD_eq_one (echo_correct 0)
      (fun _ _ => rfl) (fun _ _ => Bool.false_ne_true) (fun _ _ => Bool.false_ne_true.symm)
  · exact not_cca2AD_indistinguishableWithin_ignoreAD
      (Within := ADCCA2WithinPPTQueries encBool encBool)
      (ε := fun _ _ => (1 / 2 : ℝ≥0))
      (echo_correct 0) (fun _ _ => rfl)
      (fun _ _ => Bool.false_ne_true) (fun _ _ => Bool.false_ne_true.symm)
      ⟨hppt, withinQueries_adIgnoreAdversary encBool
        (fun _ _ => false) (fun _ _ => true)
        (fun _ _ => false) (fun _ _ => true)
        (fun _ _ => encSilentOption encBool (some true)) 0⟩
      (by norm_num)
  · exact not_indcca2ADOn_ignoreAD
      (msg₀ := fun _ _ => false) (msg₁ := fun _ _ => true)
      (ad₀ := fun _ _ => false) (ad₁ := fun _ _ => true)
      (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true) echo_correct
      (fun _ _ _ => rfl) (fun _ _ _ => Bool.false_ne_true)
      (fun _ _ _ => Bool.false_ne_true.symm)

end CslibFrontierTests.Crypto.ConcreteShoupAead
