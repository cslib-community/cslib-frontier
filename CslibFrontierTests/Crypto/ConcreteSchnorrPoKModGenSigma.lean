/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.ModulusGeneration.Concrete
import CslibFrontier.Crypto.Computational.SchnorrProofOfKnowledge.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive.Concrete

/-!
# Concrete Bounds and Attacks for Schnorr PoK, Modulus Generation, and Interactive Sigma Protocols

Concrete finite-parameter checks with `0` `False`/refutable premises for:
* `CslibFrontier/Crypto/Computational/DiscreteLog/Concrete.lean` and
  `CslibFrontier/Crypto/Computational/SchnorrProofOfKnowledge/Concrete.lean`: `schnorrGroups` on
  `d23` (`q = 11`), uniform strict PPT `schnorrZeroGuessProver` and `dlogZeroGuesser` hitting
  `(11 : ℝ≥0)⁻¹`, and witness prover hitting `1`.
* `CslibFrontier/Crypto/Computational/ModulusGeneration/Concrete.lean`: concrete composite and
  failure bounds at `n = 5, 10, 12`, `0`-error generation at `n = 2`, exact `1 / 2` candidate
  density at `n = 3`, prime-swap `0`-error symmetry (`5` vs `7`), and sharp `1`-failure
  sharpness at `n = 0, 1`.
* `CslibFrontier/Crypto/Protocols/SigmaProtocol/Interactive/Concrete.lean`: 2D linear Sigma
  protocol over `ZMod 7` separating true statement `(3, 0)` (exact `0`-error HVZK, `= 1` honest
  prover, and `1`-advantage rejecting-simulator break) from false statement `(0, 1)` (concrete
  `1 / 7` soundness bound via `P.soundGame` and exact `1 / 7` breaks via `interactiveFixedProver`
  and `interactiveSimGuessProver`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSchnorrPoKModGenSigma

open Cslib Cslib.Crypto Cslib.Probability Cslib.Interactive
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Schnorr PoK and Discrete-Log Concrete Checks (`schnorrGroups`, `d23`, `q = 11`) -/

section SchnorrPoKTests

open Cslib.Crypto.PrimeOrderGroupFamily

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

private local instance : AddCommGroup (schnorrGroups.Carrier d23) := schnorrGroups.addCommGroup d23
private local instance : Module (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) :=
  schnorrGroups.module d23

private noncomputable def u23 : schnorrGroups.Carrier d23 :=
  (7 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23

private theorem u23_ne_zero : u23 ≠ 0 := by
  intro h
  have hinj := schnorrGroups.smul_generator_injective d23
  have hz : (7 : ZMod (schnorrGroups.order d23)) = 0 := hinj (by simpa [u23] using h)
  revert hz
  decide

private theorem schnorr_concrete_attacks :
    schnorrGroups.schnorrZeroGuessProver.IsPPT (encProd encUnary schnorrGroups.encDesc) ∧
    IsPPTOn (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits
      (fun input => schnorrGroups.dlogZeroGuesser input.1 input.2) ∧
    ¬ Game.SuccWithin (schnorrGroups.schnorrAcceptGame d23 u23)
        (fun _ (_ : Unit) A => A = schnorrGroups.schnorrZeroGuessProver)
        (fun _ _ => (22 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (schnorrGroups.schnorrPoKGame (fun _ => PMF.pure d23))
        (fun _ (_ : Unit) A => A = schnorrGroups.schnorrZeroGuessProver)
        (fun _ _ => (22 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23))
        (fun _ (_ : Unit) A => A = schnorrGroups.dlogZeroGuesser)
        (fun _ _ => (22 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (schnorrGroups.schnorrAcceptGame d23 u23)
        (fun _ (_ : Unit) A => A = schnorrGroups.schnorrWitnessProver (fun _ => 7))
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine ⟨schnorrGroups.isPPT_schnorrZeroGuessProver,
    schnorrGroups.isPPTOn_dlogZeroGuesser, ?_, ?_, ?_, ?_⟩
  · intro hsucc
    have hle := hsucc 0 () schnorrGroups.schnorrZeroGuessProver rfl
    rw [schnorrGroups.succProbability_schnorrAcceptGame_zeroGuess d23 u23_ne_zero 0,
      show schnorrGroups.order d23 = 11 from rfl] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := (schnorrGroups.inv_le_succProbability_schnorrPoKGame_zeroGuess
      (fun _ => PMF.pure d23) (n := 0) (M := 11) fun d hd => by
        rw [(PMF.mem_support_pure_iff _ _).mp hd]; exact le_rfl).trans
      (hsucc 0 () schnorrGroups.schnorrZeroGuessProver rfl)
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := (schnorrGroups.inv_le_succProbability_discreteLogGame_zeroGuesser
      (fun _ => PMF.pure d23) (n := 0) (M := 11) fun d hd => by
        rw [(PMF.mem_support_pure_iff _ _).mp hd]; exact le_rfl).trans
      (hsucc 0 () schnorrGroups.dlogZeroGuesser rfl)
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := hsucc 0 () (schnorrGroups.schnorrWitnessProver (fun _ => 7)) rfl
    rw [u23, schnorrGroups.succProbability_schnorrAcceptGame_witness (fun _ => 7) d23 0] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim

end SchnorrPoKTests

/-! ### 2. Modulus Generation Concrete Checks (`n = 0, 1, 2, 3, 5, 10, 12`) -/

section ModulusGenTests

private theorem modgen_boundary_checks :
    nonPrimeRate 1 = 1 ∧ nonPrimeRate 2 = 0 ∧ nonPrimeRate 3 = (2 : ℝ≥0)⁻¹ ∧
    Game.succProbability (randomPrimeFailGame 0) = 1 ∧
    Game.succProbability (randomPrimeFailGame 1) = 1 ∧
    Game.succProbability (genModulusInvalidGame 1) = 1 ∧
    Game.succProbability (randomPrimeFailGame 2) = 0 ∧
    Game.succProbability (randomPrimeCompositeGame 2) = 0 ∧
    Game.succProbability (genModulusInvalidGame 2) = 0 :=
  ⟨nonPrimeRate_one, nonPrimeRate_two, nonPrimeRate_three,
    succProbability_randomPrimeFailGame_zero, succProbability_randomPrimeFailGame_one,
    succProbability_genModulusInvalidGame_one, succProbability_randomPrimeFailGame_two,
    succProbability_randomPrimeCompositeGame_two, succProbability_genModulusInvalidGame_two⟩

private theorem modgen_concrete_soundness_and_symmetry :
    Game.succProbability (randomPrimeCompositeGame 10) ≤ (300 : ℝ≥0) / 1024 ∧
    Game.succProbability (randomPrimeFailGame 5) ≤ (32 : ℝ≥0)⁻¹ ∧
    Game.succProbability (genModulusInvalidGame 12) ≤ (866 : ℝ≥0) / 4096 ∧
    Game.IndistinguishableWithin (fun D _ => randomPrimeIdGame D 3)
      (fun D _ => randomPrimeSwapGame 5 7 D 3) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [show (3 * 10 ^ 2 : ℝ≥0) = 300 by norm_num,
      show (2 ^ 10 : ℝ≥0) = 1024 by norm_num] using
      succProbability_randomPrimeCompositeGame_le 10
  · simpa [show (2 ^ 5 : ℝ≥0) = 32 by norm_num] using
      succProbability_randomPrimeFailGame_le_inv_two_pow (n := 5) (by decide)
  · simpa [show (6 * 12 ^ 2 + 2 : ℝ≥0) = 866 by norm_num,
      show (2 ^ 12 : ℝ≥0) = 4096 by norm_num] using
      succProbability_genModulusInvalidGame_le_inv_two_pow (n := 12) (by decide)
  · exact indistinguishableWithin_randomPrimeSwapGame (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _

end ModulusGenTests

/-! ### 3. Interactive Sigma Protocol Concrete Checks (`ZMod 7` 2D Linear Subspace) -/

section InteractiveSigmaTests

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def linMap7 (_ : ZMod 7 × ZMod 7) : ZMod 7 →ₗ[ZMod 7] ZMod 7 × ZMod 7 :=
  LinearMap.inl (ZMod 7) (ZMod 7) (ZMod 7)

private noncomputable def linProto7 :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  linear linMap7 id (Function.Embedding.refl (ZMod 7))

private noncomputable def linCommit7 :
    ZMod 7 → ZMod 7 × ZMod 7 → ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) :=
  linearCommit linMap7

private noncomputable def linSim7 :
    ZMod 7 × ZMod 7 → ZMod 7 → ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) :=
  linearSimComp linMap7 id (Function.Embedding.refl (ZMod 7))

private def badSim7 (_ : ZMod 7 × ZMod 7) (_ : ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) :=
  pure ((0, 1), 0)

private def yTrue7 : ZMod 7 × ZMod 7 := (3, 0)
private def yFalse7 : ZMod 7 × ZMod 7 := (0, 1)

private theorem yFalse7_not_mem_language :
    yFalse7 ∉ Interactive.language
      (Function.swap fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y) := by
  rintro ⟨x, hx⟩
  simp only [Function.swap, linMap7, LinearMap.inl_apply, yFalse7, Prod.mk.injEq] at hx
  exact one_ne_zero hx.2.symm

private theorem linProto7_false_accept : linProto7.Accepts yFalse7 (0, 6) 1 0 := by
  rw [linProto7, linear_accepts_iff]
  decide

private theorem badSim7_rejects (c : ZMod 7) (tz : (ZMod 7 × ZMod 7) × ZMod 7)
    (htz : tz ∈ (ProbComp.eval (badSim7 yTrue7 c)).support) :
    ¬ linProto7.Accepts yTrue7 tz.1 c tz.2 := by
  rw [badSim7, ProbComp.eval_pure, PMF.mem_support_pure_iff] at htz
  subst htz
  rw [linProto7, linear_accepts_iff]
  intro h
  have h2 := congrArg Prod.snd h
  simp only [linMap7, LinearMap.inl_apply, Prod.snd_add, yTrue7] at h2
  exact one_ne_zero h2.symm

private theorem interactive_sigma_hvzk_checks :
    Game.IndistinguishableWithin (linProto7.interactiveHVZKRealGame linCommit7 yTrue7 3)
      (linProto7.interactiveHVZKSimGame linSim7 yTrue7) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin (linProto7.interactiveHVZKRealGame linCommit7 yTrue7 3)
        (linProto7.interactiveHVZKSimGame badSim7 yTrue7)
        (fun _ (_ : Unit) D => D = linProto7.interactiveAcceptDistinguisher yTrue7)
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have hcomp : linProto7.Complete fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y :=
    linear_complete linMap7 id (Function.Embedding.refl (ZMod 7))
  have hzk : linProto7.SpecialHVZK (fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y)
      (linearSimulate linMap7 id (Function.Embedding.refl (ZMod 7))) :=
    linear_specialHVZK linMap7 id (Function.Embedding.refl (ZMod 7))
  have hcr : linProto7.CommitRealizedBy linCommit7 :=
    commitRealizedBy_linear linMap7 id (Function.Embedding.refl (ZMod 7))
  have hsr : ∀ y c, ProbComp.eval (linSim7 y c) =
      linearSimulate linMap7 id (Function.Embedding.refl (ZMod 7)) y c :=
    eval_linearSimComp linMap7 id (Function.Embedding.refl (ZMod 7))
  have hxy : linMap7 yTrue7 3 = id yTrue7 := rfl
  refine ⟨indistinguishableWithin_interactiveHVZK_of_hvzk (hzk.hvzk_zero hcr hsr) hxy _, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (linProto7.interactiveAcceptDistinguisher yTrue7) rfl ?_
  rw [linProto7.advantage_interactiveHVZK_accept_rejecting_sim_eq_one
    hcomp hcr hxy badSim7_rejects 0]
  norm_num

private theorem interactive_sigma_soundness_checks :
    Game.SuccWithin (linProto7.soundGame yFalse7)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (linProto7.soundGame yFalse7)
        (fun _ (_ : Unit) A => A = linProto7.interactiveFixedProver (0, 6) 0)
        (fun _ _ => (14 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (linProto7.soundGame yFalse7)
        (fun _ (_ : Unit) A => A = linProto7.interactiveSimGuessProver linSim7 yFalse7 1)
        (fun _ _ => (14 : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin (linProto7.soundGame yTrue7)
        (fun _ (_ : Unit) A => A = fun _ =>
          linProto7.toInteractiveProver linCommit7 yTrue7 3 >>= fun st =>
            ProverStrategy.bindLeaf linProto7.interactiveSpec st fun _ _ => pure ())
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have hcomp : linProto7.Complete fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y :=
    linear_complete linMap7 id (Function.Embedding.refl (ZMod 7))
  have hsound : linProto7.SpecialSoundness (fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y)
      (linearExtract (Function.Embedding.refl (ZMod 7))) :=
    linear_specialSoundness linMap7 id (Function.Embedding.refl (ZMod 7))
  have hzk : linProto7.SpecialHVZK (fun x (y : ZMod 7 × ZMod 7) => linMap7 y x = y)
      (linearSimulate linMap7 id (Function.Embedding.refl (ZMod 7))) :=
    linear_specialHVZK linMap7 id (Function.Embedding.refl (ZMod 7))
  have hcr : linProto7.CommitRealizedBy linCommit7 :=
    commitRealizedBy_linear linMap7 id (Function.Embedding.refl (ZMod 7))
  have hsr : ∀ y c, ProbComp.eval (linSim7 y c) =
      linearSimulate linMap7 id (Function.Embedding.refl (ZMod 7)) y c :=
    eval_linearSimComp linMap7 id (Function.Embedding.refl (ZMod 7))
  have hxy : linMap7 yTrue7 3 = id yTrue7 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [ZMod.card, Nat.cast_ofNat] using
      hsound.succWithin_soundGame (Within := fun _ (_ : Unit) _ => True) yFalse7_not_mem_language
  · intro hsucc
    have hle := hsucc 0 () (linProto7.interactiveFixedProver (0, 6) 0) rfl
    rw [linProto7.succProbability_soundGame_fixedProver_of_specialSoundness hsound
      yFalse7_not_mem_language linProto7_false_accept 0, ZMod.card] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := hsucc 0 () (linProto7.interactiveSimGuessProver linSim7 yFalse7 1) rfl
    have hacc : ∀ tz ∈ (ProbComp.eval (linSim7 yFalse7 1)).support,
        linProto7.Accepts yFalse7 tz.1 1 tz.2 := fun tz htz => by
      rw [hsr] at htz; exact hzk.accepts yFalse7 1 tz htz
    rw [linProto7.succProbability_soundGame_simGuessProver hsound yFalse7_not_mem_language hacc 0,
      ZMod.card] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim
  · intro hsucc
    have hle := hsucc 0 () _ rfl
    rw [linProto7.succProbability_soundGame_honest hcomp hcr hxy 0] at hle
    exact (not_lt_of_ge hle (by norm_num)).elim

end InteractiveSigmaTests

end CslibFrontierTests.Crypto.ConcreteSchnorrPoKModGenSigma
