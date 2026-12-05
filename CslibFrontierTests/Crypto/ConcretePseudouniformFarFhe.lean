/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.FarIndistinguishable.Concrete
public import CslibFrontier.Crypto.Computational.Homomorphic.Concrete
public import CslibFrontier.Crypto.Computational.Pseudouniform.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import Mathlib.Tactic.NormNum

/-!
# Checked concrete security tests for `Pseudouniform`, `FarIndistinguishable`, and `Homomorphic`

Exercises all public definitions, concrete bounds, machine-time reductions, and advantage-`1` /
`1 - 2 ^ (-n)` / `1 / 2` attacks in:
* `CslibFrontier.Crypto.Computational.Pseudouniform.Concrete`
* `CslibFrontier.Crypto.Computational.FarIndistinguishable.Concrete`
* `CslibFrontier.Crypto.Computational.Homomorphic.Concrete`

with zero `False` or refutable premises.
-/

namespace CslibFrontierTests.Crypto.ConcretePseudouniformFarFhe

open Cslib Cslib.BitString Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

public section

section PseudouniformTests

/-- Length-preserving all-`false` function (`v ↦ 0^{|v|}`). -/
@[expose] def constFalseLen (v : List Bool) : List Bool :=
  List.replicate v.length false

/-- Stretching function prepending `false` (`v ↦ false :: v`). -/
@[expose] def zeroHeadStretch (v : List Bool) : List Bool :=
  false :: v

/-- `id` achieves exact `0` concrete `Game.IndistinguishableWithin` advantage under
`Game.WithinTimeUpTo encBool id`, recovering `Pseudouniform id`. -/
theorem pseudouniform_id_concrete_checked : Pseudouniform id := by
  refine Pseudouniform.of_indistinguishableWithin_timeBounded
    ComputableInPolyTime.id' (fun _ => rfl) (fun _ _ => 0) ?_ (fun _ _ => negligible_zero)
  intro n _ D _
  simp [eval_prgRealGame, eval_prgIdealGame, generatorEnsemble, PMF.map_id]

/-- Applying `truncPRG_indistinguishableWithin_withinTimeUpTo` to `WithinTimeUpTo` at `id` vs `id`
yields a concrete `WithinTimeUpTo` bound for `truncPRG id` with zero advantage inflation. -/
theorem truncPRG_id_withinTimeUpTo_checked :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (truncPRG id) D n))
      (fun D n => ProbComp.eval (prgIdealGame id D n))
      (Game.WithinTimeUpTo encBool id)
      (fun _ _ => (0 : ℝ≥0)) := by
  obtain ⟨c, d, htr⟩ := truncPRG_indistinguishableWithin_withinTimeUpTo
  refine htr id id (fun _ => le_rfl) (fun _ _ => 0) ?_
  intro n _ D _
  simp [eval_prgRealGame, eval_prgIdealGame, generatorEnsemble, PMF.map_id]

/-- Checked PPT attack on `constFalseLen`: `allFalseDist` is `IsPPT encBool`, attains exact
advantage `1 - (2 ^ n)⁻¹` (`7 / 8` at `n = 3`, `0` at `n = 0`), and refutes `ε = 1 / 2` at `n = 3`.
-/
theorem constFalseLen_allFalseDist_checked :
    IsPPT encBool allFalseDist ∧
      Game.advantage (ProbComp.eval (prgRealGame constFalseLen allFalseDist 0))
        (ProbComp.eval (prgIdealGame id allFalseDist 0)) = 0 ∧
      Game.advantage (ProbComp.eval (prgRealGame constFalseLen allFalseDist 3))
        (ProbComp.eval (prgIdealGame id allFalseDist 3)) = 7 / 8 ∧
      ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame constFalseLen D m))
        (fun D m => ProbComp.eval (prgIdealGame id D m))
        (fun _ (_ : Unit) D => D = allFalseDist) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨isPPT_allFalseDist, ?_, ?_, ?_⟩
  · have h := advantage_prg_allFalseDist_eq constFalseLen id 0 (fun v hv => by
      simp [constFalseLen, hv])
    simpa using h
  · have h := advantage_prg_allFalseDist_eq constFalseLen id 3 (fun v hv => by
      simp [constFalseLen, hv])
    rw [h]
    simp only [id_eq]
    rw [show ((2 : ℝ≥0) ^ 3)⁻¹ = (1 / 8 : ℝ≥0) by norm_num]
    exact (eq_tsub_of_add_eq (by norm_num : (7 / 8 : ℝ≥0) + 1 / 8 = 1)).symm
  · refine not_indistinguishableWithin_allFalse constFalseLen id
      (fun _ (_ : Unit) D => D = allFalseDist) (fun _ _ => (1 / 2 : ℝ≥0)) 3 ()
      (fun v hv => by simp [constFalseLen, hv]) rfl ?_
    show (1 / 2 : ℝ≥0) < 1 - ((2 : ℝ≥0) ^ id 3)⁻¹
    simp only [id_eq]
    rw [show ((2 : ℝ≥0) ^ 3)⁻¹ = (1 / 8 : ℝ≥0) by norm_num,
      (eq_tsub_of_add_eq (by norm_num : (7 / 8 : ℝ≥0) + 1 / 8 = 1)).symm]
    norm_num

/-- Checked PPT first-bit attack on `zeroHeadStretch`: `headFalseDist` is `IsPPT encBool`, attains
exact advantage `1 / 2` at length `n + 1`, and refutes `ε = 1 / 4`. -/
theorem zeroHeadStretch_headFalseDist_checked (n : ℕ) :
    IsPPT encBool headFalseDist ∧
      Game.advantage (ProbComp.eval (prgRealGame zeroHeadStretch headFalseDist n))
        (ProbComp.eval (prgIdealGame (fun m => m + 1) headFalseDist n)) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame zeroHeadStretch D m))
        (fun D m => ProbComp.eval (prgIdealGame (fun m => m + 1) D m))
        (fun _ (_ : Unit) D => D = headFalseDist) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine ⟨isPPT_headFalseDist,
    advantage_prg_headFalseDist_eq zeroHeadStretch (fun m => m + 1) n (Nat.succ_pos n)
      (fun _ _ => rfl),
    not_indistinguishableWithin_headFalse zeroHeadStretch (fun m => m + 1)
      (fun _ (_ : Unit) D => D = headFalseDist) (fun _ _ => (1 / 4 : ℝ≥0)) n ()
      (Nat.succ_pos n) (fun _ _ => rfl) rfl (by norm_num)⟩

end PseudouniformTests

section FarIndistinguishableTests

/-- Checked `CloseTo` -> `Game.IndistinguishableWithin` and all-test lower-bound boundary
at `n = 0`. -/
theorem far_boundary_and_closeTo_checked :
    Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame id D m))
        (fun D m => ProbComp.eval (prgIdealGame id D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (0 : ℝ≥0)) ∧
      (1 - (2 : ℝ≥0) ^ 0 / (2 : ℝ≥0) ^ 0 : ℝ≥0) ≤ 0 := by
  have h : Game.IndistinguishableWithin
      (fun D m => ProbComp.eval (prgRealGame id D m))
      (fun D m => ProbComp.eval (prgIdealGame id D m))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (0 : ℝ≥0)) := by
    refine prg_indistinguishableWithin_of_closeTo id id _ (fun _ => 0) fun m => ?_
    simp [generatorEnsemble, PMF.map_id, CloseTo.refl]
  exact ⟨h, one_sub_div_le_of_indistinguishableWithin_allTests id id (fun _ _ => 0) h 0⟩

/-- Image-support attack on stretching map `zeroHeadStretch` at `n = 2`: `generatorImageDist`
achieves advantage `≥ 1 - 2^2 / 2^3 = 1 / 2` and refutes `ε = 1 / 3`. -/
theorem zeroHeadStretch_imageDist_checked :
    (1 / 2 : ℝ≥0) ≤
        Game.advantage
          (ProbComp.eval (prgRealGame zeroHeadStretch (generatorImageDist zeroHeadStretch) 2))
          (ProbComp.eval (prgIdealGame (fun m => m + 1) (generatorImageDist zeroHeadStretch) 2)) ∧
      ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame zeroHeadStretch D m))
        (fun D m => ProbComp.eval (prgIdealGame (fun m => m + 1) D m))
        (fun _ (_ : Unit) D => D = generatorImageDist zeroHeadStretch)
        (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hge := advantage_prg_generatorImageDist_ge zeroHeadStretch (fun m => m + 1) 2
  have hdiv : (2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ (2 + 1) = 1 / 2 := by norm_num
  have hval : (1 : ℝ≥0) - (2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ (2 + 1) = 1 / 2 := by
    rw [hdiv]
    exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm
  rw [hval] at hge
  refine ⟨hge, not_indistinguishableWithin_generatorImage zeroHeadStretch (fun m => m + 1)
    (fun _ (_ : Unit) D => D = generatorImageDist zeroHeadStretch) (fun _ _ => (1 / 3 : ℝ≥0)) 2 ()
    rfl (by rw [hval]; norm_num)⟩

/-- Exact `1 / 2` hard-core graph separation checked on `id` and `fun _ => true`. -/
theorem hardCoreGraphDist_id_checked (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prgRealGame (fun seed => id seed ++ [true])
          (hardCoreGraphDist id fun _ => true) n))
        (distinguishingGame (hardCoreIdeal id n) (hardCoreGraphDist id (fun _ => true) n)) =
      1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame (fun seed => id seed ++ [true]) D m))
        (fun D m => distinguishingGame (hardCoreIdeal id m) (D m))
        (fun _ (_ : Unit) D => D = hardCoreGraphDist id fun _ => true)
        (fun _ _ => (1 / 3 : ℝ≥0)) :=
  ⟨advantage_hardCore_hardCoreGraphDist_eq (fun _ => true) (Set.injOn_id _),
    not_indistinguishableWithin_hardCoreGraph (fun _ => true)
      (fun _ (_ : Unit) D => D = hardCoreGraphDist id fun _ => true) (fun _ _ => (1 / 3 : ℝ≥0))
      n () (Set.injOn_id _) rfl (by norm_num)⟩

end FarIndistinguishableTests

section HomomorphicTests

/-- Zero-noise plaintext-leaking FHE scheme: secret key is `[true]`, encryption returns `[bit]`,
and decryption reads `ct.headD false`. -/
@[expose] def echoScheme : Homomorphic.Scheme where
  keyGen _ := pure ([], [true])
  encrypt _ _ bit := pure [bit]
  decrypt _ _ ct := ct.headD false
  evaluate _ _ c inputs :=
    pure [c.2.eval Boolean.interpretation
      (BitString.ofList c.1 (inputs.map fun w => w.headD false)) 0]
  permitted _ _ := True

/-- Decryption circuit for `echoScheme`: reads wire `1` (the ciphertext bit) directly. -/
@[expose] def echoDecryptionCircuits :
    Homomorphic.DecryptionCircuits echoScheme (fun _ => 1) (fun _ => 1) where
  circuit _ := Circuit.wiring Boolean.signature (fun _ => ⟨1, by decide⟩)
  correct _ sk c hsk hc := by
    rcases List.length_eq_one_iff.mp hsk with ⟨s₀, rfl⟩
    rcases List.length_eq_one_iff.mp hc with ⟨c₀, rfl⟩
    simp [echoScheme, Circuit.eval, Circuit.wiring, Program.trace, BitString.ofList]

/-- Deterministic ciphertext probe extracting the leading plaintext bit. -/
@[expose] def headProbe (_ : ℕ) (_ : List Bool) (ct : List Bool) : Bool :=
  ct.headD false

private theorem computableInPolyTime_headProbe :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => headProbe p.1 p.2.1 p.2.2)
      Encryption.encGuessInput encBool := by
  have hp := ComputableInPolyTime.id' (encIn := Encryption.encGuessInput)
  exact (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hp.snd'.snd'

/-- Checked `FixedKey.advantage_fixedKey_le` and `Scheme.keyChain_publicAdvantage_eq_linkAdversary`
on `echoScheme`. -/
theorem echoScheme_concrete_bounds_checked (adversary : Encryption.Adversary)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) (n : ℕ) :
    Encryption.advantage
        (Encryption.game (Homomorphic.FixedKey.scheme echoDecryptionCircuits).keyGen
          (Homomorphic.FixedKey.scheme echoDecryptionCircuits).encrypt adversary) n ≤
      Game.advantage
          (distinguishingGame
            ((ProbComp.eval (Encryption.circularPublicKey echoScheme.keyGen echoScheme.encrypt true
              n)).map Encryption.encCircularPublicKey)
            (Homomorphic.FixedKey.circularDistinguisher echoScheme adversary false n))
          (distinguishingGame
            ((ProbComp.eval (Encryption.circularPublicKey echoScheme.keyGen echoScheme.encrypt false
              n)).map Encryption.encCircularPublicKey)
            (Homomorphic.FixedKey.circularDistinguisher echoScheme adversary false n)) +
        Encryption.advantage
          (Encryption.game echoScheme.keyGen echoScheme.encrypt
            (Homomorphic.FixedKey.zeroAdversary echoScheme adversary)) n +
        Game.advantage
          (distinguishingGame
            ((ProbComp.eval (Encryption.circularPublicKey echoScheme.keyGen echoScheme.encrypt true
              n)).map Encryption.encCircularPublicKey)
            (Homomorphic.FixedKey.circularDistinguisher echoScheme adversary true n))
          (distinguishingGame
            ((ProbComp.eval (Encryption.circularPublicKey echoScheme.keyGen echoScheme.encrypt false
              n)).map Encryption.encCircularPublicKey)
            (Homomorphic.FixedKey.circularDistinguisher echoScheme adversary true n)) ∧
      Game.advantage
          ((ProbComp.eval (echoScheme.generateKeyChain n 2)).bind fun chain =>
            ProbComp.eval (test n (chain.1.map Prod.fst, chain.2)))
          (ProbComp.eval (echoScheme.publicKeyChainHybrid n 2 0 >>= test n)) =
        (dyadicSize 2 : ℝ≥0) * dyadicSize 1 *
          Encryption.advantage (Encryption.game echoScheme.keyGen echoScheme.encrypt
            (echoScheme.linkAdversary (fun _ => 2) (fun _ => 1) test)) n := by
  have hwidth : ∀ keys ∈ (ProbComp.eval (echoScheme.keyGen n)).support, keys.2.length = 1 := by
    intro keys hk
    simp only [echoScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    subst hk
    rfl
  exact ⟨Homomorphic.FixedKey.advantage_fixedKey_le echoDecryptionCircuits adversary n 1 hwidth,
    Homomorphic.Scheme.keyChain_publicAdvantage_eq_linkAdversary echoScheme (fun _ => 2)
      (fun _ => 1) test n 1 hwidth le_rfl⟩

/-- Checked certified-PPT IND-CPA attack (`advantage = 1`) against
`FixedKey.scheme echoDecryptionCircuits` and `echoScheme.generateKeyChain` (`depth = 2`). -/
theorem echoScheme_plaintext_and_keyChain_breaks_checked (n : ℕ) :
    (Homomorphic.plaintextProbeAdversary headProbe).IsPPT ∧
      Encryption.advantage (Encryption.game
        (Homomorphic.FixedKey.scheme echoDecryptionCircuits).keyGen
        (Homomorphic.FixedKey.scheme echoDecryptionCircuits).encrypt
        (Homomorphic.plaintextProbeAdversary headProbe)) n = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (Encryption.game
          (Homomorphic.FixedKey.scheme echoDecryptionCircuits).keyGen
          (Homomorphic.FixedKey.scheme echoDecryptionCircuits).encrypt A false m))
        (fun A m => ProbComp.eval (Encryption.game
          (Homomorphic.FixedKey.scheme echoDecryptionCircuits).keyGen
          (Homomorphic.FixedKey.scheme echoDecryptionCircuits).encrypt A true m))
        (fun _ (_ : Unit) A => A = Homomorphic.plaintextProbeAdversary headProbe)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.advantage
          ((ProbComp.eval (echoScheme.generateKeyChain n 2)).bind fun chain =>
            ProbComp.eval (Homomorphic.keyChainLinkBitTest headProbe n
              (chain.1.map Prod.fst, chain.2)))
          (ProbComp.eval (echoScheme.publicKeyChainHybrid n 2 0 >>=
            Homomorphic.keyChainLinkBitTest headProbe n)) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun test m => (ProbComp.eval (echoScheme.generateKeyChain m 2)).bind fun chain =>
          ProbComp.eval (test m (chain.1.map Prod.fst, chain.2)))
        (fun test m => ProbComp.eval (echoScheme.publicKeyChainHybrid m 2 0 >>= test m))
        (fun _ (_ : Unit) test => test = Homomorphic.keyChainLinkBitTest headProbe)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsep_fk : ∀ keys ∈ (ProbComp.eval
      ((Homomorphic.FixedKey.scheme echoDecryptionCircuits).keyGen n)).support,
      ∀ b c, c ∈ (ProbComp.eval
        ((Homomorphic.FixedKey.scheme echoDecryptionCircuits).encrypt n keys.1 b)).support →
        headProbe n keys.1 c = b := by
    intro keys _ b c hc
    simp only [Homomorphic.FixedKey.scheme, Homomorphic.FixedKey.encrypt, echoScheme,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    rfl
  have hsk_base : ∀ keys ∈ (ProbComp.eval (echoScheme.keyGen n)).support,
      keys.2.headD false = true := by
    intro keys hk
    simp only [echoScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    subst hk
    rfl
  have hsep_base : ∀ keys ∈ (ProbComp.eval (echoScheme.keyGen n)).support,
      ∀ b c, c ∈ (ProbComp.eval (echoScheme.encrypt n keys.1 b)).support →
        headProbe n keys.1 c = b := by
    intro keys _ b c hc
    simp only [echoScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    rfl
  refine ⟨Homomorphic.isPPT_plaintextProbeAdversary headProbe computableInPolyTime_headProbe,
    Homomorphic.advantage_encryptionGame_plaintextProbe_eq_one _ _ headProbe n hsep_fk,
    Homomorphic.not_indCPA_indistinguishableWithin_of_probe _ _ headProbe
      (fun _ (_ : Unit) A => A = Homomorphic.plaintextProbeAdversary headProbe)
      (fun _ _ => (1 / 2 : ℝ≥0)) n () hsep_fk rfl (by norm_num),
    Homomorphic.advantage_keyChain_linkBitTest_eq_one echoScheme (fun _ => 2) headProbe n
      (by decide) hsk_base hsep_base,
    Homomorphic.not_keyChain_indistinguishableWithin_of_probe echoScheme (fun _ => 2) headProbe
      (fun _ (_ : Unit) test => test = Homomorphic.keyChainLinkBitTest headProbe)
      (fun _ _ => (1 / 2 : ℝ≥0)) n () (by decide) hsk_base hsep_base rfl (by norm_num)⟩

end HomomorphicTests

end

end CslibFrontierTests.Crypto.ConcretePseudouniformFarFhe
