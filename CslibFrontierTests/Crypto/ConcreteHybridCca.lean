/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA.Concrete

/-!
# Concrete tests for Hybrid CompositionCCA

Concrete finite instantiations covering `CompositionCCA/Concrete.lean` with zero `False` or
refutable premises:

* `xorSymmetricCipher` concrete `= 1` CCA breaks (`leakyKEMBreakAdversary`,
  `malleableDEMBreakAdversary`, `xorDEMCCABreakAdversary`) and `hybridCCA_withinQueries` transfer.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteHybridCca

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption
open scoped NNReal

/-- Concrete `n = 2` hybrid CCA composition and exact `= 1` breaks for leaky KEM, malleable DEM,
and one-time symmetric CCA. -/
theorem hybrid_cca_concrete_and_breaks_test :
    let keyGen : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])
    let encaps : ℕ → List Bool → ProbComp (List Bool × List Bool) := fun n _ => do
      let k ← BitString.sampleList n
      return (k, k)
    let decaps : ℕ → List Bool → List Bool → Option (List Bool) := fun _ _ ct => some ct
    (Game.advantage
      (ProbComp.eval (cca2GameOn (fun n _ m0 m1 => (m0.length == n) && (m1.length == n))
        Turing.MultiTapeTM.encBits keyGen
        (hybridEncrypt encaps xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true) decaps xorSymmetricCipher.decrypt)
        leakyKEMBreakAdversary false 2))
      (ProbComp.eval (cca2GameOn (fun n _ m0 m1 => (m0.length == n) && (m1.length == n))
        Turing.MultiTapeTM.encBits keyGen
        (hybridEncrypt encaps xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true) decaps xorSymmetricCipher.decrypt)
        leakyKEMBreakAdversary true 2)) = 1) ∧
    (¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) Turing.MultiTapeTM.encBits
        keyGen (hybridEncrypt encaps xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true) decaps xorSymmetricCipher.decrypt) A false m))
      (fun A m => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) Turing.MultiTapeTM.encBits
        keyGen (hybridEncrypt encaps xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true) decaps xorSymmetricCipher.decrypt) A true m))
      WithinHybridQueries (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (Game.advantage
      (ProbComp.eval (cca2GameOn (fun n _ m0 m1 => (m0.length == n) && (m1.length == n))
        Turing.MultiTapeTM.encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true)
          (fun m sk ct => (decaps m sk ct).map fun x => x)
          xorSymmetricCipher.decrypt)
        malleableDEMBreakAdversary false 2))
      (ProbComp.eval (cca2GameOn (fun n _ m0 m1 => (m0.length == n) && (m1.length == n))
        Turing.MultiTapeTM.encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true)
          (fun m sk ct => (decaps m sk ct).map fun x => x)
          xorSymmetricCipher.decrypt)
        malleableDEMBreakAdversary true 2)) = 1) ∧
    (¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame B false m))
      (fun B m => ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame B true m))
      Game.WithinQueries (fun _ _ => (3 / 4 : ℝ≥0))) := by
  dsimp only
  have hcorrect : ∀ keys ∈
      (ProbComp.eval (pure ([], []) : ProbComp (List Bool × List Bool))).support,
      ∀ kc ∈ (ProbComp.eval (BitString.sampleList 2 >>= fun k => pure (k, k))).support,
        (some kc.2 : Option (List Bool)) = some kc.1 := by
    intro _ _ kc hkc
    simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkc
    obtain ⟨k, _, rfl⟩ := hkc
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact advantage_hybridCCA_leakyKEM_eq_one (by decide) (fun _ _ => true) (fun _ _ ct => some ct)
  · exact not_hybridCCA_leakyKEM_indistinguishableWithin (fun _ _ => true)
      (fun _ _ ct => some ct) (n := 2) (r := (0, 0)) (by decide)
      (leakyKEMBreakAdversary_withinHybridQueries 2) (by norm_num)
  · exact advantage_hybridCCA_malleableDEM_eq_one (n := 2) (by decide) (fun _ _ => true)
      (fun _ x => x) (fun _ => pure ([], []))
      (fun n _ => BitString.sampleList n >>= fun k => pure (k, k))
      (fun _ _ ct => some ct) hcorrect (fun _ _ _ _ => rfl)
  · exact not_oneTimeINDCCA_xorSymmetricCipher_within (n := 2) (r := 2) (by decide)
      (xorDEMCCABreakAdversary_withinQueries 2) (by norm_num)

/-- Checking `hybridCCA_withinQueries` instantiation when `hkem` and `hdem` hold with concrete
bounds `εKEM` and `εDEM`. -/
example (ctSpace : ℕ → List Bool → Bool) (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    {decBound symBound : ℕ → List Bool → ℕ} {ctBound : ℕ → ℕ} {εKEM εDEM : ℕ → ℕ → ℝ≥0}
    (hkem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps B n))
      (fun B n => ProbComp.eval (kemCCAIdealGame ctSpace (fun n => n) keyGen encaps decaps B n))
      Game.WithinQueries εKEM)
    (hdem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame B false n))
      (fun B n => ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame B true n))
      Game.WithinQueries εDEM)
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hdec : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ ct, (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits
        (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, xorSymmetricCipher.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ n, ∀ k ∈ (ProbComp.eval (xorSymmetricCipher.keyGen n)).support,
      ∀ ct, (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits
        (xorSymmetricCipher.decrypt n k ct)).length ≤ symBound n ct) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) Turing.MultiTapeTM.encBits
        keyGen (hybridEncrypt (fun n pk => (fun kc => (kc.1, kc.2)) <$> encaps n pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map fun x => x)
          xorSymmetricCipher.decrypt) A false n))
      (fun A n => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) Turing.MultiTapeTM.encBits
        keyGen (hybridEncrypt (fun n pk => (fun kc => (kc.1, kc.2)) <$> encaps n pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map fun x => x)
          xorSymmetricCipher.decrypt) A true n))
      WithinHybridQueries (fun n r => 2 * εKEM n (r.1 + r.2) + εDEM n (r.1 + 1 + r.2)) :=
  hybridCCA_withinQueries xorSymmetricCipher hkem hdem
    (fun n => by simp only [xorSymmetricCipher, BitString.eval_sampleList]; exact PMF.map_id _)
    hcorrect hdec hct hsym

end CslibFrontierTests.Crypto.ConcreteHybridCca
