/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA.Concrete
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete tests for Hybrid CompositionCCA

Private concrete instantiations exercising
`CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA.Concrete`:

* Malleable `= 1` DEM/hybrid CCA breaks (`advantage_hybridCCA_malleableDEM_eq_one`,
  `advantage_ccaOneTimeGame_xorSymmetricCipher_eq_one`) with unexported `IsPPT` / `IsOraclePPT`
  certificates for the inline mauling adversaries, plus concrete `¬ Game.IndistinguishableWithin`
  separations via `Game.IndistinguishableWithin.not_of_lt` over `singletonWithin`.
* External `module` client verification that `xorSymmetricCipher` is not `INDCPA` secure via its
  public `@[simp]` field equations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteHybridCca

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM
open scoped NNReal

private def singletonWithin {α : Type*} (target : α) : ℕ → Unit → α → Prop :=
  fun _ _ x => x = target

private def maulDEMAdversary : WordCCA2Adversary :=
  maulAdversary (fun n _ => List.replicate n false) (fun n _ => List.replicate n true)
    (fun _ _ ct => encProd encBits encBits (undelimit ct, (dropDelimited ct).map (!·)))
    (fun n _ => encSilentOption encBits (some (List.replicate n false)))

private theorem isPPT_maulDEMAdversary : maulDEMAdversary.IsPPT := by
  refine isPPT_maulAdversary (by fun_prop) (by fun_prop) ?_ ?_
  · have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
        encGuessInput encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encProd encBits encBits))
    have hnd := ComputableInPolyTime.dropDelimited.comp hct
    have hmap : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (dropDelimited p.2.2).map (!·))
        encGuessInput encBits :=
      ComputableInPolyTime.bitsMapWithInput hnd (by fun_prop)
    have hun := ComputableInPolyTime.undelimit.comp hct
    exact (hun.prod hmap).encoding_comp
  · have ht := (ComputableInPolyTime.optionSome encBits).comp
      ((ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst encUnary encBits))
    exact ht.encoding_comp

private theorem malleable_dem_concrete_break_test :
    let keyGen : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])
    let encaps : ℕ → List Bool → ProbComp (List Bool × List Bool) := fun n _ => do
      let k ← xorSymmetricCipher.keyGen n
      return (k, k)
    let decaps : ℕ → List Bool → List Bool → Option (List Bool) := fun _ _ ct => some ct
    maulDEMAdversary.IsPPT ∧
    (Game.advantage
      (ProbComp.eval (cca2GameOn (fun n _ m0 m1 => (m0.length == n) && (m1.length == n))
        encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true)
          (fun m sk ct => (decaps m sk ct).map fun x => x)
          xorSymmetricCipher.decrypt)
        maulDEMAdversary false 2))
      (ProbComp.eval (cca2GameOn (fun n _ m0 m1 => (m0.length == n) && (m1.length == n))
        encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true)
          (fun m sk ct => (decaps m sk ct).map fun x => x)
          xorSymmetricCipher.decrypt)
        maulDEMAdversary true 2)) = 1) ∧
    (¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true)
          (fun m sk ct => (decaps m sk ct).map fun x => x)
          xorSymmetricCipher.decrypt)
        A false m))
      (fun A m => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt (fun _ _ => true)
          (fun m sk ct => (decaps m sk ct).map fun x => x)
          xorSymmetricCipher.decrypt)
        A true m))
      (singletonWithin maulDEMAdversary) (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have hcorrect : ∀ keys ∈
      (ProbComp.eval (pure ([], []) : ProbComp (List Bool × List Bool))).support,
      ∀ kc ∈ (ProbComp.eval (xorSymmetricCipher.keyGen 2 >>= fun k => pure (k, k))).support,
        (some kc.2 : Option (List Bool)) = some kc.1 := by
    intro _ _ kc hkc
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hkc
    obtain ⟨k, _, rfl⟩ := hkc
    rfl
  have hadv := advantage_hybridCCA_malleableDEM_eq_one (n := 2) (by decide)
    (fun _ _ => true) (fun _ x => x) (fun _ => pure ([], []))
    (fun n _ => xorSymmetricCipher.keyGen n >>= fun k => pure (k, k))
    (fun _ _ ct => some ct) hcorrect (fun _ _ _ _ => rfl)
  exact ⟨isPPT_maulDEMAdversary, hadv,
    Game.IndistinguishableWithin.not_of_lt 2 () maulDEMAdversary rfl
      (by dsimp only [maulDEMAdversary]; rw [hadv]; norm_num)⟩

private theorem xor_one_time_cca_break_test :
    let maulOneTime : CCAAdversary :=
      SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map (!·)) false id
    IsOraclePPT encBool maulOneTime ∧
    (Game.advantage
      (ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame maulOneTime false 2))
      (ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame maulOneTime true 2)) = 1) ∧
    (¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame B false m))
      (fun B m => ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame B true m))
      (singletonWithin maulOneTime) (fun _ _ => (3 / 4 : ℝ≥0))) := by
  have honeTimePPT : IsOraclePPT encBool
      (SymmetricCipher.maulCCAAdversary (fun _ ct => ct.map (!·)) false id) :=
    SymmetricCipher.isOraclePPT_maulCCAAdversary
      (ComputableInPolyTime.bitsMapWithInput (ComputableInPolyTime.snd _ _) (by fun_prop))
      false ComputableInPolyTime.id'
  have hadv := advantage_ccaOneTimeGame_xorSymmetricCipher_eq_one (n := 2) (by decide)
  exact ⟨honeTimePPT, hadv, Game.IndistinguishableWithin.not_of_lt 2 () _ rfl
    (by rw [hadv]; norm_num)⟩

private theorem xor_not_indcpa_client_test : ¬ xorSymmetricCipher.INDCPA :=
  xorSymmetricCipher.not_indcpa_of_deterministic 0 fun n _ k _ =>
    ⟨BitString.listXor n [k, List.replicate n false], by simp⟩

end CslibFrontierTests.Crypto.ConcreteHybridCca
