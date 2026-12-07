/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.CompositionCounterexamples
import CslibFrontier.Crypto.Computational.Encryption.StreamMalleability
import CslibFrontier.Crypto.Game.Concrete

/-!
# Tests for Mauling Query Bounds and Concrete Composition Tradeoffs

Exercises the mauling query-count bounds, multi-query CCA equivalence, quantitative mauling
advantage lower bound, `tailTagForger` query-count preservation, and `tailFallback` CCA/`EncForge`
tradeoffs on concrete symmetric ciphers (`lenCipher`, `prfCipher`):

* `CslibFrontier/Crypto/Computational/Encryption/Authenticated/Malleability.lean`:
  `isQueryBounded_maulCIAdversary`, `isQueryBounded_maulCCAAdversary`,
  `eval_ccaGame_maulCCAAdversary`, and `le_ccaAdvantage_of_maul`.
* `CslibFrontier/Crypto/Computational/Encryption/CompositionCounterexamples.lean`:
  `MACScheme.isQueryBounded_tailTagForger`,
  `SymmetricCipher.one_le_encForge_add_ccaOneTimeAdvantage_tailFallback`, and
  `SymmetricCipher.one_le_encForge_add_ccaAdvantage_tailFallback`.
* `CslibFrontier/Crypto/Game/Concrete.lean`: `Game.WithinQueries` and
  `Game.IndistinguishableWithin.not_of_lt` with concrete adversaries.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteIntegrityMalleability

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Minimal identity cipher (`decrypt _ _ ct := some ct`). -/
private noncomputable def idCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := (ComputableInPolyTime.const (encIn := encUnary) ([] : List Bool)).isPPTOn
  encrypt_ppt := (ComputableInPolyTime.id'
    (encIn := encProd encUnary (encProd encBits encBits))).snd'.snd'.isPPTOn
  decrypt_polyTime := (ComputableInPolyTime.optionSome encBits).comp
    (ComputableInPolyTime.id' (encIn := encProd encUnary (encProd encBits encBits))).snd'.snd'
  decrypt_encrypt := by
    intro _ _ _ msg _ ct hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

/-- Length-checked cipher accepting only `n`-bit ciphertexts (`ct.length == n`). -/
private noncomputable def lenCipher : SymmetricCipher where
  keyGen := idCipher.keyGen
  encrypt := idCipher.encrypt
  decrypt := idCipher.decryptChecked
  ctSpace n ct := ct.length == n
  decrypt_eq_none_of_ctSpace_eq_false n _ ct h := by
    simp [idCipher, SymmetricCipher.decryptChecked, Option.filter, h]
  keyGen_ppt := idCipher.keyGen_ppt
  encrypt_ppt := idCipher.encrypt_ppt
  decrypt_polyTime := idCipher.computable_decryptChecked
  decrypt_encrypt := by
    intro n _ _ msg hmsg ct hct
    change ct ∈ (ProbComp.eval (pure msg)).support at hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [idCipher, SymmetricCipher.decryptChecked, hmsg]

private theorem lenCipher_ctLenLE (n : ℕ) : lenCipher.CiphertextLengthLE n n := by
  intro _ _ msg hmsg ct hct
  change ct ∈ (ProbComp.eval (pure msg)).support at hct
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  exact hmsg.le

/-- Minimal length-preserving family `fun _ x => x`. -/
private def idFamily (_ x : List Bool) : List Bool := x

private theorem idFamily_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => idFamily p.1 p.2)
      (encProd encBits encBits) encBits :=
  (ComputableInPolyTime.id' (encIn := encProd encBits encBits)).snd'

private theorem idFamily_length (key query : List Bool) (h : query.length = key.length) :
    (idFamily key query).length = key.length :=
  h

private noncomputable abbrev testPrfCipher : SymmetricCipher :=
  prfCipher idFamily idFamily_polyTime idFamily_length

private def singleQueryForger : Forger :=
  fun n _ => do
    let tag ← ProbOracleComp.query ((), List.replicate n false)
    return (List.replicate n false, tag)

example :
    (SymmetricCipher.prependFalseBitCIAdversary false id 2 []).IsQueryBounded 1 ∧
    (SymmetricCipher.tailFallbackCCAAdversary id 2 []).IsQueryBounded 2 ∧
    (prfCipherCCAAdversary 2 []).IsQueryBounded 2 ∧
    (etmRedundantCIAdversary id 2 []).IsQueryBounded 1 ∧
    (etmRedundantCCAAdversary id 2 []).IsQueryBounded 2 ∧
    (MACScheme.tailTagForger singleQueryForger 2 []).IsQueryBounded 1 := by
  refine ⟨SymmetricCipher.isQueryBounded_maulCIAdversary _ _ _ 2 [],
    SymmetricCipher.isQueryBounded_maulCCAAdversary _ _ _ 2 [],
    SymmetricCipher.isQueryBounded_maulCCAAdversary _ _ _ 2 [],
    SymmetricCipher.isQueryBounded_maulCIAdversary _ _ _ 2 [],
    SymmetricCipher.isQueryBounded_maulCCAAdversary _ _ _ 2 [],
    MACScheme.isQueryBounded_tailTagForger singleQueryForger 2 [] ?_⟩
  dsimp only [singleQueryForger, ProbOracleComp.IsQueryBounded]
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _)
    fun _ => OracleComp.IsCostBounded.pure _ 0

example :
    (1 : ℝ≥0) ≤
      Game.advantage
        (ProbComp.eval
          (lenCipher.tailFallback.ccaOneTimeGame
            (SymmetricCipher.tailFallbackCCAAdversary id) false 2))
        (ProbComp.eval
          (lenCipher.tailFallback.ccaOneTimeGame
            (SymmetricCipher.tailFallbackCCAAdversary id) true 2)) := by
  have h := lenCipher.tailFallback.le_ccaAdvantage_of_maul (maul := fun _ ct => false :: ct)
    true id (fun _ _ _ => false) 2 (by decide) (lenCipher_ctLenLE 2) fun bit k hk ct hct => by
      change ct ∈ (ProbComp.eval (pure (List.replicate 2 bit))).support at hct
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct
      refine ⟨List.ne_cons_self.symm, Or.inl ?_⟩
      simp [SymmetricCipher.tailFallback, lenCipher, idCipher, SymmetricCipher.decryptChecked]
  have hz (bit : Bool) : Game.succProbability (do
      let k ← ProbComp.eval (lenCipher.tailFallback.keyGen 2)
      let ct ← ProbComp.eval (lenCipher.tailFallback.encrypt 2 k (List.replicate 2 bit))
      return false) = 0 := by
    simp [Game.succProbability, lenCipher, idCipher, SymmetricCipher.tailFallback,
      ProbComp.eval_pure, PMF.pure_apply]
  rw [hz false, hz true, zero_add, add_zero] at h
  exact h

example :
    (1 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval
          (lenCipher.encForgeGame (SymmetricCipher.prependFalseBitCIAdversary false id) 2)) +
      Game.advantage
        (ProbComp.eval
          (lenCipher.tailFallback.ccaOneTimeGame
            (SymmetricCipher.tailFallbackCCAAdversary id) false 2))
        (ProbComp.eval
          (lenCipher.tailFallback.ccaOneTimeGame
            (SymmetricCipher.tailFallbackCCAAdversary id) true 2)) +
      Game.succProbability
        (ProbComp.eval
          (lenCipher.encForgeGame (SymmetricCipher.prependFalseBitCIAdversary true id) 2)) ∧
    (1 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval
          (lenCipher.encForgeGame (SymmetricCipher.prependFalseBitCIAdversary false id) 2)) +
      Game.advantage
        (ProbComp.eval
          (lenCipher.tailFallback.ccaGame (SymmetricCipher.tailFallbackCCAAdversary id) false 2))
        (ProbComp.eval
          (lenCipher.tailFallback.ccaGame (SymmetricCipher.tailFallbackCCAAdversary id) true 2)) +
      Game.succProbability
        (ProbComp.eval
          (lenCipher.encForgeGame (SymmetricCipher.prependFalseBitCIAdversary true id) 2)) :=
  ⟨lenCipher.one_le_encForge_add_ccaOneTimeAdvantage_tailFallback id (by decide)
      (lenCipher_ctLenLE 2),
    lenCipher.one_le_encForge_add_ccaAdvantage_tailFallback id (by decide) (lenCipher_ctLenLE 2)⟩

example :
    Game.advantage
      (ProbComp.eval (testPrfCipher.ccaGame prfCipherCCAAdversary false 2))
      (ProbComp.eval (testPrfCipher.ccaGame prfCipherCCAAdversary true 2)) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (testPrfCipher.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (testPrfCipher.ccaGame adversary true n))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv :
      Game.advantage
        (ProbComp.eval (testPrfCipher.ccaGame prfCipherCCAAdversary false 2))
        (ProbComp.eval (testPrfCipher.ccaGame prfCipherCCAAdversary true 2)) = 1 := by
    have h0 := SymmetricCipher.eval_ccaGame_maulCCAAdversary testPrfCipher
      (fun n ct => ivStreamXorBody n (List.replicate n true) ct) false false (fun n => 2 * n) 2
    have h1 := SymmetricCipher.eval_ccaGame_maulCCAAdversary testPrfCipher
      (fun n ct => ivStreamXorBody n (List.replicate n true) ct) false true (fun n => 2 * n) 2
    change ProbComp.eval (testPrfCipher.ccaGame prfCipherCCAAdversary false 2) =
      ProbComp.eval (testPrfCipher.ccaOneTimeGame prfCipherCCAAdversary false 2) at h0
    change ProbComp.eval (testPrfCipher.ccaGame prfCipherCCAAdversary true 2) =
      ProbComp.eval (testPrfCipher.ccaOneTimeGame prfCipherCCAAdversary true 2) at h1
    rw [h0, h1, eval_ccaOneTimeGame_prfCipher idFamily idFamily_polyTime idFamily_length false
        (by decide),
      eval_ccaOneTimeGame_prfCipher idFamily idFamily_polyTime idFamily_length true (by decide)]
    simp [Game.advantage, Game.succProbability]
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 2 2 prfCipherCCAAdversary ?_ ?_⟩
  · exact SymmetricCipher.isQueryBounded_maulCCAAdversary _ _ _ 2 []
  · rw [hadv]
    norm_num

end CslibFrontierTests.Crypto.ConcreteIntegrityMalleability
