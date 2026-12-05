/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.CompositionCounterexamples.Concrete
import CslibFrontier.Crypto.Computational.Encryption.LinearChecksum.Concrete
import CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity.Concrete
import CslibFrontier.Crypto.Computational.Encryption.StreamMalleability.Concrete
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.BooleanRing

/-!
# Tests for Concrete Encryption Integrity and Malleability Modules

Exercises all four concrete encryption security and counterexample modules on finite parameters:

* `CslibFrontier/Crypto/Computational/Encryption/PlaintextIntegrity/Concrete.lean`: query bounds
  and `Game.SuccWithin` transfer (`succWithin_ciGame_withinQueries`) on an identity cipher.
* `CslibFrontier/Crypto/Computational/Encryption/CompositionCounterexamples/Concrete.lean`:
  `tailFallback` `cpaGame` equivalence, `encForgeGame` `WithinQueries` transfer, `1`-query
  `prependFalseBitCIAdversary` break (`= 1`), `redundantTag` `WithinQueries` `EUFCMA` transfer and
  `1`-query `SUFCMA` break (`= 1`), and `encryptThenMAC` `redundantTag` `1`-query `CI` / `2`-query
  `CCA` breaks (`= 1`).
* `CslibFrontier/Crypto/Computational/Encryption/LinearChecksum/Concrete.lean`: `1`-query
  `prfChecksumCIAdversary` break (`= 1`) and `Game.WithinQueries` refutation using a `1`-bit
  parity checksum.
* `CslibFrontier/Crypto/Computational/Encryption/StreamMalleability/Concrete.lean`: `2`-query
  `prfCipherCCAAdversary` `CCA` / `1CCA` break (`= 1`), `Game.WithinQueries` refutation, and
  concrete `CPA` transfer (`indistinguishableWithin_cpaGame_prfCipher`).
-/

namespace CslibFrontierTests.Crypto.ConcreteIntegrityMalleability

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Minimal identity symmetric cipher (`n`-bit ciphertexts on `n`-bit plaintexts). -/
private noncomputable def idCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ msg _ ct hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

private theorem idCipher_ctLenLE (n : ℕ) : idCipher.CiphertextLengthLE n n := by
  intro _ _ msg hmsg ct hct
  change ct ∈ (ProbComp.eval (pure msg)).support at hct
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  exact hmsg.le

/-- Minimal length-preserving family `fun _ x => x`. -/
private def idFamily (_ x : List Bool) : List Bool := x

private theorem idFamily_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => idFamily p.1 p.2)
      (encProd encBits encBits) encBits := by
  dsimp [idFamily]
  polytime

private theorem idFamily_length (key query : List Bool) (h : query.length = key.length) :
    (idFamily key query).length = key.length :=
  h

private noncomputable def testPrfCipher : SymmetricCipher :=
  prfCipher idFamily idFamily_polyTime idFamily_length

/-- Minimal identity MAC (`2 * n`-bit tags on `2 * n`-bit messages). -/
private noncomputable def idMAC : MACScheme where
  msgLen n := 2 * n
  msgLen_polyTime := by fun_prop
  keyGen _ := pure []
  sign _ msg := pure msg
  verify _ msg tag := msg == tag
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ msg _ tag htag
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

private theorem idMAC_tagBound (n : ℕ) (sk : List Bool)
    (_ : sk ∈ (ProbComp.eval (idMAC.keyGen n)).support)
    (msg : List Bool) (hmsg : msg.length = idMAC.msgLen n)
    (tag : List Bool) (htag : tag ∈ (ProbComp.eval (idMAC.sign sk msg)).support) :
    tag.length ≤ 2 * n := by
  change tag ∈ (ProbComp.eval (pure msg)).support at htag
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
  subst htag
  exact hmsg.le

private theorem testPrfEtM_ctLenLE (n : ℕ) :
    (encryptThenMAC testPrfCipher idMAC.redundantTag
      (prfCipher_ciphertext_length idFamily idFamily_polyTime idFamily_length)).CiphertextLengthLE
      n (8 * n + 2) := by
  intro k hk msg hmsg ct hct
  simp only [encryptThenMAC, testPrfCipher, pmf_norm, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk hct
  obtain ⟨ke, hke, km, hkm, rfl⟩ := hk
  obtain ⟨c, hc, tag, htag, rfl⟩ := hct
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits] at hc htag
  change km ∈ (ProbComp.eval (idMAC.keyGen n)).support at hkm
  change tag ∈ (ProbComp.eval (idMAC.sign km c)).support at htag
  have hcLen := prfCipher_ciphertext_length idFamily idFamily_polyTime idFamily_length n ke hke msg
    hmsg c hc
  have htagLen := idMAC_tagBound n km hkm c hcLen tag htag
  simpa [length_encProd, encBits_apply] using show 2 * c.length + 1 + tag.length ≤ 8 * n + 2 by
    omega

/-- One-bit parity checksum for `LinearChecksum/Concrete`. -/
private def parity (m : List Bool) : List Bool :=
  [m.foldl xor false]

private theorem parity_polyTime : ComputableInPolyTime parity encBits encBits := by
  have hfold : ComputableInPolyTime (fun m : List Bool => m.foldl xor false) encBits encBool :=
    ComputableInPolyTime.bitsFoldlWithInput xor
      (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.const false)
  exact (ComputableInPolyTime.of_finite (fun b => [b])).comp hfold

private theorem parity_linear (m d : List Bool) (h : m.length = d.length) :
    parity (List.zipWith xor m d) = List.zipWith xor (parity m) (parity d) := by
  have hsum := (List.sum_add_sum_eq_sum_zipWith_of_length_eq m d h).symm
  simp only [List.sum_eq_foldl, Bool.add_eq_xor] at hsum
  exact congrArg (fun b => [b]) hsum

/-- `PlaintextIntegrity/Concrete`: conditional `succWithin_ciGame_of_reduction_le` step helper
and `succWithin_ciGame_of_concrete` on `idCipher`. -/
example (adversary : CIAdversary) (n q : ℕ) (hq : (adversary n []).IsQueryBounded q) :
    Game.succProbability (ProbComp.eval (idCipher.ciGame adversary n)) ≤
      1 + 1 + (q : ℝ≥0) / (2 : ℝ≥0) ^ n :=
  SymmetricCipher.succWithin_ciGame_of_reduction_le idCipher id (fun _ => q) idCipher_ctLenLE
    (fun m _ A => (A m []).IsQueryBounded q) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ _ hq' => hq')
    (fun _ _ _ _ => Game.succProbability_le_one _)
    (fun _ _ _ _ => Game.advantage_le_one _ _) n () adversary hq

example (E : SymmetricCipher) (εEF εCCA : ℕ → ℕ → ℝ≥0)
    (hEF : Game.SuccWithin (fun adversary n => ProbComp.eval (E.encForgeGame adversary n))
      Game.WithinQueries εEF)
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      Game.WithinQueries εCCA)
    (hEFNeg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εEF n (Q n)))
    (hCCANeg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εCCA n (Q n))) :
    E.CiphertextIntegrity :=
  SymmetricCipher.ciphertextIntegrity_of_concreteEncForge_indcca E εEF εCCA hEF hCCA hEFNeg hCCANeg

/-- `CompositionCounterexamples/Concrete`: `tailFallback` `1`-query `CI` break (`= 1`) and
concrete `Game.SuccWithin` refutation below `1 / 2`. -/
example :
    Game.succProbability (ProbComp.eval
      (idCipher.tailFallback.ciGame (SymmetricCipher.prependFalseBitCIAdversary false id) 2)) =
      1 ∧
    ¬ Game.SuccWithin
      (fun adversary n => ProbComp.eval (idCipher.tailFallback.ciGame adversary n))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨SymmetricCipher.succProbability_ciGame_tailFallback_eq_one idCipher false id 2
    (idCipher_ctLenLE 2),
   SymmetricCipher.not_succWithin_ciGame_tailFallback idCipher false id Game.WithinQueries
    (fun _ _ => (1 / 2 : ℝ≥0)) (idCipher_ctLenLE 2)
    (SymmetricCipher.isQueryBounded_prependFalseBitCIAdversary false id 2 []) (by norm_num)⟩

/-- `CompositionCounterexamples/Concrete`: `tailFallback` concrete `1CCA` separation bound on
`idCipher` at `n = 2`. -/
example :
    (1 : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval
        (idCipher.encForgeGame (SymmetricCipher.prependFalseBitCIAdversary false id) 2)) +
      Game.advantage
        (ProbComp.eval
          (idCipher.tailFallback.ccaGame (SymmetricCipher.tailFallbackCCAAdversary id) false 2))
        (ProbComp.eval
          (idCipher.tailFallback.ccaGame (SymmetricCipher.tailFallbackCCAAdversary id) true 2)) +
      Game.succProbability (ProbComp.eval
        (idCipher.encForgeGame (SymmetricCipher.prependFalseBitCIAdversary true id) 2)) :=
  SymmetricCipher.one_le_encForge_add_ccaAdvantage_tailFallback idCipher id (by decide)
    (idCipher_ctLenLE 2)

/-- `CompositionCounterexamples/Concrete`: `idMAC.redundantTag` `EUFCMA` concrete transfer
and `1`-query `SUFCMA` break (`= 1`) refuting `Game.SuccWithin` below `1 / 2`. -/
example :
    Game.SuccWithin (fun adversary n => ProbComp.eval (idMAC.redundantTag.eufCmaGame adversary
        n))
      Game.WithinQueries (fun _ _ => 2) ∧
    Game.succProbability (ProbComp.eval
      (idMAC.redundantTag.sufCmaGame (idMAC.redundantTagForger (fun n => 2 * n)) 2)) =
      1 ∧
    ¬ Game.SuccWithin
      (fun adversary n => ProbComp.eval (idMAC.redundantTag.sufCmaGame adversary n))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨(by simpa [mul_one] using MACScheme.succWithin_eufCmaGame_redundantTag_withinQueries idMAC
        (fun _ _ => 1) (fun _ _ _ _ => Game.succProbability_le_one _)),
   MACScheme.succProbability_sufCmaGame_redundantTag_eq_one idMAC (fun n => 2 * n) 2
    (idMAC_tagBound 2),
   MACScheme.not_succWithin_sufCmaGame_redundantTag idMAC (fun n => 2 * n) Game.WithinQueries
    (fun _ _ => (1 / 2 : ℝ≥0)) (idMAC_tagBound 2)
    (MACScheme.isQueryBounded_redundantTagForger idMAC (fun n => 2 * n) 2 []) (by norm_num)⟩

/-- `CompositionCounterexamples/Concrete`: `encryptThenMAC testPrfCipher idMAC.redundantTag`
`CI` and `CCA` concrete breaks (`= 1`) refuting `WithinQueries` below `1 / 2`. -/
example :
    ¬ Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((encryptThenMAC testPrfCipher idMAC.redundantTag
          (prfCipher_ciphertext_length idFamily idFamily_polyTime idFamily_length)).ciGame
          adversary n))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        ((encryptThenMAC testPrfCipher idMAC.redundantTag
          (prfCipher_ciphertext_length idFamily idFamily_polyTime idFamily_length)).ccaGame
          adversary false n))
      (fun adversary n => ProbComp.eval
        ((encryptThenMAC testPrfCipher idMAC.redundantTag
          (prfCipher_ciphertext_length idFamily idFamily_polyTime idFamily_length)).ccaGame
          adversary true n))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_succWithin_ciGame_encryptThenMAC_redundantTag testPrfCipher idMAC
    (prfCipher_ciphertext_length idFamily idFamily_polyTime idFamily_length) (fun n => 8 * n + 2)
    Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) (testPrfEtM_ctLenLE 2)
    (isQueryBounded_etmRedundantCIAdversary (fun n => 8 * n + 2) 2 []) (by norm_num),
   not_indistinguishableWithin_ccaGame_encryptThenMAC_redundantTag testPrfCipher idMAC
    (prfCipher_ciphertext_length idFamily idFamily_polyTime idFamily_length) (fun n => 8 * n + 2)
    Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) (by decide) (testPrfEtM_ctLenLE 2)
    (isQueryBounded_etmRedundantCCAAdversary (fun n => 8 * n + 2) 2 []) (by norm_num)⟩

/-- `LinearChecksum/Concrete`: `1`-query `prfChecksumCIAdversary` wins with probability `1` and
refutes `Game.SuccWithin` over `WithinQueries` below `1 / 2`. -/
example :
    Game.succProbability (ProbComp.eval
      ((prfChecksumCipher idFamily idFamily_polyTime idFamily_length parity parity_polyTime
        (fun _ => 1) (by fun_prop) (fun _ => rfl)).ciGame
        (prfChecksumCIAdversary (fun _ => 1) parity) 2)) = 1 ∧
    ¬ Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((prfChecksumCipher idFamily idFamily_polyTime idFamily_length parity parity_polyTime
          (fun _ => 1) (by fun_prop) (fun _ => rfl)).ciGame adversary n))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨succProbability_ciGame_prfChecksumCipher_eq_one idFamily idFamily_polyTime idFamily_length
    parity parity_polyTime (fun _ => 1) (by fun_prop) (fun _ => rfl) parity parity_linear
    (by decide),
   not_succWithin_ciGame_withinQueries_prfChecksumCipher idFamily idFamily_polyTime idFamily_length
    parity parity_polyTime (fun _ => 1) (by fun_prop) (fun _ => rfl) parity parity_linear
    (fun _ _ => (1 / 2 : ℝ≥0)) (n := 2) (q := 1) (by decide) (by decide) (by norm_num)⟩

/-- `StreamMalleability/Concrete`: `2`-query `prfCipherCCAAdversary` achieves `CCA` advantage `1`
and refutes `Game.IndistinguishableWithin` over `WithinQueries` below `1 / 2`, while
`indistinguishableWithin_cpaGame_prfCipher` transfers concrete `PRF` bounds to `CPA`. -/
example :
    Game.advantage
      (ProbComp.eval (testPrfCipher.ccaGame prfCipherCCAAdversary false 2))
      (ProbComp.eval (testPrfCipher.ccaGame prfCipherCCAAdversary true 2)) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (testPrfCipher.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (testPrfCipher.ccaGame adversary true n))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (testPrfCipher.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (testPrfCipher.cpaGame adversary true n))
      (fun n (_ : Unit) A => (A n []).IsQueryBounded 2)
      (fun n _ => 2 * 1 + 2 * (2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) :=
  ⟨advantage_ccaGame_prfCipher_eq_one idFamily idFamily_polyTime idFamily_length (by decide),
   not_indistinguishableWithin_ccaGame_withinQueries_prfCipher idFamily idFamily_polyTime
    idFamily_length (fun _ _ => (1 / 2 : ℝ≥0)) (n := 2) (q := 2) (by decide) (by decide)
    (by norm_num),
   indistinguishableWithin_cpaGame_prfCipher_of_reduction_le idFamily idFamily_polyTime
    idFamily_length (fun _ => 2) (fun n (_ : Unit) A => (A n []).IsQueryBounded 2) (fun _ _ => 1)
    (fun _ _ _ hq => hq) (fun _ _ _ _ _ => Game.advantage_le_one _ _)⟩

end CslibFrontierTests.Crypto.ConcreteIntegrityMalleability
