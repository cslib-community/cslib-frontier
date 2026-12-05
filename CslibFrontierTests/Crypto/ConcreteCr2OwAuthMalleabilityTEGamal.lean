/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.CollisionResistantToOneWay.Concrete
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Concrete
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamalConcrete
public import CslibFrontier.Languages.Probabilistic.Basic
public import Cslib.Crypto.Negligible
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fin.VecNotation

/-!
# Concrete Bounds for CR-to-OWF, Authenticated Malleability, and Threshold ElGamal

Integration and concrete-parameter checks for:
* `CslibFrontier/Crypto/Computational/CollisionResistantToOneWay/Concrete.lean`:
  `WithinPolyClock` CR → OWF reduction (`succWithin_inversionGame_keyDigest_of_withinPolyClock`),
  length-compression collision existence (`exists_isCollision_of_length_lt`), and unconditional
  `WithinPolyClock` collision breaks via both `not_succWithin_collisionGame_of_inverter` and
  `not_succWithin_collisionGame_of_preimageInverter` on `constZeroHash`.
* `CslibFrontier/Crypto/Computational/Encryption/Authenticated/Concrete.lean`:
  query-bounded and `IsOraclePPT` `maul` breaks on `tagEchoCipher` (`not_succWithin_ciGame_of_maul`,
  `not_indistinguishableWithin_ccaGame_of_maul`,
  `not_indistinguishableWithin_ccaOneTimeGame_of_maul`), zero-advantage constant mauler
  (`advantage_ccaGame_constMaul_eq_zero`), and Boneh–Shoup `constForgeExtension` separation
  (`eval_ccaGame_constForgeExtension`, `eval_ccaOneTimeGame_constForgeExtension`,
  `not_oneTimeCiphertextIntegrity_constForgeExtension`).
* `CslibFrontier/Crypto/Protocols/SecretSharing/ThresholdElGamalConcrete.lean`:
  `(1, 3)` `ZMod 11` DKG privacy (`indistinguishableWithin_dkgTranscript`,
  `indistinguishableWithin_dkgCondShares`) vs. `10 / 11` authorized reconstruction break
  (`not_indistinguishableWithin_dkgTranscript_of_authorized`), `(23, 11, 2)` `schnorrGroups`
  `sampleExp` strict-PPT DDH bound (`advantage_thresholdElGamalMsgCPAGame_le_ddh_add`,
  `isPPT_thresholdToElGamalAdversary`, `DDH.thresholdElGamalCPA`), and `10 / 11` randomized
  corrupt-share fault disagreement rate (`succProbability_thresholdDecryptRandomFaultGame_eq`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteCr2OwAuthMalleabilityTEGamal

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### 1. Collision-Resistant to One-Way Concrete Tests -/

section CrToOwfTests

open Cslib.Crypto.CollisionResistantToOneWay

/-- Constant-zero keyed hash mapping `(k, _)` to `List.replicate k.length false`. -/
def constZeroHash (k _ : List Bool) : List Bool :=
  List.replicate k.length false

/-- `constZeroHash` outputs a digest of length `k.length`. -/
theorem constZeroHash_length (k msg : List Bool) : (constZeroHash k msg).length = k.length :=
  List.length_replicate

/-- `constZeroHash` is computable in polynomial time. -/
theorem computableInPolyTime_constZeroHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constZeroHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold constZeroHash
  polytime

/-- Deterministic inverter for `keyDigest constZeroHash`: echoes the prefix key `y.take (m / 3)`
and pads with `2 * (m / 3) + m % 3` `false` bits. -/
noncomputable def constZeroKeyDigestInverter : Inverter :=
  fun m digest => pure (digest.take (m / 3) ++ List.replicate (2 * (m / 3) + m % 3) false)

private theorem isPPT_constZeroKeyDigestInverter : IsPPT encBits constZeroKeyDigestInverter := by
  unfold constZeroKeyDigestInverter
  ppt

/-- Constant-zero `2`-bit solver used by `preimageCollisionFinder`. -/
noncomputable def constZeroPreimageSolve : List Bool → List Bool → ProbComp (List Bool) :=
  fun _ _ => pure (List.replicate 2 false)

private theorem isPPT_preimageCollisionFinder_constZero :
    IsPPT (encProd encBits encBits)
      (preimageCollisionFinder constZeroHash 2 constZeroPreimageSolve) := by
  unfold preimageCollisionFinder constZeroPreimageSolve
  ppt

/-- `constZeroHash` admits a `(2 → 1)`-bit length-compression collision on `k = [false, true]`. -/
example : ∃ x₁ x₂ : List Bool, x₁.length = 3 ∧ x₂.length = 3 ∧
    isCollision constZeroHash (fun _ _ => true) 2 [false, true] x₁ x₂ = true :=
  exists_isCollision_of_length_lt constZeroHash 2 3 2 [false, true] (by decide)
    fun _ _ => constZeroHash_length [false, true] _

/-- Unconditional generic CR-to-OWF `WithinPolyClock` transfer for any polynomial-time key-length
hash family `H`. -/
theorem withinPolyClock_cr_to_owf_transfer {H : List Bool → List Bool → List Bool}
    (hLen : ∀ key message : List Bool, (H key message).length = key.length)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {δc : ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinPolyClock (encProd encBits encBits)) (fun n _ => δc n)) :
    Game.SuccWithin
      (fun inv m => ProbComp.eval (inversionGame (keyDigest H) inv m))
      (WithinPolyClock encBits)
      (fun m _ => δc (m / 3) + (1 / 2 : ℝ≥0) ^ (m / 3)) :=
  succWithin_inversionGame_keyDigest_of_withinPolyClock hLen hH hCR

/-- Exact probability `1` inversion of `keyDigest constZeroHash` at length `3 * 1 + 0 = 3`,
refuting `Game.SuccWithin` for `collisionGame constZeroHash` at threshold `ε = 1 / 4` under
`WithinPolyClock`. -/
theorem not_withinPolyClock_collisionGame_constZeroHash :
    ¬ Game.SuccWithin
        (fun A m =>
          ProbComp.eval (collisionGame constZeroHash (fun _ _ => true) A m))
        (WithinPolyClock (encProd encBits encBits)) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hlen : ∀ k msg : List Bool, (constZeroHash k msg).length = k.length := constZeroHash_length
  obtain ⟨cd, hcd⟩ := exists_withinPolyClock_of_isPPT
    (isPPT_finder computableInPolyTime_constZeroHash isPPT_constZeroKeyDigestInverter 0)
  have hInvProb : Game.succProbability
      (ProbComp.eval
        (inversionGame (keyDigest constZeroHash) constZeroKeyDigestInverter 3)) = 1 := by
    rw [inversionGame, Game.succProbability]
    have hpure : ProbComp.eval
        (inversionExperiment (BitString.sampleList 3) (keyDigest constZeroHash)
          (constZeroKeyDigestInverter 3)) = PMF.pure true := by
      rw [inversionExperiment, ProbComp.eval_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
      rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff] at hx
      obtain ⟨b, -, rfl⟩ := hx
      have hdiv : 3 / 3 = 1 := rfl
      have hrem : 2 * (3 / 3) + 3 % 3 = 2 := rfl
      simp [constZeroKeyDigestInverter, ProbComp.eval_pure, keyDigest, constZeroHash, hdiv, hrem]
    simp only [hpure, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  refine not_succWithin_collisionGame_of_inverter hlen (n := 1) (r := 0) (by decide : 0 < 3)
    (hcd 1) ?_
  simpa using (by rw [hInvProb]; norm_num : (1 / 4 : ℝ≥0) + (1 / 2 : ℝ≥0) ^ 1 <
    Game.succProbability (ProbComp.eval
      (inversionGame (keyDigest constZeroHash) constZeroKeyDigestInverter (3 * 1 + 0))))

/-- Unconditional refutation of `Game.SuccWithin` for `collisionGame constZeroHash` at threshold
`ε = 1 / 4` via `preimageCollisionFinder`. -/
theorem not_withinPolyClock_preimage_constZeroHash :
    ¬ Game.SuccWithin
        (fun A m =>
          ProbComp.eval (collisionGame constZeroHash (fun _ _ => true) A m))
        (WithinPolyClock (encProd encBits encBits)) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  let cod : List Bool → Finset (List Bool) := fun k => {List.replicate k.length false}
  obtain ⟨cd, hcd⟩ := exists_withinPolyClock_of_isPPT isPPT_preimageCollisionFinder_constZero
  refine not_succWithin_collisionGame_of_preimageInverter constZeroHash (n := 1) (lenIn := 2)
    (M := 1) (res := cd) cod (fun k _ x _ => by simp [cod, constZeroHash])
    (fun k _ => by simp [cod]) constZeroPreimageSolve (hcd 1) ?_
  have hpure : ProbComp.eval (do
      let k ← BitString.sampleList 1
      let x ← BitString.sampleList 2
      let y ← constZeroPreimageSolve k (constZeroHash k x)
      return (y.length == 2) && (constZeroHash k y == constZeroHash k x)) = PMF.pure true := by
    simp only [ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    simp [constZeroPreimageSolve, constZeroHash]
  simp only [hpure, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  norm_num

end CrToOwfTests

/-! ### 2. Authenticated Encryption Malleability & `constForgeExtension` Tests -/

section AuthenticatedConcreteTests

open Cslib.Crypto.SymmetricCipher

/-- Deterministic unauthenticated cipher tagging each plaintext with a leading `false` bit that
`decrypt` ignores, witnessing strict ciphertext malleability with polynomial-time verification. -/
noncomputable def tagEchoCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure (false :: msg)
  decrypt _ _ ct := if ct.isEmpty then none else some ct.tail
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ msg _ ct hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

/-- Polynomial-time ciphertext mauler flipping the ignored leading tag bit. -/
def flipHeadMaul (_ : ℕ) (ct : List Bool) : List Bool :=
  (ct.take 1).map not ++ ct.drop 1

/-- `flipHeadMaul` is computable in polynomial time. -/
theorem computableInPolyTime_flipHeadMaul :
    ComputableInPolyTime (fun p : ℕ × List Bool => flipHeadMaul p.1 p.2)
      (encProd encUnary encBits) encBits := by
  unfold flipHeadMaul
  polytime

/-- Constant mauler replacing the tag with `true` and zeroing the `n`-bit body, decrypting to
`List.replicate n false` for every freshly encrypted challenge ciphertext. -/
def constTagZeroMaul (n : ℕ) (_ : List Bool) : List Bool :=
  true :: List.replicate n false

/-- Concrete zero advantage of `constTagZeroMaul` in `tagEchoCipher.ccaGame` at parameter `2`. -/
example :
    Game.advantage
      (ProbComp.eval
        (tagEchoCipher.ccaGame (maulCCAAdversary constTagZeroMaul false (fun n => n + 1)) false 2))
      (ProbComp.eval
        (tagEchoCipher.ccaGame (maulCCAAdversary constTagZeroMaul false (fun n => n + 1)) true 2)) =
      0 :=
  tagEchoCipher.advantage_ccaGame_constMaul_eq_zero false (fun n => n + 1) 2
    (fun _ _ msg hlen ct hct => by
      simp only [tagEchoCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct
      simp [hlen])
    (fun bit k _ ct hct => by
      simp only [tagEchoCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct
      simp [constTagZeroMaul, tagEchoCipher])

/-- Unconditional malleability breaks across `CI`, `OneTimeCI`, `IND-CCA`, and `OneTimeINDCCA`
for `tagEchoCipher` under `Game.WithinQueries` (`1` query) and `WithinEncDecQueries (1, 1)` at
`ε = 1 / 2`. -/
theorem tagEchoCipher_malleability_breaks :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (tagEchoCipher.ciGame A n))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (tagEchoCipher.ciOneTimeGame A n))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (tagEchoCipher.ccaGame A false n))
        (fun A n => ProbComp.eval (tagEchoCipher.ccaGame A true n))
        WithinEncDecQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (tagEchoCipher.ccaOneTimeGame A false n))
        (fun A n => ProbComp.eval (tagEchoCipher.ccaOneTimeGame A true n))
        WithinEncDecQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hct : tagEchoCipher.CiphertextLengthLE 2 3 := fun _ _ msg hlen ct hct => by
    simp only [tagEchoCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [hlen]
  have hmaul : ∀ k ∈ (ProbComp.eval (tagEchoCipher.keyGen 2)).support,
      ∀ msg : List Bool,
        ∀ ct ∈ (ProbComp.eval (tagEchoCipher.encrypt 2 k msg)).support,
          flipHeadMaul 2 ct ≠ ct ∧ tagEchoCipher.decrypt 2 k (flipHeadMaul 2 ct) = some msg := by
    intro k _ msg ct hct
    simp only [tagEchoCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [flipHeadMaul, tagEchoCipher]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tagEchoCipher.not_succWithin_ciGame_of_maul (bit := false) (ctBound := fun n => n + 1)
      (n := 2) (res := 1) (by norm_num : (1 / 2 : ℝ≥0) < 1)
      (withinQueries_maulCIAdversary flipHeadMaul false (fun n => n + 1) 2)
      hct fun k hk ct hct =>
        ⟨(hmaul k hk _ ct hct).1, by simp [(hmaul k hk _ ct hct).2]⟩
  · exact tagEchoCipher.not_succWithin_ciOneTimeGame_of_maul (bit := false)
      (ctBound := fun n => n + 1) (n := 2) (res := 1) (by norm_num : (1 / 2 : ℝ≥0) < 1)
      (withinQueries_maulCIAdversary flipHeadMaul false (fun n => n + 1) 2)
      hct fun k hk ct hct =>
        ⟨(hmaul k hk _ ct hct).1, by simp [(hmaul k hk _ ct hct).2]⟩
  · exact tagEchoCipher.not_indistinguishableWithin_ccaGame_of_maul (target := true)
      (ctBound := fun n => n + 1) (n := 2) (res := (1, 1)) (by decide)
      (by norm_num : (1 / 2 : ℝ≥0) < 1)
      (withinEncDecQueries_maulCCAAdversary flipHeadMaul true (fun n => n + 1) 2)
      hct fun bit k hk ct hct => hmaul k hk _ ct hct
  · exact tagEchoCipher.not_indistinguishableWithin_ccaOneTimeGame_of_maul (target := true)
      (ctBound := fun n => n + 1) (n := 2) (res := (1, 1)) (by decide)
      (by norm_num : (1 / 2 : ℝ≥0) < 1)
      (withinEncDecQueries_maulCCAAdversary flipHeadMaul true (fun n => n + 1) 2)
      hct fun bit k hk ct hct => hmaul k hk _ ct hct

/-- Certified `IsOraclePPT` runtime certificates for `maulCIAdversary`, `maulCCAAdversary`, and
`simConstForgeCCA`, together with unconditional Boneh–Shoup §9.2.1 `constForgeExtension` checks. -/
theorem constForgeExtension_and_ppt_checks {E : SymmetricCipher} (hCCA : E.INDCCA)
    (h1CCA : E.OneTimeINDCCA) :
    IsOraclePPT encBits (maulCIAdversary flipHeadMaul false (fun n => n + 1)) ∧
    IsOraclePPT encBool (maulCCAAdversary flipHeadMaul true (fun n => n + 1)) ∧
    (constForgeExtension E).INDCCA ∧
    (constForgeExtension E).OneTimeINDCCA ∧
    ¬ (constForgeExtension E).OneTimeCiphertextIntegrity := by
  have ⟨tci, htci, hcompCI⟩ := computesOracleInTime_maulCIAdversary
    computableInPolyTime_flipHeadMaul false
    (by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary)
  have ⟨tcca, htcca, hcompCCA⟩ := computesOracleInTime_maulCCAAdversary
    computableInPolyTime_flipHeadMaul true
    (by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary)
  exact ⟨isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mpr ⟨tci, htci, hcompCI⟩,
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mpr ⟨tcca, htcca, hcompCCA⟩,
    INDCCA.constForgeExtension hCCA,
    OneTimeINDCCA.constForgeExtension h1CCA,
    not_oneTimeCiphertextIntegrity_constForgeExtension E⟩

/-- Exact concrete `eval_ccaGame_constForgeExtension` and `eval_ccaOneTimeGame_constForgeExtension`
equalities instantiated on `tagEchoCipher` with `maulCCAAdversary flipHeadMaul true`. -/
example (bit : Bool) :
    ProbComp.eval ((constForgeExtension tagEchoCipher).ccaGame
        (maulCCAAdversary flipHeadMaul true (fun n => n + 1)) bit 2) =
      ProbComp.eval (tagEchoCipher.ccaGame
        (simConstForgeCCA false (fun n => n + 1) (fun _ ct => ct.length + 1)
          (maulCCAAdversary flipHeadMaul true (fun n => n + 1))) bit 2) ∧
    ProbComp.eval ((constForgeExtension tagEchoCipher).ccaOneTimeGame
        (maulCCAAdversary flipHeadMaul true (fun n => n + 1)) bit 2) =
      ProbComp.eval (tagEchoCipher.ccaOneTimeGame
        (simConstForgeCCA true (fun n => n + 1) (fun _ ct => ct.length + 1)
          (maulCCAAdversary flipHeadMaul true (fun n => n + 1))) bit 2) := by
  have hct : tagEchoCipher.CiphertextLengthLE 2 3 := fun _ _ msg hlen ct hct => by
    simp only [tagEchoCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [hlen]
  have hdec : ∀ k ∈ (ProbComp.eval (tagEchoCipher.keyGen 2)).support,
      ∀ ct, (encSilentOption encBits (tagEchoCipher.decrypt 2 k ct)).length ≤ ct.length + 1 := by
    intro _ _ ct
    cases ct with
    | nil => simp [tagEchoCipher, encSilentOption]
    | cons _ _ => simp [tagEchoCipher, encSilentOption]
  exact ⟨tagEchoCipher.eval_ccaGame_constForgeExtension (fun n => n + 1) (fun _ ct => ct.length + 1)
      (maulCCAAdversary flipHeadMaul true (fun n => n + 1)) bit 2 hct hdec,
    tagEchoCipher.eval_ccaOneTimeGame_constForgeExtension (fun n => n + 1)
      (fun _ ct => ct.length + 1) (maulCCAAdversary flipHeadMaul true (fun n => n + 1)) bit 2 hct
      hdec⟩

end AuthenticatedConcreteTests

/-! ### 3. Multi-Dealer DKG & Threshold ElGamal Concrete Tests -/

section ThresholdElGamalConcreteTests

open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

/-- Primality witness for `11`. -/
instance factPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- `(1, 3)` Shamir parameters over `ZMod q` with evaluation points `1, 2, 3` (`3 < q`). -/
@[expose] def paramsOfPrime (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 < q) :
    Shamir.Params (ZMod q) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ℕ)
  point_injective i j hij := by
    have hi : i.val + 1 < q := by omega
    have hj : j.val + 1 < q := by omega
    have hv := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext (by omega)
  point_nonzero i h := by
    have hi : i.val + 1 < q := by omega
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero] at hv
    omega

/-- `(1, 3)` Shamir parameters over `ZMod 11` with evaluation points `1, 2, 3`. -/
@[expose] def params11 : Shamir.Params (ZMod 11) (Fin 3) := paramsOfPrime 11 (by decide)

/-- Concrete Schnorr group `(23, 11, 2)` description. -/
@[expose] def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Concrete `0`-error privacy and `10 / 11` authorized reconstruction break for `(1, 3)` DKG over
`ZMod 11`. -/
theorem dkg_privacy_and_authorized_break :
    Game.IndistinguishableWithin
      (fun A n => dkgRealTranscriptGame params11 (Finset.univ : Finset (Fin 3)) (0 : Fin 3)
        (fun _ => (0 : ZMod 11)) (fun _ => ![(0 : ZMod 11)]) A n)
      (dkgIdealTranscriptGame (F := ZMod 11) (Party := Fin 3))
      (fun _ (_ : Unit) A => A.coalition.card ≤ params11.threshold) (fun _ _ => 0) ∧
    Game.succProbability
        (dkgIdealTranscriptGame
          (dkgReconstructDistinguisher params11 ({0, 2} : Finset (Fin 3))) 0) = (11 : ℝ≥0)⁻¹ ∧
    ¬ Game.IndistinguishableWithin
        (fun A n => dkgRealTranscriptGame params11 (Finset.univ : Finset (Fin 3)) (0 : Fin 3)
          (fun _ => (0 : ZMod 11)) (fun _ => ![(0 : ZMod 11)]) A n)
        (dkgIdealTranscriptGame (F := ZMod 11) (Party := Fin 3))
        (fun _ (_ : Unit) A => A.coalition = ({0, 2} : Finset (Fin 3)))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpriv := indistinguishableWithin_dkgTranscript params11 (Finset.univ : Finset (Fin 3))
    (Finset.mem_univ (0 : Fin 3)) (fun _ => (0 : ZMod 11)) (fun _ => ![(0 : ZMod 11)])
    (Resource := Unit) (Within := fun _ _ A => A.coalition.card ≤ params11.threshold)
    fun _ _ _ h => h
  have hideal : Game.succProbability
      (dkgIdealTranscriptGame
        (dkgReconstructDistinguisher params11 ({0, 2} : Finset (Fin 3))) 0) = (11 : ℝ≥0)⁻¹ := by
    simpa [ZMod.card] using
      succProbability_dkgIdealTranscriptGame_reconstruct params11 ({0, 2} : Finset (Fin 3)) 0
  have hauth : Shamir.authorized params11 ({0, 2} : Finset (Fin 3)) := by
    rw [Shamir.authorized, show params11.threshold = 1 from rfl]
    decide
  have hlt : (1 / 2 : ℝ≥0) < 1 - (Fintype.card (ZMod 11) : ℝ≥0)⁻¹ := by
    rw [ZMod.card]
    exact lt_tsub_iff_right.mpr (by norm_num)
  have hbrk := not_indistinguishableWithin_dkgTranscript_of_authorized params11
    (Within := fun _ (_ : Unit) A => A.coalition = ({0, 2} : Finset (Fin 3)))
    (Finset.univ : Finset (Fin 3)) (Finset.mem_univ (0 : Fin 3)) (fun _ => (0 : ZMod 11))
    (fun _ => ![(0 : ZMod 11)]) hauth (n := 0) (res := ()) hlt rfl
  exact ⟨hpriv, hideal, hbrk⟩

/-- Concrete PPT threshold adversary always proposing `(false, true)` and outputting `false`. -/
noncomputable def constThresholdAdv : ThresholdElGamalAdversary Bool where
  choose _ _ _ := pure ((false, true), [])
  guess _ _ _ := pure false

private theorem isPPT_constThresholdAdv : constThresholdAdv.IsPPT encBool :=
  ⟨by unfold constThresholdAdv; ppt, by unfold constThresholdAdv; ppt⟩

/-- Explicit equivalence `Fin ({0} : Finset (Fin 3)).card ≃ ↥({0} : Finset (Fin 3))`. -/
def singletonEquiv : Fin ({0} : Finset (Fin 3)).card ≃ ↥({0} : Finset (Fin 3)) where
  toFun _ := ⟨0, by decide⟩
  invFun _ := ⟨0, by decide⟩
  left_inv x := Fin.ext (by
    have hc : ({0} : Finset (Fin 3)).card = 1 := by decide
    have hx := x.isLt
    omega)
  right_inv x := Subtype.ext (by
    have hx := x.property
    simp only [Finset.mem_singleton] at hx
    exact hx.symm)

/-- Unconditional concrete DDH + `sampleExp` bound for `constThresholdAdv` over `schnorrGroups` on
`(23, 11, 2)` and coalition `{0}`, plus conditional `DDH.thresholdElGamalCPA` transfer. -/
theorem thresholdElGamal_concrete_and_asymptotic_checks {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hDDH : F.DDH (fun m => PMF.pure (d m)))
    (params : ∀ n, Shamir.Params (ZMod (F.order (d n))) (Fin 3))
    (hT : ∀ n, ({0} : Finset (Fin 3)).card ≤ (params n).threshold) :
    (thresholdToElGamalAdversary schnorrGroups (fun _ => d23) (fun _ => 1) constThresholdAdv).IsPPT
      encBool ∧
    Negligible (fun n => Game.advantage
      (thresholdElGamalMsgCPAGame F (fun _ _ _ _ => true) F.encodeBit d params Finset.univ
        (0 : Fin 3) (fun _ _ => 0) (fun _n _ => fun _ => 0) ({0} : Finset (Fin 3))
        singletonEquiv constThresholdAdv false n)
      (thresholdElGamalMsgCPAGame F (fun _ _ _ _ => true) F.encodeBit d params Finset.univ
        (0 : Fin 3) (fun _ _ => 0) (fun _n _ => fun _ => 0) ({0} : Finset (Fin 3))
        singletonEquiv constThresholdAdv true n)) := by
  have hppt := isPPT_thresholdToElGamalAdversary (ComputableInPolyTime.const d23)
    (ComputableInPolyTime.const 1) isPPT_constThresholdAdv
  have hasymp := DDH.thresholdElGamalCPA hDDH (ComputableInPolyTime.const true)
    F.admitsGroupElements_encodeBit F.computableInPolyTime_encodeBit hd params Finset.univ
    (Finset.mem_univ (0 : Fin 3)) (fun _ _ => 0) (fun _ _ => fun _ => 0) ({0} : Finset (Fin 3))
    hT singletonEquiv isPPT_constThresholdAdv
  exact ⟨hppt, hasymp⟩

/-- Unconditional finite-`n` `advantage_thresholdElGamalMsgCPAGame_le_ddh_add` instantiation on
`schnorrGroups` (`d23`) without any DDH assumption, together with `10 / 11` authorized threshold
decryption and randomized additive share-fault disagreement checks. -/
theorem thresholdDecrypt_concrete_bounds (n : ℕ) :
    let _ : Fact (Nat.Prime (schnorrGroups.order d23)) := ⟨schnorrGroups.prime_order d23⟩
    let pSchnorr : Shamir.Params (ZMod (schnorrGroups.order d23)) (Fin 3) :=
      paramsOfPrime (schnorrGroups.order d23)
        (Nat.lt_of_lt_of_eq (by decide : 3 < 11) (rfl : 11 = schnorrGroups.order d23))
    let B := thresholdToElGamalAdversary schnorrGroups (fun _ => d23) (fun _ => 1) constThresholdAdv
    let setup := fun _ : ℕ => PMF.pure d23
    Game.advantage
        (thresholdElGamalMsgCPAGame schnorrGroups (fun _ _ _ _ => true) schnorrGroups.encodeBit
          (fun _ => d23) (fun _ => pSchnorr) Finset.univ (0 : Fin 3) (fun _ _ => 0)
          (fun _ _ => ![0]) ({0} : Finset (Fin 3)) singletonEquiv constThresholdAdv false n)
        (thresholdElGamalMsgCPAGame schnorrGroups (fun _ _ _ _ => true) schnorrGroups.encodeBit
          (fun _ => d23) (fun _ => pSchnorr) Finset.univ (0 : Fin 3) (fun _ _ => 0)
          (fun _ _ => ![0]) ({0} : Finset (Fin 3)) singletonEquiv constThresholdAdv true n) ≤
      Game.advantage
          (schnorrGroups.ddhRealGame setup
            (schnorrGroups.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true)
              schnorrGroups.encodeBit B false) n)
          (schnorrGroups.ddhRandomGame setup
            (schnorrGroups.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true)
              schnorrGroups.encodeBit B false) n) +
        Game.advantage
          (schnorrGroups.ddhRealGame setup
            (schnorrGroups.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true)
              schnorrGroups.encodeBit B true) n)
          (schnorrGroups.ddhRandomGame setup
            (schnorrGroups.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true)
              schnorrGroups.encodeBit B true) n) +
        2 * (({0} : Finset (Fin 3)).card : ℝ≥0) / 2 ^ n ∧
    ¬ Game.IndistinguishableWithin
        (fun D _ => thresholdDecryptGame params11 (Finset.univ : Finset (Fin 3))
          (fun _ => (2 : ZMod 11)) (fun _ => ![(3 : ZMod 11)]) (4 : ZMod 11) (3 : ZMod 11)
          (5 : ZMod 11) D)
        (fun D _ => thresholdDecryptGame params11 (Finset.univ : Finset (Fin 3))
          (fun _ => (2 : ZMod 11)) (fun _ => ![(3 : ZMod 11)]) (4 : ZMod 11) (9 : ZMod 11)
          (5 : ZMod 11) D)
        (fun _ (_ : Unit) D =>
          D = thresholdDecryptCorrectDistinguisher params11 ({0, 2} : Finset (Fin 3)) (9 : ZMod 11))
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Game.succProbability (thresholdDecryptRandomFaultGame params11 ![(3 : ZMod 11)] (2 : ZMod 11)
      (4 : ZMod 11) (9 : ZMod 11) (5 : ZMod 11) ({0, 2} : Finset (Fin 3)) ⟨0, by decide⟩) =
      10 / 11 := by
  intro _ pSchnorr B setup
  have hauth11 : Shamir.authorized params11 ({0, 2} : Finset (Fin 3)) := by
    rw [Shamir.authorized, show params11.threshold = 1 from rfl]
    decide
  have hcpa := advantage_thresholdElGamalMsgCPAGame_le_ddh_add schnorrGroups (fun _ _ _ _ => true)
    schnorrGroups.encodeBit (fun _ => d23) (fun _ => pSchnorr) Finset.univ
    (Finset.mem_univ (0 : Fin 3)) (fun _ _ => 0) (fun _ _ => ![0]) ({0} : Finset (Fin 3))
    (fun _ => by rw [Shamir.Params.threshold]; decide) singletonEquiv
    schnorrGroups.admitsGroupElements_encodeBit constThresholdAdv n
  have hdecBrk := not_indistinguishableWithin_thresholdDecrypt_of_authorized params11
    (Within := fun _ (_ : Unit) D =>
      D = thresholdDecryptCorrectDistinguisher params11 ({0, 2} : Finset (Fin 3)) (9 : ZMod 11))
    (Finset.univ : Finset (Fin 3)) (fun _ => (2 : ZMod 11)) (fun _ => ![(3 : ZMod 11)])
    (4 : ZMod 11) (3 : ZMod 11) (9 : ZMod 11) (by decide) (5 : ZMod 11) hauth11
    (n := 0) (res := ()) (by norm_num : (1 / 2 : ℝ≥0) < 1) rfl
  have hfault := succProbability_thresholdDecryptRandomFaultGame_eq params11 ![(3 : ZMod 11)]
    (2 : ZMod 11) (4 : ZMod 11) (9 : ZMod 11) (5 : ZMod 11) (by decide) (by decide) hauth11
    ⟨0, by decide⟩
  rw [ZMod.card] at hfault
  exact ⟨hcpa, hdecBrk, hfault.trans (eq_tsub_of_add_eq (by norm_num)).symm⟩

end ThresholdElGamalConcreteTests

end CslibFrontierTests.Crypto.ConcreteCr2OwAuthMalleabilityTEGamal
