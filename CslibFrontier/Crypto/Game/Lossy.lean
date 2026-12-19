/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lossy and tight security reductions

This module formalizes four game-level cryptographic reduction frameworks that avoid or make
explicit security-loss factors across hybrid steps:

1. **Lossy trapdoor functions** (`LossyTrapdoorFunction`, after C. Peikert and B. Waters,
   *Lossy Trapdoor Functions and Their Applications*, STOC 2008; locator not verified against
   primary PDF): a function family with an injective key branch admitting trapdoor inversion and a
   lossy key branch whose image cardinality is bounded by `lossyImageBound`. Combining a lossy key
   with any two-universal hash family ([CarterWegman1979]) yields conditional leftover-hash
   extraction (`dist_lossyEvalHashJoint_le`, `LossyTrapdoorFunction.dist_lossy_eval_hash_le`) via
   `Cslib.Probability.IsTwoUniversal.leftover_hash_conditional`.
2. **Tight instantiations from any `LossyTrapdoorFunction`** (concrete one-instance bounds without
   efficiency certificates):
   * **IND-CPA public-key encryption** (`ltdfKeyGen`, `ltdfEncrypt`, `ltdfDecrypt`,
     `ltdfIndCpaGame`): perfect decryption correctness on supported injective keys
     (`ltdfDecrypt_ltdfEncrypt_of_mem_support`, `pr_ltdfDecrypt_ltdfEncrypt_eq_one`) and a tight
     reduction to injective-vs-lossy key indistinguishability with factor `2` and additive
     extraction error `√(|M| · L / |X|)` (`ltdfIndCpa_advantage_le`), using
     `Game.advantage_le_two_mul_uniform_bool_xor`.
   * **Statistically hiding, computationally binding commitments** (`ltdfCommit`,
     `ltdfCommitVerify`, `ltdfCommitHidingGame`, `ltdfCommitBindingGame`): unconditional
     statistical hiding `≤ √(|M| · L / |X|)` against arbitrary (unbounded) receivers on lossy keys
     (`ltdfCommitHiding_advantage_le`) and an exact 1-to-1 binding reduction to key
     indistinguishability (`ltdfCommitBinding_succProbability_eq`).
3. **Lossy identification, random self-reducibility, and adaptive-to-selective guessing**:
   * `LossyIdentification` (after M. Abdalla, P.-A. Fouque, V. Lyubashevsky, and M. Tibouchi,
     *Tightly-Secure Signatures from Lossy Identification Schemes*, EUROCRYPT 2012; locator not
     verified against primary PDF): tight direct-impersonation soundness without rewinding loss
     (`LossyIdentification.succProbability_impersonationGame_le`), with a challenge-counting
     specialization (`LossyIdentification.ofCardBound`,
     `LossyIdentification.succProbability_impersonationGame_ofCardBound_le`).
   * `RandomSelfReducible` and `RandomSelfReducibleSearch`: exact 1-to-1 tight multi-instance to
     single-instance decisional reduction (`RandomSelfReducible.advantage_multiGame_eq`) and
     search rerandomization (`RandomSelfReducibleSearch.succProbability_searchGame_le`,
     `RandomSelfReducibleSearch.succProbability_worstCase_le`).
   * `AdaptiveToSelective`: exact complexity-leveraging equalities with loss `|Tag|` for adaptive
     search/winning games (`AdaptiveToSelective.succProbability_adaptiveGame_eq`) and distinguishing
     games (`AdaptiveToSelective.advantage_adaptiveGame_guess_eq`,
     `AdaptiveToSelective.advantage_adaptiveGame_coin_eq`,
     `AdaptiveToSelective.guessingAdvantage_adaptiveGame_eq`).
4. **Finite non-vacuity and negative attack witnesses**: concrete finite instantiations for every
   framework (including non-trivial `< 1` lossy extraction and soundness bounds) together with
   explicit attacks showing advantage `1` when lossiness fails
   (`nonLossyLtdf_indCpa_advantage_eq_one`, `nonLossyLtdf_commitHiding_advantage_eq_one`) and
   decryption/binding failure when injectivity fails (`nonInjective_decrypt_failure_prob`,
   `nonInjective_commitBinding_succProbability_eq_one`).

All theorems here are concrete distributional bounds at fixed parameters; they do not certify
uniform PPT complexity of the constructed reductions.

## Main definitions

* `Cslib.Crypto.LossyTrapdoorFunction`: injective/lossy trapdoor function family.
* `Cslib.Crypto.LtdfPublicKey`, `Cslib.Crypto.LtdfSecretKey`, `Cslib.Crypto.LtdfKeyPair`,
  `Cslib.Crypto.LtdfCiphertext`, `Cslib.Crypto.LtdfCommitOpening`,
  `Cslib.Crypto.LtdfEquivocation`: named record types for the LTDF encryption and commitment
  schemes.
* `Cslib.Crypto.ltdfKeyGen`, `Cslib.Crypto.ltdfEncrypt`, `Cslib.Crypto.ltdfDecrypt`,
  `Cslib.Crypto.ltdfIndCpaGame`, `Cslib.Crypto.ltdfIndCpaReduction`: LTDF-based encryption and its
  key-distinguishing reduction.
* `Cslib.Crypto.ltdfCommit`, `Cslib.Crypto.ltdfCommitVerify`, `Cslib.Crypto.ltdfCommitHidingGame`,
  `Cslib.Crypto.ltdfCommitBindingGame`, `Cslib.Crypto.ltdfBindingReduction`: LTDF-based commitment
  scheme and its binding reduction.
* `Cslib.Crypto.LossyIdentification`: 3-move identification scheme with lossy key branch.
* `Cslib.Crypto.RandomSelfReducible`, `Cslib.Crypto.RandomSelfReducibleSearch`: decisional
  multi-instance and search random self-reducibility structures.
* `Cslib.Crypto.AdaptiveOutcome`, `Cslib.Crypto.AdaptiveToSelective`: adaptive-to-selective target
  guessing reductions.

## Main results

* `Cslib.Crypto.dist_lossyEvalHashJoint_le`,
  `Cslib.Crypto.LossyTrapdoorFunction.dist_lossy_eval_hash_le`: conditional leftover-hash
  extraction under bounded image size.
* `Cslib.Crypto.ltdfDecrypt_ltdfEncrypt_of_mem_support`,
  `Cslib.Crypto.pr_ltdfDecrypt_ltdfEncrypt_eq_one`, `Cslib.Crypto.ltdfIndCpa_advantage_le`:
  correctness and tight IND-CPA bound for LTDF encryption.
* `Cslib.Crypto.ltdfCommitVerify_ltdfCommit_of_mem_support`,
  `Cslib.Crypto.ltdfCommitHiding_advantage_le`,
  `Cslib.Crypto.ltdfCommitBinding_succProbability_eq`: correctness, statistical hiding, and exact
  1-to-1 computational binding for LTDF commitments.
* `Cslib.Crypto.LossyIdentification.succProbability_impersonationGame_le`: tight impersonation
  soundness from lossy keys without rewinding loss.
* `Cslib.Crypto.RandomSelfReducible.advantage_multiGame_eq`,
  `Cslib.Crypto.RandomSelfReducibleSearch.succProbability_searchGame_le`,
  `Cslib.Crypto.RandomSelfReducibleSearch.succProbability_worstCase_le`: tight random
  self-reductions.
* `Cslib.Crypto.AdaptiveToSelective.succProbability_adaptiveGame_eq`,
  `Cslib.Crypto.AdaptiveToSelective.advantage_adaptiveGame_guess_eq`,
  `Cslib.Crypto.AdaptiveToSelective.advantage_adaptiveGame_coin_eq`,
  `Cslib.Crypto.AdaptiveToSelective.guessingAdvantage_adaptiveGame_eq`: exact complexity-leveraging
  identities.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  8.12, 10.2, 11.2, and 18.2.
* [J. L. Carter, M. N. Wegman, *Universal Classes of Hash Functions*][CarterWegman1979].
* C. Peikert and B. Waters, *Lossy Trapdoor Functions and Their Applications*, STOC 2008
  (locator not verified against primary PDF).
* M. Abdalla, P.-A. Fouque, V. Lyubashevsky, and M. Tibouchi, *Tightly-Secure Signatures from
  Lossy Identification Schemes*, EUROCRYPT 2012 (locator not verified against primary PDF).
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped BigOperators NNReal Cslib.Probability.PMF

/-! ### Pillar A: Lossy trapdoor functions and conditional leftover-hash extraction -/

/-- A lossy trapdoor function family (after Peikert and Waters, STOC 2008; locator not verified
against primary PDF) with public keys `PK`, secret keys `SK`, finite domain `X`, and codomain `Y`.
Injective keys sampled from `sampleInj` admit exact trapdoor inversion via `invert`, while lossy
keys sampled from `sampleLossy` collapse `X` into an image of cardinality at most
`lossyImageBound`. -/
structure LossyTrapdoorFunction (PK SK X Y : Type) [Fintype X] [DecidableEq Y] where
  /-- Key-generation distribution for the injective (real) branch. -/
  sampleInj : PMF (PK × SK)
  /-- Key-generation distribution for the lossy (simulated) branch. -/
  sampleLossy : PMF PK
  /-- Deterministic public evaluation function. -/
  eval : PK → X → Y
  /-- Deterministic trapdoor inversion algorithm for the injective branch. -/
  invert : SK → Y → X
  /-- Upper bound on the image cardinality of every lossy evaluation map. -/
  lossyImageBound : ℕ
  /-- Every key pair in the support of `sampleInj` inverts `eval` everywhere on `X`. -/
  invert_eval : ∀ keys ∈ sampleInj.support, ∀ x : X, invert keys.2 (eval keys.1 x) = x
  /-- Every key in the support of `sampleLossy` has image cardinality at most `lossyImageBound`. -/
  card_image_lossy : ∀ pk ∈ sampleLossy.support,
    (Finset.univ.image (eval pk)).card ≤ lossyImageBound

namespace LossyTrapdoorFunction

variable {PK SK X Y : Type} [Fintype X] [DecidableEq Y]

/-- Every key pair in the support of `sampleInj` induces an injective evaluation map. -/
theorem eval_injective_of_mem_sampleInj (F : LossyTrapdoorFunction PK SK X Y)
    {keys : PK × SK} (hkeys : keys ∈ F.sampleInj.support) :
    Function.Injective (F.eval keys.1) :=
  Function.LeftInverse.injective (F.invert_eval keys hkeys)

/-- Injective-key distinguishing experiment: sample `(pk, sk) ← F.sampleInj` and run `D` on `pk`. -/
noncomputable def keyIndGameInj (F : LossyTrapdoorFunction PK SK X Y) (D : PK → Game) : Game := do
  let keys ← F.sampleInj
  D keys.1

/-- Lossy-key distinguishing experiment: sample `pk ← F.sampleLossy` and run `D` on `pk`. -/
noncomputable def keyIndGameLossy (F : LossyTrapdoorFunction PK SK X Y) (D : PK → Game) : Game := do
  let pk ← F.sampleLossy
  D pk

end LossyTrapdoorFunction

section LossyExtraction

variable {X Y Seed Output : Type}

/-- Joint distribution `(f x, s, hash s x)` for uniform `x ← X` and independent seed `s ← seed`. -/
noncomputable def lossyEvalHashJoint [Fintype X] [Nonempty X] (f : X → Y) (seed : PMF Seed)
    (hash : Seed → X → Output) : PMF (Y × Seed × Output) := do
  let x ← PMF.uniformOfFintype X
  let s ← seed
  return (f x, s, hash s x)

/-- Ideal joint distribution `(f x, s, u)` replacing the hash digest with an independent uniform
output `u ← Output`. -/
noncomputable def lossyEvalUniformJoint [Fintype X] [Nonempty X] [Fintype Output] [Nonempty Output]
    (f : X → Y) (seed : PMF Seed) : PMF (Y × Seed × Output) := do
  let x ← PMF.uniformOfFintype X
  let s ← seed
  let u ← PMF.uniformOfFintype Output
  return (f x, s, u)

/-- The conditional joint law `side.bind (fun y => (seededHash seed (source y) hash).map (y, ·))`
built from conditioning `(f x, x)` on `f x` coincides with `lossyEvalHashJoint f seed hash`. -/
private theorem conditional_seededHash_eq_lossyEvalHashJoint [Fintype X] [Nonempty X]
    (f : X → Y) (seed : PMF Seed) (hash : Seed → X → Output) :
    let joint : PMF (Y × X) := (PMF.uniformOfFintype X).map fun x => (f x, x)
    (joint.map Prod.fst).bind
        (fun y => (seededHash seed (PMF.conditionalSnd joint y) hash).map (y, ·)) =
      lossyEvalHashJoint f seed hash := by
  intro joint
  have hstep :
      (joint.map Prod.fst).bind
          (fun y => (seededHash seed (PMF.conditionalSnd joint y) hash).map (y, ·)) =
        ((joint.map Prod.fst).bind fun y => (PMF.conditionalSnd joint y).map (y, ·)).bind
          (fun p => seed.map fun s => (p.1, s, hash s p.2)) := by
    simp only [seededHash_eq_bind, pmf_norm]
  rw [hstep, PMF.bind_conditionalSnd joint]
  simp only [joint, lossyEvalHashJoint, pmf_norm]
  rfl

/-- The ideal conditional joint law coincides with `lossyEvalUniformJoint f seed`. -/
private theorem conditional_uniform_eq_lossyEvalUniformJoint [Fintype X] [Nonempty X]
    [Fintype Output] [Nonempty Output] (f : X → Y) (seed : PMF Seed) :
    let joint : PMF (Y × X) := (PMF.uniformOfFintype X).map fun x => (f x, x)
    (joint.map Prod.fst).bind
        (fun y => (seed.bind fun s => (PMF.uniformOfFintype Output).map (s, ·)).map (y, ·)) =
      lossyEvalUniformJoint f seed := by
  intro joint
  simp only [joint, lossyEvalUniformJoint, pmf_norm]
  rfl

/-- Average conditional collision probability of a uniform input `x ← X` given its image `f x`
equals `|image f| / |X|`. -/
private theorem avg_collisionProbability_conditionalSnd_uniform_map
    [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y] (f : X → Y) :
    let joint : PMF (Y × X) := (PMF.uniformOfFintype X).map fun x => (f x, x)
    ∑ y : Y,
        ((joint.map Prod.fst) y).toReal * PMF.collisionProbability (PMF.conditionalSnd joint y) =
      ((Finset.univ.image f).card : ℝ) / Fintype.card X := by
  intro joint
  have hfst : joint.map Prod.fst = (PMF.uniformOfFintype X).map f := by
    simp only [joint, PMF.map_comp, Function.comp_def]
  have hterm (y : Y) :
      ((joint.map Prod.fst) y).toReal * PMF.collisionProbability (PMF.conditionalSnd joint y) =
        if y ∈ Finset.univ.image f then (Fintype.card X : ℝ)⁻¹ else 0 := by
    rw [hfst, PMF.uniformOfFintype_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    by_cases hy : y ∈ Finset.univ.image f
    · rw [ite_eq_left hy]
      obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.mp hy
      have : Nonempty {x // f x = y} := ⟨⟨x₀, hx₀⟩⟩
      have hpos : (Nat.card {x // f x = y} : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := {x // f x = y})).ne'
      rw [PMF.collisionProbability_conditionalSnd_uniform_map f y]
      field_simp [hpos]
    · rw [ite_eq_right hy]
      have : IsEmpty {x // f x = y} := ⟨fun ⟨x, hx⟩ =>
        hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)⟩
      simp [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Conditional leftover hash lemma for functions of bounded image size.**
If `f : X → Y` has image cardinality at most `L` and `hash : Seed → X → Output` is two-universal
under `seed`, then `(f x, s, hash s x)` for uniform `x ← X` and independent `s ← seed` is within
statistical distance `√(|Output| · L / |X|) / 2` of `(f x, s, u)` for independent uniform
`u ← Output`. -/
theorem dist_lossyEvalHashJoint_le [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    [Fintype Seed] [Fintype Output] [Nonempty Output]
    {f : X → Y} {L : ℕ} (hcard : (Finset.univ.image f).card ≤ L)
    {seed : PMF Seed} {hash : Seed → X → Output} (hhash : IsTwoUniversal seed hash) :
    dist (lossyEvalHashJoint f seed hash) (lossyEvalUniformJoint f seed) ≤
      Real.sqrt ((Fintype.card Output : ℝ) * L / Fintype.card X) / 2 := by
  let joint : PMF (Y × X) := (PMF.uniformOfFintype X).map fun x => (f x, x)
  have hlhl := hhash.leftover_hash_conditional (joint.map Prod.fst) (PMF.conditionalSnd joint)
  rw [conditional_seededHash_eq_lossyEvalHashJoint f seed hash,
    conditional_uniform_eq_lossyEvalUniformJoint f seed,
    avg_collisionProbability_conditionalSnd_uniform_map f] at hlhl
  refine hlhl.trans ?_
  have hle : (Fintype.card Output : ℝ) * ((Finset.univ.image f).card / Fintype.card X) ≤
      (Fintype.card Output : ℝ) * L / Fintype.card X := by
    rw [mul_div_assoc]
    gcongr
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hle) (by norm_num)

/-- **Leftover-hash extraction on the lossy branch of a `LossyTrapdoorFunction`.**
For every lossy key `pk ∈ F.sampleLossy.support`, revealing `F.eval pk x` and the seed `s` leaves
`hash s x` within statistical distance `√(|Output| · F.lossyImageBound / |X|) / 2` of uniform. -/
theorem LossyTrapdoorFunction.dist_lossy_eval_hash_le {PK SK : Type}
    [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    [Fintype Seed] [Fintype Output] [Nonempty Output]
    (F : LossyTrapdoorFunction PK SK X Y) {pk : PK} (hpk : pk ∈ F.sampleLossy.support)
    {seed : PMF Seed} {hash : Seed → X → Output} (hhash : IsTwoUniversal seed hash) :
    dist (lossyEvalHashJoint (F.eval pk) seed hash) (lossyEvalUniformJoint (F.eval pk) seed) ≤
      Real.sqrt ((Fintype.card Output : ℝ) * F.lossyImageBound / Fintype.card X) / 2 :=
  dist_lossyEvalHashJoint_le (F.card_image_lossy pk hpk) hhash

/-- Postprocessing `LossyTrapdoorFunction.dist_lossy_eval_hash_le` by any randomized Boolean
distinguisher bounds its `Game.advantage`. -/
private theorem advantage_lossy_eval_hash_bind_le {PK SK : Type}
    [Fintype X] [Nonempty X] [Finite Y] [DecidableEq Y]
    [Finite Seed] [Fintype Output] [Nonempty Output]
    (F : LossyTrapdoorFunction PK SK X Y) {pk : PK} (hpk : pk ∈ F.sampleLossy.support)
    {seed : PMF Seed} {hash : Seed → X → Output} (hhash : IsTwoUniversal seed hash)
    (test : Y × Seed × Output → Game) :
    (Game.advantage ((lossyEvalHashJoint (F.eval pk) seed hash).bind test)
        ((lossyEvalUniformJoint (F.eval pk) seed).bind test) : ℝ) ≤
      Real.sqrt ((Fintype.card Output : ℝ) * F.lossyImageBound / Fintype.card X) / 2 := by
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Seed
  set ε : ℝ := Real.sqrt ((Fintype.card Output : ℝ) * F.lossyImageBound / Fintype.card X) / 2
  let εnn : ℝ≥0 := ⟨ε, by positivity⟩
  have hclose :
      CloseTo (lossyEvalHashJoint (F.eval pk) seed hash)
        (lossyEvalUniformJoint (F.eval pk) seed) εnn :=
    closeTo_of_dist_le (F.dist_lossy_eval_hash_le hpk hhash)
  exact NNReal.coe_le_coe.mpr (Game.advantage_bind_le_of_closeTo hclose test)

end LossyExtraction

/-! ### Pillar B: Tight IND-CPA PKE and lossy commitment from any `LossyTrapdoorFunction` -/

/-- Public key for the LTDF-based encryption and commitment schemes: a function evaluation key
together with a two-universal hash seed. -/
structure LtdfPublicKey (PK Seed : Type) where
  /-- Underlying LTDF public key. -/
  pk : PK
  /-- Public two-universal hash seed. -/
  seed : Seed

/-- Secret key for the LTDF-based encryption scheme: an injective-branch trapdoor together with
the hash seed. -/
structure LtdfSecretKey (SK Seed : Type) where
  /-- Underlying LTDF trapdoor inversion key. -/
  sk : SK
  /-- Public two-universal hash seed retained for decryption. -/
  seed : Seed

/-- Generated key pair `(pub, sec)` for the LTDF-based encryption scheme. -/
structure LtdfKeyPair (PK SK Seed : Type) where
  /-- Public encryption key. -/
  pub : LtdfPublicKey PK Seed
  /-- Secret decryption key. -/
  sec : LtdfSecretKey SK Seed

/-- Ciphertext or commitment value `(image, masked)` produced by evaluating the LTDF on `x` and
masking the message with `hash s x`. -/
structure LtdfCiphertext (Y M : Type) where
  /-- Trapdoor function evaluation `F.eval pk x`. -/
  image : Y
  /-- Masked message `hash s x + m`. -/
  masked : M
  deriving DecidableEq

/-- Commitment and opening pair produced by `ltdfCommit`. -/
structure LtdfCommitOpening (X Y M : Type) where
  /-- Public commitment value `(F.eval pk x, hash s x + m)`. -/
  commitment : LtdfCiphertext Y M
  /-- Opening witness `x`. -/
  opening : X

/-- Candidate binding equivocation consisting of a commitment and two message-opening pairs. -/
structure LtdfEquivocation (X Y M : Type) where
  /-- Target commitment value. -/
  commitment : LtdfCiphertext Y M
  /-- First claimed message. -/
  msg₀ : M
  /-- Opening witness for `msg₀`. -/
  open₀ : X
  /-- Second claimed message. -/
  msg₁ : M
  /-- Opening witness for `msg₁`. -/
  open₁ : X

section LtdfConstructions

variable {PK SK X Y Seed M : Type} [Fintype X] [DecidableEq Y]

/-- Key generation for the LTDF-based encryption scheme: sample an injective key pair
`(pk, sk) ← F.sampleInj` and an independent hash seed `s ← seed`. -/
noncomputable def ltdfKeyGen (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) :
    PMF (LtdfKeyPair PK SK Seed) := do
  let keys ← F.sampleInj
  let s ← seed
  return ⟨⟨keys.1, s⟩, ⟨keys.2, s⟩⟩

/-- Lossy public-parameter sampler: sample a lossy key `pk ← F.sampleLossy` and an independent
hash seed `s ← seed`. Used as the CRS of the statistically hiding commitment scheme and as the
simulated key distribution in the IND-CPA reduction. -/
noncomputable def ltdfLossyPublicKey (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) :
    PMF (LtdfPublicKey PK Seed) := do
  let pk ← F.sampleLossy
  let s ← seed
  return ⟨pk, s⟩

/-- Encryption of `m : M` under `pub : LtdfPublicKey PK Seed`: sample uniform `x ← $ᵗ X` and
output `(F.eval pub.pk x, hash pub.seed x + m)`. -/
noncomputable def ltdfEncrypt [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (hash : Seed → X → M)
    (pub : LtdfPublicKey PK Seed) (m : M) : ProbComp (LtdfCiphertext Y M) := do
  let x ← $ᵗ X
  return ⟨F.eval pub.pk x, hash pub.seed x + m⟩

/-- Deterministic decryption of `ct : LtdfCiphertext Y M` under `sec : LtdfSecretKey SK Seed`:
recover `x = F.invert sec.sk ct.image` and unmask `ct.masked - hash sec.seed x`. -/
def ltdfDecrypt [Sub M] (F : LossyTrapdoorFunction PK SK X Y) (hash : Seed → X → M)
    (sec : LtdfSecretKey SK Seed) (ct : LtdfCiphertext Y M) : M :=
  ct.masked - hash sec.seed (F.invert sec.sk ct.image)

/-- **Perfect decryption correctness (support form)** for LTDF-based encryption: every ciphertext
produced by `ltdfEncrypt` under a key pair in the support of `ltdfKeyGen` decrypts back to `m`. -/
theorem ltdfDecrypt_ltdfEncrypt_of_mem_support [Nonempty X] [AddCommGroup M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    {kp : LtdfKeyPair PK SK Seed} (hkp : kp ∈ (ltdfKeyGen F seed).support) (m : M)
    {ct : LtdfCiphertext Y M} (hct : ct ∈ (ProbComp.eval (ltdfEncrypt F hash kp.pub m)).support) :
    ltdfDecrypt F hash kp.sec ct = m := by
  supp_cases hkp [ltdfKeyGen] with ⟨keys, hkeys, s, -, rfl⟩
  supp_cases hct [ltdfEncrypt] with ⟨x, rfl⟩
  simp only [ltdfDecrypt, F.invert_eval keys hkeys x, add_sub_cancel_left]

/-- **Perfect decryption correctness (probability form)**: decrypting a fresh encryption of `m`
under `ltdfKeyGen` recovers `m` with probability `1`. -/
theorem pr_ltdfDecrypt_ltdfEncrypt_eq_one [Nonempty X] [AddCommGroup M] [DecidableEq M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M) (m : M) :
    Pr[(ltdfKeyGen F seed).bind fun kp =>
      (ProbComp.eval (ltdfEncrypt F hash kp.pub m)).map fun ct =>
        decide (ltdfDecrypt F hash kp.sec ct = m)] = 1 := by
  have h1 : Game.succProbability ((ltdfKeyGen F seed).bind fun kp =>
      (ProbComp.eval (ltdfEncrypt F hash kp.pub m)).map fun ct =>
        decide (ltdfDecrypt F hash kp.sec ct = m)) = 1 := by
    convert Game.succProbability_bind_eq_one_of_forall (ltdfKeyGen F seed)
      (fun kp => ProbComp.eval (ltdfEncrypt F hash kp.pub m))
      (fun kp ct => ltdfDecrypt F hash kp.sec ct = m)
      (fun kp hkp ct hct => ltdfDecrypt_ltdfEncrypt_of_mem_support F seed hash hkp m hct)
  exact congrArg NNReal.toReal h1

/-- Left-or-right IND-CPA experiment for LTDF-based encryption against any two-stage adversary `A`
(`Cslib.Crypto.TwoStage`), built directly on `Game.withSetup` and `lrExperiment`. -/
noncomputable def ltdfIndCpaGame {σ : Type} [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (bit : Bool) : Game :=
  Game.withSetup ((ltdfKeyGen F seed).map LtdfKeyPair.pub)
    (lrExperiment (fun _ _ _ => true) (ltdfEncrypt F hash) A bit)

/-- Lossy-key hybrid of the IND-CPA experiment (also the adaptive chosen-message hiding game for
the LTDF-based commitment scheme). -/
noncomputable def ltdfIndCpaLossyGame {σ : Type} [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (bit : Bool) : Game :=
  Game.withSetup (ltdfLossyPublicKey F seed)
    (lrExperiment (fun _ _ _ => true) (ltdfEncrypt F hash) A bit)

/-- Explicit tight key-distinguishing reduction turning an IND-CPA adversary `A` into a single
distinguisher between `F.sampleInj` and `F.sampleLossy` (zero query-factor loss). -/
noncomputable def ltdfIndCpaReduction {σ : Type} [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (pk : PK) : Game := do
  let bit ← PMF.uniformOfFintype Bool
  let s ← seed
  let guess ← ProbComp.eval
    (lrExperiment (fun _ _ _ => true) (ltdfEncrypt F hash) A bit ⟨pk, s⟩)
  return (guess ^^ bit)

/-- Ideal masked encryption using an independent uniform mask `u ← M` instead of `hash s x`. -/
private noncomputable def ltdfUniformMaskGame {σ : Type} [Nonempty X] [Fintype M] [Nonempty M]
    [Add M] (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (pk : PK) (bit : Bool) : Game :=
  (lossyEvalUniformJoint (F.eval pk) seed).bind fun ⟨y, s, u⟩ =>
    (ProbComp.eval (A.choose ⟨pk, s⟩)).bind fun ⟨pair, st⟩ =>
      ProbComp.eval (A.guess st ⟨y, u + pair.select bit⟩)

/-- For a fixed key `pk`, the one-sided LR experiment under `seed` equals running the randomized
postprocessing test on `lossyEvalHashJoint (F.eval pk) seed hash`. -/
private theorem ltdfLrForKey_eq_bind_lossyEvalHashJoint {σ : Type} [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (pk : PK) (bit : Bool) :
    (seed.bind fun s =>
        ProbComp.eval (lrExperiment (fun _ _ _ => true) (ltdfEncrypt F hash) A bit ⟨pk, s⟩)) =
      (lossyEvalHashJoint (F.eval pk) seed hash).bind fun ⟨y, s, z⟩ =>
        (ProbComp.eval (A.choose ⟨pk, s⟩)).bind fun ⟨pair, st⟩ =>
          ProbComp.eval (A.guess st ⟨y, z + pair.select bit⟩) := by
  simp only [lossyEvalHashJoint, eval_lrExperiment, ltdfEncrypt, ProbComp.eval_uniform, pmf_norm,
    ↓reduceIte]
  pmf_swap

/-- In the uniform-mask ideal hybrid, adding `pair.select bit` to a fresh uniform mask `u : M`
yields a distribution completely independent of `bit`. -/
private theorem ltdfUniformMaskGame_false_eq_true {σ : Type} [Nonempty X] [Fintype M] [Nonempty M]
    [AddCommGroup M] (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (pk : PK) :
    ltdfUniformMaskGame F seed A pk false = ltdfUniformMaskGame F seed A pk true := by
  have hshift (bit : Bool) :
      ltdfUniformMaskGame F seed A pk bit =
        (PMF.uniformOfFintype X).bind fun x =>
          seed.bind fun s =>
            (ProbComp.eval (A.choose ⟨pk, s⟩)).bind fun ⟨pair, st⟩ =>
              (PMF.uniformOfFintype M).bind fun u =>
                ProbComp.eval (A.guess st ⟨F.eval pk x, u⟩) := by
    simp only [ltdfUniformMaskGame, lossyEvalUniformJoint, pmf_norm]
    pmf_swap with x s pair_st
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addRight (pair_st.1.select bit))
      (fun u => ProbComp.eval (A.guess pair_st.2 ⟨F.eval pk x, u⟩))
  rw [hshift false, hshift true]

/-- **Statistical hiding of the lossy-key LR game.** On lossy keys, any (even computationally
unbounded) two-stage adversary has advantage at most `√(|M| · F.lossyImageBound / |X|)`. -/
theorem ltdfIndCpaLossy_advantage_le {σ : Type} [Nonempty X] [Finite Y] [Finite Seed]
    [AddCommGroup M] [Fintype M] [Nonempty M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (hhash : IsTwoUniversal seed hash)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ) :
    (Game.advantage (ltdfIndCpaLossyGame F seed hash A false)
        (ltdfIndCpaLossyGame F seed hash A true) : ℝ) ≤
      Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) := by
  simp only [ltdfIndCpaLossyGame, Game.withSetup, ltdfLossyPublicKey, pmf_norm]
  peel_binds pk
  have hhop (bit : Bool) :
      (Game.advantage
          (seed.bind fun s =>
            ProbComp.eval (lrExperiment (fun _ _ _ => true) (ltdfEncrypt F hash) A bit ⟨pk, s⟩))
          (ltdfUniformMaskGame F seed A pk bit) : ℝ) ≤
        Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) / 2 := by
    rw [ltdfLrForKey_eq_bind_lossyEvalHashJoint]
    exact advantage_lossy_eval_hash_bind_le F pk_mem hhash _
  game_trans [ltdfUniformMaskGame F seed A pk false, ltdfUniformMaskGame F seed A pk true]
    using [hhop false, ltdfUniformMaskGame_false_eq_true F seed A pk, hhop true]

/-- **Tight IND-CPA security bound for Peikert–Waters LTDF public-key encryption** (concrete
single-instance reduction step, after Peikert and Waters, STOC 2008; locator not verified against
primary PDF). Against any two-stage adversary `A`, the IND-CPA advantage is bounded by twice the
key-indistinguishability advantage of the explicit reduction `ltdfIndCpaReduction F seed hash A`
plus `√(|M| · F.lossyImageBound / |X|)` — with no query-factor loss. -/
theorem ltdfIndCpa_advantage_le {σ : Type} [Nonempty X] [Finite Y] [Finite Seed]
    [AddCommGroup M] [Fintype M] [Nonempty M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (hhash : IsTwoUniversal seed hash)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ) :
    (Game.advantage (ltdfIndCpaGame F seed hash A false)
        (ltdfIndCpaGame F seed hash A true) : ℝ) ≤
      2 * Game.advantage
        (F.keyIndGameInj (ltdfIndCpaReduction F seed hash A))
        (F.keyIndGameLossy (ltdfIndCpaReduction F seed hash A)) +
      Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) := by
  have hinj :
      ((PMF.uniformOfFintype Bool).bind fun bit =>
          (ltdfIndCpaGame F seed hash A bit).map (fun guess => guess ^^ bit)) =
        F.keyIndGameInj (ltdfIndCpaReduction F seed hash A) := by
    simp only [ltdfIndCpaGame, Game.withSetup, ltdfKeyGen, LossyTrapdoorFunction.keyIndGameInj,
      ltdfIndCpaReduction, pmf_norm]
    pmf_swap
  have hlossy :
      ((PMF.uniformOfFintype Bool).bind fun bit =>
          (ltdfIndCpaLossyGame F seed hash A bit).map (fun guess => guess ^^ bit)) =
        F.keyIndGameLossy (ltdfIndCpaReduction F seed hash A) := by
    simp only [ltdfIndCpaLossyGame, Game.withSetup, ltdfLossyPublicKey,
      LossyTrapdoorFunction.keyIndGameLossy, ltdfIndCpaReduction, pmf_norm]
    pmf_swap
  have htwo := Game.advantage_le_two_mul_uniform_bool_xor
    (ltdfIndCpaGame F seed hash A) (ltdfIndCpaLossyGame F seed hash A)
  rw [hinj, hlossy] at htwo
  have htwoR : (Game.advantage (ltdfIndCpaGame F seed hash A false)
      (ltdfIndCpaGame F seed hash A true) : ℝ) ≤
      2 * Game.advantage
        (F.keyIndGameInj (ltdfIndCpaReduction F seed hash A))
        (F.keyIndGameLossy (ltdfIndCpaReduction F seed hash A)) +
      Game.advantage (ltdfIndCpaLossyGame F seed hash A false)
        (ltdfIndCpaLossyGame F seed hash A true) := by
    exact_mod_cast htwo
  linarith [ltdfIndCpaLossy_advantage_le F seed hash hhash A]

/-! #### Statistically hiding and computationally binding commitment from any LTDF -/

/-- Commitment algorithm under public parameters `pub : LtdfPublicKey PK Seed`: sample uniform
`x ← $ᵗ X`, returning commitment `(F.eval pub.pk x, hash pub.seed x + m)` and opening `x`. -/
noncomputable def ltdfCommit [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (hash : Seed → X → M)
    (pub : LtdfPublicKey PK Seed) (m : M) : ProbComp (LtdfCommitOpening X Y M) := do
  let x ← $ᵗ X
  return ⟨⟨F.eval pub.pk x, hash pub.seed x + m⟩, x⟩

/-- Commitment opening verification: check `c = (F.eval pub.pk x, hash pub.seed x + m)`. -/
def ltdfCommitVerify [DecidableEq M] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (hash : Seed → X → M)
    (pub : LtdfPublicKey PK Seed) (c : LtdfCiphertext Y M) (m : M) (x : X) : Bool :=
  decide (c = ⟨F.eval pub.pk x, hash pub.seed x + m⟩)

/-- **Perfect commitment correctness**: every commitment-opening pair in the support of
`ltdfCommit F hash pub m` verifies under `ltdfCommitVerify`. -/
theorem ltdfCommitVerify_ltdfCommit_of_mem_support [Nonempty X] [DecidableEq M] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (hash : Seed → X → M)
    (pub : LtdfPublicKey PK Seed) (m : M)
    {co : LtdfCommitOpening X Y M} (hco : co ∈ (ProbComp.eval (ltdfCommit F hash pub m)).support) :
    ltdfCommitVerify F hash pub co.commitment m co.opening = true := by
  supp_cases hco [ltdfCommit] with ⟨x, rfl⟩
  simp [ltdfCommitVerify]

/-- Statistical hiding game for the LTDF commitment scheme (with CRS drawn from the lossy branch):
sample `(pk, s) ← ltdfLossyPublicKey F seed`, commit to `m`, and give `(pub, commitment)` to an
arbitrary (possibly unbounded) distinguishing receiver `R`. -/
noncomputable def ltdfCommitHidingGame [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (m : M) (R : LtdfPublicKey PK Seed → LtdfCiphertext Y M → Game) : Game := do
  let pub ← ltdfLossyPublicKey F seed
  let co ← ProbComp.eval (ltdfCommit F hash pub m)
  R pub co.commitment

/-- **Unconditional statistical hiding** for the LTDF commitment scheme: for any two messages
`m₀, m₁ : M` and any (even computationally unbounded) distinguishing receiver `R`, the hiding
advantage on lossy public parameters is at most `√(|M| · F.lossyImageBound / |X|)`. -/
theorem ltdfCommitHiding_advantage_le [Nonempty X] [Finite Y] [Finite Seed]
    [AddCommGroup M] [Fintype M] [Nonempty M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (hhash : IsTwoUniversal seed hash) (m₀ m₁ : M)
    (R : LtdfPublicKey PK Seed → LtdfCiphertext Y M → Game) :
    (Game.advantage (ltdfCommitHidingGame F seed hash m₀ R)
        (ltdfCommitHidingGame F seed hash m₁ R) : ℝ) ≤
      Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) := by
  simp only [ltdfCommitHidingGame, ltdfLossyPublicKey, ltdfCommit, ProbComp.eval_uniform, pmf_norm]
  peel_binds pk
  let idealGame (m : M) : Game :=
    (lossyEvalUniformJoint (F.eval pk) seed).bind fun ⟨y, s, u⟩ => R ⟨pk, s⟩ ⟨y, u + m⟩
  have hhop (m : M) :
      (Game.advantage
          (seed.bind fun s =>
            (PMF.uniformOfFintype X).bind fun x => R ⟨pk, s⟩ ⟨F.eval pk x, hash s x + m⟩)
          (idealGame m) : ℝ) ≤
        Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) / 2 := by
    have hrew :
        (seed.bind fun s =>
            (PMF.uniformOfFintype X).bind fun x => R ⟨pk, s⟩ ⟨F.eval pk x, hash s x + m⟩) =
          (lossyEvalHashJoint (F.eval pk) seed hash).bind fun ⟨y, s, z⟩ =>
            R ⟨pk, s⟩ ⟨y, z + m⟩ := by
      simp only [lossyEvalHashJoint, pmf_norm]
      pmf_swap
    rw [hrew]
    exact advantage_lossy_eval_hash_bind_le F pk_mem hhash _
  have hideal : idealGame m₀ = idealGame m₁ := by
    have hshift (m : M) :
        idealGame m =
          (PMF.uniformOfFintype X).bind fun x =>
            seed.bind fun s =>
              (PMF.uniformOfFintype M).bind fun u => R ⟨pk, s⟩ ⟨F.eval pk x, u⟩ := by
      simp only [idealGame, lossyEvalUniformJoint, pmf_norm]
      pmf_swap with x s
      exact PMF.uniformOfFintype_bind_equiv (Equiv.addRight m)
        (fun u => R ⟨pk, s⟩ ⟨F.eval pk x, u⟩)
    rw [hshift m₀, hshift m₁]
  game_trans [idealGame m₀, idealGame m₁] using [hhop m₀, hideal, hhop m₁]

/-- Boolean predicate checking whether `eqv` is a valid binding collision (`msg₀ ≠ msg₁` with
both openings accepted for `eqv.commitment`). -/
def ltdfIsEquivocation [DecidableEq M] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (hash : Seed → X → M)
    (pub : LtdfPublicKey PK Seed) (eqv : LtdfEquivocation X Y M) : Bool :=
  decide (eqv.msg₀ ≠ eqv.msg₁) &&
    ltdfCommitVerify F hash pub eqv.commitment eqv.msg₀ eqv.open₀ &&
    ltdfCommitVerify F hash pub eqv.commitment eqv.msg₁ eqv.open₁

/-- No valid binding collision can exist under any key whose evaluation function is injective. -/
private theorem ltdfIsEquivocation_eq_false_of_injective [DecidableEq M] [Add M] [IsLeftCancelAdd M]
    (F : LossyTrapdoorFunction PK SK X Y) (hash : Seed → X → M)
    {pub : LtdfPublicKey PK Seed} (hinj : Function.Injective (F.eval pub.pk))
    (eqv : LtdfEquivocation X Y M) :
    ltdfIsEquivocation F hash pub eqv = false := by
  by_contra hne
  have htrue : ltdfIsEquivocation F hash pub eqv = true := Bool.eq_true_of_not_eq_false hne
  simp only [ltdfIsEquivocation, ltdfCommitVerify, Bool.and_eq_true, decide_eq_true_eq] at htrue
  rcases htrue with ⟨⟨hmsg, hc₀⟩, hc₁⟩
  have heq : (⟨F.eval pub.pk eqv.open₀, hash pub.seed eqv.open₀ + eqv.msg₀⟩ : LtdfCiphertext Y M) =
      ⟨F.eval pub.pk eqv.open₁, hash pub.seed eqv.open₁ + eqv.msg₁⟩ := hc₀.symm.trans hc₁
  have hx : eqv.open₀ = eqv.open₁ := hinj (congrArg LtdfCiphertext.image heq)
  have hm : hash pub.seed eqv.open₀ + eqv.msg₀ = hash pub.seed eqv.open₀ + eqv.msg₁ := by
    simpa only [hx] using congrArg LtdfCiphertext.masked heq
  exact hmsg (add_left_cancel hm)

/-- Computational binding game for the LTDF commitment scheme (under its lossy CRS): sample
`pub ← ltdfLossyPublicKey F seed`, run adversary `B pub`, and accept iff it outputs a valid
equivocation. -/
noncomputable def ltdfCommitBindingGame [DecidableEq M] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (B : LtdfPublicKey PK Seed → PMF (LtdfEquivocation X Y M)) : Game := do
  let pub ← ltdfLossyPublicKey F seed
  let eqv ← B pub
  return ltdfIsEquivocation F hash pub eqv

/-- Explicit 1-to-1 key-distinguishing reduction from a commitment-binding adversary `B` to
injective-vs-lossy key indistinguishability of `F`. -/
noncomputable def ltdfBindingReduction [DecidableEq M] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (B : LtdfPublicKey PK Seed → PMF (LtdfEquivocation X Y M)) (pk : PK) : Game := do
  let s ← seed
  let eqv ← B ⟨pk, s⟩
  return ltdfIsEquivocation F hash ⟨pk, s⟩ eqv

/-- On the injective branch, `ltdfBindingReduction` always outputs `false` (perfect binding on
injective keys). -/
theorem keyIndGameInj_ltdfBindingReduction_eq_pure_false [DecidableEq M] [Add M] [IsLeftCancelAdd M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (B : LtdfPublicKey PK Seed → PMF (LtdfEquivocation X Y M)) :
    F.keyIndGameInj (ltdfBindingReduction F seed hash B) = PMF.pure false := by
  simp only [LossyTrapdoorFunction.keyIndGameInj, ltdfBindingReduction, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun eqv _ => ?_
  rw [ltdfIsEquivocation_eq_false_of_injective F hash
    (F.eval_injective_of_mem_sampleInj hkeys) eqv]

/-- **Exact 1-to-1 tight computational binding** for the LTDF commitment scheme: the binding
success probability of any adversary `B` equals the key-indistinguishability advantage of the
explicit distinguisher `ltdfBindingReduction F seed hash B`. -/
theorem ltdfCommitBinding_succProbability_eq [DecidableEq M] [Add M] [IsLeftCancelAdd M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : PMF Seed) (hash : Seed → X → M)
    (B : LtdfPublicKey PK Seed → PMF (LtdfEquivocation X Y M)) :
    Game.succProbability (ltdfCommitBindingGame F seed hash B) =
      Game.advantage
        (F.keyIndGameInj (ltdfBindingReduction F seed hash B))
        (F.keyIndGameLossy (ltdfBindingReduction F seed hash B)) := by
  have hlossy : F.keyIndGameLossy (ltdfBindingReduction F seed hash B) =
      ltdfCommitBindingGame F seed hash B := by
    simp only [LossyTrapdoorFunction.keyIndGameLossy, ltdfBindingReduction, ltdfCommitBindingGame,
      ltdfLossyPublicKey, pmf_norm]
  rw [keyIndGameInj_ltdfBindingReduction_eq_pure_false, hlossy, Game.advantage_pure_false_left]

end LtdfConstructions

/-! ### Pillar C: Lossy identification, random self-reducibility, and adaptive-to-selective -/

/-- A 3-move lossy identification scheme (after Abdalla, Fouque, Lyubashevsky, and Tibouchi,
EUROCRYPT 2012; locator not verified against primary PDF) with real keygen `sampleReal`, lossy
keygen `sampleLossy`, finite nonempty challenge space `Ch`, verification predicate `verify`, and
lossy soundness bound `lossySoundness`. -/
structure LossyIdentification (PK SK Cmt Ch Resp : Type) [Fintype Ch] [Nonempty Ch] where
  /-- Key-generation distribution for real verification/signing keys. -/
  sampleReal : PMF (PK × SK)
  /-- Key-generation distribution for lossy public keys. -/
  sampleLossy : PMF PK
  /-- Deterministic 3-move transcript verifier `verify pk cmt ch resp`. -/
  verify : PK → Cmt → Ch → Resp → Bool
  /-- Upper bound on the probability that a random challenge admits any accepting response under
  a lossy key and fixed commitment. -/
  lossySoundness : ℝ≥0
  /-- Lossy soundness: for every lossy key and commitment, the fraction of challenges admitting
  at least one accepting response is at most `lossySoundness`. -/
  lossy_accept_prob_le : ∀ pk ∈ sampleLossy.support, ∀ cmt : Cmt,
    Pr[PMF.uniformOfFintype Ch, {ch | ∃ resp, verify pk cmt ch resp = true}] ≤ lossySoundness

namespace LossyIdentification

variable {PK SK Cmt Ch Resp : Type} [Fintype Ch] [Nonempty Ch]

/-- Construct a `LossyIdentification` from a uniform upper bound `t` on the number of challenges
admitting an accepting response for each lossy key and commitment, yielding
`lossySoundness = t / |Ch|`. -/
noncomputable def ofCardBound (sampleReal : PMF (PK × SK)) (sampleLossy : PMF PK)
    (verify : PK → Cmt → Ch → Resp → Bool) (t : ℕ)
    (hcard : ∀ pk ∈ sampleLossy.support, ∀ cmt : Cmt,
      ∃ S : Finset Ch, S.card ≤ t ∧ ∀ ch, (∃ resp, verify pk cmt ch resp = true) → ch ∈ S) :
    LossyIdentification PK SK Cmt Ch Resp where
  sampleReal := sampleReal
  sampleLossy := sampleLossy
  verify := verify
  lossySoundness := (t : ℝ≥0) / Fintype.card Ch
  lossy_accept_prob_le := by
    classical
    intro pk hpk cmt
    obtain ⟨S, hScard, hS⟩ := hcard pk hpk cmt
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_natCast]
    have hsub : (Finset.univ.filter fun ch : Ch =>
        ch ∈ {ch | ∃ resp, verify pk cmt ch resp = true}) ⊆ S := by
      intro ch hch
      exact hS ch (Finset.mem_filter.mp hch).2
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans hScard)) (Nat.cast_nonneg _)

/-- Direct impersonation experiment on real keys (reusing `SigmaProtocol.Impersonator`). -/
noncomputable def impersonationGame (I : LossyIdentification PK SK Cmt Ch Resp)
    (A : Protocols.SigmaProtocol.Impersonator PK Cmt Ch Resp) : Game := do
  let keys ← I.sampleReal
  let ts ← A.commit keys.1
  let ch ← PMF.uniformOfFintype Ch
  let resp ← A.respond ts.2 ch
  return I.verify keys.1 ts.1 ch resp

/-- Real-key distinguishing game for a lossy identification scheme. -/
noncomputable def idKeyIndReal (I : LossyIdentification PK SK Cmt Ch Resp)
    (D : PK → Game) : Game := do
  let keys ← I.sampleReal
  D keys.1

/-- Lossy-key distinguishing game for a lossy identification scheme. -/
noncomputable def idKeyIndLossy (I : LossyIdentification PK SK Cmt Ch Resp)
    (D : PK → Game) : Game := do
  let pk ← I.sampleLossy
  D pk

/-- Explicit 1-to-1 key-distinguishing reduction from an impersonator `A`: run the direct
impersonation interaction against the challenge public key `pk` and output the verifier's bit. -/
noncomputable def impersonationReduction (I : LossyIdentification PK SK Cmt Ch Resp)
    (A : Protocols.SigmaProtocol.Impersonator PK Cmt Ch Resp) (pk : PK) : Game := do
  let ts ← A.commit pk
  let ch ← PMF.uniformOfFintype Ch
  let resp ← A.respond ts.2 ch
  return I.verify pk ts.1 ch resp

/-- On any lossy key `pk ∈ I.sampleLossy.support`, any (even unbounded) impersonator succeeds with
probability at most `I.lossySoundness`. -/
private theorem succProbability_impersonationReduction_lossy_le
    (I : LossyIdentification PK SK Cmt Ch Resp)
    (A : Protocols.SigmaProtocol.Impersonator PK Cmt Ch Resp)
    {pk : PK} (hpk : pk ∈ I.sampleLossy.support) :
    Game.succProbability (I.impersonationReduction A pk) ≤ I.lossySoundness := by
  classical
  simp only [impersonationReduction, pmf_norm]
  refine Game.succProbability_bind_le_of_support (A.commit pk) _ fun ts _ => ?_
  have hle :
      Game.succProbability ((PMF.uniformOfFintype Ch).bind fun ch =>
          (A.respond ts.2 ch).map fun resp => I.verify pk ts.1 ch resp) ≤
        Game.succProbability ((PMF.uniformOfFintype Ch).map fun ch =>
          decide (∃ resp, I.verify pk ts.1 ch resp = true)) := by
    refine Game.succProbability_mono ?_
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_apply_mono_on_support (PMF.uniformOfFintype Ch) true fun ch _ => ?_
    by_cases hex : ∃ resp, I.verify pk ts.1 ch resp = true
    · simp only [decide_eq_true hex, PMF.pure_apply_self]
      exact PMF.coe_le_one _ _
    · have hzero : ((A.respond ts.2 ch).bind fun resp =>
          PMF.pure (I.verify pk ts.1 ch resp)) true = 0 := by
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun resp => ?_
        have hfalse : I.verify pk ts.1 ch resp = false :=
          Bool.eq_false_iff.mpr fun h => hex ⟨resp, h⟩
        simp [hfalse]
      simp [hzero]
  refine hle.trans ?_
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  have hmap := PMF.probability_map_decide_mem (PMF.uniformOfFintype Ch)
    {ch | ∃ resp, I.verify pk ts.1 ch resp = true}
  simpa only [PMF.monad_map_eq_map, Set.mem_ofPred_eq] using hmap.trans_le
    (I.lossy_accept_prob_le pk hpk ts.1)

/-- **Tight impersonation soundness for lossy identification** (concrete single-instance reduction
step without rewinding loss, after Abdalla–Fouque–Lyubashevsky–Tibouchi, EUROCRYPT 2012; locator
not verified against primary PDF). The direct-impersonation success probability of any `A` is at
most the key-indistinguishability advantage of `I.impersonationReduction A` plus
`I.lossySoundness`. -/
theorem succProbability_impersonationGame_le (I : LossyIdentification PK SK Cmt Ch Resp)
    (A : Protocols.SigmaProtocol.Impersonator PK Cmt Ch Resp) :
    Game.succProbability (I.impersonationGame A) ≤
      Game.advantage (I.idKeyIndReal (I.impersonationReduction A))
        (I.idKeyIndLossy (I.impersonationReduction A)) + I.lossySoundness := by
  have hreal : I.idKeyIndReal (I.impersonationReduction A) = I.impersonationGame A := by
    simp only [idKeyIndReal, impersonationReduction, impersonationGame, pmf_norm]
  have hlossy : Game.succProbability (I.idKeyIndLossy (I.impersonationReduction A)) ≤
      I.lossySoundness :=
    Game.succProbability_bind_le_of_support I.sampleLossy _ fun pk hpk =>
      I.succProbability_impersonationReduction_lossy_le A hpk
  rw [← hreal, add_comm]
  exact (Game.succProbability_le_add_of_advantage_le le_rfl).trans (add_le_add hlossy le_rfl)

/-- Counting-bound specialization of `succProbability_impersonationGame_le`: when at most `t`
challenges admit an accepting response for every lossy key and commitment, direct impersonation
succeeds with probability at most key-indistinguishability advantage plus `t / |Ch|`. -/
theorem succProbability_impersonationGame_ofCardBound_le
    (sampleReal : PMF (PK × SK)) (sampleLossy : PMF PK)
    (verify : PK → Cmt → Ch → Resp → Bool) (t : ℕ)
    (hcard : ∀ pk ∈ sampleLossy.support, ∀ cmt : Cmt,
      ∃ S : Finset Ch, S.card ≤ t ∧ ∀ ch, (∃ resp, verify pk cmt ch resp = true) → ch ∈ S)
    (A : Protocols.SigmaProtocol.Impersonator PK Cmt Ch Resp) :
    let I := ofCardBound sampleReal sampleLossy verify t hcard
    Game.succProbability (I.impersonationGame A) ≤
      Game.advantage (I.idKeyIndReal (I.impersonationReduction A))
        (I.idKeyIndLossy (I.impersonationReduction A)) + (t : ℝ≥0) / Fintype.card Ch :=
  (ofCardBound sampleReal sampleLossy verify t hcard).succProbability_impersonationGame_le A

end LossyIdentification

/-! #### Random self-reducibility (decisional multi-instance & search) -/

/-- A decisional random self-reducible problem over instance space `I`: for every multiplicity `q`,
the rerandomizer `rerandVec q` expands a single real challenge into `q` i.i.d. real instances and a
single ideal challenge into `q` i.i.d. ideal instances. -/
structure RandomSelfReducible (I : Type) where
  /-- Real instance distribution. -/
  realDist : PMF I
  /-- Ideal instance distribution. -/
  idealDist : PMF I
  /-- Rerandomizer expanding one challenge instance into `q` instances. -/
  rerandVec : (q : ℕ) → I → PMF (Fin q → I)
  /-- Rerandomizing a real sample yields `q` independent real samples. -/
  bind_realDist : ∀ q, realDist.bind (rerandVec q) = PMF.iid realDist q
  /-- Rerandomizing an ideal sample yields `q` independent ideal samples. -/
  bind_idealDist : ∀ q, idealDist.bind (rerandVec q) = PMF.iid idealDist q

namespace RandomSelfReducible

variable {I : Type}

/-- Single-instance distinguishing game on a distribution `dist`. -/
noncomputable def singleGame (dist : PMF I) (D : I → Game) : Game :=
  dist.bind D

/-- Multi-instance distinguishing game on `q` independent draws from `dist`. -/
noncomputable def multiGame (q : ℕ) (dist : PMF I) (A : (Fin q → I) → Game) : Game :=
  (PMF.iid dist q).bind A

/-- Explicit tight single-instance reduction from a `q`-instance distinguisher `A`: expand the
single challenge `x` via `R.rerandVec q x` and run `A`. -/
noncomputable def reduceMulti (R : RandomSelfReducible I) (q : ℕ)
    (A : (Fin q → I) → Game) (x : I) : Game :=
  (R.rerandVec q x).bind A

/-- **Tight multi-instance to single-instance decisional random self-reduction (loss factor `1`).**
For any multiplicity `q` and any `q`-instance distinguisher `A`, the multi-instance advantage equals
the single-instance advantage of `R.reduceMulti q A`, with zero `q`-factor loss. -/
theorem advantage_multiGame_eq (R : RandomSelfReducible I) (q : ℕ)
    (A : (Fin q → I) → Game) :
    Game.advantage (multiGame q R.realDist A) (multiGame q R.idealDist A) =
      Game.advantage (singleGame R.realDist (R.reduceMulti q A))
        (singleGame R.idealDist (R.reduceMulti q A)) := by
  have hreal : singleGame R.realDist (R.reduceMulti q A) = multiGame q R.realDist A := by
    change R.realDist.bind (fun x => (R.rerandVec q x).bind A) = (PMF.iid R.realDist q).bind A
    rw [← PMF.bind_bind, R.bind_realDist]
  have hideal : singleGame R.idealDist (R.reduceMulti q A) = multiGame q R.idealDist A := by
    change R.idealDist.bind (fun x => (R.rerandVec q x).bind A) = (PMF.iid R.idealDist q).bind A
    rw [← PMF.bind_bind, R.bind_idealDist]
  rw [hreal, hideal]

end RandomSelfReducible

/-- A search random self-reducible problem over instance space `I`, witness space `W`, and auxiliary
rerandomization state `Aux`: rerandomizing `x` preserves `instDist` in its first projection and
maps any valid solution for the rerandomized instance back to a valid solution for `x`. -/
structure RandomSelfReducibleSearch (I W Aux : Type) where
  /-- Average-case instance distribution. -/
  instDist : PMF I
  /-- Solution verification predicate. -/
  verify : I → W → Bool
  /-- Rerandomizer returning a rerandomized instance together with unmapping trapdoor state. -/
  rerand : I → PMF (I × Aux)
  /-- Solution recovery mapping a solution for the rerandomized instance back to `x`. -/
  unmap : I → Aux → W → W
  /-- Rerandomizing a draw from `instDist` yields marginal `instDist`. -/
  rerand_marginal : (instDist.bind fun x => (rerand x).map Prod.fst) = instDist
  /-- Solution unmapping preserves validity on every supported rerandomization. -/
  verify_unmap : ∀ x ∈ instDist.support, ∀ p ∈ (rerand x).support, ∀ w',
    verify p.1 w' = true → verify x (unmap x p.2 w') = true

namespace RandomSelfReducibleSearch

variable {I W Aux : Type}

/-- Search game: sample `x ← S.instDist`, run solver `A x`, and accept iff `S.verify x w = true`. -/
noncomputable def searchGame (S : RandomSelfReducibleSearch I W Aux) (A : I → PMF W) : Game := do
  let x ← S.instDist
  let w ← A x
  return S.verify x w

/-- Rerandomized solver: rerandomize `x` to `(x', aux)`, run `A x'`, and unmap the candidate
solution back to `x`. -/
noncomputable def rerandSolver (S : RandomSelfReducibleSearch I W Aux)
    (A : I → PMF W) (x : I) : PMF W := do
  let p ← S.rerand x
  let w' ← A p.1
  return S.unmap x p.2 w'

/-- **Tight 1-to-1 average-case search preservation**: rerandomizing `A` achieves at least the
success probability of `A` on `S.instDist`. -/
theorem succProbability_searchGame_le (S : RandomSelfReducibleSearch I W Aux) (A : I → PMF W) :
    Game.succProbability (S.searchGame A) ≤
      Game.succProbability (S.searchGame (S.rerandSolver A)) := by
  have hleft :
      S.searchGame A =
        S.instDist.bind fun x =>
          (S.rerand x).bind fun p => (A p.1).map fun w' => S.verify p.1 w' := by
    calc S.searchGame A
        = (S.instDist.bind fun x => (S.rerand x).map Prod.fst).bind
            (fun x' => (A x').map fun w' => S.verify x' w') := by
          rw [S.rerand_marginal]
          simp only [searchGame, PMF.map, Function.comp_def, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure]
      _ = _ := by
          simp only [pmf_norm]
  have hright :
      S.searchGame (S.rerandSolver A) =
        S.instDist.bind fun x =>
          (S.rerand x).bind fun p => (A p.1).map fun w' => S.verify x (S.unmap x p.2 w') := by
    simp only [searchGame, rerandSolver, PMF.map, Function.comp_def, pmf_norm]
  rw [hleft, hright]
  refine Game.succProbability_mono ?_
  refine PMF.bind_apply_mono_on_support S.instDist true fun x hx => ?_
  refine PMF.bind_apply_mono_on_support (S.rerand x) true fun p hp => ?_
  exact Probability.PMF.map_true_mono (A p.1) fun w' _ hw' => S.verify_unmap x hx p hp w' hw'

/-- **Tight 1-to-1 worst-case-to-average-case search reduction**: if rerandomizing a fixed
worst-case instance `x₀` produces marginal `S.instDist` and `unmap` preserves validity on its
support, then `S.rerandSolver A x₀` solves `x₀` with probability at least the average-case success
probability of `A`. -/
theorem succProbability_worstCase_le (S : RandomSelfReducibleSearch I W Aux) (A : I → PMF W)
    (x₀ : I) (hmarg : (S.rerand x₀).map Prod.fst = S.instDist)
    (hunmap : ∀ p ∈ (S.rerand x₀).support, ∀ w',
      S.verify p.1 w' = true → S.verify x₀ (S.unmap x₀ p.2 w') = true) :
    Game.succProbability (S.searchGame A) ≤
      Game.succProbability ((S.rerandSolver A x₀).map (S.verify x₀)) := by
  have hleft :
      S.searchGame A = (S.rerand x₀).bind fun p => (A p.1).map fun w' => S.verify p.1 w' := by
    simp only [searchGame, PMF.map, Function.comp_def, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    rw [← hmarg, PMF.bind_map]
    rfl
  have hright :
      (S.rerandSolver A x₀).map (S.verify x₀) =
        (S.rerand x₀).bind fun p => (A p.1).map fun w' => S.verify x₀ (S.unmap x₀ p.2 w') := by
    simp only [rerandSolver, PMF.map, Function.comp_def, pmf_norm]
  rw [hleft, hright]
  refine Game.succProbability_mono ?_
  refine PMF.bind_apply_mono_on_support (S.rerand x₀) true fun p hp => ?_
  exact Probability.PMF.map_true_mono (A p.1) fun w' _ hw' => hunmap p hp w' hw'

end RandomSelfReducibleSearch

/-! #### Adaptive-to-selective complexity leveraging -/

/-- Outcome of an adaptive security game recording the target tag chosen by the adversary together
with its Boolean result (winning predicate in a search game or distinguishing bit in a
distinguishing game). -/
structure AdaptiveOutcome (Tag : Type) where
  /-- Target tag adaptively chosen during the experiment. -/
  target : Tag
  /-- Boolean outcome of the experiment. -/
  output : Bool

/-- A coupling between an adaptive game `adaptive` and a target-parameterized selective game family
`selective : Tag → PMF (AdaptiveOutcome Tag)`: for each guessed target `t`, the selective game has
the same distribution on `(if out.target = t then some out.output else none)` as `adaptive`.
Black-box guessing (`AdaptiveToSelective.ofAdaptive G`) is the constant case
`selective := fun _ => G`. -/
structure AdaptiveToSelective (Tag : Type) [DecidableEq Tag] where
  /-- Underlying adaptive experiment producing a target tag and Boolean outcome. -/
  adaptive : PMF (AdaptiveOutcome Tag)
  /-- Selective experiment family parameterized by the pre-committed guess `t : Tag`. -/
  selective : Tag → PMF (AdaptiveOutcome Tag)
  /-- Obliviousness on matching targets: conditioning on `out.target = t` (treating all other
  targets as `none`), `selective t` matches `adaptive`. -/
  agree_on_target : ∀ t : Tag,
    (selective t).map (fun out => if out.target = t then some out.output else none) =
      adaptive.map (fun out => if out.target = t then some out.output else none)

namespace AdaptiveToSelective

variable {Tag : Type} [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- Canonical black-box `AdaptiveToSelective` wrapper where the selective game runs `G` unchanged
after sampling a uniform target guess. -/
def ofAdaptive (G : PMF (AdaptiveOutcome Tag)) : AdaptiveToSelective Tag where
  adaptive := G
  selective := fun _ => G
  agree_on_target := fun _ => rfl

/-- Adaptive Boolean game obtained by projecting the Boolean outcome of `R.adaptive`. -/
noncomputable def adaptiveGame (R : AdaptiveToSelective Tag) : Game :=
  R.adaptive.map AdaptiveOutcome.output

/-- Selective guessing game (abort outputs `false`): sample a uniform guess `t ← Tag`, run
`R.selective t`, and return `true` iff `out.target = t ∧ out.output = true`. -/
noncomputable def selectiveGuessGame (R : AdaptiveToSelective Tag) : Game := do
  let guess ← PMF.uniformOfFintype Tag
  let out ← R.selective guess
  return decide (out.target = guess) && out.output

/-- Selective distinguishing game with fresh-coin abort: sample a uniform guess `t ← Tag`, run
`R.selective t`, return `out.output` when `out.target = t`, and return a fresh fair coin when
`out.target ≠ t`. -/
noncomputable def selectiveCoinGame (R : AdaptiveToSelective Tag) : Game := do
  let guess ← PMF.uniformOfFintype Tag
  let out ← R.selective guess
  if out.target = guess then return out.output else PMF.uniformOfFintype Bool

/-- Obliviousness on matching targets replaces `R.selective guess` by `R.adaptive` inside
`selectiveGuessGame`. -/
private theorem selectiveGuessGame_eq_adaptive (R : AdaptiveToSelective Tag) :
    R.selectiveGuessGame =
      (PMF.uniformOfFintype Tag).bind fun guess =>
        R.adaptive.bind fun out => PMF.pure (decide (out.target = guess) && out.output) := by
  simp only [selectiveGuessGame, pmf_norm]
  congr 1 with guess : 1
  have hfactor (P : PMF (AdaptiveOutcome Tag)) :
      (P.bind fun out => PMF.pure (decide (out.target = guess) && out.output)) =
        (P.map fun out => if out.target = guess then some out.output else none).map
          (fun o => o.getD false) := by
    rw [PMF.map_comp, PMF.map]
    congr 1 with out : 1
    simp only [Function.comp_apply]
    by_cases h : out.target = guess <;> simp [h]
  rw [hfactor (R.selective guess), hfactor R.adaptive, R.agree_on_target guess]

/-- Obliviousness on matching targets replaces `R.selective guess` by `R.adaptive` inside
`selectiveCoinGame`. -/
private theorem selectiveCoinGame_eq_adaptive (R : AdaptiveToSelective Tag) :
    R.selectiveCoinGame =
      (PMF.uniformOfFintype Tag).bind fun guess =>
        R.adaptive.bind fun out =>
          if out.target = guess then PMF.pure out.output else PMF.uniformOfFintype Bool := by
  simp only [selectiveCoinGame, pmf_norm]
  congr 1 with guess : 1
  have hfactor (P : PMF (AdaptiveOutcome Tag)) :
      (P.bind fun out => if out.target = guess then PMF.pure out.output
          else PMF.uniformOfFintype Bool) =
        (P.map fun out => if out.target = guess then some out.output else none).bind
          (fun o => o.elim (PMF.uniformOfFintype Bool) PMF.pure) := by
    simp only [PMF.bind_map, Function.comp_def]
    congr 1 with out : 1
    by_cases h : out.target = guess <;> simp [h]
  rw [hfactor (R.selective guess), hfactor R.adaptive, R.agree_on_target guess]

/-- **Exact complexity-leveraging equality for adaptive search/winning games**: guessing a uniform
target in `Tag` scales the winning probability by exactly `1 / |Tag|`. -/
theorem succProbability_adaptiveGame_eq (R : AdaptiveToSelective Tag) :
    Game.succProbability R.adaptiveGame =
      (Fintype.card Tag : ℝ≥0) * Game.succProbability R.selectiveGuessGame := by
  have htrue :
      R.selectiveGuessGame true =
        (Fintype.card Tag : ENNReal)⁻¹ * R.adaptiveGame true := by
    have hcomm :
        R.selectiveGuessGame =
          R.adaptive.bind fun out =>
            (PMF.uniformOfFintype Tag).map fun guess =>
              decide (out.target = guess) && out.output := by
      rw [selectiveGuessGame_eq_adaptive]
      pmf_swap
    rw [hcomm, PMF.bind_apply, adaptiveGame, PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun out => ?_
    cases hb : out.output
    · simp [PMF.map_apply]
    · simp only [Bool.and_true, ↓reduceIte, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
        true_eq_decide_iff]
      rw [Finset.sum_eq_single out.target]
      · simp [mul_comm]
      · intro t _ ht
        simp [Ne.symm ht]
      · intro h
        exact absurd (Finset.mem_univ _) h
  apply NNReal.coe_injective
  have hcard : (Fintype.card Tag : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htrueR := congrArg ENNReal.toReal htrue
  ennreal_to_real at htrueR
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_succProbability, Game.coe_succProbability,
    htrueR]
  field_simp [hcard]

/-- **Exact complexity-leveraging equality for distinguishing games (false-on-abort reduction).** -/
theorem advantage_adaptiveGame_guess_eq (R₀ R₁ : AdaptiveToSelective Tag) :
    Game.advantage R₀.adaptiveGame R₁.adaptiveGame =
      (Fintype.card Tag : ℝ≥0) *
        Game.advantage R₀.selectiveGuessGame R₁.selectiveGuessGame := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_advantage, Game.coe_advantage,
    succProbability_adaptiveGame_eq R₀, succProbability_adaptiveGame_eq R₁]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, ← mul_sub, abs_mul, Nat.abs_cast]

/-- Real success probability of the fresh-coin-abort selective game: a convex combination of
`succProbability R.adaptiveGame` (weight `1 / |Tag|`) and `1 / 2` (weight `1 - 1 / |Tag|`). -/
private theorem coe_succProbability_selectiveCoinGame (R : AdaptiveToSelective Tag) :
    (Game.succProbability R.selectiveCoinGame : ℝ) =
      (Game.succProbability R.adaptiveGame : ℝ) / Fintype.card Tag +
        (1 - (Fintype.card Tag : ℝ)⁻¹) / 2 := by
  have hcomm :
      R.selectiveCoinGame =
        R.adaptive.bind fun out =>
          (PMF.uniformOfFintype Tag).bind fun guess =>
            if out.target = guess then PMF.pure out.output else PMF.uniformOfFintype Bool := by
    rw [selectiveCoinGame_eq_adaptive]
    pmf_swap
  have hinner (out : AdaptiveOutcome Tag) :
      ((PMF.uniformOfFintype Tag).bind fun guess =>
          if out.target = guess then PMF.pure out.output else PMF.uniformOfFintype Bool) true =
        (Fintype.card Tag : ENNReal)⁻¹ * (PMF.pure out.output true) +
          ((Fintype.card Tag - 1 : ℕ) : ENNReal) * (Fintype.card Tag : ENNReal)⁻¹ * 2⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ out.target)]
    have hrest :
        ∑ t ∈ Finset.univ.erase out.target,
            (PMF.uniformOfFintype Tag) t *
              (if out.target = t then PMF.pure out.output else PMF.uniformOfFintype Bool) true =
          ((Fintype.card Tag - 1 : ℕ) : ENNReal) * (Fintype.card Tag : ENNReal)⁻¹ * 2⁻¹ := by
      have hcongr :
          ∑ t ∈ Finset.univ.erase out.target,
              (PMF.uniformOfFintype Tag) t *
                (if out.target = t then PMF.pure out.output else PMF.uniformOfFintype Bool) true =
            ∑ _t ∈ Finset.univ.erase out.target, (Fintype.card Tag : ENNReal)⁻¹ * 2⁻¹ := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : out.target ≠ t := (Finset.mem_erase.mp ht).1.symm
        simp [hne, PMF.uniformOfFintype_apply]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul, mul_assoc]
    rw [hrest]
    simp only [PMF.uniformOfFintype_apply, ↓reduceIte]
  have htrue :
      R.selectiveCoinGame true =
        (Fintype.card Tag : ENNReal)⁻¹ * R.adaptiveGame true +
          ((Fintype.card Tag - 1 : ℕ) : ENNReal) * (Fintype.card Tag : ENNReal)⁻¹ * 2⁻¹ := by
    rw [hcomm, PMF.bind_apply]
    simp_rw [hinner, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, R.adaptive.tsum_coe, one_mul, adaptiveGame, PMF.map_apply,
      ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun out => ?_
    rw [mul_left_comm]
    cases out.output <;> simp [PMF.pure_apply]
  have hcard_pos : 1 ≤ Fintype.card Tag := Fintype.card_pos
  have hcard0 : (Fintype.card Tag : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htrueR := congrArg ENNReal.toReal htrue
  ennreal_to_real at htrueR
  rw [Game.coe_succProbability, htrueR, Game.coe_succProbability, Nat.cast_sub hcard_pos,
    Nat.cast_one]
  field_simp [hcard0]

/-- **Exact complexity-leveraging equality for distinguishing games (fresh-coin-on-abort
reduction)**: for arbitrary `R₀, R₁`, guessing a uniform target and returning a fair coin on
mismatch scales distinguishing advantage by exactly `1 / |Tag|`. -/
theorem advantage_adaptiveGame_coin_eq (R₀ R₁ : AdaptiveToSelective Tag) :
    Game.advantage R₀.adaptiveGame R₁.adaptiveGame =
      (Fintype.card Tag : ℝ≥0) *
        Game.advantage R₀.selectiveCoinGame R₁.selectiveCoinGame := by
  apply NNReal.coe_injective
  have hcard0 : (Fintype.card Tag : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_advantage, Game.coe_advantage,
    coe_succProbability_selectiveCoinGame R₀, coe_succProbability_selectiveCoinGame R₁]
  have hsub :
      ((Game.succProbability R₀.adaptiveGame : ℝ) / Fintype.card Tag +
          (1 - (Fintype.card Tag : ℝ)⁻¹) / 2) -
        ((Game.succProbability R₁.adaptiveGame : ℝ) / Fintype.card Tag +
          (1 - (Fintype.card Tag : ℝ)⁻¹) / 2) =
      ((Game.succProbability R₀.adaptiveGame : ℝ) -
        Game.succProbability R₁.adaptiveGame) / Fintype.card Tag := by ring
  rw [hsub, abs_div, Nat.abs_cast, mul_div_cancel₀ _ hcard0]

/-- **Exact complexity-leveraging equality for guessing bias**: because mismatch outputs a fair
coin, `selectiveCoinGame` also scales `Game.guessingAdvantage` (bias away from `1 / 2`) by
exactly `1 / |Tag|`. -/
theorem guessingAdvantage_adaptiveGame_eq (R : AdaptiveToSelective Tag) :
    Game.guessingAdvantage R.adaptiveGame =
      (Fintype.card Tag : ℝ≥0) * Game.guessingAdvantage R.selectiveCoinGame := by
  apply NNReal.coe_injective
  have hcard0 : (Fintype.card Tag : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_guessingAdvantage, Game.coe_guessingAdvantage,
    coe_succProbability_selectiveCoinGame R]
  have hsub :
      (Game.succProbability R.adaptiveGame : ℝ) / Fintype.card Tag +
          (1 - (Fintype.card Tag : ℝ)⁻¹) / 2 - 1 / 2 =
        ((Game.succProbability R.adaptiveGame : ℝ) - 1 / 2) / Fintype.card Tag := by
    field_simp [hcard0]
    ring
  rw [hsub, abs_div, Nat.abs_cast, mul_div_cancel₀ _ hcard0]

end AdaptiveToSelective

/-! ### Pillar D: Finite non-vacuity witnesses and checked negative attacks -/

section FiniteWitnesses

/-- Concrete finite `LossyTrapdoorFunction` over `X = Y = ZMod 2 × ZMod 2`: injective key `true`
evaluates the identity with trivial trapdoor inversion, while lossy key `false` collapses all
inputs to `(0, 0)` with `lossyImageBound = 1`. -/
noncomputable def toyLtdf :
    LossyTrapdoorFunction Bool Unit (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) where
  sampleInj := PMF.pure (true, ())
  sampleLossy := PMF.pure false
  eval pk x := if pk then x else (0, 0)
  invert _ y := y
  lossyImageBound := 1
  invert_eval := by
    intro keys hkeys x
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    rfl
  card_image_lossy := by
    intro pk hpk
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hpk
    subst hpk
    decide

/-- Inner-product hash over `ZMod 2 × ZMod 2 → ZMod 2`, used to instantiate LTDF encryption and
commitments on `toyLtdf`. -/
def toyInnerProdHash (s x : ZMod 2 × ZMod 2) : ZMod 2 :=
  s.1 * x.1 + s.2 * x.2

/-- `toyInnerProdHash` under a uniform seed is two-universal (`IsTwoUniversal`). -/
theorem isTwoUniversal_toyInnerProdHash :
    IsTwoUniversal (PMF.uniformOfFintype (ZMod 2 × ZMod 2)) toyInnerProdHash := by
  have hcard : ∀ x y : ZMod 2 × ZMod 2, x ≠ y →
      (Finset.univ.filter fun s : ZMod 2 × ZMod 2 =>
        toyInnerProdHash s x = toyInnerProdHash s y).card ≤ 2 := by
    decide
  have hu := IsUniversalHash.of_card_le hcard
  have heq : ((2 : ℕ) : ENNReal) / Fintype.card (ZMod 2 × ZMod 2) =
      (Fintype.card (ZMod 2) : ENNReal)⁻¹ := by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ZMod.card]) (by simp [ZMod.card])).mp
    norm_num [ZMod.card]
  simpa only [IsTwoUniversal, heq] using hu

/-- Non-vacuity check: on `(toyLtdf, toyInnerProdHash)`, the statistical hiding bound
`√(|ZMod 2| · 1 / |ZMod 2 × ZMod 2|) = √(1/2)` is strictly less than `1`, so both LTDF
encryption and commitment instantiate in a non-trivial parameter regime (with perfect PKE
decryption correctness checked inline). -/
theorem toyLtdf_hiding_bound_lt_one (m₀ m₁ : ZMod 2)
    (R : LtdfPublicKey Bool (ZMod 2 × ZMod 2) → LtdfCiphertext (ZMod 2 × ZMod 2) (ZMod 2) → Game) :
    Pr[(ltdfKeyGen toyLtdf (PMF.uniformOfFintype (ZMod 2 × ZMod 2))).bind fun kp =>
        (ProbComp.eval (ltdfEncrypt toyLtdf toyInnerProdHash kp.pub m₀)).map fun ct =>
          decide (ltdfDecrypt toyLtdf toyInnerProdHash kp.sec ct = m₀)] = 1 ∧
      (Game.advantage
          (ltdfCommitHidingGame toyLtdf (PMF.uniformOfFintype (ZMod 2 × ZMod 2))
            toyInnerProdHash m₀ R)
          (ltdfCommitHidingGame toyLtdf (PMF.uniformOfFintype (ZMod 2 × ZMod 2))
            toyInnerProdHash m₁ R) : ℝ) < 1 := by
  refine ⟨pr_ltdfDecrypt_ltdfEncrypt_eq_one toyLtdf _ toyInnerProdHash m₀, ?_⟩
  have hle := ltdfCommitHiding_advantage_le toyLtdf (PMF.uniformOfFintype (ZMod 2 × ZMod 2))
    toyInnerProdHash isTwoUniversal_toyInnerProdHash m₀ m₁ R
  refine hle.trans_lt ?_
  have hlt : ((Fintype.card (ZMod 2) : ℝ) * toyLtdf.lossyImageBound /
      Fintype.card (ZMod 2 × ZMod 2)) < 1 := by
    norm_num [toyLtdf, ZMod.card]
  exact (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hlt)

/-- Concrete finite `LossyIdentification` witness over `Ch = Fin 4`: real keys accept any matching
response `resp = ch`, while lossy keys accept only `ch = 0`, giving non-trivial lossy soundness
`1 / 4 < 1`. -/
noncomputable def toyLossyId : LossyIdentification Bool Unit Unit (Fin 4) (Fin 4) :=
  LossyIdentification.ofCardBound (PMF.pure (true, ())) (PMF.pure false)
    (fun pk _ ch resp => if pk then decide (resp = ch) else decide (ch = 0)) 1 (by
      intro pk hpk _
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hpk
      subst hpk
      refine ⟨{(0 : Fin 4)}, by rw [Finset.card_singleton], fun ch hch => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, exists_const] at hch
      exact Finset.mem_singleton.mpr hch)

/-- Non-vacuity check: `toyLossyId` has non-trivial lossy soundness `1 / 4 < 1` and bounds every
impersonator's success probability via `succProbability_impersonationGame_le`. -/
theorem toyLossyId_soundness_lt_one
    (A : Protocols.SigmaProtocol.Impersonator Bool Unit (Fin 4) (Fin 4)) :
    toyLossyId.lossySoundness < 1 ∧
      Game.succProbability (toyLossyId.impersonationGame A) ≤
        Game.advantage (toyLossyId.idKeyIndReal (toyLossyId.impersonationReduction A))
          (toyLossyId.idKeyIndLossy (toyLossyId.impersonationReduction A)) +
          toyLossyId.lossySoundness := by
  refine ⟨?_, toyLossyId.succProbability_impersonationGame_le A⟩
  simp only [toyLossyId, LossyIdentification.ofCardBound, Fintype.card_fin]
  norm_num

/-- Real-branch rerandomization identity for `toyRandomSelfReducible`. -/
theorem toyRandomSelfReducible_bind_realDist (q : ℕ) :
    ((PMF.uniformOfFintype (ZMod 3)).map fun a => (a, (0 : ZMod 3))).bind
        (fun x => (PMF.iid (PMF.uniformOfFintype (ZMod 3 × (ZMod 3)ˣ)) q).map fun rs i =>
          (x.1 + (rs i).1, (rs i).2.val * x.2)) =
      PMF.iid ((PMF.uniformOfFintype (ZMod 3)).map fun a => (a, (0 : ZMod 3))) q := by
  have hpt (a : ZMod 3) :
      ((PMF.iid (PMF.uniformOfFintype (ZMod 3 × (ZMod 3)ˣ)) q).map fun rs i =>
          (a + (rs i).1, (rs i).2.val * (0 : ZMod 3))) =
        PMF.iid ((PMF.uniformOfFintype (ZMod 3)).map fun s => (s, (0 : ZMod 3))) q := by
    rw [← PMF.iid_map (g := fun p : ZMod 3 × (ZMod 3)ˣ => (a + p.1, p.2.val * (0 : ZMod 3)))]
    congr 1
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [mul_zero, PMF.map_comp, Function.comp_def]
    have hconst :
        ((PMF.uniformOfFintype (ZMod 3)).bind fun s =>
            (PMF.uniformOfFintype (ZMod 3)ˣ).map fun _ => (a + s, (0 : ZMod 3))) =
          (PMF.uniformOfFintype (ZMod 3)).bind fun s => PMF.pure (a + s, (0 : ZMod 3)) := by
      congr 1 with s : 1
      exact PMF.map_const _ _
    rw [hconst]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft a) (fun s => PMF.pure (s, (0 : ZMod 3)))
  simp only [PMF.bind_map, Function.comp_def, hpt, PMF.bind_const]

/-- Ideal-branch rerandomization identity for `toyRandomSelfReducible`. -/
theorem toyRandomSelfReducible_bind_idealDist (q : ℕ) :
    ((PMF.uniformOfFintype (ZMod 3)).bind fun a =>
        (PMF.uniformOfFintype (ZMod 3)ˣ).map fun (u : (ZMod 3)ˣ) => (a, u.val)).bind
        (fun x => (PMF.iid (PMF.uniformOfFintype (ZMod 3 × (ZMod 3)ˣ)) q).map fun rs i =>
          (x.1 + (rs i).1, (rs i).2.val * x.2)) =
      PMF.iid ((PMF.uniformOfFintype (ZMod 3)).bind fun a =>
        (PMF.uniformOfFintype (ZMod 3)ˣ).map fun (u : (ZMod 3)ˣ) => (a, u.val)) q := by
  have hpt (a : ZMod 3) (u : (ZMod 3)ˣ) :
      ((PMF.iid (PMF.uniformOfFintype (ZMod 3 × (ZMod 3)ˣ)) q).map fun rs i =>
          (a + (rs i).1, (rs i).2.val * u.val)) =
        PMF.iid
          ((PMF.uniformOfFintype (ZMod 3)).bind fun s =>
            (PMF.uniformOfFintype (ZMod 3)ˣ).map fun (v : (ZMod 3)ˣ) => (s, v.val)) q := by
    rw [← PMF.iid_map (g := fun p : ZMod 3 × (ZMod 3)ˣ => (a + p.1, p.2.val * u.val))]
    congr 1
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    have hinner (s : ZMod 3) :
        ((PMF.uniformOfFintype (ZMod 3)ˣ).map fun (r : (ZMod 3)ˣ) =>
            (a + s, r.val * u.val)) =
          (PMF.uniformOfFintype (ZMod 3)ˣ).map fun (v : (ZMod 3)ˣ) => (a + s, v.val) :=
      PMF.uniformOfFintype_bind_equiv (Equiv.mulRight u)
        (fun v : (ZMod 3)ˣ => PMF.pure (a + s, v.val))
    simp_rw [hinner]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft a)
      (fun s => (PMF.uniformOfFintype (ZMod 3)ˣ).map fun (v : (ZMod 3)ˣ) => (s, v.val))
  simp only [pmf_norm, hpt, PMF.bind_const]

/-- Concrete finite decisional `RandomSelfReducible` witness on `ZMod 3 × ZMod 3`: `realDist` is
uniform on `{(a, 0)}`, `idealDist` is uniform on `{(a, u) | u ∈ (ZMod 3)ˣ}`, and `rerandVec q`
applies `q` independent additive shifts to the first coordinate and unit scalings to the second. -/
noncomputable def toyRandomSelfReducible : RandomSelfReducible (ZMod 3 × ZMod 3) where
  realDist := (PMF.uniformOfFintype (ZMod 3)).map fun a => (a, (0 : ZMod 3))
  idealDist :=
    (PMF.uniformOfFintype (ZMod 3)).bind fun a =>
      (PMF.uniformOfFintype (ZMod 3)ˣ).map fun (u : (ZMod 3)ˣ) => (a, u.val)
  rerandVec q x :=
    (PMF.iid (PMF.uniformOfFintype (ZMod 3 × (ZMod 3)ˣ)) q).map fun rs i =>
      (x.1 + (rs i).1, (rs i).2.val * x.2)
  bind_realDist := toyRandomSelfReducible_bind_realDist
  bind_idealDist := toyRandomSelfReducible_bind_idealDist

/-- Non-degeneracy check: `toyRandomSelfReducible` has distinct real and ideal distributions. -/
theorem toyRandomSelfReducible_realDist_ne_idealDist :
    toyRandomSelfReducible.realDist ≠ toyRandomSelfReducible.idealDist := by
  intro heq
  have h0 := congrArg (fun p : PMF (ZMod 3 × ZMod 3) => p (0, 0)) heq
  have hreal : toyRandomSelfReducible.realDist (0, 0) ≠ 0 := by
    rw [← PMF.mem_support_iff]
    simp only [toyRandomSelfReducible, PMF.mem_support_map_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype 0, rfl⟩
  have hideal : toyRandomSelfReducible.idealDist (0, 0) = 0 := by
    rw [PMF.apply_eq_zero_iff]
    simp only [toyRandomSelfReducible, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      not_exists, not_and]
    intro _ _ u _ hu
    exact u.ne_zero (congrArg Prod.snd hu)
  exact hreal (h0.trans hideal)

/-- Concrete finite search `RandomSelfReducibleSearch` witness over `ZMod 3`: additive shifting
maps any worst-case instance `x` to a uniform instance in `ZMod 3` and unmaps solutions via
subtraction. -/
noncomputable def toyRandomSelfReducibleSearch :
    RandomSelfReducibleSearch (ZMod 3) (ZMod 3) (ZMod 3) where
  instDist := PMF.uniformOfFintype (ZMod 3)
  verify x w := decide (w = x)
  rerand x := (PMF.uniformOfFintype (ZMod 3)).map fun r => (x + r, r)
  unmap _ r w' := w' - r
  rerand_marginal := by
    have hpt (x : ZMod 3) :
        ((PMF.uniformOfFintype (ZMod 3)).map fun r => (x + r, r)).map Prod.fst =
          PMF.uniformOfFintype (ZMod 3) := by
      simp only [PMF.map_comp, Function.comp_def]
      exact PMF.uniformOfFintype_map_equiv (Equiv.addLeft x)
    simp only [hpt, PMF.bind_const]
  verify_unmap := by
    intro x _ p hp w' hw'
    supp_cases hp with ⟨r, rfl⟩
    simp only [decide_eq_true_eq] at hw' ⊢
    rw [hw', add_sub_cancel_right]

/-- Non-vacuity check: `toyRandomSelfReducibleSearch` reduces every worst-case instance
`x₀ : ZMod 3` tightly to the uniform average-case distribution. -/
theorem toyRandomSelfReducibleSearch_worstCase_le (A : ZMod 3 → PMF (ZMod 3)) (x₀ : ZMod 3) :
    Game.succProbability (toyRandomSelfReducibleSearch.searchGame A) ≤
      Game.succProbability
        ((toyRandomSelfReducibleSearch.rerandSolver A x₀).map
          (toyRandomSelfReducibleSearch.verify x₀)) :=
  toyRandomSelfReducibleSearch.succProbability_worstCase_le A x₀
    (by
      simp only [toyRandomSelfReducibleSearch, PMF.map_comp, Function.comp_def]
      exact PMF.uniformOfFintype_map_equiv (Equiv.addLeft x₀))
    (fun p hp w' hw' =>
      toyRandomSelfReducibleSearch.verify_unmap x₀ (PMF.mem_support_uniformOfFintype x₀) p hp w'
        hw')

/-- Concrete finite `AdaptiveToSelective` witness over `Tag = Fin 2` with a target-dependent
selective challenger that zeros out off-target outcomes while agreeing on matching targets. -/
noncomputable def toyAdaptiveToSelective : AdaptiveToSelective (Fin 2) where
  adaptive := (PMF.uniformOfFintype (Fin 2)).map fun t => ⟨t, true⟩
  selective guess := (PMF.uniformOfFintype (Fin 2)).map fun t => ⟨t, decide (t = guess)⟩
  agree_on_target guess := by
    simp only [PMF.map_comp, Function.comp_def]
    congr 1 with t : 1
    by_cases h : t = guess <;> simp [h]

/-- Non-vacuity check: on `toyAdaptiveToSelective` (target-dependent) and `ofAdaptive`
(black-box), `adaptiveGame` succeeds with probability `1` and `selectiveGuessGame` succeeds with
exact probability `1 / 2`. -/
theorem toyAdaptiveToSelective_succProbabilities :
    Game.succProbability toyAdaptiveToSelective.adaptiveGame = 1 ∧
      Game.succProbability toyAdaptiveToSelective.selectiveGuessGame = 2⁻¹ ∧
      Game.succProbability
        (AdaptiveToSelective.ofAdaptive toyAdaptiveToSelective.adaptive).selectiveGuessGame =
        2⁻¹ := by
  have hadapt : Game.succProbability toyAdaptiveToSelective.adaptiveGame = 1 := by
    have hmap : toyAdaptiveToSelective.adaptiveGame = PMF.pure true := by
      simp only [AdaptiveToSelective.adaptiveGame, toyAdaptiveToSelective, PMF.map_comp]
      exact PMF.map_const (PMF.uniformOfFintype (Fin 2)) true
    simp [hmap, Game.succProbability]
  have hhalf (R : AdaptiveToSelective (Fin 2)) (h1 : Game.succProbability R.adaptiveGame = 1) :
      Game.succProbability R.selectiveGuessGame = 2⁻¹ := by
    have heq := R.succProbability_adaptiveGame_eq
    rw [h1, Fintype.card_fin] at heq
    apply NNReal.coe_injective
    have heqR : (1 : ℝ) = 2 * (Game.succProbability R.selectiveGuessGame : ℝ) := by
      exact_mod_cast heq
    rw [NNReal.coe_inv, NNReal.coe_ofNat]
    linarith
  exact ⟨hadapt, hhalf toyAdaptiveToSelective hadapt,
    hhalf (AdaptiveToSelective.ofAdaptive toyAdaptiveToSelective.adaptive) hadapt⟩

/-! #### Checked negative attacks showing lossiness and injectivity are essential -/

/-- A non-lossy TDF on `ZMod 2`: both branches use `eval () x = x`, so key indistinguishability
advantage is identically `0` and the identity hash is two-universal, yet `lossyImageBound = 2`
leaves zero entropy loss. -/
noncomputable def nonLossyLtdf : LossyTrapdoorFunction Unit Unit (ZMod 2) (ZMod 2) where
  sampleInj := PMF.pure ((), ())
  sampleLossy := PMF.pure ()
  eval _ x := x
  invert _ y := y
  lossyImageBound := 2
  invert_eval _ _ _ := rfl
  card_image_lossy _ _ := by decide

/-- Explicit IND-CPA adversary against `nonLossyLtdf` with the identity hash: chooses `(0, 1)`
and recovers the encrypted message directly as `ct.masked - ct.image`. -/
def nonLossyIndCpaAdversary :
    TwoStage (LtdfPublicKey Unit Unit) (MessagePair (ZMod 2))
      (LtdfCiphertext (ZMod 2) (ZMod 2)) Bool Unit where
  choose _ := return (⟨0, 1⟩, ())
  guess _ ct := return decide (ct.masked - ct.image = 1)

/-- **Negative attack 1a (non-lossy TDF breaks IND-CPA with advantage `1`)**: the identity hash
is two-universal and key-indistinguishability advantage is `0`, yet omitting lossiness yields an
explicit IND-CPA attack with `Game.advantage = 1`. -/
theorem nonLossyLtdf_indCpa_advantage_eq_one :
    IsTwoUniversal (PMF.pure ()) (fun (_ : Unit) (x : ZMod 2) => x) ∧
      Game.advantage
        (nonLossyLtdf.keyIndGameInj
          (ltdfIndCpaReduction nonLossyLtdf (PMF.pure ()) (fun _ x => x) nonLossyIndCpaAdversary))
        (nonLossyLtdf.keyIndGameLossy
          (ltdfIndCpaReduction nonLossyLtdf (PMF.pure ()) (fun _ x => x) nonLossyIndCpaAdversary)) =
        0 ∧
      Game.advantage
        (ltdfIndCpaGame nonLossyLtdf (PMF.pure ()) (fun _ x => x) nonLossyIndCpaAdversary false)
        (ltdfIndCpaGame nonLossyLtdf (PMF.pure ()) (fun _ x => x) nonLossyIndCpaAdversary true) =
        1 := by
  have hhash : IsTwoUniversal (PMF.pure ()) (fun (_ : Unit) (x : ZMod 2) => x) := by
    intro x y hxy
    have hempty : {i : Unit | x = y} = ∅ := by
      ext _
      simp [hxy]
    simp [hempty]
  have hkey :
      Game.advantage
        (nonLossyLtdf.keyIndGameInj
          (ltdfIndCpaReduction nonLossyLtdf (PMF.pure ()) (fun _ x => x) nonLossyIndCpaAdversary))
        (nonLossyLtdf.keyIndGameLossy
          (ltdfIndCpaReduction nonLossyLtdf (PMF.pure ()) (fun _ x => x) nonLossyIndCpaAdversary)) =
        0 := by
    have heq :
        nonLossyLtdf.keyIndGameInj
            (ltdfIndCpaReduction nonLossyLtdf (PMF.pure ()) (fun _ x => x)
              nonLossyIndCpaAdversary) =
          nonLossyLtdf.keyIndGameLossy
            (ltdfIndCpaReduction nonLossyLtdf (PMF.pure ()) (fun _ x => x)
              nonLossyIndCpaAdversary) := by
      simp only [LossyTrapdoorFunction.keyIndGameInj, LossyTrapdoorFunction.keyIndGameLossy,
        nonLossyLtdf, pmf_norm]
    rw [heq, Game.advantage_self]
  have hfalse :
      ltdfIndCpaGame nonLossyLtdf (PMF.pure ()) (fun _ x => x) nonLossyIndCpaAdversary false =
        PMF.pure false := by
    simp only [ltdfIndCpaGame, Game.withSetup, ltdfKeyGen, nonLossyLtdf, nonLossyIndCpaAdversary,
      eval_lrExperiment, ltdfEncrypt, ProbComp.eval_uniform, pmf_norm, ↓reduceIte,
      MessagePair.select_false, add_zero, sub_self]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rfl
  have htrue :
      ltdfIndCpaGame nonLossyLtdf (PMF.pure ()) (fun _ x => x) nonLossyIndCpaAdversary true =
        PMF.pure true := by
    simp only [ltdfIndCpaGame, Game.withSetup, ltdfKeyGen, nonLossyLtdf, nonLossyIndCpaAdversary,
      eval_lrExperiment, ltdfEncrypt, ProbComp.eval_uniform, pmf_norm, ↓reduceIte,
      MessagePair.select_true]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    simp [add_sub_cancel_left]
  refine ⟨hhash, hkey, ?_⟩
  rw [hfalse, htrue, Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- **Negative attack 1b (non-lossy TDF breaks commitment hiding with advantage `1`)**: the same
non-lossy TDF admits an explicit commitment receiver distinguishing `0` from `1` with
`Game.advantage = 1`. -/
theorem nonLossyLtdf_commitHiding_advantage_eq_one :
    Game.advantage
      (ltdfCommitHidingGame nonLossyLtdf (PMF.pure ()) (fun _ x => x) 0
        (fun _ ct => PMF.pure (decide (ct.masked - ct.image = 1))))
      (ltdfCommitHidingGame nonLossyLtdf (PMF.pure ()) (fun _ x => x) 1
        (fun _ ct => PMF.pure (decide (ct.masked - ct.image = 1)))) = 1 := by
  have h0 :
      ltdfCommitHidingGame nonLossyLtdf (PMF.pure ()) (fun _ x => x) 0
          (fun _ ct => PMF.pure (decide (ct.masked - ct.image = 1))) = PMF.pure false := by
    simp only [ltdfCommitHidingGame, ltdfLossyPublicKey, ltdfCommit, ProbComp.eval_uniform,
      nonLossyLtdf, pmf_norm, add_zero, sub_self]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rfl
  have h1 :
      ltdfCommitHidingGame nonLossyLtdf (PMF.pure ()) (fun _ x => x) 1
          (fun _ ct => PMF.pure (decide (ct.masked - ct.image = 1))) = PMF.pure true := by
    simp only [ltdfCommitHidingGame, ltdfLossyPublicKey, ltdfCommit, ProbComp.eval_uniform,
      nonLossyLtdf, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    simp [add_sub_cancel_left]
  rw [h0, h1, Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- **Negative attack 2a (non-injective evaluation breaks PKE decryption correctness)**: when
evaluation is replaced by the constant function `fun _ => 0` on `ZMod 2` with `invert _ := 0` and
identity hash, decrypting an encryption of any message `m : ZMod 2` fails with exact probability
`1 / 2`. -/
theorem nonInjective_decrypt_failure_prob (m : ZMod 2) :
    Pr[(PMF.uniformOfFintype (ZMod 2)).map fun x : ZMod 2 =>
      decide ((x + m) - (0 : ZMod 2) ≠ m)] = 1 / 2 := by
  rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true]
  have hcard :
      (Finset.univ.filter fun x : ZMod 2 =>
        decide ((x + m) - (0 : ZMod 2) ≠ m) = true).card = 1 := by
    fin_cases m <;> decide
  rw [Finset.dens_eq_card_div_card, hcard, ZMod.card]
  norm_num

/-- A 1-bit LTDF whose lossy branch collapses `ZMod 2` to `0`, witnessing that a constant
(non-injective) key allows deterministic commitment equivocation with success probability `1`. -/
noncomputable def constLossyLtdf : LossyTrapdoorFunction Bool Unit (ZMod 2) (ZMod 2) where
  sampleInj := PMF.pure (true, ())
  sampleLossy := PMF.pure false
  eval pk x := if pk then x else 0
  invert _ y := y
  lossyImageBound := 1
  invert_eval keys hkeys x := by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    rfl
  card_image_lossy pk hpk := by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hpk
    subst hpk
    decide

/-- **Negative attack 2b (non-injective key breaks commitment binding with probability `1`)**:
under the constant evaluation map `constLossyLtdf.eval false = fun _ => 0` with identity hash,
the commitment `⟨0, 0⟩` opens to both `(m₀ = 0, x₀ = 0)` and `(m₁ = 1, x₁ = 1)`, giving
`Game.succProbability = 1` and sharpness of `ltdfCommitBinding_succProbability_eq` (`1 = 1`). -/
theorem nonInjective_commitBinding_succProbability_eq_one :
    let B : LtdfPublicKey Bool Unit → PMF (LtdfEquivocation (ZMod 2) (ZMod 2) (ZMod 2)) :=
      fun _ => PMF.pure ⟨⟨0, 0⟩, 0, 0, 1, 1⟩
    Game.succProbability (ltdfCommitBindingGame constLossyLtdf (PMF.pure ()) (fun _ x => x) B) =
        1 ∧
      Game.advantage
        (constLossyLtdf.keyIndGameInj
          (ltdfBindingReduction constLossyLtdf (PMF.pure ()) (fun _ x => x) B))
        (constLossyLtdf.keyIndGameLossy
          (ltdfBindingReduction constLossyLtdf (PMF.pure ()) (fun _ x => x) B)) = 1 := by
  intro B
  have hgame :
      ltdfCommitBindingGame constLossyLtdf (PMF.pure ()) (fun _ x => x) B = PMF.pure true := by
    simp only [B, ltdfCommitBindingGame, ltdfLossyPublicKey, ltdfIsEquivocation, ltdfCommitVerify,
      constLossyLtdf, pmf_norm]
    rfl
  have hsucc :
      Game.succProbability (ltdfCommitBindingGame constLossyLtdf (PMF.pure ()) (fun _ x => x) B) =
        1 := by
    rw [hgame]
    simp [Game.succProbability]
  exact ⟨hsucc, (ltdfCommitBinding_succProbability_eq constLossyLtdf (PMF.pure ())
    (fun _ x => x) B).symm.trans hsucc⟩

end FiniteWitnesses

end Cslib.Crypto
