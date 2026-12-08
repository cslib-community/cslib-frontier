/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.HashAndSign.Concrete
import CslibFrontier.Crypto.Computational.KeyDerivation.Concrete
import CslibFrontier.Crypto.Computational.PedersenCommitment.Concrete
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked tests for concrete Pedersen, KDF, and hash-and-sign bounds

Standalone private regression suite exercising concrete hiding bounds, polynomial key-length fit,
conditional transfer steps, Leftover Hash Lemma extraction, unconditional singleton guessing,
query-schedule extraction on an input-reading oracle-PPT distinguisher (`#11067`), exact
hash-and-sign query preservation, and concrete boundary refutations (all declarations `private`,
zero exported user declarations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePedersenKdfHashSign

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
  Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Pedersen commitments on `d23` -/

section PedersenConcrete

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private def d23Key : schnorrGroups.Carrier d23 :=
  (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23

private theorem d23Key_ne_zero : d23Key ≠ 0 := by
  decide

example (adversary : Encryption.WordAdversary) (n : ℕ) :
    Game.advantage
      (schnorrGroups.pedersenScheme.hidingForKey ⟨d23, d23Key⟩ adversary false n)
      (schnorrGroups.pedersenScheme.hidingForKey ⟨d23, d23Key⟩ adversary true n) ≤ 0 :=
  schnorrGroups.indistinguishableWithin_pedersenHidingForKey d23 d23Key_ne_zero n () adversary
    trivial

example (adversary : Encryption.WordAdversary) :
    Game.advantage
      (schnorrGroups.pedersenHidingProbForKey ⟨d23, d23Key⟩ adversary false 128)
      (schnorrGroups.pedersenHidingProbForKey ⟨d23, d23Key⟩ adversary true 128) ≤ 2 / 2 ^ 128 :=
  schnorrGroups.indistinguishableWithin_pedersenHidingProbForKey d23 d23Key_ne_zero 128 ()
    adversary trivial

example (adversary : Encryption.WordAdversary) (n : ℕ) :
    Game.advantage
      (schnorrGroups.pedersenScheme.hidingGame
        (schnorrGroups.pedersenKeyDist fun _ => PMF.pure d23) adversary false n)
      (schnorrGroups.pedersenScheme.hidingGame
        (schnorrGroups.pedersenKeyDist fun _ => PMF.pure d23) adversary true n) ≤ 1 / 11 :=
  schnorrGroups.indistinguishableWithin_pedersenHidingGame (fun _ => PMF.pure d23)
    (m := fun _ => 11)
    (fun _ => by decide) (fun _ d hd => by
      rw [PMF.mem_support_pure_iff] at hd
      subst hd
      decide) n () adversary trivial

example (adversary : Encryption.WordAdversary) :
    Game.advantage
        (schnorrGroups.pedersenScheme.hidingGame
          (schnorrGroups.pedersenKeyDistProb fun _ => PMF.pure d23) adversary false 128)
        (schnorrGroups.pedersenScheme.hidingGame
          (schnorrGroups.pedersenKeyDistProb fun _ => PMF.pure d23) adversary true 128) ≤
      1 / 11 + 2 / 2 ^ 128 ∧
    Game.advantage
        (schnorrGroups.pedersenHidingProbGame (fun _ => PMF.pure d23) adversary false 128)
        (schnorrGroups.pedersenHidingProbGame (fun _ => PMF.pure d23) adversary true 128) ≤
      1 / 11 + 4 / 2 ^ 128 := by
  have hm : ∀ _ : ℕ, ∀ d ∈ (PMF.pure d23).support, 11 ≤ schnorrGroups.order d := fun _ d hd => by
    rw [PMF.mem_support_pure_iff] at hd
    subst hd
    decide
  exact
    ⟨schnorrGroups.indistinguishableWithin_pedersenHidingGame_pedersenKeyDistProb
        (fun _ => PMF.pure d23) (m := fun _ => 11) (fun _ => by decide) hm 128 () adversary trivial,
     schnorrGroups.indistinguishableWithin_pedersenHidingProbGame
        (fun _ => PMF.pure d23) (m := fun _ => 11) (fun _ => by decide) hm 128 () adversary trivial⟩

example : (1 : ℝ≥0) / 11 + 4 / 2 ^ 128 < 1 := by
  norm_num

private def d23ZeroKeyBreaker : Encryption.WordAdversary where
  choose _ _ := pure ((Nat.bits 0, Nat.bits 1), [])
  guess _ _ c := pure (decide (c = Nat.bits 2))

private theorem d23_zeroKey_breaks_hiding (n : ℕ) :
    Game.advantage
      (schnorrGroups.pedersenScheme.hidingForKey ⟨d23, 0⟩ d23ZeroKeyBreaker false n)
      (schnorrGroups.pedersenScheme.hidingForKey ⟨d23, 0⟩ d23ZeroKeyBreaker true n) = 1 := by
  have h0 : schnorrGroups.pedersenScheme.hidingForKey ⟨d23, 0⟩ d23ZeroKeyBreaker false n =
      PMF.pure false := by
    have hval : decide (schnorrGroups.encode d23 0 = Nat.bits 2) = false := by decide
    simp only [CommitmentScheme.hidingForKey, d23ZeroKeyBreaker, pedersenScheme, ProbComp.eval_pure,
      Bool.false_eq_true, false_and, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind,
      pedersenCommitPairLaw, PMF.bind_map, Function.comp_def, pedersenCommit, smul_zero, add_zero]
    have hzero : ((ofBits (Nat.bits 0) : ℕ) : ZMod (schnorrGroups.order d23)) = 0 := by decide
    simp only [hzero, zero_smul, hval, PMF.bind_const]
  have h1 : schnorrGroups.pedersenScheme.hidingForKey ⟨d23, 0⟩ d23ZeroKeyBreaker true n =
      PMF.pure true := by
    have hv0 : ValidPedersenMessage schnorrGroups d23 (Nat.bits 0) :=
      (schnorrGroups.validPedersenMessageBool_eq_true_iff d23 _).mp (by decide)
    have hv1 : ValidPedersenMessage schnorrGroups d23 (Nat.bits 1) :=
      (schnorrGroups.validPedersenMessageBool_eq_true_iff d23 _).mp (by decide)
    have hval : decide (schnorrGroups.encode d23 (schnorrGroups.generator d23) = Nat.bits 2) =
        true := by decide
    have hone : ((ofBits (Nat.bits 1) : ℕ) : ZMod (schnorrGroups.order d23)) = 1 := by decide
    simp only [CommitmentScheme.hidingForKey, d23ZeroKeyBreaker, pedersenScheme, ProbComp.eval_pure,
      true_and, hv0, hv1, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind,
      pedersenCommitPairLaw, PMF.bind_map, Function.comp_def, pedersenCommit, smul_zero, add_zero,
      hone, one_smul, hval, PMF.bind_const]
  rw [h0, h1]
  simp [Game.advantage, Game.succProbability]

private def d23BindingBreaker : ℕ → List Bool → ProbComp PedersenBindingOut :=
  fun _ _ => pure (Nat.bits 3, (Nat.bits 4, Nat.bits 5), (Nat.bits 2, Nat.bits 2))

private theorem d23_binding_nonvacuous (n : ℕ) :
    Game.succProbability
      (schnorrGroups.pedersenScheme.bindingGame (fun _ => PMF.pure ⟨d23, d23Key⟩)
        d23BindingBreaker n) = 1 := by
  have hcoll : schnorrGroups.pedersenScheme.isBindingCollision ⟨d23, d23Key⟩
      (Nat.bits 3, (Nat.bits 4, Nat.bits 5), (Nat.bits 2, Nat.bits 2)) = true := by
    decide
  simp [CommitmentScheme.bindingGame, d23BindingBreaker, hcoll, Game.succProbability]

example :
    ∃ C D : ℕ,
      (∀ h : schnorrGroups.Carrier d23,
        (encProd schnorrGroups.encDesc encBits (d23, schnorrGroups.encode d23 h)).length ≤
          C * ((schnorrGroups.encDesc d23).length + 1) ^ D) ∧
      (∀ n, ∀ key ∈ (schnorrGroups.pedersenKeyDistProb (fun _ => PMF.pure d23) n).support,
        (schnorrGroups.pedersenScheme.encodeKey key).length ≤
          C * ((schnorrGroups.encDesc d23).length + 1) ^ D) := by
  obtain ⟨C, D, h1, h2⟩ :=
    schnorrGroups.length_key_le_of_mem_support_pedersenKeyDistProb (fun _ => PMF.pure d23)
      (descLen := fun _ => (schnorrGroups.encDesc d23).length) fun _ d hd => by
        rw [PMF.mem_support_pure_iff] at hd
        subst hd
        exact le_rfl
  exact ⟨C, D, fun h => h1 0 d23 (by simp) h, h2⟩

/-- Discharged instantiation of both conditional binding transfer steps on the singleton class of
a constant-invalid binding adversary (whose induced DL extractor outputs `[]`, winning with
probability `1 / 11` when the uniform exponent happens to be `0` on `d23`). -/
private def emptyBindingAdv : ℕ → List Bool → ProbComp PedersenBindingOut :=
  fun _ _ => pure ([], ([], []), ([], []))

example :
    Game.SuccWithin
      (schnorrGroups.pedersenScheme.bindingGame
        (schnorrGroups.pedersenKeyDist fun _ => PMF.pure d23))
      (fun (_ : ℕ) (_ : Unit) A => A = emptyBindingAdv) (fun _ _ => 1 / 11) ∧
    Game.SuccWithin
      (schnorrGroups.pedersenScheme.bindingGame
        (schnorrGroups.pedersenKeyDistProb fun _ => PMF.pure d23))
      (fun (_ : ℕ) (_ : Unit) A => A = emptyBindingAdv) (fun n _ => 1 / 11 + 1 / 2 ^ n) := by
  let WithinDL : ℕ → Unit → (ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool)) → Prop :=
    fun _ _ D => D = schnorrGroups.pedersenToDLAdversary emptyBindingAdv
  have hDL : Game.SuccWithin (schnorrGroups.discreteLogGame fun _ => PMF.pure d23)
      WithinDL (fun _ _ => 1 / 11) := by
    intro n _ D hD
    subst hD
    have hprob : schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
        (schnorrGroups.pedersenToDLAdversary emptyBindingAdv) n =
        (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))).map fun α =>
          decide (((ofBits ([] : List Bool) : ℕ) : ZMod (schnorrGroups.order d23)) = α) := by
      simp [discreteLogGame, pedersenToDLAdversary, emptyBindingAdv, pmf_norm, PMF.map]
    rw [hprob]
    apply NNReal.coe_le_coe.mp
    simp only [Game.coe_succProbability, PMF.map_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, ZMod.card]
    have hcard : schnorrGroups.order d23 = 11 := rfl
    have h0 : ∀ α : ZMod (schnorrGroups.order d23),
        (true = decide (((ofBits ([] : List Bool) : ℕ) : ZMod (schnorrGroups.order d23)) = α)) ↔
          α = 0 := by
      decide
    simp [h0, hcard]
  exact
    ⟨schnorrGroups.succWithin_pedersenBindingGame_of_reduction (mapRes := fun _ _ => ())
        hDL (fun _ _ _ hA => hA ▸ rfl),
     schnorrGroups.succWithin_pedersenBindingGame_pedersenKeyDistProb_of_reduction
        (mapRes := fun _ _ => ()) hDL (fun _ _ _ hA => hA ▸ rfl)⟩

end PedersenConcrete

/-! ### 2. Key derivation: plain transfers, Leftover Hash Lemma, guessing, and query bound -/

section KDFConcrete

private noncomputable def zmod3PairLaw : PMF (ZMod 3 × ZMod 3) := do
  let x ← PMF.uniformOfFintype (ZMod 3)
  let y ← PMF.uniformOfFintype (ZMod 3)
  return (x, y)

private theorem realOutput_zmod3_eq (D : ZMod 3 → ZMod 3 → PMF Bool) :
    KeyDerivation.realOutput zmod3PairLaw Prod.fst (fun p => p.1 + p.2) D =
      KeyDerivation.idealOutput zmod3PairLaw Prod.fst (PMF.uniformOfFintype (ZMod 3)) D := by
  simp only [KeyDerivation.realOutput, KeyDerivation.idealOutput, zmod3PairLaw, pmf_norm,
    PMF.bind_const]
  exact congrArg _ (funext fun x => PMF.uniformOfFintype_bind_add_left x fun z => D x z)

example (encX encZ : ZMod 3 ↪ List Bool) :
    Game.IndistinguishableWithin
      (fun W n => distinguishingGame
        (KeyDerivation.realEnsemble encX encZ (fun _ => zmod3PairLaw) Prod.fst
          (fun p => p.1 + p.2) n) (W n))
      (fun W n => distinguishingGame
        (KeyDerivation.idealEnsemble encX encZ (fun _ => zmod3PairLaw) Prod.fst
          (fun _ => PMF.uniformOfFintype (ZMod 3)) n) (W n))
      (fun (_ : ℕ) (_ : Unit) (_ : ℕ → List Bool → ProbComp Bool) => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (KeyDerivation.realGame (fun _ => zmod3PairLaw)
        ((fun x : ZMod 3 => decide (x = 0)) ∘ Prod.fst) (fun p => p.1 + p.2))
      (KeyDerivation.idealGame (fun _ => zmod3PairLaw)
        ((fun x : ZMod 3 => decide (x = 0)) ∘ Prod.fst)
        (fun _ => PMF.uniformOfFintype (ZMod 3)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hconc : Game.IndistinguishableWithin
      (KeyDerivation.realGame (fun _ => zmod3PairLaw) Prod.fst (fun p => p.1 + p.2))
      (KeyDerivation.idealGame (fun _ => zmod3PairLaw) Prod.fst
        (fun _ => PMF.uniformOfFintype (ZMod 3)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun _ _ D _ => by
      simp [KeyDerivation.realGame, KeyDerivation.idealGame, realOutput_zmod3_eq]
  exact
    ⟨KeyDerivation.indistinguishableWithin_realEnsemble_of_reduction (mapRes := fun _ _ => ())
        hconc (fun _ _ _ _ => trivial),
     KeyDerivation.indistinguishableWithin_comp_info_of_reduction (mapRes := fun _ _ => ())
        hconc (fun _ _ _ _ => trivial)⟩

example :
    ¬ Game.IndistinguishableWithin
        (KeyDerivation.realGame (fun _ => PMF.pure ()) id (fun _ => false))
        (KeyDerivation.idealGame (fun _ => PMF.pure ()) id (fun _ => PMF.uniformOfFintype Bool))
        (fun (_ : ℕ) (_ : Unit) (_ : KeyDerivation.Distinguisher Unit Bool) => True)
        (fun _ _ => 1 / 4) := by
  intro h
  have hle := h 0 () (fun _ _ z => pure z) trivial
  have h1 : KeyDerivation.realGame (fun _ => PMF.pure ()) id (fun _ => false)
      (fun _ _ z => pure z) 0 = PMF.pure false := by
    simp [KeyDerivation.realGame, KeyDerivation.realOutput]
  have h2 : KeyDerivation.idealGame (fun _ => PMF.pure ()) (id : Unit → Unit)
      (fun _ => PMF.uniformOfFintype Bool) (fun _ _ z => pure z) 0 = PMF.uniformOfFintype Bool := by
    simp [KeyDerivation.idealGame, KeyDerivation.idealOutput]
  rw [h1, h2] at hle
  have hadv : Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) = 1 / 2 := by
    apply NNReal.eq
    rw [Game.coe_guessingAdvantage]
    simp
  rw [hadv] at hle
  exact absurd (NNReal.coe_le_coe.mpr hle) (by norm_num)

example {Side Input Seed : Type} [Finite Side] [Fintype Input] [Finite Seed]
    (side : ℕ → PMF Side) (source : ℕ → Side → PMF Input) (seed : ℕ → PMF Seed)
    (hash : Seed → Input → BitString 128) (hhash : ∀ n, IsTwoUniversal (seed n) hash)
    (hsource : ∀ n, ∀ info ∈ (side n).support, PMF.IsSource (source n info) 384 0) :
    Game.IndistinguishableWithin
      (KeyDerivation.realGame (fun n => KeyDerivation.extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun ((_, x), s) => hash s x))
      (KeyDerivation.idealGame (fun n => KeyDerivation.extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun _ => PMF.uniformOfFintype (BitString 128)))
      (fun (_ : ℕ) (_ : Unit) (_ : KeyDerivation.Distinguisher (Side × Seed) (BitString 128)) =>
        True)
      (fun _ _ => 1 / 2 ^ 129) := by
  have hk : ∀ _ : ℕ, Real.logb 2 (Fintype.card (BitString 128)) +
      2 * Real.logb 2 (((1 : ℝ≥0) / 2 ^ 128 : ℝ≥0) : ℝ)⁻¹ ≤ 384 := by
    intro _
    have hcard : (Fintype.card (BitString 128) : ℝ) = (2 : ℝ) ^ (128 : ℕ) := by
      dsimp only [BitString]
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hinv : (((1 : ℝ≥0) / 2 ^ 128 : ℝ≥0) : ℝ)⁻¹ = (2 : ℝ) ^ (128 : ℕ) := by
      rw [one_div, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, inv_inv]
    rw [hcard, hinv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  refine (KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le side source seed hash hhash
    (fun _ => 384) (fun _ => 0) (fun _ => 1 / 2 ^ 128) (fun _ => by positivity) hsource hk).mono
    fun _ _ => by
      rw [zero_add, div_div, ← pow_succ]

example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (bound : F.Desc → ℕ)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ 384 ≤ F.order d)
    (D : F.withSeed.KDFDistinguisher) (n : ℕ) :
    Game.advantage
      (F.withSeed.kdfRealGame (F.seededSetup setup (F.linearHashSeedLen (fun _ => 128) bound))
        (F.linearHashKDF (fun _ => 128) bound) D n)
      (F.withSeed.kdfIdealGame (F.seededSetup setup (F.linearHashSeedLen (fun _ => 128) bound))
        (fun _ => 128) D n) ≤ 1 / 2 ^ 129 := by
  have h := F.indistinguishableWithin_linearHashKDF setup (fun _ => 128) bound
    (fun _ => 128) (fun _ => 2 ^ 384) (fun _ => by positivity) (fun _ _ _ => rfl) hbound hq
    n () D trivial
  refine h.trans_eq ?_
  dsimp only
  have hdiv : (2 : ℝ≥0) ^ 128 / ((2 ^ 384 : ℕ) : ℝ≥0) = ((1 : ℝ≥0) / 2 ^ 128) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← pow_mul, div_eq_mul_inv]
    have h384 : (2 : ℝ≥0) ^ 384 = (2 : ℝ≥0) ^ 128 * (2 : ℝ≥0) ^ (128 * 2) := by rw [← pow_add]
    rw [h384, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hdiv, NNReal.sqrt_sq, div_div, ← pow_succ]

example (A : KeyDerivation.GuessFamilyAdversary (fun _ => BitString 64)
    (fun _ => BitString (64 + 128))) :
    Game.succProbability (KeyDerivation.guessOutput (PMF.uniformOfFintype (BitString (64 + 128)))
      (Fin.take 64 (Nat.le_add_right 64 128)) (A 0)) ≤ 1 / 2 ^ 128 :=
  KeyDerivation.succWithin_guessOutput_bitString_take (fun _ => 64) (fun _ => 128) 0 () A trivial

example (A : KeyDerivation.GuessFamilyAdversary (fun _ => Unit) (fun _ => ZMod 11)) :
    Game.succProbability (KeyDerivation.guessOutput (PMF.uniformOfFintype (ZMod 11))
      (fun _ => ()) (A 0)) ≤ 1 / 11 := by
  simpa using KeyDerivation.succWithin_guessOutput_uniform_const
    (S := fun _ => ZMod 11) (X := fun _ => Unit) (fun _ => ()) 0 () A trivial

example (p : PMF (ZMod 5))
    (A : KeyDerivation.GuessFamilyAdversary (fun _ => ZMod 5) (fun _ => ZMod 5 × ZMod 11)) :
    Game.succProbability (KeyDerivation.guessOutput
      (p.bind fun x => (PMF.uniformOfFintype (ZMod 11)).map (x, ·)) Prod.fst (A 0)) ≤ 1 / 11 := by
  simpa using KeyDerivation.succWithin_guessOutput_prod_fst
    (X := fun _ => ZMod 5) (Y := fun _ => ZMod 11) (fun _ => p) 0 () A trivial

private def roHeadDistinguisher : KeyDerivation.WordRODistinguisher (fun n => BitString n) :=
  fun _ _ key => pure (key.headD false)

example (n : ℕ) (x : BitString n) :
    roHeadDistinguisher n x [false] ≠ roHeadDistinguisher n x [true] := by
  intro h
  have h' := congrArg (fun p => (ProbOracleComp.runWith
    (fun (_ : Unit × List Bool) (_ : Unit) => PMF.pure ([], ())) p ()).map Prod.fst true) h
  simp [roHeadDistinguisher, ProbOracleComp.runWith_pure] at h'

private theorem isPPT_roHeadDistinguisher :
    roHeadDistinguisher.IsPPT (fun n => encBitString n) := by
  change IsOraclePPTOn (Operation := Unit) (KeyDerivation.encWordROInput (fun n => encBitString n))
    encBool (fun p => pure (p.key.headD false))
  have hc : ComputableInPolyTime
      (fun p : KeyDerivation.WordROInput (fun n => BitString n) => p.key.headD false)
      (KeyDerivation.encWordROInput (fun n => encBitString n)) encBool := by
    let toRaw : KeyDerivation.WordROInput (fun n => BitString n) → ℕ × List Bool × List Bool :=
      fun p => (p.secParam, encBitString p.secParam p.sideInfo, p.key)
    have hraw : ComputableInPolyTime toRaw
        (KeyDerivation.encWordROInput (fun n => encBitString n))
        (encProd encUnary (encProd encBits encBits)) :=
      ComputableInPolyTime.of_eq fun p => by
        simp [toRaw, KeyDerivation.encWordROInput_apply, encProd_apply]
    have hkey : ComputableInPolyTime
        (fun p : KeyDerivation.WordROInput (fun n => BitString n) => p.key)
        (KeyDerivation.encWordROInput (fun n => encBitString n)) encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        ((ComputableInPolyTime.snd encUnary (encProd encBits encBits)).comp hraw)
    exact (show ComputableInPolyTime (fun bs : List Bool => bs.headD false) encBits encBool by
      fun_prop).comp hkey
  exact hc.isOraclePPTOn

example {sample : ∀ n, PMF (BitString n)} {info : ∀ n, BitString n → BitString n} :
    ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧
      ∀ n, ∀ s ∈ (sample n).support, ∀ t ∈ (PMF.uniformOfFintype (BitString n)).support,
        (roHeadDistinguisher n (info n s) (encBitString n t)).IsQueryBounded (Q n) := by
  let sampleT : ∀ n, ProbComp (BitString n) :=
    fun n => BitString.ofList n <$> BitString.sampleList n
  have hsampleT_eval (n : ℕ) :
      ProbComp.eval (sampleT n) = PMF.uniformOfFintype (BitString n) := by
    simp only [sampleT, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
      PMF.map_comp, Function.comp_def, BitString.ofList_ofFn]
    exact PMF.map_id _
  obtain ⟨Q, hQcomp, hQbound⟩ := KeyDerivation.exists_roQueryBound
    (encT := fun n => encBitString n) (sampleT := sampleT)
    (maxX := fun n => n) (maxT := fun n => n) .id' .id'
    (fun n s _ => by simp [encBitString_apply])
    (fun n t _ => by simp [encBitString_apply])
    isPPT_roHeadDistinguisher
  exact ⟨Q, hQcomp, fun n s hs t _ => hQbound n s hs t (by simp [hsampleT_eval])⟩

end KDFConcrete

/-! ### 3. Hash-and-sign signatures: key-support fit, query preservation, and refutation -/

section HashAndSignConcrete

private def echoSig : SignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ msg _ sig hsig
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    exact beq_self_eq_true _

private theorem sigLen_echoSig (n : ℕ) (keys : List Bool × List Bool)
    (_ : keys ∈ (ProbComp.eval (echoSig.keyGen n)).support)
    (msg : List Bool) (hmsg : msg.length = n) (sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (echoSig.sign keys.2 msg)).support) :
    sig.length ≤ id n := by
  change sig ∈ (ProbComp.eval (pure msg)).support at hsig
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
  subst hsig
  exact hmsg.le

private def constHash (s _ : List Bool) : List Bool := s

private theorem polyTime_constHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.fst encBits encBits

private theorem length_constHash (s msg : List Bool) : (constHash s msg).length = s.length := rfl

example (n : ℕ) (pk₀ : List Bool) :
    (HashAndSign.baseForger constHash id
      (WordSignatureScheme.fixedPairForger id [] [true]) n pk₀).IsQueryBounded 1 ∧
    (∀ pk sk, (pk, sk) ∈ (ProbComp.eval (HashAndSign.keyGen echoSig n)).support →
      pk.length ≤ HashAndSign.hashKeyLen (fun _ => 0) n ∧
      sk.length ≤ HashAndSign.hashKeyLen (fun _ => 0) n) :=
  ⟨HashAndSign.isQueryBounded_baseForger constHash id
      (WordSignatureScheme.fixedPairForger id [] [true]) fun _ _ =>
        WordSignatureScheme.isQueryBounded_fixedPairForger id [] [true] n _,
    fun _ _ hmem =>
      HashAndSign.length_key_le_hashKeyLen_of_mem_support echoSig (fun keys hkeys => by
        change keys ∈ (ProbComp.eval (pure ([], []))).support at hkeys
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
        subst hkeys
        simp) hmem⟩

example :
    ¬ (HashAndSign.scheme echoSig constHash polyTime_constHash length_constHash).EUFCMA ∧
    ∀ n : ℕ, Game.succProbability (ProbComp.eval
      ((HashAndSign.scheme echoSig constHash polyTime_constHash length_constHash).eufCmaGame
        (WordSignatureScheme.fixedPairForger id [] [true]) n)) = 1 :=
  ⟨HashAndSign.not_eufCMA_scheme_of_collision echoSig constHash polyTime_constHash length_constHash
      (m₀ := []) (m₁ := [true]) (List.cons_ne_nil true []) (fun _ => rfl),
    fun n => HashAndSign.succProbability_eufCmaGame_fixedCollisionForger echoSig constHash
      polyTime_constHash length_constHash sigLen_echoSig (List.cons_ne_nil true [])
      (fun _ => rfl) n⟩

end HashAndSignConcrete

end CslibFrontierTests.Crypto.ConcretePedersenKdfHashSign
