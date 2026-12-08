/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.KZG.Concrete
import CslibFrontier.Crypto.Protocols.BulletproofIPA.Concrete
import CslibFrontier.Crypto.Protocols.PietrzakVDF.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontierTests.Crypto.KZG
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units

set_option linter.privateModule false

/-!
# Concrete Security and Non-Vacuity Tests for KZG, Bulletproofs IPA, and Pietrzak VDF

Concrete `(t, q, ε)` instantiations, non-shadow extraction/reduction tests, input-reading PPT
adversary witnesses, and non-vacuity refutations exercising:
1. `CslibFrontier.Crypto.Protocols.KZG.Concrete`
2. `CslibFrontier.Crypto.Protocols.BulletproofIPA.Concrete`
3. `CslibFrontier.Crypto.Protocols.PietrzakVDF.Concrete`
-/

namespace CslibFrontierTests.Crypto.ConcreteKzgIpaVdf

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open Cslib.Crypto.Protocols.KZG
open Cslib.Crypto.Protocols.BulletproofIPA
open Cslib.Crypto.Protocols.PietrzakVDF
open CslibFrontierTests.Crypto.KZG
open Turing Turing.MultiTapeTM
open NNReal

section KzgTests

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

/-- Concrete single-point KZG equivocation and extracted asymmetric `t`-SDH witness on
`testPairing` (`d11`, `τ = 7`, `comm = 3`, `point = 4`, `(5, 3)` vs `(8, 2)`). -/
private theorem kzg_testPairing_singleSrs_equivocation_d11 :
    let srs := KzgSingleSrs.setup testPairing d11 3 7
    let b : KzgBindOutput testPairing d11 := ⟨3, 4, 5, 3, 8, 2⟩
    isEvalEquivocation testPairing srs b = true ∧
      isSdhSolution testPairing srs (kzgExtractSdh b) = true ∧
      (kzgExtractSdh b).witness = 4 := by
  intro srs b
  have hv1 : kzgVerifySingle srs.toKZGSRS 3 4 5 3 = true := by
    rw [kzgVerifySingle_toKZGSRS_setup, kzgVerifySingle_eq_true_iff]
    simp only [KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, PrimeFieldGroups.primeFields, PrimeOrderGroupFamily.self,
      smul_eq_mul, mul_one]
    decide
  have hv2 : kzgVerifySingle srs.toKZGSRS 3 4 8 2 = true := by
    rw [kzgVerifySingle_toKZGSRS_setup, kzgVerifySingle_eq_true_iff]
    simp only [KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, PrimeFieldGroups.primeFields, PrimeOrderGroupFamily.self,
      smul_eq_mul, mul_one]
    decide
  have hne : (5 : ZMod (testPairing.G₀.order d11)) ≠ 8 := by decide
  have heq : isEvalEquivocation testPairing srs b = true := by
    simp only [isEvalEquivocation, b, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hne, hv1⟩, hv2⟩
  have hsdh : isSdhSolution testPairing srs (kzgExtractSdh b) = true := by
    simp only [isSdhSolution, srs, kzgExtractSdh, b, hne, ↓reduceIte, KzgSingleSrs.setup,
      decide_eq_true_eq]
    rw [kzgExtractTrapdoor_equivocation_zmod11.2.2.1]
    simp only [bilinearOfSmulGenerator_apply, smul_eq_mul, mul_one]
    decide
  refine ⟨heq, hsdh, ?_⟩
  simp only [kzgExtractSdh, b, hne, ↓reduceIte]
  exact kzgExtractTrapdoor_equivocation_zmod11.2.2.1

/-- Non-trivial input-reading KZG binding adversary that reads `srs.g0Pow 0` from the SRS input
word and targets `τ = 0` (`comm = 0`, `point = 1`, `(0, 0)` vs `(1, srs.g0Pow 0)`). -/
private def kzgSrsReaderAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) : KzgBindAdversary P d :=
  fun _ _ srs => pure ⟨0, 1, 0, 0, 1, srs.g0Pow 0⟩

private theorem headD_ofFn_encKzgSingleSrs (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (srs : KzgSingleSrs P desc d) :
    (List.ofFn fun i : Fin (d + 1) => P.G₀.encode desc (srs.g0Pow i)).getD 0 [] =
      P.G₀.encode desc (srs.g0Pow 0) := by
  simp [List.ofFn_succ]

private theorem computableInPolyTime_kzgSrsReaderAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) :
    ComputableInPolyTime
      (fun x : KzgSrsInput P d =>
        toKzgBindWord x.groupParameters ⟨0, 1, 0, 0, 1, x.srs.g0Pow 0⟩)
      (encKzgSrsInput P d) encKzgBindWord := by
  have hd : ComputableInPolyTime (fun x : KzgSrsInput P d => x.groupParameters)
      (encKzgSrsInput P d) P.G₀.encDesc := by fun_prop
  have hsrsBits : ComputableInPolyTime
      (fun x : KzgSrsInput P d => encKzgSingleSrs P x.groupParameters (d x.secParam) x.srs)
      (encKzgSrsInput P d) encBits :=
    encKzgSrsInput_srs_polyTime P d ComputableInPolyTime.id'
  have hsrsPair : ComputableInPolyTime
      (fun x : KzgSrsInput P d =>
        (List.ofFn fun i : Fin (d x.secParam + 1) =>
            P.G₀.encode x.groupParameters (x.srs.g0Pow i),
          P.G₁.encode x.groupParameters x.srs.g1Tau))
      (encKzgSrsInput P d) (encProd (encList encBits) encBits) :=
    hsrsBits.of_enc_eq fun _ => rfl
  have hsrsList : ComputableInPolyTime
      (fun x : KzgSrsInput P d =>
        List.ofFn fun i : Fin (d x.secParam + 1) =>
          P.G₀.encode x.groupParameters (x.srs.g0Pow i))
      (encKzgSrsInput P d) (encList encBits) :=
    hsrsPair.fst'
  have hg0 : ComputableInPolyTime
      (fun x : KzgSrsInput P d => P.G₀.encode x.groupParameters (x.srs.g0Pow 0))
      (encKzgSrsInput P d) encBits :=
    (ComputableInPolyTime.listGetDWithInput hsrsList (ComputableInPolyTime.const 0) []).of_enc_eq
      fun x =>
        congrArg encBits (headD_ofFn_encKzgSingleSrs P x.groupParameters (d x.secParam) x.srs).symm
  have h0 : ComputableInPolyTime (fun x : KzgSrsInput P d => P.G₀.encode x.groupParameters 0)
      (encKzgSrsInput P d) encBits := by
    have hs : ComputableInPolyTime (fun x : KzgSrsInput P d =>
        P.G₀.smul (x.groupParameters, 0,
          P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)))
        (encKzgSrsInput P d) encBits := by polytime
    exact hs.of_enc_eq fun x => by
      simp only [P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  have h1 : ComputableInPolyTime (fun _ : KzgSrsInput P d => (1 : ℕ))
      (encKzgSrsInput P d) encNat := ComputableInPolyTime.const 1
  have hz : ComputableInPolyTime (fun _ : KzgSrsInput P d => (0 : ℕ))
      (encKzgSrsInput P d) encNat := ComputableInPolyTime.const 0
  have h1val : ComputableInPolyTime
      (fun x : KzgSrsInput P d => (1 : ZMod (P.G₀.order x.groupParameters)).val)
      (encKzgSrsInput P d) encNat := by
    refine h1.of_enc_eq fun x => ?_
    have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order _).one_lt⟩
    exact congrArg encNat (ZMod.val_one (P.G₀.order x.groupParameters))
  refine (encKzgBindWord_mk_polyTime h0 h1val hz h0 h1val hg0).of_enc_eq fun x => ?_
  have : NeZero (P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order _).ne_zero⟩
  simp only [toKzgBindWord, ZMod.val_zero]

/-- `kzgSrsReaderAttacker` is strict PPT, reads `srs.g0Pow 0`, and breaks both `kzgEvalBindingGame`
and the reduced `kzgSdhGame` on `testPairing` at `d11` with probability at least `1 / 11`. -/
private theorem kzg_srsReader_d11_nonVacuity (d : ℕ → ℕ) (n : ℕ) :
    (kzgSrsReaderAttacker testPairing d).IsPPT ∧
      (kzgBindToSdhAdversary (kzgSrsReaderAttacker testPairing d)).IsPPT ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
        (fun _ => PMF.pure d11) d (kzgSrsReaderAttacker testPairing d) n) ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgSdhGame testPairing
        (fun _ => PMF.pure d11) d (kzgBindToSdhAdversary (kzgSrsReaderAttacker testPairing d))
        n) := by
  have hppt : (kzgSrsReaderAttacker testPairing d).IsPPT := by
    refine (computableInPolyTime_kzgSrsReaderAttacker testPairing d).isPPTOn.congr fun x => ?_
    dsimp only [kzgSrsReaderAttacker]
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  have heq : kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        (kzgSrsReaderAttacker testPairing d) n =
      kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        (kzgZeroTauAttacker testPairing d) n := by
    simp only [kzgEvalBindingGame]
    refine congrArg ((PMF.pure d11).bind) (funext fun desc => ?_)
    refine congrArg _ (funext fun τ => ?_)
    dsimp only [kzgSrsReaderAttacker, kzgZeroTauAttacker]
    have hg0 : (KzgSingleSrs.setup testPairing desc (d n) τ).g0Pow 0 =
        testPairing.G₀.generator desc := by
      simp [KzgSingleSrs.setup]
    simp only [hg0]
  have hlow : (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
      (fun _ => PMF.pure d11) d (kzgSrsReaderAttacker testPairing d) n) := by
    rw [heq]
    simpa [d11] using succProbability_kzgZeroTauAttacker_ge testPairing d11 d n
  exact ⟨hppt, isPPT_kzgBindToSdhAdversary hppt, hlow,
    hlow.trans (succProbability_kzgEvalBindingGame_le testPairing (fun _ => PMF.pure d11) d
      (kzgSrsReaderAttacker testPairing d) n)⟩

/-- Non-vacuity refutation for `PairingGroupFamily.AsymmetricTSDH` on `testPairing` with constant
group `d11`. Referenced by the hardness-assumption inventory (`assumptions.md`). -/
private theorem not_asymmetricTSDH_const_d11 (d : ℕ → ℕ) :
    ¬ testPairing.AsymmetricTSDH (fun _ => PMF.pure d11) d :=
  not_asymmetricTSDH_const_group testPairing d11 d

end KzgTests

section BulletproofIpaTests

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

/-- Concrete non-vacuity of challenge-square collisions over `ZMod 3`: `(ZMod 3)ˣ` has only `±1`,
so any pair of unit challenges collides on squares with probability `1`. -/
private theorem ipa_challengeCollision_zmod3_bound (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame (fun _ => ZMod 3) (fun _ => 2) n) = 1 := by
  classical
  have hsq : ∀ x : Fin 2 → (ZMod 3)ˣ, (x 0).val ^ 2 = (x 1).val ^ 2 := by decide
  have hall : ipaChallengeCollisionGame (fun _ => ZMod 3) (fun _ => 2) n = PMF.pure true := by
    simp only [ipaChallengeCollisionGame, Bind.bind, Pure.pure]
    conv_lhs =>
      arg 2; ext x
      rw [decide_eq_true (⟨0, 1, by decide, hsq x⟩ :
        ∃ i j : Fin 2, i ≠ j ∧ (x i).val ^ 2 = (x j).val ^ 2)]
    exact PMF.bind_const _ (PMF.pure true)
  rw [hall, Game.succProbability]
  simp

/-- Concrete `ZMod 7` square-collision check at `m = 2`: `ipaChallengeCollisionGame` wins with
probability at most `2.choose 2 * 2 / (7 - 1) = 1 / 3`. -/
private theorem ipa_challengeCollision_zmod7_bound (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame (fun _ => ZMod 7) (fun _ => 2) n) ≤
      (1 : ℝ≥0) / 3 := by
  have hbound := succProbability_ipaChallengeCollisionGame_le (fun _ => ZMod 7) (fun _ => 2) n
  refine hbound.trans_eq ?_
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  rw [hcard]
  norm_num

/-- Concrete `128`-bit (`|F n| ≥ 2^128 + 1`) challenge-collision bound for `m = 4`:
`4.choose 2 * 2 / 2^128 = 12 / 2^128`. -/
private theorem ipa_challengeCollision_128bit_bound (F : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hCard : ∀ n, 2 ^ 128 + 1 ≤ Fintype.card (F n)) (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame F (fun _ => 4) n) ≤
      (12 : ℝ≥0) / (2 ^ 128 : ℕ) := by
  have hbound := succProbability_ipaChallengeCollisionGame_le F (fun _ => 4) n
  refine hbound.trans ?_
  have hnum : ((Nat.choose 4 2 * 2 : ℕ) : ℝ≥0) = 12 := by
    exact_mod_cast (by decide : Nat.choose 4 2 * 2 = 12)
  have hden : ((2 ^ 128 : ℕ) : ℝ≥0) ≤ ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hCard n))
  rw [hnum]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Standard-basis IPA generators in `(Fin m → F) × (Fin m → F) × F`, satisfying
`IsEmpty (DLRelation ...)` and non-surjectivity (`¬ HasIpaWitness ... (0, 0, 1)`). -/
private def stdIpaGens (F : Type) [CommSemiring F] (m : ℕ) :
    IPAGens F ((Fin m → F) × (Fin m → F) × F) m where
  g i := (Pi.single i 1, 0, 0)
  h i := (0, Pi.single i 1, 0)
  u := (0, 0, 1)

private theorem isEmpty_dlRelation_stdIpaGens (F : Type) [Field F] (m : ℕ) :
    IsEmpty (DLRelation (stdIpaGens F m)) := by
  refine ⟨fun rel => ?_⟩
  have hsum := rel.sum_eq_zero
  have ha0 : ∀ i, rel.coeffs.a i = 0 := fun i => by
    have hi := congrFun (congrArg Prod.fst hsum) i
    simpa [ipaBasisCommit, stdIpaGens, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
      Finset.sum_ite_eq'] using hi
  have hb0 : ∀ i, rel.coeffs.b i = 0 := fun i => by
    have hi := congrFun (congrArg (fun p => p.2.1) hsum) i
    simpa [ipaBasisCommit, stdIpaGens, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      Pi.single_apply, Finset.sum_ite_eq'] using hi
  have hz0 : rel.coeffs.z = 0 := by
    have hz := congrArg (fun p => p.2.2) hsum
    simpa [ipaBasisCommit, stdIpaGens, Prod.snd_sum] using hz
  rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hz'
  · exact hi (ha0 i)
  · exact hi (hb0 i)
  · exact hz' hz0

/-- Non-surjectivity witness for `stdIpaGens`: target `(0, 0, 1)` has no IPA witness whenever
`m` is positive or zero, confirming `ipaNoWitnessSoundnessGame` is satisfiable on `stdIpaGens`. -/
private theorem not_hasIpaWitness_stdIpaGens (F : Type) [Field F] (m : ℕ) :
    ¬ HasIpaWitness (stdIpaGens F m) ((0, 0, 1) : (Fin m → F) × (Fin m → F) × F) := by
  rintro ⟨w, hw⟩
  have ha0 : ∀ i, w.a i = 0 := fun i => by
    have hi := congrFun (congrArg Prod.fst hw) i
    simpa [ipaCommit, stdIpaGens, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
      Finset.sum_ite_eq'] using hi
  have hdot : dotProduct w.a w.b = 0 := by
    simp [dotProduct, ha0]
  have hz : dotProduct w.a w.b = (1 : F) := by
    have hp := congrArg (fun p => p.2.2) hw
    simpa [ipaCommit, stdIpaGens, Prod.snd_sum] using hp
  exact one_ne_zero (hz.symm.trans hdot)

/-- Concrete `4`-round information-theoretic IPA soundness in `stdIpaGens F (2 ^ 4)`, paired with
zero `DLRelation` probability on `ipaDLRelationGame`. -/
private theorem ipa_stdBasis_concrete (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)]
    (prover : IpaProver F (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4))
    (adv : IpaDLAdversary F (fun _ => 4)) (n : ℕ) :
    Game.succProbability (ipaNoWitnessSoundnessGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)) prover n) ≤
      (24 : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) ∧
    Game.succProbability (ipaDLRelationGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)) adv n) = 0 := by
  refine ⟨?_, ?_⟩
  · simpa using succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4))
      (fun n => isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4)) prover n
  · rw [ipaDLRelationGame_eq_pure_false_of_isEmpty _ _ _ _ _
      (isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4)), Game.succProbability]
    simp

/-- Asymptotic IPA soundness in `4`-round relation-free growing fields (`hGrow`). -/
private theorem ipa_asymptotic_recovery (F G : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (gens : ∀ n, IPAGens (F n) (G n) (2 ^ 4))
    (hNo : ∀ n, IsEmpty (DLRelation (gens n)))
    (hGrow : ∀ n, 2 ^ n + 1 ≤ Fintype.card (F n)) :
    Game.Indistinguishable (ipaNoWitnessSoundnessGame F G (fun _ => 4) gens)
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine ipaInteractive_indistinguishable_of_noRelation F G (fun _ => 4) gens hNo ?_
  have hgeom : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) := negligible_geometric (by norm_num)
  have h24 : Negligible (fun n => (24 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) := by
    simpa only [mul_comm, Nat.cast_ofNat] using
      hgeom.polynomiallyBounded_mul (PolynomiallyBounded.const 24)
  refine negligible_of_le h24 fun n => ?_
  have hden : ((2 ^ n : ℕ) : ℝ≥0) ≤ ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hGrow n))
  have hle : ((6 * 4 : ℕ) : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) ≤
      (24 : ℝ≥0) / ((2 ^ n : ℕ) : ℝ≥0) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  refine hle.trans_eq ?_
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← one_div, ← one_div_pow]

/-- Asymptotic IPA soundness in relation-free standard-basis modules `stdIpaGens (F n) (2 ^ 4)`. -/
private theorem ipa_stdBasis_asymptotic (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] (hGrow : ∀ n, 2 ^ n + 1 ≤ Fintype.card (F n)) :
    Game.Indistinguishable (ipaNoWitnessSoundnessGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)))
      (fun _ _ => PMF.pure false) (fun _ => True) :=
  ipa_asymptotic_recovery F (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
    (fun n => stdIpaGens (F n) (2 ^ 4))
    (fun n => isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4)) hGrow

private def gens11_0 : IPAGens (ZMod 11) (ZMod 11) 1 where
  g _ := 1
  h _ := 2
  u := 3

private def gens11_1 : IPAGens (ZMod 11) (ZMod 11) 2 where
  g := ![1, 2]
  h := ![3, 4]
  u := 1

private def w11_0 : IPAWitness (ZMod 11) 1 where
  a _ := 2
  b _ := 5

private def w11_1 : IPAWitness (ZMod 11) 2 where
  a := ![1, 3]
  b := ![2, 4]

private noncomputable def honestProver11_0 :
    IpaProver (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 0) where
  State := fun _ => Unit
  init := fun _ => PMF.pure ((), ipaCommit gens11_0 w11_0)
  roundStep := fun _ _ _ => PMF.pure (⟨0, 0⟩, fun _ => ())
  final := fun _ _ => PMF.pure (w11_0.a 0, w11_0.b 0)

private noncomputable def honestProver11_1 :
    IpaProver (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 1) where
  State := fun _ => Option (ZMod 11)ˣ
  init := fun _ => PMF.pure (none, ipaCommit gens11_1 w11_1)
  roundStep := fun _ _ _ => PMF.pure (ipaCrossTerms (k := 0) gens11_1 w11_1, fun x => some x)
  final := fun _ s =>
    let x := s.getD 1
    let wf := ipaFoldWitness (k := 0) w11_1 x
    PMF.pure (wf.a 0, wf.b 0)

/-- Prime-order `ZMod 11` knowledge-extraction test at `k = 0`: `ipaWitnessExtractGame` equals
`ipaAcceptGame` (`1`), while `ipaDLRelationGame` equals `0` despite nonempty `DLRelation`. -/
private theorem ipa_primeOrder_zmod11_zero_rounds :
    Game.succProbability (ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 0)
        (fun _ => gens11_0) honestProver11_0 0) = 1 ∧
      Game.succProbability (ipaWitnessExtractGame (fun _ => ZMod 11) (fun _ => ZMod 11)
        (fun _ => 0) (fun _ => gens11_0) honestProver11_0 0) = 1 ∧
      Game.succProbability (ipaDLRelationGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 0)
        (fun _ => gens11_0) (ipaTreeExtractor (fun _ => gens11_0) honestProver11_0) 0) = 0 := by
  have hacc : ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 0)
      (fun _ => gens11_0) honestProver11_0 0 = PMF.pure true := by
    have heq : (⟨fun _ : Fin 1 => w11_0.a 0, fun _ : Fin 1 => w11_0.b 0⟩ : IPAWitness (ZMod 11) 1) =
        w11_0 := by
      ext i <;> fin_cases i <;> rfl
    simp [ipaAcceptGame, honestProver11_0, runIpaRounds, heq]
  have hwit := ipaWitnessExtractGame_zero_rounds (fun _ => ZMod 11) (fun _ => ZMod 11)
    (fun _ => 0) (fun _ => gens11_0) honestProver11_0 (n := 0) rfl
  have hdl := ipaDLRelationGame_treeExtractor_zero_rounds (fun _ => ZMod 11) (fun _ => ZMod 11)
    (fun _ => 0) (fun _ => gens11_0) honestProver11_0 (n := 0) rfl
  rw [hwit, hdl, hacc]
  simp [Game.succProbability]

/-- Prime-order `ZMod 11` knowledge-extraction test at `k = 1`: `honestProver11_1` accepts with
probability `1` while `DLRelation` is nonempty, forcing the tree extractor's witness-or-relation
sum into `[16 / 625, 1]` via `succProbability_ipaAcceptGame_le_treeErrorBound`. -/
private theorem ipa_primeOrder_zmod11_one_round_accept_and_extract :
    Game.succProbability (ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 1)
        (fun _ => gens11_1) honestProver11_1 0) = 1 ∧
      (16 : ℝ≥0) / 625 ≤
        Game.succProbability (ipaWitnessExtractGame (fun _ => ZMod 11) (fun _ => ZMod 11)
            (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0) +
          Game.succProbability (ipaDLRelationGame (fun _ => ZMod 11) (fun _ => ZMod 11)
            (fun _ => 1) (fun _ => gens11_1) (ipaTreeExtractor (fun _ => gens11_1) honestProver11_1)
            0) ∧
      Game.succProbability (ipaWitnessExtractGame (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0) +
        Game.succProbability (ipaDLRelationGame (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => 1) (fun _ => gens11_1) (ipaTreeExtractor (fun _ => gens11_1) honestProver11_1)
          0) ≤ 1 := by
  have hacc : ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 1)
      (fun _ => gens11_1) honestProver11_1 0 = PMF.pure true := by
    dsimp only [ipaAcceptGame, honestProver11_1, runIpaRounds, Bind.bind, Pure.pure]
    rw [PMF.pure_bind]
    dsimp only
    rw [PMF.pure_bind]
    refine (congrArg (PMF.uniformOfFintype (ZMod 11)ˣ).bind (funext fun x => ?_)).trans
      (PMF.bind_const _ (PMF.pure true))
    dsimp only [Option.getD_some]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_)
    convert ipaCommit_fold (k := 0) gens11_1 w11_1 x using 2
    ext i <;> fin_cases i <;> rfl
  have hprob : Game.succProbability (ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11)
      (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0) = 1 := by
    rw [hacc, Game.succProbability]; simp
  have htree := succProbability_ipaAcceptGame_le_treeErrorBound (fun _ => ZMod 11)
    (fun _ => ZMod 11) (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0
  have hcard : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  rw [hprob, hcard] at htree
  simp only [ipaTreeErrorBound, Function.iterate_one, ipaStepError] at htree
  set s : ℝ≥0 :=
    Game.succProbability (ipaWitnessExtractGame (fun _ => ZMod 11) (fun _ => ZMod 11)
        (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0) +
      Game.succProbability (ipaDLRelationGame (fun _ => ZMod 11) (fun _ => ZMod 11)
        (fun _ => 1) (fun _ => gens11_1) (ipaTreeExtractor (fun _ => gens11_1) honestProver11_1)
        0)
  have hs_lower : (16 : ℝ≥0) / 625 ≤ s := by
    rw [show ((11 - 1 : ℕ) : ℝ≥0) = 10 by norm_num,
      show (6 : ℝ≥0) / 10 = (3 : ℝ≥0) / 5 by norm_num] at htree
    have h1 : (2 : ℝ≥0) / 5 ≤ NNReal.sqrt (NNReal.sqrt s) := by
      rw [show (1 : ℝ≥0) = (3 : ℝ≥0) / 5 + (2 : ℝ≥0) / 5 by norm_num] at htree
      exact le_of_add_le_add_left htree
    have h2 : (4 : ℝ≥0) / 25 ≤ NNReal.sqrt s := by
      have hm := mul_self_le_mul_self (by positivity) h1
      rw [NNReal.mul_self_sqrt] at hm
      exact (by norm_num : ((4 : ℝ≥0) / 25) = ((2 : ℝ≥0) / 5) * ((2 : ℝ≥0) / 5)) ▸ hm
    have hm2 := mul_self_le_mul_self (by positivity) h2
    rw [NNReal.mul_self_sqrt] at hm2
    exact (by norm_num : ((16 : ℝ≥0) / 625) = ((4 : ℝ≥0) / 25) * ((4 : ℝ≥0) / 25)) ▸ hm2
  exact ⟨hprob, hs_lower,
    succProbability_ipaWitnessExtractGame_add_dl_le_one (fun _ => ZMod 11) (fun _ => ZMod 11)
      (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0⟩

/-- Cheating constant-leaf IPA prover on prime-order `ZMod 11` (`gens.g = ![0, 0], gens.u = 1`):
`ipaExtractStep` MUST extract a `DLRelation` (never a `.witness`) on `x = ![1, 2, 3, 4]`. -/
private theorem ipa_primeOrder_zmod11_extracts_dlRelation :
    let gens : IPAGens (ZMod 11) (ZMod 11) (2 ^ 1) := ⟨![0, 0], ![0, 0], 1⟩
    let u1 : (ZMod 11)ˣ := 1
    let u2 : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩
    let u3 : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩
    let u4 : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩
    let x : Fin 4 → (ZMod 11)ˣ := ![u1, u2, u3, u4]
    let w' : Fin 4 → IPAWitness (ZMod 11) (2 ^ 0) := fun _ => ⟨![1], ![0]⟩
    ∃ rel : DLRelation gens,
      ipaExtractStep (k := 0) gens (0 : ZMod 11) ⟨0, 0⟩ x
          (fun i j => by revert i j; decide) w' (fun j => by
            have h00 : ∀ k : Fin 2, (![0, 0] : Fin 2 → ZMod 11) k = 0 := fun k => by
              fin_cases k <;> rfl
            have hdot : dotProduct (![1] : Fin (2 ^ 0) → ZMod 11) ![0] = 0 := by decide
            simp only [gens, w', ipaCommit, ipaFoldGenerators, ipaFoldTarget, hdot, leftHalf,
              rightHalf, h00, smul_eq_mul, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]) =
        .relation rel := by
  intro gens u1 u2 u3 u4 x w'
  have hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := fun i j => by
    revert i j; decide
  have h00 : ∀ k : Fin 2, (![0, 0] : Fin 2 → ZMod 11) k = 0 := fun k => by fin_cases k <;> rfl
  have hdot : dotProduct (![1] : Fin (2 ^ 0) → ZMod 11) ![0] = 0 := by decide
  have hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget (0 : ZMod 11) ⟨0, 0⟩ (x j) := fun j => by
    simp only [gens, w', ipaCommit, ipaFoldGenerators, ipaFoldTarget, hdot, leftHalf,
      rightHalf, h00, smul_eq_mul, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  cases hres : ipaExtractStep (k := 0) gens (0 : ZMod 11) ⟨0, 0⟩ x hx w' hw with
  | relation rel => exact ⟨rel, rfl⟩
  | witness w _ =>
    exfalso
    have hfold := foldWitness_of_ipaExtractStep_eq_witness hres
    set c0 : ZMod 11 := w.a (leftIdx (0 : Fin 1))
    set c1 : ZMod 11 := w.a (rightIdx (0 : Fin 1))
    have ha : ∀ j : Fin 4, ((x j).val) * c0 + ((x j).val)⁻¹ * c1 = 1 := by
      intro j
      have hj := congrArg (fun u : IPAWitness (ZMod 11) 1 => u.a 0) (hfold j)
      dsimp only [w', ipaFoldWitness, leftHalf, rightHalf, Matrix.cons_val_zero] at hj
      simpa only [Units.val_inv_eq_inv_val] using hj.symm
    have e0 := ha 0
    have e1 := ha 1
    have e2 := ha 2
    simp only [x, u1, u2, u3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Units.val_one] at e0 e1 e2
    have hinv2 : (2 : ZMod 11)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
    have hinv3 : (3 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    have h0 : c0 + c1 = 1 := by simpa using e0
    have h1 : (2 : ZMod 11) * c0 + (6 : ZMod 11) * c1 = 1 := by simpa [hinv2] using e1
    have h2 : (3 : ZMod 11) * c0 + (4 : ZMod 11) * c1 = 1 := by simpa [hinv3] using e2
    have hc1 : (4 : ZMod 11) * c0 = 5 := by
      calc (4 : ZMod 11) * c0 = 6 * (c0 + c1) - (2 * c0 + 6 * c1) := by ring
        _ = 5 := by rw [h0, h1]; decide
    have hc2 : c0 = 3 := by
      calc c0 = 4 * (c0 + c1) - (3 * c0 + 4 * c1) := by ring
        _ = 3 := by rw [h0, h2]; decide
    rw [hc2] at hc1
    exact (by decide : (4 : ZMod 11) * 3 ≠ 5) hc1

end BulletproofIpaTests

section PietrzakVdfTests

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

private theorem noSmallOrder_multiplicative_zmod (p : ℕ) [Fact (Nat.Prime p)] :
    NoSmallOrder (Multiplicative (ZMod p)) p := by
  intro u e he0 hep hpow
  have hmul : (e : ZMod p) * Multiplicative.toAdd u = 0 := by
    have h := congrArg Multiplicative.toAdd hpow
    simpa [nsmul_eq_mul] using h
  have hne : (e : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ e := (ZMod.natCast_eq_zero_iff e p).mp hz
    exact absurd (Nat.le_of_dvd he0 hdvd) (not_le_of_gt hep)
  exact Multiplicative.toAdd.injective ((mul_eq_zero.mp hmul).resolve_left hne)

/-- Concrete prime-order Pietrzak VDF soundness on `Multiplicative (ZMod 11)` over `k = 2` rounds
and `M = 11`: every prover wins `vdfSoundnessGame` with probability at most `2 / 11`, and any
low-order adversary wins `vdfLowOrderGame` with probability `0`. -/
private theorem vdf_multiplicative_zmod11_concrete
    (prover : VdfProver (fun _ => Multiplicative (ZMod 11)) (fun _ => 2))
    (adv : VdfLowOrderAdversary (fun _ => Multiplicative (ZMod 11))) (n : ℕ) :
    Game.succProbability (vdfSoundnessGame (fun _ => Multiplicative (ZMod 11))
        (fun _ => 2) (fun _ => 11) prover n) ≤ (2 : ℝ≥0) / 11 ∧
      Game.succProbability (vdfLowOrderGame (fun _ => Multiplicative (ZMod 11))
        (fun _ => 11) adv n) = 0 := by
  refine ⟨?_, ?_⟩
  · simpa using succProbability_vdfSoundnessGame_le_of_noSmallOrder
      (fun _ => Multiplicative (ZMod 11)) (fun _ => 2) (fun _ => 11)
      (fun _ => noSmallOrder_multiplicative_zmod 11) prover n
  · rw [vdfLowOrderGame_eq_pure_false_of_noSmallOrder (fun _ => Multiplicative (ZMod 11))
      (fun _ => 11) adv (noSmallOrder_multiplicative_zmod 11), Game.succProbability]
    simp

/-- Zero-round fork extractor check in `(ZMod 7)ˣ`: `k = 0` emits `(inst.x, 0)`, so
`vdfLowOrderGame` succeeds with probability `0`. -/
private theorem vdf_zero_rounds_zmod7 (prover : VdfProver (fun _ => (ZMod 7)ˣ) (fun _ => 0))
    (n : ℕ) :
    Game.succProbability (vdfLowOrderGame (fun _ => (ZMod 7)ˣ) (fun _ => 2)
      (vdfForkExtractor (M := fun _ => 2) prover) n) = 0 := by
  rw [vdfLowOrderGame_vdfForkExtractor_zero_rounds (fun _ => (ZMod 7)ˣ) (fun _ => 0)
    (fun _ => 2) prover rfl, Game.succProbability]
  simp

/-- Non-vacuity refutations in `(ZMod 7)ˣ` at `M = 2`: `-1` has order `2`, giving probability
`≥ 1 / 2` for `vdfOrderTwoProver` and refuting both `SuccWithin` and `Indistinguishable`. -/
private theorem vdf_orderTwo_zmod7_nonVacuity (n : ℕ) :
    (1 : ℝ≥0) / 2 ≤ Game.succProbability (vdfSoundnessGame (fun _ => (ZMod 7)ˣ)
        (fun _ => 1) (fun _ => 2) (vdfOrderTwoProver (fun _ => (ZMod 7)ˣ) (fun _ => -1)) n) ∧
      (¬ Game.SuccWithin (vdfSoundnessGame (fun _ => (ZMod 7)ˣ) (fun _ => 1) (fun _ => 2))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) ∧
      (¬ Game.Indistinguishable
          (vdfSoundnessGame (fun _ => (ZMod 7)ˣ) (fun _ => 1) (fun _ => 2))
          (fun _ _ => PMF.pure false) (fun _ => True)) :=
  ⟨succProbability_vdfOrderTwoProver_ge (fun _ => (ZMod 7)ˣ) (fun _ => -1)
      (fun _ => by decide) (fun _ => by decide) n,
    not_vdfProtocol_succWithin_orderTwo (fun _ => (ZMod 7)ˣ) (fun _ => -1)
      (fun _ => by decide) (fun _ => by decide)
      (fun _ (_ : Unit) _ => True) (n := n) (r := ()) trivial
      (ε := fun _ _ => (1 : ℝ≥0) / 3) (by norm_num),
    not_vdfProtocol_indistinguishable_orderTwo (fun _ => (ZMod 7)ˣ) (fun _ => -1)
      (fun _ => by decide) (fun _ => by decide)⟩

/-- Unconditional asymptotic `32`-round Pietrzak VDF soundness from `NoSmallOrder (G n) (2 ^ n)`. -/
private theorem vdf_asymptotic_recovery (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (hNo : ∀ n, NoSmallOrder (G n) (2 ^ n)) :
    Game.Indistinguishable (vdfSoundnessGame G (fun _ => 32) (fun n => 2 ^ n))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine vdfProtocol_indistinguishable_of_noLowOrder G (fun _ => 32) (fun n => 2 ^ n) hNo ?_
  have hgeom : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) := negligible_geometric (by norm_num)
  have h32 : Negligible (fun n => (32 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) := by
    simpa only [mul_comm, Nat.cast_ofNat] using
      hgeom.polynomiallyBounded_mul (PolynomiallyBounded.const 32)
  refine negligible_of_le h32 fun n => ?_
  refine le_of_eq ?_
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← one_div, ← one_div_pow]
  norm_num

end PietrzakVdfTests

end CslibFrontierTests.Crypto.ConcreteKzgIpaVdf
