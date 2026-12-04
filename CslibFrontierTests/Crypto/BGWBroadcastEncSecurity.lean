/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum.Prime

/-!
# Word-level Boneh–Gentry–Waters broadcast encryption tests

An ordinary `module` client of `CslibFrontier.Crypto.Computational.BGWBroadcastEnc.BDHE` and
`CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security`:

1. **Concrete pairing fixture and algorithm boundary tests:** builds a `PairingGroupFamily` over
   `primeFields`, checks `bgwPk₁Table` puncturing at `ℓ + 1`, checks `bgwCorruptedKeys` blanking
   members of `S` while extracting keys outside `S`, and verifies `bgwDecap` correctness via
   `bgwDecap_bgwEncap` on `ZMod 7`.
2. **Positive security instantiation:** certifies a concrete `StaticAdversary P` and instantiates
   `DecisionBDHEHard.staticIndCpa` for `ℓ := fun n => n + 2`.
3. **Nonvacuity witness:** proves `not_decisionBDHEHard_const`, showing `DecisionBDHEHard` fails
   under every constant setup law `fun _ => PMF.pure d` for any pairing group family `P`.
4. **Axiom guards:** verifies standard Lean axioms only on `bgwDecap_bgwEncap`,
   `DecisionBDHEHard.staticIndCpa`, and `not_decisionBDHEHard_const`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.BGWBroadcastEncSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BGWBroadcastEnc
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.PairingGroupFamily Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### Concrete pairing fixture over `primeFields` -/

private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

private abbrev primePairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun d => fun x y => x * y)
    (fun d α β => by simp [primeFields, self, smul_eq_mul])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp [primePairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

/-! ### Concrete puncturing, key extraction, and decapsulation checks on `ZMod 7` -/

example : (bgwPk₁Table primePairing d7 3 3).getD 4 [] = [] := by
  rw [bgwPk₁Table_eq_bdheG₁Powers, bdheG₁Powers, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by norm_num)]
  rfl

example : (bgwCorruptedKeys primePairing ⟨d7, 3, 3, 5⟩ [true, false, true]).getD 0 [] = [] := by
  simp [bgwCorruptedKeys]

example (pk : PublicKey primePairing) (sk : SecretKey primePairing)
    (hk : (pk, sk) ∈ (ProbComp.eval (bgwKeyGen primePairing 4 d7 3)).support)
    (hdr : HeaderWord) (key : List Bool)
    (he : (hdr, key) ∈ (ProbComp.eval (bgwEncap primePairing 4 pk [true, false, true])).support) :
    bgwDecap primePairing pk [true, false, true] 2 (bgwExtract primePairing sk 2) hdr = key :=
  bgwDecap_bgwEncap primePairing 4 d7 (by norm_num) [true, false, true] (by norm_num)
    (by decide) hk he

/-! ### Positive security instantiation -/

private def zeroStaticAdversary (P : PairingGroupFamily) : StaticAdversary P where
  State := Bool
  encState := encBool
  choose _ _ := return ([true, false], true)
  distinguish inp := return decide (inp.candKey = [])

private theorem isPPT_zeroStaticAdversary (P : PairingGroupFamily) :
    (zeroStaticAdversary P).IsPPT := by
  constructor
  · exact ComputableInPolyTime.isPPTOn
      ((ComputableInPolyTime.const ([true, false] : List Bool)).prod
        (ComputableInPolyTime.const true))
  · refine ComputableInPolyTime.isPPTOn ?_
    let encIn := encDistinguishInput P encBool
    have hcand : ComputableInPolyTime (fun x : DistinguishInput P Bool => x.candKey)
        encIn encBits :=
      ((ComputableInPolyTime.fst encBits encBool).comp
        ((ComputableInPolyTime.snd encHeaderWord _).comp
          ((ComputableInPolyTime.snd (encList encBits) _).comp
            ((ComputableInPolyTime.snd (encPublicKey P) _).comp
              ((ComputableInPolyTime.snd encUnary _).comp
                ((ComputableInPolyTime.id' (encIn := encIn)).of_enc_eq fun _ => rfl))))))
    exact (hcand.beq (ComputableInPolyTime.const ([] : List Bool))).of_enc_eq fun x => by
      by_cases h : x.candKey = [] <;> simp [h]

theorem staticIndCpa_example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hbdhe : DecisionBDHEHard P setup) :
    Negligible fun n =>
      Game.advantage (bgwRealGame P (fun m => m + 2) setup (zeroStaticAdversary P) n)
        (bgwRandomGame P (fun m => m + 2) setup (zeroStaticAdversary P) n) := by
  have hsec := DecisionBDHEHard.staticIndCpa hbdhe
    (ℓ := fun m => m + 2) (by fun_prop) (fun m => by omega)
  exact hsec (zeroStaticAdversary P) (isPPT_zeroStaticAdversary P)

/-! ### Nonvacuity witness: `DecisionBDHEHard` fails under constant setup -/

private def bdheIdentityTest (P : PairingGroupFamily) : BDHEAdversary P :=
  fun _ inp => return decide (inp.candWord = P.GT.encode inp.desc (0 : P.GT.Carrier inp.desc))

private theorem isPPT_bdheIdentityTest (P : PairingGroupFamily) :
    (bdheIdentityTest P).IsPPT := by
  unfold BDHEAdversary.IsPPT bdheIdentityTest
  refine ComputableInPolyTime.isPPTOn ?_
  let encIn := encProd encUnary (encBDHEInput P)
  have hp := ComputableInPolyTime.id' (encIn := encIn)
  have hd : ComputableInPolyTime (fun x : ℕ × BDHEInput P => x.2.desc) encIn P.G₀.encDesc :=
    (ComputableInPolyTime.fst P.G₀.encDesc _).comp (hp.snd'.of_enc_eq fun _ => rfl)
  have hcand : ComputableInPolyTime (fun x : ℕ × BDHEInput P => x.2.candWord) encIn encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd (encList encBits) _).comp
        ((ComputableInPolyTime.snd (encList encBits) _).comp
          ((ComputableInPolyTime.snd P.G₀.encDesc _).comp
            (hp.snd'.of_enc_eq fun _ => rfl)))))
  have hzero : ComputableInPolyTime
      (fun x : ℕ × BDHEInput P => P.GT.encode x.2.desc (0 : P.GT.Carrier x.2.desc))
      encIn encBits :=
    P.GT.computableInPolyTime_encode_zero hd
  exact (hcand.beq hzero).of_enc_eq fun x => by
    by_cases h : x.2.candWord = P.GT.encode x.2.desc 0 <;> simp [h]

private theorem bdheReal_identityTest_true (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    bdheRealGame P (fun _ => 1) (fun _ => PMF.pure d) (bdheIdentityTest P) n true =
      (2 * (P.G₀.order d : ℝ≥0∞) - 1) / (P.G₀.order d : ℝ≥0∞) ^ 2 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.out.pos
  let : NeZero (P.G₀.order d) := ⟨hqPos.ne'⟩
  have hinj : Function.Injective
      (fun z : ZMod (P.G₀.order d) => P.GT.encode d (z • P.GT.generator d)) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  have htest (α t : ZMod (P.G₀.order d)) :
      decide (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) 1 α t) =
        P.GT.encode d (0 : P.GT.Carrier d)) = decide (t = 0 ∨ α = 0) := by
    have hs : sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) 1 α t =
        (t * α ^ 2) • P.GT.generator d := by
      simp [sessionKey, P.pair_generator]
    have hzero : (0 : P.GT.Carrier d) = (0 : ZMod (P.G₀.order d)) • P.GT.generator d :=
      (zero_smul _ _).symm
    simp only [hs, hzero, hinj.eq_iff, mul_eq_zero, sq_eq_zero_iff]
  dsimp only [bdheRealGame, bdheRealExperiment, bdheIdentityTest, Bind.bind]
  rw [PMF.pure_bind]
  simp only [ProbComp.eval_pure]
  simp_rw [htest]
  simp only [PMF.bind_apply]
  have hinner (α : ZMod (P.G₀.order d)) :
      (∑' t : ZMod (P.G₀.order d), (PMF.uniformOfFintype (ZMod (P.G₀.order d))) t *
          (PMF.pure (decide (t = 0 ∨ α = 0))) true) =
        if α = 0 then 1 else (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    simp only [PMF.pure_apply]
    split_ifs with hα
    · simp only [hα, or_true, decide_true, ↓reduceIte, mul_one, tsum_fintype,
        PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqPos.ne')
        (ENNReal.natCast_ne_top (P.G₀.order d))]
    · refine (tsum_fintype _).trans ?_
      rw [Finset.sum_eq_single (0 : ZMod (P.G₀.order d))]
      · simp [PMF.uniformOfFintype_apply, ZMod.card]
      · intro t _ ht
        rw [decide_eq_false (not_or.mpr ⟨ht, hα⟩)]
        simp
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  have hsum := tsum_fintype (L := SummationFilter.unconditional _)
    (fun α : ZMod (P.G₀.order d) =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))) α *
        if α = 0 then (1 : ℝ≥0∞) else (P.G₀.order d : ℝ≥0∞)⁻¹)
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (P.G₀.order d)))]
  have hrest :
      (∑ α ∈ Finset.univ.erase (0 : ZMod (P.G₀.order d)),
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))) α *
          if α = 0 then (1 : ℝ≥0∞) else (P.G₀.order d : ℝ≥0∞)⁻¹) =
        (P.G₀.order d - 1 : ℕ) * ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹) := by
    have hcard : (Finset.univ.erase (0 : ZMod (P.G₀.order d))).card = P.G₀.order d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    calc ∑ α ∈ Finset.univ.erase (0 : ZMod (P.G₀.order d)),
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))) α *
            if α = 0 then (1 : ℝ≥0∞) else (P.G₀.order d : ℝ≥0∞)⁻¹)
        = ∑ _ ∈ Finset.univ.erase (0 : ZMod (P.G₀.order d)),
            ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹) := by
          refine Finset.sum_congr rfl fun α hα => ?_
          have hne : α ≠ 0 := (Finset.mem_erase.mp hα).1
          simp [hne, PMF.uniformOfFintype_apply, ZMod.card]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hrest]
  simp only [↓reduceIte, mul_one, PMF.uniformOfFintype_apply, ZMod.card]
  have hinv : (P.G₀.order d : ℝ≥0∞)⁻¹ =
      (P.G₀.order d : ℝ≥0∞) * ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹) := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqPos.ne')
      (ENNReal.natCast_ne_top (P.G₀.order d)), one_mul]
  have hnum : (P.G₀.order d : ℝ≥0∞) + (P.G₀.order d - 1 : ℕ) =
      2 * (P.G₀.order d : ℝ≥0∞) - 1 := by
    refine ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_
    norm_cast
    omega
  calc (P.G₀.order d : ℝ≥0∞)⁻¹ +
        (P.G₀.order d - 1 : ℕ) * ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹)
      = ((P.G₀.order d : ℝ≥0∞) + (P.G₀.order d - 1 : ℕ)) *
          ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹) := by
          conv_lhs => arg 1; rw [hinv]
          rw [← add_mul]
    _ = (2 * (P.G₀.order d : ℝ≥0∞) - 1) / (P.G₀.order d : ℝ≥0∞) ^ 2 := by
        rw [hnum, div_eq_mul_inv, sq, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr hqPos.ne'))
          (Or.inl (ENNReal.natCast_ne_top (P.G₀.order d)))]

private theorem bdheRandom_identityTest_true (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    bdheRandomGame P (fun _ => 1) (fun _ => PMF.pure d) (bdheIdentityTest P) n true =
      (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < P.G₀.order d := hprime.out.pos
  let : NeZero (P.G₀.order d) := ⟨hqPos.ne'⟩
  have hinj : Function.Injective
      (fun z : ZMod (P.G₀.order d) => P.GT.encode d (z • P.GT.generator d)) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  have htest (z : ZMod (P.G₀.order d)) :
      decide (P.GT.encode d (z • P.GT.generator d) = P.GT.encode d (0 : P.GT.Carrier d)) =
        decide (z = 0) := by
    have hzero : (0 : P.GT.Carrier d) = (0 : ZMod (P.G₀.order d)) • P.GT.generator d :=
      (zero_smul _ _).symm
    simp only [hzero, hinj.eq_iff]
  dsimp only [bdheRandomGame, bdheRandomExperiment, bdheIdentityTest, Bind.bind]
  rw [PMF.pure_bind]
  simp only [ProbComp.eval_pure]
  simp_rw [htest]
  simp only [PMF.bind_apply]
  have hinner :
      (∑' z : ZMod (P.G₀.order d), (PMF.uniformOfFintype (ZMod (P.G₀.order d))) z *
          (PMF.pure (decide (z = 0))) true) = (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    simp only [PMF.pure_apply]
    rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod (P.G₀.order d))]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro z _ hz
      rw [decide_eq_false hz]
      simp
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner, ENNReal.tsum_mul_right,
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).tsum_coe, one_mul]

/-- Nonvacuity witness: `DecisionBDHEHard` fails for every pairing group family `P` under every
constant setup law `fun _ => PMF.pure d`, because a PPT test detects the zero target element with
constant positive advantage `(q - 1) / q ^ 2`. -/
public theorem not_decisionBDHEHard_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ DecisionBDHEHard P (fun _ => PMF.pure d) := by
  intro hbdhe
  have hprime := P.G₀.prime_order d
  have hq2 : 2 ≤ P.G₀.order d := hprime.two_le
  have hnegl := hbdhe (fun _ => 1) (by fun_prop) (fun _ => le_rfl)
    (bdheIdentityTest P) (isPPT_bdheIdentityTest P)
  have hconst : ∀ n, Game.advantage (bdheRealGame P (fun _ => 1) (fun _ => PMF.pure d)
        (bdheIdentityTest P) n)
      (bdheRandomGame P (fun _ => 1) (fun _ => PMF.pure d) (bdheIdentityTest P) n) =
      (((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2) := by
    intro n
    apply NNReal.eq
    rw [Game.coe_advantage, Game.succProbability, Game.succProbability,
      bdheReal_identityTest_true, bdheRandom_identityTest_true]
    have hqReal : (2 : ℝ) ≤ P.G₀.order d := by exact_mod_cast hq2
    have h1 : (((2 * (P.G₀.order d : ℝ≥0∞) - 1) / (P.G₀.order d : ℝ≥0∞) ^ 2).toNNReal : ℝ) =
        (2 * (P.G₀.order d : ℝ) - 1) / (P.G₀.order d : ℝ) ^ 2 := by
      rw [ENNReal.toNNReal_div, ENNReal.toNNReal_pow, ENNReal.toNNReal_natCast,
        ENNReal.toNNReal_sub ENNReal.one_ne_top, ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat,
        ENNReal.toNNReal_natCast, ENNReal.toNNReal_one, NNReal.coe_div, NNReal.coe_pow,
        NNReal.coe_sub (by exact_mod_cast (by omega : 1 ≤ 2 * P.G₀.order d)),
        NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_one]
    have h2 : (((P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) = ((P.G₀.order d : ℝ))⁻¹ := by simp
    rw [h1, h2]
    have hdiff : (2 * (P.G₀.order d : ℝ) - 1) / (P.G₀.order d : ℝ) ^ 2 -
        (P.G₀.order d : ℝ)⁻¹ = ((P.G₀.order d : ℝ) - 1) / (P.G₀.order d : ℝ) ^ 2 := by
      have hne : (P.G₀.order d : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by linarith)) (sq_nonneg _)),
      NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast,
      Nat.cast_sub (by omega : 1 ≤ P.G₀.order d), Nat.cast_one]
  simp_rw [hconst] at hnegl
  refine not_negligible_const (c := ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2)
    ?_ hnegl
  have hnum : ((P.G₀.order d - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (P.G₀.order d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  exact div_ne_zero hnum hden

/-! ### Axiom guards -/

/-- info: 'Cslib.Crypto.BGWBroadcastEnc.bgwDecap_bgwEncap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BGWBroadcastEnc.bgwDecap_bgwEncap

/-- info: 'Cslib.Crypto.BGWBroadcastEnc.DecisionBDHEHard.staticIndCpa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BGWBroadcastEnc.DecisionBDHEHard.staticIndCpa

/--
info: 'CslibFrontierTests.Crypto.BGWBroadcastEncSecurity.not_decisionBDHEHard_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CslibFrontierTests.Crypto.BGWBroadcastEncSecurity.not_decisionBDHEHard_const

end CslibFrontierTests.Crypto.BGWBroadcastEncSecurity
