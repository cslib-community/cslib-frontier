/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.MasseyOmura.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for word-level Massey–Omura security

Concrete checked witnesses over `schnorrGroups` `(p = 23, q = 11, g = 2)`, framing-preservation
checks for the `enc_structure` encodings, and generic fixed-group non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.MasseyOmura.Scheme` and
`CslibFrontier.Crypto.Computational.MasseyOmura.Security`:

1. Key-pair derivation (`masseyOmuraKeyPair`), unit clamping of `r = 0`, word-level three-pass
   round-trip decryption, wrong-key rejection, identity fixed point (`m = 0`), and active MitM
   plaintext recovery on `d23`.
2. Framing-preservation checks confirming that `encMOKeyPair`, `encMOTranscript`,
   `encMOChooseInput`, `encMOChooseOutput`, `encMOINDCPAChooseOutput`, and `encMOGuessInput` match
   their canonical right-nested `encProd` bit layouts.
3. Fixed-group non-vacuity of `MasseyOmuraRealRandom` (`not_masseyOmuraRealRandom_const`): for
   every `PrimeOrderGroupFamily` and every fixed group `d`, a strict-PPT adversary achieves
   constant advantage `1 / F.order d > 0`.
4. Fixed-group non-vacuity of `MasseyOmuraINDCPA` (`not_masseyOmuraINDCPA_const`): for every
   `PrimeOrderGroupFamily` and every odd-prime fixed group `d` (`3 ≤ F.order d`), a strict-PPT
   adversary achieves advantage at least `1 / (2 * F.order d) > 0` for all sufficiently large `n`,
   confirming that the `DDH` and growing-order hypotheses are load-bearing.
-/

public section

namespace CslibFrontierTests.Crypto.MasseyOmuraSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MasseyOmura (Transcript)
open scoped ENNReal NNReal

/-! ### Framing-preservation checks for `enc_structure` records -/

example (kp : MasseyOmuraKeyPair) :
    encMOKeyPair kp = encProd encNat encNat (kp.encExp, kp.decExp) :=
  rfl

example (t : Transcript (List Bool)) :
    encMOTranscript t = encProd encBits (encProd encBits encBits) (t.pass1, t.pass2, t.pass3) :=
  rfl

example (F : PrimeOrderGroupFamily) (x : F.MasseyOmuraChooseInput) :
    F.encMOChooseInput x = encProd encUnary F.encDesc (x.secParam, x.groupParameters) :=
  rfl

example (x : MasseyOmuraChooseOutput) :
    encMOChooseOutput x = encProd encNat encBits (x.plaintextExp, x.state) :=
  rfl

example (x : MasseyOmuraINDCPAChooseOutput) :
    encMOINDCPAChooseOutput x =
      encProd encNat (encProd encNat encBits) (x.leftExp, x.rightExp, x.state) :=
  rfl

example (F : PrimeOrderGroupFamily) (x : F.MasseyOmuraGuessInput) :
    F.encMOGuessInput x =
      encProd encUnary (encProd F.encDesc (encProd encMOTranscript encBits))
        (x.secParam, x.groupParameters, x.transcript, x.state) :=
  rfl

/-! ### Concrete Schnorr-group checks (`p = 23, q = 11, g = 2`) -/

/-- Valid Schnorr group parameters `(p = 23, q = 11, g = 2)`. -/
@[expose] def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Encoded non-identity message `2^2 = 4` (`[false, false, true]` in LSB binary). -/
@[expose] def msgWord4 : List Bool := [false, false, true]

/-- Encoded identity element `1` (`[true]` in LSB binary). -/
@[expose] def idWord : List Bool := [true]

theorem keyPair_d23_examples :
    schnorrGroups.masseyOmuraKeyPair d23 0 = ⟨1, 1⟩ ∧
      schnorrGroups.masseyOmuraKeyPair d23 3 = ⟨3, 4⟩ ∧
      schnorrGroups.masseyOmuraKeyPair d23 5 = ⟨5, 9⟩ := by
  have hord : schnorrGroups.order d23 = 11 := rfl
  have hu0 : unitOrOne 11 0 = 1 := by decide
  have hu3 : unitOrOne 11 3 = 3 := by decide
  have hu5 : unitOrOne 11 5 = 5 := by decide
  have h34 : (3 : ZMod 11) * 4 = 1 := by decide
  have h3ne : (3 : ZMod 11) ≠ 0 := by decide
  have h59 : (5 : ZMod 11) * 9 = 1 := by decide
  have h5ne : (5 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hi1 : (1 : ZMod 11)⁻¹ = 1 := by simp
  have hi3 : (3 : ZMod 11)⁻¹ = 4 := by
    calc (3 : ZMod 11)⁻¹ = (3 : ZMod 11)⁻¹ * (3 * 4) := by rw [h34, mul_one]
      _ = 4 := inv_mul_cancel_left₀ h3ne 4
  have hi5 : (5 : ZMod 11)⁻¹ = 9 := by
    calc (5 : ZMod 11)⁻¹ = (5 : ZMod 11)⁻¹ * (5 * 9) := by rw [h59, mul_one]
      _ = 9 := inv_mul_cancel_left₀ h5ne 9
  simp only [masseyOmuraKeyPair, hord, hu0, hu3, hu5]
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  norm_cast
  rw [hi1, hi3, hi5]
  exact ⟨rfl, rfl, rfl⟩

theorem run_decrypt_d23_roundTrip :
    let t := schnorrGroups.masseyOmuraRun d23 3 5 4 msgWord4
    t.pass1 ≠ msgWord4 ∧
      schnorrGroups.masseyOmuraDecrypt d23 9 t = msgWord4 ∧
      schnorrGroups.masseyOmuraDecrypt d23 2 t ≠ msgWord4 := by
  decide

theorem run_d23_identity_fixed :
    schnorrGroups.masseyOmuraRun d23 3 5 4 idWord = ⟨idWord, idWord, idWord⟩ := by
  decide

theorem mitm_d23_recovers :
    let c₁ := schnorrGroups.masseyOmuraPass1 d23 3 msgWord4
    let c₂' := schnorrGroups.masseyOmuraPass2 d23 7 c₁
    let c₃' := schnorrGroups.masseyOmuraPass3 d23 4 c₂'
    schnorrGroups.masseyOmuraMitMRecover d23 8 c₃' = msgWord4 := by
  decide

/-! ### Generic fixed-group non-vacuity of `MasseyOmuraRealRandom` -/

private noncomputable def rrZeroCheckAdversary (F : PrimeOrderGroupFamily) :
    F.MasseyOmuraRealRandomAdversary where
  choose _ _ := return ⟨1, []⟩
  guess := F.masseyOmuraZeroGuess

private theorem isPPT_rrZeroCheckAdversary (F : PrimeOrderGroupFamily) :
    (rrZeroCheckAdversary F).IsPPT :=
  ⟨(ComputableInPolyTime.const (MasseyOmuraChooseOutput.mk 1 [])).isPPTOn,
    F.isPPTOn_masseyOmuraZeroGuess⟩

private lemma rrZeroCheck_real_eq_false (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    F.masseyOmuraRealGame (fun _ => PMF.pure d) (rrZeroCheckAdversary F) n = PMF.pure false := by
  have h1mod : 1 % F.order d ≠ 0 := by
    rw [Nat.mod_eq_of_lt (F.prime_order d).one_lt]
    exact one_ne_zero
  unfold masseyOmuraRealGame masseyOmuraRealExperiment rrZeroCheckAdversary masseyOmuraZeroGuess
  simp only [PMF.pure_bind, ProbComp.eval_pure, h1mod, ↓reduceIte, Nat.cast_one, one_smul]
  exact F.eval_masseyOmuraTranscript_decide_pass1_eq_zero n d (F.generator_ne_zero d)

/-- **Fixed-group non-vacuity of `MasseyOmuraRealRandom`**: for every prime-order group family `F`
and every fixed group `d`, the constant setup `fun _ => PMF.pure d` fails `MasseyOmuraRealRandom`
because `pass1 = encode 0` occurs with probability `0` in real runs and `1 / F.order d` in random
transcripts. -/
theorem not_masseyOmuraRealRandom_const (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ¬ F.MasseyOmuraRealRandom (fun _ => PMF.pure d) := by
  intro hRR
  have hneg := hRR (rrZeroCheckAdversary F) (isPPT_rrZeroCheckAdversary F)
  have h1mod : 1 % F.order d ≠ 0 := by
    rw [Nat.mod_eq_of_lt (F.prime_order d).one_lt]
    exact one_ne_zero
  have hadv : ∀ n, Game.advantage
      (F.masseyOmuraRealGame (fun _ => PMF.pure d) (rrZeroCheckAdversary F) n)
      (F.masseyOmuraRandomGame (fun _ => PMF.pure d) (rrZeroCheckAdversary F) n) =
      1 / (F.order d : ℝ≥0) := by
    intro n
    have hrand : (F.masseyOmuraRandomGame (fun _ => PMF.pure d) (rrZeroCheckAdversary F) n) true =
        (F.order d : ℝ≥0∞)⁻¹ := by
      unfold masseyOmuraRandomGame masseyOmuraRandomExperiment rrZeroCheckAdversary
        masseyOmuraZeroGuess
      simp only [PMF.pure_bind, ProbComp.eval_pure, h1mod, ↓reduceIte]
      change ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun _ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun _ =>
            PMF.pure (decide (F.encode d (u₁ • F.generator d) = F.encode d 0))) true = _
      simp only [PMF.bind_const]
      rw [PMF.bind_apply, tsum_fintype]
      have hiff : ∀ u : ZMod (F.order d),
          (F.encode d (u • F.generator d) = F.encode d 0) ↔ u = 0 := fun u => by
        rw [(F.encode_injective d).eq_iff]
        exact ⟨fun hu => F.smul_generator_injective d (by simpa using hu), fun hu => by simp [hu]⟩
      simp [PMF.uniformOfFintype_apply, PMF.pure_apply, hiff]
    rw [rrZeroCheck_real_eq_false, Game.advantage_comm, Game.advantage_pure_false,
      Game.succProbability, hrand, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div]
  simp_rw [hadv] at hneg
  exact not_negligible_const (by
    have hpos : (0 : ℝ≥0) < F.order d := Nat.cast_pos.mpr (F.prime_order d).pos
    exact one_div_ne_zero hpos.ne') hneg

/-! ### Generic fixed-group non-vacuity of `MasseyOmuraINDCPA` -/

private noncomputable def cpaFixedGroupAdversary (F : PrimeOrderGroupFamily) :
    F.MasseyOmuraINDCPAAdversary where
  choose _ _ := return ⟨1, 2, []⟩
  guess _ d t _ :=
    return decide (t.pass1 = F.encode d (F.generator d)) && decide (t.pass2 = t.pass3)

private theorem isPPT_cpaFixedGroupAdversary (F : PrimeOrderGroupFamily) :
    (cpaFixedGroupAdversary F).IsPPT := by
  rw [MasseyOmuraINDCPAAdversary.isPPT_iff]
  refine ⟨(ComputableInPolyTime.const (MasseyOmuraINDCPAChooseOutput.mk 1 2 [])).isPPTOn, ?_⟩
  have hc1 : ComputableInPolyTime
      (fun x : F.MasseyOmuraGuessInput =>
        decide (x.transcript.pass1 = F.encode x.groupParameters (F.generator x.groupParameters)))
      F.encMOGuessInput encBool :=
    ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
  have hc2 : ComputableInPolyTime
      (fun x : F.MasseyOmuraGuessInput => decide (x.transcript.pass2 = x.transcript.pass3))
      F.encMOGuessInput encBool :=
    ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
  exact (ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.ite' hc1 hc2 (ComputableInPolyTime.const false)) fun x => by
      cases decide (x.transcript.pass1 =
        F.encode x.groupParameters (F.generator x.groupParameters)) <;> rfl).isPPTOn

private lemma cpaFixedGroup_right_false (F : PrimeOrderGroupFamily) (d : F.Desc)
    (hq : 3 ≤ F.order d) (n : ℕ) :
    F.masseyOmuraINDCPAGame (fun _ => PMF.pure d) true (cpaFixedGroupAdversary F) n =
      PMF.pure false := by
  have hvalid : ¬ (1 % F.order d = 0 ∨ 2 % F.order d = 0) := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold masseyOmuraINDCPAGame cpaFixedGroupAdversary
  simp only [PMF.pure_bind, ProbComp.eval_pure, hvalid, ↓reduceIte, Bool.cond_true,
    masseyOmuraTranscript, masseyOmuraSampleKeys, ProbComp.eval_bind, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun keyA hA => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun keyB hB => ?_).trans
    (PMF.bind_const _ _)
  rw [F.masseyOmuraRun_encode_eq d keyB.encExp (F.masseyOmuraKeyGen_modEq_one n d hA)]
  have hneB : (keyB.encExp : ZMod (F.order d)) ≠ 0 := F.masseyOmuraKeyGen_encExp_ne_zero n d hB
  have hfalse : ¬ (F.encode d ((keyA.encExp : ZMod (F.order d)) •
      ((2 : ZMod (F.order d)) • F.generator d)) = F.encode d (F.generator d) ∧
      F.encode d (((keyA.encExp : ZMod (F.order d)) * (keyB.encExp : ZMod (F.order d))) •
        ((2 : ZMod (F.order d)) • F.generator d)) =
      F.encode d ((keyB.encExp : ZMod (F.order d)) •
        ((2 : ZMod (F.order d)) • F.generator d))) := by
    rintro ⟨h1, h2⟩
    have h1' : (keyA.encExp : ZMod (F.order d)) * 2 = 1 := by
      simpa using F.smul_generator_injective d (by
        simpa only [smul_smul, one_smul] using F.encode_injective d h1)
    have h2' : ((keyA.encExp : ZMod (F.order d)) * (keyB.encExp : ZMod (F.order d))) * 2 =
        (keyB.encExp : ZMod (F.order d)) * 2 :=
      F.smul_generator_injective d (by simpa only [smul_smul] using F.encode_injective d h2)
    have hmul : (keyB.encExp : ZMod (F.order d)) = (keyB.encExp : ZMod (F.order d)) * 2 := by
      calc (keyB.encExp : ZMod (F.order d))
          = ((keyA.encExp : ZMod (F.order d)) * 2) * (keyB.encExp : ZMod (F.order d)) := by
            rw [h1', one_mul]
        _ = ((keyA.encExp : ZMod (F.order d)) * (keyB.encExp : ZMod (F.order d))) * 2 := by ring
        _ = (keyB.encExp : ZMod (F.order d)) * 2 := h2'
    exact hneB (by linear_combination -hmul)
  by_cases hc : F.encode d ((keyA.encExp : ZMod (F.order d)) •
      ((2 : ZMod (F.order d)) • F.generator d)) = F.encode d (F.generator d)
  · have hc2 : F.encode d (((keyA.encExp : ZMod (F.order d)) * (keyB.encExp : ZMod (F.order d))) •
        ((2 : ZMod (F.order d)) • F.generator d)) ≠
        F.encode d ((keyB.encExp : ZMod (F.order d)) •
          ((2 : ZMod (F.order d)) • F.generator d)) := fun h2 => hfalse ⟨hc, h2⟩
    simp [hc, hc2]
  · simp [hc]

private lemma cpaFixedGroup_left_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (hq : 3 ≤ F.order d) (n : ℕ) :
    F.masseyOmuraINDCPAGame (fun _ => PMF.pure d) false (cpaFixedGroupAdversary F) n =
      (ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun keyA =>
        PMF.pure (decide ((keyA.encExp : ZMod (F.order d)) = 1)) := by
  have hvalid : ¬ (1 % F.order d = 0 ∨ 2 % F.order d = 0) := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold masseyOmuraINDCPAGame cpaFixedGroupAdversary
  simp only [PMF.pure_bind, ProbComp.eval_pure, hvalid, ↓reduceIte, Bool.cond_false, Nat.cast_one,
    one_smul, masseyOmuraTranscript, masseyOmuraSampleKeys, ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keyA hA => ?_
  refine (PMF.bind_congr_on_support _ _ (fun _ =>
    PMF.pure (decide ((keyA.encExp : ZMod (F.order d)) = 1))) fun keyB _ => ?_).trans
    (PMF.bind_const _ _)
  rw [F.masseyOmuraRun_encode_eq d keyB.encExp (F.masseyOmuraKeyGen_modEq_one n d hA)]
  by_cases h1 : (keyA.encExp : ZMod (F.order d)) = 1
  · simp [h1]
  · have hne : F.encode d ((keyA.encExp : ZMod (F.order d)) • F.generator d) ≠
        F.encode d (F.generator d) := fun heq =>
      h1 (F.smul_generator_injective d (by simpa using F.encode_injective d heq))
    simp [h1, hne]

private lemma cpaFixedGroup_left_ge (F : PrimeOrderGroupFamily) (d : F.Desc)
    (hq : 3 ≤ F.order d) (n : ℕ) :
    (1 : ℝ) / (F.order d : ℝ) - 1 / 2 ^ n ≤
      (Game.succProbability (F.masseyOmuraINDCPAGame (fun _ => PMF.pure d) false
        (cpaFixedGroupAdversary F) n) : ℝ) := by
  rw [cpaFixedGroup_left_eq F d hq n]
  have hrew : ((ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun keyA =>
      PMF.pure (decide ((keyA.encExp : ZMod (F.order d)) = 1))) =
      (ProbComp.eval (F.sampleExp n d)).bind fun r =>
        PMF.pure (decide ((if (r : ZMod (F.order d)) = 0 then (1 : ZMod (F.order d))
          else (r : ZMod (F.order d))) = 1)) := by
    simp only [masseyOmuraKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, F.masseyOmuraKeyPair_encExp_cast]
  rw [hrew]
  let f : ZMod (F.order d) → Game := fun α =>
    PMF.pure (decide ((if α = 0 then (1 : ZMod (F.order d)) else α) = 1))
  have hnear : (Game.advantage ((ProbComp.eval (F.sampleExp n d)).bind fun r =>
      f (r : ZMod (F.order d))) ((PMF.uniformOfFintype (ZMod (F.order d))).bind f) : ℝ) ≤
      1 / 2 ^ n := by
    exact_mod_cast F.advantage_bind_sampleExp_le n d f
  rw [Game.coe_advantage] at hnear
  have hunif : (1 : ℝ) / (F.order d : ℝ) ≤
      (Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind f) : ℝ) := by
    have hterm : (F.order d : ℝ≥0∞)⁻¹ ≤
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind f) true := by
      rw [PMF.bind_apply, tsum_fintype]
      calc (F.order d : ℝ≥0∞)⁻¹
          = (PMF.uniformOfFintype (ZMod (F.order d))) (1 : ZMod (F.order d)) * f 1 true := by
            simp [f, PMF.uniformOfFintype_apply, PMF.pure_apply]
        _ ≤ _ := Finset.single_le_sum
            (f := fun α : ZMod (F.order d) =>
              (PMF.uniformOfFintype (ZMod (F.order d))) α * f α true)
            (fun _ _ => zero_le) (Finset.mem_univ (1 : ZMod (F.order d)))
    have hnn := ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hterm
    rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, ← one_div] at hnn
    exact_mod_cast hnn
  linarith [(abs_sub_le_iff.mp hnear).2]

/-- **Fixed-group non-vacuity of `MasseyOmuraINDCPA`**: for every `PrimeOrderGroupFamily` `F` and
every odd-prime fixed group `d` (`3 ≤ F.order d`), the constant setup `fun _ => PMF.pure d` fails
`MasseyOmuraINDCPA`: testing `pass1 = encode g ∧ pass2 = pass3` on `(k₀, k₁) = (1, 2)` never
accepts under `k₁ = 2` and accepts with probability at least `1 / F.order d - 1 / 2 ^ n` under
`k₀ = 1`. -/
theorem not_masseyOmuraINDCPA_const (F : PrimeOrderGroupFamily) (d : F.Desc)
    (hq : 3 ≤ F.order d) : ¬ F.MasseyOmuraINDCPA (fun _ => PMF.pure d) := by
  intro hCPA
  have hneg := hCPA (cpaFixedGroupAdversary F) (isPPT_cpaFixedGroupAdversary F)
  have hev := hneg.eventually_le_inv_polynomial (p := fun _ => 2 * F.order d + 1)
    (by fun_prop) (fun _ => by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let n := max N (2 * F.order d)
  have hle := hN n (le_max_left _ _)
  rw [cpaFixedGroup_right_false F d hq n, Game.advantage_pure_false] at hle
  have hge := cpaFixedGroup_left_ge F d hq n
  have hqpos : (0 : ℝ) < F.order d := Nat.cast_pos.mpr (F.prime_order d).pos
  have hpow : (2 * F.order d : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (le_max_right N (2 * F.order d)).trans (Nat.lt_two_pow_self (n := n)).le
  have hinv : (1 : ℝ) / 2 ^ n ≤ 1 / (2 * F.order d) :=
    one_div_le_one_div_of_le (by positivity) hpow
  have hhalf : (1 : ℝ) / (F.order d : ℝ) - 1 / (2 * (F.order d : ℝ)) =
      1 / (2 * (F.order d : ℝ)) := by field_simp; ring
  have hstrict : (1 : ℝ) / ((2 * F.order d + 1 : ℕ) : ℝ) < 1 / (2 * (F.order d : ℝ)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith
  linarith

end CslibFrontierTests.Crypto.MasseyOmuraSecurity
