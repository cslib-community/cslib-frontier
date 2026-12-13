/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# Chou–Orlandi OT security clients

Concrete word-level tests, Bertrand-prime adaptive instantiations of
`CDH.coSenderPrivacy`, `CDH.coSenderPrivacy_pure`, and `DDH.coSenderPrivacy`, and
unconditional non-vacuity refutations over `primeFields` (`primeDecodableFields`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ChouOrlandiOTSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.DecodablePrimeOrderGroupFamily Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-! ### Decodable prime-field group family and concrete `p = 23` checks -/

private def primeDecode (d : primeFields.Desc) (w : List Bool) :
    Option (primeFields.Carrier d) :=
  if decide (encNat (ofBits w) = w ∧ ofBits w < d.val) then
    some ((ofBits w : ℕ) : ZMod d.val)
  else none

private theorem primeDecode_encode (d : primeFields.Desc) (x : primeFields.Carrier d) :
    primeDecode d (primeFields.encode d x) = some x := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  simp [primeDecode, primeFields, ZMod.val_lt x, ZMod.natCast_zmod_val x]

private theorem primeEncode_eq_of_decode {d : primeFields.Desc} {w : List Bool}
    {x : primeFields.Carrier d} (h : primeDecode d w = some x) :
    w = primeFields.encode d x := by
  unfold primeDecode at h
  simp only [Option.ite_none_right_eq_some, decide_eq_true_eq, Option.some.injEq] at h
  have hx : x.val = ofBits w := by
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    rw [← h.2, ZMod.val_natCast, Nat.mod_eq_of_lt h.1.2]
  simpa [primeFields, hx] using h.1.1.symm

private theorem computableInPolyTime_primeIsElem :
    ComputableInPolyTime
      (fun p : primeFields.Desc × List Bool => (primeDecode p.1 p.2).isSome)
      (encProd primeFields.encDesc encBits) encBool := by
  have heq :
      (fun p : primeFields.Desc × List Bool => (primeDecode p.1 p.2).isSome) =
        fun p : primeFields.Desc × List Bool =>
          (encNat (ofBits p.2) == p.2) && decide (ofBits p.2 < p.1.val) := by
    funext p
    cases he : (encNat (ofBits p.2) == p.2) <;>
      cases hlt : decide (ofBits p.2 < p.1.val) <;>
      simp_all [primeDecode, beq_iff_eq]
  rw [heq]
  have hd : ComputableInPolyTime (fun p : primeFields.Desc × List Bool => p.1.val)
      (encProd primeFields.encDesc encBits) encNat :=
    computableInPolyTime_val.comp (ComputableInPolyTime.fst primeFields.encDesc encBits)
  have hof : ComputableInPolyTime (fun p : primeFields.Desc × List Bool => ofBits p.2)
      (encProd primeFields.encDesc encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd _ _)
  have hcanon : ComputableInPolyTime
      (fun p : primeFields.Desc × List Bool => encNat (ofBits p.2))
      (encProd primeFields.encDesc encBits) encBits :=
    hof.encoding_comp
  exact (hcanon.beq (ComputableInPolyTime.snd _ _)).bool_and' (hof.binary_lt' hd)

private noncomputable def primeDecodableFields : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := primeFields
  decode := primeDecode
  decode_encode := primeDecode_encode
  encode_eq_of_decode_eq_some := primeEncode_eq_of_decode
  computableInPolyTime_isElem := computableInPolyTime_primeIsElem

private def d23 : primeDecodableFields.Desc := ⟨23, by norm_num⟩

private theorem d23_invalid_pkWord_not_elem :
    primeDecodableFields.isElem (d23, [false]) = false ∧
      primeDecodableFields.isElem (d23, encNat 23) = false := by
  change (primeDecode d23 [false]).isSome = false ∧
    (primeDecode d23 (encNat 23)).isSome = false
  decide

private theorem d23_coReceiverProb_invalid_none :
    primeDecodableFields.coReceiverProb 4 d23 false [false] = pure none ∧
      primeDecodableFields.coReceiverProb 4 d23 true (encNat 23) = pure none := by
  have hinv := d23_invalid_pkWord_not_elem
  simp only [coReceiverProb, hinv.1, hinv.2, Bool.false_eq_true, ↓reduceIte, and_self]

private theorem d23_coSenderEncOracle_invalid_none (keys : COKeyPair)
    (m0 m1 : List Bool) :
    primeDecodableFields.coSenderEncOracle 4 d23 keys m0 m1 (encNat 23) = pure none := by
  simp only [coSenderEncOracle, d23_invalid_pkWord_not_elem.2, Bool.false_eq_true, ↓reduceIte]

private theorem d23_word_roundtrip_and_wrong_choice :
    let F := primeDecodableFields
    let a := 5
    let k := 7
    let pk := F.smul (d23, a, F.encode d23 (F.generator d23))
    let g := F.encode d23 (F.generator d23)
    let m0 := [true, false, true, false]
    let m1 := [false, true, true, false]
    let H (w : List Bool) := List.take 4 (w ++ [true, false, true, false])
    let runChoice (c : Bool) :=
      let kG := F.smul (d23, k, g)
      let msg := if c then F.add (d23, pk, kG) else kG
      let recvKey := F.smul (d23, k, pk)
      let k0 := F.smul (d23, a, msg)
      let k1 := F.smul (d23, a, F.coSubWord d23 msg pk)
      let ct0 := Cslib.BitString.listXor 4 [H k0, m0]
      let ct1 := Cslib.BitString.listXor 4 [H k1, m1]
      let dec := Cslib.BitString.listXor 4 [H recvKey, if c then ct1 else ct0]
      let decWrong := Cslib.BitString.listXor 4 [H recvKey, if c then ct0 else ct1]
      (F.isElem (d23, msg), dec, decWrong)
    runChoice false = (true, m0, [false, false, false, false]) ∧
      runChoice true = (true, m1, [true, true, true, false]) := by
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  let g := primeDecodableFields.generator d23
  let encS (m : ℕ) :=
    primeDecodableFields.encode d23 ((m : ZMod (primeDecodableFields.order d23)) • g)
  have hencS (m : ℕ) (hm : m < 23) : encS m = encNat m := by
    have : NeZero 23 := ⟨by norm_num⟩
    change primeFields.encode d23 ((m : ZMod 23) • (1 : ZMod 23)) = encNat m
    change encNat (((m : ZMod 23) * 1 : ZMod 23).val) = encNat m
    rw [mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
  have h_pk : primeDecodableFields.smul (d23, 5, primeDecodableFields.encode d23 g) = encS 5 := by
    rw [primeDecodableFields.smul_encode]
  have h_kG : primeDecodableFields.smul (d23, 7, primeDecodableFields.encode d23 g) = encS 7 := by
    rw [primeDecodableFields.smul_encode]
  have h_add : primeDecodableFields.add (d23, encS 5, encS 7) = encS 12 := by
    rw [primeDecodableFields.add_encode, ← add_smul]
    exact congrArg (fun s => primeDecodableFields.encode d23 (s • g))
      (by change (5 : ZMod 23) + 7 = 12; decide)
  have h_recv : primeDecodableFields.smul (d23, 7, encS 5) = encS 12 := by
    rw [primeDecodableFields.smul_encode, smul_smul]
    exact congrArg (fun s => primeDecodableFields.encode d23 (s • g))
      (by change (7 : ZMod 23) * 5 = 12; decide)
  have h_k0F : primeDecodableFields.smul (d23, 5, encS 7) = encS 12 := by
    rw [primeDecodableFields.smul_encode, smul_smul]
    exact congrArg (fun s => primeDecodableFields.encode d23 (s • g))
      (by change (5 : ZMod 23) * 7 = 12; decide)
  have h_k1F : primeDecodableFields.smul (d23, 5,
      primeDecodableFields.coSubWord d23 (encS 7) (encS 5)) = encS 10 := by
    rw [primeDecodableFields.coSubWord_encode, primeDecodableFields.smul_encode,
      ← sub_smul, smul_smul]
    exact congrArg (fun s => primeDecodableFields.encode d23 (s • g))
      (by change (5 : ZMod 23) * (7 - 5) = 10; decide)
  have h_k0T : primeDecodableFields.smul (d23, 5, encS 12) = encS 14 := by
    rw [primeDecodableFields.smul_encode, smul_smul]
    exact congrArg (fun s => primeDecodableFields.encode d23 (s • g))
      (by change (5 : ZMod 23) * 12 = 14; decide)
  have h_k1T : primeDecodableFields.smul (d23, 5,
      primeDecodableFields.coSubWord d23 (encS 12) (encS 5)) = encS 12 := by
    rw [primeDecodableFields.coSubWord_encode, primeDecodableFields.smul_encode,
      ← sub_smul, smul_smul]
    exact congrArg (fun s => primeDecodableFields.encode d23 (s • g))
      (by change (5 : ZMod 23) * (12 - 5) = 12; decide)
  rw [h_pk, h_kG, h_add, h_recv, h_k0F, h_k1F, h_k0T, h_k1T,
    primeDecodableFields.isElem_encode, primeDecodableFields.isElem_encode,
    hencS 12 (by norm_num), hencS 10 (by norm_num), hencS 14 (by norm_num)]
  decide

/-! ### Bertrand-prime adaptive instantiation of `CDH` / `DDH` sender privacy -/

private noncomputable def bertrandPrime (n : ℕ) : primeDecodableFields.Desc :=
  let h := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (Nat.ne_of_gt Nat.one_le_two_pow)
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private theorem two_pow_lt_order_bertrandPrime (n : ℕ) :
    2 ^ n < primeDecodableFields.order (bertrandPrime n) :=
  (Classical.choose_spec
    (Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (Nat.ne_of_gt Nat.one_le_two_pow))).2.1

private theorem order_bertrandPrime_le (n : ℕ) :
    primeDecodableFields.order (bertrandPrime n) ≤ 2 ^ (n + 1) := by
  have h := (Classical.choose_spec
    (Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (Nat.ne_of_gt Nat.one_le_two_pow))).2.2
  have hord : primeDecodableFields.order (bertrandPrime n) =
      Classical.choose
        (Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (Nat.ne_of_gt Nat.one_le_two_pow)) := rfl
  rw [hord]
  exact h.trans (by rw [Nat.pow_succ, mul_comm])

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeDecodableFields.encDesc (bertrandPrime n)).length := by
  have hle : ∀ n, (primeDecodableFields.encDesc (bertrandPrime n)).length ≤ n + 2 := by
    intro n
    have hord : (bertrandPrime n).val < 2 ^ (n + 2) :=
      (order_bertrandPrime_le n).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hlen : (primeDecodableFields.encDesc (bertrandPrime n)).length =
        (bertrandPrime n).val.size := by
      change (encNat (bertrandPrime n).val).length = (bertrandPrime n).val.size
      simp [encNat_apply, Nat.size_eq_bits_len]
    rw [hlen]
    exact Nat.size_le.mpr hord
  exact polynomiallyBounded_iff_le.mpr ⟨2, 1, fun n => by
    have := hle n
    simpa [pow_one] using (show n + 2 ≤ 2 * (n + 1) by omega).trans' this⟩

private def constZeroMsgs (n : ℕ) (_ : primeDecodableFields.Desc) :
    ProbComp (List Bool × List Bool) :=
  pure (List.replicate (n + 1) false, List.replicate (n + 1) true)

private theorem isPPTOn_constZeroMsgs :
    IsPPTOn (encProd encUnary primeDecodableFields.encDesc) (encProd encBits encBits)
      (fun p => constZeroMsgs p.1 p.2) := by
  unfold constZeroMsgs
  have hl : ComputableInPolyTime
      (fun p : ℕ × primeDecodableFields.Desc => List.replicate (p.1 + 1) false)
      (encProd encUnary primeDecodableFields.encDesc) encBits := by
    fun_prop
  have hr : ComputableInPolyTime
      (fun p : ℕ × primeDecodableFields.Desc => List.replicate (p.1 + 1) true)
      (encProd encUnary primeDecodableFields.encDesc) encBits := by
    fun_prop
  exact (hl.prod hr).isPPTOn

/-- An adaptive malicious receiver sending `encNat 1` on the OT channel `false`, then hashing the
received ciphertext prefix on the RO channel `true`. -/
private def adaptiveReceiver (n : ℕ) (_ : List Bool) : FunctionOracleComp Bool Bool := do
  let ct ← List.take (n + 8) <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
  let digest ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, ct)
  return digest.headD false

private theorem isOraclePPT_adaptiveReceiver :
    IsOraclePPT encBool adaptiveReceiver := by
  unfold IsOraclePPT adaptiveReceiver
  have hq0 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take (p.1 + 8) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [true])) :=
    IsOraclePPTOn.query_take false (ComputableInPolyTime.const [true]) (by fun_prop)
  refine hq0.bind_with ?_
  have hq1 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, p.2)) :=
    IsOraclePPTOn.query_take true (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 1)
  refine hq1.bind_with ?_
  exact (show ComputableInPolyTime
    (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.2.headD false)
    (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool by
    fun_prop).isOraclePPTOn

private theorem bertrand_cdh_sender_privacy_instantiation
    (hCDH : primeDecodableFields.toPrimeOrderGroupFamily.CDH fun n => PMF.pure (bertrandPrime n)) :
    ∃ sim : ℕ → primeDecodableFields.Desc → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encProd encUnary primeDecodableFields.encDesc) encBool
        (fun p => sim p.1 p.2) ∧
      Negligible fun n =>
        Game.advantage
          (primeDecodableFields.coSenderRealGame (fun n => PMF.pure (bertrandPrime n))
            (fun n => n + 1) constZeroMsgs adaptiveReceiver n)
          (coSenderIdealGame (fun n => PMF.pure (bertrandPrime n)) constZeroMsgs sim n) := by
  obtain ⟨sim, hsim, hneg⟩ := CDH.coSenderPrivacy_pure hCDH polynomiallyBounded_bertrandPrime
    (msgLen := fun n => n + 1) (by fun_prop) adaptiveReceiver isOraclePPT_adaptiveReceiver
  refine ⟨sim, hsim, hneg constZeroMsgs isPPTOn_constZeroMsgs fun n _ m hm => ?_⟩
  simp only [constZeroMsgs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
  subst hm
  simp

private theorem bertrand_ddh_sender_privacy_instantiation
    (hDDH : primeDecodableFields.toPrimeOrderGroupFamily.DDH fun n => PMF.pure (bertrandPrime n)) :
    ∃ sim : ℕ → primeDecodableFields.Desc → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encProd encUnary primeDecodableFields.encDesc) encBool
        (fun p => sim p.1 p.2) ∧
      Negligible fun n =>
        Game.advantage
          (primeDecodableFields.coSenderRealGame (fun n => PMF.pure (bertrandPrime n))
            (fun n => n + 1) constZeroMsgs adaptiveReceiver n)
          (coSenderIdealGame (fun n => PMF.pure (bertrandPrime n)) constZeroMsgs sim n) := by
  have hsec : primeDecodableFields.COSenderPrivacy
      (fun n => PMF.pure (bertrandPrime n)) (fun n => n + 1) :=
    DDH.coSenderPrivacy hDDH polynomiallyBounded_bertrandPrime
      (fun _ _ hd => by rw [PMF.mem_support_pure_iff] at hd; rw [hd])
      (m := fun n => 2 ^ n) (fun _ => pow_pos (by norm_num) _)
      (fun n d hd => by
        rw [PMF.mem_support_pure_iff] at hd
        subst hd
        exact (two_pow_lt_order_bertrandPrime n).le)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using negligible_one_div_two_pow)
      (msgLen := fun n => n + 1) (by fun_prop)
  obtain ⟨sim, hsim, hneg⟩ := hsec adaptiveReceiver isOraclePPT_adaptiveReceiver
  refine ⟨sim, hsim, hneg constZeroMsgs isPPTOn_constZeroMsgs fun n _ m hm => ?_⟩
  simp only [constZeroMsgs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
  subst hm
  simp

/-! ### Unconditional non-vacuity refutations on `primeFields` -/

private theorem not_ddh_const_primeDecodable (d : primeDecodableFields.Desc) :
    ¬ primeDecodableFields.toPrimeOrderGroupFamily.DDH fun _ => PMF.pure d :=
  PrimeOrderGroupFixture.not_ddh_const primeFields d

private noncomputable def primeFieldCDHSolver (_ : ℕ)
    (p : primeDecodableFields.Desc × List Bool × List Bool) : ProbComp (List Bool) :=
  pure (primeDecodableFields.smul (p.1, ofBits p.2.1, p.2.2))

private theorem isPPTOn_primeFieldCDHSolver :
    IsPPTOn primeDecodableFields.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => primeFieldCDHSolver x.1 x.2) := by
  unfold primeFieldCDHSolver
  have hs : ComputableInPolyTime
      (fun x : ℕ × primeDecodableFields.Desc × List Bool × List Bool =>
        primeDecodableFields.smul (x.2.1, ofBits x.2.2.1, x.2.2.2))
      primeDecodableFields.toPrimeOrderGroupFamily.encWordCDHInput encBits := by
    have hd : ComputableInPolyTime
        (fun x : ℕ × primeDecodableFields.Desc × List Bool × List Bool => x.2.1)
        primeDecodableFields.toPrimeOrderGroupFamily.encWordCDHInput
        primeDecodableFields.encDesc := by fun_prop
    have ha : ComputableInPolyTime
        (fun x : ℕ × primeDecodableFields.Desc × List Bool × List Bool => ofBits x.2.2.1)
        primeDecodableFields.toPrimeOrderGroupFamily.encWordCDHInput encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    have hv : ComputableInPolyTime
        (fun x : ℕ × primeDecodableFields.Desc × List Bool × List Bool => x.2.2.2)
        primeDecodableFields.toPrimeOrderGroupFamily.encWordCDHInput encBits := by fun_prop
    exact primeDecodableFields.computableInPolyTime_smul.comp (hd.prod (ha.prod hv))
  exact hs.isPPTOn

private theorem succProbability_cdhWordGame_primeFieldSolver
    (setup : ℕ → PMF primeDecodableFields.Desc) (n : ℕ) :
    Game.succProbability
      (primeDecodableFields.toPrimeOrderGroupFamily.cdhWordGame
        setup primeFieldCDHSolver n) = 1 := by
  rw [Game.succProbability]
  suffices h :
      (primeDecodableFields.toPrimeOrderGroupFamily.cdhWordGame
        setup primeFieldCDHSolver n) true = 1 by
    rw [h, ENNReal.toNNReal_one]
  unfold PrimeOrderGroupFamily.cdhWordGame Game.withSetup primeFieldCDHSolver
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
  have hval : ∀ (d : primeDecodableFields.Desc) (a : ZMod (primeDecodableFields.order d)),
      ofBits (primeDecodableFields.encode d (a • primeDecodableFields.generator d)) = a.val := by
    rintro ⟨p, hp⟩
    change ∀ a : ZMod p, ofBits (encNat (a • (1 : ZMod p)).val) = a.val
    intro a
    simp [smul_eq_mul]
  have hpt : ∀ d (a b : ZMod (primeDecodableFields.order d)),
      (decide (primeDecodableFields.smul
        (d, ofBits (primeDecodableFields.encode d (a • primeDecodableFields.generator d)),
          primeDecodableFields.encode d (b • primeDecodableFields.generator d)) =
        primeDecodableFields.encode d ((a * b) • primeDecodableFields.generator d))) = true := by
    intro d a b
    have ha : ofBits (primeDecodableFields.encode d
        (a • primeDecodableFields.generator d)) = a.val := hval d a
    rw [ha, primeDecodableFields.smul_encode, ZMod.natCast_zmod_val, smul_smul]
    exact decide_eq_true rfl
  simp_rw [hpt, PMF.bind_const]
  simp

private theorem not_cdh_bertrand :
    ¬ primeDecodableFields.toPrimeOrderGroupFamily.CDH fun n => PMF.pure (bertrandPrime n) := by
  intro hCDH
  have hW := (primeDecodableFields.cdh_iff_encoded fun n => PMF.pure (bertrandPrime n)).mp hCDH
  have hneg := hW primeFieldCDHSolver isPPTOn_primeFieldCDHSolver
  simp only [succProbability_cdhWordGame_primeFieldSolver] at hneg
  exact not_negligible_const one_ne_zero hneg

end CslibFrontierTests.Crypto.ChouOrlandiOTSecurity
