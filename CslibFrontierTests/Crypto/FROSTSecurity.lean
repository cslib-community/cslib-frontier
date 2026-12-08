/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.FROST.Scheme
import CslibFrontier.Crypto.Computational.FROST.Security
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# FROST threshold Schnorr security clients

Ordinary `module` clients exercising word-level FROST
(`CslibFrontier/Crypto/Computational/FROST/Scheme.lean`,
`CslibFrontier/Crypto/Computational/FROST/Equivocation.lean`,
`CslibFrontier/Crypto/Computational/FROST/ForkPass.lean`, and
`CslibFrontier/Crypto/Computational/FROST/Security.lean`):

* Decidable checks on `frostCorruptValid` and `frostQuorumValid` covering valid sets, duplicates,
  out-of-range party indices, and threshold bounds.
* `frost_honest_completeness` in the order-`11` Schnorr subgroup modulo `23` using
  `schnorrDecodableGroups.isElem`, exercising both per-share `frostVerifyShareWord` verification
  and aggregate `frostVerifyWord` acceptance.
* A concrete adaptive static-corruption `FROSTForger` and its `FROSTForger.IsPPT` certificate.
* `DecodablePrimeOrderGroupFamily.DiscreteLog.frost_singleRound_eufCma` over
  `schnorrDecodableGroups` and an unconditional-parameter instance of
  `PrimeOrderGroupFamily.DiscreteLog.frost_singleRound_eufCma` over the additive Bertrand-prime
  groups `primeFields`.
* Non-vacuity (`not_frostSingleRoundSecure_const`): for every fixed group descriptor `fun _ => d`
  of any `PrimeOrderGroupFamily`, a constant-time forger guessing `sk = 0` refutes
  `FROSTSingleRoundSecure`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.FROSTSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols.FROST Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal ENNReal

/-! ### Validation and honest completeness -/

example : frostCorruptValid 5 3 [0, 2] = true := by decide
example : frostCorruptValid 5 3 [] = true := by decide
example : frostCorruptValid 5 3 [1, 1] = false := by decide
example : frostCorruptValid 5 3 [0, 5] = false := by decide
example : frostCorruptValid 5 3 [0, 1, 2] = false := by decide
example : frostQuorumValid 5 3 [0, 2, 4] = true := by decide
example : frostQuorumValid 5 3 [0, 2] = false := by decide

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

example (n width : ℕ) {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈
      (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support)
    (msg : List Bool) {store : List (List Bool × BitString width)}
    {repliesWord : List Bool} {store' : List (List Bool × BitString width)}
    (hsig : (repliesWord, store') ∈
      (ProbOracleComp.runWith (frostLazyROM width)
        (schnorrGroups.frostSignSession schnorrDecodableGroups.isElem n d23 3 2 width
          pk [] shares (encFROSTSignReq ⟨[0, 2], msg, []⟩)) store).support) :
    ∃ (replies : List FROSTShareReply) (R : schnorrGroups.Carrier d23) (c : BitString width),
      repliesWord = encSilentOption (encList encFROSTShareReply) (some replies) ∧
      (∀ r ∈ replies, ∃ rho, schnorrGroups.frostVerifyShareWord d23 r.commit rho
        (frostLagrangeWeight (schnorrGroups.order d23) [0, 2] r.party)
        (ofBits (List.take width (List.ofFn c))) (vks.getD r.party []) r.response = true) ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (schnorrGroups.frostVerifyWord d23 width pk msg
            (schnorrGroups.frostAggregateWord d23 (schnorrGroups.encode d23 R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') := by
  obtain ⟨replies, R, c, hrep, _, hverShare, hver⟩ :=
    schnorrGroups.frost_honest_completeness schnorrDecodableGroups.isElem_eq_true_iff
      n d23 3 2 width (by norm_num) (by change 3 < (23, 11, 2).2.1; norm_num)
      hkey (by decide) msg hsig
  exact ⟨replies, R, c, hrep, hverShare, hver⟩

/-! ### Adaptive PPT forger and Schnorr-group single-round EUF-CMA -/

/-- A sample adaptive two-stage static-corruption forger: Stage 1 corrupts party `0`, and Stage 2
queries the signing oracle and shared random oracle before outputting a fresh `(msg, sig)`. -/
private def sampleFROSTForger (F : PrimeOrderGroupFamily) : F.FROSTForger where
  chooseCorrupt _ _ := pure ([0], [true])
  forge _ forgeIn := do
    let req := encFROSTSignReq ⟨[0, 1], [false], [(0, ⟨List.take 1 forgeIn, []⟩)]⟩
    let rep ← List.take 2 <$> ProbOracleComp.query (false, req)
    let chal ← List.take 2 <$> ProbOracleComp.query (true, List.take 1 rep)
    return (true :: chal, rep)

private theorem sampleFROSTForger_isPPT (F : PrimeOrderGroupFamily) :
    (sampleFROSTForger F).IsPPT := by
  refine ⟨by unfold sampleFROSTForger; realize_ppt, ?_⟩
  have htake0 : ComputableInPolyTime (fun p : ℕ × List Bool => List.take 1 p.2)
      (encProd encUnary encBits) encBits := by
    polytime
  have hreq : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        encFROSTSignReq ⟨[0, 1], [false], [(0, ⟨List.take 1 p.2, []⟩)]⟩)
      (encProd encUnary encBits) encBits := by
    have hcom : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          ([(0, ⟨List.take 1 p.2, []⟩)] : List (ℕ × FROSTCommitWord)))
        (encProd encUnary encBits) encFROSTCommitMap :=
      (ComputableInPolyTime.cons (encProd encNat encFROSTCommitWord)).comp
        (((ComputableInPolyTime.const 0).prod
          (encFROSTCommitWord_mk_polyTime htake0 (ComputableInPolyTime.const []))).prod
          (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.encoding_comp
      (encFROSTSignReq_mk_polyTime (ComputableInPolyTime.const [0, 1])
        (ComputableInPolyTime.const [false]) hcom)
  unfold IsOraclePPT sampleFROSTForger
  dsimp only
  refine (IsOraclePPTOn.query_take false hreq (ComputableInPolyTime.const 2)).bind_with ?_
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

example (description : ℕ → schnorrDecodableGroups.Desc)
    (hdesc : PolynomiallyBounded fun n => (schnorrDecodableGroups.encDesc (description n)).length)
    (hDL : schnorrDecodableGroups.toPrimeOrderGroupFamily.DiscreteLog
      fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrDecodableGroups.toPrimeOrderGroupFamily.frostEufCmaGame
        schnorrDecodableGroups.isElem description (fun _ => 3) (fun _ => 2) (fun n => n)
        (sampleFROSTForger schnorrDecodableGroups.toPrimeOrderGroupFamily) n) := by
  have hsec := DecodablePrimeOrderGroupFamily.DiscreteLog.frost_singleRound_eufCma hDL hdesc
    (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.id' (encIn := encUnary))
    (Filter.Eventually.of_forall fun _ => by norm_num)
    negligible_one_div_two_pow
  exact hsec _ (sampleFROSTForger_isPPT _)

/-! ### Unconditional parameters: additive groups of Bertrand primes -/

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

private def primeFieldsIsElem (p : primeFields.Desc × List Bool) : Bool :=
  (encNat (ofBits p.2) == p.2) && decide (ofBits p.2 < p.1.val)

private theorem computableInPolyTime_primeFieldsIsElem :
    ComputableInPolyTime primeFieldsIsElem (encProd primeFields.encDesc encBits) encBool := by
  have ha : ComputableInPolyTime (fun p : primeFields.Desc × List Bool => ofBits p.2)
      (encProd primeFields.encDesc encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd primeFields.encDesc encBits)
  have hbeq : ComputableInPolyTime
      (fun p : primeFields.Desc × List Bool => encNat (ofBits p.2) == p.2)
      (encProd primeFields.encDesc encBits) encBool :=
    ComputableInPolyTime.beq
      ((ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl).comp ha)
      (ComputableInPolyTime.snd primeFields.encDesc encBits)
  have hlt : ComputableInPolyTime
      (fun p : primeFields.Desc × List Bool => decide (ofBits p.2 < p.1.val))
      (encProd primeFields.encDesc encBits) encBool :=
    ComputableInPolyTime.binary_lt.comp (ha.prod
      (computableInPolyTime_val.comp (ComputableInPolyTime.fst primeFields.encDesc encBits)))
  exact (hbeq.bool_and' hlt).of_enc_eq fun p => by simp only [primeFieldsIsElem]

private theorem primeFieldsIsElem_eq_true_iff (d : primeFields.Desc) (w : List Bool) :
    primeFieldsIsElem (d, w) = true ↔ w ∈ Set.range (primeFields.encode d) := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  simp only [primeFieldsIsElem, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    encNat_apply, Set.mem_range]
  constructor
  · rintro ⟨hbits, hlt⟩
    refine ⟨((ofBits w : ℕ) : ZMod d.val), ?_⟩
    simpa [primeFields, ZMod.val_natCast_of_lt hlt] using hbits
  · rintro ⟨x, rfl⟩
    simp only [ofBits_bits]
    exact ⟨trivial, ZMod.val_lt x⟩

example (hDL : primeFields.DiscreteLog fun n => PMF.pure (bertrandPrime n)) :
    primeFields.FROSTSingleRoundSecure primeFieldsIsElem bertrandPrime
      (fun _ => 3) (fun _ => 2) (fun n => n) :=
  PrimeOrderGroupFamily.DiscreteLog.frost_singleRound_eufCma computableInPolyTime_primeFieldsIsElem
    primeFieldsIsElem_eq_true_iff hDL polynomiallyBounded_bertrandPrime
    (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.id' (encIn := encUnary))
    (Filter.Eventually.of_forall fun _ => by norm_num)
    negligible_one_div_two_pow

/-! ### Fixed-group non-vacuity -/

/-- A trivial constant-time forger targeting `sk = 0`: corrupts no parties and returns the identity
commitment and zero response on the empty message. -/
private def zeroForger (F : PrimeOrderGroupFamily) (d : F.Desc) : F.FROSTForger where
  chooseCorrupt _ _ := pure ([], [])
  forge _ _ := pure ([], encProd encBits encBits (F.encode d 0, []))

private theorem zeroForger_isPPT (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (zeroForger F d).IsPPT := by
  refine ⟨(ComputableInPolyTime.const ([], [])).isPPTOn, ?_⟩
  unfold IsOraclePPT zeroForger
  fun_prop

private theorem zero_le_frostEufCmaGame_zeroForger (F : PrimeOrderGroupFamily)
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (n : ℕ) :
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))) 0 ≤
      (F.frostEufCmaGame isElem (fun _ => d) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (zeroForger F d) n) true := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have h1 : frostCorruptValid 1 1 [] = true := by decide
  have hrep : ProbComp.eval (OracleComp.replicate 1 (F.sampleExp n d)) =
      (ProbComp.eval (F.sampleExp n d)).map fun k => [k] := by
    simp [OracleComp.replicate, ProbComp.eval_map]
  have hf : ∀ k : ℕ, (k : ZMod (F.order d)) = 0 →
      (ProbOracleComp.runWith (frostLazyROM 1)
        (F.frostVerifyWord d 1 (F.smul (d, k % F.order d, F.encode d (F.generator d))) []
          (encProd encBits encBits (F.encode d 0, []))) []).bind (fun r => PMF.pure r.1) =
        PMF.pure true := by
    intro k hk
    rw [F.smul_encode, ZMod.natCast_mod, hk, zero_smul]
    simp only [frostVerifyWord, (Decoder.bits.pair Decoder.bits).decode_enc,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, frostLazyROM, List.lookup_nil]
    have hv : ∀ c : BitString 1,
        F.encodeSchnorrVerify d (F.encode d 0) (F.encode d 0) (List.take 1 (List.ofFn c)) [] =
          true := by
      intro c
      rw [F.encodeSchnorrVerify_eq_true_iff]
      simp only [ofBits, List.foldr_nil, Nat.cast_zero, zero_smul, smul_zero, sub_zero]
    simp only [pmf_norm, Function.comp_def, Prod.map, hv, PMF.bind_const]
  simp only [frostEufCmaGame, zeroForger, frostKeyGen, h1, ↓reduceIte, ProbComp.eval_pure,
    ProbComp.eval_bind, ProbOracleComp.runWith_pure, List.not_mem_nil, hrep, pmf_norm,
    Function.comp_def, List.headD_cons]
  rw [PMF.map_apply, PMF.bind_apply]
  refine tsum_le_tsum fun a => ?_
  split_ifs with ha
  · rw [hf a ha.symm]; simp
  · exact zero_le

/-- **Single-round FROST EUF-CMA fails for any fixed group descriptor**: guessing `sk = 0` breaks
the scheme with non-negligible probability `≈ 1 / F.order d`. -/
private theorem not_frostSingleRoundSecure_const (F : PrimeOrderGroupFamily)
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) :
    ¬ F.FROSTSingleRoundSecure isElem (fun _ => d) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  intro hsec
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hneg := hsec (zeroForger F d) (zeroForger_isPPT F d)
  have hev := hneg.eventually_le_inv_polynomial
    (PolynomiallyBounded.const (4 * F.order d)) (fun _ => by positivity [F.prime_order d |>.pos])
  have h2pow : ∀ᶠ n : ℕ in Filter.atTop, (1 / (2 ^ n : ℝ)) ≤ 1 / (4 * F.order d : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨4 * F.order d, fun n hn => ?_⟩
    exact one_div_le_one_div_of_le (by exact_mod_cast (by positivity [F.prime_order d |>.pos] :
      0 < 4 * F.order d)) (by exact_mod_cast hn.trans (Nat.lt_two_pow_self.le))
  obtain ⟨n, hn1, hn2⟩ := (hev.and h2pow).exists
  have hclose := F.closeTo_uniform_sampleExp n d {0}
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card] at hclose
  have hle := hclose.trans (add_le_add (zero_le_frostEufCmaGame_zeroForger F isElem d n) le_rfl)
  rw [← Game.coe_succProbability_ennreal] at hle
  have hleR : (1 : ℝ) / (F.order d : ℝ) ≤
      (Game.succProbability (F.frostEufCmaGame isElem (fun _ => d) (fun _ => 1)
        (fun _ => 1) (fun _ => 1) (zeroForger F d) n) : ℝ) + 1 / (2 ^ n : ℝ) := by
    have hle' := ENNReal.toReal_mono (by simp) hle
    ennreal_to_real at hle'
    simpa only [one_div, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] using hle'
  have hqpos : (0 : ℝ) < 1 / (F.order d : ℝ) := by
    have := (F.prime_order d).pos
    positivity
  have h14 : (1 : ℝ) / ((4 * F.order d : ℕ) : ℝ) = 1 / 4 * (1 / (F.order d : ℝ)) := by
    push_cast; ring
  have h14' : (1 : ℝ) / (4 * (F.order d : ℝ)) = 1 / 4 * (1 / (F.order d : ℝ)) := by ring
  rw [h14] at hn1
  rw [h14'] at hn2
  linarith

end CslibFrontierTests.Crypto.FROSTSecurity
