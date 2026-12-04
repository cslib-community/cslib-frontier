/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.AdaptorSig.Security
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Computational Schnorr adaptor signature tests

Substantive checks for `CslibFrontier.Crypto.Computational.AdaptorSig.Scheme` and
`CslibFrontier.Crypto.Computational.AdaptorSig.Security`:

1. Concrete `d23` (order-11 subgroup of `ℤ₂₃*`) checks for `schnorrAdapt`, `schnorrExtractWit`
   (including non-canonical response words modulo `11`), `schnorrReverseAdapt`, and negative checks
   rejecting wrong witnesses and tampered commitments.
2. Concrete uniform strict oracle-PPT pre-signature and witness-extractability adversaries
   instantiating `DiscreteLog.preSigEufCma_schnorrAdaptor` and
   `DiscreteLog.witExt_schnorrAdaptor` over `schnorrGroups`.
3. Unconditional nonvacuity on fixed `d23`: a polynomial-time adversary queries
   `AdaptorOp.preSign` on `stmtStar`, exhaustively recovers `tStar < 11`, adapts the pre-signature,
   and wins `adaptorWitExtGame` with probability `1`.
4. `#guard_msgs` axiom checks confirming `[propext, Classical.choice, Quot.sound]` across all
   headline security, extraction, and unlinkability theorems.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdaptorSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.AdaptorSig Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### 1. Concrete word-level positive & negative checks on `d23` -/

private def sk23 : List Bool := (3 : ℕ).bits
private def pk23 : List Bool := schnorrGroups.schnorrCommitBits (d23, sk23)
private def r23 : List Bool := (4 : ℕ).bits
private def t23 : List Bool := (5 : ℕ).bits
private def R23 : List Bool := schnorrGroups.schnorrCommitBits (d23, r23)
private def T23 : List Bool := schnorrGroups.schnorrCommitBits (d23, t23)
private def c23 : List Bool := [true, false, true]
private def sHat23 : List Bool := schnorrGroups.schnorrRespondBits (d23, sk23, r23, c23)
private def ps23 : List Bool := encProd encBits encBits (R23, sHat23)
private def sig23 : List Bool := schnorrGroups.schnorrAdapt d23 ps23 t23

-- Positive: pre-verification, adaptation verification, witness extraction, and reverse-adaptation.
example :
    schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true], (R23, sHat23), c23) = true ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode sig23, c23) = true ∧
      schnorrGroups.schnorrExtractWit d23 ps23 sig23 = t23 ∧
      schnorrGroups.schnorrReverseAdapt d23 sig23 t23 = ps23 := by
  decide

-- Non-canonical response word `s + 11` in `sig23`: extraction still recovers exact witness `t23`.
private def sig23NonCanon : List Bool :=
  let tz := (Decoder.bits.pair Decoder.bits).decode sig23
  encProd encBits encBits (tz.1, (ofBits tz.2 + 11).bits)

example :
    (Decoder.bits.pair Decoder.bits).decode sig23NonCanon ≠
        (Decoder.bits.pair Decoder.bits).decode sig23 ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode sig23NonCanon, c23) = true ∧
      schnorrGroups.schnorrExtractWit d23 ps23 sig23NonCanon = t23 := by
  decide

-- Negative boundaries: wrong witness produces a valid signature for a different statement (`2 • g`,
-- not `T23 = 5 • g`), wrong response fails signature verification, and tampered commitment fails
-- both verification and the extraction precondition (`sigR ≠ R + T23`).
private def badWitSig23 : List Bool := schnorrGroups.schnorrAdapt d23 ps23 (2 : ℕ).bits
private def badRespSig23 : List Bool :=
  encProd encBits encBits (((Decoder.bits.pair Decoder.bits).decode sig23).1, (9 : ℕ).bits)
private def tamperedSig23 : List Bool :=
  encProd encBits encBits (schnorrGroups.schnorrCommitBits (d23, (1 : ℕ).bits),
    ((Decoder.bits.pair Decoder.bits).decode sig23).2)

example :
    ((Decoder.bits.pair Decoder.bits).decode badWitSig23).1 ≠
        schnorrGroups.add (d23, R23, T23) ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode badRespSig23, c23) = false ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode tamperedSig23, c23) = false ∧
      ((Decoder.bits.pair Decoder.bits).decode tamperedSig23).1 ≠
        schnorrGroups.add (d23, R23, T23) := by
  decide

/-! ### 2. Adaptive uniform strict oracle-PPT adversary instantiations -/

private def samplePreSigForger (_ : ℕ) (input : schnorrGroups.Desc × List Bool) :
    WordOracleComp Bool (List Bool × List Bool × List Bool × List Bool) := do
  let d := input.1
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  let wit := [true]
  let stmt := schnorrGroups.schnorrCommitBits (d, wit)
  return (digest, stmt, wit, sig)

private theorem samplePreSigForger_ppt :
    IsOraclePPTOn (encProd encUnary (encProd schnorrGroups.encDesc encBits))
      (encProd encBits (encProd encBits (encProd encBits encBits)))
      (fun p => samplePreSigForger p.1 p.2) := by
  unfold samplePreSigForger
  refine (IsOraclePPTOn.query_take false (.const []) (.const 1)).bind_with ?_
  refine (IsOraclePPTOn.query_take true (by fun_prop) (.const 3)).bind_with ?_
  apply ComputableInPolyTime.isOraclePPTOn
  have h1 : ComputableInPolyTime
      (fun _ : ((ℕ × schnorrGroups.Desc × List Bool) × List Bool) × List Bool =>
        ([true] : List Bool))
      (encProd (encProd (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits) encBits)
      encBits := .const _
  have hd : ComputableInPolyTime
      (fun p : ((ℕ × schnorrGroups.Desc × List Bool) × List Bool) × List Bool => p.1.1.2.1)
      (encProd (encProd (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits) encBits)
      schnorrGroups.encDesc := by
    fun_prop
  have hstmt := schnorrGroups.computableInPolyTime_schnorrCommitBits.comp (hd.prod h1)
  have hdig : ComputableInPolyTime
      (fun p : ((ℕ × schnorrGroups.Desc × List Bool) × List Bool) × List Bool => p.2)
      (encProd (encProd (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits) encBits)
      encBits := by
    fun_prop
  have hsig : ComputableInPolyTime
      (fun p : ((ℕ × schnorrGroups.Desc × List Bool) × List Bool) × List Bool => p.1.2)
      (encProd (encProd (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits) encBits)
      encBits := by
    fun_prop
  exact hdig.prod (hstmt.prod (h1.prod hsig))

example (description : ℕ → schnorrGroups.Desc)
    (hdesc : ComputableInPolyTime description encUnary schnorrGroups.encDesc)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.preSigEufCmaGame n (description n) n (samplePreSigForger n)) :=
  DiscreteLog.preSigEufCma_schnorrAdaptor schnorrGroups hDL hdesc (width := fun n => n)
    (by fun_prop) hwq negligible_one_div_two_pow samplePreSigForger_ppt

private def sampleWitExtForger (_ : ℕ) (input : schnorrGroups.Desc × List Bool × List Bool) :
    WordOracleComp AdaptorOp (List Bool × List Bool × List Bool) := do
  let stmt := input.2.2
  let msg := [true, false]
  let ps ← List.take 32 <$> ProbOracleComp.query (.preSign, encProd encBits encBits (stmt, msg))
  let h ← List.take 3 <$> ProbOracleComp.query (.hash, msg)
  return (msg, ps, h)

private theorem sampleWitExtForger_ppt :
    IsOraclePPTOn (encProd encUnary (encProd schnorrGroups.encDesc (encProd encBits encBits)))
      (encProd encBits (encProd encBits encBits))
      (fun p => sampleWitExtForger p.1 p.2) := by
  unfold sampleWitExtForger
  have hmsg0 : ComputableInPolyTime
      (fun _ : ℕ × schnorrGroups.Desc × List Bool × List Bool => ([true, false] : List Bool))
      (encProd encUnary (encProd schnorrGroups.encDesc (encProd encBits encBits)))
      encBits := .const _
  have hstmt : ComputableInPolyTime
      (fun p : ℕ × schnorrGroups.Desc × List Bool × List Bool => p.2.2.2)
      (encProd encUnary (encProd schnorrGroups.encDesc (encProd encBits encBits)))
      encBits := by
    fun_prop
  refine (IsOraclePPTOn.query_take AdaptorOp.preSign
    ((ComputableInPolyTime.of_eq (fun _ : List Bool × List Bool => rfl) :
      ComputableInPolyTime (encProd encBits encBits) (encProd encBits encBits) encBits).comp
      (hstmt.prod hmsg0))
    (.const 32)).bind_with ?_
  refine (IsOraclePPTOn.query_take AdaptorOp.hash (.const [true, false]) (.const 3)).bind_with ?_
  apply ComputableInPolyTime.isOraclePPTOn
  have hmsg : ComputableInPolyTime
      (fun _ : ((ℕ × schnorrGroups.Desc × List Bool × List Bool) × List Bool) × List Bool =>
        ([true, false] : List Bool))
      (encProd (encProd (encProd encUnary
        (encProd schnorrGroups.encDesc (encProd encBits encBits))) encBits) encBits)
      encBits := .const _
  have hps : ComputableInPolyTime
      (fun p : ((ℕ × schnorrGroups.Desc × List Bool × List Bool) × List Bool) × List Bool =>
        p.1.2)
      (encProd (encProd (encProd encUnary
        (encProd schnorrGroups.encDesc (encProd encBits encBits))) encBits) encBits)
      encBits := by
    fun_prop
  have hh : ComputableInPolyTime
      (fun p : ((ℕ × schnorrGroups.Desc × List Bool × List Bool) × List Bool) × List Bool =>
        p.2)
      (encProd (encProd (encProd encUnary
        (encProd schnorrGroups.encDesc (encProd encBits encBits))) encBits) encBits)
      encBits := by
    fun_prop
  exact hmsg.prod (hps.prod hh)

example (description : ℕ → schnorrGroups.Desc)
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.adaptorWitExtGame n (description n) n (sampleWitExtForger n)) :=
  DiscreteLog.witExt_schnorrAdaptor schnorrGroups hDL (width := fun n => n) (by fun_prop)
    sampleWitExtForger_ppt

/-! ### 3. Unconditional nonvacuity on fixed `d23` -/

private def findExp23 (stmt : List Bool) : ℕ → List Bool
  | 0 => (0 : ℕ).bits
  | k + 1 =>
    if schnorrGroups.schnorrCommitBits (d23, (k + 1).bits) == stmt then (k + 1).bits
    else findExp23 stmt k

private theorem findExp23_correct (t : ZMod (schnorrGroups.order d23)) :
    findExp23 (schnorrGroups.encode d23 (t • schnorrGroups.generator d23)) 10 = t.val.bits := by
  fin_cases t <;> decide

private theorem computableInPolyTime_findExp23 :
    ComputableInPolyTime (fun w : List Bool => findExp23 w 10) encBits encBits := by
  dsimp only [findExp23]
  fun_prop

private def d23PreSignBreaker (_ : ℕ) (input : schnorrGroups.Desc × List Bool × List Bool) :
    WordOracleComp AdaptorOp (List Bool × List Bool × List Bool) := do
  let stmt := input.2.2
  let msg := [true]
  let ps ← List.take 128 <$> ProbOracleComp.query (.preSign, encProd encBits encBits (stmt, msg))
  let wit := findExp23 stmt 10
  return (msg, ps, schnorrGroups.schnorrAdapt d23 ps wit)

private theorem d23PreSignBreaker_ppt :
    IsOraclePPTOn (encProd encUnary (encProd schnorrGroups.encDesc (encProd encBits encBits)))
      (encProd encBits (encProd encBits encBits))
      (fun p => d23PreSignBreaker p.1 p.2) := by
  unfold d23PreSignBreaker
  have hstmt0 : ComputableInPolyTime
      (fun p : ℕ × schnorrGroups.Desc × List Bool × List Bool => p.2.2.2)
      (encProd encUnary (encProd schnorrGroups.encDesc (encProd encBits encBits)))
      encBits := by
    fun_prop
  refine (IsOraclePPTOn.query_take AdaptorOp.preSign
    ((ComputableInPolyTime.of_eq (fun _ : List Bool × List Bool => rfl) :
      ComputableInPolyTime (encProd encBits encBits) (encProd encBits encBits) encBits).comp
      (hstmt0.prod (.const [true])))
    (.const 128)).bind_with ?_
  apply ComputableInPolyTime.isOraclePPTOn
  have hmsg : ComputableInPolyTime
      (fun _ : (ℕ × schnorrGroups.Desc × List Bool × List Bool) × List Bool => ([true] : List Bool))
      (encProd (encProd encUnary (encProd schnorrGroups.encDesc (encProd encBits encBits))) encBits)
      encBits := .const _
  have hstmt : ComputableInPolyTime
      (fun p : (ℕ × schnorrGroups.Desc × List Bool × List Bool) × List Bool => p.1.2.2.2)
      (encProd (encProd encUnary (encProd schnorrGroups.encDesc (encProd encBits encBits))) encBits)
      encBits := by
    fun_prop
  have hps : ComputableInPolyTime
      (fun p : (ℕ × schnorrGroups.Desc × List Bool × List Bool) × List Bool => p.2)
      (encProd (encProd encUnary (encProd schnorrGroups.encDesc (encProd encBits encBits))) encBits)
      encBits := by
    fun_prop
  have hwit := computableInPolyTime_findExp23.comp hstmt
  have hsig := schnorrGroups.computableInPolyTime_schnorrAdapt.comp
    ((ComputableInPolyTime.const d23).prod (hps.prod hwit))
  exact hmsg.prod (hps.prod hsig)

private theorem enc_d23_sig_length_le (R s : ℕ) (hR : R < 23) (hs : s < 11) :
    (encProd encBits encBits (R.bits, s.bits)).length ≤ 128 := by
  have h1 : R.bits.length ≤ 5 := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
  have h2 : s.bits.length ≤ 4 := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
  have hlen : (encProd encBits encBits (R.bits, s.bits)).length =
      2 * R.bits.length + s.bits.length + 1 := by
    simp [encProd_apply, encBits_apply, delimit]; ring
  omega

private theorem preSignBreaker_wins_d23 (n : ℕ) :
    Game.succProbability
      (schnorrGroups.adaptorWitExtGame n d23 4 (d23PreSignBreaker n)) = 1 := by
  suffices hsupp : ∀ b ∈ (schnorrGroups.adaptorWitExtGame n d23 4 (d23PreSignBreaker n)).support,
      b = true by
    have hf0 : (schnorrGroups.adaptorWitExtGame n d23 4 (d23PreSignBreaker n)) false = 0 :=
      not_not.mp ((PMF.mem_support_iff _ false).not.mp fun hf =>
        Bool.false_ne_true (hsupp false hf))
    have hsum := (schnorrGroups.adaptorWitExtGame n d23 4 (d23PreSignBreaker n)).tsum_coe
    simp only [tsum_fintype, Fintype.sum_bool, hf0, add_zero] at hsum
    rw [Game.succProbability, hsum, ENNReal.toNNReal_one]
  intro b hb
  simp only [adaptorWitExtGame, eval_schnorrSigKeyGen, d23PreSignBreaker,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨tStar, -, ⟨_, ⟨α, -, rfl⟩, ⟨⟨msg, ps, sig⟩, cache⟩, hforger, ⟨preOk, cache₁⟩,
    hpre, ⟨sigOk, cache₂⟩, hsig, rfl⟩⟩ := hb
  dsimp only at hpre hsig ⊢
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, adaptorWitExtHandler,
    Decoder.decode_enc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hforger
  obtain ⟨⟨ps0, c0⟩, hps0, hEq⟩ := hforger
  obtain ⟨⟨psRaw, cRaw⟩, hpsRaw, hTakeEq⟩ := hps0
  dsimp only [Prod.map_apply, id_eq] at hTakeEq
  rcases Prod.mk.inj hTakeEq with ⟨hTakePs, hTakeC⟩
  have htake : psRaw.take 128 = psRaw := by
    simp only [schnorrPreSign, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hpsRaw
    obtain ⟨r, -, ⟨⟨c, c'⟩, -, hpsEq⟩⟩ := hpsRaw
    rcases Prod.mk.inj hpsEq with ⟨hPsEq, _⟩
    rw [hPsEq, schnorrGroups.schnorrCommitBits_eq_encode]
    simp only [PrimeOrderGroupFamily.schnorrRespondBits]
    have : NeZero (SchnorrGroup.Desc.modulus d23) := ⟨by decide⟩
    exact List.take_of_length_le
      (enc_d23_sig_length_le _ _ (ZMod.val_lt _) (Nat.mod_lt _ (by decide)))
  have hPs0Eq : psRaw = ps0 := htake.symm.trans hTakePs
  rw [← hPs0Eq, ← hTakeC] at hEq
  dsimp only [Prod.map_apply, id_eq] at hEq
  rcases Prod.mk.inj hEq with ⟨hOut, hCache⟩
  rcases Prod.mk.inj hOut with ⟨hMsg, hOut'⟩
  rcases Prod.mk.inj hOut' with ⟨hPs, hSig⟩
  rw [hMsg, hPs, hCache] at hpre
  rw [hMsg, hSig, findExp23_correct] at hsig
  rw [hPs, hSig, findExp23_correct]
  have hpreMem : (preOk, cache₁) ∈ (ProbOracleComp.runWith (roWordReply 4)
      (do
        let ps' ← schnorrGroups.schnorrPreSign n d23 4 (schnorrGroups.encScalar d23 α)
          (schnorrGroups.encode d23 (tStar • schnorrGroups.generator d23)) [true]
        schnorrGroups.schnorrPreVerify d23 4
          (schnorrGroups.encode d23 (α • schnorrGroups.generator d23))
          (schnorrGroups.encode d23 (tStar • schnorrGroups.generator d23)) [true] ps')
        []).support := by
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff]
    exact ⟨(psRaw, cRaw), hpsRaw, hpre⟩
  have hpreTrue : preOk = true := schnorrGroups.preVerify_schnorrPreSign_roOracle n d23 4 α
    (schnorrGroups.encode d23 (tStar • schnorrGroups.generator d23)) [true] [] (preOk, cache₁)
    hpreMem
  rw [hpreTrue] at hpre
  have htEq : tStar.val.bits = schnorrGroups.encScalar d23 tStar := rfl
  rw [htEq] at hsig
  have hsigEq := schnorrGroups.schnorrROMVerify_schnorrAdapt_of_preVerify d23 4
    (α • schnorrGroups.generator d23) tStar [true] psRaw cRaw cache₁ hpre
  rw [hsigEq, PMF.mem_support_pure_iff] at hsig
  rcases Prod.mk.inj hsig with ⟨hSigOk, _⟩
  rw [hpreTrue, hSigOk, htEq, schnorrGroups.decode_schnorrAdapt,
    schnorrGroups.schnorrCommitBits_encScalar]
  simp only [Bool.true_and, decide_true]

/-- Unconditional nonvacuity: `DiscreteLog.witExt_schnorrAdaptor` cannot hold over fixed `d23`. -/
theorem not_witExt_const_d23 :
    ¬ Negligible fun n => Game.succProbability
      (schnorrGroups.adaptorWitExtGame n d23 4 (d23PreSignBreaker n)) := by
  simp only [preSignBreaker_wins_d23]
  exact not_negligible_const one_ne_zero

/-! ### 4. Axiom guards -/

/-- info: 'Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.preSigEufCma_schnorrAdaptor'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiscreteLog.preSigEufCma_schnorrAdaptor

/-- info: 'Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.witExt_schnorrAdaptor'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiscreteLog.witExt_schnorrAdaptor

/-- info: 'Cslib.Crypto.PrimeOrderGroupFamily.closeTo_schnorrAdapt_schnorrROMSign'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrimeOrderGroupFamily.closeTo_schnorrAdapt_schnorrROMSign

/-- info: 'Cslib.Crypto.PrimeOrderGroupFamily.ofBits_schnorrExtractWit_eq_of_verify'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrimeOrderGroupFamily.ofBits_schnorrExtractWit_eq_of_verify

/-- info: 'Cslib.Crypto.PrimeOrderGroupFamily.schnorrROMVerify_schnorrAdapt_of_preVerify'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrimeOrderGroupFamily.schnorrROMVerify_schnorrAdapt_of_preVerify

end CslibFrontierTests.Crypto.AdaptorSigSecurity
