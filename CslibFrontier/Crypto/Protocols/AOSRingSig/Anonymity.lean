/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.CDSAnonymity
import CslibFrontier.Crypto.Protocols.AOSRingSig.AOSAnonymityCore
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Word-Level ROM Games and Signer Anonymity of CDS-Style and AOS Ring Signatures

This module publicly re-exports the word-level ROM EUF-CMA (`RingEUFCMA`) and adaptive
full-key-exposure signer anonymity (`RingAnonymous`) games together with `cdsRingAnonymous` from
`CslibFrontier.Crypto.Protocols.AOSRingSig.CDSAnonymity`, and proves unconditional adaptive signer
anonymity for homogeneous Schnorr AOS ring signatures (`aosRingAnonymous`), using internal
table-simulator helpers imported privately from
`CslibFrontier.Crypto.Protocols.AOSRingSig.AOSAnonymityCore`.

## Scope

This module models **fixed-ring** ROM unforgeability (`RingEUFCMA`) and adaptive full-key-exposure
signer anonymity (`RingAnonymous`) over an honestly generated homogeneous Schnorr ring `ringKeyGen`:
no `Corrupt` oracle is exposed in `ringEufCmaGame`, and neither game models chosen subrings,
adversarially generated public keys, or heterogeneous RSA/discrete-log rings (in contrast to
Abe–Ohkubo–Suzuki, ASIACRYPT 2002, and Bender–Katz–Morselli 2006).

## Main definitions

Re-exported publicly from `CslibFrontier.Crypto.Protocols.AOSRingSig.CDSAnonymity`:

* `Cslib.Crypto.Protocols.AOSRingSig.ringEufCmaGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingEUFCMA`: word-level ROM existential unforgeability game
  and asymptotic security predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.ringAnonGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingAnonymous`: word-level full-key-exposure ROM signer
  anonymity game and asymptotic indistinguishability predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.embedDL`,
  `Cslib.Crypto.Protocols.AOSRingSig.cdsRingSignIdeal`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosRingSignIdeal`: discrete-logarithm ring embedding and
  ideal signing distributions.

## Main results

Re-exported publicly from `CslibFrontier.Crypto.Protocols.AOSRingSig.CDSAnonymity`:

* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingAnonymous`: CDS-style word-ROM signer anonymity.

Defined in this module:

* `Cslib.Crypto.Protocols.AOSRingSig.aosRingAnonymous`: homogeneous Schnorr AOS word-ROM signer
  anonymity.
-/

public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Turing.MultiTapeTM
open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.OracleComp
open Cslib.Probability
open Cslib.RandomOracle
open scoped NNReal

section AOSSimulator

variable (F : PrimeOrderGroupFamily)

private lemma aosSimTbl_bad_step_true {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (word : List Bool) (st0 : AOSTblState w) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (true, word)
        (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  rintro ⟨a1, st1, b1⟩
  cases b1 with
  | false => simp [OracleComp.FlagBad]
  | true =>
    simp only [OracleComp.FlagBad, Set.mem_ofPred_eq, ↓reduceIte, Set.indicator_of_mem,
      PMF.apply_eq_zero_iff, OracleComp.withBadFlag, aosSimTblKernel, PMF.mem_support_map_iff]
    rintro ⟨⟨_, _, _⟩, hx1, -, _, hfl⟩
    cases hlk : st0.val.1 word <;> simp_all

private lemma aosSimTbl_bad_step_false_valid {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (word : List Bool) (st0 : AOSTblState w)
    (hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
      ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (false, word)
        (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  set q := decoderRingAnonQuery.decode word
  have hmap : (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems)
      (false, word) (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} =
      ((OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems)
        (false, word) (st0, false)).map fun x => x.2.2) true := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    exact tsum_congr fun x => by by_cases hx : x.2.2 = true <;> simp [OracleComp.FlagBad, hx]
  rw [hmap]
  simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  simp only [PMF.map_comp, Function.comp_def, PMF.map_bind]
  exact aosSimTbl_bad_bind_true_le F ringW ringElems q.msg st0

private lemma aosSimTbl_bad_step_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (req : Bool × List Bool) (st : AOSTblState w × Bool) (hst : ¬OracleComp.FlagBad st) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) req st).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤
      ((if req.1 then 0 else m) * st.1.val.2.card + (if req.1 then 0 else m).choose 2 : ℕ) *
        (F.order d : ENNReal)⁻¹ := by
  rcases st with ⟨st0, b0⟩
  have hb0 : b0 = false := by cases b0 <;> simp_all [OracleComp.FlagBad]
  subst hb0
  rcases req with ⟨op, word⟩
  cases op with
  | true => rw [aosSimTbl_bad_step_true]; exact bot_le
  | false =>
    dsimp only
    by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
        ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
        ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true
    · exact aosSimTbl_bad_step_false_valid F ringW ringElems word st0 hcond
    · have hz : (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (false, word)
          (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro x
        simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        by_cases hx : OracleComp.FlagBad x.2
        · have hne : x ≠ ([], st0, false) := fun heq => by
            rw [heq] at hx; exact absurd hx (by simp [OracleComp.FlagBad])
          simp [hne]
        · simp [hx]
      rw [hz]; exact bot_le

private lemma aosAnon_real_to_ideal {n : ℕ} {d : F.Desc} {w m B : ℕ}
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))) ≤
      (B : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk =>
    Game.advantage_bind_le_of_support _ _ _ fun b _ => ?_
  obtain ⟨hlen, _, _⟩ := mem_support_ringIdealKeyGen F hk
  have hstep : ∀ q s, CloseTo
      (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b q s)
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b q s)
      (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := fun q s => by
    rcases q with ⟨op, word⟩
    cases op with
    | true => exact (CloseTo.refl _).mono (bot_le : (0 : ENNReal) ≤ _)
    | false =>
      simp only [ringAnonStep, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
          ((decoderRingAnonQuery.decode word).i0 < keys.1.length) &&
          ((decoderRingAnonQuery.decode word).i1 < keys.1.length)) = true
      · simp only [hq, ↓reduceIte]
        simpa [hlen] using closeTo_wordCacheRunWith_aosRingSign F n d w keys.1 _ _ _ s
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact (CloseTo.refl _).mono bot_le
  have hc := ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (o₁ := ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
    (o₂ := ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
    hstep (hb keys) []
  exact Game.advantage_bind_le_of_closeTo (by simpa [ENNReal.coe_mul] using hc) _

private lemma aosAnon_sim_eq_uniform {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool Bool) :
    ((PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
        prog (toAOSTbl w [])).bind fun (g, _) => PMF.pure (decide (g = b))) =
      PMF.uniformOfFintype Bool := by
  let ν : PMF Bool := (ProbOracleComp.runWith
    (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
    prog (toAOSTbl w [])).map Prod.fst
  have hinner : ((PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
        prog (toAOSTbl w [])).bind fun (g, _) => PMF.pure (decide (g = b))) =
      (PMF.uniformOfFintype Bool).bind fun b => ν.map fun g => (g == b) := by
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    simp [ν, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, Bool.beq_eq_decide_eq]
  rw [hinner]
  exact Game.uniform_bool_bind_map_beq_const ν

private lemma aosSimTbl_bad_run_le {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    (ProbOracleComp.runWith
      (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems))
      prog (toAOSTbl w [], false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ENNReal) * (F.order d : ENNReal)⁻¹ := by
  have hgrow : ∀ req (st : AOSTblState w × Bool), ¬OracleComp.FlagBad st →
      ∀ x ∈ (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) req st).support,
        ¬OracleComp.FlagBad x.2 → x.2.1.val.2.card ≤
          st.1.val.2.card + (if req.1 then 0 else m) + (if req.1 then 1 else 0) := by
    rintro ⟨op, word⟩ ⟨st0, b0⟩ hst ⟨a, st', b'⟩ hx hgood
    have hb0 : b0 = false := by cases b0 <;> simp_all [OracleComp.FlagBad]
    subst hb0
    cases op with
    | true =>
      simp only [OracleComp.withBadFlag, aosSimTblKernel, ↓reduceIte, Bool.false_or,
        PMF.mem_support_map_iff] at hx
      rcases hx with ⟨⟨_, st1, _⟩, hx1, hx2⟩
      simp only [Prod.map_apply, id_eq] at hx2
      rcases Prod.mk.inj hx2 with ⟨rfl, hx3⟩; rcases Prod.mk.inj hx3 with ⟨rfl, rfl⟩
      cases hlk : st0.val.1 word <;> simp only [hlk, PMF.mem_support_pure_iff,
        PMF.mem_support_map_iff, Prod.mk.injEq] at hx1
      · rcases hx1 with ⟨ans, -, rfl, rfl, _⟩
        simpa only [↓reduceIte, add_zero] using aosTblInsert_card_le st0 word ans
      · rcases hx1 with ⟨-, rfl, -⟩; simp only [↓reduceIte, add_zero]; omega
    | false =>
      simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨⟨_, st1, _⟩, hx1, hx2⟩
      simp only [Prod.map_apply, id_eq] at hx2
      rcases Prod.mk.inj hx2 with ⟨rfl, hx3⟩; rcases Prod.mk.inj hx3 with ⟨rfl, rfl⟩
      by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
          ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
          ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true
      · simp only [hcond, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx1
        rcases hx1 with ⟨ss, _, hs, _, _, rfl, _⟩
        let pts := aosSimPt F d ringW ringElems (decoderRingAnonQuery.decode word).msg hs ss
        have hfold : ∀ (l : List (Fin m)) (s : AOSTblState w),
            (l.foldl (fun acc i => aosTblInsert acc (pts i) (hs i)) s).val.2.card ≤
              s.val.2.card + l.length := fun l s => by
          induction l generalizing s with
          | nil => simp
          | cons i is ih =>
            exact (ih _).trans (by
              simpa [Nat.add_assoc, Nat.add_comm 1] using
                Nat.add_le_add_right (aosTblInsert_card_le s (pts i) (hs i)) is.length)
        simpa [pts, Bool.false_eq_true, ↓reduceIte, add_zero] using
          (hfold (List.finRange m) st0).trans (by simp)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx1
        rcases hx1 with ⟨-, rfl, -⟩; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
  simpa [toAOSTbl] using ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems))
    (bad := fun x : AOSTblState w × Bool => OracleComp.FlagBad x)
    (fun req => if req.1 then 0 else m) (fun req => if req.1 then 1 else 0)
    (fun s => s.1.val.2.card) (F.order d : ENNReal)⁻¹
    (aosSimTbl_bad_step_le F ringW ringElems) hgrow
    (hb.mul_of_le (c := m) (fun q => by
      cases q with | inl _ => simp | inr r => by_cases h : r.1 <;> simp [h]))
    (by simpa only [Nat.mul_one] using hb.mul_of_le (c := 1) (fun q => by
      cases q with | inl _ => simp | inr r => by_cases h : r.1 <;> simp [h]))
    (s := (toAOSTbl w [], false)) (by simp [OracleComp.FlagBad])

private lemma aosAnon_ideal_to_sim_key_bit {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (b : Bool) (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    Game.advantage
      ((ProbOracleComp.runWith
        (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
          (List.ofFn fun i => F.encode d (ringElems i))
          (List.ofFn fun i => F.encScalar d (sks i)) b) prog []).bind
          fun (g, _) => PMF.pure (decide (g = b)))
      ((ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i)) ringElems req st).map
            (Prod.map id Prod.fst)) prog (toAOSTbl w [])).bind
          fun (g, _) => PMF.pure (decide (g = b))) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  have hL : (ProbOracleComp.runWith
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b) prog []).bind
        (fun (g, _) => PMF.pure (decide (g = b))) =
      (ProbOracleComp.runWith
        (OracleComp.withBadFlag (aosIdealTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i))
          (List.ofFn fun i => F.encScalar d (sks i)) b))
        prog (toAOSTbl w [], false)).bind fun (g, _) => PMF.pure (decide (g = b)) := by
    have hm := ProbOracleComp.runWith_map_state
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b)
      (fun req st => (aosIdealTblKernel F d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b req st).map (Prod.map id Prod.fst))
      (toAOSTbl w) (aosIdealTblKernel_map_fst F n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b) prog []
    rw [← ProbOracleComp.runWith_withBadFlag_map_fst
      (aosIdealTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b)
      _ (fun _ _ => rfl) prog (toAOSTbl w []) false] at hm
    simp only [← PMF.bind_pure_comp, Function.comp_def] at hm
    have hm1 := congrArg (fun p => p.bind fun (g, _) => PMF.pure (decide (g = b))) hm
    simpa [PMF.bind_bind] using hm1
  have hR : (ProbOracleComp.runWith
      (fun req st => (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
        ringElems req st).map (Prod.map id Prod.fst)) prog (toAOSTbl w [])).bind
        (fun (g, _) => PMF.pure (decide (g = b))) =
      (ProbOracleComp.runWith
        (OracleComp.withBadFlag (aosSimTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i)) ringElems))
        prog (toAOSTbl w [], false)).bind fun (g, _) => PMF.pure (decide (g = b)) := by
    rw [← ProbOracleComp.runWith_withBadFlag_map_fst
      (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i)) ringElems)
      _ (fun _ _ => rfl) prog (toAOSTbl w []) false, PMF.bind_map]
    simp [Function.comp_def]
  rw [hL, hR]
  have hIU := ProbOracleComp.identicalUntilBad_withBadFlag
    (aosIdealTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
      (List.ofFn fun i => F.encScalar d (sks i)) b)
    (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i)) ringElems)
    (fun req st aOut stOut =>
      aosIdealTblKernel_eq_sim_good F ringElems sks hkeys b req st aOut stOut)
  have hc := Game.closeTo_iff_coe_advantage_le.mp
    (hIU.closeTo_bind prog (toAOSTbl w [], false) (fun (g, _) => PMF.pure (decide (g = b))))
  rw [hIU.bad_eq] at hc
  refine ENNReal.coe_le_coe.mp (hc.trans ((aosSimTbl_bad_run_le F
    (List.ofFn fun i => F.encode d (ringElems i)) ringElems prog hb).trans_eq ?_))
  simp [one_div]

private lemma aosAnon_ideal_to_sim_key {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (ringW skWords : List (List Bool))
    (hrW : ringW = List.ofFn fun i => F.encode d (ringElems i))
    (hskW : skWords = List.ofFn fun i => F.encScalar d (sks i))
    (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    Game.advantage
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords b)
          prog []).bind fun (g, _) => PMF.pure (decide (g = b)))
      (PMF.uniformOfFintype Bool) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  subst hrW; subst hskW
  have hU := aosAnon_sim_eq_uniform F (w := w)
    (List.ofFn fun i => F.encode d (ringElems i)) ringElems prog
  conv => lhs; rhs; rw [← hU]
  exact Game.advantage_bind_le_of_support _ _ _ fun b _ =>
    aosAnon_ideal_to_sim_key_bit F ringElems sks hkeys b prog hb

private lemma aosAnon_ideal_to_sim {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      (PMF.uniformOfFintype Bool) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  conv => lhs; rhs; rw [← PMF.bind_const (ringIdealKeyGen F d m) (PMF.uniformOfFintype Bool)]
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk => ?_
  obtain ⟨hlen, hlen2, hmem⟩ := mem_support_ringIdealKeyGen F hk
  let sks : Fin m → ZMod (F.order d) := fun i => Classical.choose (hmem i)
  have hrW : keys.1 = List.ofFn fun i => F.encode d (sks i • F.generator d) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    have hsp : keys.1[i]? = some (F.encode d (sks ⟨i, hlen ▸ hi⟩ • F.generator d)) :=
      (Classical.choose_spec (hmem ⟨i, hlen ▸ hi⟩)).1
    exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi] using hsp)
  have hskW : keys.2 = List.ofFn fun i => F.encScalar d (sks i) := by
    refine List.ext_getElem (by simp [hlen2]) fun i hi _ => ?_
    have hsp : keys.2[i]? = some (F.encScalar d (sks ⟨i, hlen2 ▸ hi⟩)) :=
      (Classical.choose_spec (hmem ⟨i, hlen2 ▸ hi⟩)).2
    exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi] using hsp)
  exact aosAnon_ideal_to_sim_key F (fun i => sks i • F.generator d) sks (fun _ => rfl)
    keys.1 keys.2 hrW hskW (dist keys) (hb keys)

private lemma aosAnonGame_bound_of_bounded {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      (do
        let keys ← ProbComp.eval (ringKeyGen F n d m)
        let b ← PMF.uniformOfFintype Bool
        let (guess, _) ← ProbOracleComp.runWith
          (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b) (dist keys) []
        return decide (guess = b))
      (PMF.uniformOfFintype Bool) ≤
      (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (B : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  have h1 := advantage_ringAnonStep_ringKeyGen_ideal F (n := n) (d := d) (w := w) (m := m)
    (aosRingSign F) dist
  have h2 := aosAnon_real_to_ideal F (n := n) (d := d) (w := w) (m := m) dist hb
  have h3 := aosAnon_ideal_to_sim F (n := n) (d := d) (w := w) (m := m) dist hb
  have htri : Game.advantage
      ((ProbComp.eval (ringKeyGen F n d m)).bind fun keys =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (ProbOracleComp.runWith (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
            (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      (PMF.uniformOfFintype Bool) ≤
      (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        ((B : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
          ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0)) := by
    game_trans using [h1, h2, h3]
  simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, add_assoc] using htri

private lemma aosAnon_replay_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {dist : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hclk : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤
        savedCoinBudget c e keyC keyD n)
    (hreplay : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encBool <$> dist n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind
            fun coins => ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s)
    (n : ℕ) (d : F.Desc) (w m : ℕ) [NeZero m] (hwq : 2 ^ w ≤ F.order d)
    (hlen : ∀ keys ∈ (ProbComp.eval (ringKeyGen F n d m)).support,
      (encProd F.encDesc (encProd (encList encBits) (encList encBits))
        (d, keys.1, keys.2)).length ≤ keyC * (n + 1) ^ keyD) :
    let budget := savedCoinBudget c e keyC keyD
    Game.advantage (do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith
        (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
        (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2))) []
      return decide (g = b)) (PMF.uniformOfFintype Bool) ≤
      ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (budget n : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((budget n * m * budget n + (budget n * m).choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w : ℝ≥0)) :=
  ringAnon_replay_bound F machine c e keyC keyD (aosRingSign F) hclk hreplay n d w m hlen _
    fun rdist hrb => (aosAnonGame_bound_of_bounded F rdist hrb).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ≥0) < 2 ^ w) (by exact_mod_cast hwq))
        bot_le))

/-- **Unconditional adaptive fixed-ring word-ROM signer anonymity of homogeneous Schnorr AOS ring
signatures**: even when given all secret keys `(d, ringW, skWords)` of the honestly sampled ring
and adaptive challenge signing oracle `(i0, i1, msg)`, no uniform oracle-PPT distinguisher can gain
non-negligible advantage over `1/2`, bridging `AOSRingSig.aosSignDist_eq` through the adaptive lazy
random oracle via `UntilBad.Flag`. -/
theorem aosRingAnonymous {setup : ℕ → ProbComp F.Desc}
    (hsetup : ∃ c₀ e₀, ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀)
    {w ringSize : ℕ → ℕ}
    (hwq : ∀ n d, d ∈ (ProbComp.eval (setup n)).support → 2 ^ w n ≤ F.order d)
    (hchallenge : Negligible fun n => (1 / 2 ^ w n : ℝ≥0))
    (hringPos : ∀ n, 0 < ringSize n) (hringPoly : PolynomiallyBounded ringSize) :
    RingAnonymous F (aosRingSign F) setup w ringSize := by
  intro dist hdist
  obtain ⟨keyC, keyD, hkeyLen⟩ := exists_poly_length_ringKeyGen F hsetup hringPoly
  obtain ⟨k, Control, hfinite, machine, c, e, -, hclk, hreplay⟩ :=
    hdist.exists_savedCoins_of_length_le keyC keyD
  let budget := savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.advantage (ringAnonGame F (aosRingSign F) setup w ringSize dist n)
      (PMF.uniformOfFintype Bool) : ℝ) ≤
      (ringSize n : ℝ) * (1 / 2 ^ n : ℝ) +
        (budget n : ℝ) * (((ringSize n + 1 : ℕ) : ℝ) * (1 / 2 ^ n : ℝ)) +
        ((budget n * ringSize n * budget n + (budget n * ringSize n).choose 2 : ℕ) : ℝ) *
          (1 / 2 ^ w n : ℝ) := fun n => by
    have : NeZero (ringSize n) := ⟨(hringPos n).ne'⟩
    have hadv := Game.advantage_bind_le_of_support (ProbComp.eval (setup n)) _ _ fun d hd =>
      aosAnon_replay_bound F machine c e keyC keyD hclk hreplay n d (w n)
        (ringSize n) (hwq n d hd) fun keys hk => (hkeyLen n d keys hd hk).2
    have hadv' : Game.advantage (ringAnonGame F (aosRingSign F) setup w ringSize dist n)
        (PMF.uniformOfFintype Bool) ≤
        ((ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
          (budget n : ℝ≥0) * (((ringSize n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
          ((budget n * ringSize n * budget n + (budget n * ringSize n).choose 2 : ℕ) : ℝ≥0) *
            (1 / 2 ^ w n : ℝ≥0)) := by
      simpa only [ringAnonGame, PMF.bind_const, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure] using hadv
    exact (NNReal.coe_le_coe.mpr hadv').trans_eq (by push_cast; rfl)
  negligible using hbound

end AOSSimulator

end Cslib.Crypto.Protocols.AOSRingSig
