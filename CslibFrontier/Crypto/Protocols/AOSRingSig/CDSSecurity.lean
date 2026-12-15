/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.CDSExtract
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Word-ROM EUF-CMA Security of CDS-Style Ring Signatures

This module proves fixed-ring word-ROM `RingEUFCMA` unforgeability for `cdsRingSign` /
`cdsRingVerify` under `PrimeOrderGroupFamily.DiscreteLog`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.cdsForkingAdversary`: strict-PPT CDS forking reduction.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.isPPTOn_cdsForkingAdversary`: efficiency witness for
  `cdsForkingAdversary`.
* `Cslib.Crypto.Protocols.AOSRingSig.DiscreteLog.cdsRingEufCma`: CDS-style ring signature
  fixed-ring word-ROM EUF-CMA security.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Turing.MultiTapeTM
open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.OracleComp
open Cslib.Probability
open Cslib.RandomOracle
open scoped NNReal

section CDSForking

open PrimeOrderGroupFamily Turing.MultiTapeTM Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

section CDSReduction

variable (F : PrimeOrderGroupFamily)

private lemma cdsEufReal_to_ideal_step (n : ℕ) {d : F.Desc} (w : ℕ)
    (ringW skWords : List (List Bool))
    (hring : ∀ pk ∈ ringW, ∃ x : F.Carrier d, pk = F.encode d x)
    (q : Bool × List Bool) (state : List (List Bool × BitString w) × List (List Bool)) :
    CloseTo (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords q state)
      (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords q state)
      (((2 * ringW.length + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  dsimp only [ringEufCmaStep]
  split_ifs with h1 h2
  · exact (CloseTo.refl _).mono bot_le
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact (closeTo_wordCacheRunWith_cdsRingSign F n d w ringW hring
      (decoderRingSignQuery.decode q.2).signer
      (skWords.getD (decoderRingSignQuery.decode q.2).signer [])
      (decoderRingSignQuery.decode q.2).msg state.1).map _
  · exact (CloseTo.refl _).mono bot_le

private def cdsEufActive (ringLen : ℕ) (req : List Bool) : Bool :=
  let q := decoderRingSignQuery.decode req
  (encRingSignQuery q == req) && (q.signer < ringLen)

private noncomputable def cdsEufPoint (d : F.Desc) (ringW : List (List Bool))
    (req : List Bool)
    (c : ZMod (F.order d) × (Fin ringW.length → ZMod (F.order d)) ×
      (Fin ringW.length → ZMod (F.order d))) : List Bool :=
  let q := decoderRingSignQuery.decode req
  let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW q.signer c.1.val
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
  encRingHashInput ⟨ringW, q.msg, encList encBits commits⟩

private noncomputable def cdsEufFinish (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool))
    (req : List Bool)
    (c : ZMod (F.order d) × (Fin ringW.length → ZMod (F.order d)) ×
      (Fin ringW.length → ZMod (F.order d)))
    (h : BitString w) (log : List (List Bool)) : List Bool × List (List Bool) :=
  let q := decoderRingSignQuery.decode req
  let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW q.signer c.1.val
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
  (cdsFinishSig (F.order d) q.signer (ofBits (skWords.getD q.signer [])) c.1.val commits
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val) (List.ofFn h),
    q.msg :: log)

private lemma cdsEufPoint_inj (d : F.Desc) (ringW : List (List Bool)) (req : List Bool)
    (hact : cdsEufActive ringW.length req = true)
    (cs ss : Fin ringW.length → ZMod (F.order d)) (r₁ r₂ : ZMod (F.order d))
    (h : cdsEufPoint F d ringW req (r₁, cs, ss) =
      cdsEufPoint F d ringW req (r₂, cs, ss)) : r₁ = r₂ := by
  dsimp only [cdsEufPoint] at h
  have h1 := congrArg (·.point) (encRingHashInput.injective h)
  have h2 := (encList encBits).injective h1
  have hidx : (decoderRingSignQuery.decode req).signer < ringW.length := by
    simp only [cdsEufActive, Bool.and_eq_true, decide_eq_true_eq] at hact
    exact hact.2
  have hget := congrArg (·[(decoderRingSignQuery.decode req).signer]?) h2
  simp only [cdsCommitList, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hidx, Option.map_some, zero_add, beq_self_eq_true, ↓reduceIte,
    Option.some.injEq, F.smul_encode, ZMod.natCast_zmod_val] at hget
  exact F.smul_generator_injective d (F.encode_injective d hget)

private lemma cdsEufStep_eq_lazy_active (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (req : List Bool)
    (hact : cdsEufActive ringW.length req = true)
    (state : List (List Bool × BitString w) × List (List Bool)) :
    ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords (false, req) state =
      OracleComp.interpret
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
          (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
          (cdsEufFinish F d w ringW skWords))
        (ROMSignature.wordQuery (ofFnEmb w) false req) state := by
  have hact' := hact
  simp only [cdsEufActive, Bool.and_eq_true, decide_eq_true_eq] at hact'
  have hlt : (decoderRingSignQuery.decode req).signer < ringW.length := hact'.2
  have hcond : (ringW.length == 0 || !decide (
      (decoderRingSignQuery.decode req).signer < ringW.length)) = false := by
    simp [Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), hlt]
  dsimp only [ringEufCmaStep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left_iff.mpr fun h => absurd (by simpa [cdsEufActive] using hact) h]
  simp only [wordCacheRunWith, cdsRingSignIdeal, hcond, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbComp.eval_uniform,
    ProbComp.eval_replicate_iid]
  simp_rw [PMF.map_bind]
  rw [PMF.iid_eq_pi, Probability.PMF.pi_uniformOfFintype]
  simp only [PMF.map_comp, Function.comp_def, PMF.bind_map, List.map_ofFn]
  simp only [ROMSignature.wordQuery, RandomOracle.lazyProgramHandler, hact, dite_true,
    OracleComp.interpret_query, cdsAnonSamplePre, cdsEufPoint, cdsEufFinish]
  rw [← Probability.PMF.uniformOfFintype_prod, ← Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun cs =>
    congrArg (PMF.bind _) (funext fun ss => ?_)))
  simp only [memoize]
  split <;> simp [List.take_of_length_le]

private lemma cdsEufStep_eq_lazy {α : Type} (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (prog : FunctionOracleComp Bool α)
    (state : List (List Bool × BitString w) × List (List Bool)) :
    ProbOracleComp.runWith
        (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords) prog state =
      ProbOracleComp.runWith
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
          (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
          (cdsEufFinish F d w ringW skWords))
        (ROMSignature.routeWordProgram (ofFnEmb w) prog) state := by
  have hstep : ∀ (q : Bool × List Bool) (s : List (List Bool × BitString w) × List (List Bool)),
      ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords q s =
        OracleComp.interpret
          (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
            (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
            (cdsEufFinish F d w ringW skWords))
          (ROMSignature.wordQuery (ofFnEmb w) q.1 q.2) s := by
    rintro ⟨op, req⟩ s
    cases op with
    | true =>
      dsimp only [ringEufCmaStep, ROMSignature.wordQuery]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), OracleComp.interpret_map,
        OracleComp.interpret_query]
      change PMF.map _ _ = StateT.run (⇑(ofFnEmb w) <$> _) s
      rw [StateT.run_map]
      simp only [RandomOracle.lazyProgramHandler, ofFnEmb, Function.Embedding.coeFn_mk,
        StateT.run, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
    | false =>
      by_cases hact : cdsEufActive ringW.length req = true
      · exact cdsEufStep_eq_lazy_active F n d w ringW skWords req hact s
      · have hact' : ((encRingSignQuery (decoderRingSignQuery.decode req) == req) &&
            decide ((decoderRingSignQuery.decode req).signer < ringW.length)) = false :=
          Bool.eq_false_iff.mpr (by simpa only [cdsEufActive] using hact)
        simp only [ringEufCmaStep, hact', Bool.false_eq_true, ↓reduceIte, ROMSignature.wordQuery,
          RandomOracle.lazyProgramHandler, hact, dite_false, OracleComp.interpret_query]
        simp
  rw [ROMSignature.run_interpret_routeWordProgram, ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_eq_run_interpret]
  exact congrArg (fun h => (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h) prog).run state)
    (funext fun q => funext fun s => hstep q s)

private lemma cdsSim_cPi_val {q w m : ℕ} [NeZero q] (hqPos : 0 < q) (π : Fin m)
    (h : BitString w) (cs : Fin m → ZMod q) :
    let cSum : ZMod q := ∑ i : Fin m, if i = π then 0 else cs i
    let cPi : ZMod q := (ofBits (List.ofFn h) : ZMod q) - cSum
    (ofBits (List.ofFn h) + q - cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) % q) % q =
      cPi.val := by
  intro cSum cPi
  have hz : ((cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) : ℕ) : ZMod q) = cSum := by
    rw [cdsOtherSum_ofFn_cast q π cs, ← Finset.sum_subtype (Finset.univ.filter (· ≠ π))
      (fun _ => by simp) cs, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : i = π <;> simp [hi]
  have hcast : cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) % q = cSum.val := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val hz
  have hle : cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) % q ≤
      ofBits (List.ofFn h) + q := (Nat.mod_lt _ hqPos).le.trans (Nat.le_add_left _ _)
  have hc : (((ofBits (List.ofFn h) + q -
      cdsOtherSum q π.val (List.ofFn fun i => (cs i).val) % q : ℕ) : ZMod q)) = cPi := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, hcast,
      ZMod.natCast_zmod_val]
  simpa [ZMod.val_natCast] using congrArg ZMod.val hc

private lemma cdsSimCommits_shift_eq {d : F.Desc} {w m : ℕ}
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i : Fin m, ring i = sks i • F.generator d)
    (π : Fin m) (h : BitString w) (cs ss : Fin m → ZMod (F.order d)) (r : ZMod (F.order d)) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let cSum : ZMod (F.order d) := ∑ i : Fin m, if i = π then 0 else cs i
    let cPi : ZMod (F.order d) := (ofBits (List.ofFn h) : ZMod (F.order d)) - cSum
    let ss' := Function.update ss π (r + cPi * sks π)
    let raw : RingSimRaw := ⟨[List.ofFn h], List.ofFn fun i => (cs i).val,
      List.ofFn fun i => (ss' i).val⟩
    cdsSimCommits F d ringW w π.val raw =
      cdsCommitList F d (F.encode d (F.generator d)) ringW π.val r.val
        (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val) := by
  intro ringW cSum cPi ss' raw
  have hpiVal := cdsSim_cPi_val (F.prime_order d).pos π h cs
  have hringW : ringW = List.ofFn fun i => F.encode d (sks i • F.generator d) := by
    simp only [ringW, hkeys]
  rw [hringW]
  refine List.ext_getElem (by simp [cdsSimCommits, cdsCommitList]) fun k hk _ => ?_
  have hkm : k < m := by simpa [cdsSimCommits] using hk
  let kf : Fin m := ⟨k, hkm⟩
  have hget : ∀ (f : Fin m → ℕ), (List.ofFn f).getD k 0 = f kf := fun f => by
    simp [hkm, kf]
  simp only [cdsSimCommits, cdsCommitList, raw, List.getElem_map, List.getElem_zipIdx,
    List.getElem_ofFn, zero_add, hget]
  simp only [takeBitsNat_eq, List.getD, List.getElem?_cons_zero, Option.getD_some,
    List.take_of_length_le (by simp : (List.ofFn h).length ≤ w)]
  have hsub : ∀ a : ZMod (F.order d),
      (((F.order d - a.val % F.order d) % F.order d : ℕ) : ZMod (F.order d)) = -a := fun a => by
    rw [Nat.mod_eq_of_lt a.val_lt, ZMod.natCast_mod, Nat.cast_sub a.val_lt.le,
      ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  by_cases hkpi : k = π.val
  · have hEq : kf = π := Fin.ext hkpi
    simp only [hEq, hkpi, beq_self_eq_true, ↓reduceIte, ss', Function.update_self,
      F.smul_encode, F.add_encode]
    rw [hpiVal, show (⟨π.val, by rw [← hkpi]; exact hkm⟩ : Fin m) = π from Fin.ext rfl,
      smul_smul, ← add_smul]
    congr 2
    rw [Nat.mod_eq_of_lt (r + cPi * sks π).val_lt, ZMod.natCast_zmod_val, hsub cPi,
      ZMod.natCast_zmod_val]
    ring
  · have hne : kf ≠ π := fun heq => hkpi (congrArg Fin.val heq)
    have hfinK : (⟨k, by simpa [cdsSimCommits] using hk⟩ : Fin m) = kf := rfl
    simp only [hfinK, beq_false_of_ne hkpi, Bool.false_eq_true, ↓reduceIte, ss',
      Function.update_of_ne hne, F.smul_encode, F.add_encode]
    refine congrArg (F.encode d) (congrArg₂ (· + ·) ?_ ?_)
    · exact congrArg (· • F.generator d) (by simp [Nat.mod_eq_of_lt (ss kf).val_lt])
    · exact congrArg (· • (sks kf • F.generator d)) (by simp [hsub])

private lemma cdsSimBuild_shift_eq {d : F.Desc} {w m : ℕ}
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i : Fin m, ring i = sks i • F.generator d)
    (π : Fin m) (msg : List Bool) (h : BitString w) (cs ss : Fin m → ZMod (F.order d))
    (r : ZMod (F.order d)) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let cSum : ZMod (F.order d) := ∑ i : Fin m, if i = π then 0 else cs i
    let cPi : ZMod (F.order d) := (ofBits (List.ofFn h) : ZMod (F.order d)) - cSum
    let ss' := Function.update ss π (r + cPi * sks π)
    let raw : RingSimRaw := ⟨[List.ofFn h], List.ofFn fun i => (cs i).val,
      List.ofFn fun i => (ss' i).val⟩
    (cdsSimBuild F d ringW w π.val msg raw).2 =
      cdsFinishSig (F.order d) π.val (sks π).val r.val
        (cdsCommitList F d (F.encode d (F.generator d)) ringW π.val r.val
          (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val))
        (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val) (List.ofFn h) := by
  intro ringW cSum cPi ss' raw
  have hcom := cdsSimCommits_shift_eq F ring sks hkeys π h cs ss r
  have hpiVal := cdsSim_cPi_val (F.prime_order d).pos π h cs
  dsimp only [cdsSimBuild, cdsFinishSig]
  rw [hcom]
  congr 1; congr 1
  · simp only [cdsSimChals, raw, ringW, takeBitsNat_eq, List.getD, List.getElem?_cons_zero,
      Option.getD_some, List.take_of_length_le (by simp : (List.ofFn h).length ≤ w)]
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkm : k < m := by simpa using hk
    let kf : Fin m := ⟨k, hkm⟩
    have hget : ((List.ofFn fun i => (cs i).val)[k]?.getD 0) = (cs kf).val := by
      simp [hkm, kf]
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn]
    rw [hget]
  · simp only [cdsSimResps, raw, ringW]
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkm : k < m := by simpa using hk
    let kf : Fin m := ⟨k, hkm⟩
    have hget : (List.ofFn fun i => (ss' i).val).getD k 0 = (ss' kf).val := by
      simp [List.getD, hkm, kf]
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn, hget, ss']
    by_cases hkpi : k = π.val
    · have hEq : kf = π := Fin.ext hkpi
      have hsub : (r.val + cPi.val * (sks π).val) % F.order d = (r + cPi * sks π).val := by
        rw [← ZMod.val_natCast (F.order d) (r.val + cPi.val * (sks π).val)]
        congr 1; simp
      simp only [hEq, hkpi, beq_self_eq_true, ↓reduceIte, Function.update_self,
        Nat.mod_eq_of_lt (r + cPi * sks π).val_lt]
      rw [hpiVal, hsub]
    · have hne : kf ≠ π := fun h => hkpi (congrArg Fin.val h)
      simp only [beq_false_of_ne hkpi, Bool.false_eq_true, ↓reduceIte,
        Function.update_of_ne hne, Nat.mod_eq_of_lt (ss _).val_lt]
      rfl

private noncomputable def cdsSimStepIdeal (d : F.Desc) (w : ℕ) (ringW : List (List Bool)) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × BitString w) × List (List Bool)) PMF
        (OracleSpec.sum (fun _ => List Bool) (fun _ => BitString w) q)
  | Sum.inr pt, state =>
    (memoize (fun _ => PMF.uniformOfFintype (BitString w)) pt state.1).map
      fun (ans, cache') => (ans, (cache', state.2))
  | Sum.inl req, state =>
    if cdsEufActive ringW.length req then
      (PMF.uniformOfFintype (BitString w)).bind fun h =>
        (PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).bind fun cs =>
          (PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).map fun ss =>
            let q := decoderRingSignQuery.decode req
            let raw : RingSimRaw := ⟨[List.ofFn h], List.ofFn fun i => (cs i).val,
              List.ofFn fun i => (ss i).val⟩
            let commits := cdsSimCommits F d ringW w q.signer raw
            let sigW := (cdsSimBuild F d ringW w q.signer q.msg raw).2
            (sigW, ((encRingHashInput ⟨ringW, q.msg, encList encBits commits⟩, h) :: state.1,
              q.msg :: state.2))
    else
      PMF.pure ([], state)

private lemma cdsEufOverwrite_eq_simIdeal {d : F.Desc} {w m : ℕ}
    (ring : Fin m → F.Carrier d) (skWords : List (List Bool))
    (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i : Fin m, ring i = sks i • F.generator d)
    (hsk : ∀ i : Fin m, skWords.getD i.val [] = F.encScalar d (sks i)) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    ∀ (prog : ProbOracleComp (OracleSpec.sum (fun _ => List Bool) fun _ => BitString w)
        (List Bool × List Bool))
      (state : List (List Bool × BitString w) × List (List Bool)),
      ProbOracleComp.runWith
          (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
            (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
            (cdsEufFinish F d w ringW skWords)) prog state =
        ProbOracleComp.runWith (cdsSimStepIdeal F d w ringW) prog state := by
  intro ringW prog state
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  refine congrArg (fun h => (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h) prog).run state)
    (funext fun q => funext fun st => ?_)
  rcases q with req | pt
  · by_cases hact : cdsEufActive ringW.length req = true
    · have hact' := hact
      simp only [cdsEufActive, Bool.and_eq_true, decide_eq_true_eq] at hact'
      let m' := ringW.length
      have : NeZero m' := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hact'.2)⟩
      have hiLt : ∀ i : Fin m', i.val < m := fun i => by simpa [m', ringW] using i.isLt
      let ring' : Fin m' → F.Carrier d := fun i => ring ⟨i.val, hiLt i⟩
      let sks' : Fin m' → ZMod (F.order d) := fun i => sks ⟨i.val, hiLt i⟩
      have hring' : ringW = List.ofFn fun i => F.encode d (ring' i) := by
        refine List.ext_getElem (by simp [m']) fun i hi _ => ?_
        simp [ringW, ring']
      have hkeys' : ∀ i : Fin m', ring' i = sks' i • F.generator d := fun i => hkeys _
      let π : Fin m' := ⟨(decoderRingSignQuery.decode req).signer, hact'.2⟩
      have hskPi : ofBits (skWords.getD π.val []) = (sks' π).val := by
        have hsk0 := hsk ⟨π.val, hiLt π⟩
        dsimp only at hsk0
        exact (congrArg ofBits hsk0).trans (by
          simp [sks', PrimeOrderGroupFamily.encScalar, encNat_apply, ofBits_bits])
      simp only [RandomOracle.overwriteProgramHandler, cdsSimStepIdeal, hact, dite_true, ↓reduceIte,
        cdsAnonSamplePre, cdsEufPoint, cdsEufFinish, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure]
      conv_lhs => rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun h => ?_)
      rw [← Probability.PMF.uniformOfFintype_prod]
      simp only [PMF.bind_bind, PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun cs => ?_)
      let cSum : ZMod (F.order d) := ∑ i : Fin m', if i = π then 0 else cs i
      let cPi : ZMod (F.order d) := (ofBits (List.ofFn h) : ZMod (F.order d)) - cSum
      conv_rhs =>
        rw [← Probability.PMF.uniformOfFintype_update π, PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def]
        rw [← Probability.PMF.uniformOfFintype_map_equiv
          ⟨(· + cPi * sks' π), (· - cPi * sks' π),
            fun x => by simp, fun x => by simp⟩,
          PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun r =>
        congrArg (fun f => PMF.map f _) (funext fun ss => ?_))
      have hcom := cdsSimCommits_shift_eq F ring' sks' hkeys' π h cs ss r
      have hsig := cdsSimBuild_shift_eq F ring' sks' hkeys' π
        (decoderRingSignQuery.decode req).msg h cs ss r
      rw [← hring'] at hcom hsig
      rw [hskPi]
      simp only [Equiv.coe_fn_mk]
      rw [show (decoderRingSignQuery.decode req).signer = π.val from rfl, hcom, hsig]
    · have hactF : cdsEufActive ringW.length req = false := Bool.eq_false_iff.mpr hact
      simp [RandomOracle.overwriteProgramHandler, cdsSimStepIdeal, hactF]
  · rfl

private lemma cdsSimCommits_mod (d : F.Desc) (ringW : List (List Bool)) (w signer : ℕ)
    (hs : List (List Bool)) (cs ss : List ℕ) :
    cdsSimCommits F d ringW w signer ⟨hs, cs.map (· % F.order d), ss.map (· % F.order d)⟩ =
      cdsSimCommits F d ringW w signer ⟨hs, cs, ss⟩ := by
  simp only [cdsSimCommits, cdsOtherSum_map_mod]
  refine List.map_congr_left fun (pk, i) _ => ?_
  have hget : ∀ (l : List ℕ),
      (l.map (· % F.order d)).getD i 0 % F.order d = l.getD i 0 % F.order d := fun l => by
    cases h : l[i]? <;> simp [List.getD, h, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  simp only [hget]

private lemma cdsSimBuild_mod (d : F.Desc) (ringW : List (List Bool)) (w signer : ℕ)
    (msg : List Bool) (hs : List (List Bool)) (cs ss : List ℕ) :
    cdsSimBuild F d ringW w signer msg ⟨hs, cs.map (· % F.order d), ss.map (· % F.order d)⟩ =
      cdsSimBuild F d ringW w signer msg ⟨hs, cs, ss⟩ := by
  have hcom := cdsSimCommits_mod F d ringW w signer hs cs ss
  have hget : ∀ (l : List ℕ) (i : ℕ),
      (l.map (· % F.order d)).getD i 0 % F.order d = l.getD i 0 % F.order d := by
    intro l i; cases h : l[i]? <;> simp [List.getD, h, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  dsimp only [cdsSimBuild]
  rw [hcom]
  congr 1; congr 1; congr 1
  · simp only [cdsSimChals, cdsOtherSum_map_mod]
    exact List.map_congr_left fun x _ => by rw [hget]
  · simp only [cdsSimResps]
    exact List.map_congr_left fun x _ => by rw [hget]

private lemma uniform_fin_eval_head {α : Type} [Fintype α] [Nonempty α] (m : ℕ) (hm : 0 < m) :
    ((PMF.uniformOfFintype (Fin m → α)).map fun hs : Fin m → α => hs ⟨0, hm⟩) =
      PMF.uniformOfFintype α := by
  classical
  ext a
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  have hsum : ∑ hs : Fin m → α, (if a = hs ⟨0, hm⟩ then (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹
      else 0) =
      ∑ hs ∈ Finset.univ.filter (fun hs : Fin m → α => a = hs ⟨0, hm⟩),
        (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹ := by
    rw [Finset.sum_filter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun hs : Fin m → α => a = hs ⟨0, hm⟩)).card *
      Fintype.card α = Fintype.card (Fin m → α) := by
    have hbij : Finset.univ.filter (fun hs : Fin m → α => a = hs ⟨0, hm⟩) ≃
        ({i : Fin m // i ≠ ⟨0, hm⟩} → α) :=
      { toFun := fun ⟨hs, _⟩ i => hs i.val
        invFun := fun g => ⟨fun i => if h : i = ⟨0, hm⟩ then a else g ⟨i, h⟩,
          by simp⟩
        left_inv := fun ⟨hs, hhs⟩ => Subtype.ext (funext fun i => by
          by_cases hi : i = ⟨0, hm⟩
          · subst hi; simpa using (Finset.mem_filter.mp hhs).2
          · simp [hi])
        right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
    have hcardEq : (Finset.univ.filter (fun hs : Fin m → α => a = hs ⟨0, hm⟩)).card =
        Fintype.card ({i : Fin m // i ≠ ⟨0, hm⟩} → α) := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr hbij
    rw [hcardEq, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    calc Fintype.card α ^ (m - 1) * Fintype.card α
        = Fintype.card α ^ (m - 1 + 1) := (pow_succ _ _).symm
      _ = Fintype.card α ^ m := by rw [hm1]
  have hpos : (Fintype.card α : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_left_inj hpos htop]
  calc (↑(Finset.univ.filter fun hs : Fin m → α => a = hs ⟨0, hm⟩).card *
          (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹) * ↑(Fintype.card α)
      = ↑((Finset.univ.filter fun hs : Fin m → α => a = hs ⟨0, hm⟩).card * Fintype.card α) *
          (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹ := by
        simp only [Nat.cast_mul]; ring
    _ = ↑(Fintype.card (Fin m → α)) * (↑(Fintype.card (Fin m → α)) : ENNReal)⁻¹ := by
        rw [hcard]
    _ = 1 :=
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
    _ = (↑(Fintype.card α) : ENNReal)⁻¹ * ↑(Fintype.card α) :=
        (ENNReal.inv_mul_cancel hpos htop).symm

private lemma cdsSimStepIdeal_closeTo_sampleExp_active_lhs (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (req : List Bool) (hact : cdsEufActive ringW.length req = true)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    ((OracleComp.interpret (cdsSimStepIdeal F d w ringW)
        (ROMSignature.wordQuery (ofFnEmb w) false req) st).map
      fun (a, c, l) => (a, (c.map fun p => (p.1, List.ofFn p.2), l))) =
    (PMF.uniformOfFintype (BitString w)).bind (fun h =>
      ((PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).map
          (fun f => List.ofFn fun i => (f i).val)).bind fun cs =>
        ((PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).map
            (fun f => List.ofFn fun i => (f i).val)).bind fun ss =>
          let raw : RingSimRaw := ⟨[List.ofFn h], cs, ss⟩
          let sq := decoderRingSignQuery.decode req
          let res := cdsSimBuild F d ringW w sq.signer sq.msg raw
          PMF.pure (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2),
            sq.msg :: st.2))) := by
  simp only [ROMSignature.wordQuery, OracleComp.interpret_query, cdsSimStepIdeal, hact, ↓reduceIte,
    PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun h => congrArg (PMF.bind _) (funext fun cs => ?_))
  dsimp only [PMF.map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ss => congrArg PMF.pure ?_)
  simp only [cdsSimBuild, takeBitsNat_eq, List.getD, List.getElem?_cons_zero, Option.getD_some,
    List.take_of_length_le (by simp : (List.ofFn (_ : BitString w)).length ≤ w),
    List.singleton_append]
  rfl

private lemma cdsSimStepIdeal_closeTo_sampleExp_active_rhs (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (hm : 0 < ringW.length) (req : List Bool)
    (hact' : ((encRingSignQuery (decoderRingSignQuery.decode req) == req) &&
      decide ((decoderRingSignQuery.decode req).signer < ringW.length)) = true)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    ringForkStepSampleExp F false d n w ringW (false, req)
      (st.1.map fun p => (p.1, List.ofFn p.2), st.2) =
    (PMF.uniformOfFintype (BitString w)).bind (fun h =>
      ((ProbComp.eval (OracleComp.replicate ringW.length (F.sampleExp n d))).map
          (List.map (· % F.order d))).bind fun cs =>
        ((ProbComp.eval (OracleComp.replicate ringW.length (F.sampleExp n d))).map
            (List.map (· % F.order d))).bind fun ss =>
          let raw : RingSimRaw := ⟨[List.ofFn h], cs, ss⟩
          let sq := decoderRingSignQuery.decode req
          let res := cdsSimBuild F d ringW w sq.signer sq.msg raw
          PMF.pure (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2),
            sq.msg :: st.2))) := by
  simp only [ringForkStepSampleExp, Bool.false_eq_true, ↓reduceIte, hact', sampleRingSimRaw,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_sampleList, Function.comp_def,
    PMF.map_bind, PMF.bind_map, PMF.pure_map]
  conv_rhs => rw [← uniform_fin_eval_head ringW.length hm, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun hs => congrArg (PMF.bind _) (funext fun cs =>
    congrArg (PMF.bind _) (funext fun ss => congrArg PMF.pure ?_)))
  have hget0 : (List.map List.ofFn (List.ofFn hs)).getD 0 [] =
      ([List.ofFn (hs ⟨0, hm⟩)] : List (List Bool)).getD 0 [] := by
    simp [List.getD, hm]
  have hhs :
      cdsSimBuild F d ringW w (decoderRingSignQuery.decode req).signer
          (decoderRingSignQuery.decode req).msg ⟨List.map List.ofFn (List.ofFn hs), cs, ss⟩ =
        cdsSimBuild F d ringW w (decoderRingSignQuery.decode req).signer
          (decoderRingSignQuery.decode req).msg ⟨[List.ofFn (hs ⟨0, hm⟩)], cs, ss⟩ := by
    simp only [cdsSimBuild, cdsSimCommits, cdsSimChals, cdsSimResps, hget0]
  rw [hhs]
  exact congrArg (fun x => (x.2, (x.1 ++ st.1.map fun p => (p.1, List.ofFn p.2),
    (decoderRingSignQuery.decode req).msg :: st.2)))
    (cdsSimBuild_mod F d ringW w (decoderRingSignQuery.decode req).signer
      (decoderRingSignQuery.decode req).msg [List.ofFn (hs ⟨0, hm⟩)] cs ss).symm

private lemma cdsSimStepIdeal_closeTo_sampleExp_active (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (hm : 0 < ringW.length) (req : List Bool)
    (hact : cdsEufActive ringW.length req = true)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    CloseTo
      ((OracleComp.interpret (cdsSimStepIdeal F d w ringW)
          (ROMSignature.wordQuery (ofFnEmb w) false req) st).map
        fun (a, c, l) => (a, (c.map fun p => (p.1, List.ofFn p.2), l)))
      (ringForkStepSampleExp F false d n w ringW (false, req)
        (st.1.map fun p => (p.1, List.ofFn p.2), st.2))
      (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  have hact' : ((encRingSignQuery (decoderRingSignQuery.decode req) == req) &&
      decide ((decoderRingSignQuery.decode req).signer < ringW.length)) = true := hact
  have hcloseZMod :
      CloseTo
        ((PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))).map
          (fun f => List.ofFn fun i => (f i).val))
        ((ProbComp.eval (OracleComp.replicate ringW.length (F.sampleExp n d))).map
          (List.map (· % F.order d)))
        ((ringW.length : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
    have hc := (closeTo_replicate_sampleExp_mod_uniform F n d ringW.length).symm
    rw [ProbComp.eval_replicate_iid, ProbComp.eval_uniform, PMF.iid_eq_pi,
      Probability.PMF.pi_uniformOfFintype, PMF.map_comp, Function.comp_def] at hc
    simpa only [List.map_ofFn, Function.comp_def] using hc
  have hclose := (CloseTo.refl (PMF.uniformOfFintype (BitString w))).bind fun h _ =>
    hcloseZMod.bind fun cs _ => hcloseZMod.bind fun ss _ =>
      let raw : RingSimRaw := ⟨[List.ofFn h], cs, ss⟩
      let sq := decoderRingSignQuery.decode req
      let res := cdsSimBuild F d ringW w sq.signer sq.msg raw
      CloseTo.refl (PMF.pure
        (res.2, (res.1 ++ st.1.map fun p => (p.1, List.ofFn p.2), sq.msg :: st.2)))
  have hle : (((0 : ℝ≥0) + (↑ringW.length * (1 / 2 ^ n : ℝ≥0) +
      (↑ringW.length * (1 / 2 ^ n : ℝ≥0) + 0))) : ℝ≥0) ≤
      (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
    simp only [zero_add, add_zero, Nat.cast_mul, Nat.cast_ofNat]; ring_nf; rfl
  rw [cdsSimStepIdeal_closeTo_sampleExp_active_lhs F d w ringW req hact st,
    cdsSimStepIdeal_closeTo_sampleExp_active_rhs F n d w ringW hm req hact' st]
  exact hclose.mono (ENNReal.coe_le_coe.mpr hle)

private lemma cdsSimStepIdeal_closeTo_sampleExp (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (hm : 0 < ringW.length) (q : Bool × List Bool)
    (st : List (List Bool × BitString w) × List (List Bool)) :
    CloseTo
      ((OracleComp.interpret (cdsSimStepIdeal F d w ringW)
          (ROMSignature.wordQuery (ofFnEmb w) q.1 q.2) st).map
        fun (a, c, l) => (a, (c.map fun p => (p.1, List.ofFn p.2), l)))
      (ringForkStepSampleExp F false d n w ringW q
        (st.1.map fun p => (p.1, List.ofFn p.2), st.2))
      (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  rcases q with ⟨op, req⟩
  cases op with
  | true =>
    simp only [ROMSignature.wordQuery, OracleComp.interpret_map, OracleComp.interpret_query,
      ringForkStepSampleExp, ↓reduceIte, list_lookup_map_snd]
    have hst := StateT.run_map (ofFnEmb w) (cdsSimStepIdeal F d w ringW (Sum.inr req)) st
    dsimp only [StateT.run] at hst
    rw [hst]
    simp only [cdsSimStepIdeal, memoize, ofFnEmb, Function.Embedding.coeFn_mk,
      PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
    cases st.1.lookup req with
    | some ans =>
      simp only [Option.map_some, PMF.monad_pure_eq_pure, PMF.pure_map]
      exact (CloseTo.refl _).mono bot_le
    | none =>
      simp only [Option.map_none, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      exact (CloseTo.refl _).mono bot_le
  | false =>
    by_cases hact : cdsEufActive ringW.length req = true
    · exact cdsSimStepIdeal_closeTo_sampleExp_active F n d w ringW hm req hact st
    · have hactF : cdsEufActive ringW.length req = false := Bool.eq_false_iff.mpr hact
      have hact' : ((encRingSignQuery (decoderRingSignQuery.decode req) == req) &&
          decide ((decoderRingSignQuery.decode req).signer < ringW.length)) = false := hactF
      simp only [ROMSignature.wordQuery, OracleComp.interpret_query, cdsSimStepIdeal,
        ringForkStepSampleExp, hact, Bool.false_eq_true, ↓reduceIte, hact', PMF.pure_map]
      exact (CloseTo.refl _).mono bot_le

private lemma cdsEuf_lazy_closeTo_overwrite {d : F.Desc} (w : ℕ)
    (ringW skWords : List (List Bool)) {Q : ℕ}
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    CloseTo
      (ProbOracleComp.runWith
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
          (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
          (cdsEufFinish F d w ringW skWords))
        (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], []))
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsEufActive ringW.length) (fun _ _ log => PMF.pure ([], log))
          (cdsAnonSamplePre F d ringW.length) (cdsEufPoint F d ringW)
          (cdsEufFinish F d w ringW skWords))
        (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], []))
      (((Q * Q + Q.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0)) := by
  obtain ⟨hqS, hqH⟩ := isCostBounded_routeWord (ofFnEmb w) hQ
  have hclose := RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two
    (PMF.uniformOfFintype (BitString w)) (cdsEufActive ringW.length)
    (fun _ _ log => PMF.pure ([], log)) (cdsAnonSamplePre F d ringW.length)
    (cdsEufPoint F d ringW) (cdsEufFinish F d w ringW skWords)
    (δ := (1 / F.order d : ℝ≥0))
    (fun req hact y => by
      have h := pmf_map_inj_on_fst_le
        (PMF.uniformOfFintype ((Fin ringW.length → ZMod (F.order d)) ×
          (Fin ringW.length → ZMod (F.order d))))
        (fun r p => cdsEufPoint F d ringW req (r, p.1, p.2))
        (fun p r₁ r₂ heq => cdsEufPoint_inj F d ringW req hact p.1 p.2 r₁ r₂ heq) y
      have hprod : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype ((Fin ringW.length → ZMod (F.order d)) ×
            (Fin ringW.length → ZMod (F.order d)))).map fun p =>
            cdsEufPoint F d ringW req (r, p.1, p.2)) =
          (cdsAnonSamplePre F d ringW.length req).map (cdsEufPoint F d ringW req) := by
        rw [cdsAnonSamplePre]
        conv_rhs =>
          rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
          simp only [PMF.map_comp, Function.comp_def]
      rw [hprod] at h
      simpa [ZMod.card, one_div] using h)
    hqS hqH [] []
  simpa only [List.length_nil, mul_zero, zero_add, ENNReal.coe_mul, ENNReal.coe_natCast] using
    hclose

private noncomputable def cdsVerifyFinishTable (d : F.Desc) (ringW : List (List Bool))
    (width : ℕ) (st : List (List Bool × List Bool) × List (List Bool))
    (msg sigWord : List Bool) : PMF Bool :=
  let pre := cdsVerifyPrecheck F d ringW sigWord
  if !pre.1 || st.2.contains msg then PMF.pure false
  else
    let point := encRingHashInput ⟨ringW, msg, encList encBits pre.2.1⟩
    match st.1.lookup point with
    | some hWord =>
      PMF.pure ((hWord.length == width) &&
        decide (sumMod (F.order d) pre.2.2 == ofBits hWord % F.order d))
    | none =>
      (PMF.uniformOfFintype (BitString width)).map fun h =>
        decide (sumMod (F.order d) pre.2.2 == ofBits (List.ofFn h) % F.order d)

private lemma cdsVerify_wordCacheRunWith_eq_finishTable (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (cache : List (List Bool × BitString w))
    (signed : List (List Bool)) (msg sigWord : List Bool) :
    ((wordCacheRunWith w (cdsRingVerify F d w ringW msg sigWord) cache).bind fun (ok, _) =>
      PMF.pure (ok && !signed.contains msg)) =
      cdsVerifyFinishTable F d ringW w
        (cache.map fun p => (p.1, List.ofFn p.2), signed) msg sigWord := by
  dsimp only [wordCacheRunWith, cdsRingVerify, cdsVerifyFinishTable]
  by_cases hpre : (cdsVerifyPrecheck F d ringW sigWord).1 = true
  · have hnot : (!(cdsVerifyPrecheck F d ringW sigWord).1) = false := by simp [hpre]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.false_or, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      PMF.bind_bind, PMF.bind_map, list_lookup_map_snd, memoize]
    by_cases hmem : signed.contains msg = true
    · simp only [hmem, ↓reduceIte, Bool.not_true, Bool.and_false, PMF.bind_const]
    · have hmemF : signed.contains msg = false := Bool.eq_false_iff.mpr hmem
      simp only [hmemF, Bool.not_false, Bool.and_true]
      cases cache.lookup
          (encRingHashInput ⟨ringW, msg,
            encList encBits (cdsVerifyPrecheck F d ringW sigWord).2.1⟩) with
      | some ans =>
        simp [PMF.pure_bind, List.take_of_length_le (by simp : (List.ofFn ans).length ≤ w)]
      | none =>
        simp only [Option.map_none, Prod.map_apply, id_eq, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def,
          List.take_of_length_le (by simp : (List.ofFn (_ : BitString w)).length ≤ w)]
        rfl
  · have hpreF : (cdsVerifyPrecheck F d ringW sigWord).1 = false :=
      Bool.eq_false_iff.mpr hpre
    simp [hpreF, ProbOracleComp.runWith_pure]

/-- Discrete-log reduction adversary for the CDS-style ring signature EUF-CMA game, wrapping
`ringForkAdversary` with the CDS fork-index selector and secret-key extractor. -/
noncomputable def cdsForkingAdversary {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  ringForkAdversary F machine c e keyC keyD w ringSize false
    (fun (d, ringW, width, _aux, out) => cdsForkIdx F d ringW width out)
    (fun (d, ringW, width, _aux, out1, out2) => cdsForkExtract F d ringW width out1 out2)
    n input

private lemma computableInPolyTime_cdsDropIdx :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) => (p.1, p.2.1, p.2.2.1, p.2.2.2.2))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encBits encBits) encRingForkState)))))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encBits encBits) encRingForkState)))) :=
  (ComputableInPolyTime.fst _ _).prod
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
      (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))))

private lemma computableInPolyTime_cdsDropExt :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) ×
          ((List Bool × List Bool) × RingForkState) =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd (encProd encBits encBits) encRingForkState)
            (encProd (encProd encBits encBits) encRingForkState))))))
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd (encProd encBits encBits) encRingForkState)
          (encProd (encProd encBits encBits) encRingForkState))))) :=
  (ComputableInPolyTime.fst _ _).prod
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
      (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))))

private lemma computableInPolyTime_cdsForkIdxAux :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) =>
        cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd encBits encBits) encRingForkState)))))
      (encOption encUnary) :=
  ((computableInPolyTime_cdsForkIdx F).comp (computableInPolyTime_cdsDropIdx F)).of_enc_eq
    fun _ => rfl

private lemma computableInPolyTime_cdsForkExtractAux :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
          ((List Bool × List Bool) × RingForkState) ×
          ((List Bool × List Bool) × RingForkState) =>
        cdsForkExtract F p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd (encProd (encProd encBits encBits) encRingForkState)
            (encProd (encProd encBits encBits) encRingForkState))))))
      encBits :=
  ((computableInPolyTime_cdsForkExtract F).comp (computableInPolyTime_cdsDropExt F)).of_enc_eq
    fun _ => rfl

/-- Strict-PPT complexity certificate for `cdsForkingAdversary`. -/
theorem isPPTOn_cdsForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {w ringSize : ℕ → ℕ} (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun p => cdsForkingAdversary F machine c e keyC keyD w ringSize p.1 p.2) := by
  unfold cdsForkingAdversary
  exact isPPTOn_ringForkAdversary F machine c e keyC keyD hwComp hringComp false
    (computableInPolyTime_cdsForkIdxAux F) (computableInPolyTime_cdsForkExtractAux F)

private lemma cdsEufStep_real_closeTo_ideal {n : ℕ} {d : F.Desc} {w m Q : ℕ}
    (ringW skWords : List (List Bool)) (hring : ∀ pk ∈ ringW, ∃ x : F.Carrier d, pk = F.encode d x)
    (hlen : ringW.length = m)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    CloseTo
      (ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords) prog ([], []))
      (ProbOracleComp.runWith (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords)
        prog ([], []))
      ((Q : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  subst hlen
  exact closeTo_runWith_of_probQueryBounded _ _
    (fun q s => cdsEufReal_to_ideal_step F n w ringW skWords hring q s) hQ ([], [])


private lemma cdsEuf_ideal_replay_closeTo {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let castSt : List (List Bool × BitString w) × List (List Bool) →
        List (List Bool × List Bool) × List (List Bool) :=
      fun st => (st.1.map fun p => (p.1, List.ofFn p.2), st.2)
    CloseTo
      ((ProbOracleComp.runWith (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords)
          prog ([], [])).map fun (a, s) => (a, castSt s))
      (ProbOracleComp.runWith
          (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], []))
      (((Q * Q + Q.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) +
        (Q : ℝ≥0) * (((2 * m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  intro ringW skWords castSt
  rw [cdsEufStep_eq_lazy F n d w ringW skWords prog ([], [])]
  have h1 := (cdsEuf_lazy_closeTo_overwrite F (d := d) w ringW skWords prog hQ).map
    (fun (a, s) => (a, castSt s))
  have hsk : ∀ i : Fin m, skWords.getD i.val [] = F.encScalar d (sks i) := fun i => by
    simp [skWords, List.getD_eq_getElem?_getD]
  have h2 := cdsEufOverwrite_eq_simIdeal F ring skWords sks hkeys hsk
    (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], [])
  have hlen : ringW.length = m := by simp [ringW]
  have hm : 0 < ringW.length := by rw [hlen]; exact Nat.pos_of_ne_zero (NeZero.ne m)
  let simStep : Bool × List Bool → List (List Bool × BitString w) × List (List Bool) →
      PMF (List Bool × List (List Bool × BitString w) × List (List Bool)) :=
    fun q st => OracleComp.interpret (cdsSimStepIdeal F d w ringW)
      (ROMSignature.wordQuery (ofFnEmb w) q.1 q.2) st
  have hstep : ∀ q st, CloseTo ((simStep q st).map fun (r, s') => (r, castSt s'))
      (ringForkStepSampleExp F false d n w ringW q (castSt st))
      (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := fun q st => by
    have hs := cdsSimStepIdeal_closeTo_sampleExp F n d w ringW hm q st
    rw [← ENNReal.coe_mul] at hs
    exact hs
  have h3 := closeTo_runWith_map_state simStep
    (fun q s => ringForkStepSampleExp F false d n w ringW q s)
    castSt (((2 * ringW.length : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) hstep prog hQ ([], [])
  have hroute : ProbOracleComp.runWith (cdsSimStepIdeal F d w ringW)
      (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], []) =
      ProbOracleComp.runWith simStep prog ([], []) :=
    ROMSignature.run_interpret_routeWordProgram (ofFnEmb w) prog (cdsSimStepIdeal F d w ringW)
      ([], [])
  have h3' : CloseTo
      ((ProbOracleComp.runWith (cdsSimStepIdeal F d w ringW)
          (ROMSignature.routeWordProgram (ofFnEmb w) prog) ([], [])).map
        fun (a, s) => (a, castSt s))
      (ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
        prog ([], []))
      ((Q : ℝ≥0) * (((2 * m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
    rw [hroute]
    simpa [hlen, castSt, ENNReal.coe_mul] using h3
  exact h1.trans (h2 ▸ h3')

private lemma cdsEuf_real_replay_le {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    CloseTo
      ((ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords)
          prog ([], [])).bind fun ((msg, sig), st) =>
        (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).map
          fun (ok, _) => decide (ok = true ∧ msg ∉ st.2))
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        cdsVerifyFinishTable F d ringW w st msg sig)
      ((Q : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        (((Q * Q + Q.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) +
          (Q : ℝ≥0) * (((2 * m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)))) := by
  intro ringW skWords
  have hhring : ∀ pk ∈ ringW, ∃ x : F.Carrier d, pk = F.encode d x := fun pk hpk => by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hpk
    simp only [ringW, List.getElem_ofFn] at heq
    exact ⟨ring ⟨i, by simpa [ringW] using hi⟩, heq.symm⟩
  have hlen : ringW.length = m := by simp [ringW]
  have hreal := CloseTo.bind_left
    (cdsEufStep_real_closeTo_ideal F (n := n) ringW skWords hhring hlen prog hQ)
    (fun ((msg, sig), st) =>
      (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).map
        fun (ok, _) => decide (ok = true ∧ msg ∉ st.2))
  let castSt : List (List Bool × BitString w) × List (List Bool) →
      List (List Bool × List Bool) × List (List Bool) :=
    fun st => (st.1.map fun p => (p.1, List.ofFn p.2), st.2)
  have hcast :
      ((ProbOracleComp.runWith (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords)
          prog ([], [])).bind fun ((msg, sig), st) =>
        (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).map
          fun (ok, _) => decide (ok = true ∧ msg ∉ st.2)) =
      (((ProbOracleComp.runWith (ringEufCmaStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords)
          prog ([], [])).map fun (a, s) => (a, castSt s)).bind fun ((msg, sig), st) =>
        cdsVerifyFinishTable F d ringW w st msg sig) := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ((msg, sig), st) => ?_)
    exact cdsVerify_wordCacheRunWith_eq_finishTable F d w ringW st.1 st.2 msg sig
  have hideal := CloseTo.bind_left
    (cdsEuf_ideal_replay_closeTo F (n := n) (w := w) ring sks hkeys prog hQ)
    (fun ((msg, sig), st) => cdsVerifyFinishTable F d ringW w st msg sig)
  rw [← hcast] at hideal
  exact hreal.trans hideal

private noncomputable def cdsEufErr (Q m n w0 : ℕ) : ℝ≥0 :=
  (Q : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
    ((Q * Q + Q.choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w0 : ℝ≥0) +
    (Q : ℝ≥0) * (((2 * m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
    (2 ^ w0 : ℝ≥0)⁻¹

private lemma negligible_cdsEufErr {w Q m : ℕ → ℕ} (hw : ∀ n, n ≤ w n)
    (hQ : PolynomiallyBounded Q) (hm : PolynomiallyBounded m) :
    Negligible (fun n => cdsEufErr (Q n) (m n) n (w n)) := by
  have hpow : Negligible (fun n => (1 / 2 ^ n : ℝ≥0)) := by
    simpa [one_div, inv_pow] using negligible_geometric (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  have hpowW : Negligible (fun n => (1 / 2 ^ w n : ℝ≥0)) :=
    negligible_of_le hpow fun n => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by omega) (hw n))
  have hch : PolynomiallyBounded (fun n => (Q n).choose 2) :=
    (hQ.mul hQ).mono (Filter.Eventually.of_forall fun n => by
      simpa [Nat.choose_two_right] using
        (Nat.div_le_self (Q n * (Q n - 1)) 2).trans (Nat.mul_le_mul_left (Q n) (Nat.sub_le _ _)))
  have h1 : Negligible (fun n =>
      (Q n : ℝ≥0) * (((2 * m n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
    simpa only [Nat.cast_mul, mul_assoc] using
      negligible_poly_mul
        (hQ.mul (((PolynomiallyBounded.const 2).mul hm).add (PolynomiallyBounded.const 1))) hpow
  have h2 : Negligible (fun n => ((Q n * Q n + (Q n).choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w n : ℝ≥0)) :=
    negligible_poly_mul ((hQ.mul hQ).add hch) hpowW
  have h3 : Negligible (fun n => (Q n : ℝ≥0) * (((2 * m n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
    simpa only [Nat.cast_mul, mul_assoc] using
      negligible_poly_mul (hQ.mul ((PolynomiallyBounded.const 2).mul hm)) hpow
  have h4 : Negligible (fun n => (2 ^ w n : ℝ≥0)⁻¹) := by
    simpa [one_div] using hpowW
  exact ((h1.add h2).add h3).add h4

private noncomputable def cdsCheckFinish (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : List (List Bool × List Bool) × List (List Bool)) (msg sig : List Bool) : PMF Bool :=
  PMF.pure (cdsVerifyCheck F d ringW w
    { table := st.1, roKeys := [], log := st.2, count := 0, used := 0 } msg sig)

private lemma cdsVerifyCheck_ignore_extra (d : F.Desc) (ringW : List (List Bool)) (w : ℕ)
    (st : RingForkState) (msg sig : List Bool) :
    cdsVerifyCheck F d ringW w
        { table := st.table, roKeys := [], log := st.log, count := 0, used := 0 } msg sig =
      cdsVerifyCheck F d ringW w st msg sig := rfl

private lemma cdsEuf_finishTable_le_check (d : F.Desc) (w : ℕ) (hwq : 2 ^ w ≤ F.order d)
    (ringW : List (List Bool)) (st : List (List Bool × List Bool) × List (List Bool))
    (msg sig : List Bool) :
    cdsVerifyFinishTable F d ringW w st msg sig true ≤
      cdsCheckFinish F d ringW w st msg sig true + (2 ^ w : ENNReal)⁻¹ := by
  dsimp only [cdsVerifyFinishTable, cdsCheckFinish, cdsVerifyCheck]
  cases hpre : (cdsVerifyPrecheck F d ringW sig).1
  · simp
  · cases hmem : st.2.contains msg
    · simp only [Bool.not_true, Bool.false_or, Bool.true_and]
      let point := encRingHashInput ⟨ringW, msg,
        encList encBits (cdsVerifyPrecheck F d ringW sig).2.1⟩
      cases hlk : st.1.lookup point with
      | some hWord =>
        simp only [Option.isSome_some, Option.getD_some, PMF.pure_apply]
        exact le_self_add
      | none =>
        refine le_trans (uniform_ofBits_mod_eq_le (F.order d) w hwq _) le_add_self
    · simp

private lemma cdsCheckFinish_online_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (_hm : 0 < ringW.length)
    (items : List RingSimRaw) (coins : List Bool)
    (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)) :
    let Q := savedCoinBudget c e keyC keyD n
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
    let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
      ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) false items) raw).run
        ringForkInitState) (List.ofFn ans)
    (cdsCheckFinish F d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
      (if (OracleComp.validIndex Q rw.2.length
        (cdsForkIdx F d ringW (w n) rw.1)).isSome = true then (1 : ENNReal) else 0) +
        (2 ^ w n : ENNReal)⁻¹ := by
  intro Q raw rw
  dsimp only [cdsCheckFinish]
  rw [cdsVerifyCheck_ignore_extra]
  by_cases hchk : cdsVerifyCheck F d ringW (w n) rw.1.2 rw.1.1.1 rw.1.1.2 = true
  · have hraw := ROMSignature.isQueryBounded_savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      (fun op word => OracleComp.IsCostBounded.query (op, word))
      c e keyC keyD n (encProd F.encDesc (encList encBits) (d, ringW)) coins
    have hinv : RingForkInv ringW (List.ofFn ans) (fun _ : Fin (w n) => false) rw.1.2 := by
      simpa [rw, raw, ringForkInitState] using
        runWithAnswers_ringForkOracleStep_inv F false d ringW items (List.ofFn ans)
          (fun _ : Fin (w n) => false) hraw ringForkInitState
          (ringForkInv_init ringW (List.ofFn ans) (fun _ : Fin (w n) => false))
    obtain ⟨j, hj, hidx, _, _⟩ := cdsForkIdx_eq_some F hinv hchk
    have hro : rw.1.2.roKeys.reverse = rw.2 := by
      simpa [rw, raw, ringForkInitState] using
        roKeys_reverse_eq_queries F d ringW (w n) false items (List.ofFn ans)
          (fun _ : Fin (w n) => false) raw ringForkInitState
    have hjRw : j < rw.2.length := hro ▸ hj
    have hq : j < Q := hjRw.trans_le
      ((isQueryBounded_ringForkOracleStep F d ringW (w n) false items hraw
        ringForkInitState).length_runWithAnswers_le (fun _ => false) (List.ofFn ans))
    simp [PMF.pure_apply, hchk, hidx, OracleComp.validIndex, hjRw, hq]
  · simp [PMF.pure_apply, hchk]

private lemma cdsEuf_ideal_replay_bind_le {n : ℕ} {d : F.Desc} {w m Q : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hwq : 2 ^ w ≤ F.order d)
    (prog : FunctionOracleComp Bool (List Bool × List Bool))
    (hQ : ProbOracleComp.IsQueryBounded prog Q) :
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    ((ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords)
        prog ([], [])).bind fun ((msg, sig), st) =>
      (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).bind fun (ok, _) =>
        PMF.pure (ok && !st.2.contains msg)) true ≤
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        cdsCheckFinish F d ringW w st msg sig) true +
        (cdsEufErr Q m n w : ENNReal) := by
  intro ringW skWords
  have h1 := cdsEuf_real_replay_le F (n := n) (w := w) ring sks hkeys prog hQ {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h1
  have heq :
      ((ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords)
          prog ([], [])).bind fun ((msg, sig), st) =>
        (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).bind fun (ok, _) =>
          PMF.pure (ok && !st.2.contains msg)) =
      ((ProbOracleComp.runWith (ringEufCmaStep F (cdsRingSign F) n d w ringW skWords)
          prog ([], [])).bind fun ((msg, sig), st) =>
        (wordCacheRunWith w (cdsRingVerify F d w ringW msg sig) st.1).map
          fun (ok, _) => decide (ok = true ∧ msg ∉ st.2)) := by
    refine congrArg (PMF.bind _) (funext fun ((msg, sig), st) => ?_)
    dsimp only
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun (ok, _) => ?_)
    cases ok <;> simp
  rw [heq]
  have h2 :
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        cdsVerifyFinishTable F d ringW w st msg sig) true ≤
      ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])).bind fun ((msg, sig), st) =>
        cdsCheckFinish F d ringW w st msg sig) true + (2 ^ w : ENNReal)⁻¹ := by
    rw [PMF.bind_apply, PMF.bind_apply]
    have hterm : ∀ out :
        (List Bool × List Bool) × (List (List Bool × List Bool) × List (List Bool)),
        (ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])) out * cdsVerifyFinishTable F d ringW w out.2 out.1.1 out.1.2 true ≤
        (ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F false d n w ringW q s)
          prog ([], [])) out *
          (cdsCheckFinish F d ringW w out.2 out.1.1 out.1.2 true + (2 ^ w : ENNReal)⁻¹) :=
      fun out => mul_le_mul_of_nonneg_left
        (cdsEuf_finishTable_le_check F d w hwq ringW out.2 out.1.1 out.1.2) bot_le
    refine (tsum_le_tsum hterm).trans ?_
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl]
  have hqle : ((1 / F.order d : ℝ≥0) : ENNReal) ≤ ((1 / 2 ^ w : ℝ≥0) : ENNReal) := by
    exact_mod_cast one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hwq : (2 ^ w : ℝ≥0) ≤ F.order d)
  refine (h1.trans (add_le_add h2 le_rfl)).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  calc (2 ^ w : ENNReal)⁻¹ + ((Q : ENNReal) * (((2 * m + 1 : ℕ) : ENNReal) * (1 / 2 ^ n : ℝ≥0)) +
      (((Q * Q + Q.choose 2 : ℕ) : ENNReal) * (1 / F.order d : ℝ≥0) +
        (Q : ENNReal) * (((2 * m : ℕ) : ENNReal) * (1 / 2 ^ n : ℝ≥0))))
      ≤ (2 ^ w : ENNReal)⁻¹ + ((Q : ENNReal) * (((2 * m + 1 : ℕ) : ENNReal) * (1 / 2 ^ n : ℝ≥0)) +
          (((Q * Q + Q.choose 2 : ℕ) : ENNReal) * (1 / 2 ^ w : ℝ≥0) +
            (Q : ENNReal) * (((2 * m : ℕ) : ENNReal) * (1 / 2 ^ n : ℝ≥0)))) := by
        gcongr
    _ = (cdsEufErr Q m n w : ENNReal) := by
      simp only [cdsEufErr, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
        ENNReal.coe_inv (by positivity : (2 ^ w : ℝ≥0) ≠ 0),
        ENNReal.coe_pow, ENNReal.coe_ofNat, one_div]
      ring





private lemma cdsFork_onTapes_prep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (n : ℕ) (d : F.Desc) (ringW : List (List Bool))
    (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
      (savedCoinBudget c e keyC keyD n)
      (ringForkProgram F machine c e keyC keyD w false
        (fun p => cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.2) n))
      (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2)) :
    h1 j ≠ h2 j ∧
      cdsVerifyCheck F d ringW (w n) rw1.1.2.2 rw1.1.2.1.1 rw1.1.2.1.2 = true ∧
      cdsVerifyCheck F d ringW (w n) rw2.1.2.2 rw2.1.2.1.1 rw2.1.2.1.2 = true ∧
      rw1.1.2.2.table.lookup (encRingHashInput ⟨ringW, rw1.1.2.1.1,
        encList encBits (cdsVerifyPrecheck F d ringW rw1.1.2.1.2).2.1⟩) =
        some (List.ofFn (h1 j)) ∧
      rw2.1.2.2.table.lookup (encRingHashInput ⟨ringW, rw2.1.2.1.1,
        encList encBits (cdsVerifyPrecheck F d ringW rw2.1.2.1.2).2.1⟩) =
        some (List.ofFn (h2 j)) ∧
      (cdsVerifyPrecheck F d ringW rw1.1.2.1.2).2.1 =
        (cdsVerifyPrecheck F d ringW rw2.1.2.1.2).2.1 := by
  obtain ⟨hne, hidx1, hidx2, hrw1, hrw2, hro1, hro2, hlt1, hlt2, ⟨q, hq1, hq2⟩, _⟩ :=
    forking_onTapes_ringForkProgram_props F machine c e keyC keyD w false
      (fun p => cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.2) n d ringW items coins aux h1 h2
      j rw1 rw2 hon
  have hchk1 : cdsVerifyCheck F d ringW (w n) rw1.1.2.2 rw1.1.2.1.1 rw1.1.2.1.2 = true := by
    by_contra hc; simp [cdsForkIdx, hc] at hidx1
  have hchk2 : cdsVerifyCheck F d ringW (w n) rw2.1.2.2 rw2.1.2.1.1 rw2.1.2.1.2 = true := by
    by_contra hc; simp [cdsForkIdx, hc] at hidx2
  have hraw := ROMSignature.isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
    (fun op word => OracleComp.IsCostBounded.query (op, word))
    c e keyC keyD n (encProd F.encDesc (encList encBits) (d, ringW)) coins
  have hinv1 : RingForkInv ringW (List.ofFn h1) (fun _ => false) rw1.1.2.2 := by
    simpa [hrw1, ringForkInitState] using
      runWithAnswers_ringForkOracleStep_inv F false d ringW items (List.ofFn h1)
        (fun _ => false) hraw ringForkInitState
        (ringForkInv_init ringW (List.ofFn h1) (fun _ => false))
  have hinv2 : RingForkInv ringW (List.ofFn (Forking.splice j h1 h2))
      (fun _ => false) rw2.1.2.2 := by
    simpa [hrw2, ringForkInitState] using
      runWithAnswers_ringForkOracleStep_inv F false d ringW items
        (List.ofFn (Forking.splice j h1 h2)) (fun _ => false) hraw ringForkInitState
        (ringForkInv_init ringW (List.ofFn (Forking.splice j h1 h2)) (fun _ => false))
  obtain ⟨j1, hj1, hidx1', hrev1, hlk1⟩ := cdsForkIdx_eq_some F hinv1 hchk1
  obtain ⟨j2, hj2, hidx2', hrev2, hlk2⟩ := cdsForkIdx_eq_some F hinv2 hchk2
  have hj1Eq : j1 = j.val := Option.some.inj (hidx1'.symm.trans hidx1)
  have hj2Eq : j2 = j.val := Option.some.inj (hidx2'.symm.trans hidx2)
  subst j1 j2
  have hqEq : rw1.1.2.2.roKeys.reverse[j.val]'hj1 = rw2.1.2.2.roKeys.reverse[j.val]'hj2 := by
    have ha : rw1.1.2.2.roKeys.reverse[j.val]? = some q := hro1.symm ▸ hq1
    have hb : rw2.1.2.2.roKeys.reverse[j.val]? = some q := hro2.symm ▸ hq2
    rw [List.getElem?_eq_getElem hj1] at ha
    rw [List.getElem?_eq_getElem hj2] at hb
    exact Option.some.inj (ha.trans hb.symm)
  have hptEq := hrev1.symm.trans (hqEq.trans hrev2)
  have hinj := encRingHashInput.injective hptEq
  have hcom : (cdsVerifyPrecheck F d ringW rw1.1.2.1.2).2.1 =
      (cdsVerifyPrecheck F d ringW rw2.1.2.1.2).2.1 :=
    (encList encBits).injective (congrArg RingHashInput.point hinj)
  have hlk1' : rw1.1.2.2.table.lookup (encRingHashInput ⟨ringW, rw1.1.2.1.1,
      encList encBits (cdsVerifyPrecheck F d ringW rw1.1.2.1.2).2.1⟩) =
      some (List.ofFn (h1 j)) := by
    simpa [List.getD, List.getElem?_eq_getElem (by simp : j.val < (List.ofFn h1).length)] using
      hlk1
  have hlk2' : rw2.1.2.2.table.lookup (encRingHashInput ⟨ringW, rw2.1.2.1.1,
      encList encBits (cdsVerifyPrecheck F d ringW rw2.1.2.1.2).2.1⟩) =
      some (List.ofFn (h2 j)) := by
    simpa [List.getD, List.getElem?_eq_getElem (by simp :
        j.val < (List.ofFn (Forking.splice j h1 h2)).length), Forking.splice] using hlk2
  exact ⟨hne, hchk1, hchk2, hlk1', hlk2', hcom⟩

/-- If the Prime-Order Group Family satisfies `PrimeOrderGroupFamily.DiscreteLog`, then the
word-level CDS-style ring signature scheme is fixed-ring `RingEUFCMA` secure in the random
oracle model (over an honestly sampled `ringKeyGen` ring with no corruption oracle). -/
theorem DiscreteLog.cdsRingEufCma (F : PrimeOrderGroupFamily)
    {setup : ℕ → ProbComp F.Desc} (hsetup : IsPPT F.encDesc (fun n _ => setup n))
    (hDL : F.DiscreteLog (fun n => (setup n).eval))
    {w ringSize : ℕ → ℕ}
    (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary)
    (hringPos : ∀ n, 0 < ringSize n)
    (hw : ∀ n, n ≤ w n)
    (hwq : ∀ n, ∀ d ∈ (setup n).eval.support, 2 ^ (w n) ≤ F.order d) :
    RingEUFCMA F (cdsRingSign F) (cdsRingVerify F) setup w ringSize := by
  refine ringEufCma_of_discreteLog_bridge F hsetup hDL hwComp hringComp hringPos hw hwq false
    (cdsRingSign F) (cdsRingVerify F)
    (fun p => cdsForkIdx F p.1 p.2.1 p.2.2.1 p.2.2.2.2)
    (fun p => cdsForkExtract F p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun ringW m _aux => cdsForkCoord ringW m) (cdsCheckFinish F) cdsEufErr
    (computableInPolyTime_cdsForkIdxAux F) (computableInPolyTime_cdsForkExtractAux F)
    (fun Q m hQ hm => negligible_cdsEufErr hw hQ hm)
    (fun ring sks hkeys _ hwq0 prog hQ => cdsEuf_ideal_replay_bind_le F ring sks hkeys hwq0 prog hQ)
    (fun machine c e keyC keyD n d ringW hm items coins ans => by
      have hle := cdsCheckFinish_online_le F machine c e keyC keyD w n d ringW hm items coins ans
      dsimp only [ringForkAuxFactor, ringForkAuxSample]
      simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Nat.cast_one,
        one_mul, PMF.pure_apply]
      by_cases hv : (OracleComp.validIndex (savedCoinBudget c e keyC keyD n)
          (OracleComp.runWithAnswers (fun _ => false)
            ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) false items)
              (ROMSignature.savedWordReplay machine
                (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
                c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))).run
              ringForkInitState) (List.ofFn ans)).2.length
          (cdsForkIdx F d ringW (w n)
            (OracleComp.runWithAnswers (fun _ => false)
              ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) false items)
                (ROMSignature.savedWordReplay machine
                  (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
                  c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))).run
                ringForkInitState) (List.ofFn ans)).1)).isSome = true
      · simp only [hv, ↓reduceIte] at hle ⊢; exact hle
      · simp only [hv, Bool.true_eq_false, ↓reduceIte] at hle ⊢; exact hle)
    (fun machine c e keyC keyD n _ d hd ringW items coins aux h1 h2 j rw1 rw2
        ⟨ring, hring⟩ hon => by
      subst hring
      obtain ⟨hne, hchk1, hchk2, hlk1, hlk2, _⟩ :=
        cdsFork_onTapes_prep F machine c e keyC keyD w n d _ items coins aux h1 h2 j rw1 rw2 hon
      obtain ⟨idx, hfind, hidxLt⟩ :=
        cdsForkCoord_find F (hwq n d hd) ring hne hchk1 hchk2 hlk1 hlk2
      dsimp only [cdsForkCoord]
      rw [hfind]
      simp [hidxLt])
    (fun machine c e keyC keyD n _ d hd α jStar skRest items coins aux h1 h2 j rw1 rw2
        hon hc => by
      let sks : Fin (ringSize n) → ZMod (F.order d) := fun i => if i = jStar then α else skRest i
      let ring : Fin (ringSize n) → F.Carrier d := fun i => sks i • F.generator d
      have hringEq : embedDL F (α • F.generator d) jStar skRest =
          List.ofFn fun i => F.encode d (ring i) := by
        dsimp only [embedDL, ring, sks]
        exact congrArg List.ofFn (funext fun i => by split_ifs <;> rfl)
      rw [hringEq] at hon hc ⊢
      obtain ⟨hne, hchk1, hchk2, hlk1, hlk2, hcom⟩ :=
        cdsFork_onTapes_prep F machine c e keyC keyD w n d _ items coins aux h1 h2 j rw1 rw2 hon
      have hce := (cdsForkCoord_and_extract F (hwq n d hd) ring sks (fun _ => rfl) hne
        hchk1 hchk2 hlk1 hlk2 hcom).2 jStar hc
      simpa [sks] using hce)

end CDSReduction

end CDSForking

end Cslib.Crypto.Protocols.AOSRingSig
