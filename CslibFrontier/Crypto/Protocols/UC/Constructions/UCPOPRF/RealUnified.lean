/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Unified
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.RealRO
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.GhostKernel
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Real-Side Unified Flagged Coupling for `3HashTDH` UC POPRF

This module completes the real-side coupling of `realFnHandler` (`Model.lean`) to the
`isReal = true` branch of `OracleComp.withBadFlag (unifiedStep F outBits κ C d k true)`
(`Unified.lean`) for every static corruption set `C : Finset (Fin 2)` (`eval_realFn_eq_unified`),
building on the random-oracle ghost kernel in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCPOPRF/RealRO.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.eval_realFn_eq_unified`: for every `C`, `d`, and `k`,
  `realFnHandler` has the exact same output law as
  `OracleComp.withBadFlag (unifiedStep F outBits κ C d k true)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (`IdenticalUntilBad`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Admission predicates and `realFnHandler` step unfoldings -/

private theorem allowDeliverToServer_parts {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {usedLog allowedLog : List (List Bool)}
    {resp : Option POPRFServerResp} {bl : Option POPRFBlindedReq} {info a : List Bool}
    (h : allowDeliverToServer F C d usedLog allowedLog resp bl info a = true) :
    (0 : Fin 2) ∉ C ∧ usedLog.count info < allowedLog.count info ∧
      F.isElem (d, a) = true ∧ a ≠ F.encode d 0 ∧
      ((1 : Fin 2) ∉ C → resp = none ∧ bl = some { info := info, blindedMsg := a }) := by
  simp only [allowDeliverToServer, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.2, h.2, fun h1 => ?_⟩
  simpa [h1, Option.isNone_iff_eq_none, beq_iff_eq] using h.1.1.2

private theorem allowDeliverToClient_parts {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {pk : Option (List Bool)}
    {resp : Option POPRFServerResp} {info b : List Bool} {π : DLEQProof}
    (h : allowDeliverToClient F C d pk resp info b π = true) :
    (1 : Fin 2) ∉ C ∧ pk.isSome = true ∧
      ((0 : Fin 2) ∉ C → resp = some { info := info, evalElem := b, proof := π }) ∧
      F.isElem (d, b) = true ∧ b ≠ F.encode d 0 := by
  simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2,
    fun h0 => by simpa [h0, beq_iff_eq] using h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

private theorem realFnHandler_inl_serverEval (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (0 : Fin 2) ∉ C)
    (info inp : List Bool) (p : POPRFProtoState F) (ro : POPRFROQuery F → Option POPRFROValue) :
    realFnHandler F outBits κ C (.inl (0, .serverEval info inp)) (p, ro) =
      (stepROFn F outBits κ (.hashInfo p.desc info) ro).bind fun (v₃, ro₃) =>
        let t : ZMod (F.order p.desc) :=
          (p.key : ZMod (F.order p.desc)) + (extractPOPRFScalar (some v₃) : ZMod (F.order p.desc))
        if t == 0 then PMF.pure (none, (p, ro₃))
        else
          (stepROFn F outBits κ (.hashGroup p.desc inp) ro₃).bind fun (v₁, ro₁) =>
            (stepROFn F outBits κ
                (.hashOut inp info
                  (F.smul (p.desc, (t⁻¹ : ZMod (F.order p.desc)).val,
                    extractPOPRFGroupElem (some v₁)))) ro₁).map
              fun (v₂, ro₂) => (some (.value (extractPOPRFDigest (some v₂))), (p, ro₂)) := by
  simp only [realFnHandler, poprfHybridHandle, callPOPRFRO, fnPartyRO, hi, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, Equiv.prodAssoc, Equiv.coe_fn_mk,
    pmf_norm, ← PMF.bind_pure_comp]
  congr 1; funext ⟨v₃, ro₃⟩
  split_ifs
  · simp [ProbOracleComp.runWith_pure]
  · simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      fnPartyRO, hi, pmf_norm, ← PMF.bind_pure_comp]

private theorem realFnHandler_inl_eval_none (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (1 : Fin 2) ∉ C)
    (info inp : List Bool) {p : POPRFProtoState F} (hp : p.clientPending = none)
    (ro : POPRFROQuery F → Option POPRFROValue) :
    realFnHandler F outBits κ C (.inl (1, .eval info inp)) (p, ro) =
      (stepROFn F outBits κ (.hashGroup p.desc inp) ro).bind fun (v, ro') =>
        (PMF.uniformOfFintype (ZMod (F.order p.desc))ˣ).map fun r =>
          (none, ({ p with
            clientPending := some {
              info := info, input := inp, blind := .ofUnit r,
              blindedMsg := blindWord F p.desc (.ofUnit r) (extractPOPRFGroupElem (some v)) },
            clientReady := none }, ro')) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [realFnHandler, poprfHybridHandle, callPOPRFRO, fnPartyRO, hi, h10, hp, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_uniform, Equiv.prodAssoc, Equiv.coe_fn_mk, pmf_norm,
    ← PMF.bind_pure_comp]

private theorem realFnHandler_net_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (info a : List Bool)
    {p : POPRFProtoState F}
    (hallow : allowDeliverToServer F C p.desc p.usedLog p.allowedLog p.serverResp
      (p.clientPending.map fun sess => { info := sess.info, blindedMsg := sess.blindedMsg })
      info a = true)
    (ro : POPRFROQuery F → Option POPRFROValue) :
    realFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToServer info a)))) (p, ro) =
      (stepROFn F outBits κ (.hashInfo p.desc info) ro).bind fun (v₃, ro₃) =>
        let t : ZMod (F.order p.desc) :=
          (p.key : ZMod (F.order p.desc)) + (extractPOPRFScalar (some v₃) : ZMod (F.order p.desc))
        if t == 0 then PMF.pure (.inr (.inl .ack), (p, ro₃))
        else
          let b := F.smul (p.desc, (t⁻¹ : ZMod (F.order p.desc)).val, a)
          let tweakedPK := F.encode p.desc (t • F.generator p.desc)
          (PMF.uniformOfFintype (ZMod (F.order p.desc))).bind fun w =>
            let t1 := F.encode p.desc (w • F.generator p.desc)
            let t2 := F.smul (p.desc, w.val, b)
            (stepROFn F outBits κ (.hashChal p.desc tweakedPK b a t1 t2) ro₃).map
              fun (vC, roC) =>
                let cMod : ZMod (F.order p.desc) :=
                  (extractPOPRFScalar (some vC) : ZMod (F.order p.desc))
                let π : DLEQProof := { challenge := cMod.val, response := (w + cMod * t).val }
                (.inr (.inl .ack), ({ p with
                  serverResp := some { info := info, evalElem := b, proof := π },
                  usedLog := info :: p.usedLog }, roC)) := by
  have h0 : (0 : Fin 2) ∉ C := (allowDeliverToServer_parts hallow).1
  simp only [realFnHandler, poprfHybridHandle, callPOPRFRO, fnPartyRO, hallow, h0, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, pmf_norm, ← PMF.bind_pure_comp]
  congr 1; funext ⟨v₃, ro₃⟩
  split_ifs
  · simp [ProbOracleComp.runWith_pure]
  · simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
      ProbComp.eval_uniform, fnPartyRO, h0, pmf_norm, ← PMF.bind_pure_comp]

private theorem realFnHandler_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (b : List Bool) (π : DLEQProof)
    {p : POPRFProtoState F} {sess : POPRFClientSession} (hp : p.clientPending = some sess)
    {pk : List Bool} (hpk : p.serverPK = some pk)
    (hallow : allowDeliverToClient F C p.desc (some pk) p.serverResp sess.info b π = true)
    (ro : POPRFROQuery F → Option POPRFROValue) :
    realFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToClient b π)))) (p, ro) =
      (stepROFn F outBits κ (.hashInfo p.desc sess.info) ro).bind fun (v₃, ro₃) =>
        let tweakedPK := tweakPKWord F p.desc pk (extractPOPRFScalar (some v₃))
        if tweakedPK == F.encode p.desc 0 then PMF.pure (.inr (.inl .ack), (p, ro₃))
        else
          let t1 := dleqRecomputeT1 F p.desc tweakedPK π
          let t2 := dleqRecomputeT2 F p.desc b sess.blindedMsg π
          (stepROFn F outBits κ (.hashChal p.desc tweakedPK b sess.blindedMsg t1 t2) ro₃).bind
            fun (vC, roC) =>
              if extractPOPRFScalar (some vC) == π.challenge then
                (stepROFn F outBits κ
                    (.hashOut sess.input sess.info (unblindWord F p.desc sess.blind b)) roC).map
                  fun (v₂, ro₂) =>
                    (.inr (.inl .ack), ({ p with
                      serverResp := if (0 : Fin 2) ∈ C then p.serverResp else none,
                      clientPending := none,
                      clientReady := some (extractPOPRFDigest (some v₂)) }, ro₂))
              else PMF.pure (.inr (.inl .ack), (p, roC)) := by
  have h1 : (1 : Fin 2) ∉ C := (allowDeliverToClient_parts hallow).1
  simp only [realFnHandler, poprfHybridHandle, callPOPRFRO, fnPartyRO, hp, hpk, hallow, h1,
    ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, pmf_norm,
    ← PMF.bind_pure_comp]
  congr 1; funext ⟨v₃, ro₃⟩
  by_cases htw :
      (tweakPKWord F p.desc pk (extractPOPRFScalar (some v₃)) == F.encode p.desc 0) = true
  · simp [htw, ProbOracleComp.runWith_pure]
  · simp only [htw, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, fnPartyRO, h1, pmf_norm, ← PMF.bind_pure_comp]
    congr 1; funext ⟨vC, roC⟩
    by_cases hchk : (extractPOPRFScalar (some vC) == π.challenge) = true
    · simp [hchk, ProbOracleComp.runWith_query, fnPartyRO, h1, pmf_norm, ← PMF.bind_pure_comp]
    · simp [hchk, ProbOracleComp.runWith_pure]

/-! ### Party-input and network step commutation (`realU_step_*`) -/

private theorem realU_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (info inp : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) (hi : (0 : Fin 2) ∉ C) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsed F outBits κ C d k (.inl (0, .serverEval info inp)) e) =
      (realGhostHandler F outBits κ C d (.inl (0, .serverEval info inp)) g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, hi, ↓reduceIte, realGhostHandler,
    realGhostNext]
  rw [realFnHandler_inl_serverEval F outBits κ hi info inp g.st.1 g.st.2, hinv.desc_eq, hinv.key_eq]
  simp only [ZMod.natCast_zmod_val, pmf_norm]
  have hh3 := realU_step_ro_hashInfo F outBits κ C d d k info g hinv
  trans ((realUKernel F C d k g).bind fun e =>
      unifiedNoUsedRO F outBits κ C d k (.hashInfo d info) e).bind fun (v₃, e₃) =>
        let t : ZMod (F.order d) := k + (extractPOPRFScalar (some v₃) : ZMod (F.order d))
        if t == 0 then PMF.pure (none, e₃)
        else
          (stepH1Fn F d inp e₃.h1).bind fun (_, h1') =>
            (stepTableFn outBits κ { keyTag := none, info := info, input := inp } e₃.table).map
              fun (y, tab') => (some (.value y), { e₃ with h1 := h1', table := tab' })
  · simp only [PMF.bind_bind, unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte]
    peel_binds e
    rw [PMF.bind_map]
    refine stepH3Flagged_bind_eq F C d k info e.h3 _ _ fun ⟨⟨m, h3'⟩, b3⟩ => ?_
    simp only [Function.comp_def, extractPOPRFScalar, ZMod.natCast_zmod_val]
    by_cases ht : (k + m == 0) = true <;>
      simp [ht, PMF.map_bind, PMF.map_comp, Function.comp_def]
  · rw [hh3, PMF.bind_bind]
    peel_binds p3
    obtain ⟨m, hv3, hm0⟩ := stepROFn_hashInfo_mem F outBits κ d g.st.2 hinv.h3_inv info p3_mem
    have hinv3 := realU_keep_ro_hashInfo F outBits κ C d d k info g hinv p3_mem
    simp only [hv3, extractPOPRFScalar, ZMod.natCast_zmod_val, PMF.bind_map, Function.comp_def]
    by_cases ht : (k + m == 0) = true
    · simp only [ht, ↓reduceIte, PMF.pure_bind]
      exact realUKernel_bind_pure_eq_map F C d k _ _ id none rfl rfl rfl rfl (fun _ _ => rfl)
    · have hkm : k + m ≠ 0 := fun h => ht (beq_iff_eq.mpr h)
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hh1 := realU_step_ro_hashGroup F outBits κ C d d k inp _ hinv3
      trans ((realUKernel F C d k { g with st := (g.st.1, p3.2) }).bind fun e =>
          unifiedNoUsedRO F outBits κ C d k (.hashGroup d inp) e).bind fun (_, e₁) =>
            (stepTableFn outBits κ { keyTag := none, info := info, input := inp } e₁.table).map
              fun (y, tab') => (some (POPRFOutput.value y), { e₁ with table := tab' })
      · simp only [PMF.bind_bind, unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, PMF.bind_map,
          Function.comp_def]
      · rw [hh1, PMF.bind_bind]
        dsimp only
        peel_binds p1
        obtain ⟨h1v, hv1, ht0⟩ :=
          stepROFn_hashGroup_mem F outBits κ d p3.2 hinv3.h1_inv inp p1_mem
        have hinv1 := realU_keep_ro_hashGroup F outBits κ C d d k inp _ hinv3 p1_mem
        have hm1 : realH3Of F d p1.2 info = some m := by
          cases hro1 : p3.2 (.hashGroup d inp) with
          | some _ =>
            rw [stepROFn, RandomOracle.answer_of_some _ _ _ _ hro1] at p1_mem
            supp_cases p1_mem; exact hm0
          | none =>
            rw [stepROFn, RandomOracle.answer_of_none _ _ _ hro1] at p1_mem
            rcases p1 with ⟨v1, ro1⟩
            supp_cases p1_mem [poprfROSample, sampleUnitElem] with ⟨_, _, _, hst⟩
            rw [← hst, realH3Of_update_other F d p3.2 (.hashGroup d inp) (fun _ h => by cases h) _]
            exact hm0
        have heval : F.smul (d, ((k + m)⁻¹ : ZMod (F.order d)).val,
            extractPOPRFGroupElem (some p1.1)) =
            F.encode d (((k + m)⁻¹ * (h1v : ZMod (F.order d))) • F.generator d) := by
          rw [hv1]; dsimp only [extractPOPRFGroupElem]
          rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]
        rw [heval]
        have hint := realU_step_internal_hashOut F outBits κ C d k _ hinv1 inp info _ h1v m ht0 hm1
          none (Or.inl ⟨hi, rfl, hkm, rfl⟩)
        have hdig (w : POPRFROValue) :
            extractPOPRFDigest (some w) = match w with | .digest y => y | _ => 0 := by
          cases w <;> rfl
        have hwrap := congrArg (PMF.map fun p =>
          ((some (POPRFOutput.value p.1) : Option (POPRFOutput F.Desc)), p.2)) hint
        simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, hdig] at hwrap ⊢
        exact hwrap

private theorem realU_step_inl_eval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (info inp : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) (hi : (1 : Fin 2) ∉ C) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsed F outBits κ C d k (.inl (1, .eval info inp)) e) =
      (realGhostHandler F outBits κ C d (.inl (1, .eval info inp)) g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  have h0 : (1 : Fin 2) ≠ 0 := by decide
  simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, h0, realGhostHandler, hi, ↓reduceIte]
  cases hp : g.st.1.clientPending with
  | some sess =>
    simp only [realFnHandler, poprfHybridHandle, hi, h0, hp, ↓reduceIte,
      ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, realGhostNext]
    have hpE : ∀ h1' h3', (realToUnified F C d k g h1' h3').pending =
        some ({ info := sess.info, input := sess.input },
          decodeUnit F d sess.blind * (h1' sess.input).getD 1) := fun _ _ => by
      simp only [realToUnified, hp, Option.map_some]
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, hpE, PMF.pure_map, realUKernel, PMF.map_bind,
      PMF.map_comp]
    congr 1
  | none =>
    have hfn := realFnHandler_inl_eval_none F outBits κ hi info inp hp g.st.2
    rw [hinv.desc_eq] at hfn; rw [hfn]
    simp only [realGhostNext, pmf_norm]
    have hh1 := realU_step_ro_hashGroup F outBits κ C d d k inp g hinv
    trans ((realUKernel F C d k g).bind fun e =>
        unifiedNoUsedRO F outBits κ C d k (.hashGroup d inp) e).bind fun (_, e₁) =>
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
            ((none : Option (POPRFOutput F.Desc)),
              { e₁ with pending := some ({ info := info, input := inp }, rSim), ready := none })
    · rw [realUKernel, PMF.bind_bind, PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def, Prod.map, id_eq,
        show ∀ h1' h3', (realToUnified F C d k g h1' h3').pending = none from
          fun _ _ => by simp only [realToUnified, hp, Option.map_none],
        unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, pmf_norm]
    · rw [hh1, PMF.bind_bind]
      peel_binds p
      obtain ⟨t, _, ht0⟩ := stepROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp p_mem
      dsimp only [realUKernel]
      simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      trans (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun rSim =>
          (preH1 F d g.h2Xs (realH1Of F d p.2)).bind fun h1' =>
            (preH3 F d g.h2Infos (realH3Of F d p.2)).bind fun h3' =>
              PMF.pure ((none : Option (POPRFOutput F.Desc)),
                { realToUnified F C d k { g with st := (g.st.1, p.2) } h1' h3' with
                  pending := some ({ info := info, input := inp }, rSim), ready := none })
      · pmf_swap
      · relabel_uniform ← (· * t) with r
        peel_binds h1'
        have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 inp t ht0
        peel_binds h3'
        simp [realToUnified, hp, ht', decodeUnit_ofUnit]

private theorem realU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : POPRFInput)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsed F outBits κ C d k (.inl (i, x)) e) =
      (realGhostHandler F outBits κ C d (.inl (i, x)) g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      realGhostNext, hi, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
    exact realUKernel_bind_pure_eq_map F C d k g g id none rfl rfl rfl rfl (fun _ _ => rfl)
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | eval _ _ | poll =>
        simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
          poprfHybridHandle, realGhostNext, hi, hinv.desc_eq, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
        exact realUKernel_bind_pure_eq_map F C d k g g id _ rfl rfl rfl rfl (fun _ _ => rfl)
      | publicKey =>
        simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
          poprfHybridHandle, realGhostNext, hi, ↓reduceIte, ProbOracleComp.runWith_pure,
          Equiv.prodAssoc, Equiv.coe_fn_mk, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
        rw [realUKernel, PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp,
          show ∀ h1' h3', (realToUnified F C d k g h1' h3').committedKey = g.st.1.serverPK from
            fun _ _ => rfl]
        congr 1
      | allow info =>
        simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
          poprfHybridHandle, realGhostNext, hi, ↓reduceIte, ProbOracleComp.runWith_pure,
          Equiv.prodAssoc, Equiv.coe_fn_mk, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
        exact realUKernel_bind_pure_eq_map F C d k g _ _ none rfl rfl rfl rfl (fun _ _ => rfl)
      | serverEval info inp =>
        exact realU_step_inl_serverEval F outBits κ C d k info inp g hinv hi
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | serverEval _ _ | allow _ =>
        simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, h0, realGhostHandler,
          realFnHandler, poprfHybridHandle, realGhostNext, hi, hinv.desc_eq, ↓reduceIte,
          ProbOracleComp.runWith_pure, Equiv.prodAssoc, Equiv.coe_fn_mk, PMF.pure_map,
          PMF.pure_bind, Prod.map, id_eq]
        exact realUKernel_bind_pure_eq_map F C d k g g id _ rfl rfl rfl rfl (fun _ _ => rfl)
      | publicKey =>
        simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, h0, realGhostHandler,
          realFnHandler, poprfHybridHandle, realGhostNext, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, Equiv.prodAssoc, Equiv.coe_fn_mk, PMF.pure_map,
          PMF.pure_bind, Prod.map, id_eq]
        rw [realUKernel, PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp,
          show ∀ h1' h3', (realToUnified F C d k g h1' h3').committedKey = g.st.1.serverPK from
            fun _ _ => rfl]
        congr 1
      | poll =>
        simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, h0, realGhostHandler,
          realFnHandler, poprfHybridHandle, realGhostNext, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, Equiv.prodAssoc, Equiv.coe_fn_mk, PMF.pure_map,
          PMF.pure_bind, Prod.map, id_eq]
        rw [realUKernel, PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp,
          show ∀ h1' h3', (realToUnified F C d k g h1' h3').ready = g.st.1.clientReady from
            fun _ _ => rfl]
        congr 1
      | eval info inp =>
        exact realU_step_inl_eval F outBits κ C d k info inp g hinv hi

private theorem deliverClient_honest_unblind (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (g : RealGhost F)
    (hinv : RealUInv F C d k g) {sess : POPRFClientSession}
    (hp : g.st.1.clientPending = some sess) {r t : (ZMod (F.order d))ˣ}
    (hr : sess.blind = .ofUnit r) (ht : realH1Of F d g.st.2 sess.input = some t)
    {m : ZMod (F.order d)} (hm : realH3Of F d g.st.2 sess.info = some m)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {b : List Bool} {π : DLEQProof}
    (hresp : g.st.1.serverResp = some { info := sess.info, evalElem := b, proof := π }) :
    k + m ≠ 0 ∧
      unblindWord F d (.ofUnit r) b =
        F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d) := by
  obtain ⟨sess', r', t', m', hp', -, hr', ht0', hm0', hkm, hbEq⟩ :=
    hinv.honest_resp ⟨h0, h1⟩ _ hresp
  have hse : sess' = sess := Option.some.inj (hp'.symm.trans hp)
  subst hse
  have hr_eq : r' = r := by
    have := congrArg (decodeUnit F d) (hr'.symm.trans hr)
    simpa only [decodeUnit_ofUnit] using this
  have hte : t' = t := Option.some.inj (ht0'.symm.trans ht)
  have hme : m' = m := Option.some.inj (hm0'.symm.trans hm)
  rw [hme] at hkm
  rw [hr_eq, hte, hme] at hbEq
  dsimp only at hbEq
  refine ⟨hkm, ?_⟩
  rw [hbEq, unblindWord_ofUnit_encode, Units.smul_def, smul_smul]
  congr 2
  rw [Units.val_mul, mul_left_comm _ (k + m)⁻¹]
  congr 1
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem realU_step_net_deliverServer (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (info a : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    (hmsgEq : ∀ h1' ∈ (preH1 F d g.h2Xs (realH1Of F d g.st.2)).support,
      ∀ h3', Option.map (fun p : POPRFPending × (ZMod (F.order d))ˣ =>
        ({ info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) } : POPRFBlindedReq))
        (realToUnified F C d k g h1' h3').pending =
      Option.map (fun sess => ({ info := sess.info, blindedMsg := sess.blindedMsg } :
        POPRFBlindedReq)) g.st.1.clientPending) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsed F outBits κ C d k
        (.inr (.inr (.inl (.deliverToServer info a)))) e) =
      (realGhostHandler F outBits κ C d (.inr (.inr (.inl (.deliverToServer info a)))) g).bind
        fun y => (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realGhostNext]
  by_cases hallow : allowDeliverToServer F C d g.st.1.usedLog g.st.1.allowedLog g.st.1.serverResp
      (g.st.1.clientPending.map fun sess => { info := sess.info, blindedMsg := sess.blindedMsg })
      info a = true
  · rw [realFnHandler_net_deliverServer F outBits κ C info a (hinv.desc_eq ▸ hallow) g.st.2,
      hinv.desc_eq, hinv.key_eq]
    have hh3 := realU_step_ro_hashInfo F outBits κ C d d k info g hinv
    trans ((realUKernel F C d k g).bind fun e =>
        unifiedNoUsedRO F outBits κ C d k (.hashInfo d info) e).bind fun (v₃, e₃) =>
          let t : ZMod (F.order d) := k + (extractPOPRFScalar (some v₃) : ZMod (F.order d))
          if t == 0 then PMF.pure (.inr (.inl .ack), e₃)
          else
            let b := F.smul (d, (t⁻¹ : ZMod (F.order d)).val, a)
            let tweakedPK := F.encode d (t • F.generator d)
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun w =>
              let t1 := F.encode d (w • F.generator d)
              let t2 := F.smul (d, w.val, b)
              let ck : HChalKey :=
                { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
              (stepHChalFn F d ck e₃.hChal).map fun (cVal, hChal') =>
                let π : DLEQProof := { challenge := cVal.val, response := (w + cVal * t).val }
                (.inr (.inl .ack), { e₃ with
                  hChal := hChal',
                  resp := some { info := info, evalElem := b, proof := π },
                  serverUsedLog := info :: e₃.serverUsedLog })
    · rw [realUKernel, PMF.bind_bind, PMF.bind_bind]
      peel_binds h1'; peel_binds h3'
      simp only [PMF.bind_map, Function.comp_def, hmsgEq h1' h1'_mem h3',
        show (realToUnified F C d k g h1' h3').serverUsedLog = g.st.1.usedLog from rfl,
        show (realToUnified F C d k g h1' h3').allowedLog = g.st.1.allowedLog from rfl,
        show (realToUnified F C d k g h1' h3').resp = g.st.1.serverResp from rfl,
        hallow, ↓reduceIte, unifiedNoUsedRO, beq_self_eq_true, PMF.map_bind]
      refine stepH3Flagged_bind_eq F C d k info (realToUnified F C d k g h1' h3').h3 _ _
        fun ⟨⟨m, h3''⟩, b3⟩ => ?_
      simp only [extractPOPRFScalar, ZMod.natCast_zmod_val]
      by_cases ht : (k + m == 0) = true
      · simp [ht]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
        congr 1; funext w
        dsimp only [stepHChalFn]
        cases hc : (realToUnified F C d k g h1' h3').hChal _ with
        | none =>
          rw [RandomOracle.answer_of_none _ _ _ hc]
          simp [PMF.map_comp, Function.comp_def]
        | some cOld =>
          rw [RandomOracle.answer_of_some (h := hc)]
          simp [PMF.pure_map]
    · rw [hh3, PMF.bind_bind]
      peel_binds p3
      obtain ⟨m, hv3, -⟩ := stepROFn_hashInfo_mem F outBits κ d g.st.2 hinv.h3_inv info p3_mem
      have hinv3 := realU_keep_ro_hashInfo F outBits κ C d d k info g hinv p3_mem
      simp only [hv3, extractPOPRFScalar, ZMod.natCast_zmod_val, PMF.bind_map, Function.comp_def]
      by_cases ht : (k + m == 0) = true
      · simp only [ht, ↓reduceIte, PMF.pure_bind]
        exact realUKernel_bind_pure_eq_map F C d k _ _ id _ rfl rfl rfl rfl (fun _ _ => rfl)
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        rw [PMF.bind_comm]
        peel_binds w
        let t : ZMod (F.order d) := k + m
        let b := F.smul (d, (t⁻¹ : ZMod (F.order d)).val, a)
        let tweakedPK := F.encode d (t • F.generator d)
        let t1 := F.encode d (w • F.generator d)
        let t2 := F.smul (d, w.val, b)
        have hhC := realU_step_ro_hashChal F outBits κ C d d k tweakedPK b a t1 t2 _ hinv3
        have hwrap := congrArg (PMF.map fun (vC, eC) =>
          let cMod : ZMod (F.order d) := (extractPOPRFScalar (some vC) : ZMod (F.order d))
          let π : DLEQProof := { challenge := cMod.val, response := (w + cMod * t).val }
          ((.inr (.inl .ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)),
            { eC with
              resp := some { info := info, evalElem := b, proof := π },
              serverUsedLog := info :: eC.serverUsedLog })) hhC
        simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, unifiedNoUsedRO,
          beq_self_eq_true, ↓reduceIte, extractPOPRFScalar, ZMod.natCast_zmod_val] at hwrap ⊢
        refine hwrap.trans (congrArg (PMF.bind _) (funext fun ⟨vC, roC⟩ => ?_))
        simp only [realUKernel, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rfl
  · rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, realFnHandler, poprfHybridHandle, hinv.desc_eq,
      hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.pure_bind, realUKernel, PMF.map_bind, PMF.map_comp]
    peel_binds h1'; peel_binds h3'
    simp only [hmsgEq h1' h1'_mem h3',
      show (realToUnified F C d k g h1' h3').serverUsedLog = g.st.1.usedLog from rfl,
      show (realToUnified F C d k g h1' h3').allowedLog = g.st.1.allowedLog from rfl,
      show (realToUnified F C d k g h1' h3').resp = g.st.1.serverResp from rfl,
      hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
    rfl

private theorem realU_step_net_deliverClient_afterH3 (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (b : List Bool) (π : DLEQProof) {sess : POPRFClientSession} {pk : List Bool}
    {r t : (ZMod (F.order d))ˣ} {b0 m : ZMod (F.order d)}
    (g3 : RealGhost F) (hinv3 : RealUInv F C d k g3)
    (hp : g3.st.1.clientPending = some sess) (hr : sess.blind = .ofUnit r)
    (ht3 : realH1Of F d g3.st.2 sess.input = some t) (hm0 : realH3Of F d g3.st.2 sess.info = some m)
    (h1 : (1 : Fin 2) ∉ C)
    (hresp_of : (0 : Fin 2) ∉ C →
      g3.st.1.serverResp = some { info := sess.info, evalElem := b, proof := π })
    (hb0Dec : decodeDLogWord F d b = some b0) (hb0Ne : b0 ≠ 0) :
    let tweakedPK := tweakPKWord F d pk m.val
    let t1 := dleqRecomputeT1 F d tweakedPK π
    let t2 := dleqRecomputeT2 F d b sess.blindedMsg π
    let ck : HChalKey :=
      { tweakedPK := tweakedPK, evalElem := b, blindedElem := sess.blindedMsg, t1 := t1, t2 := t2 }
    (realUKernel F C d k g3).bind (fun e₃ =>
      (stepHChalFn F d ck e₃.hChal).bind fun (cVal, hChal') =>
        let e₄ := { e₃ with hChal := hChal' }
        if cVal.val == π.challenge then
          let resp' := if (0 : Fin 2) ∈ C then e₄.resp else none
          let altPK :=
            F.encode d (((((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0⁻¹) - m) •
              F.generator d)
          let tag := if (0 : Fin 2) ∈ C then some altPK else none
          (stepTableFn outBits κ
            { keyTag := tag, info := sess.info, input := sess.input } e₄.table).map
            fun (y, tab') =>
              ((.inr (.inl .ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)),
                { e₄ with pending := none, resp := resp', ready := some y, table := tab' })
        else
          PMF.pure
            ((.inr (.inl .ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), e₄)) =
      (stepROFn F outBits κ (.hashChal d tweakedPK b sess.blindedMsg t1 t2) g3.st.2).bind
        fun (vC, roC) =>
          if extractPOPRFScalar (some vC) == π.challenge then
            (stepROFn F outBits κ
                (.hashOut sess.input sess.info (unblindWord F d (.ofUnit r) b)) roC).bind
              fun (v₂, ro₂) =>
                (realUKernel F C d k { g3 with st := ({ g3.st.1 with
                  serverResp := if (0 : Fin 2) ∈ C then g3.st.1.serverResp else none,
                  clientPending := none,
                  clientReady := some (extractPOPRFDigest (some v₂)) }, ro₂) }).map
                  fun e' =>
                    ((.inr (.inl .ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), e')
          else
            (realUKernel F C d k { g3 with st := (g3.st.1, roC) }).map
              fun e' =>
                ((.inr (.inl .ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), e') := by
  classical
  intro tweakedPK t1 t2 ck
  have hhC := realU_step_ro_hashChal F outBits κ C d d k tweakedPK b sess.blindedMsg t1 t2 g3 hinv3
  trans ((realUKernel F C d k g3).bind fun e =>
      unifiedNoUsedRO F outBits κ C d k (.hashChal d tweakedPK b sess.blindedMsg t1 t2) e).bind
      fun (vC, e₄) =>
        if extractPOPRFScalar (some vC) == π.challenge then
          let resp' := if (0 : Fin 2) ∈ C then e₄.resp else none
          let altPK :=
            F.encode d (((((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0⁻¹) - m) •
              F.generator d)
          let tag := if (0 : Fin 2) ∈ C then some altPK else none
          (stepTableFn outBits κ
            { keyTag := tag, info := sess.info, input := sess.input } e₄.table).map
            fun (y, tab') =>
              ((.inr (.inl .ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)),
                { e₄ with pending := none, resp := resp', ready := some y, table := tab' })
        else
          PMF.pure
            ((.inr (.inl .ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), e₄)
  · simp only [PMF.bind_bind, unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, PMF.bind_map,
      Function.comp_def, extractPOPRFScalar]
    rfl
  · rw [hhC, PMF.bind_bind]
    peel_binds pC
    obtain ⟨cVal, hvC, -⟩ := stepROFn_hashChal_mem F outBits κ d g3.st.2 hinv3.hChal_inv ck pC_mem
    have hinvC := realU_keep_ro_hashChal F outBits κ C d d k tweakedPK b sess.blindedMsg t1 t2
      g3 hinv3 pC_mem
    have hkeep13 :
        realH1Of F d pC.2 sess.input = some t ∧ realH3Of F d pC.2 sess.info = some m := by
      cases hroC : g3.st.2 (.hashChal d tweakedPK b sess.blindedMsg t1 t2) with
      | some _ =>
        rw [stepROFn, RandomOracle.answer_of_some _ _ _ _ hroC] at pC_mem
        supp_cases pC_mem; exact ⟨ht3, hm0⟩
      | none =>
        rw [stepROFn, RandomOracle.answer_of_none _ _ _ hroC] at pC_mem
        rcases pC with ⟨vC, roC⟩
        supp_cases pC_mem [poprfROSample] with ⟨_, _, _, hst⟩
        rw [← hst, realH1Of_update_other F d g3.st.2 _ (fun _ h => by cases h) _,
          realH3Of_update_other F d g3.st.2 _ (fun _ h => by cases h) _]
        exact ⟨ht3, hm0⟩
    simp only [hvC, extractPOPRFScalar, PMF.bind_map, Function.comp_def]
    by_cases hchk : (cVal.val == π.challenge) = true
    · simp only [hchk, ↓reduceIte]
      have htag : ((0 : Fin 2) ∉ C ∧
            (if (0 : Fin 2) ∈ C then some (F.encode d
              (((((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0⁻¹) - m) •
                F.generator d)) else none) = none ∧
            k + m ≠ 0 ∧
            unblindWord F d (.ofUnit r) b =
              F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) ∨
          ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧
            ∃ u0, decodeDLogWord F d (unblindWord F d (.ofUnit r) b) = some u0 ∧ u0 ≠ 0 ∧
              (if (0 : Fin 2) ∈ C then some (F.encode d
                (((((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0⁻¹) - m) •
                  F.generator d)) else none) = some (impliedPKTag F d t m u0)) := by
        by_cases h0 : (0 : Fin 2) ∈ C
        · right
          have hbEq : b = F.encode d (b0 • F.generator d) :=
            encode_of_decodeDLogWord_eq_some hb0Dec
          have huEq : unblindWord F d (.ofUnit r) b =
              F.encode d ((((r⁻¹ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0) •
                F.generator d) := by
            rw [hbEq, unblindWord_ofUnit_encode, Units.smul_def, smul_smul]
          have hu0Ne : ((r⁻¹ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0 ≠ 0 :=
            mul_ne_zero (Units.ne_zero _) hb0Ne
          refine ⟨h0, h1, _, by rw [huEq]; exact decodeDLogWord_encode F d _, hu0Ne, ?_⟩
          simp only [h0, ↓reduceIte, impliedPKTag]
          congr 3
          rw [mul_inv, Units.val_inv_eq_inv_val, inv_inv, Units.val_mul]; ring
        · left
          obtain ⟨hkm, hunb⟩ := deliverClient_honest_unblind F C d k _ hinvC hp hr
            hkeep13.1 hkeep13.2 h0 h1 (hresp_of h0)
          exact ⟨h0, by simp [h0], hkm, hunb⟩
      have hint := realU_step_internal_hashOut F outBits κ C d k _ hinvC sess.input sess.info
        (unblindWord F d (.ofUnit r) b) t m hkeep13.1 hkeep13.2 _ htag
      have hwrap := congrArg (PMF.map fun (y, e') =>
        ((.inr (.inl .ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)),
          { e' with
            pending := none, resp := if (0 : Fin 2) ∈ C then e'.resp else none,
            ready := some y })) hint
      have hdig (w : POPRFROValue) :
          extractPOPRFDigest (some w) = match w with | .digest y => y | _ => 0 := by
        cases w <;> rfl
      simp only [PMF.map_bind, PMF.map_comp, realUKernel, Function.comp_def, hdig] at hwrap ⊢
      exact hwrap
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
      exact realUKernel_bind_pure_eq_map F C d k _ _ id _ rfl rfl rfl rfl (fun _ _ => rfl)

private theorem realU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool)
    (π : DLEQProof) (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsed F outBits κ C d k
        (.inr (.inr (.inl (.deliverToClient b π)))) e) =
      (realGhostHandler F outBits κ C d (.inr (.inr (.inl (.deliverToClient b π)))) g).bind
        fun y => (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realGhostNext]
  cases hp : g.st.1.clientPending with
  | none =>
    simp only [realFnHandler, poprfHybridHandle, hp, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.pure_bind]
    have hpE : ∀ h1' h3', (realToUnified F C d k g h1' h3').pending = none := fun _ _ => by
      simp only [realToUnified, hp, Option.map_none]
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, hpE, PMF.pure_map, PMF.map_bind, PMF.map_comp]
    congr 1
  | some sess =>
    obtain ⟨r, hr, t, ht0, hmsg⟩ := hinv.pending_inv sess hp
    cases hpk : g.st.1.serverPK with
    | none =>
      by_cases hallow : allowDeliverToClient F C d none g.st.1.serverResp sess.info b π = true <;>
        · simp only [realFnHandler, poprfHybridHandle, hp, hpk, hinv.desc_eq, hallow,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
            PMF.pure_bind]
          rw [realUKernel, PMF.bind_bind]
          simp only [PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp]
          peel_binds h1'; peel_binds h3'
          simp only [show (realToUnified F C d k g h1' h3').pending =
              some ({ info := sess.info, input := sess.input },
                decodeUnit F d sess.blind * (h1' sess.input).getD 1) from by
                simp only [realToUnified, hp, Option.map_some],
            show (realToUnified F C d k g h1' h3').committedKey = none from hpk,
            show (realToUnified F C d k g h1' h3').resp = g.st.1.serverResp from rfl,
            hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
          rfl
    | some pk =>
      by_cases hallow : allowDeliverToClient F C d (some pk) g.st.1.serverResp sess.info b π = true
      · obtain ⟨h1, -, hresp_of, hfb, hbnz⟩ := allowDeliverToClient_parts hallow
        obtain ⟨b0, hb0Dec, hb0Ne⟩ := decodeDLogWord_of_isElem_ne_zero F d hfb hbnz
        rw [realFnHandler_net_deliverClient F outBits κ C b π hp hpk (hinv.desc_eq ▸ hallow)
          g.st.2, hinv.desc_eq, hr]
        have hh3 := realU_step_ro_hashInfo F outBits κ C d d k sess.info g hinv
        trans ((realUKernel F C d k g).bind fun e =>
            unifiedNoUsedRO F outBits κ C d k (.hashInfo d sess.info) e).bind fun (v₃, e₃) =>
              let m : ZMod (F.order d) := (extractPOPRFScalar (some v₃) : ZMod (F.order d))
              let tweakedPK := tweakPKWord F d pk m.val
              if tweakedPK == F.encode d 0 then PMF.pure (.inr (.inl .ack), e₃)
              else
                let t1 := dleqRecomputeT1 F d tweakedPK π
                let t2 := dleqRecomputeT2 F d b sess.blindedMsg π
                let ck : HChalKey :=
                  { tweakedPK := tweakedPK, evalElem := b, blindedElem := sess.blindedMsg,
                    t1 := t1, t2 := t2 }
                (stepHChalFn F d ck e₃.hChal).bind fun (cVal, hChal') =>
                  let e₄ := { e₃ with hChal := hChal' }
                  if cVal.val == π.challenge then
                    let resp' := if (0 : Fin 2) ∈ C then e₄.resp else none
                    let altPK :=
                      F.encode d (((((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0⁻¹) -
                        m) • F.generator d)
                    let tag := if (0 : Fin 2) ∈ C then some altPK else none
                    (stepTableFn outBits κ
                      { keyTag := tag, info := sess.info, input := sess.input } e₄.table).map
                      fun (y, tab') => (.inr (.inl .ack),
                        { e₄ with pending := none, resp := resp', ready := some y, table := tab' })
                  else PMF.pure (.inr (.inl .ack), e₄)
        · rw [realUKernel, PMF.bind_bind, PMF.bind_bind]
          peel_binds h1'
          have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 sess.input t ht0
          peel_binds h3'
          have hpE : (realToUnified F C d k g h1' h3').pending =
              some ({ info := sess.info, input := sess.input }, r * t) := by
            simp only [realToUnified, hp, Option.map_some, hr, decodeUnit_ofUnit, ht',
              Option.getD_some]
          simp only [PMF.bind_map, Function.comp_def, hpE,
            show (realToUnified F C d k g h1' h3').committedKey = some pk from hpk,
            show (realToUnified F C d k g h1' h3').resp = g.st.1.serverResp from rfl,
            hallow, ↓reduceIte, unifiedNoUsedRO, beq_self_eq_true, PMF.map_bind]
          refine stepH3Flagged_bind_eq F C d k sess.info (realToUnified F C d k g h1' h3').h3 _ _
            fun ⟨⟨m, h3''⟩, b3⟩ => ?_
          simp only [extractPOPRFScalar, ZMod.natCast_zmod_val, hmsg]
          by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
          · simp [htw]
          · simp only [htw, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
            refine stepHChalFlagged_bind_eq F C d _ _ _ _ fun ⟨⟨cVal, hChal'⟩, bChal⟩ => ?_
            by_cases hchk : (cVal.val == π.challenge) = true
            · by_cases h0 : (0 : Fin 2) ∈ C
              · simp only [hchk, h0, hb0Dec, Option.getD_some, ↓reduceIte]
                by_cases halt : (F.encode d ((((r * t : (ZMod (F.order d))ˣ) : ZMod (F.order d)) *
                    b0⁻¹ - m) • F.generator d) == pk) = true
                · have haltEq := beq_iff_eq.mp halt
                  simp only [haltEq, beq_self_eq_true, ↓reduceIte, PMF.map_comp,
                    Function.comp_def, Prod.map, id_eq]
                · simp only [halt, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def,
                    Prod.map, id_eq]
              · simp [hchk, h0, PMF.map_comp, Function.comp_def]
            · simp [hchk]
        · rw [hh3, PMF.bind_bind]
          peel_binds p3
          obtain ⟨m, hv3, hm0⟩ :=
            stepROFn_hashInfo_mem F outBits κ d g.st.2 hinv.h3_inv sess.info p3_mem
          have hinv3 := realU_keep_ro_hashInfo F outBits κ C d d k sess.info g hinv p3_mem
          have ht3 : realH1Of F d p3.2 sess.input = some t := by
            cases hro3 : g.st.2 (.hashInfo d sess.info) with
            | some _ =>
              rw [stepROFn, RandomOracle.answer_of_some _ _ _ _ hro3] at p3_mem
              supp_cases p3_mem; exact ht0
            | none =>
              rw [stepROFn, RandomOracle.answer_of_none _ _ _ hro3] at p3_mem
              rcases p3 with ⟨v3, ro3⟩
              supp_cases p3_mem [poprfROSample] with ⟨_, _, _, hst⟩
              rw [← hst, realH1Of_update_other F d g.st.2 (.hashInfo d sess.info)
                (fun _ h => by cases h) _]
              exact ht0
          simp only [hv3, extractPOPRFScalar, ZMod.natCast_zmod_val, PMF.bind_map,
            Function.comp_def]
          by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
          · simp only [htw, ↓reduceIte, PMF.pure_bind]
            exact realUKernel_bind_pure_eq_map F C d k _ _ id _ rfl rfl rfl rfl (fun _ _ => rfl)
          · simp only [htw, Bool.false_eq_true, ↓reduceIte]
            refine (realU_step_net_deliverClient_afterH3 F outBits κ C d k b π (pk := pk)
              { g with st := (g.st.1, p3.2) } hinv3 hp hr ht3 hm0 h1 hresp_of hb0Dec hb0Ne).trans
              ?_
            rw [PMF.bind_bind]
            congr 1; funext ⟨vC, roC⟩
            by_cases hchk : (extractPOPRFScalar (some vC) == π.challenge) = true
            · simp only [hchk, ↓reduceIte]
              dsimp only [extractPOPRFScalar] at hchk
              simp only [hchk, ↓reduceIte, PMF.bind_map, Function.comp_def, hinv.desc_eq]
            · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
              dsimp only [extractPOPRFScalar] at hchk
              simp only [hchk, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      · simp only [realFnHandler, poprfHybridHandle, hp, hpk, hinv.desc_eq, hallow,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
        rw [realUKernel, PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp]
        peel_binds h1'; peel_binds h3'
        simp only [show (realToUnified F C d k g h1' h3').pending =
            some ({ info := sess.info, input := sess.input },
              decodeUnit F d sess.blind * (h1' sess.input).getD 1) from by
              simp only [realToUnified, hp, Option.map_some],
          show (realToUnified F C d k g h1' h3').committedKey = some pk from hpk,
          show (realToUnified F C d k g h1' h3').resp = g.st.1.serverResp from rfl,
          hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        rfl

private theorem realU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : POPRFNetQ)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsed F outBits κ C d k (.inr (.inr (.inl netQ))) e) =
      (realGhostHandler F outBits κ C d (.inr (.inr (.inl netQ))) g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  have hmsgEq : ∀ h1' ∈ (preH1 F d g.h2Xs (realH1Of F d g.st.2)).support,
      ∀ h3', Option.map (fun p : POPRFPending × (ZMod (F.order d))ˣ =>
        ({ info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) } : POPRFBlindedReq))
        (realToUnified F C d k g h1' h3').pending =
      Option.map (fun sess => ({ info := sess.info, blindedMsg := sess.blindedMsg } :
        POPRFBlindedReq)) g.st.1.clientPending := by
    intro h1' hm h3'
    cases hp : g.st.1.clientPending with
    | none => simp [realToUnified, hp]
    | some sess =>
      obtain ⟨r, hr, t, ht0, hmsg⟩ := hinv.pending_inv sess hp
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ hm).1 sess.input t ht0
      simp [realToUnified, hp, hr, decodeUnit_ofUnit, ht', hmsg]
  cases netQ with
  | deliverToServer info a =>
    exact realU_step_net_deliverServer F outBits κ C d k info a g hinv hmsgEq
  | deliverToClient b π =>
    exact realU_step_net_deliverClient F outBits κ C d k b π g hinv
  | readParams =>
    simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      poprfHybridHandle, hinv.desc_eq, realGhostNext, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.pure_bind, Prod.map, id_eq]
    exact realUKernel_bind_pure_eq_map F C d k g g id _ rfl rfl rfl rfl (fun _ _ => rfl)
  | readPK =>
    simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      poprfHybridHandle, realGhostNext, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
      Prod.map, id_eq]
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp,
      show ∀ h1' h3', (realToUnified F C d k g h1' h3').committedKey = g.st.1.serverPK from
        fun _ _ => rfl]
    congr 1
  | readResponse =>
    simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      poprfHybridHandle, realGhostNext, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
      Prod.map, id_eq]
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp,
      show ∀ h1' h3', (realToUnified F C d k g h1' h3').resp = g.st.1.serverResp from
        fun _ _ => rfl]
    congr 1
  | registerPK pk =>
    by_cases hreg :
        (decide ((0 : Fin 2) ∈ C) && g.st.1.serverPK.isNone && F.isElem (d, pk)) = true
    · simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
        poprfHybridHandle, hinv.desc_eq, hreg, ↓reduceIte, realGhostNext,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, realUKernel, PMF.bind_bind,
        PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      peel_binds h1'; peel_binds h3'
      simp only [show (realToUnified F C d k g h1' h3').committedKey = g.st.1.serverPK from rfl,
        hreg, ↓reduceIte, PMF.pure_map]
      rfl
    · simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
        poprfHybridHandle, hinv.desc_eq, hreg, Bool.false_eq_true, ↓reduceIte, realGhostNext,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, realUKernel, PMF.bind_bind,
        PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      peel_binds h1'; peel_binds h3'
      simp only [show (realToUnified F C d k g h1' h3').committedKey = g.st.1.serverPK from rfl,
        hreg, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
      rfl
  | readBlinded =>
    simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      poprfHybridHandle, realGhostNext, ProbOracleComp.runWith_pure, realUKernel, PMF.bind_bind,
      PMF.bind_map, PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
    peel_binds h1'; peel_binds h3'
    rw [hmsgEq h1' h1'_mem h3']
    simp only [PMF.pure_map]; rfl

private theorem realU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind (fun e => unifiedNoUsed F outBits κ C d k q e) =
      (realGhostHandler F outBits κ C d q g).bind fun y =>
        (realUKernel F C d k y.2).map fun e' => (y.1, e') := by
  have hroStep : ∀ (roQ : POPRFROQuery F)
      (wrap : POPRFROValue → RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)),
      (realUKernel F C d k g).bind (fun e =>
        (unifiedNoUsedRO F outBits κ C d k roQ e).map fun p => (wrap p.1, p.2)) =
      (stepROFn F outBits κ roQ g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k (realGhostUpdate F C d roQ v (g.st.1, ro') g)).map
          fun e' => (wrap v, e') := fun roQ wrap => by
    have hro : (realUKernel F C d k g).bind (fun e => unifiedNoUsedRO F outBits κ C d k roQ e) =
        (stepROFn F outBits κ roQ g.st.2).bind fun (v, ro') =>
          (realUKernel F C d k (realGhostUpdate F C d roQ v (g.st.1, ro') g)).map
            fun e' => (v, e') := by
      cases roQ with
      | hashGroup d' x => exact realU_step_ro_hashGroup F outBits κ C d d' k x g hinv
      | hashInfo d' info => exact realU_step_ro_hashInfo F outBits κ C d d' k info g hinv
      | hashChal d' y b a t1 t2 =>
        exact realU_step_ro_hashChal F outBits κ C d d' k y b a t1 t2 g hinv
      | hashOut x info u => exact realU_step_ro_hashOut F outBits κ C d k x info u g hinv
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun p => (wrap p.1, p.2)) hro
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact realU_step_inl F outBits κ C d k i x g hinv
  · simp only [unifiedNoUsed, unifiedUnflagged, unifiedStep, realGhostHandler, realFnHandler,
      realGhostNext, PMF.pure_map, PMF.pure_bind]
    exact realUKernel_bind_pure_eq_map F C d k g g id _ rfl rfl rfl rfl (fun _ _ => rfl)
  · exact realU_step_net F outBits κ C d k netQ g hinv
  · by_cases hi : i ∈ C
    · simpa only [unifiedNoUsed, realGhostHandler, realFnHandler, hi, ↓reduceIte,
        realGhostNext, PMF.bind_map, PMF.map_comp, Function.comp_def] using
        hroStep roQ fun v => .inr (.inr (.inl (some v)))
    · simp only [unifiedNoUsed, realGhostHandler, realFnHandler, realGhostNext, hi, ↓reduceIte,
        PMF.pure_map, PMF.pure_bind]
      exact realUKernel_bind_pure_eq_map F C d k g g id _ rfl rfl rfl rfl (fun _ _ => rfl)
  · simpa only [unifiedNoUsed, realGhostHandler, realFnHandler, realGhostNext, PMF.bind_map,
      PMF.map_comp, Function.comp_def] using hroStep roQ fun v => .inr (.inr (.inr v))

/-! ### Remaining invariant preservation (`realU_keep_*`) -/

private theorem realU_keep_inl_eval_none (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (h1 : (1 : Fin 2) ∉ C) (info inp : List Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    (hp : g.st.1.clientPending = none)
    {r : Option (POPRFOutput F.Desc)}
    {st' : POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)}
    (hm : (r, st') ∈ (realFnHandler F outBits κ C (.inl (1, .eval info inp)) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  have hfn := realFnHandler_inl_eval_none F outBits κ h1 info inp hp g.st.2
  rw [hinv.desc_eq] at hfn; rw [hfn] at hm
  supp_cases hm with ⟨⟨v₁, ro₁⟩, hro₁, r₀, -, -, rfl⟩
  have hinv₁ := realU_keep_ro_hashGroup F outBits κ C d d k inp g hinv hro₁
  obtain ⟨t, rfl, ht0⟩ := stepROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp hro₁
  refine { hinv₁ with
    desc_eq := rfl
    clientCorrupt_pending := fun h => absurd h h1
    pending_inv := fun sess hps => by
      cases hps
      exact ⟨r₀, rfl, t, ht0, by
        dsimp only [extractPOPRFGroupElem]
        simp only [blindWord_ofUnit_encode, Units.smul_def, smul_smul, Units.val_mul]⟩
    honest_resp := fun h01 resp hresp => by
      obtain ⟨_, _, _, _, hp', -⟩ := hinv₁.honest_resp h01 resp hresp
      simp [hp] at hp' }

private theorem realU_keep_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : POPRFInput)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    {r : Option (POPRFOutput F.Desc)}
    {st' : POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)}
    (hm : (r, st') ∈ (realFnHandler F outBits κ C (.inl (i, x)) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  classical
  by_cases hi : i ∈ C
  · simp only [realFnHandler, hi, ↓reduceIte] at hm
    supp_cases hm
    exact hinv
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | publicKey | allow _ | eval _ _ | poll =>
        simp only [realFnHandler, poprfHybridHandle, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact { hinv with serverCorrupt_resp := fun h => absurd h hi }
      | serverEval info inp =>
        rw [realFnHandler_inl_serverEval F outBits κ hi info inp g.st.1 g.st.2, hinv.desc_eq,
          hinv.key_eq] at hm
        rw [PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨⟨v₃, ro₃⟩, hro₃, hm⟩
        obtain ⟨m, rfl, hm0⟩ := stepROFn_hashInfo_mem F outBits κ d g.st.2 hinv.h3_inv info hro₃
        have hinv₃ := realU_keep_ro_hashInfo F outBits κ C d d k info g hinv hro₃
        simp only [extractPOPRFScalar, ZMod.natCast_zmod_val] at hm
        by_cases ht : (k + m == 0) = true
        · supp_cases hm [ht]
          exact hinv₃
        · have hkm : k + m ≠ 0 := fun h => ht (beq_iff_eq.mpr h)
          simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm
          rw [PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨⟨v₁, ro₁⟩, hro₁, hm⟩
          rw [PMF.mem_support_map_iff] at hm
          rcases hm with ⟨⟨v₂, ro₂⟩, hro₂, heq⟩
          cases heq
          have hinv₁ := realU_keep_ro_hashGroup F outBits κ C d d k inp _ hinv₃ hro₁
          obtain ⟨t, rfl, ht0⟩ := stepROFn_hashGroup_mem F outBits κ d ro₃ hinv₃.h1_inv inp hro₁
          have hm1 : realH3Of F d ro₁ info = some m := by
            cases hro' : ro₃ (.hashGroup d inp) with
            | some _ =>
              rw [stepROFn, RandomOracle.answer_of_some _ _ _ _ hro'] at hro₁
              supp_cases hro₁
              exact hm0
            | none =>
              rw [stepROFn, RandomOracle.answer_of_none _ _ _ hro'] at hro₁
              supp_cases hro₁ [poprfROSample, sampleUnitElem] with ⟨_, _, _, hst'⟩
              rw [← hst', realH3Of_update_other F d ro₃ (.hashGroup d inp) (fun _ h => by cases h)
                _]
              exact hm0
          exact realU_keep_ro_hashOut F outBits κ C d k inp info _ false _ hinv₁ hro₂ fun _ =>
            Or.inl ⟨hi, t, m, ht0, hm1, hkm, by
              dsimp only [extractPOPRFGroupElem]
              rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]⟩
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | publicKey | poll | serverEval _ _ | allow _ =>
        simp only [realFnHandler, poprfHybridHandle, hi, h0, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact hinv
      | eval info inp =>
        cases hp : g.st.1.clientPending with
        | some _ =>
          simp only [realFnHandler, poprfHybridHandle, hi, h0, hp, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.pure_map] at hm
          supp_cases hm
          exact hinv
        | none => exact realU_keep_inl_eval_none F outBits κ C d k hi info inp g hinv hp hm

private theorem realU_keep_net_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (info a : List Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    {r : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)}
    {st' : POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)}
    (hm : (r, st') ∈
      (realFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToServer info a)))) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  classical
  by_cases hallow : allowDeliverToServer F C d g.st.1.usedLog g.st.1.allowedLog g.st.1.serverResp
      (g.st.1.clientPending.map fun sess => { info := sess.info, blindedMsg := sess.blindedMsg })
      info a = true
  · obtain ⟨h0, -, -, -, hauth⟩ := allowDeliverToServer_parts hallow
    rw [realFnHandler_net_deliverServer F outBits κ C info a (hinv.desc_eq ▸ hallow) g.st.2,
      hinv.desc_eq, hinv.key_eq] at hm
    rw [PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨v₃, ro₃⟩, hro₃, hm⟩
    obtain ⟨m, rfl, hm0⟩ := stepROFn_hashInfo_mem F outBits κ d g.st.2 hinv.h3_inv info hro₃
    have hinv₃ := realU_keep_ro_hashInfo F outBits κ C d d k info g hinv hro₃
    simp only [extractPOPRFScalar, ZMod.natCast_zmod_val] at hm
    by_cases ht : (k + m == 0) = true
    · supp_cases hm [ht]; exact hinv₃
    · have hkm : k + m ≠ 0 := fun h => ht (beq_iff_eq.mpr h)
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm
      rw [PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨w, -, hm⟩
      rw [PMF.mem_support_map_iff] at hm
      rcases hm with ⟨⟨vC, roC⟩, hroC, heq⟩
      cases heq
      have hinvC := realU_keep_ro_hashChal F outBits κ C d d k _ _ _ _ _ _ hinv₃ hroC
      have hmC : realH3Of F d roC info = some m := by
        cases hro' : ro₃ (.hashChal d _ _ _ _ _) with
        | some _ =>
          rw [stepROFn, RandomOracle.answer_of_some _ _ _ _ hro'] at hroC
          supp_cases hroC; exact hm0
        | none =>
          rw [stepROFn, RandomOracle.answer_of_none _ _ _ hro'] at hroC
          supp_cases hroC [poprfROSample] with ⟨_, _, _, hst'⟩
          rw [← hst', realH3Of_update_other F d ro₃ _ (fun _ h => by cases h) _]; exact hm0
      refine { hinvC with
        desc_eq := rfl
        key_eq := rfl
        serverCorrupt_resp := fun h => absurd h h0
        honest_resp := fun h01 resp hresp => by
          cases hresp
          obtain ⟨-, hbl⟩ := hauth h01.2
          cases hp : g.st.1.clientPending with
          | none => simp [hp] at hbl
          | some sess =>
            rw [hp, Option.map_some, Option.some.injEq] at hbl
            have hinfo : sess.info = info := congrArg POPRFBlindedReq.info hbl
            have haEq : sess.blindedMsg = a := congrArg POPRFBlindedReq.blindedMsg hbl
            obtain ⟨r₀, hr₀, t₀, ht₀, hmsg⟩ := hinvC.pending_inv sess hp
            exact ⟨sess, r₀, t₀, m, rfl, hinfo, hr₀, ht₀, hinfo ▸ hmC, hkm, by
              rw [← haEq, hmsg, F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]⟩ }
  · simp only [realFnHandler, poprfHybridHandle, hinv.desc_eq, hallow, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
    supp_cases hm; exact hinv

private theorem realU_keep_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (b : List Bool) (π : DLEQProof) (g : RealGhost F) (hinv : RealUInv F C d k g)
    {r : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)}
    {st' : POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)}
    (hm : (r, st') ∈
      (realFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToClient b π)))) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  classical
  cases hp : g.st.1.clientPending with
  | none =>
    simp only [realFnHandler, poprfHybridHandle, hp, ProbOracleComp.runWith_pure,
      PMF.pure_map] at hm
    supp_cases hm
    exact hinv
  | some sess =>
    cases hpk : g.st.1.serverPK with
    | none =>
      by_cases hallow : allowDeliverToClient F C d none g.st.1.serverResp sess.info b π = true <;>
        · simp only [realFnHandler, poprfHybridHandle, hp, hpk, hinv.desc_eq, hallow,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
          supp_cases hm
          exact hinv
    | some pk =>
      by_cases hallow : allowDeliverToClient F C d (some pk) g.st.1.serverResp sess.info b π = true
      · obtain ⟨h1, -, hresp_of, hfb, hbnz⟩ := allowDeliverToClient_parts hallow
        obtain ⟨b0, hb0Dec, hb0Ne⟩ := decodeDLogWord_of_isElem_ne_zero F d hfb hbnz
        obtain ⟨r₀, hr₀, t₀, ht₀, -⟩ := hinv.pending_inv sess hp
        rw [realFnHandler_net_deliverClient F outBits κ C b π hp hpk (hinv.desc_eq ▸ hallow)
          g.st.2, hinv.desc_eq] at hm
        rw [PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨⟨v₃, ro₃⟩, hro₃, hm⟩
        obtain ⟨m, rfl, hm0⟩ :=
          stepROFn_hashInfo_mem F outBits κ d g.st.2 hinv.h3_inv sess.info hro₃
        have hinv₃ := realU_keep_ro_hashInfo F outBits κ C d d k sess.info g hinv hro₃
        dsimp only at hm
        rw [show extractPOPRFScalar (some (.scalar m.val)) = m.val from rfl] at hm
        by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
        · supp_cases hm [htw]
          exact hinv₃
        · simp only [htw, Bool.false_eq_true, ↓reduceIte] at hm
          rw [PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨⟨vC, roC⟩, hroC, hm⟩
          have hinvC := realU_keep_ro_hashChal F outBits κ C d d k _ _ _ _ _ _ hinv₃ hroC
          have hkeep13 : realH1Of F d roC sess.input = some t₀ ∧
              realH3Of F d roC sess.info = some m := by
            have ht3 : realH1Of F d ro₃ sess.input = some t₀ := by
              cases hro' : g.st.2 (.hashInfo d sess.info) with
              | some _ =>
                rw [stepROFn, RandomOracle.answer_of_some _ _ _ _ hro'] at hro₃
                supp_cases hro₃
                exact ht₀
              | none =>
                rw [stepROFn, RandomOracle.answer_of_none _ _ _ hro'] at hro₃
                supp_cases hro₃ [poprfROSample] with ⟨_, _, _, hst'⟩
                rw [← hst', realH1Of_update_other F d g.st.2 (.hashInfo d sess.info)
                  (fun _ h => by cases h) _]
                exact ht₀
            cases hro' : ro₃ (.hashChal d _ _ _ _ _) with
            | some _ =>
              rw [stepROFn, RandomOracle.answer_of_some _ _ _ _ hro'] at hroC
              supp_cases hroC
              exact ⟨ht3, hm0⟩
            | none =>
              rw [stepROFn, RandomOracle.answer_of_none _ _ _ hro'] at hroC
              supp_cases hroC [poprfROSample] with ⟨_, _, _, hst'⟩
              rw [← hst', realH1Of_update_other F d ro₃ _ (fun _ h => by cases h) _,
                realH3Of_update_other F d ro₃ _ (fun _ h => by cases h) _]
              exact ⟨ht3, hm0⟩
          by_cases hchk : (extractPOPRFScalar (some vC) == π.challenge) = true
          · simp only [hchk, ↓reduceIte] at hm
            rw [PMF.mem_support_map_iff] at hm
            rcases hm with ⟨⟨v₂, ro₂⟩, hro₂, heq⟩
            cases heq
            have hinv' := realU_keep_ro_hashOut F outBits κ C d k sess.input sess.info
              (unblindWord F d sess.blind b) false _ hinvC hro₂ fun _ => by
                by_cases h0 : (0 : Fin 2) ∈ C
                · right
                  have hbEq : b = F.encode d (b0 • F.generator d) :=
                    encode_of_decodeDLogWord_eq_some hb0Dec
                  have huEq : unblindWord F d sess.blind b =
                      F.encode d ((((r₀⁻¹ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0) •
                        F.generator d) := by
                    rw [hr₀, hbEq, unblindWord_ofUnit_encode, Units.smul_def, smul_smul]
                  have hdecU : decodeDLogWord F d (unblindWord F d sess.blind b) =
                      some ((((r₀⁻¹ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) * b0)) := by
                    rw [huEq]
                    exact decodeDLogWord_encode F d _
                  exact ⟨h0, h1, ⟨_, hdecU, mul_ne_zero (Units.ne_zero _) hb0Ne⟩,
                    by simp [hkeep13.1], by simp [hkeep13.2]⟩
                · left
                  obtain ⟨hkm, hunb⟩ := deliverClient_honest_unblind F C d k _ hinvC hp hr₀
                    hkeep13.1 hkeep13.2 h0 h1 (hresp_of h0)
                  exact ⟨h0, t₀, m, hkeep13.1, hkeep13.2, hkm, hr₀ ▸ hunb⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hinv'
            exact { hinv' with
              desc_eq := rfl
              serverCorrupt_resp := fun h0 => by
                simp only [h0, ↓reduceIte]
                exact hinv'.serverCorrupt_resp h0
              clientCorrupt_pending := fun h => absurd h h1
              pending_inv := fun _ h => (nomatch h)
              honest_resp := fun h01 _ h => by simp [h01.1] at h }
          · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hm
            supp_cases hm
            exact hinvC
      · simp only [realFnHandler, poprfHybridHandle, hp, hpk, hinv.desc_eq, hallow,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact hinv

private theorem realU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : POPRFNetQ)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    {r : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)}
    {st' : POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)}
    (hm : (r, st') ∈ (realFnHandler F outBits κ C (.inr (.inr (.inl netQ))) g.st).support) :
    RealUInv F C d k { g with st := st' } := by
  cases netQ with
  | deliverToServer info a => exact realU_keep_net_deliverServer F outBits κ C d k info a g hinv hm
  | deliverToClient b π => exact realU_keep_net_deliverClient F outBits κ C d k b π g hinv hm
  | readParams | readPK | readBlinded | readResponse =>
    simp only [realFnHandler, poprfHybridHandle, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
    supp_cases hm; exact hinv
  | registerPK pk =>
    by_cases hreg :
        (decide ((0 : Fin 2) ∈ C) && g.st.1.serverPK.isNone && F.isElem (d, pk)) = true
    · have h0 : (0 : Fin 2) ∈ C := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg; exact hreg.1.1
      simp only [realFnHandler, poprfHybridHandle, hinv.desc_eq, hreg, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm
      exact { hinv with desc_eq := rfl, serverPK_honest := fun hn => absurd h0 hn }
    · simp only [realFnHandler, poprfHybridHandle, hinv.desc_eq, hreg, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm; exact hinv

private theorem realU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    (y : POPRFExecSpec F q × RealGhost F)
    (hy : y ∈ (realGhostHandler F outBits κ C d q g).support) :
    RealUInv F C d k y.2 := by
  supp_cases hy [realGhostHandler] with ⟨⟨r, st'⟩, hm, rfl⟩
  have hroKeep : ∀ (roQ : POPRFROQuery F) {v : POPRFROValue}
      {ro' : POPRFROQuery F → Option POPRFROValue},
      (v, ro') ∈ (stepROFn F outBits κ roQ g.st.2).support →
      RealUInv F C d k (realGhostUpdate F C d roQ v (g.st.1, ro') g) := fun roQ {v ro'} hro => by
    cases roQ with
    | hashGroup d' x => exact realU_keep_ro_hashGroup F outBits κ C d d' k x g hinv hro
    | hashInfo d' info => exact realU_keep_ro_hashInfo F outBits κ C d d' k info g hinv hro
    | hashChal d' y b a t1 t2 =>
      exact realU_keep_ro_hashChal F outBits κ C d d' k y b a t1 t2 g hinv hro
    | hashOut x info u =>
      simpa only [↓reduceIte] using
        realU_keep_ro_hashOut F outBits κ C d k x info u true g hinv hro fun h => by cases h
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact realU_keep_inl F outBits κ C d k i x g hinv hm
  · supp_cases hm [realFnHandler]; exact hinv
  · exact realU_keep_net F outBits κ C d k netQ g hinv hm
  · by_cases hi : i ∈ C
    · simp only [realFnHandler, hi, ↓reduceIte] at hm
      supp_cases hm with ⟨⟨v, ro'⟩, hro, hr, hst⟩
      rw [← hr, ← hst]; simp only [realGhostNext, hi, ↓reduceIte]
      exact hroKeep roQ hro
    · simp only [realFnHandler, hi, ↓reduceIte] at hm
      supp_cases hm
      exact hinv
  · simp only [realFnHandler] at hm
    supp_cases hm with ⟨⟨v, ro'⟩, hro, hr, hst⟩
    rw [← hr, ← hst]; simp only [realGhostNext]
    exact hroKeep roQ hro

/-! ### Initial kernel and universal real-side coupling (`eval_realFn_eq_unified`) -/

private theorem realU_init_kernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) :
    let pk₀ : Option (List Bool) :=
      if (0 : Fin 2) ∈ C then none else some (F.encode d (k • F.generator d))
    realUKernel F C d k
      { st := ({ desc := d, key := k.val, serverPK := pk₀ }, fun _ => none) } =
      PMF.pure { committedKey := pk₀ } := by
  intro pk₀
  have h10 : realH1Of F d (fun _ => none) = fun _ => none := rfl
  have h30 : realH3Of F d (fun _ => none) = fun _ => none := rfl
  have hc0 : realHChalOf F d (fun _ => none) = fun _ => none := rfl
  simp only [realUKernel, preH1, preH3, RandomOracle.answerList, h10, h30, PMF.pure_bind,
    PMF.pure_map]
  congr 1
  refine POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_ rfl hc0 ?_ ?_
  · funext q; cases q <;> simp [realToUnified]
  · funext q; cases q <;> simp [realToUnified]
  · funext q; cases q <;> simp [realToUnified]
  · funext ⟨tag, _, _⟩
    cases tag with
    | none => simp [realToUnified]
    | some pk' => cases decodeDLogWord F d pk' <;> simp [realToUnified]

/-- **Universal flagged real execution:** for every `C`, `d`, and `k`, `realFnHandler` has the
exact same output law as `OracleComp.withBadFlag (unifiedStep F outBits κ C d k true)`. -/
theorem eval_realFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (POPRFExecSpec F) α) :
    let pk₀ : Option (List Bool) :=
      if (0 : Fin 2) ∈ C then none else some (F.encode d (k • F.generator d))
    (ProbOracleComp.runWith (realFnHandler F outBits κ C) P
        ({ desc := d, key := k.val, serverPK := pk₀ }, fun _ => none)).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k true))
        P ({ committedKey := pk₀ }, false)).map Prod.fst := by
  intro pk₀
  let g₀ : RealGhost F := { st := ({ desc := d, key := k.val, serverPK := pk₀ }, fun _ => none) }
  let u₀ : POPRFUnifiedState F d := { committedKey := pk₀ }
  have hmain := ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel
    (realFnHandler F outBits κ C) (realGhostHandler F outBits κ C d)
    (unifiedNoUsed F outBits κ C d k) (fun g : RealGhost F => g.st)
    (realUKernel F C d k) (RealUInv F C d k)
    ({ desc := d, key := k.val, serverPK := pk₀ }, fun _ => none) g₀ u₀
    rfl
    { desc_eq := rfl
      key_eq := rfl
      serverPK_honest := fun h0 => by dsimp only [g₀, pk₀]; simp [h0]
      serverCorrupt_resp := fun _ => rfl
      clientCorrupt_pending := fun _ => rfl
      h1_inv := fun _ _ h => (nomatch h)
      h1Other_inv := fun _ _ _ _ h => (nomatch h)
      h3_inv := fun _ _ h => (nomatch h)
      h3Other_inv := fun _ _ _ _ h => (nomatch h)
      hChal_inv := fun _ _ _ _ _ _ h => (nomatch h)
      hChalOther_inv := fun _ _ _ _ _ _ _ _ h => (nomatch h)
      directH2_inv := fun _ _ _ _ h => (nomatch h)
      h2_inv := fun _ _ _ _ h => (nomatch h)
      pending_inv := fun _ h => (nomatch h)
      honest_resp := fun _ _ h => (nomatch h) }
    (fun q g => by
      simp only [realGhostHandler, PMF.map_comp]
      have hid : (fun p : POPRFExecSpec F q × (POPRFProtoState F ×
          (POPRFROQuery F → Option POPRFROValue)) =>
          (p.1, (realGhostNext F C d q p.1 p.2 g).st)) = id := by
        funext ⟨r, st'⟩
        exact Prod.ext rfl (realGhostNext_st F C d q r st' g)
      exact (congrArg (PMF.map · _) hid).trans (PMF.map_id _))
    (fun q g hg r g' hy => realU_keep F outBits κ C d k q g hg (r, g') hy)
    (fun q g hg => realU_step F outBits κ C d k q g hg)
    (realU_init_kernel F C d k)
    P
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (unifiedStep F outBits κ C d k true) (unifiedUnflagged F outBits κ C d k true)
    (fun _ _ => rfl) P u₀ false)
  rw [PMF.map_comp] at hflag
  rw [hmain, ← unifiedUnflagged_true_drop_used F outBits κ C d k P u₀ rfl, ← hflag]
  rfl

end Cslib.Crypto.Protocols.UC.POPRF

end
