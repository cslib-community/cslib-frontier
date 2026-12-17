/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.GapCDHReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict Oracle-PPT Certificate and Asymptotic `C = ∅` Gap-CDH Security for `2HashDH` UC OPRF

Certifies `oprfGapCDHRed` (`GapCDHReduction.lean`) as a uniform strict oracle-PPT Gap-CDH
adversary via `IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth` and
`runWith_lowerWith_eq_of_elemBounded`, and deduces asymptotic `C = ∅` UC indistinguishability
between `oprfReal` and `(foprf, compSim oprfSim A)` under `DecodablePrimeOrderGroupFamily.GapCDH`
in this library's uniform strict-PPT pull-based programmable-RO UC word model.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.isOraclePPTOn_oprfGapCDHRed`: uniform strict oracle-PPT
  efficiency certificate for `oprfGapCDHRed`.
* `Cslib.Crypto.Protocols.UC.OPRF.negligible_sampled_advantage_oprf_empty_of_gapCDH`: asymptotic
  `C = ∅` sampled UC indistinguishability under `DecodablePrimeOrderGroupFamily.GapCDH`.

Original formalization for this library's local pull-based programmable-RO UC word model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### Strict oracle-PPT certificate for `oprfGapCDHRed` -/

private enc_structure encGapRedState : GapRedState where
  allowed : encNat,
  serverUsed : encNat,
  pending : (encOption (encProd encBits encNat)),
  resp : (encOption encBits),
  ready : (encOption encNat),
  h1 : (encList (encProd encBits encNat)),
  h1Other : (encList (encProd (encProd encBits encBits) encBits)),
  h2 : (encList (encProd (encProd encBits encBits) encNat)),
  solution : (encOption encBits),
  table : (encList (encProd encBits encNat))

private theorem isPPTOn_ensureGapH1 (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc} {x : α → List Bool}
    {h1 : α → List (List Bool × ℕ)}
    (hκ : ComputableInPolyTime κ enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encBits)
    (hh1 : ComputableInPolyTime h1 enc (encList (encProd encBits encNat))) :
    IsPPTOn enc (encProd encNat (encList (encProd encBits encNat)))
      (fun a => ensureGapH1 F (κ a) (d a) (x a) (h1 a)) := by
  unfold ensureGapH1
  have _ : IsPPTOn enc encNat (fun a => F.toPrimeOrderGroupFamily.sampleNonzeroExp (κ a) (d a)) :=
    F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp hκ hd
  realize_ppt

private noncomputable def gapWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (a : GapCDHInput F.toPrimeOrderGroupFamily × List Bool)
    (req : (oprfExecWire F descDecoder).Channel × List Bool) (st : GapRedState) :
    FunctionOracleComp Unit (List Bool × GapRedState) :=
  let inp := a.1
  let d := inp.groupParameters
  if !(F.isElem (d, inp.leftPublic) && F.isElem (d, inp.rightPublic)) then
    pure ([], st)
  else
    let I := oprfExecWire F descDecoder
    let q := I.decodeQuery req.1 req.2
    (fun p => (I.reply q p.1, p.2)) <$> oprfGapStep F outBits inp q st

private noncomputable def gapROWordStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (x : GapCDHInput F.toPrimeOrderGroupFamily ×
      ((F.Desc × List Bool) ⊕ (List Bool × List Bool)) × GapRedState) :
    FunctionOracleComp Unit ((List Bool ⊕ ℕ) × GapRedState) :=
  let inp := x.1
  let κ := inp.secParam
  let d := inp.groupParameters
  let st := x.2.2
  match x.2.1 with
  | .inl (d', m) =>
    if F.encDesc d' == F.encDesc d then do
      let (r, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d m st.h1)
      return (.inl (F.smul (d, r, inp.leftPublic)), { st with h1 := h1' })
    else do
      let (w, ho') ← ProbOracleComp.sample (stepH1OtherList F κ d' m st.h1Other)
      return (.inl w, { st with h1Other := ho' })
  | .inr (m, w) =>
    match st.h2.lookup (m, w) with
    | some y => pure (.inr y, st)
    | none => do
      let (r, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d m st.h1)
      let isDH ← queryDDHWord (F.smul (d, r, inp.leftPublic)) w
      let y ← ProbOracleComp.sample (dyadicSample outBits κ)
      let sol := if isDH && F.isElem (d, w) then
          some (F.smul (d, powMod (F.order d) r (F.order d - 2), w))
        else none
      return (.inr y, { st with h1 := h1', h2 := ((m, w), y) :: st.h2, solution := sol })

private theorem isOraclePPTOn_gapWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
        (encFinite (oprfExecWire F descDecoder).Channel) encGapRedState)
      (encProd encBits encGapRedState)
      (fun ⟨a, req, st⟩ => gapWordHandler F descDecoder outBits a req st) := by
  classical
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encDesc d) F.encDesc encBits :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime oprfInputEquiv (oprfInputPort F descDecoder).query
      (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits encUnit)))) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime (oprfOutputEquiv F.Desc).symm
      (encSum F.encDesc encNat) (oprfInputPort F descDecoder).reply :=
    .of_eq fun _ => by simp [oprfInputPort, WordPort.ofEquiv, WordPort.ofDecoder]
  have _ : ComputableInPolyTime oprfNetQEquiv (oprfOwnNetPort F descDecoder).query
      (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit encBits)))) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime (oprfNetREquiv F.Desc).symm
      (encSum F.encDesc (encSum (encOption encBits) encUnit))
      (oprfOwnNetPort F descDecoder).reply :=
    .of_eq fun _ => by simp [oprfOwnNetPort, WordPort.ofEquiv, WordPort.ofDecoder]
  have _ : ComputableInPolyTime (oprfROQueryEquiv F) (oprfROPort F descDecoder).query
      (encSum (encProd F.encDesc encBits) (encProd encBits encBits)) := .of_eq fun _ => rfl
  have _ : ComputableInPolyTime oprfROValueEquiv.symm (encSum encBits encNat)
      (oprfROPort F descDecoder).reply :=
    .of_eq fun _ => by simp [oprfROPort, WordPort.ofEquiv, WordPort.ofDecoder]
  have _ : IsOraclePPTOn
      (encProd (encGapCDHInput F.toPrimeOrderGroupFamily)
        (encProd (encSum (encProd F.encDesc encBits) (encProd encBits encBits)) encGapRedState))
      (encProd (encSum encBits encNat) encGapRedState)
      (gapROWordStep F outBits) := by
    have _ : ∀ {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc}
        {x : α → List Bool} {h1 : α → List (List Bool × ℕ)},
        ComputableInPolyTime κ enc encUnary → ComputableInPolyTime d enc F.encDesc →
        ComputableInPolyTime x enc encBits →
        ComputableInPolyTime h1 enc (encList (encProd encBits encNat)) →
        IsPPTOn enc (encProd encNat (encList (encProd encBits encNat)))
          (fun a => ensureGapH1 F (κ a) (d a) (x a) (h1 a)) := fun hκ hd hx hh1 =>
      isPPTOn_ensureGapH1 F hκ hd hx hh1
    have _ : ∀ {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {d' : α → F.Desc}
        {x : α → List Bool} {ho : α → List ((List Bool × List Bool) × List Bool)},
        ComputableInPolyTime κ enc encUnary → ComputableInPolyTime d' enc F.encDesc →
        ComputableInPolyTime x enc encBits →
        ComputableInPolyTime ho enc (encList (encProd (encProd encBits encBits) encBits)) →
        IsPPTOn enc (encProd encBits (encList (encProd (encProd encBits encBits) encBits)))
          (fun a => stepH1OtherList F (κ a) (d' a) (x a) (ho a)) := fun hκ hd hx hho =>
      isPPTOn_stepH1OtherList F hκ hd hx hho
    have _ := @computableInPolyTime_powMod
    unfold gapROWordStep; realize_ppt
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
      {ch : α → (oprfExecWire F descDecoder).Channel} {w : α → List Bool},
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime ch enc (encFinite (oprfExecWire F descDecoder).Channel) →
      ComputableInPolyTime w enc encBits →
      ComputableInPolyTime (fun a =>
        ((oprfExecWire F descDecoder).reply
          ((oprfExecWire F descDecoder).decodeQuery (ch a) (w a)))
          (oprfDummyReply F (d a) ((oprfExecWire F descDecoder).decodeQuery (ch a) (w a))))
        enc encBits := fun hd hch hw =>
    (computableInPolyTime_oprfDummyReply F descDecoder).comp (hd.prod (hch.prod hw))
  have hMain : IsOraclePPTOn
      (encHandlerCall (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
        (encFinite (oprfExecWire F descDecoder).Channel) encGapRedState)
      (encProd encBits encGapRedState)
      (fun ⟨a, req, st⟩ =>
        let inp := a.1
        let κ := inp.secParam
        let d := inp.groupParameters
        if !(F.isElem (d, inp.leftPublic) && F.isElem (d, inp.rightPublic)) then
          pure ([], st)
        else if st.solution.isSome then
          let I := oprfExecWire F descDecoder
          let q := I.decodeQuery req.1 req.2
          pure (I.reply q (oprfDummyReply F d q), st)
        else if req.1 = oprfPartyCh F descDecoder then
          let pq := (oprfPartyPort F descDecoder).queryDecoder.decode req.2
          if pq.1 = 0 then match oprfInputEquiv pq.2 with
            | .inl () =>
              pure ((oprfPartyPort F descDecoder).reply
                (some ((oprfOutputEquiv F.Desc).symm (.inl d))), st)
            | .inr (.inl msg) => do
              let (_, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d msg st.h1)
              let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ msg st.table)
              return ((oprfPartyPort F descDecoder).reply
                (some ((oprfOutputEquiv F.Desc).symm (.inr y))),
                { st with h1 := h1', table := tab' })
            | .inr (.inr (.inl ())) =>
              pure ((oprfPartyPort F descDecoder).reply none, { st with allowed := st.allowed + 1 })
            | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr ()))) =>
              pure ((oprfPartyPort F descDecoder).reply none, st)
          else match oprfInputEquiv pq.2 with
            | .inl () =>
              pure ((oprfPartyPort F descDecoder).reply
                (some ((oprfOutputEquiv F.Desc).symm (.inl d))), st)
            | .inr (.inr (.inr (.inl msg))) => match st.pending with
              | none => do
                let (_, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d msg st.h1)
                let rSim ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d)
                return ((oprfPartyPort F descDecoder).reply none,
                  { st with h1 := h1', pending := some (msg, rSim), ready := none })
              | some _ => pure ((oprfPartyPort F descDecoder).reply none, st)
            | .inr (.inr (.inr (.inr ()))) =>
              pure ((oprfPartyPort F descDecoder).reply
                (st.ready.map fun y => (oprfOutputEquiv F.Desc).symm (.inr y)), st)
            | .inr (.inl _) | .inr (.inr (.inl ())) =>
              pure ((oprfPartyPort F descDecoder).reply none, st)
        else
          match (oprfRealNetPort F descDecoder).queryDecoder.decode req.2 with
          | .inl _ => pure ((oprfRealNetPort F descDecoder).reply (.inl none), st)
          | .inr (.inl netQ) => match oprfNetQEquiv netQ with
            | .inl () =>
              pure ((oprfRealNetPort F descDecoder).reply
                (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inl d)))), st)
            | .inr (.inl ()) =>
              pure ((oprfRealNetPort F descDecoder).reply
                (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inl
                  (st.pending.map fun p => F.smul (d, p.2, F.encode d (F.generator d)))))))), st)
            | .inr (.inr (.inr (.inl ()))) =>
              pure ((oprfRealNetPort F descDecoder).reply
                (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inl st.resp))))), st)
            | .inr (.inr (.inl msg)) => match st.pending with
              | some (_, rSim) =>
                let blinded := F.smul (d, rSim, F.encode d (F.generator d))
                if decide (st.serverUsed < st.allowed) &&
                    (st.resp.isNone && (some blinded == some msg)) && F.isElem (d, msg) then
                  pure ((oprfRealNetPort F descDecoder).reply
                    (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))),
                    { st with resp := some (F.smul (d, rSim, inp.rightPublic)),
                              serverUsed := st.serverUsed + 1 })
                else
                  pure ((oprfRealNetPort F descDecoder).reply
                    (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))), st)
              | none =>
                pure ((oprfRealNetPort F descDecoder).reply
                  (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))), st)
            | .inr (.inr (.inr (.inr msg))) => match st.pending with
              | none =>
                pure ((oprfRealNetPort F descDecoder).reply
                  (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))), st)
              | some (m, _) =>
                if (st.resp == some msg) && F.isElem (d, msg) then do
                  let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ m st.table)
                  return ((oprfRealNetPort F descDecoder).reply
                    (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))),
                    { st with pending := none, resp := none, ready := some y, table := tab' })
                else
                  pure ((oprfRealNetPort F descDecoder).reply
                    (.inr (.inl ((oprfNetREquiv F.Desc).symm (.inr (.inr ()))))), st)
          | .inr (.inr (.inl _)) =>
            pure ((oprfRealNetPort F descDecoder).reply (.inr (.inr (.inl none))), st)
          | .inr (.inr (.inr roQ)) => do
            let (v, st') ← gapROWordStep F outBits (inp, oprfROQueryEquiv F roQ, st)
            return ((oprfRealNetPort F descDecoder).reply
              (.inr (.inr (.inr (oprfROValueEquiv.symm v)))), st')) := by
    have _ : ∀ {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc}
        {x : α → List Bool} {h1 : α → List (List Bool × ℕ)},
        ComputableInPolyTime κ enc encUnary → ComputableInPolyTime d enc F.encDesc →
        ComputableInPolyTime x enc encBits →
        ComputableInPolyTime h1 enc (encList (encProd encBits encNat)) →
        IsPPTOn enc (encProd encNat (encList (encProd encBits encNat)))
          (fun a => ensureGapH1 F (κ a) (d a) (x a) (h1 a)) := fun hκ hd hx hh1 =>
      isPPTOn_ensureGapH1 F hκ hd hx hh1
    have _ : ∀ {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {x : α → List Bool}
        {tab : α → List (List Bool × ℕ)},
        ComputableInPolyTime κ enc encUnary → ComputableInPolyTime x enc encBits →
        ComputableInPolyTime tab enc (encList (encProd encBits encNat)) →
        IsPPTOn enc (encProd encNat (encList (encProd encBits encNat)))
          (fun a => stepTableList outBits (κ a) (x a) (tab a)) := fun hκ hx htab =>
      isPPTOn_stepTableList houtBits hκ hx htab
    have _ : ∀ {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc},
        ComputableInPolyTime κ enc encUnary → ComputableInPolyTime d enc F.encDesc →
        IsPPTOn enc encNat (fun a => F.toPrimeOrderGroupFamily.sampleNonzeroExp (κ a) (d a)) :=
      fun hκ hd => F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp hκ hd
    realize_ppt [encHandlerCall, oprfPartyPort, oprfRealNetPort, WordPort.sum, WordPort.party]
  refine hMain.congr fun ⟨a, ⟨ch, req⟩, st⟩ ExtState oracle ext => ?_
  dsimp only [gapWordHandler]
  by_cases hguard : (!(F.isElem (a.1.groupParameters, a.1.leftPublic) &&
      F.isElem (a.1.groupParameters, a.1.rightPublic))) = true
  · simp only [hguard, ↓reduceIte]
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    by_cases hsol : st.solution.isSome = true
    · simp only [hsol, ↓reduceIte, oprfGapStep, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
    · simp only [hsol, Bool.false_eq_true, ↓reduceIte]
      rcases oprfExecWire_channel_eq F descDecoder ch with rfl | rfl
      · rw [ite_eq_left rfl]
        change ProbOracleComp.runWith oracle _ ext =
          ProbOracleComp.runWith oracle
            ((fun p => ((oprfPartyPort F descDecoder).reply p.1, p.2)) <$>
              oprfGapStep F outBits a.1
                (.inl ((oprfPartyPort F descDecoder).queryDecoder.decode req)) st) ext
        rcases hpq : (oprfPartyPort F descDecoder).queryDecoder.decode req with ⟨i, inp⟩
        dsimp only [oprfGapStep]; rw [ite_eq_right hsol]
        split_ifs
        · cases inp with
          | serverEval msg =>
            simp only [oprfInputEquiv, oprfOutputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.map_bind,
              PMF.pure_map, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
          | _ =>
            simp only [oprfInputEquiv, oprfOutputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
              id_eq]
        · cases inp with
          | eval msg =>
            cases st.pending with
            | some _ =>
              simp only [oprfInputEquiv, Equiv.coe_fn_mk, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
            | none =>
              simp only [oprfInputEquiv, Equiv.coe_fn_mk, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.bind_map,
                Function.comp_def, Prod.map, id_eq]
          | poll =>
            cases st.ready <;>
              simp only [oprfInputEquiv, oprfOutputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                Option.map_none, Option.map_some, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
          | _ =>
            simp only [oprfInputEquiv, oprfOutputEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
              id_eq]
      · rw [ite_eq_right (oprfNetCh_ne_partyCh F descDecoder)]
        change ProbOracleComp.runWith oracle _ ext =
          ProbOracleComp.runWith oracle
            ((fun p => ((oprfRealNetPort F descDecoder).reply p.1, p.2)) <$>
              oprfGapStep F outBits a.1
                (.inr ((oprfRealNetPort F descDecoder).queryDecoder.decode req)) st) ext
        rcases hnet : (oprfRealNetPort F descDecoder).queryDecoder.decode req with
          _ | (nq | (_ | roQ))
        · simp only [oprfGapStep, hsol, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
        · dsimp only [oprfGapStep]; rw [ite_eq_right hsol]
          cases nq with
          | readParams | readBlinded | readResponse =>
            simp only [oprfNetQEquiv, oprfNetREquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
              id_eq]
          | deliverToServer msg =>
            cases st.pending with
            | none =>
              simp only [oprfNetQEquiv, oprfNetREquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
                id_eq]
            | some p =>
              simp only [oprfNetQEquiv, oprfNetREquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                allowDeliverToServer, Finset.notMem_empty, not_false_eq_true, decide_true,
                Bool.true_and, ↓reduceIte]
              split_ifs <;>
                simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map,
                  Prod.map, id_eq]
          | deliverToClient msg =>
            cases st.pending with
            | none =>
              simp only [oprfNetQEquiv, oprfNetREquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
                id_eq]
            | some p =>
              simp only [oprfNetQEquiv, oprfNetREquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                allowDeliverToClient, Finset.notMem_empty, not_false_eq_true, decide_true,
                Bool.true_and, ↓reduceIte]
              split_ifs
              · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
                  ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.map_bind,
                  PMF.pure_map, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
              · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map,
                  Prod.map, id_eq]
        · simp only [oprfGapStep, hsol, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
        · dsimp only [oprfGapStep]; rw [ite_eq_right hsol]
          cases roQ with
          | hashGroup d' x =>
            simp only [oprfROQueryEquiv, Equiv.coe_fn_mk, gapROWordStep, oprfGapROStep]
            split_ifs <;>
              simp only [oprfROValueEquiv, Equiv.coe_fn_symm_mk, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
                PMF.pure_map, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
          | hashOut x w =>
            simp only [oprfROQueryEquiv, Equiv.coe_fn_mk, gapROWordStep, oprfGapROStep]
            cases st.h2.lookup (x, w) with
            | some y =>
              simp only [oprfROValueEquiv, Equiv.coe_fn_symm_mk, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
                PMF.pure_map, Prod.map, id_eq]
            | none =>
              simp only [oprfROValueEquiv, Equiv.coe_fn_symm_mk, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
                PMF.pure_map, PMF.bind_map, Function.comp_def, Prod.map, id_eq]

private noncomputable def gapGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (a : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) (req : List Bool) : ℕ :=
  let d := a.1.groupParameters
  let κ := a.1.secParam
  let L := oprfPartyReqPayloadLen F descDecoder req + oprfNetReqPayloadLen F descDecoder req
  32 * L + 16 * (encNat (F.order d)).length + 16 * F.elemLenBound d + 16 * outBits κ + 128

private theorem polyBounded_gapGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary) :
    PolyBounded
      (fun pair : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
        (encProd (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encBits pair).length)
      (fun pair => gapGrowth F descDecoder outBits pair.1 pair.2) := by
  let EP := encProd (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encBits
  have hc : ComputableInPolyTime
      (fun pair : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
        gapGrowth F descDecoder outBits pair.1 pair.2) EP encUnary := by
    have hsnd : ComputableInPolyTime
        (fun pair : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool => pair.2)
        EP encBits := .snd' .id'
    have h1 := (computableInPolyTime_oprfPartyReqPayloadLen F descDecoder).comp hsnd
    have h2 := (computableInPolyTime_oprfNetReqPayloadLen F descDecoder).comp hsnd
    have hd : ComputableInPolyTime
        (fun pair : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
          pair.1.1.groupParameters) EP F.encDesc := by fun_prop
    have hκ : ComputableInPolyTime
        (fun pair : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
          pair.1.1.secParam) EP encUnary := by fun_prop
    have hord : ComputableInPolyTime
        (fun pair : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
          (encNat (F.order pair.1.1.groupParameters)).length) EP encUnary :=
      (ComputableInPolyTime.encoding_length encNat).comp (F.computableInPolyTime_order.comp hd)
    have hB := F.computableInPolyTime_elemLenBound hd
    have ho := houtBits.comp hκ
    dsimp only [gapGrowth]
    fun_prop
  simpa only [encUnary_apply, List.length_replicate] using hc.polyBounded_length

private noncomputable def oprfExecPayloadLen (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → ℕ
  | .inl (_, .serverEval m) => m.length
  | .inl (_, .eval m) => m.length
  | .inr (.inr (.inr (.inl (_, .hashGroup d' x)))) =>
      (F.encDesc d').length + x.length + F.elemLenBound d'
  | .inr (.inr (.inr (.inr (.hashGroup d' x)))) =>
      (F.encDesc d').length + x.length + F.elemLenBound d'
  | .inr (.inr (.inr (.inl (_, .hashOut x u)))) => x.length + u.length
  | .inr (.inr (.inr (.inr (.hashOut x u)))) => x.length + u.length
  | _ => 0

private theorem oprfExecPayloadLen_decodeQuery_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (ch : (oprfExecWire F descDecoder).Channel) (w : List Bool) :
    oprfExecPayloadLen F ((oprfExecWire F descDecoder).decodeQuery ch w) ≤
      oprfPartyReqPayloadLen F descDecoder w + oprfNetReqPayloadLen F descDecoder w := by
  rcases oprfExecWire_channel_eq F descDecoder ch with rfl | rfl
  · change oprfExecPayloadLen F (.inl ((oprfPartyPort F descDecoder).queryDecoder.decode w)) ≤ _
    dsimp only [oprfPartyReqPayloadLen]
    cases (oprfPartyPort F descDecoder).queryDecoder.decode w; rename_i _ x
    cases x <;> simp [oprfExecPayloadLen]
  · change oprfExecPayloadLen F (.inr ((oprfRealNetPort F descDecoder).queryDecoder.decode w)) ≤ _
    dsimp only [oprfNetReqPayloadLen]
    rcases (oprfRealNetPort F descDecoder).queryDecoder.decode w with
      _ | (_ | (⟨_, roQ⟩ | roQ))
    · simp [oprfExecPayloadLen]
    · simp [oprfExecPayloadLen]
    · cases roQ <;> simp [oprfExecPayloadLen]
    · cases roQ <;> simp [oprfExecPayloadLen]

private theorem oprfGapStep_state_preserve (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (hlr : F.isElem (inp.groupParameters, inp.leftPublic) = true ∧
      F.isElem (inp.groupParameters, inp.rightPublic) = true)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : GapRedState)
    (hst : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits inp.secParam)
    {ExtState : Type} (oracle : Unit × List Bool → StateT ExtState PMF (List Bool))
    (ext : ExtState) {x : (OPRFExecSpec F q × GapRedState) × ExtState}
    (hstep : x ∈ (ProbOracleComp.runWith oracle (oprfGapStep F outBits inp q st) ext).support) :
    (∀ x' y', (x', y') ∈ x.1.2.table → (encNat y').length ≤ outBits inp.secParam) ∧
      (encGapRedState x.1.2).length ≤
        (encGapRedState st).length +
          (32 * oprfExecPayloadLen F q + 16 * (encNat (F.order inp.groupParameters)).length +
            16 * F.elemLenBound inp.groupParameters + 16 * outBits inp.secParam + 128) := by
  set d := inp.groupParameters
  set κ := inp.secParam
  simp only [oprfGapStep] at hstep
  split_ifs at hstep
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
    subst hstep
    exact ⟨hst, Nat.le_add_right _ _⟩
  · have hlen_ensure : ∀ (m : List Bool) (r : ℕ) (h1' : List (List Bool × ℕ)),
        (r, h1') ∈ (ensureGapH1 F κ d m st.h1).eval.support →
        (encList (encProd encBits encNat) h1').length ≤
          (encList (encProd encBits encNat) st.h1).length +
            4 * m.length + 2 * (encNat (F.order d)).length + 8 := by
      intro m r h1' hm
      simp only [ensureGapH1] at hm
      cases hlu : st.h1.lookup m with
      | some r₀ =>
        simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        omega
      | none =>
        simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨r₀, hr₀, rfl, rfl⟩
        have hrl : (encNat r).length ≤ (encNat (F.order d)).length :=
          length_encNat_le_of_le (Nat.le_of_lt
            (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hr₀).2)
        enc_len
    have hlen_tab : ∀ (m : List Bool) (y : ℕ) (tab' : List (List Bool × ℕ)),
        (y, tab') ∈ (stepTableList outBits κ m st.table).eval.support →
        (encNat y).length ≤ outBits κ ∧
        (∀ x' y', (x', y') ∈ tab' → (encNat y').length ≤ outBits κ) ∧
        (encList (encProd encBits encNat) tab').length ≤
          (encList (encProd encBits encNat) st.table).length +
            4 * m.length + 2 * outBits κ + 8 := by
      intro m y tab' hm
      obtain ⟨hy, htab'⟩ := mem_support_stepTableList_fits hst hm
      refine ⟨hy, htab', ?_⟩
      simp only [stepTableList] at hm
      cases hlu : st.table.lookup m with
      | some y₀ =>
        simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        omega
      | none =>
        simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨y₀, hy₀, rfl, rfl⟩
        have hyl := mem_support_dyadicSample_length outBits κ hy₀
        enc_len
    rcases q with ⟨i, xq⟩ | (_ | (netQ | (_ | roQ)))
    · dsimp only at hstep
      split_ifs at hstep
      · cases xq with
        | allow =>
          simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
          subst hstep
          have hsucc := length_encNat_succ_le st.allowed
          exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
        | serverEval msg =>
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
          rcases hstep with ⟨⟨r, h1'⟩, hr, ⟨y, tab'⟩, htab, rfl⟩
          have hh1 := hlen_ensure msg r h1' hr
          obtain ⟨_, htabInv, htabL⟩ := hlen_tab msg y tab' htab
          exact ⟨htabInv, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
        | _ =>
          simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
          subst hstep
          exact ⟨hst, Nat.le_add_right _ _⟩
      · cases xq with
        | eval msg =>
          cases hp : st.pending with
          | some _ =>
            simp only [hp, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
            subst hstep
            exact ⟨hst, Nat.le_add_right _ _⟩
          | none =>
            simp only [hp, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
            rcases hstep with ⟨⟨r, h1'⟩, hr, rSim, hrSim, rfl⟩
            have hh1 := hlen_ensure msg r h1' hr
            have hrSimL : (encNat rSim).length ≤ (encNat (F.order d)).length :=
              length_encNat_le_of_le (Nat.le_of_lt
                (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hrSim).2)
            exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen, hp]⟩
        | _ =>
          simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
          subst hstep
          exact ⟨hst, Nat.le_add_right _ _⟩
    · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
      subst hstep
      exact ⟨hst, Nat.le_add_right _ _⟩
    · cases netQ with
      | deliverToServer msg =>
        cases hp : st.pending with
        | none =>
          simp only [hp, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
          subst hstep
          exact ⟨hst, Nat.le_add_right _ _⟩
        | some p =>
          simp only [hp] at hstep
          split_ifs at hstep
          · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
            subst hstep
            have hsucc := length_encNat_succ_le st.serverUsed
            have hrl : (F.smul (inp.groupParameters, p.2, inp.rightPublic)).length ≤
                F.elemLenBound d :=
              length_smul_le_elemLenBound_of_isElem F (a := p.2) hlr.2
            exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen, hp]⟩
          · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
            subst hstep
            exact ⟨hst, Nat.le_add_right _ _⟩
      | deliverToClient msg =>
        cases hp : st.pending with
        | none =>
          simp only [hp, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
          subst hstep
          exact ⟨hst, Nat.le_add_right _ _⟩
        | some p =>
          simp only [hp] at hstep
          split_ifs at hstep
          · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
            rcases hstep with ⟨⟨y, tab'⟩, htab, rfl⟩
            obtain ⟨hy, htabInv, htabL⟩ := hlen_tab p.1 y tab' htab
            have hpend : 2 * p.1.length ≤
                (encOption (encProd encBits encNat) st.pending).length := by
              rw [hp]
              enc_len
            exact ⟨htabInv, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
          · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
            subst hstep
            exact ⟨hst, Nat.le_add_right _ _⟩
      | _ =>
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
        subst hstep
        exact ⟨hst, Nat.le_add_right _ _⟩
    · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hstep
      subst hstep
      exact ⟨hst, Nat.le_add_right _ _⟩
    · rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hstep
      rcases hstep with ⟨⟨⟨v, st''⟩, ext1⟩, hro, hpure⟩
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hpure
      subst hpure
      cases roQ with
      | hashGroup d' x =>
        simp only [oprfGapROStep] at hro
        split_ifs at hro
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hro
          rcases hro with ⟨⟨r, h1'⟩, hr, heq'⟩
          cases heq'
          have hh1 := hlen_ensure x r h1' hr
          exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hro
          rcases hro with ⟨⟨w, ho'⟩, hho, heq'⟩
          cases heq'
          have hhoL : (encList (encProd (encProd encBits encBits) encBits) ho').length ≤
              (encList (encProd (encProd encBits encBits) encBits) st.h1Other).length +
                8 * (F.encDesc d').length + 4 * x.length + 2 * F.elemLenBound d' + 12 := by
            simp only [stepH1OtherList] at hho
            cases hlu : st.h1Other.lookup (F.encDesc d', x) with
            | some w₀ =>
              simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hho
              rcases hho with ⟨rfl, rfl⟩
              omega
            | none =>
              simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hho
              rcases hho with ⟨r₀, -, rfl, rfl⟩
              have hwl := F.length_smul_encode_le_elemLenBound d' r₀ (F.generator d')
              enc_len
          exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩
      | hashOut x w =>
        simp only [oprfGapROStep] at hro
        cases hlu : st.h2.lookup (x, w) with
        | some y =>
          simp only [hlu, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hro
          cases hro
          exact ⟨hst, Nat.le_add_right _ _⟩
        | none =>
          simp only [hlu, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hro
          rcases hro with ⟨⟨r, h1'⟩, hr, ⟨isDH, ext3⟩, -, y, hy, heq'⟩
          cases heq'
          have hh1 := hlen_ensure x r h1' hr
          have hyl := mem_support_dyadicSample_length outBits κ hy
          have hsolL : (encOption encBits (if isDH && F.isElem (inp.groupParameters, w) then
                some (F.smul (inp.groupParameters,
                  powMod (F.order inp.groupParameters) r (F.order inp.groupParameters - 2), w))
                else none)).length ≤
              F.elemLenBound d + 4 := by
            by_cases hcond : (isDH && F.isElem (inp.groupParameters, w)) = true
            · simp only [hcond, ↓reduceIte]
              have hwl : (F.smul (inp.groupParameters,
                  powMod (F.order inp.groupParameters) r (F.order inp.groupParameters - 2),
                  w)).length ≤ F.elemLenBound d :=
                length_smul_le_elemLenBound_of_isElem F
                  (a := powMod (F.order inp.groupParameters) r (F.order inp.groupParameters - 2))
                  ((Bool.and_eq_true _ _).mp hcond).2
              enc_len
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              enc_len
          exact ⟨hst, by enc_len [encGapRedState_apply, oprfExecPayloadLen]⟩

private theorem gapWordHandler_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (a : GapCDHInput F.toPrimeOrderGroupFamily × List Bool)
    (req : (oprfExecWire F descDecoder).Channel × List Bool) (st : GapRedState)
    (hst : ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits a.1.secParam)
    (result : List Bool × GapRedState)
    (hres : result ∈ OracleComp.support (gapWordHandler F descDecoder outBits a req st)) :
    (∀ x y, (x, y) ∈ result.2.table → (encNat y).length ≤ outBits a.1.secParam) ∧
      (encGapRedState result.2).length ≤
        (encGapRedState st).length + gapGrowth F descDecoder outBits a req.2 := by
  obtain ⟨ExtState, oracle, ext, ext', hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hres
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
  dsimp only [gapWordHandler] at hrun
  split_ifs at hrun with hguard
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hrun
    cases hrun; exact ⟨hst, Nat.le_add_right _ _⟩
  · have hlr : F.isElem (a.1.groupParameters, a.1.leftPublic) = true ∧
        F.isElem (a.1.groupParameters, a.1.rightPublic) = true := by
      simpa [Bool.not_eq_true, Bool.and_eq_true] using hguard
    rw [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hrun
    rcases hrun with ⟨⟨⟨rep, st'⟩, ext''⟩, hstep, heq⟩
    have hst' : st' = result.2 := congrArg (fun p => p.1.2) heq
    subst hst'
    obtain ⟨htab, hlen⟩ := oprfGapStep_state_preserve F outBits a.1 hlr
      ((oprfExecWire F descDecoder).decodeQuery req.1 req.2) st hst oracle ext hstep
    have hplen := oprfExecPayloadLen_decodeQuery_le F descDecoder req.1 req.2
    exact ⟨htab, hlen.trans (by dsimp only [gapGrowth]; omega)⟩

/-- Uniform strict oracle-PPT efficiency certificate for `oprfGapCDHRed` under an absorbed
strict-PPT environment `(absorbAdversary ∅ A Z).IsPPT`, PPT auxiliary-input sampler `draw`,
polynomial-time `outBits`, and `OPRFElemBoundedAt` off-group element cap `elemCap`. -/
theorem isOraclePPTOn_oprfGapCDHRed (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hboundCap : ∀ κ d, F.elemLenBound d ≤ elemCap κ d)
    (hZ' : (absorbAdversary ∅ A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (hdraw : IsPPTOn encUnary encBits draw)
    (helem : ∀ κ (d : F.Desc) z, z ∈ (draw κ).eval.support →
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary ∅ A Z κ z)) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (oprfGapCDHRed F outBits A Z draw) := by
  let I := oprfExecWire F descDecoder
  let prepare : GapCDHInput F.toPrimeOrderGroupFamily × List Bool → EnvParam := fun a =>
    ⟨a.1.secParam, oprfReplyCap F outBits elemCap a.1.secParam a.1.groupParameters, a.2⟩
  have hprepare : ComputableInPolyTime prepare
      (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encEnvParam := by
    have hkd : ComputableInPolyTime
        (fun a : GapCDHInput F.toPrimeOrderGroupFamily × List Bool =>
          (a.1.secParam, a.1.groupParameters))
        (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
        (encProd encUnary F.encDesc) := by fun_prop
    have hcap : ComputableInPolyTime
        (fun a : GapCDHInput F.toPrimeOrderGroupFamily × List Bool =>
          oprfReplyCap F outBits elemCap a.1.secParam a.1.groupParameters)
        (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encUnary :=
      (computableInPolyTime_oprfReplyCap F outBits elemCap houtBits helemCap).comp hkd
    dsimp only [prepare]; fun_prop
  have hsub : IsOraclePPTOn (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
      (encProd encBool encGapRedState)
      (fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (gapWordHandler F descDecoder outBits a))
          ((absorbAdversary ∅ A Z a.1.secParam a.2).lowerWith I
            (oprfReplyCap F outBits elemCap a.1.secParam a.1.groupParameters))).run {}) :=
    hZ'.run_interpret_preprocess_open_of_bounded_growth
      (operationEncoding := encFinite I.Channel) (stateEncoding := encGapRedState)
      hprepare (isOraclePPTOn_gapWordHandler F descDecoder outBits houtBits)
      (.const ({} : GapRedState))
      (fun a st => ∀ x y, (x, y) ∈ st.table → (encNat y).length ≤ outBits a.1.secParam)
      (fun _ _ _ h => by simp at h)
      (polyBounded_gapGrowth F descDecoder outBits houtBits)
      (gapWordHandler_preserve F descDecoder outBits)
  have hLowered : IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (fun inp =>
        let d := inp.groupParameters
        if !(F.isElem (d, inp.leftPublic) && F.isElem (d, inp.rightPublic)) then
          pure []
        else if inp.leftPublic == F.encode d 0 then
          pure (F.encode d 0)
        else do
          let z ← ProbOracleComp.sample (draw inp.secParam)
          let res ← (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (gapWordHandler F descDecoder outBits (inp, z)))
            ((absorbAdversary ∅ A Z inp.secParam z).lowerWith I
              (oprfReplyCap F outBits elemCap inp.secParam d))).run {}
          return res.2.solution.getD []) := by
    have _ : ComputableInPolyTime
        (fun inp : GapCDHInput F.toPrimeOrderGroupFamily => F.encode inp.groupParameters 0)
        (encGapCDHInput F.toPrimeOrderGroupFamily) encBits :=
      computableInPolyTime_encode_zero F (by fun_prop)
    realize_ppt
  refine hLowered.congr fun inp ExtState oracle ext => ?_
  dsimp only [oprfGapCDHRed]
  split_ifs with hguard h0
  · rfl
  · rfl
  · have hlr : F.isElem (inp.groupParameters, inp.leftPublic) = true ∧
        F.isElem (inp.groupParameters, inp.rightPublic) = true := by
      simpa [Bool.not_eq_true, Bool.and_eq_true] using hguard
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun z hz => ?_
    let stepO : (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
        StateT (GapRedState × ExtState) PMF (OPRFExecSpec F q) :=
      fun q state =>
        (ProbOracleComp.runWith oracle (oprfGapStep F outBits inp q state.1) state.2).map
          fun ⟨⟨r, st'⟩, ext'⟩ => (r, (st', ext'))
    have hL : ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (gapWordHandler F descDecoder outBits (inp, z)))
          ((absorbAdversary ∅ A Z inp.secParam z).lowerWith I
            (oprfReplyCap F outBits elemCap inp.secParam inp.groupParameters))).run {}) ext =
        (ProbOracleComp.runWith (I.encodeOracle stepO)
          ((absorbAdversary ∅ A Z inp.secParam z).lowerWith I
            (oprfReplyCap F outBits elemCap inp.secParam inp.groupParameters)) ({}, ext)).map
          fun ⟨a, b, c⟩ => ((a, b), c) := by
      rw [ProbOracleComp.runWith_run_interpret]
      refine congrArg (PMF.map _) (congrArg (fun h => ProbOracleComp.runWith h _ _) ?_)
      funext ⟨ch, w⟩ ⟨st, e⟩
      rw [WordInterface.encodeOracle_apply]
      dsimp only [StateT.run, gapWordHandler, stepO]
      rw [ite_eq_right hguard, ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
      rfl
    have hR : ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (oprfGapStep F outBits inp))
          (absorbAdversary ∅ A Z inp.secParam z)).run {}) ext =
        (ProbOracleComp.runWith stepO (absorbAdversary ∅ A Z inp.secParam z) ({}, ext)).map
          fun ⟨a, b, c⟩ => ((a, b), c) :=
      ProbOracleComp.runWith_run_interpret _ _ _ _ _
    have heq := runWith_lowerWith_eq_of_elemBounded descDecoder outBits elemCap
      inp.secParam inp.groupParameters stepO
      (fun state => GapReplyInv F outBits inp.secParam (elemCap inp.secParam inp.groupParameters)
        state.1)
      (fun q state hst hq x hx => by
        simp only [stepO, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨⟨⟨rep, st'⟩, ext'⟩, hy, rfl⟩
        exact gapStep_support_replyFits (hboundCap inp.secParam inp.groupParameters)
          hlr.1 hlr.2 q state.1 hst hq oracle state.2 hy)
      (helem inp.secParam inp.groupParameters z hz) ({}, ext)
      (gapReplyInv_empty F outBits inp.secParam _)
    rw [hL, hR, heq]

/-! ### Asymptotic `C = ∅` UC security under `GapCDH` -/

/-- Under `DecodablePrimeOrderGroupFamily.GapCDH`, `oprfReal` and `(foprf, compSim oprfSim A)`
have negligible sampled distinguishing advantage when `C = ∅` (both parties honest), in this
library's uniform strict-PPT pull-based programmable-RO UC word model. -/
theorem negligible_sampled_advantage_oprf_empty_of_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hgap : F.GapCDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hboundCap : ∀ κ d, F.elemLenBound d ≤ elemCap κ d)
    (hZ' : (absorbAdversary ∅ A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (helem : ∀ κ (d : F.Desc) z, z ∈ (draw κ).eval.support →
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary ∅ A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (oprfReal F gen outBits) A ∅ Z) draw κ)
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) ∅ Z) draw κ) := by
  obtain ⟨Q, hQpoly, hQ⟩ := exists_poly_queryBound_lowerWith F descDecoder gen outBits elemCap
    A Z draw ∅ hgen hdraw houtBits helemCap hZ'
  have hredPPT := isOraclePPTOn_oprfGapCDHRed F descDecoder outBits elemCap A Z draw
    houtBits helemCap hboundCap hZ' hdraw helem
  have hnegRed : Negligible fun κ =>
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (oprfGapCDHRed F outBits A Z draw) κ) := hgap _ hredPPT
  have hnegErr : Negligible fun κ => (2 * Q κ : ℝ≥0) / 2 ^ κ := by
    have h2Q : PolynomiallyBounded (fun κ => 2 * Q κ) := by fun_prop
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2Q.negligible_div_two_pow
  exact negligible_of_le (hnegRed.add hnegErr) fun κ =>
    advantage_oprf_sampled_empty_le_gapCDH F descDecoder gen outBits elemCap A Z draw κ (Q κ)
      (fun d _ => hboundCap κ d) (fun d _ z hz => helem κ d z hz) (fun d hd z hz => hQ κ d z hd hz)

end Cslib.Crypto.Protocols.UC.OPRF

end
