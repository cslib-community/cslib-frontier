/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificates for `hComMulHybridWord`

Internal proof-support module (privately imported by `AuthGMWFromHComAnd.HComMulProtocolWord`,
#1212). Certifies `hComMulPartyHandleWord`, `hComMulNetP0Word`, `hComMulNetP1Word`, and
`hComMulNetHandleWord` as uniform strict oracle PPT over
`hetMultiPartyInterface hcomMulSubPartyPort`, using named context records (`MulPartyCtx`,
`MulNetCtx`) and `IsOraclePPTOn.finite_cases` over constructor tags.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.encMulPartyCall`, `encMulPartyOut`,
  `encMulNetCall`, `encMulNetOut`: named handler input/output encodings.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.oppt_hComMulPartyHandleWord`: uniform strict
  oracle-PPT certificate for `hComMulPartyHandleWord`.
* `Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal.oppt_hComMulNetHandleWord`: uniform strict
  oracle-PPT certificate for the combined outer-network handler `hComMulNetHandleWord`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString

/-! ### Named handler call/output encodings -/

/-- Encoded input `(param, state, (party, input))` for `oppt_hComMulPartyHandleWord`. -/
noncomputable abbrev encMulPartyCall :
    ((PPTParam 2 × HComMulHybridWordState) × (Fin 2 × HComMulInput)) ↪ List Bool :=
  encProd (encProd (encPPTParam 2) encHComMulHybridWordState) hcomMulPartyPort.query

/-- Encoded output `(reply, state)` for `oppt_hComMulPartyHandleWord`. -/
abbrev encMulPartyOut : (Option HComMulOutput × HComMulHybridWordState) ↪ List Bool :=
  encProd hcomMulPartyPort.reply encHComMulHybridWordState

/-- Encoded input `(param, state, query)` for `oppt_hComMulNet*Word`. -/
noncomputable abbrev encMulNetCall :
    ((PPTParam 2 × HComMulHybridWordState) × MulNetQ) ↪ List Bool :=
  encProd (encProd (encPPTParam 2) encHComMulHybridWordState) mulNetPort.query

/-- Encoded output `(reply, state)` for `oppt_hComMulNet*Word`. -/
abbrev encMulNetOut : (MulNetR × HComMulHybridWordState) ↪ List Bool :=
  encProd mulNetPort.reply encHComMulHybridWordState

/-! ### Party-port handler (`hComMulPartyHandleWord`) -/

private structure MulInArgs : Type where
  idA : ℕ := 0
  idB : ℕ := 0
  idD : ℕ := 0
  bit : Bool := false
  ids : List ℕ := []
  sp : MulSpec := ⟨0, 0, 0, 0⟩

private dec_structure encMulInArgs mulInArgsDecoder : MulInArgs where
  idA : Decoder.nat,
  idB : Decoder.nat,
  idD : Decoder.nat,
  bit : Decoder.bool,
  ids : (Decoder.list Decoder.nat),
  sp : mulSpecDecoder

private structure MulPartyCtx : Type where
  c : ℕ
  lim : ℕ
  party : Fin 2
  args : MulInArgs
  st : HComMulHybridWordState

private dec_structure encMulPartyCtx mulPartyCtxDecoder : MulPartyCtx where
  c : Decoder.nat,
  lim : Decoder.unary,
  party : (WordPort.finDecoder 2),
  args : mulInArgsDecoder,
  st : hcomMulHybridWordStateDecoder

private def hcomMulInTag (x : HComMulInput) : Fin 8 :=
  encHComMulInput_elim x (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 3)
    (fun _ => 4) (fun _ => 5) (fun _ => 6) (fun _ => 7)

private def hcomMulInArgs (x : HComMulInput) : MulInArgs :=
  encHComMulInput_elim x
    (fun p => { idA := p.1, bit := p.2 })
    (fun ids => { ids := ids })
    (fun id => { idA := id })
    (fun ids => { ids := ids })
    (fun p => { idA := p.1, idB := p.2.1, idD := p.2.2 })
    (fun p => { idA := p.1, idB := p.2.1, idD := p.2.2 })
    (fun p => { idA := p.1, sp := p.2 })
    (fun id => { idA := id })

private theorem computable_hcomMulInTag :
    ComputableInPolyTime hcomMulInTag encHComMulInput (encFinEnum (Fin 8)) :=
  ((encHComMulInput_elim_polyTime (encP := encUnit) (encE := encFinEnum (Fin 8))
    (g0 := fun _ => 0) (g1 := fun _ => 1) (g2 := fun _ => 2) (g3 := fun _ => 3)
    (g4 := fun _ => 4) (g5 := fun _ => 5) (g6 := fun _ => 6) (g7 := fun _ => 7)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun x => by cases x <;> rfl

private theorem computable_hcomMulInArgs :
    ComputableInPolyTime hcomMulInArgs encHComMulInput encMulInArgs := by
  refine ((encHComMulInput_elim_polyTime (encP := encUnit) (encE := encMulInArgs)
    (g0 := fun p => { idA := p.2.1, bit := p.2.2 })
    (g1 := fun p => { ids := p.2 })
    (g2 := fun p => { idA := p.2 })
    (g3 := fun p => { ids := p.2 })
    (g4 := fun p => let q := p.2; { idA := q.1, idB := q.2.1, idD := q.2.2 })
    (g5 := fun p => let q := p.2; { idA := q.1, idB := q.2.1, idD := q.2.2 })
    (g6 := fun p => { idA := p.2.1, sp := p.2.2 })
    (g7 := fun p => { idA := p.2 })
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun x => by cases x <;> rfl
  all_goals realize_ppt

private theorem oppt_party_fwd (cond : MulPartyCtx → Bool) (q : MulPartyCtx → HComAndInput)
    (hc : ComputableInPolyTime cond encMulPartyCtx encBool)
    (hq : ComputableInPolyTime q encMulPartyCtx encHComAndInput) :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x =>
      mulLow x.lim (if cond x then do
        let out ← qHComAnd x.party (q x)
        pure (out.map HComAndOutput.toMul, x.st)
      else pure (none, x.st)) :=
  mulOppt_cond hc
    (mulOppt_bind
      (mulOppt_qHComAnd (lim := MulPartyCtx.lim) (party := MulPartyCtx.party)
        (by realize_ppt) (by realize_ppt) hq)
      (mulOppt_pure (eb := encMulPartyOut)
        (f := fun z => (z.2.map HComAndOutput.toMul, z.1.st)) (by realize_ppt)))
    (mulOppt_pure (by realize_ppt))

private theorem oppt_party_ignore (cond : MulPartyCtx → Bool) (q : MulPartyCtx → HComAndInput)
    (next : MulPartyCtx → HComMulHybridWordState)
    (hc : ComputableInPolyTime cond encMulPartyCtx encBool)
    (hq : ComputableInPolyTime q encMulPartyCtx encHComAndInput)
    (hn : ComputableInPolyTime next encMulPartyCtx encHComMulHybridWordState) :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x =>
      mulLow x.lim (if cond x then do
        let _ ← qHComAnd x.party (q x)
        pure (none, next x)
      else pure (none, x.st)) :=
  mulOppt_cond hc
    (mulOppt_seq (mulOppt_qHComAnd (by realize_ppt) (by realize_ppt) hq)
      (mulOppt_pure (by realize_ppt)))
    (mulOppt_pure (by realize_ppt))

private def partyBranch : Fin 8 → MulPartyCtx →
    ProbOracleComp MulPartySpec (Option HComMulOutput × HComMulHybridWordState)
  | 0 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.commit x.args.idA x.args.bit) x.st
  | 1 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.openLin x.args.ids) x.st
  | 2 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.queryCommit x.args.idA) x.st
  | 3 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.queryOpen x.args.ids) x.st
  | 4 => fun x =>
      hComMulPartyHandleWord x.c ∅ x.party (.proveAnd x.args.idA x.args.idB x.args.idD) x.st
  | 5 => fun x =>
      hComMulPartyHandleWord x.c ∅ x.party (.queryAnd x.args.idA x.args.idB x.args.idD) x.st
  | 6 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.reqMul x.args.idA x.args.sp) x.st
  | 7 => fun x => hComMulPartyHandleWord x.c ∅ x.party (.queryMul x.args.idA) x.st

private theorem oppt_party_reqMul :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x => mulLow x.lim (partyBranch 6 x) := by
  have hib := computable_inBounds_with (ea := encMulPartyCtx)
    (c := fun x => x.c) (sp := fun x => x.args.sp) (by realize_ppt) (by realize_ppt)
  have hf : ComputableInPolyTime (fun x : MulPartyCtx =>
      ((none : Option HComMulOutput),
        if decide (x.args.idA < x.c) && x.args.sp.inBounds x.c then
          if x.party == 0 then
            if (x.st.p0.req.lookup x.args.idA).isNone then
              { x.st with p0 := { x.st.p0 with req := (x.args.idA, x.args.sp) :: x.st.p0.req } }
            else x.st
          else
            if (x.st.p1.req.lookup x.args.idA).isNone then
              { x.st with p1 := { x.st.p1 with req := (x.args.idA, x.args.sp) :: x.st.p1.req } }
            else x.st
        else x.st)) encMulPartyCtx encMulPartyOut := by realize_ppt
  refine (mulOppt_pure (lim := MulPartyCtx.lim) hf).congr fun ⟨c, _, i, a, s⟩ _ _ _ => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;>
    simp only [partyBranch, hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, beq_self_eq_true, h10] <;>
    split_ifs <;> first | rfl | contradiction

private theorem oppt_party_queryMul :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x => mulLow x.lim (partyBranch 7 x) := by
  have hf : ComputableInPolyTime (fun x : MulPartyCtx =>
      let out : Option HComMulOutput :=
        if decide (x.args.idA < x.c) then
          let sh := if x.party == 0 then x.st.p0.outShare.lookup x.args.idA
            else x.st.p1.outShare.lookup x.args.idA
          let ab := if x.party == 0 then x.st.p0.aborted.contains x.args.idA
            else x.st.p1.aborted.contains x.args.idA
          if sh.isSome then some (.mulShare x.args.idA (sh.getD false))
          else if ab then some .aborted else none
        else none
      (out, x.st)) encMulPartyCtx encMulPartyOut := by realize_ppt
  refine (mulOppt_pure (lim := MulPartyCtx.lim) hf).congr fun ⟨c, _, i, a, s⟩ _ _ _ => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;> dsimp only [partyBranch, hComMulPartyHandleWord] <;>
    simp only [Finset.notMem_empty, ↓reduceIte, Fin.zero_eta, Fin.mk_one, h10]
  · by_cases h : a.idA < c <;> simp only [h, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, beq_self_eq_true]
    cases s.p0.outShare.lookup a.idA <;> rfl
  · by_cases h : a.idA < c <;> simp only [h, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, show ((1 : Fin 2) == 0) = false from rfl]
    cases s.p1.outShare.lookup a.idA <;> rfl

private theorem oppt_partyBranch (t : Fin 8) :
    IsOraclePPTOn encMulPartyCtx encMulPartyOut fun x => mulLow x.lim (partyBranch t x) := by
  fin_cases t
  · refine (oppt_party_ignore
      (fun x => decide (x.args.idA < x.c) &&
        (if x.party == 0 then x.st.p0.bits.lookup x.args.idA
          else x.st.p1.bits.lookup x.args.idA).isNone)
      (fun x => .commit x.args.idA x.args.bit)
      (fun x => if x.party == 0 then
          { x.st with p0 := { x.st.p0 with bits := (x.args.idA, x.args.bit) :: x.st.p0.bits } }
        else
          { x.st with p1 := { x.st.p1 with bits := (x.args.idA, x.args.bit) :: x.st.p1.bits } })
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).congr fun ⟨_, _, i, _, _⟩ _ _ _ => by
        fin_cases i <;>
          simp only [partyBranch, hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte] <;> rfl
  · have hall := computable_slotListAll_with (ea := encMulPartyCtx) (l := fun x => x.args.ids)
      (f := fun x id => decide (id < x.c) &&
        ((if x.party == 0 then x.st.p0.bits else x.st.p1.bits).lookup id).isSome)
      (by realize_ppt) (by realize_ppt)
    refine (oppt_party_ignore _ (fun x => .openLin x.args.ids) (fun x => x.st)
      hall (by realize_ppt) (by realize_ppt)).congr fun ⟨_, _, i, _, _⟩ _ _ _ => by
        fin_cases i <;> simp [partyBranch, hComMulPartyHandleWord]
  · refine (oppt_party_fwd (fun x => decide (x.args.idA < x.c))
      (fun x => .queryCommit x.args.idA) (by realize_ppt) (by realize_ppt)).congr
      fun _ _ _ _ => by simp [partyBranch, hComMulPartyHandleWord]
  · have hall := computable_slotListAll_with (ea := encMulPartyCtx) (l := fun x => x.args.ids)
      (f := fun x id => decide (id < x.c)) (by realize_ppt) (by realize_ppt)
    refine (oppt_party_fwd _ (fun x => .queryOpen x.args.ids) hall (by realize_ppt)).congr
      fun _ _ _ _ => by simp [partyBranch, hComMulPartyHandleWord]
  · refine (oppt_party_ignore
      (fun x =>
        let bits := if x.party == 0 then x.st.p0.bits else x.st.p1.bits
        decide (x.args.idA < x.c) && decide (x.args.idB < x.c) && decide (x.args.idD < x.c) &&
          (bits.lookup x.args.idA).isSome && (bits.lookup x.args.idB).isSome &&
          (bits.lookup x.args.idD).isSome)
      (fun x => .proveAnd x.args.idA x.args.idB x.args.idD) (fun x => x.st)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).congr fun ⟨_, _, i, _, _⟩ _ _ _ => by
        fin_cases i <;>
          simp only [partyBranch, hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte] <;> rfl
  · refine (oppt_party_fwd
      (fun x => decide (x.args.idA < x.c) && decide (x.args.idB < x.c) &&
        decide (x.args.idD < x.c))
      (fun x => .queryAnd x.args.idA x.args.idB x.args.idD)
      (by realize_ppt) (by realize_ppt)).congr fun _ _ _ _ => by
        simp [partyBranch, hComMulPartyHandleWord]
  · exact oppt_party_reqMul
  · exact oppt_party_queryMul

/-- `hComMulPartyHandleWord` is uniform strict oracle PPT over `mulPartyIface`. -/
theorem oppt_hComMulPartyHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn encMulPartyCall encMulPartyOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulPartyHandleWord (cap x.1.1.secParam) x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  have hmem : ComputableInPolyTime (fun p : Finset (Fin 2) × Fin 2 => decide (p.2 ∈ p.1))
      (encProd (encFinite (Finset (Fin 2))) encFin2) encBool := .of_finite _
  have hcor : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × (Fin 2 × HComMulInput) =>
        decide (x.2.1 ∈ x.1.1.corrupted)) encMulPartyCall encBool := by realize_ppt
  have htag : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × (Fin 2 × HComMulInput) =>
        hcomMulInTag x.2.2) encMulPartyCall (encFinEnum (Fin 8)) :=
    computable_hcomMulInTag.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have hargs := computable_hcomMulInArgs
  have hprep : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × (Fin 2 × HComMulInput) =>
        (⟨cap x.1.1.secParam, x.1.1.replyBound, x.2.1, hcomMulInArgs x.2.2, x.1.2⟩ : MulPartyCtx))
      encMulPartyCall encMulPartyCtx := by realize_ppt
  have hhon := IsOraclePPTOn.finite_cases htag
    (branch := fun t x => mulLow x.1.1.replyBound
      (partyBranch t ⟨cap x.1.1.secParam, x.1.1.replyBound, x.2.1, hcomMulInArgs x.2.2, x.1.2⟩))
    fun t => (oppt_partyBranch t).preprocess hprep
  have hskip : IsOraclePPTOn encMulPartyCall encMulPartyOut fun x =>
      mulLow x.1.1.replyBound (pure (none, x.1.2)) :=
    mulOppt_pure (by realize_ppt)
  refine (mulOppt_cond hcor hskip hhon).congr fun ⟨⟨p, s⟩, ⟨i, inp⟩⟩ _ _ _ => ?_
  by_cases hi : i ∈ p.corrupted
  · simp [hComMulPartyHandleWord, hi]
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases inp <;>
      simp only [partyBranch, hcomMulInTag, hcomMulInArgs, encHComMulInput_elim,
        encHComMulInput_toSum, hComMulPartyHandleWord, Finset.notMem_empty, hi, ↓reduceIte] <;>
      rfl

/-! ### Shared outer-network context and `MulNetQ` tag/argument extraction -/

private structure MulNetArgs : Type where
  mId : ℕ := 0
  j : ℕ := 0
  es : List Bool := []
  party : Fin 2 := 0

private dec_structure encMulNetArgs mulNetArgsDecoder : MulNetArgs where
  mId : Decoder.nat,
  j : Decoder.nat,
  es : Decoder.bits,
  party : (WordPort.finDecoder 2)

private structure MulNetCtx : Type where
  c : ℕ
  κ : ℕ
  lim : ℕ
  mId : ℕ
  j : ℕ
  es : List Bool
  st : HComMulHybridWordState

private dec_structure encMulNetCtx mulNetCtxDecoder : MulNetCtx where
  c : Decoder.nat,
  κ : Decoder.unary,
  lim : Decoder.unary,
  mId : Decoder.nat,
  j : Decoder.nat,
  es : Decoder.bits,
  st : hcomMulHybridWordStateDecoder

private def tagOf1 : Fin 7 → Fin 18
  | 0 => 0 | 1 => 11 | 2 => 12 | 3 => 13 | 4 => 14 | 5 => 15 | 6 => 16

private def tagOf2 : Fin 8 → Fin 18
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 7 | 6 => 8 | 7 => 10

private def mulNetQWireTag : MulNetQWire → Fin 18 :=
  Sum.elim
    (Sum.elim (fun p => tagOf1 p.1) (fun p => tagOf2 p.1))
    (Sum.elim (fun p => if p.1 then 9 else 6) (fun _ => 17))

private def mulNetQWireArgs : MulNetQWire → MulNetArgs :=
  Sum.elim
    (Sum.elim (fun p => { mId := p.2 }) (fun p => { mId := p.2.1, j := p.2.2 }))
    (Sum.elim
      (fun p => let q := p.2; { mId := q.1, j := q.2.1, es := q.2.2 })
      (fun p => { mId := p.1, party := p.2 }))

private def mulNetQTag (q : MulNetQ) : Fin 18 := mulNetQWireTag (mulNetQEquiv q)

private def mulNetQArgs (q : MulNetQ) : MulNetArgs := mulNetQWireArgs (mulNetQEquiv q)

private theorem computable_mulNetQEquiv :
    ComputableInPolyTime mulNetQEquiv encMulNetQ encMulNetQWire :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computable_mulNetQTag :
    ComputableInPolyTime mulNetQTag encMulNetQ (encFinEnum (Fin 18)) := by
  have ht1 : ComputableInPolyTime tagOf1 (encFinEnum (Fin 7)) (encFinEnum (Fin 18)) :=
    .of_finite _
  have ht2 : ComputableInPolyTime tagOf2 (encFinEnum (Fin 8)) (encFinEnum (Fin 18)) :=
    .of_finite _
  have hw : ComputableInPolyTime mulNetQWireTag encMulNetQWire (encFinEnum (Fin 18)) := by
    realize_ppt [mulNetQWireTag]
  exact hw.comp computable_mulNetQEquiv

private theorem computable_mulNetQArgs :
    ComputableInPolyTime mulNetQArgs encMulNetQ encMulNetArgs := by
  have hw : ComputableInPolyTime mulNetQWireArgs encMulNetQWire encMulNetArgs := by
    realize_ppt [mulNetQWireArgs]
  exact hw.comp computable_mulNetQEquiv

private theorem ctx_jLtK :
    ComputableInPolyTime (fun x : MulNetCtx => decide (x.j < mulCheckReps x.κ))
      encMulNetCtx encBool :=
  ComputableInPolyTime.binary_lt' (by realize_ppt)
    (ComputableInPolyTime.unary_to_binary.comp (computable_mulCheckReps_unary (by realize_ppt)))

private theorem ctx_esLenEqK :
    ComputableInPolyTime (fun x : MulNetCtx => x.es.length == mulCheckReps x.κ)
      encMulNetCtx encBool :=
  ComputableInPolyTime.beq
    (ComputableInPolyTime.length_bits_comp (by realize_ppt))
    (computable_mulCheckReps_unary (by realize_ppt))

private theorem ctx_req0 :
    ComputableInPolyTime (fun x : MulNetCtx => lookupMulReq x.c x.st.p0.req x.mId)
      encMulNetCtx encOptMulSpec :=
  computable_lookupMulReq_with (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem ctx_req1 :
    ComputableInPolyTime (fun x : MulNetCtx => lookupMulReq x.c x.st.p1.req x.mId)
      encMulNetCtx encOptMulSpec :=
  computable_lookupMulReq_with (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem ctx_ack :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (pure (.ack, x.st)) :=
  mulOppt_pure (by realize_ppt)

private theorem ctx_chalNone :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (pure (.challenge none, x.st)) :=
  mulOppt_pure (by realize_ppt)

private theorem ctx_sp0 :
    ComputableInPolyTime (fun x : MulNetCtx =>
      (lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩)
      encMulNetCtx encMulSpec := by
  have := ctx_req0; realize_ppt

private theorem ctx_sp1 :
    ComputableInPolyTime (fun x : MulNetCtx =>
      (lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩)
      encMulNetCtx encMulSpec := by
  have := ctx_req1; realize_ppt

private theorem ctx_linD {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} (idA : β → ℕ)
    (hf : ComputableInPolyTime f eb encMulNetCtx)
    (ha : ComputableInPolyTime idA eb encNat) :
    ComputableInPolyTime (fun b => linD (f b).c (f b).κ (f b).mId (idA b)) eb encSlotList :=
  computable_linD_with (by realize_ppt) (by realize_ppt) (by realize_ppt) ha

private theorem ctx_linE {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} (idB : β → ℕ)
    (hf : ComputableInPolyTime f eb encMulNetCtx)
    (hb : ComputableInPolyTime idB eb encNat) :
    ComputableInPolyTime (fun b => linE (f b).c (f b).κ (f b).mId (idB b)) eb encSlotList :=
  computable_linE_with (by realize_ppt) (by realize_ppt) (by realize_ppt) hb

private theorem ctx_linCheckU {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} (idU : β → ℕ) (e : β → Bool)
    (hf : ComputableInPolyTime f eb encMulNetCtx)
    (hu : ComputableInPolyTime idU eb encNat)
    (he : ComputableInPolyTime e eb encBool) :
    ComputableInPolyTime (fun b => linCheckU (f b).c (f b).κ (f b).mId (idU b) (e b))
      eb encSlotList :=
  computable_linCheckU_with (by realize_ppt) (by realize_ppt) (by realize_ppt) hu he

private theorem ctx_linCheckV {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} (idV : β → ℕ) (d : β → Bool)
    (hf : ComputableInPolyTime f eb encMulNetCtx)
    (hv : ComputableInPolyTime idV eb encNat)
    (hd : ComputableInPolyTime d eb encBool) :
    ComputableInPolyTime (fun b => linCheckV (f b).c (f b).κ (f b).mId (idV b) (d b))
      eb encSlotList :=
  computable_linCheckV_with (by realize_ppt) (by realize_ppt) (by realize_ppt) hv hd

private theorem ctx_slotMaskR {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} {t : β → ℕ}
    (hf : ComputableInPolyTime f eb encMulNetCtx) (ht : ComputableInPolyTime t eb encUnary) :
    ComputableInPolyTime (fun b => slotMaskR (f b).c (f b).κ (f b).mId (f b).j (t b)) eb encNat :=
  computable_slotMaskR_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.unary_to_binary.comp ht)

private theorem ctx_slotMaskU {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} {t : β → ℕ}
    (hf : ComputableInPolyTime f eb encMulNetCtx) (ht : ComputableInPolyTime t eb encUnary) :
    ComputableInPolyTime (fun b => slotMaskU (f b).c (f b).κ (f b).mId (f b).j (t b)) eb encNat :=
  computable_slotMaskU_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.unary_to_binary.comp ht)

private theorem ctx_slotRecvV {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} {t : β → ℕ}
    (hf : ComputableInPolyTime f eb encMulNetCtx) (ht : ComputableInPolyTime t eb encUnary) :
    ComputableInPolyTime (fun b => slotRecvV (f b).c (f b).κ (f b).mId (f b).j (t b)) eb encNat :=
  computable_slotRecvV_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.unary_to_binary.comp ht)

private theorem ctx_linY1 {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} {t : β → ℕ} {e : β → Bool}
    (hf : ComputableInPolyTime f eb encMulNetCtx) (ht : ComputableInPolyTime t eb encUnary)
    (he : ComputableInPolyTime e eb encBool) :
    ComputableInPolyTime (fun b => linY1 (f b).c (f b).κ (f b).mId (f b).j (t b) (e b))
      eb encSlotList :=
  computable_linY1_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) ht he

private theorem ctx_linA1 {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} {t : β → ℕ} {e : β → Bool}
    (hf : ComputableInPolyTime f eb encMulNetCtx) (ht : ComputableInPolyTime t eb encUnary)
    (he : ComputableInPolyTime e eb encBool) :
    ComputableInPolyTime (fun b => linA1 (f b).c (f b).κ (f b).mId (f b).j (t b) (e b))
      eb encSlotList :=
  computable_linA1_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) ht he

private theorem ctx_linY2 {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} {t : β → ℕ} {e : β → Bool}
    (hf : ComputableInPolyTime f eb encMulNetCtx) (ht : ComputableInPolyTime t eb encUnary)
    (he : ComputableInPolyTime e eb encBool) :
    ComputableInPolyTime (fun b => linY2 (f b).c (f b).κ (f b).mId (f b).j (t b) (e b))
      eb encSlotList :=
  computable_linY2_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) ht he

private theorem ctx_linA2 {β : Type} {eb : β ↪ List Bool}
    {f : β → MulNetCtx} {t : β → ℕ} {e : β → Bool}
    (hf : ComputableInPolyTime f eb encMulNetCtx) (ht : ComputableInPolyTime t eb encUnary)
    (he : ComputableInPolyTime e eb encBool) :
    ComputableInPolyTime (fun b => linA2 (f b).c (f b).κ (f b).mId (f b).j (t b) (e b))
      eb encSlotList :=
  computable_linA2_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) ht he

private theorem oppt_beaver_commit_step (party : Fin 2)
    (qOpen : MulNetCtx → HComAndInput)
    (c1 c2 : MulNetCtx → Bool → HComAndInput)
    (stOk : MulNetCtx → Bool → HComMulHybridWordState)
    (stAb : MulNetCtx → HComMulHybridWordState)
    (hq : ComputableInPolyTime qOpen encMulNetCtx encHComAndInput)
    (hc1 : ComputableInPolyTime (fun p : MulNetCtx × Bool => c1 p.1 p.2)
      (encProd encMulNetCtx encBool) encHComAndInput)
    (hc2 : ComputableInPolyTime (fun p : MulNetCtx × Bool => c2 p.1 p.2)
      (encProd encMulNetCtx encBool) encHComAndInput)
    (hok : ComputableInPolyTime (fun p : MulNetCtx × Bool => stOk p.1 p.2)
      (encProd encMulNetCtx encBool) encHComMulHybridWordState)
    (hab : ComputableInPolyTime stAb encMulNetCtx encHComMulHybridWordState) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (do
      let o ← qHComAnd party (qOpen x)
      match o with
      | some (.openedLin _ b) =>
        let _ ← qHComAnd party (c1 x b)
        let _ ← qHComAnd party (c2 x b)
        pure (.ack, stOk x b)
      | some .aborted => pure (.ack, stAb x)
      | _ => pure (.ack, x.st)) := by
  let eZ := encProd encMulNetCtx encOptAndOut
  have hpb : ComputableInPolyTime (fun z : MulNetCtx × Option HComAndOutput =>
      (z.1, (andOutOpenedBit z.2).getD false)) eZ (encProd encMulNetCtx encBool) := by realize_ppt
  have hlim : ComputableInPolyTime (fun z : MulNetCtx × Option HComAndOutput => z.1.lim)
      eZ encUnary := by realize_ppt
  have hopen := mulOppt_seq (mulOppt_qHComAnd hlim (.const party) (hc1.comp hpb))
    (mulOppt_seq (mulOppt_qHComAnd hlim (.const party) (hc2.comp hpb))
      (mulOppt_pure
        ((ComputableInPolyTime.const (encOut := encMulNetR) MulNetR.ack).prod (hok.comp hpb))))
  have helse := mulOppt_pure (ea := eZ) (eb := encMulNetOut) (lim := fun z => z.1.lim)
    (f := fun z => (MulNetR.ack, if andOutIsAborted z.2 then stAb z.1 else z.1.st))
    (by realize_ppt)
  have hcont : IsOraclePPTOn eZ encMulNetOut fun z =>
      mulLow z.1.lim (match z.2 with
        | some (.openedLin _ b) => do
          let _ ← qHComAnd party (c1 z.1 b)
          let _ ← qHComAnd party (c2 z.1 b)
          pure (.ack, stOk z.1 b)
        | some .aborted => pure (.ack, stAb z.1)
        | _ => pure (.ack, z.1.st)) :=
    (mulOppt_cond (cond := fun z : MulNetCtx × Option HComAndOutput =>
      (andOutOpenedBit z.2).isSome) (by realize_ppt) hopen helse).congr
      fun ⟨_, o⟩ _ _ _ => by rcases o with _ | (_ | _ | _ | _) <;> rfl
  exact mulOppt_bind
    (mulOppt_qHComAnd (lim := MulNetCtx.lim) (by realize_ppt) (.const party) hq) hcont

private theorem ite_bool_and {α : Type} (a b : Bool) (t e : α) :
    (if (a && b) = true then t else e) =
      (if a = true then (if b = true then t else e) else e) := by
  cases a <;> cases b <;> rfl

private theorem nat_beq_eq_decide (a b : ℕ) : (a == b) = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp)

private theorem oppt_openLin_ack (party : Fin 2)
    (cond : MulNetCtx → Bool) (lin : MulNetCtx → List ℕ)
    (next : MulNetCtx → HComMulHybridWordState)
    (hc : ComputableInPolyTime cond encMulNetCtx encBool)
    (hlin : ComputableInPolyTime lin encMulNetCtx encSlotList)
    (hn : ComputableInPolyTime next encMulNetCtx encHComMulHybridWordState) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (if cond x then do
        let _ ← qHComAnd party (.openLin (lin x))
        pure (.ack, next x)
      else pure (.ack, x.st)) :=
  mulOppt_cond hc
    (mulOppt_seq (mulOppt_qHComAnd (by realize_ppt) (.const party) (by realize_ppt))
      (mulOppt_pure (by realize_ppt)))
    ctx_ack

private theorem oppt_sendChal_cached
    (guard : MulNetCtx → Bool) (cached : MulNetCtx → Option (List Bool))
    (miss : MulNetCtx → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState))
    (hg : ComputableInPolyTime guard encMulNetCtx encBool)
    (hc : ComputableInPolyTime cached encMulNetCtx encOptBits)
    (hm : IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (miss x)) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (if guard x then match cached x with
        | some es => pure (.challenge (some es), x.st)
        | none => miss x
      else pure (.challenge none, x.st)) := by
  have hret := mulOppt_pure (ea := encMulNetCtx) (eb := encMulNetOut) (lim := MulNetCtx.lim)
    (f := fun x => (MulNetR.challenge (some ((cached x).getD [])), x.st)) (by realize_ppt)
  refine (mulOppt_cond hg
    (mulOppt_cond (cond := fun x => (cached x).isSome) (by realize_ppt) hret hm) ctx_chalNone).congr
    fun x _ _ _ => ?_
  cases cached x <;> rfl

private theorem oppt_checkLoop_update
    (cond : MulNetCtx → Bool)
    (loop : MulNetCtx → ProbOracleComp MulPartySpec CheckLoopRes)
    (onPass onFail : MulNetCtx → HComMulHybridWordState)
    (hc : ComputableInPolyTime cond encMulNetCtx encBool)
    (hloop : IsOraclePPTOn encMulNetCtx encCheckLoopRes fun x => mulLow x.lim (loop x))
    (hpass : ComputableInPolyTime onPass encMulNetCtx encHComMulHybridWordState)
    (hfail : ComputableInPolyTime onFail encMulNetCtx encHComMulHybridWordState) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (if cond x then loop x >>= fun r => match r with
        | .waiting => pure (.ack, x.st)
        | .passed _ => pure (.ack, onPass x)
        | .failed => pure (.ack, onFail x)
      else pure (.ack, x.st)) := by
  have hpost : ComputableInPolyTime (fun z : MulNetCtx × CheckLoopRes =>
      (MulNetR.ack,
        if checkResTag z.2 == 1 then onPass z.1
        else if checkResTag z.2 == 2 then onFail z.1
        else z.1.st)) (encProd encMulNetCtx encCheckLoopRes) encMulNetOut := by realize_ppt
  refine (mulOppt_cond hc (mulOppt_bind hloop (mulOppt_pure hpost)) ctx_ack).congr
    fun x _ _ _ => ?_
  cases cond x
  · rfl
  · simp only [↓reduceIte]
    congr 3
    funext r
    cases r <;> rfl

private theorem oppt_beaver_commit_guard (party : Fin 2)
    (cond1 cond2 : MulNetCtx → Bool)
    (qOpen : MulNetCtx → HComAndInput)
    (c1 c2 : MulNetCtx → Bool → HComAndInput)
    (stOk : MulNetCtx → Bool → HComMulHybridWordState)
    (stAb : MulNetCtx → HComMulHybridWordState)
    (hcond : ComputableInPolyTime (fun x => cond1 x && cond2 x) encMulNetCtx encBool)
    (hq : ComputableInPolyTime qOpen encMulNetCtx encHComAndInput)
    (hc1 : ComputableInPolyTime (fun p : MulNetCtx × Bool => c1 p.1 p.2)
      (encProd encMulNetCtx encBool) encHComAndInput)
    (hc2 : ComputableInPolyTime (fun p : MulNetCtx × Bool => c2 p.1 p.2)
      (encProd encMulNetCtx encBool) encHComAndInput)
    (hok : ComputableInPolyTime (fun p : MulNetCtx × Bool => stOk p.1 p.2)
      (encProd encMulNetCtx encBool) encHComMulHybridWordState)
    (hab : ComputableInPolyTime stAb encMulNetCtx encHComMulHybridWordState) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim
      (if cond1 x then if cond2 x then do
        let o ← qHComAnd party (qOpen x)
        match o with
        | some (.openedLin _ b) =>
          let _ ← qHComAnd party (c1 x b)
          let _ ← qHComAnd party (c2 x b)
          pure (.ack, stOk x b)
        | some .aborted => pure (.ack, stAb x)
        | _ => pure (.ack, x.st)
      else pure (.ack, x.st) else pure (.ack, x.st)) := by
  refine (mulOppt_cond hcond
    (oppt_beaver_commit_step party qOpen c1 c2 stOk stAb hq hc1 hc2 hok hab)
    ctx_ack).congr fun x _ _ _ => ?_
  rw [ite_bool_and]

/-! ### Party-`0` outer-network branch certificates -/

private theorem oppt_initR :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetInitRWord x.c x.κ x.mId x.st) := by
  have hr := ctx_req0
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && (lookupMulReq x.c x.st.p0.req x.mId).isSome &&
        (x.st.p0.rBit.lookup x.mId).isNone && !x.st.p0.aborted.contains x.mId)
      encMulNetCtx encBool := by realize_ppt
  have hsl : ComputableInPolyTime (fun z : MulNetCtx × Bool => slotR z.1.c z.1.κ z.1.mId)
      (encProd encMulNetCtx encBool) encNat :=
    computable_slotR_with (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hbody := mulOppt_bind (mulOppt_sample_unifBool (ea := encMulNetCtx) (lim := MulNetCtx.lim))
    (mulOppt_seq
      (mulOppt_qHComAnd (by realize_ppt) (.const 0)
        (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × Bool =>
          HComAndInput.commit (slotR z.1.c z.1.κ z.1.mId) z.2) _ encHComAndInput))
      (mulOppt_pure (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × Bool =>
        (MulNetR.ack, { z.1.st with p0 := { z.1.st.p0 with
          rBit := (z.1.mId, z.2) :: z.1.st.p0.rBit } })) _ encMulNetOut)))
  exact mulOppt_cond hcond hbody ctx_ack

private theorem oppt_startOT0_body :
    IsOraclePPTOn (encProd encMulNetCtx (encProd encBits encBits)) encMulNetOut fun z =>
      let x := z.1
      let rM := z.2.1
      let uM := z.2.2
      let sp := (lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩
      let R := (x.st.p0.rBit.lookup x.mId).getD false
      mulLow x.lim (do
        commitListLoop 0 (slotMaskR x.c x.κ x.mId x.j) rM (2 * mulCheckReps x.κ)
        commitListLoop 0 (slotMaskU x.c x.κ x.mId x.j) uM (mulOTLen x.κ)
        let _ ← qOT 0 ⟨sp, x.mId, x.j⟩ (.send ⟨uM, List.zipWith (· ^^ ·) uM (R :: rM)⟩)
        pure (.ack, { x.st with p0 := { x.st.p0 with
          otData := ((x.mId, x.j), (rM, uM)) :: x.st.p0.otData } })) := by
  let eZ := encProd encMulNetCtx (encProd encBits encBits)
  let hx : ComputableInPolyTime Prod.fst eZ encMulNetCtx := .fst _ _
  have hlim : ComputableInPolyTime (fun z : MulNetCtx × (List Bool × List Bool) => z.1.lim)
      eZ encUnary := by realize_ppt
  have hκ : ComputableInPolyTime (fun z : MulNetCtx × (List Bool × List Bool) => z.1.κ)
      eZ encUnary := by realize_ppt
  have h2K := ComputableInPolyTime.unary_mul' (.const 2) (computable_mulCheckReps_unary hκ)
  have hL := computable_mulOTLen_unary hκ
  have hrM : ComputableInPolyTime (fun z : MulNetCtx × (List Bool × List Bool) => z.2.1)
      eZ encBits := by realize_ppt
  have huM : ComputableInPolyTime (fun z : MulNetCtx × (List Bool × List Bool) => z.2.2)
      eZ encBits := by realize_ppt
  have hR : ComputableInPolyTime (fun z : MulNetCtx × (List Bool × List Bool) =>
      (z.1.st.p0.rBit.lookup z.1.mId).getD false) eZ encBool := by realize_ppt
  have hRr : ComputableInPolyTime (fun z : MulNetCtx × (List Bool × List Bool) =>
      (z.1.st.p0.rBit.lookup z.1.mId).getD false :: z.2.1) eZ encBits :=
    ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp hR) hrM
  have hm1 := ComputableInPolyTime.bitsZipWithInput (· ^^ ·) huM hRr
  have hreq := ctx_req0.comp hx
  have hsid : ComputableInPolyTime (fun z : MulNetCtx × (List Bool × List Bool) =>
      (⟨(lookupMulReq z.1.c z.1.st.p0.req z.1.mId).getD ⟨0, 0, 0, 0⟩, z.1.mId, z.1.j⟩ : MulOTSID))
      eZ encMulOTSID := by realize_ppt
  have hmsg : ComputableInPolyTime (fun z : MulNetCtx × (List Bool × List Bool) =>
      OTInput.send ⟨z.2.2, List.zipWith (· ^^ ·) z.2.2
        ((z.1.st.p0.rBit.lookup z.1.mId).getD false :: z.2.1)⟩) eZ encOTBitsInput := by
    realize_ppt
  have hl1 := mulOppt_commitListLoop 0
    (slotFn := fun z => slotMaskR z.1.c z.1.κ z.1.mId z.1.j)
    hlim (fun hf ht => ctx_slotMaskR (hx.comp hf) ht) hrM h2K
  have hl2 := mulOppt_commitListLoop 0
    (slotFn := fun z => slotMaskU z.1.c z.1.κ z.1.mId z.1.j)
    hlim (fun hf ht => ctx_slotMaskU (hx.comp hf) ht) huM hL
  exact mulOppt_seq hl1 (mulOppt_seq hl2 (mulOppt_seq (mulOppt_qOT 0 hlim hsid hmsg)
    (mulOppt_pure (by realize_ppt))))

private theorem oppt_startOT0 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetStartOT0Word x.c x.κ x.mId x.j x.st) := by
  have hjK := ctx_jLtK
  have hreq := ctx_req0
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p0.otData.lookup (x.mId, x.j)).isNone && !x.st.p0.aborted.contains x.mId &&
        (lookupMulReq x.c x.st.p0.req x.mId).isSome && (x.st.p0.rBit.lookup x.mId).isSome)
      encMulNetCtx encBool := by realize_ppt
  have h2K := ComputableInPolyTime.unary_mul' (.const 2)
    (computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt))
  have hL : ComputableInPolyTime (fun z : MulNetCtx × List Bool => mulOTLen z.1.κ)
      (encProd encMulNetCtx encBits) encUnary :=
    computable_mulOTLen_unary (by realize_ppt)
  have hpair : IsOraclePPTOn encMulNetCtx (encProd encBits encBits) fun x =>
      mulLow x.lim (do
        let rM ← ProbOracleComp.sample (uniformBits (2 * mulCheckReps x.κ))
        let uM ← ProbOracleComp.sample (uniformBits (mulOTLen x.κ))
        pure (rM, uM)) :=
    mulOppt_bind (mulOppt_sample_uniformBits (lim := MulNetCtx.lim) h2K)
      (mulOppt_bind (mulOppt_sample_uniformBits (lim := fun z => z.1.lim) hL)
        (mulOppt_pure (eb := encProd encBits encBits) (f := fun z => (z.1.2, z.2))
          (by realize_ppt)))
  refine (mulOppt_cond hcond (mulOppt_bind hpair oppt_startOT0_body) ctx_ack).congr
    fun x _ _ _ => ?_
  dsimp only [mulNetStartOT0Word]
  cases lookupMulReq x.c x.st.p0.req x.mId <;> cases x.st.p0.rBit.lookup x.mId <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;>
    split_ifs <;> rfl

private theorem oppt_respondChal1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetRespondChal1Word x.c x.κ x.mId x.j x.es x.st) := by
  have hjK := ctx_jLtK
  have hlen := ctx_esLenEqK
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p0.otData.lookup (x.mId, x.j)).isSome && !x.st.p0.chal1Done.contains (x.mId, x.j) &&
        (x.es.length == mulCheckReps x.κ) && !x.st.p0.aborted.contains x.mId)
      encMulNetCtx encBool := by realize_ppt
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hloop := mulOppt_openCheckPairLoop (ea := encMulNetCtx) (lim := MulNetCtx.lim)
    (linY := fun x => linY1 x.c x.κ x.mId x.j) (linA := fun x => linA1 x.c x.κ x.mId x.j)
    (es := MulNetCtx.es) (by realize_ppt)
    (fun hf ht he => ctx_linY1 hf ht he) (fun hf ht he => ctx_linA1 hf ht he) (by realize_ppt) hK
  have hret := mulOppt_pure (ea := encMulNetCtx) (eb := encMulNetOut) (lim := MulNetCtx.lim)
    (f := fun x => (MulNetR.ack, { x.st with p0 := { x.st.p0 with
      chal1Done := (x.mId, x.j) :: x.st.p0.chal1Done } })) (by realize_ppt)
  refine (mulOppt_cond hcond (mulOppt_seq hloop hret) ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetRespondChal1Word]
  simp only [nat_beq_eq_decide]

private theorem oppt_sendChal2_poll :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (do
        let oc ← qHComAnd 0 (.queryCommit (slotChoiceC x.c x.κ x.mId x.j))
        let ov ← pollCommitsLoop 0 (slotRecvV x.c x.κ x.mId x.j) (mulOTLen x.κ)
        if oc == some (.committed (slotChoiceC x.c x.κ x.mId x.j)) && ov then do
          let es ← ProbOracleComp.sample (uniformBits (mulCheckReps x.κ))
          openCheckPairLoop (linY2 x.c x.κ x.mId x.j) (linA2 x.c x.κ x.mId x.j) es
            (mulCheckReps x.κ)
          pure (.challenge (some es),
            { x.st with p0 := { x.st.p0 with chal2 := ((x.mId, x.j), es) :: x.st.p0.chal2 } })
        else pure (.challenge none, x.st)) := by
  have hslC : ComputableInPolyTime (fun x : MulNetCtx => slotChoiceC x.c x.κ x.mId x.j)
      encMulNetCtx encNat :=
    computable_slotChoiceC_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hok : IsOraclePPTOn encMulNetCtx encBool fun x => mulLow x.lim (do
      let oc ← qHComAnd 0 (.queryCommit (slotChoiceC x.c x.κ x.mId x.j))
      let ov ← pollCommitsLoop 0 (slotRecvV x.c x.κ x.mId x.j) (mulOTLen x.κ)
      pure (oc == some (.committed (slotChoiceC x.c x.κ x.mId x.j)) && ov)) := by
    let f1 := ComputableInPolyTime.fst encMulNetCtx encOptAndOut
    have hq := mulOppt_qHComAnd (ea := encMulNetCtx) (lim := MulNetCtx.lim)
      (x := fun x => .queryCommit (slotChoiceC x.c x.κ x.mId x.j))
      (by realize_ppt) (.const 0) (by realize_ppt)
    have hp := mulOppt_pollCommitsLoop 0 (ea := encProd encMulNetCtx encOptAndOut)
      (lim := fun z => z.1.lim) (slotFn := fun z => slotRecvV z.1.c z.1.κ z.1.mId z.1.j)
      (by realize_ppt) (fun hf ht => ctx_slotRecvV (f1.comp hf) ht)
      (computable_mulOTLen_unary (κ := fun z => z.1.κ) (by realize_ppt))
    refine mulOppt_bind hq (mulOppt_bind hp (mulOppt_pure (eb := encBool)
      (f := fun z => z.1.2 == some (.committed (slotChoiceC z.1.1.c z.1.1.κ z.1.1.mId z.1.1.j)) &&
        z.2) ?_))
    have hslC' := hslC.comp (f1.comp (ComputableInPolyTime.fst _ encBool))
    realize_ppt
  have hsend : IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (do
      let es ← ProbOracleComp.sample (uniformBits (mulCheckReps x.κ))
      openCheckPairLoop (linY2 x.c x.κ x.mId x.j) (linA2 x.c x.κ x.mId x.j) es (mulCheckReps x.κ)
      pure (.challenge (some es),
        { x.st with p0 := { x.st.p0 with chal2 := ((x.mId, x.j), es) :: x.st.p0.chal2 } })) := by
    let f1 := ComputableInPolyTime.fst encMulNetCtx encBits
    have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ)
      (by realize_ppt)
    have hl := mulOppt_openCheckPairLoop (ea := encProd encMulNetCtx encBits)
      (lim := fun z => z.1.lim)
      (linY := fun z => linY2 z.1.c z.1.κ z.1.mId z.1.j)
      (linA := fun z => linA2 z.1.c z.1.κ z.1.mId z.1.j)
      (by realize_ppt)
      (fun hf ht he => ctx_linY2 (f1.comp hf) ht he)
      (fun hf ht he => ctx_linA2 (f1.comp hf) ht he)
      (ComputableInPolyTime.snd _ _) (hK.comp f1)
    exact mulOppt_bind (mulOppt_sample_uniformBits (lim := MulNetCtx.lim) hK)
      (mulOppt_seq hl (mulOppt_pure (eb := encMulNetOut)
        (f := fun z => (.challenge (some z.2),
          { z.1.st with p0 := { z.1.st.p0 with
            chal2 := ((z.1.mId, z.1.j), z.2) :: z.1.st.p0.chal2 } }))
        (by realize_ppt)))
  let fb := ComputableInPolyTime.fst encMulNetCtx encBool
  refine (mulOppt_bind hok (mulOppt_cond (ComputableInPolyTime.snd _ _)
    (hsend.preprocess fb) (ctx_chalNone.preprocess fb))).congr fun _ _ _ _ => ?_
  simp only [bind_assoc, pure_bind]

private theorem oppt_sendChal2 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetSendChal2Word x.c x.κ x.mId x.j x.st) := by
  have hjK := ctx_jLtK
  have hguard : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) && !x.st.p0.aborted.contains x.mId)
      encMulNetCtx encBool := by realize_ppt
  have hot : ComputableInPolyTime (fun x : MulNetCtx =>
      (x.st.p0.otData.lookup (x.mId, x.j)).isSome) encMulNetCtx encBool := by realize_ppt
  exact oppt_sendChal_cached _ (fun x => x.st.p0.chal2.lookup (x.mId, x.j))
    (fun x => if (x.st.p0.otData.lookup (x.mId, x.j)).isSome then _
      else pure (.challenge none, x.st))
    hguard (by realize_ppt) (mulOppt_cond hot oppt_sendChal2_poll ctx_chalNone)

private theorem oppt_verifyChal2 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetVerifyChal2Word x.c x.κ x.mId x.j x.st) := by
  have hjK := ctx_jLtK
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p0.sessOk.lookup (x.mId, x.j)).isNone && !x.st.p0.aborted.contains x.mId &&
        (x.st.p0.rBit.lookup x.mId).isSome && (x.st.p0.otData.lookup (x.mId, x.j)).isSome &&
        (x.st.p0.chal2.lookup (x.mId, x.j)).isSome) encMulNetCtx encBool := by realize_ppt
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hloop := mulOppt_verifyB2Loop (ea := encMulNetCtx) (lim := MulNetCtx.lim)
    (c := MulNetCtx.c) (κ := MulNetCtx.κ) (mId := MulNetCtx.mId) (j := MulNetCtx.j)
    (R := fun x => (x.st.p0.rBit.lookup x.mId).getD false)
    (rMasks := fun x => ((x.st.p0.otData.lookup (x.mId, x.j)).getD ([], [])).1)
    (uMasks := fun x => ((x.st.p0.otData.lookup (x.mId, x.j)).getD ([], [])).2)
    (es := fun x => (x.st.p0.chal2.lookup (x.mId, x.j)).getD [])
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hK
  have hstep := oppt_checkLoop_update _ _
    (fun x => { x.st with p0 := { x.st.p0 with
      sessOk := ((x.mId, x.j), true) :: x.st.p0.sessOk } })
    (fun x => { x.st with p0 := { x.st.p0 with
      sessOk := ((x.mId, x.j), false) :: x.st.p0.sessOk
      aborted := x.mId :: x.st.p0.aborted } })
    hcond hloop (by realize_ppt) (by realize_ppt)
  refine hstep.congr fun x _ _ _ => ?_
  dsimp only [mulNetVerifyChal2Word]
  cases x.st.p0.rBit.lookup x.mId <;> cases x.st.p0.otData.lookup (x.mId, x.j) <;>
    cases x.st.p0.chal2.lookup (x.mId, x.j) <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> rfl

private theorem oppt_openD :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetOpenDWord x.c x.κ x.mId x.st) := by
  have hreq := ctx_req0
  have hsp := ctx_sp0
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hall := computable_allNat_with (ea := encMulNetCtx) hK
    (f := fun x j => x.st.p0.sessOk.lookup (x.mId, j) == some true) (by realize_ppt)
  have hlin := ctx_linD
    (fun x => ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idA)
    (ComputableInPolyTime.id') (by realize_ppt)
  have hstep := oppt_openLin_ack 0
    (fun x =>
      let sp := (lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩
      decide (x.mId < x.c) && (x.st.p0.beaverD.lookup x.mId).isNone &&
        !x.st.p0.aborted.contains x.mId &&
        allNat (fun j => x.st.p0.sessOk.lookup (x.mId, j) == some true) (mulCheckReps x.κ) &&
        (lookupMulReq x.c x.st.p0.req x.mId).isSome && (x.st.p0.rBit.lookup x.mId).isSome &&
        (x.st.p0.bits.lookup sp.idA).isSome)
    (fun x => linD x.c x.κ x.mId ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idA)
    (fun x =>
      let sp := (lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩
      let a := (x.st.p0.bits.lookup sp.idA).getD false
      let R := (x.st.p0.rBit.lookup x.mId).getD false
      { x.st with p0 := { x.st.p0 with beaverD := (x.mId, a ^^ R) :: x.st.p0.beaverD } })
    (by realize_ppt) hlin (by realize_ppt)
  refine hstep.congr fun x _ _ _ => ?_
  dsimp only [mulNetOpenDWord]
  cases lookupMulReq x.c x.st.p0.req x.mId <;> cases x.st.p0.rBit.lookup x.mId
  all_goals try (simp only [Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl)
  rename_i sp R
  simp only [Option.isSome_some, Option.getD_some, Bool.and_true]
  cases x.st.p0.bits.lookup sp.idA <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

private theorem oppt_commitU :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetCommitUWord x.c x.κ x.mId x.st) := by
  have hreq := ctx_req0
  have hsp := ctx_sp0
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hxU := computable_p0XorUWord_with (ea := encMulNetCtx) (p0 := fun x => x.st.p0)
    (mId := MulNetCtx.mId) (by realize_ppt) (by realize_ppt) hK
  have hlinE := ctx_linE
    (fun x => ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idB)
    (ComputableInPolyTime.id') (by realize_ppt)
  have hlinCU := ctx_linCheckU
    (fun p : MulNetCtx × Bool => ((lookupMulReq p.1.c p.1.st.p0.req p.1.mId).getD ⟨0, 0, 0, 0⟩).idU)
    Prod.snd (ComputableInPolyTime.fst encMulNetCtx encBool)
    (by realize_ppt) (ComputableInPolyTime.snd _ _)
  let uOf (x : MulNetCtx) (e : Bool) : Bool :=
    ((p0XorUWord x.st.p0 x.mId (mulCheckReps x.κ) ^^
      (e && (x.st.p0.rBit.lookup x.mId).getD false)) ^^
      ((x.st.p0.beaverD.lookup x.mId).getD false && e))
  have hu : ComputableInPolyTime (fun p : MulNetCtx × Bool => uOf p.1 p.2)
      (encProd encMulNetCtx encBool) encBool := by realize_ppt [uOf]
  have hstep := oppt_beaver_commit_guard 0
    (fun x => decide (x.mId < x.c) && (x.st.p0.beaverU.lookup x.mId).isNone &&
      !x.st.p0.aborted.contains x.mId && (lookupMulReq x.c x.st.p0.req x.mId).isSome &&
      (x.st.p0.rBit.lookup x.mId).isSome && (x.st.p0.beaverD.lookup x.mId).isSome)
    (fun x => (x.st.p0.bits.lookup
      ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idU).isNone)
    (fun x => .queryOpen (linE x.c x.κ x.mId
      ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idB))
    (fun x e => .commit ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idU (uOf x e))
    (fun x e => .openLin (linCheckU x.c x.κ x.mId
      ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idU e))
    (fun x e => { x.st with p0 := { x.st.p0 with
      bits := (((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idU, uOf x e) ::
        x.st.p0.bits
      beaverU := (x.mId, uOf x e) :: x.st.p0.beaverU } })
    (fun x => { x.st with p0 := { x.st.p0 with aborted := x.mId :: x.st.p0.aborted } })
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)
  refine hstep.congr fun x _ _ _ => ?_
  dsimp only [mulNetCommitUWord, uOf]
  cases lookupMulReq x.c x.st.p0.req x.mId <;> cases x.st.p0.rBit.lookup x.mId <;>
    cases x.st.p0.beaverD.lookup x.mId <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> rfl

private theorem oppt_finish0 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetFinish0Word x.c x.κ x.mId x.st) := by
  have hreq := ctx_req0
  have hsp := ctx_sp0
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && (x.st.p0.outShare.lookup x.mId).isNone &&
        !x.st.p0.aborted.contains x.mId && (lookupMulReq x.c x.st.p0.req x.mId).isSome &&
        (x.st.p0.beaverD.lookup x.mId).isSome && (x.st.p0.beaverU.lookup x.mId).isSome)
      encMulNetCtx encBool := by realize_ppt
  have hlin := ctx_linCheckV
    (fun x => ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idV)
    (fun x => (x.st.p0.beaverD.lookup x.mId).getD false)
    (ComputableInPolyTime.id') (by realize_ppt) (by realize_ppt)
  have hpost : ComputableInPolyTime (fun z : MulNetCtx × Option HComAndOutput =>
      (MulNetR.ack,
        if (andOutOpenedBit z.2).isSome then
          if (andOutOpenedBit z.2).getD false then
            { z.1.st with p0 := { z.1.st.p0 with aborted := z.1.mId :: z.1.st.p0.aborted } }
          else
            { z.1.st with p0 := { z.1.st.p0 with
              outShare := (z.1.mId, (z.1.st.p0.beaverU.lookup z.1.mId).getD false) ::
                z.1.st.p0.outShare } }
        else if andOutIsAborted z.2 then
          { z.1.st with p0 := { z.1.st.p0 with aborted := z.1.mId :: z.1.st.p0.aborted } }
        else z.1.st)) (encProd encMulNetCtx encOptAndOut) encMulNetOut := by realize_ppt
  have hbody := mulOppt_bind
    (mulOppt_qHComAnd (ea := encMulNetCtx) (lim := MulNetCtx.lim) (by realize_ppt) (.const 0)
      (by realize_ppt : ComputableInPolyTime (fun x : MulNetCtx =>
        HComAndInput.queryOpen (linCheckV x.c x.κ x.mId
          ((lookupMulReq x.c x.st.p0.req x.mId).getD ⟨0, 0, 0, 0⟩).idV
          ((x.st.p0.beaverD.lookup x.mId).getD false))) _ encHComAndInput))
    (mulOppt_pure hpost)
  refine (mulOppt_cond hcond hbody ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetFinish0Word]
  cases lookupMulReq x.c x.st.p0.req x.mId <;> cases x.st.p0.beaverD.lookup x.mId <;>
    cases x.st.p0.beaverU.lookup x.mId <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> try rfl
  congr 3
  funext ov
  rcases ov with _ | o
  · rfl
  · cases o with
    | openedLin _ b => cases b <;> rfl
    | _ => rfl

private theorem oppt_abort0 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetAbort0Word x.c x.mId x.st) := by
  have hcond : ComputableInPolyTime (fun x : MulNetCtx => decide (x.mId < x.c) &&
      (x.st.p0.outShare.lookup x.mId).isNone && (x.st.p0.req.lookup x.mId).isSome)
      encMulNetCtx encBool := by realize_ppt
  have hpure : ComputableInPolyTime (fun x : MulNetCtx =>
      (MulNetR.ack, { x.st with p0 := { x.st.p0 with aborted := x.mId :: x.st.p0.aborted } }))
      encMulNetCtx encMulNetOut := by realize_ppt
  refine (mulOppt_cond hcond (mulOppt_pure hpure) ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetAbort0Word]
  rw [ite_bool_and]

/-! ### Party-`1` outer-network branch certificates -/

private theorem oppt_startOT1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetStartOT1Word x.c x.κ x.mId x.j x.st) := by
  have hjK := ctx_jLtK
  have hreq := ctx_req1
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p1.choice.lookup (x.mId, x.j)).isNone && !x.st.p1.aborted.contains x.mId &&
        (lookupMulReq x.c x.st.p1.req x.mId).isSome) encMulNetCtx encBool := by realize_ppt
  have hbody := mulOppt_bind (mulOppt_sample_unifBool (ea := encMulNetCtx) (lim := MulNetCtx.lim))
    (mulOppt_seq
      (mulOppt_qOT 1 (by realize_ppt)
        (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × Bool =>
          (⟨(lookupMulReq z.1.c z.1.st.p1.req z.1.mId).getD ⟨0, 0, 0, 0⟩, z.1.mId, z.1.j⟩ :
            MulOTSID)) _ encMulOTSID)
        (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × Bool =>
          OTInput.choose z.2) _ encOTBitsInput))
      (mulOppt_pure (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × Bool =>
        (MulNetR.ack, { z.1.st with p1 := { z.1.st.p1 with
          choice := ((z.1.mId, z.1.j), z.2) :: z.1.st.p1.choice } })) _ encMulNetOut)))
  refine (mulOppt_cond hcond hbody ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetStartOT1Word]
  cases lookupMulReq x.c x.st.p1.req x.mId <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

private theorem oppt_commitOT1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetCommitOT1Word x.c x.κ x.mId x.j x.st) := by
  have hjK := ctx_jLtK
  have hreq := ctx_req1
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p1.recvV.lookup (x.mId, x.j)).isNone && !x.st.p1.aborted.contains x.mId &&
        (lookupMulReq x.c x.st.p1.req x.mId).isSome &&
        (x.st.p1.choice.lookup (x.mId, x.j)).isSome) encMulNetCtx encBool := by realize_ppt
  let eZ := encProd encMulNetCtx encOptOTOut
  let f1 : ComputableInPolyTime Prod.fst eZ encMulNetCtx := .fst _ _
  have hvs : ComputableInPolyTime (fun z : MulNetCtx × Option (OTOutput (List Bool)) =>
      (otOutDelivered z.2).getD []) eZ encBits := by realize_ppt
  have hL : ComputableInPolyTime (fun z : MulNetCtx × Option (OTOutput (List Bool)) =>
      mulOTLen z.1.κ) eZ encUnary := computable_mulOTLen_unary (by realize_ppt)
  have hlenEq := ComputableInPolyTime.beq (ComputableInPolyTime.length_bits_comp hvs) hL
  have hslC : ComputableInPolyTime (fun z : MulNetCtx × Option (OTOutput (List Bool)) =>
      slotChoiceC z.1.c z.1.κ z.1.mId z.1.j) eZ encNat :=
    computable_slotChoiceC_with (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hdel := mulOppt_seq
    (mulOppt_qHComAnd (ea := eZ) (lim := fun z => z.1.lim) (by realize_ppt) (.const 1)
      (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × Option (OTOutput (List Bool)) =>
        HComAndInput.commit (slotChoiceC z.1.c z.1.κ z.1.mId z.1.j)
          ((z.1.st.p1.choice.lookup (z.1.mId, z.1.j)).getD false)) eZ encHComAndInput))
    (mulOppt_seq
      (mulOppt_commitListLoop 1 (ea := eZ) (lim := fun z => z.1.lim)
        (slotFn := fun z => slotRecvV z.1.c z.1.κ z.1.mId z.1.j) (by realize_ppt)
        (fun hf ht => ctx_slotRecvV (f1.comp hf) ht) hvs hL)
      (mulOppt_pure (by realize_ppt : ComputableInPolyTime
        (fun z : MulNetCtx × Option (OTOutput (List Bool)) =>
          (MulNetR.ack, { z.1.st with p1 := { z.1.st.p1 with
            recvV := ((z.1.mId, z.1.j), (otOutDelivered z.2).getD []) :: z.1.st.p1.recvV } }))
        eZ encMulNetOut)))
  have helse := mulOppt_pure (ea := eZ) (eb := encMulNetOut) (lim := fun z => z.1.lim)
    (f := fun z => (MulNetR.ack,
      if otOutIsAborted z.2 then
        { z.1.st with p1 := { z.1.st.p1 with aborted := z.1.mId :: z.1.st.p1.aborted } }
      else z.1.st)) (by realize_ppt)
  have hcont := mulOppt_cond (cond := fun z : MulNetCtx × Option (OTOutput (List Bool)) =>
      (otOutDelivered z.2).isSome && (((otOutDelivered z.2).getD []).length == mulOTLen z.1.κ))
    (by realize_ppt) hdel helse
  have hq := mulOppt_qOT 1 (ea := encMulNetCtx) (lim := MulNetCtx.lim) (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime (fun x : MulNetCtx =>
      (⟨(lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩, x.mId, x.j⟩ : MulOTSID))
      _ encMulOTSID) (.const .query)
  refine (mulOppt_cond hcond (mulOppt_bind hq hcont) ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetCommitOT1Word]
  cases lookupMulReq x.c x.st.p1.req x.mId <;> cases x.st.p1.choice.lookup (x.mId, x.j) <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> try rfl
  congr 3
  funext out
  rcases out with _ | (vs | _) <;> simp [otOutDelivered, otOutIsAborted]

private theorem oppt_check0Com :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetCheck0ComWord x.c x.κ x.mId x.j x.st) := by
  have hjK := ctx_jLtK
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p1.recvV.lookup (x.mId, x.j)).isSome && !x.st.p1.ready0.contains (x.mId, x.j) &&
        !x.st.p1.aborted.contains x.mId) encMulNetCtx encBool := by realize_ppt
  have hslR : ComputableInPolyTime (fun x : MulNetCtx => slotR x.c x.κ x.mId)
      encMulNetCtx encNat :=
    computable_slotR_with (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hok1 : IsOraclePPTOn encMulNetCtx encBool fun x => mulLow x.lim (do
      let oR ← qHComAnd 1 (.queryCommit (slotR x.c x.κ x.mId))
      let okR ← pollCommitsLoop 1 (slotMaskR x.c x.κ x.mId x.j) (2 * mulCheckReps x.κ)
      pure (oR == some (.committed (slotR x.c x.κ x.mId)) && okR)) := by
    let f1 := ComputableInPolyTime.fst encMulNetCtx encOptAndOut
    have hq := mulOppt_qHComAnd (ea := encMulNetCtx) (lim := MulNetCtx.lim)
      (x := fun x => .queryCommit (slotR x.c x.κ x.mId))
      (by realize_ppt) (.const 1) (by realize_ppt)
    have h2K := ComputableInPolyTime.unary_mul' (.const 2)
      (computable_mulCheckReps_unary (ea := encProd encMulNetCtx encOptAndOut)
        (κ := fun z => z.1.κ) (by realize_ppt))
    have hp := mulOppt_pollCommitsLoop 1 (ea := encProd encMulNetCtx encOptAndOut)
      (lim := fun z => z.1.lim) (slotFn := fun z => slotMaskR z.1.c z.1.κ z.1.mId z.1.j)
      (by realize_ppt) (fun hf ht => ctx_slotMaskR (f1.comp hf) ht) h2K
    refine mulOppt_bind hq (mulOppt_bind hp (mulOppt_pure (eb := encBool)
      (f := fun z => z.1.2 == some (.committed (slotR z.1.1.c z.1.1.κ z.1.1.mId)) && z.2) ?_))
    have hslR' := hslR.comp (f1.comp (ComputableInPolyTime.fst _ encBool))
    realize_ppt
  let fb := ComputableInPolyTime.fst encMulNetCtx encBool
  have hpU := mulOppt_pollCommitsLoop 1 (ea := encProd encMulNetCtx encBool)
    (lim := fun z => z.1.lim) (slotFn := fun z => slotMaskU z.1.c z.1.κ z.1.mId z.1.j)
    (by realize_ppt) (fun hf ht => ctx_slotMaskU (fb.comp hf) ht)
    (computable_mulOTLen_unary (κ := fun z => z.1.κ) (by realize_ppt))
  have hpost : ComputableInPolyTime (fun z : (MulNetCtx × Bool) × Bool =>
      (MulNetR.ack,
        if z.1.2 && z.2 then
          { z.1.1.st with p1 := { z.1.1.st.p1 with
            ready0 := (z.1.1.mId, z.1.1.j) :: z.1.1.st.p1.ready0 } }
        else z.1.1.st)) (encProd (encProd encMulNetCtx encBool) encBool) encMulNetOut := by
    realize_ppt
  refine (mulOppt_cond hcond (mulOppt_bind hok1 (mulOppt_bind hpU (mulOppt_pure hpost)))
    ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetCheck0ComWord]
  split_ifs <;> try rfl
  simp only [bind_assoc, pure_bind]
  congr 3
  funext _
  congr 1
  funext _
  congr 1
  funext _
  split_ifs <;> rfl

private theorem oppt_sendChal1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetSendChal1Word x.c x.κ x.mId x.j x.st) := by
  have hjK := ctx_jLtK
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hall := computable_allNat_with (ea := encMulNetCtx) hK
    (f := fun x j' => x.st.p1.ready0.contains (x.mId, j')) (by realize_ppt)
  have hguard : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) && !x.st.p1.aborted.contains x.mId)
      encMulNetCtx encBool := by realize_ppt
  have hsamp := mulOppt_bind (mulOppt_sample_uniformBits (lim := MulNetCtx.lim) hK)
    (mulOppt_pure (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × List Bool =>
      (MulNetR.challenge (some z.2),
        { z.1.st with p1 := { z.1.st.p1 with
          chal1 := ((z.1.mId, z.1.j), z.2) :: z.1.st.p1.chal1 } })) _ encMulNetOut))
  exact oppt_sendChal_cached _ (fun x => x.st.p1.chal1.lookup (x.mId, x.j))
    (fun x => if allNat (fun j' => x.st.p1.ready0.contains (x.mId, j')) (mulCheckReps x.κ) then _
      else pure (.challenge none, x.st))
    hguard (by realize_ppt) (mulOppt_cond hall hsamp ctx_chalNone)

private theorem oppt_verifyChal1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetVerifyChal1Word x.c x.κ x.mId x.j x.st) := by
  have hjK := ctx_jLtK
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p1.check1Ok.lookup (x.mId, x.j)).isNone && !x.st.p1.aborted.contains x.mId &&
        (x.st.p1.choice.lookup (x.mId, x.j)).isSome && (x.st.p1.recvV.lookup (x.mId, x.j)).isSome &&
        (x.st.p1.chal1.lookup (x.mId, x.j)).isSome) encMulNetCtx encBool := by realize_ppt
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hloop := mulOppt_checkRecvLoop (ea := encMulNetCtx) (lim := MulNetCtx.lim)
    (linY := fun x => linY1 x.c x.κ x.mId x.j) (linA := fun x => linA1 x.c x.κ x.mId x.j)
    (vShift := fun _ => 0)
    (es := fun x => (x.st.p1.chal1.lookup (x.mId, x.j)).getD [])
    (vs := fun x => (x.st.p1.recvV.lookup (x.mId, x.j)).getD [])
    (ch := fun x => (x.st.p1.choice.lookup (x.mId, x.j)).getD false)
    (by realize_ppt) (fun hf ht he => ctx_linY1 hf ht he) (fun hf ht he => ctx_linA1 hf ht he)
    (.const 0) (by realize_ppt) (by realize_ppt) (by realize_ppt) hK
  have hstep := oppt_checkLoop_update _ _
    (fun x => { x.st with p1 := { x.st.p1 with
      check1Ok := ((x.mId, x.j), true) :: x.st.p1.check1Ok } })
    (fun x => { x.st with p1 := { x.st.p1 with
      check1Ok := ((x.mId, x.j), false) :: x.st.p1.check1Ok
      aborted := x.mId :: x.st.p1.aborted } })
    hcond hloop (by realize_ppt) (by realize_ppt)
  refine hstep.congr fun x _ _ _ => ?_
  dsimp only [mulNetVerifyChal1Word]
  cases x.st.p1.choice.lookup (x.mId, x.j) <;> cases x.st.p1.recvV.lookup (x.mId, x.j) <;>
    cases x.st.p1.chal1.lookup (x.mId, x.j) <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> rfl

private theorem oppt_respondChal2 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetRespondChal2Word x.c x.κ x.mId x.j x.es x.st) := by
  have hjK := ctx_jLtK
  have hlen := ctx_esLenEqK
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && decide (x.j < mulCheckReps x.κ) &&
        (x.st.p1.check1Ok.lookup (x.mId, x.j) == some true) &&
        (x.st.p1.check2Ok.lookup (x.mId, x.j)).isNone &&
        (x.es.length == mulCheckReps x.κ) && !x.st.p1.aborted.contains x.mId &&
        (x.st.p1.choice.lookup (x.mId, x.j)).isSome &&
        (x.st.p1.recvV.lookup (x.mId, x.j)).isSome) encMulNetCtx encBool := by realize_ppt
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hloop := mulOppt_checkRecvLoop (ea := encMulNetCtx) (lim := MulNetCtx.lim)
    (linY := fun x => linY2 x.c x.κ x.mId x.j) (linA := fun x => linA2 x.c x.κ x.mId x.j)
    (vShift := fun x => mulCheckReps x.κ) (es := MulNetCtx.es)
    (vs := fun x => (x.st.p1.recvV.lookup (x.mId, x.j)).getD [])
    (ch := fun x => (x.st.p1.choice.lookup (x.mId, x.j)).getD false)
    (by realize_ppt) (fun hf ht he => ctx_linY2 hf ht he) (fun hf ht he => ctx_linA2 hf ht he)
    hK (by realize_ppt) (by realize_ppt) (by realize_ppt) hK
  let eZ := encProd encMulNetCtx encCheckLoopRes
  have hopen := mulOppt_seq
    (mulOppt_openB2Loop (ea := eZ) (lim := fun z => z.1.lim) (c := fun z => z.1.c)
      (κ := fun z => z.1.κ) (mId := fun z => z.1.mId) (j := fun z => z.1.j)
      (es := fun z => z.1.es) (ys := fun z => checkResYs z.2)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (hK.comp (.fst _ _)))
    (mulOppt_pure (by realize_ppt : ComputableInPolyTime (fun z : MulNetCtx × CheckLoopRes =>
      (MulNetR.ack, { z.1.st with p1 := { z.1.st.p1 with
        check2Ok := ((z.1.mId, z.1.j), true) :: z.1.st.p1.check2Ok } })) eZ encMulNetOut))
  have helse := mulOppt_pure (ea := eZ) (eb := encMulNetOut) (lim := fun z => z.1.lim)
    (f := fun z => (MulNetR.ack,
      if checkResTag z.2 == 2 then
        { z.1.st with p1 := { z.1.st.p1 with
          check2Ok := ((z.1.mId, z.1.j), false) :: z.1.st.p1.check2Ok
          aborted := z.1.mId :: z.1.st.p1.aborted } }
      else z.1.st)) (by realize_ppt)
  have hcont := mulOppt_cond (cond := fun z : MulNetCtx × CheckLoopRes => checkResTag z.2 == 1)
    (by realize_ppt) hopen helse
  refine (mulOppt_cond hcond (mulOppt_bind hloop hcont) ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetRespondChal2Word]
  cases x.st.p1.choice.lookup (x.mId, x.j) <;> cases x.st.p1.recvV.lookup (x.mId, x.j) <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte, nat_beq_eq_decide] <;>
    split_ifs <;> try rfl
  congr 3
  funext r
  cases r <;> rfl

private theorem oppt_openE :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetOpenEWord x.c x.κ x.mId x.st) := by
  have hreq := ctx_req1
  have hsp := ctx_sp1
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hall := computable_allNat_with (ea := encMulNetCtx) hK
    (f := fun x j => x.st.p1.check2Ok.lookup (x.mId, j) == some true) (by realize_ppt)
  have hxC := computable_p1XorCWord_with (ea := encMulNetCtx) (p1 := fun x => x.st.p1)
    (mId := MulNetCtx.mId) (by realize_ppt) (by realize_ppt) hK
  have hlin := ctx_linE
    (fun x => ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idB)
    (ComputableInPolyTime.id') (by realize_ppt)
  have hstep := oppt_openLin_ack 1
    (fun x =>
      let sp := (lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩
      decide (x.mId < x.c) && (x.st.p1.beaverE.lookup x.mId).isNone &&
        !x.st.p1.aborted.contains x.mId &&
        allNat (fun j => x.st.p1.check2Ok.lookup (x.mId, j) == some true) (mulCheckReps x.κ) &&
        (lookupMulReq x.c x.st.p1.req x.mId).isSome &&
        (x.st.p1.bits.lookup sp.idB).isSome)
    (fun x => linE x.c x.κ x.mId ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idB)
    (fun x =>
      let sp := (lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩
      let b := (x.st.p1.bits.lookup sp.idB).getD false
      { x.st with p1 := { x.st.p1 with
        beaverE := (x.mId, b ^^ p1XorCWord x.st.p1 x.mId (mulCheckReps x.κ)) ::
          x.st.p1.beaverE } })
    (by realize_ppt) hlin (by realize_ppt)
  refine hstep.congr fun x _ _ _ => ?_
  dsimp only [mulNetOpenEWord]
  cases lookupMulReq x.c x.st.p1.req x.mId with
  | none =>
    simp only [Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  | some sp =>
    simp only [Option.isSome_some, Option.getD_some, Bool.and_true]
    cases x.st.p1.bits.lookup sp.idB <;>
      simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

private theorem oppt_commitV :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetCommitVWord x.c x.κ x.mId x.st) := by
  have hreq := ctx_req1
  have hsp := ctx_sp1
  have hK := computable_mulCheckReps_unary (ea := encMulNetCtx) (κ := MulNetCtx.κ) (by realize_ppt)
  have hxC := computable_p1XorCWord_with (ea := encMulNetCtx) (p1 := fun x => x.st.p1)
    (mId := MulNetCtx.mId) (by realize_ppt) (by realize_ppt) hK
  have hxV := computable_p1XorVWord_with (ea := encMulNetCtx) (p1 := fun x => x.st.p1)
    (mId := MulNetCtx.mId) (by realize_ppt) (by realize_ppt) hK
  have hlinD := ctx_linD
    (fun x => ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idA)
    (ComputableInPolyTime.id') (by realize_ppt)
  have hlinCV := ctx_linCheckV
    (fun p : MulNetCtx × Bool => ((lookupMulReq p.1.c p.1.st.p1.req p.1.mId).getD ⟨0, 0, 0, 0⟩).idV)
    Prod.snd (ComputableInPolyTime.fst encMulNetCtx encBool)
    (by realize_ppt) (ComputableInPolyTime.snd _ _)
  let vOf (x : MulNetCtx) (d : Bool) : Bool :=
    p1XorVWord x.st.p1 x.mId (mulCheckReps x.κ) ^^
      (d && p1XorCWord x.st.p1 x.mId (mulCheckReps x.κ))
  have hv : ComputableInPolyTime (fun p : MulNetCtx × Bool => vOf p.1 p.2)
      (encProd encMulNetCtx encBool) encBool := by realize_ppt [vOf]
  have hstep := oppt_beaver_commit_guard 1
    (fun x => decide (x.mId < x.c) && (x.st.p1.beaverV.lookup x.mId).isNone &&
      !x.st.p1.aborted.contains x.mId && (lookupMulReq x.c x.st.p1.req x.mId).isSome &&
      (x.st.p1.beaverE.lookup x.mId).isSome)
    (fun x => (x.st.p1.bits.lookup
      ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idV).isNone)
    (fun x => .queryOpen (linD x.c x.κ x.mId
      ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idA))
    (fun x d => .commit ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idV (vOf x d))
    (fun x d => .openLin (linCheckV x.c x.κ x.mId
      ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idV d))
    (fun x d => { x.st with p1 := { x.st.p1 with
      bits := (((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idV, vOf x d) ::
        x.st.p1.bits
      beaverV := (x.mId, vOf x d) :: x.st.p1.beaverV } })
    (fun x => { x.st with p1 := { x.st.p1 with aborted := x.mId :: x.st.p1.aborted } })
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)
  refine hstep.congr fun x _ _ _ => ?_
  dsimp only [mulNetCommitVWord, vOf]
  cases lookupMulReq x.c x.st.p1.req x.mId <;> cases x.st.p1.beaverE.lookup x.mId <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> rfl

private theorem finish1_reply_eq {S : Type} (od ou : Option HComAndOutput) (e : Bool)
    (sOk sAb s : S) :
    (pure (MulNetR.ack,
      if (andOutOpenedBit od).isSome && (andOutOpenedBit ou).isSome then
        if (andOutOpenedBit ou).getD false == ((andOutOpenedBit od).getD false && e) then sOk
        else sAb
      else if andOutIsAborted od || andOutIsAborted ou then sAb
      else s) : ProbOracleComp MulPartySpec (MulNetR × S)) =
      match od, ou with
      | some (.openedLin _ d), some (.openedLin _ w) =>
        if w == (d && e) then pure (.ack, sOk) else pure (.ack, sAb)
      | some .aborted, _ | _, some .aborted => pure (.ack, sAb)
      | _, _ => pure (.ack, s) := by
  rcases od with _ | o1 <;> rcases ou with _ | o2
  · rfl
  · cases o2 <;> rfl
  · cases o1 <;> rfl
  · cases o1 with
    | openedLin _ d =>
      cases o2 with
      | openedLin _ w => cases d <;> cases w <;> cases e <;> rfl
      | _ => rfl
    | _ => cases o2 <;> rfl

private theorem oppt_finish1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetFinish1Word x.c x.κ x.mId x.st) := by
  have hreq := ctx_req1
  have hsp := ctx_sp1
  have hcond : ComputableInPolyTime (fun x : MulNetCtx =>
      decide (x.mId < x.c) && (x.st.p1.outShare.lookup x.mId).isNone &&
        !x.st.p1.aborted.contains x.mId && (lookupMulReq x.c x.st.p1.req x.mId).isSome &&
        (x.st.p1.beaverE.lookup x.mId).isSome && (x.st.p1.beaverV.lookup x.mId).isSome)
      encMulNetCtx encBool := by realize_ppt
  have hlinD := ctx_linD
    (fun x => ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idA)
    (ComputableInPolyTime.id') (by realize_ppt)
  have hlinCU := ctx_linCheckU
    (fun x => ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idU)
    (fun x => (x.st.p1.beaverE.lookup x.mId).getD false)
    (ComputableInPolyTime.id') (by realize_ppt) (by realize_ppt)
  have hqD := mulOppt_qHComAnd (ea := encMulNetCtx) (lim := MulNetCtx.lim)
    (by realize_ppt) (.const 1)
    (by realize_ppt : ComputableInPolyTime (fun x : MulNetCtx =>
      HComAndInput.queryOpen (linD x.c x.κ x.mId
        ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idA)) _ encHComAndInput)
  have hqU := (mulOppt_qHComAnd (ea := encMulNetCtx) (lim := MulNetCtx.lim)
    (by realize_ppt) (.const 1)
    (by realize_ppt : ComputableInPolyTime (fun x : MulNetCtx =>
      HComAndInput.queryOpen (linCheckU x.c x.κ x.mId
        ((lookupMulReq x.c x.st.p1.req x.mId).getD ⟨0, 0, 0, 0⟩).idU
        ((x.st.p1.beaverE.lookup x.mId).getD false))) _ encHComAndInput)).preprocess
    (ComputableInPolyTime.fst encMulNetCtx encOptAndOut)
  have hpost : ComputableInPolyTime
      (fun z : (MulNetCtx × Option HComAndOutput) × Option HComAndOutput =>
        let x := z.1.1
        let od := z.1.2
        let ou := z.2
        let e := (x.st.p1.beaverE.lookup x.mId).getD false
        let v := (x.st.p1.beaverV.lookup x.mId).getD false
        (MulNetR.ack,
          if (andOutOpenedBit od).isSome && (andOutOpenedBit ou).isSome then
            if (andOutOpenedBit ou).getD false == ((andOutOpenedBit od).getD false && e) then
              { x.st with p1 := { x.st.p1 with outShare := (x.mId, v) :: x.st.p1.outShare } }
            else { x.st with p1 := { x.st.p1 with aborted := x.mId :: x.st.p1.aborted } }
          else if andOutIsAborted od || andOutIsAborted ou then
            { x.st with p1 := { x.st.p1 with aborted := x.mId :: x.st.p1.aborted } }
          else x.st))
      (encProd (encProd encMulNetCtx encOptAndOut) encOptAndOut) encMulNetOut := by realize_ppt
  refine (mulOppt_cond hcond (mulOppt_bind hqD (mulOppt_bind hqU (mulOppt_pure hpost)))
    ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetFinish1Word]
  cases lookupMulReq x.c x.st.p1.req x.mId <;> cases x.st.p1.beaverE.lookup x.mId <;>
    cases x.st.p1.beaverV.lookup x.mId <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> try rfl
  congr 3
  funext od
  congr 1
  funext ou
  exact finish1_reply_eq od ou _ _ _ _

private theorem oppt_abort1 :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x =>
      mulLow x.lim (mulNetAbort1Word x.c x.mId x.st) := by
  have hcond : ComputableInPolyTime (fun x : MulNetCtx => decide (x.mId < x.c) &&
      (x.st.p1.outShare.lookup x.mId).isNone && (x.st.p1.req.lookup x.mId).isSome)
      encMulNetCtx encBool := by realize_ppt
  have hpure : ComputableInPolyTime (fun x : MulNetCtx =>
      (MulNetR.ack, { x.st with p1 := { x.st.p1 with aborted := x.mId :: x.st.p1.aborted } }))
      encMulNetCtx encMulNetOut := by realize_ppt
  refine (mulOppt_cond hcond (mulOppt_pure hpure) ctx_ack).congr fun x _ _ _ => ?_
  dsimp only [mulNetAbort1Word]
  rw [ite_bool_and]

/-! ### Combined `hComMulNetP0Word`, `hComMulNetP1Word`, and `hComMulNetHandleWord` -/

private def p0TagOf : Fin 18 → Fin 10
  | 0 => 0 | 1 => 1 | 6 => 2 | 8 => 3 | 10 => 4
  | 11 => 5 | 13 => 6 | 15 => 7 | 17 => 8 | _ => 9

private def p1TagOf : Fin 18 → Fin 11
  | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 7 => 4 | 9 => 5
  | 12 => 6 | 14 => 7 | 16 => 8 | 17 => 9 | _ => 10

private def isP0Tag : Fin 18 × Fin 2 → Bool
  | (0, _) | (1, _) | (6, _) | (8, _) | (10, _) | (11, _) | (13, _) | (15, _) | (17, 0) => true
  | _ => false

private def p0Branch : Fin 10 → MulNetCtx →
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState)
  | 0 => fun x => mulNetInitRWord x.c x.κ x.mId x.st
  | 1 => fun x => mulNetStartOT0Word x.c x.κ x.mId x.j x.st
  | 2 => fun x => mulNetRespondChal1Word x.c x.κ x.mId x.j x.es x.st
  | 3 => fun x => mulNetSendChal2Word x.c x.κ x.mId x.j x.st
  | 4 => fun x => mulNetVerifyChal2Word x.c x.κ x.mId x.j x.st
  | 5 => fun x => mulNetOpenDWord x.c x.κ x.mId x.st
  | 6 => fun x => mulNetCommitUWord x.c x.κ x.mId x.st
  | 7 => fun x => mulNetFinish0Word x.c x.κ x.mId x.st
  | 8 => fun x => mulNetAbort0Word x.c x.mId x.st
  | 9 => fun x => pure (.ack, x.st)

private def p1Branch : Fin 11 → MulNetCtx →
    ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState)
  | 0 => fun x => mulNetStartOT1Word x.c x.κ x.mId x.j x.st
  | 1 => fun x => mulNetCommitOT1Word x.c x.κ x.mId x.j x.st
  | 2 => fun x => mulNetCheck0ComWord x.c x.κ x.mId x.j x.st
  | 3 => fun x => mulNetSendChal1Word x.c x.κ x.mId x.j x.st
  | 4 => fun x => mulNetVerifyChal1Word x.c x.κ x.mId x.j x.st
  | 5 => fun x => mulNetRespondChal2Word x.c x.κ x.mId x.j x.es x.st
  | 6 => fun x => mulNetOpenEWord x.c x.κ x.mId x.st
  | 7 => fun x => mulNetCommitVWord x.c x.κ x.mId x.st
  | 8 => fun x => mulNetFinish1Word x.c x.κ x.mId x.st
  | 9 => fun x => mulNetAbort1Word x.c x.mId x.st
  | 10 => fun x => pure (.ack, x.st)

private def mkNetCtx (cap : ℕ → ℕ)
    (x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ) : MulNetCtx :=
  let a := mulNetQArgs x.2
  ⟨cap x.1.1.secParam, x.1.1.secParam, x.1.1.replyBound, a.mId, a.j, a.es, x.1.2⟩

private theorem computable_mkNetCtx {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (mkNetCtx cap) encMulNetCall encMulNetCtx := by
  have ha := computable_mulNetQArgs
  realize_ppt [mkNetCtx]

private theorem oppt_p0Branch (t : Fin 10) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (p0Branch t x) := by
  fin_cases t
  · exact oppt_initR
  · exact oppt_startOT0
  · exact oppt_respondChal1
  · exact oppt_sendChal2
  · exact oppt_verifyChal2
  · exact oppt_openD
  · exact oppt_commitU
  · exact oppt_finish0
  · exact oppt_abort0
  · exact ctx_ack

private theorem oppt_p1Branch (t : Fin 11) :
    IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (p1Branch t x) := by
  fin_cases t
  · exact oppt_startOT1
  · exact oppt_commitOT1
  · exact oppt_check0Com
  · exact oppt_sendChal1
  · exact oppt_verifyChal1
  · exact oppt_respondChal2
  · exact oppt_openE
  · exact oppt_commitV
  · exact oppt_finish1
  · exact oppt_abort1
  · exact ctx_ack

private theorem oppt_netParty {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (pIdx : Fin 2) {k : ℕ} (tagOf : Fin 18 → Fin k)
    (branch : Fin k → MulNetCtx → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState))
    (hbranch : ∀ t, IsOraclePPTOn encMulNetCtx encMulNetOut fun x => mulLow x.lim (branch t x))
    (chalTag : Fin 18)
    (handler : ℕ → ℕ → Finset (Fin 2) → MulNetQ → HComMulHybridWordState →
      ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState))
    (heq_cor : ∀ c κ C q s, pIdx ∈ C →
      handler c κ C q s = pure (if mulNetQTag q == chalTag then .challenge none else .ack, s))
    (heq_hon : ∀ c κ lim C q s, pIdx ∉ C →
      handler c κ C q s = branch (tagOf (mulNetQTag q))
        (let a := mulNetQArgs q; ⟨c, κ, lim, a.mId, a.j, a.es, s⟩)) :
    IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (handler (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2 x.1.2) := by
  have hmem : ComputableInPolyTime (fun C : Finset (Fin 2) => decide (pIdx ∈ C))
      (encFinite (Finset (Fin 2))) encBool := .of_finite _
  have hcor : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ =>
        decide (pIdx ∈ x.1.1.corrupted)) encMulNetCall encBool := by realize_ppt
  have ht18 : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ => mulNetQTag x.2)
      encMulNetCall (encFinEnum (Fin 18)) := computable_mulNetQTag.comp (.snd _ _)
  have htk : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ => tagOf (mulNetQTag x.2))
      encMulNetCall (encFinEnum (Fin k)) := (ComputableInPolyTime.of_finite tagOf).comp ht18
  have hskip : IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (pure (if mulNetQTag x.2 == chalTag then .challenge none else .ack, x.1.2)) :=
    mulOppt_pure (by realize_ppt)
  have hhon := IsOraclePPTOn.finite_cases htk
    (branch := fun t x => mulLow x.1.1.replyBound (branch t (mkNetCtx cap x)))
    fun t => (hbranch t).preprocess (computable_mkNetCtx hcap)
  refine (mulOppt_cond hcor hskip hhon).congr fun ⟨⟨p, s⟩, q⟩ _ _ _ => ?_
  by_cases hcorIdx : pIdx ∈ p.corrupted
  · simp only [hcorIdx, decide_true, ↓reduceIte,
      heq_cor (cap p.secParam) p.secParam p.corrupted q s hcorIdx]
  · simp only [hcorIdx, decide_false, Bool.false_eq_true, ↓reduceIte,
      heq_hon (cap p.secParam) p.secParam p.replyBound p.corrupted q s hcorIdx]
    rfl

/-- Isolated party-`0` outer-network handler `hComMulNetP0Word` is uniform strict oracle PPT over
`mulPartyIface`. -/
private theorem oppt_hComMulNetP0Word {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulNetP0Word (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2 x.1.2) :=
  oppt_netParty hcap 0 p0TagOf p0Branch oppt_p0Branch 8 hComMulNetP0Word
    (fun c κ C q s h0 => by
      cases q <;> simp [hComMulNetP0Word, h0, mulNetQTag, mulNetQWireTag, mulNetQEquiv, tagOf1,
        tagOf2])
    (fun c κ lim C q s h0 => by
      cases q <;> simp [hComMulNetP0Word, h0, p0TagOf, p0Branch, mulNetQTag, mulNetQArgs,
        mulNetQWireTag, mulNetQWireArgs, mulNetQEquiv, tagOf1, tagOf2])

/-- Isolated party-`1` outer-network handler `hComMulNetP1Word` is uniform strict oracle PPT over
`mulPartyIface`. -/
private theorem oppt_hComMulNetP1Word {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulNetP1Word (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2 x.1.2) :=
  oppt_netParty hcap 1 p1TagOf p1Branch oppt_p1Branch 5 hComMulNetP1Word
    (fun c κ C q s h1 => by
      cases q <;> simp [hComMulNetP1Word, h1, mulNetQTag, mulNetQWireTag, mulNetQEquiv, tagOf1,
        tagOf2])
    (fun c κ lim C q s h1 => by
      cases q <;> simp [hComMulNetP1Word, h1, p1TagOf, p1Branch, mulNetQTag, mulNetQArgs,
        mulNetQWireTag, mulNetQWireArgs, mulNetQEquiv, tagOf1, tagOf2])

/-- Combined outer-network handler `hComMulNetHandleWord` is uniform strict oracle PPT over
`mulPartyIface`. -/
theorem oppt_hComMulNetHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulNetHandleWord (cap x.1.1.secParam) x.1.1.secParam x.1.1.corrupted x.2 x.1.2) := by
  have ht := computable_mulNetQTag
  have ha := computable_mulNetQArgs
  have htp : ComputableInPolyTime
      (fun x : (PPTParam 2 × HComMulHybridWordState) × MulNetQ =>
        (mulNetQTag x.2, (mulNetQArgs x.2).party))
      encMulNetCall (encProd (encFinEnum (Fin 18)) encFin2) := by realize_ppt
  have hisP0 := (ComputableInPolyTime.of_finite (encOut := encBool) isP0Tag).comp htp
  refine (mulOppt_cond hisP0 (oppt_hComMulNetP0Word hcap) (oppt_hComMulNetP1Word hcap)).congr
    fun ⟨⟨_, _⟩, q⟩ _ _ _ => ?_
  cases q with
  | abortParty _ i => fin_cases i <;> rfl
  | _ => rfl

end Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

end
