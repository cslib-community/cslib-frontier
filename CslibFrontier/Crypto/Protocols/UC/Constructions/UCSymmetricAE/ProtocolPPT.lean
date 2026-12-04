/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Defs
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates for Ideal AE and the Real Symmetric AE Protocol

Certifies strict polynomial-time execution in the UC word model for the general ideal authenticated
encryption functionality `fae validMsg` and the real pre-shared-key protocol `aeProtocol E`.

## Main results

* `Cslib.Crypto.Protocols.UC.fae_isPPT`: `fae validMsg` is strict-PPT whenever `validMsg` is
  computable in polynomial time.
* `Cslib.Crypto.Protocols.UC.aeProtocol_isPPT`: `aeProtocol E` is strict-PPT for every
  `SymmetricCipher` `E`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime (fst snd id' ite optionIsSome sumInl sumInr)

attribute [local fun_prop] computable_decryptChecked

namespace UCSymmetricAEInternal

/-- Wire encoding of the associative ciphertext-to-plaintext table `List (List Bool × List Bool)`
as a framed list of `(ciphertext, plaintext)` bit-string pairs. -/
abbrev encAETable : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- Moving a pending message `m` into `table` via `insertTableIfAbsent table c m` grows the
combined encoded length by at most `4 * c.length + 1` bits. -/
theorem length_move_pending_to_table (table : List (List Bool × List Bool))
    (c m : List Bool) (rLen : ℕ) :
    (delimit (encSilentOption encBits none)).length + (rLen + (encAETable
      (insertTableIfAbsent table c m)).length) ≤
    (delimit (encSilentOption encBits (some m))).length + (rLen + (encAETable table).length) +
      (4 * c.length + 1) := by
  unfold insertTableIfAbsent
  split_ifs
  · simp only [encAETable, encSilentOption_none, encSilentOption_some, encBits_apply,
      length_delimit, List.length_nil, List.length_cons]; omega
  · simp only [encAETable, encSilentOption_none, encSilentOption_some, encBits_apply, encList_cons,
      List.length_append, length_delimit, length_encProd, List.length_nil, List.length_cons]
    omega

/-- Decoded `.send m` payload length on `aePartyPort` is at most the raw request length. -/
theorem length_aePartyPort_send (req m : List Bool)
    (hm : (aePartyPort.queryDecoder.decode req).2 = .send m) : m.length ≤ req.length := by
  dsimp only [aePartyPort, WordPort.party, aeInputPort, decAEInput, Decoder.mapEquiv, Decoder.map,
    Decoder.pair, Decoder.sum, Decoder.bits] at hm
  rw [Equiv.symm_apply_eq] at hm; split_ifs at hm with h
  · cases hm
  · simp only [aeInputEquiv, Equiv.coe_fn_mk, encAEInput_toSum, Sum.inl.injEq, id_eq] at hm
    subst hm; have h1 := length_dropDelimited_le req; simp only [List.length_tail]; omega

/-- Decoded `.deliverRecv c` payload length on `aeNetPort` is at most the raw request length. -/
theorem length_aeNetPort_deliverRecv (req c : List Bool)
    (hc : aeNetPort.queryDecoder.decode req = .deliverRecv c) : c.length ≤ req.length := by
  dsimp only [aeNetPort, decAENetQ, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.bits] at hc
  rw [Equiv.symm_apply_eq] at hc; split_ifs at hc with h1 h2
  · cases hc
  · simp only [aeNetQEquiv, Equiv.coe_fn_mk, encAENetQ_toSum, Sum.inr.injEq, Sum.inl.injEq,
      id_eq] at hc
    subst hc; simp only [List.length_tail]; omega
  · cases hc

/-- Associative lookup on `encAETable` is computable in polynomial time. -/
theorem computable_lookup_bits :
    ComputableInPolyTime (fun p : List (List Bool × List Bool) × List Bool => p.1.lookup p.2)
      (encProd encAETable encBits) (encSilentOption encBits) :=
  (ComputableInPolyTime.listLookup encBits encBits).comp
    ((snd encAETable encBits).prod (fst encAETable encBits))

/-- First-write-wins table insertion `insertTableIfAbsent` is computable in polynomial time. -/
theorem computable_insertTableIfAbsent :
    ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × (List Bool × List Bool) =>
        insertTableIfAbsent p.1 p.2.1 p.2.2)
      (encProd encAETable (encProd encBits encBits)) encAETable := by
  have hpair : ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × (List Bool × List Bool) => (p.1, p.2.1))
      (encProd encAETable (encProd encBits encBits)) (encProd encAETable encBits) := by
    polytime
  exact ite (optionIsSome (computable_lookup_bits.comp hpair)) (by fun_prop) (by polytime)

end UCSymmetricAEInternal

open UCSymmetricAEInternal

attribute [local fun_prop] computable_lookup_bits computable_insertTableIfAbsent

private theorem length_aeBackPort_deliverSend (req c : List Bool)
    (hc : aeBackPort.queryDecoder.decode req = .deliverSend c) : c.length ≤ req.length := by
  dsimp only [aeBackPort, decAEBackQ, Decoder.mapEquiv, Decoder.map, Decoder.sum,
    Decoder.bits] at hc
  rw [Equiv.symm_apply_eq] at hc; split_ifs at hc with h1 h2
  · cases hc
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, encAEBackQ_toSum, Sum.inr.injEq, Sum.inl.injEq,
      id_eq] at hc
    subst hc; simp only [List.length_tail]; omega
  · cases hc

private theorem length_aeBackPort_deliverRecv (req c : List Bool) (m? : Option (List Bool))
    (hc : aeBackPort.queryDecoder.decode req = .deliverRecv c m?) :
    (match m? with | none => 1 | some m => m.length + 2) ≤ req.length + 1 ∧
      c.length ≤ req.length := by
  dsimp only [aeBackPort, decAEBackQ, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.pair,
    Decoder.bits, Decoder.option] at hc
  rw [Equiv.symm_apply_eq] at hc
  split_ifs at hc with h1 h2 h3
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, encAEBackQ_toSum, Sum.inr.injEq, Prod.mk.injEq,
      id_eq] at hc
    rcases hc with ⟨rfl, rfl⟩
    have hu := length_undelimit_le req.tail.tail; simp only [List.length_tail] at hu
    exact ⟨by dsimp only; omega, by omega⟩
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, encAEBackQ_toSum, Sum.inr.injEq, Prod.mk.injEq,
      id_eq] at hc
    rcases hc with ⟨rfl, rfl⟩; dsimp only
    have hu := length_undelimit_le req.tail.tail
    have hd := length_dropDelimited_le req.tail.tail
    simp only [List.length_tail] at hu hd
    cases htail : dropDelimited req.tail.tail with
    | nil => simp [htail] at h3
    | cons _ _ =>
      rw [htail, List.length_cons] at hd; simp only [List.tail_cons]; exact ⟨by omega, by omega⟩
  · cases hc
  · cases hc
@[local fun_prop] private theorem fp_finset_nonempty :
    ComputableInPolyTime (fun C : Finset (Fin 2) => decide C.Nonempty)
      (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
@[local fun_prop] private theorem fp_aeOutput_received :
    ComputableInPolyTime AEOutput.received (encSilentOption encBits) encAEOutput :=
  ComputableInPolyTime.of_eq fun _ => rfl
private theorem eq_of_mem_eval_pure_support {α : Type} {a b : α}
    (h : a ∈ (ProbComp.eval (pure b)).support) : a = b := by
  rw [ProbComp.eval_pure] at h; exact (PMF.mem_support_pure_iff (a := b) (a' := a)).mp h

/-! ### Shared party-step polytime and length-preservation helpers -/

private theorem partyStep_poly {Ctx S R : Type} {encCtx : Ctx ↪ List Bool}
    {encS : S ↪ List Bool} {encR : R ↪ List Bool}
    {pend : S → Option (List Bool)} {rdy : S → Option R}
    {setPend : S → Option (List Bool) → S} {setRdy : S → Option R → S}
    {valid : Ctx → S → List Bool → Bool} {resolve : Ctx → S → R → Option (List Bool)}
    (hpend : ComputableInPolyTime pend encS (encSilentOption encBits))
    (hrdy : ComputableInPolyTime rdy encS (encSilentOption encR))
    (hsetP : ComputableInPolyTime (fun p : S × Option (List Bool) => setPend p.1 p.2)
      (encProd encS (encSilentOption encBits)) encS)
    (hsetR : ComputableInPolyTime (fun p : S × Option R => setRdy p.1 p.2)
      (encProd encS (encSilentOption encR)) encS)
    (hvalid : ComputableInPolyTime (fun p : (Ctx × S) × List Bool => valid p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx encS) encBits) encBool)
    (hres : ComputableInPolyTime (fun p : (Ctx × S) × R => resolve p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx encS) encR) (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun x : (Ctx × S) × (Fin 2 × AEInput) =>
        if x.2.1 = 0 then match x.2.2 with
          | .send m => if (pend x.1.2).isNone && valid x.1.1 x.1.2 m then
              ((none : Option AEOutput), setPend x.1.2 (some m)) else (none, x.1.2)
          | .poll => (none, x.1.2)
        else match x.2.2 with
          | .poll => match rdy x.1.2 with
            | none => (none, x.1.2)
            | some r => (some (.received (resolve x.1.1 x.1.2 r)), setRdy x.1.2 none)
          | .send _ => (none, x.1.2))
      (encProd (encProd encCtx encS) (encProd (encFinEnum (Fin 2)) encAEInput))
      (encProd (encSilentOption encAEOutput) encS) := by
  let step (x : (Ctx × S) × (Fin 2 × AEInput)) : Option AEOutput × S :=
    if x.2.1 = 0 then
      match aeInputEquiv x.2.2 with
      | .inl m => if (pend x.1.2).isNone && valid x.1.1 x.1.2 m then
          (none, setPend x.1.2 (some m)) else (none, x.1.2)
      | .inr () => (none, x.1.2)
    else
      match aeInputEquiv x.2.2 with
      | .inl _ => (none, x.1.2)
      | .inr () => match rdy x.1.2 with
        | none => (none, x.1.2)
        | some r => (some (.received (resolve x.1.1 x.1.2 r)), setRdy x.1.2 none)
  have hIn : ComputableInPolyTime aeInputEquiv encAEInput (encSum encBits encUnit) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hstep : ComputableInPolyTime step
      (encProd (encProd encCtx encS) (encProd (encFinEnum (Fin 2)) encAEInput))
      (encProd (encSilentOption encAEOutput) encS) := by
    realize_ppt [step]
  exact hstep.of_enc_eq fun ⟨⟨c, s⟩, ⟨i, inp⟩⟩ => by
    dsimp only [step]
    by_cases h : i = 0 <;> cases inp <;>
      simp only [h, ↓reduceIte, aeInputEquiv, Equiv.coe_fn_mk, encAEInput_toSum]

private theorem partyStep_preserve {S R : Type} {encS : S ↪ List Bool}
    {pend : S → Option (List Bool)} {rdy : S → Option R}
    {setPend : S → Option (List Bool) → S} {setRdy : S → Option R → S}
    {valid : List Bool → Bool} {resolve : R → Option (List Bool)}
    {req : List Bool} {s : S} {B : ℕ}
    (hset : ∀ m, pend s = none → m.length ≤ req.length →
      (encS (setPend s (some m))).length ≤ (encS s).length + B)
    (hclr : ∀ r, rdy s = some r → (encS (setRdy s none)).length ≤ (encS s).length + B) :
    (encS (if (aePartyPort.queryDecoder.decode req).1 = 0 then
      match (aePartyPort.queryDecoder.decode req).2 with
      | .send m => if (pend s).isNone && valid m then (none, setPend s (some m)) else (none, s)
      | .poll => (none, s)
    else match (aePartyPort.queryDecoder.decode req).2 with
      | .poll => match rdy s with
        | none => (none, s) | some r => (some (AEOutput.received (resolve r)), setRdy s none)
      | .send _ => (none, s)).2).length ≤ (encS s).length + B := by
  by_cases h0 : (aePartyPort.queryDecoder.decode req).1 = 0
  · simp only [h0, ↓reduceIte]
    cases hq : (aePartyPort.queryDecoder.decode req).2 with
    | poll => dsimp only; omega
    | send m =>
      by_cases hok : ((pend s).isNone && valid m) = true
      · simp only [hok, ↓reduceIte]
        have hnone : pend s = none := by
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hok; exact hok.1
        exact hset m hnone (length_aePartyPort_send req m hq)
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [h0, ↓reduceIte]
    cases (aePartyPort.queryDecoder.decode req).2 with
    | send _ => dsimp only; omega
    | poll => cases hr : rdy s with | none => dsimp only; omega | some r => exact hclr r hr

/-! ### 1. Strict-PPT certificate for `fae` -/

private port_equiv aeReady1Equiv : AEReady1 ≃ List Bool ⊕ Option (List Bool) where
  | .tableRef c <=> .inl c
  | .plaintext m? <=> .inr m?
/-- Reducible wire encoding of `AEReady1` as `List Bool ⊕ Option (List Bool)`. -/
private abbrev encAEReady1 : AEReady1 ↪ List Bool :=
  aeReady1Equiv.toEmbedding.trans (encSum encBits (encSilentOption encBits))
private def aeReady1Decoder : Decoder encAEReady1 :=
  (Decoder.sum Decoder.bits (Decoder.option Decoder.bits)).mapEquiv aeReady1Equiv
private theorem encAEReady1_tableRef (c : List Bool) :
    encAEReady1 (.tableRef c) = encSum encBits (encSilentOption encBits) (.inl c) := rfl
private theorem encAEReady1_plaintext (m? : Option (List Bool)) :
    encAEReady1 (.plaintext m?) = encSum encBits (encSilentOption encBits) (.inr m?) := rfl
@[local fun_prop] private theorem fp_aeReady1_tableRef :
    ComputableInPolyTime AEReady1.tableRef encBits encAEReady1 :=
  (sumInl encBits (encSilentOption encBits)).of_enc_eq fun _ => rfl
@[local fun_prop] private theorem fp_aeReady1_plaintext :
    ComputableInPolyTime AEReady1.plaintext (encSilentOption encBits) encAEReady1 :=
  (sumInr encBits (encSilentOption encBits)).of_enc_eq fun _ => rfl

private dec_structure encAEState aeStateDecoder : AEState where
  secParam : Decoder.unary, anyCorrupt : Decoder.bool, pending0 : (Decoder.option Decoder.bits),
  ready1 : (Decoder.option aeReady1Decoder),
  table : (Decoder.list (Decoder.pair Decoder.bits Decoder.bits))
private def aeStateCodec : WordCodec AEState := .ofDecoder aeStateDecoder

private theorem fae_onInput_poly (validMsg : ℕ → List Bool → Bool)
    (hvalid : ComputableInPolyTime (fun p => validMsg p.1 p.2) (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let q := aePartyPort.queryDecoder.decode p.1
        let r := AEState.input validMsg q.1 q.2 (aeStateCodec.decode p.2)
        (aePartyPort.reply r.1, aeStateCodec.enc r.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
  have hReady : ComputableInPolyTime aeReady1Equiv encAEReady1
      (encSum encBits (encSilentOption encBits)) := ComputableInPolyTime.of_eq fun _ => rfl
  have hres : ComputableInPolyTime (fun p : (Unit × AEState) × AEReady1 => p.2.resolve p.1.2.table)
      (encProd (encProd encUnit encAEState) encAEReady1) (encSilentOption encBits) := by
    have hbase : ComputableInPolyTime
        (fun p : (Unit × AEState) × AEReady1 =>
          match aeReady1Equiv p.2 with
          | .inl c => p.1.2.table.lookup c
          | .inr m? => m?)
        (encProd (encProd encUnit encAEState) encAEReady1) (encSilentOption encBits) := by
      realize_ppt
    exact hbase.of_enc_eq fun ⟨_, r⟩ => by cases r <;> rfl
  have htyped := partyStep_poly (encCtx := encUnit) (encS := encAEState) (encR := encAEReady1)
    (pend := AEState.pending0) (rdy := AEState.ready1)
    (setPend := fun s p => { s with pending0 := p }) (setRdy := fun s r => { s with ready1 := r })
    (valid := fun _ s m => validMsg s.secParam m) (resolve := fun _ s r => r.resolve s.table)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hres
  have hrun := htyped.comp (by
    have hdec := aeStateDecoder.computableInPolyTime
    have hq := aePartyPort.queryDecoder.computableInPolyTime
    realize_ppt : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (((), aeStateDecoder.decode p.2), aePartyPort.queryDecoder.decode p.1))
      (encProd encBits encBits)
      (encProd (encProd encUnit encAEState) (encProd (encFinEnum (Fin 2)) encAEInput)))
  exact (hrun.fst'.encoding_comp.prod hrun.snd'.encoding_comp).of_enc_eq fun x => by
    apply congrArg (encProd encBits encBits)
    dsimp only [Function.comp_def, AEState.input, aeStateCodec]
    cases (aePartyPort.queryDecoder.decode x.1).2 with
    | send _ => rfl
    | poll => cases (aeStateDecoder.decode x.2).ready1 <;> rfl

private theorem fae_onBackdoor_poly (validMsg : ℕ → List Bool → Bool)
    (hvalid : ComputableInPolyTime (fun p => validMsg p.1 p.2) (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r :=
          AEState.backdoor validMsg (aeBackPort.queryDecoder.decode p.1) (aeStateCodec.decode p.2)
        (aeBackPort.reply r.1, aeStateCodec.enc r.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
  let step (p : List Bool × List Bool) : AEBackR × AEState :=
    let s := aeStateDecoder.decode p.2
    match aeBackQEquiv (aeBackPort.queryDecoder.decode p.1) with
    | .inl () =>
      (AEBackR.pendingSend (s.pending0.map fun m =>
        if s.anyCorrupt then .plaintext m else .leakage m.length), s)
    | .inr (.inl c) =>
      match s.pending0 with
      | none => (AEBackR.ack, s)
      | some m => (AEBackR.ack,
          { s with
            pending0 := none
            table := if s.anyCorrupt then s.table else insertTableIfAbsent s.table c m })
    | .inr (.inr r) =>
      (AEBackR.ack, { s with
        ready1 := some (if s.anyCorrupt then
          .plaintext (match r.2 with
            | none => none
            | some m => if validMsg s.secParam m then some m else none)
          else .tableRef r.1) })
  have hBackQ : ComputableInPolyTime aeBackQEquiv encAEBackQ
      (encSum encUnit (encSum encBits (encProd encBits (encSilentOption encBits)))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hdec := aeStateDecoder.computableInPolyTime
  have hq := aeBackPort.queryDecoder.computableInPolyTime
  have hstep : ComputableInPolyTime step (encProd encBits encBits)
      (encProd encAEBackR encAEState) := by
    realize_ppt [step]
  exact (hstep.fst'.encoding_comp.prod hstep.snd'.encoding_comp).of_enc_eq fun ⟨q, sw⟩ => by
    apply congrArg (encProd encBits encBits)
    dsimp only [Function.comp_def, step, AEState.backdoor, aeStateCodec]
    cases aeBackPort.queryDecoder.decode q with
    | readPendingSend => rfl
    | deliverSend _ =>
      dsimp only [aeBackQEquiv, Equiv.coe_fn_mk, encAEBackQ_toSum]
      cases (aeStateDecoder.decode sw).pending0 <;> rfl
    | deliverRecv _ m? =>
      dsimp only [aeBackQEquiv, Equiv.coe_fn_mk, encAEBackQ_toSum]
      by_cases hc : (aeStateDecoder.decode sw).anyCorrupt
      · cases m? with
        | none => simp only [hc, ↓reduceIte, Option.filter_none]; rfl
        | some m => by_cases hv : validMsg (aeStateDecoder.decode sw).secParam m <;>
            simp only [hc, ↓reduceIte, Option.filter_some, hv] <;> rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem fae_preserve_onBackdoor (validMsg : ℕ → List Bool → Bool)
    (req : List Bool) (s : AEState) :
    (encAEState (AEState.backdoor validMsg (aeBackPort.queryDecoder.decode req) s).2).length ≤
      (encAEState s).length + (4 * req.length + 24) := by
  dsimp only [AEState.backdoor]
  cases hq : aeBackPort.queryDecoder.decode req with
  | readPendingSend => dsimp only; omega
  | deliverSend c =>
    cases hp : s.pending0 with
    | none => dsimp only; omega
    | some m =>
      have hc := length_aeBackPort_deliverSend req c hq
      have hmove := length_move_pending_to_table s.table c m
        (delimit (encSilentOption encAEReady1 s.ready1)).length
      by_cases hcorr : s.anyCorrupt = true
      · simp only [hcorr, ↓reduceIte]; enc_len [encAEState_apply, hp]
      · simp only [hcorr, Bool.false_eq_true, ↓reduceIte]
        enc_len [encAEState_apply, hp, encAETable] at hmove ⊢
  | deliverRecv c m? =>
    obtain ⟨hm, hc⟩ := length_aeBackPort_deliverRecv req c m? hq
    have hready :
        (encAEReady1 (if s.anyCorrupt then .plaintext (m?.filter (validMsg s.secParam))
          else .tableRef c)).length ≤ req.length + 3 := by
      split_ifs
      · cases m? with
        | none => enc_len [encAEReady1_plaintext, Option.filter_none]
        | some m =>
          dsimp only at hm
          by_cases hv : validMsg s.secParam m = true <;>
            simp only [Option.filter_some, hv, ↓reduceIte, Bool.false_eq_true] <;>
            enc_len [encAEReady1_plaintext]
      · enc_len [encAEReady1_tableRef]
    enc_len [encAEState_apply]

/-- The ideal AE functionality `fae validMsg` is strict-PPT whenever `validMsg` is polytime. -/
theorem fae_isPPT (validMsg : ℕ → List Bool → Bool)
    (hvalid : ComputableInPolyTime (fun p => validMsg p.1 p.2) (encProd encUnary encBits) encBool) :
    (fae validMsg).IsPPT aePartyPort aeBackPort := by
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) =>
        encAEState { secParam := p.1, anyCorrupt := decide p.2.Nonempty })
      (encProd encUnary (encFinite (Finset (Fin 2)))) encBits := by
    realize_ppt
  refine ⟨{
    stateCodec := aeStateCodec
    init := hinit.isPPTOn.congr fun _ => by simp only [fae, aeStateCodec, map_pure]; rfl
    onInput := (fae_onInput_poly validMsg hvalid).isPPTOn.congr fun ⟨_, _⟩ => by
      simp only [IdealFunctionality.wordStep, fae, StateT.run, map_pure]; rfl
    onBackdoor := (fae_onBackdoor_poly validMsg hvalid).isPPTOn.congr fun ⟨_, _⟩ => by
      simp only [IdealFunctionality.wordStep, fae, StateT.run, map_pure]; rfl
    normalize := aeStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req => 4 * req.length + 24
    growth_poly := PolyBounded.of_forall_le 28 1 fun req => by simp [pow_one]; omega
    preserve_onInput := fun req (s : AEState) result hres => by
      simp only [fae, StateT.run] at hres
      obtain rfl := eq_of_mem_eval_pure_support hres
      change (encAEState (AEState.input validMsg (aePartyPort.queryDecoder.decode req).1
        (aePartyPort.queryDecoder.decode req).2 s).2).length ≤
        (encAEState s).length + (4 * req.length + 24)
      dsimp only [AEState.input]
      refine le_trans ?_ (partyStep_preserve (encS := encAEState) (pend := AEState.pending0)
        (rdy := AEState.ready1) (setPend := fun st p => { st with pending0 := p })
        (setRdy := fun st r => { st with ready1 := r }) (valid := validMsg s.secParam)
        (resolve := fun r => r.resolve s.table) (req := req) (s := s) (B := 4 * req.length + 24)
        (fun _ hnone hm => by enc_len [encAEState_apply, hnone])
        (fun _ hr => by enc_len [encAEState_apply, hr]))
      cases (aePartyPort.queryDecoder.decode req).2 with
      | send _ => exact le_rfl | poll => cases s.ready1 <;> exact le_rfl
    preserve_onBackdoor := fun req s result hres => by
      simp only [fae, StateT.run] at hres
      obtain rfl := eq_of_mem_eval_pure_support hres
      exact fae_preserve_onBackdoor validMsg req s }⟩

/-! ### 2. Strict-PPT certificate for `aeProtocol E` -/

private dec_structure encRealAEState realAEStateDecoder : RealAEState where
  key : Decoder.bits, pending0 : (Decoder.option Decoder.bits),
  ready1 : (Decoder.option Decoder.bits)
private def realAEStateCodec : WordCodec RealAEState := .ofDecoder realAEStateDecoder
private abbrev ProtoCall : Type := PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool
private noncomputable abbrev encProtoCall : ProtoCall ↪ List Bool :=
  encHandlerCall (encPPTParam 2)
    (encFinite (WordInterface.protocol aePartyPort aeNetPort).Channel) encBits
@[local fun_prop] private theorem fp_aeNetReply :
    ComputableInPolyTime aeNetPort.reply (encSilentOption encBits) encBits := id'.encoding_comp
private def aeProtoPartyStep (E : SymmetricCipher) (x : ProtoCall) : List Bool × List Bool :=
  let q := aePartyPort.queryDecoder.decode x.2.1.2
  let r := RealAEState.partyStep E x.1.secParam q.1 q.2 (realAEStateCodec.decode x.2.2)
  (aePartyPort.reply r.1, realAEStateCodec.enc r.2)
private def aeProtoNetStep (E : SymmetricCipher) (x : ProtoCall) :
    ProbComp (List Bool × List Bool) :=
  (fun r => (aeNetPort.reply r.1, realAEStateCodec.enc r.2)) <$>
    RealAEState.netStep E x.1.secParam x.1.corrupted
      (aeNetPort.queryDecoder.decode x.2.1.2) (realAEStateCodec.decode x.2.2)

private theorem aeProtocol_party_poly (E : SymmetricCipher) :
    ComputableInPolyTime (aeProtoPartyStep E) encProtoCall (encProd encBits encBits) := by
  have htyped := partyStep_poly (encCtx := encUnary) (encS := encRealAEState) (encR := encBits)
    (pend := RealAEState.pending0) (rdy := RealAEState.ready1)
    (setPend := fun s p => { s with pending0 := p }) (setRdy := fun s r => { s with ready1 := r })
    (valid := fun κ _ m => m.length == κ) (resolve := fun κ s c => decryptChecked E κ s.key c)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)
  have hrun := htyped.comp (by
    have hdec := realAEStateDecoder.computableInPolyTime
    have hq := aePartyPort.queryDecoder.computableInPolyTime
    realize_ppt [encProtoCall] : ComputableInPolyTime
      (fun x : ProtoCall =>
        ((x.1.secParam, realAEStateDecoder.decode x.2.2), aePartyPort.queryDecoder.decode x.2.1.2))
      encProtoCall
      (encProd (encProd encUnary encRealAEState) (encProd (encFinEnum (Fin 2)) encAEInput)))
  exact (hrun.fst'.encoding_comp.prod hrun.snd'.encoding_comp).of_enc_eq fun x => by
    apply congrArg (encProd encBits encBits)
    dsimp only [Function.comp_def, aeProtoPartyStep, RealAEState.partyStep, realAEStateCodec]
    cases (aePartyPort.queryDecoder.decode x.2.1.2).2 with
    | send _ => rfl
    | poll => cases (realAEStateDecoder.decode x.2.2).ready1 <;> rfl

private theorem aeProtocol_net_ppt (E : SymmetricCipher) :
    IsPPTOn encProtoCall (encProd encBits encBits) (aeProtoNetStep E) := by
  let step (x : ProtoCall) : ProbComp (List Bool × List Bool) :=
    let s := realAEStateDecoder.decode x.2.2
    match aeNetQEquiv (aeNetPort.queryDecoder.decode x.2.1.2) with
    | .inl () =>
      match s.pending0 with
      | none => pure (aeNetPort.reply none, encRealAEState s)
      | some m =>
        (fun c => (aeNetPort.reply (some c), encRealAEState { s with pending0 := none })) <$>
          E.encrypt x.1.secParam s.key m
    | .inr (.inl c) => pure (aeNetPort.reply none, encRealAEState { s with ready1 := some c })
    | .inr (.inr ()) =>
      pure (aeNetPort.reply (if x.1.corrupted.Nonempty then some s.key else none),
        encRealAEState s)
  have hstep : IsPPTOn encProtoCall (encProd encBits encBits) step := by
    have henc := E.encrypt_ppt
    have hNetQ : ComputableInPolyTime aeNetQEquiv encAENetQ
        (encSum encUnit (encSum encBits encUnit)) := ComputableInPolyTime.of_eq fun _ => rfl
    have hdec := realAEStateDecoder.computableInPolyTime
    have hq := aeNetPort.queryDecoder.computableInPolyTime
    realize_ppt [step, encProtoCall]
  exact hstep.congr fun x => by
    dsimp only [step, aeProtoNetStep, RealAEState.netStep, realAEStateCodec]
    cases aeNetPort.queryDecoder.decode x.2.1.2 with
    | deliverSend =>
      dsimp only [aeNetQEquiv, Equiv.coe_fn_mk, encAENetQ_toSum]
      cases (realAEStateDecoder.decode x.2.2).pending0 with
      | none => simp only [map_pure]
      | some _ => simp only [ProbComp.eval_map, PMF.map_comp]; rfl
    | deliverRecv _ => simp only [aeNetQEquiv, Equiv.coe_fn_mk, encAENetQ_toSum, map_pure]
    | getKey => simp only [aeNetQEquiv, Equiv.coe_fn_mk, encAENetQ_toSum, map_pure]

private theorem aeProtocol_preserve (E : SymmetricCipher) (p : PPTParam 2)
    (request : (WordInterface.protocol aePartyPort aeNetPort).Channel × List Bool)
    (s : RealAEState) (result : List Bool × List Bool)
    (hres : result ∈ OracleComp.support
      (wordHandle (aeProtocol E) WordInterface.empty
        (WordInterface.protocol aePartyPort aeNetPort) (fun _ _ => realAEStateCodec)
        p request (realAEStateCodec.enc s))) :
    result.2.length ≤ (realAEStateCodec.enc s).length + (4 * request.2.length + 12) := by
  rcases request with ⟨ch, req⟩
  dsimp only [wordHandle] at hres; rw [OracleComp.mem_supportWith_map_iff] at hres
  obtain ⟨y, hy, rfl⟩ := hres; rw [realAEStateCodec.decode_enc] at hy
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · change y ∈ OracleComp.supportWith (fun _ => Set.univ)
      (pure (RealAEState.partyStep E p.secParam (aePartyPort.queryDecoder.decode req).1
        (aePartyPort.queryDecoder.decode req).2 s)) at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    change (encRealAEState (RealAEState.partyStep E p.secParam
      (aePartyPort.queryDecoder.decode req).1 (aePartyPort.queryDecoder.decode req).2 s).2).length ≤
      (encRealAEState s).length + (4 * req.length + 12)
    dsimp only [RealAEState.partyStep]
    refine le_trans ?_ (partyStep_preserve (encS := encRealAEState) (pend := RealAEState.pending0)
      (rdy := RealAEState.ready1) (setPend := fun st p => { st with pending0 := p })
      (setRdy := fun st r => { st with ready1 := r }) (valid := fun m => m.length == p.secParam)
      (resolve := decryptChecked E p.secParam s.key) (req := req) (s := s)
      (B := 4 * req.length + 12)
      (fun _ hnone hm => by enc_len [encRealAEState_apply, hnone])
      (fun _ hr => by enc_len [encRealAEState_apply, hr]))
    cases (aePartyPort.queryDecoder.decode req).2 with
    | send _ => exact le_rfl | poll => cases s.ready1 <;> exact le_rfl
  · change y ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (ProbOracleComp.sample (RealAEState.netStep E p.secParam p.corrupted
          (aeNetPort.queryDecoder.decode req) s))) at hy
    change (encRealAEState y.2).length ≤ (encRealAEState s).length + (4 * req.length + 12)
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample] at hy
    cases hq : aeNetPort.queryDecoder.decode req with
    | deliverSend =>
      simp only [hq, RealAEState.netStep] at hy
      cases hp : s.pending0 with
      | none =>
        simp only [hp] at hy; obtain rfl := eq_of_mem_eval_pure_support hy; dsimp only; omega
      | some _ =>
        simp only [hp, ProbComp.eval_map] at hy
        obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        enc_len [encRealAEState_apply, hp]
    | deliverRecv ct =>
      simp only [hq, RealAEState.netStep] at hy; obtain rfl := eq_of_mem_eval_pure_support hy
      have hc := length_aeNetPort_deliverRecv req ct hq; enc_len [encRealAEState_apply]
    | getKey =>
      simp only [hq, RealAEState.netStep] at hy
      obtain rfl := eq_of_mem_eval_pure_support hy; dsimp only; omega

/-- The real AE protocol `aeProtocol E` is strict-PPT for any `SymmetricCipher`. -/
theorem aeProtocol_isPPT (E : SymmetricCipher) :
    (aeProtocol E).IsPPT aePartyPort aeNetPort := by
  have hInit : IsPPTOn (encPPTParam 2) encBits
      (fun p : PPTParam 2 =>
        realAEStateCodec.enc <$> (aeProtocol E p.secParam p.corrupted).init) :=
    ((E.isPPTOn_keyGen_comp (by
      realize_ppt : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
        (encPPTParam 2) encUnary)).map
      (by realize_ppt : ComputableInPolyTime
        (fun k : List Bool => encRealAEState { key := k }) encBits encBits)).congr fun _ => by
      simp only [aeProtocol, realAEStateCodec, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]; rfl
  have hTag : ComputableInPolyTime (fun x : ProtoCall => x.2.1.1)
      encProtoCall (encFinite (Unit ⊕ Unit)) := by unfold encProtoCall encHandlerCall; realize_ppt
  let branch : (Unit ⊕ Unit) → ProtoCall →
      WordOracleComp WordInterface.empty.Channel (List Bool × List Bool)
    | .inl (), x => ProbOracleComp.sample (pure (aeProtoPartyStep E x))
    | .inr (), x => ProbOracleComp.sample (aeProtoNetStep E x)
  have hHandle := IsOraclePPTOn.finite_cases (branch := branch) hTag fun ch => by
    rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact (aeProtocol_party_poly E).isPPTOn.isOraclePPTOn
    · exact (aeProtocol_net_ppt E).isOraclePPTOn
  refine ⟨{
    codec := fun _ _ => realAEStateCodec
    init := hInit
    handle := hHandle.congr fun ⟨_, ⟨ch, _⟩, _⟩ _ _ _ => by
      rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · simp [branch, aeProtoPartyStep, wordHandle, aeProtocol, ProbOracleComp.lowerWith,
          WordInterface.protocol, WordInterface.sum, StateT.run]; rfl
      · simp [branch, aeProtoNetStep, wordHandle, aeProtocol, ProbOracleComp.lowerWith,
          WordInterface.protocol, WordInterface.sum, WordInterface.net, StateT.run]; rfl
    normalize := WordCodec.computable_normalize_ofDecoder realAEStateDecoder
    growth := fun _ req => 4 * req.length + 12
    growth_poly := PolyBounded.of_forall_le 16 1 fun pair => by
      simp only [length_encProd, encBits_apply, pow_one]; omega
    preserve := aeProtocol_preserve E }⟩

end Cslib.Crypto.Protocols.UC
