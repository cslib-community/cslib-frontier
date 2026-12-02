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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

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
open ComputableInPolyTime (fst snd const id' ite ite_decide bool_and' optionSome optionIsSome
  optionElimWithInput optionMapWithInput sumInl sumInr sumElim sumElimSnd sumElimWithInput)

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
    (delimit (encOption encBits none)).length + (rLen + (encAETable
      (insertTableIfAbsent table c m)).length) ≤
    (delimit (encOption encBits (some m))).length + (rLen + (encAETable table).length) +
      (4 * c.length + 1) := by
  unfold insertTableIfAbsent
  split_ifs
  · simp only [encAETable, encOption_none, encOption_some, encBits_apply, length_delimit,
      List.length_nil, List.length_cons]; omega
  · simp only [encAETable, encOption_none, encOption_some, encBits_apply, encList_cons,
      List.length_append, length_delimit, length_encProd, List.length_nil, List.length_cons]; omega

/-- Decoded `.send m` payload length on `aePartyPort` is at most the raw request length. -/
theorem length_aePartyPort_send (req m : List Bool)
    (hm : (aePartyPort.queryDecoder.decode req).2 = .send m) : m.length ≤ req.length := by
  dsimp only [aePartyPort, WordPort.party, aeInputPort, Decoder.mapEquiv, Decoder.map,
    Decoder.pair, Decoder.sum, Decoder.bits] at hm
  rw [Equiv.symm_apply_eq] at hm; split_ifs at hm with h
  · cases hm
  · simp only [aeInputEquiv, Equiv.coe_fn_mk, Sum.inl.injEq, id_eq] at hm
    subst hm; have h1 := length_dropDelimited_le req; simp only [List.length_tail]; omega

/-- Decoded `.deliverRecv c` payload length on `aeNetPort` is at most the raw request length. -/
theorem length_aeNetPort_deliverRecv (req c : List Bool)
    (hc : aeNetPort.queryDecoder.decode req = .deliverRecv c) : c.length ≤ req.length := by
  dsimp only [aeNetPort, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.bits] at hc
  rw [Equiv.symm_apply_eq] at hc; split_ifs at hc with h1 h2
  · cases hc
  · simp only [aeNetQEquiv, Equiv.coe_fn_mk, Sum.inr.injEq, Sum.inl.injEq, id_eq] at hc
    subst hc; simp only [List.length_tail]; omega
  · cases hc

/-- Associative lookup on `encAETable` is computable in polynomial time. -/
theorem computable_lookup_bits :
    ComputableInPolyTime (fun p : List (List Bool × List Bool) × List Bool => p.1.lookup p.2)
      (encProd encAETable encBits) (encOption encBits) :=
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
      (encProd encAETable (encProd encBits encBits)) (encProd encAETable encBits) := by polytime
  exact ite (optionIsSome (computable_lookup_bits.comp hpair)) (by fun_prop) (by polytime)

/-- Testing `Option.isNone` is computable in polynomial time. -/
theorem computable_option_isNone {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun o : Option α => o.isNone) (encOption enc) encBool :=
  (ComputableInPolyTime.bool_not.comp (optionIsSome (id' (encIn := encOption enc)))).of_enc_eq
    fun o => by cases o <;> rfl

end UCSymmetricAEInternal

open UCSymmetricAEInternal

attribute [local fun_prop] computable_lookup_bits computable_insertTableIfAbsent
  computable_option_isNone

private theorem length_aeBackPort_deliverSend (req c : List Bool)
    (hc : aeBackPort.queryDecoder.decode req = .deliverSend c) : c.length ≤ req.length := by
  dsimp only [aeBackPort, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.bits] at hc
  rw [Equiv.symm_apply_eq] at hc; split_ifs at hc with h1 h2
  · cases hc
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, Sum.inr.injEq, Sum.inl.injEq, id_eq] at hc
    subst hc; simp only [List.length_tail]; omega
  · cases hc

private theorem length_aeBackPort_deliverRecv (req c : List Bool) (m? : Option (List Bool))
    (hc : aeBackPort.queryDecoder.decode req = .deliverRecv c m?) :
    (match m? with | none => 1 | some m => m.length + 2) ≤ req.length + 1 ∧
      c.length ≤ req.length := by
  dsimp only [aeBackPort, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.pair, Decoder.bits,
    Decoder.option] at hc
  rw [Equiv.symm_apply_eq] at hc
  split_ifs at hc with h1 h2 h3
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, Sum.inr.injEq, Prod.mk.injEq, id_eq] at hc
    rcases hc with ⟨rfl, rfl⟩
    have hu := length_undelimit_le req.tail.tail; simp only [List.length_tail] at hu
    exact ⟨by dsimp only; omega, by omega⟩
  · simp only [aeBackQEquiv, Equiv.coe_fn_mk, Sum.inr.injEq, Prod.mk.injEq, id_eq] at hc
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

@[local fun_prop] private theorem fp_aeOutput_received :
    ComputableInPolyTime AEOutput.received (encOption encBits) encAEOutput :=
  ComputableInPolyTime.of_eq fun _ => rfl
@[local fun_prop] private theorem fp_aeBackPending_leakage :
    ComputableInPolyTime AEBackPending.leakage encUnary encAEBackPending :=
  (sumInl encUnary encBits).of_enc_eq fun _ => rfl
@[local fun_prop] private theorem fp_aeBackPending_plaintext :
    ComputableInPolyTime AEBackPending.plaintext encBits encAEBackPending :=
  (sumInr encUnary encBits).of_enc_eq fun _ => rfl
@[local fun_prop] private theorem fp_aeBackR_pendingSend :
    ComputableInPolyTime AEBackR.pendingSend (encOption encAEBackPending) encAEBackR :=
  (sumInl (encOption encAEBackPending) encUnit).of_enc_eq fun _ => rfl
private theorem fp_equiv {α β : Type} (e : α ≃ β) (eb : β ↪ List Bool) :
    ComputableInPolyTime e (e.toEmbedding.trans eb) eb := ComputableInPolyTime.of_eq fun _ => rfl
private theorem eq_of_mem_eval_pure_support {α : Type} {a b : α}
    (h : a ∈ (ProbComp.eval (pure b)).support) : a = b := by
  rw [ProbComp.eval_pure] at h; exact (PMF.mem_support_pure_iff (a := b) (a' := a)).mp h

private theorem fp_option_filter {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {p : α → β → Bool}
    (hp : ComputableInPolyTime (fun x : α × β => p x.1 x.2) (encProd ea eb) encBool) :
    ComputableInPolyTime (fun x : α × Option β => x.2.filter (p x.1))
      (encProd ea (encOption eb)) (encOption eb) :=
  (optionElimWithInput (body := fun (x : α × Option β) b => if p x.1 b then some b else none)
    (snd ea (encOption eb)) (const none)
    (ComputableInPolyTime.ite (hp.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))
      ((optionSome eb).comp (snd _ _)) (const none))).of_enc_eq fun ⟨_, o⟩ => by
    cases o <;> simp [Option.filter]

/-! ### Shared party-step polytime and length-preservation helpers -/

private theorem partyStep_poly {Ctx S R : Type} {encCtx : Ctx ↪ List Bool}
    {encS : S ↪ List Bool} {encR : R ↪ List Bool}
    {pend : S → Option (List Bool)} {rdy : S → Option R}
    {setPend : S → Option (List Bool) → S} {setRdy : S → Option R → S}
    {valid : Ctx → S → List Bool → Bool} {resolve : Ctx → S → R → Option (List Bool)}
    (hpend : ComputableInPolyTime pend encS (encOption encBits))
    (hrdy : ComputableInPolyTime rdy encS (encOption encR))
    (hsetP : ComputableInPolyTime (fun p : S × Option (List Bool) => setPend p.1 p.2)
      (encProd encS (encOption encBits)) encS)
    (hsetR : ComputableInPolyTime (fun p : S × Option R => setRdy p.1 p.2)
      (encProd encS (encOption encR)) encS)
    (hvalid : ComputableInPolyTime (fun p : (Ctx × S) × List Bool => valid p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx encS) encBits) encBool)
    (hres : ComputableInPolyTime (fun p : (Ctx × S) × R => resolve p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx encS) encR) (encOption encBits)) :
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
      (encProd (encOption encAEOutput) encS) := by
  let encCS := encProd encCtx encS
  let encOut := encProd (encOption encAEOutput) encS
  let fKeep (cs : Ctx × S) : Option AEOutput × S := (none, cs.2)
  let fSend (cs : Ctx × S) (m : List Bool) : Option AEOutput × S :=
    if (pend cs.2).isNone && valid cs.1 cs.2 m then (none, setPend cs.2 (some m)) else (none, cs.2)
  let fPoll (cs : Ctx × S) : Option AEOutput × S :=
    (rdy cs.2).elim (none, cs.2) fun r => (some (.received (resolve cs.1 cs.2 r)), setRdy cs.2 none)
  have hkeep : ComputableInPolyTime fKeep encCS encOut := (const none).prod (snd encCtx encS)
  have hsend : ComputableInPolyTime (fun y : (Ctx × S) × List Bool => fSend y.1 y.2)
      (encProd encCS encBits) encOut :=
    ComputableInPolyTime.ite
      (bool_and' (computable_option_isNone.comp (hpend.comp ((snd _ _).comp (fst _ _)))) hvalid)
      ((const none).prod
        (hsetP.comp (((snd _ _).comp (fst _ _)).prod ((optionSome encBits).comp (snd _ _)))))
      (hkeep.comp (fst encCS encBits))
  have hpoll : ComputableInPolyTime fPoll encCS encOut :=
    (optionElimWithInput (hrdy.comp (snd encCtx encS)) hkeep
      (((optionSome encAEOutput).comp (fp_aeOutput_received.comp hres)).prod
        (hsetR.comp (((snd _ _).comp (fst _ _)).prod (const (none : Option R)))))).of_enc_eq
      fun cs => by cases rdy cs.2 <;> rfl
  have hp0 := sumElimSnd (left := fSend) (right := fun cs (_ : Unit) => fKeep cs)
    hsend (hkeep.comp (fst encCS encUnit))
  have hp1 := sumElimSnd (left := fun cs (_ : List Bool) => fKeep cs)
    (right := fun cs (_ : Unit) => fPoll cs)
    (hkeep.comp (fst encCS encBits)) (hpoll.comp (fst encCS encUnit))
  let encPI := encProd (encFinEnum (Fin 2)) encAEInput
  have harg := (fst encCS encPI).prod
    ((fp_equiv aeInputEquiv (encSum encBits encUnit)).comp ((snd _ _).comp (snd encCS encPI)))
  have his0 : ComputableInPolyTime (fun x : (Ctx × S) × (Fin 2 × AEInput) => decide (x.2.1 = 0))
      (encProd encCS encPI) encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin 2 => decide (i = 0))).comp
      ((fst _ _).comp (snd encCS encPI))
  exact (ite_decide his0 (hp0.comp harg) (hp1.comp harg)).of_enc_eq fun ⟨⟨c, s⟩, ⟨i, inp⟩⟩ => by
    apply congrArg encOut; dsimp only [Function.comp_def, fKeep, fSend, fPoll]
    by_cases h : i = 0 <;> cases inp <;>
      simp only [h, ↓reduceIte, aeInputEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    cases rdy s <;> rfl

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

private def aeReady1Equiv : AEReady1 ≃ List Bool ⊕ Option (List Bool) where
  toFun | .tableRef c => .inl c | .plaintext m? => .inr m?
  invFun | .inl c => .tableRef c | .inr m? => .plaintext m?
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
/-- Reducible wire encoding of `AEReady1` as `List Bool ⊕ Option (List Bool)`. -/
private abbrev encAEReady1 : AEReady1 ↪ List Bool :=
  aeReady1Equiv.toEmbedding.trans (encSum encBits (encOption encBits))
private def aeReady1Decoder : Decoder encAEReady1 :=
  (Decoder.sum Decoder.bits (Decoder.option Decoder.bits)).mapEquiv aeReady1Equiv
private theorem encAEReady1_tableRef (c : List Bool) :
    encAEReady1 (.tableRef c) = encSum encBits (encOption encBits) (.inl c) := rfl
private theorem encAEReady1_plaintext (m? : Option (List Bool)) :
    encAEReady1 (.plaintext m?) = encSum encBits (encOption encBits) (.inr m?) := rfl
@[local fun_prop] private theorem fp_aeReady1_tableRef :
    ComputableInPolyTime AEReady1.tableRef encBits encAEReady1 :=
  (sumInl encBits (encOption encBits)).of_enc_eq fun _ => rfl
@[local fun_prop] private theorem fp_aeReady1_plaintext :
    ComputableInPolyTime AEReady1.plaintext (encOption encBits) encAEReady1 :=
  (sumInr encBits (encOption encBits)).of_enc_eq fun _ => rfl

private enc_structure encAEState : AEState where
  secParam : encUnary, anyCorrupt : encBool, pending0 : (encOption encBits),
  ready1 : (encOption encAEReady1), table : encAETable

private def aeStateDecoder : Decoder encAEState :=
  (Decoder.pair Decoder.unary (Decoder.pair Decoder.bool
    (Decoder.pair (Decoder.option Decoder.bits)
      (Decoder.pair (Decoder.option aeReady1Decoder)
        (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)))))).map
    (fun r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩)
    (fun s => (s.secParam, s.anyCorrupt, s.pending0, s.ready1, s.table))
    (fun _ => rfl) (fun _ => rfl)
private def aeStateCodec : WordCodec AEState :=
  ⟨encAEState, aeStateDecoder.decode, aeStateDecoder.decode_enc⟩

private theorem fae_onInput_poly (validMsg : ℕ → List Bool → Bool)
    (hvalid : ComputableInPolyTime (fun p => validMsg p.1 p.2) (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let q := aePartyPort.queryDecoder.decode p.1
        let r := AEState.input validMsg q.1 q.2 (aeStateCodec.decode p.2)
        (aePartyPort.reply r.1, aeStateCodec.enc r.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
  have hres : ComputableInPolyTime (fun p : (Unit × AEState) × AEReady1 => p.2.resolve p.1.2.table)
      (encProd (encProd encUnit encAEState) encAEReady1) (encOption encBits) :=
    (sumElimWithInput (ed := encOption encBits)
      (left := fun p c => p.1.2.table.lookup c) (right := fun _ m? => m?)
      ((fp_equiv aeReady1Equiv _).comp (snd _ _))
      (computable_lookup_bits.comp (by polytime : ComputableInPolyTime
        (fun p : ((Unit × AEState) × AEReady1) × List Bool => (p.1.1.2.table, p.2))
        (encProd (encProd (encProd encUnit encAEState) encAEReady1) encBits)
        (encProd encAETable encBits)))
      (snd _ _)).of_enc_eq fun ⟨_, r⟩ => by cases r <;> rfl
  have hv : ComputableInPolyTime
      (fun p : (Unit × AEState) × List Bool => validMsg p.1.2.secParam p.2)
      (encProd (encProd encUnit encAEState) encBits) encBool :=
    hvalid.comp (by polytime : ComputableInPolyTime
      (fun p : (Unit × AEState) × List Bool => (p.1.2.secParam, p.2))
      (encProd (encProd encUnit encAEState) encBits) (encProd encUnary encBits))
  have htyped := partyStep_poly (encCtx := encUnit) (encS := encAEState) (encR := encAEReady1)
    (pend := AEState.pending0) (rdy := AEState.ready1)
    (setPend := fun s p => { s with pending0 := p }) (setRdy := fun s r => { s with ready1 := r })
    (valid := fun _ s m => validMsg s.secParam m) (resolve := fun _ s r => r.resolve s.table)
    (by polytime) (by polytime) (by polytime) (by polytime) hv hres
  have hrun := htyped.comp
    (((const ()).prod (aeStateDecoder.computableInPolyTime.comp (snd _ _))).prod
      (aePartyPort.queryDecoder.computableInPolyTime.comp (fst _ _)))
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
  let encOut := encProd encAEBackR encAEState
  let encRecv := encProd encAEState (encProd encBits (encOption encBits))
  let fRead (s : AEState) (_ : Unit) : AEBackR × AEState :=
    (AEBackR.pendingSend (s.pending0.map fun m =>
      if s.anyCorrupt then .plaintext m else .leakage m.length), s)
  let fSend (s : AEState) (c : List Bool) : AEBackR × AEState :=
    s.pending0.elim (AEBackR.ack, s) fun m =>
      (AEBackR.ack, { s with pending0 := none
                             table := if s.anyCorrupt then s.table
                               else insertTableIfAbsent s.table c m })
  let fRecv (s : AEState) (r : List Bool × Option (List Bool)) : AEBackR × AEState :=
    (AEBackR.ack, { s with
      ready1 := some (if s.anyCorrupt then .plaintext (r.2.filter (validMsg s.secParam))
        else .tableRef r.1) })
  have hread : ComputableInPolyTime (fun y : AEState × Unit => fRead y.1 y.2)
      (encProd encAEState encUnit) encOut :=
    (fp_aeBackR_pendingSend.comp (optionMapWithInput
      (f := fun (y : AEState × Unit) (m : List Bool) =>
        if y.1.anyCorrupt then AEBackPending.plaintext m else .leakage m.length)
      (by polytime : ComputableInPolyTime (fun y : AEState × Unit => y.1.pending0)
        (encProd encAEState encUnit) (encOption encBits))
      (ite (by polytime) (by polytime) (by polytime)))).prod (by polytime)
  have hsend : ComputableInPolyTime (fun y : AEState × List Bool => fSend y.1 y.2)
      (encProd encAEState encBits) encOut :=
    optionElimWithInput (by polytime) (by polytime) (by polytime)
  have hfilt : ComputableInPolyTime
      (fun y : AEState × (List Bool × Option (List Bool)) => y.2.2.filter (validMsg y.1.secParam))
      encRecv (encOption encBits) :=
    (fp_option_filter hvalid).comp (by polytime : ComputableInPolyTime
      (fun y : AEState × (List Bool × Option (List Bool)) => (y.1.secParam, y.2.2))
      encRecv (encProd encUnary (encOption encBits)))
  have hrecv : ComputableInPolyTime (fun y => fRecv y.1 y.2) encRecv encOut :=
    (by polytime : ComputableInPolyTime
      (fun p : (AEState × (List Bool × Option (List Bool))) × AEReady1 =>
        (AEBackR.ack, { p.1.1 with ready1 := some p.2 }))
      (encProd encRecv encAEReady1) encOut).comp
      (id'.prod (ComputableInPolyTime.ite (by polytime) (fp_aeReady1_plaintext.comp hfilt)
        (by polytime)))
  have htyped : ComputableInPolyTime
      (fun x : AEState × AEBackQ => AEState.backdoor validMsg x.2 x.1)
      (encProd encAEState encAEBackQ) encOut :=
    ((sumElimSnd (left := fRead) (right := fun s => Sum.elim (fSend s) (fRecv s)) hread
        (sumElimSnd (left := fSend) (right := fRecv) hsend hrecv)).comp
      ((fst encAEState encAEBackQ).prod ((fp_equiv aeBackQEquiv _).comp (snd _ _)))).of_enc_eq
      fun ⟨s, q⟩ => by
        cases q with
        | readPendingSend => rfl
        | deliverSend _ =>
          dsimp only [Function.comp_def, AEState.backdoor, aeBackQEquiv, fSend]
          cases s.pending0 <;> rfl
        | deliverRecv _ _ => rfl
  have hrun := htyped.comp
    ((aeStateDecoder.computableInPolyTime.comp (snd _ _)).prod
      (aeBackPort.queryDecoder.computableInPolyTime.comp (fst _ _)))
  exact (hrun.fst'.encoding_comp.prod hrun.snd'.encoding_comp).of_enc_eq fun _ => rfl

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
        (delimit (encOption encAEReady1 s.ready1)).length
      by_cases hcorr : s.anyCorrupt = true
      · simp only [hcorr, ↓reduceIte]; enc_len [encAEState_apply, hp]
      · simp only [hcorr, Bool.false_eq_true, ↓reduceIte]; enc_len [encAEState_apply, hp] at hmove ⊢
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
  have hcorr : ComputableInPolyTime (fun p : ℕ × Finset (Fin 2) => decide p.2.Nonempty)
      (encProd encUnary (encFinite (Finset (Fin 2)))) encBool :=
    (ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide C.Nonempty)).comp (snd _ _)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) =>
        encAEState { secParam := p.1, anyCorrupt := decide p.2.Nonempty })
      (encProd encUnary (encFinite (Finset (Fin 2)))) encBits :=
    ((by polytime : ComputableInPolyTime
        (fun q : ℕ × Bool => ({ secParam := q.1, anyCorrupt := q.2 } : AEState))
        (encProd encUnary encBool) encAEState).comp ((fst _ _).prod hcorr)).encoding_comp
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

private enc_structure encRealAEState : RealAEState where
  key : encBits, pending0 : (encOption encBits), ready1 : (encOption encBits)

private def realAEStateDecoder : Decoder encRealAEState :=
  (Decoder.pair Decoder.bits
    (Decoder.pair (Decoder.option Decoder.bits) (Decoder.option Decoder.bits))).map
    (fun r => ⟨r.1, r.2.1, r.2.2⟩) (fun s => (s.key, s.pending0, s.ready1))
    (fun _ => rfl) (fun _ => rfl)
private def realAEStateCodec : WordCodec RealAEState :=
  ⟨encRealAEState, realAEStateDecoder.decode, realAEStateDecoder.decode_enc⟩
private abbrev ProtoCall : Type := PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool
private noncomputable abbrev encProtoCall : ProtoCall ↪ List Bool :=
  encHandlerCall (encPPTParam 2)
    (encFinite (WordInterface.protocol aePartyPort aeNetPort).Channel) encBits
private theorem fp_protoReq : ComputableInPolyTime (fun x : ProtoCall => x.2.1.2)
    encProtoCall encBits := by unfold encProtoCall encHandlerCall; polytime
@[local fun_prop] private theorem fp_protoParam :
    ComputableInPolyTime (fun x : ProtoCall => x.1) encProtoCall (encPPTParam 2) := by
  unfold encProtoCall encHandlerCall; polytime
@[local fun_prop] private theorem fp_protoState :
    ComputableInPolyTime (fun x : ProtoCall => realAEStateDecoder.decode x.2.2)
      encProtoCall encRealAEState :=
  realAEStateDecoder.computableInPolyTime.comp (by unfold encProtoCall encHandlerCall; polytime)
@[local fun_prop] private theorem fp_protoNetQ :
    ComputableInPolyTime (fun x : ProtoCall => aeNetPort.queryDecoder.decode x.2.1.2)
      encProtoCall encAENetQ :=
  aeNetPort.queryDecoder.computableInPolyTime.comp fp_protoReq
@[local fun_prop] private theorem fp_encRealAEState :
    ComputableInPolyTime encRealAEState encRealAEState encBits := id'.encoding_comp
@[local fun_prop] private theorem fp_aeNetReply :
    ComputableInPolyTime aeNetPort.reply (encOption encBits) encBits := id'.encoding_comp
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
    (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × RealAEState) × List Bool => p.2.length == p.1.1)
      (encProd (encProd encUnary encRealAEState) encBits) encBool)
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × RealAEState) × List Bool => decryptChecked E p.1.1 p.1.2.key p.2)
      (encProd (encProd encUnary encRealAEState) encBits) (encOption encBits))
  have hrun := htyped.comp
    (((by polytime : ComputableInPolyTime (fun x : ProtoCall => x.1.secParam) encProtoCall
        encUnary).prod fp_protoState).prod
      (aePartyPort.queryDecoder.computableInPolyTime.comp fp_protoReq))
  exact (hrun.fst'.encoding_comp.prod hrun.snd'.encoding_comp).of_enc_eq fun x => by
    apply congrArg (encProd encBits encBits)
    dsimp only [Function.comp_def, aeProtoPartyStep, RealAEState.partyStep, realAEStateCodec]
    cases (aePartyPort.queryDecoder.decode x.2.1.2).2 with
    | send _ => rfl
    | poll => cases (realAEStateDecoder.decode x.2.2).ready1 <;> rfl

private def aeNetQTag : AENetQ → Fin 3
  | .deliverSend => 0 | .deliverRecv _ => 1 | .getKey => 2
private def aeNetRecvArg : AENetQ → List Bool
  | .deliverRecv c => c | _ => []
@[local fun_prop] private theorem fp_aeNetQTag :
    ComputableInPolyTime aeNetQTag encAENetQ (encFinite (Fin 3)) :=
  ((sumElim (const (0 : Fin 3)) (sumElim (const (1 : Fin 3)) (const (2 : Fin 3)))).comp
    (fp_equiv aeNetQEquiv _)).of_enc_eq fun q => by cases q <;> rfl
@[local fun_prop] private theorem fp_aeNetRecvArg :
    ComputableInPolyTime aeNetRecvArg encAENetQ encBits :=
  ((sumElim (const ([] : List Bool)) (sumElim id' (const ([] : List Bool)))).comp
    (fp_equiv aeNetQEquiv _)).of_enc_eq fun q => by cases q <;> rfl

private theorem aeProtocol_net_ppt (E : SymmetricCipher) :
    IsPPTOn encProtoCall (encProd encBits encBits) (aeProtoNetStep E) := by
  let branch : Fin 3 → ProtoCall → ProbComp (List Bool × List Bool)
    | 0, x => let s := realAEStateDecoder.decode x.2.2
      if s.pending0.isSome then
        (fun c => (aeNetPort.reply (some c), encRealAEState { s with pending0 := none })) <$>
          E.encrypt x.1.secParam s.key (s.pending0.getD [])
      else pure (aeNetPort.reply none, encRealAEState s)
    | 1, x => let s := realAEStateDecoder.decode x.2.2
      let c := aeNetRecvArg (aeNetPort.queryDecoder.decode x.2.1.2)
      pure (aeNetPort.reply none, encRealAEState { s with ready1 := some c })
    | 2, x => let s := realAEStateDecoder.decode x.2.2
      pure (aeNetPort.reply (if x.1.corrupted.Nonempty then some s.key else none), encRealAEState s)
  refine (IsPPTOn.finite_cases (tag := fun x : ProtoCall => aeNetQTag (aeNetPort.queryDecoder.decode
    x.2.1.2)) (branch := branch) (by polytime) fun t => ?_).congr fun x => by
    dsimp only [aeProtoNetStep, RealAEState.netStep, realAEStateCodec]
    cases hq : aeNetPort.queryDecoder.decode x.2.1.2 with
    | deliverSend =>
      dsimp only [branch, aeNetQTag]
      cases (realAEStateDecoder.decode x.2.2).pending0 with
      | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, map_pure]
      | some _ =>
        simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, ProbComp.eval_map,
          PMF.map_comp]; rfl
    | deliverRecv _ => simp only [branch, aeNetQTag, aeNetRecvArg, hq, map_pure]
    | getKey => simp only [branch, aeNetQTag, map_pure]
  fin_cases t
  · have henc := E.isPPTOn_encrypt_comp
      (by polytime : ComputableInPolyTime (fun x : ProtoCall => x.1.secParam) encProtoCall encUnary)
      (by polytime : ComputableInPolyTime
        (fun x : ProtoCall => (realAEStateDecoder.decode x.2.2).key) encProtoCall encBits)
      ((by polytime : ComputableInPolyTime (fun x : ProtoCall =>
        (realAEStateDecoder.decode x.2.2).pending0) encProtoCall (encOption encBits))
        |>.optionGetDWithInput (const []))
    exact IsPPTOn.cond (by polytime) (henc.map_with (by polytime))
      (by polytime : ComputableInPolyTime _ encProtoCall (encProd encBits encBits)).isPPTOn
  · exact (by polytime : ComputableInPolyTime _ encProtoCall (encProd encBits encBits)).isPPTOn
  · have hcor : ComputableInPolyTime (fun x : ProtoCall => decide x.1.corrupted.Nonempty)
        encProtoCall encBool :=
      (ComputableInPolyTime.of_finite fun C : Finset (Fin 2) => decide C.Nonempty).comp
        (by polytime)
    exact (fp_aeNetReply.comp (ite_decide hcor (by polytime) (const none)) |>.prod
      (by polytime)).isPPTOn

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
    ((E.isPPTOn_keyGen_comp (by fun_prop : ComputableInPolyTime
      (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary)).map
      (by polytime : ComputableInPolyTime
        (fun k : List Bool => ({ key := k } : RealAEState))
        encBits encRealAEState).encoding_comp).congr fun _ => by
      simp only [aeProtocol, realAEStateCodec, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]; rfl
  have hTag : ComputableInPolyTime (fun x : ProtoCall => x.2.1.1)
      encProtoCall (encFinite (Unit ⊕ Unit)) := by unfold encProtoCall encHandlerCall; fun_prop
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
    normalize := (realAEStateDecoder.computableInPolyTime.comp
      (snd (encPPTParam 2) encBits)).encoding_comp
    growth := fun _ req => 4 * req.length + 12
    growth_poly := PolyBounded.of_forall_le 16 1 fun pair => by
      simp only [length_encProd, encBits_apply, pow_one]; omega
    preserve := aeProtocol_preserve E }⟩

end Cslib.Crypto.Protocols.UC
