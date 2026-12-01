/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Defs
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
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
  optionElimWithInput optionMapWithInput sumInl sumInr sumElim sumElimWithInput)

attribute [local fun_prop] computable_decryptChecked computable_lookup_bits
  computable_insertTableIfAbsent

@[local fun_prop] private theorem fp_bits_length :
    ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
  ComputableInPolyTime.length_bits
@[local fun_prop] private theorem fp_option_isNone {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun o : Option α => o.isNone) (encOption enc) encBool :=
  (ComputableInPolyTime.bool_not.comp (optionIsSome (id' (encIn := encOption enc)))).of_enc_eq
    fun o => by cases o <;> rfl
@[local fun_prop] private theorem fp_finset_nonempty :
    ComputableInPolyTime (fun C : Finset (Fin 2) => decide C.Nonempty)
      (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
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
private theorem fp_equiv_symm {α β : Type} (e : α ≃ β) (eb : β ↪ List Bool) :
    ComputableInPolyTime e.symm eb (e.toEmbedding.trans eb) :=
  ComputableInPolyTime.of_eq fun _ => by simp
private theorem sum3_tag_poly {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} :
    ComputableInPolyTime
      (Sum.elim (fun _ : α => (0 : Fin 3))
        (Sum.elim (fun _ : β => (1 : Fin 3)) (fun _ : γ => (2 : Fin 3))))
      (encSum ea (encSum eb ec)) (encFinite (Fin 3)) :=
  sumElim (const (encOut := encFinite (Fin 3)) (0 : Fin 3))
    (sumElim (const (encOut := encFinite (Fin 3)) (1 : Fin 3))
      (const (encOut := encFinite (Fin 3)) (2 : Fin 3)))
private theorem sum3_mid_poly {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool} :
    ComputableInPolyTime
      (Sum.elim (fun _ : α => ([] : List Bool)) (Sum.elim id (fun _ : γ => ([] : List Bool))))
      (encSum ea (encSum encBits ec)) encBits :=
  sumElim (const (encOut := encBits) [])
    (sumElim (id' (encIn := encBits)) (const (encOut := encBits) []))
private theorem eq_of_mem_eval_pure_support {α : Type} {a b : α}
    (h : a ∈ (ProbComp.eval (pure b)).support) : a = b := by
  rw [ProbComp.eval_pure] at h; exact (PMF.mem_support_pure_iff (a := b) (a' := a)).mp h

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
  let encIn := encProd (encProd encCtx encS) (encProd (encFinEnum (Fin 2)) encAEInput)
  let encOut := encProd (encOption encAEOutput) encS
  have hs : ComputableInPolyTime (fun x : (Ctx × S) × (Fin 2 × AEInput) => x.1.2) encIn encS :=
    (snd encCtx encS).comp (fst _ _)
  have hkeep : ComputableInPolyTime
      (fun x : (Ctx × S) × (Fin 2 × AEInput) => ((none : Option AEOutput), x.1.2)) encIn encOut :=
    (const (none : Option AEOutput)).prod hs
  have hrawIn := (fp_equiv aeInputEquiv _).comp
    ((snd (encFinEnum (Fin 2)) encAEInput).comp
      (snd (encProd encCtx encS) (encProd (encFinEnum (Fin 2)) encAEInput)))
  have hsend : ComputableInPolyTime
      (fun y : ((Ctx × S) × (Fin 2 × AEInput)) × List Bool =>
        if (pend y.1.1.2).isNone && valid y.1.1.1 y.1.1.2 y.2 then
          ((none : Option AEOutput), setPend y.1.1.2 (some y.2)) else (none, y.1.1.2))
      (encProd encIn encBits) encOut :=
    ite (bool_and' (fp_option_isNone.comp (hpend.comp (hs.comp (fst _ _))))
        (hvalid.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))))
      ((const (none : Option AEOutput)).prod
        (hsetP.comp ((hs.comp (fst _ _)).prod ((optionSome encBits).comp (snd _ _)))))
      (hkeep.comp (fst encIn encBits))
  have hkeepU : ComputableInPolyTime
      (fun p : ((Ctx × S) × (Fin 2 × AEInput)) × Unit => ((none : Option AEOutput), p.1.1.2))
      (encProd encIn encUnit) encOut := hkeep.comp (fst encIn encUnit)
  have hkeepB : ComputableInPolyTime
      (fun p : ((Ctx × S) × (Fin 2 × AEInput)) × List Bool => ((none : Option AEOutput), p.1.1.2))
      (encProd encIn encBits) encOut := hkeep.comp (fst encIn encBits)
  have hp0 := sumElimWithInput (ed := encOut)
    (left := fun x m => if (pend x.1.2).isNone && valid x.1.1 x.1.2 m then
      ((none : Option AEOutput), setPend x.1.2 (some m)) else (none, x.1.2))
    (right := fun x (_ : Unit) => ((none : Option AEOutput), x.1.2))
    hrawIn hsend hkeepU
  have hpop : ComputableInPolyTime
      (fun y : ((Ctx × S) × (Fin 2 × AEInput)) × R =>
        (some (AEOutput.received (resolve y.1.1.1 y.1.1.2 y.2)), setRdy y.1.1.2 none))
      (encProd encIn encR) encOut :=
    ((optionSome encAEOutput).comp (fp_aeOutput_received.comp
      (hres.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))))).prod
      (hsetR.comp ((hs.comp (fst _ _)).prod (const (none : Option R))))
  have hpoll := optionElimWithInput (encC := encOut)
    (body := fun x r => (some (AEOutput.received (resolve x.1.1 x.1.2 r)), setRdy x.1.2 none))
    (hrdy.comp hs) hkeep hpop
  have hpollU : ComputableInPolyTime
      (fun p : ((Ctx × S) × (Fin 2 × AEInput)) × Unit =>
        (rdy p.1.1.2).elim ((none : Option AEOutput), p.1.1.2)
          (fun r => (some (AEOutput.received (resolve p.1.1.1 p.1.1.2 r)), setRdy p.1.1.2 none)))
      (encProd encIn encUnit) encOut := hpoll.comp (fst encIn encUnit)
  have hp1 := sumElimWithInput (ed := encOut)
    (left := fun x (_ : List Bool) => ((none : Option AEOutput), x.1.2))
    (right := fun x (_ : Unit) => (rdy x.1.2).elim ((none : Option AEOutput), x.1.2)
      (fun r => (some (AEOutput.received (resolve x.1.1 x.1.2 r)), setRdy x.1.2 none)))
    hrawIn hkeepB hpollU
  have his0 : ComputableInPolyTime
      (fun x : (Ctx × S) × (Fin 2 × AEInput) => decide (x.2.1 = 0)) encIn encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin 2 => decide (i = 0))).comp
      ((fst _ _).comp (snd _ _))
  exact (ite_decide his0 hp0 hp1).of_enc_eq fun ⟨⟨c, s⟩, ⟨i, inp⟩⟩ => by
    apply congrArg encOut; dsimp only [Function.comp_def]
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
/-- Raw tuple layout for `AEState`, preserving the left-grouped `(secParam, anyCorrupt)` header. -/
private abbrev AERawState : Type :=
  (ℕ × Bool) × Option (List Bool) × Option AEReady1 × List (List Bool × List Bool)
/-- Reducible wire encoding of `AERawState` with left-grouped `(κ, anyCorrupt)` header. -/
private abbrev aeRawEnc : AERawState ↪ List Bool :=
  encProd (encProd encUnary encBool)
    (encProd (encOption encBits) (encProd (encOption encAEReady1) encAETable))
private def aeRawDecoder : Decoder aeRawEnc :=
  Decoder.pair (Decoder.pair Decoder.unary Decoder.bool)
    (Decoder.pair (Decoder.option Decoder.bits)
      (Decoder.pair (Decoder.option aeReady1Decoder)
        (Decoder.list (Decoder.pair Decoder.bits Decoder.bits))))
private def aeStateEquiv : AEState ≃ AERawState where
  toFun s := ((s.secParam, s.anyCorrupt), s.pending0, s.ready1, s.table)
  invFun r :=
    { secParam := r.1.1, anyCorrupt := r.1.2, pending0 := r.2.1, ready1 := r.2.2.1,
      table := r.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv r := by rcases r with ⟨⟨_, _⟩, _, _, _⟩; rfl
/-- Reducible wire encoding of `AEState` via `aeStateEquiv` and `aeRawEnc`. -/
private abbrev encAEState : AEState ↪ List Bool := aeStateEquiv.toEmbedding.trans aeRawEnc
private def aeStateDecoder : Decoder encAEState := aeRawDecoder.mapEquiv aeStateEquiv
private def aeStateCodec : WordCodec AEState :=
  ⟨encAEState, aeStateDecoder.decode, aeStateDecoder.decode_enc⟩
private theorem encAEState_apply (s : AEState) :
    encAEState s = aeRawEnc ((s.secParam, s.anyCorrupt), s.pending0, s.ready1, s.table) := rfl

@[local fun_prop] private theorem fp_aeState_ofRaw :
    ComputableInPolyTime aeStateEquiv.symm aeRawEnc encAEState := fp_equiv_symm _ _
@[local fun_prop] private theorem fp_aeState_secParam :
    ComputableInPolyTime AEState.secParam encAEState encUnary :=
  ((fst encUnary encBool).comp (fst _ _)).comp (fp_equiv aeStateEquiv _)
@[local fun_prop] private theorem fp_aeState_anyCorrupt :
    ComputableInPolyTime AEState.anyCorrupt encAEState encBool :=
  ((snd encUnary encBool).comp (fst _ _)).comp (fp_equiv aeStateEquiv _)
@[local fun_prop] private theorem fp_aeState_pending0 :
    ComputableInPolyTime AEState.pending0 encAEState (encOption encBits) :=
  ((fst (encOption encBits) _).comp (snd _ _)).comp (fp_equiv aeStateEquiv _)
@[local fun_prop] private theorem fp_aeState_ready1 :
    ComputableInPolyTime AEState.ready1 encAEState (encOption encAEReady1) :=
  ((fst (encOption encAEReady1) encAETable).comp ((snd (encOption encBits) _).comp (snd _ _))).comp
    (fp_equiv aeStateEquiv _)
@[local fun_prop] private theorem fp_aeState_table :
    ComputableInPolyTime AEState.table encAEState encAETable :=
  ((snd (encOption encAEReady1) encAETable).comp ((snd (encOption encBits) _).comp (snd _ _))).comp
    (fp_equiv aeStateEquiv _)
private theorem fp_aeState_setPending0 :
    ComputableInPolyTime (fun p : AEState × Option (List Bool) => { p.1 with pending0 := p.2 })
      (encProd encAEState (encOption encBits)) encAEState :=
  (by polytime : ComputableInPolyTime
    (fun p : AEState × Option (List Bool) =>
      aeStateEquiv.symm ((p.1.secParam, p.1.anyCorrupt), p.2, p.1.ready1, p.1.table))
    (encProd encAEState (encOption encBits)) encAEState).of_enc_eq fun ⟨s, _⟩ => by cases s; rfl
private theorem fp_aeState_setReady1 :
    ComputableInPolyTime (fun p : AEState × Option AEReady1 => { p.1 with ready1 := p.2 })
      (encProd encAEState (encOption encAEReady1)) encAEState :=
  (by polytime : ComputableInPolyTime
    (fun p : AEState × Option AEReady1 =>
      aeStateEquiv.symm ((p.1.secParam, p.1.anyCorrupt), p.1.pending0, p.2, p.1.table))
    (encProd encAEState (encOption encAEReady1)) encAEState).of_enc_eq fun ⟨s, _⟩ => by cases s; rfl
private theorem fp_aeState_clearPendingTable :
    ComputableInPolyTime
      (fun p : AEState × List (List Bool × List Bool) =>
        { p.1 with pending0 := none, table := p.2 })
      (encProd encAEState encAETable) encAEState :=
  (by polytime : ComputableInPolyTime
    (fun p : AEState × List (List Bool × List Bool) =>
      aeStateEquiv.symm ((p.1.secParam, p.1.anyCorrupt), none, p.1.ready1, p.2))
    (encProd encAEState encAETable) encAEState).of_enc_eq fun ⟨s, _⟩ => by cases s; rfl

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
  have htyped := partyStep_poly (encCtx := encUnit)
    (setPend := fun s p => { s with pending0 := p }) (setRdy := fun s r => { s with ready1 := r })
    (valid := fun _ s m => validMsg s.secParam m) (resolve := fun _ s r => r.resolve s.table)
    fp_aeState_pending0 fp_aeState_ready1 fp_aeState_setPending0 fp_aeState_setReady1 hv hres
  have hrun := htyped.comp
    (((const ()).prod (aeStateDecoder.computableInPolyTime.comp (snd _ _))).prod
      (aePartyPort.queryDecoder.computableInPolyTime.comp (fst _ _)))
  exact (hrun.fst'.encoding_comp.prod hrun.snd'.encoding_comp).of_enc_eq fun x => by
    apply congrArg (encProd encBits encBits)
    dsimp only [Function.comp_def, AEState.input, aeStateCodec]
    cases (aePartyPort.queryDecoder.decode x.1).2 with
    | send _ => rfl
    | poll => cases (aeStateDecoder.decode x.2).ready1 <;> rfl

private def aeBackQTag : AEBackQ → Fin 3
  | .readPendingSend => 0 | .deliverSend _ => 1 | .deliverRecv _ _ => 2
private def aeBackSendArg : AEBackQ → List Bool
  | .deliverSend c => c | _ => []
private def aeBackRecvArg : AEBackQ → List Bool × Option (List Bool)
  | .deliverRecv c m? => (c, m?) | _ => ([], none)

private theorem fae_onBackdoor_poly :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r := AEState.backdoor (aeBackPort.queryDecoder.decode p.1) (aeStateCodec.decode p.2)
        (aeBackPort.reply r.1, aeStateCodec.enc r.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
  let encIn := encProd encAEBackQ encAEState
  let encOut := encProd encAEBackR encAEState
  have hrawQ := (fp_equiv aeBackQEquiv _).comp (fst encAEBackQ encAEState)
  have htag : ComputableInPolyTime (fun x : AEBackQ × AEState => aeBackQTag x.1)
      encIn (encFinite (Fin 3)) :=
    (sum3_tag_poly.comp hrawQ).of_enc_eq fun ⟨q, _⟩ => by cases q <;> rfl
  have hsendArg : ComputableInPolyTime (fun x : AEBackQ × AEState => aeBackSendArg x.1)
      encIn encBits :=
    (sum3_mid_poly.comp hrawQ).of_enc_eq fun ⟨q, _⟩ => by cases q <;> rfl
  have hrecvArg : ComputableInPolyTime (fun x : AEBackQ × AEState => aeBackRecvArg x.1)
      encIn (encProd encBits (encOption encBits)) :=
    ((sumElim (const (([] : List Bool), none)) (sumElim (const (([] : List Bool), none)) id')).comp
      hrawQ).of_enc_eq fun ⟨q, _⟩ => by cases q <;> rfl
  let branch : Fin 3 → AEBackQ × AEState → AEBackR × AEState
    | 0, x => (.pendingSend (x.2.pending0.map fun m =>
        if x.2.anyCorrupt then .plaintext m else .leakage m.length), x.2)
    | 1, x => x.2.pending0.elim (.ack, x.2) fun m =>
        (.ack, { x.2 with pending0 := none
                          table := if x.2.anyCorrupt then x.2.table
                            else insertTableIfAbsent x.2.table (aeBackSendArg x.1) m })
    | 2, x => (.ack, { x.2 with
        ready1 := some (if x.2.anyCorrupt then .plaintext (aeBackRecvArg x.1).2
          else .tableRef (aeBackRecvArg x.1).1) })
  have htyped : ComputableInPolyTime
      (fun x : AEBackQ × AEState => AEState.backdoor x.1 x.2) encIn encOut := by
    refine (ComputableInPolyTime.finite_cases (branch := branch) htag fun t => ?_).of_enc_eq
      fun ⟨q, s⟩ => by
        cases q with
        | readPendingSend => rfl
        | deliverSend _ =>
          dsimp only [branch, aeBackQTag, aeBackSendArg, AEState.backdoor]; cases s.pending0 <;> rfl
        | deliverRecv _ _ => rfl
    fin_cases t
    · have hmap := optionMapWithInput
        (f := fun (x : AEBackQ × AEState) (m : List Bool) =>
          if x.2.anyCorrupt then AEBackPending.plaintext m else .leakage m.length)
        (fp_aeState_pending0.comp (snd _ _))
        (ite (by polytime) (by polytime) (by polytime) : ComputableInPolyTime
          (fun y : (AEBackQ × AEState) × List Bool =>
            if y.1.2.anyCorrupt then AEBackPending.plaintext y.2 else .leakage y.2.length)
          (encProd encIn encBits) encAEBackPending)
      exact (fp_aeBackR_pendingSend.comp hmap).prod (snd _ _)
    · have htbl0 : ComputableInPolyTime (fun y : (AEBackQ × AEState) × List Bool => y.1.2.table)
          (encProd encIn encBits) encAETable := by polytime
      have htbl := ite (fp_aeState_anyCorrupt.comp ((snd _ _).comp (fst encIn encBits))) htbl0
        (computable_insertTableIfAbsent.comp
          (htbl0.prod ((hsendArg.comp (fst _ _)).prod (snd _ _))))
      exact optionElimWithInput
        (body := fun (x : AEBackQ × AEState) (m : List Bool) =>
          (AEBackR.ack, { x.2 with pending0 := none
                                   table := if x.2.anyCorrupt then x.2.table
                                     else insertTableIfAbsent x.2.table (aeBackSendArg x.1) m }))
        (fp_aeState_pending0.comp (snd _ _)) ((const AEBackR.ack).prod (snd _ _))
        ((const AEBackR.ack).prod (fp_aeState_clearPendingTable.comp
          (((snd _ _).comp (fst _ _)).prod htbl)))
    · have hr1 := ite (fp_aeState_anyCorrupt.comp (snd _ _))
        (((sumInr encBits (encOption encBits)).of_enc_eq (fun _ => rfl) :
          ComputableInPolyTime AEReady1.plaintext _ encAEReady1).comp hrecvArg.snd')
        (((sumInl encBits (encOption encBits)).of_enc_eq (fun _ => rfl) :
          ComputableInPolyTime AEReady1.tableRef _ encAEReady1).comp hrecvArg.fst')
      exact (const AEBackR.ack).prod
        (fp_aeState_setReady1.comp ((snd _ _).prod ((optionSome encAEReady1).comp hr1)))
  have hrun := htyped.comp
    ((aeBackPort.queryDecoder.computableInPolyTime.comp (fst _ _)).prod
      (aeStateDecoder.computableInPolyTime.comp (snd _ _)))
  exact (hrun.fst'.encoding_comp.prod hrun.snd'.encoding_comp).of_enc_eq fun _ => rfl

private theorem fae_preserve_onBackdoor (req : List Bool) (s : AEState) :
    (encAEState (AEState.backdoor (aeBackPort.queryDecoder.decode req) s).2).length ≤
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
    have hready : (encAEReady1 (if s.anyCorrupt then .plaintext m? else .tableRef c)).length ≤
        req.length + 3 := by
      split_ifs
      · cases m? with
        | none => enc_len [encAEReady1_plaintext]
        | some m => dsimp only at hm; enc_len [encAEReady1_plaintext]
      · enc_len [encAEReady1_tableRef]
    enc_len [encAEState_apply]

/-- The ideal AE functionality `fae validMsg` is strict-PPT whenever `validMsg` is polytime. -/
theorem fae_isPPT (validMsg : ℕ → List Bool → Bool)
    (hvalid : ComputableInPolyTime (fun p => validMsg p.1 p.2) (encProd encUnary encBits) encBool) :
    (fae validMsg).IsPPT aePartyPort aeBackPort := by
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) =>
        encAEState { secParam := p.1, anyCorrupt := decide p.2.Nonempty })
      (encProd encUnary (encFinite (Finset (Fin 2)))) encBits :=
    (fp_aeState_ofRaw.comp (((fst _ _).prod (fp_finset_nonempty.comp (snd _ _))).prod
      (const (encOut := encProd (encOption encBits) (encProd (encOption encAEReady1) encAETable))
        (none, none, [])))).encoding_comp
  refine ⟨{
    stateCodec := aeStateCodec
    init := hinit.isPPTOn.congr fun _ => by simp only [fae, aeStateCodec, map_pure]; rfl
    onInput := (fae_onInput_poly validMsg hvalid).isPPTOn.congr fun ⟨_, _⟩ => by
      simp only [IdealFunctionality.wordStep, fae, StateT.run, map_pure]; rfl
    onBackdoor := fae_onBackdoor_poly.isPPTOn.congr fun ⟨_, _⟩ => by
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
      obtain rfl := eq_of_mem_eval_pure_support hres; exact fae_preserve_onBackdoor req s }⟩

/-! ### 2. Strict-PPT certificate for `aeProtocol E` -/

/-- Raw right-nested tuple layout for `RealAEState`. -/
private abbrev RealAERawState : Type := List Bool × Option (List Bool) × Option (List Bool)
/-- Reducible wire encoding of `RealAERawState`. -/
private abbrev realAERawEnc : RealAERawState ↪ List Bool :=
  encProd encBits (encProd (encOption encBits) (encOption encBits))
private def realAERawDecoder : Decoder realAERawEnc :=
  Decoder.pair Decoder.bits
    (Decoder.pair (Decoder.option Decoder.bits) (Decoder.option Decoder.bits))
private def realAEStateEquiv : RealAEState ≃ RealAERawState where
  toFun s := (s.key, s.pending0, s.ready1)
  invFun r := { key := r.1, pending0 := r.2.1, ready1 := r.2.2 }
  left_inv s := by cases s; rfl
  right_inv r := by rcases r with ⟨_, _, _⟩; rfl
/-- Reducible wire encoding of `RealAEState` via `realAEStateEquiv` and `realAERawEnc`. -/
private abbrev encRealAEState : RealAEState ↪ List Bool :=
  realAEStateEquiv.toEmbedding.trans realAERawEnc
private def realAEStateDecoder : Decoder encRealAEState :=
  realAERawDecoder.mapEquiv realAEStateEquiv
private def realAEStateCodec : WordCodec RealAEState :=
  ⟨encRealAEState, realAEStateDecoder.decode, realAEStateDecoder.decode_enc⟩
private theorem encRealAEState_apply (s : RealAEState) :
    encRealAEState s = realAERawEnc (s.key, s.pending0, s.ready1) := rfl

@[local fun_prop] private theorem fp_realAEState_ofRaw :
    ComputableInPolyTime realAEStateEquiv.symm realAERawEnc encRealAEState := fp_equiv_symm _ _
@[local fun_prop] private theorem fp_realAEState_key :
    ComputableInPolyTime RealAEState.key encRealAEState encBits :=
  (fst encBits _).comp (fp_equiv realAEStateEquiv _)
@[local fun_prop] private theorem fp_realAEState_pending0 :
    ComputableInPolyTime RealAEState.pending0 encRealAEState (encOption encBits) :=
  ((fst (encOption encBits) _).comp (snd _ _)).comp (fp_equiv realAEStateEquiv _)
@[local fun_prop] private theorem fp_realAEState_ready1 :
    ComputableInPolyTime RealAEState.ready1 encRealAEState (encOption encBits) :=
  ((snd (encOption encBits) (encOption encBits)).comp (snd _ _)).comp (fp_equiv realAEStateEquiv _)
private theorem fp_realAEState_setPending0 :
    ComputableInPolyTime (fun p : RealAEState × Option (List Bool) => { p.1 with pending0 := p.2 })
      (encProd encRealAEState (encOption encBits)) encRealAEState :=
  (by polytime : ComputableInPolyTime
    (fun p : RealAEState × Option (List Bool) => realAEStateEquiv.symm (p.1.key, p.2, p.1.ready1))
    (encProd encRealAEState (encOption encBits)) encRealAEState).of_enc_eq fun ⟨s, _⟩ => by
      cases s; rfl
private theorem fp_realAEState_setReady1 :
    ComputableInPolyTime (fun p : RealAEState × Option (List Bool) => { p.1 with ready1 := p.2 })
      (encProd encRealAEState (encOption encBits)) encRealAEState :=
  (by polytime : ComputableInPolyTime
    (fun p : RealAEState × Option (List Bool) => realAEStateEquiv.symm (p.1.key, p.1.pending0, p.2))
    (encProd encRealAEState (encOption encBits)) encRealAEState).of_enc_eq fun ⟨s, _⟩ => by
      cases s; rfl
private abbrev ProtoCall : Type := PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool
private noncomputable abbrev encProtoCall : ProtoCall ↪ List Bool :=
  encHandlerCall (encPPTParam 2)
    (encFinite (WordInterface.protocol aePartyPort aeNetPort).Channel) encBits
private theorem fp_protoReq : ComputableInPolyTime (fun x : ProtoCall => x.2.1.2)
    encProtoCall encBits := by unfold encProtoCall encHandlerCall; polytime
private theorem fp_protoState :
    ComputableInPolyTime (fun x : ProtoCall => realAEStateDecoder.decode x.2.2)
      encProtoCall encRealAEState :=
  realAEStateDecoder.computableInPolyTime.comp (by unfold encProtoCall encHandlerCall; polytime)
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
  have htyped := partyStep_poly (encCtx := encUnary)
    (setPend := fun s p => { s with pending0 := p }) (setRdy := fun s r => { s with ready1 := r })
    (valid := fun κ _ m => m.length == κ) (resolve := fun κ s c => decryptChecked E κ s.key c)
    fp_realAEState_pending0 fp_realAEState_ready1
    fp_realAEState_setPending0 fp_realAEState_setReady1
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × RealAEState) × List Bool => p.2.length == p.1.1)
      (encProd (encProd encUnary encRealAEState) encBits) encBool)
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × RealAEState) × List Bool => decryptChecked E p.1.1 p.1.2.key p.2)
      (encProd (encProd encUnary encRealAEState) encBits) (encOption encBits))
  have hrun := htyped.comp
    (((by unfold encProtoCall encHandlerCall; polytime :
        ComputableInPolyTime (fun x : ProtoCall => x.1.secParam) encProtoCall encUnary).prod
      fp_protoState).prod (aePartyPort.queryDecoder.computableInPolyTime.comp fp_protoReq))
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

private theorem aeProtocol_net_ppt (E : SymmetricCipher) :
    IsPPTOn encProtoCall (encProd encBits encBits) (aeProtoNetStep E) := by
  have hrawQ := (fp_equiv aeNetQEquiv _).comp
    (aeNetPort.queryDecoder.computableInPolyTime.comp fp_protoReq)
  have htag : ComputableInPolyTime
      (fun x : ProtoCall => aeNetQTag (aeNetPort.queryDecoder.decode x.2.1.2))
      encProtoCall (encFinite (Fin 3)) :=
    (sum3_tag_poly.comp hrawQ).of_enc_eq fun x => by
      dsimp only [Function.comp_def]; cases aeNetPort.queryDecoder.decode x.2.1.2 <;> rfl
  have hrecvArg : ComputableInPolyTime
      (fun x : ProtoCall => aeNetRecvArg (aeNetPort.queryDecoder.decode x.2.1.2))
      encProtoCall encBits :=
    (sum3_mid_poly.comp hrawQ).of_enc_eq fun x => by
      dsimp only [Function.comp_def]; cases aeNetPort.queryDecoder.decode x.2.1.2 <;> rfl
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
  refine (IsPPTOn.finite_cases (branch := branch) htag fun t => ?_).congr fun x => by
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
      (by unfold encProtoCall encHandlerCall; polytime :
        ComputableInPolyTime (fun x : ProtoCall => x.1.secParam) encProtoCall encUnary)
      (fp_realAEState_key.comp fp_protoState)
      ((fp_realAEState_pending0.comp fp_protoState).optionGetDWithInput (const []))
    have hpost : ComputableInPolyTime
        (fun y : ProtoCall × List Bool =>
          (aeNetPort.reply (some y.2),
            encRealAEState { realAEStateDecoder.decode y.1.2.2 with pending0 := none }))
        (encProd encProtoCall encBits) (encProd encBits encBits) :=
      ((optionSome encBits).comp (snd _ _)).encoding_comp.prod
        (fp_realAEState_setPending0.comp
          ((fp_protoState.comp (fst _ _)).prod (const none))).encoding_comp
    exact IsPPTOn.cond (optionIsSome (fp_realAEState_pending0.comp fp_protoState))
      (henc.map_with hpost)
      ((const (aeNetPort.reply none)).prod fp_protoState.encoding_comp).isPPTOn
  · exact ((const (aeNetPort.reply none)).prod (fp_realAEState_setReady1.comp
      (fp_protoState.prod ((optionSome encBits).comp hrecvArg))).encoding_comp).isPPTOn
  · have hrep := (ite_decide
      (fp_finset_nonempty.comp (by unfold encProtoCall encHandlerCall; polytime :
        ComputableInPolyTime (fun x : ProtoCall => x.1.corrupted)
          encProtoCall (encFinite (Finset (Fin 2)))))
      ((optionSome encBits).comp (fp_realAEState_key.comp fp_protoState))
      (const none)).encoding_comp
    exact (hrep.prod fp_protoState.encoding_comp).isPPTOn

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
        (fun k : List Bool => realAEStateEquiv.symm (k, none, none))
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
