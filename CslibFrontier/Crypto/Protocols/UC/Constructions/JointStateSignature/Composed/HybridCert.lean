/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PPT

/-!
# Ports, adversary admissibility, and hybrid-parent certificates for plain-model JUC signatures

Defines the composed plain-model protocol `jucSigPlainProtocol m S` and its routed network word
port `jucSigPlainNetPort m`, the plain-model adversary admissibility class
`JucSigPlainAdversaryAdmissible` (with `jucSigPlainAdversaryAdmissible_dummy`), a reusable
`RepliesFitOn` invariant-induction lemma (`repliesFitOn_of_inv`), the strict-PPT certificate
`jucSigHybrid_isPPT`, and the unconditional reachable parent reply cap `jucSigHybrid_parentCap`.
Reuses exported `encSigSlots` / `sigSlotsDecoder` from `UCSignature.Ports`. No simulator proof
dependencies enter this module.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Protocol and word-port abbreviations -/

/-- Routed network queries of `jucSigPlainProtocol m S`. -/
abbrev JucPlainRoutedQ (m : ℕ) : Type :=
  RoutedNetQ 2 (SubSessionInput (Fin m) SigInput) (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ)

/-- Routed network replies of `jucSigPlainProtocol m S`. -/
abbrev JucPlainRoutedR : Type :=
  RoutedNetR SigOutput (Unit ⊕ RoutedNetR SigOutput Unit)

/-- Plain-model joint-state multi-session signature protocol obtained by composing
`jucSigHybrid m` with `sigProtocol S` (zero ideal subroutines). -/
abbrev jucSigPlainProtocol (m : ℕ) (S : WordSignatureScheme) :
    Protocol 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) :=
  compose (jucSigHybrid m) (sigProtocol S)

/-- Routed network word port of `jucSigPlainProtocol m S`, built via
`Computational.outerNetPort` to match `jucRealNetPort m` on outer queries and `sigRealNetPort`
on child queries. -/
abbrev jucSigPlainNetPort (m : ℕ) [NeZero m] : WordPort (JucPlainRoutedQ m) JucPlainRoutedR :=
  Computational.outerNetPort (jucPartyPort m) (jucTickPort m) sigPartyPort sigTickPort

/-! ### State encoding and strict-PPT certificate for `jucSigHybrid m` -/

section JucHybridPPT

private enc_structure encJucSide (m : ℕ) : JucSide m where
  slots : (encFinFn m encSigSlots),
  active : (encOption (encFinEnum (Fin m)))

private enc_structure encJucState (m : ℕ) : JucState m where
  side : (encFinFn 2 (encJucSide m)),
  keys : (encFinFn m (encOption encBits))

private def decFinEnum (m : ℕ) [NeZero m] (w : List Bool) : Fin m :=
  ⟨w.length % m, Nat.mod_lt _ (NeZero.pos m)⟩

private theorem decFinEnum_enc (m : ℕ) [NeZero m] (i : Fin m) :
    decFinEnum m (encFinEnum (Fin m) i) = i := by
  ext; simp [decFinEnum, encFinEnum_fin_apply, Nat.mod_eq_of_lt i.isLt]

private def decFinFn (m : ℕ) {α : Type} (dec : List Bool → α) (dflt : α)
    (w : List Bool) : Fin m → α :=
  fun i => ((frames w).map dec).getD i.val dflt

private theorem decFinFn_enc (m : ℕ) {α : Type} {enc : α ↪ List Bool}
    {dec : List Bool → α} (hdec : ∀ a, dec (enc a) = a) (dflt : α) (f : Fin m → α) :
    decFinFn m dec dflt (encFinFn m enc f) = f := by
  funext i
  simp only [decFinFn, encFinFn_apply, frames_encList, List.map_map, Function.comp_def, hdec,
    List.map_id', List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some]

private theorem computable_decFinFn (m : ℕ) {α : Type} {enc : α ↪ List Bool}
    {dec : List Bool → α} (hc : ComputableInPolyTime dec encBits enc) (dflt : α) :
    ComputableInPolyTime (decFinFn m dec dflt) encBits (encFinFn m enc) :=
  ComputableInPolyTime.finFn fun i =>
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.map hc).comp computableInPolyTime_frames)
      (ComputableInPolyTime.const i.val) dflt

private def decOptFin (m : ℕ) [NeZero m] (w : List Bool) : Option (Fin m) :=
  if w.isEmpty then none else some (decFinEnum m w.tail)

private theorem decOptFin_enc (m : ℕ) [NeZero m] (o : Option (Fin m)) :
    decOptFin m (encOption (encFinEnum (Fin m)) o) = o := by
  cases o with
  | none => rfl
  | some i =>
    simp only [decOptFin, encOption_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.tail_cons, decFinEnum_enc]

private def decJucSide (m : ℕ) [NeZero m] (w : List Bool) : JucSide m :=
  ⟨decFinFn m sigSlotsDecoder.decode {} (undelimit w), decOptFin m (dropDelimited w)⟩

private theorem decJucSide_enc (m : ℕ) [NeZero m] (d : JucSide m) :
    decJucSide m (encJucSide m d) = d := by
  cases d
  simp only [decJucSide, encJucSide_apply, encJucSideFields, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append,
    decFinFn_enc m sigSlotsDecoder.decode_enc, decOptFin_enc]

private def jucStateCodec (m : ℕ) [NeZero m] : WordCodec (JucState m) where
  enc := encJucState m
  decode w :=
    ⟨decFinFn 2 (decJucSide m) {} (undelimit w),
      decFinFn m (Decoder.option Decoder.bits).decode none (dropDelimited w)⟩
  decode_enc s := by
    cases s
    simp only [encJucState_apply, encJucStateFields, encProd_apply,
      undelimit_delimit_append, dropDelimited_delimit_append,
      decFinFn_enc 2 (decJucSide_enc m), decFinFn_enc m (Decoder.option Decoder.bits).decode_enc]

private theorem computable_jucStateCodec_decode (m : ℕ) [NeZero m] :
    ComputableInPolyTime (jucStateCodec m).decode encBits (encJucState m) := by
  have hfe : ComputableInPolyTime (decFinEnum m) encBits (encFinEnum (Fin m)) :=
    (ComputableInPolyTime.unary_finMod (NeZero.pos m) (encFinEnum (Fin m))).comp
      ComputableInPolyTime.length_bits
  have hof : ComputableInPolyTime (decOptFin m) encBits (encOption (encFinEnum (Fin m))) := by
    unfold decOptFin; fun_prop
  have hs : ComputableInPolyTime (decJucSide m) encBits (encJucSide m) :=
    encJucSide_mk_polyTime m
      ((computable_decFinFn m sigSlotsDecoder.computableInPolyTime {}).comp
        ComputableInPolyTime.undelimit)
      (hof.comp ComputableInPolyTime.dropDelimited)
  exact encJucState_mk_polyTime m
    ((computable_decFinFn 2 hs {}).comp ComputableInPolyTime.undelimit)
    ((computable_decFinFn m (Decoder.option Decoder.bits).computableInPolyTime none).comp
      ComputableInPolyTime.dropDelimited)

private theorem computable_finFn_update {k : ℕ} {α γ : Type}
    {enc : α ↪ List Bool} {encIn : γ ↪ List Bool} {idxEnc : Fin k ↪ List Bool}
    {f : γ → Fin k → α} {j : γ → Fin k} {v : γ → α}
    (hf : ComputableInPolyTime f encIn (encFinFn k enc))
    (hj : ComputableInPolyTime j encIn idxEnc)
    (hv : ComputableInPolyTime v encIn enc) :
    ComputableInPolyTime (fun a => Function.update (f a) (j a) (v a)) encIn (encFinFn k enc) :=
  hj.finite_cases (branch := fun j₀ a => Function.update (f a) j₀ (v a)) fun j₀ =>
    ComputableInPolyTime.finFn fun i => by
      by_cases h : i = j₀
      · subst h; exact hv.of_enc_eq fun a => by simp
      · exact ((ComputableInPolyTime.finFn_apply enc i).comp hf).of_enc_eq fun a => by
          simp [Function.update_of_ne h]

private theorem computable_sigOutputEquiv :
    ComputableInPolyTime sigOutputEquiv sigIOPort.reply (encSum encBits (encSum encBits encBool)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computable_sigKeyOf :
    ComputableInPolyTime sigKeyOf sigPartyPort.reply (encOption encBits) := by
  have hi : ComputableInPolyTime (fun o : SigOutput => sigKeyOf (some o))
      sigIOPort.reply (encOption encBits) :=
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.optionSome encBits)
      (ComputableInPolyTime.const (encIn := encSum encBits encBool) none)).comp
      computable_sigOutputEquiv).of_enc_eq fun o => by cases o <;> rfl
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option SigOutput) (o : SigOutput) => sigKeyOf (some o))
    (ComputableInPolyTime.id' (encIn := sigPartyPort.reply))
    (ComputableInPolyTime.const none) (hi.comp (ComputableInPolyTime.snd _ _))).of_enc_eq
    fun r => by cases r <;> rfl

private theorem computable_sigSlots_deliver :
    ComputableInPolyTime (fun p : SigSlots × SigOutput => p.1.deliver p.2)
      (encProd encSigSlots sigIOPort.reply) encSigSlots := by
  have h1 : ComputableInPolyTime (fun p : SigSlots × List Bool => p.1.deliver (.key p.2))
      (encProd encSigSlots encBits) encSigSlots := ComputableInPolyTime.fst _ _
  have h2 : ComputableInPolyTime (fun p : SigSlots × List Bool => p.1.deliver (.signature p.2))
      (encProd encSigSlots encBits) encSigSlots := by simp only [SigSlots.deliver]; polytime
  have h3 : ComputableInPolyTime (fun p : SigSlots × Bool => p.1.deliver (.verified p.2))
      (encProd encSigSlots encBool) encSigSlots := by simp only [SigSlots.deliver]; polytime
  have hmap : ComputableInPolyTime
      (fun p : SigSlots × SigOutput => (p.1, sigOutputEquiv p.2))
      (encProd encSigSlots sigIOPort.reply)
      (encProd encSigSlots (encSum encBits (encSum encBits encBool))) :=
    (ComputableInPolyTime.fst _ _).prod
      (computable_sigOutputEquiv.comp (ComputableInPolyTime.snd _ _))
  exact ((ComputableInPolyTime.sumElimSnd (left := fun (p : SigSlots) pk => p.deliver (.key pk))
    (right := fun (p : SigSlots) => Sum.elim (fun sig => p.deliver (.signature sig))
      (fun ok => p.deliver (.verified ok)))
    h1 (ComputableInPolyTime.sumElimSnd
      (left := fun (p : SigSlots) sig => p.deliver (.signature sig))
      (right := fun (p : SigSlots) ok => p.deliver (.verified ok)) h2 h3)).comp
    hmap).of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl

private theorem computable_jucSide_collect (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : JucSide m × Option SigOutput => p.1.collect p.2)
      (encProd (encJucSide m) sigPartyPort.reply) (encJucSide m) := by
  let E := encProd (encJucSide m) sigIOPort.reply
  have hd : ComputableInPolyTime (fun p : JucSide m × SigOutput => p.1) E (encJucSide m) :=
    ComputableInPolyTime.fst _ _
  have ho : ComputableInPolyTime (fun p : JucSide m × SigOutput => p.2) E sigIOPort.reply :=
    ComputableInPolyTime.snd _ _
  have hact := encJucSide_active_polyTime m hd
  have ha := hact.optionGetDWithInput (ComputableInPolyTime.const (0 : Fin m))
  have hsl := encJucSide_slots_polyTime m hd
  have hupd := computable_finFn_update hsl ha
    (computable_sigSlots_deliver.comp ((ComputableInPolyTime.finFn_apply' hsl ha).prod ho))
  have hsome : ComputableInPolyTime (fun p : JucSide m × SigOutput => p.1.collect (some p.2))
      E (encJucSide m) :=
    (ComputableInPolyTime.ite hact.optionIsSome
      (encJucSide_mk_polyTime m hupd (ComputableInPolyTime.const none)) hd).of_enc_eq
      fun ⟨d, o⟩ => by cases ha' : d.active <;> simp [JucSide.collect, ha']
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (p : JucSide m × Option SigOutput) (o : SigOutput) => p.1.collect (some o))
    (ComputableInPolyTime.snd (encJucSide m) sigPartyPort.reply)
    (ComputableInPolyTime.fst (encJucSide m) sigPartyPort.reply)
    (hsome.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)))).of_enc_eq fun ⟨_, r⟩ => by cases r <;> rfl

private theorem computable_jucSide_next (m : ℕ) (i : Fin 2) (j : Fin m) :
    ComputableInPolyTime (fun d : JucSide m => d.next i j)
      (encJucSide m) (encOption sigIOPort.query) := by
  have hsl : ComputableInPolyTime (fun d : JucSide m => d.slots j) (encJucSide m) encSigSlots :=
    (ComputableInPolyTime.finFn_apply encSigSlots j).comp
      (encJucSide_slots_polyTime m (ComputableInPolyTime.id' (encIn := encJucSide m)))
  have ha := encJucSide_active_polyTime m (ComputableInPolyTime.id' (encIn := encJucSide m))
  have hnone : ComputableInPolyTime (fun d : JucSide m => d.active.isNone)
      (encJucSide m) encBool :=
    (ComputableInPolyTime.bool_not.comp ha.optionIsSome).of_enc_eq fun d => by
      cases h : d.active <;> simp [h]
  have htag : ComputableInPolyTime (fun w : List Bool => tagSession j w) encBits encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const (List.replicate j.val true))
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) ComputableInPolyTime.id')
  have hsign : ComputableInPolyTime (fun w : List Bool => SigInput.sign (tagSession j w))
      encBits sigIOPort.query :=
    computable_sigInputEquiv_symm.comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp htag)))
  have ht : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool =>
      (t.1, tagSession j t.2.1, t.2.2)) encSigVerifyTriple encSigVerifyTriple :=
    (ComputableInPolyTime.fst _ _).prod
      ((htag.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hver : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => SigInput.verify t.1 (tagSession j t.2.1) t.2.2)
      encSigVerifyTriple sigIOPort.query :=
    computable_sigInputEquiv_symm.comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp ht)))))
  have mkBranch {β : Type} {eb : β ↪ List Bool} {get : JucSide m → Option β}
      {wrap : β → SigInput} (hget : ComputableInPolyTime get (encJucSide m) (encOption eb))
      (hwrap : ComputableInPolyTime wrap eb sigIOPort.query)
      (heq : ∀ d : JucSide m, d.next i j =
        if d.active.isNone then (get d).map wrap else none) :
      ComputableInPolyTime (fun d : JucSide m => d.next i j)
        (encJucSide m) (encOption sigIOPort.query) := by
    have hm := ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : JucSide m) (x : β) => some (wrap x)) hget
      (ComputableInPolyTime.const (encOut := encOption sigIOPort.query) none)
      ((ComputableInPolyTime.optionSome sigIOPort.query).comp
        (hwrap.comp (ComputableInPolyTime.snd _ _)))
    exact (ComputableInPolyTime.ite hnone hm (ComputableInPolyTime.const none)).of_enc_eq
      fun d => by rw [heq d]; cases get d <;> cases d.active <;> rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact mkBranch (encSigSlots_pendingSign_polyTime hsl) hsign fun d => by
      cases h : (d.slots j).pendingSign <;> cases ha' : d.active <;>
        simp [JucSide.next, SigSlots.unanswered, tagInput, h, ha']
  · exact mkBranch (encSigSlots_pendingVerify_polyTime hsl) hver fun d => by
      cases h : (d.slots j).pendingVerify <;> cases ha' : d.active <;>
        simp [JucSide.next, SigSlots.unanswered, tagInput, h, ha']

private theorem computable_jucState_onParty (m : ℕ) [NeZero m] (i : Fin 2) :
    ComputableInPolyTime
      (fun p : (JucState m × SubSessionInput (Fin m) SigInput) × Option SigOutput =>
        p.1.1.onParty p.2 i p.1.2)
      (encProd (encProd (encJucState m) (jucIOPort m).query) sigPartyPort.reply)
      (encProd sigPartyPort.reply (encJucState m)) := by
  let E := encProd (encProd (encJucState m) (jucIOPort m).query) sigPartyPort.reply
  have hs : ComputableInPolyTime (fun p : (JucState m × SubSessionInput (Fin m) SigInput) ×
      Option SigOutput => p.1.1) E (encJucState m) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hreq : ComputableInPolyTime (fun p : (JucState m × SubSessionInput (Fin m) SigInput) ×
      Option SigOutput => (p.1.2.ssid, p.1.2.input))
      E (encProd (encFinEnum (Fin m)) sigIOPort.query) :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl
  have hssid := (ComputableInPolyTime.fst _ _).comp hreq
  have hinp := (ComputableInPolyTime.snd _ _).comp hreq
  have hside := encJucState_side_polyTime m hs
  have hkeys := encJucState_keys_polyTime m hs
  have hd := (computable_jucSide_collect m).comp
    (((ComputableInPolyTime.finFn_apply (encJucSide m) i).comp hside).prod
      (ComputableInPolyTime.snd _ _))
  have hdSl := encJucSide_slots_polyTime m hd
  have hcur := ComputableInPolyTime.finFn_apply' hdSl hssid
  have hstep : ComputableInPolyTime
      (fun p : (JucState m × SubSessionInput (Fin m) SigInput) × Option SigOutput =>
        (((p.1.1.side i).collect p.2).slots p.1.2.ssid).onInput (p.1.1.keys p.1.2.ssid) i
          p.1.2.input) E (encProd sigPartyPort.reply encSigSlots) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact computable_sigSlots_onSigner.comp
        ((hcur.prod (ComputableInPolyTime.finFn_apply' hkeys hssid)).prod hinp)
    · exact computable_sigSlots_onVerifier.comp (hcur.prod hinp)
  have hd' := encJucSide_mk_polyTime m (computable_finFn_update hdSl hssid hstep.snd')
    (encJucSide_active_polyTime m hd)
  exact hstep.fst'.prod (encJucState_mk_polyTime m
    (computable_finFn_update hside
      (ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) i) hd')
    hkeys)

private theorem computable_jucState_fetchKey (m : ℕ) [NeZero m] (j : Fin m) :
    ComputableInPolyTime
      (fun p : (JucState m × Option SigOutput) × Option (List Bool) => p.1.1.fetchKey p.1.2 j p.2)
      (encProd (encProd (encJucState m) sigPartyPort.reply) (encOption encBits))
      (encJucState m) := by
  let E := encProd (encProd (encJucState m) sigPartyPort.reply) (encOption encBits)
  have hs : ComputableInPolyTime
      (fun p : (JucState m × Option SigOutput) × Option (List Bool) => p.1.1) E (encJucState m) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime
      (fun p : (JucState m × Option SigOutput) × Option (List Bool) => p.2)
      E (encOption encBits) := ComputableInPolyTime.snd _ _
  have hside := encJucState_side_polyTime m hs
  have hkeys := encJucState_keys_polyTime m hs
  have hd := (computable_jucSide_collect m).comp
    (((ComputableInPolyTime.finFn_apply (encJucSide m) 0).comp hside).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hdSl := encJucSide_slots_polyTime m hd
  have hcur := (ComputableInPolyTime.finFn_apply encSigSlots j).comp hdSl
  have hslot' := encSigSlots_mk_polyTime (ComputableInPolyTime.const false)
    (encSigSlots_pendingSign_polyTime hcur) (encSigSlots_sigOut_polyTime hcur)
    (encSigSlots_pendingVerify_polyTime hcur) (encSigSlots_verifyOut_polyTime hcur)
  have hdClear := encJucSide_mk_polyTime m
    (computable_finFn_update hdSl (ComputableInPolyTime.const (encOut := encFinEnum (Fin m)) j)
      hslot') (encJucSide_active_polyTime m hd)
  have hyes := encJucState_mk_polyTime m
    (computable_finFn_update hside (ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) 0)
      hdClear)
    (computable_finFn_update hkeys (ComputableInPolyTime.const (encOut := encFinEnum (Fin m)) j) hk)
  have hno := encJucState_mk_polyTime m
    (computable_finFn_update hside (ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) 0) hd)
    hkeys
  exact (ComputableInPolyTime.ite hk.optionIsSome hyes hno).of_enc_eq
    fun ⟨⟨_, _⟩, k⟩ => by cases k <;> rfl

/-! ### Length growth of `jucStateCodec m` -/

private theorem length_encFinFn_update_add_le {k : ℕ} {α : Type} (enc : α ↪ List Bool)
    (f : Fin k → α) (j : Fin k) (v : α) (δ : ℕ)
    (h : (enc v).length ≤ (enc (f j)).length + δ) :
    (encFinFn k enc (Function.update f j v)).length ≤ (encFinFn k enc f).length + 2 * δ := by
  classical
  rw [length_encFinFn, length_encFinFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have heq : ∑ i ∈ Finset.univ.erase j, (2 * (enc (Function.update f j v i)).length + 1) =
      ∑ i ∈ Finset.univ.erase j, (2 * (enc (f i)).length + 1) :=
    Finset.sum_congr rfl fun i hi => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq, Function.update_self]; omega

private theorem length_encSigSlots (p : SigSlots) :
    (encSigSlots p).length =
      6 + 2 * (encOption encBits p.pendingSign).length +
        2 * (encOption encBits p.sigOut).length +
        2 * (encOption encSigVerifyTriple p.pendingVerify).length +
        (encOption encBool p.verifyOut).length := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [encSigSlots_apply, encSigSlotsFields, length_encProd, encSigVerifyTriple, hb]
  omega

private theorem length_encSigSlots_deliver_le (p : SigSlots) (out : SigOutput) :
    (encSigSlots (p.deliver out)).length ≤
      (encSigSlots p).length + 2 * (sigIOPort.reply out).length + 4 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  rcases out with pk | sig | ok <;>
    simp only [SigSlots.deliver, length_encSigSlots, encOption_some, encOption_none,
      List.length_cons, List.length_nil, hbits, hb]
  · omega
  · have : (sigIOPort.reply (.signature sig)).length = sig.length + 2 := rfl; omega
  · omega

private theorem length_encJucSide_collect_le {m : ℕ} (d : JucSide m) (r : Option SigOutput) :
    (encJucSide m (d.collect r)).length ≤
      (encJucSide m d).length + 8 * (sigPartyPort.reply r).length + 16 := by
  rcases r with _ | out
  · simp [JucSide.collect]; omega
  · cases ha : d.active with
    | none => simp [JucSide.collect, ha]; omega
    | some a =>
      have h1 := length_encFinFn_update_add_le encSigSlots d.slots a ((d.slots a).deliver out)
        (2 * (sigIOPort.reply out).length + 4) (length_encSigSlots_deliver_le (d.slots a) out)
      have hrep : (sigPartyPort.reply (some out)).length = (sigIOPort.reply out).length + 1 := rfl
      simp only [JucSide.collect, ha, encJucSide_apply, encJucSideFields, length_encProd,
        encOption_none, List.length_nil]
      omega

private theorem length_encSigSlots_onInput_le (p : SigSlots) (vk : Option (List Bool))
    (i : Fin 2) (x : SigInput) :
    (encSigSlots (p.onInput vk i x).2).length ≤
      (encSigSlots p).length + 2 * (sigIOPort.query x).length + 4 := by
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, ↓reduceIte, SigSlots.onSigner, length_encSigSlots] <;>
      (try split_ifs) <;>
      (try simp only [encOption_some, encOption_none, List.length_cons, List.length_nil, hbits])
    all_goals try omega
    have : (sigIOPort.query (.sign msg)).length = msg.length + 3 := rfl; omega
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        SigSlots.onVerifier, length_encSigSlots] <;>
      (try split_ifs) <;>
      (try simp only [encOption_some, encOption_none, List.length_cons, List.length_nil])
    all_goals try omega
    have : (sigIOPort.query (.verify pk msg sig)).length =
        (encSigVerifyTriple (pk, msg, sig)).length + 5 := rfl; omega

private theorem length_encJucState_updateSide_le {m : ℕ} (s : JucState m) (i : Fin 2)
    (d : JucSide m) (δ : ℕ) (hd : (encJucSide m d).length ≤ (encJucSide m (s.side i)).length + δ) :
    (encJucState m { s with side := Function.update s.side i d }).length ≤
      (encJucState m s).length + 4 * δ := by
  have h := length_encFinFn_update_add_le (encJucSide m) s.side i d δ hd
  simp only [encJucState_apply, encJucStateFields, length_encProd]; omega

private theorem length_encJucSide_updateSlots_le {m : ℕ} (d : JucSide m)
    (slots' : Fin m → SigSlots) (δ : ℕ)
    (h : (encFinFn m encSigSlots slots').length ≤ (encFinFn m encSigSlots d.slots).length + δ) :
    (encJucSide m { d with slots := slots' }).length ≤ (encJucSide m d).length + 2 * δ := by
  have ha : (encJucSide m { d with slots := slots' }).length =
      2 * (encFinFn m encSigSlots slots').length + 1 +
        (encOption (encFinEnum (Fin m)) d.active).length := by
    simp only [encJucSide_apply, encJucSideFields, length_encProd]
  have hb : (encJucSide m d).length =
      2 * (encFinFn m encSigSlots d.slots).length + 1 +
        (encOption (encFinEnum (Fin m)) d.active).length := by
    simp only [encJucSide_apply, encJucSideFields, length_encProd]
  omega

private theorem length_encJucState_onParty_le {m : ℕ} [NeZero m] (s : JucState m)
    (r : Option SigOutput) (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) :
    (encJucState m (s.onParty r i req).2).length ≤
      (encJucState m s).length + 32 * (sigPartyPort.reply r).length +
        32 * ((jucPartyPort m).query (i, req)).length + 128 := by
  let d := (s.side i).collect r
  let res := (d.slots req.ssid).onInput (s.keys req.ssid) i req.input
  have h1 := length_encJucSide_collect_le (s.side i) r
  have h2 := length_encFinFn_update_add_le encSigSlots d.slots req.ssid res.2
    (2 * (sigIOPort.query req.input).length + 4)
    (length_encSigSlots_onInput_le (d.slots req.ssid) (s.keys req.ssid) i req.input)
  have hq : (sigIOPort.query req.input).length ≤ ((jucPartyPort m).query (i, req)).length := by
    change _ ≤ (encProd (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin m)) sigIOPort.query)
      (i, req.ssid, req.input)).length
    simp only [length_encProd]; omega
  have h1' : (encJucSide m d).length ≤
      (encJucSide m (s.side i)).length + 8 * (sigPartyPort.reply r).length + 16 := h1
  have hd : (encJucSide m { d with slots := Function.update d.slots req.ssid res.2 }).length ≤
      (encJucSide m (s.side i)).length +
        (8 * (sigPartyPort.reply r).length +
          8 * ((jucPartyPort m).query (i, req)).length + 32) :=
    (length_encJucSide_updateSlots_le d _ _ h2).trans (by omega)
  exact (length_encJucState_updateSide_le s i _ _ hd).trans (by omega)

private theorem length_encJucState_fetchKey_le {m : ℕ} (s : JucState m)
    (r k : Option SigOutput) (j : Fin m) :
    (encJucState m (s.fetchKey r j (sigKeyOf k))).length ≤
      (encJucState m s).length + 32 * (sigPartyPort.reply r).length +
        2 * (sigPartyPort.reply k).length + 70 := by
  let d := (s.side 0).collect r
  have h1 := length_encJucSide_collect_le (s.side 0) r
  have h1' : (encJucSide m d).length ≤
      (encJucSide m (s.side 0)).length + (8 * (sigPartyPort.reply r).length + 16) := by
    change (encJucSide m ((s.side 0).collect r)).length ≤ _; omega
  cases hk : sigKeyOf k with
  | none =>
    simp only [JucState.fetchKey]
    exact (length_encJucState_updateSide_le s 0 d _ h1').trans (by omega)
  | some pk =>
    have hpk : pk.length ≤ (sigPartyPort.reply k).length := by
      rcases k with _ | (pk' | _ | _) <;>
        simp only [sigKeyOf, reduceCtorEq, Option.some.injEq] at hk
      subst hk; change pk'.length ≤ pk'.length + 2; omega
    let slot' : SigSlots := { d.slots j with keyGenPending := false }
    have hupd := length_encFinFn_update_add_le encSigSlots d.slots j slot' 0
      (by simp [slot'])
    have hd : (encJucSide m { d with slots := Function.update d.slots j slot' }).length ≤
        (encJucSide m (s.side 0)).length + (8 * (sigPartyPort.reply r).length + 16) :=
      (length_encJucSide_updateSlots_le d _ _ hupd).trans (by omega)
    have hside := length_encFinFn_update_add_le (encJucSide m) s.side 0
      { d with slots := Function.update d.slots j slot' } _ hd
    have hkeys := length_encFinFn_update_add_le (encOption encBits) s.keys j (some pk)
      (pk.length + 1) (by simp only [encOption_some, List.length_cons, encBits_apply]; omega)
    have hst : (encJucState m (s.fetchKey r j (some pk))).length =
        2 * (encFinFn 2 (encJucSide m) (Function.update s.side 0
          { d with slots := Function.update d.slots j slot' })).length + 1 +
          (encFinFn m (encOption encBits) (Function.update s.keys j (some pk))).length := by
      simp only [JucState.fetchKey, encJucState_apply, encJucStateFields, length_encProd]; rfl
    have hst0 : (encJucState m s).length =
        2 * (encFinFn 2 (encJucSide m) s.side).length + 1 +
          (encFinFn m (encOption encBits) s.keys).length := by
      simp only [encJucState_apply, encJucStateFields, length_encProd]
    omega

private abbrev JucHybI (m : ℕ) [NeZero m] :=
  WordInterface.protocol (jucPartyPort m) (jucTickPort m)

private abbrev JucHybArg (m : ℕ) [NeZero m] :=
  PPTParam 2 × ((JucHybI m).Channel × List Bool) × List Bool

private noncomputable abbrev encJucHybArg (m : ℕ) [NeZero m] : JucHybArg m ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite (JucHybI m).Channel) encBits

private theorem isOraclePPTOn_subCall {α : Type} {input : α ↪ List Bool}
    {q : α → Fin 2 × SigInput} {limit : α → ℕ}
    (hq : ComputableInPolyTime q input sigPartyPort.query)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input sigPartyPort.reply
      (fun a => (WordInterface.net sigPartyPort).lowerQuery (limit a) (q a)) :=
  (IsOraclePPTOn.query_take () hq.encoding_comp hlimit).map
    sigPartyPort.replyDecoder.computableInPolyTime

private theorem isOraclePPTOn_jucHyb_party (m : ℕ) [NeZero m] (i : Fin 2) :
    IsOraclePPTOn (encJucHybArg m) (encProd encBits encBits) (fun x : JucHybArg m =>
      let req := ((jucPartyPort m).queryDecoder.decode x.2.1.2).2
      let s := (jucStateCodec m).decode x.2.2
      (fun r => ((jucPartyPort m).reply (s.onParty r i req).1,
        (jucStateCodec m).enc (s.onParty r i req).2)) <$>
        (WordInterface.net sigPartyPort).lowerQuery x.1.replyBound (i, sigPoll i)) := by
  have hst : ComputableInPolyTime (fun x : JucHybArg m => x.2.2) (encJucHybArg m) encBits := by
    unfold encJucHybArg encHandlerCall; fun_prop
  have hw : ComputableInPolyTime (fun x : JucHybArg m => x.2.1.2) (encJucHybArg m) encBits := by
    unfold encJucHybArg encHandlerCall; fun_prop
  have hlim : ComputableInPolyTime (fun x : JucHybArg m => x.1.replyBound)
      (encJucHybArg m) encUnary := by
    unfold encJucHybArg encHandlerCall; fun_prop
  have hs := (computable_jucStateCodec_decode m).comp hst
  have hreq : ComputableInPolyTime
      (fun x : JucHybArg m => ((jucPartyPort m).queryDecoder.decode x.2.1.2).2)
      (encJucHybArg m) (jucIOPort m).query :=
    (ComputableInPolyTime.snd _ _).comp ((jucPartyPort m).queryDecoder.computableInPolyTime.comp hw)
  have hout := (computable_jucState_onParty m i).comp
    (((hs.prod hreq).comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact (isOraclePPTOn_subCall (ComputableInPolyTime.const (i, sigPoll i)) hlim).map_with
    (hout.fst'.encoding_comp.prod hout.snd'.encoding_comp)

private theorem computable_jucHyb_lim (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun x : JucHybArg m => x.1.replyBound) (encJucHybArg m) encUnary := by
  unfold encJucHybArg encHandlerCall; fun_prop

private theorem computable_jucHyb_state1 (m : ℕ) [NeZero m] :
    ComputableInPolyTime
      (fun a : JucHybArg m × Option SigOutput => (jucStateCodec m).decode a.1.2.2)
      (encProd (encJucHybArg m) sigPartyPort.reply) (encJucState m) := by
  have hst : ComputableInPolyTime (fun x : JucHybArg m => x.2.2) (encJucHybArg m) encBits := by
    unfold encJucHybArg encHandlerCall; fun_prop
  exact ((computable_jucStateCodec_decode m).comp hst).comp
    (ComputableInPolyTime.fst (encJucHybArg m) sigPartyPort.reply)

private theorem isOraclePPTOn_jucHyb_key (m : ℕ) [NeZero m] (j : Fin m) :
    IsOraclePPTOn (encJucHybArg m) (encProd encBits encBits) (fun x : JucHybArg m =>
      let s := (jucStateCodec m).decode x.2.2
      do
        let r ← (WordInterface.net sigPartyPort).lowerQuery x.1.replyBound ((0 : Fin 2), sigPoll 0)
        let d := (s.side 0).collect r
        if (d.slots j).keyGenPending then do
          let _ ← (WordInterface.net sigPartyPort).lowerQuery x.1.replyBound
            ((0 : Fin 2), SigInput.keyGen)
          let k ← (WordInterface.net sigPartyPort).lowerQuery x.1.replyBound
            ((0 : Fin 2), SigInput.pollKey)
          pure ((jucTickPort m).reply (), (jucStateCodec m).enc (s.fetchKey r j (sigKeyOf k)))
        else
          pure ((jucTickPort m).reply (),
            (jucStateCodec m).enc { s with side := Function.update s.side 0 d })) := by
  have hlim := computable_jucHyb_lim m
  let ER := encProd (encJucHybArg m) sigPartyPort.reply
  have hs1 := computable_jucHyb_state1 m
  have hr1 : ComputableInPolyTime (fun a : JucHybArg m × Option SigOutput => a.2)
      ER sigPartyPort.reply := ComputableInPolyTime.snd _ _
  have hside := encJucState_side_polyTime m hs1
  have hd := (computable_jucSide_collect m).comp
    (((ComputableInPolyTime.finFn_apply (encJucSide m) 0).comp hside).prod hr1)
  have hcond := encSigSlots_keyGenPending_polyTime
    ((ComputableInPolyTime.finFn_apply encSigSlots j).comp (encJucSide_slots_polyTime m hd))
  have hno := (ComputableInPolyTime.const (encOut := encBits) ((jucTickPort m).reply ())).prod
    (encJucState_mk_polyTime m (computable_finFn_update hside
      (ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) 0) hd)
      (encJucState_keys_polyTime m hs1)).encoding_comp
  have hlim1 := hlim.comp (ComputableInPolyTime.fst (encJucHybArg m) sigPartyPort.reply)
  have hfetch := (computable_jucState_fetchKey m j).comp
    ((((hs1.prod hr1).comp (ComputableInPolyTime.fst ER sigPartyPort.reply)).comp
      (ComputableInPolyTime.fst (encProd ER sigPartyPort.reply) sigPartyPort.reply)).prod
      (computable_sigKeyOf.comp (ComputableInPolyTime.snd _ _)))
  have hpoll := ((isOraclePPTOn_subCall (ComputableInPolyTime.const ((0 : Fin 2), SigInput.pollKey))
    (hlim1.comp (ComputableInPolyTime.fst ER sigPartyPort.reply))).map_with
    (f := fun (a : (JucHybArg m × Option SigOutput) × Option SigOutput) (k : Option SigOutput) =>
      ((jucTickPort m).reply (),
        (jucStateCodec m).enc (((jucStateCodec m).decode a.1.1.2.2).fetchKey a.1.2 j (sigKeyOf k))))
    ((ComputableInPolyTime.const (encOut := encBits) ((jucTickPort m).reply ())).prod
      hfetch.encoding_comp)).congr fun _ _ o t =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t) (map_eq_bind_pure_comp _ _ _)
  exact IsOraclePPTOn.bind_with
    (isOraclePPTOn_subCall (ComputableInPolyTime.const ((0 : Fin 2), sigPoll 0)) hlim)
    (IsOraclePPTOn.cond hcond
      (IsOraclePPTOn.bind_with
        (isOraclePPTOn_subCall (ComputableInPolyTime.const ((0 : Fin 2), SigInput.keyGen)) hlim1)
        hpoll) hno.isOraclePPTOn)

private theorem isOraclePPTOn_jucHyb_submit (m : ℕ) [NeZero m] (i : Fin 2) (j : Fin m) :
    IsOraclePPTOn (encJucHybArg m) (encProd encBits encBits) (fun x : JucHybArg m =>
      let s := (jucStateCodec m).decode x.2.2
      do
        let r ← (WordInterface.net sigPartyPort).lowerQuery x.1.replyBound (i, sigPoll i)
        let d := (s.side i).collect r
        if (d.next i j).isSome then do
          let _ ← (WordInterface.net sigPartyPort).lowerQuery x.1.replyBound
            (i, (d.next i j).getD .keyGen)
          pure ((jucTickPort m).reply (), (jucStateCodec m).enc
            { s with side := Function.update s.side i { d with active := some j } })
        else
          pure ((jucTickPort m).reply (),
            (jucStateCodec m).enc { s with side := Function.update s.side i d })) := by
  have hlim := computable_jucHyb_lim m
  let ER := encProd (encJucHybArg m) sigPartyPort.reply
  have hs1 := computable_jucHyb_state1 m
  have hside := encJucState_side_polyTime m hs1
  have hd := (computable_jucSide_collect m).comp
    (((ComputableInPolyTime.finFn_apply (encJucSide m) i).comp hside).prod
      (ComputableInPolyTime.snd _ _))
  have hnext := (computable_jucSide_next m i j).comp hd
  have hq : ComputableInPolyTime
      (fun a : JucHybArg m × Option SigOutput =>
        (i, (((((jucStateCodec m).decode a.1.2.2).side i).collect a.2).next i j).getD .keyGen))
      ER sigPartyPort.query :=
    (ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) i).prod
      (hnext.optionGetDWithInput (ComputableInPolyTime.const SigInput.keyGen))
  have hdAct := encJucSide_mk_polyTime m (encJucSide_slots_polyTime m hd)
    (ComputableInPolyTime.const (encOut := encOption (encFinEnum (Fin m))) (some j))
  have mkOut {f : JucHybArg m × Option SigOutput → JucSide m}
      (hf : ComputableInPolyTime f ER (encJucSide m)) :
      ComputableInPolyTime
        (fun a : JucHybArg m × Option SigOutput =>
          ((jucTickPort m).reply (),
            (encJucState m) { (jucStateCodec m).decode a.1.2.2 with
              side := Function.update ((jucStateCodec m).decode a.1.2.2).side i (f a) }))
        ER (encProd encBits encBits) :=
    (ComputableInPolyTime.const (encOut := encBits) ((jucTickPort m).reply ())).prod
      (encJucState_mk_polyTime m (computable_finFn_update hside
        (ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) i) hf)
        (encJucState_keys_polyTime m hs1)).encoding_comp
  have hyes := ((isOraclePPTOn_subCall hq
    (hlim.comp (ComputableInPolyTime.fst (encJucHybArg m) sigPartyPort.reply))).map_with
    (f := fun (a : JucHybArg m × Option SigOutput) (_ : Option SigOutput) =>
      ((jucTickPort m).reply (),
        encJucState m { (jucStateCodec m).decode a.1.2.2 with
          side := Function.update ((jucStateCodec m).decode a.1.2.2).side i
            { (((jucStateCodec m).decode a.1.2.2).side i).collect a.2 with active := some j } }))
    ((mkOut hdAct).comp (ComputableInPolyTime.fst ER sigPartyPort.reply))).congr fun _ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (map_eq_bind_pure_comp _ _ _)
  exact IsOraclePPTOn.bind_with
    (isOraclePPTOn_subCall (ComputableInPolyTime.const (i, sigPoll i)) hlim)
    (IsOraclePPTOn.cond hnext.optionIsSome hyes (mkOut hd).isOraclePPTOn)

private theorem isOraclePPTOn_jucHyb_handle (m : ℕ) [NeZero m] :
    IsOraclePPTOn (encJucHybArg m) (encProd encBits encBits) (fun x : JucHybArg m =>
      wordHandle (jucSigHybrid m) (WordInterface.net sigPartyPort) (JucHybI m)
        (fun _ _ => jucStateCodec m) x.1 x.2.1 x.2.2) := by
  have : Finite (JucNetQ m) :=
    Finite.of_surjective (Sum.elim JucNetQ.key fun p : Fin 2 × Fin m => JucNetQ.submit p.1 p.2)
      fun | .key j => ⟨.inl j, rfl⟩ | .submit i j => ⟨.inr (i, j), rfl⟩
  have hch : ComputableInPolyTime (fun x : JucHybArg m => x.2.1.1) (encJucHybArg m)
      (encFinite (JucHybI m).Channel) := by unfold encJucHybArg encHandlerCall; fun_prop
  have hw : ComputableInPolyTime (fun x : JucHybArg m => x.2.1.2) (encJucHybArg m) encBits := by
    unfold encJucHybArg encHandlerCall; fun_prop
  have hparty : IsOraclePPTOn (encJucHybArg m) (encProd encBits encBits) (fun x : JucHybArg m =>
      wordHandle (jucSigHybrid m) (WordInterface.net sigPartyPort) (JucHybI m)
        (fun _ _ => jucStateCodec m) x.1 (.inl (), x.2.1.2) x.2.2) := by
    have hi := (WordPort.computable_partyIndex (n := 2) (jucIOPort m)).comp hw
    refine (IsOraclePPTOn.finite_cases hi (isOraclePPTOn_jucHyb_party m)).congr fun x _ o t' => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t')
    simp only [wordHandle, JucHybI, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
    rfl
  have htick : IsOraclePPTOn (encJucHybArg m) (encProd encBits encBits) (fun x : JucHybArg m =>
      wordHandle (jucSigHybrid m) (WordInterface.net sigPartyPort) (JucHybI m)
        (fun _ _ => jucStateCodec m) x.1 (.inr (), x.2.1.2) x.2.2) := by
    have ht := (jucTickPort m).queryDecoder.computableInPolyTime.comp hw
    refine (IsOraclePPTOn.finite_cases (branch := fun (t : JucNetQ m) (x : JucHybArg m) =>
      (fun y => ((jucTickPort m).reply y.1, (jucStateCodec m).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) x.1.replyBound
          (((jucSigHybrid m x.1.secParam x.1.corrupted).handle (.inr t)).run
            ((jucStateCodec m).decode x.2.2))) ht fun t => ?_).congr fun x _ o t' => by
      dsimp only [wordHandle, JucHybI, WordInterface.protocol, WordInterface.sum, WordInterface.net]
      rfl
    cases t with
    | key j =>
      refine (isOraclePPTOn_jucHyb_key m j).congr fun x _ o t' =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t') ?_
      simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, map_bind]
      refine bind_congr fun r => ?_
      split_ifs <;> simp [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, map_bind, map_pure]
    | submit i j =>
      refine (isOraclePPTOn_jucHyb_submit m i j).congr fun x _ o t' =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t') ?_
      simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, map_bind]
      refine bind_congr fun r => ?_
      cases (((jucStateCodec m).decode x.2.2).side i).collect r |>.next i j <;>
        simp [ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, map_pure]
  exact IsOraclePPTOn.finite_cases
    (branch := fun ch (x : JucHybArg m) => wordHandle (jucSigHybrid m)
      (WordInterface.net sigPartyPort) (JucHybI m) (fun _ _ => jucStateCodec m)
      x.1 (ch, x.2.1.2) x.2.2) hch fun | .inl () => hparty | .inr () => htick

private theorem jucSigHybrid_preserve_tick (m : ℕ) {sb : PPTParam 2 → ℕ}
    (hsub : ∀ p q r, r ∈ OracleComp.support
      ((WordInterface.net sigPartyPort).lowerQuery p.replyBound q) →
      (sigPartyPort.reply r).length ≤ sb p)
    (p : PPTParam 2) (t : JucNetQ m) (s : JucState m) (y : Unit × JucState m)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigPartyPort)
      p.replyBound (((jucSigHybrid m p.secParam p.corrupted).handle (.inr t)).run s))) :
    (encJucState m y.2).length ≤ (encJucState m s).length + (34 * sb p + 4 * m + 136) := by
  rcases t with j | ⟨i, j⟩
  · simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] at hy
    obtain ⟨r, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    have hsr := hsub p _ r hr
    split_ifs at hy'
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] at hy'
      obtain ⟨_, -, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
      obtain ⟨k, hk, hy'''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy''
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'''
      have hfk := length_encJucState_fetchKey_le s r k j
      have hsk := hsub p _ k hk; exact hfk.trans (by omega)
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      have hc0 : (encJucSide m ((s.side 0).collect r)).length ≤
          (encJucSide m (s.side 0)).length + (8 * (sigPartyPort.reply r).length + 16) := by
        have := length_encJucSide_collect_le (s.side 0) r; omega
      exact (length_encJucState_updateSide_le s 0 _ _ hc0).trans (by omega)
  · simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] at hy
    obtain ⟨r, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    have hsr := hsub p _ r hr
    have hc : (encJucSide m ((s.side i).collect r)).length ≤
        (encJucSide m (s.side i)).length + (8 * (sigPartyPort.reply r).length + 16) := by
      have := length_encJucSide_collect_le (s.side i) r; omega
    cases hnx : ((s.side i).collect r).next i j <;> rw [hnx] at hy'
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      exact (length_encJucState_updateSide_le s i _ _ hc).trans (by omega)
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] at hy'
      obtain ⟨_, -, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy''
      have hact : (encJucSide m { (s.side i).collect r with active := some j }).length ≤
          (encJucSide m (s.side i)).length + (8 * (sigPartyPort.reply r).length + m + 18) := by
        simp only [encJucSide_apply, encJucSideFields, length_encProd, encOption_some,
          List.length_cons, encFinEnum_fin_apply, encUnary_apply, List.length_replicate] at hc ⊢
        have := j.isLt; omega
      exact (length_encJucState_updateSide_le s i _ _ hact).trans (by omega)

/-- Library infrastructure (no cited result): `jucSigHybrid m` is strict PPT in this library's
word model for every fixed `m ≥ 1`. -/
theorem jucSigHybrid_isPPT (m : ℕ) [NeZero m] :
    (jucSigHybrid m).IsPPT (jucPartyPort m) (jucTickPort m) sigPartyPort := by
  obtain ⟨sb, hsb_poly, hsb⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net sigPartyPort)
  have hsub : ∀ p q r, r ∈ OracleComp.support
      ((WordInterface.net sigPartyPort).lowerQuery p.replyBound q) →
      (sigPartyPort.reply r).length ≤ sb p := fun p q _ hr => by
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    exact hsb p q w
  have hqlen : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        ((jucPartyPort m).query ((jucPartyPort m).queryDecoder.decode x.2)).length)
      (encProd (encPPTParam 2) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((jucPartyPort m).queryDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd _ _))
  refine ⟨{
    codec := fun _ _ => jucStateCodec m
    init := by
      change IsPPTOn (encPPTParam 2) encBits
        (fun _ => pure ((jucStateCodec m).enc ({} : JucState m)))
      exact (ComputableInPolyTime.const (encOut := encBits)
        ((jucStateCodec m).enc ({} : JucState m))).isPPTOn
    handle := isOraclePPTOn_jucHyb_handle m
    normalize := (computable_jucStateCodec_decode m).encoding_comp.comp
      (ComputableInPolyTime.snd _ _)
    growth := fun p w =>
      34 * sb p + 32 * ((jucPartyPort m).query ((jucPartyPort m).queryDecoder.decode w)).length +
        4 * m + 136
    growth_poly := ((((PolyBounded.const 34).mul
        (hsb_poly.comp (ComputableInPolyTime.fst _ _).polyBounded_length)).add
      ((PolyBounded.const 32).mul
        (by simpa only [encUnary_apply, List.length_replicate] using hqlen.polyBounded_length))).add
      (PolyBounded.const (4 * m))).add (PolyBounded.const 136)
    preserve := fun p req s res hres => by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      replace hy := congrArg (fun st : JucState m =>
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigPartyPort)
          p.replyBound (((jucSigHybrid m p.secParam p.corrupted).handle
            ((WordInterface.protocol (jucPartyPort m) (jucTickPort m)).decodeQuery
              req.1 req.2)).run st))) ((jucStateCodec m).decode_enc s) |>.mp hy
      change (encJucState m y.2).length ≤ (encJucState m s).length + _
      rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
      · simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
          jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hy
        obtain ⟨r, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
        have h1 := length_encJucState_onParty_le s r
          ((jucPartyPort m).queryDecoder.decode w).1 ((jucPartyPort m).queryDecoder.decode w).2
        rw [Prod.mk.eta] at h1
        have h2 := hsub p _ r hr
        dsimp only at h1 ⊢
        exact h1.trans (by omega)
      · have h1 := jucSigHybrid_preserve_tick m hsub p ((jucTickPort m).queryDecoder.decode w)
          s y hy
        exact h1.trans (by omega) }⟩

end JucHybridPPT

/-! ### Unconditional `ParentCap` for `jucSigHybrid m` -/

section JucParentCap

private def JucOutBounded {m : ℕ} (B : ℕ) (s : JucState m) : Prop :=
  ∀ j : Fin m,
    (∀ pk, s.keys j = some pk → pk.length ≤ B) ∧
    ∀ i : Fin 2, ∀ sig, ((s.side i).slots j).sigOut = some sig → sig.length ≤ B

private theorem jucSide_collect_sigOut_le {m : ℕ} {B : ℕ} {d : JucSide m} {r : Option SigOutput}
    (hd : ∀ j sig, (d.slots j).sigOut = some sig → sig.length ≤ B)
    (hr : (sigPartyPort.reply r).length ≤ B) (j : Fin m) (sig : List Bool)
    (hsig : ((d.collect r).slots j).sigOut = some sig) : sig.length ≤ B := by
  rcases r with _ | (pk | sig' | ok)
  · exact hd j sig hsig
  all_goals
    cases ha : d.active with
    | none => simp only [JucSide.collect, ha] at hsig; exact hd j sig hsig
    | some a =>
      simp only [JucSide.collect, ha] at hsig
      by_cases hja : j = a
      · subst hja; simp only [Function.update_self, SigSlots.deliver, Option.some.injEq] at hsig
        first
        | exact hd j sig hsig
        | (subst hsig
           have : (sigPartyPort.reply (some (.signature sig'))).length = sig'.length + 3 := rfl
           omega)
      · simp only [Function.update_of_ne hja] at hsig; exact hd j sig hsig

private theorem sigSlots_onInput_out_le {B : ℕ} {p : SigSlots} {vk : Option (List Bool)}
    (hvk : ∀ pk, vk = some pk → pk.length ≤ B)
    (hsig : ∀ sig, p.sigOut = some sig → sig.length ≤ B) (i : Fin 2) (x : SigInput) :
    (sigPartyPort.reply (p.onInput vk i x).1).length ≤ B + 4 ∧
      ∀ sig, (p.onInput vk i x).2.sigOut = some sig → sig.length ≤ B := by
  have hnone : (sigPartyPort.reply none).length = 0 := rfl
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, ↓reduceIte, SigSlots.onSigner]
    · exact ⟨by omega, fun s h => by split_ifs at h <;> exact hsig s h⟩
    · refine ⟨?_, hsig⟩
      cases h : vk with
      | none => simp [hnone]
      | some pk =>
        have := hvk pk h; change (sigPartyPort.reply (some (.key pk))).length ≤ B + 4
        have : (sigPartyPort.reply (some (.key pk))).length = pk.length + 2 := rfl; omega
    · exact ⟨by omega, fun s h => by split_ifs at h; exact hsig s h⟩
    · refine ⟨?_, fun s h => by
        cases h' : p.sigOut with
        | none => exact hsig s h
        | some _ => simp only [h'] at h; exact hsig s (by rwa [h'])⟩
      cases h : p.sigOut with
      | none => simp [hnone]
      | some sig =>
        have := hsig sig h; change (sigPartyPort.reply (some (.signature sig))).length ≤ B + 4
        have : (sigPartyPort.reply (some (.signature sig))).length = sig.length + 3 := rfl; omega
    · exact ⟨by omega, hsig⟩
    · exact ⟨by omega, hsig⟩
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        SigSlots.onVerifier]
    · exact ⟨by omega, hsig⟩
    · exact ⟨by omega, hsig⟩
    · exact ⟨by omega, hsig⟩
    · exact ⟨by omega, hsig⟩
    · exact ⟨by omega, fun s h => by split_ifs at h <;> exact hsig s h⟩
    · refine ⟨?_, hsig⟩
      cases h : p.verifyOut with
      | none => simp [hnone]
      | some ok =>
        have := hb ok; change (sigPartyPort.reply (some (.verified ok))).length ≤ B + 4
        have : (sigPartyPort.reply (some (.verified ok))).length = (encBool ok).length + 3 := rfl
        omega

private theorem jucOutBounded_updateSide {m : ℕ} {B : ℕ} {s : JucState m} (hs : JucOutBounded B s)
    {i : Fin 2} {d : JucSide m} (hd : ∀ j sig, (d.slots j).sigOut = some sig → sig.length ≤ B) :
    JucOutBounded B { s with side := Function.update s.side i d } := fun j' =>
  ⟨(hs j').1, fun i' sig h => by
    by_cases hi : i' = i
    · subst hi; simp only [Function.update_self] at h; exact hd j' sig h
    · simp only [Function.update_of_ne hi] at h; exact (hs j').2 i' sig h⟩

private theorem jucHybrid_step_outBounded {m : ℕ} [NeZero m] (κ b B : ℕ) (C : Finset (Fin 2))
    (hsub : ∀ w, (sigPartyPort.reply (sigPartyPort.replyDecoder.decode (List.take b w))).length ≤ B)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucNetQ m) (s : JucState m)
    (hs : JucOutBounded B s) (y : protocolSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m) Unit q × JucState m)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigPartyPort) b
      (((jucSigHybrid m κ C).handle q).run s))) :
    ((JucHybI m).reply q y.1).length ≤ B + 4 ∧ JucOutBounded B y.2 := by
  have hrB : ∀ q' r, r ∈ OracleComp.support ((WordInterface.net sigPartyPort).lowerQuery b q') →
      (sigPartyPort.reply r).length ≤ B := fun _ _ hr => by
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw; exact hsub w
  rcases q with ⟨i, req⟩ | j | ⟨i, j⟩
  · simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hy
    obtain ⟨r, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    have hcol := jucSide_collect_sigOut_le (fun j' => (hs j').2 i) (hrB _ r hr)
    obtain ⟨hout, hsig'⟩ := sigSlots_onInput_out_le (hs req.ssid).1 (hcol req.ssid) i req.input
    exact ⟨hout, jucOutBounded_updateSide hs fun j' sig h => by
      by_cases hj : j' = req.ssid
      · subst hj; simpa [JucState.onParty] using hsig' sig (by simpa [JucState.onParty] using h)
      · exact hcol j' sig (by simpa [Function.update_of_ne hj] using h)⟩
  · simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] at hy
    obtain ⟨r, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    have hcol := jucSide_collect_sigOut_le (fun j' => (hs j').2 0) (hrB _ r hr)
    split_ifs at hy'
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] at hy'
      obtain ⟨_, -, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
      obtain ⟨k, hk, hy'''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy''
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'''
      refine ⟨by change 0 ≤ B + 4; omega, ?_⟩
      cases hsk : sigKeyOf k with
      | none => exact jucOutBounded_updateSide hs hcol
      | some pk =>
        have hpk : pk.length ≤ B := by
          have := hrB _ k hk
          rcases k with _ | (pk' | _ | _) <;>
            simp only [sigKeyOf, reduceCtorEq, Option.some.injEq] at hsk
          subst hsk
          have : (sigPartyPort.reply (some (.key pk'))).length = pk'.length + 2 := rfl; omega
        intro j'; refine ⟨fun pk' h => ?_, fun i' sig h => ?_⟩
        · by_cases hj : j' = j
          · subst hj; simp only [JucState.fetchKey, Function.update_self, Option.some.injEq] at h
            subst h; exact hpk
          · simp only [JucState.fetchKey, Function.update_of_ne hj] at h; exact (hs j').1 pk' h
        · by_cases hi : i' = 0
          · subst hi; simp only [JucState.fetchKey, Function.update_self] at h
            by_cases hj : j' = j
            · subst hj; simp only [Function.update_self] at h; exact hcol j' sig h
            · simp only [Function.update_of_ne hj] at h; exact hcol j' sig h
          · simp only [JucState.fetchKey, Function.update_of_ne hi] at h; exact (hs j').2 i' sig h
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      exact ⟨by change 0 ≤ B + 4; omega, jucOutBounded_updateSide hs hcol⟩
  · simp only [jucSigHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] at hy
    obtain ⟨r, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    have hcol := jucSide_collect_sigOut_le (fun j' => (hs j').2 i) (hrB _ r hr)
    cases hnx : ((s.side i).collect r).next i j <;> rw [hnx] at hy'
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      exact ⟨by change 0 ≤ B + 4; omega, jucOutBounded_updateSide hs hcol⟩
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] at hy'
      obtain ⟨_, -, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy''
      exact ⟨by change 0 ≤ B + 4; omega, jucOutBounded_updateSide hs hcol⟩

/-- Library infrastructure (no cited result): invariant-induction principle proving `RepliesFitOn`
from a single-step reply-length and state-invariant preservation bound. -/
theorem repliesFitOn_of_inv {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (iE : WordInterface E) (b L : ℕ)
    (Inv : M.State → Prop)
    (step : ∀ q s (x : E q × M.State), Inv s →
      x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) →
      (iE.reply q x.1).length ≤ L ∧ Inv x.2)
    {State : Type} (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp E α) (s0 : M.State) (h0 : Inv s0) (s : State) :
    RepliesFitOn M iI iE b L oracle prog s0 s := by
  induction prog generalizing s0 s with
  | pure a => exact .pure a s0 s
  | liftBind op cont ih =>
    cases op with
    | inl _ => exact .coin fun a => ih a s0 h0 s
    | inr q =>
      exact .query
        (fun x hx => (step q s0 x.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).1)
        (fun x hx => ih x.1.1 x.1.2
          (step q s0 x.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).2 x.2)

private theorem routedHybridWrap_party_step {m : ℕ} [NeZero m] {κ b B : ℕ}
    {C : Finset (Fin 2)}
    (hsub : ∀ w, (sigPartyPort.reply (sigPartyPort.replyDecoder.decode (List.take b w))).length ≤ B)
    (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) (s : JucState m)
    (hs : JucOutBounded B s) (y : Option SigOutput × JucState m)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.protocol sigPartyPort sigRealNetPort) b
      (liftParty (((jucSigHybrid m κ C).handle (.inl (i, req))).run s)))) :
    ((jucPartyPort m).reply y.1).length ≤ B + 4 ∧ JucOutBounded B y.2 := by
  rw [support_lowerWith_liftParty sigPartyPort sigRealNetPort] at hy
  exact jucHybrid_step_outBounded (m := m) κ b B C hsub (.inl (i, req)) s hs y hy

private theorem routedHybridWrap_step_outBounded {m : ℕ} [NeZero m] (κ b B : ℕ)
    (C : Finset (Fin 2))
    (hsub : ∀ w, (sigPartyPort.reply (sigPartyPort.replyDecoder.decode (List.take b w))).length ≤ B)
    (hnet : ∀ w,
      (sigRealNetPort.reply (sigRealNetPort.replyDecoder.decode (List.take b w))).length ≤ B)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m) (s : JucState m)
    (hs : JucOutBounded B s)
    (x : execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m)
      JucPlainRoutedR q × JucState m)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.exec sigPartyPort sigRealNetPort) b
      (((routeCorrupt C (hybridWrap (jucSigHybrid m κ C))).handle q).run s))) :
    ((WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).reply q x.1).length ≤ B + 8 ∧
      JucOutBounded B x.2 := by
  have hbase := jucHybrid_step_outBounded (m := m) κ b B C hsub
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | t | nq
  · dsimp only [routeCorrupt] at hx; split_ifs at hx
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨by change (encOption sigIOPort.reply none).length ≤ B + 8; simp, hs⟩
    · have ⟨h1, h2⟩ := routedHybridWrap_party_step hsub i req s hs x hx
      exact ⟨by change ((jucPartyPort m).reply x.1).length ≤ B + 8; omega, h2⟩
  · dsimp only [routeCorrupt, routeNet] at hx; split_ifs at hx
    · dsimp only [hybridWrap, StateT.run, Functor.map, StateT.map] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure] at hx
      obtain ⟨y, hy, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      have ⟨h1, h2⟩ := routedHybridWrap_party_step hsub i req s hs y hy
      change (false :: (jucPartyPort m).reply y.1).length ≤ B + 8 ∧ _
      simp only [List.length_cons]; exact ⟨by omega, h2⟩
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨by change (false :: encOption sigIOPort.reply none).length ≤ B + 8; simp, hs⟩
  · dsimp only [routeCorrupt, routeNet, hybridWrap, StateT.run, Functor.map, StateT.map] at hx
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, liftParty_bind, liftParty_pure] at hx
    obtain ⟨y, hy, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨z, hz, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    change z ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.protocol sigPartyPort sigRealNetPort) b
      (liftParty (((jucSigHybrid m κ C).handle (.inr t)).run s))) at hz
    rw [support_lowerWith_liftParty sigPartyPort sigRealNetPort] at hz
    exact ⟨by change 2 ≤ B + 8; omega, (hbase (.inr t) s hs z hz).2⟩
  · dsimp only [routeCorrupt, routeNet, hybridWrap, StateT.run, Functor.map, StateT.map,
      liftM, monadLift, MonadLift.monadLift, StateT.lift] at hx
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at hx
    obtain ⟨_, hy, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨_, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    change _ ∈ OracleComp.support (ProbOracleComp.simulate _ (Sum.inr <$> queryAdv nq)) at hr
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery] at hr
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨_, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have h1 := hnet w
    dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net]
    change (true :: true :: sigRealNetPort.reply
      (sigRealNetPort.replyDecoder.decode (List.take b w))).length ≤ B + 8 ∧ _
    simp only [List.length_cons]; exact ⟨by omega, hs⟩

/-- Library infrastructure (no cited result): `jucSigHybrid m` satisfies `Computational.ParentCap`
unconditionally for every adversary `A`, corruption set `C`, and environment `Z`. -/
theorem jucSigHybrid_parentCap (m : ℕ) [NeZero m] {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R) :
    Computational.ParentCap (jucSigHybrid m) (jucPartyPort m) (jucTickPort m)
      sigPartyPort sigTickPort A C Z := by
  obtain ⟨bound, hpoly, hle⟩ := WordInterface.exists_polyBounded_reply_take (n := 2)
    (WordInterface.exec sigPartyPort sigRealNetPort)
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  let param : EnvParam → PPTParam 2 := fun e => ⟨e.secParam, e.replyBound, C⟩
  let B : EnvParam → ℕ := fun e => c * ((encPPTParam 2 (param e)).length + 1) ^ d
  have hconst : ComputableInPolyTime (fun _ : EnvParam => C)
      encEnvParam (encFinite (Finset (Fin 2))) := .const C
  have hparam : ComputableInPolyTime param encEnvParam (encPPTParam 2) := by fun_prop
  have hB : ComputableInPolyTime B encEnvParam encUnary :=
    (show ComputableInPolyTime (fun k : ℕ => c * (k + 1) ^ d) encUnary encUnary by fun_prop).comp
      ((ComputableInPolyTime.encoding_length (encPPTParam 2)).comp hparam)
  refine ⟨fun e => B e + 8, by fun_prop, fun e _ oracle sO s0 hs0 => ?_⟩
  have hs0' : s0 = ({} : JucState m) := by
    have hmem : s0 ∈ (pure ({} : JucState m) : ProbComp (JucState m)).eval.support := hs0
    rw [ProbComp.eval_pure, PMF.support_pure] at hmem
    exact Set.mem_singleton_iff.mp hmem
  subst hs0'
  refine repliesFitOn_of_inv (routeCorrupt C (hybridWrap (jucSigHybrid m e.secParam C)))
    _ _ e.replyBound (B e + 8) (JucOutBounded (B e))
    (fun q s x hs hx => routedHybridWrap_step_outBounded e.secParam e.replyBound (B e) C
      (fun w => (hle (param e) (.inl (0, .keyGen)) w).trans (hcd (param e)))
      (fun w => (hle (param e) (.inr (.inr .tickKeyGen)) w).trans (hcd (param e)))
      q s hs x hx)
    oracle _ ({} : JucState m)
    (fun _ => ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩) sO

end JucParentCap

/-! ### Admissible plain-model adversaries and composed simulator certificate -/

/-- Library definition (no cited definition): plain-model counterpart of
`JucSigAdversaryAdmissible`. An adversary `A` against `jucSigPlainProtocol m S` is admissible when
some strict-PPT certificate of `A` has a growth bound independent of `replyBound` (`steady`) and
the per-activation `requestCost` of `A` is polynomially bounded in `κ + |control.query q| + 1`
(`sends`). -/
structure JucSigPlainAdversaryAdmissible (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R) :
    Prop where
  /-- Some strict-PPT certificate of `A` has a growth bound independent of `replyBound`. -/
  steady : ∃ a : PPTCertificate A (WordInterface.net (jucSigPlainNetPort m))
      (WordInterface.net control), ∀ (p : PPTParam 2) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w
  /-- Per-activation `requestCost` from every state is bounded by a polynomial in `κ` and the
  encoded control request length. -/
  sends : ∃ c k : ℕ, ∀ (κ : ℕ) (C : Finset (Fin 2)) (q : Q) (s : (A κ C).State),
      OracleComp.IsCostBounded (WordInterface.net (jucSigPlainNetPort m)).requestCost
        (((A κ C).handle q).run s) (c * (κ + (control.query q).length + 1) ^ k)

/-- Library infrastructure (no cited result): the dummy adversary is admissible for
`jucSigPlainProtocol m S`. -/
theorem jucSigPlainAdversaryAdmissible_dummy (m : ℕ) [NeZero m] :
    JucSigPlainAdversaryAdmissible m (jucSigPlainNetPort m)
      (dummyAdversary 2 (JucPlainRoutedQ m) JucPlainRoutedR) where
  steady := by
    obtain ⟨a⟩ := Adversary.isPPT_dummyAdversary 2 (jucSigPlainNetPort m)
    exact a.exists_steady_of_subsingleton fun _ _ => (inferInstance : Subsingleton PUnit)
  sends := ⟨1, 1, fun κ C q s => by
    have h : OracleComp.IsCostBounded (WordInterface.net (jucSigPlainNetPort m)).requestCost
        (((dummyAdversary 2 (JucPlainRoutedQ m) JucPlainRoutedR κ C).handle q).run s)
        (((jucSigPlainNetPort m).query q).length + 1 + 0) :=
      OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr q))
        fun a => OracleComp.IsCostBounded.pure (a, s) 0
    refine h.mono ?_; rw [Nat.pow_one]; omega⟩


end Cslib.Crypto.Protocols.UC
