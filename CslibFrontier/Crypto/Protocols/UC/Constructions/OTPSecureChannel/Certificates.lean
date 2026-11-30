/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Strict-PPT simulator and exact computational emulation for the one-time-pad channel

Upgrades `pad_close` (`CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security`)
to uniform strict-PPT `Computational.EmulatesOn`, with zero distinguishing advantage, no hardness
assumption, and unrestricted adversary and tester profiles. Scope (#6043, #8377): two parties
(`Fin 2`), static corruption, pull-based backdoors, fixed per-`κ` word domains, and uniform
strict-PPT per-activation certificates (original statements; not ITM UC [Canetti2020]).

In `CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel`, `padSimWith` omits
activation-entry sanitization, so universal `Machine.IsReplyBounded` fails on off-invariant states
(`not_isReplyBounded_padSimWith`). We certify `padSimWith` (`padSimCertificate`) and define
`padSimCleanWith`, which applies `PadSimState.clean` at each activation, matches `padSimWith` on
every run (`eval_exec_padSimCleanWith_eq`), and satisfies `Machine.IsReplyBounded`
(`padSimCleanWith_isReplyBounded`) and global polynomial state capacity
(`padSimCleanWith_boundedState`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Efficiency data and sanitized simulator -/

/-- Polynomial-time data of `PadScheme` paired with a ciphertext sampler `gen` (#6043, #8377; two
parties, static corruption, pull-based backdoors, uniform strict-PPT; not ITM UC [Canetti2020]).
`msgDom_poly` serves parent-protocol layers and `gen_dom` serves sampler-replacement layers. -/
structure PadScheme.Efficient (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) : Prop where
  /-- Key-domain membership is polytime in unary `κ` and the word. -/
  keyDom_poly : ComputableInPolyTime (fun x : ℕ × List Bool => P.keyDom x.1 x.2)
    (encPair encUnary encBits) encBool
  /-- Message-domain membership is polytime (downstream parent-protocol layers). -/
  msgDom_poly : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
    (encPair encUnary encBits) encBool
  /-- Ciphertext-domain membership is polytime in unary `κ` and the word. -/
  ctDom_poly : ComputableInPolyTime (fun x : ℕ × List Bool => P.ctDom x.1 x.2)
    (encPair encUnary encBits) encBool
  /-- Masking is polytime in unary `κ`, key, and message. -/
  mask_poly : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => P.mask x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encBits encBits)) encBits
  /-- Unmasking is polytime in unary `κ`, key, and ciphertext. -/
  unmask_poly : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
    P.unmask x.1 x.2.1 x.2.2) (encPair encUnary (encPair encBits encBits)) encBits
  /-- Every valid key, message, or ciphertext at `κ` has length at most `ℓ.eval κ`. -/
  dom_length : ∃ ℓ : Polynomial ℕ,
    ∀ κ w, P.keyDom κ w ∨ P.msgDom κ w ∨ P.ctDom κ w → w.length ≤ ℓ.eval κ
  /-- The ciphertext sampler `gen` is uniform strict PPT in unary `κ`. -/
  gen_ppt : IsPPTOn encUnary encBits gen
  /-- Every word in `(gen κ).eval.support` lies in `P.ctDom κ` (replacement layers). -/
  gen_dom : ∀ κ c, c ∈ (gen κ).eval.support → P.ctDom κ c

/-- Normal form of `PadSimState` at `(κ, C)`: resets both security parameters to `κ`, resets
`ke.external` to `decide (C ≠ ∅)`, clears the slot unless its word lies in `P.ctDom κ`, and resets
`ke.key` to `some []` when `C = ∅` or filters it by `P.keyDom κ` otherwise (two parties, static
corruption, pull-based backdoors; #6043, #8377; not ITM UC [Canetti2020]). -/
@[expose] def PadSimState.clean (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (s : PadSimState) :
    PadSimState where
  auth := { secParam := κ, slot := if s.auth.slot.msg.all (P.ctDom κ) then s.auth.slot else {} }
  ke := { s.ke with secParam := κ, external := decide (C ≠ ∅)
                    key := if C = ∅ then some [] else s.ke.key.filter (P.keyDom κ) }

/-- Sanitized variant of `padSimWith` normalizing `PadSimState` with `PadSimState.clean` at each
activation (two parties, static corruption, pull-based backdoors; #6043, #8377; not ITM UC
[Canetti2020]). Matches `padSimWith` on every run (`eval_exec_padSimCleanWith_eq`). -/
@[expose] def padSimCleanWith (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) :
    Adversary 2 PadRealQ PadRealR (RoutedNetQ 2 SmtInput SmtBackdoor)
      (RoutedNetR (List Bool) SmtStatus) := fun κ C =>
  { State := PadSimState, init := pure (PadSimState.initial κ C)
    handle q s := ((padSimWith P gen κ C).handle q).run (s.clean P κ C) }

/-- Sanitized simulator for `padProtocol` drawing ciphertexts from `P.ctGen` (#6043, #8377; two
parties, static corruption, pull-based backdoors; not ITM UC [Canetti2020]). -/
abbrev padSimClean (P : PadScheme) : Adversary 2 PadRealQ PadRealR
    (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus) :=
  padSimCleanWith P P.ctGen

/-! ### Private state encoding, combinators, and step proofs -/

section Helpers
open ComputableInPolyTime (fst snd const id' sumInl sumInr sumElim sumGetLeft? sumGetRight?
  optionSome optionGetD optionIsSome of_finite)
private enc_structure encAuthSlot : AuthSlot where msg : (encOption encBits), released : encBool
private enc_structure encAuthState : AuthState where secParam : encUnary, slot : encAuthSlot
private enc_structure encKeState : KeState where
  secParam : encUnary, external : encBool, key : (encOption encBits),
  req0 : encBool, req1 : encBool, out0 : encBool, out1 : encBool
private enc_structure encPadSimState : PadSimState where auth : encAuthState, ke : encKeState
private def decAuthSlot : Decoder encAuthSlot := ((Decoder.option Decoder.bits).pair
  Decoder.bool).map (fun p => ⟨p.1, p.2⟩) (fun t => (t.msg, t.released)) (fun _ => rfl) fun _ => rfl
private def decAuthState : Decoder encAuthState := (Decoder.unary.pair decAuthSlot).map
  (fun p => ⟨p.1, p.2⟩) (fun a => (a.secParam, a.slot)) (fun _ => rfl) fun _ => rfl
private def decKeState : Decoder encKeState := (Decoder.unary.pair (Decoder.bool.pair
  ((Decoder.option Decoder.bits).pair (Decoder.bool.pair (Decoder.bool.pair (Decoder.bool.pair
    Decoder.bool)))))).map (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
      p.2.2.2.2.2.2⟩) (fun k => (k.secParam, k.external, k.key, k.req0, k.req1, k.out0, k.out1))
  (fun _ => rfl) fun _ => rfl
private def decPadSimState : Decoder encPadSimState := (decAuthState.pair decKeState).map
  (fun p => ⟨p.1, p.2⟩) (fun s => (s.auth, s.ke)) (fun _ => rfl) fun _ => rfl
private def padSimWordCodec : WordCodec PadSimState :=
  ⟨encPadSimState, decPadSimState.decode, decPadSimState.decode_enc⟩
private abbrev PTime {α β : Type} (f : α → β) (ea : α ↪ List Bool) (eb : β ↪ List Bool) :=
  ComputableInPolyTime f ea eb
private abbrev OPPT {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → WordOracleComp Unit β) := IsOraclePPTOn ea eb f
private abbrev F2 := Finset (Fin 2)
private abbrev KeQ := RoutedNetQ 2 Unit KeBackdoor
private abbrev KeR := RoutedNetR (List Bool) (Bool × Bool)
private abbrev SubQ := PadNetQ ⊕ KeQ
private abbrev SimCtx := PPTParam 2 × SubQ × PadSimState
private abbrev MatIn := (PPTParam 2 × Bool × Option (List Bool) × List Bool) × PadSimState
private noncomputable abbrev encF2 : F2 ↪ List Bool := encFinite F2
private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2
private abbrev encOB : Option (List Bool) ↪ List Bool := encOption encBits
private abbrev padRealPort := Computational.outerNetPort smtParty padRaw keParty keBack
private abbrev padSubPort := WordPort.sum padRaw keNet
private abbrev smtIf := WordInterface.net smtNet
private noncomputable abbrev encSimCtx : SimCtx ↪ List Bool :=
  encPair encP (encPair padSubPort.query encPadSimState)
private def optWordLen : Option (List Bool) → ℕ | none => 0 | some w => w.length + 1
private theorem length_encOption_bits (o : Option (List Bool)) :
    (encOption encBits o).length = optWordLen o := by cases o <;> rfl
private theorem length_encPadSimState (s : PadSimState) :
    (encPadSimState s).length = 4 * s.auth.secParam + 4 * optWordLen s.auth.slot.msg +
      2 * s.ke.secParam + 2 * optWordLen s.ke.key + 22 := by
  rcases s with ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _, _, _, _, _, _⟩⟩
  simp only [encPadSimState_apply, encPadSimStateFields, encAuthState_apply, encAuthStateFields,
    encAuthSlot_apply, encAuthSlotFields, encKeState_apply, encKeStateFields, length_encPair,
    encUnary_apply, List.length_replicate, encBool_apply, List.length_cons, List.length_nil,
    length_encOption_bits]; omega
private theorem routedPure_inl {n : ℕ} {In Out BackQ BackR S : Type} (C : Finset (Fin n))
    (onIn : Fin n → In → S → Option Out × S) (onBack : BackQ → S → BackR × S)
    (i : Fin n) (x : In) (s : S) : routedPure C onIn onBack (.inl (i, x)) s =
      if i ∈ C then (.inl (onIn i x s).1, (onIn i x s).2) else (.inl none, s) := by
  by_cases hi : i ∈ C <;> simp only [routedPure, routeNet, hi, ↓reduceIte] <;> rfl
private theorem routedPure_inr {n : ℕ} {In Out BackQ BackR S : Type} (C : Finset (Fin n))
    (onIn : Fin n → In → S → Option Out × S) (onBack : BackQ → S → BackR × S) (b : BackQ) (s : S) :
    routedPure C onIn onBack (.inr b) s = (.inr (onBack b s).1, (onBack b s).2) := rfl
private theorem step_eq_pure (P : PadScheme) (C : F2) (s : PadSimState) (a : SubQ) :
    s.step P C a = pure (s.stepP P C a) := by
  rcases a with (⟨i, _⟩ | _) | (⟨i, _⟩ | _) <;> try rfl
  · by_cases hi : i ∈ C <;> simp only [PadSimState.step, PadSimState.stepP,
      IdealFunctionality.routedStep, routedPure_inl, routeNet, fauth, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C <;> simp only [PadSimState.step, PadSimState.stepP,
      IdealFunctionality.routedStep, routedPure_inl, routeNet, fke, hi, ↓reduceIte] <;> rfl
section Comb
variable {α β γ δ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
  {ec : γ ↪ List Bool} {ed : δ ↪ List Bool}
private theorem poly_and {f g : α → Bool} (hf : PTime f ea encBool) (hg : PTime g ea encBool) :
    PTime (fun x => f x && g x) ea encBool := (of_finite (encIn := encPair encBool encBool)
  (encOut := encBool) fun p : Bool × Bool => p.1 && p.2).comp (hf.prod hg)
private theorem poly_isNone {f : α → Option β} (hf : PTime f ea (encOption eb)) :
    PTime (fun x => (f x).isNone) ea encBool := ((of_finite (encIn := encBool) (encOut := encBool)
  Bool.not).comp (optionIsSome hf)).of_enc_eq fun x => by
    cases h : f x <;> simp only [Function.comp_apply, h, Option.isNone_none, Option.isNone_some,
      Option.isSome_none, Option.isSome_some, Bool.not_false, Bool.not_true]
private theorem poly_fin [Finite β] (p : β → Bool) {f : α → β} (hf : PTime f ea eb) :
    PTime (fun x => p (f x)) ea encBool := (of_finite (encIn := eb) (encOut := encBool) p).comp hf
private theorem poly_iteP {c : α → Prop} [∀ x, Decidable (c x)] {f g : α → β}
    (hc : PTime (fun x => decide (c x)) ea encBool) (hf : PTime f ea eb) (hg : PTime g ea eb) :
    PTime (fun x => if c x then f x else g x) ea eb := (hc.ite' hf hg).of_enc_eq fun x => by
  by_cases h : c x <;> simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
private theorem poly_optElim {o : α → Option β} {g : α → γ} {k : α × β → γ}
    (ho : PTime o ea (encOption eb)) (hg : PTime g ea ec) (hk : PTime k (encPair ea eb) ec) :
    PTime (fun x => (o x).elim (g x) (fun b => k (x, b))) ea ec :=
  ho.optionElimWithInput (body := fun x b => k (x, b)) hg hk
private theorem poly_sumElimSnd {f : γ × α → δ} {g : γ × β → δ} (hf : PTime f (encPair ec ea) ed)
    (hg : PTime g (encPair ec eb) ed) : PTime (fun p : γ × (α ⊕ β) => p.2.elim (fun a => f (p.1, a))
      (fun b => g (p.1, b))) (encPair ec (encSum ea eb)) ed :=
  ComputableInPolyTime.sumElimSnd (left := fun c a => f (c, a)) (right := fun c b => g (c, b)) hf hg
private theorem oppt_bind {f : α → WordOracleComp Unit β} {g : α × β → WordOracleComp Unit γ}
    (hf : OPPT ea eb f) (hg : OPPT (encPair ea eb) ec g) : OPPT ea ec (fun x => f x >>= fun b =>
      g (x, b)) := hf.bind_with (second := fun x b => g (x, b)) hg
private theorem oppt_pure {f : α → β} (hf : PTime f ea eb) :
    OPPT ea eb (fun x => (pure (f x) : WordOracleComp Unit β)) := hf.isPPTOn.isOraclePPTOn
private theorem poly_secParam : PTime (·.secParam) encP encUnary := by unfold encP; fun_prop
private theorem poly_corrupted : PTime (·.corrupted) encP encF2 := by unfold encP encF2; fun_prop
private theorem poly_statusProd : PTime SmtStatus.equivProd smtBack.reply
    (encPair encBool (encPair encBool encBool)) := ComputableInPolyTime.of_eq fun _ => rfl
end Comb
private theorem poly_clean (P : PadScheme) {gen : ℕ → ProbComp (List Bool)} (h : P.Efficient gen) :
    PTime (fun x : PPTParam 2 × PadSimState => x.2.clean P x.1.secParam x.1.corrupted)
      (encPair encP encPadSimState) encPadSimState := by
  let E := encPair encP encPadSimState; have hκ := poly_secParam.comp (fst encP encPadSimState)
  have hC := poly_corrupted.comp (fst encP encPadSimState)
  have hmsg := encAuthSlot_msg_polyTime (encAuthState_slot_polyTime
    (encPadSimState_auth_polyTime (snd encP encPadSimState)))
  have hkey := encKeState_key_polyTime (encPadSimState_ke_polyTime (snd encP encPadSimState))
  have hall : PTime (fun x : PPTParam 2 × PadSimState =>
      x.2.auth.slot.msg.all (P.ctDom x.1.secParam)) E encBool :=
    (poly_optElim hmsg (const (encOut := encBool) true) (h.ctDom_poly.comp
      ((hκ.comp (fst E encBits)).prod (snd E encBits)))).of_enc_eq fun x => by
        cases x.2.auth.slot.msg <;> rfl
  have hfilt : PTime (fun x : PPTParam 2 × PadSimState =>
      x.2.ke.key.filter (P.keyDom x.1.secParam)) E encOB :=
    (poly_optElim hkey (const (encOut := encOB) none) ((h.keyDom_poly.comp
      ((hκ.comp (fst E encBits)).prod (snd E encBits))).ite' ((optionSome encBits).comp
        (snd E encBits)) (const (encOut := encOB) none))).of_enc_eq fun x => by
      cases x.2.ke.key with | none => rfl | some k =>
        cases hk : P.keyDom x.1.secParam k <;> simp only [Option.elim_some, Option.filter_some, hk,
          ↓reduceIte, Bool.false_eq_true, Function.comp_apply]
  exact encPadSimState_mk_polyTime (encAuthState_mk_polyTime hκ (hall.ite' (by unfold E; fun_prop)
      (const (encOut := encAuthSlot) {}))) (encKeState_mk_polyTime hκ
    (poly_fin (fun C : F2 => decide (C ≠ ∅)) hC) (poly_iteP (poly_fin (fun C : F2 =>
      decide (C = ∅)) hC) (const (encOut := encOB) (some [])) hfilt)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
private theorem poly_submit {dom : ℕ → List Bool → Bool}
    (hdom : PTime (fun x : ℕ × List Bool => dom x.1 x.2) (encPair encUnary encBits) encBool) :
    PTime (fun x : (ℕ × List Bool) × AuthSlot => x.2.submit (dom x.1.1) x.1.2)
      (encPair (encPair encUnary encBits) encAuthSlot) encAuthSlot :=
  (poly_and (poly_isNone (by fun_prop : PTime (fun x : (ℕ × List Bool) × AuthSlot => x.2.msg) _
    encOB)) (hdom.comp (fst _ _))).ite' (by fun_prop) (snd _ _)
private theorem poly_authRouted (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) :
    PTime (fun x : (F2 × AuthState) × PadNetQ => authRouted P.ctDom x.1.1 x.2 x.1.2)
      (encPair (encPair encF2 encAuthState) padRaw.query) (encPair padRaw.reply encAuthState) := by
  let G := encPair encF2 encAuthState; let pIn := WordPort.party (n := 2) authIn
  have hIn : PTime (fun p : (F2 × AuthState) × (Fin 2 × AuthInput) => if p.2.1 ∈ p.1.1 then
      ((Sum.inl (AuthState.input P.ctDom p.2.1 p.2.2 p.1.2).1 : PadNetR),
        (AuthState.input P.ctDom p.2.1 p.2.2 p.1.2).2) else (Sum.inl none, p.1.2))
      (encPair G pIn.query) (encPair padRaw.reply encAuthState) := by
    let E := encPair G pIn.query; have hC := (fst encF2 encAuthState).comp (fst G pIn.query)
    have hst := (snd encF2 encAuthState).comp (fst G pIn.query)
    have hst' := hst.comp (fst E encBits)
    have hi := (fst (encFinEnum (Fin 2)) authIn.query).comp (snd G pIn.query)
    have hopt := (ComputableInPolyTime.of_eq (fun _ => rfl) :
      PTime AuthInput.equivOption authIn.query encOB).comp ((snd _ _).comp (snd G pIn.query))
    have hrecv : PTime _ E (encPair padRaw.reply encAuthState) :=
      ((sumInl pIn.reply authBack.reply).comp (poly_iteP (poly_fin (fun i : Fin 2 => decide (i = 1))
        hi) ((encAuthSlot_released_polyTime (encAuthState_slot_polyTime hst)).ite'
          (encAuthSlot_msg_polyTime (encAuthState_slot_polyTime hst))
          (const (encOut := encOB) none)) (const (encOut := encOB) none))).prod hst
    have hsend := (const (encOut := padRaw.reply) (Sum.inl none)).prod
      (poly_iteP (poly_fin (fun i : Fin 2 => decide (i = 0)) (hi.comp (fst E encBits)))
        (encAuthState_mk_polyTime (encAuthState_secParam_polyTime hst')
          ((poly_submit h.ctDom_poly).comp (((encAuthState_secParam_polyTime hst').prod
            (snd E encBits)).prod (encAuthState_slot_polyTime hst')))) hst')
    exact poly_iteP (poly_fin (fun q : F2 × Fin 2 => decide (q.2 ∈ q.1)) (hC.prod hi))
      ((poly_optElim hopt hrecv hsend).of_enc_eq fun p => by rcases p with ⟨⟨_, _⟩, ⟨_, _ | _⟩⟩ <;>
        rfl) ((const (encOut := _) (Sum.inl none)).prod hst)
  have hBack : PTime (fun p : (F2 × AuthState) × AuthBackdoor => ((Sum.inr (AuthState.backdoor p.2
      p.1.2).1 : PadNetR), (AuthState.backdoor p.2 p.1.2).2)) (encPair G authBack.query) (encPair
        padRaw.reply encAuthState) := by
    have hst := (snd encF2 encAuthState).comp (fst G authBack.query)
    have hsl := encAuthState_slot_polyTime hst; have hm := encAuthSlot_msg_polyTime hsl
    exact (((ComputableInPolyTime.of_eq (fun _ => rfl) : PTime AuthBackdoor.equivBool
      authBack.query encBool).comp (snd G authBack.query)).ite' ((const (encOut := padRaw.reply)
        (Sum.inr none)).prod (encAuthState_mk_polyTime (encAuthState_secParam_polyTime hst)
          ((optionIsSome hm).ite' (encAuthSlot_mk_polyTime hm (const (encOut := encBool) true))
            hsl))) (((sumInr pIn.reply authBack.reply).comp hm).prod hst)).of_enc_eq fun p => by
      rcases p with ⟨⟨_, _⟩, _ | _⟩ <;> rfl
  exact (poly_sumElimSnd hIn hBack).of_enc_eq fun x => by
    rcases x with ⟨⟨_, _⟩, ⟨_, _⟩ | _⟩ <;>
      [simp only [Sum.elim_inl, authRouted, routedPure_inl]; rfl]
private theorem poly_keRouted (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) :
    PTime (fun x : (F2 × KeState) × KeQ => keRouted P.keyDom x.1.1 x.2 x.1.2)
      (encPair (encPair encF2 encKeState) keNet.query) (encPair keNet.reply encKeState) := by
  let G := encPair encF2 encKeState
  have hIn : PTime (fun p : (F2 × KeState) × (Fin 2 × Unit) => if p.2.1 ∈ p.1.1 then
      ((Sum.inl (KeState.input p.2.1 p.1.2).1 : KeR), (KeState.input p.2.1 p.1.2).2)
      else (Sum.inl none, p.1.2)) (encPair G keParty.query) (encPair keNet.reply encKeState) := by
    let E := encPair G keParty.query; have hC := (fst encF2 encKeState).comp (fst G keParty.query)
    have hst := (snd encF2 encKeState).comp (fst G keParty.query)
    have hi := (fst (encFinEnum (Fin 2)) encUnit).comp (snd G keParty.query)
    have h0 : PTime (fun p : (F2 × KeState) × (Fin 2 × Unit) => ((Sum.inl (if p.1.2.out0 then
        p.1.2.key else none) : KeR), ({ p.1.2 with req0 := true } : KeState))) E (encPair
          keNet.reply encKeState) := by
      unfold E G keNet WordPort.sum keParty WordPort.party keIn; fun_prop
    have h1 : PTime (fun p : (F2 × KeState) × (Fin 2 × Unit) => ((Sum.inl (if p.1.2.out1 then
        p.1.2.key else none) : KeR), ({ p.1.2 with req1 := true } : KeState))) E (encPair
          keNet.reply encKeState) := by
      unfold E G keNet WordPort.sum keParty WordPort.party keIn; fun_prop
    exact poly_iteP (poly_fin (fun q : F2 × Fin 2 => decide (q.2 ∈ q.1)) (hC.prod hi))
      (((poly_fin (fun i : Fin 2 => decide (i = 0)) hi).ite' h0 h1).of_enc_eq fun p => by
        rcases p with ⟨⟨_, _⟩, ⟨i, _⟩⟩; fin_cases i <;> rfl)
      ((const (encOut := _) (Sum.inl none)).prod hst)
  have hBack : PTime (fun p : (F2 × KeState) × KeBackdoor =>
      ((Sum.inr (KeState.backdoor P.keyDom p.2 p.1.2).1 : KeR),
        (KeState.backdoor P.keyDom p.2 p.1.2).2))
      (encPair G keBack.query) (encPair keNet.reply encKeState) := by
    let E := encPair G keBack.query; have hst := (snd encF2 encKeState).comp (fst G keBack.query)
    have hst' := hst.comp (fst E encBits)
    have hopt := (ComputableInPolyTime.of_eq (fun _ => rfl) : PTime KeBackdoor.equivOptionSum
      keBack.query (encOption (encSum encBool encBits))).comp (snd G keBack.query)
    have hdel : PTime (fun q : ((F2 × KeState) × KeBackdoor) × Bool => if q.1.1.2.key.isSome then
        if q.2 then { q.1.1.2 with out1 := true } else { q.1.1.2 with out0 := true }
        else q.1.1.2) (encPair E encBool) encKeState := by unfold E G; fun_prop
    have hset := (poly_and (poly_and (encKeState_external_polyTime hst') (poly_isNone
        (encKeState_key_polyTime hst'))) (h.keyDom_poly.comp ((encKeState_secParam_polyTime
        hst').prod (snd E encBits)))).ite' ((by unfold E G; fun_prop) : PTime (fun q :
        ((F2 × KeState) × KeBackdoor) × List Bool => ({ q.1.1.2 with key := some q.2 } : KeState))
      (encPair E encBits) encKeState) hst'
    have hnext : PTime (fun p : (F2 × KeState) × KeBackdoor => (KeState.backdoor P.keyDom p.2
        p.1.2).2) E encKeState := (poly_optElim hopt hst (poly_sumElimSnd hdel hset)).of_enc_eq
      fun p => by rcases p with ⟨⟨_, _⟩, _ | i | _⟩ <;> [rfl; (fin_cases i <;> rfl); rfl]
    exact ((sumInr keParty.reply keBack.reply).comp
      ((encKeState_req0_polyTime hnext).prod (encKeState_req1_polyTime hnext))).prod hnext
  exact (poly_sumElimSnd hIn hBack).of_enc_eq fun x => by
    rcases x with ⟨⟨_, _⟩, ⟨_, _⟩ | _⟩ <;> [simp only [Sum.elim_inl, keRouted, routedPure_inl]; rfl]
private theorem poly_stepP (P : PadScheme) {gen : ℕ → ProbComp (List Bool)} (h : P.Efficient gen) :
    PTime (fun x : (F2 × PadSimState) × SubQ => x.1.2.stepP P x.1.1 x.2)
      (encPair (encPair encF2 encPadSimState) padSubPort.query)
      (encPair padSubPort.reply encPadSimState) := by
  let G := encPair encF2 encPadSimState
  have hstL := (snd encF2 encPadSimState).comp (fst G padRaw.query)
  have hrL := (poly_authRouted P h).comp ((((fst encF2 encPadSimState).comp (fst G _)).prod
    (encPadSimState_auth_polyTime hstL)).prod (snd G padRaw.query))
  have hstR := (snd encF2 encPadSimState).comp (fst G keNet.query)
  have hrR := (poly_keRouted P h).comp ((((fst encF2 encPadSimState).comp (fst G _)).prod
    (encPadSimState_ke_polyTime hstR)).prod (snd G keNet.query))
  exact (poly_sumElimSnd (((sumInl padRaw.reply keNet.reply).comp hrL.fst').prod
    (encPadSimState_mk_polyTime hrL.snd' (encPadSimState_ke_polyTime hstL))) (((sumInr padRaw.reply
    keNet.reply).comp hrR.fst').prod (encPadSimState_mk_polyTime (encPadSimState_auth_polyTime hstR)
      hrR.snd'))).of_enc_eq fun x => by rcases x with ⟨⟨_, _⟩, _ | _⟩ <;> rfl
private theorem poly_materialise (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : PTime (fun x : MatIn => x.2.materialise P x.1.1.secParam
      x.1.1.corrupted x.1.2.1 x.1.2.2.1 x.1.2.2.2) (encPair (encPair encP (encPair encBool
        (encPair encOB encBits))) encPadSimState) encPadSimState := by
  let A := encPair encP (encPair encBool (encPair encOB encBits)); let E := encPair A encPadSimState
  have hput : PTime (fun p : (ℕ × List Bool) × PadSimState => p.2.putCt P p.1.1 p.1.2)
      (encPair (encPair encUnary encBits) encPadSimState) encPadSimState :=
    encPadSimState_mk_polyTime (encAuthState_mk_polyTime (by fun_prop) ((poly_submit
      h.ctDom_poly).comp ((fst _ _).prod (encAuthState_slot_polyTime (encPadSimState_auth_polyTime
        (snd _ _)))))) (encPadSimState_ke_polyTime (snd _ _))
  have hp := (fst encP _).comp (fst A encPadSimState)
  have hr := (snd encP _).comp (fst A encPadSimState)
  have hκ := poly_secParam.comp hp; have hst := snd A encPadSimState
  have hκ' := hκ.comp ((fst E encBits).comp (fst (encPair E encBits) encBits))
  have hcorrupt : PTime (fun x : MatIn => match x.1.2.2.1, x.2.ke.key with
      | some m, some k => x.2.putCt P x.1.1.secParam (P.mask x.1.1.secParam k m) | _, _ => x.2)
      E encPadSimState := (poly_optElim hr.snd'.fst' hst (poly_optElim (encKeState_key_polyTime
    (encPadSimState_ke_polyTime (hst.comp (fst E encBits)))) (hst.comp (fst E encBits)) (hput.comp
    ((hκ'.prod (h.mask_poly.comp (hκ'.prod ((snd _ _).prod ((snd E encBits).comp (fst _ _)))))).prod
    (hst.comp ((fst E encBits).comp (fst _ _))))))).of_enc_eq fun x => by
      dsimp only [Function.comp_apply]; cases x.1.2.2.1 <;> cases x.2.ke.key <;> rfl
  exact hr.fst'.ite' (poly_iteP (poly_fin (fun C : F2 => decide ((1 : Fin 2) ∈ C))
    (poly_corrupted.comp hp)) hcorrupt (hput.comp ((hκ.prod hr.snd'.snd').prod hst))) hst
private theorem poly_observe : PTime (fun z : SimCtx × SmtStatus =>
    z.1.2.2.observe z.1.1.corrupted z.2) (encPair encSimCtx smtBack.reply) encPadSimState := by
  have hc := fst encSimCtx smtBack.reply; have hC := poly_corrupted.comp ((fst encP _).comp hc)
  have hs := (snd padSubPort.query encPadSimState).comp ((snd encP _).comp hc)
  have hke := encPadSimState_ke_polyTime hs
  have hst := poly_statusProd.comp (snd encSimCtx smtBack.reply)
  exact encPadSimState_mk_polyTime (encPadSimState_auth_polyTime hs) (encKeState_mk_polyTime
    (encKeState_secParam_polyTime hke) (encKeState_external_polyTime hke)
    (encKeState_key_polyTime hke) (poly_iteP (poly_fin (fun C : F2 => decide ((0 : Fin 2) ∈ C)) hC)
      (encKeState_req0_polyTime hke) hst.fst') (poly_iteP (poly_fin (fun C : F2 =>
      decide ((1 : Fin 2) ∈ C)) hC) (encKeState_req1_polyTime hke) hst.snd'.snd')
    (encKeState_out0_polyTime hke) (encKeState_out1_polyTime hke))
private theorem poly_needsCt : PTime (fun z : SimCtx × SmtStatus => (z.1.2.2.observe
    z.1.1.corrupted z.2).needsCt z.1.1.corrupted z.2) (encPair encSimCtx smtBack.reply) encBool :=
  poly_and (poly_and (poly_fin (fun C : F2 => decide ((0 : Fin 2) ∉ C)) (poly_corrupted.comp
    ((fst encP _).comp (fst _ _)))) (poly_statusProd.comp (snd _ _)).snd'.fst') (poly_isNone
    (encAuthSlot_msg_polyTime (encAuthState_slot_polyTime (encPadSimState_auth_polyTime
      poly_observe))))

/-! ### Lowered oracle helpers and PPT certificate builder -/

private def netCall (p : PPTParam 2) (q : RoutedNetQ 2 SmtInput SmtBackdoor) :
    WordOracleComp Unit (RoutedNetR (List Bool) SmtStatus) :=
  ProbOracleComp.lowerWith smtIf p.replyBound (queryNet q)
private theorem isOraclePPTOn_netCall {α : Type} {enc : α ↪ List Bool} {p : α → PPTParam 2}
    {q : α → RoutedNetQ 2 SmtInput SmtBackdoor} (hp : PTime p enc encP)
    (hq : PTime q enc smtNet.query) : OPPT enc smtNet.reply (fun x => netCall (p x) (q x)) := by
  have hrb : PTime (fun x => (p x).replyBound) enc encUnary := by unfold encP at hp; fun_prop
  exact ((IsOraclePPTOn.query_take () hq.encoding_comp hrb).map
    smtNet.replyDecoder.computableInPolyTime).congr fun _ _ _ _ => by
      simp only [netCall, queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, smtIf, WordInterface.net]
private theorem isOraclePPTOn_flush (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : OPPT (encPair encP encPadSimState) encUnit (fun x =>
      ProbOracleComp.lowerWith smtIf x.1.replyBound
        (padCallAll (x.2.flush P x.1.secParam x.1.corrupted))) := by
  let E := encPair encP encPadSimState; have hp := fst encP encPadSimState
  have hs := snd encP encPadSimState
  have h0n := poly_fin (fun C : F2 => decide ((0 : Fin 2) ∉ C)) (poly_corrupted.comp hp)
  have h1n := poly_fin (fun C : F2 => decide ((1 : Fin 2) ∉ C)) (poly_corrupted.comp hp)
  have hunit := oppt_pure (const (encIn := E) (encOut := encUnit) ())
  let callU (q : PPTParam 2 × PadSimState → RoutedNetQ 2 SmtInput SmtBackdoor) :=
    fun x : PPTParam 2 × PadSimState => (fun _ => ()) <$> netCall x.1 (q x)
  have hcallU : ∀ {q}, PTime q E smtNet.query → OPPT E encUnit (callU q) :=
    fun hq => (isOraclePPTOn_netCall hp hq).map (const (encOut := encUnit) ())
  have hkey := encKeState_key_polyTime (encPadSimState_ke_polyTime hs)
  have hmsg := encAuthSlot_msg_polyTime (encAuthState_slot_polyTime (encPadSimState_auth_polyTime
    hs))
  have hsnd : PTime SmtInput.send encBits smtIn.query := (optionSome encBits).of_enc_eq fun _ => rfl
  have hsendQ := (sumInl smtParty.query smtBack.query).comp ((const (encOut := encFinEnum (Fin 2))
    (0 : Fin 2)).prod (hsnd.comp (h.unmask_poly.comp ((poly_secParam.comp hp).prod (((optionGetD
      encBits).comp (hkey.prod (const (encOut := _) []))).prod ((optionGetD encBits).comp (hmsg.prod
        (const (encOut := _) []))))))))
  have htriple := oppt_bind (hcallU (const (encOut := _) (.inr .arm))) (oppt_bind ((hcallU
    hsendQ).preprocess (fst E encUnit)) ((hcallU (const (encOut := _) (.inr .deliver))).preprocess
      ((fst E encUnit).comp (fst _ _))))
  refine (oppt_bind (IsOraclePPTOn.cond (poly_and h0n (encKeState_out0_polyTime
      (encPadSimState_ke_polyTime hs))) (hcallU (const (encOut := _) (.inr .arm))) hunit)
    ((IsOraclePPTOn.cond (poly_and h1n (poly_and (encKeState_out1_polyTime
      (encPadSimState_ke_polyTime hs)) (encAuthSlot_released_polyTime (encAuthState_slot_polyTime
        (encPadSimState_auth_polyTime hs))))) (IsOraclePPTOn.cond h0n (hcallU (const (encOut := _)
      (.inr .deliver))) (IsOraclePPTOn.cond (poly_and (optionIsSome hkey) (optionIsSome hmsg))
      htriple hunit)) hunit).preprocess (fst E encUnit))).congr fun ⟨p, s⟩ _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  rcases s with ⟨⟨_, ⟨am, ar⟩⟩, ⟨_, _, key, _, _, o0, o1⟩⟩; unfold PadSimState.flush padCallAll
  rw [List.foldlM_append, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  dsimp only [Function.comp_apply, callU, PadSimState.due]
  by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;> by_cases h1 : (1 : Fin 2) ∈ p.corrupted <;>
    cases o0 <;> cases o1 <;> cases ar <;> cases key <;> cases am <;> simp only [h0, h1,
      not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.true_and,
      Bool.false_and, false_and, ↓reduceIte, Bool.false_eq_true, Option.isSome_none,
      Option.isSome_some, Option.getD_some, List.foldlM_nil, ProbOracleComp.simulate_pure,
      bind_pure] <;> rfl
private theorem isOraclePPTOn_fetch : OPPT (encPair encSimCtx smtBack.reply) encOB
    (fun z : SimCtx × SmtStatus => ProbOracleComp.lowerWith smtIf z.1.1.replyBound (padFetch
      ((z.1.2.2.observe z.1.1.corrupted z.2).needsCt z.1.1.corrupted z.2 &&
        decide ((1 : Fin 2) ∈ z.1.1.corrupted)))) := by
  let E := encPair encSimCtx smtBack.reply
  have hp := (fst encP _).comp (fst encSimCtx smtBack.reply)
  have hout : PTime padOutput smtNet.reply encOB :=
    (sumElim id' (const (encOut := encOB) none)).of_enc_eq fun r => by cases r <;> rfl
  refine (IsOraclePPTOn.cond (poly_and poly_needsCt (poly_fin (fun C : F2 =>
      decide ((1 : Fin 2) ∈ C)) (poly_corrupted.comp hp)))
    (oppt_bind (isOraclePPTOn_netCall hp (const (encOut := smtNet.query) (.inr .deliver)))
      ((isOraclePPTOn_netCall (hp.comp (fst E smtNet.reply))
        (const (encOut := smtNet.query) (.inl (1, .recv)))).map hout))
    (oppt_pure (const (encOut := encOB) none))).congr fun _ _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  dsimp only [padFetch, Function.comp_apply]; split_ifs <;>
    [simp only [netCall, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_map]; skip] <;> rfl
private theorem isOraclePPTOn_simNet (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : OPPT encSimCtx (encPair encBits encBits) (fun c : SimCtx =>
      (fun res => (padRealPort.reply res.1, encPadSimState res.2)) <$>
        ProbOracleComp.lowerWith smtIf c.1.replyBound
          (((padSimWith P gen c.1.secParam c.1.corrupted).handle (.inr c.2.1)).run c.2.2)) := by
  have hstMap : PTime padStatus smtNet.reply smtBack.reply :=
    (sumElim (const (encOut := _) ⟨false, false, false⟩) id').of_enc_eq fun r => by cases r <;> rfl
  let eSt := encPair encSimCtx smtBack.reply; let eGot := encPair eSt encOB
  have hpG := (fst encP _).comp ((fst encSimCtx smtBack.reply).comp (fst eSt encOB))
  have hdraw : OPPT eGot encBits (fun w => ProbOracleComp.sample (if (w.1.1.2.2.observe
      w.1.1.1.corrupted w.1.2).needsCt w.1.1.1.corrupted w.1.2 && decide ((1 : Fin 2) ∉
        w.1.1.1.corrupted) then gen w.1.1.1.secParam else pure [])) :=
    (IsOraclePPTOn.cond (poly_and (poly_needsCt.comp (fst eSt encOB)) (poly_fin (fun C : F2 =>
      decide ((1 : Fin 2) ∉ C)) (poly_corrupted.comp hpG)))
      (h.gen_ppt.preprocess (poly_secParam.comp hpG)).isOraclePPTOn (oppt_pure (const (encOut := _)
        []))).congr fun _ _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      dsimp only [Function.comp_apply]; split_ifs <;> [rfl; simp only [ProbOracleComp.sample_pure]]
  have hf := (fst eSt encOB).comp (fst eGot encBits); have hc := (fst _ _).comp hf
  have hp := (fst encP _).comp hc; have ha := (fst padSubPort.query _).comp ((snd _ _).comp hc)
  have hs₂ := (poly_materialise P h).comp ((hp.prod ((poly_needsCt.comp hf).prod (((snd eSt
    encOB).comp (fst eGot encBits)).prod (snd eGot encBits)))).prod (poly_observe.comp hf))
  have hy := (poly_stepP P h).comp (((poly_corrupted.comp hp).prod hs₂).prod ha)
  refine ((oppt_bind ((isOraclePPTOn_netCall (fst _ _) (const (encOut := _) (.inr .status))).map
    hstMap) (oppt_bind isOraclePPTOn_fetch (oppt_bind hdraw (oppt_bind ((isOraclePPTOn_flush P
      h).preprocess (hp.prod hy.snd')) (oppt_pure ((((sumInr smtParty.reply padSubPort.reply).comp
        hy.fst').prod hy.snd').comp (fst _ encUnit))))))).map ((fst padRealPort.reply
    encPadSimState).encoding_comp.prod (snd padRealPort.reply encPadSimState).encoding_comp)).congr
    fun _ _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  simp only [padSimWith, StateT.run, netCall, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_pure, step_eq_pure, ProbOracleComp.sample_pure, pure_bind]; rfl
private theorem isOraclePPTOn_simHandle (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) (prep : PPTParam 2 → PadSimState → PadSimState)
    (hprep : PTime (fun x : PPTParam 2 × PadSimState => prep x.1 x.2)
      (encPair encP encPadSimState) encPadSimState) : OPPT
      (encHandlerCall encP (encFinite Unit) encBits) (encPair encBits encBits) (fun x =>
        (fun res => (padRealPort.reply res.1, encPadSimState res.2)) <$> ProbOracleComp.lowerWith
          smtIf x.1.replyBound (((padSimWith P gen x.1.secParam x.1.corrupted).handle
            (padRealPort.queryDecoder.decode x.2.1.2)).run
              (prep x.1 (decPadSimState.decode x.2.2)))) := by
  let a₀ : SubQ := .inl (.inr .leak)
  let eRest := encPair (encPair (encFinite Unit) encBits) encBits
  have hp := fst encP eRest; have hrest := snd encP eRest
  have hq := padRealPort.queryDecoder.computableInPolyTime.comp
    ((snd (encFinite Unit) encBits).comp ((fst _ _).comp hrest))
  have ha := (optionGetD padSubPort.query).comp ((sumGetRight? hq).prod (const (encOut := _) a₀))
  have hs := hprep.comp (hp.prod (decPadSimState.computableInPolyTime.comp ((snd _ _).comp hrest)))
  refine (IsOraclePPTOn.cond (optionIsSome (sumGetLeft? hq)) (oppt_pure ((const (encOut := encBits)
    (padRealPort.reply (.inl none))).prod hs.encoding_comp)) ((isOraclePPTOn_simNet P
      h).preprocess (hp.prod (ha.prod hs)))).congr fun x _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  let s' := prep x.1 (decPadSimState.decode x.2.2)
  let body (q : PadRealQ) := (fun res => (padRealPort.reply res.1, encPadSimState res.2)) <$>
    ProbOracleComp.lowerWith smtIf x.1.replyBound
      (((padSimWith P gen x.1.secParam x.1.corrupted).handle q).run s')
  have hgoal : ∀ q : PadRealQ, (if (Sum.getLeft? q).isSome = true then pure (padRealPort.reply
      (.inl none), encPadSimState s') else body (.inr ((Sum.getRight? q).getD a₀))) = body q := by
    rintro (_ | _) <;> simp only [body, Sum.getLeft?_inl, Sum.getLeft?_inr, Option.isSome_some,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Sum.getRight?_inr, Option.getD_some,
      padSimWith, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, map_pure]
  exact hgoal (padRealPort.queryDecoder.decode x.2.1.2)
private theorem poly_initial : IsPPTOn encP encBits (fun p => encPadSimState <$>
    (pure (PadSimState.initial p.secParam p.corrupted) : ProbComp PadSimState)) := by
  have hF := const (encIn := encP) (encOut := encBool) false
  exact (encPadSimState_mk_polyTime (encAuthState_mk_polyTime poly_secParam
    (const (encOut := encAuthSlot) {})) (poly_iteP (poly_fin (fun C : F2 => decide (C = ∅))
      poly_corrupted) (encKeState_mk_polyTime poly_secParam hF (const (encOut := encOB) (some []))
        hF hF hF hF) (encKeState_mk_polyTime poly_secParam (const (encOut := encBool) true)
        (const (encOut := encOB) none) hF hF hF hF))).encoding_comp.isPPTOn
private theorem poly_normalize :
    PTime (fun x : PPTParam 2 × List Bool => padSimWordCodec.enc (padSimWordCodec.decode x.2))
      (encPair encP encBits) encBits :=
  decPadSimState.computableInPolyTime.encoding_comp.comp (snd encP encBits)

/-! ### Support extraction, clean invariant, and length bounds -/

private theorem support_padSimWith_handle {P : PadScheme} {gen : ℕ → ProbComp (List Bool)}
    {p : PPTParam 2} {q : PadRealQ} {s : PadSimState} {y : PadRealR × PadSimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith smtIf p.replyBound
      (((padSimWith P gen p.secParam p.corrupted).handle q).run s))) : (y = (.inl none, s)) ∨
    ∃ (a : SubQ) (st : SmtStatus) (got : Option (List Bool)) (c : List Bool), q = .inr a ∧
      let s₁ := s.observe p.corrupted st
      let r := (s₁.materialise P p.secParam p.corrupted (s₁.needsCt p.corrupted st) got c).stepP P
        p.corrupted a; y = (.inr r.1, r.2) := by
  rcases q with _ | a; · exact .inl (OracleComp.eq_of_mem_supportWith_pure hy)
  simp only [padSimWith, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, step_eq_pure, ProbOracleComp.sample_pure, pure_bind] at hy
  obtain ⟨st, _, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  obtain ⟨got, _, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h1
  obtain ⟨c, _, h3⟩ := OracleComp.mem_supportWith_bind_iff.mp h2
  obtain ⟨_, _, h4⟩ := OracleComp.mem_supportWith_bind_iff.mp h3
  exact .inr ⟨a, st, got, c, rfl, OracleComp.eq_of_mem_supportWith_pure h4⟩
private theorem length_decoded_authSend_le (req : List Bool) (i : Fin 2) (w : List Bool)
    (h : padRealPort.queryDecoder.decode req = .inr (.inl (.inl (i, .send w)))) :
    w.length ≤ req.length := by
  dsimp only [padRealPort, Computational.outerNetPort, padRaw, WordPort.sum, WordPort.party, authIn,
    Decoder.sum, Decoder.pair, Decoder.map, Decoder.option, Decoder.bits, id, AuthInput.equivOption,
    Equiv.coe_fn_symm_mk] at h
  split_ifs at h <;> cases h
  have := length_dropFrame_le req.tail.tail.tail; simp only [List.length_tail] at this ⊢; omega
private theorem length_decoded_keSetKey_le (req k : List Bool)
    (h : padRealPort.queryDecoder.decode req = .inr (.inr (.inr (.setKey k)))) :
    k.length ≤ req.length := by
  dsimp only [padRealPort, Computational.outerNetPort, keBack, WordPort.sum, Decoder.sum,
    Decoder.map, Decoder.option, Decoder.bits, id, KeBackdoor.equivOptionSum,
    Equiv.coe_fn_symm_mk] at h
  split_ifs at h <;> cases h; simp only [List.length_tail]; omega
private theorem clean_eq_iff {P : PadScheme} {κ : ℕ} {C : F2} {s : PadSimState} :
    s.clean P κ C = s ↔ s.auth.secParam = κ ∧ s.auth.slot.msg.all (P.ctDom κ) = true ∧
      s.ke.secParam = κ ∧ s.ke.external = decide (C ≠ ∅) ∧
      (if C = ∅ then some [] else s.ke.key.filter (P.keyDom κ)) = s.ke.key := by
  refine ⟨fun hs => ⟨(congrArg (·.auth.secParam) hs).symm, ?_, (congrArg (·.ke.secParam) hs).symm,
      (congrArg (·.ke.external) hs).symm, congrArg (·.ke.key) hs⟩, fun ⟨h1, h2, h3, h4, h5⟩ => by
    rcases s with ⟨⟨_, _⟩, ⟨_, _, _, _, _, _, _⟩⟩; dsimp only at h1 h2 h3 h4 h5
    subst h1; subst h3; subst h4; simp only [PadSimState.clean, h2, ↓reduceIte, h5]⟩
  have h := congrArg (fun u => u.auth.slot.msg.all (P.ctDom κ)) hs
  dsimp only [PadSimState.clean] at h; cases hm : s.auth.slot.msg.all (P.ctDom κ)
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.all_none] at h; cases h
  · rfl
private theorem clean_idem (P : PadScheme) (κ : ℕ) (C : F2) (s : PadSimState) :
    (s.clean P κ C).clean P κ C = s.clean P κ C := by
  refine clean_eq_iff.mpr ⟨rfl, by dsimp only [PadSimState.clean]; split_ifs with h <;>
    [exact h; rfl], rfl, rfl, ?_⟩
  dsimp only [PadSimState.clean]; by_cases hC : C = ∅ <;> simp only [hC, ↓reduceIte]
  cases s.ke.key with
  | none => rfl
  | some k => cases hd : P.keyDom κ k <;>
      simp only [Option.filter_some, hd, ↓reduceIte, Bool.false_eq_true, Option.filter_none]
private theorem clean_initial (P : PadScheme) (κ : ℕ) (C : F2) :
    (PadSimState.initial κ C).clean P κ C = PadSimState.initial κ C := by
  by_cases hC : C = ∅ <;> simp only [PadSimState.clean, PadSimState.initial, hC, ↓reduceIte, ne_eq,
    not_true_eq_false, not_false_eq_true, decide_false, decide_true, Option.all_none,
    Option.filter_none]
private theorem clean_submit {valid : List Bool → Bool} {w : List Bool} {t : AuthSlot}
    (ht : t.msg.all valid = true) : (t.submit valid w).msg.all valid = true := by
  unfold AuthSlot.submit; split_ifs with h <;> [exact ((Bool.and_eq_true _ _).mp h).2; exact ht]
private theorem clean_materialise {P : PadScheme} {κ : ℕ} {C : F2} {s : PadSimState}
    (hs : s.clean P κ C = s) (st : SmtStatus) (got : Option (List Bool)) (c : List Bool) :
    let s₁ := s.observe C st; let s₂ := s₁.materialise P κ C (s₁.needsCt C st) got c
    s₂.clean P κ C = s₂ := by
  have h1 : (s.observe C st).clean P κ C = s.observe C st :=
    clean_eq_iff.mpr (by dsimp only [PadSimState.observe]; exact clean_eq_iff.mp hs)
  have hput : ∀ w, ((s.observe C st).putCt P κ w).clean P κ C = (s.observe C st).putCt P κ w :=
    fun w => by obtain ⟨a, b, c, d, e⟩ := clean_eq_iff.mp h1
                exact clean_eq_iff.mpr ⟨a, clean_submit b, c, d, e⟩
  dsimp only [PadSimState.materialise]; cases (s.observe C st).needsCt C st
  · exact h1
  · by_cases hc : (1 : Fin 2) ∈ C <;> simp only [hc, ↓reduceIte] <;> try exact hput c
    cases got <;> [exact h1; (cases (s.observe C st).ke.key <;> [exact h1; exact hput _])]
private theorem clean_stepP {P : PadScheme} {κ : ℕ} {C : F2} {s : PadSimState}
    (hs : s.clean P κ C = s) (a : SubQ) : (s.stepP P C a).2.clean P κ C = (s.stepP P C a).2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := clean_eq_iff.mp hs
  rcases a with (⟨i, w | _⟩ | (_ | _)) | (⟨i, _⟩ | (_ | i | k)) <;> try exact hs
  · by_cases hi : i ∈ C <;> simp only [PadSimState.stepP, authRouted, routedPure_inl, hi,
      ↓reduceIte] <;> try exact hs
    by_cases hi0 : i = 0 <;> simp only [AuthState.input, hi0, ↓reduceIte] <;>
      [exact clean_eq_iff.mpr ⟨h1, by rw [h1]; exact clean_submit h2, h3, h4, h5⟩; exact hs]
  · by_cases hi : i ∈ C <;> simp only [PadSimState.stepP, authRouted, routedPure_inl, hi,
      ↓reduceIte, AuthState.input] <;> exact hs
  · refine clean_eq_iff.mpr ⟨h1, ?_, h3, h4, h5⟩
    dsimp only [PadSimState.stepP, authRouted, routedPure_inr, AuthState.backdoor, AuthSlot.release]
    split_ifs <;> exact h2
  · by_cases hi : i ∈ C <;> simp only [PadSimState.stepP, keRouted, routedPure_inl, hi,
      ↓reduceIte] <;> [(fin_cases i <;> exact clean_eq_iff.mpr ⟨h1, h2, h3, h4, h5⟩); exact hs]
  · dsimp only [PadSimState.stepP, keRouted, routedPure_inr, KeState.backdoor, KeState.setOut]
    cases s.ke.key.isSome <;>
      [exact hs; (fin_cases i <;> exact clean_eq_iff.mpr ⟨h1, h2, h3, h4, h5⟩)]
  · dsimp only [PadSimState.stepP, keRouted, routedPure_inr, KeState.backdoor]
    cases hset : (s.ke.external && s.ke.key.isNone && P.keyDom s.ke.secParam k)
    · exact hs
    · simp only [↓reduceIte]; simp only [Bool.and_eq_true, h4, h3, decide_eq_true_eq] at hset
      exact clean_eq_iff.mpr ⟨h1, h2, h3, h4,
        by simp only [hset.1.1, ↓reduceIte, Option.filter_some, hset.2]⟩
private theorem clean_after_cleanHandle {P : PadScheme} {gen : ℕ → ProbComp (List Bool)}
    {p : PPTParam 2} {q : PadRealQ} {s : PadSimState} {y : PadRealR × PadSimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith smtIf p.replyBound
      (((padSimCleanWith P gen p.secParam p.corrupted).handle q).run s))) :
    y.2.clean P p.secParam p.corrupted = y.2 := by
  rcases support_padSimWith_handle hy with rfl | ⟨a, st, got, c, -, rfl⟩ <;>
    first | exact clean_idem P p.secParam p.corrupted s |
      exact clean_stepP (clean_materialise (clean_idem P p.secParam p.corrupted s) st got c) a
private theorem optWordLen_submit_le (valid : List Bool → Bool) (w : List Bool) (t : AuthSlot)
    (b : ℕ) (hb : valid w = true → w.length ≤ b) :
    optWordLen (t.submit valid w).msg ≤ optWordLen t.msg + b + 1 := by
  unfold AuthSlot.submit; cases h : (t.msg.isNone && valid w)
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have := hb ((Bool.and_eq_true _ _).mp h).2; simp only [↓reduceIte, optWordLen]; omega
private theorem polyBounded_secParam :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (·.secParam) := by
  simpa only [encUnary_apply, List.length_replicate] using poly_secParam.polyBounded_length
private theorem polyBounded_polyEval_secParam (ℓ : Polynomial ℕ) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (fun p => ℓ.eval p.secParam) :=
  PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
    polyBounded_secParam
private theorem clean_words_le {P : PadScheme} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, P.keyDom κ w ∨ P.msgDom κ w ∨ P.ctDom κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {C : F2} {s : PadSimState} (hs : s.clean P κ C = s) :
    (∀ c, s.auth.slot.msg = some c → c.length ≤ ℓ.eval κ) ∧
    (∀ k, s.ke.key = some k → k.length ≤ ℓ.eval κ) := by
  obtain ⟨-, h2, -, -, h5⟩ := clean_eq_iff.mp hs
  refine ⟨fun c hc => hℓ κ c (.inr (.inr (by rw [hc] at h2; exact h2))), fun k hk => ?_⟩
  rw [hk] at h5; by_cases hC : C = ∅ <;> simp only [hC, ↓reduceIte] at h5
  · rw [← Option.some.inj h5]; exact Nat.zero_le _
  · rw [Option.filter_some] at h5; split_ifs at h5 with hd; exact hℓ κ k (.inl hd)
private theorem clean_length_le {P : PadScheme} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, P.keyDom κ w ∨ P.msgDom κ w ∨ P.ctDom κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {C : F2} {s : PadSimState} (hs : s.clean P κ C = s) :
    (encPadSimState s).length ≤ 6 * κ + 6 * ℓ.eval κ + 28 := by
  obtain ⟨h1, -, h3, -, -⟩ := clean_eq_iff.mp hs; obtain ⟨hc, hk⟩ := clean_words_le hℓ hs
  have hopt : ∀ o : Option (List Bool), (∀ w, o = some w → w.length ≤ ℓ.eval κ) →
      optWordLen o ≤ ℓ.eval κ + 1 := fun o ho => by
    cases o <;> [exact Nat.zero_le _; exact Nat.succ_le_succ (ho _ rfl)]
  have := hopt _ hc; have := hopt _ hk; rw [length_encPadSimState, h1, h3]; omega
private theorem clean_reply_length_le {P : PadScheme} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, P.keyDom κ w ∨ P.msgDom κ w ∨ P.ctDom κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {C : F2} {s : PadSimState} (hs : s.clean P κ C = s) (a : SubQ) :
    (padRealPort.reply (.inr (s.stepP P C a).1)).length ≤ ℓ.eval κ + 9 := by
  obtain ⟨hc, hk⟩ := clean_words_le hℓ hs
  have hopt : ∀ o : Option (List Bool), (∀ w, o = some w → w.length ≤ ℓ.eval κ) →
      (encOption encBits o).length ≤ ℓ.eval κ + 1 := fun o ho => by
    rw [length_encOption_bits]; cases o <;> [exact Nat.zero_le _; exact Nat.succ_le_succ (ho _ rfl)]
  have hR := hopt (if s.auth.slot.released then s.auth.slot.msg else none) fun w hw => by
    split_ifs at hw; exact hc w hw
  have hM := hopt s.auth.slot.msg hc
  rcases a with (⟨i, x⟩ | b) | (⟨i, _⟩ | b)
  · cases x <;> by_cases hi : i ∈ C <;> simp only [PadSimState.stepP, authRouted, routedPure_inl,
      hi, ↓reduceIte, AuthState.input, AuthSlot.read, padRealPort, Computational.outerNetPort,
      padRaw, WordPort.sum, WordPort.party, authIn, encSum_inr, encSum_inl, encOption_none,
      List.length_cons, List.length_nil] <;>
      first | omega | (by_cases hi1 : i = 1 <;> simp only [hi1, ↓reduceIte, encOption_none,
        List.length_nil] <;> omega)
  · cases b <;> simp only [PadSimState.stepP, authRouted, routedPure_inr, AuthState.backdoor,
      padRealPort, Computational.outerNetPort, padRaw, WordPort.sum, authBack, encSum_inr,
      encSum_inl, encOption_none, List.length_cons, List.length_nil] <;> omega
  · have := hopt (KeState.input i s.ke).1 fun w hw => by
      dsimp only [KeState.input, KeState.setReq] at hw; split_ifs at hw <;> exact hk w hw
    by_cases hi : i ∈ C <;> simp only [PadSimState.stepP, keRouted, routedPure_inl, hi,
      ↓reduceIte, padRealPort, Computational.outerNetPort, WordPort.sum, keParty, WordPort.party,
      keIn, encSum_inr, encSum_inl, encOption_none, List.length_cons, List.length_nil] <;> omega
  · cases b <;> simp only [PadSimState.stepP, keRouted, routedPure_inr, KeState.backdoor,
      padRealPort, Computational.outerNetPort, WordPort.sum, keBack, encSum_inr, length_encPair,
      encBool_apply, List.length_cons, List.length_nil] <;> omega
end Helpers

/-! ### Strict-PPT certificates and global bounds -/

/-- Uniform strict-PPT certificate for the unsanitized simulator `padSimWith P gen` (#6043, #8377;
two parties, static corruption, pull-based backdoors; not ITM UC [Canetti2020]). Fails universal
`Machine.IsReplyBounded` (`not_isReplyBounded_padSimWith`); use `padSimCleanCertificate` to
compose. -/
noncomputable def padSimCertificate (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : PPTCertificate (padSimWith P gen) (WordInterface.net smtNet)
      (WordInterface.net (Computational.outerNetPort smtParty padRaw keParty keBack)) where
  codec := fun _ _ => padSimWordCodec; init := poly_initial; normalize := poly_normalize
  handle := isOraclePPTOn_simHandle P h (fun _ s => s) (.snd encP encPadSimState)
  growth p req := 4 * (Classical.choose h.dom_length).eval p.secParam + 6 * req.length + 10
  growth_poly := (((PolyBounded.const 4).mul ((polyBounded_polyEval_secParam (Classical.choose
    h.dom_length)).comp (ComputableInPolyTime.fst encP encBits).polyBounded_length)).add
    ((PolyBounded.const 6).mul (ComputableInPolyTime.snd encP encBits).polyBounded_length)).add
      (PolyBounded.const 10)
  preserve p request s result hresult := by
    change PadSimState at s; let ℓ := Classical.choose h.dom_length
    have hℓ := Classical.choose_spec h.dom_length
    dsimp only [wordHandle, padSimWordCodec] at hresult; erw [decPadSimState.decode_enc] at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    rcases support_padSimWith_handle hy with rfl | ⟨a, st, got, c, hq, rfl⟩
    · exact Nat.le_add_right _ _
    · dsimp only; let s₁ := s.observe p.corrupted st
      let s₂ := s₁.materialise P p.secParam p.corrupted (s₁.needsCt p.corrupted st) got c
      have htriv : ∀ x y z : ℕ, x ≤ x + y + z := fun _ _ _ => by omega
      have hsub : ∀ w, optWordLen (s.auth.slot.submit (P.ctDom p.secParam) w).msg ≤
          optWordLen s.auth.slot.msg + ℓ.eval p.secParam + 1 :=
        fun w => optWordLen_submit_le _ w _ _ fun hw => hℓ p.secParam w (.inr (.inr hw))
      have hs₂ : s₂.auth.secParam = s.auth.secParam ∧ s₂.ke.secParam = s.ke.secParam ∧
          s₂.ke.key = s.ke.key ∧ optWordLen s₂.auth.slot.msg ≤ optWordLen s.auth.slot.msg +
            ℓ.eval p.secParam + 1 := by
        dsimp only [s₂, PadSimState.materialise]
        cases s₁.needsCt p.corrupted st <;> try exact ⟨rfl, rfl, rfl, htriv _ _ _⟩
        by_cases h1 : (1 : Fin 2) ∈ p.corrupted <;> simp only [h1, ↓reduceIte] <;>
          try exact ⟨rfl, rfl, rfl, hsub _⟩
        cases got <;> [exact ⟨rfl, rfl, rfl, htriv _ _ _⟩; (cases s₁.ke.key <;>
          [exact ⟨rfl, rfl, rfl, htriv _ _ _⟩; exact ⟨rfl, rfl, rfl, hsub _⟩])]
      let SLe (u : PadSimState) := u.auth.secParam = s.auth.secParam ∧
        u.ke.secParam = s.ke.secParam ∧ optWordLen u.auth.slot.msg ≤ optWordLen s₂.auth.slot.msg +
        request.2.length + 1 ∧ optWordLen u.ke.key ≤ optWordLen s.ke.key + request.2.length + 1
      have hsame : SLe s₂ := ⟨hs₂.1, hs₂.2.1, htriv _ _ _, by rw [hs₂.2.2.1]; exact htriv _ _ _⟩
      have hr : SLe (s₂.stepP P p.corrupted a).2 := by
        rcases a with (⟨i, w | _⟩ | (_ | _)) | (⟨i, _⟩ | (_ | i | k)) <;> try exact hsame
        · by_cases hi : i ∈ p.corrupted <;> simp only [PadSimState.stepP, authRouted,
            routedPure_inl, hi, ↓reduceIte] <;> try exact hsame
          by_cases hi0 : i = 0 <;> simp only [AuthState.input, hi0, ↓reduceIte] <;>
            [exact ⟨hs₂.1, hs₂.2.1, optWordLen_submit_le _ w _ _
              (fun _ => length_decoded_authSend_le request.2 i w hq), hsame.2.2.2⟩; exact hsame]
        · by_cases hi : i ∈ p.corrupted <;> simp only [PadSimState.stepP, authRouted,
            routedPure_inl, hi, ↓reduceIte, AuthState.input] <;> exact hsame
        · refine ⟨hs₂.1, hs₂.2.1, ?_, hsame.2.2.2⟩; dsimp only [PadSimState.stepP, authRouted,
            routedPure_inr, AuthState.backdoor, AuthSlot.release]; split_ifs <;> exact htriv _ _ _
        · by_cases hi : i ∈ p.corrupted <;> simp only [PadSimState.stepP, keRouted,
            routedPure_inl, hi, ↓reduceIte] <;> [(fin_cases i <;> exact hsame); exact hsame]
        · dsimp only [PadSimState.stepP, keRouted, routedPure_inr, KeState.backdoor, KeState.setOut]
          cases s₂.ke.key.isSome <;> [exact hsame; (fin_cases i <;> exact hsame)]
        · have := length_decoded_keSetKey_le request.2 k hq
          dsimp only [PadSimState.stepP, keRouted, routedPure_inr, KeState.backdoor]
          cases s₂.ke.external && s₂.ke.key.isNone && P.keyDom s₂.ke.secParam k <;>
            [exact hsame; (simp only [↓reduceIte]; exact ⟨hs₂.1, hs₂.2.1, htriv _ _ _,
              by dsimp [optWordLen]; omega⟩)]
      have := length_encPadSimState (s₂.stepP P p.corrupted a).2; have := length_encPadSimState s
      change (encPadSimState (s₂.stepP P p.corrupted a).2).length ≤
        (encPadSimState s).length + (4 * ℓ.eval p.secParam + 6 * request.2.length + 10); omega
/-- Universal-state `Machine.IsReplyBounded` fails for the unsanitized `padSimWith P gen` for every
`P` and `gen`: querying `.inr (.inl (.inr .leak))` from an off-invariant state storing an
arbitrarily long word in `auth.slot.msg` returns it verbatim (#6043, #8377; not ITM UC
[Canetti2020]). -/
theorem not_isReplyBounded_padSimWith (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) :
    ¬ Machine.IsReplyBounded (padSimWith P gen) (WordInterface.net smtNet)
        (WordInterface.net (Computational.outerNetPort smtParty padRaw keParty keBack)) := by
  rintro ⟨bound, -, hle⟩; let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let w : List Bool := List.replicate (bound p + 1) true
  let s : PadSimState := ⟨⟨0, ⟨some w, false⟩⟩, ⟨0, false, some [], false, false, false, false⟩⟩
  let st : SmtStatus := padStatus (smtNet.replyDecoder.decode [])
  have hmem : ((.inr (.inl (.inr (some w))) : PadRealR), s.observe ∅ st) ∈
      OracleComp.support (ProbOracleComp.lowerWith smtIf 0
        (((padSimWith P gen 0 ∅).handle (.inr (.inl (.inr .leak)))).run s)) := by
    simp only [padSimWith, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, ProbOracleComp.simulate_sample,
      WordInterface.lowerQuery, smtIf, WordInterface.net, queryNet, step_eq_pure,
      ProbOracleComp.sample_pure, pure_bind]
    refine OracleComp.mem_supportWith_bind_iff.mpr ⟨st, OracleComp.mem_supportWith_map_iff.mpr
      ⟨_, OracleComp.mem_supportWith_map_iff.mpr ⟨_, OracleComp.mem_supportWith_map_iff.mpr ⟨[],
        by simp only [ProbOracleComp.query, OracleComp.supportWith_query, Set.mem_univ], rfl⟩,
        rfl⟩, rfl⟩, ?_⟩
    simp only [show (s.observe ∅ st).needsCt ∅ st = false from rfl, Bool.false_and, ↓reduceIte,
      Bool.false_eq_true, padFetch, PadSimState.materialise, PadSimState.stepP, authRouted,
      routedPure_inr, AuthState.backdoor, show (s.observe ∅ st).flush P 0 ∅ = [] from rfl,
      padCallAll, List.foldlM_nil, ProbOracleComp.simulate_pure, pure_bind]; rfl
  have hlen := hle p (.inr (.inl (.inr .leak))) s _ hmem
  simp only [WordInterface.net, Computational.outerNetPort, padRaw, WordPort.sum, authBack,
    encSum_inr, encSum_inl, List.length_cons, length_encOption_bits, optWordLen, w,
    List.length_replicate] at hlen; omega
/-- Uniform strict-PPT certificate for the sanitized simulator `padSimCleanWith P gen` (#6043,
#8377; two parties, static corruption, pull-based backdoors; not ITM UC [Canetti2020]). -/
noncomputable def padSimCleanCertificate (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : PPTCertificate (padSimCleanWith P gen) (WordInterface.net smtNet)
      (WordInterface.net (Computational.outerNetPort smtParty padRaw keParty keBack)) where
  codec := fun _ _ => padSimWordCodec; init := poly_initial; normalize := poly_normalize
  handle := isOraclePPTOn_simHandle P h (fun p s => s.clean P p.secParam p.corrupted)
    (poly_clean P h)
  growth p _ := 6 * p.secParam + 6 * (Classical.choose h.dom_length).eval p.secParam + 28
  growth_poly := ((((PolyBounded.const 6).mul polyBounded_secParam).add ((PolyBounded.const 6).mul
    (polyBounded_polyEval_secParam (Classical.choose h.dom_length)))).add (PolyBounded.const
      28)).comp (ComputableInPolyTime.fst encP encBits).polyBounded_length
  preserve p _ s result hresult := by
    dsimp only [wordHandle, padSimWordCodec] at hresult; erw [decPadSimState.decode_enc] at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact (clean_length_le (Classical.choose_spec h.dom_length)
      (clean_after_cleanHandle hy)).trans (Nat.le_add_left _ _)
/-- Global reply-length bound (`Machine.IsReplyBounded`) for `padSimCleanWith P gen` from every
state (#6043, #8377; two parties, static corruption, pull-based backdoors; not ITM UC
[Canetti2020]). -/
theorem padSimCleanWith_isReplyBounded (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : Machine.IsReplyBounded (padSimCleanWith P gen) (WordInterface.net
      smtNet) (WordInterface.net (Computational.outerNetPort smtParty padRaw keParty keBack)) := by
  obtain ⟨ℓ, hℓ⟩ := h.dom_length
  refine ⟨fun p => ℓ.eval p.secParam + 9, (polyBounded_polyEval_secParam ℓ).add
    (PolyBounded.const 9), fun p q s y hy => ?_⟩
  rcases support_padSimWith_handle hy with rfl | ⟨a, st, got, c, -, rfl⟩
  · simp only [WordInterface.net, Computational.outerNetPort, WordPort.sum, smtParty,
      WordPort.party, encSum_inl, encOption_none, List.length_cons, List.length_nil]; omega
  · exact clean_reply_length_le hℓ (clean_materialise (clean_idem P p.secParam p.corrupted s) st
      got c) a
/-- Global polynomial encoded-state capacity bound for `padSimCleanWith P gen` under
`padSimCleanCertificate`, matching `PPTCertificate.isPPT_comp_of_replyBounded_boundedState`
(#6043, #8377; two parties, static corruption, pull-based backdoors; not ITM UC [Canetti2020]). -/
theorem padSimCleanWith_boundedState (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : ∃ B : PPTParam 2 → ℕ, PolyBounded (fun p => (encPPTParam 2 p).length)
      B ∧ ∀ (p : PPTParam 2) (q : PadRealQ) (s : PadSimState) (y : PadRealR × PadSimState),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net smtNet) p.replyBound
          (((padSimCleanWith P gen p.secParam p.corrupted).handle q).run s)) →
        (((padSimCleanCertificate P h).codec p.secParam p.corrupted).enc y.2).length ≤
          max (B p) (((padSimCleanCertificate P h).codec p.secParam p.corrupted).enc s).length := by
  obtain ⟨ℓ, hℓ⟩ := h.dom_length
  exact ⟨fun p => 6 * p.secParam + 6 * ℓ.eval p.secParam + 28, (((PolyBounded.const 6).mul
    polyBounded_secParam).add ((PolyBounded.const 6).mul (polyBounded_polyEval_secParam ℓ))).add
    (PolyBounded.const 28), fun _ _ _ _ hy => (clean_length_le hℓ
      (clean_after_cleanHandle hy)).trans (le_max_left _ _)⟩

/-! ### Exact equivalence, computational UC profiles, and XOR instantiation -/

/-- Exact output-law agreement between `padSimCleanWith P gen` and `padSimWith P gen` against
`fsmt`, for every pad scheme, sampler, static corruption set, environment, `κ`, and auxiliary word
(#6043, #8377; two parties, pull-based backdoors; not ITM UC [Canetti2020]). -/
theorem eval_exec_padSimCleanWith_eq (P : PadScheme) (gen : ℕ → ProbComp (List Bool))
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR)
    (κ : ℕ) (z : List Bool) :
    (exec (fsmt P.msgDom).toProtocol (padSimCleanWith P gen) C Z κ z).eval =
      (exec (fsmt P.msgDom).toProtocol (padSimWith P gen) C Z κ z).eval := by
  refine Machine.eval_run_eq_of_kernel
    (execMachine (fsmt P.msgDom).toProtocol (padSimCleanWith P gen) κ C)
    (padIdealMachine P gen κ C) (fun x => x.1.clean P κ C = x.1) PMF.pure
    ?_ ?_ (PMF.bind_pure _).symm ?_ (Z κ z)
  · rintro q ⟨s, f⟩ hs
    have heq : ((execMachine (fsmt P.msgDom).toProtocol (padSimCleanWith P gen) κ C).handle
        q).run (s, f) = ((padIdealMachine P gen κ C).handle q).run (s, f) := by
      rcases q with _ | q; · rfl
      erw [execMachine_handle_inr, execMachine_handle_inr]
      exact congrArg (fun prog => Equiv.prodAssoc _ _ _ <$> (corruptRouter C
        ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet prog) f)
        (by change ((padSimWith P gen κ C).handle q).run (s.clean P κ C) = _; rw [hs])
    erw [PMF.pure_bind, heq]; exact (PMF.bind_pure _).symm.trans (congrArg (PMF.bind _)
      (funext fun y => (PMF.pure_map (fun s₁ => (y.1, s₁)) y.2).symm))
  · rintro q ⟨s, f⟩ hs y hy; rcases q with ⟨i, x⟩ | qL | a
    · by_cases hi : i ∈ C <;> [rw [padIdealMachine_handle_inl_of_mem P gen κ C hi x s f] at hy;
        rw [padIdealMachine_handle_inl_of_notMem P gen κ C hi x s f] at hy] <;>
        (obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy; exact hs)
    · rw [padIdealMachine_handle_inr_inl P gen κ C qL s f] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy; exact hs
    · rw [padIdealMachine_handle_net P gen κ C a s f] at hy
      obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact clean_stepP (clean_materialise hs _ _ c) a
  · intro x hx
    change x ∈ (ProbComp.eval ((pure ({ secParam := κ } : SmtState) : ProbComp SmtState) >>=
      fun sP => (pure (PadSimState.initial κ C) : ProbComp PadSimState) >>= fun sA =>
        pure (sA, sP))).support at hx
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hx
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx; exact clean_initial P κ C

/-- Exact run closeness between `padProtocol` over `fke` with an arbitrary adversary `A` and `fsmt`
with `compSim (padSimClean P) A` (#6043, #8377; two parties, static corruption, pull-based
backdoors; not ITM UC [Canetti2020]). -/
theorem padSimClean_close (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) Q R) :
    Computational.Close (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) A C Z)
      (exec (fsmt P.msgDom).toProtocol (compSim (padSimClean P) A) C Z) :=
  Game.Indistinguishable.trans (pad_close P A C Z) (Computational.Close.of_eval_eq fun κ z => by
    rw [exec_compSim, exec_compSim]
    exact (eval_exec_padSimCleanWith_eq P P.ctGen C (absorbAdversary C A Z) κ z).symm)
/-- Unrestricted real-side profile for `compose (padProtocol P) (fke ..).toProtocol` (two parties,
static corruption, pull-based backdoors; #6043, #8377; not ITM UC [Canetti2020]). -/
@[expose] def padSource (Q R : Type) : Computational.Profile 2 SmtInput (List Bool)
    (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R :=
  ⟨Computational.outerNetPort smtParty padRaw keParty keBack, fun _ => True, fun _ _ _ => True⟩
/-- Unrestricted ideal-side profile for `(fsmt P.msgDom).toProtocol` (two parties, static
corruption, pull-based backdoors; #6043, #8377; not ITM UC [Canetti2020]). -/
@[expose] def padTarget (Q R : Type) :
    Computational.Profile 2 SmtInput (List Bool) SmtBackdoor SmtStatus Q R :=
  ⟨smtNet, fun _ => True, fun _ _ _ => True⟩
/-- **Exact computational UC emulation for the one-time-pad channel.** For every `P` with
`P.Efficient P.ctGen`, `padProtocol P` over `fke` computationally emulates
`(fsmt P.msgDom).toProtocol` with zero distinguishing advantage, no hardness assumption, and
unrestricted uniform strict-PPT adversaries and testers (two parties, static corruption, pull-based
backdoors; #6043, #8377; not equivalent to ITM UC [Canetti2020]). -/
theorem pad_emulatesOn_exact (P : PadScheme) (h : P.Efficient P.ctGen) {Q R : Type}
    (ctl : WordPort Q R) : Computational.EmulatesOn smtParty ctl (padSource Q R) (padTarget Q R)
      (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) (fsmt P.msgDom).toProtocol := by
  intro A ha; obtain ⟨certA⟩ := ha.1; obtain ⟨B, hB, hbound⟩ := padSimCleanWith_boundedState P h
  exact ⟨compSim (padSimClean P) A, ⟨⟨certA.isPPT_comp_of_replyBounded_boundedState
      (padSimCleanCertificate P h) (padSimCleanWith_isReplyBounded P h) B hB hbound, trivial⟩,
    fun _ _ hz => ⟨hz.1, trivial⟩, fun C Z _ => padSimClean_close P A C Z⟩⟩
/-- `PadScheme.xor` satisfies `PadScheme.Efficient` with `PadScheme.xor.ctGen`
(`BitString.sampleList`) for all `κ` (two parties, static corruption, pull-based backdoors;
#6043, #8377; not ITM UC [Canetti2020]). -/
theorem xorPad_efficient : PadScheme.xor.Efficient PadScheme.xor.ctGen :=
  let hdom := ComputableInPolyTime.unary_eq'
    (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))
    (ComputableInPolyTime.fst encUnary encBits)
  let hxor : PTime (fun x : ℕ × List Bool × List Bool => List.zipWith Bool.xor x.2.1 x.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits :=
    ComputableInPolyTime.bitsZipWithInput Bool.xor (by fun_prop) (by fun_prop)
  { keyDom_poly := hdom, msgDom_poly := hdom, ctDom_poly := hdom, mask_poly := hxor
    unmask_poly := hxor, gen_ppt := isPPTOn_sampleList, gen_dom := PadScheme.xor.ctGen_dom
    dom_length := ⟨Polynomial.X, fun κ w hw => by rcases hw with h | h | h <;>
      (simp only [PadScheme.xor, decide_eq_true_eq] at h; rw [Polynomial.eval_X, h])⟩ }
/-- **Concrete computational UC emulation for the XOR one-time-pad channel** for all `κ`, with zero
distinguishing advantage, no hardness assumption, and unrestricted uniform strict-PPT adversaries
and testers (two parties, static corruption, pull-based backdoors; #6043, #8377; not ITM UC
[Canetti2020]). -/
theorem xorPad_emulatesOn {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn smtParty ctl (padSource Q R) (padTarget Q R)
      (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
      (fsmt PadScheme.xor.msgDom).toProtocol := pad_emulatesOn_exact .xor xorPad_efficient ctl

end Cslib.Crypto.Protocols.UC

end
