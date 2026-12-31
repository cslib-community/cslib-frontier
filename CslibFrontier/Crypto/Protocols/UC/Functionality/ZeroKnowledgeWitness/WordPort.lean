/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledgeWitness
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word ports and a strict-PPT certificate for witness-submission zero knowledge

Binary presentation of the backdoor and of the state of `fzk R`, and a strict-PPT certificate for
`fzk R` whenever `R` is decidable in polynomial time. The party port is `zkPartyPort`, shared with
`fzkMembership`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.zkWitnessBackPort`: backdoor word port of `fzk`.
* `Cslib.Crypto.Protocols.UC.zkWitnessStateCodec`: binary presentation of `ZKWitnessState`.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_fzk_pptCertificate`,
  `Cslib.Crypto.Protocols.UC.fzk_isPPT`: strict-PPT certificate for `fzk R`, with its state codec.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

variable {W X : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}

/-- Backdoor word port of `fzk`. Queries: `query` is `[false, false]`, `deliver` is `[false, true]`,
and `corruptProve x w` is `true` followed by the encoded pair. Replies: `none` is `[]` and `some x`
is `true` followed by the encoded statement. -/
@[expose] def zkWitnessBackPort (decX : Decoder encX) (decW : Decoder encW) :
    WordPort (ZKWitnessBackdoor X W) (Option X) :=
  let eqQ : ZKWitnessBackdoor X W ≃ Bool ⊕ (X × W) :=
    ⟨fun | .query => .inl false | .deliver => .inl true | .corruptProve x w => .inr (x, w),
     fun | .inl false => .query | .inl true => .deliver | .inr (x, w) => .corruptProve x w,
     by rintro (_ | _ | _) <;> rfl,
     by rintro ((_ | _) | _) <;> rfl⟩
  { query := eqQ.toEmbedding.trans (encSum encBool (encProd encX encW))
    queryDecoder := (Decoder.sum Decoder.bool (Decoder.pair decX decW)).mapEquiv eqQ
    reply := encSilentOption encX
    replyDecoder := Decoder.option decX }

/-- Tuple presentation of `ZKWitnessState`. -/
@[expose] def zkWitnessStateEquiv (X W : Type) :
    ZKWitnessState X W ≃ Bool × Bool × Option (X × W) where
  toFun s := (s.corrupt0, s.delivered, s.proved)
  invFun := fun (corrupt0, delivered, proved) => { corrupt0, delivered, proved }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of `ZKWitnessState`. -/
abbrev encZKWitnessState (encX : X ↪ List Bool) (encW : W ↪ List Bool) :
    ZKWitnessState X W ↪ List Bool :=
  (zkWitnessStateEquiv X W).toEmbedding.trans
    (encProd encBool (encProd encBool (encSilentOption (encProd encX encW))))

/-- Total polynomial-time decoder for `encZKWitnessState`. -/
@[expose] def zkWitnessStateDecoder (decX : Decoder encX) (decW : Decoder encW) :
    Decoder (encZKWitnessState encX encW) :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.option (Decoder.pair decX decW)))).mapEquiv (zkWitnessStateEquiv X W)

/-- State codec of `fzk`. -/
abbrev zkWitnessStateCodec (decX : Decoder encX) (decW : Decoder encW) :
    WordCodec (ZKWitnessState X W) :=
  WordCodec.ofDecoder (zkWitnessStateDecoder decX decW)

section Certificate

variable (decX : Decoder encX) (decW : Decoder encW) (R : W → X → Prop)
  [∀ w x, Decidable (R w x)]
  (hR : ComputableInPolyTime (fun p : W × X => decide (R p.1 p.2)) (encProd encW encX) encBool)

include hR

/-- A party activation of `fzk R` is strict PPT on encoded requests and states. -/
theorem isPPTOn_fzk_onInput :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (zkPartyPort decX decW) (zkWitnessStateCodec decX decW)
        fun q => (fzk R).onInput q.1 q.2) := by
  let relDec : W → X → Bool := fun w x => decide (R w x)
  let wIn : (Fin 2 × ZKInput X W) × ZKWitnessState X W →
      (Fin 2 × Option (X × W)) × (Bool × Bool × Option (X × W)) := fun ((i, q), s) =>
    ((i, match q with | .query => none | .prove x w => some (x, w)), zkWitnessStateEquiv X W s)
  let wStep : (Fin 2 × Option (X × W)) × (Bool × Bool × Option (X × W)) →
      Option X × (Bool × Bool × Option (X × W)) := fun ((i, q), (c0, del, st)) =>
    if decide (i = 0) then
      q.elim (none, (c0, del, st)) fun (x, w) =>
        (none, (c0, del, if st.isNone && relDec w x then some (x, w) else st))
    else q.elim (if del then st.map Prod.fst else none, (c0, del, st)) fun _ =>
      (none, (c0, del, st))
  have hwIn : ComputableInPolyTime wIn
      (encProd (zkPartyPort decX decW).query (encZKWitnessState encX encW))
      (encProd (encProd (encFinEnum (Fin 2)) (encSilentOption (encProd encX encW)))
        (encProd encBool (encProd encBool (encSilentOption (encProd encX encW))))) :=
    .of_eq fun ((_, q), _) => by cases q <;> rfl
  have hrel : ComputableInPolyTime (fun p : W × X => relDec p.1 p.2) (encProd encW encX) encBool :=
    hR
  have hwStep : ComputableInPolyTime wStep
      (encProd (encProd (encFinEnum (Fin 2)) (encSilentOption (encProd encX encW)))
        (encProd encBool (encProd encBool (encSilentOption (encProd encX encW)))))
      (encProd (encSilentOption encX)
        (encProd encBool (encProd encBool (encSilentOption (encProd encX encW))))) := by
    realize_ppt [wStep]
  refine IdealFunctionality.wordStep_isPPTOn (zkWitnessStateDecoder decX decW)
    (fun p => ((wStep (wIn p)).1.map .verified, (zkWitnessStateEquiv X W).symm (wStep (wIn p)).2))
    (fun q => (fzk R).onInput q.1 q.2) (fun (i, inp) ⟨c0, st, del⟩ => ?_)
    ((hwStep.comp hwIn).of_enc_eq fun p => by
      rcases hw : wStep (wIn p) with ⟨_ | _, _, _, _⟩ <;>
        simp [hw, Function.comp_apply, zkPartyPort, WordPort.party, zkInputPort,
          zkWitnessStateEquiv, encProd])
  by_cases hi : i = 0 <;> cases inp <;> cases st <;> cases del <;>
    simp [fzk, StateT.run, wStep, wIn, zkWitnessStateEquiv, hi, relDec, ZKWitnessState.record] <;>
    split_ifs <;> rfl

/-- A backdoor activation of `fzk R` is strict PPT on encoded requests and states. -/
theorem isPPTOn_fzk_onBackdoor :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (zkWitnessBackPort decX decW) (zkWitnessStateCodec decX decW)
        (fzk R).onBackdoor) := by
  let relDec : W → X → Bool := fun w x => decide (R w x)
  let wIn : ZKWitnessBackdoor X W × ZKWitnessState X W →
      (Bool ⊕ (X × W)) × (Bool × Bool × Option (X × W)) := fun (bq, s) =>
    (match bq with
      | .query => .inl false
      | .deliver => .inl true
      | .corruptProve x w => .inr (x, w), zkWitnessStateEquiv X W s)
  let wBack : (Bool ⊕ (X × W)) × (Bool × Bool × Option (X × W)) →
      Option X × (Bool × Bool × Option (X × W)) := fun (bq, (c0, del, st)) =>
    bq.elim (fun d => if d then (none, (c0, if st.isSome then true else del, st))
        else (st.map Prod.fst, (c0, del, st)))
      fun (x, w) => (none, (c0, del, if c0 && st.isNone && relDec w x then some (x, w) else st))
  have hwIn : ComputableInPolyTime wIn
      (encProd (zkWitnessBackPort decX decW).query (encZKWitnessState encX encW))
      (encProd (encSum encBool (encProd encX encW))
        (encProd encBool (encProd encBool (encSilentOption (encProd encX encW))))) :=
    .of_eq fun (bq, _) => by cases bq <;> rfl
  have hrel : ComputableInPolyTime (fun p : W × X => relDec p.1 p.2) (encProd encW encX) encBool :=
    hR
  have hwBack : ComputableInPolyTime wBack
      (encProd (encSum encBool (encProd encX encW))
        (encProd encBool (encProd encBool (encSilentOption (encProd encX encW)))))
      (encProd (encSilentOption encX)
        (encProd encBool (encProd encBool (encSilentOption (encProd encX encW))))) := by
    realize_ppt [wBack]
  refine IdealFunctionality.wordStep_isPPTOn (zkWitnessStateDecoder decX decW)
    (fun p => ((wBack (wIn p)).1, (zkWitnessStateEquiv X W).symm (wBack (wIn p)).2))
    (fzk R).onBackdoor (fun bq ⟨c0, st, del⟩ => ?_)
    ((hwBack.comp hwIn).of_enc_eq fun p => by
      rcases hw : wBack (wIn p) with ⟨_ | _, _, _, _⟩ <;>
        simp [hw, Function.comp_apply, zkWitnessBackPort, zkWitnessStateEquiv, encProd])
  cases bq <;> cases c0 <;> cases st <;> cases del <;>
    simp [fzk, StateT.run, wBack, wIn, zkWitnessStateEquiv, relDec, ZKWitnessState.record] <;>
    split_ifs <;> rfl

omit hR in
private theorem record_length_le (x : X) (w : W) (s : ZKWitnessState X W) :
    (encZKWitnessState encX encW (s.record R x w)).length ≤
      (encZKWitnessState encX encW s).length + 1 + (encProd encX encW (x, w)).length := by
  unfold ZKWitnessState.record
  split_ifs with h
  · have hnone : s.proved = none := Option.isNone_iff_eq_none.mp h.1
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, zkWitnessStateEquiv,
      Equiv.coe_fn_mk, hnone]
    enc_len
  · omega

/-- Strict-PPT certificate for `fzk R` when `R` is decidable in polynomial time. Its state codec is
`zkWitnessStateCodec decX decW`. -/
theorem exists_fzk_pptCertificate :
    ∃ cert : IdealFunctionality.PPTCertificate (fzk R) (zkPartyPort decX decW)
      (zkWitnessBackPort decX decW), cert.stateCodec = zkWitnessStateCodec decX decW := by
  let party := zkPartyPort decX decW
  let back := zkWitnessBackPort decX decW
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) =>
        ({ corrupt0 := decide ((0 : Fin 2) ∈ p.2) } : ZKWitnessState X W))
      (encProd encUnary (encFinite (Finset (Fin 2)))) (encZKWitnessState encX encW) :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin 2)))
      (encOut := encZKWitnessState encX encW) fun C =>
        ({ corrupt0 := decide ((0 : Fin 2) ∈ C) } : ZKWitnessState X W)).comp (by realize_ppt)
  refine ⟨{
    stateCodec := zkWitnessStateCodec decX decW
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := isPPTOn_fzk_onInput decX decW R hR
    onBackdoor := isPPTOn_fzk_onBackdoor decX decW R hR
    normalize := (zkWitnessStateDecoder decX decW).computableInPolyTime.encoding_comp
    growth := fun req => (party.query (party.queryDecoder.decode req)).length +
      (back.query (back.queryDecoder.decode req)).length + 1
    growth_poly := (party.queryDecoder.computableInPolyTime.polyBounded_length.add
      back.queryDecoder.computableInPolyTime.polyBounded_length).add (.const 1)
    preserve_onInput := fun req (s : ZKWitnessState X W) res hres => by
      change (encZKWitnessState encX encW res.2).length ≤ (encZKWitnessState encX encW s).length + _
      generalize party.queryDecoder.decode req = q at hres ⊢
      rcases q with ⟨i, ⟨x, w⟩ | _⟩ <;> dsimp only [fzk, StateT.run] at hres <;>
        supp_cases hres [ProbComp.eval_pure]
      · have hq : (encProd encX encW (x, w)).length ≤ (party.query (i, .prove x w)).length := by
          enc_len [party, zkPartyPort, WordPort.party, zkInputPort,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
        split_ifs
        · exact (record_length_le R x w s).trans (by omega)
        · exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    preserve_onBackdoor := fun req (s : ZKWitnessState X W) res hres => by
      change (encZKWitnessState encX encW res.2).length ≤ (encZKWitnessState encX encW s).length + _
      generalize back.queryDecoder.decode req = q at hres ⊢
      rcases q with _ | ⟨x, w⟩ | _ <;> dsimp only [fzk, StateT.run] at hres <;>
        supp_cases hres [ProbComp.eval_pure]
      · exact Nat.le_add_right _ _
      · have hq : (encProd encX encW (x, w)).length ≤ (back.query (.corruptProve x w)).length := by
          enc_len [back, zkWitnessBackPort, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Equiv.coe_fn_mk]
        split_ifs
        · exact (record_length_le R x w s).trans (by omega)
        · exact Nat.le_add_right _ _
      · refine le_trans (le_of_eq ?_) (Nat.le_add_right _ _)
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, zkWitnessStateEquiv,
          Equiv.coe_fn_mk]
        enc_len }, rfl⟩

/-- `fzk R` is strict PPT when `R` is decidable in polynomial time. -/
theorem fzk_isPPT :
    (fzk R).IsPPT (zkPartyPort decX decW) (zkWitnessBackPort decX decW) :=
  let ⟨cert, _⟩ := exists_fzk_pptCertificate decX decW R hR
  ⟨cert⟩

end Certificate

end Cslib.Crypto.Protocols.UC
