/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.Native
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict PPT realization of the native VOLE simulator

The scalar ring and its encoding are fixed before the input. The public-input encoding is supplied
and charged in every callback, along with polynomial-time layout extraction and first-message
preprocessing. Extracted wire counts use unary encoding; gate lists use binary wire indices, with
bounded list lookups even on malformed inputs. Lists, callback state and the full raw view are
charged explicitly. Four fixed callback invocations compose polynomially without a separate
iterative storage-growth assumption.

## Main definitions

* `Native.encGate`, `Native.encInput`, `Native.encShare`, `Native.encView`: full data encodings.

## Main results

* `Native.computableInPolyTime_checkValue`: total polynomial-time list arithmetic.
* `Native.isPPTOn_simulate`: one uniform strict-PPT simulator for all runtime inputs.

The exact-uniform sampler law is used by `Native.receiverView_eq_eval_simulate`; runtime alone
does not imply that law. Conversely, finite uniformity alone does not certify a strict fair-coin
sampler. The tests instantiate both contracts over the two-element field represented by `Bool`.

This is an original runtime realization of the bounded ideal program, not a certificate for
arbitrary higher-order receivers or for a growing family of extension fields.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.VOLE.Native

open Probability Turing.MultiTapeTM

/-- Binary wire indices of a single multiplication gate (`left`, then `right` and `output`). -/
enc_structure encGate : Gate where
  left : encNat, right : encNat, output : encNat

attribute [fun_prop] encGate_left_polyTime encGate_right_polyTime encGate_output_polyTime
  encGate_mk_polyTime

/-- Gate indices are binary; the wire count is unary and every listed gate is charged. -/
enc_structure encInput : Input where
  wires : encUnary, gates : (encList encGate)

attribute [fun_prop] encInput_wires_polyTime encInput_gates_polyTime encInput_mk_polyTime

section Encodings

variable {F Result : Type}

/-- The key and every receiver tag are explicitly encoded. -/
enc_structure encShare (eF : F ↪ List Bool) : Share F where
  key : eF, tags : (encList eF)

attribute [fun_prop] encShare_key_polyTime encShare_tags_polyTime encShare_mk_polyTime

/-- The complete receiver output, including every correction and transmitted weight. -/
enc_structure encView (eF : F ↪ List Bool) (eResult : Result ↪ List Bool) : View F Result where
  share : (encShare eF), corrections : (encList eF), weights : (encList eF),
  reply : (encProd eF eF), result : eResult

attribute [fun_prop] encView_share_polyTime encView_corrections_polyTime
  encView_weights_polyTime encView_reply_polyTime encView_result_polyTime encView_mk_polyTime

end Encodings

variable {F α : Type} [CommRing F] [Finite F]
  {eF : F ↪ List Bool} {input : α ↪ List Bool}

omit [Finite F] in
/-- Weight normalization runs in polynomial time in the unary count and actual list length. -/
theorem computableInPolyTime_weights {count : α → ℕ} {r : α → List F}
    (hcount : ComputableInPolyTime count input encUnary)
    (hr : ComputableInPolyTime r input (encList eF)) :
    ComputableInPolyTime (fun a => weights (count a) (r a)) input (encList eF) := by
  fun_prop [weights]

/-- List summation has fixed-size scalar accumulators. -/
private theorem polyTime_sum
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF) :
    ComputableInPolyTime (List.sum : List F → F) (encList eF) eF := by
  let _ := Fintype.ofFinite F
  have h := ComputableInPolyTime.foldl' (encA := eF) (encL := encList eF)
    (encB := eF) (.id') (.const 0) hadd
    (B := fun _ => Finset.univ.sup (fun x : F => (eF x).length)) (.const _)
    (fun _ _ _ => Finset.le_sup (f := fun x : F => (eF x).length) (Finset.mem_univ _))
  change ComputableInPolyTime (fun xs : List F => xs.sum) (encList eF) eF
  simpa only [List.sum_eq_foldl] using h

/-- All lookups are polynomial in their binary index's encoded length, including indices beyond
the actual lists. Only the semantic bridge imposes valid gate indices. -/
theorem computableInPolyTime_checkValue
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encProd eF eF) eF)
    (hmul : ComputableInPolyTime (fun p : F × F => p.1 * p.2) (encProd eF eF) eF) :
    ComputableInPolyTime (fun p : Input × Share F × List F × List F =>
      checkValue p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encInput (encProd (encShare eF) (encProd (encList eF) (encList eF)))) eF := by
  let e := encProd encInput (encProd (encShare eF) (encProd (encList eF) (encList eF)))
  have hg : ComputableInPolyTime (fun p : Input × Share F × List F × List F => p.1.gates)
      e (encList encGate) := by unfold e; fun_prop
  have hr := computableInPolyTime_weights (eF := eF) (r := fun p => p.2.2.2)
    ((ComputableInPolyTime.length_list encGate).comp hg) (by unfold e; fun_prop)
  have hz := (ComputableInPolyTime.zip encGate eF).comp (hg.prod hr)
  let termFn (p : Input × Share F × List F × List F) (g : Gate × F) : F :=
    let adjusted := fun i => p.2.1.tags.getD i 0 + p.2.2.1.getD i 0 * p.2.1.key
    g.2 * (adjusted g.1.left * adjusted g.1.right - adjusted g.1.output * p.2.1.key)
  have hterm : ComputableInPolyTime (fun p => termFn p.1 p.2)
      (encProd e (encProd encGate eF)) eF := by
    have hlookup (index : ((Input × Share F × List F × List F) × (Gate × F)) → ℕ)
        (hi : ComputableInPolyTime index (encProd e (encProd encGate eF)) encNat) :
        ComputableInPolyTime (fun p => p.1.2.1.tags.getD (index p) 0 +
          p.1.2.2.1.getD (index p) 0 * p.1.2.1.key)
          (encProd e (encProd encGate eF)) eF := by
      have := ComputableInPolyTime.listGetD_binary (encA := eF) 0
        (l := fun p : (Input × Share F × List F × List F) × (Gate × F) => p.1.2.1.tags)
        (by unfold e; realize_ppt) hi
      have := ComputableInPolyTime.listGetD_binary (encA := eF) 0
        (l := fun p : (Input × Share F × List F × List F) × (Gate × F) => p.1.2.2.1)
        (by unfold e; realize_ppt) hi
      realize_ppt [e]
    have := hlookup (fun p => p.2.1.left) (by realize_ppt)
    have := hlookup (fun p => p.2.1.right) (by realize_ppt)
    have := hlookup (fun p => p.2.1.output) (by realize_ppt)
    realize_ppt [termFn, e]
  have hsum := (polyTime_sum hadd).comp (ComputableInPolyTime.mapWithInput (f := termFn) hz hterm)
  exact hadd.comp (hsum.prod (show ComputableInPolyTime
    (fun p : Input × Share F × List F × List F => p.2.1.tags.getD p.1.wires 0) e eF by
      unfold e; realize_ppt))

variable {I First State Result : Type}

/-- A fixed ring's certified sampler and four certified callbacks give one strict fair-coin
machine over the complete encoded input. Layout extraction and first-message preprocessing are
charged, including their output growth; a runtime circuit cannot be hidden in a fixed callback
when invoking this theorem for a varying circuit input. The certificate is total even on malformed
layouts. It assumes no efficient realization of arbitrary strategy trees. -/
theorem isPPTOn_simulate (sample : ProbComp F) (receiver : Receiver F I First State Result)
    (layout : I → Input) (first : I → Share F → List F → First)
    (eInput : I ↪ List Bool) (eFirst : First ↪ List Bool)
    (eState : State ↪ List Bool) (eResult : Result ↪ List Bool)
    (hsample : IsPPTOn encUnit eF (fun _ : Unit => sample))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encProd eF eF) eF)
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encProd eF eF) eF)
    (hmul : ComputableInPolyTime (fun p : F × F => p.1 * p.2) (encProd eF eF) eF)
    (hlayout : ComputableInPolyTime layout eInput encInput)
    (hfirst : ComputableInPolyTime (fun p : I × Share F × List F => first p.1 p.2.1 p.2.2)
      (encProd eInput (encProd (encShare eF) (encList eF))) eFirst)
    (hinit : IsPPTOn (encProd eInput (encShare eF)) eState
      (fun p : I × Share F => receiver.init p.1 p.2))
    (hchallenge : IsPPTOn
      (encProd eInput (encProd (encShare eF) (encProd eState eFirst)))
      (encProd (encList eF) eState)
      (fun p : I × Share F × State × First =>
        receiver.challenge p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hreceive : IsPPTOn
      (encProd eInput (encProd (encShare eF) (encProd eState (encProd eF eF)))) eState
      (fun p : I × Share F × State × (F × F) =>
        receiver.receive p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hterminal : IsPPTOn (encProd eInput (encProd (encShare eF) eState)) eResult
      (fun p : I × Share F × State => receiver.terminal p.1 p.2.1 p.2.2)) :
    IsPPTOn eInput (encView eF eResult) (simulate sample receiver layout first) := by
  have hsamples : IsPPTOn encUnary (encList eF)
      (fun n => OracleComp.replicate n sample) :=
    (hsample.preprocess (ComputableInPolyTime.const ())).replicate .id'
  have hc := computableInPolyTime_checkValue hadd hsub hmul
  have hw : ComputableInPolyTime (fun p : ℕ × List F => weights p.1 p.2)
      (encProd encUnary (encList eF)) (encList eF) :=
    computableInPolyTime_weights (.fst _ _) (.snd _ _)
  have hsample0 : IsPPTOn (encProd eInput encInput) eF (fun _ => sample) :=
    hsample.preprocess (ComputableInPolyTime.const ())
  have hsample1 : IsPPTOn
      (encProd (encProd (encProd (encProd (encProd (encProd (encProd (encProd eInput
        encInput) eF) (encList eF)) (encShare eF)) eState) (encList eF))
        (encProd (encList eF) eState)) (encList eF))
      eF (fun _ => sample) :=
    hsample.preprocess (ComputableInPolyTime.const ())
  clear hsample
  realize_ppt [simulate]

end Cslib.Crypto.Protocols.VOLE.Native
