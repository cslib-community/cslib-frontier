/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.NA.Basic
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Tactic.PolyTime

/-!
# Succinctly Represented Nondeterministic Finite Automata

This module defines succinctly represented nondeterministic finite automata (`SuccinctNFA`), whose
state space `BitString stateWidth` (size `2 ^ stateWidth`) and alphabet `BitString symWidth` (size
`2 ^ symWidth`) are specified implicitly by single-output De Morgan Boolean circuits
(`Cslib.Circuits.Circuit`) for initial states, accepting states, and transitions, bridged to
upstream `Cslib.Automata.NA.FinAcc` and `Cslib.Automata.Acceptor.language`.

This representation follows the circuit-succinct input paradigm introduced for graphs by
[GalperinWigderson1983] (see also [Papadimitriou94] for background on succinct encodings):

1. **Encoding and polynomial-time circuit evaluation** (`encSuccinctNFA`, `evalInitList`,
   `evalAcceptList`, `evalTransLists`): unary widths and binary De Morgan circuit codes, with
   polynomial-time projections, constructors, and consistently right-zero-padded list evaluators.
2. **Automaton semantics and non-emptiness** (`toNA`, `language`, `SuccinctNFANonempty`): bridges a
   `SuccinctNFA` to upstream `Cslib.Automata.NA.FinAcc` and defines `SuccinctNFANonempty` as
   non-emptiness of `Acceptor.language M.toNA`.

## Main definitions

* `Cslib.Automata.SuccinctNFA`: a succinct NFA over `BitString stateWidth` states and
  `BitString symWidth` symbols specified by three single-output De Morgan Boolean circuits.
* `Cslib.Automata.SuccinctNFA.encSuccinctNFATuple`, `Cslib.Automata.SuccinctNFA.encSuccinctNFA`:
  canonical binary encoding (unary widths and binary De Morgan circuit codes).
* `Cslib.Automata.SuccinctNFA.toNA`: the corresponding upstream `Cslib.Automata.NA.FinAcc`.
* `Cslib.Automata.SuccinctNFA.language`: recognized language `Acceptor.language M.toNA`.
* `Cslib.Automata.SuccinctNFA.SuccinctNFANonempty`: the language of succinct NFAs with non-empty
  recognized language.

## References

* [H. Galperin, A. Wigderson, *Succinct Representations of Graphs*][GalperinWigderson1983]
  (background on circuit-succinct representations)
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
  (background on succinct encodings and `PSPACE`)
-/

public section

namespace Cslib.Automata

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- A **succinctly represented nondeterministic finite automaton** with state bit-width
`stateWidth` (state space `BitString stateWidth` of cardinality `2 ^ stateWidth`) and symbol
bit-width `symWidth` (alphabet `BitString symWidth`), specified by single-output De Morgan Boolean
circuits for initial states, accepting states, and transitions. -/
@[ext]
structure SuccinctNFA where
  /-- Bit-width of state descriptions (`BitString stateWidth`). -/
  stateWidth : ℕ
  /-- Bit-width of alphabet symbols (`BitString symWidth`). -/
  symWidth : ℕ
  /-- Single-output De Morgan circuit recognizing initial states. -/
  init : Circuit signature stateWidth 1
  /-- Single-output De Morgan circuit recognizing accepting states. -/
  accept : Circuit signature stateWidth 1
  /-- Single-output De Morgan circuit recognizing transitions `(q, a, q')`. -/
  trans : Circuit signature (stateWidth + symWidth + stateWidth) 1

namespace SuccinctNFA

/-! ### Encoding and polynomial-time projections -/

/-- Underlying tuple `(stateWidth, symWidth, init.code, accept.code, trans.code)`. -/
@[expose] def toTuple (M : SuccinctNFA) :
    ℕ × ℕ × CircuitCode × CircuitCode × CircuitCode :=
  (M.stateWidth, M.symWidth, M.init.code, M.accept.code, M.trans.code)

/-- Framed right-associated tuple encoding for `SuccinctNFA`: `stateWidth` and `symWidth` in unary
followed by the three De Morgan circuit codes `init.code`, `accept.code`, `trans.code` in binary
(`encCode`). -/
abbrev encSuccinctNFATuple :
    (ℕ × ℕ × CircuitCode × CircuitCode × CircuitCode) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encCode (encProd encCode encCode)))

/-- Canonical binary encoding of `SuccinctNFA` via `encSuccinctNFATuple` (`stateWidth` and
`symWidth` in unary; `init`, `accept`, `trans` circuit codes via `encCode`). -/
@[expose] def encSuccinctNFA : SuccinctNFA ↪ List Bool :=
  ⟨fun M => encSuccinctNFATuple M.toTuple, by
    rintro ⟨sw₁, aw₁, i₁, f₁, t₁⟩ ⟨sw₂, aw₂, i₂, f₂, t₂⟩ h
    have h' := encSuccinctNFATuple.injective h
    simp only [toTuple, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, hi, hf, ht⟩ := h'
    rw [Circuit.code_injective hi, Circuit.code_injective hf, Circuit.code_injective ht]⟩

@[simp]
theorem encSuccinctNFA_apply (M : SuccinctNFA) :
    encSuccinctNFA M = encSuccinctNFATuple M.toTuple :=
  rfl

private theorem computableInPolyTime_toTuple :
    ComputableInPolyTime toTuple encSuccinctNFA encSuccinctNFATuple :=
  of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_stateWidth :
    ComputableInPolyTime stateWidth encSuccinctNFA encUnary :=
  computableInPolyTime_toTuple.fst'

@[fun_prop]
theorem computableInPolyTime_symWidth :
    ComputableInPolyTime symWidth encSuccinctNFA encUnary :=
  computableInPolyTime_toTuple.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_initCircuit :
    ComputableInPolyTime
      (fun M : SuccinctNFA => (⟨M.stateWidth, M.init⟩ : Σ n, Circuit signature n 1))
      encSuccinctNFA (encCircuit 1) := by
  have hto := computableInPolyTime_toTuple
  have hpair : ComputableInPolyTime
      (fun M : SuccinctNFA => (M.stateWidth, M.toTuple.2.2.1))
      encSuccinctNFA (encProd encUnary encCode) := by
    polytime
  exact hpair.of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_acceptCircuit :
    ComputableInPolyTime
      (fun M : SuccinctNFA => (⟨M.stateWidth, M.accept⟩ : Σ n, Circuit signature n 1))
      encSuccinctNFA (encCircuit 1) := by
  have hto := computableInPolyTime_toTuple
  have hpair : ComputableInPolyTime
      (fun M : SuccinctNFA => (M.stateWidth, M.toTuple.2.2.2.1))
      encSuccinctNFA (encProd encUnary encCode) := by
    polytime
  exact hpair.of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_transCircuit :
    ComputableInPolyTime
      (fun M : SuccinctNFA =>
        (⟨M.stateWidth + M.symWidth + M.stateWidth, M.trans⟩ : Σ n, Circuit signature n 1))
      encSuccinctNFA (encCircuit 1) := by
  have hto := computableInPolyTime_toTuple
  have hpair : ComputableInPolyTime
      (fun M : SuccinctNFA => (M.stateWidth + M.symWidth + M.stateWidth, M.toTuple.2.2.2.2))
      encSuccinctNFA (encProd encUnary encCode) := by
    polytime
  exact hpair.of_enc_eq fun _ => rfl

/-- Construct a `SuccinctNFA` in polynomial time from computed unary widths and circuit codes. -/
theorem computableInPolyTime_mk {α : Type} {encIn : α ↪ List Bool}
    {sw aw : α → ℕ}
    {ic : (a : α) → Circuit signature (sw a) 1}
    {fc : (a : α) → Circuit signature (sw a) 1}
    {tc : (a : α) → Circuit signature (sw a + aw a + sw a) 1}
    (hsw : ComputableInPolyTime sw encIn encUnary)
    (haw : ComputableInPolyTime aw encIn encUnary)
    (hic : ComputableInPolyTime (fun a => (ic a).code) encIn encCode)
    (hfc : ComputableInPolyTime (fun a => (fc a).code) encIn encCode)
    (htc : ComputableInPolyTime (fun a => (tc a).code) encIn encCode) :
    ComputableInPolyTime (fun a => SuccinctNFA.mk (sw a) (aw a) (ic a) (fc a) (tc a))
      encIn encSuccinctNFA := by
  have htuple : ComputableInPolyTime
      (fun a => (sw a, aw a, (ic a).code, (fc a).code, (tc a).code))
      encIn encSuccinctNFATuple := by
    polytime
  exact htuple.of_enc_eq fun _ => rfl

/-! ### Upstream `NA.FinAcc` semantics and non-emptiness -/

/-- State `q` is initial in `M`. -/
@[expose] def IsInitial (M : SuccinctNFA) (q : BitString M.stateWidth) : Prop :=
  M.init.eval interpretation q 0 = true

/-- State `q` is accepting in `M`. -/
@[expose] def IsAccepting (M : SuccinctNFA) (q : BitString M.stateWidth) : Prop :=
  M.accept.eval interpretation q 0 = true

/-- Pack `(q, a, q')` into a single `BitString (sw + aw + sw)`. -/
@[expose] def packTransInput {sw aw : ℕ} (q : BitString sw) (a : BitString aw)
    (q' : BitString sw) : BitString (sw + aw + sw) :=
  Fin.append (Fin.append q a) q'

/-- Transition `(q, a, q')` holds in `M`. -/
@[expose] def HasTrans (M : SuccinctNFA) (q : BitString M.stateWidth) (a : BitString M.symWidth)
    (q' : BitString M.stateWidth) : Prop :=
  M.trans.eval interpretation (packTransInput q a q') 0 = true

/-- Upstream `Cslib.Automata.NA.FinAcc` realized by `M` on state space `BitString M.stateWidth`
and alphabet `BitString M.symWidth`. -/
@[expose] def toNA (M : SuccinctNFA) :
    NA.FinAcc (BitString M.stateWidth) (BitString M.symWidth) where
  Tr q a q' := M.HasTrans q a q'
  start := {q | M.IsInitial q}
  accept := {q | M.IsAccepting q}

/-- Language `L(M)` recognized by `M`, defined via upstream `Acceptor.language M.toNA`. -/
@[expose] def language (M : SuccinctNFA) : Language (BitString M.symWidth) :=
  Acceptor.language M.toNA

/-- **Succinct NFA non-emptiness**: the set of `SuccinctNFA`s recognizing at least one word. -/
@[expose] def SuccinctNFANonempty : Set SuccinctNFA :=
  {M | M.language.Nonempty}

/-! ### List-based circuit evaluators -/

theorem ofFn_packTransInput {sw aw : ℕ} (q : BitString sw) (a : BitString aw)
    (q' : BitString sw) :
    List.ofFn (packTransInput q a q') = List.ofFn q ++ List.ofFn a ++ List.ofFn q' := by
  simp only [packTransInput, List.ofFn_fin_append]

/-- Evaluate `M.init` on the first `M.stateWidth` bits of `u` (right-padded with `false`). -/
@[expose] def evalInitList (M : SuccinctNFA) (u : List Bool) : Bool :=
  M.init.eval interpretation (BitString.ofList M.stateWidth u) 0

/-- Evaluate `M.accept` on the first `M.stateWidth` bits of `u` (right-padded with `false`). -/
@[expose] def evalAcceptList (M : SuccinctNFA) (u : List Bool) : Bool :=
  M.accept.eval interpretation (BitString.ofList M.stateWidth u) 0

/-- Evaluate `M.trans` on `(q, a, q')` given as bit lists, each independently truncated or
right-padded with `false` to `M.stateWidth`, `M.symWidth`, and `M.stateWidth` bits. -/
@[expose] def evalTransLists (M : SuccinctNFA) (q a q' : List Bool) : Bool :=
  M.trans.eval interpretation
    (packTransInput (BitString.ofList M.stateWidth q) (BitString.ofList M.symWidth a)
      (BitString.ofList M.stateWidth q')) 0

theorem evalInitList_ofFn (M : SuccinctNFA) (q : BitString M.stateWidth) :
    evalInitList M (List.ofFn q) = M.init.eval interpretation q 0 := by
  rw [evalInitList, BitString.ofList_ofFn]

theorem evalAcceptList_ofFn (M : SuccinctNFA) (q : BitString M.stateWidth) :
    evalAcceptList M (List.ofFn q) = M.accept.eval interpretation q 0 := by
  rw [evalAcceptList, BitString.ofList_ofFn]

theorem evalTransLists_ofFn (M : SuccinctNFA) (q : BitString M.stateWidth)
    (a : BitString M.symWidth) (q' : BitString M.stateWidth) :
    evalTransLists M (List.ofFn q) (List.ofFn a) (List.ofFn q') =
      M.trans.eval interpretation (packTransInput q a q') 0 := by
  simp only [evalTransLists, BitString.ofList_ofFn]

@[fun_prop]
theorem computableInPolyTime_evalInitList {α : Type} {encIn : α ↪ List Bool}
    {m : α → SuccinctNFA} {u : α → List Bool}
    (hm : ComputableInPolyTime m encIn encSuccinctNFA)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x => evalInitList (m x) (u x)) encIn encBool := by
  unfold evalInitList
  exact computableInPolyTime_evalCircuit (computableInPolyTime_initCircuit.comp hm) hu

@[fun_prop]
theorem computableInPolyTime_evalAcceptList {α : Type} {encIn : α ↪ List Bool}
    {m : α → SuccinctNFA} {u : α → List Bool}
    (hm : ComputableInPolyTime m encIn encSuccinctNFA)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x => evalAcceptList (m x) (u x)) encIn encBool := by
  unfold evalAcceptList
  exact computableInPolyTime_evalCircuit (computableInPolyTime_acceptCircuit.comp hm) hu

@[fun_prop]
theorem computableInPolyTime_evalTransLists {α : Type} {encIn : α ↪ List Bool}
    {m : α → SuccinctNFA} {q a q' : α → List Bool}
    (hm : ComputableInPolyTime m encIn encSuccinctNFA)
    (hq : ComputableInPolyTime q encIn encBits)
    (ha : ComputableInPolyTime a encIn encBits)
    (hq' : ComputableInPolyTime q' encIn encBits) :
    ComputableInPolyTime (fun x => evalTransLists (m x) (q x) (a x) (q' x)) encIn encBool := by
  have hpack : ComputableInPolyTime
      (fun x => (q x ++ List.replicate (m x).stateWidth false).take (m x).stateWidth ++
        (a x ++ List.replicate (m x).symWidth false).take (m x).symWidth ++
        (q' x ++ List.replicate (m x).stateWidth false).take (m x).stateWidth)
      encIn encBits := by
    polytime
  have hcc := computableInPolyTime_evalCircuit (computableInPolyTime_transCircuit.comp hm) hpack
  exact hcc.of_enc_eq fun x => congrArg encBool <| by
    simp only [evalTransLists, ← BitString.ofFn_ofList_eq_take, ← ofFn_packTransInput,
      BitString.ofList_ofFn, Function.comp_apply]

end SuccinctNFA

end Cslib.Automata
