/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Card

/-!
# Succinctly Represented Nondeterministic Finite Automata

This module defines succinctly represented nondeterministic finite automata (`SuccinctNFA`), whose
state space `BitString stateWidth` (size `2 ^ stateWidth`) and alphabet `BitString symWidth` (size
`2 ^ symWidth`) are specified implicitly by single-output De Morgan Boolean circuits
(`Cslib.Circuits.Circuit`) for initial states, accepting states, and transitions
([GalperinWigderson1983], [Papadimitriou94]):

1. **Encoding and polynomial-time circuit evaluation** (`encSuccinctNFA`, `evalInitList`,
   `evalAcceptList`, `evalTransLists`): unary widths and binary De Morgan circuit codes, with
   polynomial-time projections and evaluators.
2. **Fooling-set state-width lower bound (`card_foolingSet_le_two_pow`)**: any fooling set `S` for
   `M.language` satisfies `S.card ≤ 2 ^ M.stateWidth`.
3. **Polynomial-time closure under intersection and union (`inter`, `union`)**: product and
   tagged-disjoint-sum constructions recognizing `M₁.language ∩ M₂.language` and
   `M₁.language ∪ M₂.language`.

`PSPACE`-completeness of `SuccinctNFANonempty` is proved in
`CslibFrontier.Computability.Automata.SuccinctNFA.Complexity`.

## Main definitions

* `Cslib.Automata.SuccinctNFA`: succinctly represented NFA over `BitString stateWidth` and
  `BitString symWidth` via De Morgan circuits `init`, `accept`, and `trans`.
* `Cslib.Automata.SuccinctNFA.encSuccinctNFATuple`, `Cslib.Automata.SuccinctNFA.encSuccinctNFA`:
  binary encoding of `SuccinctNFA` (widths in unary, circuit codes in binary).
* `Cslib.Automata.SuccinctNFA.IsInitial`, `Cslib.Automata.SuccinctNFA.IsAccepting`,
  `Cslib.Automata.SuccinctNFA.HasTrans`, `Cslib.Automata.SuccinctNFA.RunFrom`,
  `Cslib.Automata.SuccinctNFA.AcceptsWord`, `Cslib.Automata.SuccinctNFA.language`: run and
  language semantics.
* `Cslib.Automata.SuccinctNFA.SuccinctNFANonempty`: the non-emptiness decision problem.
* `Cslib.Automata.SuccinctNFA.inter`, `Cslib.Automata.SuccinctNFA.union`: product and tagged-sum
  constructions.

## Main results

* `Cslib.Automata.SuccinctNFA.exists_paramCircuit`: polynomial-time compilation of parameterized
  fixed-width Boolean predicates into De Morgan circuits via
  `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`.
* `Cslib.Automata.SuccinctNFA.card_foolingSet_le_two_pow`: fooling-set lower bound
  `S.card ≤ 2 ^ M.stateWidth`.
* `Cslib.Automata.SuccinctNFA.computableInPolyTime_inter`,
  `Cslib.Automata.SuccinctNFA.acceptsWord_inter_iff`: polynomial-time intersection closure.
* `Cslib.Automata.SuccinctNFA.computableInPolyTime_union`,
  `Cslib.Automata.SuccinctNFA.acceptsWord_union_iff`: polynomial-time union closure.

## References

* [H. Galperin and A. Wigderson, *Succinct representations of graphs*][GalperinWigderson1983]
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
-/

public section

namespace Cslib.Automata

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-- A succinctly represented nondeterministic finite automaton (`SuccinctNFA`) with state bit-width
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

theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨sw₁, aw₁, i₁, f₁, t₁⟩ ⟨sw₂, aw₂, i₂, f₂, t₂⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hi, hf, ht⟩ := h
  rw [Circuit.code_injective hi, Circuit.code_injective hf, Circuit.code_injective ht]

/-- Framed right-associated tuple encoding for `SuccinctNFA`: `stateWidth` and `symWidth` in unary
followed by the three De Morgan circuit codes `init.code`, `accept.code`, `trans.code` in binary
(`encCode`). -/
abbrev encSuccinctNFATuple :
    (ℕ × ℕ × CircuitCode × CircuitCode × CircuitCode) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encCode (encProd encCode encCode)))

/-- Canonical binary encoding of `SuccinctNFA` via `encSuccinctNFATuple` (`stateWidth` and
`symWidth` in unary; `init`, `accept`, `trans` circuit codes via `encCode`). -/
@[expose] def encSuccinctNFA : SuccinctNFA ↪ List Bool :=
  ⟨fun M => encSuccinctNFATuple M.toTuple,
   fun _ _ h => toTuple_injective (encSuccinctNFATuple.injective h)⟩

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

/-- Uniform polynomial-time compilation of a parameterized Boolean predicate on `{0, 1} ^ (w p)`
into single-output De Morgan Boolean circuits. -/
theorem exists_paramCircuit {π : Type} {encP : π ↪ List Bool}
    {w : π → ℕ} (hw : ComputableInPolyTime w encP encUnary)
    {f : π × List Bool → Bool} (hf : ComputableInPolyTime f (encProd encP encBits) encBool) :
    ∃ C : (p : π) → Circuit signature (w p) 1,
      ComputableInPolyTime (fun p => (C p).code) encP encCode ∧
      ∀ (p : π) (x : BitString (w p)),
        (C p).eval interpretation x 0 = f (p, List.ofFn x) := by
  have hF : ComputableInPolyTime (fun q : π × List Bool => [f q])
      (encProd encP encBits) encBits := by
    polytime
  obtain ⟨C, hcode, hsem⟩ := CircuitValue.exists_uniformCircuitFamily hw (const 1) hF
  exact ⟨C, hcode, fun p x => hsem p x 0⟩

/-! ### Run semantics, language, and fooling-set lower bound -/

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

/-- Inductive run predicate `RunFrom M q w q'`: `M` transitions from `q` to `q'` along the symbol
sequence `w : List (BitString M.symWidth)`. -/
inductive RunFrom (M : SuccinctNFA) :
    BitString M.stateWidth → List (BitString M.symWidth) → BitString M.stateWidth → Prop where
  | nil (q : BitString M.stateWidth) : RunFrom M q [] q
  | cons {q q₁ q₂ : BitString M.stateWidth} {a : BitString M.symWidth}
      {w : List (BitString M.symWidth)}
      (ht : M.HasTrans q a q₁) (hrest : RunFrom M q₁ w q₂) :
      RunFrom M q (a :: w) q₂

theorem runFrom_nil_iff {M : SuccinctNFA} {q q' : BitString M.stateWidth} :
    M.RunFrom q [] q' ↔ q = q' :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil q⟩

theorem runFrom_cons_iff {M : SuccinctNFA} {q q' : BitString M.stateWidth}
    {a : BitString M.symWidth} {w : List (BitString M.symWidth)} :
    M.RunFrom q (a :: w) q' ↔
      ∃ q₁ : BitString M.stateWidth, M.HasTrans q a q₁ ∧ M.RunFrom q₁ w q' :=
  ⟨fun h => by cases h with | cons ht hr => exact ⟨_, ht, hr⟩,
   fun ⟨_, ht, hr⟩ => .cons ht hr⟩

theorem RunFrom.append {M : SuccinctNFA} {q₀ q₁ q₂ : BitString M.stateWidth}
    {u v : List (BitString M.symWidth)}
    (hu : M.RunFrom q₀ u q₁) (hv : M.RunFrom q₁ v q₂) :
    M.RunFrom q₀ (u ++ v) q₂ := by
  induction hu with
  | nil _ => exact hv
  | cons ht _ ih => exact .cons ht (ih hv)

theorem RunFrom.split {M : SuccinctNFA} {q₀ q₂ : BitString M.stateWidth}
    {u v : List (BitString M.symWidth)} (h : M.RunFrom q₀ (u ++ v) q₂) :
    ∃ q₁ : BitString M.stateWidth, M.RunFrom q₀ u q₁ ∧ M.RunFrom q₁ v q₂ := by
  induction u generalizing q₀ with
  | nil => exact ⟨q₀, .nil q₀, h⟩
  | cons a u ih =>
    cases h with
    | cons ht hrest =>
      obtain ⟨q₁, hu, hv⟩ := ih hrest
      exact ⟨q₁, .cons ht hu, hv⟩

/-- `M` accepts word `w` if there exist an initial state `q₀` and an accepting state `qf` with a
run `RunFrom M q₀ w qf`. -/
@[expose] def AcceptsWord (M : SuccinctNFA) (w : List (BitString M.symWidth)) : Prop :=
  ∃ q₀ qf : BitString M.stateWidth, M.IsInitial q₀ ∧ M.RunFrom q₀ w qf ∧ M.IsAccepting qf

/-- Language `L(M)` recognized by `M`. -/
@[expose] def language (M : SuccinctNFA) : Set (List (BitString M.symWidth)) :=
  {w | M.AcceptsWord w}

/-- **Succinct NFA non-emptiness**: the set of `SuccinctNFA`s recognizing at least one word. -/
@[expose] def SuccinctNFANonempty : Set SuccinctNFA :=
  {M | M.language.Nonempty}

/-- **Fooling-set lower bound on succinct NFA state width**: if `S` is a finite set of word pairs
`(u, v)` such that `u ++ v ∈ M.language` for every `(u, v) ∈ S` and for any two distinct pairs
`p ≠ r` in `S`, either `p.1 ++ r.2 ∉ M.language` or `r.1 ++ p.2 ∉ M.language`, then
`S.card ≤ 2 ^ M.stateWidth`. -/
theorem card_foolingSet_le_two_pow (M : SuccinctNFA)
    (S : Finset (List (BitString M.symWidth) × List (BitString M.symWidth)))
    (hmem : ∀ p ∈ S, p.1 ++ p.2 ∈ M.language)
    (hfool : ∀ p ∈ S, ∀ r ∈ S, p ≠ r →
      p.1 ++ r.2 ∉ M.language ∨ r.1 ++ p.2 ∉ M.language) :
    S.card ≤ 2 ^ M.stateWidth := by
  classical
  have hex : ∀ p : S, ∃ q : BitString M.stateWidth,
      (∃ q₀, M.IsInitial q₀ ∧ M.RunFrom q₀ p.val.fst q) ∧
      (∃ qf, M.RunFrom q p.val.snd qf ∧ M.IsAccepting qf) := by
    rintro ⟨⟨u, v⟩, hp⟩
    obtain ⟨q₀, qf, hinit, hrun, hacc⟩ := hmem (u, v) hp
    obtain ⟨q, hu, hv⟩ := hrun.split
    exact ⟨q, ⟨q₀, hinit, hu⟩, ⟨qf, hv, hacc⟩⟩
  choose midState hmid using hex
  have hinj : Function.Injective midState := by
    rintro ⟨p, hp⟩ ⟨r, hr⟩ heq
    by_contra hne
    have hpr : p ≠ r := fun h => hne (Subtype.ext h)
    obtain ⟨⟨q₀p, hip, hup⟩, ⟨qfp, hvp, hap⟩⟩ := hmid ⟨p, hp⟩
    obtain ⟨⟨q₀r, hir, hur⟩, ⟨qfr, hvr, har⟩⟩ := hmid ⟨r, hr⟩
    have hcross₁ : p.1 ++ r.2 ∈ M.language :=
      ⟨q₀p, qfr, hip, hup.append (heq ▸ hvr), har⟩
    have hcross₂ : r.1 ++ p.2 ∈ M.language :=
      ⟨q₀r, qfp, hir, hur.append (heq.symm ▸ hvp), hap⟩
    rcases hfool p hp r hr hpr with h1 | h2
    · exact h1 hcross₁
    · exact h2 hcross₂
  have hcard := Fintype.card_le_of_injective midState hinj
  simpa only [Fintype.card_coe, BitString, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool] using hcard

/-! ### List-based circuit evaluators -/

theorem ofFn_packTransInput {sw aw : ℕ} (q : BitString sw) (a : BitString aw)
    (q' : BitString sw) :
    List.ofFn (packTransInput q a q') = List.ofFn q ++ List.ofFn a ++ List.ofFn q' := by
  simp only [packTransInput, List.ofFn_fin_append]

/-- Evaluate `M.init` on the first `M.stateWidth` bits of `u` (padded with `false`). -/
@[expose] def evalInitList (M : SuccinctNFA) (u : List Bool) : Bool :=
  M.init.eval interpretation (BitString.ofList M.stateWidth u) 0

/-- Evaluate `M.accept` on the first `M.stateWidth` bits of `u` (padded with `false`). -/
@[expose] def evalAcceptList (M : SuccinctNFA) (u : List Bool) : Bool :=
  M.accept.eval interpretation (BitString.ofList M.stateWidth u) 0

/-- Evaluate `M.trans` on `(q, a, q')` given as bit lists. -/
@[expose] def evalTransLists (M : SuccinctNFA) (q a q' : List Bool) : Bool :=
  M.trans.eval interpretation
    (BitString.ofList (M.stateWidth + M.symWidth + M.stateWidth)
      (q.take M.stateWidth ++ a.take M.symWidth ++ q'.take M.stateWidth)) 0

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
  unfold evalTransLists
  rw [List.take_of_length_le (Nat.le_of_eq List.length_ofFn),
    List.take_of_length_le (Nat.le_of_eq List.length_ofFn),
    List.take_of_length_le (Nat.le_of_eq List.length_ofFn),
    ← ofFn_packTransInput, BitString.ofList_ofFn]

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
  unfold evalTransLists
  have hpack : ComputableInPolyTime
      (fun x => (q x).take (m x).stateWidth ++ (a x).take (m x).symWidth ++
        (q' x).take (m x).stateWidth) encIn encBits := by
    polytime
  exact computableInPolyTime_evalCircuit (computableInPolyTime_transCircuit.comp hm) hpack

/-! ### Polynomial-time closure under intersection -/

private def interInitPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  evalInitList p.1.1 (p.2.take p.1.1.stateWidth) &&
    evalInitList p.1.2 (p.2.drop p.1.1.stateWidth)

private def interAcceptPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  evalAcceptList p.1.1 (p.2.take p.1.1.stateWidth) &&
    evalAcceptList p.1.2 (p.2.drop p.1.1.stateWidth)

private def interTransPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  let sw₁ := p.1.1.stateWidth
  let sw := sw₁ + p.1.2.stateWidth
  let q := p.2.take sw
  let a := (p.2.drop sw).take p.1.1.symWidth
  let q' := p.2.drop (sw + p.1.1.symWidth)
  evalTransLists p.1.1 (q.take sw₁) a (q'.take sw₁) &&
    evalTransLists p.1.2 (q.drop sw₁) a (q'.drop sw₁)

private theorem exists_inter_circuits :
    ∃ (Ci Ca : (p : SuccinctNFA × SuccinctNFA) →
      Circuit signature (p.1.stateWidth + p.2.stateWidth) 1)
      (Ct : (p : SuccinctNFA × SuccinctNFA) →
        Circuit signature
          ((p.1.stateWidth + p.2.stateWidth) + p.1.symWidth +
            (p.1.stateWidth + p.2.stateWidth)) 1),
      ComputableInPolyTime (fun p => (Ci p).code)
        (encProd encSuccinctNFA encSuccinctNFA) encCode ∧
      ComputableInPolyTime (fun p => (Ca p).code)
        (encProd encSuccinctNFA encSuccinctNFA) encCode ∧
      ComputableInPolyTime (fun p => (Ct p).code)
        (encProd encSuccinctNFA encSuccinctNFA) encCode ∧
      (∀ p x, (Ci p).eval interpretation x 0 = interInitPred (p, List.ofFn x)) ∧
      (∀ p x, (Ca p).eval interpretation x 0 = interAcceptPred (p, List.ofFn x)) ∧
      (∀ p x, (Ct p).eval interpretation x 0 = interTransPred (p, List.ofFn x)) := by
  have hsw : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA =>
      p.1.stateWidth + p.2.stateWidth) (encProd encSuccinctNFA encSuccinctNFA) encUnary := by
    polytime
  have htw : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA =>
      (p.1.stateWidth + p.2.stateWidth) + p.1.symWidth + (p.1.stateWidth + p.2.stateWidth))
      (encProd encSuccinctNFA encSuccinctNFA) encUnary := by
    polytime
  obtain ⟨Ci, hCi_p, hCi_e⟩ := exists_paramCircuit hsw (f := interInitPred)
    (by polytime [interInitPred])
  obtain ⟨Ca, hCa_p, hCa_e⟩ := exists_paramCircuit hsw (f := interAcceptPred)
    (by polytime [interAcceptPred])
  obtain ⟨Ct, hCt_p, hCt_e⟩ := exists_paramCircuit htw (f := interTransPred)
    (by polytime [interTransPred])
  exact ⟨Ci, Ca, Ct, hCi_p, hCa_p, hCt_p, hCi_e, hCa_e, hCt_e⟩

private noncomputable def interCircuits (p : SuccinctNFA × SuccinctNFA) :
    Circuit signature (p.1.stateWidth + p.2.stateWidth) 1 ×
    Circuit signature (p.1.stateWidth + p.2.stateWidth) 1 ×
    Circuit signature
      ((p.1.stateWidth + p.2.stateWidth) + p.1.symWidth +
        (p.1.stateWidth + p.2.stateWidth)) 1 :=
  (exists_inter_circuits.choose p,
    exists_inter_circuits.choose_spec.choose p,
    exists_inter_circuits.choose_spec.choose_spec.choose p)

/-- **Product construction (`inter`) for `SuccinctNFA`s**: state width
`M₁.stateWidth + M₂.stateWidth` and symbol width `M₁.symWidth`. -/
noncomputable def inter (p : SuccinctNFA × SuccinctNFA) : SuccinctNFA :=
  let (ci, ca, ct) := interCircuits p
  ⟨p.1.stateWidth + p.2.stateWidth, p.1.symWidth, ci, ca, ct⟩

@[simp] theorem stateWidth_inter (M₁ M₂ : SuccinctNFA) :
    (inter (M₁, M₂)).stateWidth = M₁.stateWidth + M₂.stateWidth := by
  dsimp only [inter]

@[simp] theorem symWidth_inter (M₁ M₂ : SuccinctNFA) :
    (inter (M₁, M₂)).symWidth = M₁.symWidth := by
  dsimp only [inter]

/-- `inter` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_inter :
    ComputableInPolyTime inter (encProd encSuccinctNFA encSuccinctNFA) encSuccinctNFA := by
  have hspec := exists_inter_circuits.choose_spec.choose_spec.choose_spec
  exact computableInPolyTime_mk (by polytime) (by polytime) hspec.1 hspec.2.1 hspec.2.2.1

private theorem take_ofFn_add {n₁ n₂ : ℕ} (u : BitString (n₁ + n₂)) :
    (List.ofFn u).take n₁ = List.ofFn (fun i : Fin n₁ => u (Fin.castAdd n₂ i)) := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [List.getElem_take, List.getElem_ofFn, Fin.castAdd_mk]

private theorem drop_ofFn_add {n₁ n₂ : ℕ} (u : BitString (n₁ + n₂)) :
    (List.ofFn u).drop n₁ = List.ofFn (fun j : Fin n₂ => u (Fin.natAdd n₁ j)) := by
  refine List.ext_getElem (by simp) fun j h₁ _ => ?_
  simp only [List.getElem_drop, List.getElem_ofFn, Fin.natAdd_mk]

private theorem inter_trans_iff (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    (q q' : BitString (M₁.stateWidth + M₂.stateWidth)) (a : BitString M₁.symWidth) :
    (inter (M₁, M₂)).HasTrans q a q' ↔
      M₁.HasTrans (fun i => q (Fin.castAdd M₂.stateWidth i)) a
        (fun i => q' (Fin.castAdd M₂.stateWidth i)) ∧
      M₂.HasTrans (fun j => q (Fin.natAdd M₁.stateWidth j)) (hsym ▸ a)
        (fun j => q' (Fin.natAdd M₁.stateWidth j)) := by
  rcases M₁ with ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  rcases M₂ with ⟨sw₂, aw₂, i₂, a₂, t₂⟩
  dsimp only at hsym
  subst hsym
  have hCt := exists_inter_circuits.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  dsimp only [HasTrans, inter, interCircuits]
  rw [hCt (⟨sw₁, aw₁, i₁, a₁, t₁⟩, ⟨sw₂, aw₁, i₂, a₂, t₂⟩) (packTransInput q a q')]
  simp only [interTransPred, Bool.and_eq_true, ofFn_packTransInput]
  have hq : (List.ofFn q ++ List.ofFn a ++ List.ofFn q').take (sw₁ + sw₂) = List.ofFn q := by
    rw [List.append_assoc, List.take_left' List.length_ofFn]
  have ha : ((List.ofFn q ++ List.ofFn a ++ List.ofFn q').drop (sw₁ + sw₂)).take aw₁ =
      List.ofFn a := by
    rw [List.append_assoc, List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
  have hq' : (List.ofFn q ++ List.ofFn a ++ List.ofFn q').drop (sw₁ + sw₂ + aw₁) =
      List.ofFn q' := by
    rw [List.drop_left' (by simp)]
  rw [hq, ha, hq', take_ofFn_add q, take_ofFn_add q', drop_ofFn_add q, drop_ofFn_add q',
    evalTransLists_ofFn, evalTransLists_ofFn]

private theorem inter_run_iff (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    (w : List (BitString M₁.symWidth)) (q q' : BitString (M₁.stateWidth + M₂.stateWidth)) :
    (inter (M₁, M₂)).RunFrom q w q' ↔
      M₁.RunFrom (fun i => q (Fin.castAdd M₂.stateWidth i)) w
        (fun i => q' (Fin.castAdd M₂.stateWidth i)) ∧
      M₂.RunFrom (fun j => q (Fin.natAdd M₁.stateWidth j)) (hsym ▸ w)
        (fun j => q' (Fin.natAdd M₁.stateWidth j)) := by
  rcases M₁ with ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  rcases M₂ with ⟨sw₂, aw₂, i₂, a₂, t₂⟩
  dsimp only at hsym
  subst hsym
  dsimp only [inter] at *
  induction w generalizing q with
  | nil =>
    rw [runFrom_nil_iff, runFrom_nil_iff, runFrom_nil_iff]
    refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => funext fun k => ?_⟩
    by_cases hk : k.val < sw₁
    · exact congrFun h₁ ⟨k.val, hk⟩
    · have hk_sub : k.val - sw₁ < sw₂ :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.isLt
      have hk_eq : k = Fin.natAdd sw₁ ⟨k.val - sw₁, hk_sub⟩ := by
        ext
        dsimp only [Fin.natAdd]
        omega
      rw [hk_eq]
      exact congrFun h₂ ⟨k.val - sw₁, hk_sub⟩
  | cons a w ih =>
    rw [runFrom_cons_iff, runFrom_cons_iff, runFrom_cons_iff]
    constructor
    · rintro ⟨qm, ht, hr⟩
      obtain ⟨ht₁, ht₂⟩ := (inter_trans_iff ⟨sw₁, aw₁, i₁, a₁, t₁⟩ ⟨sw₂, aw₁, i₂, a₂, t₂⟩
        rfl q qm a).mp ht
      obtain ⟨hr₁, hr₂⟩ := (ih qm).mp hr
      exact ⟨⟨_, ht₁, hr₁⟩, ⟨_, ht₂, hr₂⟩⟩
    · rintro ⟨⟨qm₁, ht₁, hr₁⟩, ⟨qm₂, ht₂, hr₂⟩⟩
      let qm := Fin.append qm₁ qm₂
      have hqm₁ : (fun i => qm (Fin.castAdd sw₂ i)) = qm₁ := funext (Fin.append_left qm₁ qm₂)
      have hqm₂ : (fun j => qm (Fin.natAdd sw₁ j)) = qm₂ := funext (Fin.append_right qm₁ qm₂)
      exact ⟨qm, (inter_trans_iff ⟨sw₁, aw₁, i₁, a₁, t₁⟩ ⟨sw₂, aw₁, i₂, a₂, t₂⟩
        rfl q qm a).mpr ⟨hqm₁.symm ▸ ht₁, hqm₂.symm ▸ ht₂⟩,
        (ih qm).mpr ⟨hqm₁.symm ▸ hr₁, hqm₂.symm ▸ hr₂⟩⟩

/-- Correctness of `inter`: when `M₁.symWidth = M₂.symWidth`, `inter (M₁, M₂)` accepts `w` iff
both `M₁` and `M₂` accept `w`. -/
theorem acceptsWord_inter_iff (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    (w : List (BitString M₁.symWidth)) :
    (inter (M₁, M₂)).AcceptsWord ((symWidth_inter M₁ M₂).symm ▸ w) ↔
      M₁.AcceptsWord w ∧ M₂.AcceptsWord (hsym ▸ w) := by
  have hspec := exists_inter_circuits.choose_spec.choose_spec.choose_spec.2.2.2
  have hinit (q : BitString (M₁.stateWidth + M₂.stateWidth)) :
      (inter (M₁, M₂)).IsInitial q ↔
        M₁.IsInitial (fun i => q (Fin.castAdd M₂.stateWidth i)) ∧
          M₂.IsInitial (fun j => q (Fin.natAdd M₁.stateWidth j)) := by
    dsimp only [IsInitial, inter, interCircuits]
    rw [hspec.1 (M₁, M₂) q]
    simp only [interInitPred, Bool.and_eq_true, evalInitList, take_ofFn_add, drop_ofFn_add,
      BitString.ofList_ofFn]
  have hacc (q : BitString (M₁.stateWidth + M₂.stateWidth)) :
      (inter (M₁, M₂)).IsAccepting q ↔
        M₁.IsAccepting (fun i => q (Fin.castAdd M₂.stateWidth i)) ∧
          M₂.IsAccepting (fun j => q (Fin.natAdd M₁.stateWidth j)) := by
    dsimp only [IsAccepting, inter, interCircuits]
    rw [hspec.2.1 (M₁, M₂) q]
    simp only [interAcceptPred, Bool.and_eq_true, evalAcceptList, take_ofFn_add, drop_ofFn_add,
      BitString.ofList_ofFn]
  constructor
  · rintro ⟨q₀, qf, hi, hr, ha⟩
    obtain ⟨hi₁, hi₂⟩ := (hinit q₀).mp hi
    obtain ⟨hr₁, hr₂⟩ := (inter_run_iff M₁ M₂ hsym w q₀ qf).mp hr
    obtain ⟨ha₁, ha₂⟩ := (hacc qf).mp ha
    exact ⟨⟨_, _, hi₁, hr₁, ha₁⟩, ⟨_, _, hi₂, hr₂, ha₂⟩⟩
  · rintro ⟨⟨q₀₁, qf₁, hi₁, hr₁, ha₁⟩, ⟨q₀₂, qf₂, hi₂, hr₂, ha₂⟩⟩
    let q₀ := Fin.append q₀₁ q₀₂
    let qf := Fin.append qf₁ qf₂
    have h₀₁ : (fun i => q₀ (Fin.castAdd M₂.stateWidth i)) = q₀₁ := funext (Fin.append_left _ _)
    have h₀₂ : (fun j => q₀ (Fin.natAdd M₁.stateWidth j)) = q₀₂ := funext (Fin.append_right _ _)
    have hf₁ : (fun i => qf (Fin.castAdd M₂.stateWidth i)) = qf₁ := funext (Fin.append_left _ _)
    have hf₂ : (fun j => qf (Fin.natAdd M₁.stateWidth j)) = qf₂ := funext (Fin.append_right _ _)
    exact ⟨q₀, qf,
      (hinit q₀).mpr ⟨h₀₁.symm ▸ hi₁, h₀₂.symm ▸ hi₂⟩,
      (inter_run_iff M₁ M₂ hsym w q₀ qf).mpr ⟨h₀₁.symm ▸ hf₁.symm ▸ hr₁, h₀₂.symm ▸ hf₂.symm ▸ hr₂⟩,
      (hacc qf).mpr ⟨hf₁.symm ▸ ha₁, hf₂.symm ▸ ha₂⟩⟩

/-! ### Polynomial-time closure under union -/

private def allFalseBits (l : List Bool) : Bool :=
  decide (l.count true = 0)

private def unionInitPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  let payload := p.2.tail
  if p.2.headD false then
    evalInitList p.1.2 (payload.take p.1.2.stateWidth) &&
      allFalseBits (payload.drop p.1.2.stateWidth)
  else
    evalInitList p.1.1 (payload.take p.1.1.stateWidth) &&
      allFalseBits (payload.drop p.1.1.stateWidth)

private def unionAcceptPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  let payload := p.2.tail
  if p.2.headD false then
    evalAcceptList p.1.2 (payload.take p.1.2.stateWidth) &&
      allFalseBits (payload.drop p.1.2.stateWidth)
  else
    evalAcceptList p.1.1 (payload.take p.1.1.stateWidth) &&
      allFalseBits (payload.drop p.1.1.stateWidth)

private def unionTransPred (p : (SuccinctNFA × SuccinctNFA) × List Bool) : Bool :=
  let sw := 1 + (p.1.1.stateWidth + p.1.2.stateWidth)
  let q := p.2.take sw
  let a := (p.2.drop sw).take p.1.1.symWidth
  let q' := p.2.drop (sw + p.1.1.symWidth)
  let tag := q.headD false
  (tag == q'.headD false) &&
    if tag then
      evalTransLists p.1.2 (q.tail.take p.1.2.stateWidth) a (q'.tail.take p.1.2.stateWidth) &&
        allFalseBits (q.tail.drop p.1.2.stateWidth) &&
        allFalseBits (q'.tail.drop p.1.2.stateWidth)
    else
      evalTransLists p.1.1 (q.tail.take p.1.1.stateWidth) a (q'.tail.take p.1.1.stateWidth) &&
        allFalseBits (q.tail.drop p.1.1.stateWidth) &&
        allFalseBits (q'.tail.drop p.1.1.stateWidth)

private theorem exists_union_circuits :
    ∃ (Ci Ca : (p : SuccinctNFA × SuccinctNFA) →
        Circuit signature (1 + (p.1.stateWidth + p.2.stateWidth)) 1)
      (Ct : (p : SuccinctNFA × SuccinctNFA) →
        Circuit signature
          ((1 + (p.1.stateWidth + p.2.stateWidth)) + p.1.symWidth +
            (1 + (p.1.stateWidth + p.2.stateWidth))) 1),
      ComputableInPolyTime (fun p => (Ci p).code)
        (encProd encSuccinctNFA encSuccinctNFA) encCode ∧
      ComputableInPolyTime (fun p => (Ca p).code)
        (encProd encSuccinctNFA encSuccinctNFA) encCode ∧
      ComputableInPolyTime (fun p => (Ct p).code)
        (encProd encSuccinctNFA encSuccinctNFA) encCode ∧
      (∀ p x, (Ci p).eval interpretation x 0 = unionInitPred (p, List.ofFn x)) ∧
      (∀ p x, (Ca p).eval interpretation x 0 = unionAcceptPred (p, List.ofFn x)) ∧
      (∀ p x, (Ct p).eval interpretation x 0 = unionTransPred (p, List.ofFn x)) := by
  have hsw : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA =>
      1 + (p.1.stateWidth + p.2.stateWidth)) (encProd encSuccinctNFA encSuccinctNFA) encUnary := by
    polytime
  have htw : ComputableInPolyTime (fun p : SuccinctNFA × SuccinctNFA =>
      (1 + (p.1.stateWidth + p.2.stateWidth)) + p.1.symWidth +
        (1 + (p.1.stateWidth + p.2.stateWidth)))
      (encProd encSuccinctNFA encSuccinctNFA) encUnary := by
    polytime
  obtain ⟨Ci, hCi_p, hCi_e⟩ := exists_paramCircuit hsw (f := unionInitPred)
    (by polytime [unionInitPred, allFalseBits])
  obtain ⟨Ca, hCa_p, hCa_e⟩ := exists_paramCircuit hsw (f := unionAcceptPred)
    (by polytime [unionAcceptPred, allFalseBits])
  obtain ⟨Ct, hCt_p, hCt_e⟩ := exists_paramCircuit htw (f := unionTransPred)
    (by polytime [unionTransPred, allFalseBits])
  exact ⟨Ci, Ca, Ct, hCi_p, hCa_p, hCt_p, hCi_e, hCa_e, hCt_e⟩

private noncomputable def unionCircuits (p : SuccinctNFA × SuccinctNFA) :
    Circuit signature (1 + (p.1.stateWidth + p.2.stateWidth)) 1 ×
    Circuit signature (1 + (p.1.stateWidth + p.2.stateWidth)) 1 ×
    Circuit signature
      ((1 + (p.1.stateWidth + p.2.stateWidth)) + p.1.symWidth +
        (1 + (p.1.stateWidth + p.2.stateWidth))) 1 :=
  (exists_union_circuits.choose p,
    exists_union_circuits.choose_spec.choose p,
    exists_union_circuits.choose_spec.choose_spec.choose p)

/-- **Tagged-sum construction (`union`) for `SuccinctNFA`s**: state width
`1 + (M₁.stateWidth + M₂.stateWidth)` and symbol width `M₁.symWidth`. -/
noncomputable def union (p : SuccinctNFA × SuccinctNFA) : SuccinctNFA :=
  let (ci, ca, ct) := unionCircuits p
  ⟨1 + (p.1.stateWidth + p.2.stateWidth), p.1.symWidth, ci, ca, ct⟩

@[simp] theorem stateWidth_union (M₁ M₂ : SuccinctNFA) :
    (union (M₁, M₂)).stateWidth = 1 + (M₁.stateWidth + M₂.stateWidth) := by
  dsimp only [union]

@[simp] theorem symWidth_union (M₁ M₂ : SuccinctNFA) :
    (union (M₁, M₂)).symWidth = M₁.symWidth := by
  dsimp only [union]

/-- `union` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_union :
    ComputableInPolyTime union (encProd encSuccinctNFA encSuccinctNFA) encSuccinctNFA := by
  have hspec := exists_union_circuits.choose_spec.choose_spec.choose_spec
  exact computableInPolyTime_mk (by polytime) (by polytime) hspec.1 hspec.2.1 hspec.2.2.1

private theorem evalTransLists_take_ofList (M : SuccinctNFA) {u v : List Bool}
    (hu : M.stateWidth ≤ u.length) (hv : M.stateWidth ≤ v.length) (a : BitString M.symWidth) :
    evalTransLists M (u.take M.stateWidth) (List.ofFn a) (v.take M.stateWidth) = true ↔
      M.HasTrans (BitString.ofList M.stateWidth u) a (BitString.ofList M.stateWidth v) := by
  have hpack :
      BitString.ofList (M.stateWidth + M.symWidth + M.stateWidth)
        ((u.take M.stateWidth).take M.stateWidth ++ (List.ofFn a).take M.symWidth ++
          (v.take M.stateWidth).take M.stateWidth) =
      packTransInput (BitString.ofList M.stateWidth u) a (BitString.ofList M.stateWidth v) := by
    rw [← BitString.ofList_ofFn (packTransInput _ _ _), ofFn_packTransInput,
      BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hu,
      BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hv,
      List.take_take, min_self, List.take_take, min_self,
      List.take_of_length_le (Nat.le_of_eq List.length_ofFn)]
  simp only [evalTransLists, HasTrans, hpack]

private theorem ofList_take_eq_ofList {n : ℕ} (u : List Bool) :
    BitString.ofList n (u.take n) = BitString.ofList n u := by
  funext i
  simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]

private theorem headD_ofFn_one_add {n : ℕ} (x : BitString (1 + n)) :
    (List.ofFn x).headD false = x ⟨0, Nat.add_pos_left Nat.one_pos n⟩ := by
  have h0 : 0 < (List.ofFn x).length := by simp
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem h0,
    Option.getD_some, List.getElem_ofFn]

private theorem allFalseBits_replicate (k : ℕ) : allFalseBits (List.replicate k false) = true := by
  simp only [allFalseBits, decide_eq_true_eq, List.count_eq_zero, List.mem_replicate,
    Bool.true_eq_false, and_false, not_false_eq_true]

private theorem union_run_sound (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    {w : List (BitString M₁.symWidth)}
    {q q' : BitString (1 + (M₁.stateWidth + M₂.stateWidth))}
    (hrun : (union (M₁, M₂)).RunFrom q w q') :
    q' ⟨0, Nat.add_pos_left Nat.one_pos _⟩ = q ⟨0, Nat.add_pos_left Nat.one_pos _⟩ ∧
    (if q ⟨0, Nat.add_pos_left Nat.one_pos _⟩ then
      M₂.RunFrom (BitString.ofList M₂.stateWidth (List.ofFn q).tail) (hsym ▸ w)
        (BitString.ofList M₂.stateWidth (List.ofFn q').tail)
    else
      M₁.RunFrom (BitString.ofList M₁.stateWidth (List.ofFn q).tail) w
        (BitString.ofList M₁.stateWidth (List.ofFn q').tail)) := by
  rcases M₁ with ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  rcases M₂ with ⟨sw₂, aw₂, i₂, a₂, t₂⟩
  dsimp only at hsym
  subst hsym
  dsimp only [union] at *
  have hCt := exists_union_circuits.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  induction w generalizing q with
  | nil =>
    obtain rfl := runFrom_nil_iff.mp hrun
    refine ⟨rfl, ?_⟩
    split_ifs <;> exact .nil _
  | cons sym w ih =>
    obtain ⟨qb, ht, hrest⟩ := runFrom_cons_iff.mp hrun
    dsimp only [HasTrans, unionCircuits] at ht
    rw [hCt (⟨sw₁, aw₁, i₁, a₁, t₁⟩, ⟨sw₂, aw₁, i₂, a₂, t₂⟩) (packTransInput q sym qb)] at ht
    simp only [unionTransPred, ofFn_packTransInput] at ht
    have hqa : (List.ofFn q ++ List.ofFn sym ++ List.ofFn qb).take (1 + (sw₁ + sw₂)) =
        List.ofFn q := by
      rw [List.append_assoc, List.take_left' List.length_ofFn]
    have hsym_eq :
        ((List.ofFn q ++ List.ofFn sym ++ List.ofFn qb).drop (1 + (sw₁ + sw₂))).take aw₁ =
          List.ofFn sym := by
      rw [List.append_assoc, List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
    have hqb : (List.ofFn q ++ List.ofFn sym ++ List.ofFn qb).drop (1 + (sw₁ + sw₂) + aw₁) =
        List.ofFn qb := by
      rw [List.drop_left' (by simp)]
    rw [hqa, hsym_eq, hqb, Bool.and_eq_true, beq_iff_eq, headD_ofFn_one_add q,
      headD_ofFn_one_add qb] at ht
    obtain ⟨htag_eq, hstep⟩ := ht
    obtain ⟨htag_bc, hrun_bc⟩ := ih hrest
    refine ⟨htag_bc.trans htag_eq.symm, ?_⟩
    rw [← htag_eq] at hrun_bc
    cases hqa0 : q ⟨0, Nat.add_pos_left Nat.one_pos (sw₁ + sw₂)⟩
    · simp only [hqa0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hstep hrun_bc ⊢
      exact .cons ((evalTransLists_take_ofList ⟨sw₁, aw₁, i₁, a₁, t₁⟩
        (by simp) (by simp) sym).mp hstep.1.1) hrun_bc
    · simp only [hqa0, ↓reduceIte, Bool.and_eq_true] at hstep hrun_bc ⊢
      exact .cons ((evalTransLists_take_ofList ⟨sw₂, aw₁, i₂, a₂, t₂⟩
        (by simp) (by simp) sym).mp hstep.1.1) hrun_bc

private def unionEmb (sw₁ sw₂ : ℕ) (tag : Bool)
    (q : BitString (if tag then sw₂ else sw₁)) : BitString (1 + (sw₁ + sw₂)) :=
  BitString.ofList (1 + (sw₁ + sw₂))
    (tag :: (List.ofFn q ++ List.replicate (if tag then sw₁ else sw₂) false))

private theorem ofFn_unionEmb (sw₁ sw₂ : ℕ) (tag : Bool)
    (q : BitString (if tag then sw₂ else sw₁)) :
    List.ofFn (unionEmb sw₁ sw₂ tag q) =
      tag :: (List.ofFn q ++ List.replicate (if tag then sw₁ else sw₂) false) :=
  BitString.ofFn_ofList (by cases tag <;> simp <;> omega)

private theorem union_trans_of_emb (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    (tag : Bool) {qa qb : BitString (if tag then M₂.stateWidth else M₁.stateWidth)}
    (a : BitString M₁.symWidth)
    (ht : if h : tag then
      M₂.HasTrans (cast (by simp only [h, ↓reduceIte]) qa) (hsym ▸ a)
        (cast (by simp only [h, ↓reduceIte]) qb)
    else
      M₁.HasTrans (cast (by simp only [h, Bool.false_eq_true, ↓reduceIte]) qa) a
        (cast (by simp only [h, Bool.false_eq_true, ↓reduceIte]) qb)) :
    (union (M₁, M₂)).HasTrans
      (unionEmb M₁.stateWidth M₂.stateWidth tag qa) a
      (unionEmb M₁.stateWidth M₂.stateWidth tag qb) := by
  rcases M₁ with ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  rcases M₂ with ⟨sw₂, aw₂, i₂, a₂, t₂⟩
  dsimp only at hsym
  subst hsym
  have hCt := exists_union_circuits.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  dsimp only [HasTrans, union, unionCircuits]
  rw [hCt (⟨sw₁, aw₁, i₁, a₁, t₁⟩, ⟨sw₂, aw₁, i₂, a₂, t₂⟩)
    (packTransInput (unionEmb sw₁ sw₂ tag qa) a (unionEmb sw₁ sw₂ tag qb))]
  simp only [unionTransPred, ofFn_packTransInput]
  have hlen (x : BitString (1 + (sw₁ + sw₂))) : (List.ofFn x).length = 1 + (sw₁ + sw₂) :=
    List.length_ofFn
  have hqa : (List.ofFn (unionEmb sw₁ sw₂ tag qa) ++ List.ofFn a ++
      List.ofFn (unionEmb sw₁ sw₂ tag qb)).take (1 + (sw₁ + sw₂)) =
      List.ofFn (unionEmb sw₁ sw₂ tag qa) := by
    rw [List.append_assoc, List.take_left' (hlen _)]
  have ha_eq : ((List.ofFn (unionEmb sw₁ sw₂ tag qa) ++ List.ofFn a ++
      List.ofFn (unionEmb sw₁ sw₂ tag qb)).drop (1 + (sw₁ + sw₂))).take aw₁ = List.ofFn a := by
    rw [List.append_assoc, List.drop_left' (hlen _), List.take_left' List.length_ofFn]
  have hqb : (List.ofFn (unionEmb sw₁ sw₂ tag qa) ++ List.ofFn a ++
      List.ofFn (unionEmb sw₁ sw₂ tag qb)).drop (1 + (sw₁ + sw₂) + aw₁) =
      List.ofFn (unionEmb sw₁ sw₂ tag qb) := by
    rw [List.drop_left' (by simp)]
  rw [hqa, ha_eq, hqb, ofFn_unionEmb, ofFn_unionEmb]
  cases tag
  · simp only [List.headD_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      List.tail_cons, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      allFalseBits_replicate, Bool.and_true, Bool.true_and, evalTransLists_ofFn]
    exact ht
  · simp only [List.headD_cons, beq_self_eq_true, ↓reduceIte,
      List.tail_cons, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      allFalseBits_replicate, Bool.and_true, Bool.true_and, evalTransLists_ofFn]
    exact ht

private theorem union_run_emb_left (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    {w : List (BitString M₁.symWidth)} {q q' : BitString M₁.stateWidth}
    (hrun : M₁.RunFrom q w q') :
    (union (M₁, M₂)).RunFrom
      (unionEmb M₁.stateWidth M₂.stateWidth false q) w
      (unionEmb M₁.stateWidth M₂.stateWidth false q') := by
  induction hrun with
  | nil _ => exact .nil _
  | cons ht _ ih => exact .cons (union_trans_of_emb M₁ M₂ hsym false _ ht) ih

private theorem union_run_emb_right (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    {w : List (BitString M₁.symWidth)} {q q' : BitString M₂.stateWidth}
    (hrun : M₂.RunFrom q (hsym ▸ w) q') :
    (union (M₁, M₂)).RunFrom
      (unionEmb M₁.stateWidth M₂.stateWidth true q) w
      (unionEmb M₁.stateWidth M₂.stateWidth true q') := by
  rcases M₁ with ⟨sw₁, aw₁, i₁, a₁, t₁⟩
  rcases M₂ with ⟨sw₂, aw₂, i₂, a₂, t₂⟩
  dsimp only at hsym
  subst hsym
  dsimp only at hrun
  induction hrun with
  | nil _ => exact .nil _
  | cons ht _ ih =>
    exact .cons (union_trans_of_emb ⟨sw₁, aw₁, i₁, a₁, t₁⟩ ⟨sw₂, aw₁, i₂, a₂, t₂⟩ rfl true _ ht) ih

private theorem union_init_accept_emb (M₁ M₂ : SuccinctNFA) (tag : Bool)
    (q : BitString (if tag then M₂.stateWidth else M₁.stateWidth)) :
    ((union (M₁, M₂)).IsInitial (unionEmb M₁.stateWidth M₂.stateWidth tag q) ↔
      if h : tag then M₂.IsInitial (cast (by simp only [h, ↓reduceIte]) q)
      else M₁.IsInitial (cast (by simp only [h, Bool.false_eq_true, ↓reduceIte]) q)) ∧
    ((union (M₁, M₂)).IsAccepting (unionEmb M₁.stateWidth M₂.stateWidth tag q) ↔
      if h : tag then M₂.IsAccepting (cast (by simp only [h, ↓reduceIte]) q)
      else M₁.IsAccepting (cast (by simp only [h, Bool.false_eq_true, ↓reduceIte]) q)) := by
  obtain ⟨hCi, hCa, -⟩ := exists_union_circuits.choose_spec.choose_spec.choose_spec.2.2.2
  dsimp only [IsInitial, IsAccepting, union, unionCircuits]
  rw [hCi (M₁, M₂), hCa (M₁, M₂)]
  cases tag <;>
    · simp only [unionInitPred, unionAcceptPred, ofFn_unionEmb, List.headD_cons,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, List.tail_cons,
        List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
        allFalseBits_replicate, Bool.and_true, evalInitList_ofFn, evalAcceptList_ofFn,
        Fin.cast_refl]
      exact ⟨Iff.rfl, Iff.rfl⟩

/-- Correctness of `union`: when `M₁.symWidth = M₂.symWidth`, `union (M₁, M₂)` accepts `w` iff
`M₁` accepts `w` or `M₂` accepts `w`. -/
theorem acceptsWord_union_iff (M₁ M₂ : SuccinctNFA) (hsym : M₁.symWidth = M₂.symWidth)
    (w : List (BitString M₁.symWidth)) :
    (union (M₁, M₂)).AcceptsWord ((symWidth_union M₁ M₂).symm ▸ w) ↔
      M₁.AcceptsWord w ∨ M₂.AcceptsWord (hsym ▸ w) := by
  obtain ⟨hCi, hCa, -⟩ := exists_union_circuits.choose_spec.choose_spec.choose_spec.2.2.2
  constructor
  · rintro ⟨q₀, qf, hi, hr, ha⟩
    dsimp only [union] at q₀ qf hi hr ha
    obtain ⟨htag_f, hrun_sub⟩ := union_run_sound M₁ M₂ hsym hr
    dsimp only [IsInitial, unionCircuits] at hi
    rw [hCi (M₁, M₂) q₀] at hi
    dsimp only [IsAccepting, unionCircuits] at ha
    rw [hCa (M₁, M₂) qf] at ha
    simp only [unionInitPred, headD_ofFn_one_add q₀] at hi
    simp only [unionAcceptPred, headD_ofFn_one_add qf, htag_f] at ha
    cases hq0 : q₀ ⟨0, Nat.add_pos_left Nat.one_pos (M₁.stateWidth + M₂.stateWidth)⟩
    · simp only [hq0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, evalInitList,
        evalAcceptList, ofList_take_eq_ofList] at hi ha hrun_sub
      exact .inl ⟨_, _, hi.1, hrun_sub, ha.1⟩
    · simp only [hq0, ↓reduceIte, Bool.and_eq_true, evalInitList,
        evalAcceptList, ofList_take_eq_ofList] at hi ha hrun_sub
      exact .inr ⟨_, _, hi.1, hrun_sub, ha.1⟩
  · rintro (⟨q₀, qf, hi, hr, ha⟩ | ⟨q₀, qf, hi, hr, ha⟩)
    · exact ⟨unionEmb M₁.stateWidth M₂.stateWidth false q₀,
        unionEmb M₁.stateWidth M₂.stateWidth false qf,
        (union_init_accept_emb M₁ M₂ false q₀).1.mpr hi,
        union_run_emb_left M₁ M₂ hsym hr,
        (union_init_accept_emb M₁ M₂ false qf).2.mpr ha⟩
    · exact ⟨unionEmb M₁.stateWidth M₂.stateWidth true q₀,
        unionEmb M₁.stateWidth M₂.stateWidth true qf,
        (union_init_accept_emb M₁ M₂ true q₀).1.mpr hi,
        union_run_emb_right M₁ M₂ hsym hr,
        (union_init_accept_emb M₁ M₂ true qf).2.mpr ha⟩

end SuccinctNFA

end Cslib.Automata
