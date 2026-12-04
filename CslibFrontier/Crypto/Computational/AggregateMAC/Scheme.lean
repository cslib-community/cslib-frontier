/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Primitives.AggregateMAC
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Fixed-width XOR aggregate MACs: word-level algorithms and completeness

Word-level binary algorithms, plain polynomial-time certificates (`ComputableInPolyTime`), and
algebraic completeness bridges for a **restricted** fixed-width, list-batch, PRF-based variant of
the XOR aggregate MAC construction of Jonathan Katz and Yehuda Lindell, *Aggregate Message
Authentication Codes* (CT-RSA 2008; author PDF
`https://www.cs.umd.edu/~jkatz/papers/aggregateMAC.pdf#page=5`, Construction 1).

Individual tags are evaluated directly with `Cslib.Crypto.prfOracle` (using `Cslib.Crypto.keyBlock`
in the multi-sender setting), combined across a list batch by fixed-width bitwise XOR
(`Cslib.BitString.listXor`), and verified by recomputing and comparing the XOR aggregate
(`aggMacVerifyWord`, `aggMacMultiVerifyWord`). Sender/message entries reuse
`Cslib.Crypto.Primitives.AggregateMAC.Entry`, candidate forgeries use the named record
`AggMacForgery`, and the computable freshness predicate `hasOddFreshEntry` checks whether a list
batch contains an unqueried entry of odd multiplicity.

This formalization does **not** capture the full Katz–Lindell Construction 1 / Definition 2
setting, which remains open: Katz–Lindell aggregate variable-length messages from any adaptively
secure deterministic MAC over sets of distinct sender/message pairs, with polynomially varying
sender counts and adaptive key corruption. Here messages and tags have fixed width `n`, batches are
lists under odd-multiplicity freshness, individual tags come from a keyed function family via
`prfOracle`, and the companion security module
`CslibFrontier.Crypto.Computational.AggregateMAC.Security` proves only a restricted
fixed-sender-count, signing-only result.

## Main definitions

* `Cslib.Crypto.AggregateMAC.encAggEntry`, `encMultiAggEntry`: `enc_structure` multi-tape encodings
  of `Cslib.Crypto.Primitives.AggregateMAC.Entry`.
* `Cslib.Crypto.AggregateMAC.AggMacForgery`, `encAggMacForgery`, `encAggForgery`,
  `encMultiAggForgery`: named forgery-attempt record `(batch, tag)` and its `enc_structure`
  encodings.
* `Cslib.Crypto.AggregateMAC.AggVerifyInput`, `encAggVerifyInput`, `MultiAggVerifyInput`,
  `encMultiAggVerifyInput`: structured verifier inputs and their `enc_structure` encodings.
* `Cslib.Crypto.AggregateMAC.aggMacVerifyWord`, `aggMacMultiTagWord`, `aggMacMultiVerifyWord`:
  word-level fixed-width XOR aggregate MAC tagging and verification.
* `Cslib.Crypto.AggregateMAC.hasOddFreshEntry`: computable list-batch freshness predicate checking
  whether a batch contains an unqueried entry of odd multiplicity.

## Main results

* `Cslib.Crypto.AggregateMAC.computableInPolyTime_aggMacVerifyWord`,
  `computableInPolyTime_aggMacMultiTagWord`, `computableInPolyTime_aggMacMultiVerifyWord`,
  `computableInPolyTime_hasOddFreshEntry`: deterministic polynomial-time certificates.
* `Cslib.Crypto.AggregateMAC.hasOddFreshEntry_iff`, `hasOddFreshEntry_of_nodup`: semantic
  characterization of odd-multiplicity freshness and duplicate-free sufficiency.
* `Cslib.Crypto.AggregateMAC.listXor_eq_ofFn_aggMac`, `aggMacMultiVerifyWord_eq_aggVerify`,
  `aggMacVerifyWord_combine_tags`, `aggMacMultiVerifyWord_combine_tags`,
  `aggMacVerifyWord_singleton`: algebraic completeness and correspondence with
  `Cslib.Crypto.Primitives.AggregateMAC` and `Cslib.Crypto.prfMAC`.

## Scope

This module defines the deterministic word-level operations for the restricted fixed-width
list-batch XOR aggregate MAC, their polynomial-time certificates, and bridges to
`Primitives.AggregateMAC` and `prfMAC`. Restricted fixed-sender-count, signing-only adaptive
security games, PRF reductions, and structural boundaries live in
`CslibFrontier.Crypto.Computational.AggregateMAC.Security`. The full Katz–Lindell Definition 2 /
Construction 1 / Theorem 1 setting (sets of distinct pairs, variable-length messages, arbitrary
deterministic MACs, adaptive corruption, and polynomially varying sender counts) remains open.

## References

* Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*, CT-RSA 2008
  (`https://www.cs.umd.edu/~jkatz/papers/aggregateMAC.pdf#page=5`, Definition 2 and
  Construction 1 / Theorem 1), for the XOR aggregate-MAC construction. The fixed-width,
  list-batch, PRF-based formulation here is a restricted variant of that construction.
-/

@[expose] public section

namespace Cslib.Crypto.AggregateMAC

open Turing.MultiTapeTM
open Cslib.Crypto.Primitives.AggregateMAC

/-! ### Domain records and encodings -/

section EncRecords

variable {K α : Type}

/-- Multi-tape encoding of `Primitives.AggregateMAC.Entry K (List Bool)` as the framed pair
`(key, msg)`. -/
enc_structure encAggEntry (encK : K ↪ List Bool) : Entry K (List Bool) where
  key : encK, msg : encBits

/-- Candidate aggregate-MAC forgery pairing a batch of entries with a combined tag word. -/
structure AggMacForgery (α : Type) where
  /-- Batch of entries authenticated by `tag`. -/
  batch : List α
  /-- Candidate aggregate tag word. -/
  tag : List Bool
  deriving DecidableEq

/-- Multi-tape encoding of `AggMacForgery α` as the framed pair `(batch, tag)`, encoding `batch`
with `encList encα` and `tag` with `encBits`. -/
enc_structure encAggMacForgery (encα : α ↪ List Bool) : AggMacForgery α where
  batch : (encList encα), tag : encBits

end EncRecords

/-- Multi-tape encoding of a single-key forgery attempt `AggMacForgery (List Bool)` as the framed
pair `(batch, tag)`. -/
abbrev encAggForgery : AggMacForgery (List Bool) ↪ List Bool :=
  encAggMacForgery encBits

/-- Multi-tape encoding of a `t`-sender entry `Entry (Fin t) (List Bool)` as the framed pair
`(key, msg)` using `encFinEnum (Fin t)` for the sender index. -/
abbrev encMultiAggEntry (t : ℕ) : Entry (Fin t) (List Bool) ↪ List Bool :=
  encAggEntry (encFinEnum (Fin t))

/-- Multi-tape encoding of a `t`-sender forgery attempt
`AggMacForgery (Entry (Fin t) (List Bool))` as the framed pair `(batch, tag)`. -/
abbrev encMultiAggForgery (t : ℕ) : AggMacForgery (Entry (Fin t) (List Bool)) ↪ List Bool :=
  encAggMacForgery (encMultiAggEntry t)

/-- Structured input record for verifying a single-key aggregate MAC (`aggMacVerifyWord`). -/
structure AggVerifyInput where
  /-- Tag bit-width parameter `n`. -/
  param : ℕ
  /-- Secret key word. -/
  key : List Bool
  /-- Candidate message batch and aggregate tag. -/
  attempt : AggMacForgery (List Bool)

/-- Multi-tape encoding of `AggVerifyInput` as the framed triple `(param, key, attempt)` with
unary `param`. -/
enc_structure encAggVerifyInput : AggVerifyInput where
  param : encUnary, key : encBits, attempt : encAggForgery

/-- Structured input record for verifying a `t`-key aggregate MAC (`aggMacMultiVerifyWord`). -/
structure MultiAggVerifyInput (t : ℕ) where
  /-- Tag bit-width parameter `n`. -/
  param : ℕ
  /-- Concatenated `t * n`-bit sender keys. -/
  keys : List Bool
  /-- Candidate `(sender, msg)` entry batch and aggregate tag. -/
  attempt : AggMacForgery (Entry (Fin t) (List Bool))

/-- Multi-tape encoding of `MultiAggVerifyInput t` as the framed triple `(param, keys, attempt)`
with unary `param`. -/
enc_structure encMultiAggVerifyInput (t : ℕ) : MultiAggVerifyInput t where
  param : encUnary, keys : encBits, attempt : (encMultiAggForgery t)

/-! ### Word-level tagging, XOR aggregation, verification, and freshness -/

/-- Verify a fixed-width single-key XOR aggregate MAC `attempt` at width `n`: all messages must
have length `n`, `attempt.tag` must have length `n`, and the fixed-width XOR
(`Cslib.BitString.listXor`) of individual `prfOracle` tags must equal `attempt.tag`. -/
def aggMacVerifyWord (family : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool)
    (attempt : AggMacForgery (List Bool)) : Bool :=
  attempt.batch.all (fun msg => msg.length == n) && (attempt.tag.length == n) &&
    (Cslib.BitString.listXor n (attempt.batch.map (prfOracle family n key)) == attempt.tag)

/-- Compute an individual `n`-bit MAC tag for `entry : Entry (Fin t) (List Bool)` using the
`entry.key`-th `n`-bit block of `keys` (`Cslib.Crypto.keyBlock`) and `prfOracle`. -/
def aggMacMultiTagWord (family : List Bool → List Bool → List Bool) {t : ℕ} (n : ℕ)
    (keys : List Bool) (entry : Entry (Fin t) (List Bool)) : List Bool :=
  prfOracle family n (keyBlock n entry.key keys) entry.msg

/-- Verify a fixed-width `t`-sender XOR aggregate MAC `attempt` at width `n`: all entry messages
must have length `n`, `attempt.tag` must have length `n`, and the fixed-width XOR
(`Cslib.BitString.listXor`) of per-entry tags must equal `attempt.tag`. -/
def aggMacMultiVerifyWord (family : List Bool → List Bool → List Bool) {t : ℕ} (n : ℕ)
    (keys : List Bool) (attempt : AggMacForgery (Entry (Fin t) (List Bool))) : Bool :=
  attempt.batch.all (fun e => e.msg.length == n) && (attempt.tag.length == n) &&
    (Cslib.BitString.listXor n (attempt.batch.map (aggMacMultiTagWord family n keys)) ==
      attempt.tag)

/-- Computable list-batch odd-multiplicity freshness predicate: `batch` contains at least one
entry that was never queried (`e ∉ queried`) and appears an odd number of times in `batch`.
Unlike Katz–Lindell Definition 2 (which uses sets of distinct sender/message pairs), this
predicate accepts list batches and rejects even-multiplicity cancellation of unqueried entries. -/
def hasOddFreshEntry {α : Type} [DecidableEq α] (queried batch : List α) : Bool :=
  batch.any fun e => decide (e ∉ queried) && decide (batch.countP (fun x => decide (x = e)) % 2 = 1)

/-! ### Polynomial-time certificates -/

/-- `aggMacVerifyWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacVerifyWord
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : AggVerifyInput => aggMacVerifyWord family p.param p.key p.attempt)
      encAggVerifyInput encBool := by
  unfold aggMacVerifyWord
  have hall : ComputableInPolyTime
      (fun p : AggVerifyInput => p.attempt.batch.all (fun msg => msg.length == p.param))
      encAggVerifyInput encBool := by
    apply ComputableInPolyTime.allWithInput (by fun_prop)
    fun_prop
  have htags : ComputableInPolyTime
      (fun p : AggVerifyInput => p.attempt.batch.map (prfOracle family p.param p.key))
      encAggVerifyInput (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput (by fun_prop)
    exact computableInPolyTime_prfOracle_comp hfamily (by fun_prop) (by fun_prop) (.snd _ _)
  have hxor := ComputableInPolyTime.bitsXorWithInput
    (width := fun p : AggVerifyInput => p.param) (by fun_prop) htags
  fun_prop

/-- `aggMacMultiTagWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacMultiTagWord {γ : Type} {encIn : γ ↪ List Bool}
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {t : ℕ} {n : γ → ℕ} {keys : γ → List Bool} {entry : γ → Entry (Fin t) (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hkeys : ComputableInPolyTime keys encIn encBits)
    (hentry : ComputableInPolyTime entry encIn (encMultiAggEntry t)) :
    ComputableInPolyTime
      (fun a => aggMacMultiTagWord family (n a) (keys a) (entry a)) encIn encBits := by
  unfold aggMacMultiTagWord
  have hsender : ComputableInPolyTime (fun a => (entry a).key) encIn (encFinEnum (Fin t)) := by
    fun_prop
  have hi : ComputableInPolyTime (fun a => ((entry a).key : ℕ)) encIn encUnary :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin t)) (encOut := encUnary)
      Fin.val).comp hsender
  have hkey : ComputableInPolyTime (fun a => keyBlock (n a) (entry a).key (keys a)) encIn encBits :=
    (hkeys.bitsDropWithInput (hi.unary_mul' hn)).bitsTakeWithInput hn
  exact computableInPolyTime_prfOracle_comp hfamily hn hkey (by fun_prop)

/-- `aggMacMultiVerifyWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacMultiVerifyWord {t : ℕ}
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : MultiAggVerifyInput t =>
        aggMacMultiVerifyWord family p.param p.keys p.attempt)
      (encMultiAggVerifyInput t) encBool := by
  unfold aggMacMultiVerifyWord
  have hall : ComputableInPolyTime
      (fun p : MultiAggVerifyInput t => p.attempt.batch.all (fun e => e.msg.length == p.param))
      (encMultiAggVerifyInput t) encBool := by
    apply ComputableInPolyTime.allWithInput (by fun_prop)
    fun_prop
  have htags : ComputableInPolyTime
      (fun p : MultiAggVerifyInput t =>
        p.attempt.batch.map (aggMacMultiTagWord family p.param p.keys))
      (encMultiAggVerifyInput t) (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput (by fun_prop)
    exact computableInPolyTime_aggMacMultiTagWord hfamily (by fun_prop) (by fun_prop) (.snd _ _)
  have hxor := ComputableInPolyTime.bitsXorWithInput
    (width := fun p : MultiAggVerifyInput t => p.param) (by fun_prop) htags
  fun_prop

/-- `hasOddFreshEntry` is computable in deterministic polynomial time for any encoded entry
type `encA : α ↪ List Bool`. -/
@[program_certificate]
theorem computableInPolyTime_hasOddFreshEntry {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {queried batch : γ → List α}
    (hqueried : ComputableInPolyTime queried encIn (encList encA))
    (hbatch : ComputableInPolyTime batch encIn (encList encA)) :
    ComputableInPolyTime (fun a => hasOddFreshEntry (queried a) (batch a)) encIn encBool := by
  unfold hasOddFreshEntry
  apply ComputableInPolyTime.anyWithInput hbatch
  have hf : ComputableInPolyTime (fun q : γ × α => decide (q.2 ∉ queried q.1))
      (encProd encIn encA) encBool :=
    ComputableInPolyTime.decide_not
      (ComputableInPolyTime.decide_mem (hqueried.comp (.fst _ _)) (.snd _ _))
  have hc : ComputableInPolyTime
      (fun q : γ × α => (batch q.1).countP (fun x => decide (x = q.2)))
      (encProd encIn encA) encUnary :=
    ComputableInPolyTime.countPWithInput (hbatch.comp (.fst _ _))
      (ComputableInPolyTime.decide_eq' (.snd _ _)
        ((ComputableInPolyTime.snd encIn encA).comp (.fst _ _)))
  exact ComputableInPolyTime.bool_and.comp (hf.prod (ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.unary_mod' hc (.const 2)) (.const 1)))

/-! ### Completeness and correspondence with `Primitives.AggregateMAC` -/

/-- Characterization of `hasOddFreshEntry` as existential unqueried odd multiplicity. -/
theorem hasOddFreshEntry_iff {α : Type} [DecidableEq α] (queried batch : List α) :
    hasOddFreshEntry queried batch = true ↔
      ∃ e ∈ batch, e ∉ queried ∧ batch.countP (fun x => decide (x = e)) % 2 = 1 := by
  simp [hasOddFreshEntry, List.any_eq_true, Bool.and_eq_true]

/-- Any batch with no duplicate entries (`batch.Nodup`) containing an unqueried entry
satisfies `hasOddFreshEntry`. -/
theorem hasOddFreshEntry_of_nodup {α : Type} [DecidableEq α] {queried batch : List α}
    (hnodup : batch.Nodup) {e : α} (he : e ∈ batch) (hfresh : e ∉ queried) :
    hasOddFreshEntry queried batch = true := by
  refine (hasOddFreshEntry_iff queried batch).mpr ⟨e, he, hfresh, ?_⟩
  have hcount : batch.countP (fun x => decide (x = e)) = 1 := by
    simpa only [List.count_eq_countP, beq_eq_decide] using List.count_eq_one_of_mem hnodup he
  rw [hcount]

/-- Combining finite `n`-bit tags via `Cslib.BitString.listXor` computes
`Primitives.AggregateMAC.aggMac` over `BitString n`. -/
theorem listXor_eq_ofFn_aggMac {K : Type} {n m : ℕ}
    (eval : Entry K (BitString n) → BitString n) (entries : Fin m → Entry K (BitString n)) :
    Cslib.BitString.listXor n (List.ofFn fun i => List.ofFn (eval (entries i))) =
      List.ofFn (aggMac eval entries) := by
  unfold aggMac
  simpa only [BitString.ofList_ofFn] using
    Cslib.BitString.listXor_eq_ofFn_sum n fun i => List.ofFn (eval (entries i))

/-- Word-level verification of a multi-key batch coincides with `Primitives.AggregateMAC.aggVerify`
for `PRF.atLevel family n` when keys, messages, and candidate tag have the declared bit widths. -/
theorem aggMacMultiVerifyWord_eq_aggVerify
    {family : List Bool → List Bool → List Bool} {t n : ℕ} {keys : List Bool}
    (hkeys : keys.length = t * n)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {attempt : AggMacForgery (Entry (Fin t) (List Bool))}
    (hbatch : ∀ e ∈ attempt.batch, e.msg.length = n) (htag : attempt.tag.length = n) :
    aggMacMultiVerifyWord family n keys attempt = true ↔
      aggVerify
        (fun e : Entry (Fin t) (BitString n) =>
          PRF.atLevel family n (BitString.ofList n (keyBlock n e.key keys)) e.msg)
        (fun i : Fin attempt.batch.length =>
          ⟨attempt.batch[i].key, BitString.ofList n attempt.batch[i].msg⟩)
        (BitString.ofList n attempt.tag) := by
  have hall : attempt.batch.all (fun e => e.msg.length == n) = true :=
    List.all_eq_true.mpr fun e he => beq_iff_eq.mpr (hbatch e he)
  have htagb : (attempt.tag.length == n) = true := beq_iff_eq.mpr htag
  have hitem (x : Fin attempt.batch.length) :
      aggMacMultiTagWord family n keys attempt.batch[x] =
        List.ofFn (PRF.atLevel family n
          (BitString.ofList n (keyBlock n attempt.batch[x].key keys))
          (BitString.ofList n attempt.batch[x].msg)) := by
    have hm := hbatch attempt.batch[x] (List.getElem_mem x.isLt)
    have hkl : (keyBlock n attempt.batch[x].key keys).length = n :=
      length_keyBlock hkeys attempt.batch[x].key.isLt
    have hfl : (family (keyBlock n attempt.batch[x].key keys) attempt.batch[x].msg).length = n := by
      simpa only [hkl] using hlen _ _ (hm.trans hkl.symm)
    dsimp only [aggMacMultiTagWord, prfOracle, PRF.atLevel]
    rw [ite_eq_left hm, BitString.ofFn_ofList hkl, BitString.ofFn_ofList hm,
      BitString.ofFn_ofList hfl]
  have hmap : attempt.batch.map (aggMacMultiTagWord family n keys) =
      List.ofFn fun i : Fin attempt.batch.length =>
        List.ofFn (PRF.atLevel family n
          (BitString.ofList n (keyBlock n attempt.batch[i].key keys))
          (BitString.ofList n attempt.batch[i].msg)) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simpa [List.getElem_map, List.getElem_ofFn] using hitem ⟨i, by simpa using hi₁⟩
  simp only [aggMacMultiVerifyWord, hall, htagb, Bool.true_and, beq_iff_eq, hmap]
  rw [listXor_eq_ofFn_aggMac
    (eval := fun e : Entry (Fin t) (BitString n) =>
      PRF.atLevel family n (BitString.ofList n (keyBlock n e.key keys)) e.msg)
    (entries := fun i : Fin attempt.batch.length =>
      ⟨attempt.batch[i].key, BitString.ofList n attempt.batch[i].msg⟩)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (BitString.ofList n) h
    rw [BitString.ofList_ofFn] at h'
    exact h'
  · rw [aggVerify] at h
    rw [h, BitString.ofFn_ofList htag]

/-- Combining valid individual tags passes single-key aggregate verification
(`aggVerify_sum_of_valid` word counterpart). -/
theorem aggMacVerifyWord_combine_tags {family : List Bool → List Bool → List Bool} {n : ℕ}
    {key : List Bool} {batch : List (List Bool)} (hbatch : ∀ msg ∈ batch, msg.length = n)
    {tags : List (List Bool)} (htags : tags = batch.map (prfOracle family n key)) :
    aggMacVerifyWord family n key ⟨batch, Cslib.BitString.listXor n tags⟩ = true := by
  have hall : batch.all (fun msg => msg.length == n) = true :=
    List.all_eq_true.mpr fun m hm => beq_iff_eq.mpr (hbatch m hm)
  simp [aggMacVerifyWord, hall, htags]

/-- Combining valid individual multi-key tags passes `aggMacMultiVerifyWord`. -/
theorem aggMacMultiVerifyWord_combine_tags {family : List Bool → List Bool → List Bool} {t n : ℕ}
    {keys : List Bool} {batch : List (Entry (Fin t) (List Bool))}
    (hbatch : ∀ e ∈ batch, e.msg.length = n)
    {tags : List (List Bool)} (htags : tags = batch.map (aggMacMultiTagWord family n keys)) :
    aggMacMultiVerifyWord family n keys ⟨batch, Cslib.BitString.listXor n tags⟩ = true := by
  have hall : batch.all (fun e => e.msg.length == n) = true :=
    List.all_eq_true.mpr fun e he => beq_iff_eq.mpr (hbatch e he)
  simp [aggMacMultiVerifyWord, hall, htags]

/-- On a singleton batch `[msg]`, `aggMacVerifyWord` reduces to `prfMAC`'s verifier when the tag
and family output both have width `n`. -/
theorem aggMacVerifyWord_singleton {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {key msg tag : List Bool} (hkey : key.length = n) (hmsg : msg.length = n)
    (htag : tag.length = n) :
    aggMacVerifyWord family n key ⟨[msg], tag⟩ = (prfMAC family hpoly).verify key msg tag := by
  have hfl : (family key msg).length = n := by
    simpa only [hkey] using hlen key msg (hmsg.trans hkey.symm)
  have hxor : Cslib.BitString.listXor n [prfOracle family n key msg] = family key msg := by
    simp only [prfOracle, hmsg, ↓reduceIte]
    have h1 : [family key msg] = List.ofFn (fun _ : Fin 1 => family key msg) := rfl
    rw [h1, Cslib.BitString.listXor_eq_ofFn_sum]
    simpa only [Fin.sum_univ_one] using BitString.ofFn_ofList hfl
  simp [aggMacVerifyWord, hkey, hmsg, htag, hxor, prfMAC, prfMACOver]

end Cslib.Crypto.AggregateMAC
