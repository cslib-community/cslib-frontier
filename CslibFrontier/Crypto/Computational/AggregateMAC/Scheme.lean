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
# Aggregate Message Authentication Codes: word-level algorithms and completeness

Word-level binary algorithms, plain polynomial-time certificates (`ComputableInPolyTime`), and
algebraic correspondence theorems building on `Cslib.Crypto.Primitives.AggregateMAC`,
`Cslib.Crypto.prfOracle`, `Cslib.Crypto.keyBlock`, and `Cslib.BitString.listXor`.

In Katz–Lindell additive XOR aggregate MACs, individual MAC tags for key-message pairs are
evaluated with a keyed function family (`aggMacTagWord`, `aggMacMultiTagWord`), combined across a
batch by fixed-width bitwise XOR (`aggMacCombineWord`), and verified by recomputing and comparing
the XOR aggregate (`aggMacVerifyWord`, `aggMacMultiVerifyWord`). The computable existential
odd-multiplicity freshness test `hasOddFreshEntry` rejects forged batches unless at least one
unqueried entry occurs an odd number of times.

## Main definitions

* `Cslib.Crypto.AggregateMAC.encAggBatch`, `encAggForgery`, `encMultiAggEntry`,
  `encMultiAggBatch`, `encMultiAggForgery`, `AggVerifyInput`, `encAggVerifyInput`,
  `MultiAggVerifyInput`, `encMultiAggVerifyInput`: multi-tape encodings for single-key and `t`-key
  batches, candidate forgeries, and structured verifier inputs.
* `Cslib.Crypto.AggregateMAC.aggMacTagWord`, `aggMacCombineWord`, `aggMacVerifyWord`: word-level
  single-key tagging, XOR aggregation, and batch verification.
* `Cslib.Crypto.AggregateMAC.aggMacMultiTagWord`, `aggMacMultiVerifyWord`: multi-key (`t`-sender)
  tagging via `Cslib.Crypto.keyBlock` and aggregate verification.
* `Cslib.Crypto.AggregateMAC.hasOddFreshEntry`: computable freshness predicate checking whether
  a batch contains an unqueried entry of odd multiplicity.

## Main results

* `Cslib.Crypto.AggregateMAC.computableInPolyTime_aggMacTagWord`,
  `computableInPolyTime_aggMacCombineWord`, `computableInPolyTime_aggMacVerifyWord`,
  `computableInPolyTime_aggMacMultiTagWord`, `computableInPolyTime_aggMacMultiVerifyWord`,
  `computableInPolyTime_hasOddFreshEntry`: deterministic polynomial-time certificates.
* `Cslib.Crypto.AggregateMAC.aggMacCombineWord_eq_ofFn_aggMac`,
  `aggMacMultiVerifyWord_eq_aggVerify`, `aggMacVerifyWord_combine_tags`,
  `aggMacMultiVerifyWord_combine_tags`, `aggMacVerifyWord_singleton`: algebraic correspondence
  with `Cslib.Crypto.Primitives.AggregateMAC` and `Cslib.Crypto.prfMAC`.

## Scope

This module defines the deterministic word-level aggregate MAC operations, their efficiency
certificates, and completeness / `Primitives.AggregateMAC` bridges. Adaptive chosen-message
security games, reductions to `PseudorandomFunction`, and attack boundaries live in
`CslibFrontier.Crypto.Computational.AggregateMAC.Security`. No `references.bib` entry is added here
and no section or theorem locators are cited (`locator not verified`).

## References

* Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*, CT-RSA 2008.
-/

@[expose] public section

namespace Cslib.Crypto.AggregateMAC

open Turing.MultiTapeTM
open Cslib.Crypto.Primitives.AggregateMAC

/-! ### Encodings -/

/-- Multi-tape encoding of a single-key message batch `List (List Bool)`. -/
abbrev encAggBatch : List (List Bool) ↪ List Bool :=
  encList encBits

/-- Multi-tape encoding of a single-key forgery attempt `(batch, tag)`. -/
abbrev encAggForgery : (List (List Bool) × List Bool) ↪ List Bool :=
  encProd encAggBatch encBits

/-- Multi-tape encoding of a multi-key entry `(sender, msg) : Fin t × List Bool`. -/
abbrev encMultiAggEntry (t : ℕ) : (Fin t × List Bool) ↪ List Bool :=
  encProd (encFinEnum (Fin t)) encBits

/-- Multi-tape encoding of a multi-key entry batch `List (Fin t × List Bool)`. -/
abbrev encMultiAggBatch (t : ℕ) : List (Fin t × List Bool) ↪ List Bool :=
  encList (encMultiAggEntry t)

/-- Multi-tape encoding of a multi-key forgery attempt `(batch, tag)`. -/
abbrev encMultiAggForgery (t : ℕ) : (List (Fin t × List Bool) × List Bool) ↪ List Bool :=
  encProd (encMultiAggBatch t) encBits

/-- Structured input record for verifying a single-key aggregate MAC (`aggMacVerifyWord`). -/
structure AggVerifyInput where
  /-- Tag bit-width parameter `n`. -/
  param : ℕ
  /-- Secret key word. -/
  key : List Bool
  /-- Candidate message batch. -/
  batch : List (List Bool)
  /-- Candidate aggregate tag word. -/
  tag : List Bool

/-- Multi-tape encoding of `AggVerifyInput` as `(param, key, batch, tag)`. -/
enc_structure encAggVerifyInput : AggVerifyInput where
  param : encUnary, key : encBits, batch : encAggBatch, tag : encBits

/-- Structured input record for verifying a `t`-key aggregate MAC (`aggMacMultiVerifyWord`). -/
structure MultiAggVerifyInput (t : ℕ) where
  /-- Tag bit-width parameter `n`. -/
  param : ℕ
  /-- Concatenated `t * n`-bit sender keys. -/
  keys : List Bool
  /-- Candidate `(sender, msg)` entry batch. -/
  batch : List (Fin t × List Bool)
  /-- Candidate aggregate tag word. -/
  tag : List Bool

/-- Multi-tape encoding of `MultiAggVerifyInput t` as `(param, keys, batch, tag)`. -/
enc_structure encMultiAggVerifyInput (t : ℕ) : MultiAggVerifyInput t where
  param : encUnary, keys : encBits, batch : (encMultiAggBatch t), tag : encBits

/-! ### Word-level tagging, XOR aggregation, verification, and freshness -/

/-- Compute an individual `n`-bit MAC tag for message `msg` under key `key` via `prfOracle`. -/
def aggMacTagWord (family : List Bool → List Bool → List Bool) (n : ℕ)
    (key msg : List Bool) : List Bool :=
  prfOracle family n key msg

/-- Aggregate a list of tag words by fixed-width `n`-bit XOR (`Cslib.BitString.listXor`),
padding missing bits with `false` and truncating longer rows to `n` bits. -/
def aggMacCombineWord (n : ℕ) (tags : List (List Bool)) : List Bool :=
  Cslib.BitString.listXor n tags

/-- Verify a single-key aggregate MAC `(batch, tag)` at width `n`: all messages must have length
`n`, `tag` must have length `n`, and the XOR of individual tags must equal `tag`. -/
def aggMacVerifyWord (family : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool)
    (batch : List (List Bool)) (tag : List Bool) : Bool :=
  batch.all (fun msg => msg.length == n) && (tag.length == n) &&
    (aggMacCombineWord n (batch.map (aggMacTagWord family n key)) == tag)

/-- Compute an individual `n`-bit MAC tag for `(sender, msg)` using the `sender`-th `n`-bit block
of `keys` (`Cslib.Crypto.keyBlock`). -/
def aggMacMultiTagWord (family : List Bool → List Bool → List Bool) {t : ℕ} (n : ℕ)
    (keys : List Bool) (entry : Fin t × List Bool) : List Bool :=
  aggMacTagWord family n (keyBlock n entry.1 keys) entry.2

/-- Verify a multi-key aggregate MAC `(batch, tag)` at width `n`: all entry messages must have
length `n`, `tag` must have length `n`, and the XOR of per-entry tags must equal `tag`. -/
def aggMacMultiVerifyWord (family : List Bool → List Bool → List Bool) {t : ℕ} (n : ℕ)
    (keys : List Bool) (batch : List (Fin t × List Bool)) (tag : List Bool) : Bool :=
  batch.all (fun e => e.2.length == n) && (tag.length == n) &&
    (aggMacCombineWord n (batch.map (aggMacMultiTagWord family n keys)) == tag)

/-- Computable Katz–Lindell freshness predicate: `batch` contains at least one entry that was
never queried (`e ∉ queried`) and appears an odd number of times in `batch`. -/
def hasOddFreshEntry {α : Type} [DecidableEq α] (queried batch : List α) : Bool :=
  batch.any fun e => decide (e ∉ queried) && decide (batch.countP (fun x => decide (x = e)) % 2 = 1)

/-! ### Polynomial-time certificates -/

/-- `aggMacTagWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacTagWord {γ : Type} {encIn : γ ↪ List Bool}
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : γ → ℕ} {key msg : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hkey : ComputableInPolyTime key encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    ComputableInPolyTime (fun a => aggMacTagWord family (n a) (key a) (msg a)) encIn encBits :=
  computableInPolyTime_prfOracle_comp hfamily hn hkey hmsg

/-- `aggMacCombineWord` is computable in deterministic polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_aggMacCombineWord {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {tags : γ → List (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (htags : ComputableInPolyTime tags encIn (encList encBits)) :
    ComputableInPolyTime (fun a => aggMacCombineWord (n a) (tags a)) encIn encBits := by
  unfold aggMacCombineWord
  exact ComputableInPolyTime.bitsXorWithInput hn htags

/-- `aggMacVerifyWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacVerifyWord
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : AggVerifyInput => aggMacVerifyWord family p.param p.key p.batch p.tag)
      encAggVerifyInput encBool := by
  unfold aggMacVerifyWord aggMacCombineWord aggMacTagWord prfOracle
  have hall : ComputableInPolyTime
      (fun p : AggVerifyInput => p.batch.all (fun msg => msg.length == p.param))
      encAggVerifyInput encBool := by
    apply ComputableInPolyTime.allWithInput (by fun_prop)
    fun_prop
  have htags : ComputableInPolyTime
      (fun p : AggVerifyInput =>
        p.batch.map (fun msg => if msg.length == p.param then family p.key msg else []))
      encAggVerifyInput (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput (by fun_prop)
    have hf : ComputableInPolyTime
        (fun q : AggVerifyInput × List Bool => family q.1.key q.2)
        (encProd encAggVerifyInput encBits) encBits :=
      hfamily.comp (g := fun q : AggVerifyInput × List Bool => (q.1.key, q.2)) (by fun_prop)
    fun_prop
  have hxor := ComputableInPolyTime.bitsXorWithInput
    (width := fun p : AggVerifyInput => p.param) (by fun_prop) htags
  have heq : (fun p : AggVerifyInput =>
      p.batch.all (fun msg => msg.length == p.param) && (p.tag.length == p.param) &&
        (Cslib.BitString.listXor p.param
          (p.batch.map (fun msg => if msg.length = p.param then family p.key msg else [])) ==
          p.tag)) =
      (fun p : AggVerifyInput =>
        p.batch.all (fun msg => msg.length == p.param) && (p.tag.length == p.param) &&
          (Cslib.BitString.listXor p.param
            (p.batch.map (fun msg => if msg.length == p.param then family p.key msg else [])) ==
            p.tag)) := by
    funext p; simp
  rw [heq]
  fun_prop

/-- `aggMacMultiTagWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacMultiTagWord {γ : Type} {encIn : γ ↪ List Bool}
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {t : ℕ} {n : γ → ℕ} {keys : γ → List Bool} {entry : γ → Fin t × List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hkeys : ComputableInPolyTime keys encIn encBits)
    (hentry : ComputableInPolyTime entry encIn (encMultiAggEntry t)) :
    ComputableInPolyTime
      (fun a => aggMacMultiTagWord family (n a) (keys a) (entry a)) encIn encBits := by
  unfold aggMacMultiTagWord
  have hi : ComputableInPolyTime (fun a => ((entry a).1 : ℕ)) encIn encUnary :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin t)) (encOut := encUnary)
      Fin.val).comp (hentry.fst')
  have hkey : ComputableInPolyTime (fun a => keyBlock (n a) (entry a).1 (keys a)) encIn encBits :=
    (hkeys.bitsDropWithInput (hi.unary_mul' hn)).bitsTakeWithInput hn
  exact computableInPolyTime_aggMacTagWord hfamily hn hkey hentry.snd'

/-- `aggMacMultiVerifyWord` is computable in deterministic polynomial time when `family` is. -/
@[program_certificate]
theorem computableInPolyTime_aggMacMultiVerifyWord {t : ℕ}
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : MultiAggVerifyInput t =>
        aggMacMultiVerifyWord family p.param p.keys p.batch p.tag)
      (encMultiAggVerifyInput t) encBool := by
  unfold aggMacMultiVerifyWord aggMacCombineWord
  have hall : ComputableInPolyTime
      (fun p : MultiAggVerifyInput t => p.batch.all (fun e => e.2.length == p.param))
      (encMultiAggVerifyInput t) encBool := by
    apply ComputableInPolyTime.allWithInput (by fun_prop)
    fun_prop
  have htags : ComputableInPolyTime
      (fun p : MultiAggVerifyInput t =>
        p.batch.map (aggMacMultiTagWord family p.param p.keys))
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

/-- `aggMacCombineWord n tags` always produces an `n`-bit word. -/
@[simp] theorem length_aggMacCombineWord (n : ℕ) (tags : List (List Bool)) :
    (aggMacCombineWord n tags).length = n :=
  Cslib.BitString.length_listXor n tags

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
  have hcount : ∀ {xs : List α}, xs.Nodup → e ∈ xs → xs.countP (fun x => decide (x = e)) = 1 := by
    intro xs hnd hm
    induction xs with
    | nil => simp at hm
    | cons y ys ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hys
      · have hz : ys.countP (fun x => decide (x = e)) = 0 :=
          List.countP_eq_zero.mpr fun z hz => by
            simp only [decide_eq_true_eq]
            exact fun hze => hnd.1 (hze ▸ hz)
        rw [List.countP_cons]
        simp [hz]
      · have hne : ¬ (y = e) := fun hye => hnd.1 (hye ▸ hys)
        rw [List.countP_cons, ih hnd.2 hys]
        simp [hne]
  rw [hcount hnodup he]

/-- Combining finite `n`-bit tags via `aggMacCombineWord` computes `Primitives.AggregateMAC.aggMac`
over `BitString n`. -/
theorem aggMacCombineWord_eq_ofFn_aggMac {K : Type} {n m : ℕ}
    (eval : K × BitString n → BitString n) (entries : Fin m → K × BitString n) :
    aggMacCombineWord n (List.ofFn fun i => List.ofFn (eval (entries i))) =
      List.ofFn (aggMac (fun e : Entry K (BitString n) => eval (e.key, e.msg))
        fun i => ⟨(entries i).1, (entries i).2⟩) := by
  unfold aggMacCombineWord aggMac
  simpa only [BitString.ofList_ofFn] using
    Cslib.BitString.listXor_eq_ofFn_sum n fun i => List.ofFn (eval (entries i))

/-- Word-level verification of a multi-key batch coincides with `Primitives.AggregateMAC.aggVerify`
for `PRF.atLevel family n` when keys, messages, and candidate tag have the declared bit widths. -/
theorem aggMacMultiVerifyWord_eq_aggVerify
    {family : List Bool → List Bool → List Bool} {t n : ℕ} {keys : List Bool}
    (hkeys : keys.length = t * n)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {batch : List (Fin t × List Bool)} (hbatch : ∀ e ∈ batch, e.2.length = n)
    {tag : List Bool} (htag : tag.length = n) :
    aggMacMultiVerifyWord family n keys batch tag = true ↔
      aggVerify
        (fun e : Entry (Fin t) (BitString n) =>
          PRF.atLevel family n (BitString.ofList n (keyBlock n e.key keys)) e.msg)
        (fun i : Fin batch.length => ⟨batch[i].1, BitString.ofList n batch[i].2⟩)
        (BitString.ofList n tag) := by
  have hall : batch.all (fun e => e.2.length == n) = true :=
    List.all_eq_true.mpr fun e he => beq_iff_eq.mpr (hbatch e he)
  have htagb : (tag.length == n) = true := beq_iff_eq.mpr htag
  have hitem (x : Fin batch.length) :
      aggMacMultiTagWord family n keys batch[x] =
        List.ofFn (PRF.atLevel family n (BitString.ofList n (keyBlock n batch[x].1 keys))
          (BitString.ofList n batch[x].2)) := by
    have hm := hbatch batch[x] (List.getElem_mem x.isLt)
    have hkl : (keyBlock n batch[x].1 keys).length = n := length_keyBlock hkeys batch[x].1.isLt
    have hfl : (family (keyBlock n batch[x].1 keys) batch[x].2).length = n := by
      simpa only [hkl] using hlen _ _ (hm.trans hkl.symm)
    dsimp only [aggMacMultiTagWord, aggMacTagWord, prfOracle, PRF.atLevel]
    rw [ite_eq_left hm, BitString.ofFn_ofList hkl, BitString.ofFn_ofList hm,
      BitString.ofFn_ofList hfl]
  have hmap : batch.map (aggMacMultiTagWord family n keys) =
      List.ofFn fun i : Fin batch.length =>
        List.ofFn (PRF.atLevel family n (BitString.ofList n (keyBlock n batch[i].1 keys))
          (BitString.ofList n batch[i].2)) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simpa [List.getElem_map, List.getElem_ofFn] using hitem ⟨i, by simpa using hi₁⟩
  simp only [aggMacMultiVerifyWord, hall, htagb, Bool.true_and, beq_iff_eq, hmap]
  rw [aggMacCombineWord_eq_ofFn_aggMac
    (eval := fun p : Fin t × BitString n =>
      PRF.atLevel family n (BitString.ofList n (keyBlock n p.1 keys)) p.2)
    (entries := fun i : Fin batch.length => (batch[i].1, BitString.ofList n batch[i].2))]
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
    {tags : List (List Bool)} (htags : tags = batch.map (aggMacTagWord family n key)) :
    aggMacVerifyWord family n key batch (aggMacCombineWord n tags) = true := by
  have hall : batch.all (fun msg => msg.length == n) = true :=
    List.all_eq_true.mpr fun m hm => beq_iff_eq.mpr (hbatch m hm)
  simp [aggMacVerifyWord, hall, htags]

/-- Combining valid individual multi-key tags passes `aggMacMultiVerifyWord`. -/
theorem aggMacMultiVerifyWord_combine_tags {family : List Bool → List Bool → List Bool} {t n : ℕ}
    {keys : List Bool} {batch : List (Fin t × List Bool)}
    (hbatch : ∀ e ∈ batch, e.2.length = n)
    {tags : List (List Bool)} (htags : tags = batch.map (aggMacMultiTagWord family n keys)) :
    aggMacMultiVerifyWord family n keys batch (aggMacCombineWord n tags) = true := by
  have hall : batch.all (fun e => e.2.length == n) = true :=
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
    aggMacVerifyWord family n key [msg] tag = (prfMAC family hpoly).verify key msg tag := by
  have hfl : (family key msg).length = n := by
    simpa only [hkey] using hlen key msg (hmsg.trans hkey.symm)
  have hxor : aggMacCombineWord n [aggMacTagWord family n key msg] = family key msg := by
    simp only [aggMacCombineWord, aggMacTagWord, prfOracle, hmsg, ↓reduceIte]
    have h1 : [family key msg] = List.ofFn (fun _ : Fin 1 => family key msg) := rfl
    rw [h1, Cslib.BitString.listXor_eq_ofFn_sum]
    simpa only [Fin.sum_univ_one] using BitString.ofFn_ofList hfl
  simp [aggMacVerifyWord, hkey, hmsg, htag, hxor, prfMAC, prfMACOver]

end Cslib.Crypto.AggregateMAC
