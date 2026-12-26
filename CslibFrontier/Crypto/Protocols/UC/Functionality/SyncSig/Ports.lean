/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified Binary Word Ports for `fsyncSig`

Defines canonical sorted-list binary encodings and total polynomial-time decoders for finite sets
over arbitrary word-encoded element types (`encSortedFinset`, `sortedFinsetDecoder`), together with
total binary `WordPort` presentations for the `n`-party synchronous PKI hybrid functionality
`fsyncSig` (`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSig.lean`) instantiated over
arbitrary-length `List Bool` message payloads (no `ComputableInPolyTime.of_finite` or
`Decoder.finite` on message payloads; `#1212`).

## Model boundary and encoding layout

* **Canonical `Finset` encoding (`encSortedFinset`):** `Finset α` is encoded via `encList enc` on
  the lexicographically sorted, duplicate-free listing `Finset.sort` pulled back along
  `enc : α ↪ List Bool` (using `LinearOrder.lift'`). Sorting by `enc` yields an injective,
  order-independent wire representation without fixing a finite message domain.
* **Binary round indices (`encNat`):** all round indices in `SyncSigIn`, `SyncSigOut`, and
  `SyncSigBackR` use binary `encNat`, while party indices `Fin n` use `WordPort.finDecoder n`
  (`encFinEnum (Fin n)`).
* **Model boundary:** party count `n` is a fixed constant with `[NeZero n]` (intrinsic to any total
  party word port `WordPort (Fin n × In) (Option Out)`). All ports live in this library's
  static-corruption, pull-based word-port UC model; no equivalence with interactive Turing machine
  UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encSortedFinset`,
  `Cslib.Crypto.Protocols.UC.sortedFinsetDecoder`: canonical sorted-list encoding and total
  polynomial-time decoder for `Finset α` over any `enc : α ↪ List Bool`.
* `Cslib.Crypto.Protocols.UC.syncSigChainEquiv`,
  `Cslib.Crypto.Protocols.UC.encSyncSigChain`,
  `Cslib.Crypto.Protocols.UC.syncSigChainDecoder`: framed pair encoding and total decoder for
  `SyncSigChain n (List Bool)`.
* `Cslib.Crypto.Protocols.UC.syncSigInEquiv`,
  `Cslib.Crypto.Protocols.UC.syncSigOutEquiv`,
  `Cslib.Crypto.Protocols.UC.syncSigBackQEquiv`,
  `Cslib.Crypto.Protocols.UC.syncSigBackREquiv`: bijective payload equivalences for the party and
  backdoor interfaces of `fsyncSig`.
* `Cslib.Crypto.Protocols.UC.syncSigInPort`,
  `Cslib.Crypto.Protocols.UC.syncSigPartyPort`,
  `Cslib.Crypto.Protocols.UC.syncSigBackPort`,
  `Cslib.Crypto.Protocols.UC.syncSigIdealNetPort`: per-party, `n`-party, backdoor, and statically
  routed network word ports for `fsyncSig` over `List Bool` payloads.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encSortedFinset`,
  `Cslib.Crypto.Protocols.UC.length_encSortedFinset_subset`,
  `Cslib.Crypto.Protocols.UC.length_encSortedFinset_union_le`,
  `Cslib.Crypto.Protocols.UC.length_encSortedFinset_insert_le`,
  `Cslib.Crypto.Protocols.UC.length_encSortedFinset_image_le`,
  `Cslib.Crypto.Protocols.UC.length_encSortedFinset_biUnion_le`: exact and structural encoded
  length bounds for `encSortedFinset`.
* `Cslib.Crypto.Protocols.UC.computable_sortedFinset_sort`,
  `Cslib.Crypto.Protocols.UC.computable_sortedFinset_ofList`,
  `Cslib.Crypto.Protocols.UC.computable_sortedFinset_mem`,
  `Cslib.Crypto.Protocols.UC.computable_sortedFinset_insert`,
  `Cslib.Crypto.Protocols.UC.computable_sortedFinset_union`,
  `Cslib.Crypto.Protocols.UC.computable_sortedFinset_filter`,
  `Cslib.Crypto.Protocols.UC.computable_sortedFinset_image`: polynomial-time combinators over
  `encSortedFinset`.
* `Cslib.Crypto.Protocols.UC.length_encSyncSigChain`,
  `Cslib.Crypto.Protocols.UC.length_syncSigPartyPort_query_sendRound_le`,
  `Cslib.Crypto.Protocols.UC.length_syncSigBackPort_query_inject_le`,
  `Cslib.Crypto.Protocols.UC.length_syncSigPartyPort_reply`,
  `Cslib.Crypto.Protocols.UC.length_syncSigBackPort_reply`: query and reply bit-length bounds.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Canonical sorted-list encoding and decoder for `Finset` -/

/-- Lexicographically sorted, duplicate-free listing of a `Finset α` under the linear order pulled
back along an injective word encoding `enc : α ↪ List Bool`. -/
@[expose] def sortedFinsetList {α : Type} (enc : α ↪ List Bool) (s : Finset α) : List α :=
  letI : LinearOrder α := LinearOrder.lift' enc enc.injective
  s.sort (· ≤ ·)

/-- Membership in `sortedFinsetList enc s` agrees with membership in `s`. -/
@[simp] theorem mem_sortedFinsetList {α : Type} (enc : α ↪ List Bool) (s : Finset α) (a : α) :
    a ∈ sortedFinsetList enc s ↔ a ∈ s := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  exact Finset.mem_sort (· ≤ ·)

private theorem nodup_sortedFinsetList {α : Type} (enc : α ↪ List Bool) (s : Finset α) :
    (sortedFinsetList enc s).Nodup := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  exact Finset.sort_nodup s (· ≤ ·)

private theorem sortedFinsetList_toFinset {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (s : Finset α) : (sortedFinsetList enc s).toFinset = s := by
  ext a
  simp only [List.mem_toFinset, mem_sortedFinsetList]

private theorem sortedFinsetList_ofList {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (l : List α) :
    letI : LinearOrder α := LinearOrder.lift' enc enc.injective
    sortedFinsetList enc l.toFinset = l.dedup.insertionSort (· ≤ ·) := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (List.pairwise_insertionSort _ _) ?_
  refine ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_dedup l)).2
    fun a => ?_).trans (List.perm_insertionSort _ _).symm
  simp only [Finset.mem_sort, List.mem_toFinset, List.mem_dedup]

/-- Canonical binary encoding of `Finset α` via `encList enc` on `sortedFinsetList enc s`
(lexicographically sorted by `enc`, duplicate-free). -/
@[expose] def encSortedFinset {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    Finset α ↪ List Bool where
  toFun s := encList enc (sortedFinsetList enc s)
  inj' s₁ s₂ h := by
    have hlist := congrArg List.toFinset ((encList enc).injective h)
    rwa [sortedFinsetList_toFinset, sortedFinsetList_toFinset] at hlist

/-- Unfolding lemma for `encSortedFinset`. -/
@[simp] theorem encSortedFinset_apply {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (s : Finset α) : encSortedFinset enc s = encList enc (sortedFinsetList enc s) := rfl

@[local fun_prop] private theorem computable_enc_toBits {α γ : Type} {encIn : γ ↪ List Bool}
    (enc : α ↪ List Bool) {f : γ → α} (hf : ComputableInPolyTime f encIn enc) :
    ComputableInPolyTime (fun x => enc (f x)) encIn encBits :=
  hf.of_enc_eq fun _ => rfl

private theorem computable_encWordLe {α γ : Type} {encIn : γ ↪ List Bool}
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (γ × α) × α => decide (enc p.1.2 ≤ enc p.2))
      (encCapturedComparison encIn enc) encBool := by
  have h : ComputableInPolyTime (fun p : (γ × α) × α => (enc p.1.2, enc p.2))
      (encProd (encProd encIn enc) enc) (encProd encBits encBits) := by
    realize_ppt
  exact ComputableInPolyTime.bits_lex_le.comp h

/-- Reading the canonical sorted listing of an `encSortedFinset`-encoded set is the identity on wire
bits and hence polynomial time. -/
@[fun_prop] theorem computable_sortedFinset_sort {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {s : γ → Finset α}
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc)) :
    ComputableInPolyTime (fun x => sortedFinsetList enc (s x)) encIn (encList enc) :=
  hs.of_enc_eq fun _ => rfl

/-- Converting a framed list to `Finset α` under `encSortedFinset` is polynomial time (via
`List.dedup` followed by `List.insertionSort` along `enc`). -/
@[fun_prop] theorem computable_sortedFinset_ofList {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {l : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList enc)) :
    ComputableInPolyTime (fun x => (l x).toFinset) encIn (encSortedFinset enc) := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  have hsort : ComputableInPolyTime (fun x => (l x).dedup.insertionSort (· ≤ ·))
      encIn (encList enc) :=
    ComputableInPolyTime.insertionSortWithInput (ComputableInPolyTime.dedup hl)
      (computable_encWordLe enc)
  exact hsort.of_enc_eq fun x => congrArg (encList enc) (sortedFinsetList_ofList enc (l x))

/-- Total polynomial-time decoder for `encSortedFinset enc`: splits the word with `Decoder.list D`
and converts to a `Finset`. -/
@[expose] def sortedFinsetDecoder {α : Type} [DecidableEq α] {enc : α ↪ List Bool}
    (D : Decoder enc) : Decoder (encSortedFinset enc) where
  decode w := ((Decoder.list D).decode w).toFinset
  decode_enc s := by
    change ((Decoder.list D).decode (encList enc (sortedFinsetList enc s))).toFinset = s
    rw [(Decoder.list D).decode_enc, sortedFinsetList_toFinset]
  computable :=
    (computable_sortedFinset_ofList (Decoder.list D).computableInPolyTime).exists_degree

/-- Exact encoded bit length of `encSortedFinset enc s`. -/
theorem length_encSortedFinset {α : Type} [DecidableEq α] (enc : α ↪ List Bool) (s : Finset α) :
    (encSortedFinset enc s).length = ∑ x ∈ s, (2 * (enc x).length + 1) := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  rw [encSortedFinset_apply, Cslib.Encoding.length_encList,
    ← List.sum_toFinset _ (nodup_sortedFinsetList enc s), sortedFinsetList_toFinset,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one,
    sortedFinsetList, Finset.length_sort]

/-- The empty `Finset` encodes to the empty bit string. -/
theorem length_encSortedFinset_empty {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    (encSortedFinset enc ∅).length = 0 := by
  simp only [length_encSortedFinset, Finset.sum_empty]

/-- Subset monotonicity for `encSortedFinset` encoded length. -/
theorem length_encSortedFinset_subset {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    {s t : Finset α} (h : s ⊆ t) :
    (encSortedFinset enc s).length ≤ (encSortedFinset enc t).length := by
  rw [length_encSortedFinset, length_encSortedFinset]
  exact Finset.sum_le_sum_of_subset h

/-- Subadditivity of `encSortedFinset` encoded length under union. -/
theorem length_encSortedFinset_union_le {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (s t : Finset α) :
    (encSortedFinset enc (s ∪ t)).length ≤
      (encSortedFinset enc s).length + (encSortedFinset enc t).length := by
  rw [length_encSortedFinset, length_encSortedFinset, length_encSortedFinset]
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun x => 2 * (enc x).length + 1)
  omega

/-- Inserting one element `a` increases `encSortedFinset` length by at most
`2 * (enc a).length + 1`. -/
theorem length_encSortedFinset_insert_le {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (a : α) (s : Finset α) :
    (encSortedFinset enc (insert a s)).length ≤
      (encSortedFinset enc s).length + (2 * (enc a).length + 1) := by
  rw [length_encSortedFinset, length_encSortedFinset]
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    exact Nat.le_add_right _ _
  · rw [Finset.sum_insert ha, Nat.add_comm]

/-- Image along a non-expanding map does not increase `encSortedFinset` encoded length. -/
theorem length_encSortedFinset_image_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) {f : α → β}
    (hf : ∀ a, (encB (f a)).length ≤ (encA a).length) (s : Finset α) :
    (encSortedFinset encB (s.image f)).length ≤ (encSortedFinset encA s).length := by
  rw [length_encSortedFinset, length_encSortedFinset]
  refine (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
  exact Finset.sum_le_sum fun a _ => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hf a)) 1

/-- Subadditivity of `encSortedFinset` encoded length under `Finset.biUnion`. -/
theorem length_encSortedFinset_biUnion_le {ι α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (I : Finset ι) (f : ι → Finset α) :
    (encSortedFinset enc (I.biUnion f)).length ≤ ∑ i ∈ I, (encSortedFinset enc (f i)).length := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, length_encSortedFinset_empty, Finset.sum_empty, le_rfl]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (length_encSortedFinset_union_le enc _ _).trans (Nat.add_le_add_left ih _)

/-- Membership in a computed `encSortedFinset` is polynomial time. -/
@[fun_prop] theorem computable_sortedFinset_mem {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {a : γ → α} {s : γ → Finset α}
    (ha : ComputableInPolyTime a encIn enc)
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc)) :
    ComputableInPolyTime (fun x => decide (a x ∈ s x)) encIn encBool :=
  (ComputableInPolyTime.decide_mem (computable_sortedFinset_sort hs) ha).of_enc_eq fun x =>
    congrArg encBool (by simp only [mem_sortedFinsetList])

/-- Inserting a computed element into a computed `encSortedFinset` is polynomial time. -/
@[fun_prop] theorem computable_sortedFinset_insert {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {a : γ → α} {s : γ → Finset α}
    (ha : ComputableInPolyTime a encIn enc)
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc)) :
    ComputableInPolyTime (fun x => insert (a x) (s x)) encIn (encSortedFinset enc) :=
  (computable_sortedFinset_ofList (ha.cons' (computable_sortedFinset_sort hs))).of_enc_eq fun x =>
    congrArg (encSortedFinset enc) (by simp only [List.toFinset_cons, sortedFinsetList_toFinset])

/-- Union of two computed `encSortedFinset`s is polynomial time. -/
@[fun_prop] theorem computable_sortedFinset_union {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {s t : γ → Finset α}
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc))
    (ht : ComputableInPolyTime t encIn (encSortedFinset enc)) :
    ComputableInPolyTime (fun x => s x ∪ t x) encIn (encSortedFinset enc) :=
  (computable_sortedFinset_ofList
    ((computable_sortedFinset_sort hs).listAppend' (computable_sortedFinset_sort ht))).of_enc_eq
    fun x => congrArg (encSortedFinset enc)
      (by simp only [List.toFinset_append, sortedFinsetList_toFinset])

/-- Filtering a computed `encSortedFinset` by a polynomial-time captured predicate is polynomial
time. -/
theorem computable_sortedFinset_filter {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {s : γ → Finset α}
    {p : γ → α → Bool}
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc))
    (hp : ComputableInPolyTime (fun q : γ × α => p q.1 q.2) (encProd encIn enc) encBool) :
    ComputableInPolyTime (fun x => (s x).filter fun a => p x a = true)
      encIn (encSortedFinset enc) :=
  (computable_sortedFinset_ofList
    (ComputableInPolyTime.filterWithInput (computable_sortedFinset_sort hs) hp)).of_enc_eq fun x =>
    congrArg (encSortedFinset enc) <| Finset.ext fun a => by
      simp only [List.mem_toFinset, List.mem_filter, mem_sortedFinsetList, Finset.mem_filter]

/-- Image of a computed `encSortedFinset` under a polynomial-time map is polynomial time. -/
theorem computable_sortedFinset_image {α β γ : Type} [DecidableEq α] [DecidableEq β]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {s : γ → Finset α} {f : γ → α → β}
    (hs : ComputableInPolyTime s encIn (encSortedFinset encA))
    (hf : ComputableInPolyTime (fun q : γ × α => f q.1 q.2) (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => (s x).image (f x)) encIn (encSortedFinset encB) :=
  (computable_sortedFinset_ofList
    (ComputableInPolyTime.mapWithInput (computable_sortedFinset_sort hs) hf)).of_enc_eq fun x =>
    congrArg (encSortedFinset encB) <| Finset.ext fun b => by
      simp only [List.mem_toFinset, List.mem_map, mem_sortedFinsetList, Finset.mem_image]

/-! ### `SyncSigChain` and interface equivalences and word ports -/

/-- Bijective equivalence between `SyncSigChain n (List Bool)` and `List Bool × List (Fin n)`. -/
@[expose] def syncSigChainEquiv (n : ℕ) :
    SyncSigChain n (List Bool) ≃ List Bool × List (Fin n) :=
  port_equiv% (SyncSigChain n (List Bool) ≃ List Bool × List (Fin n))
    | ⟨msg, signers⟩ <=> (msg, signers)

/-- Framed pair binary encoding of `SyncSigChain n (List Bool)` as
`encProd encBits (encList (encFinEnum (Fin n)))`: framed payload word followed by framed signer
indices. -/
@[expose] def encSyncSigChain (n : ℕ) : SyncSigChain n (List Bool) ↪ List Bool :=
  (syncSigChainEquiv n).toEmbedding.trans (encProd encBits (encList (encFinEnum (Fin n))))

/-- Total polynomial-time decoder for `encSyncSigChain n`. -/
@[expose] def syncSigChainDecoder (n : ℕ) [NeZero n] : Decoder (encSyncSigChain n) :=
  (Decoder.bits.pair (Decoder.list (WordPort.finDecoder n))).mapEquiv (syncSigChainEquiv n)

/-- Canonical sorted-set encoding shorthand for `Finset (SyncSigChain n (List Bool))`. -/
abbrev encChainSet (n : ℕ) : Finset (SyncSigChain n (List Bool)) ↪ List Bool :=
  encSortedFinset (encSyncSigChain n)

/-- Exact encoded bit length of `encSyncSigChain n ch`. -/
theorem length_encSyncSigChain {n : ℕ} (ch : SyncSigChain n (List Bool)) :
    (encSyncSigChain n ch).length =
      2 * ch.msg.length + (encList (encFinEnum (Fin n)) ch.signers).length + 1 := by
  change (encProd encBits (encList (encFinEnum (Fin n))) (ch.msg, ch.signers)).length = _
  enc_len

/-- Equivalence between `SyncSigIn n (List Bool)` and
`Option (ℕ × Finset (SyncSigChain n (List Bool)))`. -/
@[expose] def syncSigInEquiv (n : ℕ) :
    SyncSigIn n (List Bool) ≃ Option (ℕ × Finset (SyncSigChain n (List Bool))) :=
  port_equiv% (SyncSigIn n (List Bool) ≃ Option (ℕ × Finset (SyncSigChain n (List Bool))))
    | .readInbox <=> none
    | .sendRound r chains <=> some (r, chains)

/-- Equivalence between `SyncSigOut n (List Bool)` and
`Option (ℕ × Finset (SyncSigChain n (List Bool)))`. -/
@[expose] def syncSigOutEquiv (n : ℕ) :
    SyncSigOut n (List Bool) ≃ Option (ℕ × Finset (SyncSigChain n (List Bool))) :=
  port_equiv% (SyncSigOut n (List Bool) ≃ Option (ℕ × Finset (SyncSigChain n (List Bool))))
    | .ack <=> none
    | .inbox r chains <=> some (r, chains)

/-- Equivalence between `SyncSigBackQ n (List Bool)` and
`Option (Fin n ⊕ (Fin n × SyncSigChain n (List Bool)))`. -/
@[expose] def syncSigBackQEquiv (n : ℕ) :
    SyncSigBackQ n (List Bool) ≃ Option (Fin n ⊕ (Fin n × SyncSigChain n (List Bool))) :=
  port_equiv% (SyncSigBackQ n (List Bool) ≃ Option (Fin n ⊕ (Fin n × SyncSigChain n (List Bool))))
    | .advanceRound <=> none
    | .inspectParty i <=> some (.inl i)
    | .inject recipient ch <=> some (.inr (recipient, ch))

/-- Equivalence between `SyncSigBackR n (List Bool)` and
`(ℕ × Bool × Finset (SyncSigChain n (List Bool))) ⊕ (Bool ⊕ Bool)`. -/
@[expose] def syncSigBackREquiv (n : ℕ) :
    SyncSigBackR n (List Bool) ≃
      (ℕ × Bool × Finset (SyncSigChain n (List Bool))) ⊕ (Bool ⊕ Bool) :=
  port_equiv% (SyncSigBackR n (List Bool) ≃
      (ℕ × Bool × Finset (SyncSigChain n (List Bool))) ⊕ (Bool ⊕ Bool))
    | .partyView r ready outbox <=> .inl (r, ready, outbox)
    | .injected ok <=> .inr (.inl ok)
    | .advanced ok <=> .inr (.inr ok)

/-- Total binary word port for per-party `fsyncSig` inputs and outputs over `List Bool` payloads.
Round indices use binary `encNat` and chain sets use canonical `encChainSet n`. -/
@[expose] def syncSigInPort (n : ℕ) [NeZero n] :
    WordPort (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) :=
  let dPair := Decoder.nat.pair (sortedFinsetDecoder (syncSigChainDecoder n))
  WordPort.ofEquiv (syncSigInEquiv n) (Decoder.option dPair)
    (syncSigOutEquiv n) (Decoder.option dPair)

/-- Total binary `n`-party word port for `fsyncSig` over `List Bool` payloads. -/
abbrev syncSigPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × SyncSigIn n (List Bool)) (Option (SyncSigOut n (List Bool))) :=
  WordPort.party (syncSigInPort n)

/-- Total binary backdoor word port for `fsyncSig` over `List Bool` payloads. -/
@[expose] def syncSigBackPort (n : ℕ) [NeZero n] :
    WordPort (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) :=
  let dFin := WordPort.finDecoder n
  let dQ := Decoder.option (dFin.sum (dFin.pair (syncSigChainDecoder n)))
  let dR := (Decoder.nat.pair (Decoder.bool.pair
    (sortedFinsetDecoder (syncSigChainDecoder n)))).sum (Decoder.bool.sum Decoder.bool)
  WordPort.ofEquiv (syncSigBackQEquiv n) dQ (syncSigBackREquiv n) dR

/-- Statically routed network word port of `fsyncSig` over `List Bool` payloads. -/
abbrev syncSigIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool)))
      (RoutedNetR (SyncSigOut n (List Bool)) (SyncSigBackR n (List Bool))) :=
  WordPort.sum (syncSigPartyPort n) (syncSigBackPort n)

/-! ### Query and reply bit-length bounds -/

/-- The encoded chain set of `.sendRound r chains` fits within the encoded party query word. -/
theorem length_syncSigPartyPort_query_sendRound_le {n : ℕ} [NeZero n] (i : Fin n) (r : ℕ)
    (chains : Finset (SyncSigChain n (List Bool))) :
    (encChainSet n chains).length ≤ ((syncSigPartyPort n).query (i, .sendRound r chains)).length :=
  by
  change _ ≤ (encProd (encFinEnum (Fin n)) (encSilentOption (encProd encNat (encChainSet n)))
    (i, some (r, chains))).length
  enc_len

/-- The encoded chain of `.inject recipient ch` fits within the encoded backdoor query word. -/
theorem length_syncSigBackPort_query_inject_le {n : ℕ} [NeZero n] (recipient : Fin n)
    (ch : SyncSigChain n (List Bool)) :
    (encSyncSigChain n ch).length ≤ ((syncSigBackPort n).query (.inject recipient ch)).length := by
  change _ ≤ (encSilentOption (encSum (encFinEnum (Fin n))
    (encProd (encFinEnum (Fin n)) (encSyncSigChain n))) (some (.inr (recipient, ch)))).length
  enc_len

/-- Exact encoded bit length of a `syncSigPartyPort n` reply. -/
theorem length_syncSigPartyPort_reply {n : ℕ} [NeZero n] (r : Option (SyncSigOut n (List Bool))) :
    ((syncSigPartyPort n).reply r).length =
      match r with
      | none => 0
      | some .ack => 1
      | some (.inbox rd chains) => 2 * (encNat rd).length + (encChainSet n chains).length + 3 := by
  rcases r with _ | (_ | _)
  · change (encSilentOption (encSilentOption (encProd encNat (encChainSet n))) none).length = 0
    enc_len
  · change (encSilentOption (encSilentOption (encProd encNat (encChainSet n)))
      (some (some (_, _)))).length = _
    enc_len
  · change (encSilentOption (encSilentOption (encProd encNat (encChainSet n))) (some none)).length =
      1
    enc_len

/-- Exact encoded bit length of a `syncSigBackPort n` reply. -/
theorem length_syncSigBackPort_reply {n : ℕ} [NeZero n] (r : SyncSigBackR n (List Bool)) :
    ((syncSigBackPort n).reply r).length =
      match r with
      | .partyView rd _ outbox => 2 * (encNat rd).length + (encChainSet n outbox).length + 5
      | .injected _ => 3
      | .advanced _ => 3 := by
  rcases r with ⟨_, _, _⟩ | _ | _
  · change (encSum (encProd encNat (encProd encBool (encChainSet n))) (encSum encBool encBool)
      (.inl (_, _, _))).length = _
    enc_len
  · change (encSum (encProd encNat (encProd encBool (encChainSet n))) (encSum encBool encBool)
      (.inr (.inl _))).length = 3
    enc_len
  · change (encSum (encProd encNat (encProd encBool (encChainSet n))) (encSum encBool encBool)
      (.inr (.inr _))).length = 3
    enc_len

/-! ### Checked round-trip and length pins -/

private example :
    let ch : SyncSigChain 2 (List Bool) := ⟨[true, false, true], [0, 1]⟩
    let dP := (syncSigPartyPort 2).queryDecoder.decode
    let dB := (syncSigBackPort 2).queryDecoder.decode
    dP ((syncSigPartyPort 2).query (0, .sendRound 5 {ch})) = (0, .sendRound 5 {ch}) ∧
      dP ((syncSigPartyPort 2).query (1, .readInbox)) = (1, .readInbox) ∧
      dB ((syncSigBackPort 2).query (.inject 1 ch)) = .inject 1 ch ∧
      dB ((syncSigBackPort 2).query .advanceRound) = .advanceRound ∧
      ((syncSigPartyPort 2).reply (some .ack)).length = 1 ∧
      ((syncSigBackPort 2).reply (.injected false)).length = 3 ∧
      ((syncSigBackPort 2).reply (.advanced true)).length = 3 :=
  ⟨(syncSigPartyPort 2).queryDecoder.decode_enc _,
    (syncSigPartyPort 2).queryDecoder.decode_enc _,
    (syncSigBackPort 2).queryDecoder.decode_enc _,
    (syncSigBackPort 2).queryDecoder.decode_enc _,
    length_syncSigPartyPort_reply (some .ack),
    length_syncSigBackPort_reply (.injected false),
    length_syncSigBackPort_reply (.advanced true)⟩

end Cslib.Crypto.Protocols.UC

end
