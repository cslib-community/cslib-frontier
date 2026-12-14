/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochAccessProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.CheckSlot
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Clear
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Delete
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Lookup

/-!
# Large-Epoch Buffer-Trie Operations (`LargeEpochBufOpsProg`)

Intermediate Word-RAM realization building block toward `#5356`
([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) stacked atop `LargeEpochAccessProg`.
Wraps the `pBase`-addressed `BufRt` operations (`fastBufInitEmptyProg`, `fastBufLookupProg`,
`fastBufInsertProg`, `fastBufDeleteProg`, `fastBufCheckSlotProg`, and `fastBufClearStepsProg`)
with named `word_enc_structure` inputs/outputs, `Memory.FramedTriple` specs preserving
`FastLayoutReady`, and parameter-free `RealizesBounded .exact` certificates (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBufKeyArgs`,
  `FastBufLookupResult`, `FastBufInsertArgs`, `FastBufCheckSlotArgs`: word-encoded argument and
  result records for the `pBase`-addressed buffer-trie operations.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufInitEmptyProg`: `O(1)`
  zeroed-region buffer-trie header initializer (`cost ≤ 12`, `S = (fl.trieL.toBufRt role).hdrSet`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufLookupProg`,
  `FastBufReadPre`: read-only buffer-trie lookup via `pBase` (`S = ∅`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufInsertProg`,
  `FastBufInsertPre`: fresh-key buffer-trie insertion via `pBase`
  (`tr.itemAlloc < qEpochWhp fl.N`, `S = (fl.trieL.toBufRt role).ownedSet`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufDeleteProg`: lazy
  buffer-trie deletion via `pBase` (`S = (fl.trieL.toBufRt role).metaSet`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufCheckSlotProg`,
  `FastBufCheckSlotPre`: `O(1)` read-only item-slot activity check via `pBase` (`S = ∅`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufClearStepsProg`,
  `FastBufClearPre`: bounded incremental clear (`4 * (cTabWhp fl.c + 2)` steps) via `pBase`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufInitEmptyProg_framedTriple`,
  `realizesBounded_fastBufInitEmpty`: exact `Memory.FramedTriple` and `RealizesBounded .exact`
  certificates for `fastBufInitEmptyProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufLookupProg_framedTriple`,
  `realizesBounded_fastBufLookup`: exact `Memory.FramedTriple` (`S = ∅`) and
  `RealizesBounded .exact` certificates for `fastBufLookupProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufInsertProg_framedTriple`,
  `realizesBounded_fastBufInsert`: exact `Memory.FramedTriple` and `RealizesBounded .exact`
  certificates for `fastBufInsertProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufDeleteProg_framedTriple`,
  `realizesBounded_fastBufDelete`: exact `Memory.FramedTriple` and `RealizesBounded .exact`
  certificates for `fastBufDeleteProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufCheckSlotProg_framedTriple`,
  `realizesBounded_fastBufCheckSlot`: exact `Memory.FramedTriple` (`S = ∅`) and
  `RealizesBounded .exact` certificates for `fastBufCheckSlotProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufClearStepsProg_framedTriple`,
  `realizesBounded_fastBufClearSteps`: exact `Memory.FramedTriple` and `RealizesBounded .exact`
  certificates for `fastBufClearStepsProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-! ## Section 1: Argument / Result Records and Shared `BufRt` Helpers -/

/-- Three-word arguments `(pBase, role, rKey)` for `fastBufLookupProg` and
`fastBufDeleteProg`. -/
structure FastBufKeyArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Buffer-trie role index (`0` or `1`). -/
  role : ℕ
  /-- Reduced fingerprint key `rKey < 2 ^ (cTabWhp fl.c * bCharWhp fl.N)`. -/
  rKey : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBufKeyArgs`. -/
word_enc_structure encFastBufKeyArgs : FastBufKeyArgs where
  pBase : wordWords, role : wordWords, rKey : wordWords

instance : WordEncoding FastBufKeyArgs := ⟨3, encFastBufKeyArgs⟩

/-- Three-word result `(hit, b, loc)` returned by `fastBufLookupProg` and
`fastBufCheckSlotProg`. -/
structure FastBufLookupResult where
  /-- Hit flag (`1` when active entry found, `0` otherwise). -/
  hit : ℕ
  /-- Stored bucket index `b` (`0` when `hit = 0`). -/
  b : ℕ
  /-- Stored bucket-local slot index `loc` (`0` when `hit = 0`). -/
  loc : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBufLookupResult`. -/
word_enc_structure encFastBufLookupResult : FastBufLookupResult where
  hit : wordWords, b : wordWords, loc : wordWords

instance : WordEncoding FastBufLookupResult := ⟨3, encFastBufLookupResult⟩

/-- Five-word arguments `(pBase, role, rKey, b, loc)` for `fastBufInsertProg`. -/
structure FastBufInsertArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Buffer-trie role index (`0` or `1`). -/
  role : ℕ
  /-- Reduced fingerprint key `rKey < 2 ^ (cTabWhp fl.c * bCharWhp fl.N)`. -/
  rKey : ℕ
  /-- Bucket index `b < 2 ^ globalPtrBits fl.N`. -/
  b : ℕ
  /-- Bucket-local slot index `loc < 2 ^ globalPtrBits fl.N`. -/
  loc : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `FastBufInsertArgs`. -/
word_enc_structure encFastBufInsertArgs : FastBufInsertArgs where
  pBase : wordWords, role : wordWords, rKey : wordWords, b : wordWords, loc : wordWords

instance : WordEncoding FastBufInsertArgs := ⟨5, encFastBufInsertArgs⟩

/-- Three-word arguments `(pBase, role, id)` for `fastBufCheckSlotProg`. -/
structure FastBufCheckSlotArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Buffer-trie role index (`0` or `1`). -/
  role : ℕ
  /-- Item-log slot index `id`. -/
  id : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBufCheckSlotArgs`. -/
word_enc_structure encFastBufCheckSlotArgs : FastBufCheckSlotArgs where
  pBase : wordWords, role : wordWords, id : wordWords

instance : WordEncoding FastBufCheckSlotArgs := ⟨3, encFastBufCheckSlotArgs⟩

private theorem trie_valid_w {fl : FastEpochLayout} {w fr : ℕ}
    (hv : fl.Valid w fr) (role : ℕ) : (fl.trieL.toBufRt role).Valid w :=
  hv.w_eq ▸ EpochTrieLayout.toBufRt_valid hv.trie_valid role

private theorem trie_owns (fl : FastEpochLayout) (role addr : ℕ)
    (ha : addr ∈ (fl.trieL.toBufRt role).ownedSet) : fl.OwnsFastAddr addr := by
  simp only [BufRt.ownedSet, BufRt.hdrSet, BufRt.childSet, BufRt.metaSet, BufRt.itemsSet,
    BufRt.seg, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
    EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha
  split_ifs at ha
  all_goals
    rcases ha with ((ha | ha) | ha) | ha
    · rcases ha with rfl | rfl
      all_goals exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    all_goals
      dsimp only [offTrieChild, offTrieNode, offTrieItem] at ha
      exact Or.inr (Or.inr (Or.inl ⟨by wram_omega, by wram_omega⟩))

private theorem load_trie_client {fl : FastEpochLayout} {w role : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) :
    (Memory.spec 0).clientResult s (loadTrieRtProg (fl.pBase, role)) = fl.trieL.toBufRt role ∧
    (Memory.spec 0).clientState s (loadTrieRtProg (fl.pBase, role)) = s := by
  obtain ⟨_, _, hr_eq, hs_eq, _, _, hl_res, hl_st⟩ :=
    (loadTrieRtProg_framedTriple (role := role) hr).exists_eq
  exact ⟨hr_eq.trans hl_res, hs_eq.trans hl_st⟩

private theorem fast_trie_call_ready {α : Type} {w c₂ cOut : ℕ} {fl : FastEpochLayout} {role : ℕ}
    {S : Set ℕ} {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀)
    (k : BufRt → Memory.Prog α) {Q : α → Memory.State → Prop}
    (hk : Memory.FramedTriple w s₀ (k (fl.trieL.toBufRt role)) c₂ S fun r t =>
      t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧ Q r t)
    (hS : ∀ a ∈ S, fl.OwnsFastAddr a)
    (hc : 10 + c₂ ≤ cOut := by
      try dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
      omega) :
    Memory.FramedTriple w s₀ (do
      let rt ← loadTrieRtProg (fl.pBase, role)
      k rt) cOut S fun r t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧ Q r t := by
  have hl := loadTrieRtProg_framedTriple (role := role) hr
  have hstep : Memory.FramedTriple w s₀ (do
      let rt ← loadTrieRtProg (fl.pBase, role)
      k rt) (10 + c₂) S fun r t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧ Q r t := by
    refine Memory.FramedTriple.bind_same (c₂ := c₂)
      ((hl.frame_mono (Set.empty_subset S)).mono le_rfl fun _ _ ⟨hrt, ht⟩ => ?_)
    rw [hrt, ht]
    exact hk
  exact Memory.Triple.mono hstep hc fun _ t ⟨hm, ft, hwt, hq⟩ =>
    ⟨hm, hwt, ft, FastLayoutReady.of_modifies hr ft hS hm, hq⟩

private theorem fast_trie_read_res {fl : FastEpochLayout} {w role c₂ cOut : ℕ}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀)
    (k : BufRt → Memory.Prog (ℕ × (ℕ × ℕ))) (opt : Option (ℕ × ℕ))
    (hk : Memory.FramedTriple w s₀ (k (fl.trieL.toBufRt role)) c₂ ∅ fun r t =>
      t = s₀ ∧ r = match opt with | none => (0, (0, 0)) | some (b, loc) => (1, (b, loc)))
    (hc : 10 + c₂ ≤ cOut) :
    Memory.FramedTriple w s₀ (do
      let rt ← loadTrieRtProg (fl.pBase, role)
      let (hit', (b', loc')) ← k rt
      pure (⟨hit', b', loc'⟩ : FastBufLookupResult)) cOut ∅ fun r t =>
        t = s₀ ∧ r = opt.elim ⟨0, 0, 0⟩ fun p => ⟨1, p.1, p.2⟩ := by
  have hl := loadTrieRtProg_framedTriple (role := role) hr
  refine Memory.Triple.mono
    (Memory.FramedTriple.bind_same (c₂ := c₂) (hl.mono le_rfl fun _ _ ⟨hrt, ht⟩ => ?_))
    hc fun _ _ h => h
  rw [hrt, ht]
  refine Memory.FramedTriple.bind_same (c₂ := 0) (hk.mono le_rfl fun res _ ⟨ht', hres⟩ => ?_)
  subst ht' hres
  rcases opt with _ | ⟨b, loc⟩ <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-! ## Section 2: `BufTrie` Initialization, Lookup, Insertion, Deletion, Slot Check, and Clear -/

/-- Initialize buffer-trie `role < 2` on a zeroed region via `pBase` (`cost ≤ 12`,
`S = (fl.trieL.toBufRt role).hdrSet`, `¬ReadsWidth`). -/
def fastBufInitEmptyProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, role) =>
    if role < 2 then do
      let rt ← loadTrieRtProg (pBase, role)
      bufInitEmptyRtProg rt
    else
      pure ()

/-- `Memory.FramedTriple` for `fastBufInitEmptyProg` (`cost ≤ 12`,
`S = (fl.trieL.toBufRt role).hdrSet`). -/
theorem fastBufInitEmptyProg_framedTriple {fl : FastEpochLayout} {w role : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hrole : role < 2)
    (hzeroC : ∀ a ∈ (fl.trieL.toBufRt role).childSet, s₀.mem a = 0)
    (hzeroM : ∀ a ∈ (fl.trieL.toBufRt role).metaSet, s₀.mem a = 0) :
    Memory.FramedTriple w s₀ (fastBufInitEmptyProg (fl.pBase, role)) 12
      (fl.trieL.toBufRt role).hdrSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        t.mem = Function.update (Function.update s₀.mem
            ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrNA) 1)
          ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrIA) 0 ∧
        (fl.trieL.toBufRt role).MemRep emptyBufTrie t.mem := by
  have hv := hr.1
  have hbi := (bufInitEmptyRtProg_framedTriple (trie_valid_w hv role) (trie_inFrontier hv role)
    hzeroC hzeroM).wellFormed hwf
  have hbi' : Memory.FramedTriple w s₀ (bufInitEmptyRtProg (fl.trieL.toBufRt role)) 2
      (fl.trieL.toBufRt role).hdrSet fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        t.mem = Function.update (Function.update s₀.mem
            ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrNA) 1)
          ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).hdrIA) 0 ∧
        (fl.trieL.toBufRt role).MemRep emptyBufTrie t.mem :=
    Memory.Triple.mono hbi le_rfl fun _ _ ⟨hm, ⟨ft, hmem, hrep⟩, hwt⟩ =>
      ⟨hm, ft, hwt, hmem, hrep⟩
  unfold fastBufInitEmptyProg
  dsimp only
  rw [ite_eq_left hrole]
  exact fast_trie_call_ready hr bufInitEmptyRtProg hbi' fun a ha =>
    trie_owns fl role a (Or.inl (Or.inl (Or.inl ha)))

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufInitEmptyProg`. -/
theorem realizesBounded_fastBufInitEmpty :
    RealizesBounded .exact fastBufInitEmptyProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit)) (fun w (pBase, _) s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbi := realizesBounded_bufInitEmptyRt
  realize
  all_goals
    rcases d with ⟨pBase, role⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have hv := hr.1
    have htv := trie_valid_w hv role
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hv.w_ge_eleven)
    obtain ⟨hl_res, hl_st⟩ := load_trie_client (role := role) hr
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨Nat.one_le_of_lt hv.w_ge_eleven, htv.fits_hdrNA, htv.fits_hdrIA⟩

/-- Shared Word-RAM safety precondition for `fastBufLookupProg` and `fastBufDeleteProg`. -/
@[expose] def FastBufReadPre (w : ℕ) (args : FastBufKeyArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (tr : BufTrie) (mapFn : ℕ → Option (ℕ × ℕ)),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ args.role < 2 ∧
    (fl.trieL.toBufRt args.role).MemRep tr s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn

/-- Read-only buffer-trie lookup on role `role < 2` via `pBase` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = ∅`, `¬ReadsWidth`). -/
def fastBufLookupProg : FastBufKeyArgs → Memory.Prog FastBufLookupResult
  | args =>
    if args.role < 2 then do
      let rt ← loadTrieRtProg (args.pBase, args.role)
      let (hit, (b, loc)) ← bufLookupRtProg (rt, args.rKey)
      pure (⟨hit, b, loc⟩ : FastBufLookupResult)
    else
      pure ⟨0, 0, 0⟩

/-- Read-only `Memory.FramedTriple` for `fastBufLookupProg` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = ∅`). -/
theorem fastBufLookupProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {args : FastBufKeyArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s₀ (fastBufLookupProg args) (2 * cTabWhp fl.c + 18) ∅ fun r t =>
      t = s₀ ∧ r = match bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey with
        | none => ⟨0, 0, 0⟩ | some (b, loc) => ⟨1, b, loc⟩ := by
  have hv := hr.1
  have hlu := bufLookupRtProg_framedTriple (rKey := args.rKey) (trie_valid_w hv args.role)
    (trie_inFrontier hv args.role) hrep hvb
  unfold fastBufLookupProg
  dsimp only
  rw [hp, ite_eq_left hrole]
  have hft := fast_trie_read_res (role := args.role)
    (opt := bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey)
    (cOut := 2 * cTabWhp fl.c + 18) hr (fun rt => bufLookupRtProg (rt, args.rKey)) hlu
    (by
      change 10 + (2 * cTabWhp fl.c + 8) ≤ 2 * cTabWhp fl.c + 18
      omega)
  dsimp only at hft
  refine hft.mono le_rfl fun _ _ ⟨ht, hres⟩ => ⟨ht, ?_⟩
  rw [hres]
  cases bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey <;> rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufLookupProg`. -/
theorem realizesBounded_fastBufLookup :
    RealizesBounded .exact fastBufLookupProg (WordEncoding.encode (α := FastBufKeyArgs))
      (WordEncoding.encode (α := FastBufLookupResult)) FastBufReadPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbl := realizesBounded_bufLookupRt
  realize
  all_goals
    rcases d with ⟨pBase, role, rKey⟩
    obtain ⟨fl, tr, mapFn, rfl, hr, hrole, hrep, hvb⟩ := h
    have hv := hr.1
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hv.w_ge_eleven)
    obtain ⟨hl_res, hl_st⟩ := load_trie_client (role := role) hr
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨trie_valid_w hv role, tr, mapFn, hrep, hvb⟩

/-- Fresh-key buffer-trie insertion on `role < 2` via `pBase` (`cost ≤ 20 * cTabWhp fl.c + 34`,
`S = (fl.trieL.toBufRt role).ownedSet`, `¬ReadsWidth`). -/
def fastBufInsertProg : FastBufInsertArgs → Memory.Prog Unit
  | args =>
    if args.role < 2 then do
      let rt ← loadTrieRtProg (args.pBase, args.role)
      bufInsertRtProg ((rt, args.rKey), (args.b, args.loc))
    else
      pure ()

/-- Word-RAM safety precondition for `fastBufInsertProg` (fresh insert with
`tr.itemAlloc < qEpochWhp fl.N`). -/
@[expose] def FastBufInsertPre (w : ℕ) (args : FastBufInsertArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (tr : BufTrie) (mapFn : ℕ → Option (ℕ × ℕ)),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ args.role < 2 ∧
    (fl.trieL.toBufRt args.role).MemRep tr s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn ∧
    tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N ∧
    tr.itemAlloc < qEpochWhp fl.N

/-- `Memory.FramedTriple` for `fastBufInsertProg` (`cost ≤ 20 * cTabWhp fl.c + 34`,
`S = (fl.trieL.toBufRt role).ownedSet`). -/
theorem fastBufInsertProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {args : FastBufInsertArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hna : tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N)
    (hia : tr.itemAlloc < qEpochWhp fl.N)
    (hb : args.b < 2 ^ globalPtrBits fl.N) (hloc : args.loc < 2 ^ globalPtrBits fl.N) :
    Memory.FramedTriple w s₀ (fastBufInsertProg args) (20 * cTabWhp fl.c + 34)
      (fl.trieL.toBufRt args.role).ownedSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (fl.trieL.toBufRt args.role).MemRep
          (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey args.b args.loc) t.mem ∧
        (fl.trieL.toBufRt args.role).ItemsTailFrame s₀.mem t.mem := by
  have hv := hr.1
  have hbi := bufInsertRtProg_framedTriple hwf (trie_inFrontier hv args.role)
    (trie_valid_w hv args.role) hrep hvb hna hia hb hloc (rKey := args.rKey)
  unfold fastBufInsertProg
  dsimp only
  rw [hp, ite_eq_left hrole]
  exact fast_trie_call_ready hr (fun rt => bufInsertRtProg ((rt, args.rKey), (args.b, args.loc)))
    hbi fun a ha => trie_owns fl args.role a ha

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufInsertProg`. -/
theorem realizesBounded_fastBufInsert :
    RealizesBounded .exact fastBufInsertProg (WordEncoding.encode (α := FastBufInsertArgs))
      (WordEncoding.encode (α := Unit)) FastBufInsertPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbi := realizesBounded_bufInsertRt
  realize
  all_goals
    rcases d with ⟨pBase, role, rKey, b, loc⟩
    obtain ⟨fl, tr, mapFn, rfl, hr, hrole, hrep, hvb, hna, hia⟩ := h
    have hv := hr.1
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hv.w_ge_eleven)
    obtain ⟨hl_res, hl_st⟩ := load_trie_client (role := role) hr
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨trie_valid_w hv role, tr, mapFn, hrep, hvb, hna, hia⟩

/-- Lazy buffer-trie deletion on `role < 2` via `pBase` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = (fl.trieL.toBufRt role).metaSet`, `¬ReadsWidth`). -/
def fastBufDeleteProg : FastBufKeyArgs → Memory.Prog Unit
  | args =>
    if args.role < 2 then do
      let rt ← loadTrieRtProg (args.pBase, args.role)
      bufDeleteRtProg (rt, args.rKey)
    else
      pure ()

/-- `Memory.FramedTriple` for `fastBufDeleteProg` (`cost ≤ 2 * cTabWhp fl.c + 18`,
`S = (fl.trieL.toBufRt role).metaSet`). -/
theorem fastBufDeleteProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {args : FastBufKeyArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s₀ (fastBufDeleteProg args) (2 * cTabWhp fl.c + 18)
      (fl.trieL.toBufRt args.role).metaSet fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (fl.trieL.toBufRt args.role).MemRep
          (bufDelete (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey) t.mem := by
  have hv := hr.1
  have hbd := bufDeleteRtProg_framedTriple hwf (trie_inFrontier hv args.role)
    (trie_valid_w hv args.role) hrep hvb (rKey := args.rKey)
  unfold fastBufDeleteProg
  dsimp only
  rw [hp, ite_eq_left hrole]
  exact fast_trie_call_ready hr (fun rt => bufDeleteRtProg (rt, args.rKey)) hbd fun a ha =>
    trie_owns fl args.role a (Or.inl (Or.inr ha))

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufDeleteProg`. -/
theorem realizesBounded_fastBufDelete :
    RealizesBounded .exact fastBufDeleteProg (WordEncoding.encode (α := FastBufKeyArgs))
      (WordEncoding.encode (α := Unit)) FastBufReadPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbd := realizesBounded_bufDeleteRt
  realize
  all_goals
    rcases d with ⟨pBase, role, rKey⟩
    obtain ⟨fl, tr, mapFn, rfl, hr, hrole, hrep, hvb⟩ := h
    have hv := hr.1
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hv.w_ge_eleven)
    obtain ⟨hl_res, hl_st⟩ := load_trie_client (role := role) hr
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨trie_valid_w hv role, tr, mapFn, hrep, hvb⟩

/-- Word-RAM safety precondition for `fastBufCheckSlotProg`. -/
@[expose] def FastBufCheckSlotPre (w : ℕ) (args : FastBufCheckSlotArgs)
    (s : Memory.State) : Prop :=
  ∃ fl : FastEpochLayout,
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ args.role < 2 ∧
    s.mem ((fl.trieL.toBufRt args.role).base + (fl.trieL.toBufRt args.role).hdrNA) ≤
      maxTrieNodesWhp fl.c fl.N ∧
    s.mem ((fl.trieL.toBufRt args.role).base + (fl.trieL.toBufRt args.role).hdrIA) ≤
      qEpochWhp fl.N

/-- Read-only item-slot activity check on role `role < 2` via `pBase` (`cost ≤ 22`, `S = ∅`,
`¬ReadsWidth`). -/
def fastBufCheckSlotProg : FastBufCheckSlotArgs → Memory.Prog FastBufLookupResult
  | args =>
    if args.role < 2 then do
      let rt ← loadTrieRtProg (args.pBase, args.role)
      let (hit, (b, loc)) ← bufCheckSlotRtProg (rt, args.id)
      pure (⟨hit, b, loc⟩ : FastBufLookupResult)
    else
      pure ⟨0, 0, 0⟩

/-- Read-only `Memory.FramedTriple` for `fastBufCheckSlotProg` (`cost ≤ 22`, `S = ∅`). -/
theorem fastBufCheckSlotProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : FastBufCheckSlotArgs} {tr : BufTrie} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hzero : ∀ u, tr.nodeAlloc ≤ u → tr.nodeLeafItem u = 0) :
    Memory.FramedTriple w s₀ (fastBufCheckSlotProg args) 22 ∅ fun r t =>
      t = s₀ ∧ r = match bufCheckSlot tr args.id with
        | none => ⟨0, 0, 0⟩ | some (b, loc) => ⟨1, b, loc⟩ := by
  have hv := hr.1
  have hcs := bufCheckSlotRtProg_framedTriple (id := args.id) (trie_valid_w hv args.role)
    (trie_inFrontier hv args.role) hrep hzero
  unfold fastBufCheckSlotProg
  dsimp only
  rw [hp, ite_eq_left hrole]
  have hft := fast_trie_read_res (role := args.role) (opt := bufCheckSlot tr args.id)
    (cOut := 22) hr (fun rt => bufCheckSlotRtProg (rt, args.id)) hcs (by omega)
  dsimp only at hft
  refine hft.mono le_rfl fun _ _ ⟨ht, hres⟩ => ⟨ht, ?_⟩
  rw [hres]
  cases bufCheckSlot tr args.id <;> rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufCheckSlotProg`. -/
theorem realizesBounded_fastBufCheckSlot :
    RealizesBounded .exact fastBufCheckSlotProg
      (WordEncoding.encode (α := FastBufCheckSlotArgs))
      (WordEncoding.encode (α := FastBufLookupResult)) FastBufCheckSlotPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hcs := realizesBounded_bufCheckSlotRt
  realize
  all_goals
    rcases d with ⟨pBase, role, id⟩
    obtain ⟨fl, rfl, hr, hrole, hna_le, hia_le⟩ := h
    have hv := hr.1
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hv.w_ge_eleven)
    obtain ⟨hl_res, hl_st⟩ := load_trie_client (role := role) hr
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨trie_valid_w hv role, hna_le, hia_le⟩

/-- Word-RAM safety precondition for `fastBufClearStepsProg`. -/
@[expose] def FastBufClearPre (w : ℕ) : ℕ × ℕ → Memory.State → Prop
  | (pBase, role), s =>
    ∃ (fl : FastEpochLayout) (tr : BufTrie),
      fl.pBase = pBase ∧ FastLayoutReady w fl s ∧ role < 2 ∧
      (fl.trieL.toBufRt role).MemRep tr s.mem ∧ ClearableBufTrie tr

/-- Run `4 * (cTabWhp fl.c + 2)` incremental clear steps on buffer-trie `role < 2` via `pBase`
(`cost ≤ 60 * (cTabWhp fl.c + 2) + 11`, `S = rt.hdrSet ∪ rt.childSet ∪ rt.metaSet`,
`¬ReadsWidth`). -/
def fastBufClearStepsProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, role) =>
    if role < 2 then do
      let k ← Memory.read (pBase + 28)
      let rt ← loadTrieRtProg (pBase, role)
      bufClearStepsRtProg (rt, k)
    else
      pure ()

/-- `Memory.FramedTriple` for `fastBufClearStepsProg` (`cost ≤ 60 * (cTabWhp fl.c + 2) + 11`,
`S = rt.hdrSet ∪ rt.childSet ∪ rt.metaSet`). -/
theorem fastBufClearStepsProg_framedTriple {fl : FastEpochLayout} {w role : ℕ} {tr : BufTrie}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hrole : role < 2) (hrep : (fl.trieL.toBufRt role).MemRep tr s₀.mem)
    (hclr : ClearableBufTrie tr) :
    let rt := fl.trieL.toBufRt role
    Memory.FramedTriple w s₀ (fastBufClearStepsProg (fl.pBase, role))
      (60 * (cTabWhp fl.c + 2) + 11) (rt.hdrSet ∪ rt.childSet ∪ rt.metaSet) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        rt.MemRep (bufClearSteps (4 * (cTabWhp fl.c + 2)) tr) t.mem := by
  have hv := hr.1
  have hp28_lt : fl.pBase + 28 < s₀.frontier := lt_of_lt_of_le (by omega)
    (hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier))
  have h28 : s₀.mem (fl.pBase + 28) = 4 * (cTabWhp fl.c + 2) := by
    obtain ⟨_, hpt, _⟩ := hr
    exact hpt 28 (by decide)
  have hbc := bufClearStepsRtProg_framedTriple hwf (trie_inFrontier hv role)
    (trie_valid_w hv role) hrep hclr (k := 4 * (cTabWhp fl.c + 2))
  unfold fastBufClearStepsProg
  dsimp only
  rw [ite_eq_left hrole]
  refine Memory.FramedTriple.mono (c := (10 + 15 * (4 * (cTabWhp fl.c + 2))) + 1) ?_
    (by omega) fun _ _ h => h
  refine Memory.FramedTriple.read_bind hp28_lt ?_
  rw [h28]
  exact fast_trie_call_ready (role := role) hr
    (fun rt => bufClearStepsRtProg (rt, 4 * (cTabWhp fl.c + 2)))
    (Q := fun _ t => (fl.trieL.toBufRt role).MemRep
      (bufClearSteps (4 * (cTabWhp fl.c + 2)) tr) t.mem)
    (cOut := 10 + 15 * (4 * (cTabWhp fl.c + 2)))
    hbc (fun a ha => trie_owns fl role a (Or.inl ha)) le_rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufClearStepsProg`. -/
theorem realizesBounded_fastBufClearSteps :
    RealizesBounded .exact fastBufClearStepsProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit)) FastBufClearPre (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  have hbc := realizesBounded_bufClearStepsRt
  realize
  all_goals
    rcases d with ⟨pBase, role⟩
    obtain ⟨fl, tr, rfl, hr, hrole, hrep, hclr⟩ := h
    have hp := FastProgPre.pBase_bound ⟨fl, rfl, hr⟩
    have hv := hr.1
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hv.w_ge_eleven)
    obtain ⟨hl_res, hl_st⟩ := load_trie_client (role := role) hr
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_res hl_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first
    | exact h2_fit
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨trie_valid_w hv role, tr, hrep, hclr⟩

/-! ## Section 3: Unconditional Non-Vacuity Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      Memory.FramedTriple w s₀ (fastBufInitEmptyProg (fl.pBase, 0)) 12
        (fl.trieL.toBufRt 0).hdrSet fun _ s₁ =>
        Memory.FramedTriple w s₁ (fastBufInsertProg ⟨fl.pBase, 0, 0, 0, 0⟩)
          (20 * cTabWhp fl.c + 34) (fl.trieL.toBufRt 0).ownedSet fun _ s₂ =>
          Memory.FramedTriple w s₂ (fastBufLookupProg ⟨fl.pBase, 0, 0⟩)
            (2 * cTabWhp fl.c + 18) ∅ (fun res t₂ => t₂ = s₂ ∧ res = ⟨1, 0, 0⟩) ∧
          Memory.FramedTriple w s₂ (fastBufDeleteProg ⟨fl.pBase, 0, 0⟩)
            (2 * cTabWhp fl.c + 18) (fl.trieL.toBufRt 0).metaSet fun _ s₃ =>
            Memory.FramedTriple w s₃ (fastBufLookupProg ⟨fl.pBase, 0, 0⟩)
              (2 * cTabWhp fl.c + 18) ∅ (fun res t₃ => t₃ = s₃ ∧ res = ⟨0, 0, 0⟩) := by
  obtain ⟨w, fl, s₀, _, hmb, _, hwf₀, hr₀, hm64, _⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  have h36c : 36 ≤ offTrieChild fl.c fl.w fl.N 0 := by wram_omega
  have h36m : 36 ≤ offTrieNode fl.c fl.w fl.N 0 := by wram_omega
  have hzC : ∀ a ∈ (fl.trieL.toBufRt 0).childSet, s₀.mem a = 0 := fun a ha => by
    simp only [BufRt.childSet, BufRt.seg, EpochTrieLayout.toBufRt, FastEpochLayout.trieL,
      epochTrieLayout, Set.mem_Ico, ↓reduceIte, hmb] at ha
    exact hm64 a (by omega)
  have hzM : ∀ a ∈ (fl.trieL.toBufRt 0).metaSet, s₀.mem a = 0 := fun a ha => by
    simp only [BufRt.metaSet, BufRt.seg, EpochTrieLayout.toBufRt, FastEpochLayout.trieL,
      epochTrieLayout, Set.mem_Ico, ↓reduceIte, hmb] at ha
    exact hm64 a (by omega)
  have hvb₀ : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie (fun _ => none) :=
    validBufTrie_empty _ _
  have hk0 : 0 < 2 ^ (cTabWhp fl.c * bCharWhp fl.N) := Nat.two_pow_pos _
  have hq_pos : 0 < qEpochWhp fl.N :=
    Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_slabScale fl.N))
  have hna : emptyBufTrie.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N := by
    have hm := Nat.le_mul_of_pos_right (cTabWhp fl.c + 1) hq_pos
    dsimp only [emptyBufTrie, maxTrieNodesWhp] at hm ⊢
    omega
  refine ⟨w, fl, s₀,
    (fastBufInitEmptyProg_framedTriple hwf₀ hr₀ (by decide) hzC hzM).mono le_rfl
      fun _ s₁ ⟨hwf₁, _, hr₁, _, hrep₁⟩ => ?_⟩
  refine (fastBufInsertProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0, 0⟩) hwf₁ hr₁ rfl
    (by decide : 0 < 2) hrep₁ hvb₀ hna hq_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mono le_rfl
    fun _ s₂ ⟨hwf₂, _, hr₂, hrep₂, _⟩ => ?_
  obtain ⟨hvb₁, -⟩ := hvb₀.insert_spec hk0 (b := 0) (loc := 0)
  have hlu₁ : bufLookup (cTabWhp fl.c) (bCharWhp fl.N)
      (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie 0 0 0) 0 = some (0, 0) :=
    (hvb₁.lookup_eq hk0).trans (Function.update_self _ _ _)
  refine ⟨(fastBufLookupProg_framedTriple hr₂ rfl (by decide : 0 < 2) hrep₂ hvb₁).mono le_rfl
      fun _ _ ⟨ht, hres⟩ => ⟨ht, by rw [hres, hlu₁]⟩,
    (fastBufDeleteProg_framedTriple (args := ⟨fl.pBase, 0, 0⟩) hwf₂ hr₂ rfl (by decide : 0 < 2)
      hrep₂ hvb₁).mono le_rfl fun _ s₃ ⟨_, _, hr₃, hrep₃⟩ => ?_⟩
  obtain ⟨hvb₂, -⟩ := hvb₁.delete_spec hk0
  have hlu₂ : bufLookup (cTabWhp fl.c) (bCharWhp fl.N)
      (bufDelete (cTabWhp fl.c) (bCharWhp fl.N)
        (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie 0 0 0) 0) 0 = none :=
    (hvb₂.lookup_eq hk0).trans (Function.update_self _ _ _)
  exact (fastBufLookupProg_framedTriple hr₃ rfl (by decide : 0 < 2) hrep₃ hvb₂).mono le_rfl
    fun _ _ ⟨ht, hres⟩ => ⟨ht, by rw [hres, hlu₂]⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
