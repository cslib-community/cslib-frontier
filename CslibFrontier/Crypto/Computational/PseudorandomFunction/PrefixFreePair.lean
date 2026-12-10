/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.CompleteRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.RealizePPT

/-!
# Common block extensions for flat queries

These are query preparation steps of [BonehShoup2023], v0.6, Theorems 7.3 and 7.4
(printed pp. 258–260). For a pair, the choice uses the first block after the shorter word.
For a batch, it first searches for a globally absent block. If that search fails, an
original refinement excludes at most one block per word, covering all blocks that could
create a prefix relation. The equation
`Cslib.Crypto.PRF.separatingBatchWordBlock_eq_some_of_freshBatchWordBlock_eq_some`
says that a successful first search supplies the chosen block.

## Main definitions

* `Cslib.Crypto.PRF.separatingWordBlock`: choose a shared block of the given width.
* `Cslib.Crypto.PRF.freshBatchWordBlock`: search for a block absent from a batch of flat words.
* `Cslib.Crypto.PRF.separatingBatchWordBlock`: choose one common block for a prefix-free extension.

## Main results

* `Cslib.Crypto.PRF.separatingWordBlock_prefix_incomparable`: at positive width, appending the
  chosen block to two distinct aligned queries makes their words prefix-incomparable.
* `Cslib.Crypto.PRF.computableInPolyTime_separatingWordBlock`: the choice runs in polynomial time
  on all inputs.
* `Cslib.Crypto.PRF.freshBatchWordBlock_eq_map_freshBatchBlock`: the flat and indexed searches
  agree after splitting the messages into blocks.
* `Cslib.Crypto.PRF.isPrefixFree_append_of_freshBatchWordBlock_eq_some`: extending aligned words
  by the returned block makes a prefix-free set.
* `Cslib.Crypto.PRF.freshBatchWordBlock_isSome_of_sum_div_lt`: the search succeeds when
  the alphabet is larger than the total number of complete blocks.
* `Cslib.Crypto.PRF.computableInPolyTime_freshBatchWordBlock`: deterministic polynomial time
  with unary width and a framed list of words.
* `Cslib.Crypto.PRF.isPrefixFree_append_of_separatingBatchWordBlock_eq_some`: a returned
  delimiter gives a prefix-free extension even when it occurs in the original batch.
* `Cslib.Crypto.PRF.computableInPolyTime_separatingBatchWordBlock`: deterministic polynomial
  time with unary width and a framed list of words.
* `Cslib.Crypto.PRF.separatingBatchWordBlock_isSome`: there is a delimiter if the alphabet
  exceeds either the number of words or the total block count.
-/

public section

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM

/-- Choose a common extension block from the all-zero and all-one blocks for two flat queries.
Only the complete input blocks inform the choice. -/
@[expose] def separatingWordBlock (width : ℕ) (u v : List Bool) : List Bool :=
  separatingBlock (List.replicate width false) (List.replicate width true)
    (BitString.listRows (u.length / width) width u)
    (BitString.listRows (v.length / width) width v)

/-- The result has the declared width on every input. -/
@[simp] theorem length_separatingWordBlock (width : ℕ) (u v : List Bool) :
    (separatingWordBlock width u v).length = width := by
  simp [separatingWordBlock, separatingBlock, apply_ite]

/-- The common extension makes two distinct, block-aligned queries prefix-incomparable
as bit lists. -/
theorem separatingWordBlock_prefix_incomparable {width : ℕ} (hwidth : 0 < width)
    {u v : List Bool} (hu : width ∣ u.length) (hv : width ∣ v.length) (hne : u ≠ v) :
    let c := separatingWordBlock width u v
    (¬ u ++ c <+: v ++ c) ∧ (¬ v ++ c <+: u ++ c) := by
  intro c
  let us := BitString.listRows (u.length / width) width u
  let vs := BitString.listRows (v.length / width) width v
  have huf : us.flatten = u := BitString.flatten_listRows_of_length (Nat.div_mul_cancel hu).symm
  have hvf : vs.flatten = v := BitString.flatten_listRows_of_length (Nat.div_mul_cancel hv).symm
  have hblocks : List.replicate width false ≠ List.replicate width true := by
    cases width <;> simp_all
  have hsep := separatingBlock_prefix_incomparable hblocks
    fun he => hne (huf.symm.trans ((congrArg List.flatten he).trans hvf))
  have rowWidth {rows : List (List Bool)} (h : ∀ row ∈ rows, row.length = width) :
      ∀ row ∈ rows ++ [c], row.length = width := by
    simpa only [List.forall_mem_append, List.forall_mem_singleton] using
      ⟨h, length_separatingWordBlock width u v⟩
  have hus := rowWidth (rows := us) fun _ => BitString.length_of_mem_listRows
  have hvs := rowWidth (rows := vs) fun _ => BitString.length_of_mem_listRows
  rw [← huf, ← hvf, ← List.flatten_singleton (l := c),
    ← List.flatten_append, ← List.flatten_append]
  exact ⟨fun hp => hsep.1 (BitString.prefix_of_flatten_prefix hwidth hus hvs hp),
    fun hp => hsep.2 (BitString.prefix_of_flatten_prefix hwidth hvs hus hp)⟩

/-- The input is a framed unary width, the framed first raw word, and the second raw word.
The common block is returned as a raw word in deterministic polynomial time. -/
theorem computableInPolyTime_separatingWordBlock :
    ComputableInPolyTime (fun p => separatingWordBlock p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  simp only [separatingWordBlock, separatingBlock, BitString.length_listRows,
    List.getD_eq_getElem?_getD]
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.beq (encB := encBits) (by realize_ppt) (by realize_ppt))
    (by realize_ppt) (by realize_ppt)

private def completeRows (width : ℕ) (word : List Bool) : List (List Bool) :=
  BitString.listRows (word.length / width) width word

/-- Find a fresh block for a batch of flat messages, reading only complete blocks.
The bounded search uses the little-endian order of `BitString.equivFin`. -/
def freshBatchWordBlock (width : ℕ) (messages : List (List Bool)) : Option (List Bool) :=
  findFreshBlock (size := 2 ^ width) (fun i => BitString.lowBits width i.val)
    (messages.flatMap (completeRows width))

private theorem length_of_findFreshWordBlock {width : ℕ} {used : List (List Bool)}
    {block : List Bool}
    (hblock : findFreshBlock (fun i : Fin (2 ^ width) => BitString.lowBits width i.val) used =
      some block) :
    block.length = width := by
  unfold findFreshBlock at hblock
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hblock)
  simp

/-- A block returned by the flat search has exactly the requested width. -/
theorem length_freshBatchWordBlock_of_eq_some {width : ℕ} {messages : List (List Bool)}
    {block : List Bool} (hblock : freshBatchWordBlock width messages = some block) :
    block.length = width :=
  length_of_findFreshWordBlock hblock

/-- Appending a block returned by the flat search makes the batch prefix-free at positive
width, provided each original word consists of complete blocks. -/
theorem isPrefixFree_append_of_freshBatchWordBlock_eq_some {width : ℕ}
    {messages : List (List Bool)} {block : List Bool} (hwidth : 0 < width)
    (haligned : ∀ word ∈ messages, width ∣ word.length)
    (hblock : freshBatchWordBlock width messages = some block) :
    InformationTheory.IsPrefixFree ((fun msg => msg ++ block) '' {msg | msg ∈ messages}) := by
  have hlen := length_freshBatchWordBlock_of_eq_some hblock
  unfold freshBatchWordBlock findFreshBlock at hblock
  have hnotMem : block ∉ messages.flatMap (completeRows width) := by
    simpa using List.find?_some hblock
  have hprefix : InformationTheory.IsPrefixFree
      ((fun rows => rows ++ [block]) '' {rows | rows ∈ messages.map (completeRows width)}) :=
    isPrefixFree_append_of_notMem_flatten (by
      simpa only [List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def, id_eq] using
        hnotMem)
  let extend (word : List Bool) := completeRows width word ++ [block]
  have hrows (word : List Bool) (row : List Bool) (hrow : row ∈ extend word) :
      row.length = width :=
    (List.mem_append.mp hrow).elim BitString.length_of_mem_listRows
      fun h => (List.mem_singleton.mp h).symm ▸ hlen
  have hflatten (word : List Bool) (hm : word ∈ messages) :
      (extend word).flatten = word ++ block := by
    simp only [extend, List.flatten_append, List.flatten_singleton, completeRows,
      BitString.flatten_listRows_of_length (Nat.div_mul_cancel (haligned word hm)).symm]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hpre
  dsimp only at hpre ⊢
  rw [← hflatten u hu, ← hflatten v hv] at hpre ⊢
  exact congrArg List.flatten (hprefix _ ⟨_, List.mem_map_of_mem hu, rfl⟩
    _ ⟨_, List.mem_map_of_mem hv, rfl⟩
    (BitString.prefix_of_flatten_prefix hwidth (hrows u) (hrows v) hpre))

/-- The word search returns the bit list of the same block as the indexed search, after splitting
each input into complete blocks. For aligned inputs this splitting represents the entire word. -/
theorem freshBatchWordBlock_eq_map_freshBatchBlock (width : ℕ) (messages : List (List Bool)) :
    freshBatchWordBlock width messages =
      (freshBatchBlock (messages.map fun word =>
        (BitString.listRows (word.length / width) width word).map (BitString.ofList width))).map
          List.ofFn := by
  let used := messages.flatMap (completeRows width)
  have hrows : (used.map (BitString.ofList width)).map List.ofFn = used := by
    rw [List.map_map]
    calc
      _ = used.map id := List.map_congr_left fun row hr => by
        obtain ⟨_, _, hrow⟩ := List.mem_flatMap.mp hr
        exact BitString.ofFn_ofList (BitString.length_of_mem_listRows hrow)
      _ = used := List.map_id used
  have hflatten : (messages.map fun word => (completeRows width word).map
      (BitString.ofList width)).flatten = used.map (BitString.ofList width) := by
    simp only [used, List.map_flatMap, List.flatMap_map, List.flatten_eq_flatMap, id_eq]
  have hcontains (block : BitString width) :
      used.contains (List.ofFn block) = (used.map (BitString.ofList width)).contains block := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    conv_lhs => rw [← hrows, List.mem_map]
    exact ⟨fun ⟨_, hm, he⟩ => List.ofFn_injective he ▸ hm, fun hm => ⟨block, hm, rfl⟩⟩
  change findFreshBlock (size := 2 ^ width) (fun i => BitString.lowBits width i.val) used =
    (freshBatchBlock (messages.map fun word => (completeRows width word).map
      (BitString.ofList width))).map List.ofFn
  rw [freshBatchBlock, hflatten]
  simp only [findFreshBlock, List.find?_map, Option.map_map, Function.comp_def,
    BitString.lowBits_eq_ofFn_equivFin_symm, hcontains]
  have hsearch (count : ℕ) (hcount : count ≤ 2 ^ width) :
      ((List.finRange count).find? fun x => !(used.map (BitString.ofList width)).contains
        ((BitString.equivFin width).symm (Fin.castLE hcount x))).map
        (fun i => List.ofFn ((BitString.equivFin width).symm (Fin.castLE hcount i))) =
      ((List.range count).map (BitString.lowBits width)).find?
        (fun block => !used.contains block) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.find?_map]
    simp only [Function.comp_def, ← hcontains, ← BitString.lowBits_eq_ofFn_equivFin_symm,
      Fin.val_castLE]
  calc
    _ = ((List.range (min (2 ^ width) (used.length + 1))).map
        (BitString.lowBits width)).find? (fun block => !used.contains block) :=
      hsearch _ (min_le_left _ _)
    _ = _ := by rw [hsearch _ (min_le_left _ _), List.length_map]

/-- With more alphabet elements than complete block occurrences, the flat search succeeds. -/
theorem freshBatchWordBlock_isSome_of_sum_div_lt {width : ℕ} {messages : List (List Bool)}
    (hsize : (messages.map fun word => word.length / width).sum < 2 ^ width) :
    (freshBatchWordBlock width messages).isSome := by
  obtain ⟨block, hblock, _⟩ := isPrefixFree_append_freshBatchBlock
    (messages := messages.map fun word =>
      (BitString.listRows (word.length / width) width word).map (BitString.ofList width)) <| by
    simpa only [List.length_flatten, List.map_map, Function.comp_def, List.length_map,
      BitString.length_listRows] using hsize
  simp [freshBatchWordBlock_eq_map_freshBatchBlock, hblock]

private theorem computableInPolyTime_findFreshWordBlock :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool) =>
        findFreshBlock (size := 2 ^ p.1) (fun i => BitString.lowBits p.1 i.val) p.2)
      (encProd encUnary (encList encBits)) (encSilentOption encBits) := by
  have _ : ComputableInPolyTime (fun p : ℕ × List (List Bool) => min (2 ^ p.1) (p.2.length + 1))
      (encProd encUnary (encList encBits)) encUnary := by
    simpa only [min_comm (2 ^ _)] using
      ComputableInPolyTime.binary_min_unary' (by realize_ppt) (by realize_ppt)
  have hfin (n : ℕ) (f : ℕ → List Bool) :
      (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
    List.map_map.symm.trans (congrArg (List.map f) List.map_coe_finRange_eq_range)
  simp only [findFreshBlock, Fin.val_castLE, hfin]
  realize_ppt

/-- The flat-word search runs in deterministic polynomial time. The input is a framed unary
width followed by a framed list of raw words, and the output is an option containing a raw word. -/
theorem computableInPolyTime_freshBatchWordBlock :
    ComputableInPolyTime (fun p => freshBatchWordBlock p.1 p.2)
      (encProd encUnary (encList encBits)) (encSilentOption encBits) := by
  exact computableInPolyTime_findFreshWordBlock.comp
    ((ComputableInPolyTime.fst encUnary (encList encBits)).prod
      (ComputableInPolyTime.flatMapWith
        (by realize_ppt [completeRows] : ComputableInPolyTime (fun p : ℕ × List Bool =>
          completeRows p.1 p.2) (encProd encUnary encBits) (encList encBits))
        (by realize_ppt) (by realize_ppt)))

private def longestBatchWordPrefixLength (messages : List (List Bool)) (word : List Bool) : ℕ :=
  ((messages.filter fun candidate =>
    decide (candidate = word.take candidate.length ∧ candidate.length < word.length)).map
    List.length).foldl max 0

private def batchPrefixWordBlocks (width : ℕ) (messages : List (List Bool)) : List (List Bool) :=
  messages.map fun word => (word.drop (longestBatchWordPrefixLength messages word)).take width

private def prefixEdgeBlock (width : ℕ) (messages : List (List Bool)) : Option (List Bool) :=
  findFreshBlock (size := 2 ^ width) (fun i => BitString.lowBits width i.val)
    (batchPrefixWordBlocks width messages)

private theorem mem_batchPrefixWordBlocks_of_append_prefix
    {width : ℕ} {messages : List (List Bool)} {u v b : List Bool}
    (hwidth : 0 < width) (haligned : ∀ word ∈ messages, width ∣ word.length)
    (hu : u ∈ messages) (hv : v ∈ messages) (hblen : b.length = width)
    (hp : u ++ b <+: v) :
    b ∈ batchPrefixWordBlocks width messages := by
  classical
  -- Choose the shortest batch word that extends the prefix and its next block.
  let found (k : ℕ) := ∃ w ∈ messages, u ++ b <+: w ∧ w.length = k
  have existsFound : ∃ k, found k := ⟨v.length, v, hv, hp, rfl⟩
  obtain ⟨w, hw, hwp, hwlen⟩ := Nat.find_spec existsFound
  have hlt : u.length < w.length := by
    have hlen := hwp.length_le
    simp only [List.length_append, hblen] at hlen
    omega
  have hup : u <+: w := (List.prefix_append _ _).trans hwp
  have hmax : longestBatchWordPrefixLength messages w = u.length := by
    unfold longestBatchWordPrefixLength
    apply Nat.le_antisymm
    · apply List.foldl_max_le (Nat.zero_le _)
      intro k hk
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      have htest : t = w.take t.length ∧ t.length < w.length := of_decide_eq_true
        (List.mem_filter.mp ht).2
      by_contra! h
      have hd := Nat.dvd_sub (haligned t (List.mem_filter.mp ht).1) (haligned u hu)
      have hdiff := Nat.le_of_dvd (by omega : 0 < t.length - u.length) hd
      have htPref : u ++ b <+: t :=
        List.prefix_of_prefix_length_le hwp (List.prefix_iff_eq_take.mpr htest.1) (by simp; omega)
      have hmin := Nat.find_min' existsFound ⟨t, (List.mem_filter.mp ht).1, htPref, rfl⟩
      omega
    · apply List.mem_le_foldl_max
      exact List.mem_map_of_mem (List.mem_filter.mpr
        ⟨hu, decide_eq_true ⟨List.prefix_iff_eq_take.mp hup, hlt⟩⟩)
  refine List.mem_map.mpr ⟨w, hw, ?_⟩
  rw [hmax]
  obtain ⟨tail, rfl⟩ := hwp
  rw [List.append_assoc, List.drop_left, ← hblen, List.take_left]

private theorem isPrefixFree_append_of_prefixEdgeBlock_eq_some
    {width : ℕ} {messages : List (List Bool)} {block : List Bool}
    (hwidth : 0 < width) (haligned : ∀ word ∈ messages, width ∣ word.length)
    (hblock : prefixEdgeBlock width messages = some block) :
    InformationTheory.IsPrefixFree ((fun word => word ++ block) '' {word | word ∈ messages}) := by
  have hlen := length_of_findFreshWordBlock hblock
  unfold prefixEdgeBlock findFreshBlock at hblock
  have hfresh : block ∉ batchPrefixWordBlocks width messages := by
    simpa using List.find?_some hblock
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hp
  have hle : u.length ≤ v.length := by simpa using hp.length_le
  rcases hle.eq_or_lt with heq | hlt
  · exact hp.eq_of_length (by simp [heq])
  have hd := Nat.dvd_sub (haligned v hv) (haligned u hu)
  have hdiff := Nat.le_of_dvd (by omega : 0 < v.length - u.length) hd
  have huv : u ++ block <+: v :=
    List.prefix_of_prefix_length_le hp (List.prefix_append _ _) (by simp; omega)
  exact (hfresh (mem_batchPrefixWordBlocks_of_append_prefix hwidth haligned hu hv hlen huv)).elim

private theorem prefixEdgeBlock_isSome_of_length_lt {width : ℕ} {messages : List (List Bool)}
    (hsize : messages.length < 2 ^ width) : (prefixEdgeBlock width messages).isSome := by
  unfold prefixEdgeBlock
  apply findFreshBlock_isSome_of_length_lt (fun x y h =>
    Fin.ext (BitString.lowBits_injective_of_lt x.isLt y.isLt h))
  simpa only [batchPrefixWordBlocks, List.length_map] using hsize

private theorem computableInPolyTime_longestBatchWordPrefixLength :
    ComputableInPolyTime (fun p => longestBatchWordPrefixLength p.1 p.2)
      (encProd (encList encBits) encBits) encUnary := by
  have test : ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × List Bool =>
        decide (p.2 = p.1.2.take p.2.length ∧ p.2.length < p.1.2.length))
      (encProd (encProd (encList encBits) encBits) encBits) encBool := by
    realize_ppt
  have filtered := ComputableInPolyTime.filterWithInput
    (test := fun context candidate =>
      decide (candidate = context.2.take candidate.length ∧ candidate.length < context.2.length))
    (ComputableInPolyTime.fst (encList encBits) encBits) test
  have lens : ComputableInPolyTime (List.map (List.length : List Bool → ℕ))
      (encList encBits) (encList encUnary) := by
    realize_ppt
  exact (ComputableInPolyTime.unary_foldl_max 0).comp (lens.comp filtered)

private theorem computableInPolyTime_batchPrefixWordBlocks :
    ComputableInPolyTime (fun p => batchPrefixWordBlocks p.1 p.2)
      (encProd encUnary (encList encBits)) (encList encBits) := by
  exact ComputableInPolyTime.mapWith
    (by
      have _ := computableInPolyTime_longestBatchWordPrefixLength
      realize_ppt :
      ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool =>
          (p.2.drop (longestBatchWordPrefixLength p.1.2 p.2)).take p.1.1)
        (encProd (encProd encUnary (encList encBits)) encBits) encBits)
    ComputableInPolyTime.id' (ComputableInPolyTime.snd encUnary (encList encBits))

/-- Choose a common delimiter for a batch of aligned words. Use an absent block whenever possible.
Otherwise exclude the block following each word's longest proper batch prefix. If a word has no
proper batch prefix, its first block is a conservative exclusion. -/
def separatingBatchWordBlock (width : ℕ) (messages : List (List Bool)) :
    Option (List Bool) :=
  let fresh := freshBatchWordBlock width messages
  if fresh.isSome then fresh else prefixEdgeBlock width messages

/-- A successful globally fresh search retains its original result. -/
theorem separatingBatchWordBlock_eq_some_of_freshBatchWordBlock_eq_some {width : ℕ}
    {messages : List (List Bool)} {block : List Bool}
    (hblock : freshBatchWordBlock width messages = some block) :
    separatingBatchWordBlock width messages = some block := by
  simp [separatingBatchWordBlock, hblock]

/-- Every returned delimiter has exactly the requested block width. -/
theorem length_separatingBatchWordBlock_of_eq_some {width : ℕ}
    {messages : List (List Bool)} {block : List Bool}
    (hblock : separatingBatchWordBlock width messages = some block) :
    block.length = width := by
  cases hfresh : freshBatchWordBlock width messages with
  | none =>
    have heq : prefixEdgeBlock width messages = some block := by
      simpa [separatingBatchWordBlock, hfresh] using hblock
    exact length_of_findFreshWordBlock heq
  | some fresh =>
    apply length_freshBatchWordBlock_of_eq_some (messages := messages)
    simpa [separatingBatchWordBlock, hfresh] using hblock

/-- Appending a returned delimiter to each aligned word makes the extended messages prefix-free. -/
theorem isPrefixFree_append_of_separatingBatchWordBlock_eq_some {width : ℕ}
    {messages : List (List Bool)} {block : List Bool}
    (haligned : ∀ word ∈ messages, width ∣ word.length)
    (hblock : separatingBatchWordBlock width messages = some block) :
    InformationTheory.IsPrefixFree ((fun word => word ++ block) '' {word | word ∈ messages}) := by
  rcases Nat.eq_zero_or_pos width with rfl | hwidth
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _
    rw [List.length_eq_zero_iff.mp (Nat.zero_dvd.mp (haligned u hu)),
      List.length_eq_zero_iff.mp (Nat.zero_dvd.mp (haligned v hv))]
  cases hfresh : freshBatchWordBlock width messages with
  | none =>
    exact isPrefixFree_append_of_prefixEdgeBlock_eq_some hwidth haligned
      (by simpa [separatingBatchWordBlock, hfresh] using hblock)
  | some fresh =>
    apply isPrefixFree_append_of_freshBatchWordBlock_eq_some hwidth haligned
    simpa [separatingBatchWordBlock, hfresh] using hblock

/-- The search succeeds when the alphabet exceeds either the total complete-block count or the
message count. -/
theorem separatingBatchWordBlock_isSome {width : ℕ} {messages : List (List Bool)}
    (hsize : min (messages.map fun word => word.length / width).sum messages.length < 2 ^ width) :
    (separatingBatchWordBlock width messages).isSome := by
  cases hfresh : freshBatchWordBlock width messages with
  | none =>
    have htotal : ¬ (messages.map fun word => word.length / width).sum < 2 ^ width := by
      intro h
      have hsome := freshBatchWordBlock_isSome_of_sum_div_lt h
      simp [hfresh] at hsome
    have hcount : messages.length < 2 ^ width := (min_lt_iff.mp hsize).resolve_left htotal
    simpa [separatingBatchWordBlock, hfresh] using prefixEdgeBlock_isSome_of_length_lt hcount
  | some fresh => simp [separatingBatchWordBlock, hfresh]

/-- The delimiter search is deterministic polynomial time for a framed unary width followed by a
framed list of raw words. -/
theorem computableInPolyTime_separatingBatchWordBlock :
    ComputableInPolyTime (fun p => separatingBatchWordBlock p.1 p.2)
      (encProd encUnary (encList encBits)) (encSilentOption encBits) := by
  have _ := computableInPolyTime_freshBatchWordBlock
  have _ : ComputableInPolyTime (fun p => prefixEdgeBlock p.1 p.2)
      (encProd encUnary (encList encBits)) (encSilentOption encBits) :=
    computableInPolyTime_findFreshWordBlock.comp
      ((ComputableInPolyTime.fst encUnary (encList encBits)).prod
        computableInPolyTime_batchPrefixWordBlocks)
  realize_ppt [separatingBatchWordBlock]

end Cslib.Crypto.PRF
