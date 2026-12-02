/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.Defs
public import CslibFrontier.DataStructure.BTree.NodeAccess.Query
public import CslibFrontier.DataStructure.BTree.NodeAccess.Range

/-!
# External-memory B-tree I/O realization

This file bridges `PFunctor.FreeM` node-access oracle programs — in particular the classic B-tree
point and range queries of `Cslib.DataStructure.BTree.NodeAccess` — to the explicit `(M, B)`
external-memory and ideal-cache models of `CslibFrontier.Computability.ExternalMemory.Defs`.

1. **Query transcripts (`queryTrace`):** every `PFunctor.FreeM` computation `prog` evaluated
   against a stateless oracle `s` emits an exact sequence `queryTrace s prog` of queried handles
   whose length equals `PFunctor.FreeM.countQueries s prog`.
2. **Abstract caller-supplied block-layout and word-layout traces (`oracleBlockTrace`,
   `wordLayoutBlockTrace`):**
   * Given any caller-supplied block layout `layout : H → List ℕ` where each node handle is
     assigned at most `c` blocks (`∀ h, (layout h).length ≤ c`), `lruIOCost` (and hence
     `idealIOCost` via `idealIOCost_le_lruIOCost`) is at most `c * countQueries s prog` for every
     `(M, B)` configuration and initial cache `s₀`.
   * Given any caller-supplied contiguous word placement `addr words : H → ℕ` reading
     `[addr h, addr h + words h)` per queried node with abstract per-node word-size bound
     `words h ≤ c * B`, empty-cache `lruIOCost` (and hence `idealIOCost`) for any `M ≥ B` is at
     most `c * countQueries s prog` when nodes are block-aligned (`B ∣ addr h`), and at most
     `(c + 1) * countQueries s prog` in general. Note that `layout`, `addr`, and `words` are
     abstract caller-supplied parameters rather than derived from a concrete Word-RAM serialization
     of `NodeView` (in particular, the parametric theorems admit degenerate choices such as
     `layout := fun _ => []` or `words := fun _ => 0`).
3. **Classic B-tree external-memory I/O bounds:** instantiating the bridge with
   `BTree.NodeAccess.Query` and `BTree.NodeAccess.Range` on any well-formed `BTree.IsWF t tr`
   (`2 ≤ t`) yields:
   * `O(log_t N)` I/Os (`≤ c * (Nat.log t ((tr.size + 1) / 2) + 1)`) for `lookupR`, `minR`, `maxR`,
     and order-statistic `rankR`;
   * `O(log_t N + K / t)` I/Os
     (`≤ c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1))`)
     for closed-interval range queries `rangeR`.

## Main definitions

* `Cslib.ExternalMemory.queryTrace`: exact sequence of handles queried by a `PFunctor.FreeM`
  computation against an oracle.
* `Cslib.ExternalMemory.oracleBlockTrace`: block-request trace induced by a caller-supplied
  per-handle block list layout `layout : H → List ℕ`.
* `Cslib.ExternalMemory.wordLayoutBlockTrace`: block-request trace induced by a caller-supplied
  contiguous word-address node placement `addr words : H → ℕ`.

## Main results

* `Cslib.ExternalMemory.length_queryTrace`: `(queryTrace oracle p).length = countQueries oracle p`.
* `Cslib.ExternalMemory.lruIOCost_oracleBlockTrace_le`: `≤ c * countQueries` LRU I/O bound for
  caller-supplied `c`-block node layouts.
* `Cslib.ExternalMemory.lruIOCost_wordLayoutBlockTrace_empty_le_of_dvd`,
  `Cslib.ExternalMemory.lruIOCost_wordLayoutBlockTrace_empty_le`: word-level contiguous node
  placement I/O bounds (aligned `c * countQueries`, unaligned `(c + 1) * countQueries`).
* `Cslib.ExternalMemory.lookupR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.minR_lruIOCost_le_log`, `Cslib.ExternalMemory.maxR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.rankR_lruIOCost_le_log`: `O(log_t N)` external-memory B-tree point-query
  I/O bounds.
* `Cslib.ExternalMemory.rangeR_lruIOCost_le_log`,
  `Cslib.ExternalMemory.rangeR_wordLayout_lruIOCost_empty_le_log`: sharp `O(log_t N + K / t)`
  external-memory B-tree range-query I/O bounds.

## References

* [A. Aggarwal and J. S. Vitter, *The Input/Output Complexity of Sorting and Related
  Problems*][AggarwalVitter1988], Sections 1–2, pp. 1116–1117.
* [R. Bayer and E. McCreight, *Organization and Maintenance of Large Ordered
  Indexes*][BayerMcCreight1972]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]
-/

public section

universe uA uB u

namespace Cslib.ExternalMemory

open PFunctor.FreeM Cslib.DataStructure Cslib.DataStructure.Paging
open Cslib.DataStructure.BTree Cslib.DataStructure.BTree.NodeAccess

/-! ### Query transcripts for `PFunctor.FreeM` -/

/-- Exact list of oracle queries issued by a `PFunctor.FreeM` computation along the path determined
by `oracle`. -/
@[expose] def queryTrace {Q : PFunctor.{uA, uB}} {γ : Type u}
    (oracle : (a : Q.A) → Q.B a) : Q.FreeM γ → List Q.A
  | .pure _ => []
  | .liftBind q cont => q :: queryTrace oracle (cont (oracle q))

@[simp] theorem queryTrace_pure {Q : PFunctor.{uA, uB}} {γ : Type u}
    (oracle : (a : Q.A) → Q.B a) (x : γ) :
    queryTrace oracle (pure x : Q.FreeM γ) = [] := rfl

@[simp] theorem queryTrace_lift {Q : PFunctor.{uA, uB}}
    (oracle : (a : Q.A) → Q.B a) (q : Q.A) :
    queryTrace oracle (PFunctor.FreeM.lift (P := Q) q) = [q] := rfl

@[simp] theorem queryTrace_bind {Q : PFunctor.{uA, uB}} {α γ : Type u}
    (oracle : (a : Q.A) → Q.B a) (p : Q.FreeM α) (f : α → Q.FreeM γ) :
    queryTrace oracle (p >>= f) =
      queryTrace oracle p ++ queryTrace oracle (f (PFunctor.FreeM.eval oracle p)) := by
  induction p using PFunctor.FreeM.recOn with
  | pure x =>
    simp only [← PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind, queryTrace,
      PFunctor.FreeM.eval, List.nil_append]
  | liftBind q cont ih =>
    change q :: queryTrace oracle (cont (oracle q) >>= f) =
      (q :: queryTrace oracle (cont (oracle q))) ++
        queryTrace oracle (f (PFunctor.FreeM.eval oracle (cont (oracle q))))
    rw [ih (oracle q), List.cons_append]

@[simp] theorem queryTrace_map {Q : PFunctor.{uA, uB}} {α γ : Type u}
    (oracle : (a : Q.A) → Q.B a) (f : α → γ) (p : Q.FreeM α) :
    queryTrace oracle (f <$> p) = queryTrace oracle p := by
  induction p using PFunctor.FreeM.recOn with
  | pure _ => rfl
  | liftBind q cont ih =>
    change q :: queryTrace oracle (f <$> cont (oracle q)) =
      q :: queryTrace oracle (cont (oracle q))
    rw [ih (oracle q)]

/-- The number of queried handles in `queryTrace` equals `PFunctor.FreeM.countQueries`. -/
@[simp] theorem length_queryTrace {Q : PFunctor.{uA, uB}} {γ : Type u}
    (oracle : (a : Q.A) → Q.B a) (p : Q.FreeM γ) :
    (queryTrace oracle p).length = countQueries oracle p := by
  induction p using PFunctor.FreeM.recOn with
  | pure _ => rfl
  | liftBind q cont ih =>
    simp only [queryTrace, countQueries, List.length_cons, ih (oracle q), Nat.add_comm]

/-! ### Block-layout and word-layout external-memory bridges -/

/-- Block-request sequence induced by running a node-access oracle program `prog` against `s`,
when reading handle `h : H` accesses the blocks in the caller-supplied list `layout h`. -/
@[expose] def oracleBlockTrace {H V γ : Type} (s : H → V) (layout : H → List ℕ)
    (prog : (PFunctor.mk H fun _ => V).FreeM γ) : List ℕ :=
  (queryTrace s prog).flatMap layout

/-- Block-request sequence induced by a caller-supplied contiguous word-level placement of nodes:
reading handle `h : H` scans the `words h` consecutive words starting at word address `addr h`.
Note that `addr` and `words` are abstract caller-supplied functions rather than derived from a
concrete Word-RAM serialization of `NodeView`. -/
@[expose] def wordLayoutBlockTrace {H V γ : Type} (blockSize : ℕ) (s : H → V)
    (addr words : H → ℕ) (prog : (PFunctor.mk H fun _ => V).FreeM γ) : List ℕ :=
  oracleBlockTrace s (fun h => contiguousBlocks blockSize (addr h) (words h)) prog

private theorem length_flatMap_le_mul {α β : Type*} (xs : List α) (f : α → List β) {c : ℕ}
    (hf : ∀ x ∈ xs, (f x).length ≤ c) :
    (xs.flatMap f).length ≤ c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have h1 := hf x List.mem_cons_self
    have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
    omega

/-- If every node handle is assigned at most `c` blocks (`(layout h).length ≤ c`), then `lruIOCost`
on `oracleBlockTrace` is at most `c * countQueries s prog`. -/
theorem lruIOCost_oracleBlockTrace_le {H V γ : Type} (P : Params) (s₀ : Finset ℕ) (s : H → V)
    (layout : H → List ℕ) {c : ℕ} (hc : ∀ h, (layout h).length ≤ c)
    (prog : (PFunctor.mk H fun _ => V).FreeM γ) :
    lruIOCost P s₀ (oracleBlockTrace s layout prog) ≤ c * countQueries s prog := by
  refine (lruIOCost_le_length P s₀ _).trans ?_
  rw [← length_queryTrace s prog]
  exact length_flatMap_le_mul _ layout fun h _ => hc h

private theorem sum_map_le_mul_length {α : Type*} (xs : List α) (f : α → ℕ) {c : ℕ}
    (hf : ∀ x ∈ xs, f x ≤ c) :
    (xs.map f).sum ≤ c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h1 := hf x List.mem_cons_self
    have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
    omega

private theorem ceilDiv_mul_le {B c w : ℕ} (hB : 0 < B) (hw : w ≤ c * B) :
    (w + B - 1) / B ≤ c := by
  refine (Nat.div_le_iff_le_mul_add_pred hB).mpr ?_
  rw [Nat.mul_comm] at hw
  omega

private theorem lruIOCost_wordLayoutBlockTrace_empty_le_of_bound {H V γ : Type} (P : Params)
    (s : H → V) (addr words : H → ℕ) {k : ℕ}
    (hk : ∀ h, lruFaults 1 [] (contiguousBlocks P.blockSize (addr h) (words h)) ≤ k)
    (prog : (PFunctor.mk H fun _ => V).FreeM γ) :
    lruIOCost P ∅ (wordLayoutBlockTrace P.blockSize s addr words prog) ≤
      k * countQueries s prog := by
  rw [lruIOCost_empty, wordLayoutBlockTrace, oracleBlockTrace]
  refine (lruFaults_empty_mono_cap P.cacheBlocks_pos _).trans ?_
  refine (lruFaults_one_flatMap_le _ _).trans ?_
  rw [← length_queryTrace s prog]
  exact sum_map_le_mul_length _ _ fun h _ => hk h

/-- Word-level block-aligned external-memory bridge: if every node starts at a `B`-aligned word
address (`P.blockSize ∣ addr h`) and fits in `c * B` words (`words h ≤ c * P.blockSize`), then for
any `M ≥ B`, empty-cache LRU (and hence the ideal cache) incurs at most `c * countQueries s prog`
I/Os on `wordLayoutBlockTrace`. -/
theorem lruIOCost_wordLayoutBlockTrace_empty_le_of_dvd {H V γ : Type} (P : Params) (s : H → V)
    (addr words : H → ℕ) {c : ℕ} (hdvd : ∀ h, P.blockSize ∣ addr h)
    (hwords : ∀ h, words h ≤ c * P.blockSize) (prog : (PFunctor.mk H fun _ => V).FreeM γ) :
    lruIOCost P ∅ (wordLayoutBlockTrace P.blockSize s addr words prog) ≤
      c * countQueries s prog := by
  refine lruIOCost_wordLayoutBlockTrace_empty_le_of_bound P s addr words (fun h => ?_) prog
  let P1 : Params := ⟨P.blockSize, P.blockSize, P.blockSize_pos, le_rfl⟩
  have h1 := lruIOCost_empty_contiguousBlocks_of_dvd P1 (hdvd h) (words h)
  rw [lruIOCost_empty, show P1.cacheBlocks = 1 from Nat.div_self P.blockSize_pos] at h1
  exact h1.le.trans (ceilDiv_mul_le P.blockSize_pos (hwords h))

/-- Word-level unaligned external-memory bridge: if every node fits in `c * B` words without
requiring block alignment, empty-cache LRU (and hence the ideal cache) incurs at most
`(c + 1) * countQueries s prog` I/Os on `wordLayoutBlockTrace`. -/
theorem lruIOCost_wordLayoutBlockTrace_empty_le {H V γ : Type} (P : Params) (s : H → V)
    (addr words : H → ℕ) {c : ℕ} (hwords : ∀ h, words h ≤ c * P.blockSize)
    (prog : (PFunctor.mk H fun _ => V).FreeM γ) :
    lruIOCost P ∅ (wordLayoutBlockTrace P.blockSize s addr words prog) ≤
      (c + 1) * countQueries s prog := by
  refine lruIOCost_wordLayoutBlockTrace_empty_le_of_bound P s addr words (fun h => ?_) prog
  let P1 : Params := ⟨P.blockSize, P.blockSize, P.blockSize_pos, le_rfl⟩
  have h1 := lruIOCost_empty_contiguousBlocks_le P1 (addr h) (words h)
  rw [lruIOCost_empty, show P1.cacheBlocks = 1 from Nat.div_self P.blockSize_pos] at h1
  exact h1.trans (Nat.add_le_add_right (ceilDiv_mul_le P.blockSize_pos (hwords h)) 1)

/-! ### Classic B-tree external-memory I/O bounds -/

section BTreeClients

variable {α β H : Type} [LinearOrder α]

/-- **External-memory B-tree lookup (`O(log_t N)` I/Os):** on a well-formed B-tree of minimum degree
`t` with a caller-supplied layout of at most `c` blocks per node, `lookupR` incurs at most
`c * (Nat.log t ((tr.size + 1) / 2) + 1)` block transfers under LRU (and hence also under the ideal
cache via `idealIOCost_le_lruIOCost`); see `BTree.NodeAccess.eval_lookupR` for evaluation
correctness. -/
theorem lookupR_lruIOCost_le_log (P : Params) (s₀ : Finset ℕ) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) (k : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (lookupR fuel k root)) ≤
      c * (Nat.log t ((tr.size + 1) / 2) + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_lookupR_le_log hwf hd hf k))

/-- **External-memory B-tree minimum query (`O(log_t N)` I/Os).** -/
theorem minR_lruIOCost_le_log (P : Params) (s₀ : Finset ℕ) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) :
    lruIOCost P s₀ (oracleBlockTrace s layout (minR fuel root)) ≤
      c * (Nat.log t ((tr.size + 1) / 2) + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_minR_le_log hwf hd hf))

/-- **External-memory B-tree maximum query (`O(log_t N)` I/Os).** -/
theorem maxR_lruIOCost_le_log (P : Params) (s₀ : Finset ℕ) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) :
    lruIOCost P s₀ (oracleBlockTrace s layout (maxR fuel root)) ≤
      c * (Nat.log t ((tr.size + 1) / 2) + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_maxR_le_log hwf hd hf))

/-- **External-memory order-statistic B-tree rank query (`O(log_t N)` I/Os).** -/
theorem rankR_lruIOCost_le_log (P : Params) (s₀ : Finset ℕ) {t fuel c : ℕ}
    {s : RankedStore α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : DenotesRanked s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) (k : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (rankR fuel k root)) ≤
      c * (Nat.log t ((tr.size + 1) / 2) + 1) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_rankR_le_log hwf hd hf k))

/-- **External-memory B-tree range query (`O(log_t N + K / t)` I/Os):** on a well-formed B-tree of
minimum degree `t ≥ 2` laid out with at most `c` blocks per node, `rangeR` incurs at most
`c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1))` block
transfers under LRU (and hence also under the ideal cache). -/
theorem rangeR_lruIOCost_le_log (P : Params) (s₀ : Finset ℕ) {t fuel c : ℕ}
    {s : Store α β H} {layout : H → List ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hc : ∀ h, (layout h).length ≤ c) (lo hi : α) :
    lruIOCost P s₀ (oracleBlockTrace s layout (rangeR fuel lo hi root)) ≤
      c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1)) :=
  (lruIOCost_oracleBlockTrace_le P s₀ s layout hc _).trans
    (Nat.mul_le_mul_left c (countQueries_rangeR_div_le_log hwf hd hf lo hi))

/-- **Word-level aligned external-memory B-tree range query (`O(log_t N + K / t)` I/Os):**
given caller-supplied `B`-aligned node addresses (`P.blockSize ∣ addr h`) and abstract per-node
word-size bounds `words h ≤ c * B` (not derived from a concrete Word-RAM serialization of
`NodeView`), scanning `[addr h, addr h + words h)` per visited node incurs at most
`c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1))` I/Os
under LRU (and hence under the ideal cache) for every `M ≥ B`. -/
theorem rangeR_wordLayout_lruIOCost_empty_le_log (P : Params) {t fuel c : ℕ}
    {s : Store α β H} {addr words : H → ℕ} {root : Option H} {tr : BTree α β}
    (hwf : BTree.IsWF t tr) (hd : Denotes s root tr) (hf : tr.height ≤ fuel)
    (hdvd : ∀ h, P.blockSize ∣ addr h) (hwords : ∀ h, words h ≤ c * P.blockSize) (lo hi : α) :
    lruIOCost P ∅ (wordLayoutBlockTrace P.blockSize s addr words (rangeR fuel lo hi root)) ≤
      c * (2 * (Nat.log t ((tr.size + 1) / 2) + 1) + (BTree.range lo hi tr).length / (t - 1)) :=
  (lruIOCost_wordLayoutBlockTrace_empty_le_of_dvd P s addr words hdvd hwords _).trans
    (Nat.mul_le_mul_left c (countQueries_rangeR_div_le_log hwf hd hf lo hi))

end BTreeClients

end Cslib.ExternalMemory
