/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MerkleTree.Prog
import CslibFrontier.Tactic.SuppCases

/-!
# Unpadded `2 * n` Binary-Heap Merkle Trees

Formalizes unpadded flat `2 * n` binary-heap Merkle trees for arbitrary leaf count `n ≥ 1` (no
power-of-two requirement). Leaves occupy `[n, 2 * n)`, internal nodes occupy `[1, n)`, the root is
`1`, the parent of `k ≥ 2` is `k / 2`, and the sibling of `k` is `k ^^^ 1`.

Leaf `idx < n` at node `n + idx` decomposes as `2 ^ (heapDepth n idx) + heapPos n idx` with
`heapDepth n idx = Nat.log 2 (n + idx) ∈ {Nat.log 2 n, Nat.clog 2 n}` and
`heapPos n idx < 2 ^ heapDepth n idx`. Because the low `heapDepth n idx` bits of `n + idx` match
`heapPos n idx`, verification reduces with zero loss to `Cslib.Crypto.merkleVerify` at depth
`heapDepth n idx` and offset `heapPos n idx`, recovering `merkleVerify` at `n = 2 ^ d`.

## Main definitions

* `heapDepth`, `heapPos`, `heapSibling`, `heapTreeLenLoop`, `heapTreeLen`: heap index arithmetic
  and pure `merkle_tree_len` right-shift loop.
* `heapNodeWith`, `heapSiblingsFrom`, `heapRootOfPathWith`, `heapMerkleVerifyWith`: unpadded heap
  tree over an arbitrary binary compression function `hash2` and leaf hash `leafHash`.
* `heapHash2`, `heapMerkleRoot`, `heapMerkleProve`, `heapMerkleVerify`: specialization to
  `Cslib.Crypto` keyed hashes.
* `HeapMerkleSoundData`, `heapExtractPath`: polymorphic bridge predicate for reconstructed flat
  `2 * n` heaps and sibling-path extraction.
* `heapNodeProg`, `heapMerkleRootProg`, `heapSiblingsProg`, `heapMerkleProveProg`,
  `heapMerkleVerifyProg`, `heapExtractLeafFromTrace`, `heapExtractTraceCollision`:
  `MerkleHashSpec` oracle programs and ROM extractors.

## Main results

* `log_two_mul_sub_one_eq_clog`, `heapDepth_eq_log_or_clog`, `heapTreeLen_eq_clog_add_one`.
* `heapMerkleVerifyWith_eq_heapMerkleVerify`, `heapMerkleVerify_two_pow_eq`,
  `heapMerkleVerify_heapMerkleProve`, `heapMerkleVerifyWith_complete`.
* `heapMerkle_binding`, `heapMerkle_binding_domain`, `heapMerkle_binding_honest`,
  `heapMerkle_binding_hash2`.
* `HeapMerkleSoundData.to_heapMerkleVerify`, `isQueryBounded_heapMerkleVerifyProg`,
  `pathQueriedInTrace_of_mem_support_mapM_heapMerkleVerifyProg`,
  `heapExtractLeafFromTrace_eq_some_of_heapMerkleVerify`,
  `heap_isCollision_extractTraceCollision`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023] (locator not
  verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.BCS.HeapMerkle

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Unpadded `2 * n` binary-heap index arithmetic -/

section IndexArith

/-- Depth (path length to root `1`) of leaf `idx` at node `n + idx` in a `2 * n` binary heap. -/
@[expose] def heapDepth (n idx : ℕ) : ℕ := Nat.log 2 (n + idx)

/-- Zero-based offset of node `n + idx` within its binary-tree level `2 ^ heapDepth n idx`. -/
@[expose] def heapPos (n idx : ℕ) : ℕ := n + idx - 2 ^ heapDepth n idx

/-- Sibling index `k ^^^ 1` in a flat `2 * n` binary heap. -/
@[expose] def heapSibling (k : ℕ) : ℕ := k ^^^ 1

/-- The XOR-1 sibling of an even node `2 * p` is `2 * p + 1`. -/
theorem heapSibling_two_mul (p : ℕ) : heapSibling (2 * p) = 2 * p + 1 := by
  unfold heapSibling
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, Nat.mul_mod_right, Nat.mul_add_mod_self_left, Nat.reduceMod,
      Nat.zero_ne_one, decide_false, decide_true, Bool.false_xor]
  | succ i =>
    simp only [Nat.testBit_succ]
    rw [show (2 * p) / 2 = p by omega, show (1 : ℕ) / 2 = 0 from rfl,
      show (2 * p + 1) / 2 = p by omega, Nat.zero_testBit, Bool.xor_false]

/-- The XOR-1 sibling of an odd node `2 * p + 1` is `2 * p`. -/
theorem heapSibling_two_mul_add_one (p : ℕ) : heapSibling (2 * p + 1) = 2 * p := by
  unfold heapSibling
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, Nat.mul_add_mod_self_left, Nat.mul_mod_right, Nat.reduceMod,
      Nat.zero_ne_one, decide_true, decide_false, Bool.xor_self]
  | succ i =>
    simp only [Nat.testBit_succ]
    rw [show (2 * p + 1) / 2 = p by omega, show (1 : ℕ) / 2 = 0 from rfl,
      show (2 * p) / 2 = p by omega, Nat.zero_testBit, Bool.xor_false]

/-- `heapSibling` coincides with `Cslib.Crypto.merkleSibling`. -/
theorem heapSibling_eq_merkleSibling (k : ℕ) : heapSibling k = merkleSibling k := by
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · simp only [merkleSibling, hev, ↓reduceIte]
    have hk : k = 2 * (k / 2) := by omega
    conv_lhs => rw [hk]
    rw [heapSibling_two_mul]
    omega
  · simp only [merkleSibling, hodd, Nat.one_ne_zero, ↓reduceIte]
    have hk : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hk]
    rw [heapSibling_two_mul_add_one]
    omega

/-- The sibling of any non-root node `k > 1` is at least `1`. -/
theorem heapSibling_pos_of_one_lt {k : ℕ} (hk : 1 < k) : 1 ≤ heapSibling k := by
  rw [heapSibling_eq_merkleSibling, merkleSibling]
  split_ifs <;> omega

/-- The sibling of any node `k < 2 * n` stays strictly below `2 * n`. -/
theorem heapSibling_lt_two_mul {n k : ℕ} (hk : k < 2 * n) : heapSibling k < 2 * n := by
  rw [heapSibling_eq_merkleSibling, merkleSibling]
  split_ifs <;> omega

/-- Lower power-of-two bound `2 ^ heapDepth n idx ≤ n + idx` for positive `n + idx`. -/
theorem two_pow_heapDepth_le {n idx : ℕ} (hpos : 0 < n + idx) : 2 ^ heapDepth n idx ≤ n + idx :=
  Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)

/-- Strict upper power-of-two bound `n + idx < 2 ^ (heapDepth n idx + 1)`. -/
theorem lt_two_pow_heapDepth_succ (n idx : ℕ) : n + idx < 2 ^ (heapDepth n idx + 1) :=
  Nat.lt_pow_succ_log_self Nat.one_lt_two (n + idx)

/-- The level offset `heapPos n idx` lies strictly below `2 ^ heapDepth n idx`. -/
theorem heapPos_lt_two_pow (n idx : ℕ) : heapPos n idx < 2 ^ heapDepth n idx := by
  have hlt := lt_two_pow_heapDepth_succ n idx
  rw [pow_succ'] at hlt
  unfold heapPos
  omega

/-- Exact decomposition `2 ^ heapDepth n idx + heapPos n idx = n + idx` for positive `n + idx`. -/
theorem two_pow_add_heapPos {n idx : ℕ} (hpos : 0 < n + idx) :
    2 ^ heapDepth n idx + heapPos n idx = n + idx :=
  Nat.add_sub_cancel' (two_pow_heapDepth_le hpos)

/-- For every `n ≥ 1`, the depth of the last heap node `2 * n - 1` equals `Nat.clog 2 n`. -/
theorem log_two_mul_sub_one_eq_clog {n : ℕ} (hn : 0 < n) :
    Nat.log 2 (2 * n - 1) = Nat.clog 2 n := by
  refine Nat.le_antisymm ?_ ?_
  · have hc : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog Nat.one_lt_two n
    have hlt : 2 * n - 1 < 2 ^ (Nat.clog 2 n + 1) := by
      rw [pow_succ']
      omega
    exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hlt)
  · refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * n - 1)
    rw [pow_succ'] at hlt
    omega

/-- Every leaf depth is at least `Nat.log 2 n`. -/
theorem log_le_heapDepth (n idx : ℕ) : Nat.log 2 n ≤ heapDepth n idx :=
  Nat.log_mono_right (Nat.le_add_right n idx)

/-- Every in-range leaf `idx < n` has depth at most `Nat.clog 2 n`. -/
theorem heapDepth_le_clog {n idx : ℕ} (hidx : idx < n) : heapDepth n idx ≤ Nat.clog 2 n := by
  rw [← log_two_mul_sub_one_eq_clog (by omega : 0 < n)]
  exact Nat.log_mono_right (by omega)

/-- Ceiling base-2 logarithm exceeds floor base-2 logarithm by at most `1`. -/
theorem clog_two_le_log_two_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le

/-- Every in-range leaf depth lies in `{Nat.log 2 n, Nat.clog 2 n}`. -/
theorem heapDepth_eq_log_or_clog {n idx : ℕ} (hidx : idx < n) :
    heapDepth n idx = Nat.log 2 n ∨ heapDepth n idx = Nat.clog 2 n := by
  have := log_le_heapDepth n idx
  have := heapDepth_le_clog hidx
  have := clog_two_le_log_two_add_one n
  omega

/-- At `n = 2 ^ d`, every leaf `idx < 2 ^ d` has uniform depth `d`. -/
theorem heapDepth_two_pow {d idx : ℕ} (hidx : idx < 2 ^ d) : heapDepth (2 ^ d) idx = d := by
  have hlo := log_le_heapDepth (2 ^ d) idx
  rw [Nat.log_pow Nat.one_lt_two] at hlo
  have hhi := heapDepth_le_clog hidx
  rw [Nat.clog_pow 2 d Nat.one_lt_two] at hhi
  omega

/-- At `n = 2 ^ d`, the level offset `heapPos (2 ^ d) idx` equals `idx`. -/
theorem heapPos_two_pow {d idx : ℕ} (hidx : idx < 2 ^ d) : heapPos (2 ^ d) idx = idx := by
  unfold heapPos
  rw [heapDepth_two_pow hidx, Nat.add_sub_cancel_left]

/-- A single-leaf heap (`n = 1`) has depth `0` at leaf `0`. -/
theorem heapDepth_one_zero : heapDepth 1 0 = 0 := by
  simp only [heapDepth, Nat.add_zero, Nat.log_one_right]

/-- Pure right-shift loop computing `Nat.log 2 pos + acc`, matching `merkle_tree_len`. -/
@[expose] def heapTreeLenLoop (pos acc : ℕ) : ℕ :=
  if pos > 1 then heapTreeLenLoop (pos >>> 1) (acc + 1) else acc
termination_by pos
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  omega

/-- Pure `merkle_tree_len` for an `n`-leaf flat `2 * n` binary heap (`n ≥ 1`). -/
@[expose] def heapTreeLen (n : ℕ) : ℕ := heapTreeLenLoop (n - 1 + n) 1

/-- `heapTreeLenLoop pos acc = Nat.log 2 pos + acc`. -/
theorem heapTreeLenLoop_eq_log_add (pos acc : ℕ) :
    heapTreeLenLoop pos acc = Nat.log 2 pos + acc := by
  unfold heapTreeLenLoop
  by_cases h : pos > 1
  · simp only [h, ↓reduceIte]
    rw [heapTreeLenLoop_eq_log_add (pos >>> 1) (acc + 1), Nat.shiftRight_eq_div_pow, pow_one]
    have hlog : Nat.log 2 pos = Nat.log 2 (pos / 2) + 1 :=
      Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega)
    omega
  · simp only [h, ↓reduceIte]
    rw [Nat.log_eq_zero_iff.mpr (Or.inl (by omega)), Nat.zero_add]
termination_by pos
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  omega

/-- For every `n ≥ 1`, `heapTreeLen n = Nat.clog 2 n + 1`. -/
theorem heapTreeLen_eq_clog_add_one {n : ℕ} (hn : 0 < n) : heapTreeLen n = Nat.clog 2 n + 1 := by
  rw [heapTreeLen, heapTreeLenLoop_eq_log_add, show n - 1 + n = 2 * n - 1 by omega,
    log_two_mul_sub_one_eq_clog hn]

/-- For every `n ≥ 1`, `heapTreeLen n - 1 = Nat.clog 2 n`. -/
theorem heapTreeLen_sub_one_eq_clog {n : ℕ} (hn : 0 < n) : heapTreeLen n - 1 = Nat.clog 2 n := by
  rw [heapTreeLen_eq_clog_add_one hn, Nat.add_sub_cancel]

/-- Every in-range leaf depth is bounded by `heapTreeLen n - 1`. -/
theorem heapDepth_le_heapTreeLen_sub_one {n idx : ℕ} (hidx : idx < n) :
    heapDepth n idx ≤ heapTreeLen n - 1 := by
  rw [heapTreeLen_sub_one_eq_clog (by omega)]
  exact heapDepth_le_clog hidx

/-- Exact `log 2`, `clog 2`, and non-power-of-two proof for `2 ^ k < n < 2 ^ (k + 1)`. -/
theorem log_clog_of_strict_between {n k : ℕ} (hlo : 2 ^ k < n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log 2 n = k ∧ Nat.clog 2 n = k + 1 ∧ ¬ ∃ m : ℕ, n = 2 ^ m := by
  have hlog : Nat.log 2 n = k := Nat.le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hhi))
    ((Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr hlo.le)
  have hclog : Nat.clog 2 n = k + 1 := Nat.le_antisymm
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hhi.le)
    ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hlo)
  refine ⟨hlog, hclog, fun ⟨m, hm⟩ => ?_⟩
  have h1 : Nat.log 2 n = m := by rw [hm, Nat.log_pow Nat.one_lt_two]
  have h2 : Nat.clog 2 n = m := by rw [hm, Nat.clog_pow 2 m Nat.one_lt_two]
  omega

end IndexArith

/-! ### 2. Pure unpadded `2 * n` binary-heap Merkle tree -/

section PureTree

/-- Node `k` of the unpadded flat `2 * n` binary-heap Merkle tree over `leaves`: `0 ↦ []`, internal
`1 ≤ k < n` hashes children `2 * k` and `2 * k + 1` via `hash2`, and `k ≥ n` hashes `leaves (k - n)`
via `leafHash`. -/
@[expose] def heapNodeWith (hash2 : List Bool → List Bool → List Bool)
    (leafHash : List Bool → List Bool) (n : ℕ) (leaves : ℕ → List Bool) (k : ℕ) : List Bool :=
  if _h0 : k = 0 then []
  else if _hk : k < n then
    hash2 (heapNodeWith hash2 leafHash n leaves (2 * k))
      (heapNodeWith hash2 leafHash n leaves (2 * k + 1))
  else leafHash (leaves (k - n))
termination_by 2 * n - k
decreasing_by all_goals omega

/-- Bottom-up sibling path from heap node `k` to root `1` via `k ^^^ 1` and `k / 2`. -/
@[expose] def heapSiblingsFrom {α : Type} (layer : ℕ → α) (k : ℕ) : List α :=
  if _hk : 1 < k then layer (heapSibling k) :: heapSiblingsFrom layer (k / 2) else []
termination_by k
decreasing_by omega

/-- Recompute a candidate root from digest `cur` at heap node `k` along `path` using `hash2`. -/
@[expose] def heapRootOfPathWith (hash2 : List Bool → List Bool → List Bool) :
    List Bool → ℕ → List (List Bool) → List Bool
  | cur, _, [] => cur
  | cur, k, sib :: rest =>
    heapRootOfPathWith hash2 (if k % 2 = 0 then hash2 cur sib else hash2 sib cur) (k / 2) rest

/-- Verify an unpadded `2 * n` heap opening under arbitrary `hash2` and `leafHash`. -/
@[expose] def heapMerkleVerifyWith (hash2 : List Bool → List Bool → List Bool)
    (leafHash : List Bool → List Bool) (n : ℕ) (root : List Bool) (idx : ℕ)
    (leaf : List Bool) (path : List (List Bool)) : Bool :=
  decide (idx < n) && path.length == heapDepth n idx &&
    path.all (fun s => s.length == root.length) &&
    heapRootOfPathWith hash2 (leafHash leaf) (n + idx) path == root

/-- Binary internal-node hash induced by `H key` via `encProd encBits encBits`. -/
@[expose] def heapHash2 (H : List Bool → List Bool → List Bool) (key l r : List Bool) : List Bool :=
  H key (encProd encBits encBits (l, r))

/-- Root digest (node `1`) of the unpadded `2 * n` heap Merkle tree under `H key`. -/
@[expose] def heapMerkleRoot (H : List Bool → List Bool → List Bool) (key : List Bool)
    (n : ℕ) (leaves : ℕ → List Bool) : List Bool :=
  heapNodeWith (heapHash2 H key) (H key) n leaves 1

/-- Honest sibling authentication path for leaf `idx` (node `n + idx`) under `H key`. -/
@[expose] def heapMerkleProve (H : List Bool → List Bool → List Bool) (key : List Bool)
    (n : ℕ) (leaves : ℕ → List Bool) (idx : ℕ) : List (List Bool) :=
  heapSiblingsFrom (heapNodeWith (heapHash2 H key) (H key) n leaves) (n + idx)

/-- Verify an unpadded `2 * n` heap opening under `H key` via `Cslib.Crypto.merkleVerify` at
depth `heapDepth n idx` and offset `heapPos n idx`. -/
@[expose] def heapMerkleVerify (H : List Bool → List Bool → List Bool) (key : List Bool)
    (n : ℕ) (root : List Bool) (idx : ℕ) (leaf : List Bool) (path : List (List Bool)) : Bool :=
  decide (idx < n) && merkleVerify H key (heapDepth n idx) root (heapPos n idx) leaf path

/-- Internal-node equation for `heapNodeWith`. -/
theorem heapNodeWith_internal (hash2 : List Bool → List Bool → List Bool)
    (leafHash : List Bool → List Bool) (n : ℕ) (leaves : ℕ → List Bool)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) :
    heapNodeWith hash2 leafHash n leaves p =
      hash2 (heapNodeWith hash2 leafHash n leaves (2 * p))
        (heapNodeWith hash2 leafHash n leaves (2 * p + 1)) := by
  rw [heapNodeWith]
  simp only [show p ≠ 0 by omega, ↓reduceDIte, hpn]

/-- Leaf-node equation for `heapNodeWith`. -/
theorem heapNodeWith_leaf (hash2 : List Bool → List Bool → List Bool)
    (leafHash : List Bool → List Bool) (n : ℕ) (leaves : ℕ → List Bool)
    {idx : ℕ} (hpos : 0 < n + idx) :
    heapNodeWith hash2 leafHash n leaves (n + idx) = leafHash (leaves idx) := by
  rw [heapNodeWith]
  simp only [show n + idx ≠ 0 by omega, show ¬ (n + idx < n) by omega, ↓reduceDIte,
    Nat.add_sub_cancel_left]

/-- Every positive node of `heapNodeWith` has length `ℓ` for `ℓ`-bit hashes. -/
theorem length_heapNodeWith {hash2 : List Bool → List Bool → List Bool}
    {leafHash : List Bool → List Bool} {ℓ : ℕ}
    (hh2 : ∀ l r, (hash2 l r).length = ℓ) (hlf : ∀ x, (leafHash x).length = ℓ)
    (n : ℕ) (leaves : ℕ → List Bool) {k : ℕ} (hk : 1 ≤ k) :
    (heapNodeWith hash2 leafHash n leaves k).length = ℓ := by
  rw [heapNodeWith]
  simp only [show k ≠ 0 by omega, ↓reduceDIte]
  split_ifs
  · exact hh2 _ _
  · exact hlf _

/-- `heapSiblingsFrom layer k` has exact length `Nat.log 2 k`. -/
theorem length_heapSiblingsFrom {α : Type} (layer : ℕ → α) (k : ℕ) :
    (heapSiblingsFrom layer k).length = Nat.log 2 k := by
  unfold heapSiblingsFrom
  by_cases hk : 1 < k
  · simp only [hk, ↓reduceDIte, List.length_cons, length_heapSiblingsFrom layer (k / 2)]
    exact (Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega : 2 ≤ k)).symm
  · simp only [hk, ↓reduceDIte, List.length_nil]
    exact (Nat.log_eq_zero_iff.mpr (Or.inl (by omega))).symm
termination_by k
decreasing_by omega

/-- `heapMerkleProve` returns a path of exact length `heapDepth n idx`. -/
theorem length_heapMerkleProve (H : List Bool → List Bool → List Bool) (key : List Bool)
    (n : ℕ) (leaves : ℕ → List Bool) (idx : ℕ) :
    (heapMerkleProve H key n leaves idx).length = heapDepth n idx :=
  length_heapSiblingsFrom _ (n + idx)

/-- Step equivalence of `heapRootOfPathWith` and `List.foldl (merkleInputsStep H key)`. -/
private theorem heapRootOfPathWith_eq_foldl (H : List Bool → List Bool → List Bool)
    (key : List Bool) : ∀ (path : List (List Bool)) (pos : ℕ) (acc : List (List Bool)),
      heapRootOfPathWith (heapHash2 H key) (H key (acc.headD [])) (2 ^ path.length + pos) path =
        H key ((path.foldl (merkleInputsStep H key) (acc, pos)).1.headD [])
  | [], _, _ => rfl
  | sib :: rest, pos, acc => by
    simp only [List.length_cons, heapRootOfPathWith, List.foldl_cons, merkleInputsStep, heapHash2]
    have h2 : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := pow_succ' 2 rest.length
    have hdiv : (2 ^ (rest.length + 1) + pos) / 2 = 2 ^ rest.length + pos / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one pos with hev | hodd
    · have hmod : (2 ^ (rest.length + 1) + pos) % 2 = 0 := by omega
      simp only [hmod, hev, hdiv, ↓reduceIte]
      exact heapRootOfPathWith_eq_foldl H key rest (pos / 2)
        (encProd encBits encBits (H key (acc.headD []), sib) :: acc)
    · have hmod : (2 ^ (rest.length + 1) + pos) % 2 = 1 := by omega
      simp only [hmod, hodd, hdiv, Nat.one_ne_zero, ↓reduceIte]
      exact heapRootOfPathWith_eq_foldl H key rest (pos / 2)
        (encProd encBits encBits (sib, H key (acc.headD [])) :: acc)

/-- `heapRootOfPathWith (heapHash2 H key)` equals `merkleRootOfPath` at `2 ^ path.length + pos`. -/
theorem heapRootOfPathWith_eq_merkleRootOfPath (H : List Bool → List Bool → List Bool)
    (key leaf : List Bool) (pos : ℕ) (path : List (List Bool)) :
    heapRootOfPathWith (heapHash2 H key) (H key leaf) (2 ^ path.length + pos) path =
      merkleRootOfPath H key leaf pos path :=
  heapRootOfPathWith_eq_foldl H key path pos [leaf]

/-- Propositional characterization of `heapMerkleVerify`. -/
theorem heapMerkleVerify_eq_true_iff {H : List Bool → List Bool → List Bool} {key : List Bool}
    {n idx : ℕ} {root leaf : List Bool} {path : List (List Bool)} :
    heapMerkleVerify H key n root idx leaf path = true ↔
      idx < n ∧ merkleVerify H key (heapDepth n idx) root (heapPos n idx) leaf path = true := by
  simp only [heapMerkleVerify, Bool.and_eq_true, decide_eq_true_eq]

/-- Propositional characterization of `heapMerkleVerifyWith`. -/
theorem heapMerkleVerifyWith_eq_true_iff {hash2 : List Bool → List Bool → List Bool}
    {leafHash : List Bool → List Bool} {n idx : ℕ} {root leaf : List Bool}
    {path : List (List Bool)} :
    heapMerkleVerifyWith hash2 leafHash n root idx leaf path = true ↔
      idx < n ∧ path.length = heapDepth n idx ∧ (∀ s ∈ path, s.length = root.length) ∧
        heapRootOfPathWith hash2 (leafHash leaf) (n + idx) path = root := by
  simp only [heapMerkleVerifyWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, and_assoc]

/-- `heapMerkleVerifyWith` at `heapHash2 H key` and `H key` equals `heapMerkleVerify`. -/
theorem heapMerkleVerifyWith_eq_heapMerkleVerify (H : List Bool → List Bool → List Bool)
    (key : List Bool) (n : ℕ) (root : List Bool) (idx : ℕ) (leaf : List Bool)
    (path : List (List Bool)) :
    heapMerkleVerifyWith (heapHash2 H key) (H key) n root idx leaf path =
      heapMerkleVerify H key n root idx leaf path := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [heapMerkleVerifyWith_eq_true_iff, heapMerkleVerify_eq_true_iff, merkleVerify_eq_true_iff]
  constructor
  · rintro ⟨hidx, hlen, hsibs, hrt⟩
    refine ⟨hidx, hlen, heapPos_lt_two_pow n idx, hsibs, ?_⟩
    rw [← heapRootOfPathWith_eq_merkleRootOfPath, hlen, two_pow_add_heapPos (by omega), hrt]
  · rintro ⟨hidx, hlen, -, hsibs, hrt⟩
    refine ⟨hidx, hlen, hsibs, ?_⟩
    rw [← two_pow_add_heapPos (by omega : 0 < n + idx), ← hlen,
      heapRootOfPathWith_eq_merkleRootOfPath, hrt]

/-- At `n = 2 ^ d`, `heapMerkleVerify` equals `Cslib.Crypto.merkleVerify`. -/
theorem heapMerkleVerify_two_pow_eq (H : List Bool → List Bool → List Bool) (key : List Bool)
    (d : ℕ) (root : List Bool) (idx : ℕ) (leaf : List Bool) (path : List (List Bool)) :
    heapMerkleVerify H key (2 ^ d) root idx leaf path =
      merkleVerify H key d root idx leaf path := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [heapMerkleVerify_eq_true_iff]
  constructor
  · rintro ⟨hidx, hver⟩
    rwa [heapDepth_two_pow hidx, heapPos_two_pow hidx] at hver
  · intro hver
    obtain ⟨-, hidx, -, -⟩ := merkleVerify_eq_true_iff.mp hver
    exact ⟨hidx, by rwa [heapDepth_two_pow hidx, heapPos_two_pow hidx]⟩

/-- General upward walk on an active subset of any flat `2 * n` heap: every sibling satisfies `P`
and `heapRootOfPathWith` recomputes `toBits (layer 1)`. -/
private theorem heapSiblingsFrom_walk {D : Type} {hash2 : D → D → D} {toBits : D → List Bool}
    {bitHash2 : List Bool → List Bool → List Bool} {n : ℕ} {layer : ℕ → D}
    {active : ℕ → Prop} {valid : D → Prop}
    (hnode : ∀ l r, valid l → valid r → bitHash2 (toBits l) (toBits r) = toBits (hash2 l r))
    (hpar : ∀ p, 1 ≤ p → p < n → (active (2 * p) ∨ active (2 * p + 1)) → active p)
    (hhash : ∀ p, 1 ≤ p → p < n → active p →
      layer p = hash2 (layer (2 * p)) (layer (2 * p + 1)) ∧
        valid (layer (2 * p)) ∧ valid (layer (2 * p + 1)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < 2 * n) (hact : active k) :
    (∀ d ∈ heapSiblingsFrom layer k, valid d) ∧
      heapRootOfPathWith bitHash2 (toBits (layer k)) k
        ((heapSiblingsFrom layer k).map toBits) = toBits (layer 1) := by
  unfold heapSiblingsFrom
  by_cases hk : 1 < k
  · simp only [hk, ↓reduceDIte, List.map_cons, heapRootOfPathWith]
    have hp1 : 1 ≤ k / 2 := by omega
    have hpn : k / 2 < n := by omega
    rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
    · have hkeq : k = 2 * (k / 2) := by omega
      have hsib : heapSibling k = 2 * (k / 2) + 1 := by
        conv_lhs => rw [hkeq]
        exact heapSibling_two_mul (k / 2)
      have hactP := hpar (k / 2) hp1 hpn (Or.inl (hkeq ▸ hact))
      obtain ⟨hpeq, hvl, hvr⟩ := hhash (k / 2) hp1 hpn hactP
      obtain ⟨ihV, ihR⟩ := heapSiblingsFrom_walk hnode hpar hhash (k / 2) hp1 (by omega) hactP
      refine ⟨fun d hd => (List.mem_cons.mp hd).elim (fun h => h ▸ hsib ▸ hvr) (ihV d), ?_⟩
      simp only [hev, ↓reduceIte, hsib]
      conv_lhs =>
        arg 2
        arg 1
        rw [hkeq]
      rw [hnode _ _ hvl hvr, ← hpeq, ihR]
    · have hkeq : k = 2 * (k / 2) + 1 := by omega
      have hsib : heapSibling k = 2 * (k / 2) := by
        conv_lhs => rw [hkeq]
        exact heapSibling_two_mul_add_one (k / 2)
      have hactP := hpar (k / 2) hp1 hpn (Or.inr (hkeq ▸ hact))
      obtain ⟨hpeq, hvl, hvr⟩ := hhash (k / 2) hp1 hpn hactP
      obtain ⟨ihV, ihR⟩ := heapSiblingsFrom_walk hnode hpar hhash (k / 2) hp1 (by omega) hactP
      refine ⟨fun d hd => (List.mem_cons.mp hd).elim (fun h => h ▸ hsib ▸ hvl) (ihV d), ?_⟩
      simp only [hodd, Nat.one_ne_zero, ↓reduceIte, hsib]
      conv_lhs =>
        arg 2
        arg 2
        rw [hkeq]
      rw [hnode _ _ hvl hvr, ← hpeq, ihR]
  · obtain rfl : k = 1 := by omega
    simp only [hk, ↓reduceDIte, List.map_nil, List.not_mem_nil, false_implies, implies_true,
      heapRootOfPathWith, and_self]
termination_by k
decreasing_by all_goals omega

/-- Recomputing upward from any node `1 ≤ k < 2 * n` of `heapNodeWith` recovers root node `1`. -/
theorem heapRootOfPathWith_heapNodeWith (hash2 : List Bool → List Bool → List Bool)
    (leafHash : List Bool → List Bool) (n : ℕ) (leaves : ℕ → List Bool)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < 2 * n) :
    heapRootOfPathWith hash2 (heapNodeWith hash2 leafHash n leaves k) k
      (heapSiblingsFrom (heapNodeWith hash2 leafHash n leaves) k) =
        heapNodeWith hash2 leafHash n leaves 1 := by
  have h := (heapSiblingsFrom_walk (hash2 := hash2) (toBits := id) (bitHash2 := hash2)
    (active := fun _ => True) (valid := fun _ => True) (fun _ _ _ _ => rfl) (fun _ _ _ _ => trivial)
    (fun p hp1 hpn _ => ⟨heapNodeWith_internal hash2 leafHash n leaves hp1 hpn, trivial, trivial⟩)
    k hk1 hkn trivial).2
  rwa [List.map_id] at h

/-- **Generic completeness** for `heapMerkleVerifyWith` on any unpadded `2 * n` heap (`idx < n`). -/
theorem heapMerkleVerifyWith_complete {hash2 : List Bool → List Bool → List Bool}
    {leafHash : List Bool → List Bool} {ℓ : ℕ}
    (hh2 : ∀ l r, (hash2 l r).length = ℓ) (hlf : ∀ x, (leafHash x).length = ℓ)
    (n : ℕ) (leaves : ℕ → List Bool) {idx : ℕ} (hidx : idx < n) :
    heapMerkleVerifyWith hash2 leafHash n (heapNodeWith hash2 leafHash n leaves 1) idx (leaves idx)
      (heapSiblingsFrom (heapNodeWith hash2 leafHash n leaves) (n + idx)) = true := by
  obtain ⟨hsibs, hrt⟩ := heapSiblingsFrom_walk (hash2 := hash2) (toBits := id) (bitHash2 := hash2)
    (active := fun _ => True) (valid := fun s => s.length = ℓ)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => trivial)
    (fun p hp1 hpn _ => ⟨heapNodeWith_internal hash2 leafHash n leaves hp1 hpn,
      length_heapNodeWith hh2 hlf n leaves (by omega),
      length_heapNodeWith hh2 hlf n leaves (by omega)⟩)
    (n + idx) (by omega) (by omega) trivial
  rw [List.map_id] at hrt
  have hrtLen : (heapNodeWith hash2 leafHash n leaves 1).length = ℓ :=
    length_heapNodeWith hh2 hlf n leaves le_rfl
  rw [heapMerkleVerifyWith_eq_true_iff]
  refine ⟨hidx, length_heapSiblingsFrom _ _, fun s hs => (hsibs s hs).trans hrtLen.symm, ?_⟩
  rwa [← heapNodeWith_leaf hash2 leafHash n leaves (by omega : 0 < n + idx)]

/-- `merkleRootOfPath` along `heapMerkleProve` recovers `heapMerkleRoot` (no length hypothesis). -/
theorem merkleRootOfPath_heapMerkleProve (H : List Bool → List Bool → List Bool) (key : List Bool)
    (n : ℕ) (leaves : ℕ → List Bool) {idx : ℕ} (hidx : idx < n) :
    merkleRootOfPath H key (leaves idx) (heapPos n idx) (heapMerkleProve H key n leaves idx) =
      heapMerkleRoot H key n leaves := by
  rw [← heapRootOfPathWith_eq_merkleRootOfPath, length_heapMerkleProve,
    two_pow_add_heapPos (by omega : 0 < n + idx),
    ← heapNodeWith_leaf (heapHash2 H key) (H key) n leaves (by omega : 0 < n + idx)]
  exact heapRootOfPathWith_heapNodeWith (heapHash2 H key) (H key) n leaves (by omega) (by omega)

/-- **Completeness of `heapMerkleVerify`** for arbitrary `n ≥ 1` and `idx < n`. -/
theorem heapMerkleVerify_heapMerkleProve {H : List Bool → List Bool → List Bool} {key : List Bool}
    {ℓ : ℕ} (hlen : ∀ x, (H key x).length = ℓ)
    (n : ℕ) (leaves : ℕ → List Bool) {idx : ℕ} (hidx : idx < n) :
    heapMerkleVerify H key n (heapMerkleRoot H key n leaves) idx (leaves idx)
      (heapMerkleProve H key n leaves idx) = true := by
  rw [← heapMerkleVerifyWith_eq_heapMerkleVerify]
  exact heapMerkleVerifyWith_complete (fun _ _ => hlen _) hlen n leaves hidx

/-- **Position binding (`heapMerkle_binding`)**: two accepted openings of `idx` to distinct leaves
yield an explicit collision of `H key` via `extractMerkleCollision`. -/
theorem heapMerkle_binding {H : List Bool → List Bool → List Bool} {key : List Bool}
    {n idx : ℕ} {root leaf₁ leaf₂ : List Bool} {path₁ path₂ : List (List Bool)}
    (h₁ : heapMerkleVerify H key n root idx leaf₁ path₁ = true)
    (h₂ : heapMerkleVerify H key n root idx leaf₂ path₂ = true)
    (hne : leaf₁ ≠ leaf₂) (secParam : ℕ) :
    isCollision H (fun _ _ => true) secParam key
      (extractMerkleCollision H key leaf₁ leaf₂ (heapPos n idx) path₁ path₂).1
      (extractMerkleCollision H key leaf₁ leaf₂ (heapPos n idx) path₁ path₂).2 = true :=
  isCollision_of_merkleVerify (heapMerkleVerify_eq_true_iff.mp h₁).2
    (heapMerkleVerify_eq_true_iff.mp h₂).2 hne secParam

/-- **Domain-restricted position binding** on `merkleHashDomain leafSpace σ`. -/
theorem heapMerkle_binding_domain {H : List Bool → List Bool → List Bool} {key : List Bool}
    {leafSpace : ℕ → List Bool → Bool} {σ n idx : ℕ} {root leaf₁ leaf₂ : List Bool}
    {path₁ path₂ : List (List Bool)} (hlen : ∀ x, (H key x).length = σ)
    (h₁ : heapMerkleVerify H key n root idx leaf₁ path₁ = true)
    (h₂ : heapMerkleVerify H key n root idx leaf₂ path₂ = true)
    (hl₁ : leafSpace σ leaf₁ = true) (hl₂ : leafSpace σ leaf₂ = true) (hne : leaf₁ ≠ leaf₂) :
    isCollision H (merkleHashDomain leafSpace) σ key
      (extractMerkleCollision H key leaf₁ leaf₂ (heapPos n idx) path₁ path₂).1
      (extractMerkleCollision H key leaf₁ leaf₂ (heapPos n idx) path₁ path₂).2 = true :=
  isCollision_merkleHashDomain_of_merkleVerify hlen
    (heapMerkleVerify_eq_true_iff.mp h₁).2 (heapMerkleVerify_eq_true_iff.mp h₂).2 hl₁ hl₂ hne

/-- **Binding against an honest unpadded heap**: an accepted opening disagreeing with `leaves idx`
yields an explicit collision against `heapMerkleProve` (no digest-length assumption needed). -/
theorem heapMerkle_binding_honest {H : List Bool → List Bool → List Bool} {key : List Bool}
    {n idx : ℕ} {leaves : ℕ → List Bool} {leaf : List Bool} {path : List (List Bool)}
    (h : heapMerkleVerify H key n (heapMerkleRoot H key n leaves) idx leaf path = true)
    (hne : leaf ≠ leaves idx) (secParam : ℕ) :
    let col := extractMerkleCollision H key leaf (leaves idx) (heapPos n idx) path
      (heapMerkleProve H key n leaves idx)
    isCollision H (fun _ _ => true) secParam key col.1 col.2 = true := by
  obtain ⟨hidx, hver⟩ := heapMerkleVerify_eq_true_iff.mp h
  obtain ⟨hlen, -, -, hroot⟩ := merkleVerify_eq_true_iff.mp hver
  exact isCollision_extractMerkleCollision secParam
    (hlen.trans (length_heapMerkleProve H key n leaves idx).symm) hne
    (hroot.trans (merkleRootOfPath_heapMerkleProve H key n leaves hidx).symm)

/-- Equal-length paths reaching the same root from distinct digests yield a `hash2` collision. -/
private theorem exists_hash2_collision {hash2 : List Bool → List Bool → List Bool} :
    ∀ {p₁ p₂ : List (List Bool)} {c₁ c₂ : List Bool} (k : ℕ), p₁.length = p₂.length → c₁ ≠ c₂ →
      heapRootOfPathWith hash2 c₁ k p₁ = heapRootOfPathWith hash2 c₂ k p₂ →
      ∃ l₁ r₁ l₂ r₂, (l₁, r₁) ≠ (l₂, r₂) ∧ hash2 l₁ r₁ = hash2 l₂ r₂
  | [], [], _, _, _, _, hne, heq => absurd heq hne
  | s₁ :: p₁, s₂ :: p₂, c₁, c₂, k, hlen, hne, heq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [heapRootOfPathWith] at heq
    by_cases hev : k % 2 = 0 <;> simp only [hev, ↓reduceIte] at heq
    · by_cases hs : hash2 c₁ s₁ = hash2 c₂ s₂
      · exact ⟨c₁, s₁, c₂, s₂, fun h => hne (Prod.mk.inj h).1, hs⟩
      · exact exists_hash2_collision (k / 2) hlen hs heq
    · by_cases hs : hash2 s₁ c₁ = hash2 s₂ c₂
      · exact ⟨s₁, c₁, s₂, c₂, fun h => hne (Prod.mk.inj h).2, hs⟩
      · exact exists_hash2_collision (k / 2) hlen hs heq

/-- **Generic `hash2` position binding**: two accepted `heapMerkleVerifyWith` openings of `idx` to
distinct leaves yield either a `leafHash` collision or a `hash2` pair collision. -/
theorem heapMerkle_binding_hash2 {hash2 : List Bool → List Bool → List Bool}
    {leafHash : List Bool → List Bool} {n idx : ℕ} {root leaf₁ leaf₂ : List Bool}
    {path₁ path₂ : List (List Bool)}
    (h₁ : heapMerkleVerifyWith hash2 leafHash n root idx leaf₁ path₁ = true)
    (h₂ : heapMerkleVerifyWith hash2 leafHash n root idx leaf₂ path₂ = true)
    (hne : leaf₁ ≠ leaf₂) :
    (leaf₁ ≠ leaf₂ ∧ leafHash leaf₁ = leafHash leaf₂) ∨
      ∃ l₁ r₁ l₂ r₂, (l₁, r₁) ≠ (l₂, r₂) ∧ hash2 l₁ r₁ = hash2 l₂ r₂ := by
  obtain ⟨-, hlen₁, -, hrt₁⟩ := heapMerkleVerifyWith_eq_true_iff.mp h₁
  obtain ⟨-, hlen₂, -, hrt₂⟩ := heapMerkleVerifyWith_eq_true_iff.mp h₂
  by_cases hlf : leafHash leaf₁ = leafHash leaf₂
  · exact Or.inl ⟨hne, hlf⟩
  · exact Or.inr (exists_hash2_collision (n + idx) (hlen₁.trans hlen₂.symm) hlf
      (hrt₁.trans hrt₂.symm))

end PureTree

/-! ### 3. Polymorphic `HeapMerkleSoundData` bridge for reconstructed `2 * n` heaps -/

section SoundDataBridge

/-- Polymorphic soundness predicate for a reconstructed flat `2 * n` Merkle heap over digest type
`D`, matching the five-field multi-proof heap-reconstruction interface with no `n = 2 ^ d`
assumption. -/
structure HeapMerkleSoundData {D : Type} (hash2 : D → D → D) (dsize : D → ℕ)
    (n dlen : ℕ) (root : D) (numQueries : ℕ) (queryIdx : ℕ → ℕ) (queryLeaf : ℕ → D)
    (layer : ℕ → D) (active : ℕ → Prop) : Prop where
  /-- Root node `1` equals `root`. -/
  root_eq : layer 1 = root
  /-- Root has exact digest size `dlen`. -/
  root_size : dsize root = dlen
  /-- Every queried leaf `k < numQueries` is in `[0, n)`, active, and equals `queryLeaf k`. -/
  leaf_eq : ∀ k, k < numQueries →
    queryIdx k < n ∧ active (n + queryIdx k) ∧ layer (n + queryIdx k) = queryLeaf k
  /-- Active set is closed upward to parents in `[1, n)`. -/
  active_parent : ∀ p, 1 ≤ p → p < n → (active (2 * p) ∨ active (2 * p + 1)) → active p
  /-- Every active internal node equals `hash2` of its two `dlen`-sized children. -/
  node_hash : ∀ p, 1 ≤ p → p < n → active p →
    layer p = hash2 (layer (2 * p)) (layer (2 * p + 1)) ∧
      dsize (layer (2 * p)) = dlen ∧ dsize (layer (2 * p + 1)) = dlen

/-- Extract the bit-string sibling path for leaf `idx` from a flat `2 * n` heap. -/
@[expose] def heapExtractPath {D : Type} (toBits : D → List Bool) (layer : ℕ → D)
    (n idx : ℕ) : List (List Bool) :=
  (heapSiblingsFrom layer (n + idx)).map toBits

/-- `heapExtractPath` has exact length `heapDepth n idx`. -/
theorem length_heapExtractPath {D : Type} (toBits : D → List Bool) (layer : ℕ → D)
    (n idx : ℕ) : (heapExtractPath toBits layer n idx).length = heapDepth n idx := by
  simp only [heapExtractPath, List.length_map, length_heapSiblingsFrom, heapDepth]

/-- Extract a valid `heapMerkleVerifyWith` opening for any active leaf `idx < n` of a
`HeapMerkleSoundData` witness, for arbitrary `n ≥ 1`. -/
theorem HeapMerkleSoundData.to_heapMerkleVerifyWith {D : Type}
    {hash2 : D → D → D} {dsize : D → ℕ} {n dlen numQ bitLen : ℕ} {root : D}
    {qIdx : ℕ → ℕ} {qLeaf layer : ℕ → D} {active : ℕ → Prop}
    (hs : HeapMerkleSoundData hash2 dsize n dlen root numQ qIdx qLeaf layer active)
    {toBits : D → List Bool} {bitHash2 : List Bool → List Bool → List Bool}
    {leafHash : List Bool → List Bool}
    (hlen : ∀ x, dsize x = dlen → (toBits x).length = bitLen)
    (hnode : ∀ l r, dsize l = dlen → dsize r = dlen →
      bitHash2 (toBits l) (toBits r) = toBits (hash2 l r))
    {idx : ℕ} {leafBits : List Bool} (hidx : idx < n) (hact : active (n + idx))
    (hleaf : leafHash leafBits = toBits (layer (n + idx))) :
    heapMerkleVerifyWith bitHash2 leafHash n (toBits root) idx leafBits
      (heapExtractPath toBits layer n idx) = true := by
  obtain ⟨hsibs, hrt⟩ := heapSiblingsFrom_walk (valid := fun x => dsize x = dlen)
    hnode hs.active_parent hs.node_hash (n + idx) (by omega) (by omega) hact
  rw [heapMerkleVerifyWith_eq_true_iff]
  refine ⟨hidx, length_heapExtractPath toBits layer n idx, fun s hmem => ?_, ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
    exact (hlen d (hsibs d hd)).trans (hlen root hs.root_size).symm
  · rw [hleaf, heapExtractPath, hrt, hs.root_eq]

/-- Extract a valid `heapMerkleVerify` opening for query `k < numQ` from `HeapMerkleSoundData`
under any unkeyed tree hash `hTree` simulating `hash2` on `encProd`-paired digests. -/
theorem HeapMerkleSoundData.to_heapMerkleVerify {D : Type}
    {hash2 : D → D → D} {dsize : D → ℕ} {n dlen numQ bitLen : ℕ} {root : D}
    {qIdx : ℕ → ℕ} {qLeaf layer : ℕ → D} {active : ℕ → Prop}
    (hs : HeapMerkleSoundData hash2 dsize n dlen root numQ qIdx qLeaf layer active)
    {toBits : D → List Bool} {hTree : List Bool → List Bool}
    (hlen : ∀ x, dsize x = dlen → (toBits x).length = bitLen)
    (hnode : ∀ l r, dsize l = dlen → dsize r = dlen →
      hTree (encProd encBits encBits (toBits l, toBits r)) = toBits (hash2 l r))
    {k : ℕ} (hk : k < numQ) {leafBits : List Bool} (hleaf : hTree leafBits = toBits (qLeaf k)) :
    qIdx k < n ∧ (heapExtractPath toBits layer n (qIdx k)).length = heapDepth n (qIdx k) ∧
      heapMerkleVerify (fun _ => hTree) [] n (toBits root) (qIdx k) leafBits
        (heapExtractPath toBits layer n (qIdx k)) = true := by
  obtain ⟨hidx, hact, hleq⟩ := hs.leaf_eq k hk
  refine ⟨hidx, length_heapExtractPath toBits layer n (qIdx k), ?_⟩
  rw [← heapMerkleVerifyWith_eq_heapMerkleVerify]
  exact hs.to_heapMerkleVerifyWith hlen hnode hidx hact (hleaf.trans (congrArg toBits hleq.symm))

end SoundDataBridge

/-! ### 4. Oracle programs and straight-line ROM trace extraction -/

section OracleProg

/-- Oracle-program computation of node `k` in an unpadded `2 * n` heap Merkle tree. -/
@[expose] def heapNodeProg (n : ℕ) (leaves : ℕ → List Bool) (k : ℕ) :
    OracleComp MerkleHashSpec (List Bool) :=
  if _h0 : k = 0 then return []
  else if _hk : k < n then do
    let l ← heapNodeProg n leaves (2 * k)
    let r ← heapNodeProg n leaves (2 * k + 1)
    OracleComp.query (encProd encBits encBits (l, r))
  else OracleComp.query (leaves (k - n))
termination_by 2 * n - k
decreasing_by all_goals omega

/-- Oracle-program computation of the unpadded `2 * n` heap Merkle root (node `1`). -/
@[expose] def heapMerkleRootProg (n : ℕ) (leaves : ℕ → List Bool) :
    OracleComp MerkleHashSpec (List Bool) := heapNodeProg n leaves 1

/-- Oracle-program computation of the bottom-up sibling path from node `k` to root `1`. -/
@[expose] def heapSiblingsProg (n : ℕ) (leaves : ℕ → List Bool) (k : ℕ) :
    OracleComp MerkleHashSpec (List (List Bool)) :=
  if _hk : 1 < k then do
    let sib ← heapNodeProg n leaves (heapSibling k)
    let rest ← heapSiblingsProg n leaves (k / 2)
    return sib :: rest
  else return []
termination_by k
decreasing_by omega

/-- Oracle-program computation of the honest authentication path for leaf `idx`. -/
@[expose] def heapMerkleProveProg (n : ℕ) (leaves : ℕ → List Bool) (idx : ℕ) :
    OracleComp MerkleHashSpec (List (List Bool)) := heapSiblingsProg n leaves (n + idx)

/-- Oracle-program verification of an unpadded `2 * n` heap opening, with an early range/length
guard guaranteeing an unconditional `heapDepth n idx + 1` (and `Nat.clog 2 n + 1`) query bound. -/
@[expose] def heapMerkleVerifyProg (n : ℕ) (root : List Bool) (idx : ℕ) (leaf : List Bool)
    (path : List (List Bool)) : OracleComp MerkleHashSpec Bool :=
  if idx < n ∧ path.length = heapDepth n idx then
    merkleVerifyProg (heapDepth n idx) root (heapPos n idx) leaf path
  else return false

/-- Pure simulation of `heapNodeProg` by `heapNodeWith`. -/
@[simp] theorem evalPure_heapNodeProg (h : List Bool → List Bool) (n : ℕ)
    (leaves : ℕ → List Bool) (k : ℕ) :
    OracleComp.evalPure h (heapNodeProg n leaves k) =
      heapNodeWith (heapHash2 (fun _ => h) []) h n leaves k := by
  rw [heapNodeProg, heapNodeWith]
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceDIte, OracleComp.evalPure_pure]
  · by_cases hk : k < n
    · simp only [h0, hk, ↓reduceDIte, OracleComp.evalPure_bind, OracleComp.evalPure_query,
        heapHash2, evalPure_heapNodeProg h n leaves (2 * k),
        evalPure_heapNodeProg h n leaves (2 * k + 1)]
    · simp only [h0, hk, ↓reduceDIte, OracleComp.evalPure_query]
termination_by 2 * n - k
decreasing_by all_goals omega

/-- Pure simulation of `heapMerkleRootProg` by `heapMerkleRoot`. -/
@[simp] theorem evalPure_heapMerkleRootProg (h : List Bool → List Bool) (n : ℕ)
    (leaves : ℕ → List Bool) :
    OracleComp.evalPure h (heapMerkleRootProg n leaves) =
      heapMerkleRoot (fun _ => h) [] n leaves := evalPure_heapNodeProg h n leaves 1

/-- Pure simulation of `heapSiblingsProg` by `heapSiblingsFrom`. -/
@[simp] theorem evalPure_heapSiblingsProg (h : List Bool → List Bool) (n : ℕ)
    (leaves : ℕ → List Bool) (k : ℕ) :
    OracleComp.evalPure h (heapSiblingsProg n leaves k) =
      heapSiblingsFrom (heapNodeWith (heapHash2 (fun _ => h) []) h n leaves) k := by
  rw [heapSiblingsProg, heapSiblingsFrom]
  by_cases hk : 1 < k
  · simp only [hk, ↓reduceDIte, OracleComp.evalPure_bind, evalPure_heapNodeProg,
      evalPure_heapSiblingsProg h n leaves (k / 2), OracleComp.evalPure_pure]
  · simp only [hk, ↓reduceDIte, OracleComp.evalPure_pure]
termination_by k
decreasing_by omega

/-- Pure simulation of `heapMerkleProveProg` by `heapMerkleProve`. -/
@[simp] theorem evalPure_heapMerkleProveProg (h : List Bool → List Bool) (n : ℕ)
    (leaves : ℕ → List Bool) (idx : ℕ) :
    OracleComp.evalPure h (heapMerkleProveProg n leaves idx) =
      heapMerkleProve (fun _ => h) [] n leaves idx := evalPure_heapSiblingsProg h n leaves (n + idx)

/-- Pure simulation of `heapMerkleVerifyProg` by `heapMerkleVerify`. -/
@[simp] theorem evalPure_heapMerkleVerifyProg (h : List Bool → List Bool) (n : ℕ)
    (root : List Bool) (idx : ℕ) (leaf : List Bool) (path : List (List Bool)) :
    OracleComp.evalPure h (heapMerkleVerifyProg n root idx leaf path) =
      heapMerkleVerify (fun _ => h) [] n root idx leaf path := by
  unfold heapMerkleVerifyProg
  by_cases hg : idx < n ∧ path.length = heapDepth n idx
  · simp only [hg, and_self, ↓reduceIte, evalPure_merkleVerifyProg, heapMerkleVerify,
      decide_true, Bool.true_and]
  · simp only [hg, ↓reduceIte, OracleComp.evalPure_pure]
    exact (Bool.eq_false_iff.mpr fun hv =>
      let ⟨hi, hm⟩ := heapMerkleVerify_eq_true_iff.mp hv
      hg ⟨hi, (merkleVerify_eq_true_iff.mp hm).1⟩).symm

/-- Unconditional bound: `heapMerkleVerifyProg` makes at most `heapDepth n idx + 1` queries. -/
theorem isQueryBounded_heapMerkleVerifyProg (n : ℕ) (root : List Bool) (idx : ℕ)
    (leaf : List Bool) (path : List (List Bool)) :
    OracleComp.IsQueryBounded (heapMerkleVerifyProg n root idx leaf path)
      (heapDepth n idx + 1) := by
  unfold heapMerkleVerifyProg
  by_cases hg : idx < n ∧ path.length = heapDepth n idx
  · simp only [hg, and_self, ↓reduceIte]
    exact (isQueryBounded_merkleVerifyProg _ root _ leaf path).mono (by omega)
  · simp only [hg, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure false _

/-- Uniform unconditional bound: at most `Nat.clog 2 n + 1` queries for any `idx` and `path`. -/
theorem isQueryBounded_heapMerkleVerifyProg_clog (n : ℕ) (root : List Bool) (idx : ℕ)
    (leaf : List Bool) (path : List (List Bool)) :
    OracleComp.IsQueryBounded (heapMerkleVerifyProg n root idx leaf path) (Nat.clog 2 n + 1) := by
  unfold heapMerkleVerifyProg
  by_cases hg : idx < n ∧ path.length = heapDepth n idx
  · simp only [hg, and_self, ↓reduceIte]
    have hd := heapDepth_le_clog hg.1
    exact (isQueryBounded_merkleVerifyProg _ root _ leaf path).mono (by omega)
  · simp only [hg, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure false _

/-- Any accepting memoized run of `heapMerkleVerifyProg` records every hash step in `tr'`. -/
theorem pathQueriedInTrace_of_mem_support_heapMerkleVerifyProg
    (dist : List Bool → PMF (List Bool)) (n : ℕ) (root : List Bool) (idx : ℕ)
    (leaf : List Bool) (path : List (List Bool)) {tr tr' : List (List Bool × List Bool)}
    (hmem : (true, tr') ∈ ((OracleComp.interpret (memoize dist)
      (heapMerkleVerifyProg n root idx leaf path)).run tr).support)
    {h : List Bool → List Bool} (hh : ∀ k v, tr'.lookup k = some v → h k = v) :
    PathQueriedInTrace (fun _ => h) [] tr' (heapPos n idx) leaf path := by
  unfold heapMerkleVerifyProg at hmem
  by_cases hg : idx < n ∧ path.length = heapDepth n idx
  · simp only [hg, and_self, ↓reduceIte] at hmem
    exact pathQueriedInTrace_of_mem_support_merkleVerifyProg dist _ root _ leaf path hmem hh
  · simp only [hg, ↓reduceIte] at hmem
    supp_cases hmem [OracleComp.run_interpret_pure]

/-- Variable-depth `mapM` trace coverage: when every `heapMerkleVerifyProg` check returns `true`
under `memoize dist`, every item's hash path is recorded in the final trace `tr'`. -/
theorem pathQueriedInTrace_of_mem_support_mapM_heapMerkleVerifyProg {β : Type*}
    {dist : List Bool → PMF (List Bool)} {check : β → OracleComp MerkleHashSpec Bool}
    {items : List β} {tr tr' : List (List Bool × List Bool)} {checks : List Bool}
    (hmem : (checks, tr') ∈
      ((OracleComp.interpret (memoize dist) (items.mapM check)).run tr).support)
    (hall : checks.all id = true) (size : β → ℕ) (root : β → List Bool) (idx : β → ℕ)
    (leaf : β → List Bool) (path : β → List (List Bool))
    (hcheck : ∀ b, check b = heapMerkleVerifyProg (size b) (root b) (idx b) (leaf b) (path b))
    {h : List Bool → List Bool} (hh : ∀ k v, tr'.lookup k = some v → h k = v) :
    ∀ b ∈ items, PathQueriedInTrace (fun _ => h) [] tr' (heapPos (size b) (idx b))
      (leaf b) (path b) := by
  induction items generalizing tr checks with
  | nil =>
    intro _ hb
    cases hb
  | cons b rest ih =>
    supp_cases hmem [List.mapM_cons, OracleComp.run_interpret_bind, OracleComp.run_interpret_pure]
      with ⟨⟨c, tr₁⟩, hc, ⟨cs, tr₂⟩, hcs, rfl, rfl⟩
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
    rcases hall with ⟨rfl, hcs_all⟩
    rw [hcheck b] at hc
    obtain ⟨hlk₂, hsub₂, -, -⟩ := RandomOracle.mem_support_run_memoize_lookup dist _ hcs
    have hhd := pathQueriedInTrace_of_mem_support_heapMerkleVerifyProg dist (size b) (root b)
      (idx b) (leaf b) (path b) hc fun k v hk => hh k v (hlk₂ k v hk)
    intro b' hb'
    exact (List.mem_cons.mp hb').elim (fun heq q hq => hsub₂ _ (hhd q (heq ▸ hq)))
      (ih hcs hcs_all b')

/-- Straight-line leaf extraction from an unpadded `2 * n` heap root `rt` via trace `tr`. -/
@[expose] def heapExtractLeafFromTrace (tr : List (List Bool × List Bool)) (n : ℕ)
    (rt : List Bool) (idx : ℕ) : Option (List Bool) :=
  extractLeafFromTrace tr (heapDepth n idx) rt (heapPos n idx)

/-- **Trace-extraction consistency** for `heapMerkleVerify` on a collision-free trace. -/
theorem heapExtractLeafFromTrace_eq_some_of_heapMerkleVerify
    {H : List Bool → List Bool → List Bool} {key : List Bool} {tr : List (List Bool × List Bool)}
    {n idx : ℕ} {rt leaf : List Bool} {path : List (List Bool)} (hfree : TraceCollisionFree tr)
    (hpath : PathQueriedInTrace H key tr (heapPos n idx) leaf path)
    (hver : heapMerkleVerify H key n rt idx leaf path = true) :
    heapExtractLeafFromTrace tr n rt idx = some leaf :=
  extractLeafFromTrace_eq_some_of_merkleVerify hfree hpath (heapMerkleVerify_eq_true_iff.mp hver).2

/-- Prepending `(q, ans)` avoiding `rt` and all existing child digests preserves leaf extraction. -/
theorem heapExtractLeafFromTrace_cons_of_ne (tr : List (List Bool × List Bool)) (q : List Bool)
    {ans rt : List Bool} (n idx : ℕ) (hrt : ans ≠ rt)
    (hchildren : ∀ p ∈ tr, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) :
    heapExtractLeafFromTrace ((q, ans) :: tr) n rt idx = heapExtractLeafFromTrace tr n rt idx :=
  extractLeafFromTrace_cons_of_ne tr q (heapDepth n idx) (heapPos n idx) hrt hchildren

/-- Deterministic collision extractor when an accepted opening disagrees with trace extraction. -/
@[expose] def heapExtractTraceCollision (H : List Bool → List Bool → List Bool) (key : List Bool)
    (tr : List (List Bool × List Bool)) (n idx : ℕ) (leaf : List Bool)
    (path : List (List Bool)) : List Bool × List Bool :=
  extractTraceCollision H key tr (heapPos n idx) leaf path

/-- **Dual trace collision extraction** for `heapMerkleVerify`. -/
theorem heap_extractTraceCollision_spec {H : List Bool → List Bool → List Bool} {key : List Bool}
    {tr : List (List Bool × List Bool)} {n idx : ℕ} {rt leaf : List Bool} {path : List (List Bool)}
    (hcons : TraceConsistentWith (H key) tr)
    (hpath : PathQueriedInTrace H key tr (heapPos n idx) leaf path)
    (hver : heapMerkleVerify H key n rt idx leaf path = true)
    (hne : heapExtractLeafFromTrace tr n rt idx ≠ some leaf) :
    let col := heapExtractTraceCollision H key tr n idx leaf path
    (col.1, H key col.1) ∈ tr ∧ (col.2, H key col.1) ∈ tr ∧
      col.1 ≠ col.2 ∧ H key col.1 = H key col.2 :=
  extractTraceCollision_spec hcons hpath (heapMerkleVerify_eq_true_iff.mp hver).2 hne

/-- Collision-game form of `heap_extractTraceCollision_spec`. -/
theorem heap_isCollision_extractTraceCollision {H : List Bool → List Bool → List Bool}
    {key : List Bool} {tr : List (List Bool × List Bool)} {n idx : ℕ} {rt leaf : List Bool}
    {path : List (List Bool)} (hcons : TraceConsistentWith (H key) tr)
    (hpath : PathQueriedInTrace H key tr (heapPos n idx) leaf path)
    (hver : heapMerkleVerify H key n rt idx leaf path = true)
    (hne : heapExtractLeafFromTrace tr n rt idx ≠ some leaf) (secParam : ℕ) :
    let col := heapExtractTraceCollision H key tr n idx leaf path
    isCollision H (fun _ _ => true) secParam key col.1 col.2 = true :=
  isCollision_extractTraceCollision hcons hpath (heapMerkleVerify_eq_true_iff.mp hver).2
    hne secParam

/-- Existential form of `heap_extractTraceCollision_spec`. -/
theorem heap_exists_collision_of_extractLeafFromTrace_ne
    {H : List Bool → List Bool → List Bool} {key : List Bool} {tr : List (List Bool × List Bool)}
    {n idx : ℕ} {rt leaf : List Bool} {path : List (List Bool)}
    (hcons : TraceConsistentWith (H key) tr)
    (hpath : PathQueriedInTrace H key tr (heapPos n idx) leaf path)
    (hver : heapMerkleVerify H key n rt idx leaf path = true)
    (hne : heapExtractLeafFromTrace tr n rt idx ≠ some leaf) :
    ∃ q₁ ∈ tr.map Prod.fst, ∃ q₂ ∈ tr.map Prod.fst, q₁ ≠ q₂ ∧ H key q₁ = H key q₂ :=
  exists_collision_of_extractLeafFromTrace_ne hcons hpath
    (heapMerkleVerify_eq_true_iff.mp hver).2 hne

end OracleProg

-- Concrete non-power-of-two (`n = 5`) witness exercising both depths (`2` and `3`),
-- `heapTreeLen 5 = 4`, and `heapMerkleVerify_heapMerkleProve` on an odd leaf count.
private example :
    heapDepth 5 0 = 2 ∧ heapDepth 5 2 = 2 ∧ heapDepth 5 3 = 3 ∧ heapDepth 5 4 = 3 ∧
      heapTreeLen 5 = 4 ∧
      ∀ idx < 5, heapMerkleVerify (fun _ b => [b.length % 2 == 1]) [] 5
        (heapMerkleRoot (fun _ b => [b.length % 2 == 1]) [] 5 fun i => [i % 2 == 0])
        idx [idx % 2 == 0]
        (heapMerkleProve (fun _ b => [b.length % 2 == 1]) [] 5 (fun i => [i % 2 == 0]) idx) =
        true :=
  ⟨by decide, by decide, by decide, by decide,
    by
      rw [heapTreeLen_eq_clog_add_one (by decide)]
      decide,
    fun _ hidx => heapMerkleVerify_heapMerkleProve (fun _ => rfl) 5 _ hidx⟩

end Cslib.Crypto.Protocols.BCS.HeapMerkle
