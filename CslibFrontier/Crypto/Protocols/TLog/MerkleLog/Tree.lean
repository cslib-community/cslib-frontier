/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

/-!
# Unpadded RFC 6962 Merkle Tree Hashing and Tiled Subtrees

This module formalizes unpadded RFC 6962 Merkle Tree Hashing (`MTH`) with domain separation,
deterministic tree-root collision extraction ([RFC6962], Section 2.1), and exact equivalence with
height-`tileHeight` tiled subtree hashing including partial rightmost tiles ([C2SPTLogTiles]).
Inclusion proofs, append-only consistency proofs, and their soundness reductions live in
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog`, which re-exports this module.

**Contrast with `CslibFrontier.Crypto.Computational.MerkleTree`.** That module formalizes the
fixed-depth, empty-word-padded binary Merkle tree of [BonehShoup2023], Section 8.9 (padded to
`2 ^ Nat.clog 2 leaves.length` leaves, without leaf/interior domain separation, without
append-only consistency proofs, and without subtree tiling). Transparency logs in [RFC6962] and
[C2SPTLogTiles] instead split unpadded trees of arbitrary size `n ≥ 2` at the largest power of two
strictly smaller than `n`, separate empty (`[]`), leaf (`0x00 || x`), and interior
(`0x01 || l || r`) hash domains, and support static subtree tiling.

## Main definitions

* `Cslib.Crypto.Protocols.TLog.largestPowerOfTwoLt`: largest power of two strictly less than `n`.
* `Cslib.Crypto.Protocols.TLog.isPowerOfTwo`: decidable power-of-two test.
* `Cslib.Crypto.Protocols.TLog.leafHashInput`, `Cslib.Crypto.Protocols.TLog.nodeHashInput`,
  `Cslib.Crypto.Protocols.TLog.leafHash`, `Cslib.Crypto.Protocols.TLog.nodeHash`: RFC 6962
  Section 2.1 domain-separated leaf (`0x00`) and interior node (`0x01`) hashing.
* `Cslib.Crypto.Protocols.TLog.mthFromHashes`, `Cslib.Crypto.Protocols.TLog.mth`: unpadded
  RFC 6962 Section 2.1 Merkle Tree Hash over pre-hashed subtree digests and over raw byte leaves.
* `Cslib.Crypto.Protocols.TLog.extractMthCollision`: explicit deterministic hash-collision
  extractor for distinct leaf lists sharing the same `mth`.
* `Cslib.Crypto.Protocols.TLog.tileEntry`, `Cslib.Crypto.Protocols.TLog.tileHashes`,
  `Cslib.Crypto.Protocols.TLog.tiledMth`: height-`tileHeight` subtree tile entries, per-tile hash
  slices (full and partial rightmost tiles), and level-`level` tiled root reconstruction
  ([C2SPTLogTiles]).

## Main results

* `Cslib.Crypto.Protocols.TLog.leafHashInput_ne_nodeHashInput`,
  `Cslib.Crypto.Protocols.TLog.nodeHashInput_injective`,
  `Cslib.Crypto.Protocols.TLog.injective_append_toBytes_of_fixed_length`: domain separation
  between empty, leaf, and interior hash inputs and injectivity under fixed-length digests.
* `Cslib.Crypto.Protocols.TLog.extractMthCollision_spec`: any two distinct leaf lists (of equal or
  different lengths) with equal `mth` explicitly yield an `H`-collision.
* `Cslib.Crypto.Protocols.TLog.length_tileHashes_of_full`: a full height-`tileHeight` tile
  contains `2 ^ tileHeight` hashes (`256` for `tileHeight = 8` in [C2SPTLogTiles]).
* `Cslib.Crypto.Protocols.TLog.mthFromHashes_tileHashes`,
  `Cslib.Crypto.Protocols.TLog.tiledMth_eq_mth`: exact equivalence between height-`tileHeight`
  tiled subtree hashing (including partial rightmost tiles) and unpadded binary `mth`.

## References

* [B. Laurie, A. Langley, E. Kasper, *Certificate Transparency*, RFC 6962][RFC6962],
  Section 2.1.
* [Community Cryptography Specification Project, *Tiled Transparency Logs*][C2SPTLogTiles],
  "Merkle Tree" and "Partial Tiles".
-/

public section

namespace Cslib.Crypto.Protocols.TLog

/-! ### Largest power of two strictly smaller than `n` -/

/-- The largest power of two strictly smaller than `n` (`2 ^ ⌊log₂ (n - 1)⌋` for `n ≥ 2`, and `0`
for `n ≤ 1`), giving the left-subtree split size in [RFC6962], Section 2.1. -/
@[expose] def largestPowerOfTwoLt (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else 2 ^ (n - 1).log2

/-- No positive power of two is strictly smaller than `0`. -/
@[simp, scoped grind =]
theorem largestPowerOfTwoLt_zero : largestPowerOfTwoLt 0 = 0 := rfl

/-- No positive power of two is strictly smaller than `1`. -/
@[simp, scoped grind =]
theorem largestPowerOfTwoLt_one : largestPowerOfTwoLt 1 = 0 := rfl

/-- For `n ≥ 2`, `largestPowerOfTwoLt n` equals `2 ^ Nat.log 2 (n - 1)`. -/
theorem largestPowerOfTwoLt_eq_two_pow_log {n : ℕ} (hn : 2 ≤ n) :
    largestPowerOfTwoLt n = 2 ^ Nat.log 2 (n - 1) := by
  have hnot : ¬ n ≤ 1 := by omega
  simp only [largestPowerOfTwoLt, hnot, ↓reduceIte, Nat.log2_eq_log_two]

/-- For `n ≥ 2`, `largestPowerOfTwoLt n` is positive. -/
theorem largestPowerOfTwoLt_pos {n : ℕ} (hn : 2 ≤ n) : 0 < largestPowerOfTwoLt n := by
  rw [largestPowerOfTwoLt_eq_two_pow_log hn]
  exact Nat.two_pow_pos _

scoped grind_pattern largestPowerOfTwoLt_pos => largestPowerOfTwoLt n

/-- For `n ≥ 1`, `largestPowerOfTwoLt n` is strictly less than `n`. -/
theorem largestPowerOfTwoLt_lt {n : ℕ} (hn : 1 ≤ n) : largestPowerOfTwoLt n < n := by
  by_cases h1 : n ≤ 1
  · simp only [largestPowerOfTwoLt, h1, ↓reduceIte]
    omega
  · rw [largestPowerOfTwoLt_eq_two_pow_log (by omega)]
    have hle : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    omega

scoped grind_pattern largestPowerOfTwoLt_lt => largestPowerOfTwoLt n

/-- For `n ≥ 2`, `n` is at most twice `largestPowerOfTwoLt n`. -/
theorem le_two_mul_largestPowerOfTwoLt {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 * largestPowerOfTwoLt n := by
  rw [largestPowerOfTwoLt_eq_two_pow_log hn]
  have hlt : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (n - 1)
  rw [Nat.pow_succ'] at hlt
  omega

scoped grind_pattern le_two_mul_largestPowerOfTwoLt => largestPowerOfTwoLt n

/-- Uniqueness characterization: if `2 ^ j < n ≤ 2 * 2 ^ j`, then `largestPowerOfTwoLt n = 2 ^ j`.
-/
theorem largestPowerOfTwoLt_eq_of_pow {n j : ℕ} (hlt : 2 ^ j < n) (hle : n ≤ 2 * 2 ^ j) :
    largestPowerOfTwoLt n = 2 ^ j := by
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [largestPowerOfTwoLt_eq_two_pow_log (by omega)]
  have hlog : Nat.log 2 (n - 1) = j := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ
        (Nat.log_lt_of_lt_pow (by omega) (by rw [Nat.pow_succ']; omega))
    · exact Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  rw [hlog]

/-- For a power of two `2 ^ (j + 1)`, the largest strictly smaller power of two is `2 ^ j`. -/
@[simp, scoped grind =]
theorem largestPowerOfTwoLt_two_pow_succ (j : ℕ) :
    largestPowerOfTwoLt (2 ^ (j + 1)) = 2 ^ j :=
  largestPowerOfTwoLt_eq_of_pow
    (by
      rw [Nat.pow_succ']
      have := Nat.two_pow_pos j
      omega)
    (by rw [Nat.pow_succ'])

/-- Test whether `n` is a power of two (`∃ j, n = 2 ^ j`). -/
@[expose] def isPowerOfTwo (n : ℕ) : Bool :=
  n != 0 && (n == 2 ^ n.log2)

/-- `isPowerOfTwo n = true` holds iff `n = 2 ^ j` for some `j`. -/
theorem isPowerOfTwo_eq_true_iff {n : ℕ} : isPowerOfTwo n = true ↔ ∃ j, n = 2 ^ j := by
  simp only [isPowerOfTwo, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨n.log2, h⟩
  · rintro ⟨j, rfl⟩
    refine ⟨(Nat.two_pow_pos j).ne', ?_⟩
    rw [Nat.log2_eq_log_two, Nat.log_pow Nat.one_lt_two]


/-! ### Domain-separated hashing and unpadded RFC 6962 `MTH` -/

/-- RFC 6962 Section 2.1 leaf hash preimage: `0x00 || x`. -/
@[expose] def leafHashInput (x : List UInt8) : List UInt8 :=
  0x00 :: x

/-- RFC 6962 Section 2.1 interior node hash preimage: `0x01 || toBytes l || toBytes r`. -/
@[expose] def nodeHashInput {D : Type*} (toBytes : D → List UInt8) (l r : D) : List UInt8 :=
  0x01 :: (toBytes l ++ toBytes r)

/-- RFC 6962 Section 2.1 leaf hash: `H(0x00 || x)`. -/
@[expose] def leafHash {D : Type*} (H : List UInt8 → D) (x : List UInt8) : D :=
  H (leafHashInput x)

/-- RFC 6962 Section 2.1 interior node hash: `H(0x01 || toBytes l || toBytes r)`. -/
@[expose] def nodeHash {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (l r : D) : D :=
  H (nodeHashInput toBytes l r)

/-- Leaf hash preimages are non-empty, separating them from the empty-tree preimage `[]`. -/
theorem leafHashInput_ne_nil (x : List UInt8) : leafHashInput x ≠ [] :=
  List.cons_ne_nil 0x00 x

/-- Interior node hash preimages are non-empty, separating them from `[]`. -/
theorem nodeHashInput_ne_nil {D : Type*} (toBytes : D → List UInt8) (l r : D) :
    nodeHashInput toBytes l r ≠ [] :=
  List.cons_ne_nil 0x01 _

/-- Leaf hash preimages (`0x00 :: _`) are disjoint from interior node preimages (`0x01 :: _`). -/
theorem leafHashInput_ne_nodeHashInput {D : Type*} (toBytes : D → List UInt8)
    (x : List UInt8) (l r : D) : leafHashInput x ≠ nodeHashInput toBytes l r := by
  intro h
  have hbyte : (0x00 : UInt8) = 0x01 := List.head_eq_of_cons_eq h
  exact absurd hbyte (by decide)

/-- Leaf preimage framing `x ↦ 0x00 :: x` is injective. -/
theorem leafHashInput_injective : Function.Injective leafHashInput :=
  fun _ _ h => List.tail_eq_of_cons_eq h

/-- Interior node preimage framing `(l, r) ↦ 0x01 || toBytes l || toBytes r` is injective
whenever digest concatenation `(l, r) ↦ toBytes l ++ toBytes r` is injective. -/
theorem nodeHashInput_injective {D : Type*} {toBytes : D → List UInt8}
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2)) :
    Function.Injective (fun p : D × D => nodeHashInput toBytes p.1 p.2) :=
  fun _ _ h => hpair (List.tail_eq_of_cons_eq h)

/-- Any fixed-length injective digest serializer makes pair concatenation
`(l, r) ↦ toBytes l ++ toBytes r` injective (covering e.g. 32-byte SHA-256 digests). -/
theorem injective_append_toBytes_of_fixed_length {D : Type*} {toBytes : D → List UInt8} {d : ℕ}
    (hlen : ∀ x, (toBytes x).length = d) (hinj : Function.Injective toBytes) :
    Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2) := by
  rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h
  have ⟨hl, hr⟩ := List.append_inj h ((hlen l₁).trans (hlen l₂).symm)
  exact Prod.ext (hinj hl) (hinj hr)

/-- Unpadded RFC 6962 Section 2.1 Merkle tree hash over pre-hashed subtree digests: `[] ↦ H []`,
`[d] ↦ d`, and lists of length `n ≥ 2` split at `largestPowerOfTwoLt n` and combine via `nodeHash`.
-/
@[expose] def mthFromHashes {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : D :=
  Nat.rec (motive := fun _ => List D → D)
    (fun
      | [] => H []
      | d :: _ => d)
    (fun _ ih => fun
      | [] => H []
      | [d] => d
      | d₁ :: d₂ :: rest =>
        let l := d₁ :: d₂ :: rest
        let k := largestPowerOfTwoLt l.length
        nodeHash H toBytes (ih (l.take k)) (ih (l.drop k)))
    hs.length hs

private def mthFromHashesFuel {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → List D → D
  | 0, [] => H []
  | 0, d :: _ => d
  | _ + 1, [] => H []
  | _ + 1, [d] => d
  | fuel + 1, d₁ :: d₂ :: rest =>
    let l := d₁ :: d₂ :: rest
    let k := largestPowerOfTwoLt l.length
    nodeHash H toBytes
      (mthFromHashesFuel H toBytes fuel (l.take k))
      (mthFromHashesFuel H toBytes fuel (l.drop k))

private theorem mthFromHashes_eq_fuel {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (hs : List D) : mthFromHashes H toBytes hs = mthFromHashesFuel H toBytes hs.length hs := by
  suffices h : ∀ fuel l,
      Nat.rec (motive := fun _ => List D → D)
        (fun | [] => H [] | d :: _ => d)
        (fun _ ih => fun
          | [] => H []
          | [d] => d
          | d₁ :: d₂ :: rest =>
            let l := d₁ :: d₂ :: rest
            let k := largestPowerOfTwoLt l.length
            nodeHash H toBytes (ih (l.take k)) (ih (l.drop k)))
        fuel l = mthFromHashesFuel H toBytes fuel l from h hs.length hs
  intro fuel
  induction fuel with
  | zero =>
    intro l
    cases l <;> rfl
  | succ f ih =>
    intro l
    match l with
    | [] => rfl
    | [_] => rfl
    | d₁ :: d₂ :: rest =>
      change nodeHash H toBytes _ _ = nodeHash H toBytes _ _
      rw [ih, ih]

private theorem mthFromHashesFuel_eq_of_le {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (f₁ f₂ : ℕ) (hs : List D), hs.length ≤ f₁ → hs.length ≤ f₂ →
      mthFromHashesFuel H toBytes f₁ hs = mthFromHashesFuel H toBytes f₂ hs
  | f₁, f₂, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | f₁, f₂, [_], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _ :: _ :: _, h₁, _ => by simp at h₁
  | _, 0, _ :: _ :: _, _, h₂ => by simp at h₂
  | f₁ + 1, f₂ + 1, d₁ :: d₂ :: rest, h₁, h₂ => by
    have hlen : 2 ≤ (d₁ :: d₂ :: rest).length := by simp
    have hlt : largestPowerOfTwoLt (d₁ :: d₂ :: rest).length < (d₁ :: d₂ :: rest).length :=
      largestPowerOfTwoLt_lt (by omega)
    have hpos : 0 < largestPowerOfTwoLt (d₁ :: d₂ :: rest).length := largestPowerOfTwoLt_pos hlen
    have htl : ((d₁ :: d₂ :: rest).take (largestPowerOfTwoLt (d₁ :: d₂ :: rest).length)).length ≤
        f₁ := by
      rw [List.length_take]
      omega
    have htl2 : ((d₁ :: d₂ :: rest).take (largestPowerOfTwoLt (d₁ :: d₂ :: rest).length)).length ≤
        f₂ := by
      rw [List.length_take]
      omega
    have hdl : ((d₁ :: d₂ :: rest).drop (largestPowerOfTwoLt (d₁ :: d₂ :: rest).length)).length ≤
        f₁ := by
      rw [List.length_drop]
      omega
    have hdl2 : ((d₁ :: d₂ :: rest).drop (largestPowerOfTwoLt (d₁ :: d₂ :: rest).length)).length ≤
        f₂ := by
      rw [List.length_drop]
      omega
    simp only [mthFromHashesFuel]
    congr 1
    · exact mthFromHashesFuel_eq_of_le H toBytes f₁ f₂ _ htl htl2
    · exact mthFromHashesFuel_eq_of_le H toBytes f₁ f₂ _ hdl hdl2

/-- The Merkle tree hash of an empty digest list is `H []`. -/
@[simp, scoped grind =]
theorem mthFromHashes_nil {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    mthFromHashes H toBytes [] = H [] := rfl

/-- The Merkle tree hash of a singleton digest list `[d]` is `d`. -/
@[simp, scoped grind =]
theorem mthFromHashes_singleton {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (d : D) : mthFromHashes H toBytes [d] = d := rfl

/-- Unfolding equation for `mthFromHashes` on any digest list of length at least `2`. -/
theorem mthFromHashes_of_two_le {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {hs : List D} (h : 2 ≤ hs.length) :
    mthFromHashes H toBytes hs =
      nodeHash H toBytes
        (mthFromHashes H toBytes (hs.take (largestPowerOfTwoLt hs.length)))
        (mthFromHashes H toBytes (hs.drop (largestPowerOfTwoLt hs.length))) := by
  rw [mthFromHashes_eq_fuel, mthFromHashes_eq_fuel, mthFromHashes_eq_fuel]
  match hs with
  | [] => simp at h
  | [_] => simp at h
  | d₁ :: d₂ :: rest =>
    have hlen : 2 ≤ (d₁ :: d₂ :: rest).length := by simp
    have hlt : largestPowerOfTwoLt (d₁ :: d₂ :: rest).length < (d₁ :: d₂ :: rest).length :=
      largestPowerOfTwoLt_lt (by omega)
    have hpos : 0 < largestPowerOfTwoLt (d₁ :: d₂ :: rest).length := largestPowerOfTwoLt_pos hlen
    have htl : ((d₁ :: d₂ :: rest).take (largestPowerOfTwoLt (d₁ :: d₂ :: rest).length)).length ≤
        (d₂ :: rest).length := by
      rw [List.length_take]
      have : (d₁ :: d₂ :: rest).length = (d₂ :: rest).length + 1 := rfl
      omega
    have hdl : ((d₁ :: d₂ :: rest).drop (largestPowerOfTwoLt (d₁ :: d₂ :: rest).length)).length ≤
        (d₂ :: rest).length := by
      rw [List.length_drop]
      have : (d₁ :: d₂ :: rest).length = (d₂ :: rest).length + 1 := rfl
      omega
    change mthFromHashesFuel H toBytes ((d₂ :: rest).length + 1) (d₁ :: d₂ :: rest) = _
    rw [mthFromHashesFuel]
    dsimp only
    congr 1
    · exact mthFromHashesFuel_eq_of_le H toBytes _ _ _ htl le_rfl
    · exact mthFromHashesFuel_eq_of_le H toBytes _ _ _ hdl le_rfl

/-- Unpadded RFC 6962 Section 2.1 Merkle Tree Hash `MTH(leaves)` over raw byte-string leaves. -/
@[expose] def mth {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) : D :=
  mthFromHashes H toBytes (leaves.map (leafHash H))

/-- `MTH([]) = H([])` ([RFC6962], Section 2.1). -/
@[simp, scoped grind =]
theorem mth_nil {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    mth H toBytes [] = H [] := rfl

/-- `MTH([x]) = H(0x00 || x)` ([RFC6962], Section 2.1). -/
@[simp, scoped grind =]
theorem mth_singleton {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (x : List UInt8) : mth H toBytes [x] = leafHash H x := rfl

/-- `MTH(D[n]) = H(0x01 || MTH(D[0:k]) || MTH(D[k:n]))` for `n ≥ 2` and `k = largestPowerOfTwoLt n`
([RFC6962], Section 2.1). -/
theorem mth_of_two_le {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {leaves : List (List UInt8)} (h : 2 ≤ leaves.length) :
    mth H toBytes leaves =
      nodeHash H toBytes
        (mth H toBytes (leaves.take (largestPowerOfTwoLt leaves.length)))
        (mth H toBytes (leaves.drop (largestPowerOfTwoLt leaves.length))) := by
  simp only [mth]
  rw [mthFromHashes_of_two_le H toBytes (by simpa using h)]
  simp only [List.length_map, ← List.map_take, ← List.map_drop]


/-! ### Tree-root collision extraction -/

private def mthInput {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    List (List UInt8) → List UInt8
  | [] => []
  | [x] => leafHashInput x
  | x :: y :: rest =>
    let l := x :: y :: rest
    let k := largestPowerOfTwoLt l.length
    nodeHashInput toBytes (mth H toBytes (l.take k)) (mth H toBytes (l.drop k))

private theorem hash_mthInput {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) : H (mthInput H toBytes leaves) = mth H toBytes leaves := by
  match leaves with
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest =>
    rw [mthInput, mth_of_two_le H toBytes (by simp)]
    rfl

private def extractMthCollisionFuel {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) : ℕ → List (List UInt8) → List (List UInt8) →
    Option (List UInt8 × List UInt8)
  | 0, L₁, L₂ =>
    if mth H toBytes L₁ ≠ mth H toBytes L₂ then none
    else
      let u := mthInput H toBytes L₁
      let v := mthInput H toBytes L₂
      if u ≠ v then some (u, v) else none
  | fuel + 1, L₁, L₂ =>
    if mth H toBytes L₁ ≠ mth H toBytes L₂ then none
    else
      let u := mthInput H toBytes L₁
      let v := mthInput H toBytes L₂
      if u ≠ v then some (u, v)
      else
        match L₁, L₂ with
        | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
          let l₁ := x₁ :: y₁ :: rest₁
          let l₂ := x₂ :: y₂ :: rest₂
          let k₁ := largestPowerOfTwoLt l₁.length
          let k₂ := largestPowerOfTwoLt l₂.length
          if l₁.take k₁ ≠ l₂.take k₂ then
            extractMthCollisionFuel H toBytes fuel (l₁.take k₁) (l₂.take k₂)
          else
            extractMthCollisionFuel H toBytes fuel (l₁.drop k₁) (l₂.drop k₂)
        | _, _ => none

private theorem extractMthCollisionFuel_eq_of_le {D : Type*} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (f₁ f₂ : ℕ) (L₁ L₂ : List (List UInt8)), L₁.length ≤ f₁ → L₁.length ≤ f₂ →
      extractMthCollisionFuel H toBytes f₁ L₁ L₂ = extractMthCollisionFuel H toBytes f₂ L₁ L₂
  | 0, f₂, L₁, L₂, h₁, _ => by
    have hnil : L₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    cases f₂ <;> rfl
  | f₁ + 1, 0, L₁, L₂, _, h₂ => by
    have hnil : L₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rfl
  | f₁ + 1, f₂ + 1, L₁, L₂, h₁, h₂ => by
    unfold extractMthCollisionFuel
    by_cases hne : mth H toBytes L₁ ≠ mth H toBytes L₂
    · rw [ite_eq_left hne, ite_eq_left hne]
    · rw [ite_eq_right hne, ite_eq_right hne]
      by_cases huv : mthInput H toBytes L₁ ≠ mthInput H toBytes L₂
      · rw [ite_eq_left huv, ite_eq_left huv]
      · rw [ite_eq_right huv, ite_eq_right huv]
        match L₁, L₂ with
        | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
          dsimp only
          have hlen : 2 ≤ (x₁ :: y₁ :: rest₁).length := by simp
          have hlt := largestPowerOfTwoLt_lt (n := (x₁ :: y₁ :: rest₁).length) (by omega)
          have hpos := largestPowerOfTwoLt_pos hlen
          split_ifs
          · refine extractMthCollisionFuel_eq_of_le H toBytes f₁ f₂ _ _ ?_ ?_
            · rw [List.length_take]
              omega
            · rw [List.length_take]
              omega
          · refine extractMthCollisionFuel_eq_of_le H toBytes f₁ f₂ _ _ ?_ ?_
            · rw [List.length_drop]
              omega
            · rw [List.length_drop]
              omega
        | [], _ => rfl
        | [_], _ => rfl
        | _ :: _ :: _, [] => rfl
        | _ :: _ :: _, [_] => rfl

/-- Deterministically extract a hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from two distinct
leaf lists `L₁ ≠ L₂` that have the same RFC 6962 Merkle tree hash. -/
@[expose] def extractMthCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8)) : Option (List UInt8 × List UInt8) :=
  let inp : List (List UInt8) → List UInt8 := fun
    | [] => []
    | [x] => leafHashInput x
    | x :: y :: rest =>
      let l := x :: y :: rest
      let k := largestPowerOfTwoLt l.length
      nodeHashInput toBytes (mth H toBytes (l.take k)) (mth H toBytes (l.drop k))
  Nat.rec (motive := fun _ => List (List UInt8) → List (List UInt8) →
      Option (List UInt8 × List UInt8))
    (fun A B =>
      if mth H toBytes A ≠ mth H toBytes B then none
      else
        let u := inp A
        let v := inp B
        if u ≠ v then some (u, v) else none)
    (fun _ ih A B =>
      if mth H toBytes A ≠ mth H toBytes B then none
      else
        let u := inp A
        let v := inp B
        if u ≠ v then some (u, v)
        else
          match A, B with
          | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
            let l₁ := x₁ :: y₁ :: rest₁
            let l₂ := x₂ :: y₂ :: rest₂
            let k₁ := largestPowerOfTwoLt l₁.length
            let k₂ := largestPowerOfTwoLt l₂.length
            if l₁.take k₁ ≠ l₂.take k₂ then ih (l₁.take k₁) (l₂.take k₂)
            else ih (l₁.drop k₁) (l₂.drop k₂)
          | _, _ => none)
    L₁.length L₁ L₂

private theorem extractMthCollision_eq_fuel {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8)) :
    extractMthCollision H toBytes L₁ L₂ = extractMthCollisionFuel H toBytes L₁.length L₁ L₂ := by
  suffices h : ∀ fuel A B,
      Nat.rec (motive := fun _ => List (List UInt8) → List (List UInt8) →
          Option (List UInt8 × List UInt8))
        (fun A B =>
          if mth H toBytes A ≠ mth H toBytes B then none
          else if mthInput H toBytes A ≠ mthInput H toBytes B then
            some (mthInput H toBytes A, mthInput H toBytes B)
          else none)
        (fun _ ih A B =>
          if mth H toBytes A ≠ mth H toBytes B then none
          else if mthInput H toBytes A ≠ mthInput H toBytes B then
            some (mthInput H toBytes A, mthInput H toBytes B)
          else
            match A, B with
            | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
              let l₁ := x₁ :: y₁ :: rest₁
              let l₂ := x₂ :: y₂ :: rest₂
              let k₁ := largestPowerOfTwoLt l₁.length
              let k₂ := largestPowerOfTwoLt l₂.length
              if l₁.take k₁ ≠ l₂.take k₂ then ih (l₁.take k₁) (l₂.take k₂)
              else ih (l₁.drop k₁) (l₂.drop k₂)
            | _, _ => none)
        fuel A B = extractMthCollisionFuel H toBytes fuel A B from h L₁.length L₁ L₂
  intro fuel
  induction fuel with
  | zero =>
    intro _ _
    rfl
  | succ f ih =>
    intro A B
    change (if mth H toBytes A ≠ mth H toBytes B then none else _) =
      extractMthCollisionFuel H toBytes (f + 1) A B
    unfold extractMthCollisionFuel
    by_cases h1 : mth H toBytes A ≠ mth H toBytes B
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : mthInput H toBytes A ≠ mthInput H toBytes B
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        match A, B with
        | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
          dsimp only
          split_ifs <;> exact ih _ _
        | [], _ => rfl
        | [_], _ => rfl
        | _ :: _ :: _, [] => rfl
        | _ :: _ :: _, [_] => rfl

/-- **Tree-root collision extraction**: any two distinct leaf lists `L₁ ≠ L₂` (of equal or
different lengths) with `mth L₁ = mth L₂` yield an explicit `H`-collision via `extractMthCollision`.
-/
theorem extractMthCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8}
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2))
    {L₁ L₂ : List (List UInt8)} (hne : L₁ ≠ L₂)
    (heq : mth H toBytes L₁ = mth H toBytes L₂) :
    ∃ u v, extractMthCollision H toBytes L₁ L₂ = some (u, v) ∧ u ≠ v ∧ H u = H v := by
  induction hn : L₁.length using Nat.strong_induction_on generalizing L₁ L₂ with
  | ind n ih =>
    rw [extractMthCollision_eq_fuel]
    by_cases huv : mthInput H toBytes L₁ ≠ mthInput H toBytes L₂
    · refine ⟨mthInput H toBytes L₁, mthInput H toBytes L₂, ?_, huv, ?_⟩
      · cases hn' : L₁.length <;> simp [extractMthCollisionFuel, heq, huv]
      · simp only [hash_mthInput, heq]
    · have huv_eq : mthInput H toBytes L₁ = mthInput H toBytes L₂ := not_not.mp huv
      match L₁, L₂ with
      | [], [] => exact absurd rfl hne
      | [], [x] => exact absurd huv_eq.symm (leafHashInput_ne_nil x)
      | [], _ :: _ :: _ => exact absurd huv_eq.symm (nodeHashInput_ne_nil _ _ _)
      | [x], [] => exact absurd huv_eq (leafHashInput_ne_nil x)
      | [x], [y] => exact absurd (congrArg (· :: []) (leafHashInput_injective huv_eq)) hne
      | [x], _ :: _ :: _ => exact absurd huv_eq (leafHashInput_ne_nodeHashInput _ _ _ _)
      | _ :: _ :: _, [] => exact absurd huv_eq (nodeHashInput_ne_nil _ _ _)
      | _ :: _ :: _, [y] => exact absurd huv_eq.symm (leafHashInput_ne_nodeHashInput _ _ _ _)
      | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
        have hlen : 2 ≤ (x₁ :: y₁ :: rest₁).length := Nat.le_add_left 2 rest₁.length
        have hlt₁ :
            ((x₁ :: y₁ :: rest₁).take
              (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length)).length < n :=
          (List.length_take ..).trans_lt
            ((Nat.min_le_left _ _).trans_lt (hn ▸ largestPowerOfTwoLt_lt (by omega)))
        have hlt₂ :
            ((x₁ :: y₁ :: rest₁).drop
              (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length)).length < n := by
          have := largestPowerOfTwoLt_pos hlen
          rw [List.length_drop]
          omega
        simp only [mthInput] at huv_eq
        obtain ⟨hl_eq, hr_eq⟩ := Prod.mk.inj
          (nodeHashInput_injective hpair (a₁ := (_, _)) (a₂ := (_, _)) huv_eq)
        have hcons_len : (y₁ :: rest₁).length + 1 = n := hn
        rw [List.length_cons]
        unfold extractMthCollisionFuel
        rw [ite_eq_right (not_not.mpr heq), ite_eq_right huv]
        dsimp only
        by_cases htake :
            (x₁ :: y₁ :: rest₁).take (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length) ≠
              (x₂ :: y₂ :: rest₂).take (largestPowerOfTwoLt (x₂ :: y₂ :: rest₂).length)
        · rw [ite_eq_left htake,
            extractMthCollisionFuel_eq_of_le H toBytes _ _ _ _ (by omega) le_rfl,
            ← extractMthCollision_eq_fuel]
          exact ih _ hlt₁ htake hl_eq rfl
        · rw [ite_eq_right htake,
            extractMthCollisionFuel_eq_of_le H toBytes _ _ _ _ (by omega) le_rfl,
            ← extractMthCollision_eq_fuel]
          have hdrop :
              (x₁ :: y₁ :: rest₁).drop (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length) ≠
                (x₂ :: y₂ :: rest₂).drop (largestPowerOfTwoLt (x₂ :: y₂ :: rest₂).length) :=
            fun hd => hne (by
              rw [← List.take_append_drop (largestPowerOfTwoLt (x₁ :: y₁ :: rest₁).length)
                  (x₁ :: y₁ :: rest₁),
                ← List.take_append_drop (largestPowerOfTwoLt (x₂ :: y₂ :: rest₂).length)
                  (x₂ :: y₂ :: rest₂),
                not_not.mp htake, hd])
          exact ih _ hlt₂ hdrop hr_eq rfl

/-! ### Tiled subtree hashing equivalence (`c2sp.org/tlog-tiles`) -/

/-- The `index`-th subtree hash at tile level `level` for tile height `tileHeight`: `mth` of the
contiguous slice of `2 ^ (level * tileHeight)` leaves starting at
`index * 2 ^ (level * tileHeight)`, truncated at `leaves.length` for the rightmost partial slice
([C2SPTLogTiles], "Merkle Tree"). -/
@[expose] def tileEntry {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level index : ℕ) : D :=
  let span := 2 ^ (level * tileHeight)
  mth H toBytes ((leaves.drop (index * span)).take span)

/-- The level-`level` subtree hashes belonging to tile `(level, tileIndex)` of height `tileHeight`:
`2 ^ tileHeight` hashes for a full tile, fewer for the rightmost partial tile, and `[]` past the
end of `leaves` ([C2SPTLogTiles], "Merkle Tree" and "Partial Tiles"). -/
@[expose] def tileHashes {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level tileIndex : ℕ) : List D :=
  let span := 2 ^ (level * tileHeight)
  let tileSpan := 2 ^ ((level + 1) * tileHeight)
  let sliceLen := min tileSpan (leaves.length - tileIndex * tileSpan)
  let count := (sliceLen + span - 1) / span
  (List.range count).map fun i =>
    tileEntry H toBytes tileHeight leaves level (tileIndex * 2 ^ tileHeight + i)

/-- A full tile at `(level, tileIndex)` contains exactly `2 ^ tileHeight` hashes (`256` for
`tileHeight = 8` in [C2SPTLogTiles]). -/
@[simp, scoped grind =]
theorem length_tileHashes_of_full {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level tileIndex : ℕ)
    (hfull : (tileIndex + 1) * 2 ^ ((level + 1) * tileHeight) ≤ leaves.length) :
    (tileHashes H toBytes tileHeight leaves level tileIndex).length = 2 ^ tileHeight := by
  simp only [tileHashes, List.length_map, List.length_range]
  have hle : 2 ^ ((level + 1) * tileHeight) ≤
      leaves.length - tileIndex * 2 ^ ((level + 1) * tileHeight) := by
    rw [Nat.add_mul, Nat.one_mul] at hfull
    omega
  rw [Nat.min_eq_left hle]
  have hmul : 2 ^ ((level + 1) * tileHeight) = 2 ^ tileHeight * 2 ^ (level * tileHeight) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  have hpos : 0 < 2 ^ (level * tileHeight) := Nat.two_pow_pos _
  rw [hmul, show 2 ^ tileHeight * 2 ^ (level * tileHeight) + 2 ^ (level * tileHeight) - 1 =
    (2 ^ (level * tileHeight) - 1) + 2 ^ tileHeight * 2 ^ (level * tileHeight) by omega,
    Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- The top-level Merkle root reconstructed solely from the level-`level` tile entries of height
`tileHeight` (including the truncated rightmost partial slice when `2 ^ (level * tileHeight)` does
not divide `leaves.length`). -/
@[expose] def tiledMth {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level : ℕ) : D :=
  let span := 2 ^ (level * tileHeight)
  let count := (leaves.length + span - 1) / span
  mthFromHashes H toBytes ((List.range count).map (tileEntry H toBytes tileHeight leaves level))

private theorem largestPowerOfTwoLt_of_ceil_div_two_pow {n b : ℕ} (hgt : 2 ^ b < n) :
    largestPowerOfTwoLt n = largestPowerOfTwoLt ((n + 2 ^ b - 1) / 2 ^ b) * 2 ^ b := by
  have hB : 0 < 2 ^ b := Nat.two_pow_pos b
  let m := (n + 2 ^ b - 1) / 2 ^ b
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  let j := Nat.log 2 (m - 1)
  have hkm : largestPowerOfTwoLt m = 2 ^ j := largestPowerOfTwoLt_eq_two_pow_log hm2
  have hlt_m : 2 ^ j < m := by
    rw [← hkm]
    exact largestPowerOfTwoLt_lt (by omega)
  have hle_m : m ≤ 2 * 2 ^ j := by
    rw [← hkm]
    exact le_two_mul_largestPowerOfTwoLt hm2
  have hlt_n : 2 ^ (j + b) < n := by
    rw [Nat.pow_add]
    have h2 : (2 ^ j + 1) * 2 ^ b ≤ n + 2 ^ b - 1 := (Nat.le_div_iff_mul_le hB).mp hlt_m
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have hle_n : n ≤ 2 * 2 ^ (j + b) := by
    rw [Nat.pow_add]
    by_contra hbad
    have h1 : (2 * 2 ^ j + 1) * 2 ^ b ≤ n + 2 ^ b - 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    have h2 : 2 * 2 ^ j + 1 ≤ m := (Nat.le_div_iff_mul_le hB).mpr h1
    omega
  rw [hkm, ← Nat.pow_add]
  exact largestPowerOfTwoLt_eq_of_pow hlt_n hle_n

private theorem map_drop_range {α : Type*} (f : ℕ → α) (m K : ℕ) :
    ((List.range m).map f).drop K = (List.range (m - K)).map (fun i => f (K + i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_drop]

private theorem mthFromHashes_blocks_eq_mth {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (b : ℕ) :
    mthFromHashes H toBytes
      ((List.range ((leaves.length + 2 ^ b - 1) / 2 ^ b)).map fun i =>
        mth H toBytes ((leaves.drop (i * 2 ^ b)).take (2 ^ b))) =
      mth H toBytes leaves := by
  have hB : 0 < 2 ^ b := Nat.two_pow_pos b
  induction hm : (leaves.length + 2 ^ b - 1) / 2 ^ b using Nat.strong_induction_on
      generalizing leaves with
  | ind m ih =>
    match m with
    | 0 =>
      have hlen0 : leaves.length = 0 := by
        have := (Nat.div_eq_zero_iff.mp hm).resolve_left hB.ne'
        omega
      simp [List.eq_nil_of_length_eq_zero hlen0]
    | 1 =>
      have hle : leaves.length ≤ 2 ^ b := by
        have := (Nat.div_le_iff_le_mul_add_pred hB).mp hm.le
        omega
      simp [List.take_of_length_le hle]
    | m' + 2 =>
      let m := m' + 2
      have hgt : 2 ^ b < leaves.length := by
        have := (Nat.le_div_iff_mul_le hB).mp
          (show 2 ≤ (leaves.length + 2 ^ b - 1) / 2 ^ b by omega)
        omega
      let K := largestPowerOfTwoLt m
      have hK_pos : 0 < K := largestPowerOfTwoLt_pos (by omega)
      have hK_lt : K < m := largestPowerOfTwoLt_lt (by omega)
      have hK_mul : largestPowerOfTwoLt leaves.length = K * 2 ^ b := by
        simpa only [hm] using largestPowerOfTwoLt_of_ceil_div_two_pow hgt
      have hKB_lt : K * 2 ^ b < leaves.length := hK_mul ▸ largestPowerOfTwoLt_lt (by omega)
      rw [mthFromHashes_of_two_le H toBytes (by simp), List.length_map, List.length_range,
        mth_of_two_le H toBytes (by omega), hK_mul]
      congr 1
      · refine (congrArg (mthFromHashes H toBytes) ?_).trans
          (ih K hK_lt (leaves.take (K * 2 ^ b)) ?_)
        · rw [← List.map_take, List.take_range, Nat.min_eq_left hK_lt.le]
          refine List.map_congr_left fun i hi => ?_
          have hbound : (i + 1) * 2 ^ b ≤ K * 2 ^ b :=
            Nat.mul_le_mul_right (2 ^ b) (List.mem_range.mp hi)
          rw [Nat.add_mul, Nat.one_mul] at hbound
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
        · rw [List.length_take, Nat.min_eq_left hKB_lt.le,
            show K * 2 ^ b + 2 ^ b - 1 = (2 ^ b - 1) + K * 2 ^ b by omega,
            Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      · refine (congrArg (mthFromHashes H toBytes) ?_).trans
          (ih (m - K) (by omega) (leaves.drop (K * 2 ^ b)) ?_)
        · rw [map_drop_range]
          refine List.map_congr_left fun i _ => ?_
          simp only [List.drop_drop, Nat.add_mul]
          rfl
        · rw [List.length_drop,
            show leaves.length - K * 2 ^ b + 2 ^ b - 1 =
              leaves.length + 2 ^ b - 1 - K * 2 ^ b by omega]
          have hdiv := Nat.add_mul_div_right (leaves.length + 2 ^ b - 1 - K * 2 ^ b) K hB
          rw [Nat.sub_add_cancel (by omega)] at hdiv
          omega

/-- **Exact tile-hierarchy equivalence** ([C2SPTLogTiles], "Merkle Tree" and "Partial Tiles"):
hashing the entries of tile `(level, tileIndex)` via `mthFromHashes` yields `tileEntry` at
`(level + 1, tileIndex)`, uniformly for full tiles, partial rightmost tiles, and out-of-range
indices. -/
theorem mthFromHashes_tileHashes {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level tileIndex : ℕ) :
    mthFromHashes H toBytes (tileHashes H toBytes tileHeight leaves level tileIndex) =
      tileEntry H toBytes tileHeight leaves (level + 1) tileIndex := by
  let span := 2 ^ (level * tileHeight)
  let tileSpan := 2 ^ ((level + 1) * tileHeight)
  let slice := (leaves.drop (tileIndex * tileSpan)).take tileSpan
  have hmul : tileSpan = 2 ^ tileHeight * span := by
    change 2 ^ ((level + 1) * tileHeight) = 2 ^ tileHeight * 2 ^ (level * tileHeight)
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  have hslice_len : slice.length = min tileSpan (leaves.length - tileIndex * tileSpan) := by
    simp [slice]
  have hblocks := mthFromHashes_blocks_eq_mth H toBytes slice (level * tileHeight)
  rw [hslice_len] at hblocks
  rw [tileEntry, ← hblocks]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi_lt : i < (min tileSpan (leaves.length - tileIndex * tileSpan) + span - 1) / span :=
    List.mem_range.mp hi
  have hi_bound : i * span + span ≤ tileSpan := by
    have hspan_pos : 0 < span := Nat.two_pow_pos _
    have hle_min : (min tileSpan (leaves.length - tileIndex * tileSpan) + span - 1) / span ≤
        2 ^ tileHeight := by
      have h1 : min tileSpan (leaves.length - tileIndex * tileSpan) ≤ 2 ^ tileHeight * span := by
        rw [← hmul]
        exact Nat.min_le_left _ _
      rw [Nat.div_le_iff_le_mul_add_pred hspan_pos, Nat.mul_comm span (2 ^ tileHeight)]
      omega
    have h2 : (i + 1) * span ≤ 2 ^ tileHeight * span := Nat.mul_le_mul_right span (by omega)
    rw [Nat.add_mul, Nat.one_mul, ← hmul] at h2
    exact h2
  have hmin : min span (tileSpan - i * span) = span := Nat.min_eq_left (by omega)
  simp only [tileEntry, slice, List.drop_take, List.drop_drop, List.take_take]
  change mth H toBytes
      (List.take span (List.drop ((tileIndex * 2 ^ tileHeight + i) * span) leaves)) =
    mth H toBytes (List.take (min span (tileSpan - i * span))
      (List.drop (tileIndex * tileSpan + i * span) leaves))
  rw [hmin, Nat.add_mul, Nat.mul_assoc, ← hmul]

/-- **Exact tiling equivalence** ([C2SPTLogTiles]): for any tile height `tileHeight`, any log
`leaves`, and any tile level `level`, the root reconstructed from the level-`level` tiles
(including the truncated rightmost partial slice) is identically equal to `mth leaves`. -/
theorem tiledMth_eq_mth {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (leaves : List (List UInt8)) (level : ℕ) :
    tiledMth H toBytes tileHeight leaves level = mth H toBytes leaves :=
  mthFromHashes_blocks_eq_mth H toBytes leaves (level * tileHeight)


end Cslib.Crypto.Protocols.TLog
