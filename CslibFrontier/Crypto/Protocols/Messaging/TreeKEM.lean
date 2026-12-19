/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# TreeKEM and Continuous Group Key Agreement (`CGKA`)

TreeKEM ratchet trees, resolution, direct-path / copath indexing, invariant preservation across
`Update`, `Add`, and `Remove`, group-key agreement consistency, and post-compromise security (`PCS`)
healing after [RFC9420] and [AlwenCorettiDodisTse2020].

Scope: correctness and invariant preservation are proved on typed complete height-`h` binary trees
(`TreeKEMScheme`, `RatchetTree`, `2 ^ h` leaves), while computational PCS healing is proved on the
corresponding word-level `m`-copath `ProbComp` game under passive epoch-boundary compromise and
honest healing commits; adaptive malicious proposals, left-balanced dynamic tree growth, and HPKE
authenticated metadata are out of scope.

## References

* [R. Barnes et al., *The Messaging Layer Security (MLS) Protocol*][RFC9420], RFC 9420.
* [J. Alwen, S. Coretti, Y. Dodis, Y. Tselekounis, *Security Analysis and Improvements for the
  IETF MLS Standard for Group Messaging*][AlwenCorettiDodisTse2020], CRYPTO 2020.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Messaging.TreeKEM

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ratchet Tree Coordinates, Direct Path, Copath, and LCA -/

/-- Sibling offset at the same tree level: flips parity (`2k ↔ 2k + 1`). -/
@[scoped grind =]
def siblingOffset (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

private theorem siblingOffset_lt_pow {x k : ℕ} (hx : x < 2 ^ (k + 1)) :
    siblingOffset x < 2 ^ (k + 1) := by
  rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring] at hx ⊢
  simp only [siblingOffset]
  split_ifs <;> omega

/-- Index of a group member's leaf in a height-`h` binary ratchet tree (`2 ^ h` leaves). -/
@[ext]
structure LeafIndex (h : ℕ) where
  /-- Zero-based leaf index (`0 ≤ val < 2 ^ h`). -/
  val : ℕ
  /-- Upper bound ensuring the leaf lies inside the height-`h` tree. -/
  isLt : val < 2 ^ h
  deriving DecidableEq

scoped grind_pattern LeafIndex.isLt => self.val

/-- Position of a node in a complete binary ratchet tree of height `h`, given by its `level`
(`0` at leaves, `h` at root) and level-relative `offset < 2 ^ (h - level)`. -/
@[ext]
structure NodePos (h : ℕ) where
  /-- Height above the leaf layer (`0 ≤ level ≤ h`). -/
  level : ℕ
  /-- Zero-based horizontal index at `level` (`0 ≤ offset < 2 ^ (h - level)`). -/
  offset : ℕ
  /-- Level does not exceed the tree height `h`. -/
  level_le : level ≤ h
  /-- Offset is within the `2 ^ (h - level)` nodes at `level`. -/
  offset_lt : offset < 2 ^ (h - level)
  deriving DecidableEq

scoped grind_pattern NodePos.level_le => self.level
scoped grind_pattern NodePos.offset_lt => self.offset

/-- Leaf position at level `0` corresponding to `ℓ : LeafIndex h`. -/
def leafPos {h : ℕ} (ℓ : LeafIndex h) : NodePos h :=
  ⟨0, ℓ.val, Nat.zero_le h, by simpa using ℓ.isLt⟩

/-- Unique root position `(h, 0)` of a height-`h` ratchet tree. -/
def rootPos (h : ℕ) : NodePos h := ⟨h, 0, le_rfl, by simp⟩

/-- Level of `leafPos ℓ` is `0`. -/
@[simp, scoped grind =]
theorem leafPos_level {h : ℕ} (ℓ : LeafIndex h) : (leafPos ℓ).level = 0 := rfl

/-- Offset of `leafPos ℓ` is `ℓ.val`. -/
@[simp, scoped grind =]
theorem leafPos_offset {h : ℕ} (ℓ : LeafIndex h) : (leafPos ℓ).offset = ℓ.val := rfl

private theorem pow_sub_pred {h l : ℕ} (hpos : 0 < l) (hle : l ≤ h) :
    2 ^ (h - (l - 1)) = 2 * 2 ^ (h - l) := by
  rw [show h - (l - 1) = (h - l) + 1 by omega, Nat.pow_succ, mul_comm]

/-- Parent position of a non-root node `p` (`p.level < h`). -/
def parent {h : ℕ} (p : NodePos h) (hp : p.level < h) : NodePos h :=
  ⟨p.level + 1, p.offset / 2, hp, by
    have hlt := p.offset_lt
    rw [show h - p.level = (h - (p.level + 1)) + 1 by omega, Nat.pow_succ] at hlt
    exact Nat.div_lt_of_lt_mul (by omega)⟩

/-- Sibling position of a non-root node `p` (`p.level < h`). -/
def sibling {h : ℕ} (p : NodePos h) (hp : p.level < h) : NodePos h :=
  ⟨p.level, siblingOffset p.offset, p.level_le, by
    have hlt := p.offset_lt
    rw [show h - p.level = (h - p.level - 1) + 1 by omega] at hlt ⊢
    exact siblingOffset_lt_pow hlt⟩

/-- Left child of an interior node `p` (`0 < p.level`). -/
def leftChild {h : ℕ} (p : NodePos h) (hp : 0 < p.level) : NodePos h :=
  ⟨p.level - 1, 2 * p.offset, by have := p.level_le; omega,
    by rw [pow_sub_pred hp p.level_le]; have := p.offset_lt; omega⟩

/-- Right child of an interior node `p` (`0 < p.level`). -/
def rightChild {h : ℕ} (p : NodePos h) (hp : 0 < p.level) : NodePos h :=
  ⟨p.level - 1, 2 * p.offset + 1, by have := p.level_le; omega,
    by rw [pow_sub_pred hp p.level_le]; have := p.offset_lt; omega⟩

/-- Node at level `k ≤ h` on the direct path from leaf `ℓ` to the root. -/
def directNode {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k ≤ h) : NodePos h :=
  ⟨k, ℓ.val / 2 ^ k, hk, by
    have hlt := ℓ.isLt
    rw [show 2 ^ h = 2 ^ (h - k) * 2 ^ k by rw [← Nat.pow_add, show h - k + k = h by omega]] at hlt
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩

/-- Node at level `k < h` on the copath of leaf `ℓ` (sibling of `directNode ℓ k`). -/
def copathNode {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k < h) : NodePos h :=
  sibling (directNode ℓ k (Nat.le_of_lt hk)) hk

/-- Level of `directNode ℓ k hk` is `k`. -/
@[simp, scoped grind =]
theorem directNode_level {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    (directNode ℓ k hk).level = k := rfl

/-- Offset of `directNode ℓ k hk` is `ℓ.val / 2 ^ k`. -/
@[simp, scoped grind =]
theorem directNode_offset {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    (directNode ℓ k hk).offset = ℓ.val / 2 ^ k := rfl

/-- Offset of `copathNode ℓ k hk` is `siblingOffset (ℓ.val / 2 ^ k)`. -/
@[simp, scoped grind =]
theorem copathNode_offset {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k < h) :
    (copathNode ℓ k hk).offset = siblingOffset (ℓ.val / 2 ^ k) := rfl

/-- Level `0` of `directNode ℓ` is `leafPos ℓ`. -/
@[simp, scoped grind =]
theorem directNode_zero {h : ℕ} (ℓ : LeafIndex h) :
    directNode ℓ 0 (Nat.zero_le h) = leafPos ℓ := by ext <;> simp

/-- Level `h` of `directNode ℓ` is `rootPos h`. -/
@[simp, scoped grind =]
theorem directNode_top {h : ℕ} (ℓ : LeafIndex h) : directNode ℓ h le_rfl = rootPos h :=
  NodePos.ext rfl (by simp [rootPos, Nat.div_eq_of_lt ℓ.isLt])

/-- The parent of `directNode ℓ k` is `directNode ℓ (k + 1)`. -/
@[simp, scoped grind =]
theorem parent_directNode {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k < h) :
    parent (directNode ℓ k (Nat.le_of_lt hk)) hk = directNode ℓ (k + 1) hk :=
  NodePos.ext rfl (by simp [parent, Nat.div_div_eq_div_mul, Nat.pow_succ])

/-- Direct path of leaf `ℓ` from level `0` up to level `h` (length `h + 1`). -/
def directPath {h : ℕ} (ℓ : LeafIndex h) : List (NodePos h) :=
  List.ofFn fun i : Fin (h + 1) => directNode ℓ i.val (Nat.lt_succ_iff.mp i.isLt)

/-- Copath of leaf `ℓ` from level `0` up to level `h - 1` (length `h`). -/
def copath {h : ℕ} (ℓ : LeafIndex h) : List (NodePos h) :=
  List.ofFn fun i : Fin h => copathNode ℓ i.val i.isLt

/-- Length of `directPath ℓ` is `h + 1`. -/
@[simp, scoped grind =]
theorem length_directPath {h : ℕ} (ℓ : LeafIndex h) : (directPath ℓ).length = h + 1 := by
  simp [directPath]

/-- Length of `copath ℓ` is `h`. -/
@[simp, scoped grind =]
theorem length_copath {h : ℕ} (ℓ : LeafIndex h) : (copath ℓ).length = h := by simp [copath]

/-- `anc` is an ancestor of (or equal to) `desc` in the height-`h` binary tree. -/
def isAncestor {h : ℕ} (anc desc : NodePos h) : Prop :=
  desc.level ≤ anc.level ∧ desc.offset / 2 ^ (anc.level - desc.level) = anc.offset

instance {h : ℕ} (anc desc : NodePos h) : Decidable (isAncestor anc desc) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Ancestry is reflexive. -/
@[simp, scoped grind .]
theorem isAncestor_refl {h : ℕ} (p : NodePos h) : isAncestor p p := ⟨le_rfl, by simp⟩

/-- Ancestry is transitive. -/
theorem isAncestor_trans {h : ℕ} {a b c : NodePos h}
    (hab : isAncestor a b) (hbc : isAncestor b c) : isAncestor a c := by
  refine ⟨hbc.1.trans hab.1, ?_⟩
  have hle₁ := hab.1
  have hle₂ := hbc.1
  rw [show a.level - c.level = (b.level - c.level) + (a.level - b.level) by omega,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, hbc.2, hab.2]

private theorem isAncestor_children {h : ℕ} {p : NodePos h} (hp : 0 < p.level) :
    isAncestor p (leftChild p hp) ∧ isAncestor p (rightChild p hp) := by
  have hsub : p.level - (p.level - 1) = 1 := by omega
  exact ⟨⟨by simp [leftChild], by simp [leftChild, hsub]⟩,
    ⟨by simp [rightChild], by simp only [rightChild, hsub, Nat.pow_one]; omega⟩⟩

/-- Every node on `directPath ℓ` is an ancestor of `leafPos ℓ`. -/
theorem isAncestor_directNode_leafPos {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    isAncestor (directNode ℓ k hk) (leafPos ℓ) := ⟨Nat.zero_le k, by simp⟩

/-- Any ancestor `p` of `leafPos ℓ` equals `directNode ℓ p.level p.level_le`. -/
theorem eq_directNode_of_isAncestor_leafPos {h : ℕ} {p : NodePos h} {ℓ : LeafIndex h}
    (hanc : isAncestor p (leafPos ℓ)) : p = directNode ℓ p.level p.level_le :=
  NodePos.ext rfl (by simpa [isAncestor] using hanc.2.symm)

/-- Every strict descendant of an interior node `p` lies in `leftChild p` or `rightChild p`. -/
theorem isAncestor_child_of_lt {h : ℕ} {p desc : NodePos h} (hp : 0 < p.level)
    (hanc : isAncestor p desc) (hlt : desc.level < p.level) :
    isAncestor (leftChild p hp) desc ∨ isAncestor (rightChild p hp) desc := by
  have hdiv : (desc.offset / 2 ^ (p.level - 1 - desc.level)) / 2 = p.offset := by
    rw [Nat.div_div_eq_div_mul, show 2 ^ (p.level - 1 - desc.level) * 2 =
      2 ^ (p.level - desc.level) by rw [show p.level - desc.level =
        (p.level - 1 - desc.level) + 1 by omega, Nat.pow_succ], hanc.2]
  set q := desc.offset / 2 ^ (p.level - 1 - desc.level)
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  · refine Or.inl ⟨by simp [leftChild]; omega, ?_⟩
    exact show q = 2 * p.offset by omega
  · refine Or.inr ⟨by simp [rightChild]; omega, ?_⟩
    exact show q = 2 * p.offset + 1 by omega

/-- Auxiliary recursion finding the highest level `k < m` where `x / 2 ^ k ≠ y / 2 ^ k`. -/
def lcaLevelAux (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if x / 2 ^ k = y / 2 ^ k then lcaLevelAux x y k else k

private theorem lcaLevelAux_spec (x y : ℕ) :
    ∀ m, x ≠ y → x / 2 ^ m = y / 2 ^ m →
      let k := lcaLevelAux x y m
      k < m ∧ x / 2 ^ k ≠ y / 2 ^ k ∧ ∀ j, k < j → j ≤ m → x / 2 ^ j = y / 2 ^ j
  | 0, hne, h0 => absurd (by simpa using h0) hne
  | m + 1, hne, htop => by
    by_cases heq : x / 2 ^ m = y / 2 ^ m
    · simp only [lcaLevelAux, ite_eq_left heq]
      obtain ⟨hlt, hneq, hgt⟩ := lcaLevelAux_spec x y m hne heq
      exact ⟨Nat.lt_succ_of_lt hlt, hneq, fun j hj hjm => (Nat.eq_or_lt_of_le hjm).elim
        (fun h => h ▸ htop) (fun h => hgt j hj (Nat.lt_succ_iff.mp h))⟩
    · simp only [lcaLevelAux, ite_eq_right heq]
      exact ⟨Nat.lt_succ_self m, heq, fun j hj hjm => (show j = m + 1 by omega) ▸ htop⟩

/-- Highest level `< h` where distinct leaves `ℓ₁, ℓ₂` have distinct direct-path nodes. -/
def lcaLevel {h : ℕ} (ℓ₁ ℓ₂ : LeafIndex h) : ℕ := lcaLevelAux ℓ₁.val ℓ₂.val h

private theorem lcaLevel_spec {h : ℕ} {ℓ₁ ℓ₂ : LeafIndex h} (hne : ℓ₁ ≠ ℓ₂) :
    let k := lcaLevel ℓ₁ ℓ₂
    k < h ∧ ℓ₁.val / 2 ^ k ≠ ℓ₂.val / 2 ^ k ∧
    ∀ j, k < j → j ≤ h → ℓ₁.val / 2 ^ j = ℓ₂.val / 2 ^ j :=
  lcaLevelAux_spec ℓ₁.val ℓ₂.val h (fun hv => hne (LeafIndex.ext hv))
    (by rw [Nat.div_eq_of_lt ℓ₁.isLt, Nat.div_eq_of_lt ℓ₂.isLt])

/-- `lcaLevel ℓ₁ ℓ₂ < h` whenever `ℓ₁ ≠ ℓ₂`. -/
theorem lcaLevel_lt {h : ℕ} {ℓ₁ ℓ₂ : LeafIndex h} (hne : ℓ₁ ≠ ℓ₂) : lcaLevel ℓ₁ ℓ₂ < h :=
  (lcaLevel_spec hne).1

/-- At `k = lcaLevel ℓ₁ ℓ₂`, leaf `ℓ₂`'s direct-path node equals leaf `ℓ₁`'s copath node. -/
theorem directNode_eq_copathNode_lcaLevel {h : ℕ} {ℓ₁ ℓ₂ : LeafIndex h} (hne : ℓ₁ ≠ ℓ₂) :
    directNode ℓ₂ (lcaLevel ℓ₁ ℓ₂) (Nat.le_of_lt (lcaLevel_lt hne)) =
      copathNode ℓ₁ (lcaLevel ℓ₁ ℓ₂) (lcaLevel_lt hne) := by
  obtain ⟨hlt, hneq, hgt⟩ := lcaLevel_spec hne
  have hdiv : (ℓ₁.val / 2 ^ lcaLevel ℓ₁ ℓ₂) / 2 = (ℓ₂.val / 2 ^ lcaLevel ℓ₁ ℓ₂) / 2 := by
    simpa [Nat.div_div_eq_div_mul, Nat.pow_succ] using hgt _ (Nat.lt_succ_self _) hlt
  refine NodePos.ext rfl ?_
  simp only [directNode_offset, copathNode_offset, siblingOffset]
  generalize ℓ₁.val / 2 ^ lcaLevel ℓ₁ ℓ₂ = a at hdiv hneq ⊢
  generalize ℓ₂.val / 2 ^ lcaLevel ℓ₁ ℓ₂ = b at hdiv hneq ⊢
  split_ifs <;> omega

/-! ### Ratchet Tree, Resolution, and Invariant Preservation -/

/-- Key material stored in a populated node of a TreeKEM ratchet tree. -/
structure NodeKeyPair (PK SK Secret : Type) where
  /-- Path secret associated with this node. -/
  pathSecret : Secret
  /-- Public key derived from `pathSecret`. -/
  publicKey : PK
  /-- Secret key derived from `pathSecret`. -/
  secretKey : SK

/-- A single node in a ratchet tree: either populated (`some kp`) or blank (`none`). -/
structure TreeNode (PK SK Secret : Type) where
  /-- Populated key pair or `none` if the node is blank. -/
  content : Option (NodeKeyPair PK SK Secret)

/-- Blank ratchet-tree node (`content = none`). -/
def TreeNode.blank {PK SK Secret : Type} : TreeNode PK SK Secret := ⟨none⟩

/-- Whether a ratchet-tree node is blank. -/
def TreeNode.isBlank {PK SK Secret : Type} (n : TreeNode PK SK Secret) : Bool := n.content.isNone

/-- `TreeNode.blank` is blank. -/
@[simp, scoped grind =]
theorem TreeNode.isBlank_blank {PK SK Secret : Type} :
    (TreeNode.blank (PK := PK) (SK := SK) (Secret := Secret)).isBlank = true := rfl

/-- A populated node is not blank. -/
@[simp, scoped grind =]
theorem TreeNode.isBlank_some {PK SK Secret : Type} (kp : NodeKeyPair PK SK Secret) :
    (TreeNode.mk (some kp)).isBlank = false := rfl

/-- Complete binary ratchet tree of height `h` assigning a `TreeNode` to each `NodePos h`. -/
structure RatchetTree (h : ℕ) (PK SK Secret : Type) where
  /-- Lookup function returning the node stored at position `p`. -/
  node : NodePos h → TreeNode PK SK Secret

section Resolution

variable {h : ℕ} {PK SK Secret : Type}

/-- Ratchet-tree resolution helper over explicit node level `lvl` (after [RFC9420]). -/
def resolutionAux (tree : RatchetTree h PK SK Secret) :
    ∀ lvl, (p : NodePos h) → p.level = lvl → List (NodePos h)
  | 0, p, _ => if (tree.node p).isBlank then [] else [p]
  | k + 1, p, hp =>
    if (tree.node p).isBlank then
      let hpos : 0 < p.level := by omega
      resolutionAux tree k (leftChild p hpos) (by simp [leftChild, hp]) ++
      resolutionAux tree k (rightChild p hpos) (by simp [rightChild, hp])
    else [p]

/-- Resolution of node `p` in `tree` (after [RFC9420]). -/
def resolution (tree : RatchetTree h PK SK Secret) (p : NodePos h) : List (NodePos h) :=
  resolutionAux tree p.level p rfl

private theorem mem_resolutionAux_spec (tree : RatchetTree h PK SK Secret) :
    ∀ lvl (p : NodePos h) (hp : p.level = lvl) (q : NodePos h),
      q ∈ resolutionAux tree lvl p hp → (tree.node q).isBlank = false ∧ isAncestor p q
  | 0, p, _, q, hq => by
    simp only [resolutionAux] at hq
    split_ifs at hq with hb
    · cases hq
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨Bool.eq_false_iff.mpr hb, isAncestor_refl q⟩
  | k + 1, p, hp, q, hq => by
    simp only [resolutionAux] at hq
    split_ifs at hq with hb
    · rcases List.mem_append.mp hq with hL | hR
      · obtain ⟨hnb, ha⟩ := mem_resolutionAux_spec tree k _ _ q hL
        exact ⟨hnb, isAncestor_trans (isAncestor_children (p := p) (by omega)).1 ha⟩
      · obtain ⟨hnb, ha⟩ := mem_resolutionAux_spec tree k _ _ q hR
        exact ⟨hnb, isAncestor_trans (isAncestor_children (p := p) (by omega)).2 ha⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨Bool.eq_false_iff.mpr hb, isAncestor_refl q⟩

/-- **Resolution soundness**: every `q ∈ resolution tree p` is non-blank and in `p`'s subtree. -/
theorem mem_resolution_spec (tree : RatchetTree h PK SK Secret) {p q : NodePos h}
    (hq : q ∈ resolution tree p) : (tree.node q).isBlank = false ∧ isAncestor p q :=
  mem_resolutionAux_spec tree p.level p rfl q hq

private theorem exists_mem_resolutionAux_of_active (tree : RatchetTree h PK SK Secret)
    (ℓ : LeafIndex h) (hact : (tree.node (leafPos ℓ)).isBlank = false) :
    ∀ lvl (p : NodePos h) (hp : p.level = lvl),
      isAncestor p (leafPos ℓ) → ∃ q ∈ resolutionAux tree lvl p hp, isAncestor q (leafPos ℓ)
  | 0, p, hp, hanc => by
    obtain rfl : p = leafPos ℓ := by simpa [hp] using eq_directNode_of_isAncestor_leafPos hanc
    exact ⟨leafPos ℓ, by simp [resolutionAux, hact], isAncestor_refl _⟩
  | k + 1, p, hp, hanc => by
    simp only [resolutionAux]
    split_ifs with hb
    · rcases isAncestor_child_of_lt (by omega : 0 < p.level) hanc (by simp [hp]) with hL | hR
      · obtain ⟨q, hq, ha⟩ :=
          exists_mem_resolutionAux_of_active tree ℓ hact k _ (by simp [leftChild, hp]) hL
        exact ⟨q, List.mem_append_left _ hq, ha⟩
      · obtain ⟨q, hq, ha⟩ :=
          exists_mem_resolutionAux_of_active tree ℓ hact k _ (by simp [rightChild, hp]) hR
        exact ⟨q, List.mem_append_right _ hq, ha⟩
    · exact ⟨p, List.mem_singleton_self _, hanc⟩

/-- **Resolution coverage**: every active leaf `ℓ` under `p` has a populated ancestor in
`resolution tree p`. -/
theorem exists_mem_resolution_of_active_leaf (tree : RatchetTree h PK SK Secret) {ℓ : LeafIndex h}
    (hact : (tree.node (leafPos ℓ)).isBlank = false) {p : NodePos h}
    (hanc : isAncestor p (leafPos ℓ)) : ∃ q ∈ resolution tree p, isAncestor q (leafPos ℓ) :=
  exists_mem_resolutionAux_of_active tree ℓ hact p.level p rfl hanc

/-- **Removed-leaf exclusion**: if `directPath ℓ` is all blank, no node in `resolution tree p` is
an ancestor of `leafPos ℓ`. -/
theorem not_isAncestor_mem_resolution_of_blank_directPath (tree : RatchetTree h PK SK Secret)
    {ℓ : LeafIndex h} (hblank : ∀ k (hk : k ≤ h), (tree.node (directNode ℓ k hk)).isBlank = true)
    (p q : NodePos h) (hq : q ∈ resolution tree p) : ¬ isAncestor q (leafPos ℓ) := fun hanc => by
  have hnb := (mem_resolution_spec tree hq).1
  rw [eq_directNode_of_isAncestor_leafPos hanc, hblank q.level q.level_le] at hnb
  cases hnb

end Resolution

/-! ### TreeKEM Operations, Invariants, and Group-Key Agreement -/

/-- Cryptographic primitives parameterizing a TreeKEM protocol (after [RFC9420]). -/
structure TreeKEMScheme (PK SK CT Secret : Type) where
  /-- Path-secret derivation function stepping one level up the direct path. -/
  derivePathSecret : Secret → Secret
  /-- Deterministic node key-pair derivation from a node's path secret. -/
  deriveKeyPair : Secret → PK × SK
  /-- Commit-secret derivation from the root path secret. -/
  deriveCommitSecret : Secret → Secret
  /-- Encrypt a path secret under a resolution node's public key. -/
  encryptPathSecret : PK → Secret → ProbComp CT
  /-- Decrypt an encrypted path secret using the node's secret key. -/
  decryptPathSecret : SK → CT → Option Secret

/-- A `TreeKEMScheme` is correct if decrypting any supported ciphertext under the matching derived
secret key recovers the encrypted path secret. -/
def TreeKEMScheme.Correct {PK SK CT Secret : Type} (S : TreeKEMScheme PK SK CT Secret) : Prop :=
  ∀ nodeSecret pathSecret ct,
    ct ∈ (ProbComp.eval (S.encryptPathSecret (S.deriveKeyPair nodeSecret).1 pathSecret)).support →
      S.decryptPathSecret (S.deriveKeyPair nodeSecret).2 ct = some pathSecret

/-- Ratchet-tree invariant: every populated node's key pair matches `S.deriveKeyPair pathSecret`. -/
structure TreeInvariant {h : ℕ} {PK SK Secret CT : Type}
    (S : TreeKEMScheme PK SK CT Secret) (tree : RatchetTree h PK SK Secret) : Prop where
  /-- Every populated node has consistent `(publicKey, secretKey) = S.deriveKeyPair pathSecret`. -/
  keyPairConsistent : ∀ p kp, (tree.node p).content = some kp →
    (kp.publicKey, kp.secretKey) = S.deriveKeyPair kp.pathSecret

/-- Encrypted path secret targeted at a specific resolution node position. -/
structure EncryptedNodeSecret (h : ℕ) (CT : Type) where
  /-- Resolution node position whose public key encrypted this ciphertext. -/
  targetPos : NodePos h
  /-- Encrypted path secret for `targetPos`. -/
  ciphertext : CT

/-- Public `UpdatePath` broadcast by an updating group member (after [RFC9420]). -/
structure UpdatePath (h : ℕ) (PK CT : Type) where
  /-- Leaf index of the updating member. -/
  sender : LeafIndex h
  /-- New public keys along `directPath sender` (level `0` through `h`). -/
  pathPublicKeys : (k : ℕ) → k ≤ h → PK
  /-- Encrypted path secrets for each copath level's resolution (`0 ≤ k < h`). -/
  copathCiphertexts : (k : ℕ) → k < h → List (EncryptedNodeSecret h CT)

/-- Output of a TreeKEM commit: public `UpdatePath` and root `commitSecret`. -/
structure TreeCommit (h : ℕ) (PK CT Secret : Type) where
  /-- Broadcast update path carrying fresh direct-path public keys and copath ciphertexts. -/
  updatePath : UpdatePath h PK CT
  /-- Root commit secret shared by all active group members. -/
  commitSecret : Secret

section TreeOps

variable {h : ℕ} {PK SK CT Secret : Type}

section OpsDefs

variable (S : TreeKEMScheme PK SK CT Secret)

/-- `k`-fold path secret derived from a leaf secret `s0`. -/
def pathSecretAt (s0 : Secret) (k : ℕ) : Secret := S.derivePathSecret^[k] s0

/-- Advancing `pathSecretAt` by `d` additional levels equals `pathSecretAt` at `k + d`. -/
@[simp, scoped grind =]
theorem iterate_derivePathSecret_pathSecretAt (s0 : Secret) (k d : ℕ) :
    S.derivePathSecret^[d] (pathSecretAt S s0 k) = pathSecretAt S s0 (k + d) := by
  simp only [pathSecretAt, ← Function.iterate_add_apply, Nat.add_comm]

/-- Apply a TreeKEM `Update` by `sender` with leaf secret `s0`. -/
def applyUpdate (tree : RatchetTree h PK SK Secret) (sender : LeafIndex h) (s0 : Secret) :
    RatchetTree h PK SK Secret :=
  ⟨fun p => if p = directNode sender p.level p.level_le then
    let sec := pathSecretAt S s0 p.level
    ⟨some ⟨sec, (S.deriveKeyPair sec).1, (S.deriveKeyPair sec).2⟩⟩ else tree.node p⟩

/-- Apply a TreeKEM `Add` populating leaf `newLeaf` with `s0` and blanking strict ancestors. -/
def applyAdd (tree : RatchetTree h PK SK Secret) (newLeaf : LeafIndex h) (s0 : Secret) :
    RatchetTree h PK SK Secret :=
  ⟨fun p => if p = leafPos newLeaf then ⟨some ⟨s0, (S.deriveKeyPair s0).1, (S.deriveKeyPair s0).2⟩⟩
    else if p = directNode newLeaf p.level p.level_le then TreeNode.blank else tree.node p⟩

/-- Encrypt `secret` to every populated node in `targets`, collecting `(targetPos, ciphertext)`. -/
def encryptToResolution (tree : RatchetTree h PK SK Secret) (secret : Secret) :
    List (NodePos h) → ProbComp (List (EncryptedNodeSecret h CT))
  | [] => pure []
  | p :: ps => do
    let rest ← encryptToResolution tree secret ps
    match (tree.node p).content with
    | none => return rest
    | some kp => return ⟨p, ← S.encryptPathSecret kp.publicKey secret⟩ :: rest

/-- Recursively encrypt copath levels `0, ..., m - 1` for `sender` updating with `s0`. -/
def encryptCopathLevels (tree : RatchetTree h PK SK Secret) (sender : LeafIndex h) (s0 : Secret) :
    (m : ℕ) → m ≤ h → ProbComp ((k : ℕ) → k < m → List (EncryptedNodeSecret h CT))
  | 0, _ => pure fun _ hk => nomatch hk
  | m + 1, hm => do
    let prev ← encryptCopathLevels tree sender s0 m (Nat.le_of_lt hm)
    let lvlCts ← encryptToResolution S tree (pathSecretAt S s0 (m + 1))
      (resolution tree (copathNode sender m hm))
    return fun k _ => if hlt : k < m then prev k hlt else lvlCts

/-- Create a TreeKEM update commit for `sender` with fresh leaf secret `s0`. -/
def treeKEMCreateCommit (tree : RatchetTree h PK SK Secret) (sender : LeafIndex h) (s0 : Secret) :
    ProbComp (RatchetTree h PK SK Secret × TreeCommit h PK CT Secret) := do
  let cts ← encryptCopathLevels S tree sender s0 h le_rfl
  let upd : UpdatePath h PK CT :=
    ⟨sender, fun k _ => (S.deriveKeyPair (pathSecretAt S s0 k)).1, cts⟩
  return (applyUpdate S tree sender s0, ⟨upd, S.deriveCommitSecret (pathSecretAt S s0 h)⟩)

/-- Active member `member` processes an incoming `UpdatePath` from `upd.sender`, decrypting the
copath ciphertext targeted at its populated ancestor and deriving the root commit secret. -/
def treeKEMProcessCommit (tree : RatchetTree h PK SK Secret) (member : LeafIndex h)
    (upd : UpdatePath h PK CT) : Option Secret :=
  if hne : upd.sender = member then none
  else
    let k := lcaLevel upd.sender member
    ((upd.copathCiphertexts k (lcaLevel_lt hne)).find?
      (fun e => decide (isAncestor e.targetPos (leafPos member)))).bind fun entry =>
      (tree.node entry.targetPos).content.bind fun kp =>
        (S.decryptPathSecret kp.secretKey entry.ciphertext).map fun sec =>
          S.deriveCommitSecret (S.derivePathSecret^[h - (k + 1)] sec)

end OpsDefs

/-- Apply a TreeKEM `Remove` blanking `removedLeaf` and its entire direct path ([RFC9420]). -/
def applyRemove (tree : RatchetTree h PK SK Secret) (removedLeaf : LeafIndex h) :
    RatchetTree h PK SK Secret :=
  ⟨fun p => if p = directNode removedLeaf p.level p.level_le then TreeNode.blank else tree.node p⟩

/-- After `applyRemove tree removedLeaf`, every node on `directPath removedLeaf` is blank. -/
theorem applyRemove_blanks_directPath (tree : RatchetTree h PK SK Secret)
    (removedLeaf : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    ((applyRemove tree removedLeaf).node (directNode removedLeaf k hk)).isBlank = true := by
  simp [applyRemove]

/-- `applyRemove` excludes `removedLeaf` from every future subtree resolution. -/
theorem applyRemove_excludes_from_resolution (tree : RatchetTree h PK SK Secret)
    (removedLeaf : LeafIndex h) (p q : NodePos h)
    (hq : q ∈ resolution (applyRemove tree removedLeaf) p) :
    ¬ isAncestor q (leafPos removedLeaf) :=
  not_isAncestor_mem_resolution_of_blank_directPath _ (applyRemove_blanks_directPath _ _) p q hq

section OpsTheorems

variable {S : TreeKEMScheme PK SK CT Secret} {tree : RatchetTree h PK SK Secret}

/-- `applyUpdate` preserves `TreeInvariant`. -/
theorem treeInvariant_applyUpdate (hinv : TreeInvariant S tree) (sender : LeafIndex h)
    (s0 : Secret) : TreeInvariant S (applyUpdate S tree sender s0) := ⟨fun p kp hkp => by
  simp only [applyUpdate] at hkp
  split_ifs at hkp
  · exact (Option.some.inj hkp) ▸ rfl
  · exact hinv.keyPairConsistent p kp hkp⟩

/-- `applyAdd` preserves `TreeInvariant`. -/
theorem treeInvariant_applyAdd (hinv : TreeInvariant S tree) (newLeaf : LeafIndex h) (s0 : Secret) :
    TreeInvariant S (applyAdd S tree newLeaf s0) := ⟨fun p kp hkp => by
  simp only [applyAdd] at hkp
  split_ifs at hkp
  · exact (Option.some.inj hkp) ▸ rfl
  · simp [TreeNode.blank] at hkp
  · exact hinv.keyPairConsistent p kp hkp⟩

/-- `applyRemove` preserves `TreeInvariant`. -/
theorem treeInvariant_applyRemove (hinv : TreeInvariant S tree) (removedLeaf : LeafIndex h) :
    TreeInvariant S (applyRemove tree removedLeaf) := ⟨fun p kp hkp => by
  simp only [applyRemove] at hkp
  split_ifs at hkp
  · simp [TreeNode.blank] at hkp
  · exact hinv.keyPairConsistent p kp hkp⟩

private theorem encryptToResolution_spec (hS : S.Correct) (hinv : TreeInvariant S tree)
    (secret : Secret) : ∀ targets cts,
      cts ∈ (ProbComp.eval (encryptToResolution S tree secret targets)).support →
        (∀ e ∈ cts, ∃ kp, (tree.node e.targetPos).content = some kp ∧
          S.decryptPathSecret kp.secretKey e.ciphertext = some secret) ∧
        (∀ q ∈ targets, (tree.node q).isBlank = false → ∃ e ∈ cts, e.targetPos = q)
  | [], _, hcts => by
    simp only [encryptToResolution, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hcts
    subst hcts
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | p :: ps, _, hcts => by
    simp only [encryptToResolution, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hcts
    obtain ⟨rest, hrest, hstep⟩ := hcts
    obtain ⟨hall, hex⟩ := encryptToResolution_spec hS hinv secret ps rest hrest
    cases hnode : (tree.node p).content with
    | none =>
      simp only [hnode, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hstep
      subst hstep
      exact ⟨hall, fun q hq hnb => (List.mem_cons.mp hq).elim
        (fun h => by simp [h, TreeNode.isBlank, hnode] at hnb) (fun h => hex q h hnb)⟩
    | some kp =>
      simp only [hnode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff] at hstep
      obtain ⟨ct, hct, rfl⟩ := hstep
      have hkp := hinv.keyPairConsistent p kp hnode
      have hdec : S.decryptPathSecret kp.secretKey ct = some secret := by
        have hpk : kp.publicKey = (S.deriveKeyPair kp.pathSecret).1 := congrArg Prod.fst hkp
        have hsk : kp.secretKey = (S.deriveKeyPair kp.pathSecret).2 := congrArg Prod.snd hkp
        rw [hpk] at hct
        rw [hsk]
        exact hS kp.pathSecret secret ct hct
      refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨kp, hnode, hdec⟩) (hall e),
        fun q hq hnb => (List.mem_cons.mp hq).elim (fun h => ⟨⟨p, ct⟩, List.mem_cons_self, h.symm⟩)
          (fun h => let ⟨e, he, hp⟩ := hex q h hnb; ⟨e, List.mem_cons_of_mem _ he, hp⟩)⟩

private theorem encryptCopathLevels_spec (hS : S.Correct) (hinv : TreeInvariant S tree)
    (sender : LeafIndex h) (s0 : Secret) : ∀ m (hm : m ≤ h) cts,
      cts ∈ (ProbComp.eval (encryptCopathLevels S tree sender s0 m hm)).support →
        ∀ k (hk : k < m),
          (∀ e ∈ cts k hk, ∃ kp, (tree.node e.targetPos).content = some kp ∧
            S.decryptPathSecret kp.secretKey e.ciphertext = some (pathSecretAt S s0 (k + 1))) ∧
          (∀ q ∈ resolution tree (copathNode sender k (lt_of_lt_of_le hk hm)),
            (tree.node q).isBlank = false → ∃ e ∈ cts k hk, e.targetPos = q)
  | 0, _, _, _, _, hk => nomatch hk
  | m + 1, hm, _, hcts, k, hk => by
    simp only [encryptCopathLevels, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hcts
    obtain ⟨prev, hprev, lvlCts, hlvl, rfl⟩ := hcts
    by_cases hlt : k < m
    · simp only [dite_eq_left hlt]
      exact encryptCopathLevels_spec hS hinv sender s0 m (Nat.le_of_lt hm) prev hprev k hlt
    · obtain rfl : k = m := by omega
      simp only [dite_eq_right hlt]
      exact encryptToResolution_spec hS hinv _ _ lvlCts hlvl

private theorem processCommit_of_mem_resolution (hS : S.Correct) (hinv : TreeInvariant S tree)
    {sender member : LeafIndex h} (hne : sender ≠ member) (s0 : Secret)
    {q : NodePos h} (hqRes : q ∈ resolution tree (copathNode sender (lcaLevel sender member)
      (lcaLevel_lt hne))) (hqAnc : isAncestor q (leafPos member))
    {newTree : RatchetTree h PK SK Secret} {commit : TreeCommit h PK CT Secret}
    (hcomm : (newTree, commit) ∈ (ProbComp.eval (treeKEMCreateCommit S tree sender s0)).support) :
    treeKEMProcessCommit S tree member commit.updatePath = some commit.commitSecret ∧
      TreeInvariant S newTree := by
  simp only [treeKEMCreateCommit, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcomm
  obtain ⟨cts, hcts, rfl, rfl⟩ := hcomm
  refine ⟨?_, treeInvariant_applyUpdate hinv sender s0⟩
  simp only [treeKEMProcessCommit, dite_eq_right hne]
  set k := lcaLevel sender member
  have hk : k < h := lcaLevel_lt hne
  obtain ⟨hall, hex⟩ := encryptCopathLevels_spec hS hinv sender s0 h le_rfl cts hcts k hk
  obtain ⟨e₀, he₀, hpos₀⟩ := hex q hqRes (mem_resolution_spec tree hqRes).1
  have hfindSome : (cts k hk).find? (fun e => decide (isAncestor e.targetPos (leafPos member)))
      ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    push Not
    exact ⟨e₀, he₀, by simp [hpos₀, hqAnc]⟩
  obtain ⟨entry, hentry⟩ := Option.ne_none_iff_exists'.mp hfindSome
  obtain ⟨kp, hkpNode, hdec⟩ := hall entry (List.mem_of_find?_eq_some hentry)
  rw [hentry]
  simp only [hkpNode, Option.bind_some, hdec, Option.map_some]
  rw [iterate_derivePathSecret_pathSecretAt, show k + 1 + (h - (k + 1)) = h by omega]

/-- **TreeKEM Group-Key Agreement Consistency**: on any ratchet tree satisfying `TreeInvariant`,
after `sender` creates a commit with leaf secret `s0`, every unremoved active member
`member ≠ sender` derives the sender's exact root `commitSecret`, and the updated tree preserves
`TreeInvariant`. -/
theorem treeKEM_group_key_agreement (hS : S.Correct) (hinv : TreeInvariant S tree)
    (sender member : LeafIndex h) (hne : sender ≠ member)
    (hact : (tree.node (leafPos member)).isBlank = false)
    (s0 : Secret) {newTree : RatchetTree h PK SK Secret} {commit : TreeCommit h PK CT Secret}
    (hcomm : (newTree, commit) ∈ (ProbComp.eval (treeKEMCreateCommit S tree sender s0)).support) :
    treeKEMProcessCommit S tree member commit.updatePath = some commit.commitSecret ∧
      TreeInvariant S newTree := by
  have hancCop : isAncestor (copathNode sender (lcaLevel sender member) (lcaLevel_lt hne))
      (leafPos member) :=
    (directNode_eq_copathNode_lcaLevel hne) ▸
      isAncestor_directNode_leafPos member _ (Nat.le_of_lt (lcaLevel_lt hne))
  obtain ⟨q, hqRes, hqAnc⟩ := exists_mem_resolution_of_active_leaf tree hact hancCop
  exact processCommit_of_mem_resolution hS hinv hne s0 hqRes hqAnc hcomm

end OpsTheorems

end TreeOps

/-! ### Computational `m`-Copath TreeKEM PCS Healing Game and Hybrid Reduction -/

/-- Single-tag embedding selecting the commit-secret PRF label `[true, false]`. -/
def commitSecretDomainTag : Fin 1 ↪ BitString 2 where
  toFun _ := BitString.ofList 2 [true, false]
  inj' := fun a b _ => Subsingleton.elim a b

/-- Encoding of the word-level TreeKEM PCS view
`(leakedEpochSecret, (copathCiphertexts, challengeCommitSecret))`. -/
abbrev encTreeKEMPCSView : List Bool × List (List Bool) × List Bool ↪ List Bool :=
  encProd encBits (encProd (encList encBits) encBits)

/-- Encode one copath ciphertext entry `(pk, (ct, mask ⊕ pathSecret))`. -/
def copathEntry (n : ℕ) (pk ct mask pathSecret : List Bool) : List Bool :=
  encProd encBits (encProd encBits encBits) (pk, (ct, BitString.listXor n [mask, pathSecret]))

/-- Input bundle for sampling `m` copath ciphertexts with one embedded KEM challenge. -/
structure CopathChallengeInput where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Path secret encrypted across the copath. -/
  pathSecret : List Bool
  /-- Challenge KEM public key embedded at `target`. -/
  pkCh : List Bool
  /-- Challenge KEM shared key (real or uniform) embedded at `target`. -/
  keyCh : List Bool
  /-- Challenge KEM ciphertext embedded at `target`. -/
  ctCh : List Bool

private enc_structure encCopathChallengeInput : CopathChallengeInput where
  secParam : encUnary, pathSecret : encBits, pkCh : encBits, keyCh : encBits, ctCh : encBits

section ComputationalPCS

variable (keyGen : ℕ → ProbComp (List Bool × List Bool))
variable (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))

/-- Sample `m` copath KEM public keys and encrypt masked path secrets using real KEM keys for
indices `i ≥ j` and uniform ideal masks for indices `i < j`. -/
noncomputable def sampleCopathEncryptions (n : ℕ) (pathSecret : List Bool) :
    ℕ → ℕ → ProbComp (List (List Bool))
  | 0, _ => pure []
  | m + 1, j => do
    let rest ← sampleCopathEncryptions n pathSecret m j
    let (pk, _) ← keyGen n
    let (kemKey, ct) ← encaps n pk
    if m < j then
      return copathEntry n pk ct (← BitString.sampleList n) pathSecret :: rest
    else return copathEntry n pk ct kemKey pathSecret :: rest

/-- `j`-th hybrid game for `m`-copath TreeKEM PCS healing: encrypts the fresh leaf secret
`freshLeaf` itself across `m` copath KEM public keys (so every honest copath member can recover
`freshLeaf` and derive `commitSecret = kdf freshLeaf [true, false]`), using real KEM keys for
`i ≥ j` and uniform masks for `i < j`. -/
noncomputable def treeKEMHybridGame (m j : ℕ) (kdf : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : Distinguisher) (n : ℕ) : ProbComp Bool := do
  let leaked ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let copathCts ← sampleCopathEncryptions keyGen encaps n freshLeaf m j
  if useIdeal then A n (encTreeKEMPCSView (leaked, (copathCts, ← BitString.sampleList n)))
  else A n (encTreeKEMPCSView (leaked, (copathCts, kdf freshLeaf [true, false])))

/-- Canonical word-level TreeKEM PCS real game (`j = 0`, real commit secret). -/
noncomputable abbrev treeKEMPCSRealGame (m : ℕ) (kdf : List Bool → List Bool → List Bool)
    (A : Distinguisher) (n : ℕ) : ProbComp Bool := treeKEMHybridGame keyGen encaps m 0 kdf false A n

/-- Canonical word-level TreeKEM PCS ideal game (`j = 0`, independent uniform commit secret). -/
noncomputable abbrev treeKEMPCSIdealGame (m : ℕ) (kdf : List Bool → List Bool → List Bool)
    (A : Distinguisher) (n : ℕ) : ProbComp Bool := treeKEMHybridGame keyGen encaps m 0 kdf true A n

/-- Sample `m` copath ciphertexts embedding an external KEM challenge `inp` at index `target`. -/
noncomputable def sampleCopathWithChallenge (inp : CopathChallengeInput) (target : ℕ) :
    ℕ → ProbComp (List (List Bool))
  | 0 => pure []
  | m + 1 => do
    let rest ← sampleCopathWithChallenge inp target m
    if m = target then
      return copathEntry inp.secParam inp.pkCh inp.ctCh inp.keyCh inp.pathSecret :: rest
    else
      let (pk, _) ← keyGen inp.secParam
      let (kemKey, ct) ← encaps inp.secParam pk
      if m < target then
        return copathEntry inp.secParam pk ct (← BitString.sampleList inp.secParam)
          inp.pathSecret :: rest
      else return copathEntry inp.secParam pk ct kemKey inp.pathSecret :: rest

/-- Explicit KEM IND-CPA hybrid distinguisher at copath index `target < m`. -/
noncomputable def treeKEMHybridToKEMDistinguisher (m target : ℕ)
    (kdf : List Bool → List Bool → List Bool) (useIdeal : Bool) (A : Distinguisher) :
    Distinguisher := fun n challenge => do
  let rest := dropDelimited challenge
  let leaked ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let inp : CopathChallengeInput :=
    ⟨n, freshLeaf, undelimit challenge, undelimit rest, dropDelimited rest⟩
  let copathCts ← sampleCopathWithChallenge keyGen encaps inp target m
  if useIdeal then A n (encTreeKEMPCSView (leaked, (copathCts, ← BitString.sampleList n)))
  else A n (encTreeKEMPCSView (leaked, (copathCts, kdf freshLeaf [true, false])))

private theorem sampleCopathEncryptions_eq_of_le (n : ℕ) (pathSecret : List Bool) :
    ∀ m j₁ j₂, m ≤ j₁ → m ≤ j₂ →
      sampleCopathEncryptions keyGen encaps n pathSecret m j₁ =
        sampleCopathEncryptions keyGen encaps n pathSecret m j₂
  | 0, _, _, _, _ => rfl
  | m + 1, j₁, j₂, h1, h2 => by
    simp only [sampleCopathEncryptions, ite_eq_left (by omega : m < j₁),
      ite_eq_left (by omega : m < j₂),
      sampleCopathEncryptions_eq_of_le n pathSecret m j₁ j₂ (by omega) (by omega)]

private theorem eval_sampleCopathWithChallenge_of_le (inp : CopathChallengeInput) (target : ℕ) :
    ∀ m, m ≤ target → ProbComp.eval (sampleCopathWithChallenge keyGen encaps inp target m) =
      ProbComp.eval (sampleCopathEncryptions keyGen encaps inp.secParam inp.pathSecret m target)
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [sampleCopathWithChallenge, sampleCopathEncryptions,
      ite_eq_right (by omega : m ≠ target), ite_eq_left (by omega : m < target),
      ProbComp.eval_bind, eval_sampleCopathWithChallenge_of_le inp target m (by omega)]

private theorem eval_bind_sampleCopathWithChallenge (ideal : Bool) (n : ℕ) (pathSecret : List Bool)
    (target : ℕ) : ∀ m, target < m →
      ((ProbComp.eval (keyGen n)).bind fun keys => (ProbComp.eval (encaps n keys.1)).bind fun enc =>
        if ideal then (BitString.uniformList n).bind fun keyIdeal =>
          ProbComp.eval (sampleCopathWithChallenge keyGen encaps
            ⟨n, pathSecret, keys.1, keyIdeal, enc.2⟩ target m)
        else ProbComp.eval (sampleCopathWithChallenge keyGen encaps
          ⟨n, pathSecret, keys.1, enc.1, enc.2⟩ target m)) =
      ProbComp.eval (sampleCopathEncryptions keyGen encaps n pathSecret m
        (if ideal then target + 1 else target))
  | 0, h => nomatch h
  | m + 1, hm => by
    by_cases hmt : m = target
    · subst hmt
      cases ideal
      · simp only [sampleCopathWithChallenge, sampleCopathEncryptions, Bool.false_eq_true,
          ↓reduceIte, Nat.lt_irrefl, ProbComp.eval_bind, ProbComp.eval_pure]
        simp_rw [eval_sampleCopathWithChallenge_of_le keyGen encaps _ m m le_rfl]
        pmf_swap
      · simp only [sampleCopathWithChallenge, sampleCopathEncryptions, ↓reduceIte,
          Nat.lt_succ_self, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
        simp_rw [eval_sampleCopathWithChallenge_of_le keyGen encaps _ m m le_rfl,
          sampleCopathEncryptions_eq_of_le keyGen encaps n pathSecret m m (m + 1) le_rfl
            (Nat.le_succ m)]
        pmf_swap
    · have ih := eval_bind_sampleCopathWithChallenge ideal n pathSecret target m (by omega)
      cases ideal <;>
        (simp only [sampleCopathWithChallenge, sampleCopathEncryptions, ite_eq_right hmt,
          ite_eq_right (by omega : ¬ m < target), ite_eq_right (by omega : ¬ m < target + 1),
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at ih ⊢
         rw [← ih]
         pmf_swap)

private theorem eval_kemGame_treeKEMHybrid (ideal : Bool) {m target : ℕ} (ht : target < m)
    (kdf : List Bool → List Bool → List Bool) (useIdeal : Bool) (A : Distinguisher) (n : ℕ) :
    (if ideal then ProbComp.eval (kemIdealGame id keyGen encaps
        (treeKEMHybridToKEMDistinguisher keyGen encaps m target kdf useIdeal A) n)
      else ProbComp.eval (kemRealGame keyGen encaps
        (treeKEMHybridToKEMDistinguisher keyGen encaps m target kdf useIdeal A) n)) =
    ProbComp.eval (treeKEMHybridGame keyGen encaps m (if ideal then target + 1 else target)
      kdf useIdeal A n) := by
  have hstep (s : List Bool) :=
    eval_bind_sampleCopathWithChallenge keyGen encaps ideal n s target m ht
  cases ideal <;> cases useIdeal <;>
    (simp only [kemRealGame, kemIdealGame, kemIdealGameWith, kemRealGameWith,
      treeKEMHybridToKEMDistinguisher, treeKEMHybridGame, encKEMChallenge, encProd_apply,
      encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, id_eq,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList] at hstep ⊢
     simp_rw [← hstep, PMF.bind_bind]
     pmf_swap)

private theorem uniformList_bind_listXor {β : Type} (n : ℕ) (p : List Bool)
    (f : List Bool → PMF β) :
    (BitString.uniformList n).bind (fun k => f (BitString.listXor n [k, p])) =
      (BitString.uniformList n).bind f := by
  nth_rw 2 [← BitString.uniformList_map_listXor n p]
  rw [PMF.bind_map]
  rfl

private theorem eval_sampleCopathEncryptions_full_eq_nil (n : ℕ) (pathSec : List Bool) : ∀ m,
    ProbComp.eval (sampleCopathEncryptions keyGen encaps n pathSec m m) =
      ProbComp.eval (sampleCopathEncryptions keyGen encaps n [] m m)
  | 0 => rfl
  | m + 1 => by
    simp only [sampleCopathEncryptions, ite_eq_left (by omega : m < m + 1),
      sampleCopathEncryptions_eq_of_le keyGen encaps n pathSec m (m + 1) m (Nat.le_succ m) le_rfl,
      sampleCopathEncryptions_eq_of_le keyGen encaps n [] m (m + 1) m (Nat.le_succ m) le_rfl,
      copathEntry, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      eval_sampleCopathEncryptions_full_eq_nil n pathSec m]
    refine congrArg _ (funext fun r => congrArg _ (funext fun k => congrArg _ (funext fun e => ?_)))
    let f (x : List Bool) :=
      PMF.pure (encProd encBits (encProd encBits encBits) (k.1, (e.2, x)) :: r)
    exact (uniformList_bind_listXor n pathSec f).trans (uniformList_bind_listXor n [] f).symm

private noncomputable def treeKEMPCSPostproc (m : ℕ) (A : Distinguisher) :
    Distinguisher := fun n commitSec => do
  let leaked ← BitString.sampleList n
  let copathCts ← sampleCopathEncryptions keyGen encaps n [] m m
  A n (encTreeKEMPCSView (leaked, (copathCts, commitSec)))

end ComputationalPCS

section ComputationalPCSSecurity

variable {keyGen : ℕ → ProbComp (List Bool × List Bool)}
variable {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}

/-- `sampleCopathEncryptions` is uniform strict PPT for fixed copath size `m` and threshold `j`. -/
theorem isPPTOn_sampleCopathEncryptions
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) (j : ℕ) : ∀ m,
    IsPPTOn (encProd encUnary encBits) (encList encBits)
      (fun p => sampleCopathEncryptions keyGen encaps p.1 p.2 m j)
  | 0 => by realize_ppt [sampleCopathEncryptions]
  | m + 1 => by
    have _ := isPPTOn_sampleCopathEncryptions hkeyGen hencaps j m
    realize_ppt [sampleCopathEncryptions, copathEntry]

section PrivatePPT

variable (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
variable (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
  (fun p => encaps p.1 p.2))
include hkeyGen hencaps

private theorem isPPTOn_sampleCopathWithChallenge (target : ℕ) : ∀ m,
    IsPPTOn encCopathChallengeInput (encList encBits)
      (fun inp => sampleCopathWithChallenge keyGen encaps inp target m)
  | 0 => by realize_ppt [sampleCopathWithChallenge]
  | m + 1 => by
    have _ := isPPTOn_sampleCopathWithChallenge target m
    realize_ppt [sampleCopathWithChallenge, copathEntry]

private theorem isPPT_treeKEMPCSPostproc (m : ℕ) {A : Distinguisher} (hA : IsPPT encBool A) :
    IsPPT encBool (treeKEMPCSPostproc keyGen encaps m A) := by
  have _ := isPPTOn_sampleCopathEncryptions hkeyGen hencaps m m
  realize_ppt [treeKEMPCSPostproc]

/-- `treeKEMHybridToKEMDistinguisher` is uniform strict PPT for every fixed `m` and `target`. -/
theorem isPPT_treeKEMHybridToKEMDistinguisher (m target : ℕ)
    {kdf : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : Distinguisher} (hA : IsPPT encBool A) :
    IsPPT encBool (treeKEMHybridToKEMDistinguisher keyGen encaps m target kdf useIdeal A) := by
  have _ := isPPTOn_sampleCopathWithChallenge hkeyGen hencaps target m
  realize_ppt [treeKEMHybridToKEMDistinguisher]

private theorem treeKEMHybrid_walk (m : ℕ) {kdf : List Bool → List Bool → List Bool}
    (hkem : KEMINDCPA id keyGen encaps)
    (hkdfPoly : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits) (useIdeal : Bool) : ∀ j, j ≤ m →
      Game.Indistinguishable
        (fun A n => ProbComp.eval (treeKEMHybridGame keyGen encaps m 0 kdf useIdeal A n))
        (fun A n => ProbComp.eval (treeKEMHybridGame keyGen encaps m j kdf useIdeal A n))
        (IsPPT encBool)
  | 0, _ => Game.Indistinguishable.refl _ _
  | j + 1, hj =>
    (treeKEMHybrid_walk m hkem hkdfPoly useIdeal j (Nat.le_of_lt hj)).trans
      fun A hA => (hkem _ (isPPT_treeKEMHybridToKEMDistinguisher hkeyGen hencaps m j hkdfPoly
        useIdeal hA)).congr fun n => by
          have h0 := eval_kemGame_treeKEMHybrid keyGen encaps false hj kdf useIdeal A n
          have h1 := eval_kemGame_treeKEMHybrid keyGen encaps true hj kdf useIdeal A n
          simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
          dsimp only
          rw [h0, h1]

end PrivatePPT

/-- **TreeKEM `m`-Copath Computational PCS Healing**: for any fixed copath target count `m : ℕ`,
under `Encryption.KEMINDCPA` and `PseudorandomFunctionOver (fun _ => 2) id kdf`, an uncorrupted
healing `Update` encrypting fresh path secrets to `m` copath KEM public keys produces a root
`commitSecret` indistinguishable from uniform against all `IsPPT encBool` distinguishers. -/
theorem treeKEM_pcsHealing_secure (m : ℕ) {kdf : List Bool → List Bool → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) (hkem : KEMINDCPA id keyGen encaps)
    (hkdf : PseudorandomFunctionOver (fun _ => 2) id kdf) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (treeKEMPCSRealGame keyGen encaps m kdf A n))
      (fun A n => ProbComp.eval (treeKEMPCSIdealGame keyGen encaps m kdf A n))
      (IsPPT encBool) := by
  have htag : List.ofFn (commitSecretDomainTag 0) = [true, false] := by decide
  have hprgEq (s : List Bool) : prgFromPRF kdf (fun _ => 1) (fun _ => 2)
      (fun _ => commitSecretDomainTag) s = kdf s [true, false] := by
    rw [prgFromPRF, List.ofFn_succ, List.ofFn_zero, htag]
    simp
  have hprg := indistinguishable_prgFromPRF hkdf (fun _ => commitSecretDomainTag)
    (ComputableInPolyTime.const _) ComputableInPolyTime.id'
  have hmid : Game.Indistinguishable
      (fun A n => ProbComp.eval (treeKEMHybridGame keyGen encaps m m kdf false A n))
      (fun A n => ProbComp.eval (treeKEMHybridGame keyGen encaps m m kdf true A n))
      (IsPPT encBool) := fun A hA =>
    (hprg _ (isPPT_treeKEMPCSPostproc hkeyGen hencaps m hA)).congr fun n => by
      have hL : ProbComp.eval (treeKEMHybridGame keyGen encaps m m kdf false A n) =
          distinguishingGame (generatorEnsemble (prgFromPRF kdf (fun _ => 1) (fun _ => 2)
            (fun _ => commitSecretDomainTag)) n) (treeKEMPCSPostproc keyGen encaps m A n) := by
        simp only [treeKEMHybridGame, Bool.false_eq_true, ↓reduceIte, distinguishingGame_eq_bind,
          generatorEnsemble, treeKEMPCSPostproc, hprgEq, ProbComp.eval_bind,
          BitString.eval_sampleList, PMF.bind_map, Function.comp_def, PMF.monad_bind_eq_bind]
        simp_rw [eval_sampleCopathEncryptions_full_eq_nil]
        pmf_swap
      have hR : ProbComp.eval (treeKEMHybridGame keyGen encaps m m kdf true A n) =
          distinguishingGame (BitString.uniformList (1 * n))
            (treeKEMPCSPostproc keyGen encaps m A n) := by
        simp only [treeKEMHybridGame, ↓reduceIte, one_mul, distinguishingGame_eq_bind,
          treeKEMPCSPostproc, ProbComp.eval_bind, BitString.eval_sampleList, PMF.monad_bind_eq_bind]
        simp_rw [eval_sampleCopathEncryptions_full_eq_nil]
        pmf_swap
      simp only [id_eq]
      rw [hL, hR]
  exact ((treeKEMHybrid_walk hkeyGen hencaps m hkem hkdf.polyTime false m le_rfl).trans hmid).trans
    (treeKEMHybrid_walk hkeyGen hencaps m hkem hkdf.polyTime true m le_rfl).symm

end ComputationalPCSSecurity

/-! ### Non-Vacuity and Negative Attack Witnesses -/

/-- Concrete one-time-pad `TreeKEMScheme` on `BitString n` witnessing `TreeKEMScheme.Correct`. -/
def otpTreeKEMScheme (n : ℕ) :
    TreeKEMScheme (BitString n) (BitString n) (BitString n) (BitString n) :=
  ⟨id, fun s => (s, s), id, fun pk s => pure (fun i => pk i ^^ s i),
    fun sk ct => some (fun i => sk i ^^ ct i)⟩

/-- `otpTreeKEMScheme n` satisfies `TreeKEMScheme.Correct`. -/
theorem otpTreeKEMScheme_correct (n : ℕ) : (otpTreeKEMScheme n).Correct := by
  intro nodeSec pathSec ct hct
  simp only [otpTreeKEMScheme, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hct
  subst hct
  simp only [otpTreeKEMScheme, Option.some.injEq]
  exact funext fun i => by cases nodeSec i <;> cases pathSec i <;> rfl

/-- Idealized KEM key generation for the TreeKEM PCS non-vacuity witness. -/
noncomputable def idealTreeKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) :=
  do return (← BitString.sampleList n, ← BitString.sampleList n)

/-- Idealized KEM encapsulation for the TreeKEM PCS non-vacuity witness. -/
noncomputable def idealTreeEncaps (n : ℕ) (_pk : List Bool) : ProbComp (List Bool × List Bool) :=
  do return (← BitString.sampleList n, ← BitString.sampleList n)

/-- Idealized copath encryption law is independent of `pathSec`. -/
theorem eval_sampleCopathEncryptions_ideal (n : ℕ) (pathSec : List Bool) : ∀ m,
    ProbComp.eval (sampleCopathEncryptions idealTreeKeyGen idealTreeEncaps n pathSec m 0) =
      ProbComp.eval (sampleCopathEncryptions idealTreeKeyGen idealTreeEncaps n [] m 0)
  | 0 => rfl
  | k + 1 => by
    simp only [sampleCopathEncryptions, copathEntry, idealTreeEncaps, Nat.not_lt_zero, ↓reduceIte,
      pmf_norm, BitString.eval_sampleList, eval_sampleCopathEncryptions_ideal n pathSec k]
    refine congrArg _ (funext fun rest => congrArg _ (funext fun keys => ?_))
    let f (x : List Bool) := (BitString.uniformList n).bind fun ct =>
      PMF.pure (encProd encBits (encProd encBits encBits) (keys.1, (ct, x)) :: rest)
    exact (uniformList_bind_listXor n pathSec f).trans (uniformList_bind_listXor n [] f).symm

/-- **Non-vacuity witness for `treeKEMPCSRealGame`**: with idealized copath KEM keys and identity
KDF, `treeKEMPCSRealGame m` and `treeKEMPCSIdealGame m` have exact `Game.advantage = 0` (`< 1`). -/
theorem advantage_treeKEMPCS_ideal_eq_zero (m : ℕ) (A : Distinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (treeKEMPCSRealGame idealTreeKeyGen idealTreeEncaps m (fun s _ => s) A n))
      (ProbComp.eval (treeKEMPCSIdealGame idealTreeKeyGen idealTreeEncaps m (fun s _ => s) A n)) =
      0 := by
  suffices ProbComp.eval (treeKEMPCSRealGame idealTreeKeyGen idealTreeEncaps m (fun s _ => s) A n) =
      ProbComp.eval (treeKEMPCSIdealGame idealTreeKeyGen idealTreeEncaps m (fun s _ => s) A n) by
    rw [this, Game.advantage_self]
  simp only [treeKEMPCSRealGame, treeKEMPCSIdealGame, treeKEMHybridGame, Bool.false_eq_true,
    ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList]
  simp_rw [eval_sampleCopathEncryptions_ideal n _ m]
  pmf_swap

/-- Key-recovery experiment for a broken TreeKEM `Update` that reuses compromised `leaked` instead
of sampling fresh leaf entropy: hands `(leaked, copathCts)` to `A` and tests equality with the next
epoch's commit secret `kdf leaked [true, false]`. -/
noncomputable def noRekeyRecoveryExperiment (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (kdf : List Bool → List Bool → List Bool)
    (A : List Bool → List (List Bool) → ProbComp (List Bool)) (n : ℕ) : Experiment := do
  let leaked ← BitString.sampleList n
  let cts ← sampleCopathEncryptions keyGen encaps n leaked m 0
  let guess ← A leaked cts
  return decide (guess = kdf leaked [true, false])

/-- Explicit key-recovery attacker against a non-rekeying TreeKEM `Update`. -/
def noRekeyRecoveryAttacker (kdf : List Bool → List Bool → List Bool) :
    List Bool → List (List Bool) → ProbComp (List Bool) :=
  fun leaked _ => pure (kdf leaked [true, false])

/-- **Negative attack witness 1 (`Game.advantage = 1` key recovery)**: when `Update` fails to
re-key with fresh entropy (reusing compromised `leaked`), `noRekeyRecoveryAttacker kdf` recovers
the next epoch's exact commit secret in `noRekeyRecoveryExperiment` with advantage `1`. -/
theorem brokenNoRekey_recovery_advantage_eq_one (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (kdf : List Bool → List Bool → List Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (noRekeyRecoveryExperiment m keyGen encaps kdf
        (noRekeyRecoveryAttacker kdf) n))
      (PMF.pure false) = 1 := by
  have heq : ProbComp.eval (noRekeyRecoveryExperiment m keyGen encaps kdf
      (noRekeyRecoveryAttacker kdf) n) = PMF.pure true := by
    simp only [noRekeyRecoveryExperiment, noRekeyRecoveryAttacker, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, decide_true, PMF.bind_const]
  rw [heq, Game.advantage_pure_false, Game.succProbability]
  simp

/-- Broken static copath KEM outputting empty keys (no KEM IND-CPA security). -/
def brokenTreeKeyGen (_n : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])

/-- Broken static copath KEM encapsulation outputting the all-zero `n`-bit key. -/
def brokenTreeEncaps (n : ℕ) (_pk : List Bool) : ProbComp (List Bool × List Bool) :=
  pure (List.replicate n false, [])

/-- Uniform strict PPT attacker breaking `treeKEMPCSRealGame 1` on static copath KEM keys for any
polynomial-time `kdf`: recovers `freshLeaf` from the zero-masked copath ciphertext and recomputes
`kdf freshLeaf [true, false]`. -/
def brokenTreeKEMPCSAttacker (kdf : List Bool → List Bool → List Bool) : Distinguisher :=
  fun n view =>
    let rest := dropDelimited view
    let maskedLeaf := dropDelimited (dropDelimited (undelimit (undelimit rest)))
    let leaf := BitString.listXor n [List.replicate n false, maskedLeaf]
    pure (kdf leaf [true, false] == dropDelimited rest)

/-- `brokenTreeKEMPCSAttacker kdf` is uniform strict PPT whenever `kdf` is polynomial time. -/
theorem isPPT_brokenTreeKEMPCSAttacker {kdf : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPT encBool (brokenTreeKEMPCSAttacker kdf) := by
  realize_ppt [brokenTreeKEMPCSAttacker]

/-- Exact advantage `1 - (2 ^ n)⁻¹` of `brokenTreeKEMPCSAttacker kdf` on `treeKEMPCSRealGame 1` for
any length-preserving `kdf`. -/
theorem advantage_treeKEMPCS_staticKEM_eq {kdf : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = 2 → (kdf key query).length = key.length) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (treeKEMPCSRealGame brokenTreeKeyGen brokenTreeEncaps 1 kdf
        (brokenTreeKEMPCSAttacker kdf) n))
      (ProbComp.eval (treeKEMPCSIdealGame brokenTreeKeyGen brokenTreeEncaps 1 kdf
        (brokenTreeKEMPCSAttacker kdf) n)) = 1 - (2 ^ n : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (treeKEMPCSRealGame brokenTreeKeyGen brokenTreeEncaps 1 kdf
      (brokenTreeKEMPCSAttacker kdf) n) = PMF.pure true := by
    simp only [treeKEMPCSRealGame, treeKEMHybridGame, sampleCopathEncryptions, copathEntry,
      brokenTreeKeyGen, brokenTreeEncaps, brokenTreeKEMPCSAttacker, encTreeKEMPCSView,
      encProd_apply, encBits_apply, encList_cons, encList_nil, undelimit_delimit_append,
      dropDelimited_delimit_append, Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun f hf => ?_).trans
      (PMF.bind_const _ _)
    rw [BitString.listXor_pair_self_left_of_length _
      (BitString.length_of_mem_support_uniformList hf), beq_self_eq_true]
  have hlaw : ProbComp.eval (treeKEMPCSIdealGame brokenTreeKeyGen brokenTreeEncaps 1 kdf
      (brokenTreeKEMPCSAttacker kdf) n) = (BitString.uniformList n).bind fun fresh =>
        (BitString.uniformList n).bind fun x =>
          PMF.pure (decide (x = kdf fresh [true, false])) := by
    simp only [treeKEMPCSIdealGame, treeKEMHybridGame, sampleCopathEncryptions, copathEntry,
      brokenTreeKeyGen, brokenTreeEncaps, brokenTreeKEMPCSAttacker, encTreeKEMPCSView,
      encProd_apply, encBits_apply, encList_cons, encList_nil, undelimit_delimit_append,
      dropDelimited_delimit_append, Nat.not_lt_zero, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
    rw [BitString.listXor_pair_self_left_of_length _
      (BitString.length_of_mem_support_uniformList hf)]
    refine congrArg _ (funext fun x => congrArg PMF.pure ?_)
    by_cases h : x = kdf f [true, false]
    · subst h
      simp
    · simp [h, Ne.symm h]
  rw [hreal, hlaw, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability,
    PMF.bind_apply]
  have hcongr (f : List Bool) :
      (BitString.uniformList n) f * ((BitString.uniformList n).bind fun x =>
        PMF.pure (decide (x = kdf f [true, false]))) true =
      (BitString.uniformList n) f * (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
    by_cases hf : f ∈ (BitString.uniformList n).support
    · rw [PMF.bind_apply, tsum_eq_single (kdf f [true, false]) (fun x hx => by simp [hx])]
      have hkf : (kdf f [true, false]).length = n := by
        simpa [BitString.length_of_mem_support_uniformList hf] using hlen f [true, false] rfl
      simp [BitString.uniformList_apply, hkf]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hf, zero_mul, zero_mul]
  simp_rw [hcongr]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_coe]

/-- **Negative attack witness 2 (direct refutation of `treeKEMPCSRealGame`)**: with static copath
KEM keys (`brokenTreeKeyGen`, `brokenTreeEncaps`), `treeKEMPCSRealGame 1` is NOT indistinguishable
from `treeKEMPCSIdealGame 1` for any polynomial-time length-preserving `kdf`, because
`brokenTreeKEMPCSAttacker kdf` achieves advantage `1 - (2 ^ n : ℝ≥0)⁻¹ ≥ 1 / 2` for `n ≥ 1`. -/
theorem not_treeKEMPCS_staticKEM {kdf : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = 2 → (kdf key query).length = key.length) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (treeKEMPCSRealGame brokenTreeKeyGen brokenTreeEncaps 1 kdf A n))
      (fun A n => ProbComp.eval (treeKEMPCSIdealGame brokenTreeKeyGen brokenTreeEncaps 1 kdf A n))
      (IsPPT encBool) := fun hsec => by
  have hlim : Filter.Tendsto (fun n => 1 - (2 ^ n : ℝ≥0)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul, advantage_treeKEMPCS_staticKEM_eq hlen] using
      hsec (brokenTreeKEMPCSAttacker kdf) (isPPT_brokenTreeKEMPCSAttacker hkdf) 0
  have hge : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤ 1 - (2 ^ n : ℝ≥0)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hinv : (2 ^ n : ℝ≥0)⁻¹ ≤ (1 / 2 : ℝ≥0) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_self_pow (by omega : n ≠ 0) 2)
    exact le_tsub_of_add_le_right ((add_le_add le_rfl hinv).trans_eq (by norm_num))
  have hle0 : (1 / 2 : ℝ≥0) ≤ 0 := ge_of_tendsto hlim hge
  norm_num at hle0

/-- Broken `Remove` blanking ONLY `leafPos removedLeaf` (omitting direct-path blanking). -/
def brokenNoBlankRemove {h : ℕ} {PK SK Secret : Type} (tree : RatchetTree h PK SK Secret)
    (removedLeaf : LeafIndex h) : RatchetTree h PK SK Secret :=
  ⟨fun p => if p = leafPos removedLeaf then TreeNode.blank else tree.node p⟩

/-- **Negative attack witness 3 (`brokenNoBlankRemove`, `Game.advantage = 1`)**: in a height-`2`
tree where leaf `0`'s parent `(1, 0)` is populated, `brokenNoBlankRemove` leaves `(1, 0)` in
leaf `2`'s copath resolution, so leaf `0` recovers leaf `2`'s commit secret with advantage `1`. -/
theorem brokenNoBlankRemove_recovery_advantage_eq_one {PK SK CT Secret : Type} [DecidableEq Secret]
    {S : TreeKEMScheme PK SK CT Secret} (hS : S.Correct)
    {tree : RatchetTree 2 PK SK Secret} (hinv : TreeInvariant S tree)
    (hparentPop : (tree.node (directNode ⟨0, by decide⟩ 1 (by decide))).isBlank = false)
    (s0 : Secret) :
    let removedLeaf : LeafIndex 2 := ⟨0, by decide⟩
    let updater : LeafIndex 2 := ⟨2, by decide⟩
    let brokenTree := brokenNoBlankRemove tree removedLeaf
    let exp : Experiment := do
      let (_, commit) ← treeKEMCreateCommit S brokenTree updater s0
      return decide (treeKEMProcessCommit S brokenTree removedLeaf commit.updatePath =
        some commit.commitSecret)
    Game.advantage (ProbComp.eval exp) (PMF.pure false) = 1 := by
  intro removedLeaf updater brokenTree exp
  have hinvBroken : TreeInvariant S brokenTree := ⟨fun p kp hkp => by
    simp only [brokenTree, brokenNoBlankRemove] at hkp
    split_ifs at hkp
    · simp [TreeNode.blank] at hkp
    · exact hinv.keyPairConsistent p kp hkp⟩
  have hne : updater ≠ removedLeaf := by decide
  have hparPos : copathNode updater (lcaLevel updater removedLeaf) (lcaLevel_lt hne) =
      directNode removedLeaf 1 (by decide) := by
    rw [← directNode_eq_copathNode_lcaLevel hne]
    ext <;> simp [updater, removedLeaf, lcaLevel, lcaLevelAux]
  have hresMem : directNode removedLeaf 1 (by decide) ∈ resolution brokenTree
      (copathNode updater (lcaLevel updater removedLeaf) (lcaLevel_lt hne)) := by
    have hnotLeaf : directNode removedLeaf 1 (by decide) ≠ leafPos removedLeaf := fun h => by
      simpa using congrArg NodePos.level h
    have hpop : (brokenTree.node (directNode removedLeaf 1 (by decide))).isBlank = false := by
      simpa [brokenTree, brokenNoBlankRemove, hnotLeaf] using hparentPop
    rw [hparPos]
    simp only [resolution, resolutionAux, directNode_level, hpop, Bool.false_eq_true, ↓reduceIte,
      List.mem_singleton]
  have heq : ProbComp.eval exp = PMF.pure true := by
    simp only [exp, ProbComp.eval_bind, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
      (PMF.bind_const _ _)
    simp [(processCommit_of_mem_resolution hS hinvBroken hne s0 hresMem
      (isAncestor_directNode_leafPos removedLeaf 1 (by decide)) hx).1]
  rw [heq, Game.advantage_pure_false, Game.succProbability]
  simp

end Cslib.Crypto.Protocols.Messaging.TreeKEM
