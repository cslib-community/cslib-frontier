/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.TreeEval.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Computability.Language
public import Mathlib.Data.Fin.VecNotation

/-!
# Balanced Boolean formula evaluation

The problem BFE of Allender and Koucký: the true balanced formulas
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, pp. 7–8]. A formula of depth `d` is a
complete binary tree of depth `d` whose `2 ^ d - 1` internal nodes carry a connective, AND, OR or
XOR, and whose `2 ^ d` leaves carry a bit. Its word lists the labels of the internal nodes and then
the bits of the leaves from left to right. The labels come in the order of the source
(`labelOrder`): the root for depth `1`, and for depth `d ≥ 2` first the top subtree of depth
`⌈d / 2⌉` and then the subtrees of depth `⌊d / 2⌋` hanging below it, from left to right, each of
them in this order again.

The source reads the formulas over an alphabet of five letters, two bits and three connectives, and
allows any binary encoding of it. Here a letter is three bits: `000` and `100` for the bits `0` and
`1`, and `010`, `110` and `001` for AND, OR and XOR (first bit first). The language is total: a bit
string that is not the word of a formula is not a member. Formulas of depth `0`, a single bit, are
included.

The value of a formula is that of a Tree Evaluation instance with values of one bit
(`Cslib.TreeEval.Tree`).

## Main definitions

* `Cslib.Complexity.BalancedFormula.Connective`: AND, OR and XOR.
* `Cslib.Complexity.BalancedFormula.paths`, `labelOrder`: the leaves from left to right, and the
  internal nodes in the order of the source.
* `Cslib.Complexity.BalancedFormula.tree`, `value`: the formula as a Tree Evaluation instance, and
  its value.
* `Cslib.Complexity.BalancedFormula.word`: the word of a formula.
* `Cslib.Complexity.balancedFormulaEvaluation`: the language BFE.

## Main results

* `Cslib.Complexity.BalancedFormula.value_add`: a formula is evaluated by evaluating the subtrees
  at some depth first.
* `Cslib.Complexity.BalancedFormula.eq_word_iff`: a bit string is the word of a formula exactly
  when it has the right length and every node has its letter at its position.
* `Cslib.Complexity.BalancedFormula.word_mem_iff`: the word of a formula is a member exactly when
  the formula is true.

## References

* [E. Allender and M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
-/

public section

namespace Cslib.Complexity

namespace BalancedFormula

/-- The connectives of balanced formulas. -/
inductive Connective
  /-- Conjunction. -/
  | and
  /-- Disjunction. -/
  | or
  /-- Exclusive or. -/
  | xor

namespace Connective

/-- The function of a connective. -/
@[expose] def eval : Connective → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .xor, a, b => a ^^ b

/-- The letter of three bits writing a connective. -/
@[expose] def code : Connective → BitString 3
  | .and => ![false, true, false]
  | .or => ![true, true, false]
  | .xor => ![false, false, true]

/-- A letter determines its connective. -/
theorem code_injective : Function.Injective code := fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end Connective

/-- The letter of three bits writing the bit of a leaf: `000` or `100`. -/
@[expose] def bitLetter (b : Bool) : BitString 3 := ![b, false, false]

/-! ### The nodes of a complete binary tree -/

/-- The paths of length `d` from the root of a binary tree, from left to right; `false` is the left
child. -/
@[expose] def paths : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (paths d).map (false :: ·) ++ (paths d).map (true :: ·)

/-- The paths to the internal nodes of a complete binary tree of depth `d`, in the order of
[AllenderKoucky2010, Section 2.2]: the root for depth `1`, and for depth `d ≥ 2` first the nodes
of the top subtree of depth `⌈d / 2⌉` and then those of the subtrees of depth `⌊d / 2⌋` below it,
from left to right. -/
@[expose] def labelOrder : ℕ → List (List Bool)
  | 0 => []
  | 1 => [[]]
  | d + 2 =>
    labelOrder ((d + 3) / 2) ++
      (paths ((d + 3) / 2)).flatMap fun u => (labelOrder ((d + 2) / 2)).map (u ++ ·)
termination_by d => d

/-- The paths of length `d` are the lists of `d` directions. -/
theorem mem_paths {d : ℕ} {p : List Bool} : p ∈ paths d ↔ p.length = d := by
  induction d generalizing p with
  | zero => simp [paths]
  | succ d ih =>
    cases p with
    | nil => simp [paths]
    | cons b p => cases b <;> simp [paths, ih]

/-- No path is listed twice. -/
theorem nodup_paths (d : ℕ) : (paths d).Nodup := by
  induction d with
  | zero => simp [paths]
  | succ d ih =>
    refine (ih.map List.cons_injective).append (ih.map List.cons_injective) fun p hp hq => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, -, h⟩ := List.mem_map.1 hq
    cases h

/-- There are `2 ^ d` paths of length `d`. -/
@[simp] theorem length_paths (d : ℕ) : (paths d).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [paths, List.length_append, List.length_map, ih, pow_succ]
    omega

/-- The internal nodes of a tree of depth `d` are the paths of length below `d`. -/
theorem mem_labelOrder {d : ℕ} {p : List Bool} : p ∈ labelOrder d ↔ p.length < d := by
  induction d using labelOrder.induct generalizing p with
  | case1 => simp [labelOrder]
  | case2 => simp [labelOrder]
  | case3 e htop hbot =>
    have hsum : (e + 3) / 2 + (e + 2) / 2 = e + 2 := by omega
    rw [labelOrder, List.mem_append, htop, List.mem_flatMap]
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · omega
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
        rw [mem_paths] at hu
        rw [hbot] at hv
        rw [List.length_append]
        omega
    · intro h
      by_cases hp : p.length < (e + 3) / 2
      · exact .inl hp
      refine .inr ⟨p.take ((e + 3) / 2), mem_paths.2 (by rw [List.length_take]; omega),
        List.mem_map.2 ⟨p.drop ((e + 3) / 2), hbot.2 ?_, List.take_append_drop _ _⟩⟩
      rw [List.length_drop]
      omega

/-- No internal node is listed twice. -/
theorem nodup_labelOrder (d : ℕ) : (labelOrder d).Nodup := by
  induction d using labelOrder.induct with
  | case1 => simp [labelOrder]
  | case2 => simp [labelOrder]
  | case3 e htop hbot =>
    rw [labelOrder]
    refine htop.append (List.nodup_flatMap.2
      ⟨fun u _ => hbot.map (List.append_right_injective u), ?_⟩) fun p hp hq => ?_
    · refine (nodup_paths _).imp_of_mem fun {u v} hu hv huv p hp hq => ?_
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, -, h⟩ := List.mem_map.1 hq
      exact huv (List.append_inj h (by rw [mem_paths.1 hu, mem_paths.1 hv])).1.symm
    · obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 hq
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
      rw [mem_labelOrder, List.length_append, mem_paths.1 hu] at hp
      omega

/-- A tree of depth `d` has `2 ^ d - 1` internal nodes. -/
theorem length_labelOrder (d : ℕ) : (labelOrder d).length + 1 = 2 ^ d := by
  induction d using labelOrder.induct with
  | case1 => simp [labelOrder]
  | case2 => simp [labelOrder]
  | case3 e htop hbot =>
    have h : 2 ^ ((e + 3) / 2) * ((labelOrder ((e + 2) / 2)).length + 1) = 2 ^ (e + 2) := by
      rw [hbot, ← pow_add, show (e + 3) / 2 + (e + 2) / 2 = e + 2 by omega]
    rw [labelOrder, ← h]
    simp only [List.length_append, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat, length_paths]
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-! ### The value of a formula -/

/-- The balanced formula of depth `d` with the connective `op p` at the internal node `p` and the
bit `leaf p` at the leaf `p`, as a Tree Evaluation instance with values of one bit. -/
@[expose] def tree : (d : ℕ) → (List Bool → Connective) → (List Bool → Bool) → TreeEval.Tree 1 d
  | 0, _, leaf => .leaf fun _ => leaf []
  | d + 1, op, leaf =>
    .node (fun a b _ => (op []).eval (a 0) (b 0))
      (tree d (fun p => op (false :: p)) fun p => leaf (false :: p))
      (tree d (fun p => op (true :: p)) fun p => leaf (true :: p))

/-- The value of the balanced formula of depth `d` with the connectives `op` and the bits `leaf`. -/
@[expose] def value (d : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) : Bool :=
  (tree d op leaf).eval 0

/-- A formula of depth `0` has the value of its leaf. -/
@[simp] theorem value_zero (op : List Bool → Connective) (leaf : List Bool → Bool) :
    value 0 op leaf = leaf [] :=
  rfl

/-- The value of a formula applies the connective of the root to the values of its two halves. -/
@[simp] theorem value_succ (d : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) :
    value (d + 1) op leaf =
      (op []).eval (value d (fun p => op (false :: p)) fun p => leaf (false :: p))
        (value d (fun p => op (true :: p)) fun p => leaf (true :: p)) :=
  rfl

/-- The value depends only on the connectives of the internal nodes and the bits of the leaves. -/
theorem value_congr {d : ℕ} {op op' : List Bool → Connective} {leaf leaf' : List Bool → Bool}
    (hop : ∀ p : List Bool, p.length < d → op p = op' p)
    (hleaf : ∀ p : List Bool, p.length = d → leaf p = leaf' p) :
    value d op leaf = value d op' leaf' := by
  induction d generalizing op op' leaf leaf' with
  | zero => exact hleaf [] rfl
  | succ d ih =>
    have h (b : Bool) : value d (fun p => op (b :: p)) (fun p => leaf (b :: p)) =
        value d (fun p => op' (b :: p)) fun p => leaf' (b :: p) :=
      ih (fun p hp => hop _ (Nat.succ_lt_succ hp)) fun p hp => hleaf _ (congrArg Nat.succ hp)
    rw [value_succ, value_succ, hop [] (Nat.zero_lt_succ _), h false, h true]

/-- **Evaluating in two stages.** A formula of depth `h + s` has the value of the formula of depth
`h` whose leaf `u` carries the value of the subtree of depth `s` below `u`. -/
theorem value_add (h s : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) :
    value (h + s) op leaf =
      value h op fun u => value s (fun p => op (u ++ p)) fun p => leaf (u ++ p) := by
  induction h generalizing op leaf with
  | zero =>
    rw [Nat.zero_add, value_zero]
    rfl
  | succ h ih =>
    rw [show h + 1 + s = h + s + 1 by omega, value_succ, value_succ, ih, ih]
    rfl

/-! ### The word of a formula -/

/-- **The word of a balanced formula**: the letters of the connectives of the internal nodes in the
order `labelOrder`, followed by the letters of the bits of the leaves from left to right. -/
@[expose] def word (d : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) : List Bool :=
  ((labelOrder d).map (fun p => (op p).code) ++ (paths d).map fun p => bitLetter (leaf p)).flatMap
    List.ofFn

/-- The word of a formula of depth `d` has `2 ^ (d + 1) - 1` letters of three bits. -/
@[simp] theorem length_word (d : ℕ) (op : List Bool → Connective) (leaf : List Bool → Bool) :
    (word d op leaf).length = (2 ^ (d + 1) - 1) * 3 := by
  rw [word, List.length_flatMap]
  simp only [List.length_ofFn, List.map_const', List.sum_replicate_nat, List.length_append,
    List.length_map, length_paths]
  have := length_labelOrder d
  rw [pow_succ]
  congr 1
  omega

/-- The letter of an internal node in the word of a formula. -/
theorem listBlock_word_label {d : ℕ} (op : List Bool → Connective) (leaf : List Bool → Bool)
    {p : List Bool} (hp : p ∈ labelOrder d) :
    BitString.listBlock 3 (word d op leaf) ((labelOrder d).idxOf p) = List.ofFn (op p).code := by
  have h : (labelOrder d).idxOf p < (labelOrder d).length := List.idxOf_lt_length_iff.2 hp
  rw [word, BitString.listBlock_flatMap List.ofFn (fun _ => List.length_ofFn) _ _
      (by rw [List.length_append, List.length_map]; omega),
    List.getElem_append_left (by rwa [List.length_map]), List.getElem_map, List.getElem_idxOf]

/-- The letter of a leaf in the word of a formula. -/
theorem listBlock_word_leaf {d : ℕ} (op : List Bool → Connective) (leaf : List Bool → Bool)
    {u : List Bool} (hu : u ∈ paths d) :
    BitString.listBlock 3 (word d op leaf) (2 ^ d - 1 + (paths d).idxOf u) =
      List.ofFn (bitLetter (leaf u)) := by
  have h : (paths d).idxOf u < (paths d).length := List.idxOf_lt_length_iff.2 hu
  have hl : (labelOrder d).length = 2 ^ d - 1 := by
    have := length_labelOrder d
    omega
  rw [word, BitString.listBlock_flatMap List.ofFn (fun _ => List.length_ofFn) _ _
      (by rw [List.length_append, List.length_map, List.length_map]; omega),
    List.getElem_append_right (by rw [List.length_map]; omega), List.getElem_map]
  simp only [List.length_map, hl, Nat.add_sub_cancel_left, List.getElem_idxOf]

/-- **Recognizing the word of a formula**: a bit string is the word of a formula exactly when it
has the right length, the letter of every internal node at the position of the node in
`labelOrder`, and the letter of every leaf at its position after these. -/
theorem eq_word_iff {d : ℕ} {op : List Bool → Connective} {leaf : List Bool → Bool}
    {z : List Bool} :
    z = word d op leaf ↔ z.length = (2 ^ (d + 1) - 1) * 3 ∧
      (∀ p ∈ labelOrder d,
        BitString.listBlock 3 z ((labelOrder d).idxOf p) = List.ofFn (op p).code) ∧
      ∀ u ∈ paths d, BitString.listBlock 3 z (2 ^ d - 1 + (paths d).idxOf u) =
        List.ofFn (bitLetter (leaf u)) := by
  refine ⟨fun h => h ▸ ⟨length_word .., fun p hp => listBlock_word_label op leaf hp,
    fun u hu => listBlock_word_leaf op leaf hu⟩, fun ⟨hlen, hlabel, hleaf⟩ => ?_⟩
  have hblock (k : ℕ) (hk : k < 2 ^ (d + 1) - 1) :
      BitString.listBlock 3 z k = BitString.listBlock 3 (word d op leaf) k := by
    have hl : (labelOrder d).length = 2 ^ d - 1 := by
      have := length_labelOrder d
      omega
    rw [pow_succ] at hk
    by_cases h : k < 2 ^ d - 1
    · have hk' : k < (labelOrder d).length := by omega
      have hidx := (nodup_labelOrder d).idxOf_getElem k hk'
      have hp := List.getElem_mem hk'
      have h₁ := hlabel _ hp
      have h₂ := listBlock_word_label op leaf hp
      rw [hidx] at h₁ h₂
      rw [h₁, h₂]
    · have hk' : k - (2 ^ d - 1) < (paths d).length := by
        rw [length_paths]
        omega
      have hidx := (nodup_paths d).idxOf_getElem _ hk'
      have hu := List.getElem_mem hk'
      have h₁ := hleaf _ hu
      have h₂ := listBlock_word_leaf op leaf hu
      rw [hidx, show 2 ^ d - 1 + (k - (2 ^ d - 1)) = k by omega] at h₁ h₂
      rw [h₁, h₂]
  refine List.ext_getElem (by rw [hlen, length_word]) fun n h₁ h₂ => ?_
  have key (y : List Bool) (hy : n < y.length) :
      (BitString.listBlock 3 y (n / 3))[n % 3]? = some y[n] := by
    rw [BitString.listBlock, List.getElem?_take_of_lt (Nat.mod_lt _ (by omega)),
      List.getElem?_drop, Nat.div_add_mod', List.getElem?_eq_getElem hy]
  have h := congrArg (·[n % 3]?) (hblock (n / 3) (Nat.div_lt_of_lt_mul (by omega)))
  exact Option.some.inj ((key z h₁).symm.trans (h.trans (key _ h₂)))

private theorem depth_eq_of_length {d e : ℕ}
    (h : (2 ^ (d + 1) - 1) * 3 = (2 ^ (e + 1) - 1) * 3) : d = e := by
  have hd := Nat.one_le_two_pow (n := d + 1)
  have he := Nat.one_le_two_pow (n := e + 1)
  have : 2 ^ (d + 1) = 2 ^ (e + 1) := by omega
  exact Nat.succ.inj (Nat.pow_right_injective le_rfl this)

end BalancedFormula

open BalancedFormula

/-- **Balanced Boolean formula evaluation**, BFE [AllenderKoucky2010, Section 2.2]: the words of
the balanced formulas over AND, OR and XOR that are true. -/
def balancedFormulaEvaluation : Language Bool :=
  {w | ∃ d op leaf, w = word d op leaf ∧ value d op leaf = true}

/-- The members of BFE have the lengths of words of formulas. -/
theorem exists_length_of_mem_balancedFormulaEvaluation {z : List Bool}
    (h : z ∈ balancedFormulaEvaluation) : ∃ d, z.length = (2 ^ (d + 1) - 1) * 3 := by
  obtain ⟨d, op, leaf, rfl, -⟩ := h
  exact ⟨d, length_word ..⟩

/-- At the length of the words of depth `d`, the members of BFE are the true formulas of depth
`d`. -/
theorem mem_balancedFormulaEvaluation_iff {d : ℕ} {z : List Bool}
    (h : z.length = (2 ^ (d + 1) - 1) * 3) :
    z ∈ balancedFormulaEvaluation ↔ ∃ op leaf, z = word d op leaf ∧ value d op leaf = true := by
  refine ⟨fun ⟨e, op, leaf, hz, hv⟩ => ?_, fun ⟨op, leaf, hz, hv⟩ => ⟨d, op, leaf, hz, hv⟩⟩
  obtain rfl : d = e := depth_eq_of_length (by rw [← h, hz, length_word])
  exact ⟨op, leaf, hz, hv⟩

/-- The word of a formula is a member of BFE exactly when the formula is true. -/
theorem BalancedFormula.word_mem_iff {d : ℕ} {op : List Bool → Connective}
    {leaf : List Bool → Bool} :
    word d op leaf ∈ balancedFormulaEvaluation ↔ value d op leaf = true := by
  rw [mem_balancedFormulaEvaluation_iff (length_word ..)]
  refine ⟨fun ⟨op', leaf', h, hv⟩ => ?_, fun h => ⟨op, leaf, rfl, h⟩⟩
  obtain ⟨-, hlabel, hleaf⟩ := eq_word_iff.1 h
  rw [← hv]
  refine value_congr (fun p hp => ?_) fun u hu => ?_
  · have hp' := mem_labelOrder.2 hp
    exact Connective.code_injective (List.ofFn_injective
      ((listBlock_word_label op leaf hp').symm.trans (hlabel p hp')))
  · have hu' := mem_paths.2 hu
    exact congrFun (List.ofFn_injective
      ((listBlock_word_leaf op leaf hu').symm.trans (hleaf u hu'))) 0

end Cslib.Complexity
