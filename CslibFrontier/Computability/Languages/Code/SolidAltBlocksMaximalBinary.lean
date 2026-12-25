/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SolidAltBlocksMaximal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Maximal solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` (Theorem 11.9)

Theorem 11.8 (`SolidAltBlocksMaximal.lean`) describes the solid codes `C ⊆ 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`
that cannot be extended inside `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`, by five types `O`, `FF`, `II`, `IF`, `FI` of
the sets `N_k` and the maps `f`, `g` of Lemma 11.1. Theorem 11.9 of Jürgensen and Konstantinidis
[JurgensenKonstantinidis1997, §11, pp. 593–594] describes the solid codes `C` in this set that
are maximal among all solid codes over `X = {0, 1}`: `C` is of one of the five types and, except
for type `O`, `f₁` and `g₁` satisfy the following conditions, where for `(j, i) ∈ N₁`

  `G_i = {l | (l, i) ∈ N₁, f₁(l, i) > i}` and `F_j = {l | (j, l) ∈ N₁, g₁(j, l) > j}`:

* `f₁(j, i)` depends only on `j` and is increasing in `j`; `g₁(j, i)` depends only on `i` and is
  increasing in `i`;
* type `FF`: `g₁(j, i) = min G_i` if `G_i ≠ ∅` and `g₁(j, i) = m` otherwise, and
  `f₁(j, i) ≤ n`, `g₁(j, i) ≤ m` (where `a^n b^m` is the word of `C` in `0⁺1⁺`);
* type `II`: `g₁(j, i) = min G_i`, and `f₁(l, i)`, `g₁(j, l)` tend to `∞` as `l → ∞`;
* type `IF` with `N₁ = {1, …, m - 1} × ℕ`: `f₁(j, i) = min F_j`, `g₁(j, i) ≤ m`, and
  `g₁(j, l) → m` as `l → ∞`;
* type `FI` with `N₁ = ℕ × {1, …, n - 1}`: `g₁(j, i) = min G_i`, `f₁(j, i) ≤ n`, and
  `f₁(l, i) → n` as `l → ∞`.

Moreover, these conditions imply `Sol(N, f, g)`. Here this is formalized for distinct letters
`a`, `b` (the source's `0`, `1`) that are the only letters of the alphabet
(`∀ c, c = a ∨ c = b`). "Increasing" is read as non-decreasing (the strict reading fails, for
instance, for type `II` with `f₁(j, i) = ⌈j / 2⌉` and `g₁(j, i) = 2i + 1`), and
"`g₁(j, i) = min G_i`" is `IsLeast G_i (g₁(j, i))`. The source also says that `f₁` and `g₁`
"determine each other uniquely"; this is what the formulas for `min G_i` and `min F_j` express.

The chapter gives no proof (it refers to [55]); **the proofs in this file are original**. Their
core is the Galois-type condition `x₁ < g₁(y) ↔ f₁(x) ≤ y₂` for all `x, y ∈ N₁`, one direction
of which is `Sol`:

* if the condition fails, or if a bound `f₁ ≤ n`, `g₁ ≤ m` of the finite types fails, then a
  word `a^A b^p a^q b^r a^s b^B` with six blocks can be added to `C`
  (`isSolid_insert_sixBlocks`);
* conversely, under these conditions every word over `{a, b}` that is not in `C` either has
  fewer than six blocks and is handled by Theorem 11.8, or has an infix in `C` or overlaps a word
  of `C`, which is shown by a chain argument along its blocks.

## Main definitions

* `Cslib.Language.ShapeMapsMonotone`: the monotonicity conditions on `f₁`, `g₁`.
* `Cslib.Language.NonExtendableType.MaximalHolds`: the further conditions of each type.

## Main results

* `Cslib.Language.maximal_isSolid_iff_of_subset_twoOrFourBlocks`: Theorem 11.9.
* `Cslib.Language.NonExtendableType.solidityCondition_of_maximalHolds`: the conditions of
  Theorem 11.9 imply `Sol(N, f, g)` (the last paragraph of Theorem 11.9).
* `Cslib.Language.NonExtendableType.maximalHolds_of_maximal`: the conditions of Theorem 11.9
  for a maximal solid code with given `f`, `g`.
* `Cslib.Language.isSolid_insert_sixBlocks`: when a word with six blocks can be added to a solid
  code in `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open List

variable {α : Type*}

open Filter in
/-- The monotonicity clauses of [JurgensenKonstantinidis1997, Theorem 11.9(2), p. 593]:
`f₁(j, i)` is independent of `i` and increasing with `j`, and `g₁(j, i)` is independent of `j`
and increasing with `i`, on the shapes `(j, i) ∈ N₁` (a shape is the pair `x` with `x 0 = j`,
`x 1 = i`). "Increasing" is read as non-decreasing. -/
def ShapeMapsMonotone (N : (k : ℕ) → Set (Fin (2 * k) → ℕ))
    (f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ) : Prop :=
  (∀ x ∈ N 1, ∀ y ∈ N 1, x 0 ≤ y 0 → f 1 x ≤ f 1 y) ∧
    ∀ x ∈ N 1, ∀ y ∈ N 1, x 1 ≤ y 1 → g 1 x ≤ g 1 y

open Filter Topology in
/-- The conditions on `(N, f, g)` of [JurgensenKonstantinidis1997, Theorem 11.9, pp. 593–594]
for each type, beyond those of Theorem 11.8 (`NonExtendableType.Holds`). Type `O` has no further
condition; for the other types, `f₁` and `g₁` satisfy `ShapeMapsMonotone` and the properties
(2a)–(2d), where, for `(j, i) ∈ N₁`,

  `G_i = {l | (l, i) ∈ N₁, f₁(l, i) > i}` and `F_j = {l | (j, l) ∈ N₁, g₁(j, l) > j}`.

"`g₁(j, i) = min G_i`" is `IsLeast G_i (g₁(j, i))`, which includes `G_i ≠ ∅`. The source also
says that `f₁` and `g₁` "determine each other uniquely"; this is what the formulas for
`min G_i` and `min F_j` express, and it is not a separate condition here. -/
def NonExtendableType.MaximalHolds (N : (k : ℕ) → Set (Fin (2 * k) → ℕ))
    (f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ) : NonExtendableType → Prop
  | .O => True
  | .FF => ShapeMapsMonotone N f g ∧ ∀ x ∈ N 1,
      ({l | ![l, x 1] ∈ N 1 ∧ x 1 < f 1 ![l, x 1]}.Nonempty →
        IsLeast {l | ![l, x 1] ∈ N 1 ∧ x 1 < f 1 ![l, x 1]} (g 1 x)) ∧
      ({l | ![l, x 1] ∈ N 1 ∧ x 1 < f 1 ![l, x 1]} = ∅ → g 1 x = g 0 Fin.elim0) ∧
      f 1 x ≤ f 0 Fin.elim0 ∧ g 1 x ≤ g 0 Fin.elim0
  | .II => ShapeMapsMonotone N f g ∧
      (∀ x ∈ N 1, IsLeast {l | ![l, x 1] ∈ N 1 ∧ x 1 < f 1 ![l, x 1]} (g 1 x)) ∧
      (∀ i, 0 < i → Tendsto (fun l => f 1 ![l, i]) atTop atTop) ∧
      ∀ j, 0 < j → Tendsto (fun l => g 1 ![j, l]) atTop atTop
  | .IF => ShapeMapsMonotone N f g ∧ ∃ m, N 1 = {x | 0 < x 0 ∧ x 0 < m ∧ 0 < x 1} ∧
      (∀ x ∈ N 1, IsLeast {l | ![x 0, l] ∈ N 1 ∧ x 0 < g 1 ![x 0, l]} (f 1 x) ∧ g 1 x ≤ m) ∧
      ∀ j, 0 < j → j < m → Tendsto (fun l => g 1 ![j, l]) atTop (𝓝 m)
  | .FI => ShapeMapsMonotone N f g ∧ ∃ n, N 1 = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < n} ∧
      (∀ x ∈ N 1, IsLeast {l | ![l, x 1] ∈ N 1 ∧ x 1 < f 1 ![l, x 1]} (g 1 x) ∧ f 1 x ≤ n) ∧
      ∀ i, 0 < i → i < n → Tendsto (fun l => f 1 ![l, i]) atTop (𝓝 n)

variable {a b : α}

/-- The length of `altBlocks a b L` is the sum of the block lengths `L`. -/
theorem length_altBlocks (a b : α) (L : List ℕ) : (altBlocks a b L).length = L.sum := by
  induction L generalizing a b with
  | nil => rfl
  | cons n L ih => simp [ih]

/-- If `a^F b^{y₁} ⋯ b^G` (blocks `F :: Y ++ [G]`, all positive) is an infix of the alternating
word with blocks `W`, then `W` contains `Y` with a block `y ≥ F` before it, at an even
position, and a block `q ≥ G` after it. -/
theorem exists_eq_of_altBlocks_infix (hab : a ≠ b) {F G : ℕ} {Y W : List ℕ} (hF : 0 < F)
    (hG : 0 < G) (hY : ∀ z ∈ Y, 0 < z) (hW : ∀ z ∈ W, 0 < z)
    (h : altBlocks a b (F :: (Y ++ [G])) <:+: altBlocks a b W) :
    ∃ P y q R, W = P ++ y :: (Y ++ q :: R) ∧ Even P.length ∧ F ≤ y ∧ G ≤ q := by
  obtain ⟨L₁, q, L₂, d, Q₁, y, Q₂, c, rfl, hdq, hLQ, hQe, hcy, hX⟩ :=
    exists_of_altBlocks_infix hab
      (forall_mem_cons.2 ⟨hF, forall_mem_append.2 ⟨hY, by simpa using hG⟩⟩) hW (cons_ne_nil _ _) h
  obtain ⟨rfl, rfl⟩ := cons_eq_cons.mp hX
  obtain ⟨rfl, hd⟩ := append_inj'
    (hLQ.trans (by simp : Q₁ ++ y :: (Y ++ [G]) = (Q₁ ++ y :: Y) ++ [G])) rfl
  obtain rfl : d = G := by simpa using hd
  exact ⟨Q₁, y, q, L₂, by simp, hQe, hcy, hdq⟩

/-- If a proper suffix `u` of the alternating word with blocks `U` (of even length) is a proper
prefix of the alternating word with blocks `W`, then `U = Q₁ ++ y :: (V ++ [g])` and
`W = c :: (V ++ x :: R)` with `c ≤ y` and `g ≤ x`: `u` consists of the end `c` of the block `y`
of `U`, the blocks `V`, and the beginning `g` of the block `x` of `W`. Since `p` and `r` are
nonempty, `Q₁ ≠ []` or `c < y`, and `R ≠ []` or `g < x`. -/
theorem exists_eq_of_altBlocks_overlap (hab : a ≠ b) {U W : List ℕ} {p u r : List α}
    (hU : ∀ z ∈ U, 0 < z) (hW : ∀ z ∈ W, 0 < z) (hUe : Even U.length) (hu : u ≠ [])
    (hp : p ≠ []) (hr : r ≠ []) (hWu : u ++ r = altBlocks a b W)
    (hUu : p ++ u = altBlocks a b U) :
    ∃ Q₁ y V g c x R, U = Q₁ ++ y :: (V ++ [g]) ∧ W = c :: (V ++ x :: R) ∧
      Even Q₁.length ∧ c ≤ y ∧ g ≤ x ∧ (Q₁ ≠ [] ∨ c < y) ∧ (R ≠ [] ∨ g < x) := by
  obtain ⟨P₁, x, P₂, Q₁, y, Q₂, c, d, rfl, rfl, hQ, hc, hcy, hd, hdx, hPQ, rfl⟩ :=
    exists_border hab hW hU hu hWu hUu
  rcases eq_nil_or_concat' Q₂ with rfl | ⟨V, g, rfl⟩
  · simp [Nat.even_add_one, hQ] at hUe
  obtain ⟨rfl, hdg⟩ := append_inj' (hPQ.trans (by simp : c :: (V ++ [g]) = (c :: V) ++ [g])) rfl
  obtain rfl : d = g := by simpa using hdg
  have h₁ := congrArg length hUu
  have h₂ := congrArg length hWu
  simp only [length_append, length_altBlocks, sum_append, sum_cons, sum_nil] at h₁ h₂
  refine ⟨Q₁, y, V, d, c, x, P₂, rfl, by simp, hQ, hcy, hdx, ?_, ?_⟩
  · by_contra! h
    obtain ⟨rfl, h⟩ := h
    have := length_pos_iff.mpr hp
    simp at h₁
    omega
  · by_contra! h
    obtain ⟨rfl, h⟩ := h
    have := length_pos_iff.mpr hr
    simp at h₂
    omega

section Six

variable {A p q r s B : ℕ}

private theorem pos_six (hA : 0 < A) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hB : 0 < B) : ∀ z ∈ [A, p, q, r, s, B], 0 < z := by
  simp [*]

private theorem not_infix_two_six (hab : a ≠ b) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hW : ∀ z ∈ [A, p, q, r, s, B], 0 < z) (h2 : p < m ∧ s < n ∧ (n ≤ q → r < m)) :
    ¬ altBlocks a b [n, m] <:+: altBlocks a b [A, p, q, r, s, B] := fun h => by
  obtain ⟨P, y, q', R, hWP, hP, hny, hmq⟩ :=
    exists_eq_of_altBlocks_infix (Y := []) hab hn hm (by simp) hW h
  have hl := congrArg length hWP
  rcases P with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, P⟩⟩⟩⟩⟩ <;>
    simp [Nat.even_add_one] at hWP hP hl <;> omega

private theorem not_infix_four_six (hab : a ≠ b) {F j i G : ℕ} (hF : 0 < F) (hj : 0 < j)
    (hi : 0 < i) (hG : 0 < G) (hW : ∀ z ∈ [A, p, q, r, s, B], 0 < z)
    (h4 : (j = p → i = q → r < G) ∧ (j = r → i = s → q < F)) :
    ¬ altBlocks a b [F, j, i, G] <:+: altBlocks a b [A, p, q, r, s, B] := fun h => by
  obtain ⟨P, y, q', R, hWP, hP, hny, hmq⟩ :=
    exists_eq_of_altBlocks_infix (Y := [j, i]) hab hF hG (by simp [hj, hi]) hW h
  have hl := congrArg length hWP
  rcases P with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, P⟩⟩⟩ <;>
    simp only [cons_append, nil_append, cons.injEq, nil_eq, length_nil, length_cons, Even.zero,
      zero_add, Nat.reduceAdd, Nat.reduceEqDiff, Nat.even_iff, Nat.mod_succ, one_ne_zero,
      Nat.mod_self, Nat.right_eq_add, length_eq_zero_iff, length_append] at hWP hP hl
  rotate_right
  · omega
  · obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hWP
    exact absurd (h4.1 rfl rfl) (by omega)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hWP
    exact absurd (h4.2 rfl rfl) (by omega)

private theorem not_infix_six_le_four (hab : a ≠ b) {U : List ℕ} (hU : ∀ z ∈ U, 0 < z)
    (hUl : U.length ≤ 4) (hW : ∀ z ∈ [A, p, q, r, s, B], 0 < z) :
    ¬ altBlocks a b [A, p, q, r, s, B] <:+: altBlocks a b U := fun h => by
  obtain ⟨L₁, q, L₂, d, Q₁, y, Q₂, c, hY, -, hLQ, -, -, hX⟩ :=
    exists_of_altBlocks_infix hab hW hU (by simp) h
  have h₁ := congrArg length hY
  have h₂ := congrArg length hLQ
  have h₃ := congrArg length hX
  simp only [length_cons, length_append, length_nil] at h₁ h₂ h₃
  omega

private theorem not_overlap_two_six (hab : a ≠ b) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hW : ∀ z ∈ [A, p, q, r, s, B], 0 < z) (h2 : p < m)
    {u₁ u₂ u₃ : List α} (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ []) (h₃ : u₃ ≠ [])
    (hUu : u₁ ++ u₂ = altBlocks a b [n, m])
    (hWu : u₂ ++ u₃ = altBlocks a b [A, p, q, r, s, B]) : False := by
  obtain ⟨Q₁, y, V, g, c, x, R, hUQ, hWV, hQ, hcy, hgx, hQ', -⟩ :=
    exists_eq_of_altBlocks_overlap hab (by simp [hn, hm]) hW ⟨1, rfl⟩ h₂ h₁ h₃ hWu hUu
  have hl := congrArg length hUQ
  rcases Q₁ with _ | ⟨x₁, Q₁⟩ <;> rcases V with _ | ⟨v₁, V⟩ <;>
    simp at hUQ hWV hl hQ' <;> omega

private theorem not_overlap_four_six (hab : a ≠ b) {F j i G : ℕ} (hF : 0 < F) (hj : 0 < j)
    (hi : 0 < i) (hG : 0 < G) (hW : ∀ z ∈ [A, p, q, r, s, B], 0 < z)
    (h4 : (j = p → i = q → r < G) ∧ (A ≤ i → p < G))
    {u₁ u₂ u₃ : List α} (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ []) (h₃ : u₃ ≠ [])
    (hUu : u₁ ++ u₂ = altBlocks a b [F, j, i, G])
    (hWu : u₂ ++ u₃ = altBlocks a b [A, p, q, r, s, B]) : False := by
  obtain ⟨Q₁, y, V, g, c, x, R, hUQ, hWV, hQ, hcy, hgx, hQ', -⟩ :=
    exists_eq_of_altBlocks_overlap hab (by simp [hF, hj, hi, hG]) hW ⟨2, rfl⟩ h₂ h₁ h₃ hWu hUu
  have hl := congrArg length hUQ
  rcases Q₁ with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, Q₁⟩⟩⟩ <;>
    rcases V with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, V⟩⟩⟩ <;>
    simp [Nat.even_add_one] at hUQ hWV hl hQ hQ' <;> omega

private theorem not_overlap_six_two (hab : a ≠ b) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hW : ∀ z ∈ [A, p, q, r, s, B], 0 < z) (h2 : s < n)
    {u₁ u₂ u₃ : List α} (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ []) (h₃ : u₃ ≠ [])
    (hWu : u₁ ++ u₂ = altBlocks a b [A, p, q, r, s, B])
    (hUu : u₂ ++ u₃ = altBlocks a b [n, m]) : False := by
  obtain ⟨Q₁, y, V, g, c, x, R, hWQ, hUV, hQ, hcy, hgx, -, hR⟩ :=
    exists_eq_of_altBlocks_overlap hab hW (by simp [hn, hm]) ⟨3, rfl⟩ h₂ h₁ h₃ hUu hWu
  have hl := congrArg length hWQ
  have hl' := congrArg length hUV
  rcases Q₁ with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, Q₁⟩⟩⟩⟩⟩ <;>
    rcases V with _ | ⟨v₁, V⟩ <;>
    simp [Nat.even_add_one] at hWQ hUV hl hl' hQ
  omega

private theorem not_overlap_six_four (hab : a ≠ b) {F j i G : ℕ} (hF : 0 < F) (hj : 0 < j)
    (hi : 0 < i) (hG : 0 < G) (hW : ∀ z ∈ [A, p, q, r, s, B], 0 < z)
    (h4 : (j = r → i = s → q < F) ∧ (F ≤ s → j < B))
    {u₁ u₂ u₃ : List α} (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ []) (h₃ : u₃ ≠ [])
    (hWu : u₁ ++ u₂ = altBlocks a b [A, p, q, r, s, B])
    (hUu : u₂ ++ u₃ = altBlocks a b [F, j, i, G]) : False := by
  obtain ⟨Q₁, y, V, g, c, x, R, hWQ, hUV, hQ, hcy, hgx, -, hR⟩ :=
    exists_eq_of_altBlocks_overlap hab hW (by simp [hF, hj, hi, hG]) ⟨3, rfl⟩ h₂ h₁ h₃ hUu hWu
  have hl := congrArg length hWQ
  have hl' := congrArg length hUV
  rcases Q₁ with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, Q₁⟩⟩⟩⟩⟩ <;>
    rcases V with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, V⟩⟩⟩ <;>
    simp [Nat.even_add_one] at hWQ hUV hl hl' hQ hR <;> omega

private theorem not_overlap_six_six (hab : a ≠ b) (hW : ∀ z ∈ [A, p, q, r, s, B], 0 < z)
    (hq : q < A) (hs : s < A)
    {u₁ u₂ u₃ : List α} (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ []) (h₃ : u₃ ≠ [])
    (hWu : u₁ ++ u₂ = altBlocks a b [A, p, q, r, s, B])
    (hUu : u₂ ++ u₃ = altBlocks a b [A, p, q, r, s, B]) : False := by
  obtain ⟨Q₁, y, V, g, c, x, R, hWQ, hUV, hQ, hcy, hgx, hQ', -⟩ :=
    exists_eq_of_altBlocks_overlap hab hW hW ⟨3, rfl⟩ h₂ h₁ h₃ hUu hWu
  have hl := congrArg length hWQ
  rcases Q₁ with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, Q₁⟩⟩⟩⟩⟩ <;>
    simp [Nat.even_add_one] at hWQ hUV hl hQ hQ' <;> omega

/-- **Insertion of a six-block word.** Let `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` be a solid code and let
`w = a^A b^p a^q b^r a^s b^B` (positive exponents, `q, s < A`). If no word of `C` is an infix of
`w` or overlaps `w`, in the block form of the hypotheses, then `C ∪ {w}` is a solid code. -/
theorem isSolid_insert_sixBlocks (hab : a ≠ b) {C : Set (List α)} (hCs : IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) (hA : 0 < A) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 0 < s) (hB : 0 < B) (hqA : q < A) (hsA : s < A)
    (h2 : ∀ n m, 0 < n → 0 < m → altBlockWord a b n [] m ∈ C →
      p < m ∧ s < n ∧ (n ≤ q → r < m))
    (h4 : ∀ F j i G, 0 < F → 0 < j → 0 < i → 0 < G → altBlockWord a b F [j, i] G ∈ C →
      (j = p → i = q → r < G) ∧ (j = r → i = s → q < F) ∧ (A ≤ i → p < G) ∧ (F ≤ s → j < B)) :
    IsSolid (insert (altBlockWord a b A [p, q, r, s] B) C) := by
  have hW := pos_six hA hp hq hr hs hB
  rw [altBlockWord_eq_altBlocks a b A ⟨2, rfl⟩]
  simp only [cons_append, nil_append]
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · have := congrArg length h
      simp at this
      omega
    · exact hCs.1 h
  · rintro x (rfl | hx) y (rfl | hy) hxy
    · rfl
    · exfalso
      rcases hC hy with ⟨n, m, hn, hm, rfl⟩ | ⟨F, j, i, G, hF, hj, hi, hG, rfl⟩
      · rw [altBlockWord_eq_altBlocks a b n ⟨0, rfl⟩] at hxy
        exact not_infix_six_le_four hab (by simp [hn, hm]) (by simp) hW hxy
      · rw [altBlockWord_eq_altBlocks a b F ⟨1, rfl⟩] at hxy
        exact not_infix_six_le_four hab (by simp [hF, hj, hi, hG]) (by simp) hW hxy
    · exfalso
      rcases hC hx with ⟨n, m, hn, hm, rfl⟩ | ⟨F, j, i, G, hF, hj, hi, hG, rfl⟩
      · have := h2 n m hn hm hx
        rw [altBlockWord_eq_altBlocks a b n ⟨0, rfl⟩] at hxy
        exact not_infix_two_six hab hn hm hW this hxy
      · have := h4 F j i G hF hj hi hG hx
        rw [altBlockWord_eq_altBlocks a b F ⟨1, rfl⟩] at hxy
        exact not_infix_four_six hab hF hj hi hG hW ⟨this.1, this.2.1⟩ hxy
    · exact hCs.2.1 x hx y hy hxy
  · rintro u₁ u₂ u₃ h₁ h₂ h₃ (hx | hx) (hy | hy)
    · exact not_overlap_six_six hab hW hqA hsA h₁ h₂ h₃ hx hy
    · rcases hC hy with ⟨n, m, hn, hm, he⟩ | ⟨F, j, i, G, hF, hj, hi, hG, he⟩
      · have := h2 n m hn hm (he ▸ hy)
        rw [altBlockWord_eq_altBlocks a b n ⟨0, rfl⟩] at he
        exact not_overlap_six_two hab hn hm hW this.2.1 h₁ h₂ h₃ hx he
      · have := h4 F j i G hF hj hi hG (he ▸ hy)
        rw [altBlockWord_eq_altBlocks a b F ⟨1, rfl⟩] at he
        exact not_overlap_six_four hab hF hj hi hG hW ⟨this.2.1, this.2.2.2⟩ h₁ h₂ h₃ hx he
    · rcases hC hx with ⟨n, m, hn, hm, he⟩ | ⟨F, j, i, G, hF, hj, hi, hG, he⟩
      · have := h2 n m hn hm (he ▸ hx)
        rw [altBlockWord_eq_altBlocks a b n ⟨0, rfl⟩] at he
        exact not_overlap_two_six hab hn hm hW this.1 h₁ h₂ h₃ he hy
      · have := h4 F j i G hF hj hi hG (he ▸ hx)
        rw [altBlockWord_eq_altBlocks a b F ⟨1, rfl⟩] at he
        exact not_overlap_four_six hab hF hj hi hG hW ⟨this.1, this.2.2.1⟩ h₁ h₂ h₃ he hy
    · exact hCs.2.2 u₁ u₂ u₃ h₁ h₂ h₃ hx hy

end Six

section Blocking

variable {C : Set (List α)}

/-- Some word of `C` is an infix of `v`. -/
private def InfixIn (C : Set (List α)) (v : List α) : Prop := ∃ u ∈ C, u <:+: v

/-- A nonempty proper suffix of a word of `C` is a nonempty prefix of `v`. -/
private def PrefixHit (C : Set (List α)) (v : List α) : Prop :=
  ∃ u ∈ C, ∃ u₁ u₂ : List α, u₁ ≠ [] ∧ u₂ ≠ [] ∧ u = u₁ ++ u₂ ∧ u₂ <+: v

/-- A nonempty suffix of `v` is a nonempty proper prefix of a word of `C`. -/
private def SuffixHit (C : Set (List α)) (v : List α) : Prop :=
  ∃ u ∈ C, ∃ u₂ u₃ : List α, u₂ ≠ [] ∧ u₃ ≠ [] ∧ u = u₂ ++ u₃ ∧ u₂ <:+ v

private theorem InfixIn.mono {v v' : List α} (h : InfixIn C v) (hv : v <:+: v') : InfixIn C v' :=
  let ⟨u, hu, huv⟩ := h; ⟨u, hu, huv.trans hv⟩

private theorem SuffixHit.mono {v v' : List α} (h : SuffixHit C v) (hv : v <:+ v') :
    SuffixHit C v' :=
  let ⟨u, hu, u₂, u₃, h₂, h₃, he, hs⟩ := h; ⟨u, hu, u₂, u₃, h₂, h₃, he, hs.trans hv⟩

private theorem not_isSolid_insert_of_infixIn {v w : List α} (hw : w ∉ C) (h : InfixIn C v)
    (hv : v <:+: w) : ¬ IsSolid (insert w C) := fun hs => by
  obtain ⟨u, hu, huv⟩ := h
  have := hs.2.1 u (Set.mem_insert_of_mem _ hu) w (Set.mem_insert _ _) (huv.trans hv)
  exact hw (this ▸ hu)

private theorem not_isSolid_insert_of_prefixHit {v w : List α} (h : PrefixHit C v)
    (hv : v <+: w) (hlt : v.length < w.length) : ¬ IsSolid (insert w C) := fun hs => by
  obtain ⟨u, hu, u₁, u₂, h₁, h₂, rfl, t, rfl⟩ := h
  obtain ⟨t', rfl⟩ := hv
  refine hs.2.2 u₁ u₂ (t ++ t') h₁ h₂ ?_ (Set.mem_insert_of_mem _ hu) ?_
  · rintro h
    simp_all
  · rw [← append_assoc]
    exact Set.mem_insert _ _

private theorem not_isSolid_insert_of_suffixHit {v w : List α} (h : SuffixHit C v)
    (hv : v <:+ w) (hlt : v.length < w.length) : ¬ IsSolid (insert w C) := fun hs => by
  obtain ⟨u, hu, u₂, u₃, h₂, h₃, rfl, t, rfl⟩ := h
  obtain ⟨t', rfl⟩ := hv
  refine hs.2.2 (t' ++ t) u₂ u₃ ?_ h₂ h₃ ?_ (Set.mem_insert_of_mem _ hu)
  · rintro h
    simp_all
  · rw [append_assoc]
    exact Set.mem_insert _ _

variable {Lo Hi : ℕ → ℕ → ℕ → Prop}

/-- The chain step of the blocking argument: if the `a`-block `p` before the inner pair `(j, i)`
satisfies `Lo j i p`, then some word of `C` is an infix of the tail `a^p b^j a^i ⋯ b^e` or
overlaps its end. -/
private theorem chain
    (hmid : ∀ p j i q, 0 < p → 0 < j → 0 < i → 0 < q → Lo j i p → Hi j i q →
      InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b))
    (hend : ∀ p j i e, 0 < p → 0 < j → 0 < i → 0 < e → Lo j i p →
      InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate e b) ∨
        SuffixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate e b))
    (hgal : ∀ j i j' i', 0 < j → 0 < i → 0 < j' → 0 < i' → ¬ Hi j i j' → Lo j' i' i) :
    ∀ (L : List ℕ) (p j i : ℕ), (∀ z ∈ L, 0 < z) → ¬ Even L.length → 0 < p → 0 < j → 0 < i →
      Lo j i p → InfixIn C (replicate p a ++ altBlocks b a (j :: i :: L)) ∨
        SuffixHit C (replicate p a ++ altBlocks b a (j :: i :: L))
  | [], _, _, _, _, hL, _, _, _, _ => (hL (by simp)).elim
  | [e], p, j, i, hpos, _, hp, hj, hi, hlo => by
    simpa [append_assoc] using hend p j i e hp hj hi (hpos e (by simp)) hlo
  | j' :: i' :: L, p, j, i, hpos, hL, hp, hj, hi, hlo => by
    have hj' := hpos j' (by simp)
    have hi' := hpos i' (by simp)
    by_cases hhi : Hi j i j'
    · refine Or.inl ((hmid p j i j' hp hj hi hj' hlo hhi).mono ?_)
      exact ⟨[], replicate i' a ++ altBlocks b a L, by simp [append_assoc]⟩
    · have := chain hmid hend hgal L i j' i' (fun z hz => hpos z (by simp [hz]))
        (by simpa [Nat.even_add_one] using hL) hi hj' hi' (hgal j i j' i' hj hi hj' hi' hhi)
      have hsuf : replicate i a ++ altBlocks b a (j' :: i' :: L) <:+
          replicate p a ++ altBlocks b a (j :: i :: j' :: i' :: L) :=
        ⟨replicate p a ++ replicate j b, by simp [append_assoc]⟩
      exact this.imp (fun h => h.mono hsuf.isInfix) (fun h => h.mono hsuf)

/-- **Blocking.** Under the hypotheses of `chain` and a matching condition for the first inner
pair, a word `a^m b^{x₁} a^{x₂} ⋯ a^{x_{2k}} b^n` with `k ≥ 2` that is not in `C` cannot be added
to `C` without destroying solidity. -/
private theorem not_isSolid_insert_of_chain
    (hstart : ∀ p j i q, 0 < p → 0 < j → 0 < i → 0 < q → Hi j i q →
      InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) ∨
        PrefixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b))
    (hmid : ∀ p j i q, 0 < p → 0 < j → 0 < i → 0 < q → Lo j i p → Hi j i q →
      InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b))
    (hend : ∀ p j i e, 0 < p → 0 < j → 0 < i → 0 < e → Lo j i p →
      InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate e b) ∨
        SuffixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate e b))
    (hgal : ∀ j i j' i', 0 < j → 0 < i → 0 < j' → 0 < i' → ¬ Hi j i j' → Lo j' i' i)
    {m n : ℕ} {X : List ℕ} (hm : 0 < m) (hn : 0 < n) (hX : ∀ z ∈ X, 0 < z)
    (hXe : Even X.length) (hX4 : 4 ≤ X.length) (hw : altBlockWord a b m X n ∉ C) :
    ¬ IsSolid (insert (altBlockWord a b m X n) C) := by
  obtain ⟨x₁, x₂, x₃, x₄, X', rfl⟩ : ∃ x₁ x₂ x₃ x₄ X', X = x₁ :: x₂ :: x₃ :: x₄ :: X' := by
    rcases X with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, X'⟩⟩⟩⟩ <;> simp at hX4
    exact ⟨_, _, _, _, _, rfl⟩
  have hX' : Even X'.length := by simpa [Nat.even_add_one] using hXe
  simp only [forall_mem_cons] at hX
  obtain ⟨h₁, h₂, h₃, h₄, hX⟩ := hX
  have hwe : altBlockWord a b m (x₁ :: x₂ :: x₃ :: x₄ :: X') n =
      replicate m a ++ replicate x₁ b ++ replicate x₂ a ++ replicate x₃ b ++
        (replicate x₄ a ++ altBlocks b a (X' ++ [n])) := by
    simp [altBlocks_append, hX', append_assoc]
  by_cases hhi : Hi x₁ x₂ x₃
  · rw [hwe]
    rcases hstart m x₁ x₂ x₃ hm h₁ h₂ h₃ hhi with h | h
    · exact not_isSolid_insert_of_infixIn (hwe ▸ hw) h (prefix_append _ _).isInfix
    · exact not_isSolid_insert_of_prefixHit h (prefix_append _ _) (by simp; omega)
  · have := chain hmid hend hgal (X' ++ [n]) x₂ x₃ x₄
      (forall_mem_append.2 ⟨hX, by simpa using hn⟩) (by simpa [Nat.even_add_one] using hX') h₂
      h₃ h₄ (hgal x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄ hhi)
    have hsuf : replicate x₂ a ++ altBlocks b a (x₃ :: x₄ :: (X' ++ [n])) <:+
        altBlockWord a b m (x₁ :: x₂ :: x₃ :: x₄ :: X') n :=
      ⟨replicate m a ++ replicate x₁ b, by rw [hwe]; simp [append_assoc]⟩
    have hlt : (replicate x₂ a ++ altBlocks b a (x₃ :: x₄ :: (X' ++ [n]))).length <
        (altBlockWord a b m (x₁ :: x₂ :: x₃ :: x₄ :: X') n).length := by
      rw [hwe]; simp [length_altBlocks]; omega
    rcases this with h | h
    · exact not_isSolid_insert_of_infixIn hw h hsuf.isInfix
    · exact not_isSolid_insert_of_suffixHit h hsuf hlt

section Witnesses

variable {p j i q : ℕ}

private theorem infixIn_four {F j i G : ℕ} (h : altBlockWord a b F [j, i] G ∈ C) (hF : F ≤ p)
    (hG : G ≤ q) :
    InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, p = d + F := ⟨p - F, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, q = G + e := ⟨q - G, by omega⟩
  exact ⟨_, h, replicate d a, replicate e b, by
    simp only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
      append_nil]⟩

private theorem infixIn_two_left {n m : ℕ} (h : altBlockWord a b n [] m ∈ C) (hn : n ≤ p)
    (hm : m ≤ j) :
    InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, p = d + n := ⟨p - n, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, j = m + e := ⟨j - m, by omega⟩
  exact ⟨_, h, replicate d a, replicate e b ++ replicate i a ++ replicate q b,
    by simp only [altBlockWord, altBlocks_nil, replicate_add, append_assoc, append_nil]⟩

private theorem infixIn_two_right {n m : ℕ} (h : altBlockWord a b n [] m ∈ C) (hn : n ≤ i)
    (hm : m ≤ q) :
    InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + n := ⟨i - n, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, q = m + e := ⟨q - m, by omega⟩
  exact ⟨_, h, replicate p a ++ replicate j b ++ replicate d a, replicate e b,
    by simp only [altBlockWord, altBlocks_nil, replicate_add, append_assoc, append_nil]⟩

private theorem prefixHit_four {F G : ℕ} (hp : 0 < p) (h : altBlockWord a b F [j, i] G ∈ C)
    (hF : p < F) (hG : G ≤ q) :
    PrefixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, F = d + 1 + p := ⟨F - p - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, q = G + e := ⟨q - G, by omega⟩
  refine ⟨_, h, replicate (d + 1) a, replicate p a ++ replicate j b ++ replicate i a ++
    replicate G b, by simp, by simp; omega, by
      simp only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
        append_nil], ?_⟩
  exact ⟨replicate e b, by
    simp only [replicate_add, append_assoc]⟩

private theorem prefixHit_four_tail {F j' i' G : ℕ} (hp : 0 < p) (hF : 0 < F)
    (h : altBlockWord a b F [j', i'] G ∈ C) (hpi : p ≤ i') (hG : G ≤ j) :
    PrefixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, i' = d + p := ⟨i' - p, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, j = G + e := ⟨j - G, by omega⟩
  refine ⟨_, h, replicate F a ++ replicate j' b ++ replicate d a, replicate p a ++ replicate G b,
    by simp; omega, by simp; omega, by
      simp only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
        append_nil], ?_⟩
  exact ⟨replicate e b ++ replicate i a ++ replicate q b, by
    simp only [replicate_add, append_assoc]⟩

private theorem prefixHit_two {n m : ℕ} (hp : 0 < p) (h : altBlockWord a b n [] m ∈ C)
    (hn : p < n) (hm : m ≤ j) :
    PrefixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 + p := ⟨n - p - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, j = m + e := ⟨j - m, by omega⟩
  refine ⟨_, h, replicate (d + 1) a, replicate p a ++ replicate m b, by simp, by simp; omega,
    by simp only [altBlockWord, altBlocks_nil, replicate_add, append_assoc, append_nil], ?_⟩
  exact ⟨replicate e b ++ replicate i a ++ replicate q b, by
    simp only [replicate_add, append_assoc]⟩

private theorem suffixHit_four {F G : ℕ} (hq : 0 < q) (h : altBlockWord a b F [j, i] G ∈ C)
    (hF : F ≤ p) (hG : q < G) :
    SuffixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, p = d + F := ⟨p - F, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, G = q + e + 1 := ⟨G - q - 1, by omega⟩
  refine ⟨_, h, replicate F a ++ replicate j b ++ replicate i a ++ replicate q b,
    replicate (e + 1) b, by simp; omega, by simp, by
      simp only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
        append_nil], ?_⟩
  exact ⟨replicate d a, by
    simp only [replicate_add, append_assoc]⟩

private theorem suffixHit_four_head {F j' i' G : ℕ} (hq : 0 < q) (hG : 0 < G)
    (h : altBlockWord a b F [j', i'] G ∈ C) (hF : F ≤ i) (hq' : q ≤ j') :
    SuffixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + F := ⟨i - F, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, j' = q + e := ⟨j' - q, by omega⟩
  refine ⟨_, h, replicate F a ++ replicate q b, replicate e b ++ replicate i' a ++ replicate G b,
    by simp; omega, by simp; omega, by
      simp only [altBlockWord, altBlocks_cons, altBlocks_nil, replicate_add, append_assoc,
        append_nil], ?_⟩
  exact ⟨replicate p a ++ replicate j b ++ replicate d a, by
    simp only [replicate_add, append_assoc]⟩

private theorem suffixHit_two {n m : ℕ} (hq : 0 < q) (h : altBlockWord a b n [] m ∈ C)
    (hn : n ≤ i) (hm : q < m) :
    SuffixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + n := ⟨i - n, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, m = q + e + 1 := ⟨m - q - 1, by omega⟩
  refine ⟨_, h, replicate n a ++ replicate q b, replicate (e + 1) b, by simp; omega, by simp,
    by simp only [altBlockWord, altBlocks_nil, replicate_add, append_assoc, append_nil], ?_⟩
  exact ⟨replicate p a ++ replicate j b ++ replicate d a, by
    simp only [replicate_add, append_assoc]⟩

end Witnesses

end Blocking

section Words

/-- Over the alphabet `{a, b}`, a word starting with `a` is a word of alternating blocks. -/
theorem exists_eq_altBlocks_of_head_eq (hX : ∀ c : α, c = a ∨ c = b) (w : List α)
    (hw : w.head? = some a) : ∃ L : List ℕ, L ≠ [] ∧ (∀ z ∈ L, 0 < z) ∧ w = altBlocks a b L := by
  induction w generalizing a b with
  | nil => simp at hw
  | cons c w ih =>
    obtain rfl : c = a := by simpa using hw
    cases w with
    | nil => exact ⟨[1], by simp, by simp, by simp⟩
    | cons d w =>
      rcases hX d with rfl | rfl
      · obtain ⟨L, hL, hpos, he⟩ := ih hX rfl
        obtain ⟨n, L', rfl⟩ := exists_cons_of_ne_nil hL
        refine ⟨(n + 1) :: L', by simp, ?_, ?_⟩
        · simp only [mem_cons, forall_eq_or_imp] at hpos ⊢
          exact ⟨by omega, hpos.2⟩
        · rw [altBlocks_cons, replicate_succ, cons_append, he, altBlocks_cons]
      · obtain ⟨L, hL, hpos, he⟩ := ih (a := d) (b := c) (fun x => (hX x).symm) rfl
        refine ⟨1 :: L, by simp, ?_, ?_⟩
        · simp only [mem_cons, forall_eq_or_imp]
          exact ⟨one_pos, hpos⟩
        · rw [altBlocks_cons, he]
          rfl

/-- Over the alphabet `{a, b}`, every word is empty, starts with `b`, ends with `a`, or is
`a^m b^{x₁} a^{x₂} ⋯ a^{x_{2k}} b^n` with positive exponents. -/
theorem eq_nil_or_exists_altBlockWord (hX : ∀ c : α, c = a ∨ c = b) (w : List α) :
    w = [] ∨ w.head? = some b ∨ w.getLast? = some a ∨
      ∃ m X n, 0 < m ∧ 0 < n ∧ (∀ z ∈ X, 0 < z) ∧ Even X.length ∧ w = altBlockWord a b m X n := by
  rcases w with _ | ⟨c, w⟩
  · exact Or.inl rfl
  rcases hX c with rfl | rfl
  swap
  · exact Or.inr (Or.inl rfl)
  obtain ⟨L, hL, hpos, he⟩ := exists_eq_altBlocks_of_head_eq hX (c :: w) rfl
  rw [he]
  by_cases hLe : Even L.length
  · obtain ⟨m, R, rfl⟩ := exists_cons_of_ne_nil hL
    rcases eq_nil_or_concat' R with rfl | ⟨X, n, rfl⟩
    · simp at hLe
    · have hXe : Even X.length := by simpa [Nat.even_add_one] using hLe
      simp only [mem_cons, mem_append, forall_eq_or_imp] at hpos
      refine Or.inr (Or.inr (Or.inr ⟨m, X, n, hpos.1, hpos.2 n (by simp), fun z hz =>
        hpos.2 z (Or.inl hz), hXe, (altBlockWord_eq_altBlocks c b m hXe n).symm⟩))
  · rcases eq_nil_or_concat' L with rfl | ⟨L', k, rfl⟩
    · exact absurd rfl hL
    · have hL' : Even L'.length := by simpa [Nat.even_add_one] using hLe
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hpos k (by simp)).ne'
      refine Or.inr (Or.inr (Or.inl ?_))
      simp [altBlocks_append, hL', replicate_succ']

private theorem exists_append_singleton_of_mem_twoOrFourBlocks {u : List α}
    (hu : u ∈ twoOrFourBlocks a b) : ∃ u', u' ≠ [] ∧ u = u' ++ [b] := by
  rcases hu with ⟨m, n, hm, hn, rfl⟩ | ⟨m, j, i, n, hm, -, -, hn, rfl⟩ <;>
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨_, ?_, by rw [altBlockWord, replicate_succ', ← append_assoc]⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp [replicate_succ]

private theorem exists_cons_of_mem_twoOrFourBlocks {u : List α}
    (hu : u ∈ twoOrFourBlocks a b) : ∃ u', u' ≠ [] ∧ u = a :: u' := by
  rcases hu with ⟨m, n, hm, hn, rfl⟩ | ⟨m, j, i, n, hm, -, -, hn, rfl⟩ <;>
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    refine ⟨_, ?_, by rw [altBlockWord, replicate_succ, cons_append, cons_append]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [replicate_succ]

end Words

section Reduction

variable {C : Set (List α)}

/-- **Reduction to long words.** Over the alphabet `{a, b}`, a nonempty solid code
`C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` that is not a proper subset of a solid code in `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` is a
maximal solid code as soon as no word `a^m b^{x₁} ⋯ a^{x_{2k}} b^n` with `k ≥ 2` can be added. -/
private theorem maximal_isSolid_of_blocking (hX : ∀ c : α, c = a ∨ c = b)
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C) (hne : C.Nonempty)
    (hblock : ∀ m X n, 0 < m → 0 < n → (∀ z ∈ X, 0 < z) → Even X.length → 4 ≤ X.length →
      ¬ IsSolid (insert (altBlockWord a b m X n) C)) :
    Maximal IsSolid C := by
  refine ⟨hmax.1.1, fun D hD hCD w hw => ?_⟩
  obtain ⟨u, hu⟩ := hne
  rcases eq_nil_or_exists_altBlockWord hX w with rfl | hb | ha |
      ⟨m, X, n, hm, hn, hXp, hXe, rfl⟩
  · exact (hD.1 hw).elim
  · exfalso
    obtain ⟨w', rfl⟩ : ∃ w', w = b :: w' := by
      rcases w with _ | ⟨c, w'⟩ <;> simp_all
    obtain ⟨u', hu', rfl⟩ := exists_append_singleton_of_mem_twoOrFourBlocks (hmax.1.2 hu)
    rcases eq_or_ne w' [] with rfl | hw'
    · exact hu' (by simpa using congrArg length (hD.2.1 _ hw _ (hCD hu) ⟨u', [], by simp⟩))
    · exact hD.2.2 u' [b] w' hu' (by simp) hw' (hCD hu) hw
  · exfalso
    obtain ⟨w', rfl⟩ : ∃ w', w = w' ++ [a] := by
      rcases eq_nil_or_concat' w with rfl | ⟨w', c, rfl⟩ <;> simp_all
    obtain ⟨u', hu', rfl⟩ := exists_cons_of_mem_twoOrFourBlocks (hmax.1.2 hu)
    rcases eq_or_ne w' [] with rfl | hw'
    · exact hu' (by simpa using congrArg length (hD.2.1 _ hw _ (hCD hu) ⟨[], u', by simp⟩))
    · exact hD.2.2 w' [a] u' hw' (by simp) hu' hw (hCD hu)
  · have hs : IsSolid (insert (altBlockWord a b m X n) C) := hD.anti (Set.insert_subset hw hCD)
    by_cases hX4 : 4 ≤ X.length
    · exact (hblock m X n hm hn hXp hXe hX4 hs).elim
    · refine mem_of_maximal_of_isSolid_insert hmax ?_ hs
      rcases X with _ | ⟨j, _ | ⟨i, _ | ⟨x, X⟩⟩⟩
      · exact Or.inl ⟨m, n, hm, hn, rfl⟩
      · simp at hXe
      · exact Or.inr ⟨m, j, i, n, hm, hXp j (by simp), hXp i (by simp), hn, rfl⟩
      · rcases X with _ | ⟨y, X⟩
        · simp [Nat.even_iff] at hXe
        · simp at hX4

end Reduction

section Shapes

variable {C : Set (List α)} {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ}

private theorem altBlockWord_notMem_twoOrFourBlocks (hab : a ≠ b) {m n : ℕ} {X : List ℕ}
    (hm : 0 < m) (hn : 0 < n) (hX : ∀ z ∈ X, 0 < z) (hXe : Even X.length)
    (hX4 : 4 ≤ X.length) : altBlockWord a b m X n ∉ twoOrFourBlocks a b := by
  rintro (⟨m', n', hm', hn', h⟩ | ⟨m', j, i, n', hm', hj, hi, hn', h⟩)
  · have := (altBlockWord_inj hab hm hn hm' hn' hX (by simp) hXe ⟨0, rfl⟩ h).2.1
    subst this
    simp at hX4
  · have := (altBlockWord_inj hab hm hn hm' hn' hX (by simp [hj, hi]) hXe ⟨1, rfl⟩ h).2.1
    subst this
    simp at hX4

/-- The word of `C` of a shape `(j, i) ∈ N₁`. -/
theorem UniqueWords.mem_pair (h₃ : UniqueWords a b C f g) {j i : ℕ}
    (hx : ![j, i] ∈ blockShapes a b C 1) :
    altBlockWord a b (f 1 ![j, i]) [j, i] (g 1 ![j, i]) ∈ C := by
  simpa using h₃.mem_one hx

/-- A word `a^F b^j a^i b^G` of `C` is the word of its shape `(j, i) ∈ N₁`. -/
theorem UniqueWords.shape_four (hab : a ≠ b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k,
    0 < f k x ∧ 0 < g k x) (h₃ : UniqueWords a b C f g) {F j i G : ℕ} (hF : 0 < F)
    (hj : 0 < j) (hi : 0 < i) (hG : 0 < G) (hw : altBlockWord a b F [j, i] G ∈ C) :
    ![j, i] ∈ blockShapes a b C 1 ∧ F = f 1 ![j, i] ∧ G = g 1 ![j, i] := by
  have hx := pair_mem_blockShapes hF hj hi hG hw
  have e := h₃.eq hx hF hG (by rw [ofFn_pair]; exact hw)
  rw [ofFn_pair] at e
  have := altBlockWord_inj hab hF hG (h₁ 1 _ hx).1 (h₁ 1 _ hx).2 (by simp [hj, hi])
    (by simp [hj, hi]) ⟨1, rfl⟩ ⟨1, rfl⟩ e
  exact ⟨hx, this.1, this.2.2⟩

/-- A word `a^n b^m` of `C` is the word of the empty shape in `N₀`. -/
private theorem UniqueWords.shape_two (hab : a ≠ b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k,
    0 < f k x ∧ 0 < g k x) (h₃ : UniqueWords a b C f g) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hw : altBlockWord a b n [] m ∈ C) :
    Fin.elim0 ∈ blockShapes a b C 0 ∧ n = f 0 Fin.elim0 ∧ m = g 0 Fin.elim0 := by
  have hz := elim0_mem_blockShapes hn hm hw
  have e := h₃.eq hz hn hm (by rw [ofFn_zero]; exact hw)
  rw [ofFn_zero] at e
  have := altBlockWord_inj hab hn hm (h₁ 0 _ hz).1 (h₁ 0 _ hz).2 (by simp) (by simp) ⟨0, rfl⟩
    ⟨0, rfl⟩ e
  exact ⟨hz, this.1, this.2.2⟩

/-- A maximal solid code has no proper solid extension by a word with more than four blocks. -/
private theorem notMem_insert_of_maximal (hab : a ≠ b) (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) {A p q r s B : ℕ} (hA : 0 < A) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) (hB : 0 < B)
    (h : IsSolid (insert (altBlockWord a b A [p, q, r, s] B) C)) : False :=
  altBlockWord_notMem_twoOrFourBlocks hab hA hB (by simp [hp, hq, hr, hs]) ⟨2, rfl⟩ (by simp)
    (hC (hmax.2 h (Set.subset_insert _ _) (Set.mem_insert _ _)))

/-- **Necessity of the Galois condition.** In a maximal solid code `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`, for
all shapes `x, y ∈ N₁`, `x₁ < g₁(y)` implies `f₁(x) ≤ y₂`: otherwise the word
`a^A b^{y₁} a^{y₂} b^{x₁} a^{x₂} b^B` can be added for large `A`, `B`. -/
private theorem galConv_of_maximal (hab : a ≠ b) (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g) :
    ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1, x 0 < g 1 y → f 1 x ≤ y 1 := by
  intro x hx y hy hxy
  by_contra! hyx
  have hSol := (solidityConditionAt_one_iff hab).1 (h₂ 1)
  have hbd := hmax.1.bound hab h₁ h₃
  have hfx := h₁ 1 x hx
  have hgx := pos_of_mem_one hx
  have hgy := pos_of_mem_one hy
  refine notMem_insert_of_maximal hab hmax hC (A := f 1 y + y 1 + x 1 + 1) (B := g 1 x + 1)
    (by omega) hgy.1 hgy.2 hgx.1 hgx.2 (by omega) (isSolid_insert_sixBlocks hab hmax.1 hC
      (by omega) hgy.1 hgy.2 hgx.1 hgx.2 (by omega) (by omega) (by omega) ?_ ?_)
  · intro n m hn hm hw
    obtain ⟨hz, rfl, rfl⟩ := h₃.shape_two hab h₁ hn hm hw
    have := hbd _ hz y hy
    have := hbd _ hz x hx
    omega
  · intro F j i G hF hj hi hG hw
    obtain ⟨hz, rfl, rfl⟩ := h₃.shape_four hab h₁ hF hj hi hG hw
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · rintro rfl rfl
      simpa [show ![y 0, y 1] = y from (finTwoArrowEquiv ℕ).symm_apply_apply y] using hxy
    · rintro rfl rfl
      simpa [show ![x 0, x 1] = x from (finTwoArrowEquiv ℕ).symm_apply_apply x] using hyx
    · rcases hSol y hy _ hz with h' | h'
      · simp at h'
        omega
      · simpa using h'
    · rcases hSol _ hz x hx with h' | h'
      · omega
      · simp at h'
        omega

/-- **Necessity of the bound on `g₁`.** If every shape of `N₁` has first coordinate `< M`, then in
a maximal solid code `g₁(x) ≤ M` for all `x ∈ N₁`: otherwise `a^A b^{x₁} a^{x₂} b^M a b^{M+1}`
can be added. -/
private theorem le_of_maximal_g (hab : a ≠ b) (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g) {M : ℕ}
    (hM : ∀ y ∈ blockShapes a b C 1, y 0 < M) {x : Fin (2 * 1) → ℕ}
    (hx : x ∈ blockShapes a b C 1)
    (h2 : ∀ n m, 0 < n → 0 < m → altBlockWord a b n [] m ∈ C →
      x 0 < m ∧ 1 < n ∧ (n ≤ x 1 → M < m)) : g 1 x ≤ M := by
  by_contra! hxM
  have hSol := (solidityConditionAt_one_iff hab).1 (h₂ 1)
  have hgx := pos_of_mem_one hx
  have hM0 : 0 < M := by have := hM x hx; omega
  refine notMem_insert_of_maximal hab hmax hC (A := f 1 x + x 1 + 2) (B := M + 1)
    (by omega) hgx.1 hgx.2 hM0 one_pos (by omega) (isSolid_insert_sixBlocks hab hmax.1 hC
      (by omega) hgx.1 hgx.2 hM0 one_pos (by omega) (by omega) (by omega) h2 ?_)
  intro F j i G hF hj hi hG hw
  obtain ⟨hz, rfl, rfl⟩ := h₃.shape_four hab h₁ hF hj hi hG hw
  have hzM := hM _ hz
  refine ⟨?_, ?_, fun h => ?_, fun _ => ?_⟩
  · rintro rfl rfl
    simpa [show ![x 0, x 1] = x from (finTwoArrowEquiv ℕ).symm_apply_apply x] using hxM
  · rintro rfl -
    simp at hzM
  · rcases hSol x hx _ hz with h' | h'
    · simp at h'
      omega
    · simpa using h'
  · simp at hzM
    omega

/-- **Necessity of the bound on `f₁`** (dual of `le_of_maximal_g`). -/
private theorem le_of_maximal_f (hab : a ≠ b) (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g) {N : ℕ}
    (hN : ∀ y ∈ blockShapes a b C 1, y 1 < N) {x : Fin (2 * 1) → ℕ}
    (hx : x ∈ blockShapes a b C 1)
    (h2 : ∀ n m, 0 < n → 0 < m → altBlockWord a b n [] m ∈ C →
      1 < m ∧ x 1 < n ∧ (n ≤ N → x 0 < m)) : f 1 x ≤ N := by
  by_contra! hxN
  have hSol := (solidityConditionAt_one_iff hab).1 (h₂ 1)
  have hgx := pos_of_mem_one hx
  have hgx' := h₁ 1 x hx
  have hN0 : 0 < N := by have := hN x hx; omega
  refine notMem_insert_of_maximal hab hmax hC (A := N + x 1 + 1) (B := g 1 x + 1)
    (by omega) one_pos hN0 hgx.1 hgx.2 (by omega) (isSolid_insert_sixBlocks hab hmax.1 hC
      (by omega) one_pos hN0 hgx.1 hgx.2 (by omega) (by omega) (by omega) h2 ?_)
  intro F j i G hF hj hi hG hw
  obtain ⟨hz, rfl, rfl⟩ := h₃.shape_four hab h₁ hF hj hi hG hw
  have hzN := hN _ hz
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rintro - rfl
    simp at hzN
  · rintro rfl rfl
    simpa [show ![x 0, x 1] = x from (finTwoArrowEquiv ℕ).symm_apply_apply x] using hxN
  · simp at hzN
    omega
  · rcases hSol _ hz x hx with h' | h'
    · omega
    · simp at h'
      omega

private theorem maximal_isSolid_of_chain (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C) (hne : C.Nonempty)
    {Lo Hi : ℕ → ℕ → ℕ → Prop}
    (hstart : ∀ p j i q, 0 < p → 0 < j → 0 < i → 0 < q → Hi j i q →
      InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b) ∨
        PrefixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b))
    (hmid : ∀ p j i q, 0 < p → 0 < j → 0 < i → 0 < q → Lo j i p → Hi j i q →
      InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b))
    (hend : ∀ p j i e, 0 < p → 0 < j → 0 < i → 0 < e → Lo j i p →
      InfixIn C (replicate p a ++ replicate j b ++ replicate i a ++ replicate e b) ∨
        SuffixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate e b))
    (hgal : ∀ j i j' i', 0 < j → 0 < i → 0 < j' → 0 < i' → ¬ Hi j i j' → Lo j' i' i) :
    Maximal IsSolid C :=
  maximal_isSolid_of_blocking hX hmax hne fun _ _ _ hm hn hXp hXe hX4 =>
    not_isSolid_insert_of_chain hstart hmid hend hgal hm hn hXp hXe hX4 fun h =>
      altBlockWord_notMem_twoOrFourBlocks hab hm hn hXp hXe hX4 (hmax.1.2 h)

/-- The blocking argument when the shapes of `N₁` are the pairs `(j, i)` with `Q j`, for types
`II` (`Q = ⊤`) and `IF` (`Q j ↔ j < m`). -/
private theorem maximal_isSolid_of_galConv_left (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C)
    (h₃ : UniqueWords a b C f g) {Q : ℕ → Prop}
    (hN₁ : ∀ j i, 0 < j → 0 < i → (![j, i] ∈ blockShapes a b C 1 ↔ Q j))
    (hQ₁ : Q 1)
    (hgal : ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1, x 0 < g 1 y → f 1 x ≤ y 1)
    (hQg : ∀ x ∈ blockShapes a b C 1, ∀ j', 0 < j' → j' < g 1 x → Q j')
    (hout : ∀ p j i q, 0 < p → 0 < j → 0 < i → 0 < q → ¬ Q j →
      PrefixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate q b)) :
    Maximal IsSolid C := by
  have hmem : ∀ j i, 0 < j → 0 < i → Q j → ![j, i] ∈ blockShapes a b C 1 :=
    fun j i hj hi hq => (hN₁ j i hj hi).2 hq
  refine maximal_isSolid_of_chain hab hX hmax ⟨_, h₃.mem_pair (hmem 1 1 one_pos one_pos hQ₁)⟩
    (Lo := fun j i p => Q j ∧ f 1 ![j, i] ≤ p) (Hi := fun j i q => Q j → g 1 ![j, i] ≤ q)
    (fun p j i q hp hj hi hq hhi => ?_) (fun p j i q hp hj hi hq hlo hhi => ?_)
    (fun p j i e hp hj hi he hlo => ?_) (fun j i j' i' hj hi hj' hi' hhi => ?_)
  · by_cases hQ : Q j
    · have hw := h₃.mem_pair (hmem j i hj hi hQ)
      by_cases hF : f 1 ![j, i] ≤ p
      · exact Or.inl (infixIn_four hw hF (hhi hQ))
      · exact Or.inr (prefixHit_four hp hw (by omega) (hhi hQ))
    · exact Or.inr (hout p j i q hp hj hi hq hQ)
  · exact infixIn_four (h₃.mem_pair (hmem j i hj hi hlo.1)) hlo.2 (hhi hlo.1)
  · have hw := h₃.mem_pair (hmem j i hj hi hlo.1)
    by_cases hG : g 1 ![j, i] ≤ e
    · exact Or.inl (infixIn_four hw hlo.2 hG)
    · exact Or.inr (suffixHit_four he hw hlo.2 (by omega))
  · simp only [not_imp, not_le] at hhi
    obtain ⟨hQ, hlt⟩ := hhi
    have hy := hmem j i hj hi hQ
    have hQ' := hQg _ hy j' hj' hlt
    exact ⟨hQ', by simpa using hgal _ (hmem j' i' hj' hi' hQ') _ hy (by simpa using hlt)⟩

/-- The blocking argument when the shapes of `N₁` are the pairs `(j, i)` with `Q i`, for type
`FI` (`Q i ↔ i < n`). -/
private theorem maximal_isSolid_of_galConv_right (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C)
    (h₃ : UniqueWords a b C f g) {Q : ℕ → Prop}
    (hN₁ : ∀ j i, 0 < j → 0 < i → (![j, i] ∈ blockShapes a b C 1 ↔ Q i))
    (hQ₁ : Q 1)
    (hgal : ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1, x 0 < g 1 y → f 1 x ≤ y 1)
    (hQf : ∀ x ∈ blockShapes a b C 1, ∀ i, 0 < i → ¬ Q i → f 1 x ≤ i)
    (hout : ∀ p j i e, 0 < p → 0 < j → 0 < i → 0 < e → ¬ Q i →
      SuffixHit C (replicate p a ++ replicate j b ++ replicate i a ++ replicate e b)) :
    Maximal IsSolid C := by
  have hmem : ∀ j i, 0 < j → 0 < i → Q i → ![j, i] ∈ blockShapes a b C 1 :=
    fun j i hj hi hq => (hN₁ j i hj hi).2 hq
  refine maximal_isSolid_of_chain hab hX hmax ⟨_, h₃.mem_pair (hmem 1 1 one_pos one_pos hQ₁)⟩
    (Lo := fun j i p => Q i → f 1 ![j, i] ≤ p) (Hi := fun j i q => Q i ∧ g 1 ![j, i] ≤ q)
    (fun p j i q hp hj hi hq hhi => ?_) (fun p j i q hp hj hi hq hlo hhi => ?_)
    (fun p j i e hp hj hi he hlo => ?_) (fun j i j' i' hj hi hj' hi' hhi hQ' => ?_)
  · have hw := h₃.mem_pair (hmem j i hj hi hhi.1)
    by_cases hF : f 1 ![j, i] ≤ p
    · exact Or.inl (infixIn_four hw hF hhi.2)
    · exact Or.inr (prefixHit_four hp hw (by omega) hhi.2)
  · exact infixIn_four (h₃.mem_pair (hmem j i hj hi hhi.1)) (hlo hhi.1) hhi.2
  · by_cases hQ : Q i
    · have hw := h₃.mem_pair (hmem j i hj hi hQ)
      by_cases hG : g 1 ![j, i] ≤ e
      · exact Or.inl (infixIn_four hw (hlo hQ) hG)
      · exact Or.inr (suffixHit_four he hw (hlo hQ) (by omega))
    · exact Or.inr (hout p j i e hp hj hi he hQ)
  · have hx := hmem j' i' hj' hi' hQ'
    by_cases hQ : Q i
    · have hy := hmem j i hj hi hQ
      have hlt : j' < g 1 ![j, i] := by
        by_contra! h
        exact hhi ⟨hQ, h⟩
      simpa using hgal _ hx _ hy (by simpa using hlt)
    · exact hQf _ hx i hi hQ

/-- The blocking argument for types `O` and `FF`: `C` contains `a^n b^m`, the shapes of `N₁` are
the pairs `(j, i)` with `j < m` and `i < n`, and the Galois condition, `f₁ ≤ n` and `g₁ ≤ m`
hold. -/
private theorem maximal_isSolid_of_galConv_two (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hmax : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C)
    (h₃ : UniqueWords a b C f g) {n m : ℕ} (hw₂ : altBlockWord a b n [] m ∈ C)
    (hN₁ : ∀ j i, 0 < j → 0 < i → (![j, i] ∈ blockShapes a b C 1 ↔ j < m ∧ i < n))
    (hgal : ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1, x 0 < g 1 y → f 1 x ≤ y 1)
    (hbd : ∀ x ∈ blockShapes a b C 1, f 1 x ≤ n ∧ g 1 x ≤ m) : Maximal IsSolid C := by
  have hmem : ∀ j i, 0 < j → 0 < i → j < m → i < n → ![j, i] ∈ blockShapes a b C 1 :=
    fun j i hj hi hjm hin => (hN₁ j i hj hi).2 ⟨hjm, hin⟩
  refine maximal_isSolid_of_chain hab hX hmax ⟨_, hw₂⟩
    (Lo := fun j i p => (j < m → i < n → f 1 ![j, i] ≤ p) ∧ (m ≤ j → n ≤ p))
    (Hi := fun j i q => (j < m → i < n → g 1 ![j, i] ≤ q) ∧ (j < m → n ≤ i → m ≤ q))
    (fun p j i q hp hj hi hq hhi => ?_) (fun p j i q hp hj hi hq hlo hhi => ?_)
    (fun p j i e hp hj hi he hlo => ?_) (fun j i j' i' hj hi hj' hi' hhi => ?_)
  · by_cases hjm : j < m
    · by_cases hin : i < n
      · have hw := h₃.mem_pair (hmem j i hj hi hjm hin)
        by_cases hF : f 1 ![j, i] ≤ p
        · exact Or.inl (infixIn_four hw hF (hhi.1 hjm hin))
        · exact Or.inr (prefixHit_four hp hw (by omega) (hhi.1 hjm hin))
      · exact Or.inl (infixIn_two_right hw₂ (by omega) (hhi.2 hjm (by omega)))
    · by_cases hnp : n ≤ p
      · exact Or.inl (infixIn_two_left hw₂ hnp (by omega))
      · exact Or.inr (prefixHit_two hp hw₂ (by omega) (by omega))
  · by_cases hjm : j < m
    · by_cases hin : i < n
      · exact infixIn_four (h₃.mem_pair (hmem j i hj hi hjm hin)) (hlo.1 hjm hin) (hhi.1 hjm hin)
      · exact infixIn_two_right hw₂ (by omega) (hhi.2 hjm (by omega))
    · exact infixIn_two_left hw₂ (hlo.2 (by omega)) (by omega)
  · by_cases hjm : j < m
    · by_cases hin : i < n
      · have hw := h₃.mem_pair (hmem j i hj hi hjm hin)
        by_cases hG : g 1 ![j, i] ≤ e
        · exact Or.inl (infixIn_four hw (hlo.1 hjm hin) hG)
        · exact Or.inr (suffixHit_four he hw (hlo.1 hjm hin) (by omega))
      · by_cases hme : m ≤ e
        · exact Or.inl (infixIn_two_right hw₂ (by omega) hme)
        · exact Or.inr (suffixHit_two he hw₂ (by omega) (by omega))
    · exact Or.inl (infixIn_two_left hw₂ (hlo.2 (by omega)) (by omega))
  · simp only [not_and_or, not_imp, not_le] at hhi
    refine ⟨fun hj'm hi'n => ?_, fun h => ?_⟩
    · have hx := hmem j' i' hj' hi' hj'm hi'n
      rcases hhi with ⟨hjm, hin, hlt⟩ | ⟨hjm, hni, -⟩
      · simpa using hgal _ hx _ (hmem j i hj hi hjm hin) (by simpa using hlt)
      · exact (hbd _ hx).1.trans (by simpa using hni)
    · rcases hhi with ⟨hjm, hin, hlt⟩ | ⟨-, -, hlt⟩
      · have := (hbd _ (hmem j i hj hi hjm hin)).2
        simp at this
        omega
      · omega

end Shapes

section Arithmetic

/-! The arithmetic core of Theorem 11.9: the Galois-type condition
`x₁ < g₁(y) ↔ f₁(x) ≤ y₂` on `N₁` (one direction is `Sol` at `k = 1`) versus the conditions of
`NonExtendableType.MaximalHolds`. -/

variable {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)} {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ}

open Filter Topology

private theorem pair_eta (x : Fin (2 * 1) → ℕ) : ![x 0, x 1] = x :=
  (finTwoArrowEquiv ℕ).symm_apply_apply x

private theorem lt_of_isLeast_g (hmono : ShapeMapsMonotone N f g) {x y : Fin (2 * 1) → ℕ}
    (hx : x ∈ N 1) (hxy : f 1 x ≤ y 1)
    (hG : IsLeast {l | ![l, y 1] ∈ N 1 ∧ y 1 < f 1 ![l, y 1]} (g 1 y)) : x 0 < g 1 y := by
  by_contra! h
  obtain ⟨⟨hz, hlt⟩, -⟩ := hG
  have := hmono.1 _ hz x hx (by simpa using h)
  omega

private theorem lt_of_isLeast_f (hmono : ShapeMapsMonotone N f g) {x y : Fin (2 * 1) → ℕ}
    (hy : y ∈ N 1) (hxy : f 1 x ≤ y 1)
    (hF : IsLeast {l | ![x 0, l] ∈ N 1 ∧ x 0 < g 1 ![x 0, l]} (f 1 x)) : x 0 < g 1 y := by
  obtain ⟨⟨hz, hlt⟩, -⟩ := hF
  have := hmono.2 _ hz y hy (by simpa using hxy)
  omega

private theorem le_of_lowerBounds_g (hmono : ShapeMapsMonotone N f g) {x y : Fin (2 * 1) → ℕ}
    (hx : x ∈ N 1) (hz : ![x 0, y 1] ∈ N 1) (hxy : x 0 < g 1 y)
    (hG : g 1 y ∈ lowerBounds {l | ![l, y 1] ∈ N 1 ∧ y 1 < f 1 ![l, y 1]}) : f 1 x ≤ y 1 := by
  by_contra! h
  have hfz : f 1 ![x 0, y 1] = f 1 x :=
    le_antisymm (hmono.1 _ hz x hx (by simp)) (hmono.1 x hx _ hz (by simp))
  have := hG ⟨hz, by rw [hfz]; exact h⟩
  omega

private theorem le_of_isLeast_f (hmono : ShapeMapsMonotone N f g) {x y : Fin (2 * 1) → ℕ}
    (hy : y ∈ N 1) (hz : ![x 0, y 1] ∈ N 1) (hxy : x 0 < g 1 y)
    (hF : IsLeast {l | ![x 0, l] ∈ N 1 ∧ x 0 < g 1 ![x 0, l]} (f 1 x)) : f 1 x ≤ y 1 := by
  have hgz : g 1 ![x 0, y 1] = g 1 y :=
    le_antisymm (hmono.2 _ hz y hy (by simp)) (hmono.2 y hy _ hz (by simp))
  exact hF.2 ⟨hz, by rw [hgz]; exact hxy⟩

variable (hSol : ∀ x ∈ N 1, ∀ y ∈ N 1, y 1 < f 1 x ∨ x 0 < g 1 y)
  (hgal : ∀ x ∈ N 1, ∀ y ∈ N 1, x 0 < g 1 y → f 1 x ≤ y 1)
include hSol hgal

private theorem monotone_f_of_galConv
    (hv : ∀ x ∈ N 1, ∀ y ∈ N 1, f 1 y < f 1 x → ![1, f 1 y] ∈ N 1) :
    ∀ x ∈ N 1, ∀ y ∈ N 1, x 0 ≤ y 0 → f 1 x ≤ f 1 y := by
  intro x hx y hy hxy
  by_contra! h
  have hz := hv x hx y hy h
  rcases hSol y hy _ hz with h' | h'
  · simp at h'
  · have := hgal x hx _ hz (by omega)
    simp at this
    omega

private theorem monotone_g_of_galConv
    (hv : ∀ x ∈ N 1, ∀ y ∈ N 1, g 1 y < g 1 x → ![g 1 y, 1] ∈ N 1) :
    ∀ x ∈ N 1, ∀ y ∈ N 1, x 1 ≤ y 1 → g 1 x ≤ g 1 y := by
  intro x hx y hy hxy
  by_contra! h
  have hz := hv x hx y hy h
  have := hgal _ hz x hx (by simpa using h)
  rcases hSol _ hz y hy with h' | h'
  · omega
  · simp at h'

private theorem isLeast_g_of_galConv {y : Fin (2 * 1) → ℕ} (hy : y ∈ N 1)
    (hz : ![g 1 y, y 1] ∈ N 1) :
    IsLeast {l | ![l, y 1] ∈ N 1 ∧ y 1 < f 1 ![l, y 1]} (g 1 y) := by
  refine ⟨⟨hz, ?_⟩, fun l ⟨hl, hlt⟩ => ?_⟩
  · rcases hSol _ hz y hy with h | h
    · exact h
    · simp at h
  · by_contra! h
    have := hgal _ hl y hy (by simpa using h)
    omega

private theorem isLeast_f_of_galConv {x : Fin (2 * 1) → ℕ} (hx : x ∈ N 1)
    (hz : ![x 0, f 1 x] ∈ N 1) :
    IsLeast {l | ![x 0, l] ∈ N 1 ∧ x 0 < g 1 ![x 0, l]} (f 1 x) := by
  refine ⟨⟨hz, ?_⟩, fun l ⟨hl, hlt⟩ => ?_⟩
  · rcases hSol x hx _ hz with h | h
    · simp at h
    · simpa using h
  · simpa using hgal x hx _ hl (by simpa using hlt)

omit hgal in
private theorem tendsto_f_of_galConv {i : ℕ}
    (hv : ∀ l, 0 < l → ![l, i] ∈ N 1) (hv' : ∀ M, ![1, M + 1] ∈ N 1) :
    Tendsto (fun l => f 1 ![l, i]) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun M => ⟨g 1 ![1, M + 1] + 1, fun l hl => ?_⟩
  rcases hSol _ (hv l (by omega)) _ (hv' M) with h | h
  · simp at h
    omega
  · simp at h
    omega

omit hgal in
private theorem tendsto_g_of_galConv {j : ℕ}
    (hv : ∀ l, 0 < l → ![j, l] ∈ N 1) (hv' : ∀ M, ![M + 1, 1] ∈ N 1) :
    Tendsto (fun l => g 1 ![j, l]) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun M => ⟨f 1 ![M + 1, 1] + 1, fun l hl => ?_⟩
  rcases hSol _ (hv' M) _ (hv l (by omega)) with h | h
  · simp at h
    omega
  · simp at h
    omega

omit hgal in
private theorem tendsto_g_nhds_of_galConv {j m : ℕ} (hv : ∀ l, 0 < l → ![j, l] ∈ N 1)
    (hv' : ![m - 1, 1] ∈ N 1) (hm : 1 < m) (hbd : ∀ l, 0 < l → g 1 ![j, l] ≤ m) :
    Tendsto (fun l => g 1 ![j, l]) atTop (𝓝 m) := by
  refine tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨f 1 ![m - 1, 1] + 1, fun l hl => ?_⟩)
  have := hbd l (by omega)
  rcases hSol _ hv' _ (hv l (by omega)) with h | h
  · simp at h
    omega
  · simp at h
    omega

omit hgal in
private theorem tendsto_f_nhds_of_galConv {i n : ℕ} (hv : ∀ l, 0 < l → ![l, i] ∈ N 1)
    (hv' : ![1, n - 1] ∈ N 1) (hn : 1 < n) (hbd : ∀ l, 0 < l → f 1 ![l, i] ≤ n) :
    Tendsto (fun l => f 1 ![l, i]) atTop (𝓝 n) := by
  refine tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨g 1 ![1, n - 1] + 1, fun l hl => ?_⟩)
  have := hbd l (by omega)
  rcases hSol _ (hv l (by omega)) _ hv' with h | h
  · simp at h
    omega
  · simp at h
    omega

end Arithmetic

section Theorem119

variable {C : Set (List α)} {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ}

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.9, last paragraph, p. 594]** If `(N, f₀, g₀)`
has the properties of one of the types of Theorem 11.8 and `f₁`, `g₁` have the corresponding
properties of condition (2) of Theorem 11.9, then `Sol(N, f, g)` holds. Here every type is
allowed; for type `O` the statement is trivial since `N₁ = ∅`. The source gives no proof; this
proof is original. -/
theorem NonExtendableType.solidityCondition_of_maximalHolds (hab : a ≠ b)
    {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)} {τ : NonExtendableType} (hτ : τ.Holds N f g)
    (hτ' : τ.MaximalHolds N f g) : SolidityCondition a b N f g := by
  have hk : ∀ k, 2 ≤ k → N k = ∅ := by
    cases τ with
    | O => exact fun k hk => hτ.2.1 k (by omega)
    | FF => exact hτ.2.2.2.2
    | II => exact hτ.2.2
    | IF => exact hτ.2.2
    | FI => exact hτ.2.2
  intro k
  match k with
  | 0 =>
    intro x _ y _ t ht htk
    omega
  | 1 =>
    refine (solidityConditionAt_one_iff hab).2 fun x hx y hy => ?_
    by_contra! h
    cases τ with
    | O => rw [hτ.2.1 1 le_rfl] at hx; exact hx
    | FF =>
      obtain ⟨hmono, hform⟩ := hτ'
      by_cases hG : {l | ![l, y 1] ∈ N 1 ∧ y 1 < f 1 ![l, y 1]}.Nonempty
      · exact absurd (lt_of_isLeast_g hmono hx h.1 ((hform y hy).1 hG)) (by omega)
      · have := (hform y hy).2.1 (Set.not_nonempty_iff_eq_empty.1 hG)
        rw [hτ.2.2.2.1] at hx
        exact absurd hx.2.1 (by omega)
    | II => exact absurd (lt_of_isLeast_g hτ'.1 hx h.1 (hτ'.2.1 y hy)) (by omega)
    | IF =>
      obtain ⟨hmono, m, hN, hform, hlim⟩ := hτ'
      exact absurd (lt_of_isLeast_f hmono hy h.1 (hform x hx).1) (by omega)
    | FI =>
      obtain ⟨hmono, n, hN, hform, hlim⟩ := hτ'
      exact absurd (lt_of_isLeast_g hmono hx h.1 (hform y hy).1) (by omega)
  | k + 2 =>
    intro x hx
    rw [hk (k + 2) (by omega)] at hx
    exact hx.elim

private theorem eq_of_setOf_left_eq {m m' : ℕ} (hm : 1 < m)
    (h : {x : Fin (2 * 1) → ℕ | 0 < x 0 ∧ x 0 < m ∧ 0 < x 1} =
      {x | 0 < x 0 ∧ x 0 < m' ∧ 0 < x 1}) : m = m' := by
  have h₁ := (Set.ext_iff.1 h ![m - 1, 1]).1
  have h₂ := (Set.ext_iff.1 h ![m' - 1, 1]).2
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  omega

private theorem eq_of_setOf_right_eq {n n' : ℕ} (hn : 1 < n)
    (h : {x : Fin (2 * 1) → ℕ | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < n} =
      {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < n'}) : n = n' := by
  have h₁ := (Set.ext_iff.1 h ![1, n - 1]).1
  have h₂ := (Set.ext_iff.1 h ![1, n' - 1]).2
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  omega

/-- `NonExtendableType.maximalHolds_of_maximal` for type `FF`. -/
private theorem maximalHolds_of_maximal_FF (hab : a ≠ b) (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    (hτ : NonExtendableType.FF.Holds (blockShapes a b C) f g) :
    NonExtendableType.FF.MaximalHolds (blockShapes a b C) f g := by
  have hSol := (solidityConditionAt_one_iff hab).1 (h₂ 1)
  have hgal := galConv_of_maximal hab hmax hC h₁ h₂ h₃
  have hpos := fun x (hx : x ∈ blockShapes a b C 1) => h₁ 1 x hx
  obtain ⟨hN₀, hf₀, hg₀, hN₁, -⟩ := hτ
  have hr : ∀ x, x ∈ blockShapes a b C 1 ↔
      0 < x 0 ∧ x 0 < g 0 Fin.elim0 ∧ 0 < x 1 ∧ x 1 < f 0 Fin.elim0 := by
    rw [hN₁]; exact fun x => Iff.rfl
  have h2 : ∀ n m, 0 < n → 0 < m → altBlockWord a b n [] m ∈ C →
      n = f 0 Fin.elim0 ∧ m = g 0 Fin.elim0 :=
    fun n m hn hm hw => (h₃.shape_two hab h₁ hn hm hw).2
  have hg : ∀ x ∈ blockShapes a b C 1, g 1 x ≤ g 0 Fin.elim0 := fun x hx =>
    le_of_maximal_g hab hmax hC h₁ h₂ h₃ (fun y hy => ((hr y).1 hy).2.1) hx
      fun n m hn hm hw => by
        obtain ⟨rfl, rfl⟩ := h2 n m hn hm hw
        have := (hr x).1 hx
        omega
  have hf : ∀ x ∈ blockShapes a b C 1, f 1 x ≤ f 0 Fin.elim0 := fun x hx =>
    le_of_maximal_f hab hmax hC h₁ h₂ h₃ (fun y hy => ((hr y).1 hy).2.2.2) hx
      fun n m hn hm hw => by
        obtain ⟨rfl, rfl⟩ := h2 n m hn hm hw
        have := (hr x).1 hx
        omega
  have hv : ∀ x ∈ blockShapes a b C 1, g 1 x < g 0 Fin.elim0 →
      ![g 1 x, x 1] ∈ blockShapes a b C 1 := fun x hx h => by
    have := (hr x).1 hx
    have := hpos x hx
    simp only [hr, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  refine ⟨⟨monotone_f_of_galConv hSol hgal fun x hx y hy h => ?_,
    monotone_g_of_galConv hSol hgal fun x hx y hy h => ?_⟩, fun x hx => ⟨fun hne => ?_,
      fun hemp => ?_, hf x hx, hg x hx⟩⟩
  · have := hf x hx
    have := hpos y hy
    simp only [hr, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · have := hg x hx
    have := hpos y hy
    simp only [hr, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · obtain ⟨l, hl, hlt⟩ := hne
    refine isLeast_g_of_galConv hSol hgal hx (hv x hx ?_)
    have h₁ := (hr _).1 hl
    have h₂ : ¬ l < g 1 x := fun h => by have := hgal _ hl x hx (by simpa using h); omega
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, not_lt] at h₁ h₂
    omega
  · by_contra hne
    have := isLeast_g_of_galConv hSol hgal hx (hv x hx (lt_of_le_of_ne (hg x hx) hne))
    rw [hemp] at this
    exact this.1

/-- `NonExtendableType.maximalHolds_of_maximal` for type `IF`. -/
private theorem maximalHolds_of_maximal_IF (hab : a ≠ b) (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    (hτ : NonExtendableType.IF.Holds (blockShapes a b C) f g) :
    NonExtendableType.IF.MaximalHolds (blockShapes a b C) f g := by
  have hSol := (solidityConditionAt_one_iff hab).1 (h₂ 1)
  have hgal := galConv_of_maximal hab hmax hC h₁ h₂ h₃
  have hpos := fun x (hx : x ∈ blockShapes a b C 1) => h₁ 1 x hx
  obtain ⟨hN₀, ⟨m, hm, hN₁, -⟩, -⟩ := hτ
  have hr : ∀ j i, ![j, i] ∈ blockShapes a b C 1 ↔ 0 < j ∧ j < m ∧ 0 < i := by
    rw [hN₁]; simp
  have hg : ∀ x ∈ blockShapes a b C 1, g 1 x ≤ m := fun x hx =>
    le_of_maximal_g hab hmax hC h₁ h₂ h₃ (fun y hy => by rw [hN₁] at hy; exact hy.2.1) hx
      fun n m hn hm hw => by
        have := (h₃.shape_two hab h₁ hn hm hw).1
        rw [hN₀] at this
        exact this.elim
  refine ⟨⟨monotone_f_of_galConv hSol hgal fun x hx y hy h => ?_,
    monotone_g_of_galConv hSol hgal fun x hx y hy h => ?_⟩, m, hN₁, fun x hx => ⟨?_, hg x hx⟩,
      fun j hj hjm => ?_⟩
  · exact (hr _ _).2 ⟨one_pos, hm, (hpos y hy).1⟩
  · exact (hr _ _).2 ⟨(hpos y hy).2, by have := hg x hx; omega, one_pos⟩
  · have := hx
    rw [hN₁] at this
    exact isLeast_f_of_galConv hSol hgal hx ((hr _ _).2 ⟨this.1, this.2.1, (hpos x hx).1⟩)
  · exact tendsto_g_nhds_of_galConv hSol (fun l hl => (hr _ _).2 ⟨hj, hjm, hl⟩)
      ((hr _ _).2 ⟨by omega, by omega, one_pos⟩) hm
      fun l hl => hg _ ((hr _ _).2 ⟨hj, hjm, hl⟩)

/-- `NonExtendableType.maximalHolds_of_maximal` for type `FI`. -/
private theorem maximalHolds_of_maximal_FI (hab : a ≠ b) (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    (hτ : NonExtendableType.FI.Holds (blockShapes a b C) f g) :
    NonExtendableType.FI.MaximalHolds (blockShapes a b C) f g := by
  have hSol := (solidityConditionAt_one_iff hab).1 (h₂ 1)
  have hgal := galConv_of_maximal hab hmax hC h₁ h₂ h₃
  have hpos := fun x (hx : x ∈ blockShapes a b C 1) => h₁ 1 x hx
  obtain ⟨hN₀, ⟨n, hn, hN₁, -⟩, -⟩ := hτ
  have hr : ∀ j i, ![j, i] ∈ blockShapes a b C 1 ↔ 0 < j ∧ 0 < i ∧ i < n := by
    rw [hN₁]; simp
  have hf : ∀ x ∈ blockShapes a b C 1, f 1 x ≤ n := fun x hx =>
    le_of_maximal_f hab hmax hC h₁ h₂ h₃ (fun y hy => by rw [hN₁] at hy; exact hy.2.2) hx
      fun n m hn hm hw => by
        have := (h₃.shape_two hab h₁ hn hm hw).1
        rw [hN₀] at this
        exact this.elim
  refine ⟨⟨monotone_f_of_galConv hSol hgal fun x hx y hy h => ?_,
    monotone_g_of_galConv hSol hgal fun x hx y hy h => ?_⟩, n, hN₁, fun x hx => ⟨?_, hf x hx⟩,
      fun i hi hin => ?_⟩
  · exact (hr _ _).2 ⟨one_pos, (hpos y hy).1, by have := hf x hx; omega⟩
  · exact (hr _ _).2 ⟨(hpos y hy).2, one_pos, hn⟩
  · have := hx
    rw [hN₁] at this
    exact isLeast_g_of_galConv hSol hgal hx ((hr _ _).2 ⟨(hpos x hx).2, this.2.1, this.2.2⟩)
  · exact tendsto_f_nhds_of_galConv hSol (fun l hl => (hr _ _).2 ⟨hl, hi, hin⟩)
      ((hr _ _).2 ⟨one_pos, by omega, by omega⟩) hn
      fun l hl => hf _ ((hr _ _).2 ⟨hl, hi, hin⟩)

/-- The "only if" direction of Theorem 11.9: for a maximal solid code, the conditions of
`NonExtendableType.MaximalHolds` hold for its type. -/
theorem NonExtendableType.maximalHolds_of_maximal (hab : a ≠ b) (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) :
    τ.MaximalHolds (blockShapes a b C) f g := by
  have hSol := (solidityConditionAt_one_iff hab).1 (h₂ 1)
  have hgal := galConv_of_maximal hab hmax hC h₁ h₂ h₃
  have hpos := fun x (hx : x ∈ blockShapes a b C 1) => h₁ 1 x hx
  cases τ with
  | O => trivial
  | FF => exact maximalHolds_of_maximal_FF hab hmax hC h₁ h₂ h₃ hτ
  | II =>
    obtain ⟨-, hN₁, -⟩ := hτ
    have hr : ∀ j i, ![j, i] ∈ blockShapes a b C 1 ↔ 0 < j ∧ 0 < i := by
      rw [hN₁]; simp
    refine ⟨⟨monotone_f_of_galConv hSol hgal fun x hx y hy h => ?_,
      monotone_g_of_galConv hSol hgal fun x hx y hy h => ?_⟩, fun y hy => ?_, fun i hi => ?_,
        fun j hj => ?_⟩
    · exact (hr _ _).2 ⟨one_pos, (hpos y hy).1⟩
    · exact (hr _ _).2 ⟨(hpos y hy).2, one_pos⟩
    · exact isLeast_g_of_galConv hSol hgal hy ((hr _ _).2 ⟨(hpos y hy).2, (pos_of_mem_one hy).2⟩)
    · exact tendsto_f_of_galConv hSol (fun l hl => (hr _ _).2 ⟨hl, hi⟩)
        fun M => (hr _ _).2 ⟨one_pos, by omega⟩
    · exact tendsto_g_of_galConv hSol (fun l hl => (hr _ _).2 ⟨hj, hl⟩)
        fun M => (hr _ _).2 ⟨by omega, one_pos⟩
  | IF => exact maximalHolds_of_maximal_IF hab hmax hC h₁ h₂ h₃ hτ
  | FI => exact maximalHolds_of_maximal_FI hab hmax hC h₁ h₂ h₃ hτ

/-- The "if" direction of Theorem 11.9 for type `FF`. -/
private theorem maximal_of_maximalHolds_FF (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    (hτ : NonExtendableType.FF.Holds (blockShapes a b C) f g)
    (hτ' : NonExtendableType.FF.MaximalHolds (blockShapes a b C) f g) : Maximal IsSolid C := by
  have hmax := (maximal_isSolid_twoOrFourBlocks_iff hab hC).2 ⟨f, g, h₁, h₂, h₃, _, hτ⟩
  have hpos := fun x (hx : x ∈ blockShapes a b C 1) => h₁ 1 x hx
  obtain ⟨hN₀, -, -, hN₁, -⟩ := hτ
  obtain ⟨hmono, hform⟩ := hτ'
  have hr : ∀ j i, ![j, i] ∈ blockShapes a b C 1 ↔
      0 < j ∧ j < g 0 Fin.elim0 ∧ 0 < i ∧ i < f 0 Fin.elim0 := by
    rw [hN₁]; simp
  refine maximal_isSolid_of_galConv_two hab hX hmax h₃
    (h₃.mem_zero (z := Fin.elim0) (hN₀ ▸ trivial))
    (fun j i hj hi => by rw [hr]; omega) (fun x hx y hy hxy => ?_)
    (fun x hx => ⟨(hform x hx).2.2.1, (hform x hx).2.2.2⟩)
  have hz : ![x 0, y 1] ∈ blockShapes a b C 1 := by
    have hx' : ![x 0, x 1] ∈ blockShapes a b C 1 := by rwa [pair_eta]
    have hy' : ![y 0, y 1] ∈ blockShapes a b C 1 := by rwa [pair_eta]
    rw [hr] at hx' hy' ⊢
    omega
  refine le_of_lowerBounds_g hmono hx hz hxy ?_
  by_cases hne : {l | ![l, y 1] ∈ blockShapes a b C 1 ∧ y 1 < f 1 ![l, y 1]}.Nonempty
  · exact ((hform y hy).1 hne).2
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    simp

/-- The "if" direction of Theorem 11.9 for type `IF`. -/
private theorem maximal_of_maximalHolds_IF (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    (hτ : NonExtendableType.IF.Holds (blockShapes a b C) f g)
    (hτ' : NonExtendableType.IF.MaximalHolds (blockShapes a b C) f g) : Maximal IsSolid C := by
  have hmax := (maximal_isSolid_twoOrFourBlocks_iff hab hC).2 ⟨f, g, h₁, h₂, h₃, _, hτ⟩
  have hpos := fun x (hx : x ∈ blockShapes a b C 1) => h₁ 1 x hx
  obtain ⟨-, ⟨m, hm, hN₁, hinf⟩, -⟩ := hτ
  obtain ⟨hmono, m', hN₁', hform, -⟩ := hτ'
  obtain rfl := eq_of_setOf_left_eq hm (hN₁.symm.trans hN₁')
  have hr : ∀ j i, ![j, i] ∈ blockShapes a b C 1 ↔ 0 < j ∧ j < m ∧ 0 < i := by
    rw [hN₁]; simp
  refine maximal_isSolid_of_galConv_left hab hX hmax h₃ (Q := fun j => j < m)
    (fun j i hj hi => by rw [hr]; simp [hj, hi]) hm (fun x hx y hy hxy => ?_)
    (fun x hx j' _ hj' => (hj'.trans_le (hform x hx).2)) (fun p j i q hp hj hi hq hjm => ?_)
  · refine le_of_isLeast_f hmono hy ?_ hxy (hform x hx).1
    have : ![x 0, x 1] ∈ blockShapes a b C 1 := by rwa [pair_eta]
    exact (hr _ _).2 ⟨((hr _ _).1 this).1, ((hr _ _).1 this).2.1, (pos_of_mem_one hy).2⟩
  · obtain ⟨_, ⟨y, hy, rfl, hgy⟩, hpy⟩ := hinf.exists_gt p
    have hw := h₃.mem_one hy
    exact prefixHit_four_tail hp (hpos y hy).1 hw hpy.le (by omega)

/-- The "if" direction of Theorem 11.9 for type `FI`. -/
private theorem maximal_of_maximalHolds_FI (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    (hτ : NonExtendableType.FI.Holds (blockShapes a b C) f g)
    (hτ' : NonExtendableType.FI.MaximalHolds (blockShapes a b C) f g) : Maximal IsSolid C := by
  have hmax := (maximal_isSolid_twoOrFourBlocks_iff hab hC).2 ⟨f, g, h₁, h₂, h₃, _, hτ⟩
  have hpos := fun x (hx : x ∈ blockShapes a b C 1) => h₁ 1 x hx
  obtain ⟨-, ⟨n, hn, hN₁, hinf⟩, -⟩ := hτ
  obtain ⟨hmono, n', hN₁', hform, -⟩ := hτ'
  obtain rfl := eq_of_setOf_right_eq hn (hN₁.symm.trans hN₁')
  have hr : ∀ j i, ![j, i] ∈ blockShapes a b C 1 ↔ 0 < j ∧ 0 < i ∧ i < n := by
    rw [hN₁]; simp
  refine maximal_isSolid_of_galConv_right hab hX hmax h₃ (Q := fun i => i < n)
    (fun j i hj hi => by rw [hr]; simp [hj, hi]) hn (fun x hx y hy hxy => ?_)
    (fun x hx i _ hi => ((hform x hx).2.trans (not_lt.1 hi)))
    (fun p j i e hp hj hi he hin => ?_)
  · refine le_of_lowerBounds_g hmono hx ?_ hxy (hform y hy).1.2
    have : ![y 0, y 1] ∈ blockShapes a b C 1 := by rwa [pair_eta]
    exact (hr _ _).2 ⟨(pos_of_mem_one hx).1, ((hr _ _).1 this).2.1, ((hr _ _).1 this).2.2⟩
  · obtain ⟨_, ⟨y, hy, rfl, hfy⟩, hey⟩ := hinf.exists_gt e
    have hw := h₃.mem_one hy
    exact suffixHit_four_head he (hpos y hy).2 hw (by omega) hey.le

/-- The "if" direction of Theorem 11.9. -/
private theorem maximal_of_maximalHolds (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hC : C ⊆ twoOrFourBlocks a b) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g) (h₃ : UniqueWords a b C f g)
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g)
    (hτ' : τ.MaximalHolds (blockShapes a b C) f g) : Maximal IsSolid C := by
  have hmax := (maximal_isSolid_twoOrFourBlocks_iff hab hC).2 ⟨f, g, h₁, h₂, h₃, τ, hτ⟩
  have hpos := fun x (hx : x ∈ blockShapes a b C 1) => h₁ 1 x hx
  cases τ with
  | O =>
    obtain ⟨hN₀, hN₁, hO⟩ := hτ
    refine maximal_isSolid_of_galConv_two hab hX hmax h₃
      (h₃.mem_zero (z := Fin.elim0) (hN₀ ▸ trivial))
      (fun j i hj hi => ?_) (fun x hx => ?_) (fun x hx => ?_) <;>
      rw [hN₁ 1 le_rfl] at * <;> simp_all
    omega
  | FF => exact maximal_of_maximalHolds_FF hab hX hC h₁ h₂ h₃ hτ hτ'
  | II =>
    obtain ⟨-, hN₁, -⟩ := hτ
    obtain ⟨hmono, hform, -⟩ := hτ'
    have hr : ∀ j i, ![j, i] ∈ blockShapes a b C 1 ↔ 0 < j ∧ 0 < i := by
      rw [hN₁]; simp
    refine maximal_isSolid_of_galConv_left hab hX hmax h₃ (Q := fun _ => True)
      (fun j i hj hi => by rw [hr]; simp [hj, hi]) trivial (fun x hx y hy hxy => ?_)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ h => (h trivial).elim)
    exact le_of_lowerBounds_g hmono hx ((hr _ _).2 ⟨(pos_of_mem_one hx).1,
      (pos_of_mem_one hy).2⟩) hxy (hform y hy).2
  | IF => exact maximal_of_maximalHolds_IF hab hX hC h₁ h₂ h₃ hτ hτ'
  | FI => exact maximal_of_maximalHolds_FI hab hX hC h₁ h₂ h₃ hτ hτ'

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.9, pp. 593–594]** Let `a ≠ b` be the only
letters of the alphabet (`X = {0, 1}` in the source, with `0 = a`, `1 = b`) and
`C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺`, and let `N_k = blockShapes a b C k`. Then `C` is a maximal solid code
over the alphabet iff there are `f`, `g` as in Lemma 11.1 (positive on the `N_k`, satisfying
`Sol(N, f, g)`, and giving the only word of `C` of each shape in `N_k`) such that `(N, f, g)` is
of one of the types of Theorem 11.8 and satisfies the corresponding conditions of Theorem 11.9
(`NonExtendableType.MaximalHolds`): nothing more for type `O`, and condition (2) for the types
`FF`, `II`, `IF`, `FI`.

The source assumes `C ≠ ∅`; this is not needed (every type has `N₀ ≠ ∅` or `N₁ ≠ ∅`). The
source refers to [55] for the proof; this proof is original. Its core is the Galois-type
condition `x₁ < g₁(y) ↔ f₁(x) ≤ y₂` on `N₁` (one direction is `Sol`): if it fails, or a bound
`f₁ ≤ n`, `g₁ ≤ m` of the finite types fails, a word with six blocks can be added to `C`
(`isSolid_insert_sixBlocks`); conversely, under these conditions every word with at least six
blocks has an infix in `C` or overlaps a word of `C`, by a chain argument along its blocks. -/
theorem maximal_isSolid_iff_of_subset_twoOrFourBlocks (hab : a ≠ b)
    (hX : ∀ c : α, c = a ∨ c = b) (hC : C ⊆ twoOrFourBlocks a b) :
    Maximal IsSolid C ↔
      ∃ f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ,
        (∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) ∧
        SolidityCondition a b (blockShapes a b C) f g ∧
        (∀ k, ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
          {altBlockWord a b (f k x) (ofFn x) (g k x)}) ∧
        ∃ τ : NonExtendableType, τ.Holds (blockShapes a b C) f g ∧
          τ.MaximalHolds (blockShapes a b C) f g := by
  refine ⟨fun hmax => ?_, fun ⟨f, g, h₁, h₂, h₃, τ, hτ, hτ'⟩ =>
    maximal_of_maximalHolds hab hX hC h₁ h₂ h₃ hτ hτ'⟩
  have hmax' : Maximal (fun D => IsSolid D ∧ D ⊆ twoOrFourBlocks a b) C :=
    ⟨⟨hmax.1, hC⟩, fun D hD hCD => hmax.2 hD.1 hCD⟩
  obtain ⟨f, g, h₁, h₂, h₃, τ, hτ⟩ := (maximal_isSolid_twoOrFourBlocks_iff hab hC).1 hmax'
  exact ⟨f, g, h₁, h₂, h₃, τ, hτ,
    NonExtendableType.maximalHolds_of_maximal hab hmax hC h₁ h₂ h₃ hτ⟩

end Theorem119

end Cslib.Language
