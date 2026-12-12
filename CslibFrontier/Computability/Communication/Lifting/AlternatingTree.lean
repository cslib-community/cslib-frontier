/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.LevelCount
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic

/-!
# A binary alternating tree for the index gadget

The two players use opposite parities of levels. On a player's side, siblings
at that parity and their parent form a block. Within a block the parent vector
is all ones and the child vectors are unit vectors. A four-bit index and a
Boolean table can select a single child uniformly across the opposite block.

## Main results

* `Cslib.Communication.Lifting.exists_alternatingTree` constructs the one-coordinate
  matrices used for lifting degree to rank. At every non-root level, multiplication
  entrywise by the gadget moves the matrix from the next level sum to the diagonal
  at this level, in one fixed pair of bases. The construction works over any
  commutative ring, including fields of characteristic two.

This is an original construction for the monotone formula project.
-/

namespace Cslib.Communication.Lifting

open Matrix Finset

namespace AlternatingTree

variable {H : ℕ}

/-- The root is its own parent by convention. -/
private def parent (v : Vertex H) : Vertex H :=
  if h : level v < H then
    ⟨⟨level v + 1, by omega⟩, ⟨v.2.val / 2, by
      have hb := v.2.isLt
      change v.2.val < 2 ^ (H - level v) at hb
      change v.2.val / 2 < 2 ^ (H - (level v + 1))
      rw [show H - level v = H - (level v + 1) + 1 by omega, pow_succ] at hb
      omega⟩⟩
  else v

private theorem level_parent {v : Vertex H} (hv : level v < H) :
    level (parent v) = level v + 1 := by
  rw [parent, dite_eq_left hv]
  rfl

private def digit (v : Vertex H) : ℕ := v.2.val % 2

private theorem eq_of_parent_eq_of_digit_eq {u v : Vertex H}
    (hu : level u < H) (hv : level v < H)
    (hp : parent u = parent v) (hd : digit u = digit v) : u = v := by
  have hq := congrArg (fun x : Vertex H => x.2.val) hp
  rw [parent, dite_eq_left hu, parent, dite_eq_left hv] at hq
  change u.2.val / 2 = v.2.val / 2 at hq
  have hl := congrArg level hp
  rw [level_parent hu, level_parent hv] at hl
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  have hij : i = j := Fin.ext (Nat.succ.inj hl)
  subst j
  have hab : a = b := by
    change a.val / 2 = b.val / 2 at hq
    change a.val % 2 = b.val % 2 at hd
    exact Fin.ext (by omega)
  rw [hab]

/-- Side zero groups even-level children. Side one groups odd-level children. -/
private abbrev Child (s : ℕ) (v : Vertex H) : Prop :=
  level v < H ∧ level v % 2 = s

/-- Physical positions covered by the column indexed by `v` on side `s`. -/
private abbrev Covers (s : ℕ) (v u : Vertex H) : Prop :=
  u = v ∨ Child s u ∧ parent u = v

private def tag (s : ℕ) (u : Vertex H) : ℕ := (level u + s) / 2 % 2

private def pos (s : ℕ) (u : Vertex H) : ℕ :=
  if Child s u then digit u else 2

private def wire (s : ℕ) (u : Vertex H) : ℕ :=
  digit (if Child s u then parent u else u)

private theorem select {s : ℕ} {u t v : Vertex H}
    (hv : Child s v) (hu : Covers s (parent v) u) (ht : Covers (1 - s) v t) :
    (tag s u = tag (1 - s) t ↔ s = 0) ∧ (pos s u = wire (1 - s) t ↔ u = v) := by
  have hu' : level u = level v + 1 ∨ level u = level v := by
    rcases hu with rfl | ⟨h, e⟩
    · exact Or.inl (level_parent hv.1)
    · have h' := congrArg level e
      rw [level_parent h.1, level_parent hv.1] at h'
      omega
  have ht' : level t = level v ∨ level t + 1 = level v := by
    rcases ht with rfl | ⟨h, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (level_parent h.1).symm
  have hs := hv.2
  refine ⟨by unfold tag; omega, ?_⟩
  have hw : wire (1 - s) t = digit v := by
    rcases ht with rfl | ⟨h, rfl⟩
    · rw [wire, ite_eq_right (by unfold Child; omega)]
    · rw [wire, ite_eq_left h]
  rw [hw]
  constructor
  · intro h
    rw [pos] at h
    split at h
    · rename_i hchild
      apply eq_of_parent_eq_of_digit_eq hchild.1 hv.1 _ h
      exact hu.elim (fun e => by
        have hl := congrArg level e
        rw [level_parent hv.1] at hl
        have := hchild.2
        omega) And.right
    · unfold digit at h
      omega
  · rintro rfl
    rw [pos, ite_eq_left hv]

/-- Two bits for a position (including the parent), one wire bit and one tag bit. -/
private def row (u : Vertex H) : Fin 16 :=
  ⟨pos 0 u + 4 * wire 0 u + 8 * tag 0 u, by
    unfold pos wire tag digit
    split <;> omega⟩

private def table (t : Vertex H) (i : Fin 16) : Bool :=
  if i.val / 8 = tag 1 t then decide (i.val % 4 = wire 1 t)
  else decide (pos 1 t = i.val / 4 % 2)

private theorem table_row (u t : Vertex H) :
    table t (row u) = true ↔
      if tag 0 u = tag 1 t then pos 0 u = wire 1 t else pos 1 t = wire 0 u := by
  have hp : pos 0 u < 4 := by unfold pos digit; split <;> omega
  have hw : wire 0 u < 2 := Nat.mod_lt _ (by decide)
  have ht : (row u).val / 8 = tag 0 u := by unfold row; dsimp; omega
  have hp' : (row u).val % 4 = pos 0 u := by unfold row; dsimp; omega
  have hw' : (row u).val / 4 % 2 = wire 0 u := by unfold row; dsimp; omega
  simp only [table, ht, hp', hw']
  split <;> simp

private theorem selected {s : ℕ} {u t v : Vertex H} (hv : Child s v) :
    ((if s = 0 then table t (row u) else table u (row t)) = true ∧
      Covers s (parent v) u ∧ Covers (1 - s) v t) ↔
      Covers s v u ∧ Covers (1 - s) v t := by
  have sel (h₁ : Covers s (parent v) u) (h₂ : Covers (1 - s) v t) :
      (if s = 0 then table t (row u) else table u (row t)) = true ↔ u = v := by
    obtain ⟨htag, hpos⟩ := select hv h₁ h₂
    have hs := hv.2
    rcases show s = 0 ∨ s = 1 by omega with rfl | rfl
    · rw [ite_eq_left rfl, table_row, ite_eq_left (htag.mpr rfl)]
      exact hpos
    · have hne : tag 0 t ≠ tag 1 u := Ne.symm (mt htag.mp (by decide))
      rw [ite_eq_right (by decide), table_row, ite_eq_right hne]
      exact hpos
  constructor
  · rintro ⟨ht, h₁, h₂⟩
    exact ⟨Or.inl ((sel h₁ h₂).mp ht), h₂⟩
  · rintro ⟨hu, h₂⟩
    have he : u = v := by
      rcases hu with h | ⟨h, e⟩
      · exact h
      · have hl := congrArg level e
        rw [level_parent h.1] at hl
        have := h.2
        have := hv.2
        omega
    have h₁ : Covers s (parent v) u := by rw [he]; exact Or.inr ⟨hv, rfl⟩
    exact ⟨(sel h₁ h₂).mpr he, h₁, h₂⟩

private def left (v : Vertex H) := if level v % 2 = 0 then parent v else v
private def right (v : Vertex H) := if level v % 2 = 0 then v else parent v

private theorem selected_iff {v : Vertex H} (hv : level v < H) (u t : Vertex H) :
    (table t (row u) = true ∧ Covers 0 (left v) u ∧ Covers 1 (right v) t) ↔
      Covers 0 v u ∧ Covers 1 v t := by
  unfold left right
  split
  · next h => exact selected ⟨hv, h⟩
  · next h =>
    have hv' : Child 1 v := ⟨hv, by omega⟩
    have hg : (table t (row u) = true ∧ Covers 1 (parent v) t ∧ Covers 0 v u) ↔
        Covers 1 v t ∧ Covers 0 v u := selected hv'
    rw [@and_comm (Covers 0 v u) (Covers 1 (parent v) t), hg, and_comm]

variable (F : Type*) [CommRing F]

/-- Incidences of the children and their parents on one side. -/
private def edges (s : ℕ) : Matrix (Vertex H) (Vertex H) F :=
  of fun i j => if Child s i ∧ parent i = j then 1 else 0

private theorem edges_sq (s : ℕ) :
    (edges F s : Matrix (Vertex H) (Vertex H) F) * edges F s = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [edges, Matrix.of_apply]
  split
  · next h =>
    have hl := congrArg level h.2
    rw [level_parent h.1.1] at hl
    have := h.1.2
    rw [ite_eq_right (by unfold Child; omega), mul_zero]
  · exact zero_mul _

private theorem basis_inv (s : ℕ) :
    (1 + edges F s : Matrix (Vertex H) (Vertex H) F) * (1 - edges F s) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, edges_sq]
  simp

private theorem inv_basis (s : ℕ) :
    (1 - edges F s : Matrix (Vertex H) (Vertex H) F) * (1 + edges F s) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, edges_sq]
  simp

private theorem basis_entry (s : ℕ) (v u : Vertex H) :
    ((1 + edges F s).col v) u = if Covers s v u then 1 else (0 : F) := by
  change (1 + edges F s) u v = _
  rw [Matrix.add_apply, Matrix.one_apply, edges, Matrix.of_apply]
  by_cases hu : u = v
  · subst u
    have h : ¬ (Child s v ∧ parent v = v) := by
      intro he
      have hl := congrArg level he.2
      rw [level_parent he.1.1] at hl
      omega
    rw [ite_eq_right h, ite_eq_left rfl, ite_eq_left (Or.inl rfl), add_zero]
  · simp [Covers, hu]

private def term (u t : Vertex H) : Matrix (Vertex H) (Vertex H) F :=
  vecMulVec ((1 + edges F 0).col u) ((1 + edges F 1).col t)

private theorem term_entry (v w u t : Vertex H) :
    term F v w u t = if Covers 0 v u ∧ Covers 1 w t then 1 else 0 := by
  rw [term, vecMulVec_apply, basis_entry, basis_entry]
  split_ifs <;> simp_all

private theorem term_transform (u t a b : Vertex H) :
    ((1 - edges F 0) * term F u t * (1 - edges F 1)ᵀ : Matrix (Vertex H) (Vertex H) F) a b =
      if a = u ∧ b = t then 1 else 0 := by
  rw [term, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, ← col_mul_eq_mulVec_col,
    ← col_mul_eq_mulVec_col, inv_basis, inv_basis, vecMulVec_apply]
  change (1 : Matrix (Vertex H) (Vertex H) F) a u * (1 : Matrix (Vertex H) (Vertex H) F) b t = _
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

private def witness (j : ℕ) : Matrix (Vertex H) (Vertex H) F :=
  ∑ v : Vertex H with level v = j, term F (left v) (right v)

private theorem witness_gadget {j : ℕ} (hj : j < H) :
    (Matrix.of fun u t : Vertex H => if table t (row u) then witness F j u t else 0) =
      ∑ v : Vertex H with level v = j, term F v v := by
  ext u t
  rw [Matrix.of_apply, witness, Matrix.sum_apply, Matrix.sum_apply, Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : level v < H := (mem_filter.mp hv).2 ▸ hj
  simp only [term_entry, ← ite_and, selected_iff hv']

end AlternatingTree

open AlternatingTree

/-- In one common pair of bases, the `j`-th matrix is supported at level sum
`2*j+1`, but masking it by the index gadget gives the diagonal projector at level `j`.
Physical rows and columns can repeat gadget letters. In particular the alphabet
does not grow with the height `H` of the tree. -/
public theorem exists_alternatingTree (F : Type*) [CommRing F] (H : ℕ) :
    ∃ (x : Vertex H → Fin 16) (y : Vertex H → Fin 16 → Bool)
      (L R : Matrix (Vertex H) (Vertex H) F)
      (W : ℕ → Matrix (Vertex H) (Vertex H) F)
      (L' R' : Matrix (Vertex H) (Vertex H) F),
      L' * L = 1 ∧ R * R' = 1 ∧
      (∀ j, j < H → ∀ a b,
        (L * (Matrix.of fun s t => if y t (x s) then W j s t else 0) * R) a b =
          if a = b ∧ level a = j then 1 else 0) ∧
      (∀ j, j < H → ∀ a b, level a + level b ≠ 2 * j + 1 → (L * W j * R) a b = 0) := by
  refine ⟨row, table, 1 - edges F 0, (1 - edges F 1)ᵀ, witness F,
    1 + edges F 0, (1 + edges F 1)ᵀ, basis_inv F 0, ?_, ?_, ?_⟩
  · rw [← transpose_mul, basis_inv, transpose_one]
  · intro j hj a b
    rw [witness_gadget F hj, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    simp only [term_transform, ite_and, sum_ite_eq, mem_filter, mem_univ, true_and]
    split_ifs <;> grind
  · intro j hj a b hne
    rw [witness, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    apply sum_eq_zero
    intro v hv
    rw [term_transform, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    have h := (mem_filter.mp hv).2
    have hl := level_parent (v := v) (by omega)
    unfold left right at hne
    split at hne <;> omega

end Cslib.Communication.Lifting
