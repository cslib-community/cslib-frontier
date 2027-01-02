/-
Copyright (c) 2027 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.List.Infix

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three borders run a Euclidean algorithm

This is Section 3 of [AnthropicCryptoNotes2026WordEquations]. Take a word of length
`x + y + z − m` with borders of lengths `x − m`, `y − m` and `z − m` that are followed by three
distinct letters (`Realizes`, Definition 3.1). If `x` is the largest entry, then `x − y − z > −m`;
if moreover `x − y − z ≥ m`, then the longest border is a word of the same kind for the triple
`S(x, y, z) = (y, z, x − y − z)` (Lemma 3.3). As in the paper, both facts are proved for a weaker
condition, the solvability of a system of six equations (`Admissible`, Definition 3.2). Conversely,
such words can be built by running the algorithm backwards (Lemma 3.5).

The paper's indices `1, 2, 3` are `0, 1, 2` here, and are read modulo `3`.

## Main definitions

* `Cslib.WordEquations.Triple`, `Cslib.WordEquations.S`: triples of integers and the step of the
  Euclidean algorithm.
* `Cslib.WordEquations.BorderSystem`, `Cslib.WordEquations.Admissible`: solutions of the system
  (3.2), and admissible triples (Definition 3.2).
* `Cslib.WordEquations.Realizes` (Definition 3.1), `Cslib.WordEquations.Nested`
  (Definition 3.4).

## Main results

* `Cslib.WordEquations.Admissible.rotate`, `Cslib.WordEquations.Admissible.reflect`: symmetries
  of admissibility.
* `Cslib.WordEquations.Admissible.largest`: Lemma 3.3(a).
* `Cslib.WordEquations.Admissible.subtract`: Lemma 3.3(b).
* `Cslib.WordEquations.ordered_of_nested_iterate`,
  `Cslib.WordEquations.admissible_of_nested_iterate`: Lemma 3.5.

## References

* [Anthropic, *Word equations with length constraints are undecidable*, note 000192 of
  crypto-notes][AnthropicCryptoNotes2026WordEquations], Section 3
-/

public section

namespace Cslib.WordEquations

open Function

/-! ### Words -/

section Words

variable {α : Type*} {u v x y : List α}

/-- Levi's lemma: two factorizations of a word overlap in a middle piece. -/
private theorem levi (h : u ++ v = x ++ y) (le : u.length ≤ x.length) :
    ∃ w, x = u ++ w ∧ v = w ++ y := by
  obtain ⟨w, rfl⟩ := List.prefix_of_prefix_length_le ⟨v, h⟩ ⟨y, rfl⟩ le
  exact ⟨w, rfl, by simpa using h⟩

/-- Two prefixes of a word agree wherever both have a letter. -/
private theorem prefixes_agree (h : u ++ v = x ++ y) {t : ℕ} (hu : t < u.length)
    (hx : t < x.length) : u[t]? = x[t]? := by
  rw [← List.getElem?_append_left hu (l₂ := v), h, List.getElem?_append_left hx]

/-- The letter that follows a prefix can be read off any longer prefix. -/
private theorem letter_after_prefix {a : α} (h : u ++ a :: v = x ++ y)
    (lt : u.length < x.length) : x[u.length]? = some a := by
  rw [← List.getElem?_append_left lt (l₂ := y), ← h]
  simp

/-- The word `u z = z v` has period `|u|`, so the first letter of `v` is the letter of `u` in
position `|z| mod |u|`. -/
theorem letter_of_period {z : List α} (h : u ++ z = z ++ v) (pos : 0 < u.length) :
    u[z.length % u.length]? = v[0]? := by
  have period : (u ++ z).HasPeriod u.length := by
    simpa [List.HasPeriod] using ⟨v, h.symm⟩
  rw [← List.getElem?_append_left (Nat.mod_lt _ pos) (l₂ := z),
    period.getElem?_mod _ _ _ (by simpa using pos), h]
  simp [List.getElem?_append_right]

/-- A word commutes with its powers. -/
theorem exists_commuting_power (u : List α) (q : ℕ) :
    ∃ z, u ++ z = z ++ u ∧ z.length = u.length * q := by
  induction q with
  | zero => exact ⟨[], by simp⟩
  | succ q ih =>
    obtain ⟨z, comm, length⟩ := ih
    exact ⟨z ++ u, by rw [← List.append_assoc, comm], by
      rw [List.length_append, length, Nat.mul_succ]⟩

end Words

/-! ### Half of the system

The six equations (3.2) fall into two halves, which are exchanged by the reflection that swaps `A`
with `B` and the index `2` with the index `3`. This is what the proof of Lemma 3.3 says about one
half; the words have the paper's names. -/

section Half

variable {α : Type*} {A₁ A₂ A₃ B₂ B₃ L₁ L₂ R₁ V₃ : List α} {a₃ : α}

/-- Three of the six equations, when the first border is longer than the third. -/
private structure Half (A₁ A₂ A₃ B₂ B₃ L₁ L₂ R₁ R₃ : List α) : Prop where
  first : A₁ ++ R₁ = L₂ ++ A₂
  second : A₃ ++ R₃ = L₁ ++ A₁
  third : B₃ ++ R₃ = L₂ ++ B₂
  lengths : B₃.length < A₁.length ∧ A₁.length ≤ L₂.length

/-- `B₃` is a prefix of `A₁`, which is a prefix of `L₂`. The pieces between them are `a₃C` and
`M`. -/
private theorem Half.factor (h : Half A₁ A₂ A₃ B₂ B₃ L₁ L₂ R₁ (a₃ :: V₃)) :
    ∃ C M, A₁ = B₃ ++ a₃ :: C ∧ L₂ = A₁ ++ M ∧ R₁ = M ++ A₂ ∧ V₃ = C ++ (M ++ B₂) := by
  obtain ⟨M, hL, hR⟩ := levi h.first h.lengths.2
  have third : (B₃ ++ [a₃]) ++ V₃ = A₁ ++ (M ++ B₂) := by simpa [hL] using h.third
  obtain ⟨C, hA, hV⟩ := levi third (by have := h.lengths; simp; omega)
  exact ⟨C, M, by simpa using hA, hL, hR, hV⟩

/-- If `t = ℓ₂ + ℓ₃ − ℓ₁` is not negative, then the letter of `B₂` in position `t` is `a₃`. -/
private theorem Half.letter (h : Half A₁ A₂ A₃ B₂ B₃ L₁ L₂ R₁ (a₃ :: V₃)) {t : ℕ}
    (ht : t + A₁.length = B₂.length + B₃.length) : B₂[t]? = some a₃ := by
  obtain ⟨C, M, rfl, rfl, rfl, rfl⟩ := h.factor
  -- Both `a₃C` and `B₂` are suffixes of the word in the second equation.
  obtain ⟨T, rfl⟩ : a₃ :: C <:+ B₂ :=
    List.suffix_of_suffix_length_le (l₃ := L₁ ++ (B₃ ++ a₃ :: C)) ⟨L₁ ++ B₃, by simp⟩
      ⟨A₃ ++ a₃ :: C ++ M, by simpa using h.second⟩ (by simp at ht ⊢; omega)
  obtain rfl : t = T.length := by simp at ht; omega
  simp

/-- If `ℓ₁ ≥ p₁`, then the three equations still hold when the last `p₁` letters of `A₁`, `L₂` and
`R₃` are deleted. Both sides of the third equation become `A₁`. -/
private theorem Half.shorten (h : Half A₁ A₂ A₃ B₂ B₃ L₁ L₂ R₁ (a₃ :: V₃))
    (long : L₂.length + B₂.length ≤ 2 * A₁.length) :
    ∃ A₁' L₂' V₃', A₁' ++ R₁ = L₂' ++ A₂ ∧ A₃ ++ a₃ :: V₃' = L₁ ++ A₁' ∧
      B₃ ++ a₃ :: V₃' = L₂' ++ B₂ ∧ L₂'.length + B₂.length = A₁.length ∧
      A₁'.length + L₂.length = A₁.length + L₂'.length := by
  obtain ⟨C, M, hA, rfl, rfl, rfl⟩ := h.factor
  -- Both `M B₂` and `A₁` are suffixes of the word in the second equation.
  obtain ⟨A₁', rfl⟩ : M ++ B₂ <:+ A₁ :=
    List.suffix_of_suffix_length_le (l₃ := L₁ ++ A₁) ⟨A₃ ++ a₃ :: C, by simpa using h.second⟩
      ⟨L₁, rfl⟩ (by simp at long ⊢; omega)
  refine ⟨A₁', A₁' ++ M, C, by simp, ?_, by simp [hA], by simp; omega, by simp; omega⟩
  exact List.append_cancel_right (bs := M ++ B₂) (by simpa using h.second)

end Half

/-! ### Triples and the system (3.2) -/

/-- A triple of integers, written `![x, y, z]`. -/
abbrev Triple := Fin 3 → ℤ

/-- One step of the Euclidean algorithm, `S(x, y, z) = (y, z, x − y − z)`. -/
@[expose] def S : Triple ≃+ Triple where
  toFun P := ![P 1, P 2, P 0 - P 1 - P 2]
  invFun P := ![P 0 + P 1 + P 2, P 0, P 1]
  left_inv P := by ext i; fin_cases i <;> simp
  right_inv P := by ext i; fin_cases i <;> simp; omega
  map_add' P Q := by ext i; fin_cases i <;> simp; omega

theorem S_apply (P : Triple) : S P = ![P 1, P 2, P 0 - P 1 - P 2] := rfl

theorem S_symm_apply (P : Triple) : S.symm P = ![P 0 + P 1 + P 2, P 0, P 1] := rfl

variable {α : Type*} {a : Fin 3 → α} {m x y z : ℤ} {P : Triple}

/-- A solution of the system (3.2) with the lengths attached to `P`, in which `Rᵢ = aᵢVᵢ`. The
lengths of the `Rᵢ` follow from the equations. -/
structure BorderSystem (a : Fin 3 → α) (m : ℤ) (P : Triple) where
  /-- The words `Aᵢ`. -/
  A : Fin 3 → List α
  /-- The words `Bᵢ`. -/
  B : Fin 3 → List α
  /-- The words `Lᵢ`. -/
  L : Fin 3 → List α
  /-- The words `Vᵢ`, with `Rᵢ = aᵢVᵢ`. -/
  V : Fin 3 → List α
  eq_A : ∀ i, A i ++ a i :: V i = L (i + 1) ++ A (i + 1)
  eq_B : ∀ i, L i ++ B i = B (i + 1) ++ a (i + 1) :: V (i + 1)
  length_A : ∀ i, (A i).length = P i - m
  length_B : ∀ i, (B i).length = P i - m
  length_L : ∀ i, (L i).length = P (i + 1) + P (i + 2)

/-- **Definition 3.2.** The system (3.2) has a solution, over some alphabet, in which `R₁, R₂, R₃`
begin with three distinct letters. The paper's standing assumption `m ≥ 1` is part of the
definition. -/
@[expose] def Admissible (m : ℤ) (P : Triple) : Prop :=
  1 ≤ m ∧ ∃ (α : Type) (a : Fin 3 → α), Injective a ∧ Nonempty (BorderSystem a m P)

/-- The nine lengths, written out. -/
private theorem BorderSystem.lengths (s : BorderSystem a m ![x, y, z]) :
    (s.A 0).length = x - m ∧ (s.A 1).length = y - m ∧ (s.A 2).length = z - m ∧
    (s.B 0).length = x - m ∧ (s.B 1).length = y - m ∧ (s.B 2).length = z - m ∧
    (s.L 0).length = y + z ∧ (s.L 1).length = z + x ∧ (s.L 2).length = x + y :=
  ⟨s.length_A 0, s.length_A 1, s.length_A 2, s.length_B 0, s.length_B 1, s.length_B 2,
    s.length_L 0, s.length_L 1, s.length_L 2⟩

/-- The entries of an admissible triple are at least `m`. -/
theorem Admissible.le_entry (h : Admissible m P) (i : Fin 3) : m ≤ P i := by
  obtain ⟨_, _, _, _, ⟨s⟩⟩ := h
  have := s.length_A i
  omega

/-- The system is unchanged by a cyclic shift of the indices. -/
theorem Admissible.rotate (h : Admissible m ![x, y, z]) : Admissible m ![y, z, x] := by
  obtain ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  have shift : ![y, z, x] = fun i => ![x, y, z] (i + 1) := by ext i; fin_cases i <;> rfl
  exact shift ▸ ⟨hm, α, fun i => a (i + 1), distinct.comp (add_left_injective 1), ⟨{
    A i := s.A (i + 1), B i := s.B (i + 1), L i := s.L (i + 1), V i := s.V (i + 1)
    eq_A _ := s.eq_A _, eq_B _ := s.eq_B _, length_A _ := s.length_A _,
    length_B _ := s.length_B _
    length_L i := add_right_comm i 1 2 ▸ s.length_L (i + 1) }⟩⟩

/-- The system is also unchanged by the reflection that exchanges `A` with `B` and the last two
indices. So admissibility does not depend on the order of the entries. -/
theorem Admissible.reflect (h : Admissible m ![x, y, z]) : Admissible m ![x, z, y] := by
  obtain ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  exact ⟨hm, α, fun i => a (-i), distinct.comp neg_injective, ⟨{
    A i := s.B (-i), B i := s.A (-i), L i := s.L (-i), V i := s.V (-i)
    eq_A := fun | 0 => (s.eq_B 2).symm | 1 => (s.eq_B 1).symm | 2 => (s.eq_B 0).symm
    eq_B := fun | 0 => (s.eq_A 2).symm | 1 => (s.eq_A 1).symm | 2 => (s.eq_A 0).symm
    length_A := fun | 0 => s.length_B 0 | 1 => s.length_B 2 | 2 => s.length_B 1
    length_B := fun | 0 => s.length_A 0 | 1 => s.length_A 2 | 2 => s.length_A 1
    length_L := fun
      | 0 => (s.length_L 0).trans (add_comm ..)
      | 1 => (s.length_L 2).trans (add_comm ..)
      | 2 => (s.length_L 1).trans (add_comm ..) }⟩⟩

/-! ### The subtraction step -/

/-- Two borders that are followed by different letters have different lengths. -/
private theorem Admissible.ne (h : Admissible m ![x, y, z]) : x ≠ y := by
  obtain ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  have lengths := s.lengths
  have h₀ : (s.L 2)[(s.B 0).length]? = some (a 0) :=
    letter_after_prefix (u := s.B 0) (s.eq_B 2).symm (by omega)
  have h₁ : (s.L 2)[(s.A 1).length]? = some (a 1) :=
    letter_after_prefix (x := s.L 2) (s.eq_A 1) (by omega)
  intro same
  rw [show (s.B 0).length = (s.A 1).length by omega, h₁] at h₀
  exact distinct.ne (by decide) (Option.some.inj h₀)

/-- The two halves of the system, when the first border is the longest. -/
private theorem BorderSystem.halves (s : BorderSystem a m ![x, y, z]) (hm : 1 ≤ m) (hy : y < x)
    (hz : z < x) :
    Half (s.A 0) (s.A 1) (s.A 2) (s.B 1) (s.B 2) (s.L 0) (s.L 1) (a 0 :: s.V 0)
      (a 2 :: s.V 2) ∧
    Half (s.B 0) (s.B 2) (s.B 1) (s.A 2) (s.A 1) (s.L 0) (s.L 2) (a 0 :: s.V 0)
      (a 1 :: s.V 1) := by
  have lengths := s.lengths
  exact ⟨⟨s.eq_A 0, s.eq_A 2, (s.eq_B 1).symm, by omega⟩,
    ⟨(s.eq_B 2).symm, (s.eq_B 0).symm, s.eq_A 1, by omega⟩⟩

/-- **Lemma 3.3(a).** The largest entry is at least the sum of the other two, up to an error below
`m`. -/
theorem Admissible.largest (h : Admissible m ![x, y, z]) (hy : y ≤ x) (hz : z ≤ x) :
    -m < x - y - z := by
  have ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  obtain ⟨half, reflected⟩ :=
    s.halves hm (lt_of_le_of_ne hy h.ne.symm) (lt_of_le_of_ne hz h.rotate.rotate.ne)
  have lengths := s.lengths
  by_contra forbidden
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = y + z - x - m := ⟨(y + z - x - m).toNat, by omega⟩
  -- These two words differ in position `t`, although both are prefixes of `L 0`.
  have hB : (s.B 1)[t]? = some (a 2) := half.letter (by omega)
  have hA : (s.A 2)[t]? = some (a 1) := reflected.letter (by omega)
  have := half.lengths
  have := reflected.lengths
  rw [prefixes_agree reflected.second (by omega) (by omega)] at hB
  rw [prefixes_agree half.second (by omega) (by omega), hB] at hA
  exact distinct.ne (by decide) (Option.some.inj hA)

/-- Lemma 3.3(a), whichever entry is the largest. -/
theorem Admissible.one_dominates (h : Admissible m ![x, y, z]) :
    -m < x - y - z ∨ -m < y - z - x ∨ -m < z - x - y := by
  have := h.largest
  have := h.rotate.largest
  have := h.rotate.rotate.largest
  omega

/-- **Lemma 3.3(b).** If `x − y − z ≥ m`, then `S(x, y, z)` is admissible too. -/
theorem Admissible.subtract (h : Admissible m ![x, y, z]) (large : m ≤ x - y - z) :
    Admissible m ![y, z, x - y - z] := by
  obtain ⟨hm, α, a, distinct, ⟨s⟩⟩ := h
  have lengths := s.lengths
  obtain ⟨half, reflected⟩ := s.halves hm (by omega) (by omega)
  -- Delete the last `y + z` letters of six of the words.
  obtain ⟨A₀, L₁, V₂, e₁, e₂, e₃, _⟩ := half.shorten (by omega)
  obtain ⟨B₀, L₂, V₁, e₄, e₅, e₆, _⟩ := reflected.shorten (by omega)
  exact Admissible.rotate ⟨hm, α, a, distinct, ⟨{
    A := ![A₀, s.A 1, s.A 2], B := ![B₀, s.B 1, s.B 2], L := ![s.L 0, L₁, L₂]
    V := ![s.V 0, V₁, V₂]
    eq_A := fun | 0 => e₁ | 1 => e₆ | 2 => e₂
    eq_B := fun | 0 => e₅.symm | 1 => e₃.symm | 2 => e₄.symm
    length_A := by simp [Fin.forall_fin_succ]; omega
    length_B := by simp [Fin.forall_fin_succ]; omega
    length_L := by simp [Fin.forall_fin_succ]; omega }⟩⟩

/-! ### Constructing admissible triples -/

/-- The word `W` has a suffix `U` of length `ℓ` such that `U a` is a prefix. -/
def HasBorder (W : List α) (ℓ : ℤ) (a : α) : Prop :=
  ∃ U : List α, U.length = ℓ ∧ U <:+ W ∧ U ++ [a] <+: W

/-- A border of a border is a border. -/
private theorem HasBorder.trans {U W : List α} {ℓ : ℤ} {a b : α} (h : HasBorder U ℓ a)
    (border : U <:+ W ∧ U ++ [b] <+: W) : HasBorder W ℓ a :=
  let ⟨U', length, suffix, pre⟩ := h
  ⟨U', length, suffix.trans border.1, pre.trans ((List.prefix_append ..).trans border.2)⟩

/-- **Definition 3.1.** The word `W` has three borders, with the lengths attached to `P`, that are
followed by distinct letters. -/
def Realizes (W : List α) (m : ℤ) (P : Triple) : Prop :=
  W.length = P 0 + P 1 + P 2 - m ∧ ∃ a : Fin 3 → α, Injective a ∧ ∀ i, HasBorder W (P i - m) (a i)

/-- A realized triple is admissible: take `Aᵢ` and `Bᵢ` to be the border `Uᵢ`. -/
theorem Realizes.admissible {α : Type} {W : List α} (h : Realizes W m P) (hm : 1 ≤ m) :
    Admissible m P := by
  obtain ⟨total, a, distinct, borders⟩ := h
  have factor (i) : ∃ U L V : List α, U.length = P i - m ∧ L ++ U = W ∧ U ++ a i :: V = W :=
    let ⟨U, length, ⟨L, hL⟩, V, hV⟩ := borders i
    ⟨U, L, V, length, hL, by simpa using hV⟩
  choose U L V length hL hV using factor
  refine ⟨hm, α, a, distinct, ⟨U, U, L, V, by simp [hL, hV], by simp [hL, hV], length, length,
    fun i => ?_⟩⟩
  have : (L i).length + (U i).length = W.length := by rw [← hL i, List.length_append]
  have : P i + P (i + 1) + P (i + 2) = P 0 + P 1 + P 2 := by fin_cases i <;> simp <;> omega
  have := length i
  omega

/-- **Definition 3.4.** Each border fits twice, with a gap, into the next longer border or into
the word. -/
@[expose] def Nested (m : ℤ) (P : Triple) : Prop :=
  m ≤ P 2 ∧ 2 * P 2 - P 1 < m ∧ 2 * P 1 - P 0 < m ∧ P 0 - P 1 - P 2 < m

/-- The word `U a Z U` can have any length above `2|U|`. -/
private theorem exists_word_with_border (U : List α) (a : α) (n : ℤ) (gap : 2 * U.length < n) :
    ∃ W : List α, W.length = n ∧ U <:+ W ∧ U ++ [a] <+: W :=
  ⟨U ++ [a] ++ List.replicate (n.toNat - 2 * U.length - 1) a ++ U, by simp; omega, ⟨_, rfl⟩,
    ⟨_, (List.append_assoc ..).symm⟩⟩

/-- A nested triple is realized by a word. -/
private theorem Nested.realized (h : Nested m P) : ∃ W : List (Fin 3), Realizes W m P := by
  unfold Nested at h
  obtain ⟨U₂, l₂⟩ : ∃ U : List (Fin 3), U.length = P 2 - m :=
    ⟨.replicate (P 2 - m).toNat 0, by simp; omega⟩
  obtain ⟨U₁, l₁, b₂⟩ := exists_word_with_border U₂ 2 (P 1 - m) (by omega)
  obtain ⟨U₀, l₀, b₁⟩ := exists_word_with_border U₁ 1 (P 0 - m) (by omega)
  obtain ⟨W, total, b₀⟩ := exists_word_with_border U₀ 0 (P 0 + P 1 + P 2 - m) (by omega)
  exact ⟨W, total, id, injective_id, fun
    | 0 => ⟨U₀, l₀, b₀⟩
    | 1 => .trans ⟨U₁, l₁, b₁⟩ b₀
    | 2 => .trans (.trans ⟨U₂, l₂, b₂⟩ b₁) b₀⟩

/-- The subtraction step can be undone, by overlapping two copies of a word along its third
border. -/
private theorem Realizes.undo {W : List α} (h : Realizes W m (S P)) :
    ∃ W' : List α, Realizes W' m P := by
  obtain ⟨total, a, distinct, borders⟩ := h
  obtain ⟨U, length, ⟨L, rfl⟩, pre⟩ := borders 2
  have border : L ++ U <:+ L ++ (L ++ U) ∧ L ++ U ++ [a 2] <+: L ++ (L ++ U) :=
    ⟨⟨L, rfl⟩, by simpa using pre⟩
  simp only [List.length_append, Nat.cast_add, Fin.isValue, S_apply, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_add_sub_cancel,
    add_sub_cancel] at total length
  exact ⟨L ++ (L ++ U), by simp; omega, fun i => a (i + 2), distinct.comp (add_left_injective 2),
    fun
    | 0 => ⟨L ++ U, by simp; omega, border⟩
    | 1 => (borders 0).trans border
    | 2 => (borders 1).trans border⟩

/-- **Lemma 3.5.** If `SᵏP` is nested for some `k`, then `x > y > z ≥ m`. -/
theorem ordered_of_nested_iterate {k : ℕ} (hm : 1 ≤ m) (h : Nested m (S^[k] P)) :
    P 1 < P 0 ∧ P 2 < P 1 ∧ m ≤ P 2 := by
  induction k generalizing P with
  | zero =>
    simp only [Function.iterate_zero_apply, Nested] at h
    omega
  | succ k ih =>
    have := ih (by rwa [Function.iterate_succ_apply] at h)
    simp only [S_apply, Matrix.cons_val] at this
    omega

/-- **Lemma 3.5.** If `SᵏP` is nested for some `k`, then `P` is realized by a word. -/
theorem realized_of_nested_iterate {k : ℕ} (h : Nested m (S^[k] P)) :
    ∃ W : List (Fin 3), Realizes W m P := by
  induction k generalizing P with
  | zero => exact h.realized
  | succ k ih =>
    exact (ih (by rwa [Function.iterate_succ_apply] at h)).elim fun _ hW => hW.undo

/-- In particular, such a triple is admissible. -/
theorem admissible_of_nested_iterate {k : ℕ} (hm : 1 ≤ m) (h : Nested m (S^[k] P)) :
    Admissible m P :=
  (realized_of_nested_iterate h).elim fun _ hW => hW.admissible hm

end Cslib.WordEquations
