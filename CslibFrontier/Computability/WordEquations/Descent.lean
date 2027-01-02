/-
Copyright (c) 2027 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordEquations.ThreeBorders
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descent, a cubic form, and squares

This is Section 4 and Lemmas 5.3–5.4 of [AnthropicCryptoNotes2026WordEquations]. A single
admissible triple may follow any path of the Euclidean algorithm `S`, and may stop while it is
still large. Three linked triples `P`, `P'`, `P''` hold each other to one path: they keep applying
`S` until all their entries are `O(m)` (Proposition 4.1). The cubic form `N` is invariant under
`S`, so `N(P) = O(m³)`, however large `P` is (Corollary 4.2): linked admissible triples lie in a
narrowing horn.

Three adjacent points `P, P + e, P + 2e` of the horn (a `Row`) can only lie within distance
`O(m³)` of the origin, but can reach distance of order `m²`. With `m = 300u` this gives the
relation `Bound u v`, which holds when `v ≤ u²` and forces `v = O(u³)` (Lemma 5.3). Together with
four divisibility conditions it singles out `v = u²` for large `u` (Lemma 5.4).

## Main definitions

* `Cslib.WordEquations.Linked`: the triples `P`, `P'`, `P''` all have a property.
* `Cslib.WordEquations.N`: the cubic form `det(S²P, SP, P)`.
* `Cslib.WordEquations.Row`, `Cslib.WordEquations.Bound`: the relation `Bound(u, v)` of
  Section 5.

## Main results

* `Cslib.WordEquations.descent`: Proposition 4.1.
* `Cslib.WordEquations.horn`: Corollary 4.2.
* `Cslib.WordEquations.Bound.le_cube`, `Cslib.WordEquations.bound_of_le_sq`: Lemma 5.3.
* `Cslib.WordEquations.eq_sq_iff`: Lemma 5.4.

## References

* [Anthropic, *Word equations with length constraints are undecidable*, note 000192 of
  crypto-notes][AnthropicCryptoNotes2026WordEquations], Sections 4 and 5
-/

public section

namespace Cslib.WordEquations

variable {m u v : ℤ} {P : Triple}

/-! ### Linked triples -/

/-- The triple `P' = P + S²P`. -/
@[expose] def link₁ (P : Triple) : Triple := P + S (S P)

/-- The triple `P'' = SP + S²P`. -/
@[expose] def link₂ (P : Triple) : Triple := S P + S (S P)

theorem link₁_eq (P : Triple) : link₁ P = ![P 0 + P 2, P 0 - P 2, 2 * P 1 + P 2 - P 0] := by
  ext i; fin_cases i <;> simp [link₁, S_apply, -Matrix.add_cons] <;> omega

theorem link₂_eq (P : Triple) : link₂ P = ![P 1 + P 2, P 0 - P 1, P 1 - P 2] := by
  ext i; fin_cases i <;> simp [link₂, S_apply]

/-- The links are polynomials in `S`, and so they commute with it. -/
theorem link₁_commute : Function.Commute link₁ S := fun P => by simp only [link₁, map_add]

theorem link₂_commute : Function.Commute link₂ S := fun P => by simp only [link₂, map_add]

/-- The triples `P`, `P'` and `P''` all have the property `good`. -/
@[expose] def Linked (good : Triple → Prop) (P : Triple) : Prop :=
  good P ∧ good (link₁ P) ∧ good (link₂ P)

/-! ### Descent -/

/-- What the proof uses about the first entries `c₀, c₁, c₂, …` of the sequence
`P, P', P'', SP, SP', SP'', …`, whose member `Tⱼ` is the triple `(cⱼ, cⱼ₊₃, cⱼ₊₆)`. The last two
properties are (4.4): a difference of entries of one triple is an entry of a later triple, or
twice such an entry. -/
private structure Interleaved (c : ℕ → ℤ) : Prop where
  step : ∀ j, c (j + 9) = c j - c (j + 3) - c (j + 6)
  first_sub_second : ∀ j, c j - c (j + 3) = c (j + 5) ∨ c j - c (j + 3) = 2 * c (j + 5)
  first_sub_third : ∀ j, c j - c (j + 6) = c (j + 4) ∨ c j - c (j + 6) = 2 * c (j + 4)

namespace Interleaved

variable {c : ℕ → ℤ}

/-- The terms cannot all be positive, since then `c₀ > c₃ > c₆ > ⋯`. -/
private theorem exists_nonpos (hc : Interleaved c) : ∃ j, c j ≤ 0 := by
  by_contra! pos
  have falls (k : ℕ) : c (3 * k) ≤ c 0 - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hc.first_sub_second (3 * k)
      have := pos (3 * k + 5)
      rw [Nat.mul_succ]
      omega
  have := falls (c 0).toNat
  have := pos (3 * (c 0).toNat)
  omega

/-- The triple `Tⱼ` takes its step to `Tⱼ₊₃`, unless the new entry is below `m`. -/
private theorem next (hc : Interleaved c) {j : ℕ}
    (h : Admissible m ![c j, c (j + 3), c (j + 6)]) (large : m ≤ c (j + 9)) :
    Admissible m ![c (j + 3), c (j + 6), c (j + 9)] :=
  hc.step j ▸ h.subtract (hc.step j ▸ large)

/-- If the next two triples have positive entries, then the first entry of `Tⱼ` is its largest.
So the new entry is above `-m`. -/
private theorem not_forbidden (hc : Interleaved c) {j : ℕ}
    (h : Admissible m ![c j, c (j + 3), c (j + 6)]) (h₄ : 0 < c (j + 4)) (h₅ : 0 < c (j + 5)) :
    -m < c (j + 9) :=
  hc.step j ▸ h.largest (by have := hc.first_sub_second j; omega)
    (by have := hc.first_sub_third j; omega)

/-- Sooner or later, one of three consecutive admissible triples stops. -/
private theorem exists_stop (hc : Interleaved c)
    (start : ∀ i < 3, Admissible m ![c i, c (i + 3), c (i + 6)]) :
    ∃ j, (∀ i < 3, Admissible m ![c (j + i), c (j + i + 3), c (j + i + 6)]) ∧ c (j + 9) < m := by
  by_contra! never
  have forever (j) : ∀ i < 3, Admissible m ![c (j + i), c (j + i + 3), c (j + i + 6)] := by
    induction j with
    | zero => simpa using start
    | succ j ih => exact fun
      | 0, _ => ih 1 (by omega)
      | 1, _ => ih 2 (by omega)
      | 2, _ => hc.next (ih 0 (by omega)) (never j ih)
  obtain ⟨j, nonpos⟩ := hc.exists_nonpos
  have h := forever j 0 (by omega)
  exact absurd (h.1.trans (h.le_entry 0)) (by simp; omega)

/-- **No triple stops while it is large.** If `Tⱼ` stops, then the new entries of `Tⱼ₊₁` and
`Tⱼ₊₂` are small too. These are Steps 1 to 3 of the paper's proof, with `h = j + 9`. -/
private theorem small_at_stop (hc : Interleaved c) {j : ℕ}
    (h : ∀ i < 3, Admissible m ![c (j + i), c (j + i + 3), c (j + i + 6)])
    (stop : c (j + 9) < m) :
    |c (j + 9)| < m ∧ |c (j + 10)| < 3 * m ∧ |c (j + 11)| < 11 * m := by
  have T₀ : Admissible m ![c j, c (j + 3), c (j + 6)] := h 0 (by omega)
  have T₁ : Admissible m ![c (j + 1), c (j + 4), c (j + 7)] := h 1 (by omega)
  have T₂ : Admissible m ![c (j + 2), c (j + 5), c (j + 8)] := h 2 (by omega)
  have pos {P} (h : Admissible m P) (i) : 0 < P i := h.1.trans (h.le_entry i)
  -- Step 1: no new entry is badly negative.
  have above₀ : -m < c (j + 9) := hc.not_forbidden T₀ (pos T₁ 1) (pos T₂ 1)
  have above₁ : -m < c (j + 10) := hc.not_forbidden T₁ (pos T₂ 1) (pos T₀ 2)
  have above₂ : -m < c (j + 11) := hc.not_forbidden T₂ (pos T₀ 2) (pos T₁ 2)
  -- Step 2: if `Tⱼ₊₁` takes its step, the first two entries of the result are nearly equal, and
  -- the third is smaller.
  have below₁ : c (j + 10) < 3 * m := by
    by_contra large
    have T₄ : Admissible m ![c (j + 4), c (j + 7), c (j + 10)] :=
      hc.next T₁ (show m ≤ c (j + 10) by omega)
    have close := hc.first_sub_second (j + 4)
    have smaller := hc.first_sub_third (j + 4)
    have : 0 < c (j + 8) := pos T₂ 2
    have := T₄.one_dominates
    simp only [Nat.add_assoc, Nat.reduceAdd] at close smaller
    omega
  -- Step 3: if `Tⱼ₊₂` takes its step, all three entries of the result are nearly equal.
  have below₂ : c (j + 11) < 11 * m := by
    by_contra large
    have T₅ : Admissible m ![c (j + 5), c (j + 8), c (j + 11)] :=
      hc.next T₂ (show m ≤ c (j + 11) by omega)
    have close := hc.first_sub_second (j + 5)
    have close' := hc.first_sub_third (j + 5)
    have := T₅.one_dominates
    simp only [Nat.add_assoc, Nat.reduceAdd] at close close'
    omega
  simp only [abs_lt]
  omega

end Interleaved

/-- The first entries of the sequence (4.2): `P, P', P'', SP, SP', SP'', …` -/
private def firstEntries (P : Triple) : ℕ → ℤ
  | 0 => P 0
  | 1 => link₁ P 0
  | 2 => link₂ P 0
  | j + 3 => firstEntries (S P) j

/-- This is checked for `j = 0, 1, 2`, and passes from `j` to `j + 3` because it holds for every
`P`. -/
private theorem interleaved_firstEntries (P : Triple) : Interleaved (firstEntries P) := by
  constructor <;> intro j <;> induction P, j using firstEntries.induct
  any_goals assumption
  all_goals simp [firstEntries, link₁_eq, link₂_eq, S_apply]
  all_goals omega

/-- Any three consecutive terms determine some `SᵏP`, by combinations with coefficients `0` and
`±1`. -/
private theorem exists_iterate_le (P : Triple) (h : ℕ) : ∃ k, ∀ i, |(S^[k] P) i| ≤
    |firstEntries P h| + |firstEntries P (h + 1)| + |firstEntries P (h + 2)| := by
  induction P, h using firstEntries.induct with
  | case4 P j ih =>
    exact ih.elim fun k hk => ⟨k + 1, fun i => by rw [Function.iterate_succ_apply]; exact hk i⟩
  | _ P =>
    refine ⟨0, ?_⟩
    simp only [Function.iterate_zero, id_eq, firstEntries, Fin.isValue, link₁_eq, link₂_eq,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, S_apply, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      le_add_iff_nonneg_left, IsEmpty.forall_iff, and_true]
    simp only [abs_eq_max_neg]
    omega

/-- **Proposition 4.1.** Three linked admissible triples descend until they are small. -/
theorem descent (h : Linked (Admissible m) P) : ∃ k, ∀ i, |(S^[k] P) i| < 15 * m := by
  have start : ∀ i < 3,
      Admissible m ![firstEntries P i, firstEntries P (i + 3), firstEntries P (i + 6)] := by
    have entries (Q : Triple) : ![Q 0, S Q 0, S (S Q) 0] = Q := by ext i; fin_cases i <;> rfl
    intro i hi
    interval_cases i <;> simp only [firstEntries, link₁_commute _, link₂_commute _, entries]
    exacts [h.1, h.2.1, h.2.2]
  obtain ⟨j, admissible, stop⟩ := (interleaved_firstEntries P).exists_stop start
  obtain ⟨h₀, h₁, h₂⟩ := (interleaved_firstEntries P).small_at_stop admissible stop
  obtain ⟨k, hk⟩ := exists_iterate_le P (j + 9)
  exact ⟨k, fun i => (hk i).trans_lt ((add_lt_add (add_lt_add h₀ h₁) h₂).trans_eq (by ring))⟩

/-! ### The cubic form -/

/-- The cubic form `N(P) = det(S²P, SP, P)`. -/
@[expose] def N (P : Triple) : ℤ := (Matrix.of ![S (S P), S P, P]).det

/-- Equation (4.5). -/
theorem N_eq (P : Triple) : N P =
    P 0 ^ 3 + 2 * P 1 ^ 3 + P 2 ^ 3 - 2 * P 0 ^ 2 * P 1 - P 0 ^ 2 * P 2 + 2 * P 1 ^ 2 * P 2 +
      P 0 * P 2 ^ 2 + 2 * P 1 * P 2 ^ 2 - 2 * P 0 * P 1 * P 2 := by
  simp [N, Matrix.det_fin_three, S_apply]
  ring

/-- The form is invariant under `S`. -/
theorem N_S (P : Triple) : N (S P) = N P := by
  simp [N_eq, S_apply]
  ring

theorem N_iterate (k : ℕ) (P : Triple) : N (S^[k] P) = N P :=
  congrFun (Function.iterate_invariant (g := N) (funext N_S) k) P

/-- The absolute values of the coefficients of `N` sum to `14`. -/
private theorem abs_N_le {M : ℤ} (h : ∀ i, |P i| ≤ M) : |N P| ≤ 14 * M ^ 3 := by
  have term (i j k) : -M ^ 3 ≤ P i * P j * P k ∧ P i * P j * P k ≤ M ^ 3 := by
    have nonneg := (abs_nonneg _).trans (h 0)
    rw [← abs_le, abs_mul, abs_mul, show M ^ 3 = M * M * M by ring]
    gcongr <;> apply h
  rw [N_eq, abs_le]
  constructor <;> linarith [term 0 0 0, term 1 1 1, term 2 2 2, term 0 0 1, term 0 0 2,
    term 1 1 2, term 0 2 2, term 1 2 2, term 0 1 2]

/-- **Corollary 4.2.** Linked admissible triples lie in the horn `N(P) = O(m³)`. -/
theorem horn (h : Linked (Admissible m) P) : |N P| < 5 * 10 ^ 4 * m ^ 3 := by
  obtain ⟨k, small⟩ := descent h
  have pos : 0 < m ^ 3 := pow_pos h.1.1 3
  calc |N P| = |N (S^[k] P)| := by rw [N_iterate]
    _ ≤ 14 * (15 * m) ^ 3 := abs_N_le fun i => (small i).le
    _ < 5 * 10 ^ 4 * m ^ 3 := by linarith

/-! ### How fast the powers of `S` grow

The Tribonacci numbers bound the entries of `Sᵏe` from above, and the first entry of `S⁻ᵏQ` from
below. -/

/-- The vector `e = (0, 0, 1)`. -/
@[expose] def e : Triple := ![0, 0, 1]

/-- The Tribonacci numbers `0, 0, 1, 1, 2, 4, 7, …`. The paper's `tₖ` is `tribonacci (k + 2)`. -/
private def tribonacci : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 1
  | k + 3 => tribonacci (k + 2) + tribonacci (k + 1) + tribonacci k

/-- From `t₀` on, each number is positive and at least the sum of the two before it. So
`tₖ₊₁ ≤ 2tₖ`. -/
private theorem tribonacci_growth (k : ℕ) :
    1 ≤ tribonacci (k + 2) ∧ tribonacci k + tribonacci (k + 1) ≤ tribonacci (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [Nat.add_assoc, Nat.reduceAdd, tribonacci]
    omega

/-- Some `tₖ` lies between `u` and `2u`. -/
private theorem exists_tribonacci_between {u : ℕ} (hu : 1 ≤ u) :
    ∃ k, u ≤ tribonacci (k + 3) ∧ tribonacci (k + 3) ≤ 2 * u := by
  induction u, hu using Nat.le_induction with
  | base => exact ⟨0, by decide⟩
  | succ u _ ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases enough : u + 1 ≤ tribonacci (k + 3)
    · exact ⟨k, by omega⟩
    · have := tribonacci_growth k
      exact ⟨k + 1, by simp only [Nat.add_assoc, Nat.reduceAdd, tribonacci] at *; omega⟩

/-- The entries of `Sᵏe` are at most `tₖ₋₂`, `tₖ₋₁` and `tₖ` in absolute value. -/
private theorem abs_iterate_e_le (k : ℕ) : |(S^[k] e) 0| ≤ tribonacci k ∧
    |(S^[k] e) 1| ≤ tribonacci (k + 1) ∧ |(S^[k] e) 2| ≤ tribonacci (k + 2) := by
  induction k with
  | zero => simp [e, tribonacci]
  | succ k ih =>
    rw [Function.iterate_succ_apply', S_apply]
    simp [abs_le, tribonacci, Nat.add_assoc] at ih ⊢
    omega

/-- If `Q` has no negative entries, then the entries of `S⁻ᵏQ` are at least `tₖ`, `tₖ₋₁` and
`tₖ₋₂` times its first entry. -/
private theorem le_iterate_symm {Q : Triple} (h₁ : 0 ≤ Q 1) (h₂ : 0 ≤ Q 2) (k : ℕ) :
    tribonacci (k + 2) * Q 0 ≤ (S.symm^[k] Q) 0 ∧ tribonacci (k + 1) * Q 0 ≤ (S.symm^[k] Q) 1 ∧
      tribonacci k * Q 0 ≤ (S.symm^[k] Q) 2 := by
  induction k with
  | zero => simp [tribonacci, h₁, h₂]
  | succ k ih =>
    rw [Function.iterate_succ_apply', S_symm_apply]
    simp [tribonacci, Nat.add_assoc, add_mul]
    omega

/-- For a suitable number `k` of steps, `S⁻ᵏ` stretches by at least `u`, while `Sᵏe` is still at
most `2u`. -/
private theorem exists_number_of_steps {u : ℤ} (hu : 1 ≤ u) : ∃ k, (∀ i, |(S^[k] e) i| ≤ 2 * u) ∧
    ∀ Q : Triple, (∀ i, 0 ≤ Q i) → u * Q 0 ≤ (S.symm^[k] Q) 0 := by
  obtain ⟨k, lower, upper⟩ :
      ∃ k, u.toNat ≤ tribonacci (k + 2) ∧ tribonacci (k + 2) ≤ 2 * u.toNat :=
    (exists_tribonacci_between (by omega)).elim fun k hk => ⟨k + 1, hk⟩
  refine ⟨k, fun i => ?_, fun Q hQ => le_trans ?_ (le_iterate_symm (hQ 1) (hQ 2) k).1⟩
  · have := abs_iterate_e_le k
    have := tribonacci_growth k
    match i with
    | 0 | 1 | 2 => omega
  · exact mul_le_mul_of_nonneg_right (by omega) (hQ 0)

/-! ### An upper bound -/

/-- The nine triples (5.1) are admissible: those linked to `P`, to `P + e` and to `P + 2e`. -/
@[expose] def Row (m : ℤ) (P : Triple) : Prop := ∀ j : ℕ, j < 3 → Linked (Admissible m) (P + j • e)

/-- The relation `Bound(u, v)`: for `m = 300u`, there is a row that reaches as far as `v`. -/
@[expose] def Bound (u v : ℤ) : Prop := ∃ x y z : ℕ, v ≤ x ∧ Row (300 * u) ![x, y, z]

/-- The second difference of the cubic form has degree one. -/
private theorem N_second_difference (P : Triple) :
    N (P + 2 • e) - 2 * N (P + 1 • e) + N (P + 0 • e) = 2 * P 0 + 4 * P 1 + 6 * P 2 + 6 := by
  simp only [N_eq, Pi.add_apply, Pi.smul_apply]
  simp [e]
  ring

private theorem Row.le_entry (h : Row m P) (i : Fin 3) : m ≤ P i := by
  simpa using (h 0 (by omega)).1.le_entry i

/-- So the bound on `N` passes to `P` itself. -/
private theorem Row.first_lt (h : Row m P) : P 0 < 10 ^ 5 * m ^ 3 := by
  have inside (j) (hj : j < 3) := abs_lt.1 (horn (h j hj))
  have hm : 1 ≤ m := (h 0 (by omega)).1.1
  linarith [N_second_difference P, (inside 0 (by omega)).2, (inside 1 (by omega)).1,
    (inside 2 (by omega)).2, h.le_entry 1, h.le_entry 2]

/-- **Lemma 5.3(a).** The relation `Bound(u, v)` forces `v = O(u³)`. -/
theorem Bound.le_cube (h : Bound u v) (hu : 1 ≤ u) : v ≤ 3 * 10 ^ 12 * u ^ 3 := by
  obtain ⟨x, y, z, reach, row⟩ := h
  have far : (x : ℤ) < 10 ^ 5 * (300 * u) ^ 3 := row.first_lt
  have : 0 < u ^ 3 := pow_pos hu 3
  linarith

/-! ### A row can reach order `m²` -/

/-- Lemma 3.5 for three linked triples. -/
private theorem linked_of_nested_iterate {k : ℕ} (hm : 1 ≤ m) (h : Linked (Nested m) (S^[k] P)) :
    Linked (Admissible m) P := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  rw [link₁_commute.iterate_right k] at h₁
  rw [link₂_commute.iterate_right k] at h₂
  exact ⟨admissible_of_nested_iterate hm h₀, admissible_of_nested_iterate hm h₁,
    admissible_of_nested_iterate hm h₂⟩

/-- The triples linked to `Q = 200u (7, 4, 2)` are nested, and stay so if each entry of `Q` moves
by at most `4u`. -/
private theorem linked_nested_near {d : Triple} (hu : 1 ≤ u) (small : ∀ i, |d i| ≤ 4 * u) :
    Linked (Nested (300 * u)) (![1400 * u, 800 * u, 400 * u] + d) := by
  have := abs_le.1 (small 0)
  have := abs_le.1 (small 1)
  have := abs_le.1 (small 2)
  simp only [Linked, Nested, link₁_eq, link₂_eq, Pi.add_apply, Matrix.cons_val]
  omega

/-- Run the algorithm backwards from three points near `Q`, chosen so that they end one unit
apart. -/
private theorem exists_far_row (hu : 1 ≤ u) : ∃ P, u ^ 2 ≤ P 0 ∧ Row (300 * u) P := by
  obtain ⟨k, small, stretch⟩ := exists_number_of_steps hu
  let Q : Triple := ![1400 * u, 800 * u, 400 * u]
  refine ⟨S.symm^[k] Q, ?_, fun j hj => ?_⟩
  · calc u ^ 2 ≤ u * (1400 * u) := by linarith [sq_nonneg u]
      _ ≤ (S.symm^[k] Q) 0 := stretch Q (by simp [Q, Fin.forall_fin_succ]; omega)
  · have near : Linked (Nested (300 * u)) (S^[k] (S.symm^[k] Q + j • e)) := by
      rw [iterate_map_add, iterate_map_nsmul, Function.LeftInverse.iterate S.apply_symm_apply]
      refine linked_nested_near hu fun i => ?_
      have := abs_le.1 (small i)
      rw [Pi.smul_apply, nsmul_eq_mul, abs_le]
      interval_cases j <;> omega
    exact linked_of_nested_iterate (by omega) near

/-- **Lemma 5.3(b).** The relation `Bound(u, v)` holds whenever `v ≤ u²`. -/
theorem bound_of_le_sq (hu : 1 ≤ u) (h : v ≤ u ^ 2) : Bound u v := by
  obtain ⟨P, far, row⟩ := exists_far_row hu
  have natural (i) : ((P i).toNat : ℤ) = P i := by have := row.le_entry i; omega
  refine ⟨(P 0).toNat, (P 1).toNat, (P 2).toNat, by omega, ?_⟩
  rwa [natural, natural, natural, show ![P 0, P 1, P 2] = P by ext i; fin_cases i <;> rfl]

/-! ### From the upper bound to squares -/

/-- The four divisibility conditions determine `6v` modulo `u(u + 1)(u + 2)(u + 3)`. The cofactor
is the third difference of the four quotients. -/
private theorem product_dvd_of_four_conditions (h : ∀ j : ℕ, j < 4 → u + j ∣ v + j * u) :
    u * (u + 1) * (u + 2) * (u + 3) ∣ 6 * (v - u ^ 2) := by
  obtain ⟨q₀, h₀⟩ := h 0 (by omega)
  obtain ⟨q₁, h₁⟩ := h 1 (by omega)
  obtain ⟨q₂, h₂⟩ := h 2 (by omega)
  obtain ⟨q₃, h₃⟩ := h 3 (by omega)
  push_cast at h₀ h₁ h₂ h₃
  exact ⟨q₀ - 3 * q₁ + 3 * q₂ - q₃, by
    linear_combination (u + 1) * (u + 2) * (u + 3) * h₀ - 3 * u * (u + 2) * (u + 3) * h₁
      + 3 * u * (u + 1) * (u + 3) * h₂ - u * (u + 1) * (u + 2) * h₃⟩

/-- For `u ≥ K`, the bound of order `u³` lies below all the wrong values. -/
@[expose] def K : ℕ := 2 * 10 ^ 13

/-- **Lemma 5.4.** For large `u`, the bound and four divisibility conditions single out the
square. -/
theorem eq_sq_iff (hu : K ≤ u) (hv : 0 ≤ v) :
    v = u ^ 2 ↔ Bound u v ∧ ∀ j : ℕ, j < 4 → u + j ∣ v + j * u := by
  have large : 2 * 10 ^ 13 ≤ u := hu
  have pos : 1 ≤ u := by omega
  refine ⟨fun h => ⟨bound_of_le_sq pos h.le, fun j _ => ⟨u, by rw [h]; ring⟩⟩,
    fun ⟨bound, dvd⟩ => ?_⟩
  have small : |6 * (v - u ^ 2)| < u * (u + 1) * (u + 2) * (u + 3) :=
    calc |6 * (v - u ^ 2)| < 2 * 10 ^ 13 * u * u * u := by
          have : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ pos (by omega)
          have : 0 < u ^ 2 := pow_pos pos 2
          have := bound.le_cube pos
          rw [abs_lt]
          constructor <;> linarith
      _ ≤ u * (u + 1) * (u + 2) * (u + 3) := by gcongr <;> omega
  have := Int.eq_zero_of_abs_lt_dvd (product_dvd_of_four_conditions dvd) small
  omega

end Cslib.WordEquations
