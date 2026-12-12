/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.OneOut
public import CslibFrontier.Computability.Communication.Rectangle
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Computability.Communication.OneOutLowerBound
import CslibFrontier.Foundations.Data.Fintype.EmbeddingExtend
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.GCongr
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Computability.Communication.Protocol.Depth

/-!
# The one-out-of-`k` lower bound at every arity

[ChukhinKulikovMihajlinSmal2026], Corollary 1.4 (§1.1 and §5, printed pp. 2 and 12;
PDF pp. 3 and 13). For Boolean functions, `ecomplexityFun_le_mul_oneOut` proves
`CC(F) ≤ 19 · CC(OneOut_k(F)) + 10 ⌊log₂ n⌋` for `n ≥ 1` and
`1 ≤ k ≤ min {|X|, |Y|}`. The loss is zero at `n = 1`.
The auxiliary total-relation bound `ecomplexity_le_mul_oneOut` has a separate output-size term.

The proof follows the source. A protocol `p` of depth `d` for `OneOut_k(R)` answers only at the
coordinates named at its leaves (`leafIndices`), at most `2 ^ d` of them. Restricting to these
`r` coordinates, and filling the other coordinates with fixed distinct inputs
(`Function.Embedding.exists_extend_of_card_le`), solves `OneOut_r(R)` in depth `d`
(`exists_solves_leafIndices`). Theorem 1.2 with arity `r` then costs `18 ⌈log₂ r⌉ ≤ 18 d`.

The formula-depth half of Corollary 1.4 is `Cslib.Circuits.Boolean.partialFormulaDepth_le_mul`.

## Main definitions

* `Cslib.Communication.OneOut.leafIndices`: the coordinates named at the leaves of a protocol.

## Main results

* `exists_index_restriction` bounds the error of a coordinate restriction by the missing
  output mass on the extended inputs. `ecomplexity_le_of_indices` uses only attainable indices.

* `Cslib.Communication.OneOut.exists_solves_leafIndices`: the protocol restricted to the
  coordinates named at its leaves.
* `Cslib.Communication.OneOut.ecomplexity_le_mul_oneOut`: the auxiliary total-relation bound.
* `Cslib.Communication.OneOut.ecomplexityFun_le_mul_oneOut`: Corollary 1.4 for Boolean functions.
-/

public section

namespace Cslib.Communication.OneOut

open Protocol

variable {X Y Z : Type*} {k : ℕ}

/-- The coordinates named at the leaves of a protocol for the one-out-of-`k` problem. -/
@[expose] def leafIndices (p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z)) : Finset (Fin k) :=
  Finset.univ.image fun i => (p.leafOutput i).index

/-- A protocol of depth `d` names at most `2 ^ d` coordinates at its leaves. -/
theorem card_leafIndices_le (p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z)) :
    (leafIndices p).card ≤ 2 ^ p.depth :=
  Finset.card_image_le.trans (by simpa using p.leafCount_le_two_pow_depth)

/-- Every run answers at a coordinate named at a leaf. -/
theorem index_run_mem_leafIndices (p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z))
    (x : Fin k ↪ X) (y : Fin k ↪ Y) : (p.run x y).index ∈ leafIndices p := by
  rw [run_eq_leafOutput_leaf]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Some coordinate is named at a leaf. -/
theorem card_leafIndices_pos (p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z)) :
    0 < (leafIndices p).card :=
  Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, p.leafCount_pos⟩)⟩

variable {R : X → Y → Z → Prop}

open scoped Classical in
/-- Original restriction to a nonempty menu of coordinates. The omitted coordinates are
filled locally by distinct inputs. Under any joint law on the shorter inputs, the failure
probability is bounded by the mass of outputs outside the menu on these extensions. -/
theorem exists_index_restriction [Fintype X] [Fintype Y]
    (hX : k ≤ Fintype.card X) (hY : k ≤ Fintype.card Y)
    {p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z)}
    (hp : p.Solves (Relation R) Set.univ Set.univ)
    (I : Finset (Fin k)) (hI : 0 < I.card) :
    ∃ (q : Protocol (Fin I.card ↪ X) (Fin I.card ↪ Y) (Answer I.card Z))
      (f : (Fin I.card ↪ X) → Fin k ↪ X) (g : (Fin I.card ↪ Y) → Fin k ↪ Y),
      q.depth = p.depth ∧
      (∀ x j, f x (I.orderIsoOfFin rfl j) = x j) ∧
      (∀ y j, g y (I.orderIsoOfFin rfl j) = y j) ∧
      (∀ x y, (p.run (f x) (g y)).index ∈ I → Relation R x y (q.run x y)) ∧
      ∀ μ : PMF ((Fin I.card ↪ X) × (Fin I.card ↪ Y)),
        μ.toOuterMeasure {u | ¬ Relation R u.1 u.2 (q.run u.1 u.2)} ≤
          μ.toOuterMeasure {u | (p.run (f u.1) (g u.2)).index ∉ I} := by
  set σ := I.orderIsoOfFin rfl
  let e : Fin I.card ↪ Fin k := (σ.toEquiv.toEmbedding).trans (Function.Embedding.subtype _)
  have he (j : Fin I.card) : e j = (σ j : Fin k) := rfl
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  let extX (x : Fin I.card ↪ X) : Fin k ↪ X :=
    (Function.Embedding.exists_extend_of_card_le e x (hcard.trans_le hX)).choose
  let extY (y : Fin I.card ↪ Y) : Fin k ↪ Y :=
    (Function.Embedding.exists_extend_of_card_le e y (hcard.trans_le hY)).choose
  have hextX (x : Fin I.card ↪ X) (j) : extX x (e j) = x j :=
    (Function.Embedding.exists_extend_of_card_le e x (hcard.trans_le hX)).choose_spec j
  have hextY (y : Fin I.card ↪ Y) (j) : extY y (e j) = y j :=
    (Function.Embedding.exists_extend_of_card_le e y (hcard.trans_le hY)).choose_spec j
  let back (i : Fin k) : Fin I.card :=
    if h : i ∈ I then σ.symm ⟨i, h⟩ else ⟨0, hI⟩
  have hback {i : Fin k} (h : i ∈ I) : e (back i) = i := by
    simp only [back, h, dite_true, he, OrderIso.apply_symm_apply]
  let q := (p.comap extX extY).map fun a => (⟨back a.index, a.value⟩ : Answer I.card Z)
  have hgood (x : Fin I.card ↪ X) (y : Fin I.card ↪ Y)
      (hmem : (p.run (extX x) (extY y)).index ∈ I) : Relation R x y (q.run x y) := by
    have hr := hp (extX x) trivial (extY y) trivial
    simp only [q, Relation, run_map, run_comap] at hr ⊢
    rw [← hextX x, ← hextY y, hback hmem]
    exact hr
  exact ⟨q, extX, extY, by simp [q], hextX, hextY, hgood,
    fun μ => μ.toOuterMeasure.mono fun u hu hmem => hu (hgood u.1 u.2 hmem)⟩

open scoped Classical in
/-- **Restriction to the coordinates named at the leaves** (proof of
[ChukhinKulikovMihajlinSmal2026], Corollary 1.4, printed p. 12; PDF p. 13). If `p` solves the
one-out-of-`k` problem and both players have at least `k` inputs, then the one-out-of-`r`
problem, for the number `r` of coordinates named at the leaves of `p`, has a protocol of at most
the same depth: the players place their `r` inputs at those coordinates, fill the others with
distinct inputs by a fixed rule, and run `p`. -/
theorem exists_solves_leafIndices [Fintype X] [Fintype Y]
    (hX : k ≤ Fintype.card X) (hY : k ≤ Fintype.card Y)
    {p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z)}
    (hp : p.Solves (Relation R) Set.univ Set.univ) :
    ∃ q : Protocol (Fin (leafIndices p).card ↪ X) (Fin (leafIndices p).card ↪ Y)
      (Answer (leafIndices p).card Z),
      q.Solves (Relation R) Set.univ Set.univ ∧ q.depth ≤ p.depth := by
  obtain ⟨q, f, g, hd, -, -, hgood, -⟩ :=
    exists_index_restriction hX hY hp _ (card_leafIndices_pos p)
  exact ⟨q, fun x _ y _ => hgood x y (index_run_mem_leafIndices p (f x) (g y)), hd.le⟩

/-- Original support-sensitive simulation. A menu containing every attainable output index
costs only the logarithm of its size, even if other indices occur on unreachable leaves. -/
theorem ecomplexity_le_of_indices [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y]
    (htotal : ∀ x y, ∃ z, R x y z) {n : ℕ} (hX : Fintype.card X ≤ 2 ^ n)
    (hY : Fintype.card Y ≤ 2 ^ n) (hkX : k ≤ Fintype.card X) (hkY : k ≤ Fintype.card Y)
    {p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z)}
    (hp : p.Solves (Relation R) Set.univ Set.univ)
    (I : Finset (Fin k)) (hI : 0 < I.card) (hmem : ∀ x y, (p.run x y).index ∈ I) :
    ecomplexity R Set.univ Set.univ ≤
      max (p.depth : ℕ∞) (Nat.clog 2 (Fintype.card Z) : ℕ) +
        (18 * Nat.clog 2 I.card + 3 * Nat.clog 2 (n + 1) + 3 : ℕ) := by
  obtain ⟨q, f, g, hd, -, -, hgood, -⟩ := exists_index_restriction hkX hkY hp I hI
  have hq : q.Solves (Relation R) Set.univ Set.univ :=
    fun x _ y _ => hgood x y (hmem (f x) (g y))
  refine (ecomplexity_le_oneOut (k := I.card) htotal hX hY).trans ?_
  exact add_le_add (max_le_max ((ecomplexity_le_depth hq).trans_eq (by rw [hd])) le_rfl) le_rfl

/-- `⌈log₂ |leafIndices p|⌉` is at most the depth of `p`. -/
private theorem clog_card_leafIndices_le (p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z)) :
    Nat.clog 2 (leafIndices p).card ≤ p.depth :=
  Nat.clog_le_of_le_pow (card_leafIndices_le p)

/-- Auxiliary total-relation bound used to prove Corollary 1.4 of
[ChukhinKulikovMihajlinSmal2026]. Let `R` be a total
relation on finite nonempty types with `|X|, |Y| ≤ 2ⁿ`, and let `k ≤ min {|X|, |Y|}`. Then
`CC(R) ≤ 19 · CC(OneOut_k(R)) + ⌈log₂ |Z|⌉ + 3 ⌈log₂ (n + 1)⌉ + 3`: a lower bound
`CC(OneOut_k(R)) ≥ CC(R)/19 - O(log |Z| + log n)` at every positive input width. For `k = 0` the
one-out problem has no answers and complexity `⊤`. -/
theorem ecomplexity_le_mul_oneOut [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y]
    (htotal : ∀ x y, ∃ z, R x y z) {n : ℕ} (hX : Fintype.card X ≤ 2 ^ n)
    (hY : Fintype.card Y ≤ 2 ^ n) (hkX : k ≤ Fintype.card X) (hkY : k ≤ Fintype.card Y) :
    ecomplexity R Set.univ Set.univ ≤
      19 * ecomplexity (Relation (k := k) R) Set.univ Set.univ +
        (Nat.clog 2 (Fintype.card Z) + 3 * Nat.clog 2 (n + 1) + 3 : ℕ) := by
  by_cases h : ∃ p : Protocol (Fin k ↪ X) (Fin k ↪ Y) (Answer k Z),
      p.Solves (Relation R) Set.univ Set.univ
  · obtain ⟨p, hp, hpd⟩ := exists_solves_depth_eq_ecomplexity h
    have hlog := clog_card_leafIndices_le p
    rw [← hpd]
    refine (ecomplexity_le_of_indices htotal hX hY hkX hkY hp _ (card_leafIndices_pos p)
      (index_run_mem_leafIndices p)).trans ?_
    calc max (p.depth : ℕ∞) ((Nat.clog 2 (Fintype.card Z) : ℕ) : ℕ∞) +
          ((18 * Nat.clog 2 (leafIndices p).card + 3 * Nat.clog 2 (n + 1) + 3 : ℕ) : ℕ∞)
        ≤ max (p.depth : ℕ∞) ((Nat.clog 2 (Fintype.card Z) : ℕ) : ℕ∞) +
          ((18 * p.depth + 3 * Nat.clog 2 (n + 1) + 3 : ℕ) : ℕ∞) := by
          gcongr
      _ ≤ 19 * (p.depth : ℕ∞) +
          ((Nat.clog 2 (Fintype.card Z) + 3 * Nat.clog 2 (n + 1) + 3 : ℕ) : ℕ∞) := by
          have hmax : ((max p.depth (Nat.clog 2 (Fintype.card Z)) : ℕ) : ℕ∞) =
              max (p.depth : ℕ∞) (Nat.clog 2 (Fintype.card Z) : ℕ) :=
            Monotone.map_max fun _ _ h => Nat.cast_le.mpr h
          rw [← hmax]
          exact_mod_cast (by omega : max p.depth (Nat.clog 2 (Fintype.card Z)) +
            (18 * p.depth + 3 * Nat.clog 2 (n + 1) + 3) ≤
              19 * p.depth + (Nat.clog 2 (Fintype.card Z) + 3 * Nat.clog 2 (n + 1) + 3))
  · rw [← ecomplexity_ne_top_iff, not_not] at h
    simp [h]

/-- When Alice has at most two inputs, the every-arity bound needs no additive loss.
A zero-depth one-out protocol has a fixed answer. Every pair can be placed at its fixed
coordinate, so that Boolean answer also gives a zero-depth protocol for the original function. -/
private theorem ecomplexityFun_le_two_mul_oneOut_of_card_left_le_two [Fintype X] [Fintype Y]
    (F : X → Y → Bool) (hX : Fintype.card X ≤ 2) (hkX : k ≤ Fintype.card X)
    (hkY : k ≤ Fintype.card Y) :
    ecomplexityFun F ≤
      2 * ecomplexity (Relation (k := k) fun x y z => F x y = z) Set.univ Set.univ := by
  classical
  by_cases h : 1 ≤ ecomplexity (Relation (k := k) fun x y z => F x y = z) Set.univ Set.univ
  · have hlog := (Nat.clog_mono_right 2 hX).trans_eq (Nat.clog_eq_one le_rfl le_rfl)
    calc ecomplexityFun F ≤ 2 := (ecomplexityFun_le_clog_card_succ F).trans (by exact_mod_cast
          (Nat.add_le_add_right hlog 1 : Nat.clog 2 (Fintype.card X) + 1 ≤ 2))
      _ = 2 * 1 := by rw [mul_one]
      _ ≤ _ := by gcongr
  · rw [not_le, Order.lt_one_iff] at h
    obtain ⟨p, hp, hd⟩ := ecomplexity_le_iff (k := 0) |>.mp h.le
    obtain ⟨answer, rfl⟩ := Protocol.depth_eq_zero_iff_exists_output.mp
      (Nat.eq_zero_of_le_zero hd)
    obtain ⟨ex⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hkX :
      Fintype.card (Fin k) ≤ Fintype.card X)
    obtain ⟨ey⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hkY :
      Fintype.card (Fin k) ≤ Fintype.card Y)
    rw [h, mul_zero]
    refine ecomplexityFun_le_iff (k := 0) |>.mpr ⟨.output answer.value, ?_, le_rfl⟩
    funext x y
    simpa [Relation, eq_comm] using
      hp (ex.setValue answer.index x) trivial (ey.setValue answer.index y) trivial

/-- **[ChukhinKulikovMihajlinSmal2026], Corollary 1.4, Boolean communication.** For `F` on
finite nonempty types with `|X|, |Y| ≤ 2ⁿ`, `n ≥ 1`, and `1 ≤ k ≤ min {|X|, |Y|}`,
`CC(F) ≤ 19 · CC(OneOut_k(F)) + 10 ⌊log₂ n⌋`. -/
theorem ecomplexityFun_le_mul_oneOut [Fintype X] [Fintype Y]
    (F : X → Y → Bool) {n : ℕ} [NeZero n] [NeZero k]
    (hX : Fintype.card X ≤ 2 ^ n) (hY : Fintype.card Y ≤ 2 ^ n)
    (hkX : k ≤ Fintype.card X) (hkY : k ≤ Fintype.card Y) :
    ecomplexityFun F ≤
      19 * ecomplexity (Relation (k := k) fun x y z => F x y = z) Set.univ Set.univ +
        (10 * Nat.log 2 n : ℕ) := by
  by_cases hn : n = 1
  · subst n
    simp only [Nat.log_one_right, Nat.mul_zero, Nat.cast_zero, add_zero]
    exact (ecomplexityFun_le_two_mul_oneOut_of_card_left_le_two F (by simpa using hX) hkX hkY).trans
      (by
        gcongr
        decide)
  · have hk := NeZero.pos k
    have : Nonempty X := Fintype.card_pos_iff.mp (hk.trans_le hkX)
    have : Nonempty Y := Fintype.card_pos_iff.mp (hk.trans_le hkY)
    have hlog : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 :=
      Nat.clog_two_succ_le_log_succ n
    have hpos := Nat.log_pos one_lt_two (show 2 ≤ n from by have := NeZero.pos n; omega)
    have h := ecomplexity_le_mul_oneOut (R := fun x y z => F x y = z)
      (fun x y => ⟨_, rfl⟩) hX hY hkX hkY
    rw [Fintype.card_bool, Nat.clog_eq_one le_rfl le_rfl] at h
    refine h.trans (add_le_add_right (Nat.cast_le.mpr ?_) _)
    omega

end Cslib.Communication.OneOut
