/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import CslibFrontier.Computability.Catalytic.Permutation.Orbit
import Mathlib.Tactic.Group

/-!
# Width of ordered three-pass permutation programs for AND

Each input bit selects a triple of permutations, one for each pass. The three
passes use the same order. False inputs fix all states and the all-true input
moves every state.

Lean applies the rightmost permutation in a product first. For a program listed
in chronological order, replace each instruction by its inverse. The product
then acts as the inverse of the program, with exactly the same fixed points.

## Main results

* `orderedAnd_threePass_general` gives a width lower bound of `2^((n - 3)/2)` on `n` variables.
* `orderedAnd_threePass` proves this for programs whose false branches are identities.

The argument is original. Keeping three variables as anchors turns the action
of the middle variables into a commutation test. Splitting that middle word at
pairs of cuts yields triangular commutation, so the orbit bound applies.
-/

namespace Cslib.Catalytic

open Equiv

namespace OrderedAnd

variable {S : Type*}

private abbrev Step (S : Type*) := Perm S × Perm S × Perm S
private abbrev A (l : List (Step S)) := (l.map Prod.fst).prod
private abbrev B (l : List (Step S)) := (l.map (fun t ↦ t.2.1)).prod
private abbrev C (l : List (Step S)) := (l.map (fun t ↦ t.2.2)).prod
private abbrev run (l : List (Step S)) := A l * B l * C l

private def matchesAt (u v : Perm S) (p : Prop) : Prop := ∀ s, u s = v s ↔ p

private theorem matchesAt.eq {u v : Perm S} {p : Prop} (h : matchesAt u v p)
    (hp : p) : u = v := Perm.ext fun s ↦ (h s).mpr hp

private theorem matchesAt.transport {u v : Perm S} {p : Prop} (h : matchesAt u v p)
    (a b : Perm S) : matchesAt (a * u * b) (a * v * b) p := by
  intro s
  simp only [Perm.mul_apply, Equiv.apply_eq_iff_eq, h (b s)]

private def F (c z : Perm S) := c * z * c⁻¹
private def G (b k z : Perm S) := b⁻¹ * z * k⁻¹ * b * k

private lemma F_mul (a b z : Perm S) : F (a * b) z = F a (F b z) := by
  simp [F, mul_assoc]

private lemma G_mul (a b k z : Perm S) : G (a * b) k z = G b k (G a k z) := by
  unfold G
  group

-- With the final anchor inactive, the product is the identity. This lets us
-- eliminate the first pass and compare two transforms of the last instruction.
private theorem last_step (l : List (Step S)) (k : Step S) {p : Prop}
    (hl : run l = 1) (hk : run [k] = 1)
    (h : matchesAt (run (l ++ [k])) 1 p) :
    matchesAt (F (C l) (k.2.2)⁻¹) (G (B l) k.2.1 (k.2.2)⁻¹) p := by
  have u : C l * A l = (B l)⁻¹ := by
    have ha : A l * B l = (C l)⁻¹ := eq_inv_of_mul_eq_one_left hl
    rw [eq_inv_iff_mul_eq_one, mul_assoc, ha, mul_inv_cancel]
  have v : k.1 = (k.2.2)⁻¹ * (k.2.1)⁻¹ := by
    have hv : k.1 * k.2.1 * k.2.2 = 1 := by simpa [run, A, B, C] using hk
    exact (eq_mul_inv_iff_mul_eq.mpr (eq_inv_of_mul_eq_one_left hv))
  have w := h.transport (C l) ((k.2.2)⁻¹ * (C l)⁻¹)
  have e : run (l ++ [k]) = A l * k.1 * (B l * k.2.1) * (C l * k.2.2) := by
    simp [run, A, B, C]
  rw [e, ← mul_assoc (C l) _ (C l * k.2.2), ← mul_assoc (C l) _ (B l * k.2.1),
    ← mul_assoc (C l) _ k.1, u, v] at w
  have e' : (B l)⁻¹ * ((k.2.2)⁻¹ * (k.2.1)⁻¹) * (B l * k.2.1) *
      (C l * k.2.2) * ((k.2.2)⁻¹ * (C l)⁻¹) = G (B l) k.2.1 (k.2.2)⁻¹ := by
    unfold G
    group
  rw [e', mul_one, ← mul_assoc (C l)] at w
  exact fun s ↦ eq_comm.trans (w s)

private def M (x r : Perm S) := F x r * r⁻¹
private def N (a j : Perm S) := (j⁻¹ * a)⁻¹ * (a * j⁻¹)

-- An equality at r lets us cancel the common value from both sides at t.
private theorem square (a j k r t : Perm S) {p : Prop}
    (h0 : F a (G j k r) = G j k (F a r))
    (h : matchesAt (F a (G j k t)) (G j k (F a t)) p) :
    matchesAt (N a j * (t * r⁻¹)) (t * r⁻¹ * N a j) p := by
  have e : (j⁻¹ * a)⁻¹ * F a (G j k t) * ((F a (G j k r))⁻¹ * (a * j⁻¹)) =
      N a j * (t * r⁻¹) := by
    unfold N F G
    group
  have f : (j⁻¹ * a)⁻¹ * G j k (F a t) * ((G j k (F a r))⁻¹ * (a * j⁻¹)) =
      t * r⁻¹ * N a j := by
    unfold N F G
    group
  rw [h0] at e
  rw [← e, ← f]
  exact h.transport _ _

private lemma BC_append (u v : List (Step S)) :
    B (u ++ v) = B u * B v ∧ C (u ++ v) = C u * C v := by
  simp [B, C]

private def correct (l : List (Step S)) : Prop :=
  ∀ u, u.Sublist l → matchesAt (run u) 1 (u.length < l.length)

private theorem main_equation (l : List (Step S)) (k : Step S)
    (hl : 0 < l.length) (h : correct (l ++ [k])) (u : List (Step S)) (hu : u.Sublist l) :
    matchesAt (F (C u) (k.2.2)⁻¹) (G (B u) k.2.1 (k.2.2)⁻¹) (u.length < l.length) := by
  have h1 := (h u (hu.trans (List.sublist_append_left _ _))).eq (by
    have := hu.length_le
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega)
  have h2 := (h [k] (List.sublist_append_right _ _)).eq (by simp [hl])
  exact last_step u k h1 h2 (by simpa using h _ (hu.append_right [k]))

-- Varying the first and penultimate anchors separately gives equalities on
-- proper sublists that turn the full input into a commutation test.
private theorem anchor (l : List (Step S)) (hl : l ≠ []) (a j k : Step S)
    (h : correct (([a] ++ l ++ [j]) ++ [k])) (x : List (Step S)) (hx : x.Sublist l) :
    matchesAt (N (C [a]) (B [j]) * M (C x) (k.2.2)⁻¹)
      (M (C x) (k.2.2)⁻¹ * N (C [a]) (B [j])) (x.length < l.length) := by
  have eqn := main_equation ([a] ++ l ++ [j]) k (by simp) h
  have small (y : List (Step S)) (hy : y.Sublist ([a] ++ l ++ [j]))
      (hs : y.length ≤ l.length + 1) :
      F (C y) (k.2.2)⁻¹ = G (B y) k.2.1 (k.2.2)⁻¹ :=
    (eqn y hy).eq (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have outer (y : List (Step S)) (hy : y.Sublist l) :
      matchesAt (F (C [a]) (G (B [j]) k.2.1 (F (C y) (k.2.2)⁻¹)))
        (G (B [j]) k.2.1 (F (C [a]) (F (C y) (k.2.2)⁻¹))) (y.length < l.length) := by
    have hlen := hy.length_le
    have mid := small y ((hy.trans (List.sublist_append_right [a] _)).trans
      (List.sublist_append_left _ [j])) (by omega)
    have lo := small ([a] ++ y) ((hy.append_left _).trans (List.sublist_append_left _ [j]))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have hi := small (y ++ [j]) ((hy.trans (List.sublist_append_right [a] _)).append_right _)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have both := eqn _ ((hy.append_left [a]).append_right [j])
    rw [(BC_append _ _).2, F_mul] at lo
    rw [(BC_append _ _).1, G_mul, ← mid] at hi
    rw [(BC_append _ _).1, G_mul, ← lo, List.append_assoc, (BC_append _ _).2,
      F_mul, hi] at both
    simpa using both
  have base := (outer [] (List.nil_sublist _))
  refine square (C [a]) (B [j]) k.2.1 (k.2.2)⁻¹ (F (C x) (k.2.2)⁻¹) ?_ (outer x hx)
  simpa [C, F] using base.eq (List.length_pos_iff.mpr hl)

private theorem split_commutation {p : Prop} (u v r q : Perm S)
    (h : matchesAt (q * M (u * v) r) (M (u * v) r * q) p)
    (hp : q * M u r = M u r * q) :
    matchesAt (u⁻¹ * q * u * M v r) (M v r * (u⁻¹ * q * u)) p := by
  have e : M (u * v) r = F u (M v r) * M u r := by
    unfold M F
    group
  rw [e, mul_assoc (F u _), ← hp] at h
  have h' := h.transport u⁻¹ ((M u r)⁻¹ * u)
  simpa [F, mul_assoc] using h'

variable [Fintype S] [Nonempty S]

-- A prefix and suffix with disjoint positions give an input with a gap.
-- This input is all true precisely when the cuts coincide.
private theorem cuts (l : List (Step S)) (q r : Perm S)
    (h : ∀ x, x.Sublist l → matchesAt (q * M (C x) r) (M (C x) r * q)
      (x.length < l.length)) :
    2 ^ l.length ≤ Fintype.card S ^ 2 := by
  let P (i : Fin l.length) := (C (l.take i))⁻¹ * q * C (l.take i)
  let Q (j : Fin l.length) := M (C (l.drop j)) r
  have tri (i j : Fin l.length) (hij : i ≤ j) :
      matchesAt (P i * Q j) (Q j * P i) (i < j) := by
    have hp := (h _ (List.take_sublist i l)).eq (by
      rw [List.length_take, min_eq_left i.isLt.le]
      exact i.isLt)
    have sub := (List.take_sublist_take_left (l := l) (show i.val ≤ j.val from hij)).append_right
      (l.drop j)
    rw [List.take_append_drop] at sub
    have full := h _ sub
    rw [(BC_append _ _).2, List.length_append, List.length_take, min_eq_left i.isLt.le,
      List.length_drop] at full
    have he : i.val + (l.length - j.val) < l.length ↔ i < j := by omega
    rw [he] at full
    exact split_commutation _ _ _ _ full hp
  have diag (i : Fin l.length) (s : S) : P i (Q i s) ≠ Q i (P i s) :=
    fun he ↦ (lt_irrefl i) ((tri i i le_rfl s).mp he)
  have off (i j : Fin l.length) (hij : i < j) : Commute (P i) (Q j) :=
    (tri i j hij.le).eq hij
  simpa only [Fintype.card_fin] using pow_le_card_sq_of_triangular P Q off diag

end OrderedAnd

open OrderedAnd

/-- A normalized three-pass permutation program for AND, reading the same variables
in the same order in each pass, needs at least `(n - 3) / 2` bits of state.
Each list entry gives the true-branch permutations in the three passes.
The sublist of true variables selects these factors in list order. False branches
are identities. The product must fix every state on a proper sublist and must move
every state on the full list. -/
public theorem orderedAnd_threePass {S : Type*} [Fintype S] [Nonempty S]
    (l : List (Perm S × Perm S × Perm S))
    (h : ∀ u : List (Perm S × Perm S × Perm S), u.Sublist l → ∀ s,
      ((u.map Prod.fst).prod * (u.map (fun t ↦ t.2.1)).prod *
        (u.map (fun t ↦ t.2.2)).prod) s = s ↔ u.length < l.length) :
    2 ^ (l.length - 3) ≤ Fintype.card S ^ 2 := by
  change correct l at h
  by_cases hs : l.length ≤ 3
  · rw [Nat.sub_eq_zero_of_le hs, pow_zero]
    exact Nat.one_le_pow _ _ Fintype.card_pos
  obtain _ | ⟨a, l⟩ := l
  · simp at hs
  obtain h0 | ⟨l, k, rfl⟩ := List.eq_nil_or_concat l
  · simp [h0] at hs
  obtain h0 | ⟨l, j, rfl⟩ := List.eq_nil_or_concat l
  · simp [h0] at hs
  simp only [List.concat_eq_append] at h hs ⊢
  have hl : l ≠ [] := by
    rintro rfl
    simp at hs
  have hcut := cuts l _ _ (anchor l hl a j k h)
  simpa only [List.length_cons, List.length_append, List.length_nil, Nat.succ_sub_succ_eq_sub,
    Nat.sub_zero] using hcut

namespace OrderedAnd

variable {T : Type*} [Group T]

private def selectFactors (l : List (T × T)) (x : List Bool) : List T :=
  l.zipWith (fun a (b : Bool) ↦ if b then a.2 else a.1) x

-- q is the product along the all-false prefix. Absorb the false instruction
-- into the next prefix, leaving only one active factor at this position.
private def normalized (q : T) : List (T × T) → List T
  | [] => []
  | a :: l => (q * a.2) * (q * a.1)⁻¹ :: normalized (q * a.1) l

private lemma normalized_length (q : T) (l : List (T × T)) :
    (normalized q l).length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [normalized, ih]

omit [Group T] in
private lemma select_zero (l : List (T × T)) :
    selectFactors l (List.replicate l.length false) = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [selectFactors, List.replicate_succ] using ih

private lemma realization (q : T) (l : List (T × T)) (u : List T)
    (h : u.Sublist (normalized q l)) :
    ∃ x : List Bool, x.length = l.length ∧ (false ∈ x ↔ u.length < l.length) ∧
      u.prod * (q * (l.map Prod.fst).prod) = q * (selectFactors l x).prod := by
  induction l generalizing q u with
  | nil =>
    have hu : u = [] := by simpa [normalized] using h
    subst u
    exact ⟨[], by simp [selectFactors]⟩
  | cons a l ih =>
    rw [normalized, List.sublist_cons_iff] at h
    rcases h with h | ⟨u, rfl, h⟩
    · obtain ⟨x, hx, _, he⟩ := ih (q * a.1) u h
      have hlen := h.length_le
      rw [normalized_length] at hlen
      refine ⟨false :: x, by simp [hx], by simp [Nat.lt_succ_of_le hlen], ?_⟩
      simpa [selectFactors, mul_assoc] using he
    · obtain ⟨x, hx, hf, he⟩ := ih (q * a.1) u h
      refine ⟨true :: x, by simp [hx], by simp [hf], ?_⟩
      have he' := congrArg (fun t ↦ q * a.2 * (q * a.1)⁻¹ * t) he
      simpa [selectFactors, mul_assoc] using he'

private lemma triple_prod {S : Type*} (l : List (Step S)) :
    l.prod = (A l, B l, C l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b, c⟩ := a
    simp [A, B, C, ih]

-- The second and third coordinates start with the all-false product of all
-- earlier passes. Thus all prefixes cancel between successive passes.
private lemma telescope {S : Type*} (u v z : List (Step S))
    (h : u.prod * ((1, A z, A z * B z) * z.prod) = (1, A z, A z * B z) * v.prod) :
    run u * run z = run v := by
  rw [triple_prod, triple_prod, triple_prod] at h
  have ha : A u * (1 * A z) = 1 * A v := congrArg Prod.fst h
  have hb : B u * (A z * B z) = A z * B v := congrArg (fun t ↦ t.2.1) h
  have hc : C u * (A z * B z * C z) = A z * B z * C v := congrArg (fun t ↦ t.2.2) h
  simp only [one_mul] at ha
  unfold run
  rw [mul_assoc, hc, ← mul_assoc (A u * B u), mul_assoc (A u), hb, ← mul_assoc, ha]

end OrderedAnd

/-- In a three-pass permutation program for AND, each variable supplies two triples
of instructions, one for false and one for true. Multiplying the selected instructions
in order within each pass, and then across the passes, must fix every state on any
input with a false bit and move every state on the all-true input. -/
public theorem orderedAnd_threePass_general {S : Type*} [Fintype S] [Nonempty S]
    (l : List ((Perm S × Perm S × Perm S) × (Perm S × Perm S × Perm S)))
    (h : ∀ x : List Bool, x.length = l.length →
      let y := l.zipWith (fun a (b : Bool) ↦ if b then a.2 else a.1) x
      ∀ s, ((y.map Prod.fst).prod * (y.map (fun t ↦ t.2.1)).prod *
        (y.map (fun t ↦ t.2.2)).prod) s = s ↔ false ∈ x) :
    2 ^ (l.length - 3) ≤ Fintype.card S ^ 2 := by
  by_cases hl : l = []
  · rw [hl, List.length_nil, Nat.zero_sub, pow_zero]
    exact Nat.one_le_pow _ _ Fintype.card_pos
  let z := l.map Prod.fst
  let q : Step S := (1, A z, A z * B z)
  change ∀ x : List Bool, x.length = l.length →
    matchesAt (run (selectFactors l x)) 1 (false ∈ x) at h
  have hz : run z = 1 := by
    have hz' := h (List.replicate l.length false) List.length_replicate
    rw [select_zero] at hz'
    exact hz'.eq (by simp [hl])
  suffices good : correct (normalized q l) by
    simpa only [normalized_length] using orderedAnd_threePass _ good
  intro u hu
  obtain ⟨x, hx, hf, he⟩ := realization q l u hu
  have he' := telescope u (selectFactors l x) z he
  rw [hz, mul_one] at he'
  rw [he', normalized_length, ← hf]
  exact h x hx

end Cslib.Catalytic
