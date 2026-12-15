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
import CslibFrontier.Computability.Catalytic.Permutation.Orbit
import Mathlib.Tactic.Group

/-!
# Width of ordered three-pass permutation programs for AND

Each input bit selects a permutation for each of three passes, and all three passes
read the `n` variables in the same order `0, …, n - 1`. False inputs fix all states
and the all-true input moves every state.

Lean applies the rightmost permutation in a product first. For a program listed
in chronological order, replace each instruction by its inverse. The product
then acts as the inverse of the program, with exactly the same fixed points.

## Main results

* `orderedAnd_threePass` gives a width lower bound of `2 ^ ((n - 3) / 2)` on `n` variables.

The argument is original. Normalizing both branches in the product of three copies of the
permutation group reduces to the case where false branches are identities. Keeping three
variables as anchors turns the action of the middle variables into a commutation test.
Splitting that middle word at pairs of cuts yields triangular commutation, so the orbit
bound applies.
-/

namespace Cslib.Catalytic

open Equiv

namespace OrderedAnd

variable {S : Type*}

private structure Step (S : Type*) where
  a : Perm S
  b : Perm S
  c : Perm S

private theorem Step.ext {x y : Step S} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y := by
  cases x
  cases y
  simp only [Step.mk.injEq]
  exact ⟨ha, hb, hc⟩

private instance : Group (Step S) where
  mul x y := ⟨x.a * y.a, x.b * y.b, x.c * y.c⟩
  one := ⟨1, 1, 1⟩
  inv x := ⟨x.a⁻¹, x.b⁻¹, x.c⁻¹⟩
  mul_assoc x y z := Step.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul x := Step.ext (one_mul _) (one_mul _) (one_mul _)
  mul_one x := Step.ext (mul_one _) (mul_one _) (mul_one _)
  inv_mul_cancel x := Step.ext (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _)

private abbrev A (l : List (Step S)) := (l.map Step.a).prod
private abbrev B (l : List (Step S)) := (l.map Step.b).prod
private abbrev C (l : List (Step S)) := (l.map Step.c).prod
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
    matchesAt (F (C l) k.c⁻¹) (G (B l) k.b k.c⁻¹) p := by
  have hu : A l = (C l)⁻¹ * (B l)⁻¹ := by
    rw [← mul_inv_rev]
    exact eq_inv_of_mul_eq_one_left (by rwa [← mul_assoc])
  have hv : k.a = k.c⁻¹ * k.b⁻¹ := by
    rw [← mul_inv_rev]
    exact eq_inv_of_mul_eq_one_left (by simpa [run, A, B, C, mul_assoc] using hk)
  have e : C l * run (l ++ [k]) * (k.c⁻¹ * (C l)⁻¹) = G (B l) k.b k.c⁻¹ := by
    simp only [run, A, B, C, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, hu, hv, G]
    group
  have w := h.transport (C l) (k.c⁻¹ * (C l)⁻¹)
  rw [e, mul_one, ← mul_assoc] at w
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
    matchesAt (F (C u) k.c⁻¹) (G (B u) k.b k.c⁻¹) (u.length < l.length) := by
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
    matchesAt (N (C [a]) (B [j]) * M (C x) k.c⁻¹)
      (M (C x) k.c⁻¹ * N (C [a]) (B [j])) (x.length < l.length) := by
  have eqn := main_equation ([a] ++ l ++ [j]) k (by simp) h
  have small (y : List (Step S)) (hy : y.Sublist ([a] ++ l ++ [j]))
      (hs : y.length ≤ l.length + 1) :
      F (C y) k.c⁻¹ = G (B y) k.b k.c⁻¹ :=
    (eqn y hy).eq (by simp; omega)
  have outer (y : List (Step S)) (hy : y.Sublist l) :
      matchesAt (F (C [a]) (G (B [j]) k.b (F (C y) k.c⁻¹)))
        (G (B [j]) k.b (F (C [a]) (F (C y) k.c⁻¹))) (y.length < l.length) := by
    have hlen := hy.length_le
    have mid := small y ((hy.trans (List.sublist_append_right [a] _)).trans
      (List.sublist_append_left _ [j])) (by omega)
    have lo := small ([a] ++ y) ((hy.append_left _).trans (List.sublist_append_left _ [j]))
      (by simp; omega)
    have hi := small (y ++ [j]) ((hy.trans (List.sublist_append_right [a] _)).append_right _)
      (by simp; omega)
    have both := eqn _ ((hy.append_left [a]).append_right [j])
    rw [(BC_append _ _).2, F_mul] at lo
    rw [(BC_append _ _).1, G_mul, ← mid] at hi
    rw [(BC_append _ _).1, G_mul, ← lo, List.append_assoc, (BC_append _ _).2,
      F_mul, hi] at both
    simpa using both
  have base := outer [] (List.nil_sublist _)
  refine square (C [a]) (B [j]) k.b k.c⁻¹ (F (C x) k.c⁻¹) ?_ (outer x hx)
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

-- A prefix and suffix with disjoint positions give an input with a gap.
-- This input is all true precisely when the cuts coincide.
private theorem cuts [Fintype S] [Nonempty S] (l : List (Step S)) (q r : Perm S)
    (h : ∀ x, x.Sublist l → matchesAt (q * M (C x) r) (M (C x) r * q)
      (x.length < l.length)) :
    2 ^ l.length ≤ Fintype.card S ^ 2 := by
  let P (i : Fin l.length) := (C (l.take i))⁻¹ * q * C (l.take i)
  let Q (j : Fin l.length) := M (C (l.drop j)) r
  have tri (i j : Fin l.length) (hij : i ≤ j) :
      matchesAt (P i * Q j) (Q j * P i) (i < j) := by
    have hp := (h _ (List.take_sublist i l)).eq (by simp [i.isLt])
    have sub := (List.take_sublist_take_left (l := l) hij).append_right (l.drop j)
    rw [List.take_append_drop] at sub
    have full := h _ sub
    rw [(BC_append _ _).2, List.length_append, List.length_take_of_le i.isLt.le,
      List.length_drop] at full
    rw [show i.val + (l.length - j.val) < l.length ↔ i < j by omega] at full
    exact split_commutation _ _ _ _ full hp
  simpa only [Fintype.card_fin] using pow_le_card_sq_of_triangular P Q
    (fun i j hij ↦ (tri i j hij.le).eq hij)
    (fun i s he ↦ (lt_irrefl i) ((tri i i le_rfl s).mp he))

private theorem normalized_threePass [Fintype S] [Nonempty S] (l : List (Step S))
    (h : correct l) : 2 ^ (l.length - 3) ≤ Fintype.card S ^ 2 := by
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
  have hl : l ≠ [] := fun h0 ↦ by simp [h0] at hs
  simpa only [List.length_cons, List.length_append, List.length_nil, Nat.succ_sub_succ_eq_sub,
    Nat.sub_zero] using cuts l _ _ (anchor l hl a j k h)

variable {T : Type*} [Group T]

private def selectFactors (l : List (Bool → T)) (x : List Bool) : List T :=
  l.zipWith (fun f b ↦ f b) x

-- q is the product along the all-false prefix. Absorb the false instruction
-- into the next prefix, leaving only one active factor at this position.
private def normalized (q : T) : List (Bool → T) → List T
  | [] => []
  | f :: l => (q * f true) * (q * f false)⁻¹ :: normalized (q * f false) l

private lemma normalized_length (q : T) (l : List (Bool → T)) :
    (normalized q l).length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons f l ih => simp [normalized, ih]

omit [Group T] in
private lemma select_zero (l : List (Bool → T)) :
    selectFactors l (List.replicate l.length false) = l.map (· false) := by
  induction l with
  | nil => rfl
  | cons f l ih => simpa [selectFactors, List.replicate_succ] using ih

private lemma realization (q : T) (l : List (Bool → T)) (u : List T)
    (h : u.Sublist (normalized q l)) :
    ∃ x : List Bool, x.length = l.length ∧ (false ∈ x ↔ u.length < l.length) ∧
      u.prod * (q * (l.map (· false)).prod) = q * (selectFactors l x).prod := by
  induction l generalizing q u with
  | nil =>
    obtain rfl : u = [] := by simpa [normalized] using h
    exact ⟨[], by simp [selectFactors]⟩
  | cons f l ih =>
    rw [normalized, List.sublist_cons_iff] at h
    rcases h with h | ⟨u, rfl, h⟩
    · obtain ⟨x, hx, _, he⟩ := ih (q * f false) u h
      have hlen : u.length ≤ l.length := normalized_length (q * f false) l ▸ h.length_le
      refine ⟨false :: x, by simp [hx], by simp [Nat.lt_succ_of_le hlen], ?_⟩
      simpa [selectFactors, mul_assoc] using he
    · obtain ⟨x, hx, hf, he⟩ := ih (q * f false) u h
      refine ⟨true :: x, by simp [hx], by simp [hf], ?_⟩
      have he' := congrArg ((q * f true * (q * f false)⁻¹) * ·) he
      simpa [selectFactors, mul_assoc] using he'

private lemma triple_prod (l : List (Step S)) :
    l.prod = ⟨A l, B l, C l⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.prod_cons, ih, A, B, C, List.map_cons]
    rfl

-- The second and third coordinates start with the all-false product of all
-- earlier passes. Thus all prefixes cancel between successive passes.
private lemma telescope (u v z : List (Step S))
    (h : u.prod * (⟨1, A z, A z * B z⟩ * z.prod) = ⟨1, A z, A z * B z⟩ * v.prod) :
    run u * run z = run v := by
  rw [triple_prod, triple_prod, triple_prod] at h
  have ha : A u * (1 * A z) = 1 * A v := congrArg Step.a h
  have hb : B u * (A z * B z) = A z * B v := congrArg Step.b h
  have hc : C u * (A z * B z * C z) = A z * B z * C v := congrArg Step.c h
  simp only [one_mul] at ha
  unfold run
  rw [mul_assoc, hc, ← mul_assoc (A u * B u), mul_assoc (A u), hb, ← mul_assoc, ha]

end OrderedAnd

open OrderedAnd

/-- An oblivious three-pass permutation program computing `AND` on `n` Boolean variables,
reading the variables in the same order `0, …, n - 1` on each pass, requires at least
`2 ^ ((n - 3) / 2)` states.

Each variable `i` supplies permutations `A i b`, `B i b`, `C i b` for the three passes
depending on its bit `b`. Multiplying the chosen permutations in order within each pass,
and then across the three passes, must fix every state whenever some input bit is `false`
and move every state on the all-`true` input. -/
public theorem orderedAnd_threePass {S : Type*} [Fintype S] [Nonempty S] {n : ℕ}
    (A B C : Fin n → Bool → Perm S)
    (h : ∀ x : Fin n → Bool, ∀ s : S,
      ((List.ofFn fun i ↦ A i (x i)).prod *
       (List.ofFn fun i ↦ B i (x i)).prod *
       (List.ofFn fun i ↦ C i (x i)).prod) s = s ↔ ∃ i, x i = false) :
    2 ^ (n - 3) ≤ Fintype.card S ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    exact Nat.one_le_pow _ _ Fintype.card_pos
  let l : List (Bool → Step S) := List.ofFn fun i b ↦ ⟨A i b, B i b, C i b⟩
  have hlen : l.length = n := List.length_ofFn
  have hlist (x : List Bool) (hx : x.length = l.length) :
      matchesAt (run (selectFactors l x)) 1 (false ∈ x) := by
    let x' : Fin n → Bool := fun i ↦ x[i.val]'(by omega)
    have hsel : selectFactors l x = List.ofFn fun i ↦ ⟨A i (x' i), B i (x' i), C i (x' i)⟩ := by
      refine List.ext_getElem (by simp [selectFactors, hlen, hx]) fun i hi _ ↦ ?_
      simp [selectFactors, l, x']
    have hmem : false ∈ x ↔ ∃ i : Fin n, x' i = false := by
      rw [List.mem_iff_getElem]
      exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, by omega⟩, hix⟩, fun ⟨i, hi⟩ ↦ ⟨i.val, by omega, hi⟩⟩
    intro s
    simpa only [hsel, run, OrderedAnd.A, OrderedAnd.B, OrderedAnd.C, List.map_ofFn,
      Function.comp_def, hmem, Perm.one_apply] using h x' s
  let z := l.map (· false)
  let q : Step S := ⟨1, OrderedAnd.A z, OrderedAnd.A z * OrderedAnd.B z⟩
  have hz : run z = 1 := by
    have hz' := hlist (List.replicate l.length false) List.length_replicate
    rw [select_zero] at hz'
    exact hz'.eq (by simp [hlen, hn])
  suffices good : correct (normalized q l) by
    simpa only [normalized_length, hlen] using normalized_threePass _ good
  intro u hu
  obtain ⟨x, hx, hf, he⟩ := realization q l u hu
  have he' := telescope u (selectFactors l x) z he
  rw [hz, mul_one] at he'
  rw [he', normalized_length, ← hf]
  exact hlist x hx

-- Concrete non-vacuity witness in the non-trivial regime `n = 4` (`2 ^ (4 - 3) = 2 > 1`),
-- obtained from the conjugation action of `S₅` on its `6` Sylow `5`-subgroups.
private example :
    ∃ (A B C : Fin 4 → Bool → Perm (Fin 6)),
      (∀ x : Fin 4 → Bool, ∀ s : Fin 6,
        ((List.ofFn fun i ↦ A i (x i)).prod *
         (List.ofFn fun i ↦ B i (x i)).prod *
         (List.ofFn fun i ↦ C i (x i)).prod) s = s ↔ ∃ i, x i = false) ∧
      1 < 2 ^ (4 - 3) ∧ 2 ^ (4 - 3) ≤ Fintype.card (Fin 6) ^ 2 := by
  let p1 : Perm (Fin 6) :=
    ⟨fun | 0 => 2 | 1 => 1 | 2 => 5 | 3 => 4 | 4 => 0 | 5 => 3,
     fun | 0 => 4 | 1 => 1 | 2 => 0 | 3 => 5 | 4 => 3 | 5 => 2, by decide, by decide⟩
  let p2 : Perm (Fin 6) :=
    ⟨fun | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2,
     fun | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2, by decide, by decide⟩
  let p3 : Perm (Fin 6) :=
    ⟨fun | 0 => 1 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 0,
     fun | 0 => 5 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 4, by decide, by decide⟩
  let p4 : Perm (Fin 6) :=
    ⟨fun | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | 5 => 2,
     fun | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | 5 => 2, by decide, by decide⟩
  let p5 : Perm (Fin 6) :=
    ⟨fun | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 5 | 5 => 2,
     fun | 0 => 3 | 1 => 0 | 2 => 5 | 3 => 1 | 4 => 2 | 5 => 4, by decide, by decide⟩
  let p6 : Perm (Fin 6) :=
    ⟨fun | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 5,
     fun | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | 5 => 5, by decide, by decide⟩
  let pick (u0 u1 u2 u3 : Perm (Fin 6)) (i : Fin 4) (b : Bool) : Perm (Fin 6) :=
    if b then match i with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 else 1
  let A (i : Fin 4) (b : Bool) : Perm (Fin 6) :=
    (if i = 0 then p2 else 1) * pick p1 p1 p2 p3 i b
  let B := pick p3 p4 p5 p5
  let C (i : Fin 4) (b : Bool) : Perm (Fin 6) :=
    pick p2 p6 p6 p4 i b * (if i = 3 then p2 else 1)
  have h : ∀ x : Fin 4 → Bool, ∀ s : Fin 6,
      ((List.ofFn fun i ↦ A i (x i)).prod *
       (List.ofFn fun i ↦ B i (x i)).prod *
       (List.ofFn fun i ↦ C i (x i)).prod) s = s ↔ ∃ i, x i = false := by
    have hcheck : ∀ (b0 b1 b2 b3 : Bool) (s : Fin 6),
        (((A 0 b0 * A 1 b1 * A 2 b2 * A 3 b3) *
          (B 0 b0 * B 1 b1 * B 2 b2 * B 3 b3) *
          (C 0 b0 * C 1 b1 * C 2 b2 * C 3 b3)) s = s) ↔
          (b0 = false ∨ b1 = false ∨ b2 = false ∨ b3 = false) := by
      decide
    intro x s
    simpa [List.ofFn_succ, mul_assoc, Fin.exists_fin_succ] using hcheck (x 0) (x 1) (x 2) (x 3) s
  exact ⟨A, B, C, h, by decide, orderedAnd_threePass A B C h⟩

end Cslib.Catalytic
