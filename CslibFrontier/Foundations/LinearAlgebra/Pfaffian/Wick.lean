/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/-!
# The Wick expansion over a kernel

Let `k : α → α → R` be a kernel with values in a commutative ring. For a list `xs`, `wick k xs` is
the signed sum over the perfect matchings of the positions of `xs`, each matching weighted by the
product of `k` over its pairs, each pair taken in list order. When `k` is skew (`k y x = -k x y`),
this is the Pfaffian of the alternating matrix `(k xs[i] xs[j])ᵢⱼ`; on four entries it is
`k a b * k c d - k a c * k b d + k a d * k b c`.

The definition is the expansion along the first row: `wick k [] = 1`, and `wick k (x :: xs)` pairs
`x` with each later entry `xs[i]` in turn, with sign `(-1) ^ i`, and recurses on the remaining
entries (`Cslib.Pfaffian.wick_cons_eq_sum`). The deletion step is the operator
`Cslib.Pfaffian.contract`. No skewness is needed for the definition or for the laws that do not
reorder the list:

* odd lists have value `0`, and the value depends only on the kernel on the list's entries;
* the value commutes with ring homomorphisms and with maps of the entries;
* `k ↦ c * k` scales by `c ^ (n / 2)`, and `k x y ↦ f x * f y * k x y` by `∏ f`;
* `wick k (xs ++ ys) = wick k xs * wick k ys` when `k` vanishes from `xs` to `ys`;
* `wick (k + l) xs = partialWick k (wick l) xs`, a sum over partial matchings by `k` whose
  unmatched entries are evaluated with `l` (`Cslib.Pfaffian.wick_add`).

For a skew kernel the value is alternating in the entries: an adjacent transposition changes its
sign, so permuting the entries multiplies it by the sign of the permutation, exchanging two
blocks multiplies it by `(-1) ^ (|a| * |b|)`, and reversal multiplies it by `(-1) ^ (n / 2)`. If
also `k x x = 0`, a list with a repeated entry has value `0`; this is a separate hypothesis since
skewness does not imply it in characteristic `2`. Finally, the value is linear in each entry
whose row of `k` is a linear combination of other rows.

The definitions and most of the laws are restated from the Lean formalization accompanying
[OpenAI2026MatrixExponentNineFourths] at revision `3344da59`: the modules
`OAI.LinearAlgebra.MatrixExponent.Sphere.Private.Preparation` (`contract`, `wick`, `partialWick`
and their laws), `OAI.LinearAlgebra.MatrixExponent.Sphere.Seam` (row scaling, restriction and
ring homomorphisms) and `OAI.LinearAlgebra.MatrixExponent.Sphere.Plant.Decoded` (`wick_append`).
There the paper's fermionic correlators (section *Fermionic sphere tensors*, subsection *The
kernel and its coefficients*) are this Pfaffian of the matrix of contractions. The first-row sum
`wick_cons_eq_sum` and the permutation sign `wick_ofFn_comp_perm` are added here.

## Porting from the source

Renamed laws: `wick_odd` is `wick_eq_zero_of_odd`, `wick_eq_on` is `wick_congr`, `wick_hom` is
`map_wick`, `wick_scale_rows` is `wick_mul_mul`, `wick_scale_kernel` is `wick_const_mul`,
`wick_repeat` is `wick_eq_zero_of_not_nodup`, `contract_scale` is `contract_const_mul`,
`contract_vanish` is `contract_eq_zero`, and `contract_sublist_congr` is part of
`contract_congr`. The source's `wick_reverse` (stated with `wick (-k)`) follows from this
`wick_reverse` and `wick_const_mul k (-1)`. The source's `wick_reverse_sign`, which reverses a
block inside `p ++ xs ++ s`, is only used here inside the proof of `wick_reverse` (the case of
empty `p` and `s`) and is not public. The source's `contract_sub`, `contract_anticomm`,
`partialWick_linear`, `partialWick_contract` and `partialWick_append` are private helpers here
under the same names, `contract_square` and `partialWick_vanish` are the private `contract_self`
and `partialWick_eq_self`, and `partialWick_congr` is not ported.

## Main definitions

* `Cslib.Pfaffian.contract`: the signed sum over deletions of one entry.
* `Cslib.Pfaffian.wick`: the signed perfect matching sum of a list.
* `Cslib.Pfaffian.partialWick`: the signed sum over partial matchings, with a residual weight.

## Main results

* `Cslib.Pfaffian.wick_cons_eq_sum`: the expansion along the first entry.
* `Cslib.Pfaffian.wick_eq_zero_of_odd`, `Cslib.Pfaffian.wick_congr`, `Cslib.Pfaffian.map_wick`,
  `Cslib.Pfaffian.wick_map`, `Cslib.Pfaffian.wick_const_mul`, `Cslib.Pfaffian.wick_mul_mul`.
* `Cslib.Pfaffian.wick_append`: multiplicativity when the cross kernel vanishes.
* `Cslib.Pfaffian.wick_swap`, `Cslib.Pfaffian.wick_ofFn_comp_perm`,
  `Cslib.Pfaffian.wick_swap_blocks`, `Cslib.Pfaffian.wick_reverse`: reordering a skew kernel.
* `Cslib.Pfaffian.wick_eq_zero_of_not_nodup`: repeated entries for an alternating kernel.
* `Cslib.Pfaffian.wick_linear`: linearity in one entry.
* `Cslib.Pfaffian.wick_add`, `Cslib.Pfaffian.wick_add_append`: expansion of a sum of kernels.

## References

* [OpenAI2026MatrixExponentNineFourths], section *Fermionic sphere tensors*, subsection *The
  kernel and its coefficients*
-/

public section

namespace Cslib.Pfaffian

variable {α β R S : Type*} [CommRing R] [CommRing S]

/-! ### Deleting one entry -/

/-- The signed sum over deletions of one entry: the entry at position `i` contributes
`(-1) ^ i * f xs[i] * P (xs.eraseIdx i)` (`contract_eq_sum`). -/
def contract (f : α → R) (P : List α → R) : List α → R
  | [] => 0
  | x :: xs => f x * P xs - contract f (fun ys => P (x :: ys)) xs

@[simp] theorem contract_nil (f : α → R) (P : List α → R) : contract f P [] = 0 := by
  rw [contract]

theorem contract_cons (f : α → R) (P : List α → R) (x : α) (xs : List α) :
    contract f P (x :: xs) = f x * P xs - contract f (fun ys => P (x :: ys)) xs := by
  rw [contract]

theorem contract_eq_sum (f : α → R) (P : List α → R) (xs : List α) :
    contract f P xs = ∑ i : Fin xs.length, (-1) ^ (i : ℕ) * f xs[i] * P (xs.eraseIdx i) := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := xs.length) _).symm
    simp [pow_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]

/-- `contract f P xs` only reads `P` on sublists of `xs` one shorter than `xs`. -/
theorem contract_congr {P Q : List α → R} (f : α → R) (xs : List α)
    (h : ∀ ys : List α, ys.Sublist xs → ys.length + 1 = xs.length → P ys = Q ys) :
    contract f P xs = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    rw [contract_cons, contract_cons, h xs (by simp) rfl]
    congr 1
    exact ih fun ys hy he => h _ (hy.cons_cons x) (by simp [he])

private theorem contract_congr_left {f g : α → R} {P : List α → R} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : contract f P xs = contract g P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [contract_cons, contract_cons, h.1, ih h.2]

theorem contract_const_mul (f : α → R) (P : List α → R) (c : R) (xs : List α) :
    contract f (fun ys => c * P ys) xs = c * contract f P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, ih (fun ys => P (x :: ys))]; ring

private theorem contract_sub (f : α → R) (P Q : List α → R) (xs : List α) :
    contract f (fun ys => P ys - Q ys) xs = contract f P xs - contract f Q xs := by
  induction xs generalizing P Q with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons,
      ih (fun ys => P (x :: ys)) (fun ys => Q (x :: ys))]
    ring

private theorem contract_neg (f : α → R) (P : List α → R) (xs : List α) :
    contract f (fun ys => -P ys) xs = -contract f P xs := by
  simpa using contract_const_mul f P (-1) xs

private theorem contract_add (f : α → R) (P Q : List α → R) (xs : List α) :
    contract f (fun ys => P ys + Q ys) xs = contract f P xs + contract f Q xs := by
  have h := contract_sub f P (fun ys => -Q ys) xs
  simp only [sub_neg_eq_add] at h
  rw [h, contract_neg, sub_neg_eq_add]

private theorem contract_zero (f : α → R) (xs : List α) : contract f (fun _ => 0) xs = 0 := by
  simpa using contract_const_mul f (fun _ => 0) 0 xs

private theorem contract_add_left (f g : α → R) (P : List α → R) (xs : List α) :
    contract (fun x => f x + g x) P xs = contract f P xs + contract g P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, contract_cons, ih]; ring

private theorem contract_twice (f g : α → R) (P : List α → R) (x : α) (xs : List α) :
    contract f (contract g P) (x :: xs) =
      f x * contract g P xs - g x * contract f P xs +
        contract f (contract g (fun ys => P (x :: ys))) xs := by
  simp only [contract_cons, contract_sub, contract_const_mul]
  ring

/-- Deleting twice with the same weight cancels, even in characteristic `2`. -/
private theorem contract_self (f : α → R) (P : List α → R) (xs : List α) :
    contract f (contract f P) xs = 0 := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih => simp only [contract_twice, ih, sub_self, add_zero]

private theorem contract_anticomm (f g : α → R) (P : List α → R) (xs : List α) :
    contract f (contract g P) xs = -contract g (contract f P) xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_twice, contract_twice, ih]; ring

/-- A weight vanishing on `xs` gives `0`. -/
theorem contract_eq_zero (f : α → R) (P : List α → R) {xs : List α} (h : ∀ x ∈ xs, f x = 0) :
    contract f P xs = 0 := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [contract_cons, h.1, zero_mul, ih _ h.2, sub_self]

/-- Entries of weight `0` at the end are never deleted. -/
theorem contract_append (f : α → R) (P : List α → R) (xs : List α) {ys : List α}
    (h : ∀ y ∈ ys, f y = 0) :
    contract f P (xs ++ ys) = contract f (fun t => P (t ++ ys)) xs := by
  induction xs generalizing P with
  | nil => exact contract_eq_zero f P h
  | cons x xs ih => rw [List.cons_append, contract_cons, contract_cons, ih]; rfl

/-! ### The perfect matching sum -/

private def wickAux (k : α → α → R) : ℕ → List α → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, x :: xs => contract (k x) (wickAux k n) xs

/-- The signed sum over perfect matchings of the positions of `xs`, each pair `(i, j)` with
`i < j` weighted by `k xs[i] xs[j]`; for a skew kernel, the Pfaffian of `(k xs[i] xs[j])ᵢⱼ`. It is
defined by expansion along the first entry (`wick_cons`, `wick_cons_eq_sum`). -/
def wick (k : α → α → R) (xs : List α) : R := wickAux k xs.length xs

private theorem wickAux_eq (k : α → α → R) (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    wickAux k n xs = wick k xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [wickAux, wick]
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [wick, List.length_cons, wickAux]
        apply contract_congr
        intro ys _ hy
        simp only [List.length_cons] at hn
        rw [ih n (by omega) ys (by omega), ih xs.length (by omega) ys (by omega)]

@[simp] theorem wick_nil (k : α → α → R) : wick k [] = 1 := by
  simp [wick, wickAux]

theorem wick_cons (k : α → α → R) (x : α) (xs : List α) :
    wick k (x :: xs) = contract (k x) (wick k) xs := by
  change contract (k x) (wickAux k xs.length) xs = _
  exact contract_congr _ _ fun ys _ hy => wickAux_eq k _ ys (by omega)

/-- **Expansion along the first entry.** The first entry is paired with each later entry
`xs[i]`, with sign `(-1) ^ i`, and the rest is expanded recursively. -/
theorem wick_cons_eq_sum (k : α → α → R) (x : α) (xs : List α) :
    wick k (x :: xs) =
      ∑ i : Fin xs.length, (-1) ^ (i : ℕ) * k x xs[i] * wick k (xs.eraseIdx i) := by
  rw [wick_cons, contract_eq_sum]

@[simp] theorem wick_pair (k : α → α → R) (x y : α) : wick k [x, y] = k x y := by
  simp [wick_cons, contract_cons]

variable {k : α → α → R}

theorem wick_eq_zero_of_odd {xs : List α} (h : Odd xs.length) : wick k xs = 0 := by
  rw [Nat.odd_iff] at h
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [wick_cons, ← contract_zero (k x) xs]
      apply contract_congr
      intro ys _ hy
      simp only [List.length_cons] at h hn
      exact ih ys.length (by omega) (by omega) rfl

/-- The value only depends on the kernel on the entries of the list. -/
theorem wick_congr {l : α → α → R} {xs : List α} (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = l x y) :
    wick k xs = wick l xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons,
        contract_congr_left fun y hy => h x (by simp) y (List.mem_cons_of_mem _ hy)]
      apply contract_congr
      intro ys hy he
      exact ih ys.length (by omega) (fun a ha b hb =>
        h a (List.mem_cons_of_mem _ (hy.subset ha)) b (List.mem_cons_of_mem _ (hy.subset hb))) rfl

/-- Ring homomorphisms commute with the expansion. -/
theorem map_wick {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (k : α → α → R)
    (xs : List α) : f (wick k xs) = wick (fun x y => f (k x y)) xs := by
  have hc (g : α → R) (P : List α → R) (ys : List α) :
      f (contract g P ys) = contract (fun x => f (g x)) (fun t => f (P t)) ys := by
    induction ys generalizing P with
    | nil => simp
    | cons y ys ih => rw [contract_cons, contract_cons, map_sub, map_mul, ih]
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, hc]
      exact contract_congr _ _ fun ys _ hy => ih ys.length (by omega) ys rfl

/-- Relabelling the entries pulls the kernel back. -/
theorem wick_map (k : β → β → R) (f : α → β) (xs : List α) :
    wick k (xs.map f) = wick (fun x y => k (f x) (f y)) xs := by
  have hc (q : β → R) (P : List β → R) (ys : List α) :
      contract q P (ys.map f) = contract (fun x => q (f x)) (fun t => P (t.map f)) ys := by
    induction ys generalizing P with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons, contract_cons, contract_cons, ih]; rfl
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [List.map_cons, wick_cons, wick_cons, hc]
      exact contract_congr _ _ fun ys _ hy => ih ys.length (by omega) ys rfl

/-- Scaling the kernel by `c` scales the value by `c` once per pair. -/
theorem wick_const_mul (k : α → α → R) (c : R) (xs : List α) :
    wick (fun x y => c * k x y) xs = c ^ (xs.length / 2) * wick k xs := by
  have hl (f : α → R) (P : List α → R) (ys : List α) :
      contract (fun y => c * f y) P ys = c * contract f P ys := by
    induction ys generalizing P with
    | nil => simp
    | cons y ys ih => rw [contract_cons, contract_cons, ih]; ring
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    match xs with
    | [] => subst n; simp
    | [x] => simp [wick_cons]
    | x :: y :: zs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, hl]
      have e : contract (k x) (wick (fun x y => c * k x y)) (y :: zs) =
          contract (k x) (fun us => c ^ (zs.length / 2) * wick k us) (y :: zs) :=
        contract_congr _ _ fun us _ hu => ih zs.length (by omega) us (by simpa using hu)
      rw [e, contract_const_mul, show n / 2 = zs.length / 2 + 1 by omega, pow_succ', mul_assoc]

/-- Scaling row and column `x` of the kernel by `f x` scales the value by `∏ f`, since every
entry occurs in exactly one pair. -/
theorem wick_mul_mul (k : α → α → R) (f : α → R) (xs : List α) :
    wick (fun x y => f x * f y * k x y) xs = (xs.map f).prod * wick k xs := by
  have hc (c : R) (g : α → R) (P : List α → R) (ys : List α) :
      contract (fun x => c * f x * g x) (fun t => (t.map f).prod * P t) ys =
        c * (ys.map f).prod * contract g P ys := by
    induction ys generalizing P with
    | nil => simp
    | cons y ys ih =>
      simp only [contract_cons, List.map_cons, List.prod_cons, mul_assoc (f y)]
      rw [contract_const_mul, ih (fun t => P (y :: t))]
      ring
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, List.map_cons, List.prod_cons, ← hc]
      exact contract_congr _ _ fun ys _ hy => ih ys.length (by omega) ys rfl

/-- **Multiplicativity.** If the kernel vanishes from every entry of `xs` to every entry of `ys`,
the matchings of `xs ++ ys` are those of `xs` and of `ys` side by side. -/
theorem wick_append {xs ys : List α} (h : ∀ x ∈ xs, ∀ y ∈ ys, k x y = 0) :
    wick k (xs ++ ys) = wick k xs * wick k ys := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, wick_cons, wick_cons, contract_append _ _ _ h.1, mul_comm,
        ← contract_const_mul]
      refine contract_congr _ _ fun zs hz he => ?_
      rw [mul_comm]
      exact ih zs.length (by omega) (fun z hz' => h.2 z (hz.subset hz')) rfl

/-! ### Reordering a skew kernel -/

private theorem wick_two (x y : α) (xs : List α) :
    wick k (x :: y :: xs) = k x y * wick k xs - contract (k x) (contract (k y) (wick k)) xs := by
  rw [wick_cons, contract_cons, show (fun ys => wick k (y :: ys)) = _ from funext (wick_cons k y)]

private theorem contract_swap (f : α → R) (P : List α → R) (x y : α) (p s : List α)
    (h : ∀ q : List α, q.length ≤ p.length → ∀ t, P (q ++ y :: x :: t) = -P (q ++ x :: y :: t)) :
    contract f P (p ++ y :: x :: s) = -contract f P (p ++ x :: y :: s) := by
  induction p generalizing P with
  | nil =>
    have e : (fun t => P (y :: x :: t)) = (fun t => -P (x :: y :: t)) := funext (h [] le_rfl)
    simp only [List.nil_append, contract_cons, e, contract_neg]
    ring
  | cons z p ih =>
    have e := ih (fun t => P (z :: t)) (fun q hq t => h (z :: q) (by simpa using hq) t)
    simp only [List.cons_append, contract_cons, h p (by simp), e]
    ring

/-- **Adjacent transposition.** For a skew kernel, exchanging two adjacent entries changes the
sign. -/
theorem wick_swap (skew : ∀ x y, k y x = -k x y) (p s : List α) (x y : α) :
    wick k (p ++ y :: x :: s) = -wick k (p ++ x :: y :: s) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, wick_two]
      rw [skew x y, contract_anticomm]
      ring
    | cons z p =>
      simp only [List.cons_append, wick_cons]
      apply contract_swap
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

private theorem wick_move (skew : ∀ x y, k y x = -k x y) (p q s : List α) (x : α) :
    wick k (p ++ x :: (q ++ s)) = (-1 : R) ^ q.length * wick k (p ++ (q ++ x :: s)) := by
  induction q generalizing p with
  | nil => simp
  | cons y q ih =>
    have e := ih (p ++ [y])
    simp only [List.append_assoc, List.singleton_append] at e
    rw [List.cons_append, wick_swap skew, e, List.length_cons, pow_succ, List.cons_append]
    ring

/-- **Exchanging two blocks.** For a skew kernel, exchanging adjacent blocks `a` and `b`
multiplies the value by `(-1) ^ (|a| * |b|)`. -/
theorem wick_swap_blocks (skew : ∀ x y, k y x = -k x y) (p a b s : List α) :
    wick k (p ++ a ++ b ++ s) = (-1 : R) ^ (a.length * b.length) * wick k (p ++ b ++ a ++ s) := by
  induction a generalizing p with
  | nil => simp
  | cons x a ih =>
    have e := ih (p ++ [x])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    simp only [List.append_assoc, List.cons_append, List.length_cons, Nat.add_mul, one_mul,
      pow_add]
    rw [e, wick_move skew, mul_assoc]

private theorem wick_ofFn_swap (skew : ∀ x y, k y x = -k x y) :
    ∀ {m : ℕ} (w : Fin (m + 1) → α) (i : Fin m) (p : List α),
      wick k (p ++ List.ofFn (w ∘ Equiv.swap i.castSucc i.succ)) = -wick k (p ++ List.ofFn w)
  | 0, _, i, _ => i.elim0
  | m + 1, w, i, p => by
    cases i using Fin.cases with
    | zero =>
      have h (j : Fin m) : Equiv.swap (0 : Fin (m + 2)) 1 j.succ.succ = j.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (by rw [← Fin.succ_zero_eq_one]; exact (Fin.succ_injective _).ne (Fin.succ_ne_zero j))
      simpa [List.ofFn_succ, h] using wick_swap skew p _ (w 0) (w 1)
    | succ i =>
      have h0 : (w ∘ Equiv.swap i.succ.castSucc i.succ.succ) 0 = w 0 :=
        congrArg w (Equiv.swap_apply_of_ne_of_ne (by simp [eq_comm]) (Fin.succ_ne_zero _).symm)
      have hs : (fun j : Fin (m + 1) => (w ∘ Equiv.swap i.succ.castSucc i.succ.succ) j.succ) =
          (w ∘ Fin.succ) ∘ Equiv.swap i.castSucc i.succ := by
        funext j
        simp only [Function.comp_apply]
        rw [← Fin.succ_castSucc, (Fin.succ_injective _).swap_apply]
      have e := wick_ofFn_swap skew (w ∘ Fin.succ) i (p ++ [w 0])
      simp only [List.append_assoc, List.singleton_append] at e
      rw [List.ofFn_succ, List.ofFn_succ (f := w), h0, hs]
      exact e

/-- **Permutation sign.** For a skew kernel, listing the entries `v` in the order given by `σ`
multiplies the value by the sign of `σ`. -/
theorem wick_ofFn_comp_perm (skew : ∀ x y, k y x = -k x y) {n : ℕ} (v : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    wick k (List.ofFn (v ∘ σ)) = (Equiv.Perm.sign σ : ℤ) * wick k (List.ofFn v) := by
  cases n with
  | zero => simp [Subsingleton.elim σ 1]
  | succ n =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) :=
      Equiv.Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction generalizing v with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      rw [Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne]
      simpa using wick_ofFn_swap skew v i []
    | one => simp
    | mul σ τ _ _ hσ hτ =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ, Equiv.Perm.sign_mul]
      push_cast
      ring

/-- **Reversal.** For a skew kernel, reversing the list multiplies the value by
`(-1) ^ (n / 2)`. -/
theorem wick_reverse (skew : ∀ x y, k y x = -k x y) (xs : List α) :
    wick k xs.reverse = (-1) ^ (xs.length / 2) * wick k xs := by
  suffices h : ∀ p s : List α,
      wick k (p ++ xs.reverse ++ s) = (-1) ^ (xs.length / 2) * wick k (p ++ xs ++ s) by
    simpa using h [] []
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    intro p s
    match xs with
    | [] => simp at hn; simp [← hn]
    | [_] => simp at hn; simp [← hn]
    | x :: y :: zs =>
      simp only [List.length_cons] at hn
      have e := wick_swap_blocks skew p zs.reverse [y, x] s
      have t := ih zs.length (by omega) zs rfl (p ++ [y, x]) s
      rw [show zs.reverse.length * [y, x].length = 2 * zs.length by simp [mul_comm], pow_mul,
        neg_one_sq, one_pow, one_mul, t] at e
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        show n / 2 = zs.length / 2 + 1 by omega, pow_succ]
      rw [e, wick_swap skew]
      ring

private theorem contract_repeat (f : α → R) (P : List α → R) (x : α) (p s : List α)
    (h : ∀ q : List α, q.length ≤ p.length → ∀ t, P (q ++ x :: x :: t) = 0) :
    contract f P (p ++ x :: x :: s) = 0 := by
  induction p generalizing P with
  | nil =>
    have e : (fun t => P (x :: x :: t)) = (fun _ => 0) := funext (h [] le_rfl)
    simp only [List.nil_append, contract_cons, e, contract_zero, sub_zero, sub_self]
  | cons z p ih =>
    have e := ih (fun t => P (z :: t)) (fun q hq t => h (z :: q) (by simpa using hq) t)
    simp only [List.cons_append, contract_cons, h p (by simp), e, mul_zero, sub_self]

private theorem wick_adjacent_repeat (diag : ∀ x, k x x = 0) (p s : List α) (x : α) :
    wick k (p ++ x :: x :: s) = 0 := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    cases p with
    | nil => simp only [List.nil_append, wick_two, diag, zero_mul, contract_self, sub_self]
    | cons z p =>
      simp only [List.cons_append, wick_cons]
      apply contract_repeat
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

/-- **Repeated entries.** For an alternating kernel (skew with zero diagonal), a list with a
repeated entry has value `0`. -/
theorem wick_eq_zero_of_not_nodup (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    {xs : List α} (h : ¬xs.Nodup) : wick k xs = 0 := by
  suffices ∀ p : List α, wick k (p ++ xs) = 0 by simpa using this []
  induction xs with
  | nil => exact absurd List.nodup_nil h
  | cons a xs ih =>
    intro p
    by_cases ha : a ∈ xs
    · obtain ⟨q, s, rfl⟩ := List.append_of_mem ha
      rw [wick_move skew, ← List.append_assoc, wick_adjacent_repeat diag, mul_zero]
    · simpa using ih (fun hx => h (hx.cons ha)) (p ++ [a])

/-- **Linearity in one entry.** For a skew kernel, if the row of `x` is the combination
`∑ c i * k (g i) ·` of other rows, the value at `x` is the same combination of the values at
the `g i`. -/
theorem wick_linear {ι : Type*} (skew : ∀ x y, k y x = -k x y) {x : α} {s : Finset ι}
    {c : ι → R} {g : ι → α} (hx : ∀ y, k x y = ∑ i ∈ s, c i * k (g i) y) (p q : List α) :
    wick k (p ++ x :: q) = ∑ i ∈ s, c i * wick k (p ++ g i :: q) := by
  have hl (P : List α → R) (ys : List α) :
      contract (fun y => ∑ i ∈ s, c i * k (g i) y) P ys =
        ∑ i ∈ s, c i * contract (k (g i)) P ys := by
    induction ys generalizing P with
    | nil => simp
    | cons y ys ih =>
      simp only [contract_cons, ih, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have front (y : α) : wick k (p ++ y :: q) = (-1 : R) ^ p.length * wick k (y :: (p ++ q)) := by
    simpa using wick_swap_blocks skew [] p [y] q
  simp only [front, wick_cons]
  rw [funext hx, hl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-! ### Partial matchings and sums of kernels -/

private def partialAux (k : α → α → R) : ℕ → (List α → R) → List α → R
  | 0, P, xs => P xs
  | _ + 1, P, [] => P []
  | n + 1, P, x :: xs => partialAux k n (fun ys => P (x :: ys)) xs +
      contract (k x) (partialAux k n P) xs

/-- The signed sum over partial matchings of the positions of `xs`, each pair `(i, j)` with
`i < j` weighted by `k xs[i] xs[j]`, and each matching weighted also by `P` of the unmatched
entries in list order. Defined by `partialWick_cons`. -/
def partialWick (k : α → α → R) (P : List α → R) (xs : List α) : R :=
  partialAux k xs.length P xs

private theorem partialAux_eq (k : α → α → R) (P : List α → R) (n : ℕ) (xs : List α)
    (hn : xs.length ≤ n) : partialAux k n P xs = partialWick k P xs := by
  induction n using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => cases n <;> rfl
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.length_cons] at hn
        simp only [partialWick, List.length_cons, partialAux]
        rw [ih n (by omega) _ xs (by omega)]
        congr 1
        exact contract_congr _ _ fun ys _ hy => by
          rw [ih n (by omega) P ys (by omega), ih xs.length (by omega) P ys (by omega)]

@[simp] theorem partialWick_nil (k : α → α → R) (P : List α → R) :
    partialWick k P [] = P [] := by
  simp [partialWick, partialAux]

/-- The first entry is either unmatched, or matched with a later one. -/
theorem partialWick_cons (k : α → α → R) (P : List α → R) (x : α) (xs : List α) :
    partialWick k P (x :: xs) =
      partialWick k (fun ys => P (x :: ys)) xs + contract (k x) (partialWick k P) xs := by
  change partialWick k _ xs + contract (k x) (partialAux k xs.length P) xs = _
  congr 1
  exact contract_congr _ _ fun ys _ hy => partialAux_eq k _ _ ys (by omega)

private theorem partialWick_linear (k : α → α → R) (P Q : List α → R) (c : R) (xs : List α) :
    partialWick k (fun t => c * P t - Q t) xs = c * partialWick k P xs - partialWick k Q xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P Q with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) (fun t => Q (x :: t)) xs rfl
      have h : contract (k x) (partialWick k (fun t => c * P t - Q t)) xs =
          contract (k x) (fun t => c * partialWick k P t - partialWick k Q t) xs :=
        contract_congr _ _ fun t _ ht => ih t.length (by omega) P Q t rfl
      simp only [partialWick_cons, e, h, contract_sub, contract_const_mul]
      ring

/-- Deletion commutes with the partial matching sum. -/
private theorem partialWick_contract (k : α → α → R) (f : α → R) (P : List α → R)
    (xs : List α) : partialWick k (contract f P) xs = contract f (partialWick k P) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) xs rfl
      have h : contract (k x) (partialWick k (contract f P)) xs =
          contract (k x) (contract f (partialWick k P)) xs :=
        contract_congr _ _ fun t _ ht => ih t.length (by omega) P t rfl
      simp only [partialWick_cons, contract_cons, partialWick_linear, e, h, contract_add]
      rw [contract_anticomm]
      ring

/-- **Sum of kernels.** Expanding `k + l`, choose the pairs that use `k`; the unmatched entries
are then expanded with `l`. -/
theorem wick_add (k l : α → α → R) (xs : List α) :
    wick (fun x y => k x y + l x y) xs = partialWick k (wick l) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e (f : α → R) : contract f (wick (fun x y => k x y + l x y)) xs =
          contract f (partialWick k (wick l)) xs :=
        contract_congr _ _ fun t _ ht => ih t.length (by omega) t rfl
      rw [wick_cons, partialWick_cons, contract_add_left, e, e,
        show (fun t => wick l (x :: t)) = _ from funext (wick_cons l x), partialWick_contract,
        add_comm]

private theorem partialWick_append (k : α → α → R) (P : List α → R) (xs ys : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, k x y = 0) :
    partialWick k P (xs ++ ys) =
      partialWick k (fun s => partialWick k (fun t => P (s ++ t)) ys) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, partialWick_cons, partialWick_cons,
        ih xs.length (by omega) _ xs h.2 rfl, contract_append _ _ _ h.1]
      congr 1
      exact contract_congr _ _ fun t ht he =>
        ih t.length (by omega) P t (fun z hz => h.2 z (ht.subset hz)) rfl

private theorem partialWick_eq_self (k : α → α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = 0) : partialWick k P xs = P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [partialWick_cons, contract_eq_zero, add_zero, ih]
    · exact fun z hz y hy => h z (by simp [hz]) y (by simp [hy])
    · exact fun y hy => h x (by simp) y (by simp [hy])

/-- If `k` vanishes on pairs ending in `ys`, expanding `k + l` on `xs ++ ys` only matches entries
of `xs` by `k`. -/
theorem wick_add_append (k l : α → α → R) (xs ys : List α) (h : ∀ x y, y ∈ ys → k x y = 0) :
    wick (fun x y => k x y + l x y) (xs ++ ys) =
      partialWick k (fun s => wick l (s ++ ys)) xs := by
  rw [wick_add, partialWick_append _ _ _ _ fun x _ => h x]
  simp_rw [partialWick_eq_self k _ ys fun x _ => h x]

end Cslib.Pfaffian
