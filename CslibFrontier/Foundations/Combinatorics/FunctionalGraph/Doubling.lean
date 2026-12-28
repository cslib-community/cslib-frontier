/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Bounds.Basic

/-!
# Pointer doubling

Pointer doubling combines, in `r` rounds, the values at the `2 ^ r` points
`x, g x, g (g x), …` of a self-map `g`: round `r + 1` combines the result at `x` with the
result at `g^[2 ^ r] x`. `Cslib.Doubling.window` is this recurrence. With `min` it
computes the least value of the window.

## Main definitions

* `Cslib.Doubling.window`: the doubling recurrence.

## Main results

* `Cslib.Doubling.isLeast_window_min`: doubling with `min` computes the least value of
  the window.
* `Cslib.Doubling.window_map_on`: doubling commutes with a change of representation.
* `Cslib.Doubling.isLeast_rowMin`: the least value on an initial segment of the numbers.
-/

public section

namespace Cslib.Doubling

variable {α β : Type*}

/-- `window op g v r x` combines by `op` the values of `v` at the `2 ^ r` points
`x, g x, g (g x), …`, the way pointer doubling does. -/
@[expose] def window (op : β → β → β) (g : α → α) (v : α → β) : ℕ → α → β
  | 0 => v
  | r + 1 => fun x => op (window op g v r x) (window op g v r (g^[2 ^ r] x))

/-- Doubling commutes with a change of representation that the successor respects on a
set closed under it. -/
theorem window_map_on {α' β' : Type*} {φ : α → α'} {ψ : β → β'} {op : β → β → β}
    {op' : β' → β' → β'} {g : α → α} {g' : α' → α'} {v : α → β} {v' : α' → β'} {s : Set α}
    (hs : ∀ x ∈ s, g x ∈ s) (hg : ∀ x ∈ s, φ (g x) = g' (φ x))
    (hv : ∀ x ∈ s, ψ (v x) = v' (φ x)) (hop : ∀ a b, ψ (op a b) = op' (ψ a) (ψ b)) (r : ℕ)
    {x : α} (hx : x ∈ s) : ψ (window op g v r x) = window op' g' v' r (φ x) := by
  have hit (k : ℕ) {y : α} (hy : y ∈ s) : g^[k] y ∈ s ∧ φ (g^[k] y) = g'^[k] (φ y) := by
    induction k generalizing y with
    | zero => exact ⟨hy, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hg y hy]
      exact ih (hs y hy)
  induction r generalizing x with
  | zero => exact hv x hx
  | succ r ih =>
    change ψ (op (window op g v r x) (window op g v r (g^[2 ^ r] x))) =
      op' (window op' g' v' r (φ x)) (window op' g' v' r (g'^[2 ^ r] (φ x)))
    rw [hop, ih hx, ih (hit _ hx).1, (hit _ hx).2]

/-- Doubling commutes with a change of representation. -/
theorem window_map {α' β' : Type*} {φ : α → α'} {ψ : β → β'} {op : β → β → β}
    {op' : β' → β' → β'} {g : α → α} {g' : α' → α'} {v : α → β} {v' : α' → β'}
    (hg : Function.Semiconj φ g g') (hv : ∀ x, ψ (v x) = v' (φ x))
    (hop : ∀ a b, ψ (op a b) = op' (ψ a) (ψ b)) (r : ℕ) (x : α) :
    ψ (window op g v r x) = window op' g' v' r (φ x) :=
  window_map_on (s := Set.univ) (fun _ _ => trivial) (fun x _ => hg.eq x) (fun x _ => hv x)
    hop r trivial

/-- Doubling with `min` gives the least value of the window. -/
theorem isLeast_window_min [LinearOrder β] (g : α → α) (v : α → β) (r : ℕ) (x : α) :
    IsLeast ((fun k => v (g^[k] x)) '' Set.Iio (2 ^ r)) (window min g v r x) := by
  induction r generalizing x with
  | zero =>
    have : (fun k => v (g^[k] x)) '' Set.Iio (2 ^ 0) = {v x} := by
      ext b
      simp [eq_comm]
    rw [this]
    exact isLeast_singleton
  | succ r ih =>
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
    have : (fun k => v (g^[k] x)) '' Set.Iio (2 ^ (r + 1)) =
        (fun k => v (g^[k] x)) '' Set.Iio (2 ^ r) ∪
          (fun k => v (g^[k] (g^[2 ^ r] x))) '' Set.Iio (2 ^ r) := by
      ext b
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_union, h2]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_or_ge k (2 ^ r) with h | h
        · exact .inl ⟨k, h, rfl⟩
        · exact .inr ⟨k - 2 ^ r, by omega, by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨k + 2 ^ r, by omega, by rw [Function.iterate_add_apply]⟩
    rw [this]
    exact (ih x).union (ih _)

/-- The least of `v` on the first `2 ^ r` numbers below `N`, by doubling along the
successor that stops at `N - 1`. -/
@[expose] def rowMin [LinearOrder β] (N : ℕ) (v : ℕ → β) (r : ℕ) : β :=
  window min (fun x => min (x + 1) (N - 1)) v r 0

/-- `rowMin` is the least value on the first `2 ^ r` numbers below `N`, so on all of
them once `N ≤ 2 ^ r`. -/
theorem isLeast_rowMin [LinearOrder β] {N : ℕ} (v : ℕ → β) (hN : 0 < N) (r : ℕ) :
    IsLeast (v '' Set.Iio (min N (2 ^ r))) (rowMin N v r) := by
  have hit (k : ℕ) : (fun x => min (x + 1) (N - 1))^[k] 0 = min k (N - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      omega
  have h := isLeast_window_min (fun x => min (x + 1) (N - 1)) v r 0
  have hset : (fun k => v ((fun x => min (x + 1) (N - 1))^[k] 0)) '' Set.Iio (2 ^ r) =
      v '' Set.Iio (min N (2 ^ r)) := by
    ext b
    simp only [Set.mem_image, Set.mem_Iio, hit]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨min k (N - 1), by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, by omega, by rw [show min k (N - 1) = k by omega]⟩
  rwa [hset] at h

end Cslib.Doubling
