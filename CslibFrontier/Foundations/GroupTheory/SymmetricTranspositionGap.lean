/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.GroupL2Convolution
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Random-Transposition Spectral Gap on `S_n` (`n ≥ 3`)

This module proves the Diaconis–Shahshahani (1981) uniform random-transposition spectral gap on the
symmetric group `Equiv.Perm (Fin n)` for every `n ≥ 3` by an elementary, representation-theory-free
coset-projection induction `S_3 → S_4 → ⋯ → S_n`:

1. **Base case `S_3` (`n = 3`):** On `S_3`, every transposition flips permutation parity, so summing
   over the `3` transpositions pairs even and odd permutations; for `∑ x, h x = 0`, the sum of
   inner products equals `-2 (∑_{even} h)² ≤ 0`.
2. **Coset-projection energy cap (`n ≥ 2`):** Letting `P_k h (x)` be the average of `h` over the
   point-stabilizer coset `{y : y (x⁻¹ k) = k}`, an exact Gram-matrix cancellation over pairs
   `(k, l)` yields `∑_k ‖P_k h‖₂² ≤ (n / (n - 1)) ‖h‖₂²` on `1⊥`.
3. **Inductive step (`S_{n-1} → S_n`):** Restricting to the `n` point-stabilizer cosets fixing
   each `k : Fin n`, applying the induction hypothesis to centered fiber restrictions, and
   double-counting each transposition `(u v)` across the `n - 2` omitted indices `k ∉ {u, v}` proves
   `∑_{i < j} ∑_x h((i j) * x) * h x ≤ (n (n - 3) / 2) ∑_x h(x)²` and hence the exact spectral
   gap `(2 / (n - 1)) * ‖h‖₂²` for the uniform random-transposition Dirichlet form.

## Main definitions

* `Cslib.SymmetricTranspositionGap.swapDirichlet`: normalized Dirichlet form
  `(1 / (2 * n!)) ∑_x (h (τ * x) - h x)²` for `τ : Equiv.Perm (Fin n)`.

## Main results

* `Cslib.SymmetricTranspositionGap.swapDirichlet_nonneg`: nonnegativity of `swapDirichlet`.
* `Cslib.SymmetricTranspositionGap.swapDirichlet_eq_l2Inner_sub`: identity
  `swapDirichlet τ h = l2Inner h h - (∑ x, h (τ * x) * h x) / n!`.
* `Cslib.SymmetricTranspositionGap.sum_swap_inner_le`: sharp transposition quadratic-form bound
  `∑_{i < j} ∑_x h ((i j) * x) * h x ≤ (n (n - 3) / 2) ∑_x h(x)²` for `n ≥ 3` and `∑ x, h x = 0`.
* `Cslib.SymmetricTranspositionGap.sum_swapDirichlet_ge`: summed Dirichlet gap
  `n * l2Inner h h ≤ ∑_{i < j} swapDirichlet (swap i j) h` for `n ≥ 3` and `∑ x, h x = 0`.
* `Cslib.SymmetricTranspositionGap.avg_swapDirichlet_ge`: uniform random-transposition spectral gap
  `(2 / (n - 1)) * l2Inner h h ≤ avg_{i < j} swapDirichlet (swap i j) h` for `n ≥ 3` on `1⊥`.
-/

public section

namespace Cslib.SymmetricTranspositionGap

open Equiv Finset Cslib

/-! ### Section 1: Fiber bijections and coset-projection energy cap -/

/-- Normalized transposition Dirichlet form `(1 / (2 * n!)) ∑_x (h (τ * x) - h x)²`. -/
@[expose] noncomputable def swapDirichlet {n : ℕ} (τ : Perm (Fin n)) (h : Perm (Fin n) → ℝ) : ℝ :=
  (∑ x : Perm (Fin n), (h (τ * x) - h x) ^ 2) / (2 * (Fintype.card (Perm (Fin n)) : ℝ))

private noncomputable def optEquiv {n : ℕ} (a : Fin (n + 1)) : Option (Fin n) ≃ Fin (n + 1) :=
  Equiv.ofBijective (Option.elim' a a.succAbove) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro x y hxy
    cases x with
    | none => cases y with
      | none => rfl
      | some j => exact absurd hxy.symm (Fin.succAbove_ne a j)
    | some i => cases y with
      | none => exact absurd hxy (Fin.succAbove_ne a i)
      | some j => exact congrArg some (Fin.succAbove_right_injective hxy)

private theorem optEquiv_none {n : ℕ} (a : Fin (n + 1)) : optEquiv a none = a := rfl

private theorem optEquiv_some {n : ℕ} (a : Fin (n + 1)) (i : Fin n) :
    optEquiv a (some i) = a.succAbove i := rfl

private noncomputable def fiberMap {n : ℕ} (k a : Fin (n + 1)) (p : Perm (Fin n)) :
    Perm (Fin (n + 1)) :=
  ((optEquiv a).symm.trans (Equiv.optionCongr p)).trans (optEquiv k)

private theorem fiberMap_apply_self {n : ℕ} (k a : Fin (n + 1)) (p : Perm (Fin n)) :
    fiberMap k a p a = k := by
  change optEquiv k (Equiv.optionCongr p ((optEquiv a).symm (optEquiv a none))) = k
  rw [Equiv.symm_apply_apply]; rfl

private theorem fiberMap_apply_succAbove {n : ℕ} (k a : Fin (n + 1)) (p : Perm (Fin n))
    (i : Fin n) : fiberMap k a p (a.succAbove i) = k.succAbove (p i) := by
  change optEquiv k (Equiv.optionCongr p ((optEquiv a).symm (optEquiv a (some i)))) = _
  rw [Equiv.symm_apply_apply]; rfl

private theorem fiberMap_injective {n : ℕ} (k a : Fin (n + 1)) :
    Function.Injective (fiberMap k a) := fun p q hpq => by
  refine Equiv.ext fun i => ?_
  have h := Equiv.Perm.congr_fun hpq (a.succAbove i)
  rw [fiberMap_apply_succAbove, fiberMap_apply_succAbove] at h
  exact Fin.succAbove_right_injective h

private theorem fiberMap_surj {n : ℕ} (k a : Fin (n + 1)) {x : Perm (Fin (n + 1))}
    (hx : x a = k) : ∃ p : Perm (Fin n), fiberMap k a p = x := by
  let q : Perm (Option (Fin n)) := ((optEquiv a).trans x).trans (optEquiv k).symm
  have hq_none : q none = none := by
    change (optEquiv k).symm (x (optEquiv a none)) = none
    rw [optEquiv_none, hx]
    exact (Equiv.symm_apply_eq (optEquiv k)).mpr rfl
  have hq_some (i : Fin n) : ∃ j : Fin n, q (some i) = some j := by
    cases h : q (some i) with
    | none => exact absurd (q.injective (h.trans hq_none.symm)) (Option.some_ne_none i)
    | some j => exact ⟨j, rfl⟩
  let pf : Fin n → Fin n := fun i => (hq_some i).choose
  have hpf (i : Fin n) : q (some i) = some (pf i) := (hq_some i).choose_spec
  have hpf_inj : Function.Injective pf := fun i j hij => by
    have : q (some i) = q (some j) := by rw [hpf, hpf, hij]
    exact Option.some_injective _ (q.injective this)
  let p : Perm (Fin n) := Equiv.ofBijective pf
    ((Fintype.bijective_iff_injective_and_card pf).mpr ⟨hpf_inj, rfl⟩)
  refine ⟨p, Equiv.ext fun j => ?_⟩
  obtain ⟨o, rfl⟩ := (optEquiv a).surjective j
  cases o with
  | none => rw [optEquiv_none, fiberMap_apply_self, hx]
  | some i =>
    rw [optEquiv_some, fiberMap_apply_succAbove]
    have hq' := congrArg (optEquiv k) (hpf i)
    simpa only [q, Equiv.trans_apply, Equiv.apply_symm_apply, optEquiv_some, p,
      Equiv.coe_ofBijective] using hq'.symm

private theorem swap_mul_fiberMap {n : ℕ} (k a : Fin (n + 1)) (p : Perm (Fin n)) (i j : Fin n) :
    swap (k.succAbove i) (k.succAbove j) * fiberMap k a p = fiberMap k a (swap i j * p) := by
  refine Equiv.ext fun r => ?_
  obtain ⟨o, rfl⟩ := (optEquiv a).surjective r
  cases o with
  | none =>
    simp only [optEquiv_none, Perm.mul_apply, fiberMap_apply_self,
      swap_apply_of_ne_of_ne (Fin.succAbove_ne k i).symm (Fin.succAbove_ne k j).symm]
  | some m =>
    simp only [optEquiv_some, Perm.mul_apply, fiberMap_apply_succAbove,
      swap_apply_def, Fin.succAbove_right_injective.eq_iff]
    split_ifs <;> rfl

private theorem sum_filter_eq_fiberMap {n : ℕ} (k a : Fin (n + 1)) (F : Perm (Fin (n + 1)) → ℝ) :
    ∑ x ∈ univ.filter (fun x : Perm (Fin (n + 1)) => x a = k), F x =
      ∑ p : Perm (Fin n), F (fiberMap k a p) := by
  symm
  refine Finset.sum_nbij (fiberMap k a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _; simp only [mem_filter, mem_univ, true_and, fiberMap_apply_self]
  · intro p _ q _ h; exact fiberMap_injective k a h
  · intro x hx
    obtain ⟨p, hp⟩ := fiberMap_surj k a (mem_filter.mp hx).2
    exact ⟨p, mem_coe.mpr (mem_univ p), hp⟩

private theorem card_perm_fix {n : ℕ} (k a : Fin (n + 1)) :
    (univ.filter fun x : Perm (Fin (n + 1)) => x a = k).card = Nat.factorial n := by
  have h := sum_filter_eq_fiberMap k a (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_perm, Fintype.card_fin] at h
  exact_mod_cast h

private theorem card_perm_fix2 {n : ℕ} {a b k l : Fin (n + 2)} (hab : a ≠ b) (hkl : k ≠ l) :
    (univ.filter fun x : Perm (Fin (n + 2)) => x a = k ∧ x b = l).card = Nat.factorial n := by
  obtain ⟨ob, hob⟩ := (optEquiv a).surjective b
  obtain ⟨ol, hol⟩ := (optEquiv k).surjective l
  cases ob with
  | none => exact absurd hob hab
  | some b' =>
    cases ol with
    | none => exact absurd hol hkl
    | some l' =>
      have hb : b = a.succAbove b' := hob.symm
      have hl : l = k.succAbove l' := hol.symm
      have h : (∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x a = k),
            if x b = l then (1 : ℝ) else 0) =
          ∑ p : Perm (Fin (n + 1)), if p b' = l' then (1 : ℝ) else 0 := by
        rw [sum_filter_eq_fiberMap]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hb, hl, fiberMap_apply_succAbove, Fin.succAbove_right_injective.eq_iff]
      simp only [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one] at h
      have h2 : ((univ.filter fun p : Perm (Fin (n + 1)) => p b' = l').card : ℝ) =
          (Nat.factorial n : ℝ) := by exact_mod_cast card_perm_fix l' b'
      exact_mod_cast h.trans h2

private theorem two_mul_sum_sub (r : ℕ) : 2 * ∑ i : Fin (r + 1), (r - i.val) = (r + 1) * r := by
  induction r with
  | zero => simp
  | succ s ihs =>
    rw [Fin.sum_univ_castSucc]
    have h0 : ∑ x : Fin (s + 1), (s + 1 - (x.castSucc : Fin (s + 2)).val) =
        (∑ x : Fin (s + 1), (s - x.val)) + (s + 1) := by
      have hstep (x : Fin (s + 1)) : s + 1 - x.val = (s - x.val) + 1 := by omega
      simp only [Fin.val_castSucc, hstep, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [h0, Fin.val_last, Nat.sub_self, add_zero]
    linarith

private theorem card_lt_pairs (r : ℕ) :
    ((∑ i : Fin (r + 1), (univ.filter fun j : Fin (r + 1) => i < j).card : ℕ) : ℝ) =
      (r + 1 : ℝ) * (r : ℝ) / 2 := by
  have h2_nat : 2 * (∑ i : Fin (r + 1), (univ.filter fun j : Fin (r + 1) => i < j).card) =
      (r + 1) * r := by
    have hgt : ∀ i : Fin (r + 1),
        (univ.filter fun j : Fin (r + 1) => i < j).card = r - i.val := fun i => by
      have hsub : (univ.filter fun j : Fin (r + 1) => i < j).card = (Finset.Ioi i).card := by
        congr 1; ext j; simp [Finset.mem_Ioi]
      rw [hsub, Fin.card_Ioi]; omega
    simp_rw [hgt]; exact two_mul_sum_sub r
  have h2 : 2 * ((∑ i : Fin (r + 1),
      (univ.filter fun j : Fin (r + 1) => i < j).card : ℕ) : ℝ) = (r + 1 : ℝ) * (r : ℝ) := by
    exact_mod_cast h2_nat
  linarith

private noncomputable def fiberAvg {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ) (k a : Fin (n + 2)) : ℝ :=
  (∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x a = k), h x) / (Nat.factorial (n + 1) : ℝ)

private noncomputable def fiberProj {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ)
    (k : Fin (n + 2)) (x : Perm (Fin (n + 2))) : ℝ :=
  fiberAvg h k (x⁻¹ k)

private theorem fiberAvg_row_sum {n : ℕ} {h : Perm (Fin (n + 2)) → ℝ}
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) (k : Fin (n + 2)) :
    ∑ a : Fin (n + 2), fiberAvg h k a = 0 := by
  simp only [fiberAvg, ← sum_div]
  rw [div_eq_zero_iff]; left
  have hpart : ∑ a : Fin (n + 2),
      ∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x a = k), h x = ∑ x, h x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Perm (Fin (n + 2)) => x⁻¹ k) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_filter, mem_univ, true_and, Perm.inv_eq_iff_eq]; exact eq_comm
  rw [hpart, hh]

private theorem fiberAvg_col_sum {n : ℕ} {h : Perm (Fin (n + 2)) → ℝ}
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) (a : Fin (n + 2)) :
    ∑ k : Fin (n + 2), fiberAvg h k a = 0 := by
  simp only [fiberAvg, ← sum_div]
  rw [div_eq_zero_iff]; left
  rw [Finset.sum_fiberwise_of_maps_to (g := fun x : Perm (Fin (n + 2)) => x a) (t := univ)
    (fun _ _ => mem_univ _), hh]

private theorem sum_fiberProj_sq {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ) (k : Fin (n + 2)) :
    ∑ x : Perm (Fin (n + 2)), (fiberProj h k x) ^ 2 =
      (Nat.factorial (n + 1) : ℝ) * ∑ a : Fin (n + 2), (fiberAvg h k a) ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Perm (Fin (n + 2)) => x⁻¹ k) (t := univ)
    (fun _ _ => mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcongr : ∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x⁻¹ k = a),
        (fiberProj h k x) ^ 2 =
      ∑ _x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x a = k), (fiberAvg h k a) ^ 2 := by
    refine Finset.sum_congr ?_ fun x hx => ?_
    · ext x; simp only [mem_filter, mem_univ, true_and, Perm.inv_eq_iff_eq]; exact eq_comm
    · simp only [fiberProj, Perm.inv_eq_iff_eq.mpr (mem_filter.mp hx).2.symm]
  rw [hcongr, sum_const, card_perm_fix, nsmul_eq_mul]

private theorem sum_mul_fiberProj {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ) (k : Fin (n + 2)) :
    ∑ x : Perm (Fin (n + 2)), h x * fiberProj h k x =
      ∑ x : Perm (Fin (n + 2)), (fiberProj h k x) ^ 2 := by
  have hfac1 : (0 : ℝ) < Nat.factorial (n + 1) := by positivity
  rw [sum_fiberProj_sq, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : Perm (Fin (n + 2)) => x⁻¹ k) (t := univ) (fun _ _ => mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x⁻¹ k = a), h x * fiberProj h k x =
      (∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x a = k), h x) * fiberAvg h k a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr ?_ fun x hx => ?_
    · ext x; simp only [mem_filter, mem_univ, true_and, Perm.inv_eq_iff_eq]; exact eq_comm
    · simp only [fiberProj, Perm.inv_eq_iff_eq.mpr (mem_filter.mp hx).2.symm]
  have hWdef : ∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x a = k), h x =
      (Nat.factorial (n + 1) : ℝ) * fiberAvg h k a := by
    dsimp only [fiberAvg]; rw [mul_div_cancel₀ _ hfac1.ne']
  rw [h1, hWdef]; ring

private theorem sum_fiberProj_mul_ne {n : ℕ} {h : Perm (Fin (n + 2)) → ℝ}
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) {k l : Fin (n + 2)} (hkl : k ≠ l) :
    ∑ x : Perm (Fin (n + 2)), fiberProj h k x * fiberProj h l x =
      -(Nat.factorial n : ℝ) * ∑ a : Fin (n + 2), fiberAvg h k a * fiberAvg h l a := by
  have hsplit : ∑ x : Perm (Fin (n + 2)), fiberProj h k x * fiberProj h l x =
      ∑ p : Fin (n + 2) × Fin (n + 2),
        ∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x p.1 = k ∧ x p.2 = l),
          fiberAvg h k p.1 * fiberAvg h l p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Perm (Fin (n + 2)) => (x⁻¹ k, x⁻¹ l))
      (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr ?_ fun x hx => ?_
    · ext x; simp only [mem_filter, mem_univ, true_and, Prod.ext_iff, Perm.inv_eq_iff_eq]
      exact and_congr eq_comm eq_comm
    · have hx' := (mem_filter.mp hx).2
      simp only [fiberProj, Perm.inv_eq_iff_eq.mpr hx'.1.symm,
        Perm.inv_eq_iff_eq.mpr hx'.2.symm]
  rw [hsplit, Fintype.sum_prod_type]
  have hterm (a b : Fin (n + 2)) :
      (∑ x ∈ univ.filter (fun x : Perm (Fin (n + 2)) => x a = k ∧ x b = l),
        fiberAvg h k a * fiberAvg h l b) =
      if a = b then 0 else (Nat.factorial n : ℝ) * (fiberAvg h k a * fiberAvg h l b) := by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      have he : (univ.filter fun x : Perm (Fin (n + 2)) => x a = k ∧ x a = l) = ∅ :=
        filter_eq_empty_iff.mpr fun x _ ⟨h1, h2⟩ => hkl (h1.symm.trans h2)
      rw [he, sum_empty]
    · simp only [hab, ↓reduceIte, sum_const, card_perm_fix2 hab hkl, nsmul_eq_mul]
  simp_rw [hterm]
  have hsum_b (a : Fin (n + 2)) :
      (∑ b : Fin (n + 2),
        if a = b then (0 : ℝ) else (Nat.factorial n : ℝ) * (fiberAvg h k a * fiberAvg h l b)) =
        -(Nat.factorial n : ℝ) * (fiberAvg h k a * fiberAvg h l a) := by
    have h0 :
        ∑ b : Fin (n + 2), (Nat.factorial n : ℝ) * (fiberAvg h k a * fiberAvg h l b) = 0 := by
      simp only [← Finset.mul_sum, fiberAvg_row_sum hh l, mul_zero]
    have hdiff : (∑ b : Fin (n + 2),
          if a = b then (0 : ℝ) else (Nat.factorial n : ℝ) * (fiberAvg h k a * fiberAvg h l b)) +
        (Nat.factorial n : ℝ) * (fiberAvg h k a * fiberAvg h l a) =
        ∑ b : Fin (n + 2), (Nat.factorial n : ℝ) * (fiberAvg h k a * fiberAvg h l b) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ a), add_comm,
        ← Finset.add_sum_erase _ _ (mem_univ a)]
      simp only [↓reduceIte, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun b hb => by simp only [(ne_of_mem_erase hb).symm, ↓reduceIte]
    linarith
  simp_rw [hsum_b, ← Finset.mul_sum]

private theorem sum_sum_fiberProj_sq {n : ℕ} {h : Perm (Fin (n + 2)) → ℝ}
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) :
    ∑ x : Perm (Fin (n + 2)), (∑ k : Fin (n + 2), fiberProj h k x) ^ 2 =
      ((n + 2 : ℝ) / (n + 1 : ℝ)) * ∑ k : Fin (n + 2), ∑ x : Perm (Fin (n + 2)),
        (fiberProj h k x) ^ 2 := by
  set E : ℝ := ∑ k : Fin (n + 2), ∑ x : Perm (Fin (n + 2)), (fiberProj h k x) ^ 2
  have hE_eq : E = (Nat.factorial (n + 1) : ℝ) * ∑ k, ∑ a, (fiberAvg h k a) ^ 2 := by
    simp only [E, sum_fiberProj_sq, ← Finset.mul_sum]
  have hexp : ∑ x : Perm (Fin (n + 2)), (∑ k : Fin (n + 2), fiberProj h k x) ^ 2 =
      ∑ k : Fin (n + 2), ∑ l : Fin (n + 2), ∑ x : Perm (Fin (n + 2)),
        fiberProj h k x * fiberProj h l x := by
    calc ∑ x : Perm (Fin (n + 2)), (∑ k : Fin (n + 2), fiberProj h k x) ^ 2
        = ∑ x : Perm (Fin (n + 2)), ∑ k : Fin (n + 2), ∑ l : Fin (n + 2),
            fiberProj h k x * fiberProj h l x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
      _ = ∑ k : Fin (n + 2), ∑ x : Perm (Fin (n + 2)), ∑ l : Fin (n + 2),
            fiberProj h k x * fiberProj h l x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hexp]
  have hsplit (k : Fin (n + 2)) :
      ∑ l : Fin (n + 2), ∑ x : Perm (Fin (n + 2)), fiberProj h k x * fiberProj h l x =
        (∑ x : Perm (Fin (n + 2)), (fiberProj h k x) ^ 2) +
        ∑ l ∈ univ.erase k, -(Nat.factorial n : ℝ) *
          ∑ a : Fin (n + 2), fiberAvg h k a * fiberAvg h l a := by
    rw [← Finset.add_sum_erase _ _ (mem_univ k)]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => (sq _).symm
    · exact Finset.sum_congr rfl fun l hl => sum_fiberProj_mul_ne hh (ne_of_mem_erase hl).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hstep (k : Fin (n + 2)) :
      ∑ l ∈ univ.erase k, -(Nat.factorial n : ℝ) *
          ∑ a : Fin (n + 2), fiberAvg h k a * fiberAvg h l a =
        (Nat.factorial n : ℝ) * ∑ a : Fin (n + 2), (fiberAvg h k a) ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.sum_comm]
    have hcol (a : Fin (n + 2)) :
        ∑ l ∈ univ.erase k, fiberAvg h k a * fiberAvg h l a = -(fiberAvg h k a) ^ 2 := by
      have h0 : ∑ l : Fin (n + 2), fiberAvg h k a * fiberAvg h l a = 0 := by
        rw [← Finset.mul_sum, fiberAvg_col_sum hh a, mul_zero]
      rw [← Finset.add_sum_erase _ _ (mem_univ k)] at h0
      linarith [sq (fiberAvg h k a)]
    simp_rw [hcol, Finset.sum_neg_distrib]; ring
  simp_rw [hstep, ← Finset.mul_sum]
  have hfac_rec : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  have hW_sq : (Nat.factorial n : ℝ) * ∑ k, ∑ a, (fiberAvg h k a) ^ 2 = E / (n + 1 : ℝ) := by
    rw [hE_eq, hfac_rec]; field_simp [hpos]
  have halg : E + E / (n + 1 : ℝ) = ((n + 2 : ℝ) / (n + 1 : ℝ)) * E := by
    field_simp [hpos]; ring
  linarith

private theorem sum_fiberProj_sq_le {n : ℕ} (h : Perm (Fin (n + 2)) → ℝ)
    (hh : ∑ x : Perm (Fin (n + 2)), h x = 0) :
    ∑ k : Fin (n + 2), ∑ x : Perm (Fin (n + 2)), (fiberProj h k x) ^ 2 ≤
      ((n + 2 : ℝ) / (n + 1 : ℝ)) * ∑ x : Perm (Fin (n + 2)), (h x) ^ 2 := by
  set E : ℝ := ∑ k : Fin (n + 2), ∑ x : Perm (Fin (n + 2)), (fiberProj h k x) ^ 2
  set α : ℝ := (n + 1 : ℝ) / (n + 2 : ℝ)
  have hnonneg : 0 ≤ ∑ x : Perm (Fin (n + 2)), (h x - α * ∑ k : Fin (n + 2), fiberProj h k x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hident : ∑ x : Perm (Fin (n + 2)), (h x - α * ∑ k : Fin (n + 2), fiberProj h k x) ^ 2 =
      (∑ x, (h x) ^ 2) - 2 * α * (∑ k, ∑ x, h x * fiberProj h k x) +
        α ^ 2 * ∑ x, (∑ k, fiberProj h k x) ^ 2 := by
    have h1 : ∑ x : Perm (Fin (n + 2)), (h x - α * ∑ k : Fin (n + 2), fiberProj h k x) ^ 2 =
        (∑ x, (h x) ^ 2) - 2 * α * (∑ x, h x * ∑ k, fiberProj h k x) +
          α ^ 2 * ∑ x, (∑ k, fiberProj h k x) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1]; congr 2; congr 1
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hident] at hnonneg
  simp_rw [sum_mul_fiberProj] at hnonneg
  rw [sum_sum_fiberProj_sq hh] at hnonneg
  have hpos1 : (0 : ℝ) < n + 1 := by positivity
  have hpos2 : (0 : ℝ) < n + 2 := by positivity
  have halg : -2 * α * E + α ^ 2 * (((n + 2 : ℝ) / (n + 1 : ℝ)) * E) = -α * E := by
    dsimp only [α]; field_simp [hpos1.ne', hpos2.ne']; ring
  have hE_le : α * E ≤ ∑ x, (h x) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hE_le (div_nonneg hpos2.le hpos1.le)
  have hcancel : ((n + 2 : ℝ) / (n + 1 : ℝ)) * (α * E) = E := by
    dsimp only [α]; field_simp [hpos1.ne', hpos2.ne']
  linarith

/-! ### Section 2: Base case `S_3` and inductive transposition quadratic-form bound -/

private theorem fin3_swap_sum_eq_opp_sign (h : Perm (Fin 3) → ℝ) (x : Perm (Fin 3)) :
    (∑ i : Fin 3, ∑ j ∈ univ.filter (fun j : Fin 3 => i < j), h (swap i j * x)) =
      ∑ y ∈ univ.filter (fun y : Perm (Fin 3) => Perm.sign y ≠ Perm.sign x), h y := by
  have hodd : ∀ y : Perm (Fin 3), Perm.sign y ≠ Perm.sign x ↔
      y = swap 0 1 * x ∨ y = swap 0 2 * x ∨ y = swap 1 2 * x := by
    revert x; decide
  have hd1 : swap (0 : Fin 3) 1 * x ≠ swap 0 2 * x := fun he =>
    absurd (mul_right_cancel he) (by decide)
  have hd2 : swap (0 : Fin 3) 1 * x ≠ swap 1 2 * x := fun he =>
    absurd (mul_right_cancel he) (by decide)
  have hd3 : swap (0 : Fin 3) 2 * x ≠ swap 1 2 * x := fun he =>
    absurd (mul_right_cancel he) (by decide)
  have hf : univ.filter (fun y : Perm (Fin 3) => Perm.sign y ≠ Perm.sign x) =
      {swap 0 1 * x, swap 0 2 * x, swap 1 2 * x} := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hodd]
  rw [hf, sum_insert (by simp [hd1, hd2]), sum_insert (by simp [hd3]), sum_singleton,
    Fin.sum_univ_three]
  have h0 : (univ.filter fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
  have h1 : (univ.filter fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
  have h2 : (univ.filter fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
  rw [h0, h1, h2]
  simp only [sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    sum_singleton, sum_empty, add_zero, add_assoc]

private theorem sum_swap_inner_fin3 (h : Perm (Fin 3) → ℝ)
    (hh : ∑ x : Perm (Fin 3), h x = 0) :
    (∑ i : Fin 3, ∑ j ∈ univ.filter (fun j : Fin 3 => i < j),
      ∑ x : Perm (Fin 3), h (swap i j * x) * h x) ≤ 0 := by
  have hlhs : (∑ i : Fin 3, ∑ j ∈ univ.filter (fun j : Fin 3 => i < j),
        ∑ x : Perm (Fin 3), h (swap i j * x) * h x) =
      ∑ x : Perm (Fin 3),
        (∑ y ∈ univ.filter (fun y : Perm (Fin 3) => Perm.sign y ≠ Perm.sign x), h y) * h x := by
    calc _ = ∑ i : Fin 3, ∑ x : Perm (Fin 3),
          ∑ j ∈ univ.filter (fun j : Fin 3 => i < j), h (swap i j * x) * h x :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Perm (Fin 3), ∑ i : Fin 3,
            ∑ j ∈ univ.filter (fun j : Fin 3 => i < j), h (swap i j * x) * h x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => by
            rw [← fin3_swap_sum_eq_opp_sign h x, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  rw [hlhs]
  set Se : ℝ := ∑ x ∈ univ.filter (fun x : Perm (Fin 3) => Perm.sign x = 1), h x
  set So : ℝ := ∑ x ∈ univ.filter (fun x : Perm (Fin 3) => Perm.sign x ≠ 1), h x
  have hSeSo : Se + So = 0 := by
    rw [show Se + So = ∑ x : Perm (Fin 3), h x from
      Finset.sum_filter_add_sum_filter_not _ _ _, hh]
  have hterm (x : Perm (Fin 3)) :
      (∑ y ∈ univ.filter (fun y : Perm (Fin 3) => Perm.sign y ≠ Perm.sign x), h y) =
        if Perm.sign x = 1 then So else Se := by
    by_cases hx : Perm.sign x = 1
    · simp only [hx, ↓reduceIte]; rfl
    · simp only [hx, ↓reduceIte]
      have hxm : Perm.sign x = -1 := by
        rcases Int.units_eq_one_or (Perm.sign x) with h1 | h1
        · exact absurd h1 hx
        · exact h1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp only [mem_filter, mem_univ, true_and, hxm]
      rcases Int.units_eq_one_or (Perm.sign y) with h1 | h1 <;> simp [h1]
  simp_rw [hterm]
  have hsum2 : (∑ x : Perm (Fin 3), (if Perm.sign x = 1 then So else Se) * h x) =
      So * Se + Se * So := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x : Perm (Fin 3) => Perm.sign x = 1)]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => by
        simp only [(mem_filter.mp hx).2, ↓reduceIte]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => by
        simp only [(mem_filter.mp hx).2, ↓reduceIte]
  rw [hsum2]
  have hSo : So = -Se := by linarith
  rw [hSo]; nlinarith [sq_nonneg Se]

private theorem sum_swap_inner_fiber {r : ℕ}
    (ih : ∀ g : Perm (Fin (r + 1)) → ℝ, (∑ p : Perm (Fin (r + 1)), g p = 0) →
      (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        ∑ p : Perm (Fin (r + 1)), g (swap i j * p) * g p) ≤
      (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 3) / 2) * ∑ p : Perm (Fin (r + 1)), (g p) ^ 2)
    (h : Perm (Fin (r + 2)) → ℝ) (k a : Fin (r + 2)) :
    (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
      ∑ p : Perm (Fin (r + 1)),
        h (swap (k.succAbove i) (k.succAbove j) * fiberMap k a p) * h (fiberMap k a p)) ≤
    (((r + 1 : ℝ) * ((r + 1 : ℝ) - 3) / 2) * ∑ p, (h (fiberMap k a p)) ^ 2) +
      (r + 1 : ℝ) * (Nat.factorial (r + 1) : ℝ) * (fiberAvg h k a) ^ 2 := by
  have hfac1 : (0 : ℝ) < Nat.factorial (r + 1) := by positivity
  let g : Perm (Fin (r + 1)) → ℝ := fun p => h (fiberMap k a p) - fiberAvg h k a
  have hsum_h : ∑ p : Perm (Fin (r + 1)), h (fiberMap k a p) =
      (Nat.factorial (r + 1) : ℝ) * fiberAvg h k a := by
    rw [← sum_filter_eq_fiberMap k a h]; dsimp only [fiberAvg]; rw [mul_div_cancel₀ _ hfac1.ne']
  have hg0 : ∑ p : Perm (Fin (r + 1)), g p = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, hsum_h, sub_self]
  have hih := ih g hg0
  have hg_sq : ∑ p : Perm (Fin (r + 1)), (g p) ^ 2 =
      (∑ p, (h (fiberMap k a p)) ^ 2) - (Nat.factorial (r + 1) : ℝ) * (fiberAvg h k a) ^ 2 := by
    calc ∑ p : Perm (Fin (r + 1)), (h (fiberMap k a p) - fiberAvg h k a) ^ 2
        = (∑ p, (h (fiberMap k a p)) ^ 2) - 2 * fiberAvg h k a * (∑ p, h (fiberMap k a p)) +
            (∑ _p : Perm (Fin (r + 1)), (fiberAvg h k a) ^ 2) := by
            simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
            rw [hsum_h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]; ring
  have hpair_eq (i j : Fin (r + 1)) :
      (∑ p : Perm (Fin (r + 1)),
        h (swap (k.succAbove i) (k.succAbove j) * fiberMap k a p) * h (fiberMap k a p)) =
      (∑ p : Perm (Fin (r + 1)), g (swap i j * p) * g p) +
        (Nat.factorial (r + 1) : ℝ) * (fiberAvg h k a) ^ 2 := by
    simp_rw [swap_mul_fiberMap]
    have hsum_h' : ∑ p : Perm (Fin (r + 1)), h (fiberMap k a (swap i j * p)) =
        (Nat.factorial (r + 1) : ℝ) * fiberAvg h k a :=
      (Fintype.sum_equiv (Equiv.mulLeft (swap i j)) _ _ fun _ => rfl).trans hsum_h
    have hexp : ∑ p : Perm (Fin (r + 1)), g (swap i j * p) * g p =
        (∑ p, h (fiberMap k a (swap i j * p)) * h (fiberMap k a p)) -
          fiberAvg h k a * (∑ p, h (fiberMap k a (swap i j * p))) -
          fiberAvg h k a * (∑ p, h (fiberMap k a p)) +
          (∑ _p : Perm (Fin (r + 1)), (fiberAvg h k a) ^ 2) := by
      simp only [g, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hsum_h, hsum_h', sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]; ring
  simp_rw [hpair_eq, Finset.sum_add_distrib]
  have hcnt : (∑ i : Fin (r + 1), ∑ _j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        (Nat.factorial (r + 1) : ℝ) * (fiberAvg h k a) ^ 2) =
      ((r + 1 : ℝ) * (r : ℝ) / 2) * ((Nat.factorial (r + 1) : ℝ) * (fiberAvg h k a) ^ 2) := by
    simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum, card_lt_pairs]
  rw [hcnt]; rw [hg_sq] at hih
  have hnorm : ((↑(r + 1) : ℝ) * ((↑(r + 1) : ℝ) - 3) / 2) =
      ((r + 1 : ℝ) * ((r + 1 : ℝ) - 3) / 2) := by push_cast; ring
  rw [hnorm] at hih; nlinarith

private theorem sum_swap_inner_avoid_k {r : ℕ}
    (ih : ∀ g : Perm (Fin (r + 1)) → ℝ, (∑ p : Perm (Fin (r + 1)), g p = 0) →
      (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        ∑ p : Perm (Fin (r + 1)), g (swap i j * p) * g p) ≤
      (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 3) / 2) * ∑ p : Perm (Fin (r + 1)), (g p) ^ 2)
    (h : Perm (Fin (r + 2)) → ℝ) (k : Fin (r + 2)) :
    (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
      ∑ x : Perm (Fin (r + 2)), h (swap (k.succAbove i) (k.succAbove j) * x) * h x) ≤
    (((r + 1 : ℝ) * ((r + 1 : ℝ) - 3) / 2) * ∑ x, (h x) ^ 2) +
      (r + 1 : ℝ) * ∑ x, (fiberProj h k x) ^ 2 := by
  have hsum_a := Finset.sum_le_sum fun a (_ : a ∈ univ) => sum_swap_inner_fiber ih h k a
  have hlhs_k : (∑ a : Fin (r + 2), ∑ i : Fin (r + 1),
        ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
          ∑ p : Perm (Fin (r + 1)),
            h (swap (k.succAbove i) (k.succAbove j) * fiberMap k a p) * h (fiberMap k a p)) =
      ∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        ∑ x : Perm (Fin (r + 2)), h (swap (k.succAbove i) (k.succAbove j) * x) * h x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Perm (Fin (r + 2)) => x⁻¹ k)
      (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_filter_eq_fiberMap k a (fun x => h (swap (k.succAbove i) (k.succAbove j) * x) * h x)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_filter, mem_univ, true_and, Perm.inv_eq_iff_eq]; exact eq_comm
  have hsq_a : (∑ a : Fin (r + 2), ∑ p : Perm (Fin (r + 1)), (h (fiberMap k a p)) ^ 2) =
      ∑ x : Perm (Fin (r + 2)), (h x) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Perm (Fin (r + 2)) => x⁻¹ k)
      (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_filter_eq_fiberMap k a (fun x => (h x) ^ 2)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_filter, mem_univ, true_and, Perm.inv_eq_iff_eq]; exact eq_comm
  simp only [sum_add_distrib, ← mul_sum, mul_assoc] at hsum_a
  rw [hlhs_k, hsq_a, ← sum_fiberProj_sq h k] at hsum_a
  exact hsum_a

private theorem sum_avoid_k_inner {r : ℕ} (F : Fin (r + 2) → Fin (r + 2) → ℝ) (k : Fin (r + 2)) :
    (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
      F (k.succAbove i) (k.succAbove j)) =
    ∑ u : Fin (r + 2), ∑ v ∈ univ.filter (fun v : Fin (r + 2) => u < v),
      if k ≠ u ∧ k ≠ v then F u v else 0 := by
  have hmap (u : Fin (r + 2)) : (∑ v ∈ univ.filter (fun v : Fin (r + 2) => u < v),
        if k ≠ u ∧ k ≠ v then F u v else 0) =
      if k = u then 0
      else ∑ v ∈ (univ.filter fun v : Fin (r + 2) => u < v).filter (fun v => k ≠ v), F u v := by
    by_cases hu : k = u
    · simp [hu]
    · simp only [hu, ↓reduceIte, ne_eq, not_false_eq_true, true_and, ← Finset.sum_filter]
  simp_rw [hmap]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun u : Fin (r + 2) => k = u)]
  have hzero : ∑ u ∈ univ.filter (fun u : Fin (r + 2) => k = u),
      (if k = u then (0 : ℝ)
        else ∑ v ∈ (univ.filter fun v : Fin (r + 2) => u < v).filter (fun v => k ≠ v), F u v) =
      0 := Finset.sum_eq_zero fun u hu => by simp only [(mem_filter.mp hu).2, ↓reduceIte]
  rw [hzero, zero_add]; symm
  refine Finset.sum_nbij (fun i => k.succAbove i) ?_ ?_ ?_ ?_
  · intro i _; simp only [mem_filter, mem_univ, true_and, (Fin.succAbove_ne k i).symm,
      not_false_eq_true]
  · intro i _ j _ h; exact Fin.succAbove_right_injective h
  · intro u hu
    obtain ⟨o, ho⟩ := (optEquiv k).surjective u
    cases o with
    | none => exact absurd ho (mem_filter.mp hu).2
    | some i => exact ⟨i, mem_coe.mpr (mem_univ i), ho⟩
  · intro i _
    simp only [(Fin.succAbove_ne k i).symm, ↓reduceIte]
    refine Finset.sum_nbij (fun j => k.succAbove j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨k.succAbove_lt_succAbove_iff.mpr (mem_filter.mp hj).2, (Fin.succAbove_ne k j).symm⟩
    · intro j1 _ j2 _ h; exact Fin.succAbove_right_injective h
    · intro v hv
      have hv' : k.succAbove i < v ∧ k ≠ v :=
        ⟨(mem_filter.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩
      obtain ⟨o, ho⟩ := (optEquiv k).surjective v
      cases o with
      | none => exact absurd ho hv'.2
      | some j =>
        rw [optEquiv_some] at ho
        refine ⟨j, ?_, ho⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        exact k.succAbove_lt_succAbove_iff.mp (ho.symm ▸ hv'.1)

private theorem sum_avoid_k_double_count {r : ℕ} (F : Fin (r + 2) → Fin (r + 2) → ℝ) :
    (∑ k : Fin (r + 2), ∑ i : Fin (r + 1),
      ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j), F (k.succAbove i) (k.succAbove j)) =
    (r : ℝ) * ∑ u : Fin (r + 2), ∑ v ∈ univ.filter (fun v : Fin (r + 2) => u < v), F u v := by
  simp_rw [sum_avoid_k_inner F]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have huv : u ≠ v := (mem_filter.mp hv).2.ne
  have hcnt : (univ.filter fun k : Fin (r + 2) => k ≠ u ∧ k ≠ v).card = r := by
    have hsub : univ.filter (fun k : Fin (r + 2) => k ≠ u ∧ k ≠ v) =
        (univ.erase u).erase v := by ext k; simp [and_comm]
    rw [hsub, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
      card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; omega
  rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul]

/-- Elementary `S_n` random-transposition quadratic-form bound for every `n ≥ 3`:
`∑_{i < j} ∑_x h((i j) * x) * h x ≤ (n (n - 3) / 2) ∑_x h(x)²` whenever `∑ x, h x = 0`. -/
theorem sum_swap_inner_le : ∀ (n : ℕ), 3 ≤ n →
    ∀ (h : Perm (Fin n) → ℝ), (∑ x : Perm (Fin n), h x = 0) →
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        ∑ x : Perm (Fin n), h (swap i j * x) * h x) ≤
      ((n : ℝ) * ((n : ℝ) - 3) / 2) * ∑ x : Perm (Fin n), (h x) ^ 2 := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m = 2
    · subst hm3
      intro h hh
      have h0 := sum_swap_inner_fin3 h hh
      have hrhs : (((2 + 1 : ℕ) : ℝ) * (((2 + 1 : ℕ) : ℝ) - 3) / 2) *
          ∑ x : Perm (Fin 3), (h x) ^ 2 = 0 := by push_cast; ring
      linarith
    · have hm3' : 3 ≤ m := by omega
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      intro h hh
      have htot := Finset.sum_le_sum fun k (_ : k ∈ univ) =>
        sum_swap_inner_avoid_k (ih hm3') h k
      have hdouble := sum_avoid_k_double_count
        (fun u v : Fin (r + 2) => ∑ x : Perm (Fin (r + 2)), h (swap u v * x) * h x)
      rw [hdouble, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum] at htot
      push_cast at htot
      have hproj := sum_fiberProj_sq_le h hh
      have hr_pos : 0 < r := by omega
      have hpos_r : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
      have hpos_r1 : (0 : ℝ) < r + 1 := by positivity
      have hmul_p : (r + 1 : ℝ) * ∑ k, ∑ x, (fiberProj h k x) ^ 2 ≤
          (r + 2 : ℝ) * ∑ x, (h x) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hproj hpos_r1.le
        have hcan : (r + 1 : ℝ) * (((r + 2 : ℝ) / (r + 1 : ℝ)) * ∑ x, (h x) ^ 2) =
            (r + 2 : ℝ) * ∑ x, (h x) ^ 2 := by field_simp [hpos_r1.ne']
        linarith
      have hstep : (r : ℝ) * (∑ u : Fin (r + 2), ∑ v ∈ univ.filter (fun v : Fin (r + 2) => u < v),
            ∑ x : Perm (Fin (r + 2)), h (swap u v * x) * h x) ≤
          (r : ℝ) * (((r + 2 : ℝ) * ((r + 2 : ℝ) - 3) / 2) * ∑ x, (h x) ^ 2) := by
        have halg : (r + 2 : ℝ) * (((r + 1 : ℝ) * ((r + 1 : ℝ) - 3) / 2) * ∑ x, (h x) ^ 2) +
            (r + 2 : ℝ) * ∑ x, (h x) ^ 2 =
            (r : ℝ) * (((r + 2 : ℝ) * ((r + 2 : ℝ) - 3) / 2) * ∑ x, (h x) ^ 2) := by ring
        linarith
      have hdiv := le_of_mul_le_mul_left hstep hpos_r
      have hcast : (↑(r + 1 + 1) : ℝ) = (r + 2 : ℝ) := by push_cast; ring
      simpa only [hcast] using hdiv

/-! ### Section 3: Dirichlet-form identities and spectral gap on `L²(S_n)` -/

/-- Nonnegativity of the transposition Dirichlet form. -/
theorem swapDirichlet_nonneg {n : ℕ} (τ : Perm (Fin n)) (h : Perm (Fin n) → ℝ) :
    0 ≤ swapDirichlet τ h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Dirichlet-form expansion `swapDirichlet τ h = l2Inner h h - (∑ x, h (τ * x) * h x) / n!`. -/
theorem swapDirichlet_eq_l2Inner_sub {n : ℕ} (τ : Perm (Fin n)) (h : Perm (Fin n) → ℝ) :
    swapDirichlet τ h =
      l2Inner h h - (∑ x : Perm (Fin n), h (τ * x) * h x) / (Fintype.card (Perm (Fin n)) : ℝ) := by
  have hsq : ∑ x : Perm (Fin n), (h (τ * x)) ^ 2 = ∑ x : Perm (Fin n), (h x) ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
  have hexp : ∑ x : Perm (Fin n), (h (τ * x) - h x) ^ 2 =
      2 * (∑ x : Perm (Fin n), (h x) ^ 2) - 2 * ∑ x : Perm (Fin n), h (τ * x) * h x := by
    have h1 : ∑ x : Perm (Fin n), (h (τ * x) - h x) ^ 2 =
        (∑ x : Perm (Fin n), (h (τ * x)) ^ 2) + (∑ x : Perm (Fin n), (h x) ^ 2) -
          2 * ∑ x : Perm (Fin n), h (τ * x) * h x := by
      simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hsq]; ring
  have hl2 : l2Inner h h =
      (∑ x : Perm (Fin n), (h x) ^ 2) / (Fintype.card (Perm (Fin n)) : ℝ) := by
    simp only [l2Inner, convInner, star_trivial, div_eq_inv_mul]
    exact congrArg (fun s : ℝ => (Fintype.card (Perm (Fin n)) : ℝ)⁻¹ * s)
      (Fintype.sum_congr _ _ fun _ => (sq _).symm)
  have hcard : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold swapDirichlet
  rw [hexp, hl2]
  field_simp [hcard]

/-- Summed random-transposition Dirichlet gap on `S_n` (`n ≥ 3`):
`n * l2Inner h h ≤ ∑_{i < j} swapDirichlet (swap i j) h` for every `h ∈ 1⊥`. -/
theorem sum_swapDirichlet_ge {n : ℕ} (hn : 3 ≤ n) {h : Perm (Fin n) → ℝ}
    (hh : ∑ x : Perm (Fin n), h x = 0) :
    (n : ℝ) * l2Inner h h ≤
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        swapDirichlet (swap i j) h := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (Perm (Fin (r + 1))) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hinner := sum_swap_inner_le (r + 1) hn h hh
  have hdiv : (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        (∑ x : Perm (Fin (r + 1)), h (swap i j * x) * h x) /
          (Fintype.card (Perm (Fin (r + 1))) : ℝ)) ≤
      (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 3) / 2) * l2Inner h h := by
    simp only [← Finset.sum_div]
    have hl2 : l2Inner h h =
        (∑ x : Perm (Fin (r + 1)), (h x) ^ 2) / (Fintype.card (Perm (Fin (r + 1))) : ℝ) := by
      simp only [l2Inner, convInner, star_trivial, div_eq_inv_mul]
      exact congrArg (fun s : ℝ => (Fintype.card (Perm (Fin (r + 1))) : ℝ)⁻¹ * s)
        (Fintype.sum_congr _ _ fun _ => (sq _).symm)
    rw [hl2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hinner hcard_pos.le
  have hsum_dir : (∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        swapDirichlet (swap i j) h) =
      ((r + 1 : ℝ) * (r : ℝ) / 2) * l2Inner h h -
      ∑ i : Fin (r + 1), ∑ j ∈ univ.filter (fun j : Fin (r + 1) => i < j),
        (∑ x : Perm (Fin (r + 1)), h (swap i j * x) * h x) /
          (Fintype.card (Perm (Fin (r + 1))) : ℝ) := by
    simp_rw [swapDirichlet_eq_l2Inner_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum, card_lt_pairs]
  rw [hsum_dir]
  have hcast : (((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hdiv ⊢
  linarith

/-- Uniform random-transposition spectral gap `2 / (n - 1)` on `S_n` (`n ≥ 3`):
`(2 / (n - 1)) * l2Inner h h ≤ (1 / C(n, 2)) ∑_{i < j} swapDirichlet (swap i j) h` on `1⊥`. -/
theorem avg_swapDirichlet_ge {n : ℕ} (hn : 3 ≤ n) {h : Perm (Fin n) → ℝ}
    (hh : ∑ x : Perm (Fin n), h x = 0) :
    (2 / ((n : ℝ) - 1)) * l2Inner h h ≤
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
          swapDirichlet (swap i j) h := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmul := mul_le_mul_of_nonneg_left (sum_swapDirichlet_ge hn hh)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hn_pos.le hn1_pos.le))
  have hlhs : (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) * l2Inner h h) =
      (2 / ((n : ℝ) - 1)) * l2Inner h h := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  linarith

end Cslib.SymmetricTranspositionGap
