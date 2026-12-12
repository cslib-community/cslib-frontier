/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Logics.Propositional.CNF.Coding
import CslibFrontier.Logics.Propositional.CNF.Parity

/-!
# Hidden bits in local constraint representations of parity products

Suppose an assignment of visible and hidden bits is accepted exactly when
all local constraints hold. Equivalently, each rejection has a certificate
on at most the arity many bits. Projecting out the hidden bits is existential
quantification. We also track the minimum multiplicity of accepted assignments.

For a product of parity checks longer than the arity, every short visible pattern
extends to a solution. Thus a rejection certificate must use a hidden bit.
After fixing the hidden bits the remaining width has dropped by one. Each
accepted input is isolated, so the satisfiability coding lemma bounds the
number of accepted pairs.

## Main results

* `Cslib.Logic.PL.hiddenBits_parity_product`: a lower bound on hidden bits, allowing arbitrary
  per-block target parities, shared hidden bits, and repeated witnesses across all checks.

The conclusion concerns local constraints. A zero of a sum of signed
interactions need not be certified by the vanishing of individual terms.
-/

public section

namespace Cslib.Logic.PL

open Finset Function

variable {I J H : Type*} {k M : ℕ}

private theorem card_le_of_certificates [Fintype I] [DecidableEq I]
    (P : (I → Bool) → Prop) (hk : 1 ≤ k)
    (hc : ∀ x, ¬P x → ∃ s : Finset I, s.card ≤ k ∧ ∀ z, Set.EqOn z x s → ¬P z)
    (hi : ∀ x, P x → ∀ i, ¬P (update x i (!x i))) :
    (Nat.card {x // P x} : ℝ) * 2 ^ ((Fintype.card I : ℝ) / k) ≤
      2 ^ Fintype.card I := by
  classical
  let e := Fintype.equivFin I
  choose s hs he using fun x : {x // ¬P x} => hc x.val x.property
  let φ : CNF (Fin (Fintype.card I)) :=
    (univ : Finset {x // ¬P x}).toList.map fun x => (Clause.exclude (s x) x.val).relabel e
  have hw : ∀ a ∈ φ, a.length ≤ k := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    simpa only [Clause.length_relabel, Clause.length_exclude] using hs x
  have hall (z : BitString (Fintype.card I)) : φ.eval z = true ↔ P (z ∘ e) := by
    simp only [φ, CNF.eval_map_eq_true_iff, mem_toList, mem_univ, true_implies,
      Clause.eval_relabel, Clause.eval_exclude_eq_true_iff]
    refine ⟨fun h => by_contra fun hn => ?_, fun hz x => ?_⟩
    · obtain ⟨_, _, hne⟩ := h ⟨z ∘ e, hn⟩
      exact hne rfl
    · by_contra h
      push Not at h
      exact he x _ h hz
  have hcard : Nat.card {x // P x} ≤ (BitString.isolatedInputs φ.eval true).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_le_card_of_injOn (· ∘ e.symm) (fun x hx => ?_)
      e.symm.surjective.injective_comp_right.injOn
    refine BitString.mem_isolatedInputs.mpr
      ⟨(hall _).mpr (by simpa [comp_assoc] using (mem_filter.mp hx).2), fun i => ?_⟩
    refine Bool.eq_false_iff.mpr fun h => hi x (mem_filter.mp hx).2 (e.symm i) ?_
    have hp := (hall _).mp h
    rw [← e.apply_symm_apply i, update_comp_eq_of_injective _ e.injective] at hp
    simpa only [comp_assoc, Equiv.symm_comp_self, comp_id, comp_apply, e.symm_apply_apply] using hp
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans
    (CNF.card_isolatedInputs_mul_two_rpow_le hk hw)

variable [Fintype I]

private theorem parity_extension (c : J → Bool) (x : J × I → Bool) (s : Finset (J × I))
    (h : s.card < Fintype.card I) :
    ∃ z : J × I → Bool, Set.EqOn z x s ∧
      ∀ j, parityOn univ (fun i => z (j, i)) = c j := by
  classical
  obtain ⟨i₀, -, hmiss⟩ := exists_mem_notMem_of_card_lt_card
    (card_image_le.trans_lt (by simpa only [card_univ] using h) : (s.image Prod.snd).card < #univ)
  refine ⟨fun p => if p.2 = i₀ then c p.1 ^^ parityOn (univ.erase i₀) (fun t => x (p.1, t))
      else x p, ?_, fun j => ?_⟩
  · rintro ⟨j, t⟩ ht
    exact ite_eq_right fun he => (hmiss (mem_image.mpr ⟨(j, t), ht, he⟩)).elim
  · rw [parityOn_eq_xor_erase (mem_univ i₀)]
    dsimp only
    rw [parityOn_congr fun t ht => ite_eq_right fun he => (ne_of_mem_erase ht he).elim]
    simp

private theorem separated [DecidableEq I] [DecidableEq J] {c : J → Bool} {x : J × I → Bool}
    (h : ∀ j, parityOn univ (fun i => x (j, i)) = c j) (a : J × I) :
    ¬∀ j, parityOn univ (fun i => update x a (!x a) (j, i)) = c j := by
  obtain ⟨j, i⟩ := a
  intro he
  have hp := he j
  have hupd : (fun t => update x (j, i) (!x (j, i)) (j, t)) =
      update (fun t => x (j, t)) i (!x (j, i)) :=
    funext fun t => by by_cases ht : t = i <;> simp [ht]
  rw [hupd, parityOn_update_not (mem_univ i), h j] at hp
  simp at hp

variable [Fintype J] [Fintype H]

private theorem parity_witness_count [DecidableEq H] (c : J → Bool)
    (R : (J × I → Bool) → (H → Bool) → Prop) (hn : 0 < Fintype.card I)
    (h : ∀ x, (∀ j, parityOn univ (fun i => x (j, i)) = c j) → M ≤ Nat.card {y // R x y}) :
    M * 2 ^ ((Fintype.card I - 1) * Fintype.card J) ≤ ∑ y, Nat.card {x // R x y} := by
  classical
  let S (j : J) := univ.filter fun z : I → Bool => parityOn univ z = c j
  have hS (j : J) : (S j).card = 2 ^ (Fintype.card I - 1) :=
    card_filter_parityOn_eq (card_pos.mp (by simpa only [card_univ] using hn)) (c j)
  let v (a : ∀ j, ↥(S j)) (p : J × I) := (a p.1).val p.2
  have hv : Injective v := fun a b he =>
    funext fun j => Subtype.ext (funext fun i => congrFun he (j, i))
  calc
    _ = ∑ _a : ∀ j, ↥(S j), M := by
      rw [sum_const, card_univ, Fintype.card_pi, smul_eq_mul, mul_comm, pow_mul]
      simp only [Fintype.card_coe, hS, prod_const, card_univ]
    _ ≤ ∑ a : ∀ j, ↥(S j), Nat.card {y // R (v a) y} :=
      sum_le_sum fun a _ => h (v a) fun j => (mem_filter.mp (a j).property).2
    _ ≤ _ := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      simp only [← card_filter]
      exact card_le_card_of_injOn v (fun _ ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
        hv.injOn

private theorem coding_arithmetic {n r m : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h : (M : ℝ) * 2 ^ ((n - 1) * r) * 2 ^ (((r : ℝ) * n) / k) ≤
      2 ^ m * 2 ^ (r * n)) :
    M ^ k * 2 ^ (r * n) ≤ 2 ^ (k * (m + r)) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hp := pow_le_pow_left₀ (by positivity) h k
  have hrpow : ((2 : ℝ) ^ (((r : ℝ) * n) / k)) ^ k = 2 ^ (r * n) := by
    rw [← Nat.cast_mul, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hk',
      Real.rpow_natCast]
  have hexp : (m + r * n) * k = (n - 1) * r * k + k * (m + r) := by
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring
  rw [mul_pow, mul_pow, hrpow, ← pow_mul, ← pow_add, ← pow_mul, hexp, pow_add,
    mul_assoc, mul_left_comm ((M : ℝ) ^ k)] at hp
  exact_mod_cast le_of_mul_le_mul_left hp (by positivity : (0 : ℝ) < 2 ^ ((n - 1) * r * k))

/-- **Counting direct product for bounded-arity constraints.** Assume every rejection
of the joint predicate has a certificate on at most `k + 1` bits. Suppose the projection
is exactly the product of `r` parity checks of length `n > k + 1` with per-block targets `c`
and every solution has at least `M ≥ 1` witnesses. The hidden length `m` satisfies
`M ^ k * 2 ^ (r * n) ≤ 2 ^ (k * (m + r))`. Take `M = 1` for existential projection and
`M = 2 ^ b` for `r * n + k * b ≤ k * (m + r)`. -/
theorem hiddenBits_parity_product {c : J → Bool} (R : (J × I → Bool) → (H → Bool) → Prop)
    (hM : 1 ≤ M) (hn : k + 1 < Fintype.card I)
    (hc : ∀ x y, ¬R x y → ∃ (s : Finset (J × I)) (t : Finset H),
      s.card + t.card ≤ k + 1 ∧
      ∀ z w, Set.EqOn z x s → Set.EqOn w y t → ¬R z w)
    (hout : ∀ x y, R x y → ∀ j, parityOn univ (fun i => x (j, i)) = c j)
    (hin : ∀ x : J × I → Bool, (∀ j, parityOn univ (fun i => x (j, i)) = c j) →
      M ≤ Nat.card {y // R x y}) :
    M ^ k * 2 ^ (Fintype.card J * Fintype.card I) ≤
      2 ^ (k * (Fintype.card H + Fintype.card J)) := by
  classical
  have cert (y : H → Bool) (x) (hx : ¬R x y) :
      ∃ s : Finset (J × I), s.card ≤ k ∧ ∀ z, Set.EqOn z x s → ¬R z y := by
    obtain ⟨s, t, hst, h⟩ := hc x y hx
    refine ⟨s, ?_, fun z hz => h z y hz fun _ _ => rfl⟩
    by_contra! hlt
    have ht : t = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨z, hz, hp⟩ := parity_extension c x s (by omega)
    obtain ⟨w, hw⟩ := (Nat.card_pos_iff.mp (hM.trans (hin z hp))).1
    exact h z w hz (by simp [ht, Set.EqOn]) hw
  rcases eq_or_ne k 0 with rfl | hk0
  · have : IsEmpty J := ⟨fun j => by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
      obtain ⟨x, -, hx⟩ := parity_extension c (fun _ : J × I => false) ∅
        (by simpa only [card_empty] using Nat.zero_lt_of_lt hn)
      obtain ⟨y, hy⟩ := (Nat.card_pos_iff.mp (hM.trans (hin x hx))).1
      obtain ⟨s, hs, hns⟩ := cert y _ fun h => separated hx (j, i) (hout _ y h)
      exact hns x (by simp [card_eq_zero.mp (Nat.le_zero.mp hs), Set.EqOn]) hy⟩
    simp
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hu := sum_le_sum (s := univ) fun y _ =>
    card_le_of_certificates (fun x => R x y) hk (cert y) fun x hx a h =>
      separated (hout x y hx) a (hout _ y h)
  rw [← sum_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, Fintype.card_prod] at hu
  have hl : ((M * 2 ^ ((Fintype.card I - 1) * Fintype.card J) : ℕ) : ℝ) ≤
      ∑ y, (Nat.card {x // R x y} : ℝ) := by
    exact_mod_cast parity_witness_count c R (by omega) hin
  have hh := (mul_le_mul_of_nonneg_right hl (by positivity)).trans hu
  push_cast at hh
  exact coding_arithmetic hk (by omega) hh

end Cslib.Logic.PL
