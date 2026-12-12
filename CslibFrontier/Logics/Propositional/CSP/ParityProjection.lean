/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Logics.Propositional.CNF.Coding
import CslibFrontier.Logics.Propositional.CSP.ToCNF
import Mathlib.Tactic.Linarith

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

* `hiddenBits_parity_product` gives a linear lower bound, allowing shared
  hidden bits and repeated witnesses across all checks.

The conclusion concerns local constraints. A zero of a sum of signed
interactions need not be certified by the vanishing of individual terms.
-/

public section

namespace Cslib.Logic.PL

open Finset Function

variable {I J H : Type*} {k b : ℕ}

private theorem card_le_of_certificates [Fintype I] [DecidableEq I]
    (P : (I → Bool) → Prop) (hk : 1 ≤ k)
    (hc : ∀ x, ¬P x → ∃ s : Finset I, s.card ≤ k ∧ ∀ z, Set.EqOn z x s → ¬P z)
    (hi : ∀ x, P x → ∀ i, ¬P (update x i (!x i))) :
    (Nat.card {x // P x} : ℝ) * 2 ^ ((Fintype.card I : ℝ) / k) ≤
      2 ^ Fintype.card I := by
  classical
  let B := {x // ¬P x}
  let e := Fintype.equivFin I
  choose s hs he using fun x : B => hc x.val x.property
  let vs (x : B) := (s x).toList.map e
  let c (x : B) := Constraint.forbidClause (vs x) ((s x).toList.map x.val)
  let φ : CNF (Fin (Fintype.card I)) := (univ : Finset B).toList.map c
  have hw : ∀ a ∈ φ, a.length ≤ k := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact (Constraint.length_forbidClause_le _ _).trans (by simpa [vs] using hs x)
  have hall (z : BitString (Fintype.card I)) : CNF.eval z φ = true ↔ P (z ∘ e) := by
    have eval (x : B) : (c x).eval z = true ↔ ¬Set.EqOn (z ∘ e) x.val (s x) := by
      unfold c
      rw [Constraint.eval_forbidClause (hw := by simp [vs])]
      simp [vs, List.map_inj_left, Set.EqOn]
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro h
      by_contra hn
      let x : B := ⟨z ∘ e, hn⟩
      exact (eval x).mp (h _ (List.mem_map.mpr ⟨x, by simp, rfl⟩)) fun _ _ => rfl
    intro hz a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact (eval x).mpr fun hx => he x _ hx hz
  have hcard : Nat.card {x // P x} ≤ (BitString.isolatedInputs φ.eval true).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply card_le_card_of_injOn (fun x => x ∘ e.symm)
    · intro x hx
      have heq : (x ∘ e.symm) ∘ e = x := by simp [comp_assoc]
      refine BitString.mem_isolatedInputs.mpr ⟨(hall _).mpr (heq.symm ▸ (mem_filter.mp hx).2), ?_⟩
      intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      apply Bool.eq_false_iff.mpr
      intro h
      have hp := (hall _).mp h
      simp only [update_comp_eq_of_injective _ e.injective, heq, comp_apply,
        e.symm_apply_apply] at hp
      exact hi x (mem_filter.mp hx).2 j hp
    exact fun _ _ _ _ h => funext fun i => by simpa using congrFun h (e i)
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity))
    (CNF.card_isolatedInputs_mul_two_rpow_le hk hw)

variable [Fintype I]

private theorem parity_extension (x : J × I → Bool) (s : Finset (J × I))
    (h : s.card < Fintype.card I) :
    ∃ z : J × I → Bool, Set.EqOn z x s ∧
      ∀ j, parityOn univ (fun i => z (j, i)) = false := by
  classical
  have hlt : (s.image Prod.snd).card < (univ : Finset I).card := by
    rw [card_univ]
    exact card_image_le.trans_lt h
  obtain ⟨i, hi, hmiss⟩ := exists_mem_notMem_of_card_lt_card hlt
  let u (j : J) (t : I) := x (j, t)
  let v (j : J) := if parityOn univ (u j) then update (u j) i (!(u j i)) else u j
  refine ⟨fun ji => v ji.1 ji.2, ?_, ?_⟩
  · rintro ⟨j, t⟩ ht
    have hne : t ≠ i := fun he => hmiss (mem_image.mpr ⟨(j, t), ht, he⟩)
    change v j t = x (j, t)
    unfold v
    split
    · rw [update_of_ne hne]
    rfl
  intro j
  change parityOn univ (v j) = false
  unfold v
  split
  · rename_i he
    rw [parityOn_update_not hi, he]
    rfl
  exact Bool.eq_false_iff.mpr ‹_›

private theorem separated [DecidableEq I] [DecidableEq J] {x : J × I → Bool}
    (h : ∀ j, parityOn univ (fun i => x (j, i)) = false) (a : J × I) :
    ¬∀ j, parityOn univ (fun i => update x a (!x a) (j, i)) = false := by
  obtain ⟨j, i⟩ := a
  intro he
  have hp := he j
  change parityOn univ (update x (j, i) (!x (j, i)) ∘ Prod.mk j) = false at hp
  rw [update_comp_eq_of_injective x (show Injective (Prod.mk j : I → J × I) by
    exact fun _ _ h => congrArg Prod.snd h)] at hp
  change parityOn univ (update (fun t => x (j, t)) i (!x (j, i))) = false at hp
  rw [parityOn_update_not (mem_univ i) (fun t => x (j, t)), h j] at hp
  contradiction

variable [Fintype J] [Fintype H]

private theorem parity_witness_count [DecidableEq H] (R : (J × I → Bool) → (H → Bool) → Prop)
    (hn : 0 < Fintype.card I)
    (h : ∀ x, (∀ j, parityOn univ (fun i => x (j, i)) = false) →
      2 ^ b ≤ Nat.card {y // R x y}) :
    2 ^ ((Fintype.card I - 1) * Fintype.card J + b) ≤
      ∑ y, Nat.card {x // R x y} := by
  classical
  let S := univ.filter fun z : I → Bool => parityOn univ z = false
  have hS : S.card = 2 ^ (Fintype.card I - 1) :=
    card_filter_parityOn_eq (by rw [← card_pos, card_univ]; exact hn) false
  let v (a : J → ↥S) (ji : J × I) := (a ji.1).val ji.2
  have hv : Injective v := by
    intro a c he
    exact funext fun j => Subtype.ext (funext fun i => congrFun he (j, i))
  have hvp (a : J → ↥S) : 2 ^ b ≤ Nat.card {y // R (v a) y} :=
    h (v a) fun j => (mem_filter.mp (a j).property).2
  calc
    _ = ∑ _a : J → ↥S, 2 ^ b := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, hS, smul_eq_mul,
        pow_add, pow_mul]
    _ ≤ ∑ a : J → ↥S, Nat.card {y // R (v a) y} := sum_le_sum fun a _ => hvp a
    _ ≤ _ := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      simp only [← card_filter]
      exact card_le_card_of_injOn v
        (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩) hv.injOn

private theorem coding_arithmetic {n r m : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h : (2 : ℝ) ^ ((n - 1) * r + b) * 2 ^ (((r : ℝ) * n) / k) ≤
      2 ^ m * 2 ^ (r * n)) :
    r * n + k * b ≤ k * (m + r) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast _ ((n - 1) * r + b), ← Real.rpow_natCast _ m,
    ← Real.rpow_natCast _ (r * n), ← Real.rpow_add h2, ← Real.rpow_add h2,
    Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at h
  rw [← le_sub_iff_add_le'] at h
  have he := (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mp h
  push_cast [Nat.cast_sub hn] at he
  have : (r : ℝ) * n + k * b ≤ k * (m + (r : ℝ)) := by linarith
  exact_mod_cast this

/-- **Counting direct product for bounded-arity constraints.** Assume every rejection
of the joint predicate has a certificate on at most `k + 1` bits. Suppose the projection
is exactly the product of `r` even parity checks of length `n > k + 1` and every solution
has at least `2 ^ b` witnesses. The hidden length `m` satisfies
`r * n + k * b ≤ k * (m + r)`. Take `b = 0` for existential projection. -/
theorem hiddenBits_parity_product (R : (J × I → Bool) → (H → Bool) → Prop)
    (hk : 1 ≤ k) (hn : k + 1 < Fintype.card I)
    (hc : ∀ x y, ¬R x y → ∃ (s : Finset (J × I)) (t : Finset H),
      s.card + t.card ≤ k + 1 ∧
      ∀ z w, Set.EqOn z x s → Set.EqOn w y t → ¬R z w)
    (hout : ∀ x y, R x y → ∀ j, parityOn univ (fun i => x (j, i)) = false)
    (hin : ∀ x : J × I → Bool, (∀ j, parityOn univ (fun i => x (j, i)) = false) →
      2 ^ b ≤ Nat.card {y // R x y}) :
    Fintype.card J * Fintype.card I + k * b ≤ k * (Fintype.card H + Fintype.card J) := by
  classical
  have cert (y : H → Bool) (x) (hx : ¬R x y) :
      ∃ s : Finset (J × I), s.card ≤ k ∧ ∀ z, Set.EqOn z x s → ¬R z y := by
    obtain ⟨s, t, hst, h⟩ := hc x y hx
    refine ⟨s, ?_, fun z hz => h z y hz fun _ _ => rfl⟩
    by_contra! hlt
    have ht : t = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨z, hz, hp⟩ := parity_extension x s (by omega)
    have hpos := lt_of_lt_of_le (by positivity : 0 < 2 ^ b) (hin z hp)
    obtain ⟨w, hw⟩ := (Nat.card_pos_iff.mp hpos).1
    exact h z w hz (by simp [ht, Set.EqOn]) hw
  have count (y : H → Bool) := card_le_of_certificates (fun x => R x y) hk
    (cert y) fun x hx a h => separated (hout x y hx) a (hout _ y h)
  have hu := sum_le_sum (s := univ) fun y _ => count y
  rw [← sum_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, Fintype.card_prod] at hu
  have hl := parity_witness_count R (by omega) hin
  have hl' := (Nat.cast_le (α := ℝ)).mpr hl
  rw [Nat.cast_sum] at hl'
  have hh := (mul_le_mul_of_nonneg_right hl' (by positivity :
    0 ≤ (2 : ℝ) ^ (((Fintype.card J * Fintype.card I : ℕ) : ℝ) / k))).trans hu
  push_cast at hh
  exact coding_arithmetic hk (by omega) hh

end Cslib.Logic.PL
