/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
public import CslibFrontier.Foundations.Data.BitString.Sign

import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measure-Parametric Discriminators for `MAJ` and `EMAJ`

This module formalizes the measure-parametric discriminator lemmas used in threshold circuit lower
bounds and `MAJ` / `EMAJ` hardness amplification ([HMPST1993], [ChenRen2020], [ChenRen2022]):

* `exists_agree_of_signRep_measure`: any Boolean function sign-represented on a finite space `X` by
  a real linear combination `c₀ + ∑ a ∈ I, c a * (h a x).toNat` of `ℓ₁`-weight `L₁` correlates with
  some constant bit or literal `h a ^^ flip` by at least `1 / (2 * L₁)` under every finite
  nonnegative weight function `M : X → ℝ` of positive total mass.
* `exists_agree_of_intLtf_measure` / `exists_agree_of_intLtf_uniform`: the HMPS discriminator
  ([HMPST1993]) for integer-weight threshold gates (`MAJ_W` / `THR_W`), achieving agreement
  `1 / 2 + 1 / (8 * W + 2)`.
* `exists_agree_of_emaj_measure` / `exists_agree_of_emaj_uniform`: the quadratic discriminator for
  exact integer-weight threshold gates (`EMAJ_W`, `∑ c_j g_j = T`) via
  `1 - 2 * (∑ c_j g_j - T) ^ 2`, achieving agreement `1 / 2 + 1 / (16 * W ^ 2 + 2)` against
  constants or conjunctions `(g j && g l) ^^ flip`.

## Main definitions

* `Cslib.Circuits.Boolean.exactIntLtfEval`: exact integer-weight threshold (`∑ c_j g_j = T`).

## Main results

* `Cslib.Circuits.Boolean.exists_agree_of_signRep_measure`
* `Cslib.Circuits.Boolean.exists_agree_of_intLtf_measure`
* `Cslib.Circuits.Boolean.exists_agree_of_intLtf_uniform`
* `Cslib.Circuits.Boolean.exists_agree_of_emaj_measure`
* `Cslib.Circuits.Boolean.exists_agree_of_emaj_uniform`

## References

* [L. Chen, H. Ren, *Strong Average-Case Circuit Lower Bounds from Non-trivial Derandomization*,
  STOC 2020 / SICOMP 2022][ChenRen2020], [ChenRen2022]
* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold Circuits of Bounded
  Depth*][HMPST1993]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString

/-- Exact integer-weight threshold gate (`EMAJ` / `ETHR_W`): outputs `true` iff
`∑ j, c j * (v j).toNat = T`. -/
@[expose] def exactIntLtfEval {k : ℕ} (c : Fin k → ℤ) (T : ℤ) (v : BitString k) : Bool :=
  decide ((∑ j : Fin k, c j * ((v j).toNat : ℤ)) = T)

/-- Signed `{±1}` bit convention `+1` for `true` and `-1` for `false` (`= -signVal b`). -/
private abbrev pmVal (b : Bool) : ℝ := -BitString.signVal b

private lemma toNat_eq_one_add_pmVal_div_two (b : Bool) :
    ((b.toNat : ℕ) : ℝ) = (1 + pmVal b) / 2 := by
  cases b <;> norm_num [pmVal]

private lemma pmVal_xor (a b : Bool) : pmVal (a ^^ b) = (if b then -1 else 1) * pmVal a := by
  cases a <;> cases b <;> norm_num [pmVal]

private lemma sum_mul_pmVal_eq_two_mul_agree_sub {X : Type*} [Fintype X]
    (M : X → ℝ) (f h : X → Bool) :
    ∑ x : X, M x * pmVal (f x) * pmVal (h x) =
      2 * (∑ x with h x = f x, M x) - ∑ x : X, M x := by
  have hpt : ∀ x : X, M x * pmVal (f x) * pmVal (h x) =
      if h x = f x then M x else -M x := by
    intro x
    cases f x <;> cases h x <;> simp only [pmVal, signVal_true, signVal_false,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> ring
  rw [Finset.sum_congr rfl fun x _ => hpt x]
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset X) (fun x => h x = f x) M
  rw [Finset.sum_ite, Finset.sum_neg_distrib]
  linarith

private lemma abs_sum_pmVal_lt_div_of_agree_lt {X : Type*} [Fintype X]
    (M : X → ℝ) (f h : X → Bool) {L₁ : ℝ} (hL₁ : 0 < L₁)
    (hlt : ∀ flip : Bool,
      ∑ x with (h x ^^ flip) = f x, M x < (1 / 2 + 1 / (2 * L₁)) * (∑ x, M x)) :
    |∑ x : X, M x * pmVal (f x) * pmVal (h x)| < (∑ x : X, M x) / L₁ := by
  have habs : ∃ flip : Bool, |∑ x : X, M x * pmVal (f x) * pmVal (h x)| =
      2 * (∑ x with (h x ^^ flip) = f x, M x) - ∑ x : X, M x := by
    by_cases hnn : 0 ≤ ∑ x : X, M x * pmVal (f x) * pmVal (h x)
    · refine ⟨false, ?_⟩
      rw [abs_of_nonneg hnn]
      simpa only [Bool.xor_false] using sum_mul_pmVal_eq_two_mul_agree_sub M f h
    · refine ⟨true, ?_⟩
      rw [abs_of_neg (lt_of_not_ge hnn), ← Finset.sum_neg_distrib]
      have hneg : ∑ x : X, -(M x * pmVal (f x) * pmVal (h x)) =
          ∑ x : X, M x * pmVal (f x) * pmVal (h x ^^ true) :=
        Finset.sum_congr rfl fun x _ => by rw [pmVal_xor]; simp only [↓reduceIte]; ring
      rw [hneg]
      exact sum_mul_pmVal_eq_two_mul_agree_sub M f (fun x => h x ^^ true)
  obtain ⟨flip, hflip⟩ := habs
  rw [hflip, lt_div_iff₀ hL₁]
  have hmul := mul_lt_mul_of_pos_right (hlt flip) hL₁
  have hring : (1 / 2 + 1 / (2 * L₁)) * (∑ x : X, M x) * L₁ =
      (L₁ / 2 + 1 / 2) * (∑ x : X, M x) := by
    field_simp [hL₁.ne']
  nlinarith

/-- **Generic sign-representing linear discriminator on arbitrary finite measures**: if
`(-signVal (f x)) * (c₀ + ∑ a ∈ I, c a * (h a x).toNat) ≥ 1` pointwise on `X` and `M ≥ 0` has
positive total mass, then `L₁ = |c₀| + ∑ a ∈ I, |c a| ≥ 1` and some candidate in
`{const false, const true}` or `{h a, !h a | a ∈ I}` agrees with `f` on at least a
`1 / 2 + 1 / (2 * L₁)` fraction of `M`. -/
theorem exists_agree_of_signRep_measure {X ι : Type*} [Fintype X] (I : Finset ι)
    (M : X → ℝ) (hM : ∀ x, 0 ≤ M x) (hM_pos : 0 < ∑ x : X, M x) (f : X → Bool)
    (c₀ : ℝ) (c : ι → ℝ) (h : ι → X → Bool)
    (hrep : ∀ x : X,
      1 ≤ (-BitString.signVal (f x)) * (c₀ + ∑ a ∈ I, c a * ((h a x).toNat : ℝ))) :
    let L₁ : ℝ := |c₀| + ∑ a ∈ I, |c a|
    1 ≤ L₁ ∧
    ((∃ b : Bool, (1 / 2 + 1 / (2 * L₁)) * (∑ x, M x) ≤ ∑ x with b = f x, M x) ∨
      (∃ a ∈ I, ∃ flip : Bool,
        (1 / 2 + 1 / (2 * L₁)) * (∑ x, M x) ≤ ∑ x with (h a x ^^ flip) = f x, M x)) := by
  classical
  intro L₁
  have hne : (univ : Finset X).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hM_pos
    exact lt_irrefl _ hM_pos
  obtain ⟨x₀, _⟩ := hne
  have hL₁_ge1 : 1 ≤ L₁ := by
    have habs_pm : |pmVal (f x₀)| = 1 := by cases f x₀ <;> norm_num [pmVal]
    have h1 : 1 ≤ |c₀ + ∑ a ∈ I, c a * ((h a x₀).toNat : ℝ)| := by
      have hle := (hrep x₀).trans (le_abs_self _)
      rwa [abs_mul, habs_pm, one_mul] at hle
    have h2 : |∑ a ∈ I, c a * ((h a x₀).toNat : ℝ)| ≤ ∑ a ∈ I, |c a| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
        rw [abs_mul]; cases h a x₀ <;> simp [Bool.toNat])
    have h3 := abs_add_le c₀ (∑ a ∈ I, c a * ((h a x₀).toNat : ℝ))
    linarith
  refine ⟨hL₁_ge1, ?_⟩
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one hL₁_ge1
  set d₀ : ℝ := c₀ + (∑ a ∈ I, c a) / 2
  have hrew (x : X) :
      c₀ + ∑ a ∈ I, c a * ((h a x).toNat : ℝ) =
        d₀ * pmVal true + ∑ a ∈ I, (c a / 2) * pmVal (h a x) := by
    have hterm : ∀ a ∈ I, c a * ((h a x).toNat : ℝ) = c a / 2 + (c a / 2) * pmVal (h a x) :=
      fun a _ => by rw [toNat_eq_one_add_pmVal_div_two]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [pmVal, signVal_true, neg_neg, mul_one, d₀]
    ring
  have hhalf : ∑ a ∈ I, |c a / 2| = (∑ a ∈ I, |c a|) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoeff_le : |d₀| + ∑ a ∈ I, |c a / 2| ≤ L₁ := by
    have hd₀_le : |d₀| ≤ |c₀| + (∑ a ∈ I, |c a|) / 2 :=
      (abs_add_le _ _).trans (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _)
    linarith
  set S₀ : ℝ := ∑ x : X, M x * pmVal (f x) * pmVal true
  set S : ι → ℝ := fun a => ∑ x : X, M x * pmVal (f x) * pmVal (h a x)
  have hmain : ∑ x : X, M x ≤ |d₀| * |S₀| + ∑ a ∈ I, |c a / 2| * |S a| := by
    have hsum_ge : ∑ x : X, M x ≤ d₀ * S₀ + ∑ a ∈ I, (c a / 2) * S a := by
      calc ∑ x : X, M x
          ≤ ∑ x : X, M x * (pmVal (f x) *
              (d₀ * pmVal true + ∑ a ∈ I, (c a / 2) * pmVal (h a x))) :=
            Finset.sum_le_sum fun x _ => by
              rw [← hrew x]
              exact le_mul_of_one_le_right (hM x) (hrep x)
        _ = ∑ x : X, (d₀ * (M x * pmVal (f x) * pmVal true) +
              ∑ a ∈ I, (c a / 2) * (M x * pmVal (f x) * pmVal (h a x))) :=
            Finset.sum_congr rfl fun x _ => by
              rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
              exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ => by ring)
        _ = d₀ * S₀ + ∑ a ∈ I, (c a / 2) * S a := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
            exact congrArg (d₀ * S₀ + ·) (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm)
    calc ∑ x : X, M x ≤ d₀ * S₀ + ∑ a ∈ I, (c a / 2) * S a := hsum_ge
      _ ≤ |d₀ * S₀| + ∑ a ∈ I, |(c a / 2) * S a| :=
          add_le_add (le_abs_self _) (Finset.sum_le_sum fun _ _ => le_abs_self _)
      _ = |d₀| * |S₀| + ∑ a ∈ I, |c a / 2| * |S a| := by simp only [abs_mul]
  by_contra hfail
  push Not at hfail
  obtain ⟨hconst_lt, hmem_lt⟩ := hfail
  have hS₀_lt : |S₀| < (∑ x : X, M x) / L₁ :=
    abs_sum_pmVal_lt_div_of_agree_lt M f (fun _ => true) hL₁_pos fun flip =>
      hconst_lt (true ^^ flip)
  have hSa_lt : ∀ a ∈ I, |S a| < (∑ x : X, M x) / L₁ := fun a ha =>
    abs_sum_pmVal_lt_div_of_agree_lt M f (h a) hL₁_pos (hmem_lt a ha)
  have hle2 : ∑ a ∈ I, |c a / 2| * |S a| ≤ (∑ a ∈ I, |c a / 2|) * ((∑ x : X, M x) / L₁) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hSa_lt a ha).le (abs_nonneg _)
  have htop : (|d₀| + ∑ a ∈ I, |c a / 2|) * ((∑ x : X, M x) / L₁) ≤ ∑ x : X, M x :=
    (mul_le_mul_of_nonneg_right hcoeff_le (div_nonneg hM_pos.le hL₁_pos.le)).trans_eq
      (mul_div_cancel₀ _ hL₁_pos.ne')
  by_cases hd0 : 0 < |d₀|
  · have hlt1 := mul_lt_mul_of_pos_left hS₀_lt hd0
    linarith
  · have hd0' : |d₀| = 0 := le_antisymm (not_lt.mp hd0) (abs_nonneg _)
    have hex_pos : ∃ a ∈ I, 0 < |c a / 2| := by
      by_contra hno
      push Not at hno
      have hzero : |d₀| * |S₀| + ∑ a ∈ I, |c a / 2| * |S a| = 0 := by
        rw [hd0', zero_mul, zero_add]
        exact Finset.sum_eq_zero fun a ha => by
          rw [le_antisymm (hno a ha) (abs_nonneg _), zero_mul]
      linarith
    obtain ⟨a₀, ha₀I, ha₀_pos⟩ := hex_pos
    have hlt2 : ∑ a ∈ I, |c a / 2| * |S a| < (∑ a ∈ I, |c a / 2|) * ((∑ x : X, M x) / L₁) := by
      rw [Finset.sum_mul]
      exact Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (hSa_lt a ha).le
        (abs_nonneg _)) ⟨a₀, ha₀I, mul_lt_mul_of_pos_left (hSa_lt a₀ ha₀I) ha₀_pos⟩
    linarith [mul_le_mul_of_nonneg_left hS₀_lt.le (abs_nonneg d₀)]

/-- Every `{0, 1}`-weighted integer linear combination lies in `[-W, W]` where `W = ∑ |c j|`. -/
private lemma sum_int_mul_toNat_bounds {k : ℕ} (c : Fin k → ℤ) (v : Fin k → Bool) :
    -((∑ j : Fin k, (c j).natAbs : ℕ) : ℤ) ≤ ∑ j : Fin k, c j * ((v j).toNat : ℤ) ∧
    ∑ j : Fin k, c j * ((v j).toNat : ℤ) ≤ ((∑ j : Fin k, (c j).natAbs : ℕ) : ℤ) := by
  have h1 (j : Fin k) : -((c j).natAbs : ℤ) ≤ c j * ((v j).toNat : ℤ) ∧
      c j * ((v j).toNat : ℤ) ≤ ((c j).natAbs : ℤ) := by
    cases v j
    · simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, Left.neg_nonpos_iff, Nat.cast_nonneg,
        and_self]
    · simp only [Bool.toNat_true, Nat.cast_one, mul_one]
      exact ⟨by omega, by omega⟩
  rw [Nat.cast_sum]
  exact ⟨by rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j _ => (h1 j).1,
    Finset.sum_le_sum fun j _ => (h1 j).2⟩

/-- A constant function `f ≡ b` achieves agreement `1 ≥ 1 / 2 + 1 / (D + 2)` for `D ≥ 0`. -/
private lemma agree_const_of_forall_eq {X : Type*} [Fintype X] [DecidableEq Bool]
    (M : X → ℝ) (hM_pos : 0 < ∑ x : X, M x) {f : X → Bool} {b : Bool}
    (hf : ∀ x : X, f x = b) {D : ℝ} (hD : 0 ≤ D) :
    (1 / 2 + 1 / (D + 2)) * (∑ x, M x) ≤ ∑ x with b = f x, M x := by
  have hfilt : ∑ x with b = f x, M x = ∑ x : X, M x :=
    Finset.sum_congr (by ext x; simp [hf x]) fun _ _ => rfl
  rw [hfilt]
  have hinv : 1 / (D + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact mul_le_of_le_one_left hM_pos.le (by linarith)

/-- **HMPS discriminator for integer-weight threshold gates (`MAJ_W` / `THR_W`) on arbitrary
measures** (after [HMPST1993]): if `f x = intLtfEval c T (fun j => g j x)` with
`W = ∑ j, (c j).natAbs`, then on every nonnegative measure `M` of positive mass, some constant bit
or `g j ^^ flip` agrees with `f` on at least a `1 / 2 + 1 / (8 * W + 2)` fraction of `M`. -/
theorem exists_agree_of_intLtf_measure {X : Type*} [Fintype X] {k : ℕ}
    (M : X → ℝ) (hM : ∀ x, 0 ≤ M x) (hM_pos : 0 < ∑ x : X, M x)
    (c : Fin k → ℤ) (T : ℤ) (g : Fin k → X → Bool) :
    let W : ℕ := ∑ j : Fin k, (c j).natAbs
    let f : X → Bool := fun x => WeightedThreshold.intLtfEval c T (fun j => g j x)
    (∃ b : Bool, (1 / 2 + 1 / (8 * (W : ℝ) + 2)) * (∑ x, M x) ≤ ∑ x with b = f x, M x) ∨
    (∃ j : Fin k, ∃ flip : Bool,
      (1 / 2 + 1 / (8 * (W : ℝ) + 2)) * (∑ x, M x) ≤ ∑ x with (g j x ^^ flip) = f x, M x) := by
  classical
  intro W f
  have hsum_abs_le (x : X) := sum_int_mul_toNat_bounds c (fun j => g j x)
  by_cases hhi : (W : ℤ) < T
  · refine Or.inl ⟨false, agree_const_of_forall_eq M hM_pos (fun x => ?_) (by positivity)⟩
    simp only [f, WeightedThreshold.intLtfEval, decide_eq_false_iff_not, not_le]
    linarith [(hsum_abs_le x).2]
  · by_cases hlo : T ≤ -(W : ℤ)
    · refine Or.inl ⟨true, agree_const_of_forall_eq M hM_pos (fun x => ?_) (by positivity)⟩
      simp only [f, WeightedThreshold.intLtfEval, decide_eq_true_eq]
      linarith [(hsum_abs_le x).1]
    · have hT_le : T ≤ (W : ℤ) := not_lt.mp hhi
      have hT_gt : -(W : ℤ) < T := not_le.mp hlo
      have hrep : ∀ x : X,
          1 ≤ pmVal (f x) * ((1 - 2 * (T : ℝ)) +
            ∑ j : Fin k, (2 * (c j : ℝ)) * ((g j x).toNat : ℝ)) := by
        intro x
        set S : ℤ := ∑ j : Fin k, c j * ((g j x).toNat : ℤ)
        have hcast :
            (1 - 2 * (T : ℝ)) + ∑ j : Fin k, (2 * (c j : ℝ)) * ((g j x).toNat : ℝ) =
              ((2 * S - 2 * T + 1 : ℤ) : ℝ) := by
          have hS : (S : ℝ) = ∑ j : Fin k, (c j : ℝ) * ((g j x).toNat : ℝ) := by
            dsimp only [S]
            push_cast
            rfl
          rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
            hS, Finset.mul_sum]
          have h2 : ∑ j : Fin k, (2 : ℝ) * ((c j : ℝ) * ((g j x).toNat : ℝ)) =
              ∑ j : Fin k, 2 * (c j : ℝ) * ((g j x).toNat : ℝ) :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [h2]
          ring
        rw [hcast]
        dsimp only [f, WeightedThreshold.intLtfEval]
        change 1 ≤ pmVal (decide (T ≤ S)) * ((2 * S - 2 * T + 1 : ℤ) : ℝ)
        by_cases hge : T ≤ S
        · simp only [hge, decide_true, pmVal, signVal_true, neg_neg, one_mul]
          exact_mod_cast (show (1 : ℤ) ≤ 2 * S - 2 * T + 1 by omega)
        · simp only [hge, decide_false, pmVal, signVal_false, neg_one_mul]
          have hR : ((1 : ℤ) : ℝ) ≤ ((-(2 * S - 2 * T + 1) : ℤ) : ℝ) := by
            exact_mod_cast (show (1 : ℤ) ≤ -(2 * S - 2 * T + 1) by omega)
          simpa only [Int.cast_one, Int.cast_neg] using hR
      obtain ⟨hL1_ge, hres⟩ := exists_agree_of_signRep_measure (univ : Finset (Fin k)) M hM hM_pos f
        (1 - 2 * (T : ℝ)) (fun j => 2 * (c j : ℝ)) g hrep
      have hL1_le : |1 - 2 * (T : ℝ)| + ∑ j : Fin k, |2 * (c j : ℝ)| ≤ 4 * (W : ℝ) + 1 := by
        have hT_abs : |1 - 2 * (T : ℝ)| ≤ 2 * (W : ℝ) + 1 := by
          rw [abs_le]
          have hT1 : (T : ℝ) ≤ (W : ℝ) := by exact_mod_cast hT_le
          have hT2 : -(W : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_gt.le
          constructor <;> linarith
        have hsum_c : ∑ j : Fin k, |2 * (c j : ℝ)| = 2 * (W : ℝ) := by
          have hW_cast : (W : ℝ) = ∑ j : Fin k, ((c j).natAbs : ℝ) := by
            dsimp only [W]
            push_cast
            rfl
          rw [hW_cast, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Int.cast_abs, Int.abs_eq_natAbs,
              Int.cast_natCast]
        linarith
      have hinv : 1 / (8 * (W : ℝ) + 2) ≤
          1 / (2 * (|1 - 2 * (T : ℝ)| + ∑ j : Fin k, |2 * (c j : ℝ)|)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have hstep : (1 / 2 + 1 / (8 * (W : ℝ) + 2)) * (∑ x, M x) ≤
          (1 / 2 + 1 / (2 * (|1 - 2 * (T : ℝ)| + ∑ j : Fin k, |2 * (c j : ℝ)|))) * (∑ x, M x) :=
        mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
      rcases hres with ⟨b, hb⟩ | ⟨j, _, flip, hj⟩
      · exact Or.inl ⟨b, hstep.trans hb⟩
      · exact Or.inr ⟨j, flip, hstep.trans hj⟩

/-- **Quadratic `EMAJ` discriminator on arbitrary finite measures**: if
`f x = decide (∑ j, c j * (g j x).toNat = T)` with `ℓ₁`-weight `W = ∑ j, |c j|`, the exact
quadratic sign-representer `1 - 2 * (∑ j, c j * g_j - T) ^ 2` yields a constant bit or
`(g j && g l) ^^ flip` (note `j = l` gives `±g j`) agreeing with `f` on at least a
`1 / 2 + 1 / (16 * W ^ 2 + 2)` fraction of `M`. -/
theorem exists_agree_of_emaj_measure {X : Type*} [Fintype X] {k : ℕ}
    (M : X → ℝ) (hM : ∀ x, 0 ≤ M x) (hM_pos : 0 < ∑ x : X, M x)
    (c : Fin k → ℤ) (T : ℤ) (g : Fin k → X → Bool) :
    let W : ℕ := ∑ j : Fin k, (c j).natAbs
    let f : X → Bool := fun x => exactIntLtfEval c T (fun j => g j x)
    (∃ b : Bool, (1 / 2 + 1 / (16 * (W : ℝ) ^ 2 + 2)) * (∑ x, M x) ≤ ∑ x with b = f x, M x) ∨
    (∃ j l : Fin k, ∃ flip : Bool,
      (1 / 2 + 1 / (16 * (W : ℝ) ^ 2 + 2)) * (∑ x, M x) ≤
        ∑ x with ((g j x && g l x) ^^ flip) = f x, M x) := by
  classical
  intro W f
  have hsum_abs_le (x : X) := sum_int_mul_toNat_bounds c (fun j => g j x)
  by_cases hT_out : (W : ℤ) < |T|
  · refine Or.inl ⟨false, agree_const_of_forall_eq M hM_pos (fun x => ?_) (by positivity)⟩
    simp only [f, exactIntLtfEval, decide_eq_false_iff_not]
    intro heq
    have hle : |T| ≤ (W : ℤ) := abs_le.mpr (heq ▸ hsum_abs_le x)
    omega
  · have hT_le : |T| ≤ (W : ℤ) := not_lt.mp hT_out
    let idx := Fin k ⊕ (Fin k × Fin k)
    let coeff : idx → ℝ := Sum.elim (fun j => 4 * (T : ℝ) * (c j : ℝ))
      (fun p => -2 * (c p.1 : ℝ) * (c p.2 : ℝ))
    let basis : idx → X → Bool := Sum.elim (fun j x => g j x && g j x)
      (fun p x => g p.1 x && g p.2 x)
    have hrep : ∀ x : X,
        1 ≤ pmVal (f x) * ((1 - 2 * (T : ℝ) ^ 2) +
          ∑ a : idx, coeff a * ((basis a x).toNat : ℝ)) := by
      intro x
      set S : ℤ := ∑ j : Fin k, c j * ((g j x).toNat : ℤ)
      have hS : (S : ℝ) = ∑ j : Fin k, (c j : ℝ) * ((g j x).toNat : ℝ) := by
        dsimp only [S]
        push_cast
        rfl
      have hexp :
          (1 - 2 * (T : ℝ) ^ 2) + ∑ a : idx, coeff a * ((basis a x).toNat : ℝ) =
            ((1 - 2 * (S - T) ^ 2 : ℤ) : ℝ) := by
        have hlin : ∑ j : Fin k, coeff (Sum.inl j) * ((basis (Sum.inl j) x).toNat : ℝ) =
            4 * (T : ℝ) * (S : ℝ) := by
          rw [hS, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [coeff, basis, Sum.elim_inl, Bool.and_self]
            ring
        have hquad : ∑ p : Fin k × Fin k, coeff (Sum.inr p) * ((basis (Sum.inr p) x).toNat : ℝ) =
            -2 * (S : ℝ) ^ 2 := by
          rw [hS, sq, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by
            have hand : (((g j x && g l x).toNat : ℕ) : ℝ) =
                ((g j x).toNat : ℝ) * ((g l x).toNat : ℝ) := by
              cases g j x <;> cases g l x <;> norm_num
            simp only [coeff, basis, Sum.elim_inr, hand]
            ring
        rw [Fintype.sum_sum_type, hlin, hquad]
        push_cast
        ring
      rw [hexp]
      dsimp only [f, exactIntLtfEval]
      change 1 ≤ pmVal (decide (S = T)) * ((1 - 2 * (S - T) ^ 2 : ℤ) : ℝ)
      by_cases hEq : S = T
      · simp only [hEq, decide_true, pmVal, signVal_true, neg_neg, one_mul, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, Int.cast_one,
          le_refl]
      · simp only [hEq, decide_false, pmVal, signVal_false, neg_one_mul]
        have hsq : (1 : ℤ) ≤ (S - T) ^ 2 := by
          have := sq_pos_of_ne_zero (sub_ne_zero.mpr hEq)
          omega
        have hR : ((1 : ℤ) : ℝ) ≤ ((-(1 - 2 * (S - T) ^ 2) : ℤ) : ℝ) := by
          exact_mod_cast (show (1 : ℤ) ≤ -(1 - 2 * (S - T) ^ 2) by omega)
        simpa only [Int.cast_one, Int.cast_neg] using hR
    obtain ⟨hL1_ge, hres⟩ := exists_agree_of_signRep_measure (univ : Finset idx) M hM hM_pos f
      (1 - 2 * (T : ℝ) ^ 2) coeff basis hrep
    have hW_cast : (W : ℝ) = ∑ j : Fin k, |(c j : ℝ)| := by
      dsimp only [W]
      push_cast
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hT_absR : |(T : ℝ)| ≤ (W : ℝ) := by exact_mod_cast hT_le
    have hL1_le : |1 - 2 * (T : ℝ) ^ 2| + ∑ a : idx, |coeff a| ≤ 8 * (W : ℝ) ^ 2 + 1 := by
      have hT_sq : (T : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 :=
        sq_abs (T : ℝ) ▸ sq_le_sq' (by linarith [abs_nonneg (T : ℝ)]) hT_absR
      have h0 : |1 - 2 * (T : ℝ) ^ 2| ≤ 1 + 2 * (W : ℝ) ^ 2 := by
        have htri := abs_add_le (1 : ℝ) (-(2 * (T : ℝ) ^ 2))
        rw [← sub_eq_add_neg, abs_one, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ) ^ 2)] at htri
        linarith
      have h1 : ∑ j : Fin k, |coeff (Sum.inl j)| ≤ 4 * (W : ℝ) ^ 2 := by
        have heq : ∑ j : Fin k, |coeff (Sum.inl j)| = 4 * |(T : ℝ)| * (W : ℝ) := by
          rw [hW_cast, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [coeff, Sum.elim_inl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        nlinarith [Nat.cast_nonneg (α := ℝ) W]
      have h2 : ∑ p : Fin k × Fin k, |coeff (Sum.inr p)| = 2 * (W : ℝ) ^ 2 := by
        rw [Fintype.sum_prod_type, hW_cast, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          simp only [coeff, Sum.elim_inr, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
      rw [Fintype.sum_sum_type]
      linarith
    have hstep : (1 / 2 + 1 / (16 * (W : ℝ) ^ 2 + 2)) * (∑ x, M x) ≤
        (1 / 2 + 1 / (2 * (|1 - 2 * (T : ℝ) ^ 2| + ∑ a : idx, |coeff a|))) * (∑ x, M x) := by
      have hinv := one_div_le_one_div_of_le
        (a := 2 * (|1 - 2 * (T : ℝ) ^ 2| + ∑ a : idx, |coeff a|))
        (b := 16 * (W : ℝ) ^ 2 + 2) (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
    rcases hres with ⟨b, hb⟩ | ⟨a, _, flip, ha⟩
    · exact Or.inl ⟨b, hstep.trans hb⟩
    · rcases a with j | ⟨j, l⟩
      · exact Or.inr ⟨j, j, flip, hstep.trans ha⟩
      · exact Or.inr ⟨j, l, flip, hstep.trans ha⟩

private lemma sum_const_one_bitString (n : ℕ) : (∑ _ : BitString n, (1 : ℝ)) = (2 : ℝ) ^ n := by
  simp only [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Uniform-distribution specialization of `exists_agree_of_intLtf_measure` on `BitString n`. -/
theorem exists_agree_of_intLtf_uniform {n k : ℕ}
    (c : Fin k → ℤ) (T : ℤ) (g : Fin k → BooleanFunction n) :
    let W : ℕ := ∑ j : Fin k, (c j).natAbs
    let f : BooleanFunction n := fun x => WeightedThreshold.intLtfEval c T (fun j => g j x)
    (∃ b : Bool, (1 / 2 + 1 / (8 * (W : ℝ) + 2)) * (2 : ℝ) ^ n ≤
        (#{x : BitString n | b = f x} : ℝ)) ∨
    (∃ j : Fin k, ∃ flip : Bool,
      (1 / 2 + 1 / (8 * (W : ℝ) + 2)) * (2 : ℝ) ^ n ≤
        (#{x : BitString n | (g j x ^^ flip) = f x} : ℝ)) := by
  have hsum := sum_const_one_bitString n
  have hpos : 0 < ∑ _ : BitString n, (1 : ℝ) := by rw [hsum]; positivity
  have h := exists_agree_of_intLtf_measure (fun _ : BitString n => (1 : ℝ)) (fun _ => zero_le_one)
    hpos c T g
  rw [hsum] at h
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- Uniform-distribution specialization of `exists_agree_of_emaj_measure` on `BitString n`. -/
theorem exists_agree_of_emaj_uniform {n k : ℕ}
    (c : Fin k → ℤ) (T : ℤ) (g : Fin k → BooleanFunction n) :
    let W : ℕ := ∑ j : Fin k, (c j).natAbs
    let f : BooleanFunction n := fun x => exactIntLtfEval c T (fun j => g j x)
    (∃ b : Bool, (1 / 2 + 1 / (16 * (W : ℝ) ^ 2 + 2)) * (2 : ℝ) ^ n ≤
        (#{x : BitString n | b = f x} : ℝ)) ∨
    (∃ j l : Fin k, ∃ flip : Bool,
      (1 / 2 + 1 / (16 * (W : ℝ) ^ 2 + 2)) * (2 : ℝ) ^ n ≤
        (#{x : BitString n | ((g j x && g l x) ^^ flip) = f x} : ℝ)) := by
  have hsum := sum_const_one_bitString n
  have hpos : 0 < ∑ _ : BitString n, (1 : ℝ) := by rw [hsum]; positivity
  have h := exists_agree_of_emaj_measure (fun _ : BitString n => (1 : ℝ)) (fun _ => zero_le_one)
    hpos c T g
  rw [hsum] at h
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h

end Cslib.Circuits.Boolean
