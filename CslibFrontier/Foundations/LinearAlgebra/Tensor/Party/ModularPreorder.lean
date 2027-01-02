/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.ModularComparison

import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order

/-!
# Modular comparison is a preorder containing rational restriction

Modular comparison (`Cslib.PartyTensor.ModularLe`, [OpenAI2026ArithmeticTensorGeometry,
Definition 5.1]) is transitive and contains restriction over the rationals
[OpenAI2026ArithmeticTensorGeometry, Lemma 5.2, *Preorder* and *Restriction*].

*Transitivity.* Suppose `X ^ n` is approximated from `m` copies of `Y ^ n` by a restriction `P`
of height `H₁ n`, and `Y ^ n` from `m'` copies of `Z ^ n` by `Q`, at a rate `c'`. Apply `P` to
`m` copies of the approximation of `Y ^ n`. The result is `P` composed with `m` copies of `Q`, a
restriction of `m m'` copies of `Z ^ n`. The high error of `Y ^ n` is a multiple of `2 ^ (c' n)`,
and `P` divides it by at most `2 ^ (|I| H₁ n)`. The low error of `Y ^ n` grows by at most an
exponential factor fixed by `P`. A rate `c'` linear in `H₁` absorbs both
(`Cslib.PartyTensor.ModularApprox.exists_trans`). Heights add under composition, up to the
logarithm of the number of intermediate labels (`Cslib.PartyTensor.LocalMap.IsDyadicOfHeight.comp`).

*Restriction.* If `X` is a restriction of `Y` with rational local maps, then `X ^ n` is the
restriction of `Y ^ n` by their `n`-fold products. Rounding the entries of these products to
multiples of `2 ^ (-H n)` changes `X ^ n` by at most an exponential factor times `2 ^ (-H n)`,
which is below `2 ^ (-c n)` for a large constant `H`. The rounded entries have height `O(n)`.

## Main results

* `Cslib.PartyTensor.LocalMap.IsDyadicOfHeight.comp`: the height of a composition.
* `Cslib.PartyTensor.ModularApprox.exists_trans`: composition of modular approximations.
* `Cslib.PartyTensor.LocalMap.exists_isDyadicOfHeight_abs_eval_sub_le`: rounding a restriction
  to dyadic entries.
* `Cslib.PartyTensor.ModularLe.trans`: modular comparison is transitive.
* `Cslib.PartyTensor.ModularLe.of_le`: restriction over the rationals is a modular comparison.
* `Cslib.PartyTensor.instIsPreorderModularLe`: modular comparison is a preorder.

## References

* [OpenAI2026ArithmeticTensorGeometry], Lemma 5.2.
-/

public section

namespace Cslib

/-- A sum of rationals that become integral after multiplication by `2 ^ h` becomes integral
after multiplication by `2 ^ h`. -/
private theorem exists_sum_mul_eq_int {ι : Type*} (s : Finset ι) {h : ℕ} {f : ι → ℚ}
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i * 2 ^ h = z) : ∃ z : ℤ, (∑ i ∈ s, f i) * 2 ^ h = z := by
  choose! z hz using hf
  exact ⟨∑ i ∈ s, z i, by rw [Finset.sum_mul]; push_cast; exact Finset.sum_congr rfl hz⟩

namespace IsDyadicOfHeight

/-- A bound on the height is a bound on any larger height. -/
theorem mono {h h' : ℕ} {q : ℚ} (hq : IsDyadicOfHeight h q) (hh : h ≤ h') :
    IsDyadicOfHeight h' q := by
  obtain ⟨⟨z, hz⟩, hb⟩ := hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  exact ⟨⟨z * 2 ^ k, by rw [pow_add, ← mul_assoc, hz]; push_cast; ring⟩,
    hb.trans (pow_le_pow_right₀ one_le_two hh)⟩

/-- Heights add under multiplication. -/
theorem mul {h₁ h₂ : ℕ} {a b : ℚ} (ha : IsDyadicOfHeight h₁ a) (hb : IsDyadicOfHeight h₂ b) :
    IsDyadicOfHeight (h₁ + h₂) (a * b) := by
  obtain ⟨⟨z, hz⟩, ha⟩ := ha
  obtain ⟨⟨w, hw⟩, hb⟩ := hb
  refine ⟨⟨z * w, ?_⟩, ?_⟩
  · rw [pow_add]
    push_cast
    rw [← hz, ← hw]
    ring
  · rw [abs_mul, pow_add]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

/-- A product of `|s|` factors of height `h` has height `|s| h`. -/
theorem prod {ι : Type*} (s : Finset ι) {h : ℕ} {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsDyadicOfHeight h (f i)) : IsDyadicOfHeight (s.card * h) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Rounding down to a multiple of `2 ^ (-h)` gives a dyadic number of height at most `h`
within `2 ^ (-h)`, provided `|q| + 1 ≤ 2 ^ h`. -/
theorem exists_abs_sub_le (q : ℚ) {h : ℕ} (hq : |q| + 1 ≤ 2 ^ h) :
    ∃ r, IsDyadicOfHeight h r ∧ |q - r| ≤ (2 ^ h)⁻¹ := by
  have h2 : (0 : ℚ) < 2 ^ h := by positivity
  set r : ℚ := ⌊q * 2 ^ h⌋ / 2 ^ h
  have hr : q - r = (q * 2 ^ h - ⌊q * 2 ^ h⌋) / 2 ^ h := by
    simp only [r]
    field_simp
  have hd : |q - r| ≤ (2 ^ h)⁻¹ := by
    rw [hr, abs_div, abs_of_pos h2, div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (q * 2 ^ h)]
  refine ⟨r, ⟨⟨⌊q * 2 ^ h⌋, by simp only [r]; field_simp⟩, ?_⟩, hd⟩
  have hinv : (2 ^ h : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  calc |r| = |q - (q - r)| := by ring_nf
    _ ≤ |q| + |q - r| := abs_sub _ _
    _ ≤ 2 ^ h := by linarith

end IsDyadicOfHeight

namespace PartyTensor

open Finset

variable {I : Type}

namespace LocalMap

variable {X Y Z : I → Type}

namespace IsDyadicOfHeight

/-- A bound on the height of a local map is a bound on any larger height. -/
theorem mono {f : LocalMap ℚ X Y} {h h' : ℕ} (hf : f.IsDyadicOfHeight h) (hh : h ≤ h') :
    f.IsDyadicOfHeight h' := fun p y x => (hf p y x).mono hh

/-- **Height of a composition.** Heights add under composition, plus `k` if every intermediate
label set has at most `2 ^ k` elements. -/
theorem comp [∀ p, Fintype (Y p)] {g : LocalMap ℚ Y Z} {f : LocalMap ℚ X Y} {h₁ h₂ k : ℕ}
    (hg : g.IsDyadicOfHeight h₁) (hf : f.IsDyadicOfHeight h₂)
    (hk : ∀ p, Fintype.card (Y p) ≤ 2 ^ k) : (g.comp f).IsDyadicOfHeight (h₁ + h₂ + k) := by
  intro p z x
  change Cslib.IsDyadicOfHeight _ (∑ y, g.matrix p z y * f.matrix p y x)
  have hterm (y : Y p) := ((hg p z y).mul (hf p y x)).mono (Nat.le_add_right (h₁ + h₂) k)
  refine ⟨Cslib.exists_sum_mul_eq_int _ fun y _ => (hterm y).1, ?_⟩
  calc |∑ y, g.matrix p z y * f.matrix p y x| ≤ ∑ y, |g.matrix p z y * f.matrix p y x| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Y p, (2 : ℚ) ^ (h₁ + h₂) := sum_le_sum fun y _ => ((hg p z y).mul (hf p y x)).2
    _ = Fintype.card (Y p) * 2 ^ (h₁ + h₂) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ k * 2 ^ (h₁ + h₂) := by gcongr; exact_mod_cast hk p
    _ = 2 ^ (h₁ + h₂ + k) := by rw [pow_add _ (h₁ + h₂), mul_comm]

/-- Heights add under parallel composition. -/
theorem parallel {X' Y' : I → Type} {f : LocalMap ℚ X Y} {g : LocalMap ℚ X' Y'} {h₁ h₂ : ℕ}
    (hf : f.IsDyadicOfHeight h₁) (hg : g.IsDyadicOfHeight h₂) :
    (f.parallel g).IsDyadicOfHeight (h₁ + h₂) := fun p y x => (hf p y.1 x.1).mul (hg p y.2 x.2)

end IsDyadicOfHeight

variable [Fintype I] [DecidableEq I]

/-- A restriction with entries of height at most `h` maps an integral tensor to a tensor that
becomes integral after multiplication by `2 ^ (|I| h)`. -/
theorem IsDyadicOfHeight.exists_eval_mul_eq_int [∀ p, Fintype (X p)] {f : LocalMap ℚ X Y} {h : ℕ}
    (hf : f.IsDyadicOfHeight h) {t : (∀ p, X p) → ℚ} (ht : ∀ x, ∃ z : ℤ, t x = z)
    (y : ∀ p, Y p) : ∃ z : ℤ, f.eval t y * 2 ^ (Fintype.card I * h) = z := by
  refine Cslib.exists_sum_mul_eq_int _ fun x _ => ?_
  obtain ⟨w, hw⟩ := (Cslib.IsDyadicOfHeight.prod univ fun p _ => hf p (y p) (x p)).1
  obtain ⟨z, hz⟩ := ht x
  rw [card_univ] at hw
  exact ⟨w * z, by rw [hz, mul_right_comm, hw]; push_cast; ring⟩

end LocalMap

/-! ### Composition of modular approximations -/

namespace ModularApprox

variable [Fintype I] [DecidableEq I]

/-- Copies of copies are copies: the reindexing of `m * m'` copies as `m` copies of `m'` copies. -/
private def copiesSplit (m m' : ℕ) (T : PartyTensor ℚ I) :
    LocalMap ℚ (unit ℚ I (m * m') * T).Index (unit ℚ I m * (unit ℚ I m' * T)).Index :=
  .select (fun _ _ => 1) fun _ x => (finProdFinEquiv (x.1, x.2.1), x.2.2)

private theorem eval_copiesSplit (m m' : ℕ) (T : PartyTensor ℚ I) :
    (copiesSplit m m' T).eval (unit ℚ I (m * m') * T).entry =
      (unit ℚ I m * (unit ℚ I m' * T)).entry := by
  funext x
  simp only [copiesSplit, LocalMap.eval_select, prod_const_one, one_mul, mul_entry]
  simp only [unit, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, forall_and]
  split_ifs <;> first | (exfalso; tauto) | simp

variable {X Y Z : PartyTensor ℚ I} {n c c' h₁ h₂ k₁ k₂ : ℕ}

/-- **Composition of modular approximations.** An approximation of `X ^ n` from copies of `Y ^ n`
at rate `c + 1`, composed with an approximation of `Y ^ n` from copies of `Z ^ n` at a rate `c'`
large enough to absorb the height of the first, approximates `X ^ n` from copies of `Z ^ n` at
rate `c`. The bounds `2 ^ k₁` and `2 ^ k₂` on the intermediate label sets enter the height. -/
theorem exists_trans (A : ModularApprox X Y n (c + 1) h₁) (B : ModularApprox Y Z n c' h₂)
    (hk₁ : ∀ p, Fintype.card ((unit ℚ I A.copies * Y ^ n).Index p) ≤ 2 ^ k₁)
    (hk₂ : ∀ p, Fintype.card ((unit ℚ I A.copies * (unit ℚ I B.copies * Z ^ n)).Index p) ≤
      2 ^ k₂)
    (hc : c * n + Fintype.card I * h₁ ≤ c' * n)
    (hlow : Fintype.card (∀ p, (unit ℚ I A.copies * Y ^ n).Index p) *
      ((2 ^ h₁) ^ Fintype.card I * (2 ^ (c' * n))⁻¹) ≤ ((2 : ℚ) ^ ((c + 1) * n))⁻¹)
    (hn : 1 ≤ n) {h : ℕ} (hh : h₁ + h₂ + k₁ + k₂ ≤ h) :
    ∃ C : ModularApprox X Z n c h, C.copies = A.copies * B.copies := by
  set U := unit ℚ I A.copies
  set U' := unit ℚ I B.copies
  set S : LocalMap ℚ U.Index U.Index := LocalMap.select (fun _ _ => 1) fun _ i => i
  set R := (S.parallel B.map).comp (copiesSplit A.copies B.copies (Z ^ n))
  set E : (∀ p, (Y ^ n).Index p) → ℚ := fun y =>
    (Y ^ n).entry y - B.map.eval (U' * Z ^ n).entry y - 2 ^ (c' * n) * B.high y
  have hR : R.eval (unit ℚ I (A.copies * B.copies) * Z ^ n).entry = fun w =>
      U.entry (fun p => (w p).1) * B.map.eval (U' * Z ^ n).entry (fun p => (w p).2) := by
    rw [LocalMap.eval_comp, eval_copiesSplit]
    funext w
    refine (LocalMap.eval_parallel S B.map U.entry (U' * Z ^ n).entry w).trans ?_
    simp only [S, LocalMap.eval_select, prod_const_one, one_mul]
  have hU (w : ∀ p, U.Index p) : ∃ z : ℤ, U.entry w = z := by
    simp only [U, unit]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  have hG (w : ∀ p, (U * Y ^ n).Index p) :
      ∃ z : ℤ, U.entry (fun p => (w p).1) * (B.high (fun p => (w p).2) : ℚ) = z := by
    obtain ⟨z, hz⟩ := hU fun p => (w p).1
    exact ⟨z * B.high fun p => (w p).2, by rw [hz]; push_cast; ring⟩
  choose z hz using A.isDyadicOfHeight.exists_eval_mul_eq_int hG
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
  have hsplit (x : ∀ p, (X ^ n).Index p) :
      A.map.eval (U * Y ^ n).entry x = A.map.eval (R.eval (unit ℚ I _ * Z ^ n).entry) x +
        2 ^ (c * n) * (z x * 2 ^ d) +
        A.map.eval (fun w => U.entry (fun p => (w p).1) * E (fun p => (w p).2)) x := by
    have h2 : (2 : ℚ) ^ (c * n) * (z x * 2 ^ d) = 2 ^ (c' * n) *
        A.map.eval (fun w => U.entry (fun p => (w p).1) * (B.high (fun p => (w p).2) : ℚ)) x := by
      rw [← hz, hd, pow_add, pow_add]
      ring
    rw [h2, hR, LocalMap.eval, LocalMap.eval, LocalMap.eval, LocalMap.eval, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_entry]
    simp only [E]
    ring
  refine ⟨⟨A.copies * B.copies, A.map.comp R,
    ((A.isDyadicOfHeight.comp (((LocalMap.IsDyadicOfHeight.select_one _).parallel
      B.isDyadicOfHeight).comp (LocalMap.IsDyadicOfHeight.select_one _) hk₂) hk₁).mono
      (by omega : _ ≤ h)), fun x => 2 ^ n * A.high x + z x * 2 ^ d, fun x => ?_⟩, rfl⟩
  have hE : |A.map.eval (fun w => U.entry (fun p => (w p).1) * E (fun p => (w p).2)) x| ≤
      ((2 : ℚ) ^ ((c + 1) * n))⁻¹ := by
    refine (LocalMap.abs_eval_le A.map (a := 2 ^ h₁) (b := (2 ^ (c' * n))⁻¹) (by positivity)
      (fun p y x => (A.isDyadicOfHeight p y x).2) (fun w => ?_) x).trans hlow
    rw [abs_mul]
    obtain ⟨u, hu⟩ := hU fun p => (w p).1
    have hu1 : |U.entry fun p => (w p).1| ≤ 1 := by
      simp only [U, unit]
      split_ifs <;> simp
    simpa using mul_le_mul hu1 (B.abs_low_le fun p => (w p).2) (abs_nonneg _) zero_le_one
  have hA := A.abs_low_le x
  have h2n : (2 : ℚ) ^ ((c + 1) * n) = 2 ^ (c * n) * 2 ^ n := by rw [add_mul, one_mul, pow_add]
  have hn2 : (2 : ℚ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ one_le_two hn
  have hinv : 2 * ((2 : ℚ) ^ ((c + 1) * n))⁻¹ ≤ (2 ^ (c * n))⁻¹ := by
    rw [h2n, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hn2
  rw [h2n] at hA hE hinv
  rw [LocalMap.eval_comp]
  calc _ = |((X ^ n).entry x - A.map.eval (U * Y ^ n).entry x - 2 ^ (c * n) * 2 ^ n * A.high x) +
        A.map.eval (fun w => U.entry (fun p => (w p).1) * E (fun p => (w p).2)) x| := by
        rw [hsplit x]
        push_cast
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end ModularApprox

variable [Fintype I] [DecidableEq I]

/-- **Transitivity** [OpenAI2026ArithmeticTensorGeometry, Lemma 5.2, *Preorder*]. Compose an
approximation of `X ^ n` from copies of `Y ^ n` with one of `Y ^ n` from copies of `Z ^ n` whose
rate absorbs the height of the first. -/
theorem ModularLe.trans {X Y Z : PartyTensor ℚ I} (hXY : ModularLe X Y) (hYZ : ModularLe Y Z) :
    ModularLe X Z := by
  intro ε hε c hc
  set ε' : ℝ := min ε 1 / 2
  have hε' : 0 < ε' := by positivity
  have hε1 : ε' ≤ 1 := by simp only [ε']; linarith [min_le_right ε 1]
  have hε2 : 2 * ε' ≤ ε := by simp only [ε']; linarith [min_le_left ε 1]
  obtain ⟨H₁, hH₁⟩ := hXY ε' hε' (c + 1) (by omega)
  set dY := ∑ p, Fintype.card (Y.Index p)
  set dZ := ∑ p, Fintype.card (Z.Index p)
  set NY := Fintype.card (∀ p, Y.Index p)
  set c' := c + 1 + Fintype.card I + NY + Fintype.card I * H₁
  obtain ⟨H₂, hH₂⟩ := hYZ ε' hε' c' (by omega)
  refine ⟨H₁ + H₂ + (1 + dY) + (2 + dZ), ?_⟩
  filter_upwards [hH₁, hH₂, Filter.eventually_ge_atTop 1] with n ⟨A, hA⟩ ⟨B, hB⟩ hn
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hcop {m : ℕ} (hm : (m : ℝ) ≤ 2 ^ (ε' * n)) : m ≤ 2 ^ n := by
    have h := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2)
      (show ε' * n ≤ n by nlinarith [mul_nonneg (sub_nonneg.2 hε1) hn0])
    rw [Real.rpow_natCast] at h
    exact_mod_cast hm.trans h
  have hcard {T : PartyTensor ℚ I} (p : I) :
      Fintype.card (T.Index p) ≤ 2 ^ ∑ q, Fintype.card (T.Index q) :=
    (single_le_sum (f := fun q => Fintype.card (T.Index q)) (fun _ _ => Nat.zero_le _)
      (mem_univ p)).trans Nat.lt_two_pow_self.le
  have hNY : (Fintype.card (∀ p, (unit ℚ I A.copies * Y ^ n).Index p) : ℚ) ≤
      2 ^ (Fintype.card I * n + NY * n) := by
    rw [card_index_unit_mul_pow, pow_add, mul_comm (Fintype.card I), pow_mul, pow_mul]
    exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left (hcop hA) _)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hk₁ (p : I) : Fintype.card ((unit ℚ I A.copies * Y ^ n).Index p) ≤ 2 ^ ((1 + dY) * n) := by
    change Fintype.card (Fin A.copies × (Fin n → Y.Index p)) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, add_mul, one_mul,
      pow_add, pow_mul]
    exact Nat.mul_le_mul (hcop hA) (Nat.pow_le_pow_left (hcard p) n)
  have hk₂ (p : I) : Fintype.card ((unit ℚ I A.copies * (unit ℚ I B.copies * Z ^ n)).Index p) ≤
      2 ^ ((2 + dZ) * n) := by
    change Fintype.card (Fin A.copies × (Fin B.copies × (Fin n → Z.Index p))) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, add_mul, two_mul, pow_add,
      pow_add, pow_mul, mul_assoc]
    exact Nat.mul_le_mul (hcop hA) (Nat.mul_le_mul (hcop hB) (Nat.pow_le_pow_left (hcard p) n))
  have hc' : c * n + Fintype.card I * (H₁ * n) ≤ c' * n :=
    calc c * n + Fintype.card I * (H₁ * n) = (c + Fintype.card I * H₁) * n := by ring
      _ ≤ c' * n := Nat.mul_le_mul_right _ (by omega)
  have hlow : (Fintype.card (∀ p, (unit ℚ I A.copies * Y ^ n).Index p) : ℚ) *
      ((2 ^ (H₁ * n)) ^ Fintype.card I * (2 ^ (c' * n))⁻¹) ≤ ((2 : ℚ) ^ ((c + 1) * n))⁻¹ := by
    have hc'n : c' * n = (c + 1) * n + (Fintype.card I * n + NY * n) +
        H₁ * n * Fintype.card I := by simp only [c']; ring
    calc _ ≤ (2 : ℚ) ^ (Fintype.card I * n + NY * n) *
          ((2 ^ (H₁ * n)) ^ Fintype.card I * (2 ^ (c' * n))⁻¹) := by gcongr
      _ = _ := by
        rw [hc'n, pow_add, pow_add, ← pow_mul]
        field_simp
        ring
  obtain ⟨C, hC⟩ := A.exists_trans B hk₁ hk₂ hc' hlow hn
    (h := (H₁ + H₂ + (1 + dY) + (2 + dZ)) * n) (by ring_nf; rfl)
  refine ⟨C, ?_⟩
  rw [hC, Nat.cast_mul]
  calc (A.copies : ℝ) * B.copies ≤ 2 ^ (ε' * n) * 2 ^ (ε' * n) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = 2 ^ (ε' * n + ε' * n) := (Real.rpow_add two_pos _ _).symm
    _ ≤ 2 ^ (ε * n) := Real.rpow_le_rpow_of_exponent_le one_le_two
        (by nlinarith [mul_nonneg (sub_nonneg.2 hε2) hn0])

/-- Finitely many rationals are bounded by a positive natural number. -/
private theorem exists_nat_bound {ι : Type*} [Finite ι] (g : ι → ℚ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ i, |g i| ≤ B := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |g i|
  exact ⟨⌈M⌉₊ + 1, by omega, fun i => (hM i).trans ((Nat.le_ceil M).trans (by norm_cast; omega))⟩

/-- **Rounding a restriction.** Rounding the entries of a rational local map, at most `A` in
absolute value, down to multiples of `2 ^ (-h)` gives a local map of height `h`. On a tensor
with entries at most `b` the restriction moves by at most `N |I| (A + 1) ^ |I| 2 ^ (-h) b`,
where `N` is the number of input labels. -/
theorem LocalMap.exists_isDyadicOfHeight_abs_eval_sub_le {X Y : I → Type} [∀ p, Fintype (X p)]
    (F : LocalMap ℚ X Y) {A b : ℚ} {h : ℕ} (hA0 : 0 ≤ A) (hA : ∀ p y x, |F.matrix p y x| ≤ A)
    (hAh : A + 1 ≤ 2 ^ h) {t : (∀ p, X p) → ℚ} (ht : ∀ x, |t x| ≤ b) :
    ∃ M : LocalMap ℚ X Y, M.IsDyadicOfHeight h ∧ ∀ y, |F.eval t y - M.eval t y| ≤
      Fintype.card (∀ p, X p) * (Fintype.card I * (A + 1) ^ Fintype.card I * (2 ^ h)⁻¹ * b) := by
  choose M hM using fun p y x => Cslib.IsDyadicOfHeight.exists_abs_sub_le (F.matrix p y x)
    (h := h) (by linarith [hA p y x])
  refine ⟨⟨fun p => Matrix.of (M p)⟩, fun p y x => (hM p y x).1, fun y => ?_⟩
  have hδ : (2 ^ h : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hterm (x : ∀ p, X p) :
      |(∏ p, F.matrix p (y p) (x p)) * t x - (∏ p, M p (y p) (x p)) * t x| ≤
        Fintype.card I * (A + 1) ^ Fintype.card I * (2 ^ h)⁻¹ * b := by
    rw [← sub_mul, abs_mul]
    refine mul_le_mul ?_ (ht x) (abs_nonneg _) (by positivity)
    have := ForMathlib.Finset.abs_prod_sub_prod_le univ (a := A + 1) (by linarith)
      (fun p _ => (hA p (y p) (x p)).trans (by linarith)) (fun p _ => ?_)
      (fun p _ => (hM p (y p) (x p)).2) (u := fun p => F.matrix p (y p) (x p))
      (v := fun p => M p (y p) (x p))
    · simpa [card_univ] using this
    · calc |M p (y p) (x p)| =
            |F.matrix p (y p) (x p) - (F.matrix p (y p) (x p) - M p (y p) (x p))| := by ring_nf
        _ ≤ |F.matrix p (y p) (x p)| + |F.matrix p (y p) (x p) - M p (y p) (x p)| := abs_sub _ _
        _ ≤ A + 1 := by linarith [hA p (y p) (x p), (hM p (y p) (x p)).2]
  calc |F.eval t y - LocalMap.eval ⟨fun p => Matrix.of (M p)⟩ t y|
      ≤ ∑ x, |(∏ p, F.matrix p (y p) (x p)) * t x - (∏ p, M p (y p) (x p)) * t x| := by
        rw [LocalMap.eval, LocalMap.eval, ← sum_sub_distrib]
        exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
        rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
        exact sum_le_sum fun x _ => hterm x

/-- **Rational restriction is a modular comparison** [OpenAI2026ArithmeticTensorGeometry,
Lemma 5.2, *Restriction*]. The `n`-th power of a restriction, rounded to dyadic entries of
precision `2 ^ (-H n)` for a large constant `H`, approximates `X ^ n` from one copy of `Y ^ n`. -/
theorem ModularLe.of_le {X Y : PartyTensor ℚ I} (hXY : X ≤ Y) : ModularLe X Y := by
  obtain ⟨f, hf⟩ := hXY
  intro ε hε c hc
  obtain ⟨B, hB1, hB⟩ := exists_nat_bound fun i : Σ p, X.Index p × Y.Index p =>
    f.matrix i.1 i.2.1 i.2.2
  obtain ⟨BY, hBY1, hBY⟩ := exists_nat_bound Y.entry
  set k := Fintype.card I
  set NY := Fintype.card (∀ p, Y.Index p)
  set dY := ∑ p, Fintype.card (Y.Index p)
  set H := c + (NY + k + k * (1 + B) + BY) + (1 + B)
  refine ⟨H + dY, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  set F : LocalMap ℚ (Y ^ n).Index (X ^ n).Index := LocalMap.prod fun _ : Fin n => f
  have hFb (p : I) (y : (X ^ n).Index p) (x : (Y ^ n).Index p) : |F.matrix p y x| ≤ B ^ n := by
    change |∏ i, f.matrix p (y i) (x i)| ≤ _
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hB ⟨p, y i, x i⟩).trans_eq
      (by rw [prod_const, card_univ, Fintype.card_fin])
  have hYb (y : ∀ p, (Y ^ n).Index p) : |(Y ^ n).entry y| ≤ BY ^ n := by
    change |∏ i, Y.entry _| ≤ _
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hBY _).trans_eq
      (by rw [prod_const, card_univ, Fintype.card_fin])
  have hpow (m : ℕ) : (m : ℚ) ^ n ≤ 2 ^ (m * n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_two_pow_self.le) n
  have hBn : (B : ℚ) ^ n + 1 ≤ 2 ^ ((1 + B) * n) := by
    have h2n : (2 : ℚ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ one_le_two hn
    have h2 : (1 : ℚ) ≤ 2 ^ (B * n) := one_le_pow₀ one_le_two
    rw [add_mul, one_mul, pow_add]
    nlinarith [hpow B]
  obtain ⟨M, hM, hMF⟩ := F.exists_isDyadicOfHeight_abs_eval_sub_le (h := H * n) (by positivity) hFb
    (hBn.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega)))) hYb
  set S : LocalMap ℚ (unit ℚ I 1 * Y ^ n).Index (Y ^ n).Index :=
    LocalMap.select (fun _ _ => 1) fun _ x => ((0 : Fin 1), x)
  have hS : S.eval (unit ℚ I 1 * Y ^ n).entry = (Y ^ n).entry := by
    funext y
    simp only [S, LocalMap.eval_select, prod_const_one, one_mul, mul_entry]
    simp [unit]
  have hk (p : I) : Fintype.card ((Y ^ n).Index p) ≤ 2 ^ (dY * n) := by
    change Fintype.card (Fin n → Y.Index p) ≤ _
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left ((single_le_sum (f := fun q => Fintype.card (Y.Index q))
      (fun _ _ => Nat.zero_le _) (mem_univ p)).trans Nat.lt_two_pow_self.le) n
  refine ⟨⟨1, M.comp S, LocalMap.IsDyadicOfHeight.mono
    (LocalMap.IsDyadicOfHeight.comp hM (LocalMap.IsDyadicOfHeight.select_one _) hk)
    (le_of_eq (by ring)), fun _ => 0,
    fun x => ?_⟩, by simpa using Real.one_le_rpow one_le_two (by positivity)⟩
  have hX : (X ^ n).entry x = F.eval (Y ^ n).entry x := by
    refine (LocalMap.eval_prod (fun _ : Fin n => f) (fun _ => Y.entry) x).trans ?_ |>.symm
    simp only [LocalMap.Computes] at hf
    simp only [hf]
    rfl
  rw [LocalMap.eval_comp, hS, hX, Int.cast_zero, mul_zero, sub_zero]
  have hcardY : (Fintype.card (∀ p, (Y ^ n).Index p) : ℚ) ≤ 2 ^ (NY * n) := by
    have : Fintype.card (∀ p, (Y ^ n).Index p) = NY ^ n := by
      change Fintype.card (∀ p, Fin n → Y.Index p) = _
      simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, prod_pow, NY]
    rw [this]
    exact_mod_cast hpow NY
  have hkn : (k : ℚ) ≤ 2 ^ (k * n) := by
    have : k ≤ 2 ^ (k * n) := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right k hn))
    exact_mod_cast this
  calc _ ≤ _ := hMF x
    _ ≤ 2 ^ (NY * n) * (2 ^ (k * n) * (2 ^ ((1 + B) * n)) ^ k * (2 ^ (H * n))⁻¹ *
          2 ^ (BY * n)) := by gcongr; exact hpow BY
    _ = (2 ^ (c * n))⁻¹ * (2 ^ ((1 + B) * n))⁻¹ := by
        simp only [H]
        rw [← pow_mul]
        field_simp
        ring
    _ ≤ (2 ^ (c * n))⁻¹ := mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))

instance instIsPreorderModularLe : IsPreorder (PartyTensor ℚ I) ModularLe where
  refl := ModularLe.refl
  trans _ _ _ := ModularLe.trans

end PartyTensor

end Cslib
