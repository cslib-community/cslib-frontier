/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.NDivision
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Approximating products on the `n`-division

Lemma 4.9 of the ECCC preprint TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] is the
Razborov–Smolensky approximation behind its depth-four polynomial calculus lower bound, on the
`n`-division background of `Cslib.Logic.PL.PC.nDivisionIdeal`. A product `T = ∏ j, g j` of
functions of degree at most `w` is approximated by `a = ∏ l, (1 + q l)`, with every `q l` a
combination of the functions `1 + g j`. Then `a` has degree at most `r w` and `a T = T`, and the
error `T + a` has few multiples of low degree on the points of the division: the space
`(T + a) B^{≤k}_{F₀}` has dimension at most `H(k) (1 - H(k - w) / (2 H(k)))^r`, for the Hilbert
function `H` of the division (`Cslib.Logic.PL.PC.exists_approximation`). When `2 w ≤ k` and
`3 k ≤ n`, this is at most `2 C(n, k) h^k exp (-(r / 4) (k / (2 N))^w)`
(`Cslib.Logic.PL.PC.exists_approximation_exp`).

As in `Cslib.Logic.PL.PC.nDivisionIndicator`, the space `a B^{≤k}_{F₀}` is the image of the
functions of degree at most `k` under multiplication by `χ a`, for the indicator `χ` of the points
of the division. The factors `g j` are functions on the cube; a factor given as a class of `B_{F₀}`
of degree at most `w` is handled through a representative of degree at most `w`, which changes
neither `χ T` nor the span of the `χ (1 + g j)`.

## Implementation notes

The proof is that of the report. Claim 4.12 averages over the combinations
`∑ j, c j • (1 + g j)`, `c : J → ZMod 2`, rather than over their span: at a point where `T`
vanishes some `g j₀` does, and adding `1 + g j₀` pairs the combinations that are `1` there with
those that are `0`. The points of the report, `m` inputs at which a basis of `b B^{≤k-w}_{F₀}` has
independent columns, are a set of points as large as the dimension, each with a function of the
space that is `1` at it and `0` at the others; a smallest set of points on which no nonzero
function of the space vanishes has this property.

## Main results

* `Cslib.Logic.PL.PC.exists_approximation`: Lemma 4.9, general form.
* `Cslib.Logic.PL.PC.exists_approximation_exp`: Lemma 4.9, explicit form.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 4.2.
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Module Submodule Cslib.BitString

/-! ### Points and averaging -/

private theorem zmod_two_one_add_eq_zero {a : ZMod 2} (h : a ≠ 0) : 1 + a = 0 := by
  revert a
  decide

private theorem zmod_two_one_add_mul_self (a : ZMod 2) : (1 + a) * a = 0 := by
  revert a
  decide

private theorem zmod_two_mul_self (a : ZMod 2) : a * a = a := by
  revert a
  decide

private theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

section Points

variable {X : Type*}

/-- **Dual points.** A space of functions on a finite set has a set of points as large as its
dimension, each with a function of the space that is `1` at it and `0` at the other points: take a
smallest set of points on which no nonzero function of the space vanishes. -/
private theorem exists_dual_points [Finite X] (U : Submodule (ZMod 2) (X → ZMod 2)) :
    ∃ P : Finset X, finrank (ZMod 2) U ≤ #P ∧
      ∀ x ∈ P, ∃ v ∈ U, v x = 1 ∧ ∀ y ∈ P, y ≠ x → v y = 0 := by
  classical
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨P, hP, hmin⟩ := (univ.powerset.filter fun P : Finset X =>
      ∀ v ∈ U, (∀ y ∈ P, v y = 0) → v = 0).exists_min_image card
    ⟨univ, mem_filter.2 ⟨mem_powerset_self _, fun v _ hv => funext fun y => hv y (mem_univ y)⟩⟩
  have hgood : ∀ v ∈ U, (∀ y ∈ P, v y = 0) → v = 0 := (mem_filter.1 hP).2
  refine ⟨P, ?_, fun x hx => ?_⟩
  · let res : U →ₗ[ZMod 2] (P → ZMod 2) :=
      (LinearMap.funLeft (ZMod 2) (ZMod 2) ((↑) : P → X)).comp U.subtype
    have hinj : Function.Injective res := by
      refine (injective_iff_map_eq_zero res).2 fun v hv => ?_
      exact Subtype.ext (hgood v v.property fun y hy => congrFun hv ⟨y, hy⟩)
    calc finrank (ZMod 2) U ≤ finrank (ZMod 2) (P → ZMod 2) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = #P := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  · have hbad : ¬∀ v ∈ U, (∀ y ∈ P.erase x, v y = 0) → v = 0 := fun h =>
      (not_lt.2 (hmin (P.erase x) (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), h⟩)))
        (card_erase_lt_of_mem hx)
    obtain ⟨v, hv⟩ := not_forall.1 hbad
    obtain ⟨hvU, hv⟩ := not_imp.1 hv
    obtain ⟨hzero, hne⟩ := not_imp.1 hv
    refine ⟨v, hvU, ZMod.eq_one_of_ne_zero fun h => hne (hgood v hvU fun y hy => ?_),
      fun y hy hyx => hzero y (mem_erase.2 ⟨hyx, hy⟩)⟩
    rcases eq_or_ne y x with rfl | hyx
    · exact h
    · exact hzero y (mem_erase.2 ⟨hyx, hy⟩)

/-- Multiplying a space with dual points `P` by `q` keeps the dual functions of the points where
`q = 1` independent. -/
private theorem card_filter_le_finrank_map_mulLeft [Finite X] {U : Submodule (ZMod 2) (X → ZMod 2)}
    {P : Finset X} (hP : ∀ x ∈ P, ∃ v ∈ U, v x = 1 ∧ ∀ y ∈ P, y ≠ x → v y = 0)
    (q : X → ZMod 2) :
    #{x ∈ P | q x = 1} ≤ finrank (ZMod 2) (U.map (LinearMap.mulLeft (ZMod 2) q)) := by
  classical
  choose! v hvU hv1 hv0 using hP
  set s : Finset X := {x ∈ P | q x = 1}
  have hamb : LinearIndependent (ZMod 2) fun x : s => q * v x.val := by
    rw [linearIndependent_iff']
    intro t c hsum x hx
    have hxP : x.val ∈ P := (mem_filter.1 x.property).1
    have hqx : q x.val = 1 := (mem_filter.1 x.property).2
    have h := congrFun hsum x.val
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [sum_eq_single x] at h
    · simpa [hqx, hv1 _ hxP] using h
    · intro b _ hbx
      rw [hv0 _ (mem_filter.1 b.property).1 _ hxP fun h => hbx (Subtype.ext h.symm)]
      simp
    · exact fun hxt => absurd hx hxt
  have hli : LinearIndependent (ZMod 2) fun x : s =>
      (⟨q * v x.val, mem_map_of_mem (hvU _ (mem_filter.1 x.property).1)⟩ :
        U.map (LinearMap.mulLeft (ZMod 2) q)) :=
    LinearIndependent.of_comp (U.map (LinearMap.mulLeft (ZMod 2) q)).subtype hamb
  simpa using hli.fintype_card_le_finrank

/-- The combination `∑ j, c j • (1 + g j)` of the functions `1 + g j`. -/
private noncomputable def combo {J : Type*} [Fintype J] (g : J → X → ZMod 2)
    (c : J → ZMod 2) : X → ZMod 2 :=
  ∑ j, c j • (1 + g j)

private theorem combo_apply {J : Type*} [Fintype J] (g : J → X → ZMod 2) (c : J → ZMod 2)
    (x : X) : combo g c x = ∑ j, c j * (1 + g j x) := by
  simp only [combo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.one_apply]

private theorem combo_mem_span {J : Type*} [Fintype J] (g : J → X → ZMod 2) (c : J → ZMod 2) :
    combo g c ∈ span (ZMod 2) (Set.range fun j => 1 + g j) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)

/-- **Half of the combinations are `1`** at a point where some `g j₀` vanishes: adding `1 + g j₀`
pairs those that are `1` there with those that are `0`. -/
private theorem two_mul_card_combo_eq_one {J : Type*} [Fintype J] [DecidableEq J]
    (g : J → X → ZMod 2) {x : X} {j₀ : J} (hj₀ : g j₀ x = 0) :
    2 * #{c : J → ZMod 2 | combo g c x = 1} = Fintype.card (J → ZMod 2) := by
  have hflip (c : J → ZMod 2) : combo g (c + Pi.single j₀ 1) x = combo g c x + 1 := by
    simp only [combo_apply, Pi.add_apply, add_mul, sum_add_distrib]
    congr 1
    rw [Fintype.sum_eq_single j₀ fun j hj => by simp [hj], hj₀]
    simp
  have hcard : #{c : J → ZMod 2 | combo g c x = 1} = #{c : J → ZMod 2 | ¬combo g c x = 1} := by
    refine card_equiv (Equiv.addRight (Pi.single j₀ 1)) fun c => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, hflip]
    generalize combo g c x = a
    revert a
    decide
  rw [two_mul]
  nth_rewrite 2 [hcard]
  rw [card_filter_add_card_filter_not, card_univ]

/-- **Averaging, Claim 4.12.** If every function of a space `U` that is nonzero at a point has some
`g j` vanishing there, then some combination `q` of the functions `1 + g j` keeps half the
dimension of `U` in `q U`. -/
private theorem exists_le_two_mul_finrank_map_mulLeft [Finite X] {J : Type*} [Fintype J]
    (U : Submodule (ZMod 2) (X → ZMod 2)) (g : J → X → ZMod 2)
    (hU : ∀ v ∈ U, ∀ x, v x ≠ 0 → ∃ j, g j x = 0) :
    ∃ c : J → ZMod 2, finrank (ZMod 2) U ≤
      2 * finrank (ZMod 2) (U.map (LinearMap.mulLeft (ZMod 2) (combo g c))) := by
  classical
  obtain ⟨P, hPU, hP⟩ := exists_dual_points U
  have hhalf (x : X) (hx : x ∈ P) :
      2 * #{c : J → ZMod 2 | combo g c x = 1} = Fintype.card (J → ZMod 2) := by
    obtain ⟨v, hv, hvx, -⟩ := hP x hx
    obtain ⟨j₀, hj₀⟩ := hU v hv x (by rw [hvx]; exact one_ne_zero)
    exact two_mul_card_combo_eq_one g hj₀
  have hsum : ∑ _c : J → ZMod 2, finrank (ZMod 2) U ≤
      ∑ c : J → ZMod 2, 2 * finrank (ZMod 2) (U.map (LinearMap.mulLeft (ZMod 2) (combo g c))) :=
    calc ∑ _c : J → ZMod 2, finrank (ZMod 2) U
        = Fintype.card (J → ZMod 2) * finrank (ZMod 2) U := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ Fintype.card (J → ZMod 2) * #P := Nat.mul_le_mul_left _ hPU
      _ = ∑ x ∈ P, 2 * #{c : J → ZMod 2 | combo g c x = 1} := by
          rw [sum_congr rfl hhalf, sum_const, smul_eq_mul, mul_comm]
      _ = 2 * ∑ c : J → ZMod 2, #{x ∈ P | combo g c x = 1} := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          exact sum_comm
      _ ≤ 2 * ∑ c : J → ZMod 2,
          finrank (ZMod 2) (U.map (LinearMap.mulLeft (ZMod 2) (combo g c))) :=
          Nat.mul_le_mul_left _ (sum_le_sum fun c _ => card_filter_le_finrank_map_mulLeft hP _)
      _ = _ := by rw [mul_sum]
  obtain ⟨c, -, hc⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨c, hc⟩

/-- A product of functions `g j` with values in `ZMod 2` annihilates every `1 + g j`. -/
private theorem prod_mul_one_add_eq_zero {J : Type*} [Fintype J] (g : J → X → ZMod 2) (j : J) :
    (∏ i, g i) * (1 + g j) = 0 := by
  funext x
  rw [Pi.mul_apply, Finset.prod_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
  by_cases h : g j x = 0
  · rw [Finset.prod_eq_zero (mem_univ j) h, zero_mul]
  · rw [zmod_two_one_add_eq_zero h, mul_zero]

/-- A product of functions `g j` annihilates the span of the functions `1 + g j`. -/
private theorem prod_mul_eq_zero_of_mem_span {J : Type*} [Fintype J] {g : J → X → ZMod 2}
    {q : X → ZMod 2} (hq : q ∈ span (ZMod 2) (Set.range fun j => 1 + g j)) :
    (∏ i, g i) * q = 0 := by
  have hle : span (ZMod 2) (Set.range fun j => 1 + g j) ≤
      LinearMap.ker (LinearMap.mulLeft (ZMod 2) (∏ i, g i)) :=
    span_le.2 (Set.range_subset_iff.2 fun j =>
      LinearMap.mem_ker.2 (prod_mul_one_add_eq_zero g j))
  exact LinearMap.mem_ker.1 (hle hq)

end Points

/-! ### The explicit bound -/

section Explicit

/-- A summand of the Hilbert function is at most the Hilbert function. -/
private theorem choose_mul_pow_le_nDivisionHilbert {n h j k : ℕ} (hjk : j ≤ k) :
    n.choose j * h ^ j ≤ nDivisionHilbert n h k :=
  single_le_sum (f := fun i => n.choose i * h ^ i) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.lt_succ_of_le hjk))

private theorem one_le_nDivisionHilbert (n h k : ℕ) : 1 ≤ nDivisionHilbert n h k := by
  simpa using choose_mul_pow_le_nDivisionHilbert (n := n) (h := h) (Nat.zero_le k)

private theorem nDivisionHilbert_mono {n h j k : ℕ} (hjk : j ≤ k) :
    nDivisionHilbert n h j ≤ nDivisionHilbert n h k :=
  sum_le_sum_of_subset (range_subset_range.2 (Nat.succ_le_succ hjk))

/-- For `3 k ≤ n` the summands of `H(k)` at least double, so `H(k) ≤ 2 C(n, k) h^k`. -/
private theorem nDivisionHilbert_le_two_mul {n h k : ℕ} (hh : 0 < h) (hk : 3 * k ≤ n) :
    nDivisionHilbert n h k ≤ 2 * (n.choose k * h ^ k) := by
  induction k with
  | zero => simp [nDivisionHilbert]
  | succ k ih =>
    have hc : 2 * n.choose k ≤ n.choose (k + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < k + 1 by omega)
      rw [Nat.choose_succ_right_eq]
      calc 2 * n.choose k * (k + 1) = n.choose k * (2 * (k + 1)) := by ring
        _ ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ (by omega)
    have hsucc : nDivisionHilbert n h (k + 1) =
        nDivisionHilbert n h k + n.choose (k + 1) * h ^ (k + 1) :=
      sum_range_succ _ _
    have hterm : 2 * (n.choose k * h ^ k) ≤ n.choose (k + 1) * h ^ (k + 1) :=
      calc 2 * (n.choose k * h ^ k) = 2 * n.choose k * h ^ k := by ring
        _ ≤ n.choose (k + 1) * h ^ k := Nat.mul_le_mul_right _ hc
        _ ≤ n.choose (k + 1) * h ^ (k + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (Nat.le_succ k))
    rw [hsucc]
    have := ih (by omega)
    omega

/-- `C(n, k) k^w ≤ C(n, k - w) (2 n)^w` when `2 w ≤ k`: each step down from `k` loses a factor
`(n - k + j + 1) / (k - j) ≤ 2 n / k`. -/
private theorem choose_mul_pow_le_choose_sub {n k w : ℕ} (hw : 2 * w ≤ k) :
    n.choose k * k ^ w ≤ n.choose (k - w) * (2 ^ w * n ^ w) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have ih := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, k - w = m + 1 := ⟨k - w - 1, by omega⟩
    have hkw : k - (w + 1) = m := by omega
    have hstep : n.choose (k - w) * k ≤ n.choose (k - (w + 1)) * (2 * n) := by
      rw [hm, hkw]
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < m + 1 by omega)
      calc n.choose (m + 1) * k * (m + 1) = n.choose (m + 1) * (m + 1) * k := by ring
        _ = n.choose m * ((n - m) * k) := by rw [Nat.choose_succ_right_eq]; ring
        _ ≤ n.choose m * (n * (2 * (m + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le n m) (by omega))
        _ = n.choose m * (2 * n) * (m + 1) := by ring
    calc n.choose k * k ^ (w + 1) = n.choose k * k ^ w * k := by ring
      _ ≤ n.choose (k - w) * (2 ^ w * n ^ w) * k := Nat.mul_le_mul_right _ ih
      _ = n.choose (k - w) * k * (2 ^ w * n ^ w) := by ring
      _ ≤ n.choose (k - (w + 1)) * (2 * n) * (2 ^ w * n ^ w) := Nat.mul_le_mul_right _ hstep
      _ = n.choose (k - (w + 1)) * (2 ^ (w + 1) * n ^ (w + 1)) := by ring

/-- The explicit form of the bound of Lemma 4.9:
`H(k) (1 - H(k - w) / (2 H(k)))^r ≤ 2 C(n, k) h^k exp (-(r / 4) (k / (2 n h))^w)` when `2 w ≤ k`,
`3 k ≤ n` and `h ≥ 1`. -/
private theorem nDivisionHilbert_mul_one_sub_pow_le {n h k w : ℕ} (hh : 0 < h)
    (hwk : 2 * w ≤ k) (hkn : 3 * k ≤ n) (r : ℕ) :
    (nDivisionHilbert n h k : ℝ) *
        (1 - nDivisionHilbert n h (k - w) / (2 * nDivisionHilbert n h k)) ^ r ≤
      2 * n.choose k * h ^ k * Real.exp (-(r / 4 * (k / (2 * (n * h))) ^ w)) := by
  have hnat : n.choose k * k ^ w * h ^ k ≤
      n.choose (k - w) * h ^ (k - w) * (2 * (n * h)) ^ w := by
    have e : h ^ k = h ^ (k - w) * h ^ w := by
      rw [← pow_add, Nat.sub_add_cancel (show w ≤ k by omega)]
    calc n.choose k * k ^ w * h ^ k = n.choose k * k ^ w * (h ^ (k - w) * h ^ w) := by rw [e]
      _ ≤ n.choose (k - w) * (2 ^ w * n ^ w) * (h ^ (k - w) * h ^ w) :=
        Nat.mul_le_mul_right _ (choose_mul_pow_le_choose_sub hwk)
      _ = n.choose (k - w) * h ^ (k - w) * (2 * (n * h)) ^ w := by ring
  have hβ : ((k : ℝ) / (2 * (n * h))) ^ w * (n.choose k * h ^ k) ≤
      n.choose (k - w) * h ^ (k - w) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hk0 : k = 0 := by omega
      have hw0 : w = 0 := by omega
      subst hk0 hw0
      simp
    · have hpos : (0 : ℝ) < 2 * (n * h) := mul_pos two_pos
        (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hh))
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hpos w)]
      have h' := (Nat.cast_le (α := ℝ)).2 hnat
      push_cast at h'
      calc (k : ℝ) ^ w * (n.choose k * h ^ k) = n.choose k * k ^ w * h ^ k := by ring
        _ ≤ _ := h'
  have hβ0 : (0 : ℝ) ≤ ((k : ℝ) / (2 * (n * h))) ^ w := by positivity
  have hH : (0 : ℝ) < nDivisionHilbert n h k := by
    exact_mod_cast one_le_nDivisionHilbert n h k
  have hHle : (nDivisionHilbert n h k : ℝ) ≤ 2 * (n.choose k * h ^ k) := by
    exact_mod_cast nDivisionHilbert_le_two_mul hh hkn
  have hH' : (n.choose (k - w) : ℝ) * h ^ (k - w) ≤ nDivisionHilbert n h (k - w) := by
    exact_mod_cast choose_mul_pow_le_nDivisionHilbert (n := n) (h := h) (le_refl (k - w))
  have hH'H : (nDivisionHilbert n h (k - w) : ℝ) ≤ nDivisionHilbert n h k := by
    exact_mod_cast nDivisionHilbert_mono (n := n) (h := h) (Nat.sub_le k w)
  set β := ((k : ℝ) / (2 * (n * h))) ^ w
  set α := (nDivisionHilbert n h (k - w) : ℝ) / (2 * nDivisionHilbert n h k) with hα
  have hα0 : 0 ≤ 1 - α := by
    rw [sub_nonneg, hα, div_le_one₀ (mul_pos two_pos hH)]
    linarith
  have hαβ : β / 4 ≤ α := by
    rw [hα, div_le_div_iff₀ (by norm_num) (mul_pos two_pos hH)]
    calc β * (2 * nDivisionHilbert n h k) ≤ β * (2 * (2 * (n.choose k * h ^ k))) :=
          mul_le_mul_of_nonneg_left (by linarith) hβ0
      _ = 4 * (β * (n.choose k * h ^ k)) := by ring
      _ ≤ 4 * (n.choose (k - w) * h ^ (k - w)) := by linarith
      _ ≤ 4 * nDivisionHilbert n h (k - w) := by linarith
      _ = nDivisionHilbert n h (k - w) * 4 := by ring
  calc (nDivisionHilbert n h k : ℝ) * (1 - α) ^ r
      ≤ nDivisionHilbert n h k * Real.exp (-α) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα0 (Real.one_sub_le_exp_neg α) r) hH.le
    _ = nDivisionHilbert n h k * Real.exp (-(r * α)) := by
        rw [← Real.exp_natCast_mul, mul_neg]
    _ ≤ nDivisionHilbert n h k * Real.exp (-(r / 4 * β)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hH.le
        calc (r : ℝ) / 4 * β = r * (β / 4) := by ring
          _ ≤ r * α := mul_le_mul_of_nonneg_left hαβ (Nat.cast_nonneg r)
    _ ≤ 2 * (n.choose k * h ^ k) * Real.exp (-(r / 4 * β)) :=
        mul_le_mul_of_nonneg_right hHle (Real.exp_pos _).le
    _ = 2 * n.choose k * h ^ k * Real.exp (-(r / 4 * β)) := by ring

end Explicit

/-! ### The approximation -/

section Approximation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The dimension of `a B^{≤ j}_{F₀}`. -/
private noncomputable def nrank (a : (ι × κ → Bool) → ZMod 2) (j : ℕ) : ℕ :=
  finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) j).map
    (LinearMap.mulLeft (ZMod 2) (nDivisionIndicator ι κ * a)))

omit [Fintype ι] [Fintype κ] in
/-- **Multiplying by `1 + q` loses the multiples of `q`.** For `q` of degree at most `w ≤ k`,
`dim (b (1 + q) B^{≤k}) + dim (b q B^{≤k-w}) ≤ dim (b B^{≤k})`, since `b q B^{≤k-w}` lies in
`b B^{≤k}` and `(1 + q) q = 0`. -/
private theorem nrank_mul_one_add_add_nrank_mul_le [Finite ι] [Finite κ]
    (b : (ι × κ → Bool) → ZMod 2) {q : (ι × κ → Bool) → ZMod 2} {w k : ℕ}
    (hq : q ∈ lowDegree (ZMod 2) (ι × κ) w)
    (hwk : w ≤ k) : nrank (b * (1 + q)) k + nrank (b * q) (k - w) ≤ nrank b k := by
  unfold nrank
  rw [show nDivisionIndicator ι κ * (b * (1 + q)) = (1 + q) * (nDivisionIndicator ι κ * b) by
    ring, LinearMap.mulLeft_mul (R := ZMod 2) (a := 1 + q) (b := nDivisionIndicator ι κ * b),
    Submodule.map_comp, ← LinearMap.range_domRestrict]
  set U := (lowDegree (ZMod 2) (ι × κ) k).map
    (LinearMap.mulLeft (ZMod 2) (nDivisionIndicator ι κ * b))
  set Z := (lowDegree (ZMod 2) (ι × κ) (k - w)).map
    (LinearMap.mulLeft (ZMod 2) (nDivisionIndicator ι κ * (b * q)))
  have hZU : Z ≤ U := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hz
    refine Submodule.mem_map.2 ⟨q * f, ?_, ?_⟩
    · have h := mul_mem_lowDegree hq hf
      rwa [Nat.add_sub_cancel' hwk] at h
    · simp only [LinearMap.mulLeft_apply]
      ring
  have hZker : Z.comap U.subtype ≤
      LinearMap.ker ((LinearMap.mulLeft (ZMod 2) (1 + q)).domRestrict U) := by
    intro z hz
    obtain ⟨f, -, hfz⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, LinearMap.mulLeft_apply]
    rw [Submodule.subtype_apply] at hfz
    rw [← hfz, LinearMap.mulLeft_apply]
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
    linear_combination (nDivisionIndicator ι κ x * b x * f x) * zmod_two_one_add_mul_self (q x)
  have hdim := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.mulLeft (ZMod 2) (1 + q)).domRestrict U)
  have hZ : finrank (ZMod 2) Z ≤
      finrank (ZMod 2) (LinearMap.ker ((LinearMap.mulLeft (ZMod 2) (1 + q)).domRestrict U)) :=
    (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hZU)).symm.le.trans
      (Submodule.finrank_mono hZker)
  omega

/-- **Claim 4.12** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], with the ratio cleared:
if `b T = 0` for `T = ∏ j, g j`, some combination `q` of the functions `1 + g j` gives
`dim (b (1 + q) B^{≤k}) ≤ (1 - H(k - w) / (2 H(k))) dim (b B^{≤k})`. -/
private theorem exists_step {J : Type*} [Fintype J] {g : J → (ι × κ → Bool) → ZMod 2} {w k : ℕ}
    (hg : ∀ j, g j ∈ lowDegree (ZMod 2) (ι × κ) w) (hwk : w ≤ k)
    {b : (ι × κ → Bool) → ZMod 2} (hb : b * ∏ j, g j = 0) :
    ∃ c : J → ZMod 2,
      2 * nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k * nrank (b * (1 + combo g c)) k +
          nDivisionHilbert (Fintype.card ι) (Fintype.card κ) (k - w) * nrank b k ≤
        2 * nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k * nrank b k := by
  obtain ⟨c, hc⟩ := exists_le_two_mul_finrank_map_mulLeft
    ((lowDegree (ZMod 2) (ι × κ) (k - w)).map
      (LinearMap.mulLeft (ZMod 2) (nDivisionIndicator ι κ * b))) g (by
    rintro _ ⟨f, -, rfl⟩ x hx
    have hbx : b x ≠ 0 := fun h => hx (by simp [h])
    have h := congrFun hb x
    rw [Pi.mul_apply, Finset.prod_apply, Pi.zero_apply] at h
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left hbx)
    exact ⟨j, hj⟩)
  refine ⟨c, ?_⟩
  have hq : combo g c ∈ lowDegree (ZMod 2) (ι × κ) w :=
    Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (add_mem (one_mem_lowDegree w) (hg j))
  have hdec := nrank_mul_one_add_add_nrank_mul_le b hq hwk
  have hmono := finrank_map_mulLeft_mul_nDivisionHilbert_le b (Nat.sub_le k w)
  have hc' : nrank b (k - w) ≤ 2 * nrank (b * combo g c) (k - w) := by
    unfold nrank
    rwa [show nDivisionIndicator ι κ * (b * combo g c) =
      combo g c * (nDivisionIndicator ι κ * b) by ring,
      LinearMap.mulLeft_mul (R := ZMod 2) (a := combo g c) (b := nDivisionIndicator ι κ * b),
      Submodule.map_comp]
  change nrank b k * _ ≤ nrank b (k - w) * _ at hmono
  have h1 := Nat.mul_le_mul_left (2 * nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k) hdec
  have h2 := Nat.mul_le_mul_left (nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k) hc'
  nlinarith

/-- Lemma 4.9 with the bound in `ℕ`: `(2 H(k))^r dim ((T + a) B^{≤k}) ≤ (2 H(k) - H(k - w))^r H(k)`.
-/
private theorem exists_approximation_nat {J : Type*} [Fintype J]
    {g : J → (ι × κ → Bool) → ZMod 2} {w k : ℕ} (hg : ∀ j, g j ∈ lowDegree (ZMod 2) (ι × κ) w)
    (hwk : w ≤ k) (r : ℕ) :
    ∃ q : Fin r → (ι × κ → Bool) → ZMod 2,
      (∀ l, q l ∈ span (ZMod 2) (Set.range fun j => 1 + g j)) ∧
      (∏ l, (1 + q l)) ∈ lowDegree (ZMod 2) (ι × κ) (r * w) ∧
      (∏ l, (1 + q l)) * ∏ j, g j = ∏ j, g j ∧
      (2 * nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k) ^ r *
          nrank (∏ j, g j + ∏ l, (1 + q l)) k ≤
        (2 * nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k -
          nDivisionHilbert (Fintype.card ι) (Fintype.card κ) (k - w)) ^ r *
          nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k := by
  set T := ∏ j, g j with hT
  set H := nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k with hH
  set H' := nDivisionHilbert (Fintype.card ι) (Fintype.card κ) (k - w) with hH'
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun l => l.elim0, ?_, by simp, ?_⟩
    · simpa using one_mem_lowDegree (R := ZMod 2) (ι := ι × κ) 0
    · simp only [pow_zero, one_mul, Fin.prod_univ_zero]
      rw [hH, ← finrank_map_mulLeft_nDivisionIndicator, nrank,
        mul_comm (nDivisionIndicator ι κ),
        LinearMap.mulLeft_mul (R := ZMod 2) (a := T + 1) (b := nDivisionIndicator ι κ),
        Submodule.map_comp]
      exact Submodule.finrank_map_le _ _
  | succ r ih =>
    obtain ⟨q, hqW, hqdeg, hqT, hqr⟩ := ih
    set a := ∏ l, (1 + q l) with ha
    have hTT : T * T = T := funext fun x => zmod_two_mul_self (T x)
    have hbT : (T + a) * T = 0 := by
      rw [add_mul, hTT, hqT]
      exact funext fun x => zmod_two_add_self (T x)
    obtain ⟨c, hc⟩ := exists_step hg hwk hbT
    have hTq : T * combo g c = 0 := prod_mul_eq_zero_of_mem_span (combo_mem_span g c)
    have hq₀ : 1 + combo g c ∈ lowDegree (ZMod 2) (ι × κ) w :=
      add_mem (one_mem_lowDegree w) (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (add_mem (one_mem_lowDegree w) (hg j)))
    have hprod : ∏ l, (1 + (Fin.cons (combo g c) q : Fin (r + 1) → _) l) =
        (1 + combo g c) * a := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl
    refine ⟨Fin.cons (combo g c) q, fun l => ?_, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) l
      · simpa only [Fin.cons_zero] using combo_mem_span g c
      · simpa only [Fin.cons_succ] using hqW l
    · rw [hprod, Nat.succ_mul, Nat.add_comm (r * w) w]
      exact mul_mem_lowDegree hq₀ hqdeg
    · rw [hprod, mul_assoc, hqT, add_mul, one_mul, mul_comm (combo g c), hTq, add_zero]
    · rw [hprod, show T + (1 + combo g c) * a = (T + a) * (1 + combo g c) by
        linear_combination -hTq]
      have h3 : 2 * H * nrank ((T + a) * (1 + combo g c)) k ≤ (2 * H - H') * nrank (T + a) k := by
        rw [Nat.sub_mul]
        exact Nat.le_sub_of_add_le hc
      set D := 2 * H - H'
      calc (2 * H) ^ (r + 1) * nrank ((T + a) * (1 + combo g c)) k
          = (2 * H) ^ r * (2 * H * nrank ((T + a) * (1 + combo g c)) k) := by ring
        _ ≤ (2 * H) ^ r * (D * nrank (T + a) k) := Nat.mul_le_mul_left _ h3
        _ = D * ((2 * H) ^ r * nrank (T + a) k) := by ring
        _ ≤ D * (D ^ r * H) := Nat.mul_le_mul_left _ hqr
        _ = D ^ (r + 1) * H := by ring

/-- **Lemma 4.9** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], the approximation of a
product, general form. Let `T = ∏ j, g j` be a product of functions of degree at most `w ≤ k` on the
cube of the variables `ι × κ`. There are `q 1, …, q r` in the span of the functions `1 + g j` such
that `a = ∏ l, (1 + q l)` has degree at most `r w` and `a T = T`, and the error `T + a` has
`dim ((T + a) B^{≤k}_{F₀}) ≤ H(k) (1 - H(k - w) / (2 H(k)))^r`. Here `B^{≤k}_{F₀}` is the space
of functions of degree at most `k` on the points of the `n`-division with parts `{i} × κ`, and
`H(j) = ∑_{i ≤ j} C(n, i) h^i` for `n = |ι|`, `h = |κ|`. -/
theorem exists_approximation {J : Type*} [Fintype J] (g : J → (ι × κ → Bool) → ZMod 2)
    {w k : ℕ} (hg : ∀ j, g j ∈ lowDegree (ZMod 2) (ι × κ) w) (hwk : w ≤ k) (r : ℕ) :
    ∃ q : Fin r → (ι × κ → Bool) → ZMod 2,
      (∀ l, q l ∈ span (ZMod 2) (Set.range fun j => 1 + g j)) ∧
      (∏ l, (1 + q l)) ∈ lowDegree (ZMod 2) (ι × κ) (r * w) ∧
      (∏ l, (1 + q l)) * ∏ j, g j = ∏ j, g j ∧
      (finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) k).map (LinearMap.mulLeft (ZMod 2)
          (nDivisionIndicator ι κ * (∏ j, g j + ∏ l, (1 + q l))))) : ℝ) ≤
        nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k *
          (1 - nDivisionHilbert (Fintype.card ι) (Fintype.card κ) (k - w) /
            (2 * nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k)) ^ r := by
  obtain ⟨q, h1, h2, h3, h4⟩ := exists_approximation_nat hg hwk r
  refine ⟨q, h1, h2, h3, ?_⟩
  set H := nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k
  set H' := nDivisionHilbert (Fintype.card ι) (Fintype.card κ) (k - w)
  have hH : (0 : ℝ) < H := by exact_mod_cast one_le_nDivisionHilbert _ _ _
  have hH'H : H' ≤ 2 * H := (nDivisionHilbert_mono (Nat.sub_le k w)).trans (by omega)
  have h2H : (2 * H : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hH.ne'
  have key : (1 - (H' : ℝ) / (2 * H)) = ((2 * H - H' : ℕ) : ℝ) / (2 * H) := by
    rw [Nat.cast_sub hH'H, Nat.cast_mul, Nat.cast_ofNat, eq_div_iff h2H, sub_mul, one_mul,
      div_mul_cancel₀ _ h2H]
  have h4c := h4
  unfold nrank at h4c
  rw [Nat.mul_comm ((2 * H) ^ r), Nat.mul_comm ((2 * H - H') ^ r)] at h4c
  rw [key, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (mul_pos two_pos hH) r)]
  exact_mod_cast h4c

end Approximation


/-- **Lemma 4.9** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], explicit form. With the
notation of `Cslib.Logic.PL.PC.exists_approximation`, if `2 w ≤ k`, `3 k ≤ n` and `h ≥ 1`, the
error has `dim ((T + a) B^{≤k}_{F₀}) ≤ 2 C(n, k) h^k exp (-(r / 4) (k / (2 N))^w)` for `N = n h`.
-/
theorem exists_approximation_exp {ι κ : Type*} [Fintype ι] [Fintype κ] {J : Type*} [Fintype J]
    (g : J → (ι × κ → Bool) → ZMod 2) {w k : ℕ} (hg : ∀ j, g j ∈ lowDegree (ZMod 2) (ι × κ) w)
    (hwk : 2 * w ≤ k) (hkn : 3 * k ≤ Fintype.card ι) (hκ : 0 < Fintype.card κ) (r : ℕ) :
    ∃ q : Fin r → (ι × κ → Bool) → ZMod 2,
      (∀ l, q l ∈ span (ZMod 2) (Set.range fun j => 1 + g j)) ∧
      (∏ l, (1 + q l)) ∈ lowDegree (ZMod 2) (ι × κ) (r * w) ∧
      (∏ l, (1 + q l)) * ∏ j, g j = ∏ j, g j ∧
      (finrank (ZMod 2) ((lowDegree (ZMod 2) (ι × κ) k).map (LinearMap.mulLeft (ZMod 2)
          (nDivisionIndicator ι κ * (∏ j, g j + ∏ l, (1 + q l))))) : ℝ) ≤
        2 * (Fintype.card ι).choose k * Fintype.card κ ^ k *
          Real.exp (-(r / 4 * (k / (2 * (Fintype.card ι * Fintype.card κ))) ^ w)) := by
  obtain ⟨q, h1, h2, h3, h4⟩ := exists_approximation (k := k) g hg (by omega) r
  exact ⟨q, h1, h2, h3, h4.trans (nDivisionHilbert_mul_one_sub_pow_le hκ hwk hkn r)⟩

end Cslib.Logic.PL.PC
