/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Approximation
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.ACC0.PrimePower
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePhase
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Razborov–Smolensky correlation and exponential size bounds for Majority across all primes

This module upgrades `majority_notMem_AC0Mod` (which established worst-case non-membership
`majority ∉ AC0Mod p` via two separate arguments for `p = 2` and odd `p`) into a single unified
algebraic proof valid simultaneously over **every field `F`** and **every prime `p` (including
`p = 2`)** [Razborov1987], [Smolensky1987]:

1. **Field-independent low-degree polynomial vs. Majority bound:** For any field `F`, any `n, D`,
   and any `Q ∈ lowDegree F (Fin n) D`, interpolating on strings of weight `≤ n / 2`
   (`BitString.exists_mem_lowDegree_forall_weight_le_eq`) and their bitwise complements shows every
   function on `G := {x | Q x = bitVal F (majority n x)}` agrees with a function of degree at most
   `n / 2 + D`. Dimension counting (`BitString.card_le_of_forall_exists_agree`) yields
   `#G ≤ #{S | #S ≤ n / 2 + D}` (`card_agree_majority_le_of_mem_lowDegree`),
   `2 * #G ≤ 2 ^ n + 2 * (D + 1) * n.choose (n / 2)`
   (`card_agree_majority_le_half_add_middle_of_mem_lowDegree`), and
   `#G / 2 ^ n ≤ 1 / 2 + (D + 1) / √(n + 1)` (`real_agree_majority_le_of_mem_lowDegree`).
2. **Two-sided `AC⁰[p]` inapproximability & `±1` correlation bounds (all primes `p`, including
   `p = 2`):** Combining the polynomial bound on `Q` and `1 - Q` with Smolensky's approximation
   theorem (`exists_lowDegree_approx`) over `ZMod p` yields two-sided agreement and Fourier
   correlation bounds `|agree - 1/2| ≤ (((p - 1) ℓ)^d + 1) / √(n + 1) + s / 2 ^ ℓ`
   (`abs_agree_majority_sub_half_le_of_ac0Mod`, `abs_expect_signVal_mul_majority_le_of_ac0Mod`),
   the parameter-free `1/2 ± O_p((log(s · n))^d / √n)` ceiling
   (`abs_agree_majority_sub_half_le_log_of_ac0Mod`), and the prime-power `AC⁰[p^k]` extension
   (`abs_agree_majority_sub_half_le_of_ac0Mod_primePow`) via
   `exists_modGate_prime_simulation_primePow`.
3. **Exponential `2^{Ω_p(n^{1/(2d)})}` size lower bounds:** Both the finite tradeoff
   `δ * 2 ^ ℓ ≤ 10 * C.size` for `(6 + δ) / 10`-approximators
   (`margin_mul_two_pow_le_size_of_approx_majority_ac0Mod`, recovering `2 ^ ℓ ≤ 10 * C.size` at
   `δ = 1` and `2 * 2 ^ ℓ ≤ 5 * C.size` for exact circuits at `δ = 4`) and the explicit `n`-only
   exponential bound `δ * 2 ^ ((n + 1)^(1 / (2d)) / (20 (p - 1)) - 1) ≤ 10 * C.size`
   (`exp_size_lb_approx_majority_ac0Mod`).

## Main results

* `Cslib.Circuits.Boolean.Smolensky.expect_signVal_eq_two_mul_agree_sub_half`,
  `Cslib.Circuits.Boolean.Smolensky.abs_agree_sub_half_le_of_ac0Mod_of_lowDegree`,
  `Cslib.Circuits.Boolean.Smolensky.abs_agree_sub_half_le_of_ac0Mod_primePow_of_lowDegree`: shared
  `±1` correlation conversion and generic `AC⁰[p]` / `AC⁰[p^k]` low-degree agreement transfer.
* `Cslib.Circuits.Boolean.Smolensky.card_agree_majority_le_of_mem_lowDegree`,
  `Cslib.Circuits.Boolean.Smolensky.card_agree_majority_le_half_add_middle_of_mem_lowDegree`,
  `Cslib.Circuits.Boolean.Smolensky.real_agree_majority_le_of_mem_lowDegree`: field-independent
  agreement ceilings for low-degree functions against `majority n`.
* `Cslib.Circuits.Boolean.Smolensky.abs_agree_majority_sub_half_le_of_ac0Mod`,
  `Cslib.Circuits.Boolean.Smolensky.abs_expect_signVal_mul_majority_le_of_ac0Mod`,
  `Cslib.Circuits.Boolean.Smolensky.abs_agree_majority_sub_half_le_log_of_ac0Mod`: two-sided
  inapproximability and `±1` correlation bounds for `AC⁰[p]` against `majority n` across all primes
  `p` (including `p = 2`).
* `Cslib.Circuits.Boolean.Smolensky.margin_mul_two_pow_le_size_of_approx_majority_ac0Mod`,
  `Cslib.Circuits.Boolean.Smolensky.exp_size_lb_approx_majority_ac0Mod`: finite and explicit
  `2^{Ω_p(n^{1/(2d)})}` size lower bounds for `AC⁰[p]` circuits approximating or computing
  `majority n`.
* `Cslib.Circuits.Boolean.Smolensky.abs_agree_majority_sub_half_le_of_ac0Mod_primePow`: two-sided
  inapproximability of `majority n` for prime-power `AC⁰[p^k]` circuits.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset BitString
open scoped BigOperators

/-! ### 1. Field-independent low-degree agreement bounds against `majority n` -/

private theorem exists_lowDegree_agree_on_majority {F : Type*} [Field F] {n D : ℕ}
    {Q : BitString n → F} (hQ : Q ∈ lowDegree F (Fin n) D) (G : Finset (BitString n))
    (hG : ∀ x ∈ G, Q x = bitVal F (majority n x)) (f : BitString n → F) :
    ∃ P ∈ lowDegree F (Fin n) (n / 2 + D), ∀ x ∈ G, P x = f x := by
  obtain ⟨P₀, hP₀, hP₀f⟩ := exists_mem_lowDegree_forall_weight_le_eq (n / 2) f
  obtain ⟨R', hR', hR'f⟩ := exists_mem_lowDegree_forall_weight_le_eq (n / 2)
    fun y => f (fun i => !y i) - P₀ (fun i => !y i)
  let R : BitString n → F := fun x => R' (fun i => !x i)
  have hR : R ∈ lowDegree F (Fin n) (n / 2) := comp_not_mem_lowDegree hR'
  have hQR : Q * R ∈ lowDegree F (Fin n) (n / 2 + D) := by
    rw [Nat.add_comm]
    exact mul_mem_lowDegree hQ hR
  refine ⟨P₀ + Q * R, Submodule.add_mem _ (lowDegree_mono (Nat.le_add_right _ _) hP₀) hQR,
    fun x hx => ?_⟩
  simp only [Pi.add_apply, Pi.mul_apply, hG x hx]
  cases hmaj : majority n x
  · have hlt : weight x < (n + 1) / 2 := by
      have := (majority_eq_true_iff (n := n) (x := x)).not.1 (by simp [hmaj])
      omega
    simp only [bitVal_false, zero_mul, add_zero]
    exact hP₀f x (by omega)
  · have hge : (n + 1) / 2 ≤ weight x := (majority_eq_true_iff (n := n) (x := x)).1 hmaj
    have hwnot : weight (fun i => !x i) ≤ n / 2 := by
      rw [weight_not, Fintype.card_fin]
      omega
    simp only [bitVal_true, one_mul, R, hR'f _ hwnot, Bool.not_not]
    ring

/-- **Field-independent low-degree agreement bound against Majority**: over any field `F`
(regardless of characteristic, including `ZMod 2`), a function `Q` of degree at most `D` agrees
with `bitVal F (majority n ·)` on at most `#{S : Finset (Fin n) | #S ≤ n / 2 + D}` inputs
[Razborov1987], [Smolensky1987]. -/
theorem card_agree_majority_le_of_mem_lowDegree {F : Type*} [Field F] [DecidableEq F] {n D : ℕ}
    {Q : BitString n → F} (hQ : Q ∈ lowDegree F (Fin n) D) :
    #{x : BitString n | Q x = bitVal F (majority n x)} ≤
      #{S : Finset (Fin n) | #S ≤ n / 2 + D} :=
  card_le_of_forall_exists_agree (F := F)
    ({x : BitString n | Q x = bitVal F (majority n x)})
    (exists_lowDegree_agree_on_majority hQ _ fun _ hx => (mem_filter.1 hx).2)

private theorem two_mul_card_filter_card_le_le (n D : ℕ) :
    2 * #{S : Finset (Fin n) | #S ≤ n / 2 + D} ≤ 2 ^ n + 2 * (D + 1) * n.choose (n / 2) := by
  set A := univ.filter fun S : Finset (Fin n) => 2 * #S < n
  set M := univ.filter fun S : Finset (Fin n) => n ≤ 2 * #S ∧ #S ≤ n / 2 + D
  have hsub : (univ.filter fun S : Finset (Fin n) => #S ≤ n / 2 + D) ⊆ A ∪ M := fun S hS => by
    simp only [A, M, mem_union, mem_filter, mem_univ, true_and] at hS ⊢
    omega
  have hcard : #{S : Finset (Fin n) | #S ≤ n / 2 + D} ≤ #A + #M :=
    (card_le_card hsub).trans (card_union_le A M)
  have hA : 2 * #A ≤ 2 ^ n := two_mul_card_small_le n
  have hM : #M ≤ (D + 1) * n.choose (n / 2) := card_middle_le n D
  linarith

/-- **Combinatorial half-plus-middle agreement bound**: over any field `F`, a function `Q` of degree
at most `D` agrees with `bitVal F (majority n ·)` on at most
`2 ^ (n - 1) + (D + 1) * C(n, ⌊n / 2⌋)` inputs. -/
theorem card_agree_majority_le_half_add_middle_of_mem_lowDegree {F : Type*} [Field F]
    [DecidableEq F] {n D : ℕ} {Q : BitString n → F} (hQ : Q ∈ lowDegree F (Fin n) D) :
    2 * #{x : BitString n | Q x = bitVal F (majority n x)} ≤
      2 ^ n + 2 * (D + 1) * n.choose (n / 2) :=
  (Nat.mul_le_mul_left 2 (card_agree_majority_le_of_mem_lowDegree hQ)).trans
    (two_mul_card_filter_card_le_le n D)

private theorem choose_half_div_two_pow_le (n : ℕ) :
    (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n ≤ 1 / Real.sqrt (n + 1) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hspos : (0 : ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ h2pos hspos, one_mul]
  have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt (n + 1)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
    have hnat : (n.choose (n / 2) : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ (4 : ℝ) ^ n := by
      exact_mod_cast choose_half_sq_mul_le n
    simpa [show ((2 : ℝ) ^ 2) = 4 by norm_num] using hnat
  nlinarith [mul_nonneg (Nat.cast_nonneg (n.choose (n / 2))) hspos.le, h2pos]

private theorem real_card_filter_card_le_div_le (n D : ℕ) :
    (#{S : Finset (Fin n) | #S ≤ n / 2 + D} : ℝ) / (2 : ℝ) ^ n ≤
      1 / 2 + (D + 1 : ℝ) / Real.sqrt (n + 1) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnat : 2 * (#{S : Finset (Fin n) | #S ≤ n / 2 + D} : ℝ) ≤
      (2 : ℝ) ^ n + 2 * ((D : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
    exact_mod_cast two_mul_card_filter_card_le_le n D
  have hch := choose_half_div_two_pow_le n
  have hdiv : (#{S : Finset (Fin n) | #S ≤ n / 2 + D} : ℝ) / (2 : ℝ) ^ n ≤
      1 / 2 + ((D : ℝ) + 1) * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) := by
    rw [div_le_iff₀ h2pos]
    field_simp at hnat ⊢
    linarith
  have hmul : ((D : ℝ) + 1) * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) ≤
      ((D : ℝ) + 1) / Real.sqrt (n + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hch (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1)
    rwa [mul_one_div] at h1
  linarith

/-- **Analytic polynomial-vs-Majority agreement ceiling**: over any field `F`, a function `Q` of
degree at most `D` agrees with `bitVal F (majority n ·)` on at most a
`1 / 2 + (D + 1) / √(n + 1)` fraction of `{0, 1} ^ n`. -/
theorem real_agree_majority_le_of_mem_lowDegree {F : Type*} [Field F] [DecidableEq F] {n D : ℕ}
    {Q : BitString n → F} (hQ : Q ∈ lowDegree F (Fin n) D) :
    (#{x : BitString n | Q x = bitVal F (majority n x)} : ℝ) / 2 ^ n ≤
      1 / 2 + (D + 1 : ℝ) / Real.sqrt (n + 1) :=
  (div_le_div_of_nonneg_right (by exact_mod_cast card_agree_majority_le_of_mem_lowDegree hQ)
    (by positivity)).trans (real_card_filter_card_le_div_le n D)

/-! ### 2. Shared correlation conversion and generic `AC⁰[p]` / `AC⁰[p^k]` transfer -/

/-- Express the `±1` correlation `𝔼 x, signVal (f x) * signVal (g x)` in terms of the agreement
fraction `#{x | f x = g x} / 2 ^ n`. -/
theorem expect_signVal_eq_two_mul_agree_sub_half {n : ℕ} (f g : BitString n → Bool) :
    (𝔼 x : BitString n, signVal (f x) * signVal (g x)) =
      2 * ((#{x : BitString n | f x = g x} : ℝ) / (2 : ℝ) ^ n - 1 / 2) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum : (#{x : BitString n | f x = g x} : ℝ) + (hammingDist f g : ℝ) = (2 : ℝ) ^ n := by
    change (#{x : BitString n | f x = g x} : ℝ) +
      (#{x : BitString n | f x ≠ g x} : ℝ) = (2 : ℝ) ^ n
    exact_mod_cast (card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      (fun x => f x = g x)).trans (by simp)
  rw [expect_signVal_mul_signVal, Fintype.card_fin]
  have hhd : (hammingDist f g : ℝ) = (2 : ℝ) ^ n - (#{x : BitString n | f x = g x} : ℝ) := by
    linarith
  rw [hhd]
  field_simp [h2pos.ne']
  ring

/-- **Generic two-sided `AC⁰[p]` inapproximability from a low-degree polynomial bound**: if every
function of degree at most `((p - 1) * ℓ) ^ C.depth` over `ZMod p` agrees with
`bitVal (ZMod p) (target ·)` on at most a `1 / 2 + ε` fraction of inputs, then the agreement
fraction of `C` with `target` lies within `ε + C.size / 2 ^ ℓ` of `1 / 2`. -/
theorem abs_agree_sub_half_le_of_ac0Mod_of_lowDegree {p n ℓ : ℕ} [Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (C : Circuit Unbounded.extSignature n 1) (target : BitString n → Bool) {ε : ℝ}
    (hpoly : ∀ Q ∈ lowDegree (ZMod p) (Fin n) (((p - 1) * ℓ) ^ C.depth),
      (#{x : BitString n | Q x = bitVal (ZMod p) (target x)} : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 + ε) :
    |(#{x : BitString n |
        C.eval (Unbounded.extInterpretation (modGate p)) x 0 = target x} : ℝ) / (2 : ℝ) ^ n -
        1 / 2| ≤
      ε + (C.size : ℝ) / (2 : ℝ) ^ ℓ := by
  obtain ⟨Q, hQ, herr⟩ := exists_lowDegree_approx (R := ZMod p) (p := p) hℓ C
  set f : BitString n → Bool := fun x => C.eval (Unbounded.extInterpretation (modGate p)) x 0
  set E := univ.filter fun x : BitString n => Q x ≠ bitVal (ZMod p) (f x)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hEdiv : (#E : ℝ) / (2 : ℝ) ^ n ≤ (C.size : ℝ) / (2 : ℝ) ^ ℓ := by
    rw [div_le_div_iff₀ h2pos (by positivity)]
    exact_mod_cast herr
  have hbound : ∀ (P : BitString n → ZMod p)
      (_hP : P ∈ lowDegree (ZMod p) (Fin n) (((p - 1) * ℓ) ^ C.depth))
      (S : Finset (BitString n)),
      S ⊆ (univ.filter fun x : BitString n => P x = bitVal (ZMod p) (target x)) ∪ E →
      (#S : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 + ε + (C.size : ℝ) / (2 : ℝ) ^ ℓ := by
    intro P hP S hS
    set G := univ.filter fun x : BitString n => P x = bitVal (ZMod p) (target x)
    have hcard : (#S : ℝ) ≤ (#G : ℝ) + (#E : ℝ) := by
      exact_mod_cast (card_le_card hS).trans (card_union_le G E)
    have hdiv : (#S : ℝ) / (2 : ℝ) ^ n ≤ (#G : ℝ) / (2 : ℝ) ^ n + (#E : ℝ) / (2 : ℝ) ^ n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hcard h2pos.le
    linarith [hpoly P hP]
  have hupper := hbound Q hQ {x : BitString n | f x = target x} fun x hx => by
    by_cases hE : x ∈ E
    · exact mem_union_right _ hE
    · refine mem_union_left E (mem_filter.2 ⟨mem_univ x, ?_⟩)
      simp only [E, mem_filter, mem_univ, true_and, not_not] at hE
      rw [hE, (mem_filter.1 hx).2]
  have hlower := hbound (1 - Q) (one_sub_mem_lowDegree hQ)
    {x : BitString n | f x ≠ target x} fun x hx => by
    by_cases hE : x ∈ E
    · exact mem_union_right _ hE
    · refine mem_union_left E (mem_filter.2 ⟨mem_univ x, ?_⟩)
      simp only [E, mem_filter, mem_univ, true_and, not_not] at hE
      have hnot : f x = !target x := by
        have hne := (mem_filter.1 hx).2
        cases h1 : f x <;> cases h2 : target x <;> simp_all
      simp only [Pi.sub_apply, Pi.one_apply, hE, hnot, bitVal_not, sub_sub_cancel]
  have hsum : (#{x : BitString n | f x = target x} : ℝ) +
      (#{x : BitString n | f x ≠ target x} : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast (card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      (fun x => f x = target x)).trans (by simp)
  have hadd_one : (#{x : BitString n | f x = target x} : ℝ) / (2 : ℝ) ^ n +
      (#{x : BitString n | f x ≠ target x} : ℝ) / (2 : ℝ) ^ n = 1 := by
    rw [← add_div, hsum, div_self h2pos.ne']
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Generic prime-power `AC⁰[p^k]` inapproximability transfer**: given a monotone low-degree
agreement ceiling `ε` over `ZMod p`, simulating `MOD_{p^k}` gates in `AC⁰[p]` via
`exists_modGate_prime_simulation_primePow` bounds the agreement fraction of any `AC⁰[p^k]`
circuit `C` with `target`. -/
theorem abs_agree_sub_half_le_of_ac0Mod_primePow_of_lowDegree {p k n ℓ : ℕ} [Fact p.Prime]
    (hℓ : 1 ≤ ℓ) (C : Circuit Unbounded.extSignature n 1) (target : BitString n → Bool)
    {ε : ℕ → ℝ} (hε : Monotone ε)
    (hpoly : ∀ (D : ℕ) (Q : BitString n → ZMod p), Q ∈ lowDegree (ZMod p) (Fin n) D →
      (#{x : BitString n | Q x = bitVal (ZMod p) (target x)} : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 + ε D) :
    |(#{x : BitString n |
        C.eval (Unbounded.extInterpretation (modGate (p ^ k))) x 0 = target x} : ℝ) /
        (2 : ℝ) ^ n - 1 / 2| ≤
      ε (((p - 1) * ℓ) ^ (3 * C.depth)) +
        ((C.size * (1 + k + k * (p ^ k * (n + C.size) + 1) ^ (p ^ k)) : ℕ) : ℝ) / (2 : ℝ) ^ ℓ := by
  have hp : p.Prime := Fact.out
  obtain ⟨D, hDe, hDs, hDd⟩ := exists_modGate_prime_simulation_primePow p k C
  have hfilt : (univ.filter fun x : BitString n =>
      C.eval (Unbounded.extInterpretation (modGate (p ^ k))) x 0 = target x) =
      univ.filter fun x : BitString n =>
        D.eval (Unbounded.extInterpretation (modGate p)) x 0 = target x := by
    ext x; simp only [mem_filter, mem_univ, true_and, hDe]
  rw [hfilt]
  refine (abs_agree_sub_half_le_of_ac0Mod_of_lowDegree (p := p) hℓ D target (hpoly _)).trans ?_
  have hbase : 1 ≤ (p - 1) * ℓ :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hp.two_le; omega) (by omega))
  have h1 : ε (((p - 1) * ℓ) ^ D.depth) ≤ ε (((p - 1) * ℓ) ^ (3 * C.depth)) :=
    hε (Nat.pow_le_pow_right hbase hDd)
  have h2 : (D.size : ℝ) / (2 : ℝ) ^ ℓ ≤
      ((C.size * (1 + k + k * (p ^ k * (n + C.size) + 1) ^ (p ^ k)) : ℕ) : ℝ) / (2 : ℝ) ^ ℓ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hDs) (by positivity)
  linarith

/-! ### 3. Two-sided `AC⁰[p]` inapproximability and `±1` correlation bounds for Majority -/

/-- **Razborov–Smolensky two-sided `AC⁰[p]` inapproximability of Majority (all primes `p`,
including `p = 2`)**: for every prime `p`, every `ℓ ≥ 1`, and every `AC⁰[p]` circuit `C`, the
agreement fraction of `C` with `majority n` lies within
`(((p - 1) * ℓ) ^ C.depth + 1) / √(n + 1) + C.size / 2 ^ ℓ` of `1 / 2` [Razborov1987],
[Smolensky1987]. -/
theorem abs_agree_majority_sub_half_le_of_ac0Mod {p n ℓ : ℕ} [Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (C : Circuit Unbounded.extSignature n 1) :
    |(#{x : BitString n |
        C.eval (Unbounded.extInterpretation (modGate p)) x 0 = majority n x} : ℝ) / 2 ^ n -
        1 / 2| ≤
      ((((p - 1) * ℓ) ^ C.depth + 1 : ℕ) : ℝ) / Real.sqrt (n + 1) + (C.size : ℝ) / 2 ^ ℓ :=
  abs_agree_sub_half_le_of_ac0Mod_of_lowDegree hℓ C (majority n) fun _ hQ => by
    simpa only [Nat.cast_add, Nat.cast_one] using real_agree_majority_le_of_mem_lowDegree hQ

/-- **Razborov–Smolensky `±1` correlation bound against Majority (all primes `p`, including
`p = 2`)**: for every prime `p`, `ℓ ≥ 1`, and `AC⁰[p]` circuit `C`,
`|𝔼 x, signVal (C x) * signVal (majority n x)| ≤ 2 * ((((p - 1) ℓ)^d + 1)/√(n + 1) + s / 2 ^ ℓ)`.
-/
theorem abs_expect_signVal_mul_majority_le_of_ac0Mod {p n ℓ : ℕ} [Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (C : Circuit Unbounded.extSignature n 1) :
    |𝔼 x, signVal (C.eval (Unbounded.extInterpretation (modGate p)) x 0) *
        signVal (majority n x)| ≤
      2 * (((((p - 1) * ℓ) ^ C.depth + 1 : ℕ) : ℝ) / Real.sqrt (n + 1) + (C.size : ℝ) / 2 ^ ℓ) := by
  rw [expect_signVal_eq_two_mul_agree_sub_half, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_agree_majority_sub_half_le_of_ac0Mod hℓ C) (by positivity)

/-- **Parameter-free `1/2 ± O_p((log(s · n))^d / √n)` inapproximability of Majority in `AC⁰[p]`**
across all primes `p` (including `p = 2`), choosing `ℓ = ⌊log₂(s · (n + 1))⌋ + 1`. -/
theorem abs_agree_majority_sub_half_le_log_of_ac0Mod {p n : ℕ} [Fact p.Prime]
    (C : Circuit Unbounded.extSignature n 1) :
    |(#{x : BitString n |
        C.eval (Unbounded.extInterpretation (modGate p)) x 0 = majority n x} : ℝ) / 2 ^ n - 1 / 2| ≤
      ((((p - 1) * (Nat.log 2 (C.size * (n + 1)) + 1)) ^ C.depth + 2 : ℕ) : ℝ) /
        Real.sqrt (n + 1) := by
  let ℓ := Nat.log 2 (C.size * (n + 1)) + 1
  have hspos : (0 : ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
  have hsqrt_le : Real.sqrt (n + 1) ≤ (n : ℝ) + 1 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), hspos,
      Nat.cast_nonneg (α := ℝ) n]
  have herr_le : (C.size : ℝ) / (2 : ℝ) ^ ℓ ≤ 1 / Real.sqrt (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hspos, one_mul]
    have hcast : (C.size : ℝ) * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ℓ := by
      exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two (C.size * (n + 1))).le
    exact (mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg C.size)).trans hcast
  refine (abs_agree_majority_sub_half_le_of_ac0Mod (p := p) (ℓ := ℓ) (Nat.succ_pos _) C).trans ?_
  have hsplit : ((((p - 1) * ℓ) ^ C.depth + 2 : ℕ) : ℝ) / Real.sqrt (n + 1) =
      ((((p - 1) * ℓ) ^ C.depth + 1 : ℕ) : ℝ) / Real.sqrt (n + 1) + 1 / Real.sqrt (n + 1) := by
    rw [← add_div]; congr 1; push_cast; ring
  rw [hsplit]
  linarith

/-! ### 4. Exponential `2^{Ω_p(n^{1/(2d)})}` size lower bounds for `AC⁰[p]` -/

/-- **Finite size–depth tradeoff for `AC⁰[p]` circuits approximating Majority (all primes `p`,
including `p = 2`)**: if `100 * (((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1` and `C` agrees with
`majority n` on at least `(6 + δ) / 10` of `{0, 1} ^ n`, then `δ * 2 ^ ℓ ≤ 10 * C.size`.
In particular, `δ = 1` gives `2 ^ ℓ ≤ 10 * C.size` for `7/10`-approximators and `δ = 4` gives
`2 * 2 ^ ℓ ≤ 5 * C.size` for exact `majority n` circuits [Razborov1987], [Smolensky1987]. -/
theorem margin_mul_two_pow_le_size_of_approx_majority_ac0Mod {p n ℓ δ : ℕ} [Fact p.Prime]
    (hℓ : 1 ≤ ℓ) {C : Circuit Unbounded.extSignature n 1}
    (hdeg : 100 * (((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1)
    (hagree : (6 + δ) * 2 ^ n ≤
      10 * #{x : BitString n |
        C.eval (Unbounded.extInterpretation (modGate p)) x 0 = majority n x}) :
    δ * 2 ^ ℓ ≤ 10 * C.size := by
  obtain ⟨Q, hQ, herr⟩ := exists_lowDegree_approx (R := ZMod p) (p := p) hℓ C
  set E := univ.filter fun x : BitString n =>
    Q x ≠ bitVal (ZMod p) (C.eval (Unbounded.extInterpretation (modGate p)) x 0)
  set G := univ.filter fun x : BitString n => Q x = bitVal (ZMod p) (majority n x)
  have hsub : (univ.filter fun x : BitString n =>
      C.eval (Unbounded.extInterpretation (modGate p)) x 0 = majority n x) ⊆ G ∪ E := fun x hx => by
    by_cases hE : x ∈ E
    · exact mem_union_right G hE
    · refine mem_union_left E (mem_filter.2 ⟨mem_univ x, ?_⟩)
      simp only [E, mem_filter, mem_univ, true_and, not_not] at hE
      rw [hE, (mem_filter.1 hx).2]
  have hcard : #{x : BitString n |
      C.eval (Unbounded.extInterpretation (modGate p)) x 0 = majority n x} ≤
      #{S : Finset (Fin n) | #S ≤ n / 2 + ((p - 1) * ℓ) ^ C.depth} + #E :=
    ((card_le_card hsub).trans (card_union_le G E)).trans
      (Nat.add_le_add_right (card_agree_majority_le_of_mem_lowDegree hQ) #E)
  have hM := ten_mul_card_filter_card_le_le n (((p - 1) * ℓ) ^ C.depth) hdeg
  have hE : δ * 2 ^ n ≤ 10 * #E := by linarith [Nat.mul_le_mul_left 10 hcard]
  have hmul : 2 ^ n * (δ * 2 ^ ℓ) ≤ 2 ^ n * (10 * C.size) := by
    calc 2 ^ n * (δ * 2 ^ ℓ) = (δ * 2 ^ n) * 2 ^ ℓ := by ring
      _ ≤ (10 * #E) * 2 ^ ℓ := Nat.mul_le_mul_right _ hE
      _ = 10 * (#E * 2 ^ ℓ) := by ring
      _ ≤ 10 * (C.size * 2 ^ n) := Nat.mul_le_mul_left 10 herr
      _ = 2 ^ n * (10 * C.size) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **Explicit `2^{Ω_p(n^{1/(2d)})}` exponential size lower bound for `AC⁰[p]` circuits
approximating or computing Majority (all primes `p`, including `p = 2`)**: for any depth bound
`d ≥ 1` and any `n` with `20 * (p - 1) ≤ (n + 1) ^ (1 / (2 d))`, every depth-`≤ d` `AC⁰[p]`
circuit achieving agreement `≥ (6 + δ) / 10` with `majority n` has size satisfying
`δ * 2 ^ ((n + 1) ^ (1 / (2 d)) / (20 * (p - 1)) - 1) ≤ 10 * C.size` [Razborov1987],
[Smolensky1987]. -/
theorem exp_size_lb_approx_majority_ac0Mod {p n d δ : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {C : Circuit Unbounded.extSignature n 1} (hCd : C.depth ≤ d)
    (hlarge : 20 * (p - 1 : ℝ) ≤ (n + 1 : ℝ) ^ (1 / (2 * (d : ℝ))))
    (hagree : (6 + δ) * 2 ^ n ≤
      10 * #{x : BitString n |
        C.eval (Unbounded.extInterpretation (modGate p)) x 0 = majority n x}) :
    (δ : ℝ) * (2 : ℝ) ^ ((n + 1 : ℝ) ^ (1 / (2 * (d : ℝ))) / (20 * (p - 1 : ℝ)) - 1) ≤
      10 * (C.size : ℝ) := by
  have hp1_pos : (0 : ℝ) < (p - 1 : ℝ) :=
    sub_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  set x : ℝ := (n + 1 : ℝ) ^ (1 / (2 * (d : ℝ))) / (20 * (p - 1 : ℝ))
  have hx1 : 1 ≤ x := (one_le_div (by positivity)).2 hlarge
  set ℓ : ℕ := Nat.floor x
  have hℓ : 1 ≤ ℓ := (Nat.one_le_floor_iff x).2 hx1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase : 1 ≤ (p - 1) * ℓ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hdeg_real : (((((p - 1) * ℓ) ^ C.depth + 1 : ℕ) : ℝ)) ≤
      (n + 1 : ℝ) ^ (1 / (2 : ℝ)) / 10 := by
    have hpow_le : ((p - 1) * ℓ) ^ C.depth ≤ ((p - 1) * ℓ) ^ d := Nat.pow_le_pow_right hbase hCd
    have hone_le : 1 ≤ ((p - 1) * ℓ) ^ d := Nat.one_le_pow _ _ hbase
    have htwo : (((((p - 1) * ℓ) ^ C.depth + 1 : ℕ) : ℝ)) ≤
        2 * ((((p - 1) * ℓ) ^ d : ℕ) : ℝ) := by
      exact_mod_cast (show ((p - 1) * ℓ) ^ C.depth + 1 ≤ 2 * ((p - 1) * ℓ) ^ d by omega)
    have hprod_le : (((p - 1) * ℓ : ℕ) : ℝ) ≤ (n + 1 : ℝ) ^ (1 / (2 * (d : ℝ))) / 20 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      calc ((p : ℝ) - 1) * (ℓ : ℝ)
          ≤ ((p : ℝ) - 1) * x := mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hp1_pos.le
        _ = (n + 1 : ℝ) ^ (1 / (2 * (d : ℝ))) / 20 := by dsimp only [x]; field_simp [hp1_pos.ne']
    have hpow_real : ((((p - 1) * ℓ) ^ d : ℕ) : ℝ) ≤ (n + 1 : ℝ) ^ (1 / (2 : ℝ)) / 20 := by
      rw [Nat.cast_pow]
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hrpow : ((n + 1 : ℝ) ^ (1 / (2 * (d : ℝ)))) ^ d = (n + 1 : ℝ) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; field_simp [hd_ne]
      have h20 : (20 : ℝ) ≤ (20 : ℝ) ^ d := by
        simpa only [pow_one] using pow_le_pow_right₀ (a := (20 : ℝ)) (by norm_num) hd
      refine (pow_le_pow_left₀ (by positivity) hprod_le d).trans ?_
      rw [div_pow, hrpow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h20
    linarith
  have hdeg : 100 * (((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 := by
    have h1 := pow_le_pow_left₀ (by positivity) hdeg_real 2
    have hrpow2 : ((n + 1 : ℝ) ^ (1 / (2 : ℝ))) ^ 2 = (n : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_pow, hrpow2] at h1
    exact_mod_cast (show 100 * ((((p - 1) * ℓ) ^ C.depth + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) + 1 by
      linarith)
  have hpow_le : (2 : ℝ) ^ (x - 1) ≤ (2 ^ ℓ : ℕ) := by
    push_cast; rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.sub_one_lt_floor x).le
  calc (δ : ℝ) * (2 : ℝ) ^ (x - 1)
      ≤ (δ : ℝ) * (2 ^ ℓ : ℕ) := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg δ)
    _ ≤ 10 * (C.size : ℝ) := by
        exact_mod_cast margin_mul_two_pow_le_size_of_approx_majority_ac0Mod hℓ hdeg hagree

/-! ### 5. Extension to prime-power `AC⁰[p^k]` circuits -/

/-- **Two-sided inapproximability of Majority for prime-power `AC⁰[p^k]` circuits**: combining
`exists_modGate_prime_simulation_primePow` with `abs_agree_majority_sub_half_le_of_ac0Mod` extends
the Razborov–Smolensky correlation ceiling directly to circuits with `MOD_{p^k}` gates. -/
theorem abs_agree_majority_sub_half_le_of_ac0Mod_primePow {p k n ℓ : ℕ} [Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (C : Circuit Unbounded.extSignature n 1) :
    |(#{x : BitString n |
        C.eval (Unbounded.extInterpretation (modGate (p ^ k))) x 0 = majority n x} : ℝ) / 2 ^ n -
        1 / 2| ≤
      ((((p - 1) * ℓ) ^ (3 * C.depth) + 1 : ℕ) : ℝ) / Real.sqrt (n + 1) +
        ((C.size * (1 + k + k * (p ^ k * (n + C.size) + 1) ^ (p ^ k)) : ℕ) : ℝ) / 2 ^ ℓ :=
  abs_agree_sub_half_le_of_ac0Mod_primePow_of_lowDegree hℓ C (majority n)
    (ε := fun D => ((D + 1 : ℕ) : ℝ) / Real.sqrt (n + 1))
    (fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1)
      (Real.sqrt_nonneg _))
    fun _ _ hQ => by
      simpa only [Nat.cast_add, Nat.cast_one] using real_agree_majority_le_of_mem_lowDegree hQ

end Cslib.Circuits.Boolean.Smolensky
