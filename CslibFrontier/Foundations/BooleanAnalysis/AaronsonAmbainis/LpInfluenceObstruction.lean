/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators

/-!
# `ℓ_p`-Influence Obstructions (`p < 1`) on Low-Degree Bounded Functions

This file formalizes the `ℓ_p`-influence obstruction for every `p ∈ (0, 1)`, demonstrating that no
`poly(d)` upper bound on `∑_i Inf_i[f]^p` can hold for bounded degree-`≤ d` functions
`f : (ι → Bool) → [-1, 1]`:

1. **Exact addressing function (`addrFunc`)**: on `Fin k ⊕ (Fin k → Bool)` (`k = d - 1`),
   `addrFunc (d - 1)` has degree `≤ d`, values in `{-1, 1}`, and
   `∑_i Inf_i[addrFunc (d - 1)]^p ≥ 2^{(d - 1)(1 - p)}`.
2. **Low-influence Chebyshev-Tribes addressing family (`chebTribesAddr`)**: for every `k ≥ 4`,
   `w ≥ 1`, and `m = ⌊(ln 2) 2^w⌋ ≥ 8 k`, composing `k` independent Chebyshev-smoothed `Tribes`
   blocks of degree `≤ ⌈3 √m ln(4 k)⌉ · w` with `2^k` leaf bits yields `H_{k, m, w}` with
   values in `[-1, 1]`, degree `≤ k ⌈3 √m ln(4 k)⌉ w + 1`, `Var[H_{k, m, w}] > 1 / 10`,
   `max_i Inf_i[H_{k, m, w}] ≤ max(ln 2 / m, e · 2^{-k})`, and
   `∑_i Inf_i[H_{k, m, w}]^p > 10^{-p} 2^{k (1 - p)}` for every `p > 0`.

## Main definitions

* `Cslib.BitString.addrFunc`: the `(k + 1)`-degree Boolean addressing function on `k` address bits
  and `2^k` leaf bits.
* `Cslib.BitString.chebTribesDeg`: the Chebyshev smoothing degree `⌈3 √m ln(4 k)⌉`.
* `Cslib.BitString.tribesCount`: the number of all-`true` rows in an `m × w` Tribes grid.
* `Cslib.BitString.chebTribesBlock`: the Chebyshev-smoothed `[-1, 1]`-valued Tribes block.
* `Cslib.BitString.chebTribesWeight`: the multilinear addressing weight of leaf `ℓ` on `k` blocks.
* `Cslib.BitString.chebTribesAddr`: the low-influence Chebyshev-Tribes addressing function
  `H_{k, m, w}`.

## Main results

* `Cslib.BitString.addrFunc_mem_lowDegree`: `addrFunc k` has degree at most `k + 1`.
* `Cslib.BitString.abs_addrFunc_le_one`: `|addrFunc k z| ≤ 1` everywhere.
* `Cslib.BitString.addr_lp_influence_ge`: `addrFunc (d - 1)` has degree `≤ d` and satisfies
  `2^{(d - 1)(1 - p)} ≤ ∑_i Inf_i[addrFunc (d - 1)]^p` for all `d ≥ 1` and `p : ℝ`.
* `Cslib.BitString.chebTribesAddr_properties`: full degree, range, variance, max-influence, and
  `ℓ_p`-influence lower-bound package for `chebTribesAddr k m w`.
* `Cslib.BitString.chebTribesAddr_regime_exists`: explicit `w ≥ ⌈log_2(8 k / ln 2)⌉ + 1`
  witness ensuring `m = ⌊(ln 2) 2^w⌋ ≥ 8 k`.
-/

public section

namespace Cslib.BitString

open Finset Function Polynomial
open scoped BigOperators

/-! ### Elementary degree-closure, expectation, and product helpers -/

private theorem signVal_mem_lowDegree {ι : Type*} (i : ι) :
    (fun x : ι → Bool => signVal (x i)) ∈ lowDegree ℝ ι 1 := by
  have h : (fun x : ι → Bool => signVal (x i)) =
      (fun _ => (1 : ℝ)) - (2 : ℝ) • (fun x => bitVal ℝ (x i)) := by
    funext x; (cases hx : x i <;> simp [signVal, bitVal, hx]); norm_num
  rw [h]
  exact Submodule.sub_mem _ (const_mem_lowDegree 1 1)
    (Submodule.smul_mem _ 2 (bitVal_mem_lowDegree i))

private theorem eval_poly_mem_lowDegree {ι : Type*} {a : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι a) (p : ℝ[X]) :
    (fun x => p.eval (f x)) ∈ lowDegree ℝ ι (p.natDegree * a) := by
  have hfn : (fun x => p.eval (f x)) = ∑ k ∈ range (p.natDegree + 1), p.coeff k • (f ^ k) := by
    funext x; rw [eval_eq_sum_range, Finset.sum_apply]
    exact sum_congr rfl fun k _ => by simp
  rw [hfn]
  refine sum_mem_lowDegree _ fun k hk => Submodule.smul_mem _ _ ?_
  exact lowDegree_mono (Nat.mul_le_mul_right a (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    (pow_mem_lowDegree hf k)

private theorem comp_emb_mem_lowDegree {ι κ : Type*} (e : κ ↪ ι) {D : ℕ}
    {f : (κ → Bool) → ℝ} (hf : f ∈ lowDegree ℝ κ D) :
    (fun x : ι → Bool => f (x ∘ e)) ∈ lowDegree ℝ ι D := by
  classical
  refine (Submodule.span_le.mpr ?_ : lowDegree ℝ κ D ≤
    (lowDegree ℝ ι D).comap (LinearMap.funLeft ℝ ℝ fun (x : ι → Bool) => x ∘ e)) hf
  rintro _ ⟨S, hS, rfl⟩
  change (fun x : ι → Bool => monomial ℝ S (x ∘ e)) ∈ lowDegree ℝ ι D
  have hmon : (fun x : ι → Bool => monomial ℝ S (x ∘ e)) = monomial ℝ (S.map e) := by
    funext x; simp [monomial, prod_map]
  rw [hmon]; exact monomial_mem_lowDegree (by rwa [card_map])

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hfa := hf a (mem_insert_self a s)
    have hfga := hfg a (mem_insert_self a s)
    exact mul_le_mul hfga (ih (fun i hi => hf i (mem_insert_of_mem hi))
      (fun i hi => hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)) (hfa.trans hfga)

private theorem expect_pi_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (φ : ι → α → ℝ) :
    𝔼 x : ι → α, ∏ i : ι, φ i (x i) = ∏ i : ι, 𝔼 a : α, φ i a := by
  have hsum : ∑ x : ι → α, ∏ i : ι, φ i (x i) = ∏ i : ι, ∑ a : α, φ i a :=
    (Fintype.prod_sum φ).symm
  simp only [expect_eq_sum_div_card, hsum, card_univ, Fintype.card_fun, Nat.cast_pow,
    prod_div_distrib, prod_const]

private theorem expect_sum_arrow {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (F : ((α ⊕ β) → Bool) → ℝ) :
    𝔼 z : (α ⊕ β) → Bool, F z =
      𝔼 x : α → Bool, 𝔼 y : β → Bool, F (Sum.elim x y) := by
  rw [← Fintype.expect_prod_type (fun p : (α → Bool) × (β → Bool) => F (Sum.elim p.1 p.2))]
  refine Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow α β Bool) _ _ fun z => ?_
  congr 1; funext i; cases i <;> rfl

private theorem expect_sq_sum_signVal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    (𝔼 y : ι → Bool, (∑ i : ι, signVal (y i) * c i) ^ 2) = ∑ i : ι, c i ^ 2 := by
  have hexp (y : ι → Bool) : (∑ i : ι, signVal (y i) * c i) ^ 2 =
      ∑ i : ι, ∑ j : ι, c i * c j * (signVal (y i) * signVal (y j)) := by
    rw [sq, sum_mul]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp_rw [hexp, expect_sum_comm, ← mul_expect]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · have h1 (y : ι → Bool) : signVal (y i) * signVal (y i) = 1 := by cases y i <;> simp [signVal]
    simp [h1, sq]
  · intro j _ hne
    have h0 : 𝔼 y : ι → Bool, signVal (y i) * signVal (y j) = 0 := by
      rw [← Fintype.expect_expect_update (fun y => signVal (y i) * signVal (y j)) i]
      refine expect_eq_zero fun y _ => ?_
      rw [Fintype.expect_bool, update_self, update_self, update_of_ne hne, update_of_ne hne,
        signVal_false, signVal_true]; ring
    rw [h0, mul_zero]
  · intro h; exact absurd (mem_univ i) h

/-! ### Exact `Addr_{d - 1}` `ℓ_p`-influence obstruction -/

/-- The `(k + 1)`-degree Boolean addressing function on `k` address bits (`Sum.inl`) and `2^k`
leaf bits (`Sum.inr`). -/
@[expose] noncomputable def addrFunc (k : ℕ) (z : (Fin k ⊕ (Fin k → Bool)) → Bool) : ℝ :=
  signVal (z (Sum.inr fun s => z (Sum.inl s)))

private theorem addrFunc_eq_sum (k : ℕ) (z : (Fin k ⊕ (Fin k → Bool)) → Bool) :
    addrFunc k z = ∑ ℓ : Fin k → Bool,
      signVal (z (Sum.inr ℓ)) * ∏ s : Fin k, (1 + signVal (ℓ s) * signVal (z (Sum.inl s))) / 2 := by
  let a : Fin k → Bool := fun s => z (Sum.inl s)
  rw [sum_eq_single a]
  · have hprod : ∏ s : Fin k, (1 + signVal (a s) * signVal (z (Sum.inl s))) / 2 = 1 :=
      prod_eq_one fun s _ => by cases h : z (Sum.inl s) <;> simp [a, signVal, h]
    rw [hprod, mul_one, addrFunc]
  · intro ℓ _ hne
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    have h0 : (1 + signVal (ℓ s) * signVal (z (Sum.inl s))) / 2 = 0 := by
      cases h1 : ℓ s <;> cases h2 : z (Sum.inl s) <;> simp_all [a, signVal]
    rw [prod_eq_zero (mem_univ s) h0, mul_zero]
  · intro h; exact absurd (mem_univ a) h

/-- `addrFunc k` has multilinear degree at most `k + 1`. -/
theorem addrFunc_mem_lowDegree (k : ℕ) :
    addrFunc k ∈ lowDegree ℝ (Fin k ⊕ (Fin k → Bool)) (k + 1) := by
  have hfn : addrFunc k = ∑ ℓ : Fin k → Bool,
      (fun z => signVal (z (Sum.inr ℓ))) *
        ∏ s : Fin k, (fun z => (1 + signVal (ℓ s) * signVal (z (Sum.inl s))) / 2) := by
    funext z; rw [addrFunc_eq_sum, Finset.sum_apply]
    exact sum_congr rfl fun ℓ _ => by simp [Finset.prod_apply]
  rw [hfn]
  refine sum_mem_lowDegree _ fun ℓ _ => ?_
  have hprod : (∏ s : Fin k, fun z : (Fin k ⊕ (Fin k → Bool)) → Bool =>
      (1 + signVal (ℓ s) * signVal (z (Sum.inl s))) / 2) ∈ lowDegree ℝ _ k := by
    simpa [card_univ] using prod_mem_lowDegree (R := ℝ) (a := 1) (univ : Finset (Fin k))
      (f := fun s z => (1 + signVal (ℓ s) * signVal (z (Sum.inl s))) / 2) fun s _ => by
        have hlin : (fun z : (Fin k ⊕ (Fin k → Bool)) → Bool =>
            (1 + signVal (ℓ s) * signVal (z (Sum.inl s))) / 2) =
            (1 / 2 : ℝ) • ((fun _ => (1 : ℝ)) +
              signVal (ℓ s) • fun z => signVal (z (Sum.inl s))) := by
          funext z; simp; ring
        rw [hlin]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (const_mem_lowDegree 1 1)
          (Submodule.smul_mem _ _ (signVal_mem_lowDegree (Sum.inl s))))
  simpa [Nat.add_comm] using mul_mem_lowDegree (signVal_mem_lowDegree (Sum.inr ℓ)) hprod

/-- `addrFunc k` is bounded in `[-1, 1]` everywhere. -/
theorem abs_addrFunc_le_one (k : ℕ) (z : (Fin k ⊕ (Fin k → Bool)) → Bool) :
    |addrFunc k z| ≤ 1 := by
  rw [addrFunc]; cases z _ <;> simp [signVal]

private theorem influence_addrFunc_leaf (k : ℕ) (ℓ : Fin k → Bool) :
    influence (Sum.inr ℓ) (addrFunc k) = (2 : ℝ)⁻¹ ^ k := by
  have hderiv (z : (Fin k ⊕ (Fin k → Bool)) → Bool) :
      derivative (Sum.inr ℓ) (addrFunc k) z = if (fun s => z (Sum.inl s)) = ℓ then 1 else 0 := by
    simp only [derivative, addrFunc, update_of_ne Sum.inl_ne_inr]
    by_cases h : (fun s => z (Sum.inl s)) = ℓ
    · rw [ite_eq_left h, h, update_self, update_self, signVal_false, signVal_true]; norm_num
    · rw [ite_eq_right h, update_of_ne (by intro heq; exact h (Sum.inr.inj heq)),
        update_of_ne (by intro heq; exact h (Sum.inr.inj heq)), sub_self, zero_div]
  simp only [influence, hderiv]
  rw [expect_sum_arrow]
  have hinner (x : Fin k → Bool) :
      (𝔼 _y : (Fin k → Bool) → Bool, (if x = ℓ then (1 : ℝ) else 0) ^ 2) =
        if x = ℓ then 1 else 0 := by
    rw [Fintype.expect_const]; split_ifs <;> norm_num
  change (𝔼 x : Fin k → Bool, 𝔼 _y : (Fin k → Bool) → Bool, (if x = ℓ then (1 : ℝ) else 0) ^ 2) = _
  simp_rw [hinner]
  simp only [expect_eq_sum_div_card, sum_ite_eq', mem_univ, ↓reduceIte, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    one_div, inv_pow]

/-- **Exact `Addr_{d - 1}` `ℓ_p`-Influence Obstruction.**
For every `d ≥ 1` and `p : ℝ`, `addrFunc (d - 1)` has degree `≤ d` and satisfies
`2^{(d - 1)(1 - p)} ≤ ∑_i Inf_i[addrFunc (d - 1)]^p`. -/
theorem addr_lp_influence_ge {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    addrFunc (d - 1) ∈ lowDegree ℝ _ d ∧
    (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (1 - p)) ≤ ∑ i, influence i (addrFunc (d - 1)) ^ p := by
  refine ⟨by simpa [Nat.sub_add_cancel hd] using addrFunc_mem_lowDegree (d - 1), ?_⟩
  set k := d - 1
  have hsplit : ∑ ℓ : Fin k → Bool, influence (Sum.inr ℓ) (addrFunc k) ^ p ≤
      ∑ i : Fin k ⊕ (Fin k → Bool), influence i (addrFunc k) ^ p := by
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
      Real.rpow_nonneg (influence_nonneg _ _) p)
  refine le_trans ?_ hsplit
  simp_rw [influence_addrFunc_leaf]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ (k : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have h2 : ((2 : ℝ)⁻¹ ^ k) ^ p = (2 : ℝ) ^ (-(k : ℝ) * p) := by
    rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_mul zero_le_two]
  rw [h1, h2, ← Real.rpow_add zero_lt_two]
  exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by ring))

/-! ### Low-influence Chebyshev-Tribes addressing obstruction (`H_{k, m, w}`) -/

/-- The Chebyshev smoothing degree `r_k = ⌈3 √m ln(4 k)⌉`. -/
@[expose] noncomputable def chebTribesDeg (k m : ℕ) : ℕ :=
  Nat.ceil (3 * Real.sqrt (m : ℝ) * Real.log (4 * (k : ℝ)))

/-- Number of all-`true` rows in an `m × w` Tribes grid. -/
@[expose] noncomputable def tribesCount (m w : ℕ) (u : (Fin m × Fin w) → Bool) : ℝ :=
  ∑ t : Fin m, ∏ c : Fin w, bitVal ℝ (u (t, c))

/-- Chebyshev-smoothed `[-1, 1]`-valued Tribes block `q_k`. -/
@[expose] noncomputable def chebTribesBlock (k m w : ℕ) (u : (Fin m × Fin w) → Bool) : ℝ :=
  let r := chebTribesDeg k m
  let T0 := (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (1 + 2 / ((m : ℝ) - 1))
  let x := 1 - 2 * (tribesCount m w u - 1) / ((m : ℝ) - 1)
  2 * ((4 * (k : ℝ) / (4 * (k : ℝ) + 1)) *
    (1 - (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval x / T0)) - 1

/-- Multilinear addressing weight `w_ℓ(x)` of leaf `ℓ : Fin k → Bool` on `k` blocks. -/
@[expose] noncomputable def chebTribesWeight (k m w : ℕ) (ℓ : Fin k → Bool)
    (x : Fin k → (Fin m × Fin w) → Bool) : ℝ :=
  ∏ s : Fin k, (1 + signVal (ℓ s) * chebTribesBlock k m w (x s)) / 2

/-- Low-influence Chebyshev-Tribes addressing function `H_{k, m, w}`. -/
@[expose] noncomputable def chebTribesAddr (k m w : ℕ)
    (z : ((Fin k × (Fin m × Fin w)) ⊕ (Fin k → Bool)) → Bool) : ℝ :=
  ∑ ℓ : Fin k → Bool,
    signVal (z (Sum.inr ℓ)) * chebTribesWeight k m w ℓ (fun s p => z (Sum.inl (s, p)))

private theorem tribesCount_eq_zero_or_ge_one {m w : ℕ} (u : (Fin m × Fin w) → Bool) :
    tribesCount m w u = 0 ∨ 1 ≤ tribesCount m w u := by
  by_cases hs : ∃ t : Fin m, ∀ c : Fin w, u (t, c) = true
  · right; obtain ⟨t₀, ht₀⟩ := hs
    have h1 : ∏ c : Fin w, bitVal ℝ (u (t₀, c)) = 1 :=
      prod_eq_one fun c _ => by simp [ht₀ c, bitVal]
    have hnn : ∀ t : Fin m, 0 ≤ ∏ c : Fin w, bitVal ℝ (u (t, c)) := fun t =>
      prod_nonneg fun c _ => by cases u (t, c) <;> simp [bitVal]
    exact h1 ▸ single_le_sum (fun t _ => hnn t) (mem_univ t₀)
  · left; push Not at hs
    exact sum_eq_zero fun t _ => by
      obtain ⟨c, hc⟩ := hs t
      exact prod_eq_zero (mem_univ c) (by simp [Bool.eq_false_iff.mpr hc, bitVal])

private theorem cheb_T_one_add_ge (r : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (1 / 2 : ℝ) * (1 + Real.sqrt (2 * a)) ^ r ≤
      (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (1 + a) := by
  let u : ℝ := 1 + a
  let s : ℝ := Real.sqrt (2 * a + a ^ 2)
  let α : ℝ := u + s
  let β : ℝ := u - s
  have hsq : s ^ 2 = 2 * a + a ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : α * β = 1 := by dsimp only [α, β, u]; nlinarith
  have hsum : α + β = 2 * u := by dsimp only [α, β]; ring
  have hform : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval u = (α ^ n + β ^ n) / 2 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp [hsum]
      | n + 2 =>
        have hrec : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
            2 * X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) -
              Polynomial.Chebyshev.T ℝ (n : ℤ) := by
          simp [Nat.cast_add, Polynomial.Chebyshev.T_add_two]
        rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
          ih (n + 1) (by omega), ih n (by omega)]
        calc 2 * u * ((α ^ (n + 1) + β ^ (n + 1)) / 2) - (α ^ n + β ^ n) / 2
            = (α + β) * ((α ^ (n + 1) + β ^ (n + 1)) / 2) -
                (α * β) * ((α ^ n + β ^ n) / 2) := by rw [hsum, hprod]; ring
          _ = (α ^ (n + 2) + β ^ (n + 2)) / 2 := by ring
  rw [hform r]
  have hα_pos : 0 < α := by dsimp only [α, u]; linarith [Real.sqrt_nonneg (2 * a + a ^ 2)]
  have hβ_nn : 0 ≤ β := by nlinarith
  have hα_ge : 1 + Real.sqrt (2 * a) ≤ α := by
    have : Real.sqrt (2 * a) ≤ s := Real.sqrt_le_sqrt (by nlinarith)
    dsimp only [α, u]; linarith
  have hpow := pow_le_pow_left₀ (by positivity) hα_ge r
  linarith [pow_nonneg hβ_nn r]

private theorem chebTribesBlock_T0_gt {k m : ℕ} (hk : 4 ≤ k) (hm : 8 * k ≤ m) :
    8 * (k : ℝ) < (Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval
      (1 + 2 / ((m : ℝ) - 1)) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm32 : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 32 ≤ m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set a := 2 / ((m : ℝ) - 1)
  have ha_pos : 0 < a := div_pos zero_lt_two hm1
  set t := 2 / Real.sqrt (m : ℝ)
  have ht_pos : 0 < t := by positivity
  have hsqrtm_ge : (4 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have ht_le : t ≤ 1 / 2 := by dsimp only [t]; rw [div_le_iff₀ (by positivity)]; linarith
  have hsq2a : t ≤ Real.sqrt (2 * a) := by
    rw [Real.le_sqrt ht_pos.le (by positivity)]
    dsimp only [t, a]; rw [div_pow, Real.sq_sqrt (by linarith),
      show 2 * (2 / ((m : ℝ) - 1)) = 4 / ((m : ℝ) - 1) by ring, div_le_div_iff₀ (by linarith) hm1]
    nlinarith
  have hlog_ge : (2 / 3 : ℝ) * t ≤ Real.log (1 + t) := by
    have hpos : 0 < 1 + t := by linarith
    have h2 : (2 / 3 : ℝ) * t ≤ 1 - (1 + t)⁻¹ := by
      rw [← one_div, one_sub_div hpos.ne', le_div_iff₀ hpos]; nlinarith
    exact h2.trans (Real.one_sub_inv_le_log_of_pos hpos)
  have hexp_ge : Real.log ((4 * (k : ℝ)) ^ 4) ≤ (chebTribesDeg k m : ℝ) * Real.log (1 + t) := by
    rw [Real.log_pow]; push_cast
    have hmul : (3 * Real.sqrt (m : ℝ) * Real.log (4 * (k : ℝ))) * ((2 / 3 : ℝ) * t) =
        4 * Real.log (4 * (k : ℝ)) := by
      dsimp only [t]; field_simp [(by positivity : Real.sqrt (m : ℝ) ≠ 0)]; ring
    rw [← hmul]
    exact mul_le_mul (Nat.le_ceil _) hlog_ge (by positivity) (Nat.cast_nonneg _)
  have hpow_ge : (4 * (k : ℝ)) ^ 4 ≤ (1 + t) ^ chebTribesDeg k m := by
    have h := Real.exp_le_exp.mpr hexp_ge
    rwa [Real.exp_log (by positivity), Real.exp_natCast_mul, Real.exp_log (by linarith)] at h
  have hT := cheb_T_one_add_ge (chebTribesDeg k m) ha_pos.le
  have hmono := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + t)
    (by linarith : 1 + t ≤ 1 + Real.sqrt (2 * a)) (chebTribesDeg k m)
  have hk2 : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hbig : 8 * (k : ℝ) < (1 / 2 : ℝ) * (4 * (k : ℝ)) ^ 4 := by
    have h1 : (4 * (k : ℝ)) ^ 4 = 256 * ((k : ℝ) ^ 2) ^ 2 := by ring
    nlinarith
  linarith

private theorem chebTribesBlock_range {k m w : ℕ} (hk : 4 ≤ k) (hm : 8 * k ≤ m)
    (u : (Fin m × Fin w) → Bool) :
    (tribesCount m w u = 0 → chebTribesBlock k m w u = -1) ∧
    (1 ≤ tribesCount m w u →
      1 - 3 / (4 * (k : ℝ)) ≤ chebTribesBlock k m w u ∧ chebTribesBlock k m w u ≤ 1) ∧
    |chebTribesBlock k m w u| ≤ 1 := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  set T0 := (Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval (1 + 2 / ((m : ℝ) - 1))
  have hT0_gt : 8 * (k : ℝ) < T0 := chebTribesBlock_T0_gt hk hm
  have hT0_pos : 0 < T0 := lt_trans (by positivity) hT0_gt
  have hs_le_m : tribesCount m w u ≤ (m : ℝ) := by
    have h1 (t : Fin m) : ∏ c : Fin w, bitVal ℝ (u (t, c)) ≤ 1 := by
      simpa using prod_le_prod_nonneg (univ : Finset (Fin w))
        (fun c _ => by cases u (t, c) <;> simp [bitVal])
        (fun c _ => by cases u (t, c) <;> simp [bitVal] :
          ∀ c ∈ univ, bitVal ℝ (u (t, c)) ≤ 1)
    exact (sum_le_sum fun t _ => h1 t).trans_eq (by simp)
  have hzero : tribesCount m w u = 0 → chebTribesBlock k m w u = -1 := by
    intro hs0; dsimp only [chebTribesBlock]; rw [hs0]
    have hx0 : 1 - 2 * ((0 : ℝ) - 1) / ((m : ℝ) - 1) = 1 + 2 / ((m : ℝ) - 1) := by ring
    rw [hx0, div_self hT0_pos.ne']; ring
  have hpos : 1 ≤ tribesCount m w u →
      1 - 3 / (4 * (k : ℝ)) ≤ chebTribesBlock k m w u ∧ chebTribesBlock k m w u ≤ 1 := by
    intro hs1
    set x := 1 - 2 * (tribesCount m w u - 1) / ((m : ℝ) - 1)
    have hx_le : x ≤ 1 := by
      dsimp only [x]; linarith [div_nonneg (show 0 ≤ 2 * (tribesCount m w u - 1) by linarith)
        (show 0 ≤ (m : ℝ) - 1 by linarith)]
    have hx_ge : -1 ≤ x := by
      dsimp only [x]; rw [neg_le_sub_iff_le_add]
      have : 2 * (tribesCount m w u - 1) / ((m : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hTx_abs : |(Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval x| ≤ 1 := by
      rw [← Real.cos_arccos hx_ge hx_le, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    have hratio : |(Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval x / T0| ≤
        1 / (8 * (k : ℝ)) := by
      rw [abs_div, abs_of_pos hT0_pos, div_le_div_iff₀ hT0_pos (by positivity)]; nlinarith
    obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hratio
    have hk1 : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
    have hlo : 1 - 3 / (4 * (k : ℝ)) ≤
        2 * ((4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * (1 - 1 / (8 * (k : ℝ)))) - 1 := by
      have hd : (2 * ((4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * (1 - 1 / (8 * (k : ℝ)))) - 1) -
          (1 - 3 / (4 * (k : ℝ))) = 3 / (4 * (k : ℝ) * (4 * (k : ℝ) + 1)) := by
        field_simp [hk_pos.ne', hk1.ne']; ring
      linarith [show 0 ≤ 3 / (4 * (k : ℝ) * (4 * (k : ℝ) + 1)) by positivity]
    have hhi : 2 * ((4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * (1 + 1 / (8 * (k : ℝ)))) - 1 ≤ 1 := by
      have hd : 1 - (2 * ((4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * (1 + 1 / (8 * (k : ℝ)))) - 1) =
          1 / (4 * (k : ℝ) + 1) := by field_simp [hk_pos.ne', hk1.ne']; ring
      linarith [show 0 ≤ 1 / (4 * (k : ℝ) + 1) by positivity]
    have hs_lo := mul_le_mul_of_nonneg_left (show 1 - 1 / (8 * (k : ℝ)) ≤
      1 - (Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval x / T0 by linarith)
      (by positivity : 0 ≤ 4 * (k : ℝ) / (4 * (k : ℝ) + 1))
    have hs_hi := mul_le_mul_of_nonneg_left (show
      1 - (Polynomial.Chebyshev.T ℝ ((chebTribesDeg k m : ℕ) : ℤ)).eval x / T0 ≤
        1 + 1 / (8 * (k : ℝ)) by linarith)
      (by positivity : 0 ≤ 4 * (k : ℝ) / (4 * (k : ℝ) + 1))
    exact ⟨by change _ ≤ 2 * _ - 1; linarith, by change 2 * _ - 1 ≤ 1; linarith⟩
  refine ⟨hzero, hpos, ?_⟩
  rcases tribesCount_eq_zero_or_ge_one u with hs0 | hs1
  · rw [hzero hs0]; norm_num
  · obtain ⟨hlo, hhi⟩ := hpos hs1
    have h34 : 3 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact abs_le.mpr ⟨by linarith, hhi⟩

private theorem chebTribesBlock_deg (k m w : ℕ) :
    chebTribesBlock k m w ∈ lowDegree ℝ (Fin m × Fin w) (chebTribesDeg k m * w) := by
  have hs_deg : tribesCount m w ∈ lowDegree ℝ (Fin m × Fin w) w := by
    have hfn : tribesCount m w =
        ∑ t : Fin m, ∏ c : Fin w, fun u : (Fin m × Fin w) → Bool => bitVal ℝ (u (t, c)) := by
      funext u; simp [tribesCount, Finset.sum_apply, Finset.prod_apply]
    rw [hfn]
    refine sum_mem_lowDegree _ fun t _ => ?_
    simpa [card_univ] using prod_mem_lowDegree (R := ℝ) (a := 1) (univ : Finset (Fin w))
      (f := fun c u => bitVal ℝ (u (t, c))) fun c _ => bitVal_mem_lowDegree (t, c)
  let r := chebTribesDeg k m
  let T0 := (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (1 + 2 / ((m : ℝ) - 1))
  let xfn : ((Fin m × Fin w) → Bool) → ℝ := fun u => 1 - 2 * (tribesCount m w u - 1) / ((m : ℝ) - 1)
  have hx_deg : xfn ∈ lowDegree ℝ (Fin m × Fin w) w := by
    have h : xfn = (fun _ => (1 + 2 / ((m : ℝ) - 1))) -
        (2 / ((m : ℝ) - 1)) • tribesCount m w := by
      funext u; simp [xfn]; ring
    rw [h]; exact Submodule.sub_mem _ (const_mem_lowDegree w _) (Submodule.smul_mem _ _ hs_deg)
  have hT_deg : (fun u => (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (xfn u)) ∈
      lowDegree ℝ (Fin m × Fin w) (r * w) := by
    have hnd : (Polynomial.Chebyshev.T ℝ (r : ℤ)).natDegree ≤ r := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact lowDegree_mono (Nat.mul_le_mul_right w hnd) (eval_poly_mem_lowDegree hx_deg _)
  have hq_eq : chebTribesBlock k m w =
      (fun _ => 2 * (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) - 1) -
        (2 * (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) / T0) •
          fun u => (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval (xfn u) := by
    funext u; simp only [chebTribesBlock, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r, T0, xfn]
    ring
  rw [hq_eq]
  exact Submodule.sub_mem _ (const_mem_lowDegree _ _) (Submodule.smul_mem _ _ hT_deg)

private theorem tribes_zero_prob_eq (m w : ℕ) :
    (𝔼 u : (Fin m × Fin w) → Bool, if tribesCount m w u = 0 then (1 : ℝ) else 0) =
      (1 - (2 : ℝ)⁻¹ ^ w) ^ m := by
  have hcur : (𝔼 u : (Fin m × Fin w) → Bool, if tribesCount m w u = 0 then (1 : ℝ) else 0) =
      𝔼 v : Fin m → Fin w → Bool, ∏ t : Fin m, (1 - ∏ c : Fin w, bitVal ℝ (v t c)) := by
    refine Fintype.expect_equiv (Equiv.curry (Fin m) (Fin w) Bool) _ _ fun u => ?_
    by_cases h0 : tribesCount m w u = 0
    · rw [ite_eq_left h0]; symm
      refine prod_eq_one fun t _ => ?_
      have hnn : ∀ t' : Fin m, 0 ≤ ∏ c : Fin w, bitVal ℝ (u (t', c)) := fun t' =>
        prod_nonneg fun c _ => by cases u (t', c) <;> simp [bitVal]
      have ht0 := (sum_eq_zero_iff_of_nonneg fun t' _ => hnn t').mp h0 t (mem_univ t)
      simp [Equiv.curry, ht0]
    · rw [ite_eq_right h0]
      have hex : ∃ t : Fin m, ∀ c : Fin w, u (t, c) = true := by
        by_contra hall; push Not at hall
        exact h0 (sum_eq_zero fun t _ => by
          obtain ⟨c, hc⟩ := hall t
          exact prod_eq_zero (mem_univ c) (by simp [Bool.eq_false_iff.mpr hc, bitVal]))
      obtain ⟨t₀, ht₀⟩ := hex
      have ht1 : ∏ c : Fin w, bitVal ℝ (u (t₀, c)) = 1 :=
        prod_eq_one fun c _ => by simp [ht₀ c, bitVal]
      symm; exact prod_eq_zero (mem_univ t₀) (by simp [Equiv.curry, ht1])
  rw [hcur, expect_pi_prod (fun (_ : Fin m) (r : Fin w → Bool) =>
    1 - ∏ c : Fin w, bitVal ℝ (r c))]
  have hrow : (𝔼 r : Fin w → Bool, (1 - ∏ c : Fin w, bitVal ℝ (r c))) = 1 - (2 : ℝ)⁻¹ ^ w := by
    rw [expect_sub_distrib, Fintype.expect_const,
      expect_pi_prod (fun (_ : Fin w) (b : Bool) => bitVal ℝ b)]
    have hbit : (𝔼 b : Bool, bitVal ℝ b) = (2 : ℝ)⁻¹ := by
      rw [Fintype.expect_bool]; simp [bitVal]
    rw [prod_const, card_univ, Fintype.card_fin, hbit]
  simp [hrow]

private theorem tribes_p0_close {k m w : ℕ} (hk : 4 ≤ k)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m) :
    |2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ m - 1| ≤ 1 / (4 * (k : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hm_le : (m : ℝ) ≤ Real.log 2 * (2 : ℝ) ^ w := hm_eq ▸ Nat.floor_le (by positivity)
  have hm_gt : Real.log 2 * (2 : ℝ) ^ w - 1 < (m : ℝ) := by
    rw [hm_eq]; linarith [Nat.lt_floor_add_one (Real.log 2 * (2 : ℝ) ^ w)]
  set t := (2 : ℝ)⁻¹ ^ w
  have ht_pos : 0 < t := by positivity
  have hm_ge32 : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 32 ≤ m)
  have ht_le_half : t ≤ 1 / 2 := by
    dsimp only [t]; rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hmt_le : (m : ℝ) * t ≤ Real.log 2 := by
    dsimp only [t]; rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact hm_le
  have hmt_gt : Real.log 2 - t < (m : ℝ) * t := by
    dsimp only [t]; rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity), sub_mul,
      inv_mul_cancel₀ (by positivity)]; linarith
  have hpos1 : 0 < 1 - t := by linarith
  have hp_hi : (1 - t) ^ m ≤ 1 / 2 + t := by
    have h1 : (1 - t) ^ m ≤ Real.exp (-((m : ℝ) * t)) := by
      calc (1 - t) ^ m ≤ (Real.exp (-t)) ^ m :=
            pow_le_pow_left₀ hpos1.le (by linarith [Real.add_one_le_exp (-t)]) m
        _ = Real.exp (-((m : ℝ) * t)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h2 : Real.exp (-((m : ℝ) * t)) ≤ (1 / 2 : ℝ) * Real.exp t := by
      calc Real.exp (-((m : ℝ) * t)) ≤ Real.exp (-Real.log 2 + t) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (1 / 2 : ℝ) * Real.exp t := by
            rw [Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    have h3 : Real.exp t ≤ 1 + 2 * t := by
      have hinv : 1 - t ≤ (Real.exp t)⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-t)]
      have hle : Real.exp t ≤ (1 - t)⁻¹ := (le_inv_comm₀ hpos1 (Real.exp_pos t)).mp hinv
      exact hle.trans (by rw [inv_le_iff_one_le_mul₀ hpos1]; nlinarith)
    linarith
  have hp_lo : 1 / 2 - t ≤ (1 - t) ^ m := by
    have h1 : Real.exp (-(t + 2 * t ^ 2)) ≤ 1 - t := by
      have hinv : (1 - t)⁻¹ ≤ Real.exp (t + 2 * t ^ 2) :=
        (show (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 by rw [inv_le_iff_one_le_mul₀ hpos1]; nlinarith).trans
          (by linarith [Real.add_one_le_exp (t + 2 * t ^ 2)])
      rw [Real.exp_neg]; exact (inv_le_comm₀ hpos1 (Real.exp_pos _)).mp hinv
    have h2 : Real.exp (-(Real.log 2 + 2 * Real.log 2 * t)) ≤ (1 - t) ^ m := by
      calc Real.exp (-(Real.log 2 + 2 * Real.log 2 * t))
          ≤ Real.exp (-((m : ℝ) * (t + 2 * t ^ 2))) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Real.exp (-(t + 2 * t ^ 2))) ^ m := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ (1 - t) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h1 m
    have h3 : Real.exp (-(Real.log 2 + 2 * Real.log 2 * t)) =
        (1 / 2 : ℝ) * Real.exp (-(2 * Real.log 2 * t)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    nlinarith [Real.add_one_le_exp (-(2 * Real.log 2 * t))]
  have h2t : 2 * t ≤ 1 / (4 * (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hm8' : 8 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    rw [le_div_iff₀ (by positivity)]; nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem chebTribesBlock_moments {k m w : ℕ} (hk : 4 ≤ k)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m) :
    |𝔼 u, chebTribesBlock k m w u| ≤ 1 / (k : ℝ) ∧
    1 - 3 / (2 * (k : ℝ)) ≤ 𝔼 u, chebTribesBlock k m w u ^ 2 := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp0_eq := tribes_zero_prob_eq m w
  have hp0_close := tribes_p0_close hk hm_eq hm8
  let ind0 (u : (Fin m × Fin w) → Bool) : ℝ := if tribesCount m w u = 0 then 1 else 0
  have hmean : |𝔼 u, chebTribesBlock k m w u| ≤ 1 / (k : ℝ) := by
    have hdiff (u : (Fin m × Fin w) → Bool) :
        |chebTribesBlock k m w u - (1 - 2 * ind0 u)| ≤ 3 / (4 * (k : ℝ)) := by
      obtain ⟨hz, hpos, _⟩ := chebTribesBlock_range hk hm8 u
      rcases tribesCount_eq_zero_or_ge_one u with hs0 | hs1
      · simp only [ind0, hs0, ↓reduceIte, hz hs0]; norm_num; positivity
      · have hne : tribesCount m w u ≠ 0 := by linarith
        obtain ⟨hlo, hhi⟩ := hpos hs1
        simp only [ind0, hne, ↓reduceIte, mul_zero, sub_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : |𝔼 u, (chebTribesBlock k m w u - (1 - 2 * ind0 u))| ≤ 3 / (4 * (k : ℝ)) :=
      (abs_expect_le univ _).trans (expect_le univ_nonempty fun u _ => hdiff u)
    have h2 : 𝔼 u, (chebTribesBlock k m w u - (1 - 2 * ind0 u)) =
        (𝔼 u, chebTribesBlock k m w u) + (2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ m - 1) := by
      rw [expect_sub_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect, hp0_eq]; ring
    rw [h2] at h1
    have hsum4 : 1 / (4 * (k : ℝ)) + 3 / (4 * (k : ℝ)) = 1 / (k : ℝ) := by ring
    linarith [abs_sub_abs_le_abs_add (𝔼 u, chebTribesBlock k m w u)
      (2 * (1 - (2 : ℝ)⁻¹ ^ w) ^ m - 1)]
  have hsq : 1 - 3 / (2 * (k : ℝ)) ≤ 𝔼 u, chebTribesBlock k m w u ^ 2 := by
    have h34 : 3 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hpt (u : (Fin m × Fin w) → Bool) :
        (1 - 3 / (4 * (k : ℝ))) ^ 2 ≤ chebTribesBlock k m w u ^ 2 := by
      obtain ⟨hz, hpos, _⟩ := chebTribesBlock_range hk hm8 u
      rcases tribesCount_eq_zero_or_ge_one u with hs0 | hs1
      · rw [hz hs0]; nlinarith [show (0 : ℝ) ≤ 3 / (4 * (k : ℝ)) by positivity]
      · exact pow_le_pow_left₀ (by linarith) (hpos hs1).1 2
    have havg : (1 - 3 / (4 * (k : ℝ))) ^ 2 ≤ 𝔼 u, chebTribesBlock k m w u ^ 2 := by
      simpa using Finset.expect_le_expect (s := univ) (fun u _ => hpt u)
    have halg : (1 - 3 / (4 * (k : ℝ))) ^ 2 =
        1 - 3 / (2 * (k : ℝ)) + (3 / (4 * (k : ℝ))) ^ 2 := by ring
    nlinarith [sq_nonneg (3 / (4 * (k : ℝ)))]
  exact ⟨hmean, hsq⟩

private theorem chebTribesBlock_inf_le {k m w : ℕ} (hk : 4 ≤ k) (hm8 : 8 * k ≤ m)
    (p : Fin m × Fin w) :
    influence p (chebTribesBlock k m w) ≤ (2 : ℝ)⁻¹ ^ (w - 1) := by
  rcases p with ⟨t₀, c₀⟩
  have hpt (u : (Fin m × Fin w) → Bool) :
      derivative (t₀, c₀) (chebTribesBlock k m w) u ^ 2 ≤
        ∏ c ∈ univ.erase c₀, bitVal ℝ (u (t₀, c)) := by
    by_cases hall : ∀ c ∈ univ.erase c₀, u (t₀, c) = true
    · rw [prod_eq_one fun c hc => by simp [hall c hc, bitVal]]
      have h1 := (chebTribesBlock_range hk hm8 (update u (t₀, c₀) false)).2.2
      have h2 := (chebTribesBlock_range hk hm8 (update u (t₀, c₀) true)).2.2
      have hd_abs : |derivative (t₀, c₀) (chebTribesBlock k m w) u| ≤ 1 := by
        rw [derivative, abs_div, abs_two]
        linarith [abs_sub (chebTribesBlock k m w (update u (t₀, c₀) false))
          (chebTribesBlock k m w (update u (t₀, c₀) true))]
      nlinarith [abs_le.mp hd_abs]
    · push Not at hall; obtain ⟨c₁, hc₁, hne⟩ := hall
      have hne0 : c₁ ≠ c₀ := (mem_erase.mp hc₁).1
      have hprod0 : ∏ c ∈ univ.erase c₀, bitVal ℝ (u (t₀, c)) = 0 :=
        prod_eq_zero hc₁ (by simp [Bool.eq_false_iff.mpr hne, bitVal])
      have hsame : tribesCount m w (update u (t₀, c₀) false) =
          tribesCount m w (update u (t₀, c₀) true) := by
        refine sum_congr rfl fun t _ => ?_
        by_cases ht : t = t₀
        · subst ht
          have hp0 (b : Bool) : ∏ c : Fin w, bitVal ℝ (update u (t, c₀) b (t, c)) = 0 :=
            prod_eq_zero (mem_univ c₁) (by
              rw [update_of_ne (by intro h; exact hne0 (Prod.mk.inj h).2)]
              simp [Bool.eq_false_iff.mpr hne, bitVal])
          rw [hp0 false, hp0 true]
        · exact prod_congr rfl fun c _ => by
            rw [update_of_ne (by intro h; exact ht (Prod.mk.inj h).1),
              update_of_ne (by intro h; exact ht (Prod.mk.inj h).1)]
      have hd0 : derivative (t₀, c₀) (chebTribesBlock k m w) u = 0 := by
        simp only [derivative, chebTribesBlock, hsame, sub_self, zero_div]
      rw [hd0, hprod0]; norm_num
  refine (Finset.expect_le_expect fun u _ => hpt u).trans_eq ?_
  have hcur : (𝔼 u : (Fin m × Fin w) → Bool, ∏ c ∈ univ.erase c₀, bitVal ℝ (u (t₀, c))) =
      𝔼 v : Fin m → Fin w → Bool, ∏ t : Fin m,
        (if t = t₀ then ∏ c ∈ univ.erase c₀, bitVal ℝ (v t c) else 1) := by
    refine Fintype.expect_equiv (Equiv.curry (Fin m) (Fin w) Bool) _ _ fun u => ?_
    rw [prod_ite_eq' univ t₀]; simp [Equiv.curry]
  rw [hcur, expect_pi_prod (fun (t : Fin m) (r : Fin w → Bool) =>
      if t = t₀ then ∏ c ∈ univ.erase c₀, bitVal ℝ (r c) else 1), prod_eq_single t₀]
  · simp only [↓reduceIte]
    have heq (r : Fin w → Bool) : ∏ c ∈ univ.erase c₀, bitVal ℝ (r c) =
        ∏ c : Fin w, (if c = c₀ then (1 : ℝ) else bitVal ℝ (r c)) := by
      rw [← mul_prod_erase univ _ (mem_univ c₀), ite_eq_left rfl, one_mul]
      exact prod_congr rfl fun c hc => by rw [ite_eq_right (mem_erase.mp hc).1]
    simp_rw [heq]
    rw [expect_pi_prod (fun (c : Fin w) (b : Bool) => if c = c₀ then (1 : ℝ) else bitVal ℝ b),
      ← mul_prod_erase univ _ (mem_univ c₀)]
    simp only [↓reduceIte, Fintype.expect_const, one_mul]
    have hbit (c : Fin w) (hc : c ∈ univ.erase c₀) :
        (𝔼 b : Bool, if c = c₀ then (1 : ℝ) else bitVal ℝ b) = (2 : ℝ)⁻¹ := by
      simp only [(mem_erase.mp hc).1, ↓reduceIte]; rw [Fintype.expect_bool]; simp [bitVal]
    rw [prod_congr rfl hbit, prod_const, card_erase_of_mem (mem_univ c₀), card_univ,
      Fintype.card_fin]
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (mem_univ t₀) h

private theorem derivative_chebTribesAddr_leaf (k m w : ℕ) (ℓ : Fin k → Bool)
    (z : ((Fin k × (Fin m × Fin w)) ⊕ (Fin k → Bool)) → Bool) :
    derivative (Sum.inr ℓ) (chebTribesAddr k m w) z =
      chebTribesWeight k m w ℓ (fun s p => z (Sum.inl (s, p))) := by
  simp only [derivative, chebTribesAddr, update_of_ne Sum.inl_ne_inr, ← sum_sub_distrib, sum_div]
  rw [sum_eq_single ℓ]
  · rw [update_self, update_self, signVal_false, signVal_true]; ring
  · intro ℓ' _ hne
    rw [update_of_ne (by intro h; exact hne (Sum.inr.inj h)),
      update_of_ne (by intro h; exact hne (Sum.inr.inj h))]; ring
  · intro h; exact absurd (mem_univ ℓ) h

private theorem influence_chebTribesAddr_leaf_eq (k m w : ℕ) (ℓ : Fin k → Bool) :
    influence (Sum.inr ℓ) (chebTribesAddr k m w) =
      ∏ s : Fin k, (1 + 2 * signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u) +
        (𝔼 u, chebTribesBlock k m w u ^ 2)) / 4 := by
  simp only [influence, derivative_chebTribesAddr_leaf]
  rw [expect_sum_arrow]; simp only [Sum.elim]; simp_rw [Fintype.expect_const]
  have hcur : (𝔼 x : (Fin k × (Fin m × Fin w)) → Bool,
      chebTribesWeight k m w ℓ (fun s p => x (s, p)) ^ 2) =
      𝔼 x : Fin k → (Fin m × Fin w) → Bool,
        ∏ s : Fin k, ((1 + signVal (ℓ s) * chebTribesBlock k m w (x s)) / 2) ^ 2 := by
    refine Fintype.expect_equiv (Equiv.curry (Fin k) (Fin m × Fin w) Bool) _ _ fun x => ?_
    simp only [chebTribesWeight, Equiv.curry_apply, prod_pow]; rfl
  rw [hcur, expect_pi_prod (fun s u => ((1 + signVal (ℓ s) * chebTribesBlock k m w u) / 2) ^ 2)]
  refine prod_congr rfl fun s _ => ?_
  have hsq_s : signVal (ℓ s) ^ 2 = 1 := by cases ℓ s <;> simp [signVal]
  have hexp (u : (Fin m × Fin w) → Bool) :
      ((1 + signVal (ℓ s) * chebTribesBlock k m w u) / 2) ^ 2 =
        (1 / 4 : ℝ) + (2 * signVal (ℓ s) / 4) * chebTribesBlock k m w u +
          (1 / 4 : ℝ) * chebTribesBlock k m w u ^ 2 := by
    calc ((1 + signVal (ℓ s) * chebTribesBlock k m w u) / 2) ^ 2
        = (1 + 2 * signVal (ℓ s) * chebTribesBlock k m w u +
            signVal (ℓ s) ^ 2 * chebTribesBlock k m w u ^ 2) / 4 := by ring
      _ = _ := by rw [hsq_s]; ring
  simp_rw [hexp, expect_add_distrib, Fintype.expect_const, ← mul_expect]; ring

private theorem one_sub_seven_div_four_pow_ge {n : ℕ} (hn : 4 ≤ n) :
    (9 / 16 : ℝ) ^ 4 ≤ (1 - 7 / (4 * (n : ℝ))) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    set a := 1 - 7 / (4 * (n : ℝ))
    set b := 1 - 7 / (4 * ((n + 1 : ℕ) : ℝ))
    have ha_pos : 0 < a := by dsimp only [a]; rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hden_pos : (0 : ℝ) < (4 * (n : ℝ) - 7) * ((n : ℝ) + 1) := by nlinarith
    have hba : b / a = 1 + 7 / ((4 * (n : ℝ) - 7) * ((n : ℝ) + 1)) := by
      dsimp only [a, b]; push_cast
      field_simp [hn_pos.ne', (by linarith : 4 * (n : ℝ) - 7 ≠ 0), (by linarith : (n : ℝ) + 1 ≠ 0)]
      ring
    have h1_a : 1 / a = 1 + ((n + 1 : ℕ) : ℝ) * (7 / ((4 * (n : ℝ) - 7) * ((n : ℝ) + 1))) := by
      dsimp only [a]; push_cast
      field_simp [hn_pos.ne', (by linarith : 4 * (n : ℝ) - 7 ≠ 0), (by linarith : (n : ℝ) + 1 ≠ 0)]
      ring
    have hbern : 1 / a ≤ b ^ (n + 1) / a ^ (n + 1) := by
      rw [← div_pow, h1_a, hba]
      exact one_add_mul_le_pow (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 7) hden_pos.le]) _
    have hstep : a ^ n ≤ b ^ (n + 1) := by
      have ha_pow : 0 < a ^ (n + 1) := pow_pos ha_pos _
      have hmul := mul_le_mul_of_nonneg_right hbern ha_pow.le
      rw [div_mul_cancel₀ _ ha_pow.ne', pow_succ', one_div,
        inv_mul_cancel_left₀ ha_pos.ne'] at hmul
      exact hmul
    exact ih.trans hstep

private theorem chebTribesAddr_leaf_inf_bounds {k m w : ℕ} (hk : 4 ≤ k)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m) (ℓ : Fin k → Bool) :
    (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ k < influence (Sum.inr ℓ) (chebTribesAddr k m w) ∧
    influence (Sum.inr ℓ) (chebTribesAddr k m w) ≤ Real.exp 1 * (2 : ℝ)⁻¹ ^ k := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨hmean, hsq⟩ := chebTribesBlock_moments hk hm_eq hm8
  have hinf_eq := influence_chebTribesAddr_leaf_eq k m w ℓ
  have habs_s (s : Fin k) : |signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u)| ≤ 1 / (k : ℝ) := by
    rw [abs_mul, show |signVal (ℓ s)| = 1 by cases ℓ s <;> simp [signVal], one_mul]; exact hmean
  constructor
  · have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - 7 / (4 * (k : ℝ))) := by
      have : 7 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hlo : ((1 / 2 : ℝ) * (1 - 7 / (4 * (k : ℝ)))) ^ k ≤
        influence (Sum.inr ℓ) (chebTribesAddr k m w) := by
      rw [hinf_eq]
      calc ((1 / 2 : ℝ) * (1 - 7 / (4 * (k : ℝ)))) ^ k
          = ∏ _s : Fin k, ((1 / 2 : ℝ) * (1 - 7 / (4 * (k : ℝ)))) := by
            rw [prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod_nonneg (univ : Finset (Fin k)) (fun _ _ => hnn) fun s _ => by
            have halg : (1 / 2 : ℝ) * (1 - 7 / (4 * (k : ℝ))) =
                (1 - 2 * (1 / (k : ℝ)) + (1 - 3 / (2 * (k : ℝ)))) / 4 := by ring
            linarith [(abs_le.mp (habs_s s)).1]
    rw [mul_pow, one_div] at hlo
    have h2pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have hgt : (1 / 10 : ℝ) < (9 / 16 : ℝ) ^ 4 := by norm_num
    calc (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ k
        < (9 / 16 : ℝ) ^ 4 * (2 : ℝ)⁻¹ ^ k := mul_lt_mul_of_pos_right hgt h2pos
      _ ≤ (1 - 7 / (4 * (k : ℝ))) ^ k * (2 : ℝ)⁻¹ ^ k :=
          mul_le_mul_of_nonneg_right (one_sub_seven_div_four_pow_ge hk) h2pos.le
      _ ≤ influence (Sum.inr ℓ) (chebTribesAddr k m w) := by linarith
  · have hsq1 : 𝔼 u, chebTribesBlock k m w u ^ 2 ≤ 1 :=
      expect_le univ_nonempty fun u _ => by
        have := abs_le.mp (chebTribesBlock_range hk hm8 u).2.2; nlinarith
    have hfac_nn (s : Fin k) :
        0 ≤ (1 + 2 * signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u) +
          (𝔼 u, chebTribesBlock k m w u ^ 2)) / 4 := by
      have : 7 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have halg : (1 / 2 : ℝ) * (1 - 7 / (4 * (k : ℝ))) =
          (1 - 2 * (1 / (k : ℝ)) + (1 - 3 / (2 * (k : ℝ)))) / 4 := by ring
      linarith [(abs_le.mp (habs_s s)).1]
    have hhi : influence (Sum.inr ℓ) (chebTribesAddr k m w) ≤
        ((1 / 2 : ℝ) * (1 + 1 / (k : ℝ))) ^ k := by
      rw [hinf_eq]
      calc ∏ s : Fin k, (1 + 2 * signVal (ℓ s) * (𝔼 u, chebTribesBlock k m w u) +
              (𝔼 u, chebTribesBlock k m w u ^ 2)) / 4
          ≤ ∏ _s : Fin k, ((1 / 2 : ℝ) * (1 + 1 / (k : ℝ))) :=
            prod_le_prod_nonneg (univ : Finset (Fin k)) (fun s _ => hfac_nn s) fun s _ => by
              have halg : (1 / 2 : ℝ) * (1 + 1 / (k : ℝ)) =
                  (1 + 2 * (1 / (k : ℝ)) + 1) / 4 := by ring
              linarith [(abs_le.mp (habs_s s)).2]
        _ = ((1 / 2 : ℝ) * (1 + 1 / (k : ℝ))) ^ k := by
            rw [prod_const, card_univ, Fintype.card_fin]
    have hexp1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
        _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp [hk_pos.ne']
    rw [mul_pow, one_div] at hhi
    exact hhi.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp1 (by positivity))

private theorem chebTribesAddr_addr_inf_le {k m w : ℕ} (hk : 4 ≤ k) (hw : 1 ≤ w)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m)
    (s₀ : Fin k) (p₀ : Fin m × Fin w) :
    influence (Sum.inl (s₀, p₀)) (chebTribesAddr k m w) ≤ Real.log 2 / (m : ℝ) := by
  have hsum_other (x : Fin k → (Fin m × Fin w) → Bool) :
      ∑ ℓ : Fin k → Bool,
        ∏ s ∈ univ.erase s₀, ((1 + signVal (ℓ s) * chebTribesBlock k m w (x s)) / 2) ^ 2 ≤ 2 := by
    let φ (s : Fin k) (b : Bool) : ℝ :=
      if s = s₀ then 1 else ((1 + signVal b * chebTribesBlock k m w (x s)) / 2) ^ 2
    have hlhs : ∑ ℓ : Fin k → Bool,
        ∏ s ∈ univ.erase s₀, ((1 + signVal (ℓ s) * chebTribesBlock k m w (x s)) / 2) ^ 2 =
        ∑ ℓ : Fin k → Bool, ∏ s : Fin k, φ s (ℓ s) := by
      refine sum_congr rfl fun ℓ _ => ?_
      rw [← mul_prod_erase univ _ (mem_univ s₀)]
      simp only [φ, ↓reduceIte, one_mul]
      exact prod_congr rfl fun s hs => by rw [ite_eq_right (mem_erase.mp hs).1]
    rw [hlhs, ← Fintype.prod_sum φ, ← mul_prod_erase univ _ (mem_univ s₀)]
    have hs0 : ∑ b : Bool, φ s₀ b = 2 := by simp [φ]
    rw [hs0]
    have hrest : ∏ s ∈ univ.erase s₀, ∑ b : Bool, φ s b ≤ 1 := by
      calc ∏ s ∈ univ.erase s₀, ∑ b : Bool, φ s b
          ≤ ∏ _s ∈ univ.erase s₀, (1 : ℝ) := prod_le_prod_nonneg (univ.erase s₀)
            (fun s hs => sum_nonneg fun b _ => by
              simp only [φ, ite_eq_right (mem_erase.mp hs).1]; positivity)
            fun s hs => by
              rw [Fintype.sum_bool]
              simp only [φ, ite_eq_right (mem_erase.mp hs).1, signVal_false, signVal_true]
              have := abs_le.mp (chebTribesBlock_range hk hm8 (x s)).2.2; nlinarith
        _ = 1 := by simp
    linarith
  have hinf_le_half : influence (Sum.inl (s₀, p₀)) (chebTribesAddr k m w) ≤
      (1 / 2 : ℝ) * influence p₀ (chebTribesBlock k m w) := by
    rw [influence, expect_sum_arrow]
    have hinner (x : (Fin k × (Fin m × Fin w)) → Bool) :
        (𝔼 y : (Fin k → Bool) → Bool,
          derivative (Sum.inl (s₀, p₀)) (chebTribesAddr k m w) (Sum.elim x y) ^ 2) ≤
          (1 / 2 : ℝ) * derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)) ^ 2 := by
      let c (ℓ : Fin k → Bool) : ℝ :=
        (signVal (ℓ s₀) / 2) * derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)) *
          ∏ s ∈ univ.erase s₀, (1 + signVal (ℓ s) * chebTribesBlock k m w (fun p => x (s, p))) / 2
      have hd_eq (y : (Fin k → Bool) → Bool) :
          derivative (Sum.inl (s₀, p₀)) (chebTribesAddr k m w) (Sum.elim x y) =
            ∑ ℓ : Fin k → Bool, signVal (y ℓ) * c ℓ := by
        simp only [derivative, chebTribesAddr, update_of_ne Sum.inr_ne_inl, ← sum_sub_distrib,
          sum_div]
        refine sum_congr rfl fun ℓ _ => ?_
        have hwt (b : Bool) : chebTribesWeight k m w ℓ
            (fun s p => update (Sum.elim x y) (Sum.inl (s₀, p₀)) b (Sum.inl (s, p))) =
            ((1 + signVal (ℓ s₀) * chebTribesBlock k m w (update (fun p => x (s₀, p)) p₀ b)) / 2) *
              ∏ s ∈ univ.erase s₀,
                (1 + signVal (ℓ s) * chebTribesBlock k m w (fun p => x (s, p))) / 2 := by
          rw [chebTribesWeight, ← mul_prod_erase univ _ (mem_univ s₀)]
          congr 1
          · have harg : (fun p => update (Sum.elim x y) (Sum.inl (s₀, p₀)) b (Sum.inl (s₀, p))) =
                update (fun p => x (s₀, p)) p₀ b := by
              funext p; by_cases hp : p = p₀
              · subst hp; simp
              · rw [update_of_ne (by intro h; exact hp (Prod.mk.inj (Sum.inl.inj h)).2),
                  update_of_ne hp]; rfl
            rw [harg]
          · refine prod_congr rfl fun s hs => ?_
            have hsne : s ≠ s₀ := (mem_erase.mp hs).1
            have harg : (fun p => update (Sum.elim x y) (Sum.inl (s₀, p₀)) b (Sum.inl (s, p))) =
                fun p => x (s, p) := by
              funext p
              rw [update_of_ne (by intro h; exact hsne (Prod.mk.inj (Sum.inl.inj h)).1)]; rfl
            rw [harg]
        rw [hwt false, hwt true]; dsimp only [c, derivative]; simp [Sum.elim]; ring
      simp_rw [hd_eq]; rw [expect_sq_sum_signVal c]
      have hc_sq (ℓ : Fin k → Bool) : c ℓ ^ 2 =
          (1 / 4 : ℝ) * derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)) ^ 2 *
            ∏ s ∈ univ.erase s₀,
              ((1 + signVal (ℓ s) * chebTribesBlock k m w (fun p => x (s, p))) / 2) ^ 2 := by
        dsimp only [c]
        have hs1 : signVal (ℓ s₀) ^ 2 = 1 := by cases ℓ s₀ <;> simp [signVal]
        rw [mul_pow, mul_pow, div_pow, hs1, prod_pow]; ring
      simp_rw [hc_sq, ← mul_sum]
      nlinarith [hsum_other (fun s p => x (s, p)),
        sq_nonneg (derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)))]
    refine (Finset.expect_le_expect fun x _ => hinner x).trans_eq ?_
    rw [← mul_expect]; congr 1
    have hcur : (𝔼 x : (Fin k × (Fin m × Fin w)) → Bool,
        derivative p₀ (chebTribesBlock k m w) (fun p => x (s₀, p)) ^ 2) =
        𝔼 v : Fin k → (Fin m × Fin w) → Bool, ∏ s : Fin k,
          (if s = s₀ then derivative p₀ (chebTribesBlock k m w) (v s) ^ 2 else 1) := by
      refine Fintype.expect_equiv (Equiv.curry (Fin k) (Fin m × Fin w) Bool) _ _ fun x => ?_
      rw [prod_ite_eq' univ s₀]; simp only [mem_univ, ↓reduceIte, Equiv.curry_apply]; rfl
    rw [hcur, expect_pi_prod (fun (s : Fin k) (v : (Fin m × Fin w) → Bool) =>
      if s = s₀ then derivative p₀ (chebTribesBlock k m w) v ^ 2 else 1), prod_eq_single s₀]
    · simp only [↓reduceIte, influence]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (mem_univ s₀) h
  have hpow : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (w - 1) = (2 : ℝ)⁻¹ ^ w := by
    cases w with | zero => omega | succ w => simp [pow_succ']
  have hm_le : (m : ℝ) ≤ Real.log 2 * (2 : ℝ) ^ w := hm_eq ▸ Nat.floor_le (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hfinal : (2 : ℝ)⁻¹ ^ w ≤ Real.log 2 / (m : ℝ) := by
    rw [inv_pow, le_div_iff₀ hm_pos, inv_mul_le_iff₀ (by positivity)]; linarith
  exact hinf_le_half.trans (by
    linarith [chebTribesBlock_inf_le hk hm8 p₀, hpow, hfinal])

private theorem chebTribesAddr_deg_and_range {k m w : ℕ} (hk : 4 ≤ k) (hm8 : 8 * k ≤ m) :
    chebTribesAddr k m w ∈ lowDegree ℝ _ (k * (chebTribesDeg k m * w) + 1) ∧
    ∀ z, |chebTribesAddr k m w z| ≤ 1 := by
  constructor
  · have hfn : chebTribesAddr k m w = ∑ ℓ : Fin k → Bool,
        (fun z => signVal (z (Sum.inr ℓ))) *
          ∏ s : Fin k, fun z =>
            (1 + signVal (ℓ s) * chebTribesBlock k m w (fun q => z (Sum.inl (s, q)))) / 2 := by
      funext z; simp [chebTribesAddr, chebTribesWeight, Finset.sum_apply, Finset.prod_apply]
    rw [hfn]
    refine sum_mem_lowDegree _ fun ℓ _ => ?_
    have hprod : (∏ s : Fin k, fun z : ((Fin k × (Fin m × Fin w)) ⊕ (Fin k → Bool)) → Bool =>
        (1 + signVal (ℓ s) * chebTribesBlock k m w (fun q => z (Sum.inl (s, q)))) / 2) ∈
        lowDegree ℝ _ (k * (chebTribesDeg k m * w)) := by
      simpa [card_univ] using prod_mem_lowDegree (R := ℝ) (a := chebTribesDeg k m * w)
        (univ : Finset (Fin k))
        (f := fun s z => (1 + signVal (ℓ s) *
          chebTribesBlock k m w (fun q => z (Sum.inl (s, q)))) / 2) fun s _ => by
          let e : (Fin m × Fin w) ↪ ((Fin k × (Fin m × Fin w)) ⊕ (Fin k → Bool)) :=
            ⟨fun q => Sum.inl (s, q), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩
          have hq := comp_emb_mem_lowDegree e (chebTribesBlock_deg k m w)
          have hlin : (fun z : ((Fin k × (Fin m × Fin w)) ⊕ (Fin k → Bool)) → Bool =>
              (1 + signVal (ℓ s) * chebTribesBlock k m w (fun q => z (Sum.inl (s, q)))) / 2) =
              (1 / 2 : ℝ) • ((fun _ => (1 : ℝ)) +
                signVal (ℓ s) • fun z => chebTribesBlock k m w (z ∘ e)) := by
            funext z; change _ = (1 / 2 : ℝ) * (1 + signVal (ℓ s) *
              chebTribesBlock k m w (fun q => z (Sum.inl (s, q)))); ring
          rw [hlin]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _ (const_mem_lowDegree _ 1)
            (Submodule.smul_mem _ _ hq))
    simpa [Nat.add_comm] using mul_mem_lowDegree (signVal_mem_lowDegree (Sum.inr ℓ)) hprod
  · intro z
    have hw_nn (ℓ : Fin k → Bool) :
        0 ≤ chebTribesWeight k m w ℓ (fun s q => z (Sum.inl (s, q))) :=
      prod_nonneg fun s _ => by
        have hq := abs_le.mp (chebTribesBlock_range hk hm8 (fun q => z (Sum.inl (s, q)))).2.2
        cases ℓ s <;> simp only [signVal_false, signVal_true] <;> linarith
    have hw_sum : ∑ ℓ : Fin k → Bool,
        chebTribesWeight k m w ℓ (fun s q => z (Sum.inl (s, q))) = 1 := by
      let ψ (s : Fin k) (b : Bool) : ℝ :=
        (1 + signVal b * chebTribesBlock k m w (fun q => z (Sum.inl (s, q)))) / 2
      change ∑ ℓ : Fin k → Bool, ∏ s : Fin k, ψ s (ℓ s) = 1
      rw [← Fintype.prod_sum ψ]
      refine prod_eq_one fun s _ => ?_
      rw [Fintype.sum_bool]; simp only [ψ, signVal_false, signVal_true]; ring
    calc |chebTribesAddr k m w z|
        ≤ ∑ ℓ : Fin k → Bool,
            |signVal (z (Sum.inr ℓ)) * chebTribesWeight k m w ℓ (fun s q => z (Sum.inl (s, q)))| :=
          abs_sum_le_sum_abs _ _
      _ = ∑ ℓ : Fin k → Bool, chebTribesWeight k m w ℓ (fun s q => z (Sum.inl (s, q))) :=
          sum_congr rfl fun ℓ _ => by
            rw [abs_mul, show |signVal (z (Sum.inr ℓ))| = 1 by cases z _ <;> simp [signVal],
              one_mul, abs_of_nonneg (hw_nn ℓ)]
      _ = 1 := hw_sum

private theorem chebTribesAddr_var_eq (k m w : ℕ) :
    𝔼 z, (chebTribesAddr k m w z - 𝔼 z', chebTribesAddr k m w z') ^ 2 =
      ∑ ℓ : Fin k → Bool, influence (Sum.inr ℓ) (chebTribesAddr k m w) := by
  have hmean0 : 𝔼 z, chebTribesAddr k m w z = 0 := by
    rw [expect_sum_arrow]
    refine expect_eq_zero fun x _ => ?_
    simp only [chebTribesAddr, Sum.elim]; rw [expect_sum_comm]
    refine sum_eq_zero fun ℓ _ => ?_
    rw [← expect_mul, ← Fintype.expect_expect_update (fun y => signVal (y ℓ)) ℓ]
    have h0 : 𝔼 y : (Fin k → Bool) → Bool, 𝔼 b : Bool, signVal (update y ℓ b ℓ) = 0 :=
      expect_eq_zero fun y _ => by
        rw [Fintype.expect_bool, update_self, update_self, signVal_false, signVal_true]; ring
    rw [h0, zero_mul]
  rw [hmean0]; simp only [sub_zero]; rw [expect_sum_arrow]
  have hinner (x : (Fin k × (Fin m × Fin w)) → Bool) :
      (𝔼 y : (Fin k → Bool) → Bool, chebTribesAddr k m w (Sum.elim x y) ^ 2) =
        ∑ ℓ : Fin k → Bool, chebTribesWeight k m w ℓ (fun s q => x (s, q)) ^ 2 :=
    expect_sq_sum_signVal fun ℓ => chebTribesWeight k m w ℓ (fun s q => x (s, q))
  simp_rw [hinner, expect_sum_comm]
  refine sum_congr rfl fun ℓ _ => ?_
  simp only [influence, derivative_chebTribesAddr_leaf]
  rw [expect_sum_arrow]; simp only [Sum.elim]; simp_rw [Fintype.expect_const]

/-- **Low-Influence `ℓ_p`-Influence Obstruction.**
For every `k ≥ 4`, `w ≥ 1`, `m = ⌊(ln 2) 2^w⌋ ≥ 8 k`, and `p > 0`, `H := chebTribesAddr k m w`
satisfies:
1. `H` has multilinear degree at most `k * (chebTribesDeg k m * w) + 1`,
2. `|H z| ≤ 1` for all `z`,
3. `1 / 10 < Var[H]`,
4. `∀ i, Inf_i[H] ≤ max (ln 2 / m) (e · 2^{-k})`,
5. `10^{-p} 2^{k (1 - p)} < ∑_i Inf_i[H]^p`. -/
theorem chebTribesAddr_properties {k m w : ℕ} (hk : 4 ≤ k) (hw : 1 ≤ w)
    (hm_eq : m = Nat.floor (Real.log 2 * (2 : ℝ) ^ w)) (hm8 : 8 * k ≤ m)
    {p : ℝ} (hp0 : 0 < p) :
    chebTribesAddr k m w ∈ lowDegree ℝ _ (k * (chebTribesDeg k m * w) + 1) ∧
    (∀ z, |chebTribesAddr k m w z| ≤ 1) ∧
    (1 / 10 : ℝ) < 𝔼 z, (chebTribesAddr k m w z - 𝔼 z', chebTribesAddr k m w z') ^ 2 ∧
    (∀ i, influence i (chebTribesAddr k m w) ≤
      max (Real.log 2 / (m : ℝ)) (Real.exp 1 * (2 : ℝ)⁻¹ ^ k)) ∧
    (10 : ℝ) ^ (-p) * (2 : ℝ) ^ ((k : ℝ) * (1 - p)) <
      ∑ i, influence i (chebTribesAddr k m w) ^ p := by
  obtain ⟨hdeg, hbnd⟩ := chebTribesAddr_deg_and_range (w := w) hk hm8
  have hvar_gt : (1 / 10 : ℝ) <
      𝔼 z, (chebTribesAddr k m w z - 𝔼 z', chebTribesAddr k m w z') ^ 2 := by
    rw [chebTribesAddr_var_eq]
    have hlt : ∑ _ℓ : Fin k → Bool, (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ k <
        ∑ ℓ : Fin k → Bool, influence (Sum.inr ℓ) (chebTribesAddr k m w) :=
      sum_lt_sum_of_nonempty univ_nonempty fun ℓ _ =>
        (chebTribesAddr_leaf_inf_bounds hk hm_eq hm8 ℓ).1
    have hval : ∑ _ℓ : Fin k → Bool, (1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ k = 1 / 10 := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]; field_simp
    rwa [hval] at hlt
  have hmax_inf : ∀ i, influence i (chebTribesAddr k m w) ≤
      max (Real.log 2 / (m : ℝ)) (Real.exp 1 * (2 : ℝ)⁻¹ ^ k) := by
    rintro (⟨s, q⟩ | ℓ)
    · exact (chebTribesAddr_addr_inf_le hk hw hm_eq hm8 s q).trans (le_max_left _ _)
    · exact (chebTribesAddr_leaf_inf_bounds hk hm_eq hm8 ℓ).2.trans (le_max_right _ _)
  have hlp : (10 : ℝ) ^ (-p) * (2 : ℝ) ^ ((k : ℝ) * (1 - p)) <
      ∑ i, influence i (chebTribesAddr k m w) ^ p := by
    have hsplit : ∑ ℓ : Fin k → Bool, influence (Sum.inr ℓ) (chebTribesAddr k m w) ^ p ≤
        ∑ i, influence i (chebTribesAddr k m w) ^ p := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => Real.rpow_nonneg (influence_nonneg _ _) p)
    have hlt : ∑ _ℓ : Fin k → Bool, ((1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ p <
        ∑ ℓ : Fin k → Bool, influence (Sum.inr ℓ) (chebTribesAddr k m w) ^ p :=
      sum_lt_sum_of_nonempty univ_nonempty fun ℓ _ =>
        Real.rpow_lt_rpow (by positivity) (chebTribesAddr_leaf_inf_bounds hk hm_eq hm8 ℓ).1 hp0
    have hval : ∑ _ℓ : Fin k → Bool, ((1 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ p =
        (10 : ℝ) ^ (-p) * (2 : ℝ) ^ ((k : ℝ) * (1 - p)) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Real.mul_rpow (by positivity) (by positivity)]
      have h1 : (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ (k : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      have h2 : ((1 / 10 : ℝ)) ^ p = (10 : ℝ) ^ (-p) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      have h3 : ((2 : ℝ)⁻¹ ^ k) ^ p = (2 : ℝ) ^ (-(k : ℝ) * p) := by
        rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_mul zero_le_two]
      rw [h1, h2, h3]
      calc (2 : ℝ) ^ (k : ℝ) * ((10 : ℝ) ^ (-p) * (2 : ℝ) ^ (-(k : ℝ) * p))
          = (10 : ℝ) ^ (-p) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * p)) := by ring
        _ = (10 : ℝ) ^ (-p) * (2 : ℝ) ^ ((k : ℝ) * (1 - p)) := by
            rw [← Real.rpow_add zero_lt_two]; congr 2; ring
    exact hval ▸ hlt.trans_le hsplit
  exact ⟨hdeg, hbnd, hvar_gt, hmax_inf, hlp⟩

/-- Explicit parameter regime witness: for `k ≥ 4` and
`w ≥ ⌈log(8 k / ln 2) / ln 2⌉ + 1`, `m := ⌊(ln 2) 2^w⌋` satisfies `8 k ≤ m` and `1 ≤ w`. -/
theorem chebTribesAddr_regime_exists {k w : ℕ} (hk : 4 ≤ k)
    (hw : Nat.ceil (Real.log (8 * (k : ℝ) / Real.log 2) / Real.log 2) + 1 ≤ w) :
    1 ≤ w ∧ 8 * k ≤ Nat.floor (Real.log 2 * (2 : ℝ) ^ w) := by
  refine ⟨by omega, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hceil : Real.log (8 * (k : ℝ) / Real.log 2) / Real.log 2 + 1 ≤ (w : ℝ) := by
    have h1 := Nat.le_ceil (Real.log (8 * (k : ℝ) / Real.log 2) / Real.log 2)
    have h2 : ((Nat.ceil (Real.log (8 * (k : ℝ) / Real.log 2) / Real.log 2) : ℕ) : ℝ) + 1 ≤
        (w : ℝ) := by exact_mod_cast hw
    linarith
  have hexp : 8 * (k : ℝ) / Real.log 2 * 2 ≤ (2 : ℝ) ^ w := by
    have hmul : Real.log (8 * (k : ℝ) / Real.log 2) + Real.log 2 ≤ Real.log 2 * (w : ℝ) := by
      have := (div_le_iff₀ hlog2).mp (by linarith :
        Real.log (8 * (k : ℝ) / Real.log 2) / Real.log 2 ≤ (w : ℝ) - 1)
      linarith
    have h := Real.exp_le_exp.mpr hmul
    rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log zero_lt_two,
      Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast] at h
    exact h
  have hge : ((8 * k : ℕ) : ℝ) ≤ Real.log 2 * (2 : ℝ) ^ w := by
    have hmul := mul_le_mul_of_nonneg_left hexp hlog2.le
    rw [show Real.log 2 * (8 * (k : ℝ) / Real.log 2 * 2) = 16 * (k : ℝ) by
      field_simp [hlog2.ne']; ring] at hmul
    push_cast; linarith
  exact Nat.le_floor hge

end Cslib.BitString
