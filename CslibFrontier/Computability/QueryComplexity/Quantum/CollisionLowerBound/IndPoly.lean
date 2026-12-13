/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Two-to-One Functions and Value-Query Indicator Polynomiality

Defines `IsTwoToOne` and `IsIndPolyMap`, proves the birthday-paradox injective-embedding count
`IsTwoToOne.card_injective_comp`, closure of `IsIndPolyMap` under constants, linear combinations,
finite expectations, and arbitrary composition, and shows that measuring a `T`-query quantum
value-query algorithm yields a degree-`2 * T` indicator-product map
(`measureProb_runValue_eq_sum_indProd`) [BealsBuhrmanCleveMoscaDeWolf2001].

## Main definitions

* `Cslib.Quantum.IsTwoToOne`: functions `Fin n → Fin n` whose every fiber has size `0` or `2`.
* `Cslib.Quantum.IsIndPolyMap`: functions `(Fin K → Fin N) → ℝ` representable as real linear
  combinations of `d`-fold point-evaluation indicator products.

## Main results

* `Cslib.Quantum.IsTwoToOne.card_fiber_eq_two`, `Cslib.Quantum.IsTwoToOne.comp_perm`: fiber-size
  `2` on image elements and permutation-orbit closure of `IsTwoToOne`.
* `Cslib.Quantum.IsTwoToOne.card_injective_comp`: exact birthday-paradox count of embeddings
  `e : Fin k ↪ Fin N` making `g ∘ e` injective.
* `Cslib.Quantum.IsIndPolyMap.{const,smul,add,sum,expect,comp}`: closure of `IsIndPolyMap d`.
* `Cslib.Quantum.measureProb_runValue_eq_sum_indProd`: `2 * T`-degree indicator-product
  representation of quantum value-query acceptance probabilities.

## References

* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum Lower Bounds by
  Polynomials*][BealsBuhrmanCleveMoscaDeWolf2001].
-/

public section

namespace Cslib.Quantum

open Finset
open scoped BigOperators

/-! ### `2`-to-`1` functions on `Fin n` and birthday-paradox embedding counts -/

/-- A function `f : Fin n → Fin n` is `2`-to-`1` when every range element has preimage size either
`0` or `2`. -/
@[expose] def IsTwoToOne {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ y : Fin n,
    (Finset.univ.filter fun x : Fin n => f x = y).card = 0 ∨
    (Finset.univ.filter fun x : Fin n => f x = y).card = 2

/-- Every element `f x` in the image of a `2`-to-`1` function `f : Fin n → Fin n` has preimage
cardinality `2`. -/
theorem IsTwoToOne.card_fiber_eq_two {n : ℕ} {f : Fin n → Fin n} (hf : IsTwoToOne f)
    (x : Fin n) :
    (Finset.univ.filter fun x' : Fin n => f x' = f x).card = 2 := by
  rcases hf (f x) with h0 | h2
  · have hpos : 0 < (Finset.univ.filter fun x' : Fin n => f x' = f x).card :=
      card_pos.2 ⟨x, by simp⟩
    omega
  · exact h2

/-- Pre- and post-composing a `2`-to-`1` function by permutations of `Fin n` preserves
`IsTwoToOne`. -/
theorem IsTwoToOne.comp_perm {n : ℕ} {f : Fin n → Fin n} (hf : IsTwoToOne f)
    (π σ : Equiv.Perm (Fin n)) : IsTwoToOne (σ ∘ f ∘ π) := by
  intro y
  have hbij : (Finset.univ.filter fun x : Fin n => (σ ∘ f ∘ π) x = y).card =
      (Finset.univ.filter fun x : Fin n => f x = σ.symm y).card := by
    refine Finset.card_bij (fun x _ => π x)
      (fun x hx => mem_filter.2 ⟨mem_univ _, by
        have h := (mem_filter.1 hx).2
        simp only [Function.comp] at h
        exact σ.injective (by simpa using h)⟩)
      (fun _ _ _ _ h => π.injective h)
      (fun z hz => ⟨π.symm z, mem_filter.2 ⟨mem_univ _, by
        have h := (mem_filter.1 hz).2
        simp [Function.comp, h]⟩, by simp⟩)
  rw [hbij]
  exact hf (σ.symm y)

/-- For a `2`-to-`1` map `g : Fin N → Fin N` and an embedding `e₀ : Fin k ↪ Fin N` with `g ∘ e₀`
injective, the preimage of `g (range e₀)` has cardinality `2 * k`. -/
private theorem card_preimage_image_twoToOne {N k : ℕ} {g : Fin N → Fin N}
    (hg : IsTwoToOne g) {e₀ : Fin k ↪ Fin N} (he₀ : Function.Injective (g ∘ e₀)) :
    (Finset.univ.filter fun x : Fin N => g x ∈ Finset.univ.image (g ∘ e₀)).card = 2 * k := by
  classical
  let forbImg : Finset (Fin N) := Finset.univ.image (g ∘ e₀)
  let forbDom : Finset (Fin N) := Finset.univ.filter fun x : Fin N => g x ∈ forbImg
  rw [Finset.card_eq_sum_card_fiberwise (s := forbDom) (t := forbImg) (f := g)
    (fun _ hx => (mem_filter.1 hx).2)]
  have h2 : ∀ y ∈ forbImg, (forbDom.filter fun x => g x = y).card = 2 := fun y hy => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    have hfilt : forbDom.filter (fun x => g x = g (e₀ i)) =
        Finset.univ.filter (fun x => g x = g (e₀ i)) :=
      Finset.ext fun x => by
        simp only [forbDom, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact fun hgx => hgx ▸ mem_image_of_mem (g ∘ e₀) (mem_univ i)
    dsimp only [Function.comp_apply]
    rw [hfilt]
    exact hg.card_fiber_eq_two (e₀ i)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
    Finset.card_image_of_injective _ he₀, Finset.card_fin, mul_comm]

/-- Exact birthday-paradox embedding count for a `2`-to-`1` function `g : Fin N → Fin N`: the
number of embeddings `e : Fin k ↪ Fin N` for which `g ∘ e` is injective equals
`∏ j ∈ range k, (N - 2 * j)` (both sides vanish when `2 * k > N`). -/
theorem IsTwoToOne.card_injective_comp {N k : ℕ} {g : Fin N → Fin N}
    (hg : IsTwoToOne g) :
    (Finset.univ.filter fun e : Fin k ↪ Fin N => Function.Injective (g ∘ e)).card =
      ∏ j ∈ range k, (N - 2 * j) := by
  classical
  induction k with
  | zero =>
    have h1 : (Finset.univ.filter fun e : Fin 0 ↪ Fin N => Function.Injective (g ∘ e)) = univ :=
      Finset.ext fun _ => by simp [Function.Injective]
    rw [h1, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_zero, prod_range_zero]
  | succ k ih =>
    rw [prod_range_succ, ← ih]
    let S₁ : Finset (Fin (k + 1) ↪ Fin N) := univ.filter fun e => Function.Injective (g ∘ e)
    let S₀ : Finset (Fin k ↪ Fin N) := univ.filter fun e => Function.Injective (g ∘ e)
    let proj (e : Fin (k + 1) ↪ Fin N) : Fin k ↪ Fin N :=
      ⟨fun i => e i.castSucc, fun _ _ h => Fin.castSucc_injective k (e.injective h)⟩
    have hmaps : ∀ e ∈ S₁, proj e ∈ S₀ := fun e he =>
      mem_filter.2 ⟨mem_univ _, fun _ _ h => Fin.castSucc_injective k ((mem_filter.1 he).2 h)⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) hmaps]
    have hfiber : ∀ e₀ ∈ S₀, (S₁.filter fun e => proj e = e₀).card = N - 2 * k := fun e₀ he₀ => by
      have he₀_inj : Function.Injective (g ∘ e₀) := (mem_filter.1 he₀).2
      let forbDom : Finset (Fin N) := univ.filter fun x => g x ∈ univ.image (g ∘ e₀)
      have hgood_card : (univ.filter fun x : Fin N => x ∉ forbDom).card = N - 2 * k := by
        have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (· ∈ forbDom)
        have hdom : (univ.filter fun x : Fin N => x ∈ forbDom) = forbDom :=
          Finset.ext fun _ => by simp
        rw [hdom, card_preimage_image_twoToOne hg he₀_inj, card_univ, Fintype.card_fin] at hpart
        omega
      rw [← hgood_card]
      refine Finset.card_bij (fun e _ => e (Fin.last k))
        (fun e he => mem_filter.2 ⟨mem_univ _, fun hmem => by
          obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 hmem).2
          have heq_proj : e i.castSucc = e₀ i := congrArg (fun f => f i) (mem_filter.1 he).2
          exact Fin.castSucc_ne_last i
            ((mem_filter.1 (mem_filter.1 he).1).2 (by
              simp only [Function.comp_apply, heq_proj]
              exact hi))⟩)
        (fun e₁ he₁ e₂ he₂ hlast => Function.Embedding.ext fun i => Fin.lastCases hlast (fun j =>
          (congrArg (fun f => f j) (mem_filter.1 he₁).2).trans
            (congrArg (fun f => f j) (mem_filter.1 he₂).2).symm) i)
        (fun x hx => by
          have hgx_not : g x ∉ univ.image (g ∘ e₀) := fun h =>
            (mem_filter.1 hx).2 (mem_filter.2 ⟨mem_univ _, h⟩)
          let eFun : Fin (k + 1) → Fin N := Fin.snoc e₀ x
          have hge_inj : Function.Injective (g ∘ eFun) := fun a b => by
            refine Fin.lastCases ?_ (fun a' => ?_) a <;>
              refine Fin.lastCases ?_ (fun b' => ?_) b <;>
              intro hab <;>
              simp only [Function.comp_apply, eFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
            · rfl
            · exact absurd (hab ▸ mem_image_of_mem (g ∘ e₀) (mem_univ b')) hgx_not
            · exact absurd (hab.symm ▸ mem_image_of_mem (g ∘ e₀) (mem_univ a')) hgx_not
            · exact congrArg Fin.castSucc (he₀_inj hab)
          exact ⟨⟨eFun, fun _ _ h => hge_inj (congrArg g h)⟩,
            mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hge_inj⟩,
              Function.Embedding.ext fun j => by
                change eFun j.castSucc = e₀ j
                simp [eFun]⟩,
            by
              change eFun (Fin.last k) = x
              simp [eFun]⟩)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-! ### Value-query indicator polynomiality -/

/-- A function `P : (Fin K → Fin N) → ℝ` has indicator-product degree at most `d` if it is a real
linear combination of `d`-fold point-evaluation indicator products. -/
@[expose] def IsIndPolyMap {K N : ℕ} (d : ℕ) (P : (Fin K → Fin N) → ℝ) : Prop :=
  ∃ c : ((Fin d → Fin K) × (Fin d → Fin N)) → ℝ,
    ∀ f : Fin K → Fin N,
      P f = ∑ u, c u * ∏ j : Fin d, if f (u.1 j) = u.2 j then (1 : ℝ) else 0

/-- Any constant function on `Fin K → Fin N` (`0 < K`) is a degree-`d` indicator-product
polynomial. -/
theorem IsIndPolyMap.const {K N d : ℕ} (hK : 0 < K) (a : ℝ) :
    IsIndPolyMap d (fun _ : Fin K → Fin N => a) := by
  classical
  let xs₀ : Fin d → Fin K := fun _ => ⟨0, hK⟩
  refine ⟨fun u => if u.1 = xs₀ then a else 0, fun f => ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single xs₀]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (j : Fin d) (y : Fin N) =>
        if f (xs₀ j) = y then (1 : ℝ) else 0),
      Finset.prod_eq_one fun j _ => by simp, mul_one]
  · intro _ _ hx
    simp [hx]
  · intro h
    exact (h (mem_univ _)).elim

/-- Scalar multiplication preserves `IsIndPolyMap d`. -/
theorem IsIndPolyMap.smul {K N d : ℕ} {P : (Fin K → Fin N) → ℝ} (a : ℝ)
    (hP : IsIndPolyMap d P) : IsIndPolyMap d (fun f => a * P f) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨fun u => a * c u, fun f => ?_⟩
  simp only [hc f, Finset.mul_sum, mul_assoc]

/-- Pointwise addition preserves `IsIndPolyMap d`. -/
theorem IsIndPolyMap.add {K N d : ℕ} {P Q : (Fin K → Fin N) → ℝ}
    (hP : IsIndPolyMap d P) (hQ : IsIndPolyMap d Q) :
    IsIndPolyMap d (fun f => P f + Q f) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := hQ
  refine ⟨fun u => c₁ u + c₂ u, fun f => ?_⟩
  simp only [hc₁ f, hc₂ f, ← sum_add_distrib, add_mul]

/-- Finite sums preserve `IsIndPolyMap d`. -/
theorem IsIndPolyMap.sum {K N d : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin K → Fin N) → ℝ) (hP : ∀ i ∈ s, IsIndPolyMap d (P i)) :
    IsIndPolyMap d (fun f => ∑ i ∈ s, P i f) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun _ => by simp⟩
  | cons a s _ ih =>
    simpa only [Finset.sum_cons] using
      (hP a (mem_cons_self a s)).add (ih fun i hi => hP i (mem_cons_of_mem hi))

/-- Uniform expectations over finite index types preserve `IsIndPolyMap d`. -/
theorem IsIndPolyMap.expect {K N d : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → (Fin K → Fin N) → ℝ) (hP : ∀ i : ι, IsIndPolyMap d (P i)) :
    IsIndPolyMap d (fun f => 𝔼 i : ι, P i f) := by
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using
    (IsIndPolyMap.sum Finset.univ P fun i _ => hP i).smul (Fintype.card ι : ℝ)⁻¹

/-- Pre-composition with `h : Fin K → Fin K'` and post-composition with `r : Fin N' → Fin N`
preserves `IsIndPolyMap d`. -/
theorem IsIndPolyMap.comp {K K' N N' d : ℕ} {P : (Fin K → Fin N) → ℝ}
    (hP : IsIndPolyMap d P) (r : Fin N' → Fin N) (h : Fin K → Fin K') :
    IsIndPolyMap d (fun g : Fin K' → Fin N' => P (r ∘ g ∘ h)) := by
  classical
  obtain ⟨c, hc⟩ := hP
  have hterm : ∀ u : (Fin d → Fin K) × (Fin d → Fin N),
      IsIndPolyMap d (fun g : Fin K' → Fin N' =>
        c u * ∏ j : Fin d, if r (g (h (u.1 j))) = u.2 j then (1 : ℝ) else 0) := fun u => by
    have hsum := IsIndPolyMap.sum (Finset.univ : Finset (Fin d → Fin N'))
      (fun zs (g : Fin K' → Fin N') =>
        (c u * ∏ j : Fin d, if r (zs j) = u.2 j then (1 : ℝ) else 0) *
          ∏ j : Fin d, if g (h (u.1 j)) = zs j then (1 : ℝ) else 0)
      fun zs _ => ⟨Pi.single (h ∘ u.1, zs)
        (c u * ∏ j : Fin d, if r (zs j) = u.2 j then (1 : ℝ) else 0),
        fun g => by simp [Pi.single_apply, ite_mul]⟩
    have heq : (fun g : Fin K' → Fin N' =>
        ∑ zs : Fin d → Fin N',
          (c u * ∏ j : Fin d, if r (zs j) = u.2 j then (1 : ℝ) else 0) *
            ∏ j : Fin d, if g (h (u.1 j)) = zs j then (1 : ℝ) else 0) =
        fun g => c u * ∏ j : Fin d, if r (g (h (u.1 j))) = u.2 j then (1 : ℝ) else 0 := by
      funext g
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
      congr 1
      rw [← Fintype.prod_sum (fun (j : Fin d) (z : Fin N') =>
        (if r z = u.2 j then (1 : ℝ) else 0) * if g (h (u.1 j)) = z then 1 else 0)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [mul_ite, mul_one, mul_zero]
    rwa [heq] at hsum
  have htot := IsIndPolyMap.sum Finset.univ _ fun u _ => hterm u
  have heq : (fun g : Fin K' → Fin N' =>
      ∑ u : (Fin d → Fin K) × (Fin d → Fin N),
        c u * ∏ j : Fin d, if r (g (h (u.1 j))) = u.2 j then (1 : ℝ) else 0) =
      fun g => P (r ∘ g ∘ h) := funext fun g => (hc (r ∘ g ∘ h)).symm
  rwa [heq] at htot

private noncomputable def indProd {n k : ℕ} (xs ys : Fin k → Fin n) (f : Fin n → Fin n) : ℂ :=
  ∏ j : Fin k, if f (xs j) = ys j then (1 : ℂ) else 0

private def finSuccPairEquiv (n t : ℕ) :
    (Fin n × Fin n) × ((Fin t → Fin n) × (Fin t → Fin n)) ≃
      ((Fin (t + 1) → Fin n) × (Fin (t + 1) → Fin n)) where
  toFun := fun ⟨⟨i, y⟩, ⟨xs, ys⟩⟩ => (Fin.cons i xs, Fin.cons y ys)
  invFun := fun ⟨xs, ys⟩ => ((xs 0, ys 0), (Fin.tail xs, Fin.tail ys))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp

private theorem amplitude_runValue_eq_sum_indProd {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin n → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    (ψ₀ : ValueState (Fin n) V W) (t : ℕ) (p : Fin n × V × W) :
    ∃ c : ((Fin t → Fin n) × (Fin t → Fin n)) → ℂ,
      ∀ f : Fin n → Fin n,
        (runValue step U ψ₀ f t).ofLp p = ∑ u, c u * indProd u.1 u.2 f := by
  classical
  induction t generalizing p with
  | zero =>
    refine ⟨fun _ => (U 0 ψ₀).ofLp p, fun f => ?_⟩
    simp [runValue, indProd]
  | succ t ih =>
    choose c hc using ih
    let uCoeff (q : Fin n × V × W) : ℂ := (U (t + 1) (EuclideanSpace.single q 1)).ofLp p
    let sCoeff (y : Fin n) (v' v : V) : ℂ := (step y (EuclideanSpace.single v' 1)).ofLp v
    refine ⟨fun u =>
      ∑ v : V, ∑ w : W, ∑ v' : V,
        uCoeff (u.1 0, v, w) * sCoeff (u.2 0) v' v *
          c (u.1 0, v', w) (Fin.tail u.1, Fin.tail u.2), fun f => ?_⟩
    have hU : ∀ ψ : ValueState (Fin n) V W,
        (U (t + 1) ψ).ofLp p = ∑ q : Fin n × V × W, uCoeff q * ψ.ofLp q := fun ψ => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n × V × W) ℂ).sum_repr ψ]
      simp [uCoeff, map_sum, map_smul, mul_comm]
    have hS : ∀ (y : Fin n) (φ : EuclideanSpace ℂ V) (v : V),
        (step y φ).ofLp v = ∑ v' : V, sCoeff y v' v * φ.ofLp v' := fun y φ v => by
      conv_lhs => rw [← (EuclideanSpace.basisFun V ℂ).sum_repr φ]
      simp [sCoeff, map_sum, map_smul, mul_comm]
    rw [runValue, hU]
    have horacle : ∀ q : Fin n × V × W,
        (valueOracle step f (runValue step U ψ₀ f t)).ofLp q =
          ∑ y : Fin n, (if f q.1 = y then (1 : ℂ) else 0) *
            ∑ v' : V, sCoeff y v' q.2.1 * (runValue step U ψ₀ f t).ofLp (q.1, v', q.2.2) := by
      rintro ⟨i, v, w⟩
      rw [valueOracle_apply, hS]
      simp [Finset.sum_ite_eq]
    simp_rw [horacle, hc]
    rw [← Equiv.sum_comp (finSuccPairEquiv n t)]
    simp only [finSuccPairEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
    have hind : ∀ (i y : Fin n) (xs ys : Fin t → Fin n),
        indProd (Fin.cons i xs) (Fin.cons y ys) f =
          (if f i = y then (1 : ℂ) else 0) * indProd xs ys f := by
      intro i y xs ys
      simp [indProd, Fin.prod_univ_succ]
    sum_ring [hind, Fintype.sum_prod_type]

private def finTwoMulFunEquiv (n T : ℕ) :
    (Fin (2 * T) → Fin n) ≃ (Fin T → Fin n) × (Fin T → Fin n) :=
  (Equiv.arrowCongr (finCongr (two_mul T)) (Equiv.refl _)).trans
    { toFun := fun g => (fun i => g (Fin.castAdd T i), fun j => g (Fin.natAdd T j))
      invFun := fun ⟨g₁, g₂⟩ i =>
        if h : (i : ℕ) < T then g₁ ⟨(i : ℕ), h⟩ else g₂ ⟨(i : ℕ) - T, by omega⟩
      left_inv := fun g => by
        funext i
        by_cases h : (i : ℕ) < T
        · simp only [h, ↓reduceDIte]
          congr 1
        · simp only [h, ↓reduceDIte]
          congr 1
          ext
          simp only [Fin.val_natAdd]
          omega
      right_inv := fun ⟨_, _⟩ => by
        apply Prod.ext <;> funext i
        · simp [Fin.is_lt]
        · simp }

private theorem indProd_mul_star_eq {n T : ℕ} (f : Fin n → Fin n)
    (u : (Fin (2 * T) → Fin n) × (Fin (2 * T) → Fin n)) :
    let e := finTwoMulFunEquiv n T
    indProd (e u.1).1 (e u.2).1 f * star (indProd (e u.1).2 (e u.2).2 f) =
      ((∏ j : Fin (2 * T), if f (u.1 j) = u.2 j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  rcases u with ⟨xs, ys⟩
  dsimp only
  set e := finTwoMulFunEquiv n T
  have hstar : star (indProd (e xs).2 (e ys).2 f) = indProd (e xs).2 (e ys).2 f := by
    simp only [indProd, star_prod]
    refine prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [hstar]
  simp only [indProd, Complex.ofReal_prod]
  have hsplit : (∏ j : Fin (2 * T),
        (((if f (xs j) = ys j then (1 : ℝ) else 0 : ℝ) : ℂ))) =
      (∏ j : Fin (T + T),
        if f (xs (finCongr (two_mul T).symm j)) = ys (finCongr (two_mul T).symm j)
        then (1 : ℂ) else 0) := by
    rw [← Equiv.prod_comp (finCongr (two_mul T).symm)]
    refine prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [hsplit, Fin.prod_univ_add]
  rfl

private theorem norm_sq_sum_indProd_eq {n T : ℕ}
    (a : ((Fin T → Fin n) × (Fin T → Fin n)) → ℂ) (f : Fin n → Fin n) (z : ℂ)
    (hz : z = ∑ u, a u * indProd u.1 u.2 f) :
    let e := finTwoMulFunEquiv n T
    ‖z‖ ^ 2 = (∑ u : (Fin (2 * T) → Fin n) × (Fin (2 * T) → Fin n),
      (a ((e u.1).1, (e u.2).1) * star (a ((e u.1).2, (e u.2).2))) *
        ((∏ j : Fin (2 * T), if f (u.1 j) = u.2 j then (1 : ℝ) else 0 : ℝ) : ℂ)).re := by
  dsimp only
  set e := finTwoMulFunEquiv n T
  have hsq : ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsq, hz, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  congr 1
  let ePair : ((Fin (2 * T) → Fin n) × (Fin (2 * T) → Fin n)) ≃
      ((Fin T → Fin n) × (Fin T → Fin n)) × ((Fin T → Fin n) × (Fin T → Fin n)) :=
    { toFun := fun ⟨xs, ys⟩ => (((e xs).1, (e ys).1), ((e xs).2, (e ys).2))
      invFun := fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ => (e.symm (x₁, x₂), e.symm (y₁, y₂))
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ePair]
  refine sum_congr rfl fun u _ => ?_
  simp only [ePair, Equiv.coe_fn_mk, map_mul]
  rw [← indProd_mul_star_eq f u]
  change _ = a ((e u.1).1, (e u.2).1) * (starRingEnd ℂ) (a ((e u.1).2, (e u.2).2)) *
    (indProd (e u.1).1 (e u.2).1 f * (starRingEnd ℂ) (indProd (e u.1).2 (e u.2).2 f))
  ring

/-- Measuring a `T`-query value-query algorithm yields a degree-`2 * T` indicator-product map. -/
theorem measureProb_runValue_eq_sum_indProd {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin n → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    (ψ₀ : ValueState (Fin n) V W) (T : ℕ) (S : Finset (Fin n × V × W)) :
    IsIndPolyMap (2 * T) (fun f => measureProb (runValue step U ψ₀ f T) S) := by
  classical
  choose a ha using fun p => amplitude_runValue_eq_sum_indProd step U ψ₀ T p
  set e := finTwoMulFunEquiv n T
  refine ⟨fun u =>
    (∑ p ∈ S, a p ((e u.1).1, (e u.2).1) * star (a p ((e u.1).2, (e u.2).2))).re, fun f => ?_⟩
  dsimp only
  rw [measureProb]
  have hterm : ∀ p : Fin n × V × W,
      ‖(runValue step U ψ₀ f T).ofLp p‖ ^ 2 =
        (∑ u : (Fin (2 * T) → Fin n) × (Fin (2 * T) → Fin n),
          (a p ((e u.1).1, (e u.2).1) * star (a p ((e u.1).2, (e u.2).2))) *
            ((∏ j : Fin (2 * T), if f (u.1 j) = u.2 j then (1 : ℝ) else 0 : ℝ) : ℂ)).re :=
    fun p => norm_sq_sum_indProd_eq (a p) f _ (ha p f)
  sum_ring [hterm, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

end Cslib.Quantum
