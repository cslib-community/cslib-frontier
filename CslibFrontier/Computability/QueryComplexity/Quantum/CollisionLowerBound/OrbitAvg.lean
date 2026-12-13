/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.IndPoly
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Permutation-Orbit Averaging and Canonical Two-Block Functions

Defines the uniform two-sided permutation-orbit average `orbitAvg` of a functional
`P : (Fin n → Fin n) → ℝ` around a base oracle `f₀ : Fin n → Fin n`, evaluates `orbitAvg` on
indicator products over embeddings (`orbitAvg_indicator_embedding`), and defines the canonical
two-block oracle `twoBlockFun` together with its fiber-size formulas and block-swap invariance.

## Main definitions

* `Cslib.Quantum.orbitAvg`: average of `P (σ ∘ f₀ ∘ π)` over `π, σ : Equiv.Perm (Fin n)`.
* `Cslib.Quantum.twoBlockFun`: canonical `r₁`-to-`1` / `r₂`-to-`1` two-block function on `Fin n`.

## Main results

* `Cslib.Quantum.orbitAvg_mem_Icc`, `Cslib.Quantum.orbitAvg_comp_perm`: `[0, 1]` bounds and
  orbit invariance of `orbitAvg`.
* `Cslib.Quantum.orbitAvg_indicator_embedding`: descending-factorial evaluation of `orbitAvg` on
  indicator products.
* `Cslib.Quantum.card_fiber_twoBlockFun`, `Cslib.Quantum.isOneToOne_twoBlockFun`,
  `Cslib.Quantum.isTwoToOne_twoBlockFun`: fiber cardinalities and `1`-to-`1` / `2`-to-`1`
  witnesses for `twoBlockFun`.
* `Cslib.Quantum.orbitAvg_twoBlockFun_bridge`: equivalence of `(m₁, 2, 1)` and
  `(n - m₁, 1, 2)` two-block orbits.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped BigOperators

/-! ### Permutation-orbit averaging and embedding counts -/

/-- Average of `P (σ ∘ f₀ ∘ π)` uniformly over pairs of permutations `π, σ : Equiv.Perm (Fin n)`. -/
@[expose] noncomputable def orbitAvg {n : ℕ} (f₀ : Fin n → Fin n)
    (P : (Fin n → Fin n) → ℝ) : ℝ :=
  (1 / ((n.factorial : ℝ) ^ 2)) *
    ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), P (σ ∘ f₀ ∘ π)

/-- Upper bound for `orbitAvg` when every orbit conjugate satisfies `P (σ ∘ f₀ ∘ π) ≤ c`. -/
theorem orbitAvg_le_of_forall {n : ℕ} (f₀ : Fin n → Fin n) (P : (Fin n → Fin n) → ℝ)
    {c : ℝ} (hP : ∀ π σ : Equiv.Perm (Fin n), P (σ ∘ f₀ ∘ π) ≤ c) :
    orbitAvg f₀ P ≤ c := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hcard : ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) = (n.factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hle : ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), P (σ ∘ f₀ ∘ π) ≤
      ∑ _π : Equiv.Perm (Fin n), ∑ _σ : Equiv.Perm (Fin n), c :=
    Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun σ _ => hP π σ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hle
  calc orbitAvg f₀ P
      ≤ (1 / ((n.factorial : ℝ) ^ 2)) * ((n.factorial : ℝ) * ((n.factorial : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c := by field_simp

/-- Lower bound for `orbitAvg` when every orbit conjugate satisfies `c ≤ P (σ ∘ f₀ ∘ π)`. -/
theorem le_orbitAvg_of_forall {n : ℕ} (f₀ : Fin n → Fin n) (P : (Fin n → Fin n) → ℝ)
    {c : ℝ} (hP : ∀ π σ : Equiv.Perm (Fin n), c ≤ P (σ ∘ f₀ ∘ π)) :
    c ≤ orbitAvg f₀ P := by
  have hneg : orbitAvg f₀ (fun f => -P f) ≤ -c :=
    orbitAvg_le_of_forall f₀ (fun f => -P f) fun π σ => neg_le_neg (hP π σ)
  have heq : orbitAvg f₀ (fun f => -P f) = -orbitAvg f₀ P := by
    simp [orbitAvg, Finset.sum_neg_distrib]
  linarith

/-- If `P` takes values in `[0, 1]` on all functions, then so does `orbitAvg f₀ P`. -/
theorem orbitAvg_mem_Icc {n : ℕ} (f₀ : Fin n → Fin n) (P : (Fin n → Fin n) → ℝ)
    (hP : ∀ f, P f ∈ Set.Icc (0 : ℝ) 1) :
    orbitAvg f₀ P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_orbitAvg_of_forall f₀ P fun _ _ => (hP _).1,
    orbitAvg_le_of_forall f₀ P fun _ _ => (hP _).2⟩

/-- `orbitAvg` is invariant under pre- and post-composing `f₀` by permutations of `Fin n`. -/
theorem orbitAvg_comp_perm {n : ℕ} (f₀ : Fin n → Fin n)
    (π₀ σ₀ : Equiv.Perm (Fin n)) (P : (Fin n → Fin n) → ℝ) :
    orbitAvg (σ₀ ∘ f₀ ∘ π₀) P = orbitAvg f₀ P := by
  unfold orbitAvg
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft π₀⁻¹)]
  refine sum_congr rfl fun π _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight σ₀⁻¹)]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  funext x
  simp [Function.comp]

private theorem card_perm_agree_on_embedding {n k : ℕ} (x y : Fin k ↪ Fin n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j : Fin k, π (x j) = y j).card =
      (n - k).factorial := by
  let U : Finset (Fin n) := Finset.univ.image x
  let f : Fin n → Fin n := Function.extend x y id
  have hfx : ∀ j : Fin k, f (x j) = y j := fun j => x.injective.extend_apply y id j
  have hfinj : Set.InjOn f U := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    rw [hfx i, hfx j] at hab
    exact congrArg x (y.injective hab)
  have hcard := Equiv.Perm.card_filter_forall_eq_of_injOn U f hfinj
  rw [Fintype.card_fin, Finset.card_image_of_injective _ x.injective, Finset.card_fin] at hcard
  rw [← hcard]
  congr 1
  ext π
  simp only [mem_filter, mem_univ, true_and, U, mem_image]
  exact ⟨fun h _ ⟨j, hj⟩ => hj ▸ (h j).trans (hfx j).symm,
    fun h j => (h (x j) ⟨j, rfl⟩).trans (hfx j)⟩

private def embedIntoFibersEquiv {n k b : ℕ} (idx : Fin k → Fin b)
    (g : Fin b ↪ Fin n) (f₀ : Fin n → Fin n) :
    {h : Fin k ↪ Fin n // h ∈ Finset.univ.filter fun h : Fin k ↪ Fin n =>
      ∀ j : Fin k, f₀ (h j) = g (idx j)} ≃
      (∀ i : Fin b,
        {j : Fin k // j ∈ Finset.univ.filter fun j : Fin k => idx j = i} ↪
        {z : Fin n // z ∈ Finset.univ.filter fun z : Fin n => f₀ z = g i}) where
  toFun := fun ⟨h, hh⟩ i =>
    { toFun := fun ⟨j, hj⟩ =>
        ⟨h j, mem_filter.2 ⟨mem_univ _, by
          rw [(mem_filter.1 hh).2 j, (mem_filter.1 hj).2]⟩⟩
      inj' := fun ⟨_, _⟩ ⟨_, _⟩ heq =>
        Subtype.ext (h.injective (Subtype.ext_iff.1 heq)) }
  invFun := fun e =>
    ⟨{ toFun := fun j => (e (idx j) ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).val
       inj' := fun j₁ j₂ heq => by
         dsimp only at heq
         have hf₁ :=
           (mem_filter.1 (e (idx j₁) ⟨j₁, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).property).2
         have hf₂ :=
           (mem_filter.1 (e (idx j₂) ⟨j₂, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).property).2
         have hidx : idx j₁ = idx j₂ := g.injective (by rw [← hf₁, heq, hf₂])
         have hinj : ∀ (i₁ i₂ : Fin b) (h₁ : idx j₁ = i₁) (h₂ : idx j₂ = i₂), i₁ = i₂ →
             (e i₁ ⟨j₁, mem_filter.2 ⟨mem_univ _, h₁⟩⟩).val =
               (e i₂ ⟨j₂, mem_filter.2 ⟨mem_univ _, h₂⟩⟩).val → j₁ = j₂ := by
           intro i₁ i₂ h₁ h₂ hi heq'
           subst hi
           exact Subtype.ext_iff.1 ((e i₁).injective (Subtype.ext heq'))
         exact hinj (idx j₁) (idx j₂) rfl rfl hidx heq },
     mem_filter.2 ⟨mem_univ _, fun j =>
       (mem_filter.1 (e (idx j) ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).property).2⟩⟩
  left_inv := fun ⟨_, _⟩ => Subtype.ext (Function.Embedding.ext fun _ => rfl)
  right_inv := fun e => by
    funext i
    ext ⟨j, hj⟩
    have hji : idx j = i := (mem_filter.1 hj).2
    subst hji
    rfl

private theorem card_embed_into_fibers {n k b : ℕ} (idx : Fin k → Fin b) (g : Fin b ↪ Fin n)
    (f₀ : Fin n → Fin n) :
    (Finset.univ.filter fun h : Fin k ↪ Fin n => ∀ j : Fin k, f₀ (h j) = g (idx j)).card =
      ∏ i : Fin b,
        ((Finset.univ.filter fun z : Fin n => f₀ z = g i).card).descFactorial
          (Finset.univ.filter fun j : Fin k => idx j = i).card := by
  classical
  rw [← Fintype.card_coe, Fintype.card_congr (embedIntoFibersEquiv idx g f₀), Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

private theorem sum_perm_range_agree {n k b : ℕ} (x : Fin k ↪ Fin n) (v : Fin b ↪ Fin n)
    (idx : Fin k → Fin b) (f₀ : Fin n → Fin n) (π : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n),
        if ∀ j : Fin k, σ (f₀ (π (x j))) = v (idx j) then (1 : ℝ) else 0) =
      ∑ g : Fin b ↪ Fin n,
        if ∀ j : Fin k, f₀ (π (x j)) = g (idx j) then ((n - b).factorial : ℝ) else 0 := by
  classical
  have hsplit : ∀ σ : Equiv.Perm (Fin n),
      (if ∀ j : Fin k, σ (f₀ (π (x j))) = v (idx j) then (1 : ℝ) else 0) =
      ∑ g : Fin b ↪ Fin n,
        if (∀ j : Fin k, f₀ (π (x j)) = g (idx j)) ∧ (∀ i : Fin b, σ (g i) = v i)
        then (1 : ℝ) else 0 := by
    intro σ
    let g₀ : Fin b ↪ Fin n := v.trans σ.symm.toEmbedding
    have huniq : ∀ g : Fin b ↪ Fin n,
        ((∀ j : Fin k, f₀ (π (x j)) = g (idx j)) ∧ (∀ i : Fin b, σ (g i) = v i)) ↔
        ((∀ j : Fin k, σ (f₀ (π (x j))) = v (idx j)) ∧ g = g₀) := by
      intro g
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j => by rw [h1 j, h2 (idx j)], Function.Embedding.ext fun i => ?_⟩
        apply σ.injective
        rw [h2 i]
        change v i = σ (σ.symm (v i))
        rw [σ.apply_symm_apply]
      · rintro ⟨h1, rfl⟩
        exact ⟨fun j => σ.injective (by simpa [g₀] using h1 j), fun i => by simp [g₀]⟩
    simp_rw [huniq]
    by_cases h : ∀ j : Fin k, σ (f₀ (π (x j))) = v (idx j) <;> simp [h]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : ∀ j : Fin k, f₀ (π (x j)) = g (idx j)
  · have hlhs : (∑ σ : Equiv.Perm (Fin n),
          if (∀ j : Fin k, f₀ (π (x j)) = g (idx j)) ∧ (∀ i : Fin b, σ (g i) = v i)
          then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          ∀ i : Fin b, σ (g i) = v i).card : ℝ) := by
      trans ∑ σ : Equiv.Perm (Fin n), if ∀ i : Fin b, σ (g i) = v i then (1 : ℝ) else 0
      · refine sum_congr rfl fun σ _ => ?_
        by_cases h2 : ∀ i : Fin b, σ (g i) = v i <;> simp [hg, h2]
      · simp [Finset.sum_boole]
    rw [hlhs, card_perm_agree_on_embedding g v, ite_eq_left hg]
  · rw [ite_eq_right hg]
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hg h.1

private theorem sum_perm_domain_agree {n k b : ℕ} (x : Fin k ↪ Fin n) (idx : Fin k → Fin b)
    (f₀ : Fin n → Fin n) (g : Fin b ↪ Fin n) :
    (∑ π : Equiv.Perm (Fin n),
        if ∀ j : Fin k, f₀ (π (x j)) = g (idx j) then ((n - b).factorial : ℝ) else 0) =
      ((n - b).factorial : ℝ) * ((n - k).factorial : ℝ) *
        ∏ i : Fin b,
          (((Finset.univ.filter fun z : Fin n => f₀ z = g i).card).descFactorial
            (Finset.univ.filter fun j : Fin k => idx j = i).card : ℝ) := by
  classical
  have hsplitπ : ∀ π : Equiv.Perm (Fin n),
      (if ∀ j : Fin k, f₀ (π (x j)) = g (idx j) then ((n - b).factorial : ℝ) else 0) =
      ∑ h : Fin k ↪ Fin n,
        if (∀ j : Fin k, f₀ (h j) = g (idx j)) ∧ (∀ j : Fin k, π (x j) = h j)
        then ((n - b).factorial : ℝ) else 0 := by
    intro π
    let h₀ : Fin k ↪ Fin n := x.trans π.toEmbedding
    have huniq : ∀ h : Fin k ↪ Fin n,
        ((∀ j : Fin k, f₀ (h j) = g (idx j)) ∧ (∀ j : Fin k, π (x j) = h j)) ↔
        ((∀ j : Fin k, f₀ (π (x j)) = g (idx j)) ∧ h = h₀) := by
      intro h
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun j => by rw [h2 j, h1 j], Function.Embedding.ext fun j => (h2 j).symm⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨h1, fun _ => rfl⟩
    simp_rw [huniq]
    by_cases h : ∀ j : Fin k, f₀ (π (x j)) = g (idx j) <;> simp [h]
  simp_rw [hsplitπ]
  rw [Finset.sum_comm]
  have hsum_h : (∑ h : Fin k ↪ Fin n, ∑ π : Equiv.Perm (Fin n),
        if (∀ j : Fin k, f₀ (h j) = g (idx j)) ∧ (∀ j : Fin k, π (x j) = h j)
        then ((n - b).factorial : ℝ) else 0) =
      ∑ h : Fin k ↪ Fin n,
        if ∀ j : Fin k, f₀ (h j) = g (idx j)
        then ((n - k).factorial : ℝ) * ((n - b).factorial : ℝ) else 0 := by
    refine sum_congr rfl fun h _ => ?_
    by_cases hh : ∀ j : Fin k, f₀ (h j) = g (idx j)
    · rw [ite_eq_left hh]
      trans ∑ π : Equiv.Perm (Fin n),
          if ∀ j : Fin k, π (x j) = h j then ((n - b).factorial : ℝ) else 0
      · refine sum_congr rfl fun π _ => ?_
        by_cases h2 : ∀ j : Fin k, π (x j) = h j <;> simp [hh, h2]
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          card_perm_agree_on_embedding x h]
    · rw [ite_eq_right hh]
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h' => hh h'.1
  rw [hsum_h, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_embed_into_fibers idx g f₀, Nat.cast_prod]
  ring

/-- Evaluates the orbit average of an indicator product over embeddings `x : Fin k ↪ Fin n` and
`v : Fin b ↪ Fin n` in terms of fiber descending factorials of `f₀`. -/
theorem orbitAvg_indicator_embedding {n k b : ℕ} (hk : k ≤ n) (hb : b ≤ n)
    (x : Fin k ↪ Fin n) (v : Fin b ↪ Fin n) (idx : Fin k → Fin b)
    (f₀ : Fin n → Fin n) :
    orbitAvg f₀ (fun f => ∏ j : Fin k, if f (x j) = v (idx j) then (1 : ℝ) else 0) =
      (1 / ((n.descFactorial b : ℝ) * (n.descFactorial k : ℝ))) *
        ∑ g : Fin b ↪ Fin n,
          ∏ i : Fin b,
            (((Finset.univ.filter fun z : Fin n => f₀ z = g i).card).descFactorial
              (Finset.univ.filter fun j : Fin k => idx j = i).card : ℝ) := by
  classical
  have hprod_ite : ∀ f : Fin n → Fin n,
      (∏ j : Fin k, if f (x j) = v (idx j) then (1 : ℝ) else 0) =
        if ∀ j : Fin k, f (x j) = v (idx j) then 1 else 0 := by
    intro f
    by_cases h : ∀ j : Fin k, f (x j) = v (idx j)
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun j _ => by simp [h j]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
  unfold orbitAvg
  simp_rw [hprod_ite, Function.comp_apply, sum_perm_range_agree]
  rw [Finset.sum_comm]
  simp_rw [sum_perm_domain_agree, ← Finset.mul_sum]
  have hfb : ((n - b).factorial : ℝ) * (n.descFactorial b : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hb
  have hfk : ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hdb_pos : (0 : ℝ) < (n.descFactorial b : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hb
  have hdk_pos : (0 : ℝ) < (n.descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hk
  have hcancel : (1 / ((n.factorial : ℝ) ^ 2)) *
      (((n - b).factorial : ℝ) * ((n - k).factorial : ℝ)) =
      1 / ((n.descFactorial b : ℝ) * (n.descFactorial k : ℝ)) := by
    field_simp
    nlinarith
  rw [← mul_assoc, hcancel]

/-! ### Canonical two-block functions -/

/-- Canonical two-block function on `Fin n` mapping `[0, m)` `r₁`-to-`1` onto `[0, m / r₁)` and
`[m, n)` `r₂`-to-`1` onto `[m / r₁, m / r₁ + (n - m) / r₂)`. -/
@[expose] def twoBlockFun (n m r₁ r₂ : ℕ) (hmn : m ≤ n) (x : Fin n) : Fin n :=
  if hx : (x : ℕ) < m then
    ⟨(x : ℕ) / r₁, lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx hmn)⟩
  else
    ⟨m / r₁ + ((x : ℕ) - m) / r₂, by
      have h1 : m / r₁ ≤ m := Nat.div_le_self m r₁
      have h2 : ((x : ℕ) - m) / r₂ < n - m :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      omega⟩

private theorem div_eq_iff_mem_block {k q r : ℕ} (hr : 0 < r) :
    k / r = q ↔ q * r ≤ k ∧ k < q * r + r := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self k r, Nat.lt_div_mul_add hr⟩
  · rintro ⟨hle, hlt⟩
    have h1 : q ≤ k / r := (Nat.le_div_iff_mul_le hr).2 hle
    have h2 : k / r < q + 1 := (Nat.div_lt_iff_lt_mul hr).2 (by linarith)
    omega

private theorem card_filter_eq_of_range {n r base : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (hb : base + r ≤ n) (hp : ∀ x : Fin n, p x ↔ base ≤ (x : ℕ) ∧ (x : ℕ) < base + r) :
    (Finset.univ.filter p).card = r := by
  have hbij : (Finset.univ.filter p).card = (Finset.range r).card := by
    refine Finset.card_bij (fun x _ => (x : ℕ) - base)
      (fun x hx => by
        obtain ⟨h1, h2⟩ := (hp x).1 (mem_filter.1 hx).2
        exact mem_range.2 (by omega))
      (fun x₁ hx₁ x₂ hx₂ h => by
        obtain ⟨h1, _⟩ := (hp x₁).1 (mem_filter.1 hx₁).2
        obtain ⟨h2, _⟩ := (hp x₂).1 (mem_filter.1 hx₂).2
        exact Fin.ext (by omega))
      (fun t ht => by
        have htr : t < r := mem_range.1 ht
        refine ⟨⟨base + t, by omega⟩, mem_filter.2 ⟨mem_univ _, (hp _).2 ?_⟩,
          Nat.add_sub_cancel_left _ _⟩
        exact ⟨Nat.le_add_right base t, Nat.add_lt_add_left htr base⟩)
  rw [hbij, card_range]

/-- Every fiber of `twoBlockFun n m r₁ r₂ hmn` has cardinality `r₁` in the first block, `r₂` in
the second block, and `0` outside the image. -/
theorem card_fiber_twoBlockFun {n m r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hmn : m ≤ n) (hd₁ : r₁ ∣ m) (hd₂ : r₂ ∣ (n - m)) (y : Fin n) :
    (Finset.univ.filter fun x : Fin n => twoBlockFun n m r₁ r₂ hmn x = y).card =
      if (y : ℕ) < m / r₁ then r₁
      else if (y : ℕ) < m / r₁ + (n - m) / r₂ then r₂
      else 0 := by
  have hm_eq : (m / r₁) * r₁ = m := Nat.div_mul_cancel hd₁
  have hnm_eq : ((n - m) / r₂) * r₂ = n - m := Nat.div_mul_cancel hd₂
  split_ifs with hy₁ hy₂
  · refine card_filter_eq_of_range (base := (y : ℕ) * r₁) (r := r₁) ?_ fun x => ?_
    · have hle : ((y : ℕ) + 1) * r₁ ≤ (m / r₁) * r₁ := Nat.mul_le_mul_right r₁ hy₁
      nlinarith
    · by_cases hx : (x : ℕ) < m
      · simp only [twoBlockFun, hx, ↓reduceDIte, Fin.ext_iff]
        exact div_eq_iff_mem_block hr₁
      · have hle : m / r₁ ≤ (twoBlockFun n m r₁ r₂ hmn x : ℕ) := by
          simp only [twoBlockFun, hx, ↓reduceDIte]
          exact Nat.le_add_right _ _
        have hblock : (y : ℕ) * r₁ + r₁ ≤ m := by
          have hle' : ((y : ℕ) + 1) * r₁ ≤ (m / r₁) * r₁ := Nat.mul_le_mul_right r₁ hy₁
          nlinarith
        constructor
        · intro heq
          exfalso
          omega
        · intro ⟨_, hlt⟩
          exfalso
          omega
  · set a₁ := m / r₁
    set q := (y : ℕ) - a₁
    have hq_lt : q < (n - m) / r₂ := by omega
    have hq_mul : q * r₂ + r₂ ≤ n - m := by
      have hle : (q + 1) * r₂ ≤ ((n - m) / r₂) * r₂ := Nat.mul_le_mul_right r₂ hq_lt
      nlinarith
    refine card_filter_eq_of_range (base := m + q * r₂) (r := r₂) (by omega) fun x => ?_
    by_cases hx : (x : ℕ) < m
    · have hlt : (twoBlockFun n m r₁ r₂ hmn x : ℕ) < a₁ := by
        simp only [twoBlockFun, hx, ↓reduceDIte]
        rw [Nat.div_lt_iff_lt_mul hr₁, hm_eq]
        exact hx
      constructor
      · intro heq
        exfalso
        omega
      · intro ⟨hge, _⟩
        exfalso
        omega
    · simp only [twoBlockFun, hx, ↓reduceDIte, Fin.ext_iff]
      have hiff : a₁ + ((x : ℕ) - m) / r₂ = (y : ℕ) ↔ ((x : ℕ) - m) / r₂ = q := by omega
      rw [hiff, div_eq_iff_mem_block hr₂]
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    by_cases hxm : (x : ℕ) < m
    · simp only [twoBlockFun, hxm, ↓reduceDIte, Fin.ext_iff]
      have hlt : (x : ℕ) / r₁ < m / r₁ := by
        rw [Nat.div_lt_iff_lt_mul hr₁, hm_eq]
        exact hxm
      omega
    · simp only [twoBlockFun, hxm, ↓reduceDIte, Fin.ext_iff]
      have hlt : ((x : ℕ) - m) / r₂ < (n - m) / r₂ := by
        rw [Nat.div_lt_iff_lt_mul hr₂, hnm_eq]
        omega
      omega

/-- `twoBlockFun n m 1 1 hmn` is the identity map on `Fin n` and hence injective. -/
theorem isOneToOne_twoBlockFun {n m : ℕ} (hmn : m ≤ n) :
    Function.Injective (twoBlockFun n m 1 1 hmn) := by
  have hid : ∀ x : Fin n, twoBlockFun n m 1 1 hmn x = x := fun x => by
    apply Fin.ext
    by_cases hx : (x : ℕ) < m
    · simp [twoBlockFun, hx]
    · simp only [twoBlockFun, hx, ↓reduceDIte, Nat.div_one]
      omega
  intro x₁ x₂ h
  simpa [hid] using h

/-- When `2 ∣ m` and `2 ∣ (n - m)`, `twoBlockFun n m 2 2 hmn` is `2`-to-`1`. -/
theorem isTwoToOne_twoBlockFun {n m : ℕ} (hmn : m ≤ n) (hd₁ : 2 ∣ m) (hd₂ : 2 ∣ (n - m)) :
    IsTwoToOne (twoBlockFun n m 2 2 hmn) := by
  intro y
  rw [card_fiber_twoBlockFun (by norm_num) (by norm_num) hmn hd₁ hd₂]
  split_ifs <;> simp

private def blockSwapFun (n a b : ℕ) (hab : a + b ≤ n) (x : Fin n) : Fin n :=
  if hx₁ : (x : ℕ) < a then ⟨(x : ℕ) + b, by omega⟩
  else if hx₂ : (x : ℕ) < a + b then ⟨(x : ℕ) - a, by omega⟩
  else x

private theorem blockSwapFun_comp (n a b : ℕ) (hab : a + b ≤ n) (x : Fin n) :
    blockSwapFun n b a (by omega) (blockSwapFun n a b hab x) = x := by
  by_cases h1 : (x : ℕ) < a
  · have hnot : ¬ ((x : ℕ) + b < b) := by omega
    have h2 : (x : ℕ) + b < b + a := by omega
    simp only [blockSwapFun, h1, ↓reduceDIte, hnot, h2]
    apply Fin.ext
    dsimp only
    omega
  · by_cases h2 : (x : ℕ) < a + b
    · have hlt : (x : ℕ) - a < b := by omega
      simp only [blockSwapFun, h1, h2, ↓reduceDIte, hlt]
      apply Fin.ext
      dsimp only
      omega
    · have hnot1 : ¬ ((x : ℕ) < b) := by omega
      have hnot2 : ¬ ((x : ℕ) < b + a) := by omega
      simp only [blockSwapFun, h1, h2, hnot1, hnot2, ↓reduceDIte]

private def blockSwapPerm (n a b : ℕ) (hab : a + b ≤ n) : Equiv.Perm (Fin n) where
  toFun := blockSwapFun n a b hab
  invFun := blockSwapFun n b a (by omega)
  left_inv := blockSwapFun_comp n a b hab
  right_inv := blockSwapFun_comp n b a (by omega)

/-- Swapping blocks identifies the orbit average of `twoBlockFun n m₁ 2 1` with that of
`twoBlockFun n (n - m₁) 1 2`. -/
theorem orbitAvg_twoBlockFun_bridge {n m₁ : ℕ} (hmn : m₁ ≤ n) (hd₁ : 2 ∣ m₁)
    (P : (Fin n → Fin n) → ℝ) :
    orbitAvg (twoBlockFun n m₁ 2 1 hmn) P =
      orbitAvg (twoBlockFun n (n - m₁) 1 2 (Nat.sub_le n m₁)) P := by
  set m₂ := n - m₁
  set a₁ := m₁ / 2
  have ha₁ : 2 * a₁ = m₁ := Nat.mul_div_cancel' hd₁
  have hm₁₂ : m₂ + m₁ = n := by omega
  let π₀ : Equiv.Perm (Fin n) := blockSwapPerm n m₂ m₁ (by omega)
  let σ₀ : Equiv.Perm (Fin n) := blockSwapPerm n a₁ m₂ (by omega)
  have hconj : (σ₀ ∘ twoBlockFun n m₁ 2 1 hmn ∘ π₀) =
      twoBlockFun n m₂ 1 2 (Nat.sub_le n m₁) := by
    funext x
    by_cases hx : (x : ℕ) < m₂
    · have hnotm₁ : ¬ ((x : ℕ) + m₁ < m₁) := by omega
      have h1 : ¬ (a₁ + ((x : ℕ) + m₁ - m₁) / 1 < a₁) := by omega
      have h2 : a₁ + ((x : ℕ) + m₁ - m₁) / 1 < a₁ + m₂ := by
        simp only [Nat.add_sub_cancel, Nat.div_one]
        omega
      simp only [Function.comp, π₀, σ₀, blockSwapPerm, blockSwapFun, twoBlockFun, hx, ↓reduceDIte,
        Equiv.coe_fn_mk, hnotm₁, h1, h2, a₁]
      ext
      simp
    · have hxlt : (x : ℕ) < m₂ + m₁ := by omega
      have hltm₁ : (x : ℕ) - m₂ < m₁ := by omega
      have h1 : ((x : ℕ) - m₂) / 2 < a₁ := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2), mul_comm, ha₁]
        exact hltm₁
      simp only [Function.comp, π₀, σ₀, blockSwapPerm, blockSwapFun, twoBlockFun, hx, hxlt,
        ↓reduceDIte, Equiv.coe_fn_mk, hltm₁, h1, a₁]
      ext
      simp [Nat.div_one, add_comm]
  rw [← hconj, orbitAvg_comp_perm]

end Cslib.Quantum
