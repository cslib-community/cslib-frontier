/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Transcendental-Free Harnik–Raz Parameters and Polynomial-Graph Families

Defines the explicit, transcendental-free integer parameter schedule (`hrL`, `hrM`, `hrB`, `hrR`,
`hrBits`, `hrQ`, `hrD`, `hrCol`, `hrN`, `hrEll`) and the explicit `k`-dependent Harnik–Raz
[HarnikRaz2000] monotone Boolean function family `harnikRazFn k N` (`f_{HR, N}^{(k)}`) on `Fin N`,
together with uniform polynomial-graph probabilities (`hrPolyProb`), expectations (`hrPolyExpect`),
and the fan-in-2 YES/NO sets (`hrYesSet`, `hrNoSet`) for Triangle-DAG lower bounds.

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.hrL`, `Cslib.Circuits.Monotone.RealWPluck.hrM`,
  `Cslib.Circuits.Monotone.RealWPluck.hrB`, `Cslib.Circuits.Monotone.RealWPluck.hrR`,
  `Cslib.Circuits.Monotone.RealWPluck.hrBits`, `Cslib.Circuits.Monotone.RealWPluck.hrQ`,
  `Cslib.Circuits.Monotone.RealWPluck.hrD`, `Cslib.Circuits.Monotone.RealWPluck.hrCol`,
  `Cslib.Circuits.Monotone.RealWPluck.hrN`, `Cslib.Circuits.Monotone.RealWPluck.hrEll`:
  explicit Harnik–Raz integer parameter schedule.
* `Cslib.Circuits.Monotone.RealWPluck.gf2Equiv`, `Cslib.Circuits.Monotone.RealWPluck.hrPolyEval`,
  `Cslib.Circuits.Monotone.RealWPluck.hrColElem`, `Cslib.Circuits.Monotone.RealWPluck.hrGraph`,
  `Cslib.Circuits.Monotone.RealWPluck.padToN`, `Cslib.Circuits.Monotone.RealWPluck.harnikRazFn`:
  finite-field polynomial graphs and the explicit monotone family `f_{HR, N}^{(k)}`.
* `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyExpect`,
  `Cslib.Circuits.Monotone.RealWPluck.hrYesSet`,
  `Cslib.Circuits.Monotone.RealWPluck.hrNoSet`: uniform polynomial probability/expectation and
  fan-in-2 YES/NO sets.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.hrQ_pos`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_nonneg`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_mono`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_false`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_true`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_or_le`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_exists_finset_le`: basic probability and union
  bounds for uniform polynomial graphs.

## References

* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Transcendental-free Harnik–Raz integer parameters -/

/-- `L(ℓ) = ⌊log_2 ℓ⌋`. -/
@[expose] def hrL (ℓ : ℕ) : ℕ := Nat.log 2 ℓ

/-- `M(k, ℓ) = L(ℓ) + k + 12`. -/
@[expose] def hrM (k ℓ : ℕ) : ℕ := hrL ℓ + k + 12

/-- `B(k, ℓ) = ⌊log_2 M(k, ℓ)⌋`. -/
@[expose] def hrB (k ℓ : ℕ) : ℕ := Nat.log 2 (hrM k ℓ)

/-- Integer spread parameter `r_k(ℓ) = 24 ℓ (M + B)`. -/
@[expose] def hrR (k ℓ : ℕ) : ℕ := 24 * ℓ * (hrM k ℓ + hrB k ℓ)

/-- Field extension degree `b_k(ℓ) = k(k - 1)/2 + 2 + ⌈log_2 r_k(ℓ)⌉`. -/
@[expose] def hrBits (k ℓ : ℕ) : ℕ := k * (k - 1) / 2 + 2 + Nat.clog 2 (hrR k ℓ)

/-- Finite field order `q_k(ℓ) = 2^{b_k(ℓ)}`. -/
@[expose] def hrQ (k ℓ : ℕ) : ℕ := 2 ^ hrBits k ℓ

/-- Polynomial degree bound `d_k(ℓ) = k ℓ`. -/
@[expose] def hrD (k ℓ : ℕ) : ℕ := k * ℓ

/-- Number of columns `m_k(ℓ) = k ℓ b_k(ℓ)`. -/
@[expose] def hrCol (k ℓ : ℕ) : ℕ := k * ℓ * hrBits k ℓ

/-- Active variable count `n_k(ℓ) = m_k(ℓ) q_k(ℓ)`. -/
@[expose] def hrN (k ℓ : ℕ) : ℕ := hrCol k ℓ * hrQ k ℓ

/-- Largest integer `ℓ ≥ max 10 k` with `n_k(ℓ) ≤ N` (defaulting to `max 10 k` below threshold). -/
@[expose] def hrEll (k N : ℕ) : ℕ :=
  if 2 ≤ k ∧ hrN k (max 10 k) ≤ N then
    ((Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N)).sup id
  else max 10 k

/-! ### Finite-field polynomial graphs and the explicit family `f_{HR, N}^{(k)}` -/

/-- Canonical bijection `Fin (2 ^ b) ≃ GaloisField 2 b` for `b ≠ 0`. -/
@[expose] noncomputable def gf2Equiv (b : ℕ) (hb : b ≠ 0) : Fin (2 ^ b) ≃ GaloisField 2 b :=
  haveI : NeZero b := ⟨hb⟩
  (Finite.equivFinOfCardEq (GaloisField.card 2 b hb)).symm

/-- Evaluation of a polynomial `P ∈ F_{q_k}[t]_{< d_k}` (encoded by its coefficient vector
`Fin (hrD k ℓ) → Fin (hrQ k ℓ)`) at a field point `x : Fin (hrQ k ℓ)`. -/
@[expose] noncomputable def hrPolyEval (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ))
    (x : Fin (hrQ k ℓ)) : Fin (hrQ k ℓ) :=
  let e := gf2Equiv (hrBits k ℓ) (by unfold hrBits; omega)
  e.symm (∑ j : Fin (hrD k ℓ), e (P j) * (e x) ^ j.val)

/-- Canonical column point in `Fin (hrQ k ℓ)` (exact embedding `i ↦ i` when `m_k(ℓ) < q_k(ℓ)`). -/
@[expose] def hrColElem (k ℓ : ℕ) (i : Fin (hrCol k ℓ)) : Fin (hrQ k ℓ) :=
  ⟨i.val % hrQ k ℓ, Nat.mod_lt _ (pow_pos (by norm_num) _)⟩

/-- Graph `Γ(P) = {(i, P(i)) : i ∈ [m_k]} ⊆ [m_k] × F_{q_k}` of `P ∈ P_k`. -/
@[expose] noncomputable def hrGraph (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
    Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) :=
  Finset.univ.image (fun i : Fin (hrCol k ℓ) => (i, hrPolyEval k ℓ P (hrColElem k ℓ i)))

/-- Embed `z ⊆ Fin m × Fin q` into `Fin N` via `(i, j) ↦ i * q + j`, padding all dummy
coordinates `≥ m * q` with `0` (exact injection whenever `m * q ≤ N`). -/
@[expose] def padToN {m q : ℕ} (N : ℕ) (z : Finset (Fin m × Fin q)) : Finset (Fin N) :=
  Finset.univ.filter (fun idx : Fin N =>
    ∃ (i : Fin m) (j : Fin q), (i, j) ∈ z ∧ i.val * q + j.val = idx.val)

/-- The explicit `k`-dependent Harnik–Raz monotone Boolean function `f_{HR, N}^{(k)}` on `Fin N`
(conventionally `False` for `N < n_k(max(10, k))`). -/
@[expose] def harnikRazFn (k N : ℕ) (x : Finset (Fin N)) : Prop :=
  if 2 ≤ k ∧ hrN k (max 10 k) ≤ N then
    ∃ P : Fin (hrD k (hrEll k N)) → Fin (hrQ k (hrEll k N)),
      padToN N (hrGraph k (hrEll k N) P) ⊆ x
  else False

/-- Uniform probability of an event over `P ~ Unif(P_k)`. -/
@[expose] noncomputable def hrPolyProb (k ℓ : ℕ)
    (E : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) : ℝ :=
  open Classical in
  (∑ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), if E P then (1 : ℝ) else 0) /
    ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))

/-- Uniform expectation of a real function over `P ~ Unif(P_k)`. -/
@[expose] noncomputable def hrPolyExpect (k ℓ : ℕ)
    (f : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → ℝ) : ℝ :=
  (∑ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), f P) / ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))

/-- YES-set `U_{HR}(ℓ) = {Γ(P) : P ∈ P_2}` embedded in `Fin (hrN 2 ℓ)` for Triangle-DAG lower
bounds. -/
@[expose] noncomputable def hrYesSet (ℓ : ℕ) : Finset (Finset (Fin (hrN 2 ℓ))) :=
  Finset.univ.image (fun P : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ) =>
    padToN (hrN 2 ℓ) (hrGraph 2 ℓ P))

/-- NO-set `V_{HR}(ℓ) = {y ⊆ Fin (hrN 2 ℓ) : f_{HR, n_2}(y) = 0}` for Triangle-DAG lower
bounds. -/
@[expose] noncomputable def hrNoSet (ℓ : ℕ) : Finset (Finset (Fin (hrN 2 ℓ))) :=
  Finset.univ.filter (fun y : Finset (Fin (hrN 2 ℓ)) =>
    ∀ P : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ), ¬ padToN (hrN 2 ℓ) (hrGraph 2 ℓ P) ⊆ y)

/-! ### Uniform polynomial-graph probability basics -/

/-- The finite field order `hrQ k ℓ = 2^{hrBits k ℓ}` is strictly positive. -/
theorem hrQ_pos (k ℓ : ℕ) : 0 < hrQ k ℓ := by
  unfold hrQ
  positivity

/-- Uniform polynomial event probability is nonnegative. -/
theorem hrPolyProb_nonneg (k ℓ : ℕ) (E : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    0 ≤ hrPolyProb k ℓ E := by
  classical
  unfold hrPolyProb
  apply div_nonneg
  · refine Finset.sum_nonneg fun P _ => ?_
    split_ifs <;> norm_num
  · positivity

/-- Monotonicity of uniform polynomial event probability under implication. -/
theorem hrPolyProb_mono (k ℓ : ℕ) {E₁ E₂ : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop}
    (h : ∀ P, E₁ P → E₂ P) :
    hrPolyProb k ℓ E₁ ≤ hrPolyProb k ℓ E₂ := by
  classical
  unfold hrPolyProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun P _ => ?_
  by_cases h1 : E₁ P
  · simp only [h1, h P h1, ↓reduceIte, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> norm_num

/-- Uniform probability of `False` is `0`. -/
theorem hrPolyProb_false (k ℓ : ℕ) : hrPolyProb k ℓ (fun _ => False) = 0 := by
  classical
  unfold hrPolyProb
  simp only [↓reduceIte, Finset.sum_const_zero, zero_div]

/-- Uniform probability of `True` is `1`. -/
theorem hrPolyProb_true (k ℓ : ℕ) : hrPolyProb k ℓ (fun _ => True) = 1 := by
  classical
  unfold hrPolyProb
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hpos : (0 : ℝ) < (hrQ k ℓ : ℝ) ^ (hrD k ℓ) := by
    have : (0 : ℝ) < (hrQ k ℓ : ℝ) := Nat.cast_pos.mpr (hrQ_pos k ℓ)
    positivity
  exact div_self (ne_of_gt hpos)

/-- Binary union bound under uniform polynomial probability. -/
theorem hrPolyProb_or_le (k ℓ : ℕ) (E₁ E₂ : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    hrPolyProb k ℓ (fun P => E₁ P ∨ E₂ P) ≤ hrPolyProb k ℓ E₁ + hrPolyProb k ℓ E₂ := by
  classical
  unfold hrPolyProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  by_cases h1 : E₁ P <;> by_cases h2 : E₂ P
  · simp only [h1, h2, or_self, ↓reduceIte]; norm_num
  · simp only [h1, h2, or_false, ↓reduceIte, add_zero, le_refl]
  · simp only [h1, h2, or_true, ↓reduceIte, zero_add, le_refl]
  · simp only [h1, h2, or_self, ↓reduceIte, add_zero, le_refl]

/-- Finite union bound over a `Finset α` under uniform polynomial probability. -/
theorem hrPolyProb_exists_finset_le {α : Type*} (k ℓ : ℕ) (s : Finset α)
    (E : α → (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    hrPolyProb k ℓ (fun P => ∃ a ∈ s, E a P) ≤ ∑ a ∈ s, hrPolyProb k ℓ (E a) := by
  classical
  unfold hrPolyProb
  rw [← Finset.sum_div, Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) (by positivity)
  by_cases h : ∃ a ∈ s, E a P
  · obtain ⟨a₀, ha₀, hE⟩ := h
    simp only [show ∃ a ∈ s, E a P from ⟨a₀, ha₀, hE⟩, ↓reduceIte]
    have hle := Finset.single_le_sum
      (f := fun a => open Classical in if E a P then (1 : ℝ) else 0)
      (fun a _ => by split_ifs <;> norm_num) ha₀
    simpa only [hE, ↓reduceIte] using hle
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num

end Cslib.Circuits.Monotone.RealWPluck
