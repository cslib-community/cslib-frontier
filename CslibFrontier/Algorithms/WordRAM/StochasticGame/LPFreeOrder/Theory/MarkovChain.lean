/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.BareissMMatrix
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Markov-Chain Valuations and Saddle-Point Game Values for Simple Stochastic Games

This module defines the exact rational Markov-chain valuation `SimpleStochasticGame.chainVal` for
arbitrary (possibly non-stopping) finite Simple Stochastic Games under a fixed positional strategy
pair `(σ, ρ)`, establishes its unique harmonic characterization (`chainVal_eq_of_harmonic`), and
introduces the positional saddle-point game value predicate (`IsSaddlePair`, `IsGameValue`) along
with uniqueness (`gameValue_unique`).

## Main definitions and results

* `SimpleStochasticGame.evalStep`, `SimpleStochasticGame.chainReachStep`,
  `SimpleStochasticGame.chainReach1`.
* `SimpleStochasticGame.chainMatrix`, `SimpleStochasticGame.chainRhs`,
  `SimpleStochasticGame.chainMatrix_isHalfAvgSystem`.
* `SimpleStochasticGame.chainVal`, `SimpleStochasticGame.chainVal_mem_Icc`,
  `SimpleStochasticGame.chainVal_evalStep`, `SimpleStochasticGame.chainVal_eq_of_harmonic`.
* `SimpleStochasticGame.IsSaddlePair`, `SimpleStochasticGame.IsGameValue`,
  `SimpleStochasticGame.gameValue_unique`.

## Implementation notes

* `IsSaddlePair` is modeled as a `Prop`-valued structure with named fields (`isMax`, `isMin`,
  `le_min`, `max_le`), avoiding nested positional projections.
* `chainMatrix` and `chainRhs` are exposed for the discounted `λ`-SSG construction in
  `Theory.Determinacy`, while `halfAvgMMatrixQ_mulVec_apply` serves as the shared matrix-vector
  normal form.

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

namespace SimpleStochasticGame

/-! ## Exact Markov-chain value `chainVal G σ ρ` -/

/-- One-step evaluation operator of a fixed strategy pair `(σ, ρ)`. -/
@[expose] def evalStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (x : Fin G.n → ℚ) (u : Fin G.n) : ℚ :=
  match G.vtype u with
  | .sink0 => 0
  | .sink1 => 1
  | .max => x (σ u)
  | .min => x (ρ u)
  | .avg => (x (G.avgLeft u) + x (G.avgRight u)) / 2

/-- One backward reachability step toward `sink1` under strategy pair `(σ, ρ)`. -/
@[expose] def chainReachStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (S : Finset (Fin G.n)) : Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (u ∈ S) ||
    match G.vtype u with
    | .sink0 => false
    | .sink1 => true
    | .max => decide (σ u ∈ S)
    | .min => decide (ρ u ∈ S)
    | .avg => decide (G.avgLeft u ∈ S) || decide (G.avgRight u ∈ S)

/-- Vertices that can reach `sink1` with positive probability under `(σ, ρ)`. -/
@[expose] def chainReach1 (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    Finset (Fin G.n) :=
  (G.chainReachStep σ ρ)^[G.n] (Finset.univ.filter fun u => G.vtype u = .sink1)

/-- Half-average transition matrix restricted to active vertices in `chainReach1 \ {sink1}`. -/
@[expose] def chainMatrix (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    Matrix (Fin G.n) (Fin G.n) ℤ :=
  Matrix.of fun u v =>
    if u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1 ∧
        v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1 then
      match G.vtype u with
      | .sink0 | .sink1 => 0
      | .max => if σ u = v then 2 else 0
      | .min => if ρ u = v then 2 else 0
      | .avg => (if G.avgLeft u = v then 1 else 0) + (if G.avgRight u = v then 1 else 0)
    else 0

/-- Right-hand side vector for the active Markov-chain system under `(σ, ρ)`. -/
@[expose] def chainRhs (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (u : Fin G.n) : ℤ :=
  if G.vtype u = .sink1 then 2
  else if u ∈ G.chainReach1 σ ρ then
    match G.vtype u with
    | .sink0 | .sink1 => 0
    | .max => if G.vtype (σ u) = .sink1 then 2 else 0
    | .min => if G.vtype (ρ u) = .sink1 then 2 else 0
    | .avg =>
      (if G.vtype (G.avgLeft u) = .sink1 then 1 else 0) +
      (if G.vtype (G.avgRight u) = .sink1 then 1 else 0)
  else 0

/-- Exact rational Markov-chain valuation `chainVal G σ ρ u ∈ [0, 1]` (probability of reaching
`sink1` from `u` under positional strategies `(σ, ρ)`). -/
noncomputable def chainVal (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) : Fin G.n → ℚ :=
  (halfAvgMMatrixQ (G.chainMatrix σ ρ))⁻¹ *ᵥ fun u => (G.chainRhs σ ρ u : ℚ)

section MarkovChain

variable (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)

/-- Membership characterization of one backward reachability step `chainReachStep G σ ρ S`. -/
theorem mem_chainReachStep_iff (S : Finset (Fin G.n)) (u : Fin G.n) :
    u ∈ G.chainReachStep σ ρ S ↔
      u ∈ S ∨
      match G.vtype u with
      | .sink0 => False
      | .sink1 => True
      | .max => σ u ∈ S
      | .min => ρ u ∈ S
      | .avg => G.avgLeft u ∈ S ∨ G.avgRight u ∈ S := by
  simp only [chainReachStep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  cases G.vtype u <;> simp

private theorem chainReachStep_inc (S : Finset (Fin G.n)) : S ⊆ G.chainReachStep σ ρ S := by
  intro u hu
  rw [mem_chainReachStep_iff]
  exact Or.inl hu

/-- `chainReach1 G σ ρ` is a fixed point of `chainReachStep G σ ρ`. -/
theorem chainReachStep_chainReach1 :
    G.chainReachStep σ ρ (G.chainReach1 σ ρ) = G.chainReach1 σ ρ := by
  simpa [chainReach1, Fintype.card_fin] using
    iterate_fixed_of_card (G.chainReachStep_inc σ ρ)
      (Finset.univ.filter fun u => G.vtype u = .sink1)

/-- Every `sink1` vertex belongs to `chainReach1 G σ ρ`. -/
theorem sink1_mem_chainReach1 {u : Fin G.n} (hu : G.vtype u = .sink1) :
    u ∈ G.chainReach1 σ ρ := by
  have hsub := iterate_mono_subset (G.chainReachStep_inc σ ρ)
    (Finset.univ.filter fun w => G.vtype w = .sink1) G.n
  exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

/-- No `sink0` vertex belongs to `chainReach1 G σ ρ`. -/
theorem sink0_notMem_chainReach1 {u : Fin G.n} (hu : G.vtype u = .sink0) :
    u ∉ G.chainReach1 σ ρ := by
  have haux : ∀ k, u ∉ (G.chainReachStep σ ρ)^[k]
      (Finset.univ.filter fun w => G.vtype w = .sink1) := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih =>
      rw [Function.iterate_succ_apply', mem_chainReachStep_iff]
      simp [hu, ih]
  exact haux G.n

private def chainActiveVal (x : Fin G.n → ℚ) (w : Fin G.n) : ℚ :=
  if w ∈ G.chainReach1 σ ρ ∧ G.vtype w ≠ .sink1 then x w else 0

private theorem chainRhs_nonneg (u : Fin G.n) : 0 ≤ G.chainRhs σ ρ u := by
  unfold chainRhs
  by_cases h1 : G.vtype u = .sink1
  · rw [ite_eq_left h1]
    norm_num
  · rw [ite_eq_right h1]
    by_cases h2 : u ∈ G.chainReach1 σ ρ
    · rw [ite_eq_left h2]
      cases G.vtype u with
      | sink0 | sink1 => norm_num
      | max => split_ifs <;> norm_num
      | min => split_ifs <;> norm_num
      | avg => split_ifs <;> norm_num
    · rw [ite_eq_right h2]

private theorem sum_chainMatrix_mul_eq (x : Fin G.n → ℚ) {u : Fin G.n}
    (hR : u ∈ G.chainReach1 σ ρ) (ht1 : G.vtype u ≠ .sink1) :
    ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v =
      match G.vtype u with
      | .sink0 | .sink1 => 0
      | .max => 2 * G.chainActiveVal σ ρ x (σ u)
      | .min => 2 * G.chainActiveVal σ ρ x (ρ u)
      | .avg =>
        G.chainActiveVal σ ρ x (G.avgLeft u) + G.chainActiveVal σ ρ x (G.avgRight u) := by
  have hsingle : ∀ (w : Fin G.n),
      (∑ v : Fin G.n, ((if u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1 ∧
          v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1 then
          if w = v then (2 : ℤ) else 0 else 0 : ℤ) : ℚ) * x v) =
        2 * G.chainActiveVal σ ρ x w := fun w => by
    trans ∑ v : Fin G.n, if v = w then (2 : ℚ) * G.chainActiveVal σ ρ x w else 0
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hveq : w = v
      · subst hveq
        dsimp only [chainActiveVal]
        split_ifs <;> simp_all
      · simp [hveq, Ne.symm hveq]
    · simp
  cases ht : G.vtype u with
  | sink0 => simp [chainMatrix, ht]
  | sink1 => exact absurd ht ht1
  | max => simpa only [chainMatrix, Matrix.of_apply, ht] using hsingle (σ u)
  | min => simpa only [chainMatrix, Matrix.of_apply, ht] using hsingle (ρ u)
  | avg =>
    trans (∑ v : Fin G.n, if v = G.avgLeft u then G.chainActiveVal σ ρ x (G.avgLeft u) else 0) +
      (∑ v : Fin G.n, if v = G.avgRight u then G.chainActiveVal σ ρ x (G.avgRight u) else 0)
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [chainMatrix, Matrix.of_apply, hR, ht, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, chainActiveVal]
      by_cases hl : G.avgLeft u = v <;> by_cases hr : G.avgRight u = v
      · subst hl
        rw [hr]
        split_ifs <;> push_cast <;> ring
      · subst hl
        split_ifs <;> simp_all [Ne.symm hr]
      · subst hr
        split_ifs <;> simp_all [Ne.symm hl]
      · split_ifs <;> simp_all [Ne.symm hl, Ne.symm hr]
    · simp

/-- Combining `chainMatrix` and `chainRhs` at an active vertex recovers `2 * evalStep`. -/
theorem sum_chainMatrix_add_rhs_eq
    {x : Fin G.n → ℚ} (hzero : ∀ w, w ∉ G.chainReach1 σ ρ → x w = 0)
    (hsink1 : ∀ w, G.vtype w = .sink1 → x w = 1)
    {u : Fin G.n} (hR : u ∈ G.chainReach1 σ ρ) (ht1 : G.vtype u ≠ .sink1) :
    ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v + (G.chainRhs σ ρ u : ℚ) =
      2 * G.evalStep σ ρ x u := by
  have hval_split : ∀ w : Fin G.n,
      G.chainActiveVal σ ρ x w + (if G.vtype w = .sink1 then (1 : ℚ) else 0) = x w := fun w => by
    dsimp only [chainActiveVal]
    by_cases hw1 : G.vtype w = .sink1
    · simp [hw1, hsink1 w hw1]
    · by_cases hwR : w ∈ G.chainReach1 σ ρ <;> simp [hw1, hwR, hzero w]
  have hsum := G.sum_chainMatrix_mul_eq σ ρ x hR ht1
  cases ht : G.vtype u with
  | sink0 => exact absurd hR (G.sink0_notMem_chainReach1 σ ρ ht)
  | sink1 => exact absurd ht ht1
  | max =>
    simp only [ht] at hsum
    rw [hsum]
    have hrhs : (G.chainRhs σ ρ u : ℚ) = 2 * (if G.vtype (σ u) = .sink1 then (1 : ℚ) else 0) := by
      simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
      split_ifs <;> norm_num
    rw [hrhs]
    simp only [evalStep, ht]
    linarith [hval_split (σ u)]
  | min =>
    simp only [ht] at hsum
    rw [hsum]
    have hrhs : (G.chainRhs σ ρ u : ℚ) = 2 * (if G.vtype (ρ u) = .sink1 then (1 : ℚ) else 0) := by
      simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
      split_ifs <;> norm_num
    rw [hrhs]
    simp only [evalStep, ht]
    linarith [hval_split (ρ u)]
  | avg =>
    simp only [ht] at hsum
    rw [hsum]
    have hrhs : (G.chainRhs σ ρ u : ℚ) =
        (if G.vtype (G.avgLeft u) = .sink1 then (1 : ℚ) else 0) +
        (if G.vtype (G.avgRight u) = .sink1 then (1 : ℚ) else 0) := by
      simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
      split_ifs <;> norm_num
    rw [hrhs]
    simp only [evalStep, ht]
    linarith [hval_split (G.avgLeft u), hval_split (G.avgRight u)]

private theorem chainMatrix_rowSum_add_rhs_le (u : Fin G.n) :
    ∑ v : Fin G.n, G.chainMatrix σ ρ u v + G.chainRhs σ ρ u ≤ 2 := by
  by_cases ht1 : G.vtype u = .sink1
  · have h0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, ht1]
    simp [h0, chainRhs, ht1]
  · by_cases hR : u ∈ G.chainReach1 σ ρ
    · have hQ : ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) + (G.chainRhs σ ρ u : ℚ) ≤ 2 := by
        have hsum := G.sum_chainMatrix_mul_eq σ ρ (fun _ => 1) hR ht1
        simp only [mul_one] at hsum
        rw [hsum]
        have hpair : ∀ w : Fin G.n,
            G.chainActiveVal σ ρ (fun _ => 1) w +
            (if G.vtype w = .sink1 then (1 : ℚ) else 0) ≤ 1 := fun w => by
          dsimp only [chainActiveVal]
          split_ifs with h1 h2
          · exact absurd h2 h1.2
          · norm_num
          · norm_num
          · norm_num
        cases ht : G.vtype u with
        | sink0 => simp [chainRhs, ht]
        | sink1 => exact absurd ht ht1
        | max =>
          simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
          have hσ_le := hpair (σ u)
          dsimp only [chainActiveVal] at hσ_le ⊢
          split_ifs at hσ_le ⊢ <;> cast_linarith
        | min =>
          simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
          have hρ_le := hpair (ρ u)
          dsimp only [chainActiveVal] at hρ_le ⊢
          split_ifs at hρ_le ⊢ <;> cast_linarith
        | avg =>
          simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
          have hl := hpair (G.avgLeft u)
          have hr := hpair (G.avgRight u)
          dsimp only [chainActiveVal] at hl hr ⊢
          split_ifs at hl hr ⊢ <;> cast_linarith
      exact_mod_cast hQ
    · have h0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hR]
      simp [h0, chainRhs, hR, ht1]

/-- The active Markov-chain system `(chainMatrix G σ ρ, chainRhs G σ ρ)` is always absorbing
half-average (`IsHalfAvgSystem`). -/
theorem chainMatrix_isHalfAvgSystem :
    IsHalfAvgSystem (G.chainMatrix σ ρ) (G.chainRhs σ ρ) := by
  have hnonneg : ∀ u v, 0 ≤ G.chainMatrix σ ρ u v := fun u v => by
    unfold chainMatrix
    simp only [Matrix.of_apply]
    split_ifs <;> cases G.vtype u <;> norm_num
  have hsum_rhs := G.chainMatrix_rowSum_add_rhs_le σ ρ
  refine
    { absorbing :=
        { nonneg := hnonneg
          rowSum_le := fun u => by linarith [hsum_rhs u, G.chainRhs_nonneg σ ρ u]
          absorbing := ?_ }
      rhs_nonneg := G.chainRhs_nonneg σ ρ
      rowSum_add_rhs_le := hsum_rhs }
  -- Absorbing property: pick a vertex of `S` with minimal reachability distance to `sink1`.
  intro S hS
  by_cases hbad : ∃ u ∈ S, ¬(u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1)
  · obtain ⟨u, huS, hnot⟩ := hbad
    refine ⟨u, huS, ?_⟩
    have h0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by
      simp only [chainMatrix, Matrix.of_apply]
      rw [ite_eq_right (fun ⟨huR, hu1, _, _⟩ => hnot ⟨huR, hu1⟩)]
    simp [h0]
  · push Not at hbad
    classical
    let base := Finset.univ.filter fun w => G.vtype w = .sink1
    let stepOf : Fin G.n → ℕ := fun u =>
      if h : ∃ t, u ∈ (G.chainReachStep σ ρ)^[t] base then Nat.find h else G.n + 1
    obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S stepOf hS
    have hu_ex : ∃ t, u ∈ (G.chainReachStep σ ρ)^[t] base := ⟨G.n, (hbad u huS).1⟩
    have hu_not0 : u ∉ base := by simp [base, (hbad u huS).2]
    have hstep_eq : stepOf u = Nat.find hu_ex := dite_eq_left hu_ex
    have hfind_mem : u ∈ (G.chainReachStep σ ρ)^[Nat.find hu_ex] base := Nat.find_spec hu_ex
    have hfind_pos : 0 < Nat.find hu_ex := by
      cases hz : Nat.find hu_ex with
      | zero =>
        rw [hz] at hfind_mem
        exact absurd hfind_mem hu_not0
      | succ _ => exact Nat.succ_pos _
    obtain ⟨t, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero hfind_pos.ne'
    have hu_not_t : u ∉ (G.chainReachStep σ ρ)^[t] base := Nat.find_min hu_ex (by omega)
    have hu_in_succ : u ∈ G.chainReachStep σ ρ ((G.chainReachStep σ ρ)^[t] base) := by
      simpa [ht_eq, Function.iterate_succ_apply'] using hfind_mem
    have hnot_in_S : ∀ w, w ∈ (G.chainReachStep σ ρ)^[t] base → w ∉ S := by
      intro w hw hwS
      have hw_ex : ∃ k, w ∈ (G.chainReachStep σ ρ)^[k] base := ⟨t, hw⟩
      have hle := hmin w hwS
      have hfw : Nat.find hw_ex ≤ t := Nat.find_min' hw_ex hw
      have hsw : stepOf w = Nat.find hw_ex := dite_eq_left hw_ex
      omega
    refine ⟨u, huS, ?_⟩
    rw [mem_chainReachStep_iff] at hu_in_succ
    have hu_step := hu_in_succ.resolve_left hu_not_t
    cases ht : G.vtype u with
    | sink0 => simp [ht] at hu_step
    | sink1 => exact absurd ht (hbad u huS).2
    | max =>
      simp only [ht] at hu_step
      have hnotS : σ u ∉ S := hnot_in_S (σ u) hu_step
      have h0 : ∀ v ∈ S, G.chainMatrix σ ρ u v = 0 := fun v hv => by
        have hne : σ u ≠ v := fun heq => hnotS (heq ▸ hv)
        simp [chainMatrix, ht, hne]
      rw [Finset.sum_eq_zero h0]
      norm_num
    | min =>
      simp only [ht] at hu_step
      have hnotS : ρ u ∉ S := hnot_in_S (ρ u) hu_step
      have h0 : ∀ v ∈ S, G.chainMatrix σ ρ u v = 0 := fun v hv => by
        have hne : ρ u ≠ v := fun heq => hnotS (heq ▸ hv)
        simp [chainMatrix, ht, hne]
      rw [Finset.sum_eq_zero h0]
      norm_num
    | avg =>
      simp only [ht] at hu_step
      have hle1 : ∑ v ∈ S, G.chainMatrix σ ρ u v ≤ 1 := by
        have hbound (w : Fin G.n)
            (hb : ∀ v ∈ S, G.chainMatrix σ ρ u v ≤ if w = v then (1 : ℤ) else 0) :
            ∑ v ∈ S, G.chainMatrix σ ρ u v ≤ 1 :=
          calc ∑ v ∈ S, G.chainMatrix σ ρ u v
              ≤ ∑ v ∈ S, (if w = v then (1 : ℤ) else 0) := Finset.sum_le_sum hb
            _ ≤ ∑ v : Fin G.n, (if w = v then (1 : ℤ) else 0) :=
                Finset.sum_le_univ_sum_of_nonneg fun v => by split_ifs <;> omega
            _ = 1 := by simp
        rcases hu_step with hl | hr
        · refine hbound (G.avgRight u) fun v hv => ?_
          have hne : G.avgLeft u ≠ v := fun heq => hnot_in_S (G.avgLeft u) hl (heq ▸ hv)
          simp only [chainMatrix, Matrix.of_apply, ht, hne, ↓reduceIte, zero_add]
          split_ifs <;> omega
        · refine hbound (G.avgLeft u) fun v hv => ?_
          have hne : G.avgRight u ≠ v := fun heq => hnot_in_S (G.avgRight u) hr (heq ▸ hv)
          simp only [chainMatrix, Matrix.of_apply, ht, hne, ↓reduceIte, add_zero]
          split_ifs <;> omega
      omega

/-- Every coordinate of `chainVal G σ ρ` lies in `[0, 1]`. -/
theorem chainVal_mem_Icc (u : Fin G.n) :
    0 ≤ G.chainVal σ ρ u ∧ G.chainVal σ ρ u ≤ 1 := by
  have hsys := G.chainMatrix_isHalfAvgSystem σ ρ
  refine hsys.absorbing.inv_mulVec_mem_Icc
    (fun i => by exact_mod_cast hsys.rhs_nonneg i) (fun i => ?_) u
  have hQ : ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) + (G.chainRhs σ ρ i : ℚ) ≤ 2 := by
    exact_mod_cast hsys.rowSum_add_rhs_le i
  linarith

/-- Linear system satisfied by `chainVal G σ ρ`. -/
theorem chainVal_mulVec :
    halfAvgMMatrixQ (G.chainMatrix σ ρ) *ᵥ G.chainVal σ ρ =
      fun i => (G.chainRhs σ ρ i : ℚ) := by
  have hA := (G.chainMatrix_isHalfAvgSystem σ ρ).absorbing
  rw [chainVal, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]

/-- Outside `chainReach1 G σ ρ`, the Markov-chain valuation vanishes. -/
theorem chainVal_eq_zero_of_notMem {u : Fin G.n} (hu : u ∉ G.chainReach1 σ ρ) :
    G.chainVal σ ρ u = 0 := by
  have hu_row := congrFun (G.chainVal_mulVec σ ρ) u
  have hne1 : G.vtype u ≠ .sink1 := fun h => hu (G.sink1_mem_chainReach1 σ ρ h)
  have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hu]
  have hb0 : G.chainRhs σ ρ u = 0 := by simp [chainRhs, hu, hne1]
  rw [halfAvgMMatrixQ_mulVec_apply] at hu_row
  simp only [hA0, hb0, Int.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero] at hu_row
  linarith

/-- At every `sink1` vertex, `chainVal G σ ρ` equals `1`. -/
theorem chainVal_sink1 {u : Fin G.n} (hu : G.vtype u = .sink1) :
    G.chainVal σ ρ u = 1 := by
  have hu_row := congrFun (G.chainVal_mulVec σ ρ) u
  have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hu]
  have hb2 : G.chainRhs σ ρ u = 2 := by simp [chainRhs, hu]
  rw [halfAvgMMatrixQ_mulVec_apply] at hu_row
  simp only [hA0, hb2, Int.cast_zero, Int.cast_ofNat, zero_mul, Finset.sum_const_zero,
    sub_zero] at hu_row
  linarith

/-- `chainVal G σ ρ` is harmonic with respect to `evalStep G σ ρ`. -/
theorem chainVal_evalStep (u : Fin G.n) :
    G.chainVal σ ρ u = G.evalStep σ ρ (G.chainVal σ ρ) u := by
  by_cases hR : u ∈ G.chainReach1 σ ρ
  · by_cases ht1 : G.vtype u = .sink1
    · rw [G.chainVal_sink1 σ ρ ht1]
      simp [evalStep, ht1]
    · have hu_row := congrFun (G.chainVal_mulVec σ ρ) u
      rw [halfAvgMMatrixQ_mulVec_apply] at hu_row
      have htot := G.sum_chainMatrix_add_rhs_eq σ ρ
        (fun _ hw => G.chainVal_eq_zero_of_notMem σ ρ hw)
        (fun _ hw => G.chainVal_sink1 σ ρ hw) hR ht1
      linarith
  · -- Outside `chainReach1`: `u` and its successors are outside `chainReach1`, so both sides `0`.
    have hfix := G.chainReachStep_chainReach1 σ ρ
    have hnot : u ∉ G.chainReachStep σ ρ (G.chainReach1 σ ρ) := by rwa [hfix]
    rw [mem_chainReachStep_iff, not_or] at hnot
    have hnot2 := hnot.2
    rw [G.chainVal_eq_zero_of_notMem σ ρ hR]
    cases ht : G.vtype u with
    | sink0 => simp [evalStep, ht]
    | sink1 => simp [ht] at hnot2
    | max =>
      simp only [ht] at hnot2
      simp [evalStep, ht, G.chainVal_eq_zero_of_notMem σ ρ hnot2]
    | min =>
      simp only [ht] at hnot2
      simp [evalStep, ht, G.chainVal_eq_zero_of_notMem σ ρ hnot2]
    | avg =>
      simp only [ht, not_or] at hnot2
      simp [evalStep, ht, G.chainVal_eq_zero_of_notMem σ ρ hnot2.1,
        G.chainVal_eq_zero_of_notMem σ ρ hnot2.2]

end MarkovChain

/-- Any `sink1`-free set closed under `(σ, ρ)` is disjoint from `chainReach1 G σ ρ`. -/
theorem chainVal_eq_zero_of_closed_avoid_sink1
    {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {S : Finset (Fin G.n)} (hns : ∀ u ∈ S, G.vtype u ≠ .sink1)
    (hclosed : ∀ u ∈ S, match G.vtype u with
      | .sink0 | .sink1 => True
      | .max => σ u ∈ S
      | .min => ρ u ∈ S
      | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S) :
    ∀ u ∈ S, u ∉ G.chainReach1 σ ρ := by
  have haux : ∀ k, ∀ u ∈ S,
      u ∉ (G.chainReachStep σ ρ)^[k] (Finset.univ.filter fun w => G.vtype w = .sink1) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      simp [hns u hu]
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply', mem_chainReachStep_iff, not_or]
      refine ⟨ih u hu, ?_⟩
      have hc := hclosed u hu
      cases ht : G.vtype u with
      | sink0 => exact id
      | sink1 => exact absurd ht (hns u hu)
      | max =>
        simp only [ht] at hc
        exact ih (σ u) hc
      | min =>
        simp only [ht] at hc
        exact ih (ρ u) hc
      | avg =>
        simp only [ht] at hc
        exact not_or.mpr ⟨ih _ hc.1, ih _ hc.2⟩
  exact haux G.n

/-- Uniqueness characterization of `chainVal G σ ρ`: any valuation vanishing outside
`chainReach1 G σ ρ` and harmonic (`x u = evalStep G σ ρ x u`) on `chainReach1 G σ ρ` equals
`chainVal G σ ρ`. -/
theorem chainVal_eq_of_harmonic {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {x : Fin G.n → ℚ}
    (hzero : ∀ u, u ∉ G.chainReach1 σ ρ → x u = 0)
    (heval : ∀ u, u ∈ G.chainReach1 σ ρ → x u = G.evalStep σ ρ x u) :
    x = G.chainVal σ ρ := by
  have hA := (G.chainMatrix_isHalfAvgSystem σ ρ).absorbing
  have hmul : halfAvgMMatrixQ (G.chainMatrix σ ρ) *ᵥ x = fun i => (G.chainRhs σ ρ i : ℚ) := by
    funext u
    rw [halfAvgMMatrixQ_mulVec_apply]
    by_cases hR : u ∈ G.chainReach1 σ ρ
    · have hxu := heval u hR
      by_cases ht1 : G.vtype u = .sink1
      · have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, ht1]
        simp only [evalStep, ht1] at hxu
        simp [hA0, chainRhs, ht1, hxu]
      · have htot := G.sum_chainMatrix_add_rhs_eq σ ρ hzero (fun w hw1 => by
          have hw := heval w (G.sink1_mem_chainReach1 σ ρ hw1)
          simpa [evalStep, hw1] using hw) hR ht1
        linarith
    · have hne1 : G.vtype u ≠ .sink1 := fun h => hR (G.sink1_mem_chainReach1 σ ρ h)
      have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hR]
      simp [hA0, chainRhs, hR, hne1, hzero u hR]
  rw [chainVal, ← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]

/-! ## Positional saddle-point game values -/

/-- A positional strategy pair `(σ, ρ)` certifying that `v` is the saddle-point game value of
`G`. -/
structure IsSaddlePair (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ ρ : Fin G.n → Fin G.n) : Prop where
  /-- `σ` is a valid positional MAX strategy. -/
  isMax : G.IsMaxStrategy σ
  /-- `ρ` is a valid positional MIN strategy. -/
  isMin : G.IsMinStrategy ρ
  /-- `σ` guarantees at least `v` against every positional MIN strategy. -/
  le_min : ∀ ρ', G.IsMinStrategy ρ' → ∀ u, v u ≤ G.chainVal σ ρ' u
  /-- `ρ` holds every positional MAX strategy to at most `v`. -/
  max_le : ∀ σ', G.IsMaxStrategy σ' → ∀ u, G.chainVal σ' ρ u ≤ v u

/-- Positional saddle-point game value predicate for general (possibly non-stopping) SSGs. -/
@[expose] def IsGameValue (G : SimpleStochasticGame) (v : Fin G.n → ℚ) : Prop :=
  ∃ σ ρ, G.IsSaddlePair v σ ρ

/-- Uniqueness of the positional saddle-point game value on any SSG. -/
theorem gameValue_unique {G : SimpleStochasticGame} {v w : Fin G.n → ℚ}
    (hv : G.IsGameValue v) (hw : G.IsGameValue w) : v = w := by
  obtain ⟨σ₁, ρ₁, h₁⟩ := hv
  obtain ⟨σ₂, ρ₂, h₂⟩ := hw
  funext u
  exact le_antisymm ((h₁.le_min ρ₂ h₂.isMin u).trans (h₂.max_le σ₁ h₁.isMax u))
    ((h₂.le_min ρ₁ h₁.isMin u).trans (h₁.max_le σ₂ h₂.isMax u))

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
