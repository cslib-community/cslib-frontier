/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Streaming.JoinSizeLowerBound
import CslibFrontier.Computability.Streaming.JoinSize
import CslibFrontier.Computability.Streaming.MisraGries
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Client tests for AGMS join-size and heavy-hitter streaming lower bounds

Non-vacuous two-sided witnesses pairing `exactAlg`, `MisraGries`, and AGMS `joinSketchRandom`
with the streaming space lower bounds, plus the `1 ≤ n < k` boundary check.
-/

public section

namespace CslibFrontierTests.Streaming.JoinSizeLowerBound

open Cslib.Streaming

private def exactAlg {α β : Type} (f : List α → β) : Algorithm (List α) α β :=
  { init := [], update := fun q a => q ++ [a], output := f }

private theorem exactAlg_state {α β : Type} (f : List α → β) (s : List α) :
    (exactAlg f).state s = s := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s a ih =>
    rw [Algorithm.state_append, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil, ih]
    rfl

private theorem exactAlg_run {α β : Type} (f : List α → β) (s : List α) :
    (exactAlg f).run s = f s := by
  rw [Algorithm.run, exactAlg_state]
  rfl

private theorem exactAlg_spaceLE {α β : Type} [Fintype α] (f : List α → β) {m k : ℕ}
    (hk : Fintype.card α + 1 ≤ 2 ^ k) : (exactAlg f).SpaceLE m (k * m) := by
  have hcard : Fintype.card (Fin m → Option α) ≤ Fintype.card (Cslib.BitString (k * m)) := by
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
    calc (Fintype.card α + 1) ^ m ≤ (2 ^ k) ^ m := Nat.pow_le_pow_left hk m
      _ = 2 ^ (k * m) := (pow_mul 2 k m).symm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun s => e (fun i : Fin m => s[i.val]?), ?_⟩
  rintro s₁ ⟨t₁, ht₁, rfl⟩ s₂ ⟨t₂, ht₂, rfl⟩ h
  rw [exactAlg_state, exactAlg_state] at h ⊢
  have heq : (fun i : Fin m => t₁[i.val]?) = (fun i : Fin m => t₂[i.val]?) := e.injective h
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < m
  · exact congrFun heq ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Concrete exact-history witness for `joinSize_sanity_space_lower_bound`. -/
theorem witness_joinSize_sanity :
    ∃ (σ : Type) (μ : Randomized σ (Fin 200 ⊕ Fin 200) ℝ),
      μ.Solves (1 / 3) (fun s ans =>
        (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) = 0 →
          ans < (1 / 2 : ℝ)) ∧
        (4 ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) →
          (1 / 2 : ℝ) ≤ ans)) 1200 ∧
      μ.SpaceLE 600 (9 * 600) ∧
      ∀ b, μ.SpaceLE 600 b → 2 ≤ b := by
  let A := exactAlg fun s : List (Fin 200 ⊕ Fin 200) =>
    (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)
  let μ : Randomized (List (Fin 200 ⊕ Fin 200)) (Fin 200 ⊕ Fin 200) ℝ := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) = 0 →
        ans < (1 / 2 : ℝ)) ∧
      (4 ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) →
        (1 / 2 : ℝ) ≤ ans)) 1200 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    rw [exactAlg_run]
    refine ⟨fun h0 => by
      rw [h0]
      norm_num, fun h4 => ?_⟩
    have h4R : (4 : ℝ) ≤ (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ) :=
      by exact_mod_cast h4
    linarith
  have hsp : μ.SpaceLE 600 (9 * 600) := Randomized.spaceLE_pure
    (exactAlg_spaceLE _ (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      norm_num))
  refine ⟨List (Fin 200 ⊕ Fin 200), μ, hsol, hsp, fun b hb => ?_⟩
  have h := joinSize_sanity_space_lower_bound (α := Fin 200) (M := 600) (B := 4) (T := 1 / 2)
    (by decide) μ hsol hb
  have hsq : Nat.sqrt (4 - 1) = 1 := by
    have h1 := Nat.lt_succ_sqrt 3
    have h2 := Nat.sqrt_le 3
    change Nat.sqrt 3 = 1
    nlinarith
  rw [Fintype.card_fin, hsq] at h
  omega

-- Two-sided candidate-set heavy-hitter witness pairing `misraGries 4` and
-- `MisraGries.spaceLE_misraGries` with `heavyHitters_randomized_space_lower_bound` on `Fin 64`
-- (`k = 2`), plus a boundary instantiation with `1 ≤ n < k`.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 64) (Finset (Fin 64))),
      μ.Solves (1 / 3) (fun s T =>
        T.card ≤ 4 ∧ ∀ a : Fin 64, s.length < 4 * s.count a → a ∈ T) 2 ∧
      μ.SpaceLE 2 32 ∧
      ∀ b, μ.SpaceLE 2 b → 5 ≤ b := by
  let A : Algorithm (Multiset (Fin 64)) (Fin 64) (Finset (Fin 64)) :=
    (misraGries 4).reduce [] id fun f => Finset.univ.filter fun a => 0 < f a
  let μ : Randomized (Multiset (Fin 64)) (Fin 64) (Finset (Fin 64)) := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s T =>
      T.card ≤ 4 ∧ ∀ a : Fin 64, s.length < 4 * s.count a → a ∈ T) 2 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    have heq : A.run s = ((misraGries 4).state s).toFinset := by
      ext a
      dsimp only [A]
      rw [Algorithm.run_reduce, List.nil_append, List.map_id]
      simp [Algorithm.run, misraGries, Multiset.count_pos]
    rw [heq]
    refine ⟨MisraGries.card_toFinset_state_le s, fun a ha => ?_⟩
    exact Multiset.mem_toFinset.mpr (MisraGries.mem_state_of_length_lt_mul_count (by omega))
  have hsp : μ.SpaceLE 2 32 := Randomized.spaceLE_pure (Algorithm.SpaceLE.reduce []
    (MisraGries.spaceLE_misraGries (by
      simp only [Fintype.card_fin]
      norm_num)) id _)
  refine ⟨Multiset (Fin 64), μ, hsol, hsp, fun b hb => ?_⟩
  have h := heavyHitters_randomized_space_lower_bound (n := 64) (k := 2) (by decide) (by decide)
    μ hsol hb
  rw [show ((64 : ℕ) : ℝ) / (4 * ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  push_cast at h
  have hb5 : (5 : ℝ) ≤ (b : ℝ) := by linarith
  exact_mod_cast hb5

-- Boundary check: `heavyHitters_randomized_space_lower_bound` applies for `1 ≤ n < k`.
example :
    ∃ (σ : Type) (μ : Randomized σ (Fin 2) (Finset (Fin 2))),
      μ.Solves (1 / 3) (fun s T =>
        T.card ≤ 6 ∧ ∀ a : Fin 2, s.length < 6 * s.count a → a ∈ T) 3 ∧
      (3 : ℝ) * Real.logb 2 ((2 : ℝ) / (4 * (3 : ℝ))) - 1 ≤ (0 : ℝ) := by
  let A : Algorithm Unit (Fin 2) (Finset (Fin 2)) :=
    { init := (), update := fun _ _ => (), output := fun _ => Finset.univ }
  let μ : Randomized Unit (Fin 2) (Finset (Fin 2)) := PMF.pure A
  have hsol : μ.Solves (1 / 3) (fun s T =>
      T.card ≤ 6 ∧ ∀ a : Fin 2, s.length < 6 * s.count a → a ∈ T) 3 := by
    refine (Randomized.solves_pure A fun s _ => ?_).mono (by norm_num) le_rfl
    exact ⟨by simp [A, Algorithm.run], fun a _ => Finset.mem_univ a⟩
  have hsp : μ.SpaceLE 3 0 :=
    Randomized.spaceLE_pure ⟨fun _ => Fin.elim0, fun _ _ _ _ _ => rfl⟩
  exact ⟨Unit, μ, hsol, by
    simpa using heavyHitters_randomized_space_lower_bound (n := 2) (k := 3)
      (by decide) (by decide) μ hsol hsp⟩

private theorem sum_paritySign_eq_zero {α : Type*} [Fintype α] {m : ℕ}
    (e : α ≃ Fin (2 * m)) :
    ∑ y : α, (if (e y).val % 2 = 0 then (1 : ℤ) else -1) = 0 := by
  let pair : Fin m × Bool ≃ Fin (2 * m) :=
    { toFun := fun ⟨q, flag⟩ => ⟨2 * q.val + bif flag then 1 else 0, by
        have hq := q.isLt
        cases flag
        · simp
        · simp
          omega⟩
      invFun := fun i =>
        (⟨i.val / 2, by
            have := i.isLt
            omega⟩, decide (i.val % 2 = 1))
      left_inv := fun ⟨q, flag⟩ => by
        ext
        · cases flag
          · simp
          · simp
            omega
        · cases flag <;> simp
      right_inv := fun i => by
        ext
        dsimp only
        cases h : decide ((i : ℕ) % 2 = 1)
        · simp_all
          omega
        · simp_all
          omega }
  have hre : (∑ y : α, (if (e y).val % 2 = 0 then (1 : ℤ) else -1)) =
      ∑ p : Fin m × Bool, if (pair p).val % 2 = 0 then (1 : ℤ) else -1 := by
    simpa [Equiv.apply_symm_apply] using
      (Equiv.sum_comp (pair.trans e.symm) fun y => if (e y).val % 2 = 0 then (1 : ℤ) else -1).symm
  rw [hre, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Fintype.sum_bool]
  have h0 : (pair (q, false)).val % 2 = 0 := by simp [pair]
  have h1 : (pair (q, true)).val % 2 ≠ 0 := by simp [pair]
  simp [h0, h1]

-- Two-sided AGMS witness pairing `joinSketchRandom` (`solves_joinSketchRandom` and
-- `spaceLE_joinSketchRandom`) over `GaloisField 2 17` (`|α| = 2 ^ 17`) with
-- `joinSize_inv_sq_space_lower_bound` at `ε = 1 / 600`.
example :
    ∃ (σ α : Type) (_ : Fintype α) (_ : DecidableEq α) (μ : Randomized σ (α ⊕ α) ℝ),
      1 / (5 * (1 / 600 : ℝ) ^ 2) ≤ (Fintype.card α : ℝ) ∧
      μ.Solves (1 / 3) (fun s ans =>
        |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
          (1 / 600 : ℝ) * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (Fintype.card α) ∧
      μ.SpaceLE (Fintype.card α / 2) (18 * (4 * 10 * 2160000)) ∧
      ∀ b, μ.SpaceLE (Fintype.card α / 2) b → 3 ≤ b := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 17
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have hcard : Fintype.card F = 2 ^ 17 := by
    change Fintype.card (GaloisField 2 17) = 2 ^ 17
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 17 (by decide)]
  let e : F ≃ Fin (2 * 2 ^ 16) := Fintype.equivFinOfCardEq (by simpa using hcard)
  let sgn : F → ℤ := fun y => if (e y).val % 2 = 0 then 1 else -1
  have hsq : ∀ y : F, sgn y ^ 2 = 1 := fun y => by
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hsum : ∑ y : F, sgn y = 0 := sum_paritySign_eq_zero e
  let μ := joinSketchRandom (α := F) (Cslib.Probability.polynomialHash : (Fin 4 → F) → F → F)
    sgn 10 2160000
  have hsol : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        (1 / 600 : ℝ) * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (Fintype.card F) :=
    solves_joinSketchRandom (r := 10) (k := 2160000)
      (Cslib.Probability.isKWiseIndependentHash_polynomialHash 4)
      hsq hsum (η := 1 / 600) (δ := 1 / 3) (by norm_num) (by norm_num) (by norm_num) _
  have hpow : ∀ E : ℕ, (2 * (2 ^ 17 / 2) + 1) ^ E ≤ 2 ^ (18 * E) := fun E =>
    calc (2 * (2 ^ 17 / 2) + 1) ^ E ≤ (2 ^ 18) ^ E := Nat.pow_le_pow_left (by norm_num) E
      _ = 2 ^ (18 * E) := (pow_mul 2 18 E).symm
  have hsp : μ.SpaceLE (Fintype.card F / 2) (18 * (4 * 10 * 2160000)) := by
    refine spaceLE_joinSketchRandom (h := Cslib.Probability.polynomialHash)
      (fun y => by
        change |if (e y).val % 2 = 0 then (1 : ℤ) else -1| ≤ 1
        split_ifs <;> norm_num) ?_
    rw [hcard]
    exact hpow (4 * 10 * 2160000)
  refine ⟨JoinState (Fin 4 → F) 10 2160000, F, inferInstance, inferInstance, μ, ?_, hsol, hsp,
    fun b hb => ?_⟩
  · rw [hcard]
    norm_num
  · have h := joinSize_inv_sq_space_lower_bound (α := F) (ε := 1 / 600) (by norm_num)
      (by
        rw [hcard]
        norm_num) μ hsol hb
    have hgt : (2 : ℝ) < (b : ℝ) := by
      norm_num at h
      linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast hgt)

end CslibFrontierTests.Streaming.JoinSizeLowerBound
