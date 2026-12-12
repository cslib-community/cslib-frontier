/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LeveledCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.MainLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1 and Corollary 2 of Impagliazzo, Paturi and Saks

This module proves Theorem 1 and Corollary 2 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997] for leveled threshold circuits
(`LeveledCircuit`).

* **Theorem 1** (`LeveledCircuit.exists_constOn_output`). A leveled circuit of depth `d` with at
  most `|F| · k` wires relative to the free variables `F` becomes constant on a refinement
  `(ρ', F')` of `(ρ, F)` with `|F| ≤ depthFactor d k · (2 |F'| + 1)`. The proof applies Lemma 3.1
  (`main_lemma_rel`) to the gates of level one, absorbs them (`LeveledCircuit.collapse`) and
  recurses with `k' = (4k² + 2) k`.
* **Corollary 2** (`parity_wire_bound`). If the circuit computes parity, then
  `n² ≤ (6k²)^(3^(d-1) - 1)`, so it needs at least `n · n^(1/(3^(d-1) - 1)) / √6` wires (the
  original states `n^(1 + 1/(3^(d-1) - 1)) / (3√2)`).

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.depthFactor`: the bound of Theorem 1.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.exists_constOn_output`: Theorem 1.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.parity_wire_bound`: Corollary 2.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 4, Theorem 1 and Corollary 2][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
/-! ### Theorem 1 -/

/-- The bound of Theorem 1: `depthFactor 1 k = 1` and
`depthFactor (d + 2) k = (4k² + 2) · depthFactor (d + 1) ((4k² + 2) k)`. -/
def depthFactor : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | d + 2, k => (4 * k * k + 2) * depthFactor (d + 1) ((4 * k * k + 2) * k)

/-- The bound of Theorem 1 is positive. -/
theorem one_le_depthFactor : ∀ d k, 1 ≤ depthFactor d k
  | 0, _ => le_refl _
  | 1, _ => le_refl _
  | d + 2, k => by
    simp only [depthFactor]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
        (Nat.one_le_iff_ne_zero.1 (one_le_depthFactor _ _)))

namespace LeveledCircuit

/-- An output gate of level one: Corollary 1. -/
theorem exists_constOn_of_level_one (C : LeveledCircuit n R) (out : Fin C.N) (ho : C.level out = 1)
    (ρ : BitString n) (F : Finset (Fin n)) :
    ∃ ρ' F', Refines ρ F ρ' F' ∧ F.card ≤ 2 * F'.card + 1 ∧
      ConstOn (fun α => C.eval α out) ρ' F' := by
  have e : ∀ α, C.eval α out = gateValue (C.w out) (C.v out) (C.b out) α (fun _ => false) :=
    fun α => C.eval_of_level_one α ho
  have hf : Monotone fun x => C.eval (x + orientation (C.w out)) out := by
    simp only [e]
    exact monotone_gateValue_add _ _ _ _
  obtain ⟨ρ', F', hv, hc, hk⟩ := exists_refines_constOn (f := fun α => C.eval α out) ρ F hf
  exact ⟨ρ', F', hv, by omega, hk⟩

/-- **Theorem 1** [Impagliazzo, Paturi and Saks, Theorem 1], relative to a subcube: a leveled
circuit of depth `d` with at most `|F| · k` wires becomes constant on a refinement `(ρ', F')` with
`|F| ≤ depthFactor d k · (2 |F'| + 1)`. -/
theorem exists_constOn_output : ∀ d (C : LeveledCircuit n R) (out : Fin C.N), (∀ j, C.level j ≤ d) →
    ∀ (ρ : BitString n) (F : Finset (Fin n)) (k : ℕ), 1 ≤ k → C.wires F ≤ F.card * k →
    ∃ ρ' F', Refines ρ F ρ' F' ∧ F.card ≤ depthFactor d k * (2 * F'.card + 1) ∧
      ConstOn (fun α => C.eval α out) ρ' F' := by
  intro d
  induction d with
  | zero =>
    intro C out hd
    have := C.one_le_level out; have := hd out; omega
  | succ d ih =>
    intro C out hd ρ F k hk hw
    by_cases ho : C.level out = 1
    · obtain ⟨ρ', F', hv, hc, hkk⟩ := exists_constOn_of_level_one C out ho ρ F
      refine ⟨ρ', F', hv, ?_, hkk⟩
      calc F.card ≤ 2 * F'.card + 1 := hc
        _ ≤ depthFactor (d + 1) k * (2 * F'.card + 1) :=
            Nat.le_mul_of_pos_left _ (one_le_depthFactor _ _)
    rcases d with _ | d
    · have := C.one_le_level out; have := hd out; omega
    -- absorb the first level
    classical
    let f : Fin C.N → BitString n → Bool := fun i => if C.level i = 1 then fun α =>
        C.eval α i else fun _ => false
    let S : Fin C.N → Finset (Fin n) := fun i =>
      if C.level i = 1 then univ.filter (fun x => C.w i x ≠ 0) else ∅
    have hf : ∀ i, Monotone fun x => f i (x + orientation (C.w i)) := by
      intro i
      by_cases hi : C.level i = 1
      · have e : ∀ α, C.eval α i = gateValue (C.w i) (C.v i) (C.b i) α (fun _ => false) :=
          fun α => C.eval_of_level_one α hi
        simp only [f, hi, ite_true, e]
        exact monotone_gateValue_add _ _ _ _
      · simp only [f, hi, ite_false]; exact monotone_const
    have hS : ∀ i α α', (∀ x ∈ S i, α x = α' x) → f i α = f i α' := by
      intro i α α' hag
      by_cases hi : C.level i = 1
      · simp only [f, hi, ite_true]
        rw [C.eval_of_level_one α hi, C.eval_of_level_one α' hi]
        apply gateValue_congr_inputs
        intro x hx
        apply hag
        simp [S, hi, hx]
      · simp [f, hi]
    have hsum : ∑ i, (S i ∩ F).card ≤ F.card * k := by
      refine le_trans ?_ hw
      unfold wires
      apply sum_le_sum
      intro i _
      by_cases hi : C.level i = 1
      · simp only [S, hi, ite_true]
        refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
        intro x hx
        simp only [mem_inter, mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hx.2, hx.1⟩
      · simp [S, hi]
    obtain ⟨ρ1, F1, hv1, hc1, hhe⟩ :=
      main_lemma_rel ρ F f (fun i => orientation (C.w i)) hf S hS k hk hsum
    choose T hT using hhe
    have hT' : ∀ i, C.level i = 1 → (T i).card ≤ 1 ∧
        ∀ α α', AgreesOff F1 ρ1 α → AgreesOff F1 ρ1 α' → (∀ x ∈ T i, α x = α' x) →
          C.eval α i = C.eval α' i := by
      intro i hi
      refine ⟨(hT i).1, fun α α' h1 h2 h3 => ?_⟩
      have := (hT i).2 α α' h1 h2 h3
      simpa [f, hi] using this
    let K := collapse C ρ1 T
    have hdK : ∀ j, K.level j ≤ d + 1 := by
      intro j
      have := hd j
      simp only [K]
      split_ifs <;> omega
    set k' := (4 * k * k + 2) * k with hk'
    have hk'1 : 1 ≤ k' := by
      rw [hk']; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hwK : K.wires F1 ≤ F1.card * k' := by
      calc K.wires F1 ≤ C.wires F := wires_collapse hv1.subset
        _ ≤ F.card * k := hw
        _ ≤ ((4 * k * k + 2) * F1.card) * k := Nat.mul_le_mul_right _ hc1
        _ = F1.card * k' := by rw [hk']; ring
    obtain ⟨ρ2, F2, hv2, hc2, hk2⟩ := ih K out hdK ρ1 F1 k' hk'1 hwK
    refine ⟨ρ2, F2, hv1.trans hv2, ?_, ?_⟩
    · calc F.card ≤ (4 * k * k + 2) * F1.card := hc1
        _ ≤ (4 * k * k + 2) * (depthFactor (d + 1) k' * (2 * F2.card + 1)) :=
            Nat.mul_le_mul_left _ hc2
        _ = depthFactor (d + 1 + 1) k * (2 * F2.card + 1) := by simp only [depthFactor, hk']; ring
    · intro α α' h1 h2
      have e1 := eval_collapse hT' (hv2.agreesOff h1) (C.level out) out rfl
      have e2 := eval_collapse hT' (hv2.agreesOff h2) (C.level out) out rfl
      change C.eval α out = C.eval α' out
      rw [← e1, ← e2]
      exact hk2 α α' h1 h2

/-- **Corollary 2**, counting form: a leveled circuit of depth `d` with at most `n · k` wires that
computes parity has `n ≤ depthFactor d k`. -/
theorem le_depthFactor_of_parity (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ)
    (hd : ∀ j, C.level j ≤ d)
    (k : ℕ) (hk : 1 ≤ k) (hw : C.wires univ ≤ n * k) (hpar : ∀ α, C.eval α out = parity n α) :
    n ≤ depthFactor d k := by
  obtain ⟨ρ', F', -, hc, hkk⟩ := exists_constOn_output d C out hd (fun _ => false) univ k hk
    (by rw [card_univ, Fintype.card_fin]; exact hw)
  rw [card_univ, Fintype.card_fin] at hc
  rcases F'.eq_empty_or_nonempty with he | hne
  · rw [he] at hc; simpa using hc
  · exfalso
    apply not_constOn_parity ρ' hne
    intro α α' h1 h2
    rw [← hpar, ← hpar]; exact hkk α α' h1 h2

end LeveledCircuit

/-! ### Estimating `depthFactor` -/

/-- The square of the bound of Theorem 1 is at most `(6k²)^(3^d - 1)`. -/
theorem depthFactor_sq_le : ∀ d k, 1 ≤ k → depthFactor (d + 1) k ^ 2 ≤ (6 * k * k) ^ (3 ^ d - 1)
  | 0, k, _ => by simp [depthFactor]
  | d + 1, k, hk => by
    have ih := depthFactor_sq_le d ((4 * k * k + 2) * k) (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (by omega)))
    simp only [depthFactor]
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have he : 3 ^ (d + 1) - 1 = 2 + 3 * (3 ^ d - 1) := by rw [pow_succ]; omega
    have hb1 : (4 * k * k + 2) ^ 2 ≤ (6 * k * k) ^ 2 := by
      apply Nat.pow_le_pow_left; nlinarith
    have hb2 : 6 * ((4 * k * k + 2) * k) * ((4 * k * k + 2) * k) ≤ (6 * k * k) ^ 3 := by
      have : 4 * k * k + 2 ≤ 6 * k * k := by nlinarith
      have h6 : (4 * k * k + 2) * k ≤ 6 * k * k * k := Nat.mul_le_mul_right _ this
      calc 6 * ((4 * k * k + 2) * k) * ((4 * k * k + 2) * k)
          ≤ 6 * (6 * k * k * k) * (6 * k * k * k) := by
            apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h6
        _ = (6 * k * k) ^ 3 := by ring
    rw [mul_pow, he, pow_add, pow_mul]
    apply Nat.mul_le_mul hb1
    exact ih.trans (Nat.pow_le_pow_left hb2 _)

/-- **Corollary 2** [Impagliazzo, Paturi and Saks, Corollary 2]: a leveled circuit of depth `d ≥ 1`
with at most `n · k` wires (`k ≥ 1`) computing parity has `n² ≤ (6k²)^(3^(d-1) - 1)`. -/
theorem parity_wire_bound (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : ∀ j, C.level j ≤ d)
    (k : ℕ) (hk : 1 ≤ k) (hw : C.wires univ ≤ n * k) (hpar : ∀ α, C.eval α out = parity n α) :
    n ^ 2 ≤ (6 * k * k) ^ (3 ^ (d - 1) - 1) := by
  have h1 := LeveledCircuit.le_depthFactor_of_parity C out d hd k hk hw hpar
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  calc n ^ 2 ≤ depthFactor (d' + 1) k ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ _ := by simpa using depthFactor_sq_le d' k hk


end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
