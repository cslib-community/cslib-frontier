/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.Waring.ApolarityAndBorder
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Client tests for `Waring.ApolarityAndBorder`

Strict-`module` client checks (ordinary `import`, zero `import all`) over `ℚ` and `ℚ⸨X⸩` covering:
* differential apolar power rule `mixedOp_linearCombination_pow` (both `k ≤ d` and `k > d`
  vanishing) and monomial contraction `mixedOp_monomial_monomial` on explicit polynomials;
* exact monomial Waring rank: matching `2 ^ 2 = 4` bounds for `X 0 * X 1 * X 2` over `ℚ` (both
  finite sum and explicit 4-term `SumOfTerms` circuit), CCG monomial lower bound `≥ 4` for
  `X 0 ^ 3 * X 1 ^ 2` (plus the `a 0 = 0` counterexample showing why `1 ≤ a i₀` is necessary),
  primitive root upper bound for `X 0 * X 1` over `ℚ`, and matching `IsAlgClosed` upper/lower
  bounds for `X 0 ^ 2 * X 1 ^ 3`;
* unrestricted-pole `ℚ⸨X⸩` border Waring bounds: exact border rank `4` for the dominated monomial
  `X 0 ^ 3 * X 1 * X 2`, squarefree border bounds at `d = 8` (`n = 4`), and diagonal `k`-matching
  bounds for `(genericMatrix ℚ 2).det` / `.permanent` (with a concrete 4-term witness for `det_2`,
  plus exact & border bounds for both) and `det_8` / `perm_8`;
* exact-vs-border Waring separations over `ℚ` (`binary_monomial_waring_border_separation` at
  `a = 1, b = 4`, and `dominated_tail_waring_border_separation` at `n = 3, a₀ = 9` and `a₀ = 8`).
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Waring.ApolarityAndBorder

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Circuits.Waring
open scoped BigOperators LaurentSeries

/-- Concrete differential apolar power rule over `ℚ` (both `k ≤ d` and `k > d` vanishing):
`∂_{X 0} ((X 0 + 2 X 1) ^ 2) = 2 (X 0 + 2 X 1)` and
`(X 0 ^ 2)(∂) ((X 0 + 2 X 1) ^ 1) = 0`. -/
theorem witness_mixedOp_power_rule :
    mixedOp (fun _ : Fin 2 => True) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
        ((∑ j : Fin 2, C (![(1 : ℚ), 2] j) * X j) ^ 2) =
      C 2 * (∑ j : Fin 2, C (![(1 : ℚ), 2] j) * X j) ∧
    mixedOp (fun _ : Fin 2 => True) ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2)
        ((∑ j : Fin 2, C (![(1 : ℚ), 2] j) * X j) ^ 1) = 0 := by
  constructor
  · have h := mixedOp_linearCombination_pow (K := ℚ) (σ := Fin 2)
      (D := X 0) (k := 1) (d := 2) (isHomogeneous_X ℚ 0) ![1, 2]
    simpa only [eval_X, Matrix.cons_val_zero, mul_one, Nat.reduceSub, pow_one,
      Nat.descFactorial_one, Nat.cast_ofNat] using h
  · have hhom : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2).IsHomogeneous 2 := by
      simpa only [one_mul] using (isHomogeneous_X ℚ (0 : Fin 2)).pow 2
    have h := mixedOp_linearCombination_pow (K := ℚ) (σ := Fin 2) (d := 1) hhom ![1, 2]
    have hdf : (1 : ℕ).descFactorial 2 = 0 := by decide
    simpa only [hdf, Nat.cast_zero, zero_mul, map_zero] using h

/-- Concrete second-order monomial apolar contractions over `ℚ`:
`(X 0 * X 1)(∂) (X 0 ^ 2 * X 1) = 2 * X 0`, and `mixedOp_monomial_monomial` on `β = (2, 0)`
acting on `α = (3, 1)` gives `6 * X 0 * X 1`. -/
theorem witness_mixedOp_monomial_contraction :
    mixedOp (fun _ : Fin 2 => True) ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1) (X 0 ^ 2 * X 1) =
      C 2 * X 0 ∧
    mixedOp (fun _ : Fin 2 => True)
        (monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℚ))
        (monomial (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1) (1 : ℚ)) =
      monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (6 : ℚ) := by
  constructor
  · rw [map_mul (mixedOp (fun _ : Fin 2 => True)), mul_apply_eq_comp, mixedOp_X_of_pos trivial,
      mixedOp_X_of_pos trivial]
    simp only [pderiv_mul, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_one, mul_zero, zero_mul, zero_add, Nat.cast_ofNat, map_ofNat]
    ring
  · rw [mixedOp_monomial_monomial]
    have hle : Finsupp.single (0 : Fin 2) 2 ≤
        Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1 := by
      intro i
      fin_cases i <;> simp
    have hsub : Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 1 -
        Finsupp.single 0 2 = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      ext i
      fin_cases i <;> simp
    have hprod : ((Finsupp.single (0 : Fin 2) 2).prod fun v e =>
        (((Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) v).descFactorial e)) =
        6 := by
      rw [Finsupp.prod_single_index (by simp only [Nat.descFactorial_zero])]
      simp
    rw [ite_eq_left hle, hsub, hprod, one_mul, one_mul]
    norm_num

/-- **Squarefree monomial `n = 2`, exact Waring rank `4` over `ℚ`**: `X 0 * X 1 * X 2` has a 4-term
Waring representation over `ℚ` and every Waring representation uses at least 4 terms. -/
theorem witness_squarefree_waring_rank_4 :
    (∃ (s : (Fin 2 → Bool) → ℚ) (c : (Fin 2 → Bool) → Fin 3 → ℚ),
      ∑ σ : Fin 2 → Bool, C (s σ) * (∑ j : Fin 3, C (c σ j) * X j) ^ 3 =
        ∏ j : Fin 3, X j) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ) (c : ι → Fin 3 → ℚ),
      ∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin 3, C (c ℓ j) * X j) ^ 3 = ∏ j : Fin 3, X j →
      4 ≤ I.card) := by
  refine ⟨exists_waring_prod_X_two_pow ℚ 2, fun I s c h => ?_⟩
  simpa only [Nat.reducePow] using two_pow_le_card_prod_X I s c h

/-- **Concrete `SumOfTerms` circuit endpoint**: every zero-input `SumOfTerms` circuit computing
`∏ j : Fin 3, X j` over `ℚ` has `termCost ≥ 4`, and the 4-term Fischer sum constructs a circuit
achieving `termCost = 4`. -/
theorem witness_sumOfTerms_circuit_rank_4 :
    (∃ c : Circuit (SumOfTerms.signature (Term ℚ 3)) 0 1,
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 = ∏ j : Fin 3, X j ∧
      c.program.cost SumOfTerms.termCost = 4) ∧
    (∀ (m : ℕ) (c : Circuit (SumOfTerms.signature (Term ℚ 3)) 0 m) (j : Fin m),
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j = ∏ i : Fin 3, X i →
      4 ≤ c.program.cost SumOfTerms.termCost) := by
  have hall : ∀ (m : ℕ) (c : Circuit (SumOfTerms.signature (Term ℚ 3)) 0 m) (j : Fin m),
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j = ∏ i : Fin 3, X i →
      4 ≤ c.program.cost SumOfTerms.termCost := fun _ c j h =>
    two_pow_le_cost_prod_X c j h
  refine ⟨?_, hall⟩
  obtain ⟨s, coeff, hsum⟩ := exists_waring_prod_X_two_pow ℚ 2
  let t0 : Term ℚ 3 := ⟨s ![false, false], coeff ![false, false]⟩
  let t1 : Term ℚ 3 := ⟨s ![false, true], coeff ![false, true]⟩
  let t2 : Term ℚ 3 := ⟨s ![true, false], coeff ![true, false]⟩
  let t3 : Term ℚ 3 := ⟨s ![true, true], coeff ![true, true]⟩
  let p0 : Program (SumOfTerms.signature (Term ℚ 3)) 0 1 :=
    .gate .empty ⟨SumOfTerms.Op.term t0, Fin.elim0⟩
  let p1 : Program (SumOfTerms.signature (Term ℚ 3)) 0 2 :=
    .gate p0 ⟨SumOfTerms.Op.term t1, Fin.elim0⟩
  let p2 : Program (SumOfTerms.signature (Term ℚ 3)) 0 3 :=
    .gate p1 ⟨SumOfTerms.Op.term t2, Fin.elim0⟩
  let p3 : Program (SumOfTerms.signature (Term ℚ 3)) 0 4 :=
    .gate p2 ⟨SumOfTerms.Op.term t3, Fin.elim0⟩
  let p4 : Program (SumOfTerms.signature (Term ℚ 3)) 0 5 :=
    .gate p3 ⟨SumOfTerms.Op.add, ![.gate ⟨0, by omega⟩, .gate ⟨1, by omega⟩]⟩
  let p5 : Program (SumOfTerms.signature (Term ℚ 3)) 0 6 :=
    .gate p4 ⟨SumOfTerms.Op.add, ![.gate ⟨2, by omega⟩, .gate ⟨3, by omega⟩]⟩
  let p6 : Program (SumOfTerms.signature (Term ℚ 3)) 0 7 :=
    .gate p5 ⟨SumOfTerms.Op.add, ![.gate ⟨4, by omega⟩, .gate ⟨5, by omega⟩]⟩
  let circ : Circuit (SumOfTerms.signature (Term ℚ 3)) 0 1 :=
    { size := 7, program := p6, outputs := ![.gate ⟨6, by omega⟩] }
  have heval : circ.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 =
      ∏ j : Fin 3, X j := by
    rw [← hsum]
    have h4 : ∑ σ : Fin 2 → Bool, C (s σ) * (∑ j : Fin 3, C (coeff σ j) * X j) ^ 3 =
        (t0.polynomial + t1.polynomial) + (t2.polynomial + t3.polynomial) := by
      have hcard : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![false, false], ![false, true], ![true, false], ![true, true]} := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases h0 : σ 0 <;> cases h1 : σ 1
        · left
          funext i
          fin_cases i <;> assumption
        · right
          left
          funext i
          fin_cases i <;> assumption
        · right
          right
          left
          funext i
          fin_cases i <;> assumption
        · right
          right
          right
          funext i
          fin_cases i <;> assumption
      rw [hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [t0, t1, t2, t3, Term.polynomial, smul_eq_C_mul]
      ring
    rw [h4]
    rfl
  exact ⟨circ, heval, rfl⟩

/-- **CCG monomial lower bound over `ℚ` & necessity of `1 ≤ a i₀`**:
`X 0 ^ 3 * X 1 ^ 2` needs at least 4 terms over `ℚ`, whereas `X 0 ^ 0 * X 1 ^ 2 = X 1 ^ 2`
(`a 0 = 0`) has a 1-term Waring representation while `a 1 + 1 = 3`. -/
theorem witness_ccg_monomial_bound_and_zero_exp_boundary :
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ) (c : ι → Fin 2 → ℚ),
      ∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin 2, C (c ℓ j) * X j) ^ 5 = X 0 ^ 3 * X 1 ^ 2 →
      4 ≤ I.card) ∧
    (∃ (s : Fin 1 → ℚ) (c : Fin 1 → Fin 2 → ℚ),
      ∑ ℓ : Fin 1, C (s ℓ) * (∑ j : Fin 2, C (c ℓ j) * X j) ^ 2 =
        ∏ j : Fin 2, X j ^ (![0, 2] : Fin 2 → ℕ) j) := by
  constructor
  · intro ι I s c h
    have hsum : ∑ j : Fin 2, (![3, 2] : Fin 2 → ℕ) j = 5 := by decide
    have hprod : (∏ j : Fin 2, (X j : MvPolynomial (Fin 2) ℚ) ^ (![3, 2] : Fin 2 → ℕ) j) =
        X 0 ^ 3 * X 1 ^ 2 := by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    have h1 := prod_succ_le_card_of_waring_monomial (K := ℚ) ![3, 2] (i₀ := 1) (by decide)
      I s c (by
        rw [hsum, hprod]
        exact h)
    have h4 : ∏ i ∈ Finset.univ.erase (1 : Fin 2), ((![3, 2] : Fin 2 → ℕ) i + 1) = 4 := by decide
    rwa [h4] at h1
  · refine ⟨fun _ => 1, fun _ => ![0, 1], ?_⟩
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero, zero_mul, zero_add,
      one_mul, pow_zero]

/-- **Primitive-root upper bound over `ℚ`**: `X 0 * X 1` has a 2-term representation via `-1`. -/
theorem witness_primitiveRoots_prod_two :
    ∃ (s : (∀ i : Fin 1, Fin ((![1, 1] : Fin 2 → ℕ) i.succ + 1)) → ℚ)
      (c : (∀ i : Fin 1, Fin ((![1, 1] : Fin 2 → ℕ) i.succ + 1)) → Fin 2 → ℚ),
      ∑ ℓ, C (s ℓ) * (∑ j : Fin 2, C (c ℓ j) * X j) ^ 2 = X 0 * X 1 := by
  have hζ : ∀ i : Fin 1, IsPrimitiveRoot ((-1 : ℚ)) ((![1, 1] : Fin 2 → ℕ) i.succ + 1) := by
    intro i
    fin_cases i
    change IsPrimitiveRoot (-1 : ℚ) 2
    exact IsPrimitiveRoot.neg_one (R := ℚ) 0 (by norm_num)
  obtain ⟨s, c, h⟩ := exists_waring_monomial_of_primitiveRoots (K := ℚ) ![1, 1]
    (fun i => by
      fin_cases i
      decide) (fun _ => -1) hζ
  have hsum : ∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j = 2 := by decide
  have hprod : (∏ j : Fin 2, (X j : MvPolynomial (Fin 2) ℚ) ^ (![1, 1] : Fin 2 → ℕ) j) =
      X 0 * X 1 := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_one]
  exact ⟨s, c, by rwa [hsum, hprod] at h⟩

/-- **Exact Waring rank `4` for `X 0 ^ 2 * X 1 ^ 3` over `[IsAlgClosed K] [CharZero K]`**. -/
theorem witness_isAlgClosed_monomial_rank_4 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (∃ (s : (∀ i : Fin 1, Fin ((![2, 3] : Fin 2 → ℕ) i.succ + 1)) → K)
      (c : (∀ i : Fin 1, Fin ((![2, 3] : Fin 2 → ℕ) i.succ + 1)) → Fin 2 → K),
      ∑ ℓ, C (s ℓ) * (∑ j : Fin 2, C (c ℓ j) * X j) ^ 5 = X 0 ^ 2 * X 1 ^ 3) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → K) (c : ι → Fin 2 → K),
      ∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin 2, C (c ℓ j) * X j) ^ 5 = X 0 ^ 2 * X 1 ^ 3 →
      4 ≤ I.card) := by
  have hsum : ∑ j : Fin 2, (![2, 3] : Fin 2 → ℕ) j = 5 := by decide
  have hprod : (∏ j : Fin 2, (X j : MvPolynomial (Fin 2) K) ^ (![2, 3] : Fin 2 → ℕ) j) =
      X 0 ^ 2 * X 1 ^ 3 := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  refine ⟨?_, fun I s c h => ?_⟩
  · obtain ⟨s, c, h⟩ := exists_waring_monomial_isAlgClosed (K := K) ![2, 3]
      (fun i => by
        fin_cases i
        decide)
    exact ⟨s, c, by rwa [hsum, hprod] at h⟩
  · have h1 := prod_succ_le_card_of_waring_monomial (K := K) ![2, 3] (i₀ := 0) (by decide)
      I s c (by
        rw [hsum, hprod]
        exact h)
    have h4 : ∏ i ∈ Finset.univ.erase (0 : Fin 2), ((![2, 3] : Fin 2 → ℕ) i + 1) = 4 := by decide
    rwa [h4] at h1

/-- **Exact `ℚ⸨X⸩` border Waring rank `4` for dominated monomial `X 0 ^ 3 * X 1 * X 2`**: achieved
by a 4-term finite-difference family over `ℚ⸨X⸩` and matched by the `(2, 3)`-catalecticant lower
bound. -/
theorem witness_dominated_monomial_border_rank_4 :
    (∃ (s : (∀ i : Fin 2, Fin ((![3, 1, 1] : Fin 3 → ℕ) i.succ + 1)) → ℚ⸨X⸩)
      (c : (∀ i : Fin 2, Fin ((![3, 1, 1] : Fin 3 → ℕ) i.succ + 1)) → Fin 3 → ℚ⸨X⸩),
      Approximates (∑ ℓ, C (s ℓ) * (∑ j : Fin 3, C (c ℓ j) * X j) ^ 5)
        (∏ j : Fin 3, X j ^ (![3, 1, 1] : Fin 3 → ℕ) j)) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin 3 → ℚ⸨X⸩),
      Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin 3, C (c ℓ j) * X j) ^ 5)
        (∏ j : Fin 3, X j ^ (![3, 1, 1] : Fin 3 → ℕ) j) →
      4 ≤ I.card) := by
  have hsum : ∑ j : Fin 3, (![3, 1, 1] : Fin 3 → ℕ) j = 5 := by decide
  have hdom : ∑ i : Fin 2, (![3, 1, 1] : Fin 3 → ℕ) i.succ ≤ (![3, 1, 1] : Fin 3 → ℕ) 0 := by decide
  have hprod4 : ∏ i : Fin 2, ((![3, 1, 1] : Fin 3 → ℕ) i.succ + 1) = 4 := by decide
  refine ⟨?_, fun I s c h => ?_⟩
  · simpa only [hsum] using exists_border_waring_monomial ℚ (![3, 1, 1] : Fin 3 → ℕ)
  · have hb := prod_succ_le_card_of_border_waring_monomial (![3, 1, 1] : Fin 3 → ℕ) hdom I s c
      (by rwa [hsum])
    rwa [hprod4] at hb

/-- **Squarefree border Waring bound at `n = 4`, `d = 8`**: every `ℚ⸨X⸩` border Waring
approximation of `∏ j : Fin 8, X j` uses at least `70` terms (`4 ^ 4 < 4 * I.card`), inhabited by
the lifted exact `2 ^ 7`-term Fischer representation. -/
theorem witness_squarefree_border_bound_d8 :
    (∃ (s : (Fin 7 → Bool) → ℚ⸨X⸩) (c : (Fin 7 → Bool) → Fin 8 → ℚ⸨X⸩),
      Approximates (∑ ℓ, C (s ℓ) * (∑ j : Fin 8, C (c ℓ j) * X j) ^ 8)
        (∏ j : Fin 8, X j)) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin 8 → ℚ⸨X⸩),
      Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin 8, C (c ℓ j) * X j) ^ 8)
        (∏ j : Fin 8, X j) →
      70 ≤ I.card ∧ 4 ^ 4 < 4 * I.card) := by
  refine ⟨?_, fun I s c h => ⟨?_, ?_⟩⟩
  · obtain ⟨s, c, hsum⟩ := exists_waring_prod_X_two_pow ℚ 7
    refine ⟨fun ℓ => HahnSeries.C (s ℓ), fun ℓ j => HahnSeries.C (c ℓ j), ?_⟩
    have hmap : map (HahnSeries.C : ℚ →+* ℚ⸨X⸩) (∏ j : Fin 8, X j) =
        ∑ ℓ : Fin 7 → Bool, C (HahnSeries.C (s ℓ)) *
          (∑ j : Fin 8, C (HahnSeries.C (c ℓ j)) * X j) ^ 8 := by
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_mul, map_C, map_pow, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_C, map_X]
    rw [← hmap]
    exact approximates_map_C _
  · exact choose_le_card_of_border_waring_prod_X (d := 8) 4 I s c h
  · exact four_pow_lt_mul_card_of_border_waring_prod_X (n := 4) le_rfl I s c h

/-- **Diagonal `k`-matching catalecticant bounds for `det_2` and `perm_2` over `ℚ`**:
`det_2` has a concrete 4-term exact Waring decomposition over `ℚ`, and every exact or `ℚ⸨X⸩`
border Waring approximation of `det_2` or `perm_2` uses at least `4` terms. -/
theorem witness_det_perm_2x2_bounds :
    (∃ (s : Fin 4 → ℚ) (c : Fin 4 → Fin (2 * 2) → ℚ),
      ∑ ℓ : Fin 4, C (s ℓ) * (∑ j : Fin (2 * 2), C (c ℓ j) * X j) ^ 2 =
        (genericMatrix ℚ 2).det) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ) (c : ι → Fin (2 * 2) → ℚ),
      ∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin (2 * 2), C (c ℓ j) * X j) ^ 2 = (genericMatrix ℚ 2).det →
      4 ≤ I.card) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ) (c : ι → Fin (2 * 2) → ℚ),
      ∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin (2 * 2), C (c ℓ j) * X j) ^ 2 =
        (genericMatrix ℚ 2).permanent →
      4 ≤ I.card) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin (2 * 2) → ℚ⸨X⸩),
      Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin (2 * 2), C (c ℓ j) * X j) ^ 2)
        ((genericMatrix ℚ 2).det) →
      4 ≤ I.card) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin (2 * 2) → ℚ⸨X⸩),
      Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j : Fin (2 * 2), C (c ℓ j) * X j) ^ 2)
        ((genericMatrix ℚ 2).permanent) →
      4 ≤ I.card) := by
  refine ⟨?_, fun I s c h => ?_, fun I s c h => ?_, fun I s c h => ?_, fun I s c h => ?_⟩
  · refine ⟨![1 / 4, -(1 / 4), -(1 / 4), 1 / 4],
      ![![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, 1, 0], ![0, 1, -1, 0]], ?_⟩
    have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := by decide
    have h01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := by decide
    have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := by decide
    have h11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := by decide
    rw [Matrix.det_fin_two]
    change ∑ ℓ : Fin 4, C ((![(1 / 4 : ℚ), -(1 / 4), -(1 / 4), 1 / 4] : Fin 4 → ℚ) ℓ) *
        (∑ j : Fin 4, C ((![![(1 : ℚ), 0, 0, 1], ![1, 0, 0, -1], ![0, 1, 1, 0],
          ![0, 1, -1, 0]] : Fin 4 → Fin 4 → ℚ) ℓ j) * X j) ^ 2 =
      genericMatrix ℚ 2 0 0 * genericMatrix ℚ 2 1 1 -
        genericMatrix ℚ 2 0 1 * genericMatrix ℚ 2 1 0
    simp only [genericMatrix, Matrix.of_apply, h00, h01, h10, h11, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, map_neg, one_mul, zero_mul,
      add_zero, zero_add]
    have hq : (C (1 / 4 : ℚ) : MvPolynomial (Fin (2 * 2)) ℚ) * 4 = 1 := by
      rw [← map_ofNat C 4, ← map_mul]
      norm_num
    calc _ = (C (1 / 4 : ℚ) : MvPolynomial (Fin (2 * 2)) ℚ) * 4 * (X 0 * X 3 - X 1 * X 2) := by
            ring
      _ = _ := by rw [hq, one_mul]
  · exact choose_sq_le_card_of_waring_det 1 I s c h
  · exact choose_sq_le_card_of_waring_permanent 1 I s c h
  · exact choose_sq_le_card_of_border_waring_det 1 I s c h
  · exact choose_sq_le_card_of_border_waring_permanent 1 I s c h

/-- Exponential border Waring lower bounds `16 ^ 4 < 4 ^ 2 * I.card` for `det_8` and `perm_8`. -/
theorem witness_det_perm_8x8_exp_bounds :
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin ((2 * 4) * (2 * 4)) → ℚ⸨X⸩),
      Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (2 * 4))
        ((genericMatrix ℚ (2 * 4)).det) →
      16 ^ 4 < 4 ^ 2 * I.card) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin ((2 * 4) * (2 * 4)) → ℚ⸨X⸩),
      Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (2 * 4))
        ((genericMatrix ℚ (2 * 4)).permanent) →
      16 ^ 4 < 4 ^ 2 * I.card) :=
  ⟨fun I s c hd => sixteen_pow_lt_mul_card_of_border_waring_det le_rfl I s c hd,
   fun I s c hp => sixteen_pow_lt_mul_card_of_border_waring_permanent le_rfl I s c hp⟩

/-- **Exact-vs-border Waring separations over `ℚ`**:
* `X 0 ^ 4 * X 1` has exact border rank `2` vs. exact Waring rank `≥ 5`;
* `X 0 ^ 9 * X 1 * X 2 * X 3` (`n = 3, a₀ = 3 ^ 2`) has exact border rank `8` vs. exact rank `≥ 40`;
* `X 0 ^ 8 * X 1 * X 2 * X 3` (`n = 3, a₀ = 2 ^ 3`) has exact border rank `8` vs. exact rank `≥ 36`.
-/
theorem witness_exact_vs_border_separations :
    ((∃ (s : Fin 2 → ℚ⸨X⸩) (c : Fin 2 → Fin 2 → ℚ⸨X⸩),
        Approximates (∑ ℓ, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 5) (X 0 ^ 4 * X 1)) ∧
      (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin 2 → ℚ⸨X⸩),
        Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 5) (X 0 ^ 4 * X 1) →
        2 ≤ I.card) ∧
      (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ) (c : ι → Fin 2 → ℚ),
        ∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 5 = X 0 ^ 4 * X 1 → 5 ≤ I.card)) ∧
    ((∃ (s : (Fin 3 → Bool) → ℚ⸨X⸩) (c : (Fin 3 → Bool) → Fin 4 → ℚ⸨X⸩),
        Approximates (∑ ℓ, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 12)
          (X 0 ^ 9 * ∏ i : Fin 3, X i.succ)) ∧
      (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin 4 → ℚ⸨X⸩),
        Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 12)
          (X 0 ^ 9 * ∏ i : Fin 3, X i.succ) → 8 ≤ I.card) ∧
      (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ) (c : ι → Fin 4 → ℚ),
        ∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 12 = X 0 ^ 9 * ∏ i : Fin 3, X i.succ →
        40 ≤ I.card)) ∧
    ((∃ (s : (Fin 3 → Bool) → ℚ⸨X⸩) (c : (Fin 3 → Bool) → Fin 4 → ℚ⸨X⸩),
        Approximates (∑ ℓ, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 11)
          (X 0 ^ 8 * ∏ i : Fin 3, X i.succ)) ∧
      (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ⸨X⸩) (c : ι → Fin 4 → ℚ⸨X⸩),
        Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 11)
          (X 0 ^ 8 * ∏ i : Fin 3, X i.succ) → 8 ≤ I.card) ∧
      (∀ {ι : Type*} (I : Finset ι) (s : ι → ℚ) (c : ι → Fin 4 → ℚ),
        ∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ 11 = X 0 ^ 8 * ∏ i : Fin 3, X i.succ →
        36 ≤ I.card)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_one] using
      binary_monomial_waring_border_separation ℚ (a := 1) (b := 4) le_rfl (by decide)
  · simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using
      dominated_tail_waring_border_separation ℚ (n := 3) (a₀ := 9) (by decide) (by decide)
  · simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using
      dominated_tail_waring_border_separation ℚ (n := 3) (a₀ := 8) (by decide) (by decide)

end CslibFrontierTests.Computability.Circuit.Arithmetic.Waring.ApolarityAndBorder
