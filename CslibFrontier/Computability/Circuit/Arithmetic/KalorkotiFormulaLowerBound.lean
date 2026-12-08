/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Kalorkoti's `Ω(n³)` arithmetic formula lower bound for determinant and permanent

This module proves Kalorkoti's unconditional `Ω(n³)` variable-leaf lower bound for division-free
arithmetic formulas computing the `n × n` determinant `(genericMatrix K n).det` or permanent
`(genericMatrix K n).permanent` over **every field `K`** (of arbitrary characteristic, including
characteristic `2`) [Kalorkoti][Kalorkoti1985]:

* `Cslib.Circuits.Arithmetic.kalorkoti_det_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for every arithmetic formula `F` computing `det_n`.
* `Cslib.Circuits.Arithmetic.kalorkoti_perm_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for every arithmetic formula `F` computing `perm_n`.

## Proof

1. **Formula-contraction generator bound (`kalorkoti_exists_generators`):** Given any variable
   subset `V : Finset (Fin m)` and any `K`-algebra evaluation of the remaining variables into a
   field `E`, structural induction on an arithmetic formula `F` with `k = F.leafSizeIn V ≥ 1`
   produces `a, b ∈ E`, a finite set `S ⊆ E` of size at most `2 * k - 2`, and a polynomial `P` in
   the `V`-variables with all coefficients in `IntermediateField.adjoin K S` such that the
   partially evaluated formula equals `C a * P + C b`. Thus every coefficient of the formula in
   the `V`-variables lies in a subfield of `E` generated over `K` by at most `2 * k` elements.
2. **All-characteristic quadratic algebraicity on the main diagonal:** Specializing the `n - 1`
   first-row off-diagonal variables `X_{0, j} ↦ 1` (`j ≠ 0`) works inside
   `E = FractionRing (MvPolynomial Y K)` over the `(n - 1)²` remaining off-diagonal indeterminates
   `Y = {(i, j) | i ≠ j ∧ i ≠ 0}` (with no denominator-vanishing issues). The `2`-cycle minors give
   `± X_{j, 0}` and `± X_{i, j} X_{j, i}`, and the `3`-cycle minors (which are even permutations in
   both `det` and `perm`) give `X_{i, j} X_{j, 0} + X_{j, i} X_{i, 0}`. Hence
   `u = X_{i, j} X_{j, 0}` and `v = X_{j, i} X_{i, 0}` satisfy the monic degree-`2` equation
   `T² - q_{i, j} T + p_{i, j} p_{0, i} p_{0, j} = 0` over the coefficient subfield in **every
   characteristic** (zero Jacobian criterion needed). Thus `E` is algebraic over the
   `≤ 2 * F.leafSizeIn V₀`-generated subfield, yielding `(n - 1)² ≤ 2 * F.leafSizeIn V₀`.
3. **Cyclic diagonal partition:** Renaming columns by `j ↦ j + c` transfers the main-diagonal
   lower bound to all `n` pairwise disjoint cyclic diagonals `V_c = {(r, r + c)}`, and
   `Formula.sum_leafSizeIn_le_leafSize` yields `n * (n - 1)² ≤ 2 * F.leafSize`.

## Scope

This module proves Kalorkoti's `Ω(n³)` lower bound for division-free arithmetic formulas over
`Cslib.Circuits.arithSignature K` (binary `+`, `*`, and field constants in `K`) measured by
`Cslib.Circuits.Formula.leafSize` over every field `K`. Rational formulas with division gates (the
full model of [Kalorkoti][Kalorkoti1985], which incurs a constant factor `3` per edge instead of
`2`) are outside `arithSignature K` and left to future work.

## Main results

* `Cslib.Circuits.Arithmetic.kalorkoti_exists_generators`: formula-contraction subfield generator
  bound (`≤ 2 * F.leafSizeIn V` generators for all coefficients in a variable block `V`).
* `Cslib.Circuits.Arithmetic.kalorkoti_weightedMatrixPoly_leafSize_ge`: unified `Ω(n³)` lower bound
  for any multiplicative character-weighted matrix polynomial `∑ σ, χ(σ) ∏ r, X_{r, σ r}`.
* `Cslib.Circuits.Arithmetic.kalorkoti_det_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for `(genericMatrix K n).det` over every field `K`.
* `Cslib.Circuits.Arithmetic.kalorkoti_perm_leafSize_ge`:
  `n * (n - 1) ^ 2 ≤ 2 * F.leafSize` for `(genericMatrix K n).permanent` over every field `K`.

## References

* [K. A. Kalorkoti, *A Lower Bound for the Formula Size of Rational Functions*][Kalorkoti1985]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset

universe u

section FormulaContraction

variable {K : Type u} [Field K] {E : Type*} [Field E] [Algebra K E] {m : ℕ}

/-- Partially evaluate a variable into `MvPolynomial {i : Fin m // i ∈ V} E`: variables in `V`
stay formal indeterminates, while variables outside `V` are evaluated by `env : Fin m → E`. -/
private noncomputable def splitAssign (V : Finset (Fin m)) (env : Fin m → E) (i : Fin m) :
    MvPolynomial {j : Fin m // j ∈ V} E :=
  if hi : i ∈ V then X ⟨i, hi⟩ else C (env i)

/-- A polynomial in `MvPolynomial σ E` has all its coefficients in a subfield `L₀` of `E`. -/
private def CoeffsIn {σ : Type*} (L₀ : IntermediateField K E) (P : MvPolynomial σ E) : Prop :=
  ∀ d : σ →₀ ℕ, P.coeff d ∈ L₀

private theorem coeffsIn_mono {σ : Type*} {L₁ L₂ : IntermediateField K E} (h : L₁ ≤ L₂)
    {P : MvPolynomial σ E} (hP : CoeffsIn L₁ P) : CoeffsIn L₂ P :=
  fun d => h (hP d)

private theorem coeffsIn_X {σ : Type*} (L₀ : IntermediateField K E) (v : σ) :
    CoeffsIn L₀ (X v : MvPolynomial σ E) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact one_mem L₀
  · exact zero_mem L₀

private theorem coeffsIn_C {σ : Type*} {L₀ : IntermediateField K E} {c : E} (hc : c ∈ L₀) :
    CoeffsIn L₀ (C c : MvPolynomial σ E) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem L₀

private theorem coeffsIn_add {σ : Type*} {L₀ : IntermediateField K E} {P Q : MvPolynomial σ E}
    (hP : CoeffsIn L₀ P) (hQ : CoeffsIn L₀ Q) : CoeffsIn L₀ (P + Q) := by
  intro d
  change P.coeff d + Q.coeff d ∈ L₀
  exact add_mem (hP d) (hQ d)

private theorem coeffsIn_mul {σ : Type*} {L₀ : IntermediateField K E} {P Q : MvPolynomial σ E}
    (hP : CoeffsIn L₀ P) (hQ : CoeffsIn L₀ Q) : CoeffsIn L₀ (P * Q) := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem fun p _ => mul_mem (hP p.1) (hQ p.2)

/-- Applying a `K`-algebra homomorphism `φ` commutes with evaluating an arithmetic formula. -/
private theorem map_eval_arithFormula {R : Type*} [CommRing R] [Algebra K R]
    (φ : MvPolynomial (Fin m) K →ₐ[K] R) (F : Formula (arithSignature K) m) :
    φ (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X) =
      F.eval (arithInterpretationWith K (algebraMap K R)) (fun i => φ (X i)) := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const c =>
      change φ (C c) = algebraMap K R c
      rw [C_eq_algebraMap, AlgHom.commutes]
    | add =>
      change φ ((args 0).eval _ X + (args 1).eval _ X) =
        (args 0).eval _ (fun i => φ (X i)) + (args 1).eval _ (fun i => φ (X i))
      rw [map_add, ih 0, ih 1]
    | mul =>
      change φ ((args 0).eval _ X * (args 1).eval _ X) =
        (args 0).eval _ (fun i => φ (X i)) * (args 1).eval _ (fun i => φ (X i))
      rw [map_mul, ih 0, ih 1]

private theorem eval_splitAssign_eq_aeval (V : Finset (Fin m)) (env : Fin m → E)
    (F : Formula (arithSignature K) m) :
    aeval (splitAssign V env)
        (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X) =
      F.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) := by
  have h := map_eval_arithFormula (R := MvPolynomial {j : Fin m // j ∈ V} E)
    (aeval (splitAssign V env)) F
  have halg : (algebraMap K (MvPolynomial {j : Fin m // j ∈ V} E) : K → _) =
      C ∘ algebraMap K E := by
    ext c
    simp [IsScalarTower.algebraMap_apply K E (MvPolynomial {j : Fin m // j ∈ V} E)]
  simpa only [aeval_X, halg] using h

/-- A formula with zero leaves in `V` evaluates under `splitAssign V env` to a constant in `E`. -/
private theorem kalorkoti_eval_const_of_leafSizeIn_eq_zero (V : Finset (Fin m)) (env : Fin m → E)
    (F : Formula (arithSignature K) m) (h0 : F.leafSizeIn V = 0) :
    ∃ b : E, F.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) = C b := by
  induction F with
  | input i =>
    have hi : i ∉ V := fun h => by simp [Formula.leafSizeIn_input, h] at h0
    exact ⟨env i, by simp [splitAssign, hi]⟩
  | gate op args ih =>
    cases op with
    | const c => exact ⟨algebraMap K E c, rfl⟩
    | add =>
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two] at h0
      obtain ⟨b₀, hb₀⟩ := ih 0 (by omega)
      obtain ⟨b₁, hb₁⟩ := ih 1 (by omega)
      exact ⟨b₀ + b₁, by
        change (args 0).eval _ _ + (args 1).eval _ _ = C (b₀ + b₁)
        rw [hb₀, hb₁, map_add]⟩
    | mul =>
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two] at h0
      obtain ⟨b₀, hb₀⟩ := ih 0 (by omega)
      obtain ⟨b₁, hb₁⟩ := ih 1 (by omega)
      exact ⟨b₀ * b₁, by
        change (args 0).eval _ _ * (args 1).eval _ _ = C (b₀ * b₁)
        rw [hb₀, hb₁, map_mul]⟩

/-- Shared 3-way leaf-count split (`k₀ = 0`, `k₁ = 0`, or both positive) for binary arithmetic gates
in Kalorkoti's formula-contraction induction. -/
private theorem kalorkoti_rep_binary (V : Finset (Fin m)) (env : Fin m → E)
    {F₀ F₁ : Formula (arithSignature K) m} {P : MvPolynomial {j : Fin m // j ∈ V} E}
    (hpos : 0 < F₀.leafSizeIn V + F₁.leafSizeIn V)
    (ih₀ : 0 < F₀.leafSizeIn V →
      ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
        S.card ≤ 2 * F₀.leafSizeIn V - 2 ∧ CoeffsIn (IntermediateField.adjoin K (S : Set E)) Q ∧
        F₀.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
          C a * Q + C b)
    (ih₁ : 0 < F₁.leafSizeIn V →
      ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
        S.card ≤ 2 * F₁.leafSizeIn V - 2 ∧ CoeffsIn (IntermediateField.adjoin K (S : Set E)) Q ∧
        F₁.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
          C a * Q + C b)
    (hleft : ∀ {b₀ a₁ b₁ : E} {S₁ : Finset E} {Q₁ : MvPolynomial {j : Fin m // j ∈ V} E},
      S₁.card ≤ 2 * F₁.leafSizeIn V - 2 → CoeffsIn (IntermediateField.adjoin K (S₁ : Set E)) Q₁ →
      F₀.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) = C b₀ →
      F₁.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
        C a₁ * Q₁ + C b₁ →
      ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
        S.card ≤ 2 * (F₀.leafSizeIn V + F₁.leafSizeIn V) - 2 ∧
        CoeffsIn (IntermediateField.adjoin K (S : Set E)) Q ∧ P = C a * Q + C b)
    (hright : ∀ {a₀ b₀ b₁ : E} {S₀ : Finset E} {Q₀ : MvPolynomial {j : Fin m // j ∈ V} E},
      S₀.card ≤ 2 * F₀.leafSizeIn V - 2 → CoeffsIn (IntermediateField.adjoin K (S₀ : Set E)) Q₀ →
      F₀.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
        C a₀ * Q₀ + C b₀ →
      F₁.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) = C b₁ →
      ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
        S.card ≤ 2 * (F₀.leafSizeIn V + F₁.leafSizeIn V) - 2 ∧
        CoeffsIn (IntermediateField.adjoin K (S : Set E)) Q ∧ P = C a * Q + C b)
    (hboth : ∀ {a₀ b₀ a₁ b₁ : E} {S₀ S₁ : Finset E}
      {Q₀ Q₁ : MvPolynomial {j : Fin m // j ∈ V} E},
      0 < F₀.leafSizeIn V → 0 < F₁.leafSizeIn V →
      S₀.card ≤ 2 * F₀.leafSizeIn V - 2 → S₁.card ≤ 2 * F₁.leafSizeIn V - 2 →
      CoeffsIn (IntermediateField.adjoin K (S₀ : Set E)) Q₀ →
      CoeffsIn (IntermediateField.adjoin K (S₁ : Set E)) Q₁ →
      F₀.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
        C a₀ * Q₀ + C b₀ →
      F₁.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
        C a₁ * Q₁ + C b₁ →
      ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
        S.card ≤ 2 * (F₀.leafSizeIn V + F₁.leafSizeIn V) - 2 ∧
        CoeffsIn (IntermediateField.adjoin K (S : Set E)) Q ∧ P = C a * Q + C b) :
    ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
      S.card ≤ 2 * (F₀.leafSizeIn V + F₁.leafSizeIn V) - 2 ∧
      CoeffsIn (IntermediateField.adjoin K (S : Set E)) Q ∧ P = C a * Q + C b := by
  rcases Nat.eq_zero_or_pos (F₀.leafSizeIn V) with h0 | h0
  · obtain ⟨b₀, hb₀⟩ := kalorkoti_eval_const_of_leafSizeIn_eq_zero V env F₀ h0
    obtain ⟨a₁, b₁, S₁, Q₁, hS₁, hQ₁, hE₁⟩ := ih₁ (by omega)
    exact hleft hS₁ hQ₁ hb₀ hE₁
  · rcases Nat.eq_zero_or_pos (F₁.leafSizeIn V) with h1 | h1
    · obtain ⟨a₀, b₀, S₀, Q₀, hS₀, hQ₀, hE₀⟩ := ih₀ h0
      obtain ⟨b₁, hb₁⟩ := kalorkoti_eval_const_of_leafSizeIn_eq_zero V env F₁ h1
      exact hright hS₀ hQ₀ hE₀ hb₁
    · obtain ⟨a₀, b₀, S₀, Q₀, hS₀, hQ₀, hE₀⟩ := ih₀ h0
      obtain ⟨a₁, b₁, S₁, Q₁, hS₁, hQ₁, hE₁⟩ := ih₁ h1
      exact hboth h0 h1 hS₀ hS₁ hQ₀ hQ₁ hE₀ hE₁

/-- Structural-induction core of Kalorkoti's formula-contraction lemma:
if `0 < F.leafSizeIn V`, the partial evaluation equals `C a * P + C b` where `P` has all
coefficients in `IntermediateField.adjoin K S` for some finite set `S` of size
`≤ 2 * F.leafSizeIn V - 2`. -/
private theorem kalorkoti_rep (V : Finset (Fin m)) (env : Fin m → E)
    (F : Formula (arithSignature K) m) (hpos : 0 < F.leafSizeIn V) :
    ∃ (a b : E) (S : Finset E) (P : MvPolynomial {j : Fin m // j ∈ V} E),
      S.card ≤ 2 * F.leafSizeIn V - 2 ∧
      CoeffsIn (IntermediateField.adjoin K (S : Set E)) P ∧
      F.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
        C a * P + C b := by
  classical
  set I := arithInterpretationWith K (C ∘ algebraMap K E : K → MvPolynomial {j : Fin m // j ∈ V} E)
  set x := splitAssign V env
  induction F with
  | input i =>
    have hi : i ∈ V := by_contra fun h => by simp [Formula.leafSizeIn_input, h] at hpos
    refine ⟨1, 0, ∅, X ⟨i, hi⟩, by simp, coeffsIn_X _ _, ?_⟩
    simp [x, splitAssign, hi]
  | gate op args ih =>
    cases op with
    | const c =>
      simp [Formula.leafSizeIn_gate] at hpos
    | add =>
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two] at hpos ⊢
      refine kalorkoti_rep_binary V env hpos (ih 0) (ih 1)
        (fun {b₀ a₁ b₁ S₁ P₁} hS₁ hP₁ hb₀ hE₁ =>
          ⟨a₁, b₀ + b₁, S₁, P₁, by omega, hP₁, by
            change (args 0).eval I x + (args 1).eval I x = _
            rw [hb₀, hE₁, map_add]
            ring⟩)
        (fun {a₀ b₀ b₁ S₀ P₀} hS₀ hP₀ hE₀ hb₁ =>
          ⟨a₀, b₀ + b₁, S₀, P₀, by omega, hP₀, by
            change (args 0).eval I x + (args 1).eval I x = _
            rw [hE₀, hb₁, map_add]
            ring⟩)
        (fun {a₀ b₀ a₁ b₁ S₀ S₁ P₀ P₁} h0 h1 hS₀ hS₁ hP₀ hP₁ hE₀ hE₁ => ?_)
      by_cases ha₀ : a₀ = 0
      · refine ⟨a₁, b₀ + b₁, S₁, P₁, by omega, hP₁, ?_⟩
        change (args 0).eval I x + (args 1).eval I x = _
        rw [hE₀, hE₁, ha₀, map_zero, zero_mul, zero_add, map_add]
        ring
      · set S := insert (a₁ / a₀) (S₀ ∪ S₁)
        have hS : S.card ≤ 2 * ((args 0).leafSizeIn V + (args 1).leafSizeIn V) - 2 := by
          finset_card
        have hsub₀ : IntermediateField.adjoin K (S₀ : Set E) ≤
            IntermediateField.adjoin K (S : Set E) :=
          IntermediateField.adjoin.mono K _ _
            (Finset.coe_subset.mpr (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
        have hsub₁ : IntermediateField.adjoin K (S₁ : Set E) ≤
            IntermediateField.adjoin K (S : Set E) :=
          IntermediateField.adjoin.mono K _ _
            (Finset.coe_subset.mpr (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
        have hratio : a₁ / a₀ ∈ IntermediateField.adjoin K (S : Set E) :=
          IntermediateField.subset_adjoin K (S : Set E)
            (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        refine ⟨a₀, b₀ + b₁, S, P₀ + C (a₁ / a₀) * P₁, hS,
          coeffsIn_add (coeffsIn_mono hsub₀ hP₀)
            (coeffsIn_mul (coeffsIn_C hratio) (coeffsIn_mono hsub₁ hP₁)), ?_⟩
        change (args 0).eval I x + (args 1).eval I x = _
        rw [hE₀, hE₁, mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha₀, map_add]
        ring
    | mul =>
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two] at hpos ⊢
      refine kalorkoti_rep_binary V env hpos (ih 0) (ih 1)
        (fun {b₀ a₁ b₁ S₁ P₁} hS₁ hP₁ hb₀ hE₁ =>
          ⟨b₀ * a₁, b₀ * b₁, S₁, P₁, by omega, hP₁, by
            change (args 0).eval I x * (args 1).eval I x = _
            rw [hb₀, hE₁, map_mul, map_mul]
            ring⟩)
        (fun {a₀ b₀ b₁ S₀ P₀} hS₀ hP₀ hE₀ hb₁ =>
          ⟨a₀ * b₁, b₀ * b₁, S₀, P₀, by omega, hP₀, by
            change (args 0).eval I x * (args 1).eval I x = _
            rw [hE₀, hb₁, map_mul, map_mul]
            ring⟩)
        (fun {a₀ b₀ a₁ b₁ S₀ S₁ P₀ P₁} h0 h1 hS₀ hS₁ hP₀ hP₁ hE₀ hE₁ => ?_)
      by_cases ha₀ : a₀ = 0
      · refine ⟨b₀ * a₁, b₀ * b₁, S₁, P₁, by omega, hP₁, ?_⟩
        change (args 0).eval I x * (args 1).eval I x = _
        rw [hE₀, hE₁, ha₀, map_zero, zero_mul, zero_add, map_mul, map_mul]
        ring
      · by_cases ha₁ : a₁ = 0
        · refine ⟨a₀ * b₁, b₀ * b₁, S₀, P₀, by omega, hP₀, ?_⟩
          change (args 0).eval I x * (args 1).eval I x = _
          rw [hE₀, hE₁, ha₁, map_zero, zero_mul, zero_add, map_mul, map_mul]
          ring
        · set S := insert (b₀ / a₀) (insert (b₁ / a₁) (S₀ ∪ S₁))
          have hS : S.card ≤ 2 * ((args 0).leafSizeIn V + (args 1).leafSizeIn V) - 2 := by
            finset_card
          have hsub₀ : IntermediateField.adjoin K (S₀ : Set E) ≤
              IntermediateField.adjoin K (S : Set E) :=
            IntermediateField.adjoin.mono K _ _
              (Finset.coe_subset.mpr ((Finset.subset_union_left.trans
                (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _)))
          have hsub₁ : IntermediateField.adjoin K (S₁ : Set E) ≤
              IntermediateField.adjoin K (S : Set E) :=
            IntermediateField.adjoin.mono K _ _
              (Finset.coe_subset.mpr ((Finset.subset_union_right.trans
                (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _)))
          have hr₀ : b₀ / a₀ ∈ IntermediateField.adjoin K (S : Set E) :=
            IntermediateField.subset_adjoin K (S : Set E)
              (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          have hr₁ : b₁ / a₁ ∈ IntermediateField.adjoin K (S : Set E) :=
            IntermediateField.subset_adjoin K (S : Set E)
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          refine ⟨a₀ * a₁, b₀ * b₁, S,
            P₀ * P₁ + C (b₁ / a₁) * P₀ + C (b₀ / a₀) * P₁, hS,
            coeffsIn_add
              (coeffsIn_add (coeffsIn_mul (coeffsIn_mono hsub₀ hP₀)
                  (coeffsIn_mono hsub₁ hP₁))
                (coeffsIn_mul (coeffsIn_C hr₁) (coeffsIn_mono hsub₀ hP₀)))
              (coeffsIn_mul (coeffsIn_C hr₀) (coeffsIn_mono hsub₁ hP₁)), ?_⟩
          change (args 0).eval I x * (args 1).eval I x = _
          rw [hE₀, hE₁]
          have hmul₁ : C (a₀ * a₁) * (C (b₁ / a₁) * P₀) = C a₀ * P₀ * C b₁ := by
            rw [← mul_assoc, ← map_mul]
            have : a₀ * a₁ * (b₁ / a₁) = a₀ * b₁ := by field_simp
            rw [this, map_mul]
            ring
          have hmul₂ : C (a₀ * a₁) * (C (b₀ / a₀) * P₁) = C b₀ * (C a₁ * P₁) := by
            rw [← mul_assoc, ← map_mul]
            have : a₀ * a₁ * (b₀ / a₀) = b₀ * a₁ := by field_simp
            rw [this, map_mul]
            ring
          calc (C a₀ * P₀ + C b₀) * (C a₁ * P₁ + C b₁)
              = C (a₀ * a₁) * (P₀ * P₁) + C a₀ * P₀ * C b₁ + C b₀ * (C a₁ * P₁) +
                  C (b₀ * b₁) := by
                rw [map_mul, map_mul]
                ring
            _ = C (a₀ * a₁) * (P₀ * P₁ + C (b₁ / a₁) * P₀ + C (b₀ / a₀) * P₁) +
                  C (b₀ * b₁) := by
                rw [← hmul₁, ← hmul₂]
                ring

/-- **Kalorkoti's formula-contraction generator bound** [Kalorkoti][Kalorkoti1985]:
given any arithmetic formula `F` over a field `K` computing a polynomial `f`, any variable block
`V : Finset (Fin m)` with `0 < F.leafSizeIn V`, and any evaluation `env : Fin m → E` of the
variables outside `V` into an extension field `E / K`, there exists a finite set `G ⊆ E` of at
most `2 * F.leafSizeIn V` generators such that every coefficient of the partially evaluated
polynomial lies in `IntermediateField.adjoin K G`. -/
theorem kalorkoti_exists_generators (V : Finset (Fin m)) (env : Fin m → E)
    {F : Formula (arithSignature K) m} (hpos : 0 < F.leafSizeIn V) :
    ∃ G : Finset E, G.card ≤ 2 * F.leafSizeIn V ∧
      ∀ d : {j : Fin m // j ∈ V} →₀ ℕ,
        (aeval (fun i => if hi : i ∈ V then (X ⟨i, hi⟩ : MvPolynomial {j : Fin m // j ∈ V} E)
            else C (env i))
          (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) X)).coeff d ∈
          IntermediateField.adjoin K (G : Set E) := by
  classical
  obtain ⟨a, b, S, P, hS, hP, hE⟩ := kalorkoti_rep V env F hpos
  set G := insert a (insert b S)
  refine ⟨G, ?_, ?_⟩
  · finset_card
  · intro d
    have hsplit : (fun i => if hi : i ∈ V then (X ⟨i, hi⟩ : MvPolynomial {j : Fin m // j ∈ V} E)
        else C (env i)) = splitAssign V env := rfl
    rw [hsplit, eval_splitAssign_eq_aeval, hE]
    have hsub : IntermediateField.adjoin K (S : Set E) ≤
        IntermediateField.adjoin K (G : Set E) :=
      IntermediateField.adjoin.mono K _ _ (by
        intro z hz; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp hz))))
    have ha : a ∈ IntermediateField.adjoin K (G : Set E) :=
      IntermediateField.subset_adjoin K (G : Set E)
        (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have hb : b ∈ IntermediateField.adjoin K (G : Set E) :=
      IntermediateField.subset_adjoin K (G : Set E)
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    exact coeffsIn_add (coeffsIn_mul (coeffsIn_C ha) (coeffsIn_mono hsub hP)) (coeffsIn_C hb) d

end FormulaContraction

section MatrixLowerBounds

variable {K : Type u} [Field K]

/-- Multiplicative character-weighted matrix polynomial `∑ σ, χ(σ) * ∏ r, X_{r, σ r}` over `K`.
Specializing `χ = Equiv.Perm.sign` gives `(genericMatrix K n).det`; specializing `χ = 1` gives
`(genericMatrix K n).permanent`. -/
private noncomputable def weightedMatrixPoly (K : Type u) [CommRing K] (n : ℕ)
    (χ : Equiv.Perm (Fin n) →* K) : MvPolynomial (Fin (n * n)) K :=
  ∑ σ : Equiv.Perm (Fin n), C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r))

private theorem prod_X_eq_prod_genericMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∏ r : Fin n, (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
      ∏ i : Fin n, (genericMatrix K n) (σ⁻¹ i) i :=
  Fintype.prod_equiv σ _ _ fun r => by simp [genericMatrix]

private theorem weightedMatrixPoly_sign (n : ℕ) :
    weightedMatrixPoly K n ((Int.castRingHom K).toMonoidHom.comp
        ((Units.coeHom ℤ).comp Equiv.Perm.sign)) =
      (genericMatrix K n).det := by
  rw [weightedMatrixPoly, Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [prod_X_eq_prod_genericMatrix]
  change C ((Equiv.Perm.sign σ : ℤ) : K) * _ = (Equiv.Perm.sign σ⁻¹ : ℤ) * _
  rw [Equiv.Perm.sign_inv σ, map_intCast]
  rfl

private theorem weightedMatrixPoly_one (n : ℕ) :
    weightedMatrixPoly K n 1 = (genericMatrix K n).permanent := by
  rw [weightedMatrixPoly, Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [prod_X_eq_prod_genericMatrix]
  change C (1 : K) * _ = _
  rw [map_one, one_mul]
  rfl

/-- Cyclic diagonal `c` of the `n × n` matrix: `{(r, r + c) | r : Fin n}`. -/
private def cyclicDiag (n : ℕ) (c : Fin n) : Finset (Fin (n * n)) :=
  Finset.univ.image fun r : Fin n => finProdFinEquiv (r, r + c)

private theorem pairwiseDisjoint_cyclicDiag (n : ℕ) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (cyclicDiag n) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro idx h1 h2
  obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨r₂, -, hEq⟩ := Finset.mem_image.mp h2
  have hp := (finProdFinEquiv.injective hEq).symm
  have hr : r₁ = r₂ := congrArg Prod.fst hp
  have hc : r₁ + c₁ = r₂ + c₂ := congrArg Prod.snd hp
  rw [hr] at hc
  exact hne (add_left_cancel hc)

/-- Column-shift renaming on `Fin (n * n)` sending `(r, j)` to `(r, j + c)`. -/
private def colShiftEquiv (n : ℕ) [NeZero n] (c : Fin n) : Fin (n * n) ≃ Fin (n * n) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin n)).prodCongr (Equiv.addRight c))).trans
    finProdFinEquiv

private theorem colShiftEquiv_apply (n : ℕ) [NeZero n] (c r j : Fin n) :
    colShiftEquiv n c (finProdFinEquiv (r, j)) = finProdFinEquiv (r, j + c) := by
  simp [colShiftEquiv]

private theorem rename_weightedMatrixPoly_colShift (n : ℕ) [NeZero n]
    (χ : Equiv.Perm (Fin n) →* K) (c : Fin n) :
    rename (colShiftEquiv n (-c)) (weightedMatrixPoly K n χ) =
      C (χ (Equiv.addRight c)) * weightedMatrixPoly K n χ := by
  rw [weightedMatrixPoly, map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.addRight (-c))) _ _ fun σ => ?_
  rw [map_mul, rename_C, map_prod]
  have hprod : ∏ r : Fin n, rename (colShiftEquiv n (-c))
      (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
      ∏ r : Fin n, (X (finProdFinEquiv (r, (Equiv.addRight (-c) * σ) r)) :
        MvPolynomial (Fin (n * n)) K) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [rename_X, colShiftEquiv_apply]
    rfl
  rw [hprod, ← mul_assoc, ← map_mul]
  congr 2
  have hinv : Equiv.addRight c * Equiv.addRight (-c) = 1 := by
    ext j; simp
  calc χ σ = χ ((Equiv.addRight c * Equiv.addRight (-c)) * σ) := by rw [hinv, one_mul]
    _ = χ (Equiv.addRight c) * χ (Equiv.addRight (-c) * σ) := by rw [mul_assoc, map_mul]

omit [Field K] in
private theorem leafSizeIn_rename_colShift (n : ℕ) [NeZero n] (c : Fin n)
    (F : Formula (arithSignature K) (n * n)) :
    (F.rename (colShiftEquiv n (-c))).leafSizeIn (cyclicDiag n 0) =
      F.leafSizeIn (cyclicDiag n c) := by
  induction F with
  | input i =>
    change (Formula.input (colShiftEquiv n (-c) i) : Formula (arithSignature K) (n * n)).leafSizeIn
      (cyclicDiag n 0) = _
    simp only [Formula.leafSizeIn_input]
    congr 1
    rw [eq_iff_iff]
    constructor
    · intro h
      obtain ⟨r, -, hEq⟩ := Finset.mem_image.mp h
      have h' := congrArg (colShiftEquiv n c) hEq
      have hcancel : colShiftEquiv n c (colShiftEquiv n (-c) i) = i := by
        obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
        simp [colShiftEquiv]
      rw [hcancel, colShiftEquiv_apply, add_zero] at h'
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h'⟩
    · intro h
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp h
      rw [colShiftEquiv_apply]
      refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩
      simp
  | gate op args ih =>
    change (Formula.gate op fun j => (args j).rename (colShiftEquiv n (-c))).leafSizeIn
      (cyclicDiag n 0) = _
    simp only [Formula.leafSizeIn_gate]
    exact Finset.sum_congr rfl fun j _ => ih j

/-- The `(n - 1)²` free off-diagonal coordinates `Y = {(i, j) | i ≠ j ∧ i ≠ 0}` for `[NeZero n]`. -/
private abbrev FreeOffDiag (n : ℕ) [NeZero n] := {e : Fin n × Fin n // e.1 ≠ e.2 ∧ e.1 ≠ 0}

private theorem card_freeOffDiag (n : ℕ) [NeZero n] :
    Fintype.card (FreeOffDiag n) = (n - 1) ^ 2 := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hcard : Fintype.card (FreeOffDiag (k + 1)) =
      #(Finset.univ.filter fun e : Fin (k + 1) × Fin (k + 1) => e.1 ≠ e.2 ∧ e.1 ≠ 0) :=
    Fintype.card_subtype _
  rw [hcard, Nat.succ_sub_one]
  have hpart : (Finset.univ.filter fun e : Fin (k + 1) × Fin (k + 1) => e.1 ≠ e.2 ∧ e.1 ≠ 0) =
      ((Finset.univ.erase (0 : Fin (k + 1))).biUnion fun i =>
        (Finset.univ.erase i).image fun j => (i, j)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hi0⟩
      exact ⟨i, ⟨hi0, trivial⟩, j, ⟨hne.symm, trivial⟩, rfl, rfl⟩
    · rintro ⟨i', ⟨hi0, _⟩, j', ⟨hji, _⟩, rfl, rfl⟩
      exact ⟨hji.symm, hi0⟩
  rw [hpart, Finset.card_biUnion]
  · calc ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)),
            #((Finset.univ.erase i).image fun j => (i, j))
        = ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
      _ = k ^ 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul, sq]
  · intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, -, hEq⟩ := Finset.mem_image.mp h2
    exact hne (congrArg Prod.fst hEq).symm

/-- Specialized off-diagonal assignment into `E = FractionRing (MvPolynomial (FreeOffDiag n) K)`:
row `0` off-diagonal entries map to `1`, and all other off-diagonal entries map to their formal
indeterminates in `FreeOffDiag n`. -/
private noncomputable def specOffDiagEnv (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (idx : Fin (n * n)) : FractionRing (MvPolynomial (FreeOffDiag n) K) :=
  let e := finProdFinEquiv.symm idx
  if h1 : e.1 ≠ e.2 then
    if h0 : e.1 ≠ 0 then
      algebraMap (MvPolynomial (FreeOffDiag n) K) _ (X ⟨e, h1, h0⟩)
    else
      1
  else
    0

private theorem specOffDiagEnv_free (K : Type u) [Field K] (n : ℕ) [NeZero n]
    {i j : Fin n} (hij : i ≠ j) (hi0 : i ≠ 0) :
    specOffDiagEnv K n (finProdFinEquiv (i, j)) =
      algebraMap (MvPolynomial (FreeOffDiag n) K) _ (X ⟨(i, j), hij, hi0⟩) := by
  simp [specOffDiagEnv, hij, hi0]

/-- Auxiliary multidegree picking the product of all diagonal variables outside a set `T`. -/
private noncomputable def diagComplMon (n : ℕ) [NeZero n] (T : Finset (Fin n)) :
    {j : Fin (n * n) // j ∈ cyclicDiag n 0} →₀ ℕ :=
  ∑ r ∈ Tᶜ, Finsupp.single
    ⟨finProdFinEquiv (r, r), Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩ 1

private theorem finsupp_sum_single_apply {α ι : Type*} [DecidableEq α] (S : Finset ι)
    (f : ι → α) (x : α) :
    (∑ r ∈ S, (Finsupp.single (f r) (1 : ℕ))) x = ∑ r ∈ S, if f r = x then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]

/-- Exact coefficient of `diagComplMon n T` in the main-diagonal partial evaluation of
`weightedMatrixPoly K n χ`: it sums over permutations fixing `Tᶜ` and deranging `T`. -/
private theorem coeff_diagComplMon_weightedMatrixPoly (n : ℕ) [NeZero n]
    (χ : Equiv.Perm (Fin n) →* K) (T : Finset (Fin n)) :
    (aeval (splitAssign (cyclicDiag n 0) (specOffDiagEnv K n)) (weightedMatrixPoly K n χ)).coeff
        (diagComplMon n T) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          (∀ r, r ∉ T → σ r = r) ∧ (∀ r, r ∈ T → σ r ≠ r)),
        algebraMap K _ (χ σ) * ∏ r ∈ T, specOffDiagEnv K n (finProdFinEquiv (r, σ r)) := by
  classical
  set V₀ := cyclicDiag n 0
  set E := FractionRing (MvPolynomial (FreeOffDiag n) K)
  set env := specOffDiagEnv K n
  rw [weightedMatrixPoly, map_sum, coeff_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm (Fin n) => (∀ r, r ∉ T → σ r = r) ∧ (∀ r, r ∈ T → σ r ≠ r))]
  have hterm (σ : Equiv.Perm (Fin n)) :
      aeval (splitAssign V₀ env) (C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r))) =
        C (algebraMap K E (χ σ) * ∏ r ∈ Finset.univ.filter (fun r => σ r ≠ r),
            env (finProdFinEquiv (r, σ r))) *
          monomial (∑ r ∈ Finset.univ.filter (fun r => σ r = r),
            Finsupp.single ⟨finProdFinEquiv (r, r),
              Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩ 1) 1 := by
    rw [map_mul, aeval_C, map_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n => σ r = r)]
    have hdiag : ∏ r ∈ Finset.univ.filter (fun r : Fin n => σ r = r),
        aeval (splitAssign V₀ env)
          (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
        monomial (∑ r ∈ Finset.univ.filter (fun r : Fin n => σ r = r),
          Finsupp.single ⟨finProdFinEquiv (r, r),
            Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩ 1) (1 : E) := by
      have hprod_mon : ∀ (S : Finset (Fin n)),
          ∏ r ∈ S, (monomial (Finsupp.single (⟨finProdFinEquiv (r, r),
            Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩ :
            {j : Fin (n * n) // j ∈ V₀}) (1 : ℕ)) (1 : E)) =
          monomial (∑ r ∈ S, Finsupp.single (⟨finProdFinEquiv (r, r),
            Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩ :
            {j : Fin (n * n) // j ∈ V₀}) (1 : ℕ)) (1 : E) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
      rw [← hprod_mon]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hsr : σ r = r := (Finset.mem_filter.mp hr).2
      rw [aeval_X, hsr, splitAssign]
      have hmem : finProdFinEquiv (r, r) ∈ V₀ :=
        Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩
      simp [hmem, X]
    have hoff : ∏ r ∈ Finset.univ.filter (fun r : Fin n => ¬σ r = r),
        aeval (splitAssign V₀ env)
          (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
        C (∏ r ∈ Finset.univ.filter (fun r : Fin n => σ r ≠ r),
          env (finProdFinEquiv (r, σ r))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hsr : σ r ≠ r := (Finset.mem_filter.mp hr).2
      rw [aeval_X, splitAssign]
      have hnot : finProdFinEquiv (r, σ r) ∉ V₀ := by
        intro hm
        obtain ⟨r', -, hEq⟩ := Finset.mem_image.mp hm
        have hp := finProdFinEquiv.injective hEq
        have hr1 : r' = r := congrArg Prod.fst hp
        have hr2 : r' + 0 = σ r := congrArg Prod.snd hp
        rw [add_zero, hr1] at hr2
        exact hsr hr2.symm
      simp [hnot]
    rw [hdiag, hoff,
      IsScalarTower.algebraMap_apply K E (MvPolynomial {j : Fin (n * n) // j ∈ V₀} E),
      MvPolynomial.algebraMap_eq, map_mul]
    ring
  have hdeg_eq (S₁ S₂ : Finset (Fin n)) :
      (∑ r ∈ S₁, Finsupp.single
        (⟨finProdFinEquiv (r, r), Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩ :
          {j : Fin (n * n) // j ∈ V₀}) (1 : ℕ)) =
      (∑ r ∈ S₂, Finsupp.single
        (⟨finProdFinEquiv (r, r), Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩ :
          {j : Fin (n * n) // j ∈ V₀}) (1 : ℕ)) ↔ S₁ = S₂ := by
    constructor
    · intro hEq
      ext r
      have hr := congrArg (fun f => f ⟨finProdFinEquiv (r, r),
        Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩) hEq
      rw [finsupp_sum_single_apply, finsupp_sum_single_apply] at hr
      have hinj : ∀ r' : Fin n, (⟨finProdFinEquiv (r', r'),
          Finset.mem_image.mpr ⟨r', Finset.mem_univ _, by simp⟩⟩ :
          {j : Fin (n * n) // j ∈ V₀}) = ⟨finProdFinEquiv (r, r),
          Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩ ↔ r' = r := by
        intro r'
        exact ⟨fun h => congrArg Prod.fst (finProdFinEquiv.injective (congrArg Subtype.val h)),
          by rintro rfl; rfl⟩
      simp only [hinj, Finset.sum_ite_eq'] at hr
      by_cases h1 : r ∈ S₁ <;> by_cases h2 : r ∈ S₂ <;> simp_all
    · rintro rfl; rfl
  have hzero : ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) => ¬((∀ r, r ∉ T → σ r = r) ∧ (∀ r, r ∈ T → σ r ≠ r))),
      (aeval (splitAssign V₀ env)
        (C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r)))).coeff (diagComplMon n T) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [hterm σ, C_mul_monomial, mul_one, coeff_monomial]
    refine ite_eq_right_iff.mpr fun hEq => ?_
    exfalso
    have hS : Finset.univ.filter (fun r : Fin n => σ r = r) = Tᶜ := (hdeg_eq _ _).mp hEq
    have hcond : (∀ r, r ∉ T → σ r = r) ∧ (∀ r, r ∈ T → σ r ≠ r) := by
      constructor
      · intro r hr
        have : r ∈ Finset.univ.filter (fun r : Fin n => σ r = r) := by
          rw [hS]; exact Finset.mem_compl.mpr hr
        exact (Finset.mem_filter.mp this).2
      · intro r hr hsr
        have : r ∈ Tᶜ := by rw [← hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr⟩
        exact Finset.mem_compl.mp this hr
    exact (Finset.mem_filter.mp hσ).2 hcond
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  obtain ⟨hfix, hder⟩ := (Finset.mem_filter.mp hσ).2
  have hS : Finset.univ.filter (fun r : Fin n => σ r = r) = Tᶜ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact ⟨fun heq hr => hder r hr heq, hfix r⟩
  have hT : Finset.univ.filter (fun r : Fin n => σ r ≠ r) = T := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne => by_contra fun hr => hne (hfix r hr), hder r⟩
  rw [hterm σ, hS, hT, C_mul_monomial, mul_one, coeff_monomial]
  exact ite_eq_left_iff.mpr fun h => (h rfl).elim

/-- Every element of `FractionRing (MvPolynomial Y K)` is algebraic over a subfield `F₀` whenever
every indeterminate `X y` is algebraic over `F₀`. -/
private theorem isAlgebraic_fractionRing_of_X {Y : Type*}
    (F₀ : IntermediateField K (FractionRing (MvPolynomial Y K)))
    (hX : ∀ y : Y, IsAlgebraic F₀
      (algebraMap (MvPolynomial Y K) (FractionRing (MvPolynomial Y K)) (X y))) :
    Algebra.IsAlgebraic F₀ (FractionRing (MvPolynomial Y K)) := by
  classical
  set E := FractionRing (MvPolynomial Y K)
  have hpoly : ∀ p : MvPolynomial Y K, IsAlgebraic F₀ (algebraMap (MvPolynomial Y K) E p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap (MvPolynomial Y K) E (C c) ∈ F₀ := by
        rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K (MvPolynomial Y K) E]
        exact F₀.algebraMap_mem c
      exact ⟨Polynomial.X - Polynomial.C ⟨_, hc⟩, Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, IntermediateField.algebraMap_apply,
          sub_self]⟩
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p y hp =>
      rw [map_mul]
      exact hp.mul (hX y)
  constructor
  intro z
  obtain ⟨⟨p, q⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial Y K)) z
  have hq0 : algebraMap (MvPolynomial Y K) E q.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial Y K) E)).mpr
      (nonZeroDivisors.ne_zero q.property)
  have hz_eq : z = algebraMap (MvPolynomial Y K) E p * (algebraMap (MvPolynomial Y K) E q.val)⁻¹ :=
      by
    calc z = z * (algebraMap (MvPolynomial Y K) E q.val *
              (algebraMap (MvPolynomial Y K) E q.val)⁻¹) := by rw [mul_inv_cancel₀ hq0, mul_one]
      _ = (z * algebraMap (MvPolynomial Y K) E q.val) *
            (algebraMap (MvPolynomial Y K) E q.val)⁻¹ := (mul_assoc _ _ _).symm
      _ = _ := by rw [hz]
  rw [hz_eq]
  exact (hpoly p).mul (hpoly q.val).inv

/-- The unique permutation fixing `{a, b}ᶜ` and deranging `{a, b}` (`a ≠ b`) is `Equiv.swap a b`. -/
private theorem filter_perm_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (∀ r, r ∉ ({a, b} : Finset (Fin n)) → σ r = r) ∧
      (∀ r, r ∈ ({a, b} : Finset (Fin n)) → σ r ≠ r)) = {Equiv.swap a b} := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hfix, hder⟩
    ext r
    by_cases hra : r = a
    · rw [hra, Equiv.swap_apply_left]
      have haa : σ a ≠ a := hder a (by simp)
      have hmem : σ a ∈ ({a, b} : Finset (Fin n)) := by
        by_contra hnot
        exact haa (σ.injective (hfix (σ a) hnot))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact (haa h).elim
      · exact congrArg Fin.val h
    · by_cases hrb : r = b
      · rw [hrb, Equiv.swap_apply_right]
        have hbb : σ b ≠ b := hder b (by simp)
        have hmem : σ b ∈ ({a, b} : Finset (Fin n)) := by
          by_contra hnot
          exact hbb (σ.injective (hfix (σ b) hnot))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact congrArg Fin.val h
        · exact (hbb h).elim
      · rw [hfix r (by simp [hra, hrb]), Equiv.swap_apply_of_ne_of_ne hra hrb]
  · rintro rfl
    refine ⟨fun r hr => Equiv.swap_apply_of_ne_of_ne (fun h => hr (by simp [h]))
        (fun h => hr (by simp [h])), fun r hr => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simp [hab.symm]
    · simp [hab]

/-- Permutations fixing the complement of a `3`-element set `{a, b, c}` and moving all three
elements are precisely the two `3`-cycles `(a b c)` and `(a c b)`. -/
private theorem filter_perm_triple {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (∀ r, r ∉ ({a, b, c} : Finset (Fin n)) → σ r = r) ∧
      (∀ r, r ∈ ({a, b, c} : Finset (Fin n)) → σ r ≠ r)) =
    {Equiv.swap a b * Equiv.swap b c, Equiv.swap a c * Equiv.swap c b} := by
  classical
  have hcyc : ∀ {x y z : Fin n}, x ≠ y → x ≠ z → y ≠ z →
      (∀ r ∉ ({x, y, z} : Finset (Fin n)), (Equiv.swap x y * Equiv.swap y z) r = r) ∧
      (∀ r ∈ ({x, y, z} : Finset (Fin n)), (Equiv.swap x y * Equiv.swap y z) r ≠ r) := by
    intro x y z hxy hxz hyz
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · have hrx : r ≠ x := fun h => hr (by simp [h])
      have hry : r ≠ y := fun h => hr (by simp [h])
      have hrz : r ≠ z := fun h => hr (by simp [h])
      change (Equiv.swap x y) ((Equiv.swap y z) r) = r
      rw [Equiv.swap_apply_of_ne_of_ne hry hrz, Equiv.swap_apply_of_ne_of_ne hrx hry]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr | hr | hr
      · rw [hr]
        change (Equiv.swap x y) ((Equiv.swap y z) x) ≠ x
        rw [Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left]
        exact hxy.symm
      · rw [hr]
        change (Equiv.swap x y) ((Equiv.swap y z) y) ≠ y
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
        exact hyz.symm
      · rw [hr]
        change (Equiv.swap x y) ((Equiv.swap y z) z) ≠ z
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        exact hxz
  have heq_cyc : ∀ {x y z : Fin n} (σ : Equiv.Perm (Fin n)), x ≠ y → x ≠ z → y ≠ z →
      (∀ r ∉ ({x, y, z} : Finset (Fin n)), σ r = r) →
      (∀ r ∈ ({x, y, z} : Finset (Fin n)), σ r ≠ r) →
      σ x = y → σ = Equiv.swap x y * Equiv.swap y z := by
    intro x y z σ hxy hxz hyz hfix hder hσx
    have hmem : ∀ r ∈ ({x, y, z} : Finset (Fin n)), σ r ∈ ({x, y, z} : Finset (Fin n)) := by
      intro r hr
      by_contra hnot
      exact hder r hr (σ.injective (hfix (σ r) hnot))
    have hσz : σ z = x := by
      have hz := hmem z (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzx | hzy | hzz
      · exact hzx
      · exact (hxz (σ.injective (hσx.trans hzy.symm))).elim
      · exact (hder z (by simp) hzz).elim
    have hσy : σ y = z := by
      have hy := hmem y (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyx | hyy | hyz'
      · exact (hyz (σ.injective (hyx.trans hσz.symm))).elim
      · exact (hder y (by simp) hyy).elim
      · exact hyz'
    ext r
    by_cases hrx : r = x
    · subst hrx
      simp [hσx, Equiv.swap_apply_of_ne_of_ne hxy hxz]
    · by_cases hry : r = y
      · subst hry
        simp [hσy, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
      · by_cases hrz : r = z
        · subst hrz
          simp [hσz]
        · rw [hfix r (by simp [hrx, hry, hrz])]
          simp [Equiv.swap_apply_of_ne_of_ne hrx hry, Equiv.swap_apply_of_ne_of_ne hry hrz]
  ext σ
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hfix, hder⟩
    have hmem : σ a ∈ ({a, b, c} : Finset (Fin n)) := by
      by_contra hnot
      exact hder a (by simp) (σ.injective (hfix (σ a) hnot))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with haa | hab' | hac'
    · exact (hder a (by simp) haa).elim
    · exact Or.inl (heq_cyc σ hab hac hbc hfix hder hab')
    · have hset : ({a, c, b} : Finset (Fin n)) = {a, b, c} := by
        ext r
        simp [or_comm]
      exact Or.inr (heq_cyc σ hac hab hbc.symm (by simpa [hset] using hfix)
        (by simpa [hset] using hder) hac')
  · rintro (rfl | rfl)
    · exact hcyc hab hac hbc
    · have hset : ({a, b, c} : Finset (Fin n)) = {a, c, b} := by
        ext r
        simp [or_comm]
      rw [hset]
      exact hcyc hac hab hbc.symm

/-- If `E` is algebraic over the subfield `IntermediateField.adjoin K S`, then `E` is algebraic
over the subalgebra `Algebra.adjoin K S`. -/
private theorem isAlgebraic_adjoin_of_intermediateField {K : Type u} [Field K]
    {E : Type*} [Field E] [Algebra K E] (S : Set E)
    (hE : Algebra.IsAlgebraic (IntermediateField.adjoin K S) E) :
    Algebra.IsAlgebraic (Algebra.adjoin K S) E := by
  set F₀ : IntermediateField K E := IntermediateField.adjoin K S
  set A : Subalgebra K E := Algebra.adjoin K S
  have hA_le : A ≤ F₀.toSubalgebra :=
    Algebra.adjoin_le_iff.mpr (IntermediateField.subset_adjoin K S)
  let : Algebra A F₀ := (Subalgebra.inclusion hA_le).toAlgebra
  have : IsScalarTower A F₀ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic A F₀ := by
    let L_alg : IntermediateField K E :=
      { carrier := {x : E | IsAlgebraic A x}
        mul_mem' := fun ha hb => ha.mul hb
        one_mem' := isAlgebraic_one
        add_mem' := fun ha hb => ha.add hb
        zero_mem' := isAlgebraic_zero
        inv_mem' := fun _ hx => hx.inv
        algebraMap_mem' := fun c =>
          ⟨Polynomial.X - Polynomial.C ⟨algebraMap K E c, algebraMap_mem A c⟩,
            Polynomial.X_sub_C_ne_zero _, by
            rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
            exact sub_self _⟩ }
    have hF₀_le : F₀ ≤ L_alg := IntermediateField.adjoin_le_iff.mpr fun g hg =>
      ⟨Polynomial.X - Polynomial.C ⟨g, Algebra.subset_adjoin hg⟩,
        Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_self _⟩
    constructor
    intro y
    obtain ⟨p, hp0, hpe⟩ := hF₀_le y.property
    refine ⟨p, hp0, Subtype.ext ?_⟩
    have hval : ((Polynomial.aeval y p : F₀) : E) = Polynomial.aeval (y : E) p := by
      have hcomp : F₀.val.toRingHom.comp (algebraMap A F₀) = algebraMap A E := rfl
      have h := Polynomial.hom_eval₂ p (algebraMap A F₀) F₀.val.toRingHom y
      rw [hcomp] at h
      exact h
    exact hval.trans hpe
  exact Algebra.IsAlgebraic.trans A F₀ E

/-- Core main-diagonal lower bound for `n ≥ 3`: `(n - 1)² ≤ 2 * F.leafSizeIn (cyclicDiag n 0)`. -/
private theorem kalorkoti_mainDiag_ge {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (χ : Equiv.Perm (Fin n) →* K) (hχ_ne : ∀ σ, χ σ ≠ 0)
    (hχ_three : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      χ (Equiv.swap a b * Equiv.swap b c) = 1)
    {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      weightedMatrixPoly K n χ) :
    (n - 1) ^ 2 ≤ 2 * F.leafSizeIn (cyclicDiag n 0) := by
  classical
  set V₀ := cyclicDiag n 0
  set E := FractionRing (MvPolynomial (FreeOffDiag n) K)
  set env := specOffDiagEnv K n
  have hpos : 0 < F.leafSizeIn V₀ := by
    by_contra h0
    have hleaf0 : F.leafSizeIn V₀ = 0 := Nat.eq_zero_of_not_pos h0
    obtain ⟨b, hb⟩ := kalorkoti_eval_const_of_leafSizeIn_eq_zero V₀ env F hleaf0
    have hhom := eval_splitAssign_eq_aeval (E := E) V₀ env F
    rw [hF] at hhom
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    have hne01 : (0 : Fin n) ≠ i₁ := by simp [i₁, Fin.ext_iff]
    let T : Finset (Fin n) := {0, i₁}
    have hcoeff := coeff_diagComplMon_weightedMatrixPoly (K := K) n χ T
    rw [hhom, hb, coeff_C] at hcoeff
    have hmon_ne : diagComplMon n T ≠ 0 := by
      intro hzero
      have h2 : i₂ ∈ Tᶜ := by simp [T, i₁, i₂, Fin.ext_iff]
      have hval := congrArg (fun f => f ⟨finProdFinEquiv (i₂, i₂),
        Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, by simp⟩⟩) hzero
      rw [diagComplMon, finsupp_sum_single_apply, Finsupp.coe_zero, Pi.zero_apply] at hval
      have hinj : ∀ r' : Fin n, (⟨finProdFinEquiv (r', r'),
          Finset.mem_image.mpr ⟨r', Finset.mem_univ _, by simp⟩⟩ :
          {j : Fin (n * n) // j ∈ V₀}) = ⟨finProdFinEquiv (i₂, i₂),
          Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, by simp⟩⟩ ↔ r' = i₂ :=
        fun r' => ⟨fun h => congrArg Prod.fst (finProdFinEquiv.injective (congrArg Subtype.val h)),
          fun h => h ▸ rfl⟩
      simp [hinj, h2] at hval
    rw [ite_eq_right_iff.mpr fun h => (hmon_ne h.symm).elim, filter_perm_pair hne01,
      Finset.sum_singleton, Finset.prod_pair hne01, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at hcoeff
    have he1 : env (finProdFinEquiv (0, i₁)) = 1 := by
      simp [env, specOffDiagEnv, hne01]
    have he2 : env (finProdFinEquiv (i₁, 0)) =
        algebraMap (MvPolynomial (FreeOffDiag n) K) E (X ⟨(i₁, 0), hne01.symm, hne01.symm⟩) :=
      specOffDiagEnv_free K n hne01.symm hne01.symm
    change 0 = algebraMap K E (χ (Equiv.swap 0 i₁)) *
        (env (finProdFinEquiv (0, i₁)) * env (finProdFinEquiv (i₁, 0))) at hcoeff
    rw [he1, one_mul, he2] at hcoeff
    have hχ0 : algebraMap K E (χ (Equiv.swap 0 i₁)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K E).injective).mpr (hχ_ne _)
    have hX0 : algebraMap (MvPolynomial (FreeOffDiag n) K) E
        (X ⟨(i₁, 0), hne01.symm, hne01.symm⟩) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (FreeOffDiag n) K) E)).mpr
        (MvPolynomial.X_ne_zero _)
    exact mul_ne_zero hχ0 hX0 hcoeff.symm
  obtain ⟨G, hGcard, hGmem⟩ := kalorkoti_exists_generators (E := E) V₀ env hpos
  set F₀ : IntermediateField K E := IntermediateField.adjoin K (G : Set E)
  have hcoeff_mem (T : Finset (Fin n)) :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          (∀ r, r ∉ T → σ r = r) ∧ (∀ r, r ∈ T → σ r ≠ r)),
        algebraMap K E (χ σ) * ∏ r ∈ T, env (finProdFinEquiv (r, σ r)) ∈ F₀ := by
    rw [← coeff_diagComplMon_weightedMatrixPoly (K := K) n χ T, ← hF]
    exact hGmem (diagComplMon n T)
  have hpair_mem (a b : Fin n) (hab : a ≠ b) :
      env (finProdFinEquiv (a, b)) * env (finProdFinEquiv (b, a)) ∈ F₀ := by
    have hm := hcoeff_mem {a, b}
    rw [filter_perm_pair hab, Finset.sum_singleton, Finset.prod_pair hab,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at hm
    have hinv : (algebraMap K E (χ (Equiv.swap a b)))⁻¹ ∈ F₀ := inv_mem (F₀.algebraMap_mem _)
    have hne : algebraMap K E (χ (Equiv.swap a b)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K E).injective).mpr (hχ_ne _)
    simpa [mul_assoc, inv_mul_cancel_left₀ hne] using mul_mem hinv hm
  have htriple_mem (i j : Fin n) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j) :
      env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, 0)) +
        env (finProdFinEquiv (j, i)) * env (finProdFinEquiv (i, 0)) ∈ F₀ := by
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap 0 i * Equiv.swap i j
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap 0 j * Equiv.swap j i
    have hσ₁0 : σ₁ 0 = i := by simp [σ₁, Equiv.swap_apply_of_ne_of_ne hi0.symm hj0.symm]
    have hσ₁i : σ₁ i = j := by simp [σ₁, Equiv.swap_apply_of_ne_of_ne hj0 hij.symm]
    have hσ₁j : σ₁ j = 0 := by simp [σ₁]
    have hσ₂0 : σ₂ 0 = j := by simp [σ₂, Equiv.swap_apply_of_ne_of_ne hj0.symm hi0.symm]
    have hσ₂j : σ₂ j = i := by simp [σ₂, Equiv.swap_apply_of_ne_of_ne hi0 hij]
    have hσ₂i : σ₂ i = 0 := by simp [σ₂]
    have hne12 : σ₁ ≠ σ₂ := fun h => hij (by simpa [hσ₁0, hσ₂0] using congrArg (fun f => f 0) h)
    have hm := hcoeff_mem {0, i, j}
    rw [filter_perm_triple hi0.symm hj0.symm hij, Finset.sum_pair hne12] at hm
    have hχ1 : χ σ₁ = 1 := hχ_three 0 i j hi0.symm hj0.symm hij
    have hχ2 : χ σ₂ = 1 := hχ_three 0 j i hj0.symm hi0.symm hij.symm
    rw [hχ1, hχ2, map_one, one_mul, one_mul] at hm
    have h0_not : (0 : Fin n) ∉ ({i, j} : Finset (Fin n)) := by simp [hi0.symm, hj0.symm]
    rw [Finset.prod_insert h0_not, Finset.prod_pair hij,
      Finset.prod_insert h0_not, Finset.prod_pair hij,
      hσ₁0, hσ₁i, hσ₁j, hσ₂0, hσ₂i, hσ₂j] at hm
    have h0i : env (finProdFinEquiv (0, i)) = 1 := by simp [env, specOffDiagEnv, hi0.symm]
    have h0j : env (finProdFinEquiv (0, j)) = 1 := by simp [env, specOffDiagEnv, hj0.symm]
    rw [h0i, h0j, one_mul, one_mul] at hm
    simpa [mul_comm] using hm
  have hX_alg : ∀ y : FreeOffDiag n,
      IsAlgebraic F₀ (algebraMap (MvPolynomial (FreeOffDiag n) K) E (X y)) := by
    rintro ⟨⟨i, j⟩, hij, hi0⟩
    by_cases hj0 : j = 0
    · subst hj0
      have hmem : algebraMap (MvPolynomial (FreeOffDiag n) K) E (X ⟨(i, 0), hij, hi0⟩) ∈ F₀ := by
        have hp := hpair_mem 0 i hi0.symm
        have h0i : env (finProdFinEquiv (0, i)) = 1 := by simp [env, specOffDiagEnv, hi0.symm]
        have hi0' : env (finProdFinEquiv (i, 0)) =
            algebraMap (MvPolynomial (FreeOffDiag n) K) E (X ⟨(i, 0), hij, hi0⟩) :=
          specOffDiagEnv_free K n hij hi0
        rwa [h0i, one_mul, hi0'] at hp
      exact ⟨Polynomial.X - Polynomial.C ⟨_, hmem⟩, Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, IntermediateField.algebraMap_apply,
          sub_self]⟩
    · have hj0' : j ≠ 0 := hj0
      have hcol0 : ∀ r : Fin n, r ≠ 0 → env (finProdFinEquiv (r, 0)) ∈ F₀ := by
        intro r hr0
        have hp := hpair_mem 0 r hr0.symm
        have h0r : env (finProdFinEquiv (0, r)) = 1 := by simp [env, specOffDiagEnv, hr0.symm]
        rwa [h0r, one_mul] at hp
      have hp0i : env (finProdFinEquiv (i, 0)) ∈ F₀ := hcol0 i hi0
      have hp0j : env (finProdFinEquiv (j, 0)) ∈ F₀ := hcol0 j hj0'
      have hpij : env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, i)) ∈ F₀ :=
        hpair_mem i j hij
      have hqij : env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, 0)) +
          env (finProdFinEquiv (j, i)) * env (finProdFinEquiv (i, 0)) ∈ F₀ :=
        htriple_mem i j hi0 hj0' hij
      set u : E := env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, 0))
      set v : E := env (finProdFinEquiv (j, i)) * env (finProdFinEquiv (i, 0))
      have hprod_mem : u * v ∈ F₀ := by
        have heq : u * v = (env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, i))) *
            (env (finProdFinEquiv (i, 0)) * env (finProdFinEquiv (j, 0))) := by ring
        rw [heq]
        exact mul_mem hpij (mul_mem hp0i hp0j)
      have hu_alg : IsAlgebraic F₀ u := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨u + v, hqij⟩ * Polynomial.X +
            Polynomial.C ⟨u * v, hprod_mem⟩, ?_, ?_⟩
        · intro hzero
          have hc := congrArg (fun p => p.coeff 2) hzero
          simp [Polynomial.coeff_X_pow] at hc
        · simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
            IntermediateField.algebraMap_apply]
          ring
      have hxj0_ne : env (finProdFinEquiv (j, 0)) ≠ 0 := by
        rw [show env (finProdFinEquiv (j, 0)) =
            algebraMap (MvPolynomial (FreeOffDiag n) K) E (X ⟨(j, 0), hj0', hj0'⟩) from
          specOffDiagEnv_free K n hj0' hj0']
        exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (FreeOffDiag n) K) E)).mpr
          (MvPolynomial.X_ne_zero _)
      have hxj0_inv_mem : (env (finProdFinEquiv (j, 0)))⁻¹ ∈ F₀ := inv_mem hp0j
      have hxj0_inv_alg : IsAlgebraic F₀ (env (finProdFinEquiv (j, 0)))⁻¹ :=
        ⟨Polynomial.X - Polynomial.C ⟨_, hxj0_inv_mem⟩, Polynomial.X_sub_C_ne_zero _, by
          rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, IntermediateField.algebraMap_apply,
            sub_self]⟩
      have hxij_eq : algebraMap (MvPolynomial (FreeOffDiag n) K) E (X ⟨(i, j), hij, hi0⟩) =
          u * (env (finProdFinEquiv (j, 0)))⁻¹ := by
        rw [← specOffDiagEnv_free K n hij hi0]
        simp [u, env, mul_assoc, mul_inv_cancel₀ hxj0_ne]
      rw [hxij_eq]
      exact hu_alg.mul hxj0_inv_alg
  have hE_alg_F₀ : Algebra.IsAlgebraic F₀ E := isAlgebraic_fractionRing_of_X F₀ hX_alg
  have hE_alg_G : Algebra.IsAlgebraic (Algebra.adjoin K (G : Set E)) E :=
    isAlgebraic_adjoin_of_intermediateField (G : Set E) hE_alg_F₀
  have hY_indep : AlgebraicIndependent K
      (fun y : FreeOffDiag n => algebraMap (MvPolynomial (FreeOffDiag n) K) E (X y)) := by
    rw [AlgebraicIndependent]
    intro p q hpq
    have h1 : aeval (fun y : FreeOffDiag n =>
        algebraMap (MvPolynomial (FreeOffDiag n) K) E (X y)) =
        IsScalarTower.toAlgHom K (MvPolynomial (FreeOffDiag n) K) E := by
      ext y
      simp
    rw [h1] at hpq
    exact IsFractionRing.injective (MvPolynomial (FreeOffDiag n) K) E hpq
  have hcard_le : (n - 1) ^ 2 ≤ G.card := by
    have h1 := hY_indep.lift_cardinalMk_le_trdeg
    have h2 : Algebra.trdeg K E ≤ (G.card : Cardinal) := by
      simpa [Cardinal.mk_coe_finset] using
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K (G : Set E)
    have h12 := h1.trans (Cardinal.lift_le.mpr h2)
    rw [Cardinal.mk_fintype, card_freeOffDiag] at h12
    have h12' : (((n - 1) ^ 2 : ℕ) : Cardinal) ≤ (G.card : Cardinal) := by
      simpa [Cardinal.lift_natCast] using h12
    exact Nat.cast_le.mp h12'
  exact hcard_le.trans hGcard

/-- **Unified Kalorkoti `Ω(n³)` arithmetic formula lower bound** [Kalorkoti][Kalorkoti1985]:
for every field `K`, every `n : ℕ`, and every multiplicative character
`χ : Equiv.Perm (Fin n) →* K`, every division-free arithmetic formula `F` computing
`∑ σ, χ(σ) ∏ r, X_{r, σ r}` satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_weightedMatrixPoly_leafSize_ge {n : ℕ}
    (χ : Equiv.Perm (Fin n) →* K) {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      ∑ σ : Equiv.Perm (Fin n), C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r))) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize := by
  have hχ_ne : ∀ σ : Equiv.Perm (Fin n), χ σ ≠ 0 := fun σ => by
    have hmul : χ σ * χ σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact left_ne_zero_of_mul_eq_one hmul
  have hχ_three : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      χ (Equiv.swap a b * Equiv.swap b c) = 1 := by
    intro a b c hab hac hbc
    have hconj : Equiv.swap a c * Equiv.swap a b * Equiv.swap a c = Equiv.swap b c := by
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hsq : ∀ u v : Fin n, χ (Equiv.swap u v) * χ (Equiv.swap u v) = 1 := fun u v => by
      rw [← map_mul, Equiv.swap_mul_self, map_one]
    have heq : χ (Equiv.swap b c) = χ (Equiv.swap a b) := by
      rw [← hconj, map_mul, map_mul, mul_right_comm, hsq a c, one_mul]
    rw [map_mul, heq, hsq a b]
  by_cases hn3 : 3 ≤ n
  · have : NeZero n := ⟨by omega⟩
    have hdiag : ∀ c : Fin n, (n - 1) ^ 2 ≤ 2 * F.leafSizeIn (cyclicDiag n c) := by
      intro c
      let F' : Formula (arithSignature K) (n * n) :=
        Formula.gate₂ .mul rfl
          (Formula.gate (.const (χ (Equiv.addRight (-c)))) Fin.elim0)
          (F.rename (colShiftEquiv n (-c)))
      have hF'eval : F'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
          weightedMatrixPoly K n χ := by
        change C (χ (Equiv.addRight (-c))) *
            (F.rename (colShiftEquiv n (-c))).eval
              (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X = _
        have hren : (F.rename (colShiftEquiv n (-c))).eval
            (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
            rename (colShiftEquiv n (-c))
              (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X) := by
          have h := map_eval_arithFormula (R := MvPolynomial (Fin (n * n)) K)
            (rename (colShiftEquiv n (-c))) F
          rw [h]
          clear h hF
          induction F with
          | input i =>
            change (Formula.input (colShiftEquiv n (-c) i) :
              Formula (arithSignature K) (n * n)).eval _ X = _
            simp
          | gate op args ih =>
            cases op with
            | const a => rfl
            | add =>
              change (args 0 |>.rename _).eval _ X + (args 1 |>.rename _).eval _ X =
                (args 0).eval _ _ + (args 1).eval _ _
              rw [ih 0, ih 1]
            | mul =>
              change (args 0 |>.rename _).eval _ X * (args 1 |>.rename _).eval _ X =
                (args 0).eval _ _ * (args 1).eval _ _
              rw [ih 0, ih 1]
        rw [hren, hF, ← weightedMatrixPoly, rename_weightedMatrixPoly_colShift, ← mul_assoc,
          ← map_mul, ← map_mul]
        have h1 : Equiv.addRight (-c) * Equiv.addRight c = 1 := by ext j; simp
        rw [h1, map_one, map_one, one_mul]
      have hF'leaf : F'.leafSizeIn (cyclicDiag n 0) = F.leafSizeIn (cyclicDiag n c) := by
        simp [F', Formula.gate₂, Formula.leafSizeIn_gate, Fin.sum_univ_two,
          leafSizeIn_rename_colShift]
      rw [← hF'leaf]
      exact kalorkoti_mainDiag_ge hn3 χ hχ_ne hχ_three hF'eval
    calc n * (n - 1) ^ 2
        = ∑ _c : Fin n, (n - 1) ^ 2 := by simp
      _ ≤ ∑ c : Fin n, 2 * F.leafSizeIn (cyclicDiag n c) :=
          Finset.sum_le_sum fun c _ => hdiag c
      _ = 2 * ∑ c : Fin n, F.leafSizeIn (cyclicDiag n c) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * F.leafSize :=
          Nat.mul_le_mul_left 2
            (F.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_cyclicDiag n))
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · simp
    · simp
    · have hpos : 1 ≤ F.leafSize := by
        by_contra hlt1
        have h0 : F.leafSize = 0 := by omega
        obtain ⟨c, hc0⟩ := kalorkoti_eval_const_of_leafSizeIn_eq_zero (K := K) (E := K)
          Finset.univ (fun _ => 0) F (F.leafSizeIn_univ.trans h0)
        rw [← eval_splitAssign_eq_aeval] at hc0
        have hc : F.eval
            (arithInterpretationWith K (C : K → MvPolynomial (Fin (2 * 2)) K)) X = C c := by
          let φ := aeval (R := K)
            (fun j : {j : Fin (2 * 2) // j ∈ (Finset.univ : Finset (Fin (2 * 2)))} =>
              (X j.val : MvPolynomial (Fin (2 * 2)) K))
          have hcomp : φ.comp (aeval (R := K)
              (splitAssign (Finset.univ : Finset (Fin (2 * 2))) (fun _ => (0 : K)))) =
              AlgHom.id K _ := by
            ext i; simp [φ, splitAssign]
          have h := congrArg φ hc0
          rw [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] at h
          simpa [φ] using h
        rw [hc] at hF
        let d : Fin (2 * 2) →₀ ℕ :=
          Finsupp.single (finProdFinEquiv (0, 0)) 1 + Finsupp.single (finProdFinEquiv (1, 1)) 1
        have hd0 : d ≠ 0 := by
          intro hz
          have h := congrArg (fun f => f (finProdFinEquiv (0, 0))) hz
          simp [d] at h
        have hcoeff := congrArg (fun p => p.coeff d) hF
        rw [coeff_C, ite_eq_right_iff.mpr fun h => (hd0 h.symm).elim, coeff_sum] at hcoeff
        have hsum2 : ∑ σ : Equiv.Perm (Fin 2),
            (C (χ σ) * ∏ r : Fin 2, (X (finProdFinEquiv (r, σ r)) :
              MvPolynomial (Fin (2 * 2)) K)).coeff d = χ 1 := by
          have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
            decide
          rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
          have h1 : (C (χ 1) * ∏ r : Fin 2, (X (finProdFinEquiv (r, (1 : Equiv.Perm (Fin 2)) r)) :
              MvPolynomial (Fin (2 * 2)) K)).coeff d = χ 1 := by
            rw [Fin.prod_univ_two]
            simp only [Equiv.Perm.coe_one, id_eq, X, monomial_mul_monomial, C_mul_monomial,
              mul_one, coeff_monomial]
            exact ite_eq_left_iff.mpr fun h => (h rfl).elim
          have h2 : (C (χ (Equiv.swap 0 1)) * ∏ r : Fin 2,
              (X (finProdFinEquiv (r, (Equiv.swap (0 : Fin 2) 1) r)) :
                MvPolynomial (Fin (2 * 2)) K)).coeff d = 0 := by
            rw [Fin.prod_univ_two]
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, X, monomial_mul_monomial,
              C_mul_monomial, mul_one, coeff_monomial]
            refine ite_eq_right_iff.mpr fun hEq => ?_
            exfalso
            have hv := congrArg (fun f => f (finProdFinEquiv (0, 0))) hEq
            simp [d] at hv
          rw [h1, h2, add_zero]
        rw [hsum2] at hcoeff
        exact hχ_ne 1 hcoeff.symm
      omega

/-- **Kalorkoti's `Ω(n³)` arithmetic formula lower bound for the determinant**
[Kalorkoti][Kalorkoti1985]: over **every field `K`** (of any characteristic, including
characteristic `2`), every division-free arithmetic formula `F` computing `(genericMatrix K n).det`
satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_det_leafSize_ge {n : ℕ} {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      (genericMatrix K n).det) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize := by
  let χ : Equiv.Perm (Fin n) →* K :=
    (Int.castRingHom K).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)
  rw [← weightedMatrixPoly_sign (K := K) n, weightedMatrixPoly] at hF
  exact kalorkoti_weightedMatrixPoly_leafSize_ge χ hF

/-- **Kalorkoti's `Ω(n³)` arithmetic formula lower bound for the permanent**
[Kalorkoti][Kalorkoti1985]: over **every field `K`** (of any characteristic, including
characteristic `2`), every division-free arithmetic formula `F` computing
`(genericMatrix K n).permanent` satisfies `n * (n - 1) ^ 2 ≤ 2 * F.leafSize`. -/
theorem kalorkoti_perm_leafSize_ge {n : ℕ} {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      (genericMatrix K n).permanent) :
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize := by
  rw [← weightedMatrixPoly_one (K := K) n, weightedMatrixPoly] at hF
  exact kalorkoti_weightedMatrixPoly_leafSize_ge (1 : Equiv.Perm (Fin n) →* K) hF

end MatrixLowerBounds

end Cslib.Circuits.Arithmetic
