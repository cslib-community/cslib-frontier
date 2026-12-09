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

private theorem coeffsIn_adjoin_mono {σ : Type*} {S T : Finset E} (h : S ⊆ T)
    {P : MvPolynomial σ E} (hP : CoeffsIn (IntermediateField.adjoin K (S : Set E)) P) :
    CoeffsIn (IntermediateField.adjoin K (T : Set E)) P :=
  coeffsIn_mono (IntermediateField.adjoin.mono K _ _ (Finset.coe_subset.mpr h)) hP

private theorem coeffsIn_C_of_mem_finset {σ : Type*} {S : Finset E} {c : E} (hc : c ∈ S) :
    CoeffsIn (IntermediateField.adjoin K (S : Set E)) (C c : MvPolynomial σ E) :=
  coeffsIn_C (IntermediateField.subset_adjoin K (S : Set E) (Finset.mem_coe.mpr hc))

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

/-- Affine generator representation of a partially evaluated formula on `V` with leaf count `k`. -/
private def HasAffRep (V : Finset (Fin m)) (k : ℕ)
    (P : MvPolynomial {j : Fin m // j ∈ V} E) : Prop :=
  ∃ (a b : E) (S : Finset E) (Q : MvPolynomial {j : Fin m // j ∈ V} E),
    S.card ≤ 2 * k - 2 ∧ CoeffsIn (IntermediateField.adjoin K (S : Set E)) Q ∧ P = C a * Q + C b

/-- Shared 3-way leaf-count split (`k₀ = 0`, `k₁ = 0`, or both positive) for binary arithmetic gates
in Kalorkoti's formula-contraction induction. -/
private theorem kalorkoti_rep_binary (V : Finset (Fin m)) (env : Fin m → E)
    {F₀ F₁ : Formula (arithSignature K) m} {P : MvPolynomial {j : Fin m // j ∈ V} E}
    (hpos : 0 < F₀.leafSizeIn V + F₁.leafSizeIn V)
    (ih₀ : 0 < F₀.leafSizeIn V →
      HasAffRep (K := K) V (F₀.leafSizeIn V)
        (F₀.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env)))
    (ih₁ : 0 < F₁.leafSizeIn V →
      HasAffRep (K := K) V (F₁.leafSizeIn V)
        (F₁.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env)))
    (hleft : ∀ {b₀ a₁ b₁ : E} {S₁ : Finset E} {Q₁ : MvPolynomial {j : Fin m // j ∈ V} E},
      S₁.card ≤ 2 * F₁.leafSizeIn V - 2 → CoeffsIn (IntermediateField.adjoin K (S₁ : Set E)) Q₁ →
      F₀.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) = C b₀ →
      F₁.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
        C a₁ * Q₁ + C b₁ →
      HasAffRep (K := K) V (F₀.leafSizeIn V + F₁.leafSizeIn V) P)
    (hright : ∀ {a₀ b₀ b₁ : E} {S₀ : Finset E} {Q₀ : MvPolynomial {j : Fin m // j ∈ V} E},
      S₀.card ≤ 2 * F₀.leafSizeIn V - 2 → CoeffsIn (IntermediateField.adjoin K (S₀ : Set E)) Q₀ →
      F₀.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) =
        C a₀ * Q₀ + C b₀ →
      F₁.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env) = C b₁ →
      HasAffRep (K := K) V (F₀.leafSizeIn V + F₁.leafSizeIn V) P)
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
      HasAffRep (K := K) V (F₀.leafSizeIn V + F₁.leafSizeIn V) P) :
    HasAffRep (K := K) V (F₀.leafSizeIn V + F₁.leafSizeIn V) P := by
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
    HasAffRep (K := K) V (F.leafSizeIn V)
      (F.eval (arithInterpretationWith K (C ∘ algebraMap K E)) (splitAssign V env)) := by
  classical
  set I := arithInterpretationWith K (C ∘ algebraMap K E : K → MvPolynomial {j : Fin m // j ∈ V} E)
  set x := splitAssign V env
  induction F with
  | input i =>
    have hi : i ∈ V := by_contra fun h => by simp [Formula.leafSizeIn_input, h] at hpos
    exact ⟨1, 0, ∅, X ⟨i, hi⟩, by simp, coeffsIn_X _ _, by simp [x, splitAssign, hi]⟩
  | gate op args ih =>
    cases op with
    | const c => simp [Formula.leafSizeIn_gate] at hpos
    | add =>
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two] at hpos ⊢
      have hL {b₀ a₁ b₁ : E} {S₁ : Finset E} {P₁ : MvPolynomial {j : Fin m // j ∈ V} E}
          (hS₁ : S₁.card ≤ 2 * (args 1).leafSizeIn V - 2)
          (hP₁ : CoeffsIn (IntermediateField.adjoin K (S₁ : Set E)) P₁)
          (hb₀ : (args 0).eval I x = C b₀) (hE₁ : (args 1).eval I x = C a₁ * P₁ + C b₁) :
          HasAffRep (K := K) V ((args 0).leafSizeIn V + (args 1).leafSizeIn V)
            ((args 0).eval I x + (args 1).eval I x) :=
        ⟨a₁, b₀ + b₁, S₁, P₁, by omega, hP₁, by rw [hb₀, hE₁, map_add]; ring⟩
      refine kalorkoti_rep_binary V env hpos (ih 0) (ih 1)
        (fun hS₁ hP₁ hb₀ hE₁ => hL hS₁ hP₁ hb₀ hE₁)
        (fun {a₀ b₀ b₁ S₀ P₀} hS₀ hP₀ hE₀ hb₁ =>
          ⟨a₀, b₀ + b₁, S₀, P₀, by omega, hP₀, by
            change (args 0).eval I x + (args 1).eval I x = _
            rw [hE₀, hb₁, map_add]
            ring⟩)
        (fun {a₀ b₀ a₁ b₁ S₀ S₁ P₀ P₁} h0 h1 hS₀ hS₁ hP₀ hP₁ hE₀ hE₁ => ?_)
      by_cases ha₀ : a₀ = 0
      · exact hL hS₁ hP₁ (by simpa [ha₀] using hE₀) hE₁
      · set S := insert (a₁ / a₀) (S₀ ∪ S₁)
        refine ⟨a₀, b₀ + b₁, S, P₀ + C (a₁ / a₀) * P₁, by finset_card,
          coeffsIn_add
            (coeffsIn_adjoin_mono (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hP₀)
            (coeffsIn_mul (coeffsIn_C_of_mem_finset (Finset.mem_insert_self _ _))
              (coeffsIn_adjoin_mono (Finset.subset_union_right.trans (Finset.subset_insert _ _))
                hP₁)), ?_⟩
        change (args 0).eval I x + (args 1).eval I x = _
        rw [hE₀, hE₁, mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha₀, map_add]
        ring
    | mul =>
      simp only [Formula.leafSizeIn_gate, Fin.sum_univ_two] at hpos ⊢
      have hL {b₀ a₁ b₁ : E} {S₁ : Finset E} {P₁ : MvPolynomial {j : Fin m // j ∈ V} E}
          (hS₁ : S₁.card ≤ 2 * (args 1).leafSizeIn V - 2)
          (hP₁ : CoeffsIn (IntermediateField.adjoin K (S₁ : Set E)) P₁)
          (hb₀ : (args 0).eval I x = C b₀) (hE₁ : (args 1).eval I x = C a₁ * P₁ + C b₁) :
          HasAffRep (K := K) V ((args 0).leafSizeIn V + (args 1).leafSizeIn V)
            ((args 0).eval I x * (args 1).eval I x) :=
        ⟨b₀ * a₁, b₀ * b₁, S₁, P₁, by omega, hP₁, by rw [hb₀, hE₁, map_mul, map_mul]; ring⟩
      have hR {a₀ b₀ b₁ : E} {S₀ : Finset E} {P₀ : MvPolynomial {j : Fin m // j ∈ V} E}
          (hS₀ : S₀.card ≤ 2 * (args 0).leafSizeIn V - 2)
          (hP₀ : CoeffsIn (IntermediateField.adjoin K (S₀ : Set E)) P₀)
          (hE₀ : (args 0).eval I x = C a₀ * P₀ + C b₀) (hb₁ : (args 1).eval I x = C b₁) :
          HasAffRep (K := K) V ((args 0).leafSizeIn V + (args 1).leafSizeIn V)
            ((args 0).eval I x * (args 1).eval I x) :=
        ⟨a₀ * b₁, b₀ * b₁, S₀, P₀, by omega, hP₀, by rw [hE₀, hb₁, map_mul, map_mul]; ring⟩
      refine kalorkoti_rep_binary V env hpos (ih 0) (ih 1)
        (fun hS₁ hP₁ hb₀ hE₁ => hL hS₁ hP₁ hb₀ hE₁)
        (fun hS₀ hP₀ hE₀ hb₁ => hR hS₀ hP₀ hE₀ hb₁)
        (fun {a₀ b₀ a₁ b₁ S₀ S₁ P₀ P₁} h0 h1 hS₀ hS₁ hP₀ hP₁ hE₀ hE₁ => ?_)
      by_cases ha₀ : a₀ = 0
      · exact hL hS₁ hP₁ (by simpa [ha₀] using hE₀) hE₁
      · by_cases ha₁ : a₁ = 0
        · exact hR hS₀ hP₀ hE₀ (by simpa [ha₁] using hE₁)
        · set S := insert (b₀ / a₀) (insert (b₁ / a₁) (S₀ ∪ S₁))
          have hP₀' : CoeffsIn (IntermediateField.adjoin K (S : Set E)) P₀ :=
            coeffsIn_adjoin_mono (fun z hz => by simp [S, hz]) hP₀
          have hP₁' : CoeffsIn (IntermediateField.adjoin K (S : Set E)) P₁ :=
            coeffsIn_adjoin_mono (fun z hz => by simp [S, hz]) hP₁
          refine ⟨a₀ * a₁, b₀ * b₁, S, P₀ * P₁ + C (b₁ / a₁) * P₀ + C (b₀ / a₀) * P₁,
            by finset_card,
            coeffsIn_add (coeffsIn_add (coeffsIn_mul hP₀' hP₁')
                (coeffsIn_mul (coeffsIn_C_of_mem_finset
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hP₀'))
              (coeffsIn_mul (coeffsIn_C_of_mem_finset (Finset.mem_insert_self _ _)) hP₁'), ?_⟩
          change (args 0).eval I x * (args 1).eval I x = _
          rw [hE₀, hE₁, mul_add, mul_add, mul_add]
          have h1 : C (a₀ * a₁) * (C (b₁ / a₁) * P₀) = C a₀ * P₀ * C b₁ := by
            rw [← mul_assoc, ← map_mul, show a₀ * a₁ * (b₁ / a₁) = a₀ * b₁ by field_simp, map_mul]
            ring
          have h2 : C (a₀ * a₁) * (C (b₀ / a₀) * P₁) = C b₀ * (C a₁ * P₁) := by
            rw [← mul_assoc, ← map_mul, show a₀ * a₁ * (b₀ / a₀) = b₀ * a₁ by field_simp, map_mul]
            ring
          rw [h1, h2, map_mul, map_mul]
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
  refine ⟨G, by finset_card, fun d => ?_⟩
  change (aeval (splitAssign V env) _).coeff d ∈ _
  rw [eval_splitAssign_eq_aeval, hE]
  exact coeffsIn_add
    (coeffsIn_mul (coeffsIn_C_of_mem_finset (Finset.mem_insert_self _ _))
      (coeffsIn_adjoin_mono ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) hP))
    (coeffsIn_C_of_mem_finset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) d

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

private theorem specOffDiagEnv_row0 (K : Type u) [Field K] (n : ℕ) [NeZero n]
    {j : Fin n} (hj : j ≠ 0) :
    specOffDiagEnv K n (finProdFinEquiv (0, j)) = 1 := by
  simp [specOffDiagEnv, hj.symm]

/-- Main-diagonal coordinate `(r, r)` as a subtype of `cyclicDiag n 0`. -/
private def diagEntry (n : ℕ) [NeZero n] (r : Fin n) :
    {j : Fin (n * n) // j ∈ cyclicDiag n 0} :=
  ⟨finProdFinEquiv (r, r), Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩⟩

private theorem diagEntry_injective (n : ℕ) [NeZero n] : Function.Injective (diagEntry n) :=
  fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective (congrArg Subtype.val h))

/-- Auxiliary multidegree picking the product of all diagonal variables outside a set `T`. -/
private noncomputable def diagComplMon (n : ℕ) [NeZero n] (T : Finset (Fin n)) :
    {j : Fin (n * n) // j ∈ cyclicDiag n 0} →₀ ℕ :=
  ∑ r ∈ Tᶜ, Finsupp.single (diagEntry n r) 1

private theorem finsupp_sum_single_apply_inj {α ι : Type*} [DecidableEq ι]
    (S : Finset ι) {f : ι → α} (hf : Function.Injective f) (r : ι) :
    (∑ r' ∈ S, Finsupp.single (f r') (1 : ℕ)) (f r) = if r ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hr : r = a
    · subst hr
      simp [ha]
    · have hne : f a ≠ f r := fun h => hr (hf h).symm
      simp [hr, hne]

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
  have hprod_mon (S : Finset (Fin n)) :
      ∏ r ∈ S, (X (diagEntry n r) : MvPolynomial {j : Fin (n * n) // j ∈ V₀} E) =
        monomial (∑ r ∈ S, Finsupp.single (diagEntry n r) 1) 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
  have hdeg_eq (S₁ S₂ : Finset (Fin n)) :
      (∑ r ∈ S₁, Finsupp.single (diagEntry n r) (1 : ℕ)) =
      (∑ r ∈ S₂, Finsupp.single (diagEntry n r) (1 : ℕ)) ↔ S₁ = S₂ := by
    refine ⟨fun hEq => Finset.ext fun r => ?_, fun h => h ▸ rfl⟩
    have hr := congrArg (fun f => f (diagEntry n r)) hEq
    rw [finsupp_sum_single_apply_inj S₁ (diagEntry_injective n),
      finsupp_sum_single_apply_inj S₂ (diagEntry_injective n)] at hr
    by_cases h1 : r ∈ S₁ <;> by_cases h2 : r ∈ S₂ <;> simp [h1, h2] at hr ⊢
  have hterm (σ : Equiv.Perm (Fin n)) :
      (aeval (splitAssign V₀ env) (C (χ σ) * ∏ r : Fin n, X (finProdFinEquiv (r, σ r)))).coeff
          (diagComplMon n T) =
        if (∀ r, r ∉ T → σ r = r) ∧ (∀ r, r ∈ T → σ r ≠ r) then
          algebraMap K E (χ σ) * ∏ r ∈ T, env (finProdFinEquiv (r, σ r))
        else 0 := by
    rw [map_mul, aeval_C, map_prod,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n => σ r = r)]
    have hdiag : ∏ r ∈ Finset.univ.filter (fun r : Fin n => σ r = r),
        aeval (splitAssign V₀ env) (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
        monomial (∑ r ∈ Finset.univ.filter (fun r => σ r = r), Finsupp.single (diagEntry n r) 1)
          (1 : E) := by
      rw [← hprod_mon]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [aeval_X, (Finset.mem_filter.mp hr).2]
      dsimp only [splitAssign]
      split_ifs with hmem
      · rfl
      · exact absurd (diagEntry n r).property hmem
    have hoff : ∏ r ∈ Finset.univ.filter (fun r : Fin n => ¬σ r = r),
        aeval (splitAssign V₀ env) (X (finProdFinEquiv (r, σ r)) : MvPolynomial (Fin (n * n)) K) =
        C (∏ r ∈ Finset.univ.filter (fun r : Fin n => σ r ≠ r),
          env (finProdFinEquiv (r, σ r))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hsr : σ r ≠ r := (Finset.mem_filter.mp hr).2
      have hnot : finProdFinEquiv (r, σ r) ∉ V₀ := fun hm => by
        obtain ⟨r', -, hEq⟩ := Finset.mem_image.mp hm
        rcases Prod.mk.inj (finProdFinEquiv.injective hEq) with ⟨h1, h2⟩
        rw [add_zero] at h2
        exact hsr (h2.symm.trans h1)
      simp only [aeval_X, splitAssign, hnot, ↓reduceDIte]
    rw [hdiag, hoff,
      IsScalarTower.algebraMap_apply K E (MvPolynomial {j : Fin (n * n) // j ∈ V₀} E),
      MvPolynomial.algebraMap_eq, mul_comm (monomial _ _), ← mul_assoc, ← map_mul,
      C_mul_monomial, mul_one, coeff_monomial, diagComplMon]
    simp only [hdeg_eq]
    have hiff : Finset.univ.filter (fun r : Fin n => σ r = r) = Tᶜ ↔
        (∀ r, r ∉ T → σ r = r) ∧ (∀ r, r ∈ T → σ r ≠ r) := by
      rw [Finset.ext_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      exact ⟨fun h => ⟨fun r hr => (h r).2 hr, fun r hr hsr => (h r).1 hsr hr⟩,
        fun ⟨h1, h2⟩ r => ⟨fun hsr hr => h2 r hr hsr, h1 r⟩⟩
    split_ifs with h1 h2 h2
    · congr 2
      refine Finset.ext fun r => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hne => by_contra fun hr => hne (h2.1 r hr), h2.2 r⟩
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rfl
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

private theorem isAlgebraic_of_mem_intermediateField {E : Type*} [Field E] [Algebra K E]
    {F₀ : IntermediateField K E} {x : E} (hx : x ∈ F₀) : IsAlgebraic F₀ x :=
  ⟨Polynomial.X - Polynomial.C ⟨x, hx⟩, Polynomial.X_sub_C_ne_zero _, by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, IntermediateField.algebraMap_apply,
      sub_self]⟩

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
      refine isAlgebraic_of_mem_intermediateField ?_
      rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K (MvPolynomial Y K) E]
      exact F₀.algebraMap_mem c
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
  have hz_eq :
      z = algebraMap (MvPolynomial Y K) E p * (algebraMap (MvPolynomial Y K) E q.val)⁻¹ := by
    rw [← hz, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
  rw [hz_eq]
  exact (hpoly p).mul (hpoly q.val).inv

private theorem perm_mem_of_fix_compl {α : Type*} {S : Finset α}
    {σ : Equiv.Perm α} (hfix : ∀ r ∉ S, σ r = r) (hder : ∀ r ∈ S, σ r ≠ r)
    {r : α} (hr : r ∈ S) : σ r ∈ S :=
  by_contra fun hnot => hder r hr (σ.injective (hfix (σ r) hnot))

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
    · subst hra
      have hmem := perm_mem_of_fix_compl hfix hder (by simp : r ∈ ({r, b} : Finset (Fin n)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [Equiv.swap_apply_left, hmem.resolve_left (hder r (by simp))]
    · by_cases hrb : r = b
      · subst hrb
        have hmem := perm_mem_of_fix_compl hfix hder (by simp : r ∈ ({a, r} : Finset (Fin n)))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rw [Equiv.swap_apply_right, hmem.resolve_right (hder r (by simp))]
      · rw [hfix r (by simp [hra, hrb]), Equiv.swap_apply_of_ne_of_ne hra hrb]
  · rintro rfl
    refine ⟨fun r hr => Equiv.swap_apply_of_ne_of_ne (fun h => hr (by simp [h]))
        (fun h => hr (by simp [h])), fun r hr => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [hab, hab.symm]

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
      (∀ r ∈ ({x, y, z} : Finset (Fin n)), (Equiv.swap x y * Equiv.swap y z) r ≠ r) :=
    fun {x y z} hxy hxz hyz =>
      ⟨fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [Equiv.swap_apply_of_ne_of_ne hr.2.1 hr.2.2,
          Equiv.swap_apply_of_ne_of_ne hr.1 hr.2.1],
      fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · simp [Equiv.swap_apply_of_ne_of_ne hxy hxz, hxy.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm, hyz.symm]
        · simp [hxz]⟩
  have heq_cyc : ∀ {x y z : Fin n} (σ : Equiv.Perm (Fin n)), x ≠ y → x ≠ z → y ≠ z →
      (∀ r ∉ ({x, y, z} : Finset (Fin n)), σ r = r) →
      (∀ r ∈ ({x, y, z} : Finset (Fin n)), σ r ≠ r) →
      σ x = y → σ = Equiv.swap x y * Equiv.swap y z := fun {x y z} σ hxy hxz hyz hfix hder hσx => by
    have hσz : σ z = x := by
      have hz := perm_mem_of_fix_compl hfix hder (by simp : z ∈ ({x, y, z} : Finset (Fin n)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · exact h
      · exact absurd (σ.injective (h.trans hσx.symm)) hxz.symm
      · exact absurd h (hder z (by simp))
    have hσy : σ y = z := by
      have hy := perm_mem_of_fix_compl hfix hder (by simp : y ∈ ({x, y, z} : Finset (Fin n)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      exact (hy.resolve_left fun hyx => hyz (σ.injective (hyx.trans hσz.symm))).resolve_left
        (hder y (by simp))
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
        · simp [hfix r (by simp [hrx, hry, hrz]),
            Equiv.swap_apply_of_ne_of_ne hrx hry, Equiv.swap_apply_of_ne_of_ne hry hrz]
  have hset : ({a, c, b} : Finset (Fin n)) = {a, b, c} := by
    ext r
    simp [or_comm]
  ext σ
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hfix, hder⟩
    have hmem := perm_mem_of_fix_compl hfix hder (by simp : a ∈ ({a, b, c} : Finset (Fin n)))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem.resolve_left (hder a (by simp)) with hab' | hac'
    · exact Or.inl (heq_cyc σ hab hac hbc hfix hder hab')
    · exact Or.inr (heq_cyc σ hac hab hbc.symm (by simpa [hset] using hfix)
        (by simpa [hset] using hder) hac')
  · rintro (rfl | rfl)
    · exact hcyc hab hac hbc
    · simpa [hset] using hcyc hac hab hbc.symm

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

/-- Any formula computing `weightedMatrixPoly K n χ` (`n ≥ 1`) reads at least one main-diagonal
variable, since the `∏_r X_{r, r}` monomial has nonzero coefficient `χ 1 = 1`. -/
private theorem leafSizeIn_cyclicDiag_pos {n : ℕ} [NeZero n] (χ : Equiv.Perm (Fin n) →* K)
    {F : Formula (arithSignature K) (n * n)}
    (hF : F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
      weightedMatrixPoly K n χ) :
    0 < F.leafSizeIn (cyclicDiag n 0) := by
  classical
  by_contra h0
  obtain ⟨b, hb⟩ := kalorkoti_eval_const_of_leafSizeIn_eq_zero (cyclicDiag n 0) (specOffDiagEnv K n)
    F (Nat.eq_zero_of_not_pos h0)
  have hcoeff := coeff_diagComplMon_weightedMatrixPoly (K := K) n χ ∅
  rw [← hF, eval_splitAssign_eq_aeval, hb, coeff_C] at hcoeff
  have hmon_ne : diagComplMon n ∅ ≠ 0 := fun hzero => by
    have hval := congrArg (fun f => f (diagEntry n 0)) hzero
    rw [diagComplMon, finsupp_sum_single_apply_inj _ (diagEntry_injective n)] at hval
    simp at hval
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (∀ r, r ∉ (∅ : Finset (Fin n)) → σ r = r) ∧ (∀ r, r ∈ (∅ : Finset (Fin n)) → σ r ≠ r)) =
      {1} := by
    ext σ
    simp [Equiv.ext_iff]
  simp only [hmon_ne.symm, ↓reduceIte, hfilt, Finset.sum_singleton, Finset.prod_empty, mul_one,
    map_one] at hcoeff
  exact zero_ne_one hcoeff

/-- Core main-diagonal lower bound for `n ≥ 3`: `(n - 1)² ≤ 2 * F.leafSizeIn (cyclicDiag n 0)`. -/
private theorem kalorkoti_mainDiag_ge {n : ℕ} [NeZero n] (_hn : 3 ≤ n)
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
  obtain ⟨G, hGcard, hGmem⟩ :=
    kalorkoti_exists_generators (E := E) V₀ env (leafSizeIn_cyclicDiag_pos χ hF)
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
    have hne : algebraMap K E (χ (Equiv.swap a b)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K E).injective).mpr (hχ_ne _)
    simpa [mul_assoc, inv_mul_cancel_left₀ hne] using
      mul_mem (inv_mem (F₀.algebraMap_mem (χ (Equiv.swap a b)))) hm
  have hcol0 (r : Fin n) (hr0 : r ≠ 0) : env (finProdFinEquiv (r, 0)) ∈ F₀ := by
    simpa only [env, specOffDiagEnv_row0 K n hr0, one_mul] using hpair_mem 0 r hr0.symm
  have htriple_mem (i j : Fin n) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j) :
      env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, 0)) +
        env (finProdFinEquiv (j, i)) * env (finProdFinEquiv (i, 0)) ∈ F₀ := by
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap 0 i * Equiv.swap i j
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap 0 j * Equiv.swap j i
    have hσ₁0 : σ₁ 0 = i := by simp [σ₁, Equiv.swap_apply_of_ne_of_ne hi0.symm hj0.symm]
    have hσ₂0 : σ₂ 0 = j := by simp [σ₂, Equiv.swap_apply_of_ne_of_ne hj0.symm hi0.symm]
    have hne12 : σ₁ ≠ σ₂ := fun h => hij (by simpa [hσ₁0, hσ₂0] using congrArg (fun f => f 0) h)
    have hm := hcoeff_mem {0, i, j}
    rw [filter_perm_triple hi0.symm hj0.symm hij, Finset.sum_pair hne12,
      hχ_three 0 i j hi0.symm hj0.symm hij, hχ_three 0 j i hj0.symm hi0.symm hij.symm,
      map_one, one_mul, one_mul] at hm
    have h0_not : (0 : Fin n) ∉ ({i, j} : Finset (Fin n)) := by simp [hi0.symm, hj0.symm]
    rw [Finset.prod_insert h0_not, Finset.prod_pair hij,
      Finset.prod_insert h0_not, Finset.prod_pair hij, hσ₁0, hσ₂0,
      show σ₁ i = j by simp [σ₁, Equiv.swap_apply_of_ne_of_ne hj0 hij.symm],
      show σ₁ j = 0 by simp [σ₁],
      show σ₂ j = i by simp [σ₂, Equiv.swap_apply_of_ne_of_ne hi0 hij],
      show σ₂ i = 0 by simp [σ₂]] at hm
    simpa only [env, specOffDiagEnv_row0 K n hi0, specOffDiagEnv_row0 K n hj0, one_mul, mul_one,
      mul_comm] using hm
  have hX_alg : ∀ y : FreeOffDiag n,
      IsAlgebraic F₀ (algebraMap (MvPolynomial (FreeOffDiag n) K) E (X y)) := by
    rintro ⟨⟨i, j⟩, hij, hi0⟩
    dsimp only at hij hi0
    by_cases hj0 : j = 0
    · subst hj0
      exact isAlgebraic_of_mem_intermediateField (specOffDiagEnv_free K n hij hi0 ▸ hcol0 i hi0)
    · set u : E := env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, 0))
      set v : E := env (finProdFinEquiv (j, i)) * env (finProdFinEquiv (i, 0))
      have hprod_mem : u * v ∈ F₀ := by
        rw [show u * v = (env (finProdFinEquiv (i, j)) * env (finProdFinEquiv (j, i))) *
            (env (finProdFinEquiv (i, 0)) * env (finProdFinEquiv (j, 0))) by ring]
        exact mul_mem (hpair_mem i j hij) (mul_mem (hcol0 i hi0) (hcol0 j hj0))
      have hu_alg : IsAlgebraic F₀ u :=
        ⟨Polynomial.X ^ 2 - Polynomial.C ⟨u + v, htriple_mem i j hi0 hj0 hij⟩ * Polynomial.X +
            Polynomial.C ⟨u * v, hprod_mem⟩,
          fun hzero => by simpa [Polynomial.coeff_X_pow] using congrArg (fun p => p.coeff 2) hzero,
          by
            simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
              IntermediateField.algebraMap_apply]
            ring⟩
      have hxj0_ne : env (finProdFinEquiv (j, 0)) ≠ 0 := by
        rw [show env (finProdFinEquiv (j, 0)) =
            algebraMap (MvPolynomial (FreeOffDiag n) K) E (X ⟨(j, 0), hj0, hj0⟩) from
          specOffDiagEnv_free K n hj0 hj0]
        exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (FreeOffDiag n) K) E)).mpr
          (MvPolynomial.X_ne_zero _)
      rw [← specOffDiagEnv_free K n hij hi0]
      change IsAlgebraic F₀ (env (finProdFinEquiv (i, j)))
      rw [show env (finProdFinEquiv (i, j)) = u * (env (finProdFinEquiv (j, 0)))⁻¹ by
        simp [u, mul_assoc, mul_inv_cancel₀ hxj0_ne]]
      exact hu_alg.mul (isAlgebraic_of_mem_intermediateField (inv_mem (hcol0 j hj0)))
  have hE_alg_G : Algebra.IsAlgebraic (Algebra.adjoin K (G : Set E)) E :=
    isAlgebraic_adjoin_of_intermediateField (G : Set E) (isAlgebraic_fractionRing_of_X F₀ hX_alg)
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
    have h12 := hY_indep.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr
      (by simpa [Cardinal.mk_coe_finset] using
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K (G : Set E)))
    rw [Cardinal.mk_fintype, card_freeOffDiag, Cardinal.lift_natCast, Cardinal.lift_natCast] at h12
    exact Nat.cast_le.mp h12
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
  have hχ_ne (σ : Equiv.Perm (Fin n)) : χ σ ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by rw [← map_mul, mul_inv_cancel, map_one])
  have hχ_three (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      χ (Equiv.swap a b * Equiv.swap b c) = 1 := by
    have hconj : Equiv.swap a c * Equiv.swap a b * Equiv.swap a c = Equiv.swap b c := by
      ext x
      by_cases hxa : x = a
      · subst hxa
        simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne hab hac]
      · by_cases hxb : x = b
        · subst hxb
          simp [Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
        · by_cases hxc : x = c
          · subst hxc
            simp [Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
          · simp [Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
              Equiv.swap_apply_of_ne_of_ne hxb hxc]
    have hsq (u v : Fin n) : χ (Equiv.swap u v) * χ (Equiv.swap u v) = 1 := by
      rw [← map_mul, Equiv.swap_mul_self, map_one]
    have heq : χ (Equiv.swap b c) = χ (Equiv.swap a b) := by
      rw [← hconj, map_mul, map_mul, mul_right_comm, hsq a c, one_mul]
    rw [map_mul, heq, hsq a b]
  by_cases hn3 : 3 ≤ n
  · have : NeZero n := ⟨by omega⟩
    have hdiag (c : Fin n) : (n - 1) ^ 2 ≤ 2 * F.leafSizeIn (cyclicDiag n c) := by
      let F' : Formula (arithSignature K) (n * n) :=
        Formula.gate₂ .mul rfl
          (Formula.gate (.const (χ (Equiv.addRight (-c)))) Fin.elim0)
          (F.rename (colShiftEquiv n (-c)))
      have hF'eval : F'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
          weightedMatrixPoly K n χ := by
        change C (χ (Equiv.addRight (-c))) *
            (F.rename (colShiftEquiv n (-c))).eval
              (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X = _
        have hren : ∀ G : Formula (arithSignature K) (n * n),
            (G.rename (colShiftEquiv n (-c))).eval
              (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X =
            rename (colShiftEquiv n (-c))
              (G.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin (n * n)) K)) X) := by
          intro G
          rw [map_eval_arithFormula (R := MvPolynomial (Fin (n * n)) K)]
          induction G with
          | input i => simp [Formula.rename, Formula.eval]
          | gate op args ih =>
            cases op with
            | const a => rfl
            | add =>
              change (args 0 |>.rename _).eval _ X + (args 1 |>.rename _).eval _ X = _
              rw [ih 0, ih 1]
              rfl
            | mul =>
              change (args 0 |>.rename _).eval _ X * (args 1 |>.rename _).eval _ X = _
              rw [ih 0, ih 1]
              rfl
        have hadd_inv : Equiv.addRight (-c) * Equiv.addRight c = 1 := by
          ext j
          simp
        rw [hren F, hF, ← weightedMatrixPoly, rename_weightedMatrixPoly_colShift, ← mul_assoc,
          ← map_mul, ← map_mul, hadd_inv, map_one, map_one, one_mul]
      have hF'leaf : F'.leafSizeIn (cyclicDiag n 0) = F.leafSizeIn (cyclicDiag n c) := by
        simp [F', Formula.gate₂, Formula.leafSizeIn_gate, Fin.sum_univ_two,
          leafSizeIn_rename_colShift]
      exact hF'leaf ▸ kalorkoti_mainDiag_ge hn3 χ hχ_ne hχ_three hF'eval
    calc n * (n - 1) ^ 2
        = ∑ _c : Fin n, (n - 1) ^ 2 := by simp
      _ ≤ ∑ c : Fin n, 2 * F.leafSizeIn (cyclicDiag n c) := Finset.sum_le_sum fun c _ => hdiag c
      _ = 2 * ∑ c : Fin n, F.leafSizeIn (cyclicDiag n c) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * F.leafSize :=
          Nat.mul_le_mul_left 2 (F.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_cyclicDiag n))
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · simp
    · simp
    · have hpos := leafSizeIn_cyclicDiag_pos χ hF
      have hle : F.leafSizeIn (cyclicDiag 2 0) ≤ F.leafSize :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 2))).trans
          (F.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_cyclicDiag 2))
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
