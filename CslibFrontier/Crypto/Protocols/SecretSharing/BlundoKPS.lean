/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate
public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Independence
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Symmetric Bivariate Key Predistribution Scheme (Intermediate Step)

This module formalizes the algebraic and exact-`PMF` core of the non-interactive `2`-party
symmetric bivariate polynomial key predistribution scheme (`KPS`) following Blom (EUROCRYPT 1984)
and Blundo, De Santis, Herzberg, Kutten, Vaccaro, and Yung (CRYPTO 1992 / *Information and
Computation* 1998) over a finite field `F` (such as `ZMod q` for prime `q`):

* A trusted dealer samples a uniform symmetric bivariate polynomial `A : Shamir.SymBivarPoly F t`
  of coordinatewise degree at most `t`, determined by `(t + 1) * (t + 2) / 2` independent
  coefficients in the upper triangle `UpperIdx t` (`card_upperIdx`, `symBivarEquivUpper`, the
  dealer master-polynomial dimension).
* Each party with identity `x : F` stores only the univariate row polynomial
  `A.rowPoly x : Polynomial F` of degree at most `t`, consisting of `t + 1` field coefficients
  (`Shamir.SymBivarPoly.coeff_rowPoly`, `Shamir.SymBivarPoly.degree_rowPoly_lt`, the per-party
  share storage).
* Any two parties `x, y : F` non-interactively derive the identical pairwise key
  `A.eval x y = A.eval y x` (`Shamir.SymBivarPoly.eval_symm`).
* **Exact `PMF` `t`-coalition secrecy (`coalition_indepUniform`)**: for any coalition `C` of at
  most `t` parties, injective party identifiers `α`, and any pair `u, v ∉ C`, the pairwise key
  `A.eval (α u) (α v)` is uniformly distributed over `F` and statistically independent of the
  coalition's entire key-polynomial tuple `fun w : C => A.rowPoly (α w)` (via a symmetric
  `Shamir.SymBivarPoly.rankOne` vanishing-polynomial shift and
  `Cslib.Probability.PMF.IndepUniform.of_shift`).
  Consequently, any coalition guessing strategy succeeds with probability exactly `1 / |F|`
  (`toOuterMeasure_coalition_guess`).
* **Lagrange collusion recovery (`collusionRecover_pairKey`)**: any `t + 1` parties `T` can
  combine `{A.eval (α w) (α v) : w ∈ T}` via Lagrange interpolation to uniquely recover
  `A.eval (α u) (α v)` for every party `u` (even `u, v ∉ T`).

## Scope

This module isolates the algebraic and exact-`PMF` core of the `2`-party symmetric bivariate `KPS`
(after Blom, EUROCRYPT 1984, and Blundo et al., CRYPTO 1992 / *Information and Computation* 1998)
as an intermediate formalization step without claiming primary-source BibTeX keys, page/theorem
locators, or `register_result` entries. It reuses `Shamir.SymBivarPoly`, its row polynomials
`rowPoly`, symmetric evaluation `eval` (`eval_symm`), and `rankOne` shifts from
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate`, and adds dealer master-polynomial
dimension (`card_upperIdx = (t + 1) * (t + 2) / 2` coefficients in `UpperIdx t` via
`symBivarEquivUpper`), exact-`PMF` `t`-coalition secrecy, and `(t + 1)`-collusion Lagrange
interpolation. Here `t` denotes coalition resilience (`k` in Blundo et al.), and conference
size is fixed to `2` (`1` pairwise key per pair, vs. `t` in Blundo et al.). Blundo et al.'s
information-theoretic per-user storage entropy lower bound (`H(U_i) ≥ (t + 1) H(K)` for 2-party
`KPS`, and `C(k + t - 1, t - 1) H(K)` in general), general `m`-party conference keys (`m`-variate
symmetric polynomials), and interactive / dynamic rekeying extensions are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.UpperIdx`: upper-triangular index pairs
  `(row, col)` with `row ≤ col` in `Fin (t + 1) × Fin (t + 1)`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.symBivarEquivUpper`: equivalence between
  `Shamir.SymBivarPoly F t` and `UpperIdx t → F`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.collusionRecover`: computable Lagrange
  interpolation recovery map for a `(t + 1)`-collusion.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.card_upperIdx`: `Fintype.card (UpperIdx t)` is
  `(t + 1) * (t + 2) / 2`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.coalition_indepUniform`: exact `PMF`
  `t`-coalition conditional independence and uniformity of `A.eval (α u) (α v)`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.toOuterMeasure_coalition_guess`: any coalition
  guessing strategy succeeds with probability `(|F| : ℝ≥0∞)⁻¹`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.collusionRecover_pairKey`,
  `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.pairKey_eq_of_eqOn_collusion`: tightness of
  the threshold `t` via `(t + 1)`-collusion Lagrange recovery and uniqueness.

## References

* Blom, R. "An optimal class of symmetric key generation systems." EUROCRYPT 1984.
* Blundo, C., De Santis, A., Herzberg, A., Kutten, S., Vaccaro, U., and Yung, M.
  "Perfectly secure key distribution for dynamic conferences." CRYPTO 1992; *Information and
  Computation*, 1998. (Background references only; no primary-source theorem/page locators or BibTeX
  keys are claimed.)
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.BlundoKPS

open Cslib.Probability
open Shamir (SymBivarPoly)
open scoped ENNReal

section IndexAndBivar

/-- Upper-triangular coordinate pair `(row, col)` with `row ≤ col` in `Fin (t + 1)`. -/
@[ext]
structure UpperIdx (t : ℕ) where
  /-- Row coordinate. -/
  row : Fin (t + 1)
  /-- Column coordinate. -/
  col : Fin (t + 1)
  /-- Upper-triangular invariant `row ≤ col`. -/
  le : row ≤ col

/-- Handwritten `DecidableEq` on `UpperIdx` so `decide` evaluates transparently. -/
instance instDecidableEqUpperIdx {t : ℕ} : DecidableEq (UpperIdx t)
  | ⟨r₁, c₁, h₁⟩, ⟨r₂, c₂, h₂⟩ =>
    if hr : r₁ = r₂ then
      if hc : c₁ = c₂ then isTrue (by cases hr; cases hc; rfl)
      else isFalse (fun h => hc (congrArg UpperIdx.col h))
    else isFalse (fun h => hr (congrArg UpperIdx.row h))

instance instFintypeUpperIdx {t : ℕ} : Fintype (UpperIdx t) :=
  Fintype.ofEquiv (Σ i : Fin (t + 1), Fin (t + 1 - i.val))
    { toFun := fun ⟨i, j⟩ =>
        { row := i
          col := ⟨i.val + j.val, by omega⟩
          le := Fin.mk_le_mk.mpr (Nat.le_add_right _ _) }
      invFun := fun u => ⟨u.row, ⟨u.col.val - u.row.val,
        Nat.sub_lt_sub_right u.le u.col.isLt⟩⟩
      left_inv := fun ⟨i, j⟩ => by ext <;> simp
      right_inv := fun u => by
        ext
        · rfl
        · exact Nat.add_sub_cancel' u.le }

/-- There are `(t + 1) * (t + 2) / 2` independent coefficients in the upper triangle
`UpperIdx t`. -/
theorem card_upperIdx (t : ℕ) :
    Fintype.card (UpperIdx t) = (t + 1) * (t + 2) / 2 := by
  rw [show Fintype.card (UpperIdx t) = Fintype.card (Σ i : Fin (t + 1), Fin (t + 1 - i.val))
        from Finset.card_map _,
    Fintype.card_sigma,
    Finset.sum_congr rfl (fun i _ => Fintype.card_fin _), Fin.sum_univ_eq_sum_range]
  have hflip :
      ∑ k ∈ Finset.range (t + 1), (t + 1 - k) = ∑ k ∈ Finset.range (t + 1), (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => k + 1) (t + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    omega
  rw [hflip, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    Finset.sum_range_id, Nat.add_sub_cancel,
    show (t + 1) * (t + 2) = (t + 1) * t + 2 * (t + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide)]

/-- Equivalence between symmetric coefficient matrices `SymBivarPoly F t` and upper-triangular
coefficient tables `UpperIdx t → F`. -/
@[expose] def symBivarEquivUpper (F : Type*) (t : ℕ) :
    SymBivarPoly F t ≃ (UpperIdx t → F) where
  toFun A u := A.coeff u.row u.col
  invFun f :=
    { coeff := fun i j =>
        if h : i ≤ j then f ⟨i, j, h⟩
        else f ⟨j, i, le_of_not_ge h⟩
      symm := fun i j => by
        by_cases h : i ≤ j
        · by_cases hji : j ≤ i
          · have heq : i = j := le_antisymm h hji
            subst heq
            simp
          · simp [h, hji]
        · have hji : j ≤ i := le_of_not_ge h
          simp [h, hji] }
  left_inv A := by
    ext i j
    by_cases h : i ≤ j
    · simp [h]
    · simp [h, A.symm i j]
  right_inv f := by
    funext u
    simp [u.le]

end IndexAndBivar

section CoalitionSecrecy

/-- **Exact `PMF` `t`-coalition secrecy (intermediate step)**: for any coalition `C` of size
`C.card ≤ t`, injective party identifiers `α : Fin n → F`, and any `u, v ∉ C`, under a uniformly
random symmetric bivariate polynomial `A : SymBivarPoly F t`, the pairwise key `A.eval (α u) (α v)`
is uniformly distributed over `F` and statistically independent of the coalition's entire joint key
view `fun w : C => A.rowPoly (α w.val)`. -/
theorem coalition_indepUniform {F : Type*} [Field F] [Fintype F] {n t : ℕ}
    (C : Finset (Fin n)) (hC : C.card ≤ t) (α : Fin n → F) (hα : Function.Injective α)
    {u v : Fin n} (hu : u ∉ C) (hv : v ∉ C) :
    PMF.IndepUniform (PMF.uniformOfFintype (SymBivarPoly F t))
      (fun A (w : C) => A.rowPoly (α w.val)) (fun A => A.eval (α u) (α v)) := by
  let p := Lagrange.nodal C α
  have hp : p.natDegree ≤ t := Lagrange.natDegree_nodal.le.trans hC
  have hnz : p.eval (α u) * p.eval (α v) ≠ 0 :=
    mul_ne_zero
      (Lagrange.eval_nodal_not_at_node fun w hw h => hu (hα h ▸ hw))
      (Lagrange.eval_nodal_not_at_node fun w hw h => hv (hα h ▸ hw))
  let S : SymBivarPoly F t := (p.eval (α u) * p.eval (α v))⁻¹ • SymBivarPoly.rankOne p
  refine PMF.IndepUniform.of_shift (fun c => c • S) ?_ ?_
  · intro A c
    funext w
    rw [SymBivarPoly.rowPoly_add, SymBivarPoly.rowPoly_smul, SymBivarPoly.rowPoly_smul,
      SymBivarPoly.rowPoly_rankOne hp, Lagrange.eval_nodal_at_node w.property,
      zero_smul, smul_zero, smul_zero, add_zero]
  · intro A c
    rw [SymBivarPoly.eval_add, SymBivarPoly.eval_smul, SymBivarPoly.eval_smul,
      SymBivarPoly.eval_rankOne hp, inv_mul_cancel₀ hnz, mul_one]

/-- **Adversary key-guessing bound (intermediate step)**: no matter what deterministic strategy
`guess : (C → Polynomial F) → F` a `t`-coalition `C` applies to its joint key polynomials,
the exact probability that `guess` predicts `A.eval (α u) (α v)` (`u, v ∉ C`) is
`(|F| : ℝ≥0∞)⁻¹`. -/
theorem toOuterMeasure_coalition_guess {F : Type*} [Field F] [Fintype F] {n t : ℕ}
    (C : Finset (Fin n)) (hC : C.card ≤ t) (α : Fin n → F) (hα : Function.Injective α)
    {u v : Fin n} (hu : u ∉ C) (hv : v ∉ C) (guess : (C → Polynomial F) → F) :
    (PMF.uniformOfFintype (SymBivarPoly F t)).toOuterMeasure
        {A | guess (fun w : C => A.rowPoly (α w.val)) = A.eval (α u) (α v)} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let E : Set ((C → Polynomial F) × F) := {p | match p with | (view, key) => guess view = key}
  have hpre :
      {A : SymBivarPoly F t | guess (fun w : C => A.rowPoly (α w.val)) = A.eval (α u) (α v)} =
        (fun A => (fun w : C => A.rowPoly (α w.val), A.eval (α u) (α v))) ⁻¹' E := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply,
    (coalition_indepUniform C hC α hα hu hv).map_pair_eq, PMF.toOuterMeasure_bind_apply]
  have hinner (view : C → Polynomial F) :
      ((PMF.uniformOfFintype F).map (view, ·)).toOuterMeasure E =
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_map_apply]
    have hpreE : ((view, ·) ⁻¹' E) = ({guess view} : Set F) := by
      ext k
      simp [E, eq_comm]
    rw [hpreE, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end CoalitionSecrecy

section CollusionAttack

variable {F ι : Type*} [Field F]

/-- Computable Lagrange interpolation recovery of `A.eval x (α v)` from a coalition `T`'s
pairwise keys `{A.eval (α w) (α v) : w ∈ T}`. -/
@[expose] def collusionRecover [DecidableEq ι] (T : Finset ι) (α : ι → F) (x : F)
    (shares : T → F) : F :=
  ∑ w ∈ T.attach, (∏ j ∈ T.erase w.val, (x - α j) / (α w.val - α j)) * shares w

/-- **Lagrange `(t + 1)`-collusion recovery (intermediate step)**: any coalition `T` of at least
`t + 1` parties with distinct identifiers on `T` can interpolate `{A.eval (α w) (α v) : w ∈ T}`
to recover `A.eval (α u) (α v)` for every `u, v : ι` (even when `u, v ∉ T`). -/
theorem collusionRecover_pairKey [DecidableEq ι] {t : ℕ} (A : SymBivarPoly F t) (T : Finset ι)
    (hT : t + 1 ≤ T.card) (α : ι → F) (hα : Set.InjOn α T) (u v : ι) :
    collusionRecover T α (α u) (fun w => A.eval (α w.val) (α v)) =
      A.eval (α u) (α v) := by
  have hdeg : (A.rowPoly (α v)).degree < (T.card : WithBot ℕ) :=
    lt_of_lt_of_le (A.degree_rowPoly_lt (α v)) (by exact_mod_cast hT)
  have hsum :
      collusionRecover T α (α u) (fun w => A.eval (α w.val) (α v)) =
        ∑ w ∈ T, (Lagrange.basis T α w).eval (α u) * (A.rowPoly (α v)).eval (α w) := by
    rw [collusionRecover, Finset.sum_attach T
      (fun w => (∏ j ∈ T.erase w, (α u - α j) / (α w - α j)) * A.eval (α w) (α v))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Lagrange.eval_basis, A.eval_symm (α w) (α v), A.eval_rowPoly]
  rw [hsum, ← Lagrange.eval_eq_sum_eval_basis_mul_eval hα hdeg (α u), A.eval_rowPoly,
    A.eval_symm]

/-- **Uniqueness under `(t + 1)`-collusion (intermediate step)**: if two symmetric degree-`≤ t`
KPS matrices agree on all pairs `{(w, v) | w ∈ T}` for `t + 1 ≤ T.card` and injective `α` on `T`,
they yield the exact same pairwise key `A.eval (α u) (α v) = B.eval (α u) (α v)` for every party
`u`. -/
theorem pairKey_eq_of_eqOn_collusion {t : ℕ} {A B : SymBivarPoly F t} (T : Finset ι)
    (hT : t + 1 ≤ T.card) (α : ι → F) (hα : Set.InjOn α T) {v : ι}
    (hAgree : ∀ w ∈ T, A.eval (α w) (α v) = B.eval (α w) (α v)) (u : ι) :
    A.eval (α u) (α v) = B.eval (α u) (α v) := by
  classical
  rw [← collusionRecover_pairKey A T hT α hα u v,
      ← collusionRecover_pairKey B T hT α hα u v]
  congr 1
  funext w
  exact hAgree w.val w.property

end CollusionAttack

end Cslib.Crypto.Protocols.SecretSharing.BlundoKPS
