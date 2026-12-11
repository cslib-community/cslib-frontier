/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Reed–Solomon Lagrange-Weight Dual Characterization

Provides the Lagrange barycentric-weight orthogonality characterization of canonical
`Cslib.Code.reedSolomon α k` codewords [ReedSolomon1960],
[BenSassonCarmonIshaiKoppartySaraf2020]:

1. `lagrange_basis_topCoeff`: top coefficient of the `i`-th Lagrange basis polynomial on an
   injective `N`-point node set equals the barycentric weight `(∏_{j ≠ i} (α i - α j))⁻¹`.
2. `poly_topCoeff_eq_sum_eval_weight`: for any polynomial `Q` of degree `< N`, `Q.coeff (N - 1)`
   equals the barycentric-weighted evaluation sum `∑ i, Q.eval (α i) * w i`.
3. `mem_reedSolomon_iff_orthog`: `c ∈ reedSolomon α k` iff `∑ i, c i * w i * (α i)^m = 0` for all
   `m < N - k`.

## Main results

* `Cslib.Code.LinearCodeIOPP.mem_reedSolomon_iff_orthog`: Lagrange-weight orthogonality
  characterization of `Cslib.Code.reedSolomon α k`.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Leading (`N - 1`)-th coefficient of the `i`-th Lagrange basis polynomial on `Fin N` equals the
barycentric weight `(∏ j ≠ i, (α i - α j))⁻¹`. -/
private lemma lagrange_basis_topCoeff {F : Type*} [Field F] {N : ℕ} (α : Fin N → F) (i : Fin N) :
    (Lagrange.basis (Finset.univ : Finset (Fin N)) α i).coeff (N - 1) =
      (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ := by
  have hprod_monic :
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (α j))
  have hprod_deg :
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))).natDegree = N - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (α j))]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hbasis_eq : Lagrange.basis (Finset.univ : Finset (Fin N)) α i =
      Polynomial.C (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j)) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor]
    have hC_inv : Polynomial.C (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ =
        ∏ j ∈ Finset.univ.erase i, Polynomial.C (α i - α j)⁻¹ := by
      rw [← Finset.prod_inv_distrib, map_prod]
    rw [hC_inv, ← Finset.prod_mul_distrib]
  rw [hbasis_eq, Polynomial.coeff_C_mul, ← hprod_deg, hprod_monic.coeff_natDegree, mul_one]

/-- For any polynomial `Q` of degree `< N` and injective nodes `α : Fin N → F`, the `(N - 1)`-th
coefficient of `Q` equals the barycentric-weighted evaluation sum `∑ i, Q.eval (α i) * w i`. -/
private lemma poly_topCoeff_eq_sum_eval_weight {F : Type*} [Field F] {N : ℕ}
    {α : Fin N → F} (hα : Function.Injective α) {Q : Polynomial F} (hQ : Q.degree < N) :
    Q.coeff (N - 1) =
      ∑ i : Fin N, Q.eval (α i) * (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ := by
  have hQ' : Q.degree < (Finset.univ : Finset (Fin N)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hQ
  have hinterp :=
    Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin N))) (v := α) hα.injOn hQ'
  conv_lhs => rw [hinterp, Lagrange.interpolate_apply]
  rw [poly_finset_sum_coeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.coeff_C_mul, lagrange_basis_topCoeff α i]

/-- Leading-coefficient orthogonality characterization of canonical `Cslib.Code.reedSolomon α k`:
for injective `α : Fin N → F` and `k ≤ N`, a word `c : Fin N → F` lies in `reedSolomon α k` iff
`∑ i, c i * w i * (α i)^m = 0` for all `m < N - k`, where `w i = (∏_{j ≠ i} (α i - α j))⁻¹` are
the Lagrange barycentric weights. -/
theorem mem_reedSolomon_iff_orthog {F : Type*} [Field F]
    {N k : ℕ} (hk : k ≤ N) {α : Fin N → F} (hα : Function.Injective α) (c : Fin N → F) :
    let w : Fin N → F := fun i => (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
    c ∈ reedSolomon α k ↔
      ∀ m : Fin (N - k), ∑ i : Fin N, c i * w i * (α i) ^ (m : ℕ) = 0 := by
  intro w
  constructor
  · intro hc m
    rcases mem_reedSolomon.mp hc with ⟨p, hpdeg, hpc⟩
    set Q : Polynomial F := p * Polynomial.X ^ (m : ℕ)
    have hQdeg : Q.degree < (N - 1 : ℕ) :=
      lt_of_lt_of_le (degree_mul_X_pow_lt hpdeg)
        (by exact_mod_cast (by omega : k + (m : ℕ) ≤ N - 1))
    have hQdegN : Q.degree < N :=
      lt_of_lt_of_le hQdeg (by exact_mod_cast (by omega : N - 1 ≤ N))
    have htop := poly_topCoeff_eq_sum_eval_weight hα hQdegN
    rw [Polynomial.coeff_eq_zero_of_degree_lt hQdeg] at htop
    symm
    convert htop using 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hpci : p.eval (α i) = c i := congr_fun hpc i
    simp only [Q, w, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hpci]
    ring
  · intro horth
    set P : Polynomial F := Lagrange.interpolate Finset.univ α c
    have hP_eval : (fun i : Fin N => P.eval (α i)) = c :=
      funext (fun i => Lagrange.eval_interpolate_at_node c hα.injOn (Finset.mem_univ i))
    have hP_degN : P.degree < N := by
      have h :=
        Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin N))) (v := α) c hα.injOn
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    have hstep : ∀ s : ℕ, s ≤ N - k → P.degree < (N - s : ℕ) := by
      intro s
      induction s with
      | zero =>
        intro _
        simpa only [Nat.sub_zero] using hP_degN
      | succ s ih =>
        intro hs
        have hprev : P.degree < (N - s : ℕ) := ih (by omega)
        set Q : Polynomial F := P * Polynomial.X ^ s
        have hQdegN : Q.degree < N :=
          lt_of_lt_of_le (degree_mul_X_pow_lt hprev) (by exact_mod_cast (by omega : N - s + s ≤ N))
        have htop_zero : Q.coeff (N - 1) = 0 := by
          rw [poly_topCoeff_eq_sum_eval_weight hα hQdegN]
          convert horth ⟨s, by omega⟩ using 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hPi : P.eval (α i) = c i := congr_fun hP_eval i
          simp only [Q, w, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hPi]
          ring
        have hPcoeff : P.coeff (N - (s + 1)) = 0 := by
          have h1 : Q.coeff (N - 1) = P.coeff (N - 1 - s) := by
            simp only [Q, Polynomial.coeff_mul_X_pow']
            rw [ite_eq_left (by omega : s ≤ N - 1)]
          rw [show N - (s + 1) = N - 1 - s by omega, ← h1, htop_zero]
        by_cases hP0 : P = 0
        · simp only [hP0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hP0] at hprev ⊢
          have hnat : P.natDegree < N - s := WithBot.coe_lt_coe.mp hprev
          have hne_top : P.natDegree ≠ N - (s + 1) := by
            intro heq
            refine Polynomial.leadingCoeff_ne_zero.mpr hP0 ?_
            rw [Polynomial.leadingCoeff, heq]
            exact hPcoeff
          exact_mod_cast (by omega : P.natDegree < N - (s + 1))
    exact mem_reedSolomon.mpr
      ⟨P, by simpa only [Nat.sub_sub_self hk] using hstep (N - k) le_rfl, hP_eval⟩

end Cslib.Code.LinearCodeIOPP
