/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampWelch
public import CslibFrontier.Foundations.LinearAlgebra.LinearSolve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Computable Berlekamp–Welch Decoder via Elimination and Monic Division

Refines the noncomputable decoder `Cslib.Code.berlekampWelch` in
`CslibFrontier.Foundations.Data.Code.BerlekampWelch` with an executable, `Classical.choose`-free
implementation over any `[Field F] [DecidableEq F]` for `Fin n`-indexed evaluation points:

1. **Key-equation solver**: forms the `n × (2 e + k + 1)` linear system `keyMatrix`
   for `yᵢ E(αᵢ) - Q(αᵢ) = 0` and extracts a monic degree-`e` error locator directly using
   `Cslib.LinearAlgebra.kernelVecAt` pinned at the `X^e` coordinate (`⟨e, _⟩`).
2. **Computable monic polynomial division**: `polyDivMonicBE` divides `Q` by monic `E` in
   big-endian coefficient representation (`polyDivMonicBE_spec`), matching `Polynomial.divByMonic`
   and `Polynomial.modByMonic`.
3. **Executable refinement**: `berlekampWelchCoeffs` returns the normalized big-endian coefficient
   list of the decoded polynomial, `berlekampWelchEval` evaluates it via Horner's rule (`evalBE`),
   and `map_polyOfBE_berlekampWelchCoeffs` proves exact equality with `Cslib.Code.berlekampWelch`
   whenever `α` is injective and `2 * e + k ≤ n`.

No running time is formalized here; every operation is structurally recursive and kernel-reducible.

## Main definitions

* `Cslib.Code.BerlekampWelch.normBE`, `Cslib.Code.BerlekampWelch.polyOfBE`,
  `Cslib.Code.BerlekampWelch.evalBE`, `Cslib.Code.BerlekampWelch.polyDivMonicBE`:
  big-endian polynomial representation, Horner evaluation, and monic long division.
* `Cslib.Code.BerlekampWelch.keyMatrix`: the `n × (2 * e + k + 1)` Berlekamp–Welch linear system.
* `Cslib.Code.berlekampWelchCoeffs`: computable decoder returning big-endian polynomial
  coefficients (`Option (List F)`).
* `Cslib.Code.berlekampWelchEval`: computable codeword decoder (`Option (Fin n → F)`).

## Main results

* `Cslib.Code.BerlekampWelch.evalBE_eq_eval_polyOfBE`: Horner evaluation matches polynomial
  evaluation.
* `Cslib.Code.BerlekampWelch.polyDivMonicBE_spec`: exact Euclidean invariant and remainder
  normalization for `polyDivMonicBE`.
* `Cslib.Code.berlekampWelchCoeffs_spec`: soundness of `berlekampWelchCoeffs` for arbitrary
  received words.
* `Cslib.Code.map_polyOfBE_berlekampWelchCoeffs`: exact refinement
  `(berlekampWelchCoeffs α e k w).map polyOfBE = berlekampWelch α e k w` for injective `α` with
  `2 * e + k ≤ n`.
* `Cslib.Code.berlekampWelchEval_mem_reedSolomon`,
  `Cslib.Code.berlekampWelchEval_eq_some_of_mem_reedSolomon`: soundness and unique-decoding
  completeness of `berlekampWelchEval`.

## References

* [L. R. Welch and E. R. Berlekamp,
  *Error correction for algebraic block codes*][WelchBerlekamp1986],
  US Patent 4,633,470, 1986 (locator not verified).
* [V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
  (locator not verified).
-/

public section

namespace Cslib.Code

open Finset Polynomial Cslib.LinearAlgebra
open scoped Matrix

namespace BerlekampWelch

variable {F : Type*} [Field F]

/-! ### Big-endian polynomial representation, Horner evaluation, and monic division -/

/-- Strip leading zeros of a big-endian polynomial coefficient list `[c_d, ..., c_0]`. -/
@[expose] def normBE [DecidableEq F] : List F → List F
  | [] => []
  | a :: as => if a = 0 then normBE as else a :: as

private theorem normBE_head_ne_zero [DecidableEq F] {l : List F} {a : F} {as : List F}
    (h : normBE l = a :: as) : a ≠ 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rw [normBE] at h
    split_ifs at h with hx
    · exact ih h
    · cases h
      exact hx

private theorem normBE_idem [DecidableEq F] (l : List F) : normBE (normBE l) = normBE l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [normBE]
    split_ifs with ha
    · exact ih
    · rw [normBE, ite_eq_right_iff.mpr fun h => absurd h ha]

private theorem normBE_length_le [DecidableEq F] : ∀ l : List F, (normBE l).length ≤ l.length
  | [] => Nat.le_refl 0
  | _ :: xs => by
    rw [normBE]
    split_ifs
    · exact (normBE_length_le xs).trans (Nat.le_succ _)
    · exact Nat.le_refl _

/-- Polynomial denoted by a big-endian coefficient list `[c_d, ..., c_0]`. -/
@[expose] noncomputable def polyOfBE : List F → F[X]
  | [] => 0
  | a :: as => C a * X ^ as.length + polyOfBE as

/-- Horner evaluation of a big-endian coefficient list `l` at `x`. -/
@[expose] def evalBE (l : List F) (x : F) : F :=
  l.foldl (fun acc c => acc * x + c) 0

private theorem evalBE_foldl_eq (l : List F) (z x : F) :
    l.foldl (fun acc c => acc * x + c) z = z * x ^ l.length + (polyOfBE l).eval x := by
  induction l generalizing z with
  | nil => simp only [List.foldl_nil, List.length_nil, pow_zero, mul_one, polyOfBE, eval_zero,
      add_zero]
  | cons a as ih =>
    rw [List.foldl_cons, ih (z * x + a)]
    simp only [List.length_cons, polyOfBE, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_succ']
    ring

/-- Horner evaluation matches polynomial evaluation `(polyOfBE l).eval x`. -/
theorem evalBE_eq_eval_polyOfBE (l : List F) (x : F) : evalBE l x = (polyOfBE l).eval x := by
  rw [evalBE, evalBE_foldl_eq, zero_mul, zero_add]

/-- Normalization `normBE` preserves the denoted polynomial `polyOfBE`. -/
theorem polyOfBE_normBE [DecidableEq F] (l : List F) : polyOfBE (normBE l) = polyOfBE l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [normBE]
    split_ifs with h0
    · rw [ih, polyOfBE, h0, map_zero, zero_mul, zero_add]
    · rfl

/-- The degree of `polyOfBE l` is strictly less than `l.length`. -/
theorem polyOfBE_degree_lt_length (l : List F) : (polyOfBE l).degree < (l.length : WithBot ℕ) := by
  induction l with
  | nil =>
    simp only [polyOfBE, degree_zero, List.length_nil, Nat.cast_zero]
    exact WithBot.bot_lt_coe 0
  | cons a as ih =>
    rw [polyOfBE, List.length_cons]
    refine (degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
    · by_cases ha : a = 0
      · subst ha
        simp only [map_zero, zero_mul, degree_zero]
        exact WithBot.bot_lt_coe (as.length + 1)
      · rw [degree_C_mul_X_pow as.length ha]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self as.length)
    · exact ih.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self as.length))

private theorem polyOfBE_cons_degree {a : F} (ha : a ≠ 0) (as : List F) :
    (polyOfBE (a :: as)).degree = as.length := by
  have hlt : (polyOfBE as).degree < (C a * X ^ as.length).degree := by
    rw [degree_C_mul_X_pow as.length ha]
    exact polyOfBE_degree_lt_length as
  rw [polyOfBE, degree_add_eq_left_of_degree_lt hlt, degree_C_mul_X_pow as.length ha]

private theorem normBE_length_le_of_degree_lt [DecidableEq F] (l : List F) {k : ℕ}
    (hdeg : (polyOfBE l).degree < k) : (normBE l).length ≤ k := by
  rw [← polyOfBE_normBE l] at hdeg
  cases hnl : normBE l with
  | nil => simp only [List.length_nil, Nat.zero_le]
  | cons a as =>
    rw [hnl, polyOfBE_cons_degree (normBE_head_ne_zero hnl)] at hdeg
    have hlt : as.length < k := WithBot.coe_lt_coe.mp hdeg
    simp only [List.length_cons]
    omega

private theorem normBE_eq_nil_of_polyOfBE_zero [DecidableEq F] {l : List F}
    (hn : normBE l = l) (hz : polyOfBE l = 0) : l = [] := by
  rw [← hn]
  cases hnl : normBE l with
  | nil => rfl
  | cons u us =>
    have hdeg := polyOfBE_cons_degree (normBE_head_ne_zero hnl) us
    rw [← hnl, polyOfBE_normBE, hz, degree_zero] at hdeg
    cases hdeg

private def subPrefix (c : F) : List F → List F → List F
  | [], ys => ys
  | d :: ds, y :: ys => (y - c * d) :: subPrefix c ds ys
  | _ :: _, [] => []

private theorem subPrefix_length (c : F) :
    ∀ (ds ys : List F), ds.length ≤ ys.length → (subPrefix c ds ys).length = ys.length
  | [], _, _ => rfl
  | _ :: ds, _ :: ys, h => by
    simp only [subPrefix, List.length_cons]
    exact congrArg Nat.succ (subPrefix_length c ds ys (Nat.le_of_succ_le_succ h))

private theorem polyOfBE_subPrefix (c : F) :
    ∀ (ds ys : List F), ds.length ≤ ys.length →
      polyOfBE (subPrefix c ds ys) =
        polyOfBE ys - C c * polyOfBE ds * X ^ (ys.length - ds.length)
  | [], ys, _ => by simp only [subPrefix, polyOfBE, mul_zero, zero_mul, sub_zero]
  | d :: ds, y :: ys, h => by
    have hle : ds.length ≤ ys.length := Nat.le_of_succ_le_succ h
    rw [subPrefix, polyOfBE, polyOfBE, polyOfBE, subPrefix_length c ds ys hle,
      polyOfBE_subPrefix c ds ys hle, List.length_cons, List.length_cons]
    have hx : (X : F[X]) ^ ys.length = X ^ ds.length * X ^ (ys.length - ds.length) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [show ys.length + 1 - (ds.length + 1) = ys.length - ds.length by omega, map_sub, map_mul,
      hx]
    ring

private def polyDivMonicAux [DecidableEq F] (denTail : List F) : ℕ → List F → List F × List F
  | 0, num => ([], normBE num)
  | _ + 1, [] => ([], [])
  | fuel + 1, a :: as =>
    if _h : as.length < denTail.length then
      ([], normBE (a :: as))
    else
      let recRes := polyDivMonicAux denTail fuel (subPrefix a denTail as)
      (a :: recRes.1, recRes.2)

/-- Computable long division of `num` by monic `1 :: denTail` in big-endian representation. -/
def polyDivMonicBE [DecidableEq F] (denTail num : List F) : List F × List F :=
  polyDivMonicAux denTail num.length num

private theorem polyDivMonicAux_spec [DecidableEq F] (denTail : List F) :
    ∀ (fuel : ℕ) (num : List F), num.length ≤ fuel →
      (polyDivMonicAux denTail fuel num).1.length = num.length - denTail.length ∧
      polyOfBE (polyDivMonicAux denTail fuel num).1 * polyOfBE ((1 : F) :: denTail) +
          polyOfBE (polyDivMonicAux denTail fuel num).2 = polyOfBE num ∧
      (polyDivMonicAux denTail fuel num).2.length ≤ denTail.length ∧
      normBE (polyDivMonicAux denTail fuel num).2 = (polyDivMonicAux denTail fuel num).2
  | 0, [], _ => by
    simp only [polyDivMonicAux, normBE, List.length_nil, Nat.zero_sub, polyOfBE, zero_mul,
      add_zero, Nat.zero_le, and_self]
  | 0, _ :: _, hlen => absurd hlen (by simp only [List.length_cons]; omega)
  | fuel + 1, [], _ => by
    simp only [polyDivMonicAux, List.length_nil, Nat.zero_sub, polyOfBE, zero_mul, add_zero,
      Nat.zero_le, normBE, and_self]
  | fuel + 1, a :: as, hlen => by
    by_cases hlt : as.length < denTail.length
    · rw [polyDivMonicAux]
      simp only [hlt, ↓reduceDIte]
      refine ⟨by simp only [List.length_nil, List.length_cons]; omega,
        by simp only [polyOfBE, zero_mul, zero_add, polyOfBE_normBE],
        (normBE_length_le (a :: as)).trans (by simp only [List.length_cons]; omega),
        normBE_idem _⟩
    · have hle : denTail.length ≤ as.length := Nat.not_lt.mp hlt
      rw [polyDivMonicAux]
      simp only [hlt, ↓reduceDIte]
      have hlen_sub : (subPrefix a denTail as).length = as.length :=
        subPrefix_length a denTail as hle
      obtain ⟨hsub_len, hsub_eq, hsub_rem⟩ := polyDivMonicAux_spec denTail fuel
        (subPrefix a denTail as) (by simp only [List.length_cons] at hlen; omega)
      have hpoly_sub := polyOfBE_subPrefix a denTail as hle
      refine ⟨by simp only [List.length_cons, hsub_len, hlen_sub]; omega, ?_, hsub_rem⟩
      simp only [polyOfBE, hsub_len, hlen_sub, map_one, one_mul] at hsub_eq ⊢
      have hx : (X : F[X]) ^ (as.length - denTail.length) * X ^ denTail.length = X ^ as.length := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      linear_combination hsub_eq + hpoly_sub + C a * hx

/-- Division invariant, remainder length bound, and remainder normalization for
`polyDivMonicBE`. -/
theorem polyDivMonicBE_spec [DecidableEq F] (denTail num : List F) :
    (polyDivMonicBE denTail num).1.length = num.length - denTail.length ∧
    polyOfBE (polyDivMonicBE denTail num).1 * polyOfBE ((1 : F) :: denTail) +
        polyOfBE (polyDivMonicBE denTail num).2 = polyOfBE num ∧
    (polyDivMonicBE denTail num).2.length ≤ denTail.length ∧
    normBE (polyDivMonicBE denTail num).2 = (polyDivMonicBE denTail num).2 :=
  polyDivMonicAux_spec denTail num.length num (le_refl _)

private theorem polyOfBE_rev_map {d : ℕ} (c : Fin d → F) :
    polyOfBE ((List.finRange d).reverse.map c) = ∑ j : Fin d, C (c j) * X ^ j.val := by
  induction d with
  | zero => simp only [List.finRange_zero, List.reverse_nil, List.map_nil, polyOfBE,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    rw [List.finRange_succ, List.reverse_cons, List.map_append, List.map_singleton]
    have hpoly_app : ∀ xs ys : List F,
        polyOfBE (xs ++ ys) = polyOfBE xs * X ^ ys.length + polyOfBE ys := by
      intro xs ys
      induction xs with
      | nil => simp only [List.nil_append, polyOfBE, zero_mul, zero_add]
      | cons u us ihu =>
        simp only [List.cons_append, polyOfBE, List.length_append, pow_add, ihu]
        ring
    have heq : (List.map Fin.succ (List.finRange d)).reverse.map c =
        (List.finRange d).reverse.map (fun j : Fin d => c j.succ) := by
      rw [← List.map_reverse, List.map_map]
      rfl
    rw [hpoly_app, heq, ih (fun j : Fin d => c j.succ), List.length_singleton, pow_one, polyOfBE,
      List.length_nil, pow_zero, mul_one, polyOfBE, add_zero, Fin.sum_univ_succ, Finset.sum_mul]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]
    ring

/-! ### Berlekamp–Welch linear system and monic key-equation extraction -/

/-- The `n × (2 * e + k + 1)` Berlekamp–Welch key-equation matrix whose rows encode
`w i * E (α i) - Q (α i) = 0` for `E` of degree `≤ e` and `Q` of degree `< e + k`. -/
@[expose] def keyMatrix {n : ℕ} (α w : Fin n → F) (e k : ℕ) :
    Matrix (Fin n) (Fin (2 * e + k + 1)) F :=
  fun i col =>
    if col.val < e + 1 then w i * α i ^ col.val else -(α i ^ (col.val - (e + 1)))

private theorem mulVec_keyMatrix_eq {n e k : ℕ} (α w : Fin n → F)
    (v : Fin (2 * e + k + 1) → F) (i : Fin n) :
    let E := polyOfBE ((List.finRange (e + 1)).reverse.map fun j => v ⟨j.val, by omega⟩)
    let Q := polyOfBE ((List.finRange (e + k)).reverse.map fun j => v ⟨e + 1 + j.val, by omega⟩)
    (keyMatrix α w e k *ᵥ v) i = w i * E.eval (α i) - Q.eval (α i) := by
  dsimp only
  rw [polyOfBE_rev_map, polyOfBE_rev_map, Matrix.mulVec, dotProduct]
  have heq : (e + 1) + (e + k) = 2 * e + k + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr heq)
      (fun j => keyMatrix α w e k i (finCongr heq j) * v (finCongr heq j))
      (fun l => keyMatrix α w e k i l * v l) (fun _ => rfl), Fin.sum_univ_add]
  have heval {d : ℕ} (f : Fin d → F) :
      (∑ j : Fin d, C (f j) * X ^ j.val).eval (α i) = ∑ j : Fin d, f j * α i ^ j.val := by
    change evalRingHom (α i) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  rw [heval, heval, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [keyMatrix, finCongr_apply, Fin.val_cast, Fin.val_castAdd, j.isLt, ↓reduceIte]
    have hidx : (Fin.cast heq (Fin.castAdd (e + k) j)) = ⟨j.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])
    rw [hidx]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [keyMatrix, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      show ¬ e + 1 + j.val < e + 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have hidx : (Fin.cast heq (Fin.natAdd (e + 1) j)) = ⟨e + 1 + j.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd])
    rw [hidx]
    ring

private theorem monic_polyOfBE_one_cons (tail : List F) :
    (polyOfBE ((1 : F) :: tail)).Monic ∧ (polyOfBE ((1 : F) :: tail)).natDegree = tail.length := by
  have hdeg : (polyOfBE ((1 : F) :: tail)).degree = tail.length :=
    polyOfBE_cons_degree one_ne_zero tail
  have hne : polyOfBE ((1 : F) :: tail) ≠ 0 := fun h => by
    rw [h, degree_zero] at hdeg
    cases hdeg
  have hnat : (polyOfBE ((1 : F) :: tail)).natDegree = tail.length :=
    Nat.cast_injective ((degree_eq_natDegree hne).symm.trans hdeg)
  refine ⟨?_, hnat⟩
  rw [Monic, leadingCoeff, hnat, polyOfBE, map_one, one_mul, coeff_add, coeff_X_pow_self]
  have hlt : (polyOfBE tail).degree < (tail.length : WithBot ℕ) := polyOfBE_degree_lt_length tail
  rw [coeff_eq_zero_of_degree_lt hlt, add_zero]

private theorem exists_keyMatrix_kernel_of_isSolution {n e k : ℕ} {α w : Fin n → F}
    {E Q : F[X]} (hSol : IsSolution α w e k E Q) :
    ∃ u : Fin (2 * e + k + 1) → F, keyMatrix α w e k *ᵥ u = 0 ∧ u ⟨e, by omega⟩ ≠ 0 := by
  let u : Fin (2 * e + k + 1) → F := fun col =>
    if col.val < e + 1 then E.coeff col.val else Q.coeff (col.val - (e + 1))
  have hEu : polyOfBE ((List.finRange (e + 1)).reverse.map fun j => u ⟨j.val, by omega⟩) = E := by
    rw [polyOfBE_rev_map]
    conv_rhs => rw [as_sum_range' E (e + 1) (by rw [hSol.natDegree_eq]; omega)]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u, j.isLt, ↓reduceIte, C_mul_X_pow_eq_monomial]
  have hQu : polyOfBE ((List.finRange (e + k)).reverse.map fun j => u ⟨e + 1 + j.val, by omega⟩) =
      Q := by
    rw [polyOfBE_rev_map]
    rcases eq_or_ne Q 0 with rfl | hQ0
    · exact Finset.sum_eq_zero fun j _ => by
        simp only [u, show ¬ e + 1 + j.val < e + 1 by omega, ↓reduceIte, coeff_zero, map_zero,
          zero_mul]
    · conv_rhs => rw [as_sum_range' Q (e + k) ((natDegree_lt_iff_degree_lt hQ0).mpr hSol.degree_lt)]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [u, show ¬ e + 1 + j.val < e + 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        C_mul_X_pow_eq_monomial]
  refine ⟨u, funext fun i => ?_, ?_⟩
  · rw [mulVec_keyMatrix_eq, hEu, hQu, hSol.eval_eq i, sub_self, Pi.zero_apply]
  · change (if e < e + 1 then E.coeff e else Q.coeff (e - (e + 1))) ≠ 0
    rw [ite_eq_left_iff.mpr (by omega), ← hSol.natDegree_eq, ← leadingCoeff,
      hSol.monic.leadingCoeff]
    exact one_ne_zero

end BerlekampWelch

open BerlekampWelch

/-- **Computable Berlekamp–Welch decoder** returning the normalized big-endian coefficient list of
the decoded polynomial of degree `< k`, using `Cslib.LinearAlgebra.kernelVecAt` pinned at the
monic `X^e` coordinate and `BerlekampWelch.polyDivMonicBE`. -/
def berlekampWelchCoeffs {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (e k : ℕ) (w : Fin n → F) : Option (List F) :=
  let v := kernelVecAt (keyMatrix α w e k) ⟨e, by omega⟩
  if v ⟨e, by omega⟩ = 1 then
    let eTail := (List.finRange e).reverse.map fun j => v ⟨j.val, by omega⟩
    let qBE := normBE ((List.finRange (e + k)).reverse.map fun j => v ⟨e + 1 + j.val, by omega⟩)
    let divRes := polyDivMonicBE eTail qBE
    let qNorm := normBE divRes.1
    if divRes.2 = [] ∧ qNorm.length ≤ k ∧
        (Finset.univ.filter fun i : Fin n => evalBE qNorm (α i) ≠ w i).card ≤ e then
      some qNorm
    else
      none
  else
    none

/-- **Computable Berlekamp–Welch codeword decoder** evaluating `berlekampWelchCoeffs` at `α` via
Horner's rule (`BerlekampWelch.evalBE`). -/
def berlekampWelchEval {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (e k : ℕ) (w : Fin n → F) : Option (Fin n → F) :=
  (berlekampWelchCoeffs α e k w).map fun q i => evalBE q (α i)

/-- **Soundness of `berlekampWelchCoeffs`**: for every received word `w`, any returned coefficient
list `q` denotes a polynomial of degree `< k` whose evaluations are within Hamming distance `e`
of `w`. -/
theorem berlekampWelchCoeffs_spec {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α w : Fin n → F} {e k : ℕ} {q : List F} (hq : berlekampWelchCoeffs α e k w = some q) :
    (polyOfBE q).degree < k ∧ hammingDist (fun i => (polyOfBE q).eval (α i)) w ≤ e := by
  dsimp only [berlekampWelchCoeffs] at hq
  split_ifs at hq with hv hchk
  obtain rfl := Option.some.inj hq
  exact ⟨(polyOfBE_degree_lt_length _).trans_le (WithBot.coe_le_coe.mpr hchk.2.1),
    by simpa only [hammingDist, evalBE_eq_eval_polyOfBE] using hchk.2.2⟩

/-- **Completeness of `berlekampWelchCoeffs`**: when `α` is injective and `2 * e + k ≤ n`, every
polynomial `p` of degree `< k` within Hamming distance `e` of `w` is recovered by
`berlekampWelchCoeffs α e k w`. -/
theorem berlekampWelchCoeffs_eq_some {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α w : Fin n → F} (hα : Function.Injective α) {e k : ℕ} (hn : 2 * e + k ≤ n)
    {p : F[X]} (hp : p.degree < k) (he : hammingDist (fun i => p.eval (α i)) w ≤ e) :
    ∃ q : List F, berlekampWelchCoeffs α e k w = some q ∧ polyOfBE q = p := by
  obtain ⟨E₀, Q₀, hSol₀⟩ := exists_isSolution hp he
  set v := kernelVecAt (keyMatrix α w e k) ⟨e, by omega⟩
  have hv1 : v ⟨e, by omega⟩ = 1 :=
    (kernelVecAt_apply_self_eq_one_iff _ _).mpr (exists_keyMatrix_kernel_of_isSolution hSol₀)
  set eTail := (List.finRange e).reverse.map fun j => v ⟨j.val, by omega⟩
  set qBE := normBE ((List.finRange (e + k)).reverse.map fun j => v ⟨e + 1 + j.val, by omega⟩)
  have hE_list : ((List.finRange (e + 1)).reverse.map fun j => v ⟨j.val, by omega⟩) =
      (1 : F) :: eTail := by
    rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    have hlast : (⟨(Fin.last e).val, by omega⟩ : Fin (2 * e + k + 1)) = ⟨e, by omega⟩ := Fin.ext rfl
    rw [hlast, hv1]
    congr 1
    rw [← List.map_reverse, List.map_map]
    rfl
  obtain ⟨hE_monic, hE_nat⟩ := monic_polyOfBE_one_cons eTail
  have hE_len : eTail.length = e := by
    simp only [eTail, List.length_map, List.length_reverse, List.length_finRange]
  have hSol : IsSolution α w e k (polyOfBE ((1 : F) :: eTail)) (polyOfBE qBE) :=
    { monic := hE_monic
      natDegree_eq := hE_nat.trans hE_len
      degree_lt := by
        rw [polyOfBE_normBE]
        have h := polyOfBE_degree_lt_length
          ((List.finRange (e + k)).reverse.map fun j => v ⟨e + 1 + j.val, by omega⟩)
        simpa only [List.length_map, List.length_reverse, List.length_finRange] using h
      eval_eq := fun i => by
        have hk := congrFun (mulVec_kernelVecAt (keyMatrix α w e k) ⟨e, by omega⟩) i
        rw [mulVec_keyMatrix_eq, hE_list, Pi.zero_apply, sub_eq_zero] at hk
        rw [show polyOfBE qBE = polyOfBE ((List.finRange (e + k)).reverse.map fun j =>
            v ⟨e + 1 + j.val, by omega⟩) from polyOfBE_normBE _]
        exact hk.symm }
  have hQpE : polyOfBE qBE = p * polyOfBE ((1 : F) :: eTail) :=
    hSol.eq_mul hα (by simpa only [Fintype.card_fin] using hn) hp he
  set divRes := polyDivMonicBE eTail qBE
  obtain ⟨_, hdiv_eq, hrem_len, hrem_norm⟩ := polyDivMonicBE_spec eTail qBE
  have hrem_deg : (polyOfBE divRes.2).degree < (polyOfBE ((1 : F) :: eTail)).degree := by
    rw [degree_eq_natDegree hE_monic.ne_zero, hE_nat]
    exact (polyOfBE_degree_lt_length divRes.2).trans_le (WithBot.coe_le_coe.mpr hrem_len)
  have huniq := div_modByMonic_unique (f := polyOfBE qBE)
    (polyOfBE divRes.1) (polyOfBE divRes.2) hE_monic
    ⟨by rw [add_comm, mul_comm]; exact hdiv_eq, hrem_deg⟩
  have hq_eq : polyOfBE divRes.1 = p := by
    rw [← huniq.1, hQpE, mul_comm, mul_divByMonic_cancel_left p hE_monic]
  have hr_zero : polyOfBE divRes.2 = 0 := by
    rw [hq_eq, hQpE] at hdiv_eq
    linear_combination hdiv_eq
  have hr_nil : divRes.2 = [] := normBE_eq_nil_of_polyOfBE_zero hrem_norm hr_zero
  have hq_len : (normBE divRes.1).length ≤ k := normBE_length_le_of_degree_lt _ (hq_eq ▸ hp)
  have hdist : (Finset.univ.filter fun i : Fin n => evalBE (normBE divRes.1) (α i) ≠ w i).card ≤
      e := by
    simpa only [hammingDist, evalBE_eq_eval_polyOfBE, polyOfBE_normBE, hq_eq] using he
  refine ⟨normBE divRes.1, ?_, by rw [polyOfBE_normBE, hq_eq]⟩
  dsimp only [berlekampWelchCoeffs]
  rw [ite_eq_left_iff.mpr fun h => absurd hv1 h,
    ite_eq_left_iff.mpr fun h => absurd ⟨hr_nil, hq_len, hdist⟩ h]

/-- **Exact refinement of `Cslib.Code.berlekampWelch`**: for injective `α` with `2 * e + k ≤ n`,
the executable decoder `berlekampWelchCoeffs` agrees with `Cslib.Code.berlekampWelch` under
`polyOfBE`. -/
theorem map_polyOfBE_berlekampWelchCoeffs {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α w : Fin n → F} (hα : Function.Injective α) {e k : ℕ} (hn : 2 * e + k ≤ n) :
    (berlekampWelchCoeffs α e k w).map polyOfBE = berlekampWelch α e k w := by
  have hn' : 2 * e + k ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  cases hbw : berlekampWelch α e k w with
  | some p =>
    obtain ⟨q, hq, rfl⟩ := berlekampWelchCoeffs_eq_some hα hn
      (degree_lt_of_berlekampWelch_eq_some hbw) (hammingDist_le_of_berlekampWelch_eq_some hbw)
    rw [hq, Option.map_some]
  | none =>
    cases hco : berlekampWelchCoeffs α e k w with
    | none => rfl
    | some q =>
      obtain ⟨hdeg, hdist⟩ := berlekampWelchCoeffs_spec hco
      have hsome := berlekampWelch_eq_some hα hn' hdeg hdist
      rw [hbw] at hsome
      cases hsome

/-- Every codeword emitted by `berlekampWelchEval` lies in `reedSolomon α k` and is within
Hamming distance `e` of `w`. -/
theorem berlekampWelchEval_mem_reedSolomon {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α w : Fin n → F} {e k : ℕ} {c : Fin n → F} (hc : berlekampWelchEval α e k w = some c) :
    c ∈ reedSolomon α k ∧ hammingDist w c ≤ e := by
  dsimp only [berlekampWelchEval] at hc
  cases hq : berlekampWelchCoeffs α e k w with
  | none =>
    rw [hq] at hc
    cases hc
  | some q =>
    rw [hq, Option.map_some, Option.some.injEq] at hc
    obtain ⟨hdeg, hdist⟩ := berlekampWelchCoeffs_spec hq
    have hceq : c = fun i => (polyOfBE q).eval (α i) := by
      rw [← hc]
      exact funext fun i => evalBE_eq_eval_polyOfBE q (α i)
    rw [hceq, hammingDist_comm]
    exact ⟨eval_mem_reedSolomon α hdeg, hdist⟩

/-- Unique-decoding completeness of `berlekampWelchEval`: whenever `α` is injective,
`2 * e + k ≤ n`, `c ∈ reedSolomon α k`, and `hammingDist w c ≤ e`,
`berlekampWelchEval α e k w = some c`. -/
theorem berlekampWelchEval_eq_some_of_mem_reedSolomon {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {α w c : Fin n → F} (hα : Function.Injective α) {e k : ℕ} (hn : 2 * e + k ≤ n)
    (hc : c ∈ reedSolomon α k) (hd : hammingDist w c ≤ e) :
    berlekampWelchEval α e k w = some c := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hc
  rw [hammingDist_comm] at hd
  obtain ⟨q, hq, hqp⟩ := berlekampWelchCoeffs_eq_some hα hn hp hd
  rw [berlekampWelchEval, hq, Option.map_some]
  congr 1
  funext i
  rw [evalBE_eq_eval_polyOfBE, hqp]

end Cslib.Code
