/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
public import CslibFrontier.Foundations.Data.Code.RothRuckenstein
public import CslibFrontier.Foundations.Data.Code.Sudan
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.Arith
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector

/-!
# Computable Sudan and Guruswami–Sudan List Decoding via Elimination and `CoeffList`

Eliminates `noncomputable` (`Fintype.equivFin`, `Finset.equivFin`, and `Polynomial.roots`) from
`Cslib.Code.Sudan.interpolant`, `Cslib.Code.GuruswamiSudan.interpolant`,
`Cslib.Code.RothRuckenstein.rrRoots`, `Cslib.Code.sudan`, and `Cslib.Code.guruswamiSudan` by
working directly on little-endian univariate coefficient lists (`List F`) and bivariate row lists
(`List (List F)`) over any field `[Field F] [DecidableEq F]` with `Fin n`-indexed evaluation
points `α : Fin n → F` and exhaustive field enumeration `enumF : List F` (`∀ a, a ∈ enumF`).

All algorithmic definitions (`rrRootsCompute`, `Sudan.interpolantCompute`,
`GuruswamiSudan.interpolantCompute`, `sudanDecodeCoeffs`, `sudanDecodeEval`,
`guruswamiSudanDecodeCoeffs`, and `guruswamiSudanDecodeEval`) are computable and free of
`Classical.choose`; only the semantic interpretation map `toBivPoly` lifting `List (List R)` to
`R[X][Y]` is `noncomputable` (matching `Polynomial.ofCoeffList`). Machine-model running-time
certificates (`ComputableInPolyTime`) remain open under #13700.

1. **Bivariate `CoeffList` algebra and computable Roth–Ruckenstein (`rrRootsCompute`):** represents
   `Q(X, Y) = ∑ b, ofCoeffList (Q.getD b []) * Y ^ b` via `toBivPoly`, implements computable
   canonical trimming (`trimBivRows`), `X`-power stripping (`stripXBiv`), `X = 0` specialization
   (`evalZeroBiv`), and Horner-in-`Y` bivariate shift `Q(X, β + X * Y₁)` (`shiftYBiv`), and
   proves literal list equality `rrRootsCompute enumF Q k = rrRoots enumF (toBivPoly Q) k`.
2. **Computable least-`Y`-degree interpolation (`Sudan.interpolantCompute`,
   `GuruswamiSudan.interpolantCompute`):** solves the homogeneous linear systems over explicit
   monomial lists `monomialsUpToList d D j` using `Cslib.LinearAlgebra.kernelVec` and selects the
   smallest `j` yielding a nonzero polynomial, proving weighted-degree, vanishing, and `Y`-degree
   minimality.
3. **Executable Sudan and Guruswami–Sudan list decoders (`sudanDecodeCoeffs`,
   `guruswamiSudanDecodeCoeffs`):** combine computable interpolation, `rrRootsCompute`, and Horner
   agreement filtering (`Polynomial.evalCoeffList`) into canonical trimmed coefficient-list decoders
   agreeing identically (under `Polynomial.ofCoeffList` and `.toFinset`) with `Cslib.Code.sudan`
   and `Cslib.Code.guruswamiSudan`, including the full integer Johnson radius.

## Main definitions

* `Cslib.Code.toBivPoly`: semantic lift from bivariate coefficient lists `List (List R)` to
  `R[X][Y]`.
* `Cslib.Code.RothRuckenstein.rrRootsCompute`: computable breadth-first Roth–Ruckenstein bivariate
  root finder over `List (List F)`.
* `Cslib.Code.Sudan.interpolantCompute`: computable least-`Y`-degree Sudan bivariate interpolant.
* `Cslib.Code.GuruswamiSudan.interpolantCompute`: computable least-`Y`-degree multiplicity-`m`
  Guruswami–Sudan bivariate interpolant.
* `Cslib.Code.sudanDecodeCoeffs`, `Cslib.Code.sudanDecodeEval`: computable Sudan list decoder
  returning trimmed coefficient lists and evaluated codewords.
* `Cslib.Code.guruswamiSudanDecodeCoeffs`, `Cslib.Code.guruswamiSudanDecodeEval`: computable
  multiplicity-`m` Guruswami–Sudan list decoder returning trimmed coefficient lists and evaluated
  codewords.

## Main results

* `Cslib.Code.RothRuckenstein.rrRootsCompute_eq_rrRoots`: exact equality
  `rrRootsCompute enumF Q k = rrRoots enumF (toBivPoly Q) k`.
* `Cslib.Code.Sudan.isInterpolant_toBivPoly_interpolantCompute`,
  `Cslib.Code.Sudan.natDegree_toBivPoly_interpolantCompute_le`: correctness and least-`Y`-degree
  minimality of `Sudan.interpolantCompute`.
* `Cslib.Code.GuruswamiSudan.isInterpolant_toBivPoly_interpolantCompute`,
  `Cslib.Code.GuruswamiSudan.natDegree_toBivPoly_interpolantCompute_le`: correctness and
  least-`Y`-degree minimality of `GuruswamiSudan.interpolantCompute`.
* `Cslib.Code.sudanDecodeCoeffs_spec`, `Cslib.Code.length_sudanDecodeCoeffs_mul_le`,
  `Cslib.Code.toFinset_map_sudanDecodeCoeffs_eq_sudan`,
  `Cslib.Code.mem_sudanDecodeCoeffs_iff_of_lt`,
  `Cslib.Code.mem_sudanDecodeEval_of_mem_reedSolomon`: soundness, list-size bound, and exact
  refinement of `Cslib.Code.sudan`.
* `Cslib.Code.guruswamiSudanDecodeCoeffs_spec`,
  `Cslib.Code.length_guruswamiSudanDecodeCoeffs_mul_le`,
  `Cslib.Code.toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan`,
  `Cslib.Code.mem_guruswamiSudanDecodeCoeffs_johnson_iff`,
  `Cslib.Code.mem_guruswamiSudanDecodeEval_of_mem_reedSolomon`: soundness, list-size bound, exact
  refinement of `Cslib.Code.guruswamiSudan`, and Johnson-radius decoding.

## References

* [M. Sudan, *Decoding of Reed Solomon codes beyond the error-correction bound*][Sudan1997]
* [V. Guruswami and M. Sudan, *Improved Decoding of Reed–Solomon and Algebraic-Geometry Codes*]
  [GuruswamiSudan1999]
* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed–Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
-/

public section

namespace Cslib.Code

open Finset Polynomial Polynomial.CoeffList Cslib.LinearAlgebra
open scoped Polynomial.Bivariate

/-! ### Part 1: Bivariate coefficient lists and algebra -/

/-- Lift a `Y`-little-endian list of `X`-little-endian coefficient lists `List (List R)` to
`R[X][Y]`, matching `Polynomial.ofCoeffList` in both variables. -/
@[expose] noncomputable def toBivPoly {R : Type*} [Semiring R] (Q : List (List R)) : R[X][Y] :=
  ofCoeffList (Q.map ofCoeffList)

section BivList

private theorem poly_eq_zero_of_coeff_eq_zero {R : Type*} [Semiring R] {P : R[X]}
    (h : ∀ j, P.coeff j = 0) : P = 0 := by
  ext j
  simp [h j]

private theorem toBivPoly_nil {R : Type*} [Semiring R] :
    toBivPoly ([] : List (List R)) = 0 := by
  simp only [toBivPoly, List.map_nil, ofCoeffList_nil]

private theorem toBivPoly_cons {R : Type*} [Semiring R] (r : List R) (rs : List (List R)) :
    toBivPoly (r :: rs) = C (ofCoeffList r) + Y * toBivPoly rs := by
  simp only [toBivPoly, List.map_cons, ofCoeffList_cons]

private theorem coeff_toBivPoly {R : Type*} [Semiring R] (Q : List (List R)) (j : ℕ) :
    (toBivPoly Q).coeff j = ofCoeffList (Q.getD j []) := by
  rw [toBivPoly, coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases Q[j]? <;> simp only [Option.map_none, Option.map_some, Option.getD_none,
    Option.getD_some, ofCoeffList_nil]

private theorem coeff_coeff_toBivPoly {R : Type*} [Semiring R] (Q : List (List R)) (a b : ℕ) :
    ((toBivPoly Q).coeff b).coeff a = (Q.getD b []).getD a 0 := by
  rw [coeff_toBivPoly, coeff_ofCoeffList]

private theorem polyOfCoeffs_eq_ofCoeffList {R : Type*} [Semiring R] (cs : List R) :
    RothRuckenstein.polyOfCoeffs cs = ofCoeffList cs := by
  induction cs with
  | nil => rw [RothRuckenstein.polyOfCoeffs_nil, ofCoeffList_nil]
  | cons c cs ih => rw [RothRuckenstein.polyOfCoeffs_cons, ofCoeffList_cons, ih]

private def trimBivRows {R : Type*} [Zero R] [DecidableEq R] : List (List R) → List (List R)
  | [] => []
  | r :: rs =>
    let rt := CoeffList.trim r
    let rest := trimBivRows rs
    if rt.isEmpty && rest.isEmpty then [] else rt :: rest

private theorem toBivPoly_trimBivRows {R : Type*} [Semiring R] [DecidableEq R]
    (Q : List (List R)) : toBivPoly (trimBivRows Q) = toBivPoly Q := by
  induction Q with
  | nil => rfl
  | cons r rs ih =>
    unfold trimBivRows
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      have hr : ofCoeffList r = 0 := by rw [← ofCoeffList_trim r, h.1, ofCoeffList_nil]
      have hrs : toBivPoly rs = 0 := by rw [← ih, h.2, toBivPoly_nil]
      rw [toBivPoly_nil, toBivPoly_cons, hr, hrs, map_zero, mul_zero, add_zero]
    · rw [toBivPoly_cons, toBivPoly_cons, ofCoeffList_trim, ih]

private theorem isTrimmed_of_mem_trimBivRows {R : Type*} [Zero R] [DecidableEq R]
    {Q : List (List R)} {r : List R} (hr : r ∈ trimBivRows Q) : CoeffList.IsTrimmed r := by
  induction Q with
  | nil => simp [trimBivRows] at hr
  | cons q qs ih =>
    unfold trimBivRows at hr
    dsimp only at hr
    split_ifs at hr with h
    · simp at hr
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact isTrimmed_trim q
      · exact ih hr'

private theorem trimBivRows_eq_nil_iff {R : Type*} [Semiring R] [DecidableEq R]
    (Q : List (List R)) : trimBivRows Q = [] ↔ toBivPoly Q = 0 := by
  refine ⟨fun h => by rw [← toBivPoly_trimBivRows, h, toBivPoly_nil], fun h => ?_⟩
  induction Q with
  | nil => rfl
  | cons r rs ih =>
    have h0 : ofCoeffList r = 0 := by
      have hc := congrArg (fun P : R[X][Y] => P.coeff 0) h
      simpa only [coeff_toBivPoly, List.getD_cons_zero, coeff_zero] using hc
    have hrs : toBivPoly rs = 0 := by
      ext b a
      have hc := congrArg (fun P : R[X][Y] => (P.coeff (b + 1)).coeff a) h
      simpa only [toBivPoly_cons, coeff_add, coeff_C_succ, zero_add, coeff_X_mul,
        coeff_zero, coeff_toBivPoly] using hc
    have hrt : CoeffList.trim r = [] := (trim_eq_nil_iff r).mpr h0
    have hrest : trimBivRows rs = [] := ih hrs
    unfold trimBivRows
    dsimp only
    simp only [hrt, hrest, List.isEmpty_nil, Bool.and_self, ↓reduceIte]

private theorem toBivPoly_map_trim {R : Type*} [Semiring R] [DecidableEq R]
    (Q : List (List R)) : toBivPoly (Q.map CoeffList.trim) = toBivPoly Q := by
  induction Q with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, toBivPoly_cons, ofCoeffList_trim, ih]

private def bivAddRaw {R : Type*} [Semiring R] [DecidableEq R] :
    List (List R) → List (List R) → List (List R)
  | [], Q => Q.map CoeffList.trim
  | P, [] => P.map CoeffList.trim
  | p :: ps, q :: qs => CoeffList.add p q :: bivAddRaw ps qs

private theorem toBivPoly_bivAddRaw {R : Type*} [Semiring R] [DecidableEq R]
    (P Q : List (List R)) : toBivPoly (bivAddRaw P Q) = toBivPoly P + toBivPoly Q := by
  induction P generalizing Q with
  | nil => simp only [bivAddRaw, toBivPoly_map_trim, toBivPoly_nil, zero_add]
  | cons p ps ih =>
    cases Q with
    | nil => simp only [bivAddRaw, toBivPoly_map_trim, toBivPoly_nil, add_zero]
    | cons q qs =>
      simp only [bivAddRaw, toBivPoly_cons, ofCoeffList_add, ih qs, map_add, mul_add]
      abel

private def bivAdd {R : Type*} [Semiring R] [DecidableEq R] (P Q : List (List R)) :
    List (List R) :=
  trimBivRows (bivAddRaw P Q)

private theorem toBivPoly_bivAdd {R : Type*} [Semiring R] [DecidableEq R]
    (P Q : List (List R)) : toBivPoly (bivAdd P Q) = toBivPoly P + toBivPoly Q :=
  (toBivPoly_trimBivRows _).trans (toBivPoly_bivAddRaw P Q)

private def evalZeroBiv {R : Type*} [Zero R] (Q : List (List R)) : List R :=
  Q.map fun r => r.headD 0

private theorem ofCoeffList_evalZeroBiv {F : Type*} [Field F] (Q : List (List F)) :
    ofCoeffList (evalZeroBiv Q) = RothRuckenstein.evalZeroPoly (toBivPoly Q) := by
  ext j
  rw [coeff_ofCoeffList, RothRuckenstein.coeff_evalZeroPoly, coeff_coeff_toBivPoly, evalZeroBiv]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Q[j]? with
  | none => rfl
  | some r => cases r <;> rfl

private theorem evalCoeffList_evalZeroBiv {F : Type*} [Field F] (Q : List (List F)) (β : F) :
    evalCoeffList β (evalZeroBiv Q) = (RothRuckenstein.evalZeroPoly (toBivPoly Q)).eval β := by
  rw [← eval_ofCoeffList, ofCoeffList_evalZeroBiv]

private def trailingZerosList {R : Type*} [Zero R] [DecidableEq R] : List R → ℕ
  | [] => 0
  | a :: l => if a = 0 then trailingZerosList l + 1 else 0

private theorem getD_trailingZerosList {R : Type*} [Zero R] [DecidableEq R] {r : List R}
    (ht : CoeffList.IsTrimmed r) (hne : r ≠ []) :
    r.getD (trailingZerosList r) 0 ≠ 0 ∧ ∀ i < trailingZerosList r, r.getD i 0 = 0 := by
  induction r with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    unfold trailingZerosList
    by_cases ha : a = 0
    · subst ha
      have hl_ne : l ≠ [] := fun h0 => by
        subst h0
        have htr := ht.trim_eq
        simp [CoeffList.trim_cons] at htr
      have hl_trim : CoeffList.IsTrimmed l := by
        obtain ⟨m, c, hc, hm⟩ := ht.exists_append_singleton (List.cons_ne_nil 0 l)
        cases m with
        | nil => simp [hl_ne] at hm
        | cons _ m' =>
          have hm' : l = m' ++ [c] := (List.cons.inj hm).2
          exact hm' ▸ CoeffList.isTrimmed_append_singleton m' hc
      obtain ⟨h1, h2⟩ := ih hl_trim hl_ne
      simp only [↓reduceIte, List.getD_cons_succ]
      refine ⟨h1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i => exact h2 i (Nat.lt_of_succ_lt_succ hi)
    · simp [ha]

private def minTrailingZeros {R : Type*} [Zero R] [DecidableEq R] : List (List R) → Option ℕ
  | [] => none
  | r :: rs =>
    if r.isEmpty then minTrailingZeros rs
    else
      match minTrailingZeros rs with
      | none => some (trailingZerosList r)
      | some m => some (min (trailingZerosList r) m)

private theorem minTrailingZeros_spec {R : Type*} [Zero R] [DecidableEq R] {Q : List (List R)}
    (ht : ∀ r ∈ Q, CoeffList.IsTrimmed r) :
    (minTrailingZeros Q = none → ∀ r ∈ Q, r = []) ∧
      (∀ k, minTrailingZeros Q = some k →
        (∀ r ∈ Q, ∀ i < k, r.getD i 0 = 0) ∧
        (∃ r ∈ Q, r.getD k 0 ≠ 0)) := by
  induction Q with
  | nil => simp [minTrailingZeros]
  | cons r rs ih =>
    have hrs := ih fun q hq => ht q (List.mem_cons_of_mem r hq)
    unfold minTrailingZeros
    cases hr : r.isEmpty with
    | true =>
      simp only [↓reduceIte]
      have hr_nil : r = [] := List.isEmpty_iff.mp hr
      refine ⟨fun h q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hr_nil) (hrs.1 h q),
        fun k hk => ?_⟩
      obtain ⟨hall, hex⟩ := hrs.2 k hk
      refine ⟨fun q hq i hi => ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · simp [hr_nil]
        · exact hall q hq' i hi
      · obtain ⟨q, hq, hne⟩ := hex
        exact ⟨q, List.mem_cons_of_mem r hq, hne⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hr_ne : r ≠ [] := List.isEmpty_eq_false_iff.mp hr
      have hr_trim : CoeffList.IsTrimmed r := ht r List.mem_cons_self
      obtain ⟨hr1, hr2⟩ := getD_trailingZerosList hr_trim hr_ne
      cases hm : minTrailingZeros rs with
      | none =>
        refine ⟨fun h => by simp at h, fun k hk => ?_⟩
        simp only [Option.some.injEq] at hk
        subst hk
        refine ⟨fun q hq i hi => ?_, ⟨r, List.mem_cons_self, hr1⟩⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hr2 i hi
        · rw [hrs.1 hm q hq']
          rfl
      | some m =>
        refine ⟨fun h => by simp at h, fun k hk => ?_⟩
        simp only [Option.some.injEq] at hk
        subst hk
        obtain ⟨hall, q, hq, hqne⟩ := hrs.2 m hm
        refine ⟨fun s hs i hi => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact hr2 i (lt_of_lt_of_le hi (min_le_left _ _))
          · exact hall s hs' i (lt_of_lt_of_le hi (min_le_right _ _))
        · rcases le_total (trailingZerosList r) m with hle | hle
          · rw [min_eq_left hle]
            exact ⟨r, List.mem_cons_self, hr1⟩
          · rw [min_eq_right hle]
            exact ⟨q, List.mem_cons_of_mem r hq, hqne⟩

private theorem stripX_zero {F : Type*} [Field F] :
    RothRuckenstein.stripX (0 : F[X][Y]) = 0 := by
  have hx := RothRuckenstein.C_X_pow_mul_stripX (0 : F[X][Y])
  have hcx : (C (X ^ RothRuckenstein.xVal (0 : F[X][Y])) : F[X][Y]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero)
  exact (mul_eq_zero.mp hx).resolve_left hcx

private def stripXBiv {R : Type*} [Zero R] [DecidableEq R] (Q : List (List R)) : List (List R) :=
  let Qt := trimBivRows Q
  match minTrailingZeros Qt with
  | none => []
  | some k => trimBivRows (Qt.map (·.drop k))

private theorem toBivPoly_stripXBiv {F : Type*} [Field F] [DecidableEq F] (Q : List (List F)) :
    toBivPoly (stripXBiv Q) = RothRuckenstein.stripX (toBivPoly Q) := by
  by_cases hQ0 : toBivPoly Q = 0
  · simp [stripXBiv, (trimBivRows_eq_nil_iff Q).mpr hQ0, minTrailingZeros, toBivPoly_nil, hQ0,
      stripX_zero]
  obtain ⟨hnone, hsome⟩ := minTrailingZeros_spec (fun r (hr : r ∈ trimBivRows Q) =>
    isTrimmed_of_mem_trimBivRows hr)
  cases hm : minTrailingZeros (trimBivRows Q) with
  | none =>
    exfalso
    apply hQ0
    rw [← toBivPoly_trimBivRows Q]
    ext j a
    simp only [coeff_coeff_toBivPoly, Polynomial.coeff_zero, List.getD_eq_getElem?_getD]
    cases hget : (trimBivRows Q)[j]? with
    | none => rfl
    | some r => simp [hnone hm r (List.mem_of_getElem? hget)]
  | some k =>
    obtain ⟨hall_lt, r₀, hr₀, hr₀ne⟩ := hsome k hm
    obtain ⟨j₀, hj₀lt, hj₀eq⟩ := List.getElem_of_mem hr₀
    have hPQ_k : ((toBivPoly Q).coeff j₀).coeff k ≠ 0 := by
      rw [← toBivPoly_trimBivRows Q, coeff_coeff_toBivPoly, List.getD_eq_getElem _ _ hj₀lt, hj₀eq]
      exact hr₀ne
    have hPQ_lt : ∀ j a, a < k → ((toBivPoly Q).coeff j).coeff a = 0 := by
      intro j a ha
      simp only [← toBivPoly_trimBivRows Q, coeff_coeff_toBivPoly, List.getD_eq_getElem?_getD]
      cases hget : (trimBivRows Q)[j]? with
      | none => rfl
      | some r => exact hall_lt r (List.mem_of_getElem? hget) a ha
    have hmul_k : C (X ^ k) * toBivPoly (stripXBiv Q) = toBivPoly Q := by
      rw [stripXBiv]
      dsimp only
      rw [hm, toBivPoly_trimBivRows, ← toBivPoly_trimBivRows Q]
      ext j a
      rw [Polynomial.coeff_C_mul, coeff_toBivPoly, Polynomial.coeff_X_pow_mul']
      split_ifs with hka
      · simp only [coeff_ofCoeffList, coeff_coeff_toBivPoly, List.getD_eq_getElem?_getD,
          List.getElem?_map]
        cases hget : (trimBivRows Q)[j]? with
        | none => simp
        | some r => simp [List.getElem?_drop, Nat.add_sub_of_le hka]
      · rw [coeff_toBivPoly, coeff_ofCoeffList]
        simpa only [← toBivPoly_trimBivRows Q, coeff_coeff_toBivPoly] using
          (hPQ_lt j a (Nat.lt_of_not_ge hka)).symm
    have hx := RothRuckenstein.C_X_pow_mul_stripX (toBivPoly Q)
    set x := RothRuckenstein.xVal (toBivPoly Q)
    have hxk : x ≤ k := Nat.le_of_not_lt fun hlt' => by
      have h0 := congrArg (fun P : F[X][Y] => (P.coeff j₀).coeff k) hx.symm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt')]
        at h0
      exact hPQ_k h0
    have hkx : k ≤ x := by
      have hne_zero := RothRuckenstein.evalZeroPoly_stripX_ne_zero hQ0
      obtain ⟨j₁, hj₁⟩ : ∃ j, (RothRuckenstein.evalZeroPoly
          (RothRuckenstein.stripX (toBivPoly Q))).coeff j ≠ 0 := by_contra fun h =>
        hne_zero (poly_eq_zero_of_coeff_eq_zero fun j => not_not.mp (not_exists.mp h j))
      have hc := congrArg (fun P : F[X][Y] => (P.coeff j₁).coeff x) hx.symm
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', le_refl, ↓reduceIte,
        Nat.sub_self, ← RothRuckenstein.coeff_evalZeroPoly] at hc
      exact Nat.le_of_not_lt fun hgt => (hc ▸ hj₁) (hPQ_lt j₁ x hgt)
    rw [le_antisymm hxk hkx] at hx
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero k Polynomial.X_ne_zero))
      (hmul_k.trans hx.symm)

private theorem toBivPoly_smul_rows {R : Type*} [Semiring R] [DecidableEq R]
    (β : R) (acc : List (List R)) :
    toBivPoly (acc.map (CoeffList.smul β)) = C (C β) * toBivPoly acc := by
  induction acc with
  | nil => simp only [List.map_nil, toBivPoly_nil, mul_zero]
  | cons q qs ih =>
    simp only [List.map_cons, toBivPoly_cons, ofCoeffList_smul, ih, map_mul]
    rw [mul_add, ← mul_assoc, (Polynomial.commute_X (C (C β))).eq, mul_assoc]

private theorem toBivPoly_shift_rows {R : Type*} [Semiring R] [DecidableEq R]
    (acc : List (List R)) :
    toBivPoly ([] :: acc.map (CoeffList.shift 1)) = C X * Y * toBivPoly acc := by
  have hmap : toBivPoly (acc.map (CoeffList.shift 1)) = C X * toBivPoly acc := by
    induction acc with
    | nil => simp only [List.map_nil, toBivPoly_nil, mul_zero]
    | cons q qs ih =>
      simp only [List.map_cons, toBivPoly_cons, ofCoeffList_shift, pow_one, ih, map_mul]
      rw [mul_add, ← mul_assoc, (Polynomial.commute_X (C X)).eq, mul_assoc]
  rw [toBivPoly_cons, ofCoeffList_nil, map_zero, zero_add, hmap, ← mul_assoc,
    (Polynomial.commute_X (C X)).eq]

private def bivMulStep {R : Type*} [Semiring R] [DecidableEq R]
    (β : R) (r : List R) (acc : List (List R)) : List (List R) :=
  bivAdd [CoeffList.trim r]
    (bivAddRaw (acc.map (CoeffList.smul β)) ([] :: acc.map (CoeffList.shift 1)))

private def shiftYBiv {R : Type*} [Semiring R] [DecidableEq R]
    (Q : List (List R)) (β : R) : List (List R) :=
  Q.foldr (bivMulStep β) []

private theorem eval_toBivPoly_shiftYBiv {F : Type*} [Field F] [DecidableEq F]
    (Q : List (List F)) (β : F) (P₁ : F[X]) :
    (toBivPoly (shiftYBiv Q β)).eval P₁ = (toBivPoly Q).eval (C β + X * P₁) := by
  induction Q with
  | nil => simp [shiftYBiv, toBivPoly_nil]
  | cons r rs ih =>
    rw [shiftYBiv, List.foldr_cons, ← shiftYBiv, bivMulStep, toBivPoly_bivAdd,
      toBivPoly_bivAddRaw, toBivPoly_smul_rows, toBivPoly_shift_rows, toBivPoly_cons,
      toBivPoly_nil, mul_zero, add_zero, ofCoeffList_trim, toBivPoly_cons]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ih]
    ring

private theorem toBivPoly_shiftYBiv {F : Type*} [Field F] [DecidableEq F]
    (Q : List (List F)) (β : F) :
    toBivPoly (shiftYBiv Q β) = RothRuckenstein.shiftY (toBivPoly Q) β := by
  refine Polynomial.funext fun P₁ => ?_
  rw [eval_toBivPoly_shiftYBiv, RothRuckenstein.eval_shiftY]

end BivList

/-! ### Part 2: Computable breadth-first Roth–Ruckenstein root finder -/

section RootFinding

variable {F : Type*} [Field F] [DecidableEq F]

private def rrStepCompute (enumF : List F) (frontier : List (List F × List (List F))) :
    List (List F × List (List F)) :=
  frontier.flatMap fun p =>
    (enumF.filter fun β => decide (evalCoeffList β (evalZeroBiv p.2) = 0)).map fun β =>
      (p.1 ++ [β], stripXBiv (shiftYBiv p.2 β))

private def rrLevelsCompute (enumF : List F) (Q : List (List F)) (k : ℕ) :
    List (List F × List (List F)) :=
  let Qt := trimBivRows Q
  if Qt.isEmpty then [] else (rrStepCompute enumF)^[k] [([], stripXBiv Qt)]

private theorem rrStepCompute_map_eq (enumF : List F)
    (frontier : List (List F × List (List F))) :
    (rrStepCompute enumF frontier).map (fun p => (p.1, toBivPoly p.2)) =
      (frontier.map fun p => (p.1, toBivPoly p.2)).flatMap fun p =>
        (enumF.filter fun β =>
            decide ((RothRuckenstein.evalZeroPoly p.2).eval β = 0)).map fun β =>
          (p.1 ++ [β], RothRuckenstein.stripX (RothRuckenstein.shiftY p.2 β)) := by
  simp only [rrStepCompute, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  funext p
  have hfilt : (enumF.filter fun β => decide (evalCoeffList β (evalZeroBiv p.2) = 0)) =
      (enumF.filter fun β =>
        decide ((RothRuckenstein.evalZeroPoly (toBivPoly p.2)).eval β = 0)) := by
    refine List.filter_congr fun β _ => ?_
    rw [evalCoeffList_evalZeroBiv]
  rw [hfilt]
  congr 1
  funext β
  simp only [Function.comp_apply, toBivPoly_stripXBiv, toBivPoly_shiftYBiv]

private theorem rrLevelsCompute_map_eq (enumF : List F) (Q : List (List F)) (k : ℕ) :
    (rrLevelsCompute enumF Q k).map (fun p => (p.1, toBivPoly p.2)) =
      RothRuckenstein.rrLevels enumF (toBivPoly Q) k := by
  unfold rrLevelsCompute
  dsimp only
  by_cases h0 : toBivPoly Q = 0
  · have hnil : trimBivRows Q = [] := (trimBivRows_eq_nil_iff Q).mpr h0
    simp only [hnil, List.isEmpty_nil, ↓reduceIte, List.map_nil, h0]
    have hzero : ∀ m, RothRuckenstein.rrLevels enumF (0 : F[X][Y]) m = [] := fun m => by
      induction m with
      | zero => simp [RothRuckenstein.rrLevels_zero]
      | succ m ih => simp [RothRuckenstein.rrLevels_succ, ih]
    exact (hzero k).symm
  · have hne : trimBivRows Q ≠ [] := mt (trimBivRows_eq_nil_iff Q).mp h0
    simp only [List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, List.map_cons, List.map_nil,
        toBivPoly_stripXBiv, toBivPoly_trimBivRows, RothRuckenstein.rrLevels_zero,
        ite_eq_right h0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', rrStepCompute_map_eq, ih, ← RothRuckenstein.rrLevels_succ]

/-- **Computable breadth-first Roth–Ruckenstein bivariate root finder**: given a finite
enumeration `enumF : List F` of field elements, a bivariate coefficient list `Q : List (List F)`,
and degree bound `k : ℕ`, returns all ascending coefficient lists `cs` of length `k` satisfying
`(toBivPoly Q).eval (ofCoeffList cs) = 0` whenever `toBivPoly Q ≠ 0` and `∀ a, a ∈ enumF`. -/
def RothRuckenstein.rrRootsCompute (enumF : List F) (Q : List (List F)) (k : ℕ) : List (List F) :=
  ((rrLevelsCompute enumF Q k).filter fun p =>
    decide ((CoeffList.trim (p.2.headD [])).isEmpty)).map Prod.fst

/-- **Exact refinement of `RothRuckenstein.rrRoots`**: on every bivariate coefficient list `Q`,
computable `rrRootsCompute enumF Q k` returns the exact same list as
`RothRuckenstein.rrRoots enumF (toBivPoly Q) k`. -/
theorem RothRuckenstein.rrRootsCompute_eq_rrRoots (enumF : List F) (Q : List (List F)) (k : ℕ) :
    RothRuckenstein.rrRootsCompute enumF Q k =
      RothRuckenstein.rrRoots enumF (toBivPoly Q) k := by
  have hhead : ∀ l : List (List F), l.headD [] = l.getD 0 [] := fun l => by cases l <;> rfl
  rw [RothRuckenstein.rrRootsCompute, RothRuckenstein.rrRoots_eq, ← rrLevelsCompute_map_eq,
    List.filter_map, List.map_map]
  have hfilt :
      (fun p : List F × List (List F) => decide ((CoeffList.trim (p.2.headD [])).isEmpty)) =
        (fun x => decide (x.2.coeff 0 = 0)) ∘ (fun p => (p.1, toBivPoly p.2)) := by
    funext p
    simp only [Function.comp_apply, coeff_toBivPoly, ← hhead p.2,
      List.isEmpty_iff, trim_eq_nil_iff]
  rw [hfilt]
  rfl

end RootFinding

/-! ### Part 3: Computable monomial enumeration and least-`Y`-degree interpolation -/

section Interpolation

private def monomialsList (d D : ℕ) : List (ℕ × ℕ) :=
  ((List.range (D + 1)).flatMap fun b =>
    (List.range (D + 1)).map fun a => (a, b)).filter fun ab => decide (ab.1 + d * ab.2 ≤ D)

private theorem nodup_monomialsList (d D : ℕ) : (monomialsList d D).Nodup := by
  refine List.Nodup.filter _ ?_
  refine List.nodup_flatMap.mpr ⟨fun b _ => ?_, ?_⟩
  · exact (List.nodup_range).map fun a₁ a₂ h => (Prod.ext_iff.mp h).1
  · refine (List.pairwise_lt_range).imp fun {b₁ b₂} hlt => ?_
    dsimp only [Function.onFun]
    rw [List.disjoint_iff_ne]
    rintro x hx y hy rfl
    simp only [List.mem_map, List.mem_range] at hx hy
    obtain ⟨_, _, h1⟩ := hx
    obtain ⟨_, _, h2⟩ := hy
    exact hlt.ne (congrArg Prod.snd (h1.trans h2.symm))

private theorem mem_monomialsList {d D : ℕ} {ab : ℕ × ℕ} :
    ab ∈ monomialsList d D ↔ ab ∈ Sudan.monomials d D := by
  simp only [monomialsList, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, Sudan.mem_monomials]
  constructor
  · rintro ⟨⟨b, hb, a, ha, rfl⟩, hle⟩
    exact ⟨Nat.lt_succ_iff.mp ha, Nat.lt_succ_iff.mp hb, hle⟩
  · rintro ⟨ha, hb, hle⟩
    exact ⟨⟨ab.2, Nat.lt_succ_of_le hb, ab.1, Nat.lt_succ_of_le ha, Prod.mk.eta⟩, hle⟩

private def monomialsUpToList (d D j : ℕ) : List (ℕ × ℕ) :=
  (monomialsList d D).filter fun m => decide (m.2 ≤ j)

private theorem nodup_monomialsUpToList (d D j : ℕ) : (monomialsUpToList d D j).Nodup :=
  (nodup_monomialsList d D).filter _

private theorem mem_monomialsUpToList {d D j : ℕ} {m : ℕ × ℕ} :
    m ∈ monomialsUpToList d D j ↔ m ∈ Sudan.monomialsUpTo d D j := by
  simp only [monomialsUpToList, List.mem_filter, mem_monomialsList, decide_eq_true_eq,
    Sudan.monomialsUpTo, Finset.mem_filter]

private def bivTerm {R : Type*} [Semiring R] [DecidableEq R] (a b : ℕ) (c : R) : List (List R) :=
  if c = 0 then [] else List.replicate b [] ++ [CoeffList.shift a [c]]

private theorem toBivPoly_bivTerm {R : Type*} [Semiring R] [DecidableEq R]
    (a b : ℕ) (c : R) :
    toBivPoly (bivTerm a b c) = Polynomial.monomial b (Polynomial.monomial a c) := by
  unfold bivTerm
  split_ifs with hc
  · subst hc
    simp only [toBivPoly_nil, Polynomial.monomial_zero_right]
  · simp only [toBivPoly, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      ofCoeffList_nil, ofCoeffList_append, ofCoeffList_replicate_zero, List.length_replicate,
      zero_add, ofCoeffList_shift, ofCoeffList_cons, mul_zero, add_zero]
    rw [((Polynomial.commute_X (C c)).pow_left a).eq, Polynomial.C_mul_X_pow_eq_monomial,
      ((Polynomial.commute_X (C (Polynomial.monomial a c))).pow_left b).eq,
      Polynomial.C_mul_X_pow_eq_monomial]

private def bivOfList {R : Type*} [Semiring R] [DecidableEq R]
    (cols : List (ℕ × ℕ)) (u : Fin cols.length → R) : List (List R) :=
  (List.finRange cols.length).foldl
    (fun acc col => bivAdd acc (bivTerm cols[col].1 cols[col].2 (u col))) []

private theorem toBivPoly_bivOfList_foldl {R : Type*} [Semiring R] [DecidableEq R]
    (cols : List (ℕ × ℕ)) (u : Fin cols.length → R)
    (l : List (Fin cols.length)) (init : List (List R)) :
    toBivPoly (l.foldl (fun acc col => bivAdd acc (bivTerm cols[col].1 cols[col].2 (u col)))
        init) =
      toBivPoly init +
        (l.map fun col =>
          Polynomial.monomial cols[col].2 (Polynomial.monomial cols[col].1 (u col))).sum := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toBivPoly_bivAdd,
      toBivPoly_bivTerm, add_assoc]

private theorem toBivPoly_bivOfList {R : Type*} [Semiring R] [DecidableEq R]
    (cols : List (ℕ × ℕ)) (u : Fin cols.length → R) :
    toBivPoly (bivOfList cols u) =
      ∑ col : Fin cols.length,
        Polynomial.monomial cols[col].2 (Polynomial.monomial cols[col].1 (u col)) := by
  rw [bivOfList, toBivPoly_bivOfList_foldl, toBivPoly_nil, zero_add,
    ← Fin.sum_univ_def (fun col =>
      Polynomial.monomial cols[col].2 (Polynomial.monomial cols[col].1 (u col)))]

private theorem coeff_coeff_toBivPoly_bivOfList_eq {R : Type*} [Semiring R] [DecidableEq R]
    (cols : List (ℕ × ℕ)) (u : Fin cols.length → R) (a b : ℕ) :
    ((toBivPoly (bivOfList cols u)).coeff b).coeff a =
      ∑ col : Fin cols.length,
        if cols[col].2 = b ∧ cols[col].1 = a then u col else 0 := by
  rw [toBivPoly_bivOfList, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  simp only [Fin.getElem_fin]
  by_cases hb : b = cols[col.val].2
  · rw [ite_eq_left_iff.mpr (fun h => absurd hb h), Polynomial.coeff_monomial,
      Finsupp.single_apply]
    simp only [← hb, true_and, eq_comm]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hb), Polynomial.coeff_zero, eq_comm, ite_eq_right]
    rintro ⟨h1, _⟩
    exact hb h1.symm

private theorem coeff_coeff_toBivPoly_bivOfList {R : Type*} [Semiring R] [DecidableEq R]
    {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup) (u : Fin cols.length → R)
    (col : Fin cols.length) :
    ((toBivPoly (bivOfList cols u)).coeff cols[col].2).coeff cols[col].1 = u col := by
  rw [coeff_coeff_toBivPoly_bivOfList_eq]
  refine (Finset.sum_eq_single col (fun col' _ hne => ?_)
    (fun h => absurd (Finset.mem_univ col) h)).trans (by simp)
  rw [ite_eq_right]
  rintro ⟨hb, ha⟩
  exact absurd (List.nodup_iff_injective_getElem.mp hnodup (Prod.ext ha hb)) hne

private theorem coeff_coeff_toBivPoly_bivOfList_eq_zero {R : Type*} [Semiring R] [DecidableEq R]
    (cols : List (ℕ × ℕ)) (u : Fin cols.length → R) {a b : ℕ} (hab : (a, b) ∉ cols) :
    ((toBivPoly (bivOfList cols u)).coeff b).coeff a = 0 := by
  rw [coeff_coeff_toBivPoly_bivOfList_eq]
  refine Finset.sum_eq_zero fun col _ => ?_
  rw [ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact absurd (List.getElem_mem _) hab

private theorem toBivPoly_bivOfList_ne_zero_iff {R : Type*} [Semiring R] [DecidableEq R]
    {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup) (u : Fin cols.length → R) :
    toBivPoly (bivOfList cols u) ≠ 0 ↔ u ≠ 0 := by
  refine ⟨fun h hu => h ?_, fun hu h0 => hu ?_⟩
  · subst hu
    simp only [toBivPoly_bivOfList, Pi.zero_apply, Polynomial.monomial_zero_right,
      Finset.sum_const_zero]
  · funext col
    have hc := congrArg (fun P : R[X][Y] => (P.coeff cols[col].2).coeff cols[col].1) h0
    rw [coeff_coeff_toBivPoly_bivOfList hnodup, Polynomial.coeff_zero, Polynomial.coeff_zero] at hc
    exact hc

private theorem weightedDegreeLE_toBivPoly_bivOfList {F : Type*} [Field F] [DecidableEq F]
    {d D : ℕ} {cols : List (ℕ × ℕ)} (hsub : ∀ m ∈ cols, m.1 + d * m.2 ≤ D)
    (u : Fin cols.length → F) :
    Sudan.WeightedDegreeLE d D (toBivPoly (bivOfList cols u)) := by
  intro a b hne
  have hmem : (a, b) ∈ cols := by
    by_contra hnot
    exact hne (coeff_coeff_toBivPoly_bivOfList_eq_zero cols u hnot)
  exact hsub (a, b) hmem

private theorem natDegree_toBivPoly_bivOfList_le {R : Type*} [Semiring R] [DecidableEq R]
    {j : ℕ} {cols : List (ℕ × ℕ)} (hj : ∀ m ∈ cols, m.2 ≤ j)
    (u : Fin cols.length → R) : (toBivPoly (bivOfList cols u)).natDegree ≤ j := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
  ext a
  rw [Polynomial.coeff_zero]
  refine coeff_coeff_toBivPoly_bivOfList_eq_zero cols u fun hmem => ?_
  exact absurd (hj (a, b) hmem) (not_le.mpr hb)

private noncomputable def evalBivLinear {R : Type*} [Semiring R] (row : ℕ × ℕ → R)
    (Q : R[X][Y]) : R :=
  ∑ b ∈ Q.support, ∑ a ∈ (Q.coeff b).support, (Q.coeff b).coeff a * row (a, b)

private theorem evalBivLinear_eq_sum_of_support_subset {F : Type*} [Field F]
    (row : ℕ × ℕ → F) {Q : F[X][Y]} {M : Finset (ℕ × ℕ)}
    (hsupp : ∀ a b, (Q.coeff b).coeff a ≠ 0 → (a, b) ∈ M) :
    evalBivLinear row Q = ∑ m ∈ M, (Q.coeff m.2).coeff m.1 * row m := by
  classical
  have h1 : ∀ b ∈ Q.support,
      ∑ a ∈ (Q.coeff b).support, (Q.coeff b).coeff a * row (a, b) =
        ∑ a ∈ (M.filter fun m => m.2 = b).image Prod.fst, (Q.coeff b).coeff a * row (a, b) := by
    intro b _
    refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
    · rw [Finset.mem_image]
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨hsupp a b (Polynomial.mem_support_iff.mp ha), rfl⟩,
        rfl⟩
    · simp only [Polynomial.notMem_support_iff.mp ha, zero_mul]
  rw [evalBivLinear, Finset.sum_congr rfl h1]
  have h2 : ∑ b ∈ Q.support,
        ∑ a ∈ (M.filter fun m => m.2 = b).image Prod.fst, (Q.coeff b).coeff a * row (a, b) =
      ∑ b ∈ M.image Prod.snd,
        ∑ a ∈ (M.filter fun m => m.2 = b).image Prod.fst, (Q.coeff b).coeff a * row (a, b) := by
    refine Finset.sum_subset (fun b hb => ?_) (fun b _ hb => ?_)
    · obtain ⟨a, ha⟩ : ∃ a, (Q.coeff b).coeff a ≠ 0 := by
        by_contra h
        exact Polynomial.mem_support_iff.mp hb (poly_eq_zero_of_coeff_eq_zero fun a =>
          not_not.mp (not_exists.mp h a))
      exact Finset.mem_image.mpr ⟨(a, b), hsupp a b ha, rfl⟩
    · exact Finset.sum_eq_zero fun a _ => by
        simp only [Polynomial.notMem_support_iff.mp hb, Polynomial.coeff_zero, zero_mul]
  rw [h2]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := M) (t := M.image Prod.snd)
    (fun m hm => Finset.mem_image_of_mem _ hm) fun m => (Q.coeff m.2).coeff m.1 * row m
  rw [← hfib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsub :
      ∑ m ∈ M with m.2 = b, (Q.coeff m.2).coeff m.1 * row m =
        ∑ m ∈ M with m.2 = b, (Q.coeff b).coeff m.1 * row (m.1, b) :=
    Finset.sum_congr rfl fun m hm => by
      have hm2 : m = (m.1, b) := Prod.ext rfl (Finset.mem_filter.mp hm).2
      conv_lhs => rw [hm2]
  rw [hsub]
  refine Finset.sum_image (f := fun a => (Q.coeff b).coeff a * row (a, b)) (g := Prod.fst) ?_
  intro m₁ hm₁ m₂ hm₂ hfst
  exact Prod.ext hfst ((Finset.mem_filter.mp hm₁).2.trans (Finset.mem_filter.mp hm₂).2.symm)

private theorem evalBivLinear_bivOfList {F : Type*} [Field F] [DecidableEq F]
    {cols : List (ℕ × ℕ)} (hnodup : cols.Nodup) (u : Fin cols.length → F) (row : ℕ × ℕ → F) :
    evalBivLinear row (toBivPoly (bivOfList cols u)) =
      ∑ col : Fin cols.length, u col * row cols[col] := by
  rw [evalBivLinear_eq_sum_of_support_subset row (M := cols.toFinset) fun a b hnz => by
    rw [List.mem_toFinset]
    by_contra hnot
    exact hnz (coeff_coeff_toBivPoly_bivOfList_eq_zero cols u hnot)]
  refine Finset.sum_bij (s := cols.toFinset) (t := (Finset.univ : Finset (Fin cols.length)))
    (fun m hm => ⟨cols.idxOf m, List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hm)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun m₁ hm₁ m₂ hm₂ h => by
      have hidx : cols.idxOf m₁ = cols.idxOf m₂ := congrArg Fin.val h
      calc m₁ = cols[cols.idxOf m₁]'(List.idxOf_lt_length_iff.mpr
              (List.mem_toFinset.mp hm₁)) :=
            (List.getElem_idxOf _).symm
        _ = cols[cols.idxOf m₂]'(List.idxOf_lt_length_iff.mpr
              (List.mem_toFinset.mp hm₂)) := by simp only [hidx]
        _ = m₂ := List.getElem_idxOf _)
    (fun col _ => ⟨cols[col], List.mem_toFinset.mpr (List.getElem_mem _), by
      ext
      exact List.Nodup.idxOf_getElem hnodup col.val col.isLt⟩)
    (fun m hm => by
      have h1 : cols[cols.idxOf m]'(List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hm)) = m :=
        List.getElem_idxOf _
      have hco := coeff_coeff_toBivPoly_bivOfList hnodup u
        ⟨cols.idxOf m, List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hm)⟩
      simp only [Fin.getElem_fin] at hco ⊢
      conv_lhs => rw [← h1]
      rw [hco])

private theorem evalBivLinear_eq_sum_bivariateOf {F : Type*} [Field F] (w : ℕ × ℕ → F)
    (Q : F[X][Y]) :
    ∃ M : Finset (ℕ × ℕ), Q = Sudan.bivariateOf M (fun m => (Q.coeff m.2).coeff m.1) ∧
      evalBivLinear w Q = ∑ m ∈ M, ((Q.coeff m.2).coeff m.1) * w m := by
  classical
  let M := Q.support.biUnion fun b => (Q.coeff b).support.image fun a => (a, b)
  have hsupp : ∀ a b, (Q.coeff b).coeff a ≠ 0 → (a, b) ∈ M := fun a b hnz =>
    Finset.mem_biUnion.mpr ⟨b, Polynomial.mem_support_iff.mpr fun h0 =>
      hnz (by rw [h0, Polynomial.coeff_zero]),
      Finset.mem_image.mpr ⟨a, Polynomial.mem_support_iff.mpr hnz, rfl⟩⟩
  exact ⟨M, Sudan.eq_bivariateOf hsupp, evalBivLinear_eq_sum_of_support_subset w hsupp⟩

private theorem evalBivLinear_evalEval {F : Type*} [Field F] (x y : F) (Q : F[X][Y]) :
    evalBivLinear (fun ab => x ^ ab.1 * y ^ ab.2) Q = Q.evalEval x y := by
  obtain ⟨M, hQeq, hsum⟩ := evalBivLinear_eq_sum_bivariateOf (fun ab => x ^ ab.1 * y ^ ab.2) Q
  rw [hsum]
  conv_rhs => rw [hQeq, Sudan.evalEval_bivariateOf]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem evalBivLinear_shift {F : Type*} [Field F] (x y : F) (r s : ℕ) (Q : F[X][Y]) :
    evalBivLinear (fun ab =>
        (Nat.choose ab.1 r : F) * (Nat.choose ab.2 s : F) * x ^ (ab.1 - r) * y ^ (ab.2 - s)) Q =
      ((Polynomial.Bivariate.shift x y Q).coeff s).coeff r := by
  obtain ⟨M, hQeq, hsum⟩ := evalBivLinear_eq_sum_bivariateOf _ Q
  rw [hsum]
  conv_rhs => rw [hQeq, GuruswamiSudan.coeff_coeff_shift_bivariateOf]

private def searchLimit (d D : ℕ) : ℕ :=
  D / d

private theorem natDegree_le_searchLimit {F : Type*} [Field F] {d D : ℕ} (hd : 1 ≤ d)
    {Q : F[X][Y]} (hQ : Sudan.WeightedDegreeLE d D Q) : Q.natDegree ≤ searchLimit d D := by
  rw [searchLimit]
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by omega))).mpr hQ.natDegree_mul_le

private def kernelBivUpTo {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) (d D j : ℕ) : List (List F) :=
  let cols := monomialsUpToList d D j
  let A : Matrix (Fin rows.length) (Fin cols.length) F := fun i col => rows[i] cols[col]
  bivOfList cols (kernelVec A)

private def minDegBivCompute {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) (d D : ℕ) : List (List F) :=
  ((List.range (searchLimit d D + 1)).map (kernelBivUpTo rows d D)).find?
    (fun Q => !(trimBivRows Q).isEmpty) |>.getD []

private theorem weightedDegreeLE_toBivPoly_minDegBivCompute {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) (d D : ℕ) :
    Sudan.WeightedDegreeLE d D (toBivPoly (minDegBivCompute rows d D)) := by
  unfold minDegBivCompute
  cases h : ((List.range (searchLimit d D + 1)).map (kernelBivUpTo rows d D)).find?
      (fun Q => !(trimBivRows Q).isEmpty) with
  | none =>
    simp only [Option.getD_none, toBivPoly_nil]
    exact Sudan.weightedDegreeLE_zero d D
  | some Q =>
    simp only [Option.getD_some]
    obtain ⟨j, _, hjeq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    subst hjeq
    exact weightedDegreeLE_toBivPoly_bivOfList (fun m hm =>
      (Sudan.mem_monomials.mp (Finset.mem_filter.mp (mem_monomialsUpToList.mp hm)).1).2.2) _

private theorem kernelBivUpTo_ne_zero_of_exists {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) {d D : ℕ} {Q₀ : F[X][Y]} (hQ₀0 : Q₀ ≠ 0)
    (hQ₀wd : Sudan.WeightedDegreeLE d D Q₀) (hd : 1 ≤ d)
    (hQ₀L : ∀ row ∈ rows, evalBivLinear row Q₀ = 0) {j : ℕ} (hj : Q₀.natDegree ≤ j) :
    toBivPoly (kernelBivUpTo rows d D j) ≠ 0 := by
  set cols := monomialsUpToList d D j
  have hnodup := nodup_monomialsUpToList d D j
  have hsupp : ∀ a b, (Q₀.coeff b).coeff a ≠ 0 → (a, b) ∈ Sudan.monomials d D := fun a b hab =>
    Sudan.mem_monomials.mpr ⟨Nat.le_trans (Nat.le_add_right a _) (hQ₀wd a b hab),
      Nat.le_trans (Nat.le_mul_of_pos_left b hd)
        (Nat.le_trans (Nat.le_add_left _ a) (hQ₀wd a b hab)),
      hQ₀wd a b hab⟩
  have hsupp_cols : ∀ a b, (Q₀.coeff b).coeff a ≠ 0 → (a, b) ∈ cols := fun a b hab =>
    mem_monomialsUpToList.mpr (Finset.mem_filter.mpr ⟨hsupp a b hab,
      (Polynomial.le_natDegree_of_ne_zero fun h =>
        hab (by rw [h, Polynomial.coeff_zero])).trans hj⟩)
  rw [kernelBivUpTo, toBivPoly_bivOfList_ne_zero_iff hnodup]
  refine kernelVec_ne_zero _ ⟨fun col => (Q₀.coeff cols[col].2).coeff cols[col].1, ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, Q₀.coeff b ≠ 0 :=
      not_forall.mp fun h => hQ₀0 (poly_eq_zero_of_coeff_eq_zero h)
    obtain ⟨a, ha⟩ : ∃ a, (Q₀.coeff b).coeff a ≠ 0 :=
      not_forall.mp fun h => hb (poly_eq_zero_of_coeff_eq_zero h)
    obtain ⟨col, hlt, heq⟩ := List.getElem_of_mem (hsupp_cols a b ha)
    intro h0
    have hz := congrFun h0 ⟨col, hlt⟩
    change (Q₀.coeff cols[col].2).coeff cols[col].1 = 0 at hz
    rw [heq] at hz
    exact ha hz
  · funext i
    have hQeq : toBivPoly (bivOfList cols
        (fun col => (Q₀.coeff cols[col].2).coeff cols[col].1)) = Q₀ := by
      ext b a
      by_cases hmem : (a, b) ∈ cols
      · obtain ⟨col, hlt, heq⟩ := List.getElem_of_mem hmem
        have hco := coeff_coeff_toBivPoly_bivOfList hnodup
          (fun col => (Q₀.coeff cols[col].2).coeff cols[col].1) ⟨col, hlt⟩
        simp only [Fin.getElem_fin] at hco
        rw [heq] at hco
        exact hco
      · rw [coeff_coeff_toBivPoly_bivOfList_eq_zero cols _ hmem]
        by_contra hnz
        exact hmem (hsupp_cols a b (Ne.symm hnz))
    have hl := hQ₀L rows[i] (List.getElem_mem _)
    rw [← hQeq, evalBivLinear_bivOfList hnodup] at hl
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_comm] using hl

private theorem find?_map_lt {α : Type*} {l : List ℕ} (hl : l.Pairwise (· < ·))
    {f : ℕ → α} {p : α → Bool} {x : α} (hfind : (l.map f).find? p = some x)
    {k : ℕ} (hk : k ∈ l) (hpk : p (f k) = true) :
    ∃ j ∈ l, f j = x ∧ p (f j) = true ∧ j ≤ k := by
  induction l with
  | nil => simp at hfind
  | cons a rest ih =>
    simp only [List.map_cons, List.find?_cons] at hfind
    rcases List.pairwise_cons.mp hl with ⟨ha_lt, hrest⟩
    cases hpa : p (f a)
    · rw [hpa] at hfind
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact absurd hpk (by simp [hpa])
      · exact (ih hrest hfind hk').elim fun j hj =>
          ⟨j, List.mem_cons_of_mem a hj.1, hj.2⟩
    · simp only [hpa, Option.some.injEq] at hfind
      refine ⟨a, List.mem_cons_self, hfind, hpa, ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact le_rfl
      · exact (ha_lt k hk').le

private theorem minDegBivCompute_spec {F : Type*} [Field F] [DecidableEq F]
    (rows : List (ℕ × ℕ → F)) (d D : ℕ) :
    Sudan.WeightedDegreeLE d D (toBivPoly (minDegBivCompute rows d D)) ∧
      (∀ row ∈ rows, evalBivLinear row (toBivPoly (minDegBivCompute rows d D)) = 0) ∧
      (∀ Q₀ : F[X][Y], Q₀ ≠ 0 → Sudan.WeightedDegreeLE d D Q₀ → 1 ≤ d →
        (∀ row ∈ rows, evalBivLinear row Q₀ = 0) →
        toBivPoly (minDegBivCompute rows d D) ≠ 0 ∧
          (toBivPoly (minDegBivCompute rows d D)).natDegree ≤ Q₀.natDegree) := by
  refine ⟨weightedDegreeLE_toBivPoly_minDegBivCompute rows d D, fun row hrow => ?_, ?_⟩
  · unfold minDegBivCompute
    cases hfind : ((List.range (searchLimit d D + 1)).map (kernelBivUpTo rows d D)).find?
        (fun Q => !(trimBivRows Q).isEmpty) with
    | none =>
      simp only [Option.getD_none, toBivPoly_nil, evalBivLinear, Polynomial.support_zero,
        Finset.sum_empty]
    | some Q =>
      simp only [Option.getD_some]
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
      obtain ⟨i, hilt, hieq⟩ := List.getElem_of_mem hrow
      unfold kernelBivUpTo
      dsimp only
      rw [evalBivLinear_bivOfList (nodup_monomialsUpToList d D j), ← hieq]
      have hk := congrFun (mulVec_kernelVec (fun r (col : Fin (monomialsUpToList d D j).length) =>
        rows[r] (monomialsUpToList d D j)[col])) ⟨i, hilt⟩
      dsimp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
      refine Eq.trans ?_ hk
      exact Finset.sum_congr rfl fun col _ => mul_comm _ _
  · intro Q₀ hQ₀0 hQ₀wd hd hQ₀L
    have hdeg0 : Q₀.natDegree ≤ searchLimit d D := natDegree_le_searchLimit hd hQ₀wd
    have hne0 : trimBivRows (kernelBivUpTo rows d D Q₀.natDegree) ≠ [] :=
      mt (trimBivRows_eq_nil_iff _).mp
        (kernelBivUpTo_ne_zero_of_exists rows hQ₀0 hQ₀wd hd hQ₀L le_rfl)
    have htrue : !(trimBivRows (kernelBivUpTo rows d D Q₀.natDegree)).isEmpty = true := by
      simp [hne0]
    cases hfind : ((List.range (searchLimit d D + 1)).map (kernelBivUpTo rows d D)).find?
        (fun Q => !(trimBivRows Q).isEmpty) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind (kernelBivUpTo rows d D Q₀.natDegree)
        (List.mem_map.mpr ⟨Q₀.natDegree, List.mem_range.mpr (Nat.lt_succ_of_le hdeg0), rfl⟩)
      exact hnone htrue
    | some Q =>
      obtain ⟨j, _, hjeq, hjp, hjle⟩ := find?_map_lt (List.pairwise_lt_range) hfind
        (List.mem_range.mpr (Nat.lt_succ_of_le hdeg0)) htrue
      have hmin_eq : minDegBivCompute rows d D = kernelBivUpTo rows d D j := by
        simp only [minDegBivCompute, hfind, Option.getD_some, hjeq]
      rw [hmin_eq]
      have hne : toBivPoly (kernelBivUpTo rows d D j) ≠ 0 := by
        have hne_list : trimBivRows (kernelBivUpTo rows d D j) ≠ [] :=
          List.isEmpty_eq_false_iff.mp (by simpa using hjp)
        exact mt (trimBivRows_eq_nil_iff _).mpr hne_list
      refine ⟨hne, ?_⟩
      refine (natDegree_toBivPoly_bivOfList_le (fun m hm => ?_) _).trans hjle
      exact (Finset.mem_filter.mp (mem_monomialsUpToList.mp hm)).2

end Interpolation

/-! ### Part 4: Computable Sudan and Guruswami–Sudan interpolants and list decoders -/

section Decoders

private def sudanRows {F : Type*} [Field F] {n : ℕ} (α w : Fin n → F) :
    List (ℕ × ℕ → F) :=
  (List.finRange n).map fun i ab => α i ^ ab.1 * w i ^ ab.2

/-- **Computable least-`Y`-degree Sudan bivariate interpolant** on `List (List F)` via
`Cslib.LinearAlgebra.kernelVec`. -/
def Sudan.interpolantCompute {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) (d D : ℕ) : List (List F) :=
  minDegBivCompute (sudanRows α w) d D

/-- `Sudan.interpolantCompute` always has `(1, d)`-weighted degree at most `D`. -/
theorem Sudan.weightedDegreeLE_toBivPoly_interpolantCompute {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α w : Fin n → F) (d D : ℕ) :
    Sudan.WeightedDegreeLE d D (toBivPoly (Sudan.interpolantCompute α w d D)) :=
  (minDegBivCompute_spec (sudanRows α w) d D).1

/-- `Sudan.interpolantCompute` always vanishes at every point `(α i, w i)`. -/
theorem Sudan.evalEval_toBivPoly_interpolantCompute {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α w : Fin n → F) (d D : ℕ) (i : Fin n) :
    (toBivPoly (Sudan.interpolantCompute α w d D)).evalEval (α i) (w i) = 0 := by
  rw [← evalBivLinear_evalEval]
  exact (minDegBivCompute_spec (sudanRows α w) d D).2.1 _
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- **Correctness of `Sudan.interpolantCompute`**: for `d ≥ 1` and `n < #(Sudan.monomials d D)`,
`toBivPoly (Sudan.interpolantCompute α w d D)` is a Sudan interpolant (`Sudan.IsInterpolant`). -/
theorem Sudan.isInterpolant_toBivPoly_interpolantCompute {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α w : Fin n → F) {d D : ℕ} (hd : 1 ≤ d)
    (hn : Fintype.card (Fin n) < #(Sudan.monomials d D)) :
    Sudan.IsInterpolant α w d D (toBivPoly (Sudan.interpolantCompute α w d D)) := by
  obtain ⟨Q₀, hQ₀⟩ := Sudan.exists_isInterpolant α w hn
  have hspec := (minDegBivCompute_spec (sudanRows α w) d D).2.2 Q₀ hQ₀.ne_zero
    hQ₀.weightedDegree_le hd fun row hrow => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
      rw [evalBivLinear_evalEval]
      exact hQ₀.evalEval_eq_zero i
  exact ⟨hspec.1, Sudan.weightedDegreeLE_toBivPoly_interpolantCompute α w d D,
    Sudan.evalEval_toBivPoly_interpolantCompute α w d D⟩

/-- **Least `Y`-degree minimality of `Sudan.interpolantCompute`** among all Sudan interpolants. -/
theorem Sudan.natDegree_toBivPoly_interpolantCompute_le {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α w : Fin n → F) {d D : ℕ} (hd : 1 ≤ d) {Q : F[X][Y]}
    (hQ : Sudan.IsInterpolant α w d D Q) :
    (toBivPoly (Sudan.interpolantCompute α w d D)).natDegree ≤ Q.natDegree := by
  refine ((minDegBivCompute_spec (sudanRows α w) d D).2.2 Q hQ.ne_zero hQ.weightedDegree_le hd
    fun row hrow => ?_).2
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
  rw [evalBivLinear_evalEval]
  exact hQ.evalEval_eq_zero i

private def multPairsList (m : ℕ) : List (ℕ × ℕ) :=
  ((List.range m).flatMap fun r => (List.range m).map fun s => (r, s)).filter fun rs =>
    decide (rs.1 + rs.2 < m)

private theorem mem_multPairsList {m : ℕ} {rs : ℕ × ℕ} :
    rs ∈ multPairsList m ↔ rs ∈ GuruswamiSudan.multPairs m := by
  simp only [multPairsList, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, GuruswamiSudan.mem_multPairs]
  constructor
  · rintro ⟨⟨_, _, _, _, rfl⟩, hlt⟩
    exact hlt
  · intro hlt
    exact ⟨⟨rs.1, by omega, rs.2, by omega, Prod.mk.eta⟩, hlt⟩

private def gsRows {F : Type*} [Field F] {n : ℕ} (m : ℕ) (α w : Fin n → F) :
    List (ℕ × ℕ → F) :=
  (List.finRange n).flatMap fun i =>
    (multPairsList m).map fun rs ab =>
      (Nat.choose ab.1 rs.1 : F) * (Nat.choose ab.2 rs.2 : F) *
        α i ^ (ab.1 - rs.1) * w i ^ (ab.2 - rs.2)

/-- **Computable least-`Y`-degree multiplicity-`m` Guruswami–Sudan bivariate interpolant** on
`List (List F)` via `Cslib.LinearAlgebra.kernelVec`. -/
def GuruswamiSudan.interpolantCompute {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) (m d D : ℕ) : List (List F) :=
  minDegBivCompute (gsRows m α w) d D

/-- `GuruswamiSudan.interpolantCompute` always has `(1, d)`-weighted degree at most `D`. -/
theorem GuruswamiSudan.weightedDegreeLE_toBivPoly_interpolantCompute
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α w : Fin n → F) (m d D : ℕ) :
    Sudan.WeightedDegreeLE d D (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)) :=
  (minDegBivCompute_spec (gsRows m α w) d D).1

/-- `GuruswamiSudan.interpolantCompute` always vanishes to order at least `m` at every point
`(α i, w i)`. -/
theorem GuruswamiSudan.vanishes_toBivPoly_interpolantCompute
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α w : Fin n → F) (m d D : ℕ) (i : Fin n) :
    Polynomial.Bivariate.VanishesToOrder m (α i) (w i)
      (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)) := by
  intro r s hrs
  rw [← evalBivLinear_shift]
  refine (minDegBivCompute_spec (gsRows m α w) d D).2.1 _ ?_
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr
    ⟨(r, s), mem_multPairsList.mpr (GuruswamiSudan.mem_multPairs.mpr hrs), rfl⟩⟩

/-- **Correctness of `GuruswamiSudan.interpolantCompute`**: for `d ≥ 1` and
`n * (m * (m + 1) / 2) < #(Sudan.monomials d D)`,
`toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)` satisfies
`GuruswamiSudan.IsInterpolant α w m d D`. -/
theorem GuruswamiSudan.isInterpolant_toBivPoly_interpolantCompute
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α w : Fin n → F) {m d D : ℕ} (hd : 1 ≤ d)
    (hn : Fintype.card (Fin n) * (m * (m + 1) / 2) < #(Sudan.monomials d D)) :
    GuruswamiSudan.IsInterpolant α w m d D
      (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)) := by
  obtain ⟨Q₀, hQ₀⟩ := GuruswamiSudan.exists_isInterpolant α w hn
  have hspec := (minDegBivCompute_spec (gsRows m α w) d D).2.2 Q₀ hQ₀.ne_zero
    hQ₀.weightedDegree_le hd fun row hrow => by
      obtain ⟨i, _, hrs⟩ := List.mem_flatMap.mp hrow
      obtain ⟨rs, hrs_mem, rfl⟩ := List.mem_map.mp hrs
      rw [evalBivLinear_shift]
      exact hQ₀.vanishes i rs.1 rs.2
        (GuruswamiSudan.mem_multPairs.mp (mem_multPairsList.mp hrs_mem))
  exact ⟨hspec.1, GuruswamiSudan.weightedDegreeLE_toBivPoly_interpolantCompute α w m d D,
    GuruswamiSudan.vanishes_toBivPoly_interpolantCompute α w m d D⟩

/-- **Least `Y`-degree minimality of `GuruswamiSudan.interpolantCompute`** among all
multiplicity-`m` Guruswami–Sudan interpolants. -/
theorem GuruswamiSudan.natDegree_toBivPoly_interpolantCompute_le
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α w : Fin n → F) {m d D : ℕ} (hd : 1 ≤ d)
    {Q : F[X][Y]} (hQ : GuruswamiSudan.IsInterpolant α w m d D Q) :
    (toBivPoly (GuruswamiSudan.interpolantCompute α w m d D)).natDegree ≤ Q.natDegree := by
  refine ((minDegBivCompute_spec (gsRows m α w) d D).2.2 Q hQ.ne_zero hQ.weightedDegree_le hd
    fun row hrow => ?_).2
  obtain ⟨i, _, hrs⟩ := List.mem_flatMap.mp hrow
  obtain ⟨rs, hrs_mem, rfl⟩ := List.mem_map.mp hrs
  rw [evalBivLinear_shift]
  exact hQ.vanishes i rs.1 rs.2 (GuruswamiSudan.mem_multPairs.mp (mem_multPairsList.mp hrs_mem))

private def countAgreeCoeffList {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) (cs : List F) : ℕ :=
  (List.finRange n).countP fun i => decide (evalCoeffList (α i) cs = w i)

private theorem countAgreeCoeffList_eq {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) (cs : List F) :
    countAgreeCoeffList α w cs = #{i : Fin n | (ofCoeffList cs).eval (α i) = w i} := by
  rw [countAgreeCoeffList, List.countP_eq_length_filter]
  have hfin : ((List.finRange n).filter fun i => decide (evalCoeffList (α i) cs = w i)).toFinset =
      ({i : Fin n | (ofCoeffList cs).eval (α i) = w i} : Finset (Fin n)) := by
    ext i
    simp [eval_ofCoeffList]
  rw [← hfin, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

private theorem length_fst_of_mem_rrLevelsCompute {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} {Q : List (List F)} {k : ℕ} {p : List F × List (List F)}
    (hp : p ∈ rrLevelsCompute enumF Q k) : p.1.length = k := by
  unfold rrLevelsCompute at hp
  dsimp only at hp
  split_ifs at hp with h0
  · simp at hp
  · have hinv : ∀ {m : ℕ} {x : List F × List (List F)},
        x ∈ (rrStepCompute enumF)^[m] [([], stripXBiv (trimBivRows Q))] → x.1.length = m := by
      intro m
      induction m with
      | zero =>
        simp only [Function.iterate_zero, id_eq, List.mem_singleton]
        rintro x rfl
        rfl
      | succ m ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        obtain ⟨q, hq, hqm⟩ := List.mem_flatMap.mp hx
        obtain ⟨β, _, rfl⟩ := List.mem_map.mp hqm
        simp only [List.length_append, List.length_singleton, ih hq]
    exact hinv hp

private theorem length_of_mem_rrRootsCompute {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} {Q : List (List F)} {k : ℕ} {cs : List F}
    (hcs : cs ∈ RothRuckenstein.rrRootsCompute enumF Q k) : cs.length = k := by
  simp only [RothRuckenstein.rrRootsCompute, List.mem_map, List.mem_filter] at hcs
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hcs
  exact length_fst_of_mem_rrLevelsCompute hp

private def decodeCoeffsOfBiv {F : Type*} [Field F] [DecidableEq F]
    (enumF : List F) (Q : List (List F)) (k : ℕ) (pred : List F → Bool) : List (List F) :=
  ((RothRuckenstein.rrRootsCompute enumF Q k).filter pred).map CoeffList.trim

private theorem decodeCoeffsOfBiv_spec {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} {Q : List (List F)} {k : ℕ} {pred : List F → Bool}
    (hpred : ∀ cs₁ cs₂, ofCoeffList cs₁ = ofCoeffList cs₂ → pred cs₁ = pred cs₂)
    {c : List F} (hc : c ∈ decodeCoeffsOfBiv enumF Q k pred) :
    CoeffList.IsTrimmed c ∧ c.length ≤ k ∧ (ofCoeffList c).degree < k ∧ pred c = true := by
  simp only [decodeCoeffsOfBiv, List.mem_map, List.mem_filter] at hc
  obtain ⟨cs, ⟨hmem, hp⟩, rfl⟩ := hc
  have hlen := length_of_mem_rrRootsCompute hmem
  refine ⟨isTrimmed_trim cs, (length_trim_le cs).trans_eq hlen, ?_, ?_⟩
  · rw [ofCoeffList_trim]
    exact (degree_ofCoeffList_lt cs).trans_le (by exact_mod_cast hlen.le)
  · rw [hpred (CoeffList.trim cs) cs (ofCoeffList_trim cs)]
    exact hp

private theorem countAgreeCoeffList_congr {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α w : Fin n → F) {cs₁ cs₂ : List F} (h : ofCoeffList cs₁ = ofCoeffList cs₂) :
    countAgreeCoeffList α w cs₁ = countAgreeCoeffList α w cs₂ := by
  rw [countAgreeCoeffList_eq, countAgreeCoeffList_eq, h]

private theorem natDegree_le_sub_one_of_degree_lt {F : Type*} [Semiring F]
    {P : F[X]} {k : ℕ} (hdeg : P.degree < k) : P.natDegree ≤ k - 1 := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · rw [Polynomial.degree_eq_natDegree hP0] at hdeg
    exact Nat.le_sub_one_of_lt (WithBot.coe_lt_coe.mp hdeg)

private theorem ofCoeffList_coeffsBelow_of_degree_lt {F : Type*} [Semiring F]
    {P : F[X]} {k : ℕ} (hdeg : P.degree < k) : ofCoeffList (P.coeffsBelow k) = P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [Polynomial.coeffsBelow, ofCoeffList_nil]
    · exact ofCoeffList_coeffsBelow (by simpa using hk0)
  · rw [Polynomial.degree_eq_natDegree hP0] at hdeg
    exact ofCoeffList_coeffsBelow (WithBot.coe_lt_coe.mp hdeg)

private theorem length_le_of_isTrimmed_of_degree_lt {F : Type*} [Semiring F]
    {c : List F} (hc : CoeffList.IsTrimmed c) {k : ℕ} (hdeg : (ofCoeffList c).degree < k) :
    c.length ≤ k := by
  rcases eq_or_ne c [] with rfl | hne
  · simp
  · obtain ⟨l, a, ha, rfl⟩ := hc.exists_append_singleton hne
    have hcoeff : (ofCoeffList (l ++ [a])).coeff l.length ≠ 0 := by
      rw [coeff_ofCoeffList, List.getD_eq_getElem _ _ (by simp)]
      simpa using ha
    have hnat := Polynomial.le_natDegree_of_ne_zero hcoeff
    have hnz : ofCoeffList (l ++ [a]) ≠ 0 := fun h0 => hcoeff (by rw [h0, Polynomial.coeff_zero])
    rw [Polynomial.degree_eq_natDegree hnz] at hdeg
    have hlt := WithBot.coe_lt_coe.mp hdeg
    rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_of_lt (hnat.trans_lt hlt)

private theorem length_decodeCoeffsOfBiv_mul_le {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} (hnodup : enumF.Nodup) (Q : List (List F)) (d D k : ℕ)
    (hQ : Sudan.WeightedDegreeLE d D (toBivPoly Q)) (pred : List F → Bool) :
    (decodeCoeffsOfBiv enumF Q k pred).length * d ≤ D := by
  have hlen : (decodeCoeffsOfBiv enumF Q k pred).length ≤ (toBivPoly Q).natDegree := by
    calc (decodeCoeffsOfBiv enumF Q k pred).length
        = ((RothRuckenstein.rrRootsCompute enumF Q k).filter pred).length := List.length_map _
      _ ≤ (RothRuckenstein.rrRootsCompute enumF Q k).length := List.length_filter_le _ _
      _ = (RothRuckenstein.rrRoots enumF (toBivPoly Q) k).length := by
          rw [RothRuckenstein.rrRootsCompute_eq_rrRoots]
      _ ≤ (toBivPoly Q).natDegree := RothRuckenstein.length_rrRoots_le hnodup _ k
  rcases eq_or_ne (toBivPoly Q) 0 with h0 | hne
  · rw [h0, Polynomial.natDegree_zero, Nat.le_zero] at hlen
    simp [hlen]
  · exact (Nat.mul_le_mul_right d hlen).trans hQ.natDegree_mul_le

private theorem mem_map_ofCoeffList_decodeCoeffsOfBiv {F : Type*} [Field F] [DecidableEq F]
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF) {Q : List (List F)} (hQ0 : toBivPoly Q ≠ 0)
    (k : ℕ) {pred : List F → Bool}
    (hpred : ∀ cs₁ cs₂, ofCoeffList cs₁ = ofCoeffList cs₂ → pred cs₁ = pred cs₂)
    {P : F[X]} :
    P ∈ (decodeCoeffsOfBiv enumF Q k pred).map ofCoeffList ↔
      P.degree < k ∧ (toBivPoly Q).eval P = 0 ∧ pred (P.coeffsBelow k) = true := by
  constructor
  · intro hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨_, _, hdeg, hp⟩ := decodeCoeffsOfBiv_spec hpred hc
    refine ⟨hdeg, ?_, ?_⟩
    · simp only [decodeCoeffsOfBiv, List.mem_map, List.mem_filter,
        RothRuckenstein.rrRootsCompute_eq_rrRoots] at hc
      obtain ⟨cs, ⟨hrr, _⟩, rfl⟩ := hc
      rw [RothRuckenstein.mem_rrRoots_iff hfull hQ0] at hrr
      rw [ofCoeffList_trim, ← polyOfCoeffs_eq_ofCoeffList]
      exact hrr.2
    · rwa [hpred ((ofCoeffList c).coeffsBelow k) c (ofCoeffList_coeffsBelow_of_degree_lt hdeg)]
  · rintro ⟨hdeg, heval, hp⟩
    have hrr : P.coeffsBelow k ∈ RothRuckenstein.rrRoots enumF (toBivPoly Q) k := by
      rw [RothRuckenstein.mem_rrRoots_iff hfull hQ0]
      refine ⟨P.length_coeffsBelow k, ?_⟩
      rw [polyOfCoeffs_eq_ofCoeffList, ofCoeffList_coeffsBelow_of_degree_lt hdeg]
      exact heval
    refine List.mem_map.mpr ⟨CoeffList.trim (P.coeffsBelow k), ?_, ?_⟩
    · simp only [decodeCoeffsOfBiv, List.mem_map, List.mem_filter,
        RothRuckenstein.rrRootsCompute_eq_rrRoots]
      exact ⟨P.coeffsBelow k, ⟨hrr, hp⟩, rfl⟩
    · rw [ofCoeffList_trim, ofCoeffList_coeffsBelow_of_degree_lt hdeg]

private theorem mem_list_iff_isTrimmed_of_map {F : Type*} [Field F]
    {L : List (List F)} (htrim : ∀ c ∈ L, CoeffList.IsTrimmed c) (c : List F) :
    c ∈ L ↔ CoeffList.IsTrimmed c ∧ ofCoeffList c ∈ L.map ofCoeffList := by
  constructor
  · intro hc
    exact ⟨htrim c hc, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  · rintro ⟨hc, hmem⟩
    obtain ⟨c', hc', heq⟩ := List.mem_map.mp hmem
    rwa [hc.eq_of_ofCoeffList_eq (htrim c' hc') heq.symm]

/-- **Computable Sudan list decoder** returning canonical trimmed univariate coefficient lists
(`List F`) of length at most `k` corresponding to all polynomials `P` of degree `< k` agreeing with
`w` at strictly more than `D` positions. -/
def sudanDecodeCoeffs {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (enumF : List F) (α w : Fin n → F) (k D : ℕ) : List (List F) :=
  decodeCoeffsOfBiv enumF (Sudan.interpolantCompute α w (k - 1) D) k
    fun cs => decide (D < countAgreeCoeffList α w cs)

/-- **Computable Sudan list decoder** returning evaluated Reed–Solomon codewords `Fin n → F`. -/
@[expose] def sudanDecodeEval {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (enumF : List F) (α w : Fin n → F) (k D : ℕ) : List (Fin n → F) :=
  (sudanDecodeCoeffs enumF α w k D).map fun cs i => evalCoeffList (α i) cs

/-- **Soundness of `sudanDecodeCoeffs`**: every returned coefficient list is trimmed, has length at
most `k`, represents a polynomial of degree `< k`, and agrees with `w` at strictly more than `D`
evaluation points. -/
theorem sudanDecodeCoeffs_spec {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} {α w : Fin n → F} {k D : ℕ} {c : List F}
    (hc : c ∈ sudanDecodeCoeffs enumF α w k D) :
    CoeffList.IsTrimmed c ∧ c.length ≤ k ∧ (ofCoeffList c).degree < k ∧
      D < #{i : Fin n | (ofCoeffList c).eval (α i) = w i} := by
  have hs := decodeCoeffsOfBiv_spec (fun cs₁ cs₂ h => by
    simp only [countAgreeCoeffList_congr α w h]) hc
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  have hp := hs.2.2.2
  simp only [decide_eq_true_eq, countAgreeCoeffList_eq] at hp
  exact hp

/-- **List-size bound for `sudanDecodeCoeffs`**: when `enumF` has no duplicates, the number of
returned coefficient lists times `k - 1` is at most `D`. -/
theorem length_sudanDecodeCoeffs_mul_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hnodup : enumF.Nodup) (α w : Fin n → F) (k D : ℕ) :
    (sudanDecodeCoeffs enumF α w k D).length * (k - 1) ≤ D :=
  length_decodeCoeffsOfBiv_mul_le hnodup _ (k - 1) D k
    (Sudan.weightedDegreeLE_toBivPoly_interpolantCompute α w (k - 1) D) _

/-- **Exact refinement of `Cslib.Code.sudan`**: under the Sudan interpolation condition, mapping
`Polynomial.ofCoeffList` over `sudanDecodeCoeffs` gives the same polynomial `Finset` as
`Cslib.Code.sudan`. -/
theorem toFinset_map_sudanDecodeCoeffs_eq_sudan {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k D : ℕ} (hk : 2 ≤ k)
    (hn : Fintype.card (Fin n) < #(Sudan.monomials (k - 1) D)) :
    ((sudanDecodeCoeffs enumF α w k D).map ofCoeffList).toFinset = Cslib.Code.sudan α w k D := by
  have hd : 1 ≤ k - 1 := by omega
  have hQ := Sudan.isInterpolant_toBivPoly_interpolantCompute α w hd hn
  ext P
  rw [List.mem_toFinset, sudanDecodeCoeffs,
    mem_map_ofCoeffList_decodeCoeffsOfBiv hfull hQ.ne_zero k fun cs₁ cs₂ h => by
      simp only [countAgreeCoeffList_congr α w h],
    Cslib.Code.mem_sudan_iff hα hk hn]
  simp only [decide_eq_true_eq, countAgreeCoeffList_eq]
  constructor
  · rintro ⟨hdeg, _, hagree⟩
    rw [ofCoeffList_coeffsBelow_of_degree_lt hdeg] at hagree
    exact ⟨hdeg, hagree⟩
  · rintro ⟨hdeg, hagree⟩
    refine ⟨hdeg, hQ.eval_eq_zero hα (natDegree_le_sub_one_of_degree_lt hdeg) hagree, ?_⟩
    rwa [ofCoeffList_coeffsBelow_of_degree_lt hdeg]

/-- **Exact refinement of `Cslib.Code.sudan`** under the explicit arithmetic condition
`2 * (k - 1) * n < (D + 1) * (D + 2)`. -/
theorem toFinset_map_sudanDecodeCoeffs_eq_sudan_of_lt {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k D : ℕ} (hk : 2 ≤ k)
    (hlt : 2 * (k - 1) * Fintype.card (Fin n) < (D + 1) * (D + 2)) :
    ((sudanDecodeCoeffs enumF α w k D).map ofCoeffList).toFinset = Cslib.Code.sudan α w k D :=
  toFinset_map_sudanDecodeCoeffs_eq_sudan hfull hα hk
    (by
      have hlt' : Fintype.card (Fin n) * (k - 1) * 1 * (1 + 1) < (D + 1) * (D + 2) := by
        ring_nf at hlt ⊢
        exact hlt
      simpa using GuruswamiSudan.card_mul_lt_card_monomials_of_lt (by omega) hlt')

/-- **Closed-form completeness and soundness of `sudanDecodeCoeffs`** under
`2 * (k - 1) * n < (D + 1) * (D + 2)`: a coefficient list `c` is returned if and only if it is
trimmed, has length at most `k`, and agrees with `w` at strictly more than `D` positions. -/
theorem mem_sudanDecodeCoeffs_iff_of_lt {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k D : ℕ} (hk : 2 ≤ k)
    (hlt : 2 * (k - 1) * Fintype.card (Fin n) < (D + 1) * (D + 2)) (c : List F) :
    c ∈ sudanDecodeCoeffs enumF α w k D ↔
      CoeffList.IsTrimmed c ∧ c.length ≤ k ∧
        D < #{i : Fin n | (ofCoeffList c).eval (α i) = w i} := by
  have hfin := toFinset_map_sudanDecodeCoeffs_eq_sudan_of_lt (w := w) hfull hα hk hlt
  rw [mem_list_iff_isTrimmed_of_map fun _ hc => (sudanDecodeCoeffs_spec hc).1]
  constructor
  · rintro ⟨htrim, hmem⟩
    have hP : ofCoeffList c ∈ Cslib.Code.sudan α w k D := hfin ▸ (List.mem_toFinset.mpr hmem)
    have ⟨hdeg, hagree⟩ := Cslib.Code.degree_lt_and_lt_card_of_mem_sudan hP
    exact ⟨htrim, length_le_of_isTrimmed_of_degree_lt htrim hdeg, hagree⟩
  · rintro ⟨htrim, hlen, hagree⟩
    refine ⟨htrim, List.mem_toFinset.mp (hfin.symm ▸ ?_)⟩
    rw [Cslib.Code.mem_sudan_iff_of_lt hα hk hlt]
    exact ⟨(degree_ofCoeffList_lt c).trans_le (by exact_mod_cast hlen), hagree⟩

/-- **Reed–Solomon recovery for `sudanDecodeEval`**: any Reed–Solomon codeword agreeing with `w` at
strictly more than `D` coordinates appears verbatim in `sudanDecodeEval enumF α w k D`. -/
theorem mem_sudanDecodeEval_of_mem_reedSolomon {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k D : ℕ} (hk : 2 ≤ k)
    (hlt : 2 * (k - 1) * Fintype.card (Fin n) < (D + 1) * (D + 2)) {c : Fin n → F}
    (hc : c ∈ Cslib.Code.reedSolomon α k) (hagree : D < #{i : Fin n | c i = w i}) :
    c ∈ sudanDecodeEval enumF α w k D := by
  obtain ⟨P, hP, rfl⟩ := Cslib.Code.exists_mem_sudan_of_mem_reedSolomon hα hk hlt hc hagree
  have hfin := toFinset_map_sudanDecodeCoeffs_eq_sudan_of_lt (w := w) hfull hα hk hlt
  have hmem : P ∈ (sudanDecodeCoeffs enumF α w k D).map ofCoeffList :=
    List.mem_toFinset.mp (hfin ▸ hP)
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hmem
  refine List.mem_map.mpr ⟨cs, hcs, funext fun i => ?_⟩
  rw [eval_ofCoeffList]

/-- **Computable Guruswami–Sudan list decoder** with uniform multiplicity `m`, returning canonical
trimmed univariate coefficient lists (`List F`) of length at most `k`. -/
def guruswamiSudanDecodeCoeffs {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (enumF : List F) (α w : Fin n → F) (m k D : ℕ) : List (List F) :=
  decodeCoeffsOfBiv enumF (GuruswamiSudan.interpolantCompute α w m (k - 1) D) k
    fun cs => decide (D < m * countAgreeCoeffList α w cs)

/-- **Computable Guruswami–Sudan list decoder** returning evaluated Reed–Solomon codewords
`Fin n → F`. -/
@[expose] def guruswamiSudanDecodeEval {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (enumF : List F) (α w : Fin n → F) (m k D : ℕ) : List (Fin n → F) :=
  (guruswamiSudanDecodeCoeffs enumF α w m k D).map fun cs i => evalCoeffList (α i) cs

/-- **Soundness of `guruswamiSudanDecodeCoeffs`**: every returned coefficient list is trimmed, has
length at most `k`, represents a polynomial of degree `< k`, and satisfies
`D < m * #{i | (ofCoeffList c).eval (α i) = w i}`. -/
theorem guruswamiSudanDecodeCoeffs_spec {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} {α w : Fin n → F} {m k D : ℕ} {c : List F}
    (hc : c ∈ guruswamiSudanDecodeCoeffs enumF α w m k D) :
    CoeffList.IsTrimmed c ∧ c.length ≤ k ∧ (ofCoeffList c).degree < k ∧
      D < m * #{i : Fin n | (ofCoeffList c).eval (α i) = w i} := by
  have hs := decodeCoeffsOfBiv_spec (fun cs₁ cs₂ h => by
    simp only [countAgreeCoeffList_congr α w h]) hc
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  have hp := hs.2.2.2
  simp only [decide_eq_true_eq, countAgreeCoeffList_eq] at hp
  exact hp

/-- **List-size bound for `guruswamiSudanDecodeCoeffs`**: when `enumF` has no duplicates, the
number of returned coefficient lists times `k - 1` is at most `D`. -/
theorem length_guruswamiSudanDecodeCoeffs_mul_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hnodup : enumF.Nodup) (α w : Fin n → F) (m k D : ℕ) :
    (guruswamiSudanDecodeCoeffs enumF α w m k D).length * (k - 1) ≤ D :=
  length_decodeCoeffsOfBiv_mul_le hnodup _ (k - 1) D k
    (GuruswamiSudan.weightedDegreeLE_toBivPoly_interpolantCompute α w m (k - 1) D) _

/-- **Exact refinement of `Cslib.Code.guruswamiSudan`**: under the Guruswami–Sudan monomial
inequality, mapping `Polynomial.ofCoeffList` over `guruswamiSudanDecodeCoeffs` yields
`Cslib.Code.guruswamiSudan`. -/
theorem toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {m k D : ℕ} (hk : 2 ≤ k)
    (hn : Fintype.card (Fin n) * (m * (m + 1) / 2) < #(Sudan.monomials (k - 1) D)) :
    ((guruswamiSudanDecodeCoeffs enumF α w m k D).map ofCoeffList).toFinset =
      Cslib.Code.guruswamiSudan α w m k D := by
  have hd : 1 ≤ k - 1 := by omega
  have hQ := GuruswamiSudan.isInterpolant_toBivPoly_interpolantCompute α w hd hn
  ext P
  rw [List.mem_toFinset, guruswamiSudanDecodeCoeffs,
    mem_map_ofCoeffList_decodeCoeffsOfBiv hfull hQ.ne_zero k fun cs₁ cs₂ h => by
      simp only [countAgreeCoeffList_congr α w h],
    Cslib.Code.mem_guruswamiSudan_iff hα hk hn]
  simp only [decide_eq_true_eq, countAgreeCoeffList_eq]
  constructor
  · rintro ⟨hdeg, _, hagree⟩
    rw [ofCoeffList_coeffsBelow_of_degree_lt hdeg] at hagree
    exact ⟨hdeg, hagree⟩
  · rintro ⟨hdeg, hagree⟩
    have hroot : P ∈ (toBivPoly (GuruswamiSudan.interpolantCompute α w m (k - 1) D)).roots :=
      hQ.mem_roots hα (natDegree_le_sub_one_of_degree_lt hdeg) hagree
    refine ⟨hdeg, (Polynomial.mem_roots hQ.ne_zero).mp hroot, ?_⟩
    rwa [ofCoeffList_coeffsBelow_of_degree_lt hdeg]

/-- **Exact refinement of `Cslib.Code.guruswamiSudan`** under the explicit arithmetic inequality
`n * (k - 1) * m * (m + 1) < (D + 1) * (D + 2)`. -/
theorem toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan_of_lt
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {m k D : ℕ} (hk : 2 ≤ k)
    (hlt : Fintype.card (Fin n) * (k - 1) * m * (m + 1) < (D + 1) * (D + 2)) :
    ((guruswamiSudanDecodeCoeffs enumF α w m k D).map ofCoeffList).toFinset =
      Cslib.Code.guruswamiSudan α w m k D :=
  toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan hfull hα hk
    (GuruswamiSudan.card_mul_lt_card_monomials_of_lt (by omega) hlt)

/-- **Closed-form completeness and soundness of `guruswamiSudanDecodeCoeffs`** under
`n * (k - 1) * m * (m + 1) < (D + 1) * (D + 2)`. -/
theorem mem_guruswamiSudanDecodeCoeffs_iff_of_lt {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {m k D : ℕ} (hk : 2 ≤ k)
    (hlt : Fintype.card (Fin n) * (k - 1) * m * (m + 1) < (D + 1) * (D + 2)) (c : List F) :
    c ∈ guruswamiSudanDecodeCoeffs enumF α w m k D ↔
      CoeffList.IsTrimmed c ∧ c.length ≤ k ∧
        D < m * #{i : Fin n | (ofCoeffList c).eval (α i) = w i} := by
  have hfin := toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan_of_lt
    (w := w) hfull hα hk hlt
  rw [mem_list_iff_isTrimmed_of_map fun _ hc => (guruswamiSudanDecodeCoeffs_spec hc).1]
  constructor
  · rintro ⟨htrim, hmem⟩
    have hP : ofCoeffList c ∈ Cslib.Code.guruswamiSudan α w m k D :=
      hfin ▸ (List.mem_toFinset.mpr hmem)
    have ⟨hdeg, hagree⟩ := Cslib.Code.degree_lt_and_lt_mul_card_of_mem_guruswamiSudan hP
    exact ⟨htrim, length_le_of_isTrimmed_of_degree_lt htrim hdeg, hagree⟩
  · rintro ⟨htrim, hlen, hagree⟩
    refine ⟨htrim, List.mem_toFinset.mp (hfin.symm ▸ ?_)⟩
    rw [Cslib.Code.mem_guruswamiSudan_iff_of_lt hα hk hlt]
    exact ⟨(degree_ofCoeffList_lt c).trans_le (by exact_mod_cast hlen), hagree⟩

/-- **Johnson-radius decoding for `guruswamiSudanDecodeCoeffs`**: whenever
`n * (k - 1) < (n - e)^2` and `2 ≤ k`, choosing `m` and `D` via the integer Johnson parameters
returns precisely all trimmed coefficient lists of length at most `k` whose evaluations lie
within Hamming distance `e` of `w`. -/
theorem mem_guruswamiSudanDecodeCoeffs_johnson_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k : ℕ} (hk : 2 ≤ k) {e : ℕ}
    (he : Fintype.card (Fin n) * (k - 1) < (Fintype.card (Fin n) - e) ^ 2)
    (c : List F) :
    let m := Fintype.card (Fin n) * (k - 1) /
      ((Fintype.card (Fin n) - e) ^ 2 - Fintype.card (Fin n) * (k - 1)) + 1
    let D := m * (Fintype.card (Fin n) - e) - 1
    c ∈ guruswamiSudanDecodeCoeffs enumF α w m k D ↔
      CoeffList.IsTrimmed c ∧ c.length ≤ k ∧
        hammingDist (fun i => (ofCoeffList c).eval (α i)) w ≤ e := by
  dsimp only
  set m := Fintype.card (Fin n) * (k - 1) /
    ((Fintype.card (Fin n) - e) ^ 2 - Fintype.card (Fin n) * (k - 1)) + 1
  set D := m * (Fintype.card (Fin n) - e) - 1
  have hineq := Cslib.Code.guruswamiSudan_johnson_ineq he
  have hfin := toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan_of_lt (w := w)
    hfull hα hk hineq.2.2
  rw [mem_list_iff_isTrimmed_of_map fun _ hc => (guruswamiSudanDecodeCoeffs_spec hc).1]
  have hjohn := Cslib.Code.mem_guruswamiSudan_johnson_iff (w := w) (P := ofCoeffList c) hα hk he
  dsimp only at hjohn
  constructor
  · rintro ⟨htrim, hmem⟩
    have hP : ofCoeffList c ∈ Cslib.Code.guruswamiSudan α w m k D :=
      hfin ▸ (List.mem_toFinset.mpr hmem)
    obtain ⟨hdeg, hdist⟩ := hjohn.mp hP
    exact ⟨htrim, length_le_of_isTrimmed_of_degree_lt htrim hdeg, hdist⟩
  · rintro ⟨htrim, hlen, hdist⟩
    refine ⟨htrim, List.mem_toFinset.mp (hfin.symm ▸ hjohn.mpr ?_)⟩
    exact ⟨(degree_ofCoeffList_lt c).trans_le (by exact_mod_cast hlen), hdist⟩

/-- **Reed–Solomon recovery for `guruswamiSudanDecodeEval`**: any Reed–Solomon codeword `c` with
`D < m * #{i | c i = w i}` appears verbatim in `guruswamiSudanDecodeEval enumF α w m k D`. -/
theorem mem_guruswamiSudanDecodeEval_of_mem_reedSolomon
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {m k D : ℕ} (hk : 2 ≤ k)
    (hlt : Fintype.card (Fin n) * (k - 1) * m * (m + 1) < (D + 1) * (D + 2)) {c : Fin n → F}
    (hc : c ∈ Cslib.Code.reedSolomon α k) (hagree : D < m * #{i : Fin n | c i = w i}) :
    c ∈ guruswamiSudanDecodeEval enumF α w m k D := by
  obtain ⟨P, hP, rfl⟩ := Cslib.Code.exists_mem_guruswamiSudan_of_mem_reedSolomon hα hk hlt hc hagree
  have hfin := toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan_of_lt
    (w := w) hfull hα hk hlt
  have hmem : P ∈ (guruswamiSudanDecodeCoeffs enumF α w m k D).map ofCoeffList :=
    List.mem_toFinset.mp (hfin ▸ hP)
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hmem
  refine List.mem_map.mpr ⟨cs, hcs, funext fun i => ?_⟩
  rw [eval_ofCoeffList]

/-- **Johnson-radius Reed–Solomon recovery for `guruswamiSudanDecodeEval`**: whenever
`n * (k - 1) < (n - e)^2` and `2 ≤ k`, any codeword `c ∈ reedSolomon α k` at Hamming distance at
most `e` from `w` appears verbatim in `guruswamiSudanDecodeEval enumF α w m k D`. -/
theorem mem_guruswamiSudanDecodeEval_johnson_of_mem_reedSolomon
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {enumF : List F} (hfull : ∀ a : F, a ∈ enumF)
    {α w : Fin n → F} (hα : Function.Injective α) {k : ℕ} (hk : 2 ≤ k) {e : ℕ}
    (he : Fintype.card (Fin n) * (k - 1) < (Fintype.card (Fin n) - e) ^ 2)
    {c : Fin n → F} (hc : c ∈ Cslib.Code.reedSolomon α k) (hdist : hammingDist c w ≤ e) :
    let m := Fintype.card (Fin n) * (k - 1) /
      ((Fintype.card (Fin n) - e) ^ 2 - Fintype.card (Fin n) * (k - 1)) + 1
    let D := m * (Fintype.card (Fin n) - e) - 1
    c ∈ guruswamiSudanDecodeEval enumF α w m k D := by
  dsimp only
  set m := Fintype.card (Fin n) * (k - 1) /
    ((Fintype.card (Fin n) - e) ^ 2 - Fintype.card (Fin n) * (k - 1)) + 1
  set D := m * (Fintype.card (Fin n) - e) - 1
  have hineq := Cslib.Code.guruswamiSudan_johnson_ineq he
  have hpart : #{i : Fin n | c i = w i} + #{i : Fin n | c i ≠ w i} = Fintype.card (Fin n) := by
    simpa only [ne_eq, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (fun i : Fin n => c i = w i) (s := Finset.univ)
  have hne : #{i : Fin n | c i ≠ w i} = hammingDist c w := rfl
  have hagree : Fintype.card (Fin n) - e ≤ #{i : Fin n | c i = w i} := by omega
  have hm : D < m * #{i : Fin n | c i = w i} := by
    have hmul := Nat.mul_le_mul_left m hagree
    have hD : D + 1 = m * (Fintype.card (Fin n) - e) := hineq.2.1
    omega
  exact mem_guruswamiSudanDecodeEval_of_mem_reedSolomon hfull hα hk hineq.2.2 hc hm

end Decoders

end Cslib.Code
