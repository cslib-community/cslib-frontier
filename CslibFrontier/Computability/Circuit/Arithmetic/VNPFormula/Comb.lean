/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
import CslibFrontier.Computability.Circuit.WireNumber

public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formula Combinators and Strassen Homogenization

Arithmetic formula combinators (constant, addition, multiplication, finite sums and products,
one-hot indicators, Boolean-sum padding, and nested Boolean-sum associativity) together with
Strassen homogenization for straight-line arithmetic programs over any commutative ring `K`.

## Main definitions

* `Cslib.Circuits.Arithmetic.fConst`, `fAdd`, `fMul`, `fSumFin`, `fProdFin`, `fOneHot`,
  `padFormula`: elementary arithmetic formula constructors.
* `Cslib.Circuits.Arithmetic.progHomog`, `progC0`, `progAlpha`, `progBeta`: wire homogeneous
  components and Strassen bilinear homogenization coefficients.

## Main results

* `Cslib.Circuits.Arithmetic.booleanSum_booleanSum`: associativity of `booleanSum`.
* `Cslib.Circuits.Arithmetic.progHomog_eq_bilinear`: for every wire `w` and degree `d ≥ 2`, the
  degree-`d` homogeneous component expands as a bilinear combination of strictly smaller degrees.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Finset

section FormulaSyntax

variable {K : Type*}

/-- Constant arithmetic formula `c`. -/
def fConst {N : ℕ} (c : K) : Formula (arithSignature K) N :=
  .gate (.const c) Fin.elim0

/-- Addition of two arithmetic formulas. -/
def fAdd {N : ℕ} (F G : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  .gate .add ![F, G]

/-- Multiplication of two arithmetic formulas. -/
def fMul {N : ℕ} (F G : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  .gate .mul ![F, G]

theorem size_fConst {N : ℕ} (c : K) : (fConst (N := N) c).size = 1 := by
  simp [fConst]

theorem size_fAdd {N : ℕ} (F G : Formula (arithSignature K) N) :
    (fAdd F G).size = F.size + G.size + 1 := by
  simp [fAdd, Fin.sum_univ_two]

theorem size_fMul {N : ℕ} (F G : Formula (arithSignature K) N) :
    (fMul F G).size = F.size + G.size + 1 := by
  simp [fMul, Fin.sum_univ_two]

theorem size_rename {N M : ℕ} (g : Fin N → Fin M) (F : Formula (arithSignature K) N) :
    (F.rename g).size = F.size := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [Formula.rename, Formula.bind, Formula.size]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ih j

/-- Sum of a list of arithmetic formulas. -/
private def fSumList [Zero K] {N : ℕ} :
    List (Formula (arithSignature K) N) → Formula (arithSignature K) N
  | [] => fConst 0
  | F :: Fs => fAdd F (fSumList Fs)

private theorem size_fSumList [Zero K] {N : ℕ} (Fs : List (Formula (arithSignature K) N)) :
    (fSumList Fs).size ≤ 1 + Fs.length + (Fs.map Formula.size).sum := by
  induction Fs with
  | nil => simp [fSumList, size_fConst]
  | cons F Fs ih =>
    simp only [fSumList, size_fAdd, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Sum of a `Fin k`-indexed family of arithmetic formulas. -/
def fSumFin [Zero K] {N : ℕ} (k : ℕ) (f : Fin k → Formula (arithSignature K) N) :
    Formula (arithSignature K) N :=
  fSumList (List.ofFn f)

theorem size_fSumFin [Zero K] {N : ℕ} (k : ℕ) (f : Fin k → Formula (arithSignature K) N) :
    (fSumFin k f).size ≤ 1 + k + ∑ i : Fin k, (f i).size := by
  have h := size_fSumList (List.ofFn f)
  simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at h
  exact h

/-- Product of a list of arithmetic formulas. -/
private def fProdList [One K] {N : ℕ} :
    List (Formula (arithSignature K) N) → Formula (arithSignature K) N
  | [] => fConst 1
  | F :: Fs => fMul F (fProdList Fs)

private theorem size_fProdList [One K] {N : ℕ} (Fs : List (Formula (arithSignature K) N)) :
    (fProdList Fs).size ≤ 1 + Fs.length + (Fs.map Formula.size).sum := by
  induction Fs with
  | nil => simp [fProdList, size_fConst]
  | cons F Fs ih =>
    simp only [fProdList, size_fMul, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Product of a `Fin k`-indexed family of arithmetic formulas. -/
def fProdFin [One K] {N : ℕ} (k : ℕ) (f : Fin k → Formula (arithSignature K) N) :
    Formula (arithSignature K) N :=
  fProdList (List.ofFn f)

theorem size_fProdFin [One K] {N : ℕ} (k : ℕ) (f : Fin k → Formula (arithSignature K) N) :
    (fProdFin k f).size ≤ 1 + k + ∑ i : Fin k, (f i).size := by
  have h := size_fProdList (List.ofFn f)
  simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at h
  exact h

/-- One-hot indicator formula on `k` Boolean variables `v : Fin k → Fin N`:
`(∑ i, X (v i)) * ∏ i, ∏ j, (if i < j then 1 - X (v i) * X (v j) else 1)`. -/
def fOneHot [Zero K] [One K] [Neg K] {N k : ℕ} (v : Fin k → Fin N) :
    Formula (arithSignature K) N :=
  fMul (fSumFin k fun i => .input (v i))
    (fProdFin k fun i => fProdFin k fun j =>
      if i < j then fAdd (fConst 1) (fMul (fConst (-1)) (fMul (.input (v i)) (.input (v j))))
      else fConst 1)

theorem size_fOneHot [Zero K] [One K] [Neg K] {N k : ℕ} (v : Fin k → Fin N) :
    (fOneHot (K := K) v).size ≤ 12 * (k + 1) ^ 2 := by
  unfold fOneHot
  rw [size_fMul]
  have h1 : (fSumFin (K := K) k fun i => .input (v i)).size ≤ 1 + k := by
    have := size_fSumFin (K := K) k fun i => (.input (v i) : Formula (arithSignature K) N)
    simpa [Formula.size] using this
  have hinner (i : Fin k) :
      (fProdFin (K := K) k fun j =>
        if i < j then fAdd (fConst 1) (fMul (fConst (-1)) (fMul (.input (v i)) (.input (v j))))
        else fConst 1).size ≤ 1 + 6 * k := by
    refine (size_fProdFin k _).trans ?_
    have hle : ∑ j : Fin k,
        (if i < j then fAdd (fConst (K := K) (N := N) 1)
            (fMul (fConst (-1)) (fMul (.input (v i)) (.input (v j))))
          else fConst 1).size ≤ ∑ _j : Fin k, 5 := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs <;> simp [size_fAdd, size_fMul, size_fConst, Formula.size]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have h2 : (fProdFin (K := K) k fun i => fProdFin k fun j =>
        if i < j then fAdd (fConst 1) (fMul (fConst (-1)) (fMul (.input (v i)) (.input (v j))))
        else fConst 1).size ≤ 1 + k + k * (1 + 6 * k) := by
    refine (size_fProdFin k _).trans ?_
    have hsum : ∑ i : Fin k, (fProdFin (K := K) k fun j =>
        if i < j then fAdd (fConst 1) (fMul (fConst (-1)) (fMul (.input (v i)) (.input (v j))))
        else fConst 1).size ≤ ∑ _i : Fin k, (1 + 6 * k) :=
      Finset.sum_le_sum fun i _ => hinner i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  nlinarith

/-- Pad a formula in `N + k` variables to `N + K_max` variables (`k ≤ K_max`), multiplying by
`∏_{j=0}^{K_max - k - 1} (1 - X (N + k + j))` so `booleanSum K_max` equals `booleanSum k`. -/
def padFormula [One K] [Neg K] {N k K_max : ℕ} (hk : k ≤ K_max)
    (F : Formula (arithSignature K) (N + k)) : Formula (arithSignature K) (N + K_max) :=
  let lift : Fin (N + k) → Fin (N + K_max) := fun i =>
    if h : i.val < N then ⟨i.val, by omega⟩ else ⟨i.val, by omega⟩
  fMul (F.rename lift)
    (fProdFin (K_max - k) fun j =>
      fAdd (fConst 1) (fMul (fConst (-1)) (.input ⟨N + k + j.val, by omega⟩)))

theorem size_padFormula [One K] [Neg K] {N k K_max : ℕ} (hk : k ≤ K_max)
    (F : Formula (arithSignature K) (N + k)) :
    (padFormula hk F).size ≤ F.size + 5 * (K_max - k) + 2 := by
  unfold padFormula
  rw [size_fMul, size_rename]
  have hprod : (fProdFin (K := K) (K_max - k) fun j =>
      fAdd (fConst 1) (fMul (fConst (-1))
        (.input (⟨N + k + j.val, by omega⟩ : Fin (N + K_max))))).size ≤
      1 + 5 * (K_max - k) := by
    refine (size_fProdFin (K_max - k) _).trans ?_
    have hsum : ∑ j : Fin (K_max - k),
        (fAdd (fConst (K := K) (N := N + K_max) 1) (fMul (fConst (-1))
          (.input ⟨N + k + j.val, by omega⟩))).size = 4 * (K_max - k) := by
      simp [size_fAdd, size_fMul, size_fConst, Formula.size, mul_comm]
    omega
  omega

end FormulaSyntax

section FormulaEval

variable {K : Type*} [CommRing K]

/-- Polynomial evaluated by an arithmetic formula `F`. -/
noncomputable def fPoly {N : ℕ} (F : Formula (arithSignature K) N) :
    MvPolynomial (Fin N) K :=
  F.eval (arithInterpretationWith K C) X

theorem fPoly_eq {N : ℕ} (F : Formula (arithSignature K) N) :
    fPoly F = F.eval (arithInterpretationWith K C) X := by rfl

theorem fPoly_input {N : ℕ} (i : Fin N) :
    fPoly (K := K) (.input i) = X i := by rfl

theorem fPoly_const {N : ℕ} (c : K) :
    fPoly (fConst (N := N) c) = C c := by rfl

theorem fPoly_add {N : ℕ} (F G : Formula (arithSignature K) N) :
    fPoly (fAdd F G) = fPoly F + fPoly G := by rfl

theorem fPoly_mul {N : ℕ} (F G : Formula (arithSignature K) N) :
    fPoly (fMul F G) = fPoly F * fPoly G := by rfl

private theorem fPoly_fSumList {N : ℕ} (Fs : List (Formula (arithSignature K) N)) :
    fPoly (fSumList Fs) = (Fs.map fPoly).sum := by
  induction Fs with
  | nil => simp [fSumList, fPoly_const]
  | cons F Fs ih => simp [fSumList, fPoly_add, ih]

theorem fPoly_fSumFin {N : ℕ} (k : ℕ) (f : Fin k → Formula (arithSignature K) N) :
    fPoly (fSumFin k f) = ∑ i : Fin k, fPoly (f i) := by
  rw [fSumFin, fPoly_fSumList, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem fPoly_fProdList {N : ℕ} (Fs : List (Formula (arithSignature K) N)) :
    fPoly (fProdList Fs) = (Fs.map fPoly).prod := by
  induction Fs with
  | nil => simp [fProdList, fPoly_const]
  | cons F Fs ih => simp [fProdList, fPoly_mul, ih]

theorem fPoly_fProdFin {N : ℕ} (k : ℕ) (f : Fin k → Formula (arithSignature K) N) :
    fPoly (fProdFin k f) = ∏ i : Fin k, fPoly (f i) := by
  rw [fProdFin, fPoly_fProdList, List.map_ofFn, List.prod_ofFn]
  rfl

theorem fPoly_rename {N M : ℕ} (g : Fin N → Fin M) (F : Formula (arithSignature K) N) :
    fPoly (F.rename g) = rename g (fPoly F) := by
  induction F with
  | input i => simp [Formula.rename, fPoly]
  | gate op args ih =>
    cases op with
    | add =>
      simp only [Formula.rename, fPoly, Formula.eval_gate, arithInterpretationWith_add, map_add]
      exact congrArg₂ (· + ·) (ih 0) (ih 1)
    | mul =>
      simp only [Formula.rename, fPoly, Formula.eval_gate, arithInterpretationWith_mul, map_mul]
      exact congrArg₂ (· * ·) (ih 0) (ih 1)
    | const c =>
      simp [Formula.rename, fPoly, Formula.eval_gate, arithInterpretationWith_const]

theorem card_filter_true_eq_one_iff {k : ℕ} (b : Fin k → Bool) :
    (Finset.univ.filter fun i : Fin k => b i = true).card = 1 ↔ ∃! i : Fin k, b i = true := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i₀, hi₀⟩
    refine ⟨i₀, ?_, fun j hj => ?_⟩
    · have : i₀ ∈ Finset.univ.filter fun i : Fin k => b i = true := by rw [hi₀]; simp
      exact (Finset.mem_filter.1 this).2
    · have : j ∈ Finset.univ.filter fun i : Fin k => b i = true :=
        Finset.mem_filter.2 ⟨mem_univ j, hj⟩
      rw [hi₀, Finset.mem_singleton] at this
      exact this
  · rintro ⟨i₀, hi₀, huniq⟩
    refine ⟨i₀, ?_⟩
    ext j
    simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => huniq j hj, fun h => h ▸ hi₀⟩

/-- Evaluation of the one-hot polynomial on any Boolean assignment `b : Fin k → Bool`. -/
theorem eval_fOneHot {N M k : ℕ} (ρ : Fin N → Fin M ⊕ K) (v : Fin k → Fin N)
    (b : Fin k → Bool) (hb : ∀ i, ρ (v i) = Sum.inr (bif b i then 1 else 0)) :
    projection ρ (fPoly (fOneHot v)) =
      if (Finset.univ.filter fun i : Fin k => b i = true).card = 1 then 1 else 0 := by
  classical
  have hval (i : Fin k) :
      projection ρ (X (v i) : MvPolynomial (Fin N) K) = if b i then 1 else 0 := by
    rw [projection_X, hb i, Sum.elim_inr]
    cases b i <;> simp
  have hexpand : projection ρ (fPoly (fOneHot v)) =
      (∑ i : Fin k, if b i then (1 : MvPolynomial (Fin M) K) else 0) *
        ∏ i : Fin k, ∏ j : Fin k,
          if i < j then 1 + (-1) * ((if b i then 1 else 0) * (if b j then 1 else 0)) else 1 := by
    simp only [fOneHot, fPoly_mul, fPoly_fSumFin, fPoly_fProdFin, map_mul, map_sum, map_prod]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [fPoly_input, hval i]
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, fPoly_add, fPoly_mul, fPoly_const, fPoly_input, map_add,
          map_mul, map_one, map_neg, hval]
      · simp [hij, fPoly_const]
  rw [hexpand]
  by_cases hc : (Finset.univ.filter fun i : Fin k => b i = true).card = 1
  · rw [ite_eq_left_iff.2 fun h => absurd hc h]
    obtain ⟨i₀, hi₀, huniq⟩ := (card_filter_true_eq_one_iff b).1 hc
    have hsum : (∑ i : Fin k, if b i then (1 : MvPolynomial (Fin M) K) else 0) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have hfalse : b i ≠ true := fun h => hne (huniq i h)
        simp [hfalse]
      · intro h; exact absurd (mem_univ i₀) h
    have hprod : (∏ i : Fin k, ∏ j : Fin k,
        if i < j then (1 : MvPolynomial (Fin M) K) +
          (-1) * ((if b i then 1 else 0) * (if b j then 1 else 0)) else 1) = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        by_cases hi : i = i₀
        · have hj : j ≠ i₀ := fun h => ne_of_lt hij (hi.trans h.symm)
          have hbf : b j ≠ true := fun h => hj (huniq j h)
          simp [hbf]
        · have hbf : b i ≠ true := fun h => hi (huniq i h)
          simp [hbf]
      · simp [hij]
    rw [hsum, hprod, one_mul]
  · rw [ite_eq_right_iff.2 fun h => absurd h hc]
    have hu : ¬∃! i : Fin k, b i = true := fun h => hc ((card_filter_true_eq_one_iff b).2 h)
    by_cases hex : ∃ i : Fin k, b i = true
    · obtain ⟨i₁, hi₁⟩ := hex
      have hex2 : ∃ i₂ : Fin k, i₂ ≠ i₁ ∧ b i₂ = true := by
        by_contra hno
        push Not at hno
        exact hu ⟨i₁, hi₁, fun j hj => by_contra fun hne => hno j hne hj⟩
      obtain ⟨i₂, hne, hi₂⟩ := hex2
      suffices hzero : (∏ i : Fin k, ∏ j : Fin k,
          if i < j then (1 : MvPolynomial (Fin M) K) +
            (-1) * ((if b i then 1 else 0) * (if b j then 1 else 0)) else 1) = 0 by
        rw [hzero, mul_zero]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.prod_eq_zero (mem_univ i₂)
          (Finset.prod_eq_zero (mem_univ i₁) (by simp [hlt, hi₁, hi₂]))
      · exact Finset.prod_eq_zero (mem_univ i₁)
          (Finset.prod_eq_zero (mem_univ i₂) (by simp [hgt, hi₁, hi₂]))
    · push Not at hex
      have hsum : (∑ i : Fin k, if b i then (1 : MvPolynomial (Fin M) K) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hex i]
      rw [hsum, zero_mul]

theorem booleanSum_padFormula {N k K_max : ℕ} (hk : k ≤ K_max)
    (F : Formula (arithSignature K) (N + k)) :
    booleanSum K_max (fPoly (padFormula hk F)) = booleanSum k (fPoly F) := by
  classical
  rw [booleanSum, booleanSum]
  let splitEquiv : (Fin k → Bool) × (Fin (K_max - k) → Bool) ≃ (Fin K_max → Bool) :=
    { toFun := fun p j => if h : j.val < k then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - k, by omega⟩
      invFun := fun e => (fun i => e ⟨i.val, by omega⟩, fun j => e ⟨k + j.val, by omega⟩)
      left_inv := fun ⟨e₁, e₂⟩ => Prod.ext
        (funext fun i => by simp [i.isLt])
        (funext fun j => by
          have hnot : ¬(k + j.val < k) := by omega
          simp [hnot])
      right_inv := fun e => funext fun j => by
        by_cases h : j.val < k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  rw [← splitEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  have hterm (e₂ : Fin (K_max - k) → Bool) :
      projection (booleanAssignment (splitEquiv (e₁, e₂))) (fPoly (padFormula hk F)) =
        projection (booleanAssignment e₁) (fPoly F) *
          ∏ j : Fin (K_max - k), if e₂ j then 0 else 1 := by
    simp only [padFormula, fPoly_mul, fPoly_rename, fPoly_fProdFin, map_mul, map_prod]
    congr 1
    · rw [projection, aeval_rename, projection]
      congr 1
      refine algHom_ext fun i => ?_
      simp only [Function.comp_apply, aeval_X, booleanAssignment]
      induction i using Fin.addCases with
      | left a =>
        have ha : (Fin.castAdd k a).val < N := a.isLt
        have hcast : (⟨(Fin.castAdd k a).val, by omega⟩ : Fin (N + K_max)) = Fin.castAdd K_max a :=
          Fin.ext rfl
        simp only [ha, ↓reduceDIte, hcast, Fin.append_left, Sum.elim_inl]
      | right b =>
        have hb : ¬((Fin.natAdd N b).val < N) := by simp
        have hnat : (⟨(Fin.natAdd N b).val, by omega⟩ : Fin (N + K_max)) =
            Fin.natAdd N ⟨b.val, by omega⟩ := Fin.ext rfl
        simp only [hb, ↓reduceDIte, hnat, Fin.append_right, Sum.elim_inr, splitEquiv,
          Equiv.coe_fn_mk, b.isLt, Fin.eta]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hnat : (⟨N + k + j.val, by omega⟩ : Fin (N + K_max)) =
          Fin.natAdd N ⟨k + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [fPoly_add, fPoly_mul, fPoly_const, fPoly_input, map_add, map_mul,
        projection_C, projection_X, hnat, booleanAssignment, Fin.append_right, Sum.elim_inr,
        splitEquiv, Equiv.coe_fn_mk, show ¬(k + j.val < k) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
      cases e₂ j <;> simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single (fun _ : Fin (K_max - k) => false)]
  · simp
  · intro e₂ _ hne
    have hex : ∃ j : Fin (K_max - k), e₂ j = true := by
      by_contra hall
      push Not at hall
      apply hne
      funext j
      cases hj : e₂ j
      · rfl
      · exact absurd hj (hall j)
    obtain ⟨j, hj⟩ := hex
    rw [Finset.prod_eq_zero (mem_univ j) (by simp [hj]), mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- Associativity of `booleanSum`: collapsing two nested Boolean sums into one. -/
theorem booleanSum_booleanSum {N m₁ m₂ : ℕ} (P : MvPolynomial (Fin ((N + m₁) + m₂)) K) :
    booleanSum m₁ (booleanSum m₂ P) =
      booleanSum (m₁ + m₂) (rename (finCongr (Nat.add_assoc N m₁ m₂)) P) := by
  classical
  rw [booleanSum, booleanSum, booleanSum]
  simp_rw [map_sum]
  rw [← Fintype.sum_prod_type
    (f := fun p : (Fin m₁ → Bool) × (Fin m₂ → Bool) =>
      projection (booleanAssignment p.1) (projection (booleanAssignment p.2) P))]
  let eBool : (Fin m₁ → Bool) × (Fin m₂ → Bool) ≃ (Fin (m₁ + m₂) → Bool) :=
    { toFun := fun p j => Fin.addCases p.1 p.2 j
      invFun := fun e => (fun i => e (Fin.castAdd m₂ i), fun j => e (Fin.natAdd m₁ j))
      left_inv := fun ⟨e₁, e₂⟩ => Prod.ext
        (funext fun i => by simp)
        (funext fun j => by simp)
      right_inv := fun e => funext fun j => by
        induction j using Fin.addCases <;> simp }
  rw [← eBool.sum_comp]
  refine Finset.sum_congr rfl fun ⟨e₁, e₂⟩ _ => ?_
  rw [projection_projection, projection, projection, aeval_rename]
  congr 1
  refine algHom_ext fun i => ?_
  simp only [Function.comp_apply, aeval_X]
  induction i using Fin.addCases with
  | left a =>
    induction a using Fin.addCases with
    | left x =>
      have h1 : finCongr (Nat.add_assoc N m₁ m₂) (Fin.castAdd m₂ (Fin.castAdd m₁ x)) =
          Fin.castAdd (m₁ + m₂) x := Fin.ext rfl
      simp [booleanAssignment, h1]
    | right y =>
      have h1 : finCongr (Nat.add_assoc N m₁ m₂) (Fin.castAdd m₂ (Fin.natAdd N y)) =
          Fin.natAdd N (Fin.castAdd m₂ y) := Fin.ext rfl
      simp [booleanAssignment, h1, eBool]
  | right z =>
    have h1 : finCongr (Nat.add_assoc N m₁ m₂) (Fin.natAdd (N + m₁) z) =
        Fin.natAdd N (Fin.natAdd m₁ z) := Fin.ext (by dsimp; omega)
    simp [booleanAssignment, h1, eBool]

end FormulaEval

/-! ### Strassen Homogenization on Straight-Line Arithmetic Programs -/

section StrassenHomogenization

variable {K : Type*} [CommRing K]

private theorem totalDegree_X_le' {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ K).totalDegree ≤ 1 :=
  (totalDegree_monomial_le (Finsupp.single i 1) (1 : K)).trans (by simp)

/-- Multiplicative convolution for `MvPolynomial.homogeneousComponent`. -/
private theorem homogeneousComponent_mul {σ : Type*} (d : ℕ) (p q : MvPolynomial σ K) :
    homogeneousComponent d (p * q) =
      ∑ a ∈ Finset.range (d + 1), homogeneousComponent a p * homogeneousComponent (d - a) q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_sum, coeff_mul]
  simp_rw [coeff_mul, coeff_homogeneousComponent]
  have hdeg_add (x y : σ →₀ ℕ) : (x + y).degree = x.degree + y.degree := by
    simp [Finsupp.degree]
  by_cases hm : m.degree = d
  · rw [ite_eq_left_iff.2 fun h => absurd hm h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    have hdeg : xy.1.degree + xy.2.degree = d := by
      rw [← hdeg_add, Finset.mem_antidiagonal.1 hxy, hm]
    rw [Finset.sum_eq_single xy.1.degree]
    · have h2 : xy.2.degree = d - xy.1.degree := by omega
      simp [h2]
    · intro a _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.2 (by omega)) hnot
  · rw [ite_eq_right_iff.2 fun h => absurd h hm]
    symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun xy hxy => ?_
    have ha_le : a ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hdeg : xy.1.degree + xy.2.degree = m.degree := by
      rw [← hdeg_add, Finset.mem_antidiagonal.1 hxy]
    by_cases h1 : xy.1.degree = a
    · have h2 : xy.2.degree ≠ d - a := by omega
      simp [h2]
    · simp [h1]

/-- Degree-1 homogeneous component equals `∑ j, C (coeff (single j 1) p) * X j`. -/
private theorem homogeneousComponent_one_eq_sum {N : ℕ} (p : MvPolynomial (Fin N) K) :
    homogeneousComponent 1 p = ∑ j : Fin N, C (p.coeff (Finsupp.single j 1)) * X j := by
  classical
  ext m
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp_rw [coeff_C_mul, coeff_X]
  by_cases hm : m.degree = 1
  · rw [ite_eq_left_iff.2 fun h => absurd hm h]
    have hsum1 : m.sum (fun _ k => k) = 1 := hm
    have hne0 : m ≠ 0 := fun h => by subst h; simp at hsum1
    obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.2 hne0
    have hmj₀_pos : 1 ≤ m j₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj₀)
    have hmj₀_le : m j₀ ≤ 1 := by
      rw [← hsum1, Finsupp.sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀
    have hmj₀ : m j₀ = 1 := by omega
    have hrest : ∀ i : Fin N, i ≠ j₀ → m i = 0 := by
      intro i hi
      by_contra hnz
      have hi_mem : i ∈ m.support := Finsupp.mem_support_iff.2 hnz
      have hge2 : m j₀ + m i ≤ m.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        have hsub : ({j₀, i} : Finset (Fin N)) ⊆ m.support := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m x) hsub
          (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hi.symm] at this
      have : 1 ≤ m i := Nat.pos_of_ne_zero hnz
      omega
    have hm_eq : m = Finsupp.single j₀ 1 := by
      ext i
      by_cases hi : i = j₀
      · subst hi; simp [hmj₀]
      · rw [hrest i hi, Finsupp.single_eq_of_ne hi]
    rw [Finset.sum_eq_single j₀]
    · simp [hm_eq]
    · intro j _ hne
      have hne_s : Finsupp.single j 1 ≠ m := by
        intro h
        have := congrArg (fun f : Fin N →₀ ℕ => f j) h
        simp [hm_eq, Finsupp.single_eq_of_ne hne] at this
      simp [hne_s]
    · intro h; exact absurd (mem_univ j₀) h
  · rw [ite_eq_right_iff.2 fun h => absurd h hm]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : Finsupp.single j 1 ≠ m := by
      intro h
      apply hm
      rw [← h]
      simp [Finsupp.degree_single]
    simp [hne]

/-- Polynomial evaluated at wire `w` of an arithmetic program `p`. -/
noncomputable def progWirePoly {N s : ℕ} (p : Program (arithSignature K) N s)
    (w : Wire N s) : MvPolynomial (Fin N) K :=
  p.trace (arithInterpretationWith K C) X w

/-- Degree-`d` homogeneous component at wire `w` of `p`. -/
noncomputable def progHomog {N s : ℕ} (p : Program (arithSignature K) N s)
    (w : Wire N s) (d : ℕ) : MvPolynomial (Fin N) K :=
  homogeneousComponent d (progWirePoly p w)

theorem progHomog_eq {N s : ℕ} (p : Program (arithSignature K) N s) (w : Wire N s) (d : ℕ) :
    progHomog p w d = homogeneousComponent d (p.trace (arithInterpretationWith K C) X w) := by rfl

/-- Constant term `c₀(w)` at wire `w` of `p`. -/
noncomputable def progC0 {N s : ℕ} (p : Program (arithSignature K) N s)
    (w : Wire N s) : K :=
  (progWirePoly p w).coeff 0

/-- Linear coefficients `α(w, j)` at wire `w` of `p`. -/
noncomputable def progAlpha {N s : ℕ} (p : Program (arithSignature K) N s)
    (w : Wire N s) (j : Fin N) : K :=
  (progWirePoly p w).coeff (Finsupp.single j 1)

theorem progHomog_zero {N s : ℕ} (p : Program (arithSignature K) N s) (w : Wire N s) :
    progHomog p w 0 = C (progC0 p w) :=
  homogeneousComponent_zero _

theorem progHomog_one {N s : ℕ} (p : Program (arithSignature K) N s) (w : Wire N s) :
    progHomog p w 1 = ∑ j : Fin N, C (progAlpha p w j) * X j :=
  homogeneousComponent_one_eq_sum _

/-- Lift a bilinear table `β` from `Wire N s` to `Wire N (s + 1)` by extending with `0` on the
last gate. -/
private def liftBeta {N s : ℕ} (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K)
    (w : Wire N s) (d a : ℕ) (u v : Wire N (s + 1)) : K :=
  match u, v with
  | .input i, .input j => β w d a (.input i) (.input j)
  | .input i, .gate g =>
    if h : g.val < s then β w d a (.input i) (.gate ⟨g.val, h⟩) else 0
  | .gate g, .input j =>
    if h : g.val < s then β w d a (.gate ⟨g.val, h⟩) (.input j) else 0
  | .gate g₁, .gate g₂ =>
    if h₁ : g₁.val < s then
      if h₂ : g₂.val < s then β w d a (.gate ⟨g₁.val, h₁⟩) (.gate ⟨g₂.val, h₂⟩) else 0
    else 0

private theorem liftBeta_castSucc {N s : ℕ}
    (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K)
    (w : Wire N s) (d a : ℕ) (u v : Wire N s) :
    liftBeta β w d a u.castSucc v.castSucc = β w d a u v := by
  cases u <;> cases v <;> simp [liftBeta]

private theorem liftBeta_last_left {N s : ℕ}
    (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K)
    (w : Wire N s) (d a : ℕ) (v : Wire N (s + 1)) :
    liftBeta β w d a (.gate (Fin.last s)) v = 0 := by
  cases v <;> simp [liftBeta]

private theorem liftBeta_last_right {N s : ℕ}
    (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K)
    (w : Wire N s) (d a : ℕ) (u : Wire N (s + 1)) :
    liftBeta β w d a u (.gate (Fin.last s)) = 0 := by
  cases u <;> simp [liftBeta]

/-- Recursive Strassen homogenization coefficients `β p w d a u v : K` expanding degree `d ≥ 2`
homogeneous components as bilinear combinations of strictly smaller degrees. -/
noncomputable def progBeta {N : ℕ} :
    ∀ {s : ℕ} (_ : Program (arithSignature K) N s),
      Wire N s → ℕ → ℕ → Wire N s → Wire N s → K
  | 0, .empty => fun _ _ _ _ _ => 0
  | s + 1, .gate q line =>
    let prev := progBeta q
    fun w d a u v =>
      match w with
      | .input i => liftBeta prev (.input i) d a u v
      | .gate g =>
        if h : g.val < s then liftBeta prev (.gate ⟨g.val, h⟩) d a u v
        else
          match line with
          | ⟨.const _, _⟩ => 0
          | ⟨.add, wires⟩ =>
            liftBeta prev (wires 0) d a u v + liftBeta prev (wires 1) d a u v
          | ⟨.mul, wires⟩ =>
            progC0 q (wires 0) * liftBeta prev (wires 1) d a u v +
            progC0 q (wires 1) * liftBeta prev (wires 0) d a u v +
            if u = (wires 0).castSucc ∧ v = (wires 1).castSucc then 1 else 0

private theorem sum_liftBeta {N s : ℕ} (q : Program (arithSignature K) N s)
    (line : Line (arithSignature K) N s)
    (β : Wire N s → ℕ → ℕ → Wire N s → Wire N s → K) (w : Wire N s) (d a : ℕ) :
    (∑ u : Wire N (s + 1), ∑ v : Wire N (s + 1),
      C (liftBeta β w d a u v) * progHomog (q.gate line) u a *
        progHomog (q.gate line) v (d - a)) =
      ∑ u : Wire N s, ∑ v : Wire N s,
        C (β w d a u v) * progHomog q u a * progHomog q v (d - a) := by
  rw [Wire.sum_succ]
  have hlast_u : (∑ v : Wire N (s + 1),
      C (liftBeta β w d a (.gate (Fin.last s)) v) *
        progHomog (q.gate line) (.gate (Fin.last s)) a *
        progHomog (q.gate line) v (d - a)) = 0 := by
    refine Finset.sum_eq_zero fun v _ => by simp [liftBeta_last_left]
  rw [hlast_u, add_zero]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Wire.sum_succ]
  simp only [liftBeta_last_right, map_zero, zero_mul, add_zero, liftBeta_castSucc]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [progHomog, progWirePoly, Program.trace_gate_castSucc]

/-- **Strassen Homogenization Identity**: for every arithmetic program `p`, every wire `w`, and
every degree `d ≥ 2`,
`H(w, d) = ∑_{1 ≤ a < d} ∑_{u, v} β(w, d, a, u, v) * H(u, a) * H(v, d - a)`. -/
theorem progHomog_eq_bilinear {N : ℕ} :
    ∀ {s : ℕ} (p : Program (arithSignature K) N s) (w : Wire N s) {d : ℕ} (_ : 2 ≤ d),
      progHomog p w d =
        ∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N s, ∑ v : Wire N s,
          C (progBeta p w d a u v) * progHomog p u a * progHomog p v (d - a) := by
  intro s p
  induction p with
  | empty =>
    intro w d hd
    cases w with
    | input i =>
      have hdeg : (X i : MvPolynomial (Fin N) K).totalDegree < d :=
        (totalDegree_X_le' i).trans_lt (by omega)
      simp only [progHomog, progWirePoly, Program.trace_input,
        homogeneousComponent_eq_zero d _ hdeg, progBeta, map_zero, zero_mul, Finset.sum_const_zero]
    | gate g => exact g.elim0
  | @gate s q line ih =>
    intro w d hd
    cases w with
    | input i =>
      have hprev := ih (.input i) hd
      simp only [progBeta, sum_liftBeta]
      rw [← hprev]
      simp [progHomog, progWirePoly, Program.trace_input]
    | gate g =>
      by_cases hg : g.val < s
      · let g' : Fin s := ⟨g.val, hg⟩
        have hcast : (Wire.gate g : Wire N (s + 1)) = (Wire.gate g').castSucc := rfl
        have hprev := ih (.gate g') hd
        have hbeta (a : ℕ) (u v : Wire N (s + 1)) :
            progBeta (q.gate line) (.gate g) d a u v =
              liftBeta (progBeta q) (.gate g') d a u v := by
          simp [progBeta, hg, g']
        simp_rw [hbeta, sum_liftBeta]
        rw [← hprev, hcast]
        simp [progHomog, progWirePoly]
      · have hglast : g = Fin.last s := Fin.ext (by have := g.isLt; simp [Fin.last]; omega)
        subst hglast
        rcases line with ⟨op, wires⟩
        have htrace : progWirePoly (q.gate ⟨op, wires⟩) (.gate (Fin.last s)) =
            arithInterpretationWith K C op (fun j => progWirePoly q (wires j)) := by
          simp [progWirePoly, Program.trace, Line.eval, Function.comp_def]
        cases op with
        | const c =>
          have hdeg : (C c : MvPolynomial (Fin N) K).totalDegree < d := by
            rw [totalDegree_C]; omega
          simp only [progHomog, htrace, arithInterpretationWith_const,
            homogeneousComponent_eq_zero d _ hdeg]
          symm
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
            Finset.sum_eq_zero fun v _ => ?_
          simp [progBeta]
        | add =>
          have hstep : progHomog (q.gate ⟨.add, wires⟩) (.gate (Fin.last s)) d =
              progHomog q (wires 0) d + progHomog q (wires 1) d := by
            simp only [progHomog, htrace, arithInterpretationWith_add, map_add]
          rw [hstep, ih (wires 0) hd, ih (wires 1) hd]
          simp_rw [← sum_liftBeta q ⟨.add, wires⟩ (progBeta q) (wires 0),
            ← sum_liftBeta q ⟨.add, wires⟩ (progBeta q) (wires 1)]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => ?_
          have hbeta : progBeta (q.gate ⟨.add, wires⟩) (.gate (Fin.last s)) d a u v =
              liftBeta (progBeta q) (wires 0) d a u v +
              liftBeta (progBeta q) (wires 1) d a u v := by
            simp [progBeta]
          rw [hbeta, map_add]
          ring
        | mul =>
          have hstep : progHomog (q.gate ⟨.mul, wires⟩) (.gate (Fin.last s)) d =
              C (progC0 q (wires 0)) * progHomog q (wires 1) d +
              C (progC0 q (wires 1)) * progHomog q (wires 0) d +
              ∑ a ∈ Finset.Ico 1 d,
                progHomog q (wires 0) a * progHomog q (wires 1) (d - a) := by
            simp only [progHomog, htrace, arithInterpretationWith_mul]
            rw [homogeneousComponent_mul d, Finset.sum_range_succ, Nat.sub_self]
            have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
              ext a; simp only [mem_range, mem_insert, mem_Ico]; omega
            have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 d := by simp
            rw [hrange, Finset.sum_insert hnot0, Nat.sub_zero,
              show homogeneousComponent 0 (progWirePoly q (wires 0)) =
                C (progC0 q (wires 0)) from homogeneousComponent_zero _,
              show homogeneousComponent 0 (progWirePoly q (wires 1)) =
                C (progC0 q (wires 1)) from homogeneousComponent_zero _]
            ring
          rw [hstep, ih (wires 1) hd, ih (wires 0) hd]
          have hterm1 : C (progC0 q (wires 0)) *
              (∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N s, ∑ v : Wire N s,
                C (progBeta q (wires 1) d a u v) * progHomog q u a * progHomog q v (d - a)) =
              ∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N (s + 1), ∑ v : Wire N (s + 1),
                C (progC0 q (wires 0) * liftBeta (progBeta q) (wires 1) d a u v) *
                  progHomog (q.gate ⟨.mul, wires⟩) u a *
                  progHomog (q.gate ⟨.mul, wires⟩) v (d - a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← sum_liftBeta q ⟨.mul, wires⟩ (progBeta q) (wires 1) d a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by rw [map_mul]; ring
          have hterm2 : C (progC0 q (wires 1)) *
              (∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N s, ∑ v : Wire N s,
                C (progBeta q (wires 0) d a u v) * progHomog q u a * progHomog q v (d - a)) =
              ∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N (s + 1), ∑ v : Wire N (s + 1),
                C (progC0 q (wires 1) * liftBeta (progBeta q) (wires 0) d a u v) *
                  progHomog (q.gate ⟨.mul, wires⟩) u a *
                  progHomog (q.gate ⟨.mul, wires⟩) v (d - a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← sum_liftBeta q ⟨.mul, wires⟩ (progBeta q) (wires 0) d a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by rw [map_mul]; ring
          have hterm3 : (∑ a ∈ Finset.Ico 1 d,
              progHomog q (wires 0) a * progHomog q (wires 1) (d - a)) =
              ∑ a ∈ Finset.Ico 1 d, ∑ u : Wire N (s + 1), ∑ v : Wire N (s + 1),
                C (if u = (wires 0).castSucc ∧ v = (wires 1).castSucc then (1 : K) else 0) *
                  progHomog (q.gate ⟨.mul, wires⟩) u a *
                  progHomog (q.gate ⟨.mul, wires⟩) v (d - a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single (wires 0).castSucc]
            · rw [Finset.sum_eq_single (wires 1).castSucc]
              · simp [progHomog, progWirePoly, Program.trace_gate_castSucc]
              · intro v _ hne; simp [hne]
              · intro h; exact absurd (mem_univ _) h
            · intro u _ hne
              refine Finset.sum_eq_zero fun v _ => by simp [hne]
            · intro h; exact absurd (mem_univ _) h
          rw [hterm1, hterm2, hterm3]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => ?_
          have hbeta : progBeta (q.gate ⟨.mul, wires⟩) (.gate (Fin.last s)) d a u v =
              progC0 q (wires 0) * liftBeta (progBeta q) (wires 1) d a u v +
              progC0 q (wires 1) * liftBeta (progBeta q) (wires 0) d a u v +
              if u = (wires 0).castSucc ∧ v = (wires 1).castSucc then 1 else 0 := by
            simp [progBeta]
          rw [hbeta, map_add, map_add]
          ring

end StrassenHomogenization

end Cslib.Circuits.Arithmetic
