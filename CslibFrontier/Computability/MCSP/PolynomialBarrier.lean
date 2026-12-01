/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.MCSP.CommunicationCut
public import CslibFrontier.Computability.MCSP.Restrictions
public import CslibFrontier.Foundations.Data.BitString.Affine
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.Data.Code.ReedMuller
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-degree Reed–Muller test and linear-size circuits

The computable Reed–Muller degree test `isDeg d m` and its linear-size De Morgan circuit/formula
constructions are original to this formalization, while [KabanetsCai2000] and
[OliveiraPichSanthanam2019] are cited for MCSP/GapMCSP and [Reed1954] and [Muller1954] for
Reed–Muller polynomial spaces over `𝔽₂`.

We define the computable `𝔽₂`-algebraic-degree-`≤ d` test `isDegFn d m` (and its `2 ^ m`-bit
truth-table form `isDeg d m`) and prove that for fixed `d`:
1. Via `Cslib.BitString.bitEquiv`, `isDegFn d m f = true` holds if and only if the `ZMod 2`
   evaluation table of `f` belongs to `Cslib.Code.reedMuller (ZMod 2) m d`
   (`isDegFn_eq_true_iff_mem_reedMuller`, `isDeg_eq_true_iff_mem_reedMuller`);
2. `isDegFn d m` is closed under XOR, complement, and degree addition under AND, and accepts every
   constant, linear (`a ⬝ᵥ z`), and rank-1 quadratic function (`isDegFn_two_rankOneQuad`);
3. `isDeg d m` is invariant under every invertible `𝔽₂`-affine bijection
   `e : BitString m ≃ BitString m` with `IsAffine e` (`isDeg_agl_invariant`), output complement
   (`isDeg_notTable`), and De Morgan truth-table duality (`isDeg_dualTable`);
4. `isDeg d m` accepts `2 ^ rmDim d m` truth tables (`card_accepting_isDeg`), and at `d = 2`
   satisfies `(acceptingTables (isDeg 2 m)).card ≤ 2 ^ descriptionBitBound m`
   (`card_accepting_isDeg2_le_mcspBound`);
5. `isDeg d m` has De Morgan circuits of size linear in `2 ^ m` (`complexity_isDeg_le`:
   `≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d`, hence `≤ 10 * 2 ^ m + m ^ 2` at `d = 2`) and
   De Morgan formulas of leaf size linear in `2 ^ m` (`formulaSize_isDeg_le`:
   `≤ 2 * 4 ^ d * 2 ^ m`, hence `≤ 32 * 2 ^ m` at `d = 2`).

We also exhibit explicit point (`pointFn` for `d < m` and `3 ≤ m`), cubic (`monomial3`), and
9-bit prefix (`CommunicationCut.probe`) witnesses accepted by `mcspSquare` and rejected by
`isDeg 2` (or `isDeg d`).

## Main definitions

* `Cslib.MCSP.PolynomialBarrier.isDegFn`, `Cslib.MCSP.PolynomialBarrier.isDeg`: computable
  `𝔽₂`-degree-`≤ d` test on `BooleanFunction m` and `2 ^ m`-bit truth tables.
* `Cslib.MCSP.PolynomialBarrier.rmDim`: Reed–Muller `𝔽₂`-dimension `∑ j ≤ d, m.choose j`.
* `Cslib.MCSP.PolynomialBarrier.pointFn`, `Cslib.MCSP.PolynomialBarrier.monomial3`: explicit
  separation functions against fixed-degree tests.

## Main results

* `Cslib.MCSP.PolynomialBarrier.isDegFn_eq_true_iff_mem_reedMuller`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_eq_true_iff_mem_reedMuller`: equivalence between the
  computable cofactor test and `Cslib.Code.reedMuller (ZMod 2) m d`.
* `Cslib.MCSP.PolynomialBarrier.isDegFn_two_rankOneQuad`: rank-1 quadratic functions have degree
  at most `2`.
* `Cslib.MCSP.PolynomialBarrier.isDeg_agl_invariant`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_dualTable`: invariance under `AGL(m, 𝔽₂)` and De Morgan
  truth-table duality.
* `Cslib.MCSP.PolynomialBarrier.card_accepting_isDeg`,
  `Cslib.MCSP.PolynomialBarrier.card_accepting_isDeg2_le_mcspBound`: exact count `2 ^ rmDim d m`
  and MCSP sparsity bound at degree `2`.
* `Cslib.MCSP.PolynomialBarrier.complexity_isDeg_le`,
  `Cslib.MCSP.PolynomialBarrier.complexity_isDeg2_le`,
  `Cslib.MCSP.PolynomialBarrier.formulaSize_isDeg_le`,
  `Cslib.MCSP.PolynomialBarrier.formulaSize_isDeg2_le`: linear De Morgan circuit and formula size
  upper bounds for `isDeg d m`.
* `Cslib.MCSP.PolynomialBarrier.mcspSquare_ne_isDeg_of_pointFn`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_monomial3_false`,
  `Cslib.MCSP.PolynomialBarrier.isDeg_prefix_probe_sep_32`: explicit separations against
  `mcspSquare`.

## References

* [I. S. Reed, *A class of multiple-error-correcting codes and the decoding scheme*][Reed1954]
* [D. E. Muller, *Application of Boolean algebra to switching circuit design and to error
  detection*][Muller1954]
* [V. Kabanets, J.-Y. Cai, *Circuit minimization problem*][KabanetsCai2000]
* [I. C. Oliveira, J. Pich, R. Santhanam, *Hardness magnification near state-of-the-art lower
  bounds*][OliveiraPichSanthanam2019]
-/

public section

namespace Cslib.MCSP.PolynomialBarrier

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.CommunicationCut

/-! ### Recursive `𝔽₂`-degree-`≤ d` test and algebraic closure -/

/-- Recursive `𝔽₂`-algebraic-degree-`≤ d` test for a Boolean function `f : BitString m → Bool`. -/
@[expose] def isDegFn : (d m : ℕ) → BooleanFunction m → Bool
  | 0, _, f => decide (∀ z, f z = f 0)
  | _ + 1, 0, _ => true
  | d + 1, m + 1, f =>
      isDegFn (d + 1) m (fun y => f (Fin.cons false y)) &&
      isDegFn d m (fun y => f (Fin.cons false y) ^^ f (Fin.cons true y))

/-- Truth-table formulation of the `𝔽₂`-degree-`≤ d` test on `2 ^ m`-bit strings. -/
@[expose] def isDeg (d m : ℕ) : BooleanFunction (2 ^ m) :=
  fun T => isDegFn d m ((MCSP.truthTable m).symm T)

/-- Evaluating `isDeg d m` on `MCSP.truthTable m f` recovers `isDegFn d m f`. -/
@[simp] theorem isDeg_truthTable (d m : ℕ) (f : BooleanFunction m) :
    isDeg d m (MCSP.truthTable m f) = isDegFn d m f := by
  simp [isDeg]

private theorem bitEquiv_comp_cons {m : ℕ} (a : ZMod 2) (y : Fin m → ZMod 2) :
    bitEquiv ∘ Fin.cons a y = Fin.cons (bitEquiv a) (bitEquiv ∘ y) := by
  ext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem bitEquiv_symm_xor (a b : Bool) :
    bitEquiv.symm (a ^^ b) = bitEquiv.symm a + bitEquiv.symm b := by
  cases a <;> cases b <;> decide

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def tailDegExp {m : ℕ} (s : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => s i.succ)

private theorem tailDegExp_apply {m : ℕ} (s : Fin (m + 1) →₀ ℕ) (i : Fin m) :
    tailDegExp s i = s i.succ := rfl

private theorem tailDegExp_sum_add {m : ℕ} (s : Fin (m + 1) →₀ ℕ) :
    (tailDegExp s).sum (fun _ e => e) + s 0 = s.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fin.sum_univ_succ]
  simp [tailDegExp_apply, add_comm]

private theorem eval_cons_monomial {m : ℕ} (a : ZMod 2) (y : Fin m → ZMod 2)
    (s : Fin (m + 1) →₀ ℕ) (c : ZMod 2) :
    MvPolynomial.eval (Fin.cons a y) (MvPolynomial.monomial s c) =
      c * (a ^ s 0 *
        MvPolynomial.eval y (MvPolynomial.monomial (tailDegExp s) (1 : ZMod 2))) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp [tailDegExp_apply]

private theorem eval_cons_zero_poly {m : ℕ} (P : MvPolynomial (Fin (m + 1)) (ZMod 2))
    (y : Fin m → ZMod 2) :
    MvPolynomial.eval (Fin.cons (0 : ZMod 2) y) P =
      MvPolynomial.eval y
        (∑ s ∈ P.support.filter (fun s => s 0 = 0),
          MvPolynomial.monomial (tailDegExp s) (P.coeff s)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not P.support (fun s => s 0 = 0)]
  have hZero :
      ∑ s ∈ P.support.filter (fun s => ¬s 0 = 0),
          MvPolynomial.eval (Fin.cons (0 : ZMod 2) y)
            (MvPolynomial.monomial s (P.coeff s)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hNe : s 0 ≠ 0 := (Finset.mem_filter.mp hs).2
    rw [eval_cons_monomial, zero_pow hNe, zero_mul, mul_zero]
  rw [hZero, add_zero]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hZ : s 0 = 0 := (Finset.mem_filter.mp hs).2
  rw [eval_cons_monomial, hZ, pow_zero, one_mul, MvPolynomial.eval_monomial,
    MvPolynomial.eval_monomial, one_mul]

private theorem eval_cons_one_poly {m : ℕ} (P : MvPolynomial (Fin (m + 1)) (ZMod 2))
    (y : Fin m → ZMod 2) :
    MvPolynomial.eval (Fin.cons (1 : ZMod 2) y) P =
      MvPolynomial.eval y
        (∑ s ∈ P.support.filter (fun s => s 0 = 0),
          MvPolynomial.monomial (tailDegExp s) (P.coeff s)) +
      MvPolynomial.eval y
        (∑ s ∈ P.support.filter (fun s => ¬s 0 = 0),
          MvPolynomial.monomial (tailDegExp s) (P.coeff s)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum, map_sum,
    ← Finset.sum_filter_add_sum_filter_not P.support (fun s => s 0 = 0)]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_ <;>
    rw [eval_cons_monomial, one_pow, one_mul, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial, one_mul]

private theorem totalDegree_sum_tailDegExp_le {m d k : ℕ}
    (P : MvPolynomial (Fin (m + 1)) (ZMod 2)) (p : (Fin (m + 1) →₀ ℕ) → Prop)
    [DecidablePred p]
    (hk : ∀ s ∈ P.support.filter p, k ≤ s 0) (hP : P.totalDegree ≤ d + k) :
    (∑ s ∈ P.support.filter p, MvPolynomial.monomial (tailDegExp s) (P.coeff s)).totalDegree ≤
      d := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsSupp : s ∈ P.support := (Finset.mem_filter.mp hs).1
  have hDeg : s.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hsSupp
  have hSum : (tailDegExp s).sum (fun _ => id) + s 0 = s.sum (fun _ e => e) :=
    tailDegExp_sum_add s
  have hS0 := hk s hs
  omega

/-- `isDegFn d m f = true` holds if and only if the `ZMod 2` evaluation table of `f` (via
`bitEquiv`) is a codeword of the Reed–Muller code `Cslib.Code.reedMuller (ZMod 2) m d`. -/
theorem isDegFn_eq_true_iff_mem_reedMuller {d m : ℕ} {f : BooleanFunction m} :
    isDegFn d m f = true ↔
      (fun x : Fin m → ZMod 2 => bitEquiv.symm (f (bitEquiv ∘ x))) ∈
        Cslib.Code.reedMuller (ZMod 2) m d := by
  rw [Cslib.Code.mem_reedMuller]
  induction m generalizing d with
  | zero =>
    constructor
    · intro _
      refine ⟨MvPolynomial.C (bitEquiv.symm (f 0)), by simp, ?_⟩
      funext x
      simp [Subsingleton.elim (bitEquiv ∘ x) (0 : BitString 0)]
    · intro _
      cases d with
      | zero =>
        simp only [isDegFn, decide_eq_true_eq]
        intro z
        exact congrArg f (Subsingleton.elim z 0)
      | succ d => rfl
  | succ m ih =>
    cases d with
    | zero =>
      constructor
      · intro h
        have hConst : ∀ z, f z = f 0 := decide_eq_true_eq.mp h
        refine ⟨MvPolynomial.C (bitEquiv.symm (f 0)), by simp, ?_⟩
        funext x
        simp [hConst (bitEquiv ∘ x)]
      · rintro ⟨P, hP, hEval⟩
        refine decide_eq_true (fun z => ?_)
        have hConstEval : ∀ x₁ x₂ : Fin (m + 1) → ZMod 2,
            MvPolynomial.eval x₁ P = MvPolynomial.eval x₂ P := fun x₁ x₂ => by
          conv_lhs => rw [P.as_sum]
          conv_rhs => rw [P.as_sum]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hLe : s.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
          have hS0 : s = 0 := by
            ext i
            by_contra hi
            have hiMem : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
            have hiLe : s i ≤ s.sum (fun _ e => e) :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiMem
            have hZero : s i = 0 := by omega
            exact hi hZero
          simp [hS0]
        have hz : bitEquiv.symm (f z) = bitEquiv.symm (f 0) := by
          have hE1 : MvPolynomial.eval (bitEquiv.symm ∘ z) P = bitEquiv.symm (f z) := by
            simpa [Function.comp_def] using congrFun hEval (bitEquiv.symm ∘ z)
          have hZeroComp : (bitEquiv ∘ fun _ : Fin (m + 1) => (0 : ZMod 2)) =
              (0 : BitString (m + 1)) := by
            funext i
            rfl
          have hE0 : MvPolynomial.eval (fun _ : Fin (m + 1) => (0 : ZMod 2)) P =
              bitEquiv.symm (f 0) := by
            simpa [hZeroComp] using congrFun hEval (fun _ => (0 : ZMod 2))
          rw [← hE1, ← hE0]
          exact hConstEval _ _
        exact bitEquiv.symm.injective hz
    | succ d =>
      let f₀ : BooleanFunction m := fun y => f (Fin.cons false y)
      let f₁ : BooleanFunction m := fun y => f (Fin.cons false y) ^^ f (Fin.cons true y)
      change isDegFn (d + 1) m f₀ && isDegFn d m f₁ = true ↔ _
      rw [Bool.and_eq_true]
      have hIH₀ := ih (d := d + 1) (f := f₀)
      have hIH₁ := ih (d := d) (f := f₁)
      constructor
      · rintro ⟨h0, h1⟩
        obtain ⟨P₀, hP₀, hE₀⟩ := hIH₀.mp h0
        obtain ⟨P₁, hP₁, hE₁⟩ := hIH₁.mp h1
        refine ⟨MvPolynomial.rename Fin.succ P₀ +
            MvPolynomial.X 0 * MvPolynomial.rename Fin.succ P₁, ?_, ?_⟩
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_rename_le Fin.succ P₀).trans hP₀
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hX : (MvPolynomial.X (0 : Fin (m + 1)) :
                MvPolynomial (Fin (m + 1)) (ZMod 2)).totalDegree ≤ 1 :=
              (MvPolynomial.totalDegree_X (0 : Fin (m + 1))).le
            have hR : (MvPolynomial.rename Fin.succ P₁).totalDegree ≤ d :=
              (MvPolynomial.totalDegree_rename_le Fin.succ P₁).trans hP₁
            omega
        · funext x
          let y : Fin m → ZMod 2 := Fin.tail x
          have hxCons : Fin.cons (x 0) y = x := Fin.cons_self_tail x
          have hXEval : MvPolynomial.eval x
              (MvPolynomial.rename Fin.succ P₀ +
                MvPolynomial.X 0 * MvPolynomial.rename Fin.succ P₁) =
              MvPolynomial.eval y P₀ + x 0 * MvPolynomial.eval y P₁ := by
            simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename]
            rfl
          rcases zmod2_eq_zero_or_one (x 0) with h0 | h1
          · rw [hXEval, h0, zero_mul, add_zero, congrFun hE₀ y]
            rw [h0] at hxCons
            rw [← hxCons, bitEquiv_comp_cons]
            rfl
          · rw [hXEval, h1, one_mul, congrFun hE₀ y, congrFun hE₁ y]
            rw [h1] at hxCons
            rw [← hxCons, bitEquiv_comp_cons]
            have hB : bitEquiv (1 : ZMod 2) = true := rfl
            rw [hB]
            simp only [f₀, f₁, bitEquiv_symm_xor, ← add_assoc, zmod2_add_self, zero_add]
      · rintro ⟨P, hP, hEval⟩
        let P₀ : MvPolynomial (Fin m) (ZMod 2) :=
          ∑ s ∈ P.support.filter (fun s => s 0 = 0),
            MvPolynomial.monomial (tailDegExp s) (P.coeff s)
        let P₁ : MvPolynomial (Fin m) (ZMod 2) :=
          ∑ s ∈ P.support.filter (fun s => ¬s 0 = 0),
            MvPolynomial.monomial (tailDegExp s) (P.coeff s)
        refine ⟨hIH₀.mpr ⟨P₀, ?_, ?_⟩, hIH₁.mpr ⟨P₁, ?_, ?_⟩⟩
        · exact totalDegree_sum_tailDegExp_le P (fun s => s 0 = 0) (fun _ _ => Nat.zero_le _) hP
        · funext y
          change MvPolynomial.eval y P₀ = bitEquiv.symm (f (Fin.cons false (bitEquiv ∘ y)))
          rw [← eval_cons_zero_poly, congrFun hEval (Fin.cons 0 y), bitEquiv_comp_cons]
          rfl
        · refine totalDegree_sum_tailDegExp_le P (fun s => ¬s 0 = 0) (fun s hs => ?_) hP
          exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finset.mem_filter.mp hs).2)
        · funext y
          have h1 := eval_cons_one_poly P y
          have h0 := eval_cons_zero_poly P y
          change MvPolynomial.eval (Fin.cons 1 y) P =
              MvPolynomial.eval y P₀ + MvPolynomial.eval y P₁ at h1
          change MvPolynomial.eval (Fin.cons 0 y) P = MvPolynomial.eval y P₀ at h0
          have hP1 : MvPolynomial.eval y P₁ =
              MvPolynomial.eval (Fin.cons 0 y) P + MvPolynomial.eval (Fin.cons 1 y) P := by
            rw [h1, h0, ← add_assoc, zmod2_add_self, zero_add]
          rw [hP1, congrFun hEval (Fin.cons 0 y), congrFun hEval (Fin.cons 1 y),
            bitEquiv_comp_cons, bitEquiv_comp_cons]
          change bitEquiv.symm (f (Fin.cons false (bitEquiv ∘ y))) +
              bitEquiv.symm (f (Fin.cons true (bitEquiv ∘ y))) =
            bitEquiv.symm (f (Fin.cons false (bitEquiv ∘ y)) ^^
              f (Fin.cons true (bitEquiv ∘ y)))
          exact (bitEquiv_symm_xor _ _).symm

/-- `isDeg d m T = true` holds if and only if the `ZMod 2` truth-table function of `T` is a
codeword of `Cslib.Code.reedMuller (ZMod 2) m d`. -/
theorem isDeg_eq_true_iff_mem_reedMuller {d m : ℕ} {T : BitString (2 ^ m)} :
    isDeg d m T = true ↔
      (fun x : Fin m → ZMod 2 => bitEquiv.symm ((MCSP.truthTable m).symm T (bitEquiv ∘ x))) ∈
        Cslib.Code.reedMuller (ZMod 2) m d :=
  isDegFn_eq_true_iff_mem_reedMuller

/-- Degree `≤ 0` means the function is constant. -/
theorem isDegFn_zero_iff {m : ℕ} {f : BooleanFunction m} :
    isDegFn 0 m f = true ↔ ∀ z : BitString m, f z = f 0 := by
  simp [isDegFn]

/-- Every constant function has degree at most `d`. -/
theorem isDegFn_const (d m : ℕ) (c : Bool) :
    isDegFn d m (fun _ => c) = true := by
  induction m generalizing d c with
  | zero =>
    cases d with
    | zero => simp [isDegFn]
    | succ d => rfl
  | succ m ih =>
    cases d with
    | zero => simp [isDegFn]
    | succ d =>
      have hL := ih (d + 1) c
      have hR := ih d false
      simpa only [isDegFn, Bool.and_eq_true, Bool.xor_self] using ⟨hL, hR⟩

/-- Monotonicity of the degree bound `isDegFn d m`. -/
theorem isDegFn_mono {d₁ d₂ m : ℕ} (hd : d₁ ≤ d₂) {f : BooleanFunction m}
    (hf : isDegFn d₁ m f = true) : isDegFn d₂ m f = true := by
  induction m generalizing d₁ d₂ with
  | zero =>
    cases d₂ with
    | zero =>
      obtain rfl : d₁ = 0 := by omega
      exact hf
    | succ d₂ => rfl
  | succ m ih =>
    cases d₁ with
    | zero =>
      have hConst : ∀ z, f z = f 0 := isDegFn_zero_iff.mp hf
      cases d₂ with
      | zero => exact hf
      | succ d₂ =>
        change isDegFn (d₂ + 1) m (fun y => f (Fin.cons false y)) &&
            isDegFn d₂ m (fun y => f (Fin.cons false y) ^^ f (Fin.cons true y)) = true
        rw [Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · have h0 : (fun y : BitString m => f (Fin.cons false y)) = fun _ => f 0 :=
            funext fun y => hConst _
          rw [h0]
          exact isDegFn_const (d₂ + 1) m _
        · have h1 : (fun y : BitString m => f (Fin.cons false y) ^^ f (Fin.cons true y)) =
              fun _ => false := funext fun y => by
            rw [hConst (Fin.cons false y), hConst (Fin.cons true y), Bool.xor_self]
          rw [h1]
          exact isDegFn_const d₂ m false
    | succ a =>
      cases d₂ with
      | zero => omega
      | succ b =>
        change isDegFn (a + 1) m _ && isDegFn a m _ = true at hf
        change isDegFn (b + 1) m _ && isDegFn b m _ = true
        rw [Bool.and_eq_true] at hf ⊢
        exact ⟨ih (by omega) hf.1, ih (by omega) hf.2⟩

/-- Pointwise XOR preserves `isDegFn d m`. -/
theorem isDegFn_xor {d m : ℕ} {f g : BooleanFunction m}
    (hf : isDegFn d m f = true) (hg : isDegFn d m g = true) :
    isDegFn d m (fun z => f z ^^ g z) = true := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero =>
      rw [isDegFn_zero_iff] at hf hg ⊢
      intro z
      rw [hf z, hg z]
    | succ d => rfl
  | succ m ih =>
    cases d with
    | zero =>
      rw [isDegFn_zero_iff] at hf hg ⊢
      intro z
      rw [hf z, hg z]
    | succ d =>
      change isDegFn (d + 1) m _ && isDegFn d m _ = true at hf hg
      change isDegFn (d + 1) m _ && isDegFn d m _ = true
      rw [Bool.and_eq_true] at hf hg ⊢
      refine ⟨ih hf.1 hg.1, ?_⟩
      have hEq :
          (fun y => (f (Fin.cons false y) ^^ g (Fin.cons false y)) ^^
            (f (Fin.cons true y) ^^ g (Fin.cons true y))) =
          (fun y => (f (Fin.cons false y) ^^ f (Fin.cons true y)) ^^
            (g (Fin.cons false y) ^^ g (Fin.cons true y))) := by
        funext y
        cases f (Fin.cons false y) <;> cases g (Fin.cons false y) <;>
          cases f (Fin.cons true y) <;> cases g (Fin.cons true y) <;> rfl
      rw [hEq]
      exact ih hf.2 hg.2

/-- Complementing outputs preserves `isDegFn d m`. -/
theorem isDegFn_not (d m : ℕ) (f : BooleanFunction m) :
    isDegFn d m (fun z => !(f z)) = isDegFn d m f := by
  have hInv (g : BooleanFunction m) : isDegFn d m g = true →
      isDegFn d m (fun z => !(g z)) = true := fun hg => by
    have hEq : (fun z => !(g z)) = fun z => g z ^^ true := by
      funext z; cases g z <;> rfl
    rw [hEq]
    exact isDegFn_xor hg (isDegFn_const d m true)
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, hInv f⟩
  have hEq : f = fun z => !(!(f z)) := by funext z; simp
  rw [hEq]
  exact hInv (fun z => !(f z)) h

private theorem bool_and_deriv_split (f0 f1 g0 g1 : Bool) :
    ((f0 && g0) ^^ (f1 && g1)) =
      (((f0 && (g0 ^^ g1)) ^^ ((f0 ^^ f1) && g0)) ^^ ((f0 ^^ f1) && (g0 ^^ g1))) := by
  cases f0 <;> cases f1 <;> cases g0 <;> cases g1 <;> decide

/-- Pointwise AND adds the degree bounds. -/
theorem isDegFn_and {d₁ d₂ m : ℕ} {f g : BooleanFunction m}
    (hf : isDegFn d₁ m f = true) (hg : isDegFn d₂ m g = true) :
    isDegFn (d₁ + d₂) m (fun z => f z && g z) = true := by
  induction m generalizing d₁ d₂ with
  | zero =>
    cases d₁ + d₂ with
    | zero =>
      rw [isDegFn_zero_iff]
      intro z
      rw [Subsingleton.elim z 0]
    | succ _ => rfl
  | succ m ih =>
    cases d₁ with
    | zero =>
      have hfConst := isDegFn_zero_iff.mp hf
      rw [Nat.zero_add]
      cases hc : f 0 with
      | false =>
        have hEq : (fun z => f z && g z) = fun _ => false := funext fun z => by
          rw [hfConst z, hc]; rfl
        rw [hEq]
        exact isDegFn_const d₂ (m + 1) false
      | true =>
        have hEq : (fun z => f z && g z) = g := funext fun z => by
          rw [hfConst z, hc]; rfl
        rw [hEq]
        exact hg
    | succ a =>
      cases d₂ with
      | zero =>
        have hgConst := isDegFn_zero_iff.mp hg
        rw [Nat.add_zero]
        cases hc : g 0 with
        | false =>
          have hEq : (fun z => f z && g z) = fun _ => false := funext fun z => by
            rw [hgConst z, hc]; exact Bool.and_false _
          rw [hEq]
          exact isDegFn_const (a + 1) (m + 1) false
        | true =>
          have hEq : (fun z => f z && g z) = f := funext fun z => by
            rw [hgConst z, hc]; exact Bool.and_true _
          rw [hEq]
          exact hf
      | succ b =>
        change isDegFn (a + 1) m _ && isDegFn a m _ = true at hf
        change isDegFn (b + 1) m _ && isDegFn b m _ = true at hg
        rw [Bool.and_eq_true] at hf hg
        rw [show (a + 1) + (b + 1) = (a + b + 1) + 1 by omega]
        change isDegFn ((a + b + 1) + 1) m _ && isDegFn (a + b + 1) m _ = true
        rw [Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · have h0 := ih (d₁ := a + 1) (d₂ := b + 1) hf.1 hg.1
          rwa [show a + 1 + (b + 1) = a + b + 1 + 1 by omega] at h0
        · have hDeriv :
              (fun y => (f (Fin.cons false y) && g (Fin.cons false y)) ^^
                (f (Fin.cons true y) && g (Fin.cons true y))) =
              (fun y => ((f (Fin.cons false y) && (g (Fin.cons false y) ^^ g (Fin.cons true y))) ^^
                ((f (Fin.cons false y) ^^ f (Fin.cons true y)) && g (Fin.cons false y))) ^^
                ((f (Fin.cons false y) ^^ f (Fin.cons true y)) &&
                  (g (Fin.cons false y) ^^ g (Fin.cons true y)))) :=
            funext fun y => bool_and_deriv_split _ _ _ _
          rw [hDeriv]
          have hT1 := ih (d₁ := a + 1) (d₂ := b) hf.1 hg.2
          rw [show a + 1 + b = a + b + 1 by omega] at hT1
          have hT2 := ih (d₁ := a) (d₂ := b + 1) hf.2 hg.1
          have hT3 := isDegFn_mono (by omega : a + b ≤ a + b + 1)
            (ih (d₁ := a) (d₂ := b) hf.2 hg.2)
          exact isDegFn_xor (isDegFn_xor hT1 hT2) hT3

/-- Every coordinate projection has degree at most `1`. -/
theorem isDegFn_one_coord (m : ℕ) (i : Fin m) :
    isDegFn 1 m (fun z => z i) = true := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      have h0 : (fun y : BitString m => (Fin.cons false y : BitString (m + 1)) 0) =
          fun _ => false := funext fun _ => rfl
      have h1 : (fun y : BitString m =>
          (Fin.cons false y : BitString (m + 1)) 0 ^^ (Fin.cons true y : BitString (m + 1)) 0) =
          fun _ => true := funext fun _ => rfl
      change isDegFn 1 m _ && isDegFn 0 m _ = true
      rw [h0, h1, isDegFn_const 1 m false, isDegFn_const 0 m true]
      rfl
    | succ j =>
      have h0 : (fun y : BitString m => (Fin.cons false y : BitString (m + 1)) j.succ) =
          fun y => y j := funext fun _ => rfl
      have h1 : (fun y : BitString m =>
          (Fin.cons false y : BitString (m + 1)) j.succ ^^
          (Fin.cons true y : BitString (m + 1)) j.succ) = fun _ => false := funext fun y =>
        Bool.xor_self (y j)
      change isDegFn 1 m _ && isDegFn 0 m _ = true
      rw [h0, h1, ih j, isDegFn_const 0 m false]
      rfl

/-- Sums of coordinate subsets over `𝔽₂` have degree at most `1`. -/
private theorem isDegFn_one_add_sum (m : ℕ) (c : Bool) (T : Finset (Fin m)) :
    isDegFn 1 m (fun z => c + ∑ j ∈ T, z j) = true := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, add_zero] using isDegFn_const 1 m c
  | @insert j S hj ih =>
    have hEq : (fun z : BitString m => c + ∑ i ∈ insert j S, z i) =
        fun z => z j ^^ (c + ∑ i ∈ S, z i) := funext fun z => by
      rw [Finset.sum_insert hj, add_left_comm]
      generalize z j = a
      generalize c + ∑ i ∈ S, z i = b
      cases a <;> cases b <;> rfl
    rw [hEq]
    exact isDegFn_xor (isDegFn_one_coord m j) ih

/-- Every linear inner product `z ↦ a ⬝ᵥ z` has `𝔽₂`-degree at most `1`. -/
theorem isDegFn_one_dot (m : ℕ) (a : BitString m) :
    isDegFn 1 m (fun z => a ⬝ᵥ z) = true := by
  have hEq : (fun z : BitString m => a ⬝ᵥ z) =
      fun z => false + ∑ j ∈ Finset.univ.filter (fun i => a i = true), z j := by
    funext z
    rw [dotProduct, Finset.sum_filter]
    have h0 : false + ∑ x : Fin m, (if a x = true then z x else 0) =
        ∑ x : Fin m, (if a x = true then z x else 0) := zero_add _
    rw [h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases a i <;> cases z i <;> rfl
  rw [hEq]
  exact isDegFn_one_add_sum m false _

/-- Every rank-1 quadratic function `z ↦ b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))`
has `𝔽₂`-degree at most `2`. -/
theorem isDegFn_two_rankOneQuad (m : ℕ) (b0 : Bool) (a c d : BitString m) :
    isDegFn 2 m (fun z => b0 ^^ (a ⬝ᵥ z) ^^ ((c ⬝ᵥ z) && (d ⬝ᵥ z))) = true := by
  have hAff : isDegFn 2 m (fun z => b0 ^^ (a ⬝ᵥ z)) = true :=
    isDegFn_mono (by omega : 1 ≤ 2) (isDegFn_xor (isDegFn_const 1 m b0) (isDegFn_one_dot m a))
  have hQuad : isDegFn 2 m (fun z => (c ⬝ᵥ z) && (d ⬝ᵥ z)) = true :=
    isDegFn_and (isDegFn_one_dot m c) (isDegFn_one_dot m d)
  exact isDegFn_xor hAff hQuad

/-! ### `AGL(m, 𝔽₂)` and De Morgan duality invariance -/

private theorem boolFn_succ_decomp {k : ℕ} (f : BooleanFunction (k + 1)) (w : BitString (k + 1)) :
    f w = (f (Fin.cons false (Fin.tail w)) ^^
      (w 0 && (f (Fin.cons false (Fin.tail w)) ^^ f (Fin.cons true (Fin.tail w))))) := by
  cases hw : w 0 with
  | false =>
    have hW : Fin.cons false (Fin.tail w) = w := by
      simpa [hw] using Fin.cons_self_tail w
    rw [hW]
    generalize f w = x
    generalize f (Fin.cons true (Fin.tail w)) = y
    cases x <;> cases y <;> decide
  | true =>
    have hW : Fin.cons true (Fin.tail w) = w := by
      simpa [hw] using Fin.cons_self_tail w
    rw [hW]
    generalize f (Fin.cons false (Fin.tail w)) = x
    generalize f w = y
    cases x <;> cases y <;> decide

private theorem isDegFn_one_of_isAffine {m : ℕ} {g : BitString m → Bool} (hg : IsAffine g) :
    isDegFn 1 m g = true := by
  obtain ⟨T, -, hT⟩ := exists_affine_of_add_add (M := Finset.univ)
    (fun u u' h => congrArg g (funext fun j => h j (Finset.mem_univ j))) hg
  have hEq : g = fun z => g 0 + ∑ j ∈ T, z j := funext hT
  rw [hEq]
  exact isDegFn_one_add_sum m (g 0) T

/-- Composition with any `𝔽₂`-affine map (`Cslib.BitString.IsAffine`) preserves `isDegFn d ·`. -/
theorem isDegFn_comp_affine {d m k : ℕ} {f : BooleanFunction k} {Φ : BitString m → BitString k}
    (hf : isDegFn d k f = true) (hΦ : IsAffine Φ) :
    isDegFn d m (fun z => f (Φ z)) = true := by
  induction k generalizing d with
  | zero =>
    have hEq : (fun z => f (Φ z)) = fun _ => f 0 := funext fun z => by
      rw [Subsingleton.elim (Φ z) 0]
    rw [hEq]
    exact isDegFn_const d m _
  | succ k ih =>
    cases d with
    | zero =>
      have hConst := isDegFn_zero_iff.mp hf
      have hEq : (fun z => f (Φ z)) = fun _ => f 0 := funext fun z => hConst (Φ z)
      rw [hEq]
      exact isDegFn_const 0 m _
    | succ d =>
      change isDegFn (d + 1) k _ && isDegFn d k _ = true at hf
      rw [Bool.and_eq_true] at hf
      let f0 : BooleanFunction k := fun y => f (Fin.cons false y)
      let df : BooleanFunction k := fun y => f (Fin.cons false y) ^^ f (Fin.cons true y)
      let Φ' : BitString m → BitString k := fun z => Fin.tail (Φ z)
      have hΦ' : IsAffine Φ' := fun x y z => by
        funext j
        exact congrFun (hΦ x y z) j.succ
      have hf0Comp : isDegFn (d + 1) m (fun z => f0 (Φ' z)) = true := ih hf.1 hΦ'
      have hdfComp : isDegFn d m (fun z => df (Φ' z)) = true := ih hf.2 hΦ'
      have h0Comp : isDegFn 1 m (fun z => Φ z 0) = true :=
        isDegFn_one_of_isAffine fun x y z => congrFun (hΦ x y z) 0
      have hProd : isDegFn (1 + d) m (fun z => Φ z 0 && df (Φ' z)) = true :=
        isDegFn_and h0Comp hdfComp
      have hProd' : isDegFn (d + 1) m (fun z => Φ z 0 && df (Φ' z)) = true := by
        simpa [Nat.add_comm] using hProd
      have hEq : (fun z => f (Φ z)) = fun z => f0 (Φ' z) ^^ (Φ z 0 && df (Φ' z)) :=
        funext fun z => boolFn_succ_decomp f (Φ z)
      rw [hEq]
      exact isDegFn_xor hf0Comp hProd'

/-- Full `AGL(m, 𝔽₂)` invariance of `isDeg d m`: every invertible affine bijection on
`BitString m` preserves `isDeg d m`. -/
theorem isDeg_agl_invariant (d m : ℕ) (e : BitString m ≃ BitString m)
    (he : IsAffine e) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => T (BitString.equivFin m (e ((BitString.equivFin m).symm i)))) =
      isDeg d m T := by
  have hes : IsAffine e.symm := fun x y z => e.injective <| by
    calc e (e.symm (x + y + z)) = x + y + z := e.apply_symm_apply _
      _ = e (e.symm x) + e (e.symm y) + e (e.symm z) := by simp only [e.apply_symm_apply]
      _ = e (e.symm x + e.symm y + e.symm z) := (he _ _ _).symm
  have hFn :
      (MCSP.truthTable m).symm
          (fun i => T (BitString.equivFin m (e ((BitString.equivFin m).symm i)))) =
        fun z => (MCSP.truthTable m).symm T (e z) := by
    funext z
    simp [MCSP.truthTable]
  change isDegFn d m ((MCSP.truthTable m).symm _) = isDegFn d m ((MCSP.truthTable m).symm T)
  rw [hFn]
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, fun h => isDegFn_comp_affine h he⟩
  have hEq : (MCSP.truthTable m).symm T = fun z => (MCSP.truthTable m).symm T (e (e.symm z)) :=
    funext fun z => by simp
  rw [hEq]
  exact isDegFn_comp_affine (f := fun w => (MCSP.truthTable m).symm T (e w)) h hes

/-- Complementing truth-table outputs preserves `isDeg d m`. -/
theorem isDeg_notTable (d m : ℕ) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => !(T i)) = isDeg d m T := by
  have hFn : (MCSP.truthTable m).symm (fun i => !(T i)) =
      fun z => !((MCSP.truthTable m).symm T z) := by
    funext z; simp [MCSP.truthTable]
  change isDegFn d m ((MCSP.truthTable m).symm _) = isDegFn d m ((MCSP.truthTable m).symm T)
  rw [hFn]
  exact isDegFn_not d m _

/-- Exact invariance of `isDeg d m` under De Morgan truth-table duality. -/
theorem isDeg_dualTable (d m : ℕ) (T : BitString (2 ^ m)) :
    isDeg d m (fun i => !(T (BitString.equivFin m (fun k => !((BitString.equivFin m).symm i k))))) =
      isDeg d m T := by
  let e : BitString m ≃ BitString m :=
    { toFun := fun x k => !(x k)
      invFun := fun x k => !(x k)
      left_inv := fun x => funext fun k => Bool.not_not (x k)
      right_inv := fun x => funext fun k => Bool.not_not (x k) }
  have he : IsAffine e := fun x y z => funext fun k => by
    simp only [e, Equiv.coe_fn_mk, Pi.add_apply]
    cases x k <;> cases y k <;> cases z k <;> rfl
  rw [isDeg_notTable]
  exact isDeg_agl_invariant d m e he T

/-! ### Exact accepting-table count and sparsity vs `mcspSquare m` -/

/-- Reed–Muller `𝔽₂`-dimension `∑ j ∈ Finset.range (d + 1), m.choose j`. -/
@[expose] def rmDim : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | d + 1, m + 1 => rmDim (d + 1) m + rmDim d m

/-- `rmDim 0 m = 1`. -/
@[simp] theorem rmDim_zero (m : ℕ) : rmDim 0 m = 1 := by
  cases m <;> rfl

/-- `rmDim (d + 1) 0 = 1`. -/
@[simp] theorem rmDim_succ_zero (d : ℕ) : rmDim (d + 1) 0 = 1 :=
  rfl

/-- Pascal recurrence for `rmDim`. -/
@[simp] theorem rmDim_succ_succ (d m : ℕ) :
    rmDim (d + 1) (m + 1) = rmDim (d + 1) m + rmDim d m :=
  rfl

/-- Binomial-sum identity `rmDim d m = ∑ j ∈ Finset.range (d + 1), m.choose j`. -/
theorem rmDim_eq_sum_choose (d m : ℕ) :
    rmDim d m = ∑ j ∈ Finset.range (d + 1), m.choose j := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => simp
    | succ d =>
      rw [rmDim_succ_zero, Finset.sum_range_succ']
      simp
  | succ m ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [rmDim_succ_succ, ih (d + 1), ih d,
        Finset.sum_range_succ' (f := fun j => (m + 1).choose j) (n := d + 1),
        Finset.sum_range_succ' (f := fun j => m.choose j) (n := d + 1)]
      simp only [Nat.choose_zero_right]
      have hSub :
          (∑ k ∈ Finset.range (d + 1), (m.choose (k + 1) + m.choose k)) =
            ∑ k ∈ Finset.range (d + 1), (m + 1).choose (k + 1) :=
        Finset.sum_congr rfl fun k _ => by rw [Nat.choose_succ_succ', Nat.add_comm]
      rw [Finset.sum_add_distrib] at hSub
      omega

/-- `rmDim 1 m = m + 1`. -/
theorem rmDim_one (m : ℕ) : rmDim 1 m = m + 1 := by
  rw [rmDim_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.add_comm]

/-- `rmDim 2 m = 1 + m + m.choose 2`. -/
theorem rmDim_two (m : ℕ) : rmDim 2 m = 1 + m + m.choose 2 := by
  rw [rmDim_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.add_assoc]

private def splitXorEquiv (m : ℕ) :
    BooleanFunction (m + 1) ≃ BooleanFunction m × BooleanFunction m where
  toFun f := (fun y => f (Fin.cons false y), fun y => f (Fin.cons false y) ^^ f (Fin.cons true y))
  invFun p := fun z => if z 0 then p.1 (Fin.tail z) ^^ p.2 (Fin.tail z) else p.1 (Fin.tail z)
  left_inv f := funext fun z => by
    cases hz : z 0 with
    | false =>
      have hW : Fin.cons false (Fin.tail z) = z := by
        simpa [hz] using Fin.cons_self_tail z
      simp [hz, hW]
    | true =>
      have hW : Fin.cons true (Fin.tail z) = z := by
        simpa [hz] using Fin.cons_self_tail z
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd hz h),
        show f (Fin.cons true (Fin.tail z)) = f z from by rw [hW]]
      generalize f (Fin.cons false (Fin.tail z)) = x
      generalize f z = y
      cases x <;> cases y <;> decide
  right_inv p := by
    ext y
    · simp [Fin.cons_zero]
    · simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.tail_cons]
      generalize p.1 y = x
      generalize p.2 y = z
      cases x <;> cases z <;> decide

private theorem card_isDegFn (d m : ℕ) :
    (Finset.univ.filter fun f : BooleanFunction m => isDegFn d m f = true).card =
      2 ^ rmDim d m := by
  classical
  induction m generalizing d with
  | zero =>
    cases d with
    | zero =>
      have hSet : (Finset.univ.filter fun f : BooleanFunction 0 => isDegFn 0 0 f = true) =
          Finset.univ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [isDegFn_zero_iff]
        intro z
        rw [Subsingleton.elim z 0]
      rw [hSet, Finset.card_univ, Fintype.card_fun, BitString.card, Fintype.card_bool,
        rmDim_zero]
      decide
    | succ d =>
      have hSet : (Finset.univ.filter fun f : BooleanFunction 0 => isDegFn (d + 1) 0 f = true) =
          Finset.univ := by
        ext f; simp [isDegFn]
      rw [hSet, Finset.card_univ, Fintype.card_fun, BitString.card, Fintype.card_bool,
        rmDim_succ_zero]
      decide
  | succ m ih =>
    cases d with
    | zero =>
      let S :=
        Finset.univ.filter fun f : BooleanFunction (m + 1) => isDegFn 0 (m + 1) f = true
      have hEq :
          S = Finset.image (fun b : Bool => (fun _ : BitString (m + 1) => b)) Finset.univ := by
        ext f
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hf
          refine ⟨f 0, funext fun z => (isDegFn_zero_iff.mp hf z).symm⟩
        · rintro ⟨b, rfl⟩
          exact isDegFn_const 0 (m + 1) b
      have hinj : Function.Injective (fun b : Bool => (fun _ : BitString (m + 1) => b)) := by
        intro b₁ b₂ h
        exact congrFun h 0
      change S.card = _
      rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_bool,
        rmDim_zero, pow_one]
    | succ d =>
      let A := Finset.univ.filter fun g : BooleanFunction m => isDegFn (d + 1) m g = true
      let B := Finset.univ.filter fun h : BooleanFunction m => isDegFn d m h = true
      let S := Finset.univ.filter fun f : BooleanFunction (m + 1) =>
        isDegFn (d + 1) (m + 1) f = true
      have hMap : S.map (splitXorEquiv m).toEmbedding = A ×ˢ B := by
        ext p
        simp only [S, A, B, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, isDegFn, Bool.and_eq_true]
        change (isDegFn (d + 1) m (splitXorEquiv m ((splitXorEquiv m).symm p)).1 = true ∧
            isDegFn d m (splitXorEquiv m ((splitXorEquiv m).symm p)).2 = true) ↔ _
        rw [(splitXorEquiv m).apply_symm_apply]
      have hCard : S.card = A.card * B.card := by
        rw [← Finset.card_map (f := (splitXorEquiv m).toEmbedding), hMap, Finset.card_product]
      change S.card = _
      rw [hCard, ih (d + 1), ih d, rmDim_succ_succ, pow_add]

/-- Exact number of truth tables accepted by `isDeg d m` is `2 ^ rmDim d m`. -/
theorem card_accepting_isDeg (d m : ℕ) :
    (acceptingTables (isDeg d m)).card = 2 ^ rmDim d m := by
  classical
  let A := Finset.univ.filter fun f : BooleanFunction m => isDegFn d m f = true
  have hMap : A.map (MCSP.truthTable m).toEmbedding = acceptingTables (isDeg d m) := by
    ext T
    simp only [A, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_acceptingTables, isDeg]
  rw [← hMap, Finset.card_map, card_isDegFn]

/-- `rmDim 2 m` never exceeds `descriptionBitBound m`. -/
theorem rmDim_two_le_descriptionBitBound (m : ℕ) :
    rmDim 2 m ≤ descriptionBitBound m := by
  rw [rmDim_two]
  have hChoose : m.choose 2 ≤ m ^ 2 := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self (m * (m - 1)) 2).trans (by
      have hSub : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      nlinarith [hSub])
  have hm2 : m ≤ m ^ 2 + 1 := by nlinarith
  have hBound : 3 * (m ^ 2 + 1) ≤ descriptionBitBound m := by
    dsimp only [descriptionBitBound, computableFunctionsLogBound]
    nlinarith
  omega

/-- Degree-`≤ 2` Boolean functions satisfy the exact quadratic-MCSP sparsity bound. -/
theorem card_accepting_isDeg2_le_mcspBound (m : ℕ) :
    (acceptingTables (isDeg 2 m)).card ≤ 2 ^ descriptionBitBound m := by
  rw [card_accepting_isDeg]
  exact Nat.pow_le_pow_right (by decide) (rmDim_two_le_descriptionBitBound m)

/-! ### Explicit linear-size De Morgan circuit upper bound -/

private def circBound : ℕ → ℕ → ℕ
  | 0, m => 2 * 2 ^ m
  | _ + 1, 0 => 1
  | d + 1, m + 1 => 4 * 2 ^ m + circBound (d + 1) m + circBound d m + 1

private def isDegOn {N : ℕ} (d m : ℕ) (w : BitString m → BooleanFunction N) : BooleanFunction N :=
  fun x => isDegFn d m (fun z => w z x)

private theorem allTrue_synthesis {N : ℕ} (m : ℕ) {s : Set (BooleanFunction N)}
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s {fun x => decide (∀ z : BitString m, w z x = true)} (2 ^ m - 1) := by
  induction m with
  | zero =>
    have hEq : (fun x => decide (∀ z : BitString 0, w z x = true)) = w 0 :=
      funext fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun h => h 0, fun h z => by rwa [Subsingleton.elim z 0]⟩
    rw [hEq, show 2 ^ 0 - 1 = 0 by decide]
    exact Synthesis.of_mem (hw _)
  | succ m ih =>
    have hL := ih (fun y => w (Fin.cons false y)) (fun y => hw _)
    have hR := ih (fun y => w (Fin.cons true y)) (fun y => hw _)
    have hComb := hL.and hR
    have hEq :
        (fun x => decide (∀ y : BitString m, w (Fin.cons false y) x = true) &&
          decide (∀ y : BitString m, w (Fin.cons true y) x = true)) =
        (fun x => decide (∀ z : BitString (m + 1), w z x = true)) := funext fun x => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h0, h1⟩ z
        have hz := Fin.cons_self_tail z
        cases hZ0 : z 0
        · have : z = Fin.cons false (Fin.tail z) := by simpa [hZ0] using hz.symm
          rw [this]; exact h0 (Fin.tail z)
        · have : z = Fin.cons true (Fin.tail z) := by simpa [hZ0] using hz.symm
          rw [this]; exact h1 (Fin.tail z)
      · intro h
        exact ⟨fun y => h _, fun y => h _⟩
    rw [hEq] at hComb
    have hPos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    exact hComb.mono Set.Subset.rfl Set.Subset.rfl (by rw [pow_succ]; omega)

private theorem anyTrue_synthesis {N : ℕ} (m : ℕ) {s : Set (BooleanFunction N)}
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s {fun x => decide (∃ z : BitString m, w z x = true)} (2 ^ m - 1) := by
  induction m with
  | zero =>
    have hEq : (fun x => decide (∃ z : BitString 0, w z x = true)) = w 0 :=
      funext fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨z, hz⟩ => by rwa [Subsingleton.elim z 0] at hz, fun h => ⟨0, h⟩⟩
    rw [hEq, show 2 ^ 0 - 1 = 0 by decide]
    exact Synthesis.of_mem (hw _)
  | succ m ih =>
    have hL := ih (fun y => w (Fin.cons false y)) (fun y => hw _)
    have hR := ih (fun y => w (Fin.cons true y)) (fun y => hw _)
    have hComb := hL.or hR
    have hEq :
        (fun x => decide (∃ y : BitString m, w (Fin.cons false y) x = true) ||
          decide (∃ y : BitString m, w (Fin.cons true y) x = true)) =
        (fun x => decide (∃ z : BitString (m + 1), w z x = true)) := funext fun x => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> exact ⟨_, hy⟩
      · rintro ⟨z, hz⟩
        have hEqZ := Fin.cons_self_tail z
        cases hZ0 : z 0
        · left; refine ⟨Fin.tail z, ?_⟩
          have : Fin.cons false (Fin.tail z) = z := by simpa [hZ0] using hEqZ
          rwa [this]
        · right; refine ⟨Fin.tail z, ?_⟩
          have : Fin.cons true (Fin.tail z) = z := by simpa [hZ0] using hEqZ
          rwa [this]
    rw [hEq] at hComb
    have hPos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    exact hComb.mono Set.Subset.rfl Set.Subset.rfl (by rw [pow_succ]; omega)

private theorem isDegOn_synthesis {N : ℕ} (d m : ℕ) {s : Set (BooleanFunction N)}
    (w : BitString m → BooleanFunction N) (hw : ∀ z, w z ∈ s) :
    Synthesis interpretation s {isDegOn d m w} (circBound d m) := by
  induction m generalizing d s with
  | zero =>
    cases d with
    | zero =>
      have hAll := allTrue_synthesis 0 w hw
      have hNotAny := (anyTrue_synthesis 0 w hw).not
      have hOr := hAll.or hNotAny
      have hEq :
          (fun x => decide (∀ z : BitString 0, w z x = true) ||
            !decide (∃ z : BitString 0, w z x = true)) =
          isDegOn 0 0 w := funext fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
          not_exists, Bool.not_eq_true, isDegOn, isDegFn]
        constructor
        · rintro (hT | hF) z
          · rw [hT z, hT 0]
          · rw [hF z, hF 0]
        · intro h
          cases h0 : w 0 x
          · right; intro z; rw [h z, h0]
          · left; intro z; rw [h z, h0]
      rw [hEq] at hOr
      exact hOr.mono Set.Subset.rfl Set.Subset.rfl (by decide)
    | succ d =>
      exact (Synthesis.of_forall_eq_const true (fun _ => rfl)).mono
        Set.Subset.rfl Set.Subset.rfl (by dsimp [circBound]; omega)
  | succ m ih =>
    cases d with
    | zero =>
      have hAll := allTrue_synthesis (m + 1) w hw
      have hNotAny := (anyTrue_synthesis (m + 1) w hw).not
      have hOr := hAll.or hNotAny
      have hPos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
      have hEq :
          (fun x => decide (∀ z : BitString (m + 1), w z x = true) ||
            !decide (∃ z : BitString (m + 1), w z x = true)) =
          isDegOn 0 (m + 1) w := funext fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
          not_exists, Bool.not_eq_true, isDegOn, isDegFn]
        constructor
        · rintro (hT | hF) z
          · rw [hT z, hT 0]
          · rw [hF z, hF 0]
        · intro h
          cases h0 : w 0 x
          · right; intro z; rw [h z, h0]
          · left; intro z; rw [h z, h0]
      rw [hEq] at hOr
      have hCirc : circBound 0 (m + 1) = 2 * 2 ^ (m + 1) := rfl
      exact hOr.mono Set.Subset.rfl Set.Subset.rfl (by rw [hCirc]; omega)
    | succ d =>
      let w0 : BitString m → BooleanFunction N := fun y => w (Fin.cons false y)
      let w1 : BitString m → BooleanFunction N := fun y => w (Fin.cons true y)
      let wDelta : BitString m → BooleanFunction N := fun y x => w0 y x ^^ w1 y x
      have hDelta : Synthesis interpretation s (Set.range wDelta) (4 * 2 ^ m) := by
        have hFam := Synthesis.family wDelta (fun _ => 4) fun y =>
          (Synthesis.of_mem (hw (Fin.cons false y))).xor (Synthesis.of_mem (hw (Fin.cons true y)))
        simpa [Finset.sum_const, smul_eq_mul, BitString.card, Nat.mul_comm] using hFam
      have h0 := ih (d + 1) (s := s ∪ Set.range wDelta) w0 (fun y => Set.mem_union_left _ (hw _))
      have h1 := ih d (s := s ∪ Set.range wDelta) wDelta (fun y => Set.mem_union_right _ ⟨y, rfl⟩)
      have hBoth := h0.and h1
      have hEq : (fun x => isDegOn (d + 1) m w0 x && isDegOn d m wDelta x) =
          isDegOn (d + 1) (m + 1) w := funext fun x => rfl
      rw [hEq] at hBoth
      have hFull := hDelta.trans hBoth
      exact hFull.mono Set.Subset.rfl Set.Subset.rfl (by dsimp [circBound]; omega)

private theorem circBound_zero (m : ℕ) : circBound 0 m = 2 * 2 ^ m := by
  cases m <;> rfl

private theorem circBound_one_le (m : ℕ) : circBound 1 m ≤ 6 * 2 ^ m + m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hStep : circBound 1 (m + 1) = 4 * 2 ^ m + circBound 1 m + circBound 0 m + 1 := rfl
    rw [hStep, circBound_zero, pow_succ]
    omega

private theorem circBound_two_le (m : ℕ) : circBound 2 m ≤ 10 * 2 ^ m + m ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hStep : circBound 2 (m + 1) = 4 * 2 ^ m + circBound 2 m + circBound 1 m + 1 := rfl
    have h1 := circBound_one_le m
    rw [hStep, pow_succ]
    nlinarith

private theorem poly_slack_step (a d : ℕ) :
    (d + 2) * (a + 1) ^ (d + 2) + (d + 1) * (a + 1) ^ (d + 1) + 1 ≤
      (d + 2) * (a + 2) ^ (d + 2) := by
  have hBase : ∀ k ≥ 2, (a + 1) ^ k + k * (a + 1) ^ (k - 1) + 1 ≤ (a + 2) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show 2 - 1 = 1 by rfl]
      nlinarith
    | succ k hk ihk =>
      have hSplit : (a + 1) ^ k = (a + 1) ^ (k - 1) * (a + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hMul : ((a + 1) ^ k + k * (a + 1) ^ (k - 1) + 1) * (a + 2) ≤ (a + 2) ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right (a + 2) ihk
      have hMid : (a + 1) ^ (k + 1) + (k + 1) * (a + 1) ^ k + 1 ≤
          ((a + 1) ^ k + k * (a + 1) ^ (k - 1) + 1) * (a + 2) := by
        have hLHS : (a + 1) ^ (k + 1) + (k + 1) * (a + 1) ^ k + 1 =
            (a + 1) ^ k * (a + 1) + k * (a + 1) ^ k + (a + 1) ^ k + 1 := by
          rw [pow_succ]; ring
        have hRHS : ((a + 1) ^ k + k * (a + 1) ^ (k - 1) + 1) * (a + 2) =
            (a + 1) ^ k * (a + 1) + (a + 1) ^ k + k * ((a + 1) ^ (k - 1) * (a + 1)) +
              k * (a + 1) ^ (k - 1) + a + 2 := by ring
        rw [hLHS, hRHS, ← hSplit]
        omega
      rw [show k + 1 - 1 = k by omega]
      exact hMid.trans hMul
  have h2 := hBase (d + 2) (by omega)
  rw [show d + 2 - 1 = d + 1 by omega] at h2
  have hMul : (d + 2) * ((a + 1) ^ (d + 2) + (d + 2) * (a + 1) ^ (d + 1) + 1) ≤
      (d + 2) * (a + 2) ^ (d + 2) := Nat.mul_le_mul_left (d + 2) h2
  have hQuad : d + 1 ≤ (d + 2) * (d + 2) := by nlinarith
  have hY : (d + 1) * (a + 1) ^ (d + 1) ≤ (d + 2) * (d + 2) * (a + 1) ^ (d + 1) :=
    Nat.mul_le_mul_right _ hQuad
  have hOne : 1 ≤ d + 2 := by omega
  have hExp : (d + 2) * ((a + 1) ^ (d + 2) + (d + 2) * (a + 1) ^ (d + 1) + 1) =
      (d + 2) * (a + 1) ^ (d + 2) + (d + 2) * (d + 2) * (a + 1) ^ (d + 1) + (d + 2) := by ring
  omega

private theorem circBound_le (d m : ℕ) :
    circBound d m ≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      change 1 ≤ (4 * (d + 1) + 2) * 2 ^ 0 + (d + 1) * (0 + 1) ^ (d + 1)
      simp only [pow_zero, Nat.mul_one]
      omega
  | succ m ih =>
    cases d with
    | zero =>
      rw [circBound_zero]
      omega
    | succ d =>
      cases d with
      | zero =>
        have h1 := circBound_one_le (m + 1)
        simp only [Nat.zero_add, Nat.mul_one, pow_one]
        omega
      | succ d =>
        change circBound (d + 2) (m + 1) ≤
          (4 * (d + 2) + 2) * 2 ^ (m + 1) + (d + 2) * (m + 2) ^ (d + 2)
        have hA := ih (d + 2)
        have hB := ih (d + 1)
        have hP := poly_slack_step m d
        have hStep : circBound (d + 2) (m + 1) =
            4 * 2 ^ m + circBound (d + 2) m + circBound (d + 1) m + 1 := rfl
        have hAlg : 4 * 2 ^ m + (4 * (d + 2) + 2) * 2 ^ m + (4 * (d + 1) + 2) * 2 ^ m ≤
            (4 * (d + 2) + 2) * 2 ^ (m + 1) := by
          rw [pow_succ 2 m]
          nlinarith
        omega

private theorem complexity_isDeg_le_circBound (d m : ℕ) :
    complexity interpretation (single (isDeg d m)) ≤ circBound d m := by
  have hSyn := isDegOn_synthesis d m (N := 2 ^ m) (s := inputs (2 ^ m))
    (fun z => fun T : BitString (2 ^ m) => T (BitString.equivFin m z))
    (fun z => ⟨BitString.equivFin m z, rfl⟩)
  have hEq : isDegOn d m (fun z => fun T : BitString (2 ^ m) => T (BitString.equivFin m z)) =
      isDeg d m := rfl
  rw [hEq] at hSyn
  exact hSyn.complexity_le

/-- Explicit linear-size De Morgan circuit upper bound for `isDeg d m`. -/
theorem complexity_isDeg_le (d m : ℕ) :
    complexity interpretation (single (isDeg d m)) ≤ (4 * d + 2) * 2 ^ m + d * (m + 1) ^ d :=
  (complexity_isDeg_le_circBound d m).trans (circBound_le d m)

/-- At `d = 2`, `isDeg 2 m` has De Morgan circuit complexity at most `10 * 2 ^ m + m ^ 2`. -/
theorem complexity_isDeg2_le (m : ℕ) :
    complexity interpretation (single (isDeg 2 m)) ≤ 10 * 2 ^ m + m ^ 2 :=
  (complexity_isDeg_le_circBound 2 m).trans (circBound_two_le m)

/-! ### Explicit linear-size De Morgan formula leaf-size upper bound -/

private theorem leafSize_bind_mul_le {k n c : ℕ} (G : Fin k → Formula signature n)
    (hG : ∀ i, (G i).leafSize ≤ c) (F : Formula signature k) :
    (F.bind G).leafSize ≤ c * F.leafSize := by
  induction F with
  | input i => simpa using hG i
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.leafSize_gate, Formula.leafSize_gate, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ih j

private def andAllFormula {n : ℕ} : (m : ℕ) → (BitString m → Formula signature n) →
    Formula signature n
  | 0, F => F 0
  | m + 1, F =>
      (andAllFormula m fun y => F (Fin.cons false y)).and
        (andAllFormula m fun y => F (Fin.cons true y))

private theorem eval_andAllFormula {n : ℕ} (m : ℕ) (F : BitString m → Formula signature n)
    (x : BitString n) :
    (andAllFormula m F).eval interpretation x = true ↔
      ∀ z : BitString m, (F z).eval interpretation x = true := by
  induction m with
  | zero =>
    change (F 0).eval interpretation x = true ↔ _
    exact ⟨fun h z => by rwa [Subsingleton.elim z 0], fun h => h 0⟩
  | succ m ih =>
    simp only [andAllFormula, Formula.eval_and, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1⟩ z
      have hz := Fin.cons_self_tail z
      cases hz0 : z 0
      · have : z = Fin.cons false (Fin.tail z) := by simpa [hz0] using hz.symm
        rw [this]; exact h0 _
      · have : z = Fin.cons true (Fin.tail z) := by simpa [hz0] using hz.symm
        rw [this]; exact h1 _
    · intro h
      exact ⟨fun y => h _, fun y => h _⟩

private theorem leafSize_andAllFormula {n : ℕ} (m : ℕ) (F : BitString m → Formula signature n)
    (hF : ∀ z, (F z).leafSize = 1) :
    (andAllFormula m F).leafSize = 2 ^ m := by
  induction m with
  | zero => simpa [andAllFormula] using hF 0
  | succ m ih =>
    simp only [andAllFormula, Formula.leafSize_and]
    rw [ih (fun y => F (Fin.cons false y)) (fun y => hF _),
      ih (fun y => F (Fin.cons true y)) (fun y => hF _), pow_succ]
    omega

private def idx0 {m : ℕ} (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  BitString.equivFin (m + 1) (Fin.cons false ((BitString.equivFin m).symm i))

private def idx1 {m : ℕ} (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  BitString.equivFin (m + 1) (Fin.cons true ((BitString.equivFin m).symm i))

private def degFormula : (d m : ℕ) → Formula signature (2 ^ m)
  | 0, m =>
      (andAllFormula m fun z => Formula.input (BitString.equivFin m z)).or
        (andAllFormula m fun z => (Formula.input (BitString.equivFin m z)).not)
  | _ + 1, 0 => Formula.const true
  | d + 1, m + 1 =>
      ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).and
        ((degFormula d m).bind fun i => (Formula.input (idx0 i)).xor (Formula.input (idx1 i)))

private theorem degFormula_zero_computes (m : ℕ) :
    (degFormula 0 m).Computes interpretation (isDeg 0 m) := by
  intro T
  have hEq0 : degFormula 0 m =
      (andAllFormula m fun z => Formula.input (BitString.equivFin m z)).or
        (andAllFormula m fun z => (Formula.input (BitString.equivFin m z)).not) := by
    cases m <;> rfl
  rw [hEq0, Formula.eval_or, isDeg]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, eval_andAllFormula, Formula.eval_not, Formula.eval_input,
    isDegFn, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro (hT | hF) z
    · have h0 := hT 0
      have hz := hT z
      change T (BitString.equivFin m z) = T (BitString.equivFin m 0)
      exact hz.trans h0.symm
    · have h0 := hF 0
      have hz := hF z
      change T (BitString.equivFin m z) = T (BitString.equivFin m 0)
      exact hz.trans h0.symm
  · intro h
    cases h0 : T (BitString.equivFin m 0)
    · right
      intro z
      have hz : T (BitString.equivFin m z) = T (BitString.equivFin m 0) := h z
      rw [hz, h0]
    · left
      intro z
      have hz : T (BitString.equivFin m z) = T (BitString.equivFin m 0) := h z
      rw [hz, h0]

private theorem degFormula_computes (d m : ℕ) :
    (degFormula d m).Computes interpretation (isDeg d m) := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => exact degFormula_zero_computes 0
    | succ d =>
      intro T
      rfl
  | succ m ih =>
    cases d with
    | zero => exact degFormula_zero_computes (m + 1)
    | succ d =>
      intro T
      change (((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).and
          ((degFormula d m).bind fun i =>
            (Formula.input (idx0 i)).xor (Formula.input (idx1 i)))).eval interpretation T =
        isDeg (d + 1) (m + 1) T
      simp only [Formula.eval_and, Formula.eval_bind, Formula.eval_xor, Formula.eval_input]
      have h0 :
          (degFormula (d + 1) m).eval interpretation (fun i => T (idx0 i)) =
            isDegFn (d + 1) m (fun y => (MCSP.truthTable (m + 1)).symm T (Fin.cons false y)) := by
        have hComp := ih (d + 1)
          (MCSP.truthTable m (fun y => (MCSP.truthTable (m + 1)).symm T (Fin.cons false y)))
        have hIn : (fun i => T (idx0 i)) =
            MCSP.truthTable m (fun y => (MCSP.truthTable (m + 1)).symm T (Fin.cons false y)) := by
          funext i
          simp [idx0, MCSP.truthTable]
        rw [hIn, hComp, isDeg_truthTable]
      have h1 :
          (degFormula d m).eval interpretation (fun i => T (idx0 i) ^^ T (idx1 i)) =
            isDegFn d m (fun y =>
              (MCSP.truthTable (m + 1)).symm T (Fin.cons false y) ^^
              (MCSP.truthTable (m + 1)).symm T (Fin.cons true y)) := by
        have hComp := ih d (MCSP.truthTable m (fun y =>
          (MCSP.truthTable (m + 1)).symm T (Fin.cons false y) ^^
          (MCSP.truthTable (m + 1)).symm T (Fin.cons true y)))
        have hIn : (fun i => T (idx0 i) ^^ T (idx1 i)) =
            MCSP.truthTable m (fun y =>
              (MCSP.truthTable (m + 1)).symm T (Fin.cons false y) ^^
              (MCSP.truthTable (m + 1)).symm T (Fin.cons true y)) := by
          funext i
          simp [idx0, idx1, MCSP.truthTable]
        rw [hIn, hComp, isDeg_truthTable]
      rw [h0, h1]
      rfl

private theorem leafSize_degFormula_le (d m : ℕ) :
    (degFormula d m).leafSize ≤ 2 * 4 ^ d * 2 ^ m := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero =>
      simp only [degFormula, Formula.leafSize_or]
      rw [leafSize_andAllFormula 0 _ (fun _ => rfl),
        leafSize_andAllFormula 0 _
          (fun _ => by simp [Formula.leafSize_not, Formula.leafSize_input])]
      decide
    | succ d =>
      simp [degFormula, Formula.leafSize_const]
  | succ m ih =>
    cases d with
    | zero =>
      have hEq0 : degFormula 0 (m + 1) =
          (andAllFormula (m + 1) fun z => Formula.input (BitString.equivFin (m + 1) z)).or
            (andAllFormula (m + 1) fun z => (Formula.input (BitString.equivFin (m + 1) z)).not) :=
        rfl
      rw [hEq0, Formula.leafSize_or,
        leafSize_andAllFormula (m + 1) _ (fun _ => rfl),
        leafSize_andAllFormula (m + 1) _ (fun _ => by
          simp [Formula.leafSize_not, Formula.leafSize_input])]
      simp only [pow_zero, Nat.mul_one]
      omega
    | succ d =>
      have hStep : degFormula (d + 1) (m + 1) =
          ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).and
            ((degFormula d m).bind fun i =>
              (Formula.input (idx0 i)).xor (Formula.input (idx1 i))) := rfl
      rw [hStep, Formula.leafSize_and]
      have hL : ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).leafSize ≤
          (degFormula (d + 1) m).leafSize :=
        Formula.leafSize_bind_le (fun _ => le_rfl) _
      have hR :
          ((degFormula d m).bind fun i =>
            (Formula.input (idx0 i)).xor (Formula.input (idx1 i))).leafSize ≤
            4 * (degFormula d m).leafSize :=
        leafSize_bind_mul_le _ (fun _ => by simp [Formula.leafSize_xor, Formula.leafSize_input]) _
      have hL' : ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).leafSize ≤
          2 * 4 ^ (d + 1) * 2 ^ m := hL.trans (ih (d + 1))
      have hR' :
          ((degFormula d m).bind fun i =>
            (Formula.input (idx0 i)).xor (Formula.input (idx1 i))).leafSize ≤
            2 * 4 ^ (d + 1) * 2 ^ m := by
        calc
          _ ≤ 4 * (degFormula d m).leafSize := hR
          _ ≤ 4 * (2 * 4 ^ d * 2 ^ m) := Nat.mul_le_mul_left 4 (ih d)
          _ = 2 * 4 ^ (d + 1) * 2 ^ m := by rw [pow_succ]; ring
      calc
        ((degFormula (d + 1) m).bind fun i => Formula.input (idx0 i)).leafSize +
            ((degFormula d m).bind fun i =>
              (Formula.input (idx0 i)).xor (Formula.input (idx1 i))).leafSize
            ≤ 2 * 4 ^ (d + 1) * 2 ^ m + 2 * 4 ^ (d + 1) * 2 ^ m := Nat.add_le_add hL' hR'
        _ = 2 * 4 ^ (d + 1) * 2 ^ (m + 1) := by rw [pow_succ 2 m]; ring

/-- Explicit linear-size De Morgan formula upper bound `formulaSize (isDeg d m) ≤ 2 * 4^d * 2^m`. -/
theorem formulaSize_isDeg_le (d m : ℕ) :
    formulaSize (isDeg d m) ≤ 2 * 4 ^ d * 2 ^ m :=
  (formulaSize_le (degFormula_computes d m)).trans (leafSize_degFormula_le d m)

/-- At `d = 2`, `isDeg 2 m` has De Morgan formula size at most `32 * 2 ^ m`. -/
theorem formulaSize_isDeg2_le (m : ℕ) :
    formulaSize (isDeg 2 m) ≤ 32 * 2 ^ m := by
  simpa using formulaSize_isDeg_le 2 m

/-! ### Explicit `mcspSquare` separation witnesses -/

/-- Point-indicator function on `m` bits: `true` solely at `a : BitString m`. -/
@[expose] def pointFn (m : ℕ) (a : BitString m) : BooleanFunction m :=
  fun z => decide (z = a)

/-- Any point-indicator on `m > d` variables has `𝔽₂`-degree strictly greater than `d`. -/
theorem isDegFn_pointFn_false : ∀ {d m : ℕ} (_hdm : d < m) (a : BitString m),
    isDegFn d m (pointFn m a) = false
  | 0, m + 1, _, a => by
    rw [Bool.eq_false_iff]
    intro hT
    have hConst := isDegFn_zero_iff.mp hT
    let aFlip : BitString (m + 1) := fun j => if j = 0 then !(a 0) else a j
    have h1 := hConst a
    have h2 := hConst aFlip
    have ha : pointFn (m + 1) a a = true := by simp [pointFn]
    have haf : pointFn (m + 1) a aFlip = false := by
      simp only [pointFn, decide_eq_false_iff_not]
      intro hEq
      have h0Eq := congrFun hEq 0
      simp only [aFlip, ↓reduceIte] at h0Eq
      exact Bool.not_ne_self (a 0) h0Eq
    rw [ha] at h1
    rw [haf] at h2
    have hBad : true = false := h1.trans h2.symm
    cases hBad
  | d + 1, m + 1, hdm, a => by
    have hDeriv :
        (fun y => pointFn (m + 1) a (Fin.cons false y) ^^
          pointFn (m + 1) a (Fin.cons true y)) =
        pointFn m (Fin.tail a) := by
      funext y
      by_cases hy : y = Fin.tail a
      · subst hy
        cases ha0 : a 0
        · have h0 : Fin.cons false (Fin.tail a) = a := by
            simpa [ha0] using Fin.cons_self_tail a
          have h1 : Fin.cons true (Fin.tail a) ≠ a := by
            intro hEq
            have := congrFun hEq 0
            simp [ha0] at this
          simp [pointFn, h0, h1]
        · have h1 : Fin.cons true (Fin.tail a) = a := by
            simpa [ha0] using Fin.cons_self_tail a
          have h0 : Fin.cons false (Fin.tail a) ≠ a := by
            intro hEq
            have := congrFun hEq 0
            simp [ha0] at this
          simp [pointFn, h0, h1]
      · have hNe (b : Bool) : Fin.cons b y ≠ a := fun hEq =>
          hy (funext fun j => by simpa [Fin.tail] using congrFun hEq j.succ)
        simp [pointFn, hNe false, hNe true, hy]
    simp only [isDegFn, hDeriv, Bool.and_eq_false_iff]
    right
    exact isDegFn_pointFn_false (by omega) (Fin.tail a)

/-- For `3 ≤ m`, `mcspSquare m` accepts every point-indicator truth table. -/
theorem mcspSquare_accepts_pointFn {m : ℕ} (hm : 3 ≤ m) (a : BitString m) :
    mcspSquare m (MCSP.truthTable m (pointFn m a)) = true := by
  have hSyn := Boolean.synthesis_minterm (n := m) id a
  have hEq : (fun x : BitString m => decide ((fun i => x (id i)) = a)) = pointFn m a := rfl
  rw [hEq] at hSyn
  have hBudget : 2 * m + 1 ≤ m ^ 2 := by nlinarith
  rw [mcspSquare_eq_true_iff, Equiv.symm_apply_apply]
  exact hSyn.complexity_le.trans hBudget

/-- Separation witness between `mcspSquare m` and `isDeg d m` via `pointFn m a`. -/
theorem mcspSquare_ne_isDeg_of_pointFn {d m : ℕ} (hdm : d < m) (hm : 3 ≤ m) (a : BitString m) :
    mcspSquare m (MCSP.truthTable m (pointFn m a)) = true ∧
      isDeg d m (MCSP.truthTable m (pointFn m a)) = false :=
  ⟨mcspSquare_accepts_pointFn hm a, by
    rw [isDeg_truthTable]
    exact isDegFn_pointFn_false hdm a⟩

/-- Explicit degree-`3` monomial `z₀ ∧ z₁ ∧ z₂`. -/
@[expose] def monomial3 (m : ℕ) (hm : 3 ≤ m) : BooleanFunction m :=
  fun z => (z ⟨0, by omega⟩ && z ⟨1, by omega⟩) && z ⟨2, by omega⟩

/-- For `3 ≤ m`, `mcspSquare m` accepts `monomial3 m hm` (gate cost `2 ≤ m ^ 2`). -/
theorem mcspSquare_accepts_monomial3 {m : ℕ} (hm : 3 ≤ m) :
    mcspSquare m (MCSP.truthTable m (monomial3 m hm)) = true := by
  have h0 : Synthesis interpretation (inputs m) {fun z : BitString m => z ⟨0, by omega⟩} 0 :=
    Synthesis.of_mem (s := inputs m) ⟨⟨0, by omega⟩, rfl⟩
  have h1 : Synthesis interpretation (inputs m) {fun z : BitString m => z ⟨1, by omega⟩} 0 :=
    Synthesis.of_mem (s := inputs m) ⟨⟨1, by omega⟩, rfl⟩
  have h2 : Synthesis interpretation (inputs m) {fun z : BitString m => z ⟨2, by omega⟩} 0 :=
    Synthesis.of_mem (s := inputs m) ⟨⟨2, by omega⟩, rfl⟩
  have h012 : Synthesis interpretation (inputs m) {monomial3 m hm} 2 :=
    (h0.and h1).and h2
  have hBudget : 2 ≤ m ^ 2 := by nlinarith
  rw [mcspSquare_eq_true_iff, Equiv.symm_apply_apply]
  exact h012.complexity_le.trans hBudget

/-- `isDeg 2 m` rejects `monomial3 m hm` for every `3 ≤ m`. -/
theorem isDeg_monomial3_false {m : ℕ} (hm : 3 ≤ m) :
    isDeg 2 m (MCSP.truthTable m (monomial3 m hm)) = false := by
  rw [isDeg_truthTable, Bool.eq_false_iff]
  intro hDeg
  let Φ : BitString 3 → BitString m := fun w => BitString.zeroExtend w
  have hΦ : IsAffine Φ := isAffine_zeroExtend
  have hComp : (fun w : BitString 3 => monomial3 m hm (Φ w)) = pointFn 3 (fun _ => true) := by
    funext w
    have h0 : Φ w ⟨0, by omega⟩ = w 0 := by simp [Φ, BitString.zeroExtend]
    have h1 : Φ w ⟨1, by omega⟩ = w 1 := by simp [Φ, BitString.zeroExtend]
    have h2 : Φ w ⟨2, by omega⟩ = w 2 := by simp [Φ, BitString.zeroExtend]
    simp only [monomial3, pointFn, h0, h1, h2]
    cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases hw2 : w 2 <;>
      simp [funext_iff, Fin.forall_fin_succ, hw0, hw1, hw2]
  have hBad := isDegFn_comp_affine hDeg hΦ
  rw [hComp, isDegFn_pointFn_false (d := 2) (m := 3) (by decide) (fun _ => true)] at hBad
  cases hBad

/-- At `m = 32`, `CommunicationCut.probe 22 (pointFn 9 0)` is accepted by `mcspSquare 32` while
rejected by `isDeg d 32` for every `d < 9`. -/
theorem isDeg_prefix_probe_sep_32 (d : ℕ) (hd : d < 9) :
    mcspSquare 32 (CommunicationCut.probe 22 (pointFn 9 0)) = true ∧
      isDeg d 32 (CommunicationCut.probe 22 (pointFn 9 0)) = false := by
  let f9 : BooleanFunction 9 := pointFn 9 0
  have hAcc : mcspSquare 32 (CommunicationCut.probe 22 f9) = true :=
    probe_is_accepted_shannon (k := 2) (d := 7) (s := 22) f9 (by decide)
  refine ⟨hAcc, ?_⟩
  rw [Bool.eq_false_iff]
  intro hDeg
  change isDeg d (9 + (22 + 1)) (CommunicationCut.probe 22 f9) = true at hDeg
  change isDegFn d (9 + (22 + 1))
    ((MCSP.truthTable (9 + (22 + 1))).symm (CommunicationCut.probe 22 f9)) = true at hDeg
  let Φ : BitString 9 → BitString (9 + (22 + 1)) := fun w => BitString.zeroExtend w
  have hΦ : IsAffine Φ := isAffine_zeroExtend
  have hComp :
      (fun w : BitString 9 =>
        ((MCSP.truthTable (9 + (22 + 1))).symm (CommunicationCut.probe 22 f9)) (Φ w)) = f9 := by
    funext w
    rw [CommunicationCut.truthTable_symm_probe]
    congr 1
    funext i
    simp [Φ, BitString.zeroExtend, i.isLt]
  have hBad := isDegFn_comp_affine hDeg hΦ
  rw [hComp, isDegFn_pointFn_false hd 0] at hBad
  cases hBad

end Cslib.MCSP.PolynomialBarrier
