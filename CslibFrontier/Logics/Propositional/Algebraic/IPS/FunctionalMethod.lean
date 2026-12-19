/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.FactorClosure
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.Formula
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Tactic.CircuitBound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Restricted Ideal Proof Systems, Functional Lower Bounds, and the Multiples Method

This module extends the canonical Ideal Proof System (`Cslib.Logic.PL.IPS`,
`CslibFrontier.Logics.Propositional.Algebraic.IPS`) with restricted circuit-class certificates
(`SPCertificate` for unbounded-fan-in constant-depth `SPCircuit`s and `FormulaCertificate` for
binary arithmetic formulas, together with `Certificate.IsSyntacticallyMultilinear`) and formalizes
the two principal lower-bound methods of Forbes, Shpilka, Tzameret, and Wigderson
[ForbesShpilkaTzameretWigderson2021] together with the small-image and addressing-gadget algebraic
identities used by Behera, Hansen, Limaye, and Srinivasan
[BeheraHansenLimayeSrinivasan2026]:

1. **Constant-depth and formula `IPS` certificates**:
   * `Cslib.Logic.PL.IPS.SPCertificate` wraps canonical `Cslib.Circuits.Arithmetic.SPCircuit`
     with wire-size and product-depth measures and proves soundness over commutative semirings and
     the Boolean cube (`SPCertificate.IsProof.eval_eq_zero`,
     `SPCertificate.IsRefutation.not_exists_common_zero`,
     `SPCertificate.IsRefutation.not_isBoolSolution`).
   * `Cslib.Logic.PL.IPS.FormulaCertificate` wraps canonical `Cslib.Circuits.Formula` over
     `arithSignature R` with `FormulaCertificate.toCertificate` embedding directly into
     `IPS.Certificate`, preserving formal polynomial and syntactic multilinearity
     (`FormulaCertificate.isSyntacticallyMultilinear_iff_toCertificate`).
2. **Functional lower-bound method** [ForbesShpilkaTzameretWigderson2021]:
   * `Cslib.Logic.PL.IPS.IsLinearInFirstAxiom` captures `IPS_LIN'` (linear in the main axiom
     placeholder after zeroing the remaining placeholders); it is implied both by `IsLinearInAxioms`
     (`IPS_LIN`) and—automatically, without any linearity hypothesis—by multilinearity together with
     `substZero P = 0` (`isLinearInFirstAxiom_of_mem_restrictDegree`).
   * `evalFirstOne P` (setting the main axiom placeholder to `1` and all other placeholders to `0`)
     computes a cube inverse of `f` on `{0, 1}^V` (`eval_mul_evalFirstOne_eq_one`,
     `eval_evalFirstOne_bitPoint_eq_inv`), and equals
     `multilinearExtension (fun a => (eval (bitPoint a) f)⁻¹)` whenever `P` is multilinear
     (`evalFirstOne_eq_multilinearExtension`).
   * Circuit-class transfers extract syntactically multilinear formulas
     (`exists_syntacticallyMultilinear_formula_of_refutation`), syntactically multilinear circuits
     (`exists_syntacticallyMultilinear_circuit_of_refutation`), general circuits
     (`exists_computedWithin_cubeInverse_of_isLinearInFirstAxiom`), and constant-depth `SPCircuit`s
     (`exists_spCircuit_cubeInverse_of_isLinearInFirstAxiom`) for the cube inverse of `f`.
3. **Universal multiples lower-bound method and constant-depth factor extraction**
   [ForbesShpilkaTzameretWigderson2021]:
   * For **arbitrary** (possibly nonlinear) `IPS` refutation polynomials `P` of `f :: G`,
     `multiplesPoly G P := 1 - aeval (Sum.elim X (Fin.cons 0 G.get)) P` is formally divisible by
     `f` (`dvd_multiplesPoly`) and evaluates to `1` at every common zero of `G`
     (`eval_multiplesPoly_eq_one`, `multiplesPoly_ne_zero`).
   * For constant-depth `SPCertificate` refutations of `f :: boolAxioms (Fin n) K`, substituting
     `0` for the main placeholder and `xᵢ² - xᵢ` for each Boolean placeholder produces an
     `SPCircuit` for `multiplesPoly` at product-depth `+ 1`
     (`exists_spCircuit_multiple_of_spCertificate_refutation`). Composing with constant-depth
     factor closure (`Cslib.Circuits.Arithmetic.exists_spCircuit_of_dvd`) extracts an `SPCircuit`
     for **`f` itself** of product-depth `≤ C.productDepth + 9` and polynomial wire-size in zero or
     large characteristic (`exists_spCircuit_of_spCertificate_refutation`).
4. **Small-image refutation and addressing-gadget Boolean-value algebra**
   [BeheraHansenLimayeSrinivasan2026]:
   * Any polynomial `f` whose Boolean-cube image lies in a finite set `S` with `0 ∉ S` admits a
     univariate cube inverse of degree `< #S` via `Lagrange.interpolate`
     (`exists_univariate_cubeInverse_of_image_subset`).
   * For `{0, 1}`-valued polynomials `g`, `2 * g - 1` is self-inverse on the cube
     (`two_mul_sub_one_cubeInverse`), and any `IPS` proof of `g ^ 2 - g` from `boolAxioms` lifts to
     a linear-in-axioms `IPS` refutation of `(2 * g - 1) :: boolAxioms`
     (`isRefutation_two_mul_sub_one_of_boolProof`).
   * Telescoping product (`prod_sq_sub_prod`), multiplexer (`mux_sq_sub_mux`),
     indicator-orthogonality (`indicatorPoly_mul_of_ne`), and `2⁻¹`-specialization
     (`eval_indicatorPoly_half`) identities support addressing-gadget lifting in downstream
     separations.

## Main definitions

* `Cslib.Logic.PL.IPS.SPCertificate`, `Cslib.Logic.PL.IPS.RefutableInSPWireSizeAndProductDepth`,
  `Cslib.Logic.PL.IPS.RefutableInLinearSPWireSizeAndProductDepth`: constant-depth unbounded-fan-in
  `IPS` certificates and refutability budgets.
* `Cslib.Logic.PL.IPS.Certificate.IsSyntacticallyMultilinear`,
  `Cslib.Logic.PL.IPS.FormulaCertificate`, `Cslib.Logic.PL.IPS.RefutableInMultilinearFormulaSize`:
  syntactically multilinear circuit and formula `IPS` certificates.
* `Cslib.Logic.PL.IPS.IsLinearInFirstAxiom`, `Cslib.Logic.PL.IPS.evalFirstOne`: `IPS_LIN'`
  predicate and main-axiom multiplier extraction.
* `Cslib.Logic.PL.IPS.multiplesPoly`: nonzero formal multiple of the main axiom extracted from an
  arbitrary `IPS` refutation.

## Main results

* `Cslib.Logic.PL.IPS.SPCertificate.IsProof.eval_eq_zero`,
  `Cslib.Logic.PL.IPS.SPCertificate.IsRefutation.not_isBoolSolution`,
  `Cslib.Logic.PL.IPS.FormulaCertificate.IsRefutation.not_isBoolSolution`: soundness of
  constant-depth and formula `IPS`.
* `Cslib.Logic.PL.IPS.isLinearInFirstAxiom_of_mem_restrictDegree`,
  `Cslib.Logic.PL.IPS.eval_mul_evalFirstOne_eq_one`,
  `Cslib.Logic.PL.IPS.evalFirstOne_eq_multilinearExtension`: polynomial-level functional method.
* `Cslib.Logic.PL.IPS.exists_syntacticallyMultilinear_formula_of_refutation`,
  `Cslib.Logic.PL.IPS.exists_syntacticallyMultilinear_circuit_of_refutation`,
  `Cslib.Logic.PL.IPS.exists_computedWithin_cubeInverse_of_isLinearInFirstAxiom`,
  `Cslib.Logic.PL.IPS.exists_spCircuit_cubeInverse_of_isLinearInFirstAxiom`: circuit-class
  functional lower-bound reductions.
* `Cslib.Logic.PL.IPS.dvd_multiplesPoly`, `Cslib.Logic.PL.IPS.eval_multiplesPoly_eq_one`,
  `Cslib.Logic.PL.IPS.exists_spCircuit_multiple_of_spCertificate_refutation`,
  `Cslib.Logic.PL.IPS.exists_spCircuit_of_spCertificate_refutation`: universal multiples method and
  constant-depth factor extraction.
* `Cslib.Logic.PL.IPS.exists_univariate_cubeInverse_of_image_subset`,
  `Cslib.Logic.PL.IPS.two_mul_sub_one_cubeInverse`,
  `Cslib.Logic.PL.IPS.isRefutation_two_mul_sub_one_of_boolProof`,
  `Cslib.Logic.PL.IPS.prod_sq_sub_prod`, `Cslib.Logic.PL.IPS.mux_sq_sub_mux`,
  `Cslib.Logic.PL.IPS.indicatorPoly_mul_of_ne`, `Cslib.Logic.PL.IPS.eval_indicatorPoly_half`:
  small-image and addressing-gadget algebraic lemmas.

## References

* [M. A. Forbes, A. Shpilka, I. Tzameret, A. Wigderson, *Proof Complexity Lower Bounds from
  Algebraic Circuit Complexity*][ForbesShpilkaTzameretWigderson2021]
* [A. R. Behera, M. R. D. Hansen, N. Limaye, S. Srinivasan, *Separation Results for Constant-Depth
  and Multilinear Ideal Proof Systems*][BeheraHansenLimayeSrinivasan2026]
-/

public section

namespace Cslib.Logic.PL.IPS

open Finset MvPolynomial Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

/-! ### Polynomial-level soundness helper -/

section PolySoundness

variable {V R : Type*} [CommSemiring R]

/-- Polynomial-level soundness of `IPS`: if `substZero P = 0` and `substAxioms F P = q`, then
every common zero of `F` is a zero of `q`. -/
theorem eval_eq_zero_of_substZero_substAxioms {F : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin F.length) R} {q : MvPolynomial V R}
    (h0 : substZero P = 0) (h1 : substAxioms F P = q) {x : V → R}
    (hx : ∀ f ∈ F, MvPolynomial.eval x f = 0) : MvPolynomial.eval x q = 0 := by
  rw [← h1, eval_substAxioms]
  have hpt : (Sum.elim x fun i : Fin F.length => MvPolynomial.eval x (F.get i)) =
      Sum.elim x 0 := by
    ext u
    cases u with
    | inl v => rfl
    | inr i => exact hx _ (List.get_mem F i)
  rw [hpt, ← eval_substZero, h0, map_zero]

end PolySoundness

/-! ### Section 1: Constant-depth unbounded-fan-in `IPS` (`SPCertificate`) -/

section ConstantDepthIPS

/-- A **constant-depth unbounded-fan-in `IPS` certificate** over input variables `V`, `m` axiom
placeholders `Fin m`, and coefficient semiring `K`: an unbounded-fan-in `SPCircuit K inputCount`
whose input wires read variables from `V ⊕ Fin m`. -/
structure SPCertificate (V K : Type*) (m : ℕ) where
  /-- Number of input wires read by the `SPCircuit`. -/
  inputCount : ℕ
  /-- Input variable or axiom placeholder read by each input wire. -/
  wireVar : Fin inputCount → V ⊕ Fin m
  /-- Underlying single-output unbounded-fan-in `SPCircuit`. -/
  circuit : SPCircuit K inputCount

variable {V K : Type*}

/-- The formal polynomial in `MvPolynomial (V ⊕ Fin m) K` computed by `C`. -/
@[expose] noncomputable def SPCertificate.poly [CommSemiring K] {m : ℕ}
    (C : SPCertificate V K m) : MvPolynomial (V ⊕ Fin m) K :=
  MvPolynomial.rename C.wireVar C.circuit.polynomial

/-- Total wire-and-node size `C.circuit.wireSize` of a constant-depth `IPS` certificate. -/
@[expose] def SPCertificate.wireSize {m : ℕ} (C : SPCertificate V K m) : ℕ :=
  C.circuit.wireSize

/-- The number of input wires of a constant-depth `IPS` certificate is bounded by its `wireSize`. -/
theorem SPCertificate.inputCount_le_wireSize {m : ℕ} (C : SPCertificate V K m) :
    C.inputCount ≤ C.wireSize :=
  Nat.le_add_left _ _

/-- Product-depth `C.circuit.productDepth` of a constant-depth `IPS` certificate. -/
@[expose] def SPCertificate.productDepth {m : ℕ} (C : SPCertificate V K m) : ℕ :=
  C.circuit.productDepth

/-- A constant-depth `IPS` proof of `q` from `F`. -/
@[expose] def SPCertificate.IsProof [CommSemiring K] (F : List (MvPolynomial V K))
    (C : SPCertificate V K F.length) (q : MvPolynomial V K) : Prop :=
  substZero C.poly = 0 ∧ substAxioms F C.poly = q

/-- A constant-depth `IPS` refutation of `F` (proof of `1`). -/
@[expose] def SPCertificate.IsRefutation [CommSemiring K] (F : List (MvPolynomial V K))
    (C : SPCertificate V K F.length) : Prop :=
  C.IsProof F 1

/-- A linear-in-axioms constant-depth `IPS` (`SPCircuit`-`IPS_LIN`) refutation of `F`. -/
@[expose] def SPCertificate.IsLinearRefutation [CommSemiring K] (F : List (MvPolynomial V K))
    (C : SPCertificate V K F.length) : Prop :=
  C.IsRefutation F ∧ IsLinearInAxioms C.poly

/-- `F` admits a constant-depth `SPCircuit`-`IPS` refutation of wire-size `≤ s` and product-depth
`≤ Δ`. -/
@[expose] def RefutableInSPWireSizeAndProductDepth [CommSemiring K] (F : List (MvPolynomial V K))
    (s Δ : ℕ) : Prop :=
  ∃ C : SPCertificate V K F.length, C.IsRefutation F ∧ C.wireSize ≤ s ∧ C.productDepth ≤ Δ

/-- `F` admits a linear-in-axioms constant-depth `SPCircuit`-`IPS_LIN` refutation of wire-size
`≤ s` and product-depth `≤ Δ`. -/
@[expose] def RefutableInLinearSPWireSizeAndProductDepth [CommSemiring K]
    (F : List (MvPolynomial V K)) (s Δ : ℕ) : Prop :=
  ∃ C : SPCertificate V K F.length, C.IsLinearRefutation F ∧ C.wireSize ≤ s ∧ C.productDepth ≤ Δ

/-- Monotonicity of `RefutableInSPWireSizeAndProductDepth` in size and product-depth. -/
theorem RefutableInSPWireSizeAndProductDepth.mono [CommSemiring K] {F : List (MvPolynomial V K)}
    {s s' Δ Δ' : ℕ} (h : RefutableInSPWireSizeAndProductDepth F s Δ) (hs : s ≤ s')
    (hΔ : Δ ≤ Δ') : RefutableInSPWireSizeAndProductDepth F s' Δ' :=
  let ⟨C, hC, hCs, hCΔ⟩ := h
  ⟨C, hC, hCs.trans hs, hCΔ.trans hΔ⟩

/-- Monotonicity of `RefutableInLinearSPWireSizeAndProductDepth` in size and product-depth. -/
theorem RefutableInLinearSPWireSizeAndProductDepth.mono [CommSemiring K]
    {F : List (MvPolynomial V K)} {s s' Δ Δ' : ℕ}
    (h : RefutableInLinearSPWireSizeAndProductDepth F s Δ) (hs : s ≤ s') (hΔ : Δ ≤ Δ') :
    RefutableInLinearSPWireSizeAndProductDepth F s' Δ' :=
  let ⟨C, hC, hCs, hCΔ⟩ := h
  ⟨C, hC, hCs.trans hs, hCΔ.trans hΔ⟩

/-- Every linear-in-axioms constant-depth `IPS` refutation is a general constant-depth `IPS`
refutation within the same size and product-depth budgets. -/
theorem RefutableInLinearSPWireSizeAndProductDepth.general [CommSemiring K]
    {F : List (MvPolynomial V K)} {s Δ : ℕ}
    (h : RefutableInLinearSPWireSizeAndProductDepth F s Δ) :
    RefutableInSPWireSizeAndProductDepth F s Δ :=
  let ⟨C, hC, hCs, hCΔ⟩ := h
  ⟨C, hC.1, hCs, hCΔ⟩

/-- **Soundness of constant-depth `IPS`**: every common zero of `F` is a zero of `q`. -/
theorem SPCertificate.IsProof.eval_eq_zero [CommSemiring K] {F : List (MvPolynomial V K)}
    {C : SPCertificate V K F.length} {q : MvPolynomial V K} (h : C.IsProof F q) {x : V → K}
    (hx : ∀ f ∈ F, MvPolynomial.eval x f = 0) : MvPolynomial.eval x q = 0 :=
  eval_eq_zero_of_substZero_substAxioms h.1 h.2 hx

/-- Over a nontrivial commutative semiring, a constant-depth `IPS` refutation rules out common
zeros of `F`. -/
theorem SPCertificate.IsRefutation.not_exists_common_zero [CommSemiring K] [Nontrivial K]
    {F : List (MvPolynomial V K)} {C : SPCertificate V K F.length} (h : C.IsRefutation F) :
    ¬ ∃ x : V → K, ∀ f ∈ F, MvPolynomial.eval x f = 0 := by
  rintro ⟨x, hx⟩
  have h1 := h.eval_eq_zero hx
  rw [map_one] at h1
  exact one_ne_zero h1

/-- **Boolean-cube soundness of constant-depth `IPS`**: a constant-depth `IPS` refutation of
`F ++ boolAxioms V K` rules out Boolean solutions of `F`. -/
theorem SPCertificate.IsRefutation.not_isBoolSolution [CommRing K] [Nontrivial K] [Fintype V]
    {F : List (MvPolynomial V K)} {C : SPCertificate V K (F ++ boolAxioms V K).length}
    (h : C.IsRefutation (F ++ boolAxioms V K)) (x : V → Bool) : ¬ IsBoolSolution F x :=
  fun hx => h.not_exists_common_zero
    ⟨bitPoint x, fun f hf => (isBoolSolution_append_boolAxioms F x).2 hx f hf⟩

end ConstantDepthIPS

/-! ### Section 2: Syntactically multilinear circuits and `FormulaCertificate` -/

section MultilinearIPS

variable {V R : Type*}

/-- An `IPS.Certificate` is **syntactically multilinear** when its underlying arithmetic circuit
is syntactically multilinear (`Circuit.IsSyntacticallyMultilinear`) and its wire-variable labeling
is injective (so distinct circuit inputs never alias the same variable or placeholder). -/
@[expose] def Certificate.IsSyntacticallyMultilinear {m : ℕ} (C : Certificate V R m) : Prop :=
  C.circuit.IsSyntacticallyMultilinear ∧ Function.Injective C.wireVar

/-- Every syntactically multilinear `IPS.Certificate` computes a multilinear polynomial in
`MvPolynomial (V ⊕ Fin m) R`. -/
theorem Certificate.IsSyntacticallyMultilinear.poly_mem_restrictDegree [CommSemiring R] {m : ℕ}
    {C : Certificate V R m} (hC : C.IsSyntacticallyMultilinear) :
    C.poly ∈ MvPolynomial.restrictDegree (V ⊕ Fin m) R 1 := by
  classical
  have hren : C.poly = C.circuit.eval (arithInterpretationWith R MvPolynomial.C)
      (X ∘ C.wireVar) 0 :=
    Circuit.rename_polynomial C.circuit C.wireVar 0
  rw [hren]
  exact C.circuit.program.trace_mem_restrictDegree hC.1 id (X ∘ C.wireVar)
    (fun i => {C.wireVar i}) (fun i j hij => Finset.disjoint_singleton.mpr (hC.2.ne hij))
    (fun _ => vars_X_subset) (fun i => by
      rw [mem_restrictDegree]
      intro d hd u
      have hd_eq : d = Finsupp.single (C.wireVar i) 1 :=
        Finset.mem_singleton.1 (support_monomial_subset hd)
      subst hd_eq
      by_cases hu : u = C.wireVar i
      · rw [hu, Finsupp.single_eq_same]
      · rw [Finsupp.single_apply, ite_eq_right hu]
        exact Nat.zero_le 1)
    (C.circuit.outputs 0)

/-- A **formula `IPS` certificate** over input variables `V`, `m` axiom placeholders `Fin m`, and
coefficient semiring `R`: a binary arithmetic `Formula (arithSignature R) inputCount` whose input
leaves read variables from `V ⊕ Fin m`. -/
structure FormulaCertificate (V R : Type*) (m : ℕ) where
  /-- Number of distinct input leaf labels read by the formula. -/
  inputCount : ℕ
  /-- Input variable or axiom placeholder read by each input label. -/
  wireVar : Fin inputCount → V ⊕ Fin m
  /-- Underlying binary arithmetic formula over `arithSignature R`. -/
  formula : Formula (arithSignature R) inputCount

/-- The formal polynomial in `MvPolynomial (V ⊕ Fin m) R` computed by `F`. -/
@[expose] noncomputable def FormulaCertificate.poly [CommSemiring R] {m : ℕ}
    (F : FormulaCertificate V R m) : MvPolynomial (V ⊕ Fin m) R :=
  MvPolynomial.rename F.wireVar F.formula.arithPoly

/-- Gate count `F.formula.size` of a formula `IPS` certificate. -/
@[expose] def FormulaCertificate.size {m : ℕ} (F : FormulaCertificate V R m) : ℕ :=
  F.formula.size

/-- Depth `F.formula.depth` of a formula `IPS` certificate. -/
@[expose] def FormulaCertificate.depth {m : ℕ} (F : FormulaCertificate V R m) : ℕ :=
  F.formula.depth

/-- Compile a `FormulaCertificate` into a circuit `IPS.Certificate` via `Formula.toCircuit`. -/
@[expose] def FormulaCertificate.toCertificate {m : ℕ} (F : FormulaCertificate V R m) :
    Certificate V R m where
  inputCount := F.inputCount
  wireVar := F.wireVar
  circuit := F.formula.toCircuit

/-- Compiling a `FormulaCertificate` preserves its formal polynomial. -/
@[simp] theorem FormulaCertificate.poly_toCertificate [CommSemiring R] {m : ℕ}
    (F : FormulaCertificate V R m) : F.toCertificate.poly = F.poly := by
  simp only [toCertificate, Certificate.poly, FormulaCertificate.poly]
  congr 1
  exact F.formula.eval_toCircuit (arithInterpretationWith R MvPolynomial.C) X 0

/-- A `FormulaCertificate` proof of `q` from `F_sys`. -/
@[expose] def FormulaCertificate.IsProof [CommSemiring R] (F_sys : List (MvPolynomial V R))
    (F : FormulaCertificate V R F_sys.length) (q : MvPolynomial V R) : Prop :=
  substZero F.poly = 0 ∧ substAxioms F_sys F.poly = q

/-- A `FormulaCertificate` refutation of `F_sys` (proof of `1`). -/
@[expose] def FormulaCertificate.IsRefutation [CommSemiring R] (F_sys : List (MvPolynomial V R))
    (F : FormulaCertificate V R F_sys.length) : Prop :=
  F.IsProof F_sys 1

/-- A `FormulaCertificate` is **syntactically multilinear** when its underlying formula is
syntactically multilinear and its wire-variable labeling is injective. -/
@[expose] def FormulaCertificate.IsSyntacticallyMultilinear {m : ℕ}
    (F : FormulaCertificate V R m) : Prop :=
  F.formula.IsSyntacticallyMultilinear ∧ Function.Injective F.wireVar

private theorem formula_isSM_of_toCircuit {n : ℕ} (G : Formula (arithSignature R) n)
    (hc : G.toCircuit.IsSyntacticallyMultilinear) : G.IsSyntacticallyMultilinear := by
  induction G with
  | input _ => trivial
  | gate op args ih =>
    dsimp only [Circuit.IsSyntacticallyMultilinear, Formula.toCircuit] at hc
    rw [Program.isDecomposableAt_iff_decomposesOver, Circuit.decomposesOver_comp,
      Circuit.decomposesOver_pi, Circuit.decomposesOver_oneGate] at hc
    refine ⟨fun hop a b hab => ?_, fun a => ih a ((Program.isDecomposableAt_iff_decomposesOver
      _ _).2 (hc.1 a))⟩
    have hdisj := hc.2 hop hab
    dsimp only at hdisj
    have hsupp (u : Fin ((arithSignature R).Arity op)) :
        ((Circuit.pi fun j => (args j).toCircuit).program.wireSupport
          ((Circuit.pi fun j => (args j).toCircuit).outputs (id u))).biUnion
          (fun i => {i}) = (args u).varSupport := by
      rw [← Program.trace_supportInterpretation]
      change (Circuit.pi fun j => (args j).toCircuit).eval
        (supportInterpretation (arithSignature R) n) (fun i => {i}) u = _
      rw [Circuit.eval_pi]
      exact (args u).eval_toCircuit _ _ 0
    rwa [hsupp a, hsupp b] at hdisj

/-- Compiling a `FormulaCertificate` preserves syntactic multilinearity. -/
theorem FormulaCertificate.isSyntacticallyMultilinear_iff_toCertificate {m : ℕ}
    (F : FormulaCertificate V R m) :
    F.IsSyntacticallyMultilinear ↔ F.toCertificate.IsSyntacticallyMultilinear :=
  and_congr
    ⟨Formula.DecomposesOver.isDecomposableAt_toCircuit, formula_isSM_of_toCircuit F.formula⟩
    Iff.rfl

/-- Every syntactically multilinear `FormulaCertificate` computes a multilinear polynomial. -/
theorem FormulaCertificate.IsSyntacticallyMultilinear.poly_mem_restrictDegree [CommSemiring R]
    {m : ℕ} {F : FormulaCertificate V R m} (hF : F.IsSyntacticallyMultilinear) :
    F.poly ∈ MvPolynomial.restrictDegree (V ⊕ Fin m) R 1 := by
  rw [← F.poly_toCertificate]
  exact (F.isSyntacticallyMultilinear_iff_toCertificate.1 hF).poly_mem_restrictDegree

/-- Soundness of `FormulaCertificate` proofs over any commutative semiring. -/
theorem FormulaCertificate.IsProof.eval_eq_zero [CommSemiring R] {F_sys : List (MvPolynomial V R)}
    {F : FormulaCertificate V R F_sys.length} {q : MvPolynomial V R} (h : F.IsProof F_sys q)
    {x : V → R} (hx : ∀ f ∈ F_sys, MvPolynomial.eval x f = 0) : MvPolynomial.eval x q = 0 :=
  eval_eq_zero_of_substZero_substAxioms h.1 h.2 hx

/-- Over a nontrivial commutative semiring, a `FormulaCertificate` refutation rules out common
zeros. -/
theorem FormulaCertificate.IsRefutation.not_exists_common_zero [CommSemiring R] [Nontrivial R]
    {F_sys : List (MvPolynomial V R)} {F : FormulaCertificate V R F_sys.length}
    (h : F.IsRefutation F_sys) : ¬ ∃ x : V → R, ∀ f ∈ F_sys, MvPolynomial.eval x f = 0 := by
  rintro ⟨x, hx⟩
  have h1 := h.eval_eq_zero hx
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Boolean-cube soundness of `FormulaCertificate` refutations. -/
theorem FormulaCertificate.IsRefutation.not_isBoolSolution [CommRing R] [Nontrivial R] [Fintype V]
    {F_sys : List (MvPolynomial V R)}
    {F : FormulaCertificate V R (F_sys ++ boolAxioms V R).length}
    (h : F.IsRefutation (F_sys ++ boolAxioms V R)) (x : V → Bool) : ¬ IsBoolSolution F_sys x :=
  fun hx => h.not_exists_common_zero
    ⟨bitPoint x, fun f hf => (isBoolSolution_append_boolAxioms F_sys x).2 hx f hf⟩

/-- `F_sys` admits a syntactically multilinear formula `IPS` refutation of gate size at most `s`. -/
@[expose] def RefutableInMultilinearFormulaSize [CommSemiring R] (F_sys : List (MvPolynomial V R))
    (s : ℕ) : Prop :=
  ∃ F : FormulaCertificate V R F_sys.length,
    F.IsRefutation F_sys ∧ F.IsSyntacticallyMultilinear ∧ F.size ≤ s

end MultilinearIPS

/-! ### Section 3: Polynomial-level functional lower-bound method (`IPS_LIN'` & multilinear) -/

section FunctionalMethodPoly

variable {V R : Type*}

/-- A polynomial `P : MvPolynomial (V ⊕ Fin (k + 1)) R` is **linear in the first axiom placeholder
(`IPS_LIN'`)** when every supported monomial that is independent of the trailing placeholders
`Sum.inr j.succ` has exact degree `1` in the first placeholder `Sum.inr 0`
[ForbesShpilkaTzameretWigderson2021]. -/
@[expose] def IsLinearInFirstAxiom [CommSemiring R] {k : ℕ}
    (P : MvPolynomial (V ⊕ Fin (k + 1)) R) : Prop :=
  ∀ d ∈ P.support, (∀ j : Fin k, d (Sum.inr j.succ) = 0) → d (Sum.inr 0) = 1

/-- Every polynomial linear in all axiom placeholders (`IPS_LIN`) is linear in the first axiom
placeholder (`IPS_LIN'`). -/
theorem IsLinearInAxioms.isLinearInFirstAxiom [CommSemiring R] {k : ℕ}
    {P : MvPolynomial (V ⊕ Fin (k + 1)) R} (hP : IsLinearInAxioms P) :
    IsLinearInFirstAxiom P := fun d hd htrail => by
  have hsum := hP d hd
  rw [Fin.sum_univ_succ] at hsum
  have h0 : (∑ j : Fin k, d (Sum.inr j.succ)) = 0 := Finset.sum_eq_zero fun j _ => htrail j
  omega

private theorem coeff_substZero [CommSemiring R] {ι : Type*} (P : MvPolynomial (V ⊕ ι) R)
    (d : V →₀ ℕ) :
    (substZero P).coeff d = P.coeff (Finsupp.mapDomain Sum.inl d) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [substZero, map_add, AddMonoidAlgebra.coeff_add] at ihp ihq ⊢
    change ((aeval (Sum.elim X 0)) p).coeff d + ((aeval (Sum.elim X 0)) q).coeff d =
      p.coeff (Finsupp.mapDomain Sum.inl d) + q.coeff (Finsupp.mapDomain Sum.inl d)
    rw [ihp, ihq]
  | monomial m a =>
    rw [substZero, aeval_monomial, algebraMap_eq, Finsupp.prod]
    by_cases hall : ∀ i : ι, m (Sum.inr i) = 0
    · let mV : V →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
      have hm_eq : Finsupp.mapDomain (Sum.inl : V → V ⊕ ι) mV = m := by
        ext u
        cases u with
        | inl v =>
          rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
          rfl
        | inr i =>
          rw [hall i]
          exact Finsupp.mapDomain_of_notMem_range mV (Sum.inr i) fun ⟨_, h⟩ => nomatch h
      have hprod : (∏ u ∈ m.support,
          (Sum.elim (X : V → MvPolynomial V R) (0 : ι → MvPolynomial V R) u) ^ m u) =
          monomial mV (1 : R) := by
        have hsub : m.support ⊆ mV.support.image Sum.inl := by
          intro u hu
          cases u with
          | inl v =>
            have hv : m (Sum.inl v) ≠ 0 := Finsupp.mem_support_iff.1 hu
            exact Finset.mem_image.2 ⟨v, Finsupp.mem_support_iff.2 hv, rfl⟩
          | inr i => exact absurd (hall i) (Finsupp.mem_support_iff.1 hu)
        rw [Finset.prod_subset hsub]
        · rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h), monomial_eq, map_one,
            one_mul, Finsupp.prod]
          refine Finset.prod_congr rfl fun v _ => ?_
          simp [mV]
        · intro u _ hnot
          have h0 : m u = 0 := by
            by_contra hne
            exact hnot (Finsupp.mem_support_iff.2 hne)
          rw [h0, pow_zero]
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial, coeff_monomial, ← hm_eq]
      by_cases hEq : d = mV
      · rw [hEq, ite_eq_left rfl, ite_eq_left rfl]
      · have hne : Finsupp.mapDomain (Sum.inl : V → V ⊕ ι) d ≠ Finsupp.mapDomain Sum.inl mV :=
          fun h => hEq (Finsupp.mapDomain_injective Sum.inl_injective h)
        rw [ite_eq_right hEq, ite_eq_right hne]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hzero : (∏ u ∈ m.support,
          (Sum.elim (X : V → MvPolynomial V R) (0 : ι → MvPolynomial V R) u) ^ m u) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [zero_pow hi])
      have hne : Finsupp.mapDomain Sum.inl d ≠ m := fun hEq => by
        have h0 : Finsupp.mapDomain (Sum.inl : V → V ⊕ ι) d (Sum.inr i) = 0 :=
          Finsupp.mapDomain_of_notMem_range d (Sum.inr i) fun ⟨_, h⟩ => nomatch h
        exact hi (by rw [← hEq, h0])
      rw [hzero, mul_zero, coeff_monomial, ite_eq_right hne]
      simp

/-- **Automatic `IPS_LIN'` for multilinear `IPS`**: any multilinear polynomial
`P ∈ restrictDegree (V ⊕ Fin (k + 1)) R 1` satisfying `substZero P = 0` is automatically linear in
the first axiom placeholder (without any linearity assumption on the trailing placeholders). -/
theorem isLinearInFirstAxiom_of_mem_restrictDegree [CommSemiring R] {k : ℕ}
    {P : MvPolynomial (V ⊕ Fin (k + 1)) R}
    (hml : P ∈ MvPolynomial.restrictDegree (V ⊕ Fin (k + 1)) R 1) (h0 : substZero P = 0) :
    IsLinearInFirstAxiom P := by
  classical
  intro d hd htrail
  have hle : d (Sum.inr 0) ≤ 1 := (mem_restrictDegree _ _ _).1 hml d hd (Sum.inr 0)
  by_contra hne
  have hd0 : d (Sum.inr 0) = 0 := by omega
  have hall : ∀ i : Fin (k + 1), d (Sum.inr i) = 0 := Fin.cases hd0 htrail
  let dV : V →₀ ℕ := d.comapDomain Sum.inl Sum.inl_injective.injOn
  have hmap : Finsupp.mapDomain (Sum.inl : V → V ⊕ Fin (k + 1)) dV = d := by
    ext u
    cases u with
    | inl v =>
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      rfl
    | inr i =>
      rw [hall i]
      exact Finsupp.mapDomain_of_notMem_range dV (Sum.inr i) fun ⟨_, h⟩ => nomatch h
  have hcoeff := coeff_substZero P dV
  rw [h0, hmap] at hcoeff
  have hzero : (0 : MvPolynomial V R).coeff dV = 0 := by simp
  rw [hzero] at hcoeff
  exact (mem_support_iff.1 hd) hcoeff.symm

/-- Extract the main-axiom multiplier by setting the first placeholder `Sum.inr 0 ↦ 1` and all
trailing placeholders `Sum.inr j.succ ↦ 0` while keeping input variables `Sum.inl v ↦ X v`. -/
@[expose] noncomputable def evalFirstOne [CommSemiring R] {k : ℕ}
    (P : MvPolynomial (V ⊕ Fin (k + 1)) R) : MvPolynomial V R :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (Fin.cons 1 0)) P

/-- Evaluating `evalFirstOne P` at `x : V → R` evaluates `P` at `(x, 1, 0, …, 0)`. -/
theorem eval_evalFirstOne [CommSemiring R] {k : ℕ} (x : V → R)
    (P : MvPolynomial (V ⊕ Fin (k + 1)) R) :
    MvPolynomial.eval x (evalFirstOne P) = MvPolynomial.eval (Sum.elim x (Fin.cons 1 0)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalFirstOne]
  | add p q ihp ihq =>
    simp only [evalFirstOne, map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p u ih =>
    simp only [evalFirstOne, map_mul, aeval_X, eval_X] at ih ⊢
    rw [ih]
    cases u with
    | inl v => simp
    | inr i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp

/-- `evalFirstOne` preserves multilinearity (`restrictDegree _ _ 1`). -/
theorem evalFirstOne_mem_restrictDegree [CommSemiring R] {k : ℕ}
    {P : MvPolynomial (V ⊕ Fin (k + 1)) R}
    (hml : P ∈ MvPolynomial.restrictDegree (V ⊕ Fin (k + 1)) R 1) :
    evalFirstOne P ∈ MvPolynomial.restrictDegree V R 1 := by
  classical
  rw [P.as_sum, evalFirstOne, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  by_cases htrail : ∀ j : Fin k, d (Sum.inr j.succ) = 0
  · let dV : V →₀ ℕ := d.comapDomain Sum.inl Sum.inl_injective.injOn
    have hprod : (∏ u ∈ d.support,
        (Sum.elim (X : V → MvPolynomial V R) (Fin.cons 1 0) u) ^ d u) = monomial dV (1 : R) := by
      have hsub : d.support ⊆ insert (Sum.inr 0)
          (dV.support.image (Sum.inl : V → V ⊕ Fin (k + 1))) := by
        intro u hu
        cases u with
        | inl v =>
          have hv : d (Sum.inl v) ≠ 0 := Finsupp.mem_support_iff.1 hu
          exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨v, Finsupp.mem_support_iff.2 hv, rfl⟩)
        | inr i =>
          revert hu
          refine Fin.cases (fun _ => Finset.mem_insert_self _ _) (fun j hj => ?_) i
          exact absurd (htrail j) (Finsupp.mem_support_iff.1 hj)
      rw [Finset.prod_subset hsub]
      · rw [Finset.prod_insert (by simp), Sum.elim_inr, Fin.cons_zero, one_pow, one_mul,
          Finset.prod_image (fun _ _ _ _ hab => Sum.inl_injective hab)]
        rw [monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_congr rfl fun v _ => ?_
        simp [dV]
      · intro u _ hnot
        have h0 : d u = 0 := by
          by_contra hne
          exact hnot (Finsupp.mem_support_iff.2 hne)
        rw [h0, pow_zero]
    rw [hprod, C_mul_monomial, mul_one, mem_restrictDegree]
    intro e he v
    have hed : e = dV := Finset.mem_singleton.1 (support_monomial_subset he)
    subst hed
    exact (mem_restrictDegree _ _ _).1 hml d hd (Sum.inl v)
  · push Not at htrail
    obtain ⟨j, hj⟩ := htrail
    have hzero : (∏ u ∈ d.support,
        (Sum.elim (X : V → MvPolynomial V R) (Fin.cons 1 0) u) ^ d u) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj) (by simp [zero_pow hj])
    rw [hzero, mul_zero]
    exact Submodule.zero_mem _

/-- **Polynomial-level functional lower-bound identity** [ForbesShpilkaTzameretWigderson2021]:
if `P` is linear in the first axiom placeholder (`IsLinearInFirstAxiom P`) and
`substAxioms (f :: G) P = 1`, then at every common zero `x` of `G`,
`eval x f * eval x (evalFirstOne P) = 1`. -/
theorem eval_mul_evalFirstOne_eq_one [CommSemiring R] {f : MvPolynomial V R}
    {G : List (MvPolynomial V R)} {P : MvPolynomial (V ⊕ Fin (f :: G).length) R}
    (hlin : IsLinearInFirstAxiom (k := G.length) P)
    (href : substAxioms (f :: G) P = 1) {x : V → R}
    (hx : ∀ g ∈ G, MvPolynomial.eval x g = 0) :
    MvPolynomial.eval x f * MvPolynomial.eval x (evalFirstOne (k := G.length) P) = 1 := by
  classical
  have h1 : MvPolynomial.eval x (substAxioms (f :: G) P) = 1 := by
    rw [href, map_one]
  rw [eval_substAxioms, P.as_sum, map_sum] at h1
  rw [eval_evalFirstOne, P.as_sum, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [eval_monomial, Finsupp.prod]
  let φ₁ : V ⊕ Fin (G.length + 1) → R := Sum.elim x (Fin.cons 1 0)
  let φ₂ : V ⊕ Fin (G.length + 1) → R :=
    Sum.elim x (fun i : Fin (f :: G).length => eval x ((f :: G).get i))
  change eval x f * (P.coeff d * ∏ u ∈ d.support, φ₁ u ^ d u) =
    P.coeff d * ∏ u ∈ d.support, φ₂ u ^ d u
  by_cases htrail : ∀ j : Fin G.length, d (Sum.inr j.succ) = 0
  · have hd0 : d (Sum.inr 0) = 1 := hlin d hd htrail
    have hmem0 : (Sum.inr 0 : V ⊕ Fin (G.length + 1)) ∈ d.support :=
      Finsupp.mem_support_iff.2 (by omega)
    rw [← Finset.mul_prod_erase d.support (fun u => φ₁ u ^ d u) hmem0,
      ← Finset.mul_prod_erase d.support (fun u => φ₂ u ^ d u) hmem0]
    have hφ₁0 : φ₁ (Sum.inr 0) ^ d (Sum.inr 0) = 1 := by
      simp [φ₁, hd0]
    have hφ₂0 : φ₂ (Sum.inr 0) ^ d (Sum.inr 0) = eval x f := by
      simp [φ₂, hd0]
    have hrest : (∏ u ∈ d.support.erase (Sum.inr 0), φ₁ u ^ d u) =
        ∏ u ∈ d.support.erase (Sum.inr 0), φ₂ u ^ d u := by
      refine Finset.prod_congr rfl fun u hu => ?_
      cases u with
      | inl v => rfl
      | inr i =>
        revert hu
        refine Fin.cases (fun h0 => absurd rfl (Finset.ne_of_mem_erase h0)) (fun j hj => ?_) i
        exact absurd (htrail j) (Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase hj))
    rw [hφ₁0, hφ₂0, hrest]
    ring
  · push Not at htrail
    obtain ⟨j, hj⟩ := htrail
    have hmem : (Sum.inr j.succ : V ⊕ Fin (G.length + 1)) ∈ d.support :=
      Finsupp.mem_support_iff.2 hj
    have hL : (∏ u ∈ d.support, φ₁ u ^ d u) = 0 :=
      Finset.prod_eq_zero hmem (by simp [φ₁, zero_pow hj])
    have hR : (∏ u ∈ d.support, φ₂ u ^ d u) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      have hgj : φ₂ (Sum.inr j.succ) = 0 := hx _ (List.get_mem G j)
      rw [hgj, zero_pow hj]
    rw [hL, hR, mul_zero, mul_zero]

/-- **Cube-inverse evaluation identity** [ForbesShpilkaTzameretWigderson2021]: over a field `K`,
for any `IPS_LIN'` refutation polynomial `P` of `f :: boolAxioms V K`, `evalFirstOne P` agrees
with `(eval (bitPoint a) f)⁻¹` at every point `a : V → Bool` of the Boolean cube. -/
theorem eval_evalFirstOne_bitPoint_eq_inv {K : Type*} [Field K] [Fintype V]
    {f : MvPolynomial V K} {P : MvPolynomial (V ⊕ Fin (f :: boolAxioms V K).length) K}
    (hlin : IsLinearInFirstAxiom (k := (boolAxioms V K).length) P)
    (href : substAxioms (f :: boolAxioms V K) P = 1) (a : V → Bool) :
    MvPolynomial.eval (bitPoint a) (evalFirstOne (k := (boolAxioms V K).length) P) =
      (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
  have hmul := eval_mul_evalFirstOne_eq_one hlin href (x := bitPoint a)
    fun g hg => by
      obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hg
      exact eval_boolAxiom a i
  exact eq_inv_of_mul_eq_one_right hmul

/-- **Exact multilinear functional inverse** [ForbesShpilkaTzameretWigderson2021]: over a field `K`,
for **any** multilinear `IPS` refutation polynomial `P` of `f :: boolAxioms V K` (with no linearity
hypothesis), `evalFirstOne P` equals the unique multilinear extension of `a ↦ (eval (bitPoint a)
f)⁻¹` on `{0, 1}^V`. -/
theorem evalFirstOne_eq_multilinearExtension {K : Type*} [Field K] [Fintype V] [DecidableEq V]
    {f : MvPolynomial V K} {P : MvPolynomial (V ⊕ Fin (f :: boolAxioms V K).length) K}
    (hml : P ∈ MvPolynomial.restrictDegree (V ⊕ Fin (f :: boolAxioms V K).length) K 1)
    (h0 : substZero P = 0) (h1 : substAxioms (f :: boolAxioms V K) P = 1) :
    evalFirstOne (k := (boolAxioms V K).length) P =
      multilinearExtension fun a : V → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
  have hlin := isLinearInFirstAxiom_of_mem_restrictDegree (k := (boolAxioms V K).length) hml h0
  rw [eq_multilinearExtension_of_mem_restrictDegree (evalFirstOne_mem_restrictDegree hml)]
  congr 1
  funext a
  exact eval_evalFirstOne_bitPoint_eq_inv hlin h1 a

end FunctionalMethodPoly

/-! ### Section 4: Circuit-class functional lower-bound reductions -/

section FunctionalMethodCircuits

private def formulaFirstOneSub {K : Type*} [Zero K] [One K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) : Formula (arithSignature K) n :=
  match wireVar i with
  | .inl v => .input v
  | .inr j =>
      if j = 0 then .gate (.const 1) Fin.elim0
      else .gate (.const 0) Fin.elim0

private theorem varSupport_formulaFirstOneSub {K : Type*} [Zero K] [One K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (formulaFirstOneSub (K := K) wireVar i).varSupport =
      match wireVar i with
      | .inl v => {v}
      | .inr _ => ∅ := by
  unfold formulaFirstOneSub
  cases wireVar i with
  | inl v => rfl
  | inr j =>
    dsimp only
    split_ifs <;> simp [Formula.varSupport, supportInterpretation]

private theorem arithPoly_formulaFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (formulaFirstOneSub (K := K) wireVar i).arithPoly =
      Sum.elim (X : Fin n → MvPolynomial (Fin n) K) (Fin.cons 1 0) (wireVar i) := by
  unfold formulaFirstOneSub
  cases wireVar i with
  | inl v => rfl
  | inr j =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · simp [Fin.succ_ne_zero]

private theorem varSupport_bind {σ : Signature} {m n : ℕ}
    (F : Formula σ m) (s : Fin m → Formula σ n) :
    (F.bind s).varSupport = F.eval (supportInterpretation σ n) (fun i => (s i).varSupport) := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [Formula.gate_bind, Formula.varSupport, Formula.eval_gate, supportInterpretation]
    refine Finset.biUnion_congr rfl fun j _ => ih j

private theorem isSyntacticallyMultilinear_bind {K : Type*} {m n : ℕ}
    {F : Formula (arithSignature K) m} (hF : F.IsSyntacticallyMultilinear)
    {s : Fin m → Formula (arithSignature K) n}
    (hs_sm : ∀ i, (s i).IsSyntacticallyMultilinear)
    (hs_disj : Pairwise fun i j => Disjoint (s i).varSupport (s j).varSupport) :
    (F.bind s).IsSyntacticallyMultilinear := by
  induction F with
  | input i => exact hs_sm i
  | gate op args ih =>
    obtain ⟨hop, hargs⟩ := hF
    refine ⟨fun h a b hab => ?_, fun a => ih a (hargs a)⟩
    have hdisj := hop h hab
    change Disjoint ((args a).bind s).varSupport ((args b).bind s).varSupport
    rw [varSupport_bind, varSupport_bind]
    have hbi (G : Formula (arithSignature K) m) :
        G.eval (supportInterpretation (arithSignature K) n) (fun i => (s i).varSupport) =
          G.varSupport.biUnion (fun i => (s i).varSupport) := by
      induction G with
      | input i => simp [Formula.varSupport]
      | gate op' args' ih' =>
        simp only [Formula.varSupport, Formula.eval_gate, supportInterpretation,
          Finset.biUnion_biUnion]
        exact Finset.biUnion_congr rfl fun j _ => ih' j
    rw [hbi (args a), hbi (args b), Finset.disjoint_biUnion_left]
    intro i hi
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact hs_disj fun hij => Finset.disjoint_left.mp hdisj hi (hij ▸ hj)

private theorem arithPoly_bind {K : Type*} [CommSemiring K] {m n : ℕ}
    (F : Formula (arithSignature K) m) (s : Fin m → Formula (arithSignature K) n) :
    (F.bind s).arithPoly = aeval (fun i => (s i).arithPoly) F.arithPoly := by
  induction F with
  | input i => simp [Formula.arithPoly]
  | gate op args ih =>
    cases op with
    | const c => simp [Formula.arithPoly]
    | add =>
      rw [Formula.gate_bind, Formula.arithPoly_add, Formula.arithPoly_add, map_add, ih 0, ih 1]
    | mul =>
      rw [Formula.gate_bind, Formula.arithPoly_mul, Formula.arithPoly_mul, map_mul, ih 0, ih 1]

/-- **Functional lower-bound reduction for syntactically multilinear formula `IPS`**
[ForbesShpilkaTzameretWigderson2021], [BeheraHansenLimayeSrinivasan2026]:
any syntactically multilinear `FormulaCertificate` refutation `F` of `f :: boolAxioms (Fin n) K`
over a field `K` yields a syntactically multilinear `Formula (arithSignature K) n` computing the
unique multilinear cube inverse `multilinearExtension (fun a => (eval (bitPoint a) f)⁻¹)` with
gate size at most `F.formula.size + F.formula.leafSize`, leaf size at most `F.formula.leafSize`,
and depth at most `F.depth + 1`. -/
theorem exists_syntacticallyMultilinear_formula_of_refutation {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    {F : FormulaCertificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : F.IsRefutation (f :: boolAxioms (Fin n) K))
    (hml : F.IsSyntacticallyMultilinear) :
    ∃ G : Formula (arithSignature K) n,
      G.IsSyntacticallyMultilinear ∧
      G.arithPoly =
        multilinearExtension (fun a : Fin n → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹) ∧
      G.size ≤ F.formula.size + F.formula.leafSize ∧
      G.leafSize ≤ F.formula.leafSize ∧
      G.depth ≤ F.depth + 1 := by
  let s : Fin F.inputCount → Formula (arithSignature K) n :=
    formulaFirstOneSub (k := (boolAxioms (Fin n) K).length) F.wireVar
  have hs_sm : ∀ i, (s i).IsSyntacticallyMultilinear := fun i => by
    dsimp only [s, formulaFirstOneSub]
    cases F.wireVar i with
    | inl _ => trivial
    | inr j =>
      dsimp only
      split_ifs <;> exact ⟨fun h => (by cases h), fun a => Fin.elim0 a⟩
  have hs_disj : Pairwise fun i j => Disjoint (s i).varSupport (s j).varSupport := by
    intro i j hij
    rw [varSupport_formulaFirstOneSub, varSupport_formulaFirstOneSub]
    cases hi : F.wireVar i with
    | inl vi =>
      cases hj : F.wireVar j with
      | inl vj =>
        refine Finset.disjoint_singleton.mpr fun hEq => hij (hml.2 ?_)
        rw [hi, hj, hEq]
      | inr _ => exact Finset.disjoint_empty_right _
    | inr _ => exact Finset.disjoint_empty_left _
  have hs_size : ∀ i, (s i).size ≤ 1 := fun i => by
    dsimp only [s, formulaFirstOneSub]
    cases F.wireVar i with
    | inl _ => simp
    | inr j =>
      dsimp only
      split_ifs <;> simp
  have hs_leaf : ∀ i, (s i).leafSize ≤ 1 := fun i => by
    dsimp only [s, formulaFirstOneSub]
    cases F.wireVar i with
    | inl _ => simp
    | inr j =>
      dsimp only
      split_ifs <;> simp
  have hs_depth : ∀ i, (s i).depth ≤ 1 := fun i => by
    dsimp only [s, formulaFirstOneSub]
    cases F.wireVar i with
    | inl _ => simp
    | inr j =>
      dsimp only
      split_ifs <;> simp
  refine ⟨F.formula.bind s, isSyntacticallyMultilinear_bind hml.1 hs_sm hs_disj, ?_, ?_,
    Formula.leafSize_bind_le hs_leaf F.formula, Formula.depth_bind_le hs_depth F.formula⟩
  · rw [arithPoly_bind, ← evalFirstOne_eq_multilinearExtension hml.poly_mem_restrictDegree href.1
      href.2, evalFirstOne, FormulaCertificate.poly, aeval_rename]
    exact congrArg (fun g => aeval g F.formula.arithPoly) (funext fun i =>
      arithPoly_formulaFirstOneSub (k := (boolAxioms (Fin n) K).length) F.wireVar i)
  · simpa only [mul_one] using Formula.size_bind_le hs_size F.formula

private def circuitFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) : Circuit (arithSignature K) n 1 :=
  match wireVar i with
  | .inl v => Circuit.wiring (arithSignature K) fun _ => v
  | .inr j =>
      if j = 0 then Circuit.oneGate (.const 1) Fin.elim0
      else Circuit.oneGate (.const 0) Fin.elim0

private theorem polynomial_circuitFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (circuitFirstOneSub (K := K) wireVar i).polynomial 0 =
      Sum.elim (X : Fin n → MvPolynomial (Fin n) K) (Fin.cons 1 0) (wireVar i) := by
  unfold circuitFirstOneSub
  cases wireVar i with
  | inl v => rfl
  | inr j =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith]
    · simp [Fin.succ_ne_zero, Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith]

private theorem wireSupport_circuitFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (circuitFirstOneSub (K := K) wireVar i).program.wireSupport
        ((circuitFirstOneSub (K := K) wireVar i).outputs 0) =
      Sum.elim (fun v => ({v} : Finset (Fin n))) (fun _ => ∅) (wireVar i) := by
  unfold circuitFirstOneSub
  cases wireVar i with
  | inl v => rfl
  | inr j =>
    dsimp only
    by_cases hj : j = 0
    · rw [ite_eq_left hj]
      exact Program.wireSupport_gate_last_of_arity_eq_zero (σ := arithSignature K)
        Program.empty ⟨ArithOp.const (1 : K), Fin.elim0⟩ rfl
    · rw [ite_eq_right hj]
      exact Program.wireSupport_gate_last_of_arity_eq_zero (σ := arithSignature K)
        Program.empty ⟨ArithOp.const (0 : K), Fin.elim0⟩ rfl

/-- **Functional lower-bound reduction for syntactically multilinear circuit `IPS`**
[ForbesShpilkaTzameretWigderson2021], [BeheraHansenLimayeSrinivasan2026]:
any syntactically multilinear `IPS.Certificate` refutation `C` of `f :: boolAxioms (Fin n) K` over
a field `K` yields a syntactically multilinear `Circuit (arithSignature K) n 1` computing
`multilinearExtension (fun a => (eval (bitPoint a) f)⁻¹)` with gate size at most `C.size` and
depth at most `C.circuit.depth + 1`. -/
theorem exists_syntacticallyMultilinear_circuit_of_refutation {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    {C : Certificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : IsRefutation (f :: boolAxioms (Fin n) K) C)
    (hml : C.IsSyntacticallyMultilinear) :
    ∃ c : Circuit (arithSignature K) n 1,
      c.IsSyntacticallyMultilinear ∧
      c.polynomial 0 =
        multilinearExtension (fun a : Fin n → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹) ∧
      c.size ≤ C.size ∧
      c.depth ≤ C.circuit.depth + 1 := by
  let G : Fin C.inputCount → Circuit (arithSignature K) n 1 :=
    circuitFirstOneSub (k := (boolAxioms (Fin n) K).length) C.wireVar
  let c : Circuit (arithSignature K) n 1 := C.circuit.comp (Circuit.pi G)
  have hG_dec : ∀ i, (G i).program.DecomposesOver (· = .mul) fun v => {v} := fun i => by
    dsimp only [G, circuitFirstOneSub]
    cases C.wireVar i with
    | inl v => exact Program.decomposesOver_empty _ _
    | inr j =>
      dsimp only
      by_cases hj : j = 0
      · rw [ite_eq_left hj]
        exact (Circuit.decomposesOver_oneGate _ _ _ _).2 fun h => (by cases h)
      · rw [ite_eq_right hj]
        exact (Circuit.decomposesOver_oneGate _ _ _ _).2 fun h => (by cases h)
  have hG_supp : ∀ i, ((Circuit.pi G).program.wireSupport ((Circuit.pi G).outputs i)).biUnion
      (fun v => {v}) =
      Sum.elim (fun v => ({v} : Finset (Fin n))) (fun _ => ∅) (C.wireVar i) := fun i => by
    rw [← Program.trace_supportInterpretation]
    change (Circuit.pi G).eval (supportInterpretation (arithSignature K) n) (fun v => {v}) i = _
    rw [Circuit.eval_pi]
    change (G i).program.trace (supportInterpretation (arithSignature K) n) (fun v => {v})
      ((G i).outputs 0) = _
    rw [Program.trace_supportInterpretation, Finset.biUnion_singleton_eq_self]
    exact wireSupport_circuitFirstOneSub (K := K) (k := (boolAxioms (Fin n) K).length) C.wireVar i
  have hc_sm : c.IsSyntacticallyMultilinear := by
    rw [Circuit.IsSyntacticallyMultilinear, Program.isDecomposableAt_iff_decomposesOver,
      Circuit.decomposesOver_comp, Circuit.decomposesOver_pi]
    refine ⟨hG_dec, hml.1.decomposesOver fun i j hij => ?_⟩
    change Disjoint (((Circuit.pi G).program.wireSupport ((Circuit.pi G).outputs i)).biUnion
        fun v => {v})
      (((Circuit.pi G).program.wireSupport ((Circuit.pi G).outputs j)).biUnion fun v => {v})
    rw [hG_supp i, hG_supp j]
    cases hi : C.wireVar i with
    | inl vi =>
      cases hj : C.wireVar j with
      | inl vj =>
        refine Finset.disjoint_singleton.mpr fun hEq => hij (hml.2 ?_)
        rw [hi, hj, hEq]
      | inr _ => exact Finset.disjoint_empty_right _
    | inr _ => exact Finset.disjoint_empty_left _
  have hc_poly : c.polynomial 0 =
      multilinearExtension (fun a : Fin n → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹) := by
    rw [← evalFirstOne_eq_multilinearExtension hml.poly_mem_restrictDegree href.1 href.2,
      evalFirstOne, Certificate.poly, aeval_rename]
    change (C.circuit.comp (Circuit.pi G)).eval (arithInterpretationWith K MvPolynomial.C) X 0 = _
    rw [Circuit.eval_comp, Circuit.eval_pi, ← Circuit.aeval_polynomial_mvPolynomial]
    exact congrArg (fun g => aeval g (C.circuit.polynomial 0)) (funext fun i =>
      polynomial_circuitFirstOneSub (k := (boolAxioms (Fin n) K).length) C.wireVar i)
  have hG_size : ∀ i, (G i).size ≤ 1 := fun i => by
    dsimp only [G, circuitFirstOneSub]
    cases C.wireVar i with
    | inl _ => simp [Circuit.size_wiring]
    | inr j =>
      dsimp only
      split_ifs <;> simp [Circuit.size_oneGate]
  have hc_size : c.size ≤ C.size := by
    change (C.circuit.comp (Circuit.pi G)).size ≤ C.inputCount + C.circuit.size
    rw [Circuit.size_comp, Circuit.size_pi]
    have hsum : (∑ i : Fin C.inputCount, (G i).size) ≤ C.inputCount :=
      (Finset.sum_le_sum fun i _ => hG_size i).trans (by simp)
    omega
  have hG_depth : ∀ i, (G i).depth ≤ 1 := fun i => by
    dsimp only [G, circuitFirstOneSub]
    cases C.wireVar i with
    | inl _ => simp [Circuit.depth_wiring]
    | inr j =>
      dsimp only
      split_ifs <;> simp [Circuit.depth_oneGate]
  have hc_depth : c.depth ≤ C.circuit.depth + 1 := by
    change (C.circuit.comp (Circuit.pi G)).depth ≤ C.circuit.depth + 1
    circuit_bound
  exact ⟨c, hc_sm, hc_poly, hc_size, hc_depth⟩

/-- **Functional lower-bound reduction for general `IPS_LIN'`**
[ForbesShpilkaTzameretWigderson2021]: any `IPS.Certificate` refutation `C` of
`f :: boolAxioms V K` satisfying `IsLinearInFirstAxiom C.poly` yields a polynomial `g` agreeing
with `(eval (bitPoint a) f)⁻¹` on `{0, 1}^V` with `ComputedWithin g (5 * C.size)`. -/
theorem exists_computedWithin_cubeInverse_of_isLinearInFirstAxiom {V K : Type*} [Field K]
    [Fintype V] {f : MvPolynomial V K}
    {C : Certificate V K (f :: boolAxioms V K).length}
    (href : IsRefutation (f :: boolAxioms V K) C)
    (hlin : IsLinearInFirstAxiom (k := (boolAxioms V K).length) C.poly) :
    ComputedWithin (evalFirstOne (k := (boolAxioms V K).length) C.poly) (5 * C.size) ∧
      ∀ a : V → Bool,
        MvPolynomial.eval (bitPoint a) (evalFirstOne (k := (boolAxioms V K).length) C.poly) =
          (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
  refine ⟨?_, eval_evalFirstOne_bitPoint_eq_inv hlin href.2⟩
  have hcw : ComputedWithin C.poly C.size :=
    (exists_certificate_iff_computedWithin C.poly C.size).1 ⟨C, rfl, le_rfl⟩
  refine ComputedWithin.of_isAffineProjection hcw ⟨Sum.elim X (Fin.cons 1 0), ?_, rfl⟩
  intro u
  cases u with
  | inl v => exact Or.inr ⟨v, 1, 0, by simp⟩
  | inr i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl ⟨1, by simp⟩
    · exact Or.inl ⟨0, by simp⟩

private def spFirstOneSub {K : Type*} [Zero K] [One K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) : SPCircuit K n :=
  match wireVar i with
  | .inl v => SPCircuit.input v
  | .inr j => if j = 0 then SPCircuit.const 1 else SPCircuit.const 0

private theorem polynomial_spFirstOneSub {K : Type*} [CommSemiring K] {n k m : ℕ}
    (wireVar : Fin m → Fin n ⊕ Fin (k + 1)) (i : Fin m) :
    (spFirstOneSub (K := K) wireVar i).polynomial =
      Sum.elim (X : Fin n → MvPolynomial (Fin n) K) (Fin.cons 1 0) (wireVar i) := by
  unfold spFirstOneSub
  cases wireVar i with
  | inl v => simp
  | inr j =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · simp [Fin.succ_ne_zero]

/-- **Functional lower-bound reduction for constant-depth `SPCircuit`-`IPS_LIN'`**
[ForbesShpilkaTzameretWigderson2021]: any `SPCertificate` refutation `C` of
`f :: boolAxioms (Fin n) K` satisfying `IsLinearInFirstAxiom C.poly` yields an `SPCircuit K n`
computing `evalFirstOne C.poly` (which agrees with `(eval (bitPoint a) f)⁻¹` on `{0, 1}^n`) with
no increase in product-depth and wire-size at most `C.inputCount * (n + 1) + C.wireSize + n`. -/
theorem exists_spCircuit_cubeInverse_of_isLinearInFirstAxiom {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    {C : SPCertificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : C.IsRefutation (f :: boolAxioms (Fin n) K))
    (hlin : IsLinearInFirstAxiom (k := (boolAxioms (Fin n) K).length) C.poly) :
    ∃ G : SPCircuit K n,
      G.polynomial = evalFirstOne (k := (boolAxioms (Fin n) K).length) C.poly ∧
      (∀ a : Fin n → Bool,
        MvPolynomial.eval (bitPoint a) G.polynomial = (MvPolynomial.eval (bitPoint a) f)⁻¹) ∧
      G.productDepth ≤ C.productDepth ∧
      G.wireSize ≤ C.inputCount * (n + 1) + C.wireSize + n := by
  let sub : Fin C.inputCount → SPCircuit K n :=
    spFirstOneSub (k := (boolAxioms (Fin n) K).length) C.wireVar
  have hpoly : (SPCircuit.substCircuit sub C.circuit).polynomial =
      evalFirstOne (k := (boolAxioms (Fin n) K).length) C.poly := by
    rw [SPCircuit.polynomial_substCircuit, evalFirstOne, SPCertificate.poly, aeval_rename]
    exact congrArg (fun g => aeval g C.circuit.polynomial) (funext fun i =>
      polynomial_spFirstOneSub (k := (boolAxioms (Fin n) K).length) C.wireVar i)
  refine ⟨SPCircuit.substCircuit sub C.circuit, hpoly, fun a => by
      rw [hpoly]
      exact eval_evalFirstOne_bitPoint_eq_inv hlin href.2 a, ?_, ?_⟩
  · unfold SPCertificate.productDepth
    simpa only [add_zero] using SPCircuit.productDepth_substCircuit_le (B := 0) (fun i => by
      dsimp only [sub, spFirstOneSub]
      cases C.wireVar i with
      | inl _ => simp
      | inr j =>
        dsimp only
        split_ifs <;> simp) C.circuit
  · unfold SPCertificate.wireSize
    refine (SPCircuit.wireSize_substCircuit_le sub C.circuit).trans ?_
    have hsub_ws : ∀ i : Fin C.inputCount, (sub i).wireSize ≤ n + 1 := fun i => by
      dsimp only [sub, spFirstOneSub]
      cases C.wireVar i with
      | inl _ => rw [SPCircuit.wireSize_input]; omega
      | inr j =>
        dsimp only
        split_ifs <;> simp [SPCircuit.wireSize_const]
    have hsum : (∑ i : Fin C.inputCount, (sub i).wireSize) ≤ C.inputCount * (n + 1) :=
      (Finset.sum_le_sum fun i _ => hsub_ws i).trans (by simp)
    omega

end FunctionalMethodCircuits

/-! ### Section 5: Universal multiples method & constant-depth factor extraction -/

section MultiplesMethod

variable {V R : Type*}

/-- The **multiples polynomial** `1 - P(x, 0, G(x))` extracted from an arbitrary `IPS` refutation
polynomial `P` of `f :: G` [ForbesShpilkaTzameretWigderson2021]. -/
@[expose] noncomputable def multiplesPoly [CommRing R] (G : List (MvPolynomial V R))
    (P : MvPolynomial (V ⊕ Fin (G.length + 1)) R) : MvPolynomial V R :=
  1 - MvPolynomial.aeval (Sum.elim MvPolynomial.X (Fin.cons 0 G.get)) P

private theorem dvd_aeval_cons_sub_zero [CommRing R] {k : ℕ} (f : MvPolynomial V R)
    (g : Fin k → MvPolynomial V R) (P : MvPolynomial (V ⊕ Fin (k + 1)) R) :
    f ∣ MvPolynomial.aeval (Sum.elim MvPolynomial.X (Fin.cons f g)) P -
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (Fin.cons 0 g)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, sub_self, dvd_zero]
  | add p q ihp ihq =>
    have heq : aeval (Sum.elim X (Fin.cons f g)) (p + q) -
        aeval (Sum.elim X (Fin.cons 0 g)) (p + q) =
        (aeval (Sum.elim X (Fin.cons f g)) p - aeval (Sum.elim X (Fin.cons 0 g)) p) +
        (aeval (Sum.elim X (Fin.cons f g)) q - aeval (Sum.elim X (Fin.cons 0 g)) q) := by
      simp only [map_add]
      ring
    rw [heq]
    exact dvd_add ihp ihq
  | mul_X p u ih =>
    have heq : aeval (Sum.elim X (Fin.cons f g)) (p * X u) -
        aeval (Sum.elim X (Fin.cons 0 g)) (p * X u) =
        (aeval (Sum.elim X (Fin.cons f g)) p - aeval (Sum.elim X (Fin.cons 0 g)) p) *
          Sum.elim X (Fin.cons f g) u +
        aeval (Sum.elim X (Fin.cons 0 g)) p *
          (Sum.elim X (Fin.cons f g) u - Sum.elim X (Fin.cons 0 g) u) := by
      simp only [map_mul, aeval_X]
      ring
    rw [heq]
    refine dvd_add (dvd_mul_of_dvd_left ih _) ?_
    cases u with
    | inl v => simp
    | inr i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp

/-- **Universal multiples divisibility theorem** [ForbesShpilkaTzameretWigderson2021]: for **any**
polynomial `P` satisfying `substAxioms (f :: G) P = 1` (with no linearity or multilinearity
assumption), `f` formally divides `multiplesPoly G P` in `MvPolynomial V R`. -/
theorem dvd_multiplesPoly [CommRing R] {f : MvPolynomial V R} {G : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin (f :: G).length) R} (h1 : substAxioms (f :: G) P = 1) :
    f ∣ multiplesPoly G P := by
  have hcons : (f :: G).get = Fin.cons f G.get := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hdvd := dvd_aeval_cons_sub_zero f G.get P
  rw [← hcons] at hdvd
  change f ∣ substAxioms (f :: G) P - aeval (Sum.elim X (Fin.cons 0 G.get)) P at hdvd
  rwa [h1] at hdvd

/-- At every common zero `x` of `G`, if `substZero P = 0` then `multiplesPoly G P` evaluates to
`1`. -/
theorem eval_multiplesPoly_eq_one [CommRing R] {G : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin (G.length + 1)) R} (h0 : substZero P = 0) {x : V → R}
    (hx : ∀ g ∈ G, MvPolynomial.eval x g = 0) :
    MvPolynomial.eval x (multiplesPoly G P) = 1 := by
  have hev : ∀ Q : MvPolynomial (V ⊕ Fin (G.length + 1)) R,
      MvPolynomial.eval x (MvPolynomial.aeval (Sum.elim X (Fin.cons 0 G.get)) Q) =
        MvPolynomial.eval (Sum.elim x 0) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq => simp only [map_add, ihp, ihq]
    | mul_X p u ih =>
      simp only [map_mul, aeval_X, eval_X, ih]
      cases u with
      | inl v => simp
      | inr i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Sum.elim_inr, Fin.cons_succ, Pi.zero_apply]
          rw [hx _ (List.get_mem G j), mul_zero]
  rw [multiplesPoly, map_sub, map_one, hev P, ← eval_substZero, h0, map_zero, sub_zero]

/-- Over a nontrivial commutative ring, if `G` admits a common zero and `substZero P = 0`, then
`multiplesPoly G P` is nonzero. -/
theorem multiplesPoly_ne_zero [CommRing R] [Nontrivial R] {G : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin (G.length + 1)) R} (h0 : substZero P = 0)
    (hG : ∃ x : V → R, ∀ g ∈ G, MvPolynomial.eval x g = 0) :
    multiplesPoly G P ≠ 0 := by
  obtain ⟨x, hx⟩ := hG
  intro hzero
  have h1 := eval_multiplesPoly_eq_one h0 hx
  rw [hzero, map_zero] at h1
  exact zero_ne_one h1

/-- For `G = boolAxioms V R`, `multiplesPoly (boolAxioms V R) P` evaluates to `1` on the entire
Boolean cube `{0, 1}^V` and is therefore nonzero over any nontrivial commutative ring. -/
theorem multiplesPoly_boolAxioms_ne_zero [CommRing R] [Nontrivial R] [Fintype V]
    {P : MvPolynomial (V ⊕ Fin ((boolAxioms V R).length + 1)) R} (h0 : substZero P = 0) :
    multiplesPoly (boolAxioms V R) P ≠ 0 :=
  multiplesPoly_ne_zero h0 ⟨bitPoint (fun _ : V => false), fun g hg => by
    obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hg
    exact eval_boolAxiom _ i⟩

private def boolAxiomSPCircuit {K : Type*} [Ring K] {n : ℕ} (v : Fin n) : SPCircuit K n :=
  SPCircuit.add ![1, -1] ![SPCircuit.mul ![SPCircuit.input v, SPCircuit.input v], SPCircuit.input v]

private theorem polynomial_boolAxiomSPCircuit {K : Type*} [CommRing K] {n : ℕ} (v : Fin n) :
    (boolAxiomSPCircuit (K := K) v).polynomial = boolAxiom v := by
  simp only [boolAxiomSPCircuit, SPCircuit.polynomial_add, SPCircuit.polynomial_mul,
    SPCircuit.polynomial_input, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, one_mul, map_neg, neg_mul, boolAxiom, sq]
  ring

private theorem productDepth_boolAxiomSPCircuit_le {K : Type*} [Ring K] {n : ℕ} (v : Fin n) :
    (boolAxiomSPCircuit (K := K) v).productDepth ≤ 1 := by
  refine SPCircuit.productDepth_add_le _ _ fun j => ?_
  fin_cases j
  · exact SPCircuit.productDepth_mul_le (Δ := 0) _ fun a => by fin_cases a <;> simp
  · simp

private theorem wireSize_boolAxiomSPCircuit_le {K : Type*} [Ring K] {n : ℕ} (v : Fin n) :
    (boolAxiomSPCircuit (K := K) v).wireSize ≤ 5 * n + 6 := by
  refine (SPCircuit.wireSize_add_le _ _).trans ?_
  have hmul : (SPCircuit.mul ![SPCircuit.input v, SPCircuit.input v] : SPCircuit K n).wireSize ≤
      3 * n + 3 := by
    refine (SPCircuit.wireSize_mul_le _).trans ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      SPCircuit.wireSize_input]
    omega
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    SPCircuit.wireSize_input]
  omega

/-- **Constant-depth `SPCircuit` multiples extraction** [ForbesShpilkaTzameretWigderson2021]:
any (possibly nonlinear!) constant-depth `SPCertificate` refutation `C` of
`f :: boolAxioms (Fin n) K` yields an `SPCircuit K n` computing the nonzero formal multiple
`multiplesPoly (boolAxioms (Fin n) K) C.poly` of `f`, at product-depth `≤ C.productDepth + 1` and
wire-size `≤ C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4`. -/
theorem exists_spCircuit_multiple_of_spCertificate_refutation {K : Type*} [CommRing K]
    [Nontrivial K] {n : ℕ} {f : MvPolynomial (Fin n) K}
    {C : SPCertificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : C.IsRefutation (f :: boolAxioms (Fin n) K)) :
    ∃ M : SPCircuit K n,
      M.polynomial = multiplesPoly (boolAxioms (Fin n) K) C.poly ∧
      f ∣ M.polynomial ∧
      M.polynomial ≠ 0 ∧
      M.productDepth ≤ C.productDepth + 1 ∧
      M.wireSize ≤ C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4 := by
  classical
  let boolVar : Fin (boolAxioms (Fin n) K).length → Fin n := fun j =>
    (mem_boolAxioms.1 (List.get_mem (boolAxioms (Fin n) K) j)).choose
  have hboolVar (j : Fin (boolAxioms (Fin n) K).length) :
      boolAxiom (boolVar j) = (boolAxioms (Fin n) K).get j :=
    (mem_boolAxioms.1 (List.get_mem (boolAxioms (Fin n) K) j)).choose_spec
  let sub : Fin C.inputCount → SPCircuit K n := fun i =>
    match C.wireVar i with
    | .inl v => SPCircuit.input v
    | .inr j => Fin.cases (SPCircuit.const 0) (fun j' => boolAxiomSPCircuit (boolVar j')) j
  let S : SPCircuit K n := SPCircuit.substCircuit sub C.circuit
  let M : SPCircuit K n := SPCircuit.add ![1, -1] ![SPCircuit.const 1, S]
  have hsub_poly (i : Fin C.inputCount) :
      (sub i).polynomial =
        Sum.elim X (Fin.cons 0 (boolAxioms (Fin n) K).get) (C.wireVar i) := by
    dsimp only [sub]
    cases C.wireVar i with
    | inl v => simp
    | inr j =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simp only [Fin.cases_succ, Sum.elim_inr, Fin.cons_succ, polynomial_boolAxiomSPCircuit,
          hboolVar j']
  have hM_poly : M.polynomial = multiplesPoly (boolAxioms (Fin n) K) C.poly := by
    simp only [M, S, SPCircuit.polynomial_add, SPCircuit.polynomial_const,
      SPCircuit.polynomial_substCircuit, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, one_mul, map_neg, neg_mul,
      multiplesPoly, SPCertificate.poly, aeval_rename]
    have hfun : (fun i => (sub i).polynomial) =
        Sum.elim X (Fin.cons 0 (boolAxioms (Fin n) K).get) ∘ C.wireVar := funext hsub_poly
    rw [hfun]
    ring
  have hsub_pd (i : Fin C.inputCount) : (sub i).productDepth ≤ 1 := by
    dsimp only [sub]
    cases C.wireVar i with
    | inl _ => simp
    | inr j =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · exact productDepth_boolAxiomSPCircuit_le _
  have hM_pd : M.productDepth ≤ C.productDepth + 1 := by
    refine SPCircuit.productDepth_add_le _ _ fun a => ?_
    fin_cases a
    · simp
    · exact SPCircuit.productDepth_substCircuit_le hsub_pd C.circuit
  have hsub_ws (i : Fin C.inputCount) : (sub i).wireSize ≤ 5 * n + 6 := by
    dsimp only [sub]
    cases C.wireVar i with
    | inl _ =>
      dsimp only
      rw [SPCircuit.wireSize_input]
      omega
    | inr j =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.cases_zero, SPCircuit.wireSize_const]
        omega
      · exact wireSize_boolAxiomSPCircuit_le _
  have hS_ws : S.wireSize ≤ C.inputCount * (5 * n + 6) + C.wireSize + n := by
    unfold SPCertificate.wireSize
    refine (SPCircuit.wireSize_substCircuit_le sub C.circuit).trans ?_
    have hsum : (∑ i : Fin C.inputCount, (sub i).wireSize) ≤ C.inputCount * (5 * n + 6) :=
      (Finset.sum_le_sum fun i _ => hsub_ws i).trans (by simp)
    omega
  have hM_ws : M.wireSize ≤ C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4 := by
    refine (SPCircuit.wireSize_add_le _ _).trans ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      SPCircuit.wireSize_const]
    omega
  exact ⟨M, hM_poly, hM_poly ▸ dvd_multiplesPoly href.2,
    hM_poly ▸ multiplesPoly_boolAxioms_ne_zero href.1, hM_pd, hM_ws⟩

/-- **Constant-depth `SPCircuit`-`IPS` factor extraction** [ForbesShpilkaTzameretWigderson2021],
[BeheraHansenLimayeSrinivasan2026]: over any field `K` of zero or large characteristic
(`CharZeroOrGt K ((D + 2) ^ 5)`, where `D = W ^ (C.productDepth + 1)` bounds the formal degree of
the extracted multiple and `W = C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4`), **any**
(possibly nonlinear) `SPCertificate` refutation `C` of `f :: boolAxioms (Fin n) K` yields an
`SPCircuit K n` computing `f` itself with product-depth at most `C.productDepth + 9` and
wire-size at most `factorClosureCircuitCost D n * W`. -/
theorem exists_spCircuit_of_spCertificate_refutation {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    {C : SPCertificate (Fin n) K (f :: boolAxioms (Fin n) K).length}
    (href : C.IsRefutation (f :: boolAxioms (Fin n) K))
    (hchar : CharZeroOrGt K
      (((C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4) ^ (C.productDepth + 1) + 2) ^ 5)) :
    let W := C.inputCount * (5 * n + 6) + C.wireSize + 3 * n + 4
    let D := W ^ (C.productDepth + 1)
    ∃ G : SPCircuit K n,
      G.polynomial = f ∧
      G.productDepth ≤ C.productDepth + 9 ∧
      G.wireSize ≤ factorClosureCircuitCost D n * W := by
  intro W D
  obtain ⟨M, -, hdvd, hne, hpd, hws⟩ := exists_spCircuit_multiple_of_spCertificate_refutation href
  have hdeg : M.polynomial.totalDegree ≤ D := by
    refine (SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth M).trans ?_
    exact (Nat.pow_le_pow_left hws _).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ W) hpd)
  obtain ⟨G, hGpoly, hGpd, -, hGws⟩ := exists_spCircuit_of_dvd hchar M hne hdeg hdvd
  exact ⟨G, hGpoly, by omega, hGws.trans (Nat.mul_le_mul_left _ hws)⟩

end MultiplesMethod

/-! ### Section 6: Small-image refutations & addressing-gadget Boolean-value algebra -/

section SmallImageAndAddressing

variable {V K R : Type*}

/-- **Small-image univariate cube inverse** [BeheraHansenLimayeSrinivasan2026]: over a field `K`,
if the Boolean-cube image of `f : MvPolynomial V K` lies in a finite set `S : Finset K` with
`0 ∉ S`, then Lagrange interpolation on `S` produces a univariate polynomial `L : Polynomial K`
of degree `< #S` such that `Polynomial.aeval f L` is a multiplicative inverse of `f` on the
entire Boolean cube `{0, 1}^V`. -/
theorem exists_univariate_cubeInverse_of_image_subset [Field K]
    {S : Finset K} (h0 : (0 : K) ∉ S) (hS : S.Nonempty) {f : MvPolynomial V K}
    (him : ∀ a : V → Bool, MvPolynomial.eval (bitPoint a) f ∈ S) :
    ∃ L : Polynomial K,
      L.natDegree < S.card ∧
      (∀ a : V → Bool,
        MvPolynomial.eval (bitPoint a) f * MvPolynomial.eval (bitPoint a) (Polynomial.aeval f L) =
          1) ∧
      ∀ a : V → Bool,
        MvPolynomial.eval (bitPoint a) (Polynomial.aeval f L) =
          (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
  classical
  let L : Polynomial K := Lagrange.interpolate S id (fun α : K => α⁻¹)
  have hev_L (a : V → Bool) :
      MvPolynomial.eval (bitPoint a) (Polynomial.aeval f L) =
        (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
    have hcomp : MvPolynomial.eval (bitPoint a) (Polynomial.aeval f L) =
        L.eval (MvPolynomial.eval (bitPoint a) f) := by
      have hring : (MvPolynomial.eval (bitPoint a)).comp
          (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial V K)) f) =
          Polynomial.evalRingHom (MvPolynomial.eval (bitPoint a) f) := by
        ext
        · simp
        · simp
      exact congrArg (fun h => h L) hring
    rw [hcomp]
    exact Lagrange.eval_interpolate_at_node (fun α : K => α⁻¹) (Set.injOn_id _) (him a)
  refine ⟨L, ?_, fun a => ?_, hev_L⟩
  · have hdeg := Lagrange.degree_interpolate_lt (s := S) (fun α : K => α⁻¹) (Set.injOn_id _)
    by_cases hL : L = 0
    · rw [hL, Polynomial.natDegree_zero]
      exact hS.card_pos
    · rw [Polynomial.degree_eq_natDegree hL] at hdeg
      exact WithBot.coe_lt_coe.1 hdeg
  · rw [hev_L a]
    exact mul_inv_cancel₀ fun hz => h0 (hz ▸ him a)

/-- **Self-inverse `{0, 1}`-to-`{-1, 1}` transform** [BeheraHansenLimayeSrinivasan2026]: over any
field `K`, if `g` takes only values `0` and `1` on `{0, 1}^V`, then `2 * g - 1` never vanishes on
`{0, 1}^V` and is its own inverse on `{0, 1}^V`; when `g` is multilinear, the unique multilinear
cube inverse of `2 * g - 1` is `2 * g - 1` itself. -/
theorem two_mul_sub_one_cubeInverse [Field K] [Fintype V] [DecidableEq V]
    {g : MvPolynomial V K}
    (hg : ∀ a : V → Bool,
      MvPolynomial.eval (bitPoint a) g = 0 ∨ MvPolynomial.eval (bitPoint a) g = 1) :
    (∀ a : V → Bool, MvPolynomial.eval (bitPoint a) (2 * g - 1) ≠ 0) ∧
    (∀ a : V → Bool,
      (MvPolynomial.eval (bitPoint a) (2 * g - 1))⁻¹ =
        MvPolynomial.eval (bitPoint a) (2 * g - 1)) ∧
    (g ∈ MvPolynomial.restrictDegree V K 1 →
      multilinearExtension
        (fun a : V → Bool => (MvPolynomial.eval (bitPoint a) (2 * g - 1))⁻¹) = 2 * g - 1) := by
  have hsq (a : V → Bool) :
      MvPolynomial.eval (bitPoint a) (2 * g - 1) * MvPolynomial.eval (bitPoint a) (2 * g - 1) =
        1 := by
    simp only [map_sub, map_mul, map_ofNat, map_one]
    rcases hg a with ha | ha <;> rw [ha] <;> ring
  have hne (a : V → Bool) : MvPolynomial.eval (bitPoint a) (2 * g - 1) ≠ 0 := fun hz => by
    have h := hsq a
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hinv (a : V → Bool) :
      (MvPolynomial.eval (bitPoint a) (2 * g - 1))⁻¹ =
        MvPolynomial.eval (bitPoint a) (2 * g - 1) :=
    (eq_inv_of_mul_eq_one_right (hsq a)).symm
  refine ⟨hne, hinv, fun hml => ?_⟩
  have h2g : (2 * g : MvPolynomial V K) ∈ MvPolynomial.restrictDegree V K 1 := by
    rw [two_mul]
    exact add_mem hml hml
  have h1 : (1 : MvPolynomial V K) ∈ MvPolynomial.restrictDegree V K 1 := by
    rw [mem_restrictDegree]
    intro d hd v
    have hd0 : d = 0 := Finset.mem_singleton.1 (support_monomial_subset hd)
    subst hd0
    simp
  have hml' : (2 * g - 1 : MvPolynomial V K) ∈ MvPolynomial.restrictDegree V K 1 :=
    sub_mem h2g h1
  have hext := eq_multilinearExtension_of_mem_restrictDegree hml'
  conv_rhs => rw [hext]
  exact congrArg multilinearExtension (funext hinv)

/-- **Lifting a Boolean-value proof `B` of `g ^ 2 - g` to a linear-in-axioms `IPS` refutation**
[BeheraHansenLimayeSrinivasan2026]: over any commutative ring `R`, if `B` proves `g ^ 2 - g` from
`G` (with `substZero B = 0` and `substAxioms G B = g ^ 2 - g`), then
`P := X (Sum.inr 0) * rename Sum.inl (2 * g - 1) - C 4 * rename (Sum.map id Fin.succ) B` satisfies
`substZero P = 0` and `substAxioms ((2 * g - 1) :: G) P = 1`, and is linear in all axiom
placeholders whenever `B` is. -/
theorem isRefutation_two_mul_sub_one_of_boolProof [CommRing R] {g : MvPolynomial V R}
    {G : List (MvPolynomial V R)} {B : MvPolynomial (V ⊕ Fin G.length) R}
    (hB0 : substZero B = 0) (hB1 : substAxioms G B = g ^ 2 - g) :
    let P : MvPolynomial (V ⊕ Fin ((2 * g - 1) :: G).length) R :=
      X (Sum.inr 0) * rename Sum.inl (2 * g - 1) - C 4 * rename (Sum.map id Fin.succ) B
    substZero P = 0 ∧
      substAxioms ((2 * g - 1) :: G) P = 1 ∧
      (IsLinearInAxioms B → IsLinearInAxioms P) := by
  intro P
  have hsub0 : substZero (rename (Sum.map id Fin.succ) B) = substZero B := by
    rw [substZero, substZero, aeval_rename]
    exact congrArg (fun h => aeval h B) (funext fun u => by cases u <;> rfl)
  have hsub1 : substAxioms ((2 * g - 1) :: G) (rename (Sum.map id Fin.succ) B) =
      substAxioms G B := by
    rw [substAxioms, substAxioms, aeval_rename]
    exact congrArg (fun h => aeval h B) (funext fun u => by cases u <;> rfl)
  refine ⟨?_, ?_, fun hlin => ?_⟩
  · have hmul0 : substZero (X (Sum.inr 0) * rename Sum.inl (2 * g - 1) :
        MvPolynomial (V ⊕ Fin ((2 * g - 1) :: G).length) R) = 0 := by
      simp [substZero]
    have h4 : substZero (C 4 * rename (Sum.map id Fin.succ) B :
        MvPolynomial (V ⊕ Fin ((2 * g - 1) :: G).length) R) =
        C 4 * substZero (rename (Sum.map id Fin.succ) B) := by
      simp [substZero]
    change substZero (X (Sum.inr 0) * rename Sum.inl (2 * g - 1) -
        C 4 * rename (Sum.map id Fin.succ) B) = 0
    rw [substZero, map_sub]
    change substZero (X (Sum.inr 0) * rename Sum.inl (2 * g - 1)) -
      substZero (C 4 * rename (Sum.map id Fin.succ) B) = 0
    rw [hmul0, h4, hsub0, hB0, mul_zero, sub_zero]
  · have hmul1 : substAxioms ((2 * g - 1) :: G)
        (X (Sum.inr 0) * rename Sum.inl (2 * g - 1)) = (2 * g - 1) * (2 * g - 1) := by
      simp [substAxioms, aeval_rename, aeval_X_left_apply]
    have h4 : substAxioms ((2 * g - 1) :: G) (C 4 * rename (Sum.map id Fin.succ) B) =
        C 4 * substAxioms ((2 * g - 1) :: G) (rename (Sum.map id Fin.succ) B) := by
      simp [substAxioms]
    change substAxioms ((2 * g - 1) :: G) (X (Sum.inr 0) * rename Sum.inl (2 * g - 1) -
        C 4 * rename (Sum.map id Fin.succ) B) = 1
    rw [substAxioms, map_sub]
    change substAxioms ((2 * g - 1) :: G) (X (Sum.inr 0) * rename Sum.inl (2 * g - 1)) -
      substAxioms ((2 * g - 1) :: G) (C 4 * rename (Sum.map id Fin.succ) B) = 1
    rw [hmul1, h4, hsub1, hB1]
    simp only [map_ofNat]
    ring
  · rw [show P = rename Sum.inl (2 * g - 1) * X (Sum.inr 0) +
        C (-4 : R) * rename (Sum.map id Fin.succ) B by
      simp only [P, map_neg, map_ofNat]
      ring]
    refine ((isLinearInAxioms_X_inr 0).rename_inl_mul (2 * g - 1)).add
      (IsLinearInAxioms.C_mul (-4 : R) ?_)
    classical
    intro d hd
    have hinj : Function.Injective (Sum.map (id : V → V) (Fin.succ : Fin G.length → Fin _)) :=
      Function.Injective.sumMap Function.injective_id (Fin.succ_injective _)
    rw [support_rename_of_injective hinj, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have hsum : (∑ i : Fin (G.length + 1),
        (Finsupp.mapDomain (Sum.map id Fin.succ) e) (Sum.inr i)) = 1 := by
      rw [Fin.sum_univ_succ]
      have h0 : Finsupp.mapDomain (Sum.map id Fin.succ) e (Sum.inr 0) = 0 :=
        Finsupp.mapDomain_of_notMem_range e (Sum.inr 0) fun ⟨u, hu⟩ => by
          cases u with
          | inl _ => cases hu
          | inr j => exact Fin.succ_ne_zero j (Sum.inr.inj hu)
      have hsucc (j : Fin G.length) :
          Finsupp.mapDomain (Sum.map id Fin.succ) e (Sum.inr j.succ) = e (Sum.inr j) :=
        Finsupp.mapDomain_apply_of_injective hinj e (Sum.inr j)
      simpa only [h0, zero_add, hsucc] using hlin e he
    exact hsum

/-- **Telescoping product Boolean-value identity**: in any commutative ring `A`,
`(∏ j, h j)^2 - ∏ j, h j` expands as a sum of `m` terms, each linear in a single `h j ^ 2 - h j`. -/
theorem prod_sq_sub_prod {A : Type*} [CommRing A] :
    ∀ {m : ℕ} (h : Fin m → A),
      (∏ j : Fin m, h j) ^ 2 - ∏ j : Fin m, h j =
        ∑ j : Fin m,
          (∏ i ∈ Finset.univ.filter (· < j), h i ^ 2) *
            (h j ^ 2 - h j) *
            (∏ i ∈ Finset.univ.filter (j < ·), h i)
  | 0, _ => by simp
  | m + 1, h => by
    rw [Fin.prod_univ_castSucc, mul_pow, Fin.sum_univ_castSucc]
    have ih := prod_sq_sub_prod (fun i : Fin m => h i.castSucc)
    have hlt_last : (Finset.univ.filter (· < Fin.last m) : Finset (Fin (m + 1))) =
        Finset.univ.image Fin.castSucc := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, ?_⟩
      rintro ⟨j, rfl⟩
      exact j.isLt
    have hgt_last : (Finset.univ.filter (Fin.last m < ·) : Finset (Fin (m + 1))) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact Fin.le_last i
    have hlast_term : (∏ i ∈ Finset.univ.filter (· < Fin.last m), h i ^ 2) *
        (h (Fin.last m) ^ 2 - h (Fin.last m)) *
        (∏ i ∈ Finset.univ.filter (Fin.last m < ·), h i) =
        (∏ i : Fin m, h i.castSucc) ^ 2 * (h (Fin.last m) ^ 2 - h (Fin.last m)) := by
      rw [hlt_last, hgt_last, Finset.prod_empty, mul_one,
        Finset.prod_image (fun _ _ _ _ heq => Fin.castSucc_injective m heq), Finset.prod_pow]
    have hcast_term (j : Fin m) :
        (∏ i ∈ Finset.univ.filter (· < j.castSucc), h i ^ 2) *
          (h j.castSucc ^ 2 - h j.castSucc) *
          (∏ i ∈ Finset.univ.filter (j.castSucc < ·), h i) =
        ((∏ i ∈ Finset.univ.filter (· < j), h i.castSucc ^ 2) *
          (h j.castSucc ^ 2 - h j.castSucc) *
          (∏ i ∈ Finset.univ.filter (j < ·), h i.castSucc)) * h (Fin.last m) := by
      have hlt : (Finset.univ.filter (· < j.castSucc) : Finset (Fin (m + 1))) =
          (Finset.univ.filter (· < j)).image Fin.castSucc := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hi => ⟨⟨i.val, lt_trans hi j.isLt⟩, hi, Fin.ext rfl⟩, ?_⟩
        rintro ⟨a, ha, rfl⟩
        exact ha
      have hgt : (Finset.univ.filter (j.castSucc < ·) : Finset (Fin (m + 1))) =
          insert (Fin.last m) ((Finset.univ.filter (j < ·)).image Fin.castSucc) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        refine Fin.lastCases ?_ (fun a => ?_) i
        · simp [Fin.castSucc_lt_last]
        · simp [Fin.castSucc_ne_last, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
      have hnotmem : Fin.last m ∉ (Finset.univ.filter (j < ·)).image Fin.castSucc := by
        simp [Fin.castSucc_ne_last]
      rw [hlt, hgt, Finset.prod_insert hnotmem,
        Finset.prod_image (fun _ _ _ _ heq => Fin.castSucc_injective m heq),
        Finset.prod_image (fun _ _ _ _ heq => Fin.castSucc_injective m heq)]
      ring
    rw [hlast_term, Finset.sum_congr rfl fun j _ => hcast_term j, ← Finset.sum_mul, ← ih]
    ring

/-- **Addressing / multiplexer Boolean-value identity** [BeheraHansenLimayeSrinivasan2026]: in any
commutative ring `A`, `(∑ k, ind k * h k)^2 - ∑ k, ind k * h k` decomposes into the sum of
`ind k * (h k ^ 2 - h k)`, `(ind k ^ 2 - ind k) * h k ^ 2`, and the off-diagonal cross terms
`(ind k * ind k') * h k * h k'`. -/
theorem mux_sq_sub_mux {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    (ind h : ι → A) :
    (∑ k, ind k * h k) ^ 2 - ∑ k, ind k * h k =
      (∑ k, ind k * (h k ^ 2 - h k)) +
        (∑ k, (ind k ^ 2 - ind k) * h k ^ 2) +
        (∑ k, ∑ k' ∈ Finset.univ.erase k, (ind k * ind k') * h k * h k') := by
  have hsq : (∑ k, ind k * h k) ^ 2 =
      (∑ k, ind k ^ 2 * h k ^ 2) +
        ∑ k, ∑ k' ∈ Finset.univ.erase k, (ind k * ind k') * h k * h k' := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k' _ => by ring
  rw [hsq]
  have hcomb : (∑ k, ind k * (h k ^ 2 - h k)) + (∑ k, (ind k ^ 2 - ind k) * h k ^ 2) =
      (∑ k, ind k ^ 2 * h k ^ 2) - ∑ k, ind k * h k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hcomb]
  ring

/-- **Indicator-orthogonality Boolean-axiom factorization** [BeheraHansenLimayeSrinivasan2026]:
for distinct cube points `a ≠ b : ι → Bool` differing at coordinate `j`, the product
`indicatorPoly a * indicatorPoly b` factors explicitly as `-(boolAxiom j)` times the product of
the remaining linear factors. -/
theorem indicatorPoly_mul_of_ne [CommRing R] [Fintype V] [DecidableEq V] {a b : V → Bool}
    {j : V} (hj : a j ≠ b j) :
    (indicatorPoly a : MvPolynomial V R) * indicatorPoly b =
      -(boolAxiom j) *
        ∏ i ∈ Finset.univ.erase j,
          (if a i then X i else 1 - X i) * (if b i then X i else 1 - X i) := by
  unfold indicatorPoly
  rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  cases ha : a j <;> cases hb : b j <;> simp_all [boolAxiom, sq] <;> ring

/-- **Half-specialization of indicator polynomials** [BeheraHansenLimayeSrinivasan2026]: over a
field `K` with `2 ≠ 0`, setting every variable to `2⁻¹` evaluates every indicator polynomial
`indicatorPoly a` to `(2⁻¹) ^ Fintype.card V`. -/
theorem eval_indicatorPoly_half [Field K] [Fintype V] (h2 : (2 : K) ≠ 0) (a : V → Bool) :
    MvPolynomial.eval (fun _ : V => (2 : K)⁻¹) (indicatorPoly a : MvPolynomial V K) =
      (2 : K)⁻¹ ^ Fintype.card V := by
  have h1sub : (1 : K) - (2 : K)⁻¹ = (2 : K)⁻¹ := by
    field_simp [h2]
    ring
  rw [eval_indicatorPoly_apply]
  have hterm (i : V) : (if a i then (2 : K)⁻¹ else 1 - (2 : K)⁻¹) = (2 : K)⁻¹ := by
    cases a i
    · exact h1sub
    · rfl
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ]

end SmallImageAndAddressing

end Cslib.Logic.PL.IPS
