/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import Mathlib.Algebra.Polynomial.HasseDeriv
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
import CslibFrontier.Tactic.TotalDegree

/-!
# Unbounded-Fan-In Circuit Combinators, Interpolation, and Formula Translations

This module provides DAG composition combinators, an unconditional wire-size degree bound,
arbitrary-node Lagrange interpolation operators for unbounded-fan-in arithmetic circuits
(`SPCircuit`), and linear-size translations between binary arithmetic formulas
(`Formula (arithSignature K)`) and unbounded-fan-in formulas (`SPFormula K`):

1. **Unconditional wire-size degree bound
   (`SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth`)**: without requiring
   `SPCircuit.IsSimple`, every `SPCircuit` computes a polynomial of total degree at most
   `C.wireSize ^ C.productDepth`.
2. **DAG combinators (`namespace Cslib.Circuits.Arithmetic.SPCircuit`)**: direct `SPCircuit`
   constructors (`const`, `input`, `add`, `mul`, `sumOn`, `prodOn`, `substCircuit`, `affineInput`)
   preserving DAG sharing, together with exact polynomial, product-depth, circuit-depth, and
   `wireSize` bounds.
3. **General-node `SPCircuit` interpolation (`SPCircuit.interpScalar`, `SPCircuit.coeffLastNodes`,
   `SPCircuit.hasseDerivLastNodes`, `SPCircuit.subsetLowPartNodes`)**: parallel to
   `CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation` for `SPFormula`, preserving
   DAG structure without tree unfolding [ChouKumarSolomon2019].
4. **Linear-size formula translations (`arithFormulaToSPFormula`, `spFormulaToArithFormula`)**:
   compiling any `SPFormula` to a binary `Formula (arithSignature K)` in at most `5 * F.nodeCount`
   nodes independent of depth.

## Main definitions

* `Cslib.Circuits.Arithmetic.SPCircuit.const`, `Cslib.Circuits.Arithmetic.SPCircuit.input`,
  `Cslib.Circuits.Arithmetic.SPCircuit.add`, `Cslib.Circuits.Arithmetic.SPCircuit.mul`,
  `Cslib.Circuits.Arithmetic.SPCircuit.sumOn`, `Cslib.Circuits.Arithmetic.SPCircuit.prodOn`,
  `Cslib.Circuits.Arithmetic.SPCircuit.substCircuit`,
  `Cslib.Circuits.Arithmetic.SPCircuit.affineInput`: DAG combinators on `SPCircuit`.
* `Cslib.Circuits.Arithmetic.SPCircuit.interpScalar`,
  `Cslib.Circuits.Arithmetic.SPCircuit.coeffLastNodes`,
  `Cslib.Circuits.Arithmetic.SPCircuit.hasseDerivLastNodes`,
  `Cslib.Circuits.Arithmetic.SPCircuit.subsetLowPartNodes`: general-node `SPCircuit` interpolation,
  Hasse differentiation, and variable-subset low-degree truncation.
* `Cslib.Circuits.Arithmetic.arithFormulaPoly`,
  `Cslib.Circuits.Arithmetic.arithFormulaToSPFormula`,
  `Cslib.Circuits.Arithmetic.spFormulaToArithFormula`: binary-vs-unbounded formula semantics and
  translations.

## Main results

* `Cslib.Circuits.Arithmetic.SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth`: total
  degree of `C.polynomial` is at most `C.wireSize ^ C.productDepth`.
* `Cslib.Circuits.Arithmetic.SPCircuit.lastVariableEquiv_hasseDerivLastNodes`: Hasse derivative in
  the last variable under the sharp bound `C.polynomial.degreeOf (Fin.last n) ≤ r`.
* `Cslib.Circuits.Arithmetic.SPCircuit.polynomial_subsetLowPartNodes`: variable-subset low-degree
  truncation on `SPCircuit`s.
* `Cslib.Circuits.Arithmetic.nodeCount_spFormulaToArithFormula_le`: translating an `SPFormula`
  to a binary `Formula (arithSignature K)` uses at most `5 * F.nodeCount` nodes.

## References

* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
* [N. Limaye, S. Srinivasan, and S. Tavenas, *Superpolynomial lower bounds against low-depth
  algebraic circuits*][LimayeSrinivasanTavenas2021].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Circuits

/-! ### Unbounded-fan-in `SPCircuit` combinators and wire-size degree bounds -/

namespace SPCircuit

section Combinators

variable {K : Type*} {n m : ℕ}

/-- `wireCount` equals the program cost weighted by gate arity. -/
theorem wireCount_eq_cost_arity (C : SPCircuit K n) :
    C.wireCount = C.program.cost SigmaPiOp.arity :=
  (C.program.cost_eq_sum SigmaPiOp.arity).symm

private theorem arity_line_le_wireCount (C : SPCircuit K n) (k : Fin C.size) :
    SigmaPiOp.arity (C.program.lines k).op ≤ C.wireCount :=
  single_le_sum (f := fun j : Fin C.size => (C.program.lines j).op.arity)
    (fun _ _ => Nat.zero_le _) (mem_univ k)

/-- **Total-degree bound for `SPCircuit`s.** Every wire of `C` computes a polynomial of total
degree at most `C.wireSize ^ C.productDepth`, without requiring `SPCircuit.IsSimple`. -/
theorem totalDegree_polynomial_le_wireSize_pow_productDepth [CommSemiring K]
    (C : SPCircuit K n) :
    C.polynomial.totalDegree ≤ C.wireSize ^ C.productDepth := by
  set p := C.program
  set I := sigmaPiInterpretationWith K (MvPolynomial.C : K → MvPolynomial (Fin n) K)
  set d := p.wireDepthsWith SigmaPiOp.mulCost
  have hwpos : 1 ≤ C.wireSize := C.wireSize_pos
  have hwire : ∀ w : Wire n C.size,
      (p.trace I X w).totalDegree ≤ C.wireSize ^ d w := by
    refine p.wire_induction (fun i => ?_) (fun k ih => ?_)
    · simpa [d] using totalDegree_X_le i
    · rw [p.trace_gate]
      have hdk : ∀ a, d ((p.lines k).wires a) + SigmaPiOp.mulCost (p.lines k).op ≤ d (.gate k) :=
        fun a => p.wireDepthsWith_lines_add_le SigmaPiOp.mulCost k a
      have harity : SigmaPiOp.arity (p.lines k).op ≤ C.wireSize :=
        (arity_line_le_wireCount C k).trans (by unfold wireSize; omega)
      generalize hL : p.lines k = line at ih hdk harity
      obtain ⟨op, wires⟩ := line
      dsimp only at ih hdk harity ⊢
      cases op with
      | const a =>
        exact (totalDegree_C a).le.trans (Nat.zero_le _)
      | add r c =>
        refine totalDegree_finsetSum_le fun j _ => ?_
        have hj : (p.trace I X (wires j)).totalDegree ≤ C.wireSize ^ d (.gate k) :=
          (ih j).trans (Nat.pow_le_pow_right hwpos (by simpa using hdk j))
        total_degree
      | mul r =>
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp [I]
        · have hd1 : 1 ≤ d (.gate k) := by
            have := hdk ⟨0, hrpos⟩
            simp only [SigmaPiOp.mulCost_mul] at this
            omega
          refine (totalDegree_finsetProd _ _).trans ?_
          calc ∑ j : Fin r, (p.trace I X (wires j)).totalDegree
              ≤ ∑ j : Fin r, C.wireSize ^ (d (.gate k) - 1) := by
                refine sum_le_sum fun j _ => (ih j).trans (Nat.pow_le_pow_right hwpos ?_)
                have := hdk j
                simp only [SigmaPiOp.mulCost_mul] at this
                omega
            _ = r * C.wireSize ^ (d (.gate k) - 1) := by
                rw [sum_const, card_fin, smul_eq_mul]
            _ ≤ C.wireSize * C.wireSize ^ (d (.gate k) - 1) :=
                Nat.mul_le_mul_right _ harity
            _ = C.wireSize ^ d (.gate k) := by
                conv_rhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
  exact (hwire (C.outputs 0)).trans
    (Nat.pow_le_pow_right hwpos (C.wireDepthsWith_outputs_le_depthWith SigmaPiOp.mulCost 0))

/-- Single-gate constant `SPCircuit`. -/
def const (a : K) : SPCircuit K n :=
  Circuit.oneGate (σ := sigmaPiSignature K) (.const a) Fin.elim0

/-- Zero-gate input projection `SPCircuit`. -/
def input (i : Fin n) : SPCircuit K n :=
  Circuit.wiring (sigmaPiSignature K) fun _ => i

/-- Linear-combination gate `∑ j, c j * G j` on `SPCircuit`s sharing `n` inputs. -/
def add {r : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n) : SPCircuit K n :=
  (Circuit.oneGate (σ := sigmaPiSignature K) (.add r c) id).comp (Circuit.pi G)

/-- Product gate `∏ j, G j` on `SPCircuit`s sharing `n` inputs. -/
def mul {r : ℕ} (G : Fin r → SPCircuit K n) : SPCircuit K n :=
  (Circuit.oneGate (σ := sigmaPiSignature K) (.mul r) id).comp (Circuit.pi G)

/-- Finite-set linear combination `∑ i ∈ s, c i * G i` of `SPCircuit`s. -/
noncomputable def sumOn {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) : SPCircuit K n :=
  add (fun j => c (s.equivFin.symm j)) fun j => G (s.equivFin.symm j)

/-- Finite-set product `∏ i ∈ s, G i` of `SPCircuit`s. -/
noncomputable def prodOn {ι : Type*} (s : Finset ι)
    (G : ι → SPCircuit K n) : SPCircuit K n :=
  mul fun j => G (s.equivFin.symm j)

/-- DAG composition substituting `G i` for input `i` of `C` without unfolding `C`. -/
def substCircuit (G : Fin n → SPCircuit K m) (C : SPCircuit K n) : SPCircuit K m :=
  C.comp (Circuit.pi G)

/-- Input-or-constant substitution family for `SPCircuit`. -/
private def constInput (ρ : Fin n → Fin m ⊕ K) (i : Fin n) : SPCircuit K m :=
  (ρ i).elim input const

/-- Affine substitution family `a i * x_{ρ i} + b i` for `SPCircuit`. -/
def affineInput [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) :
    SPCircuit K m :=
  add ![a i, b i] ![input (ρ i), const 1]

@[simp] theorem polynomial_const [CommSemiring K] (a : K) :
    (const a : SPCircuit K n).polynomial = C a := by
  rfl

@[simp] theorem polynomial_input [CommSemiring K] (i : Fin n) :
    (input i : SPCircuit K n).polynomial = X i := by
  rfl

@[simp] theorem polynomial_add [CommSemiring K] {r : ℕ} (c : Fin r → K)
    (G : Fin r → SPCircuit K n) :
    (add c G).polynomial = ∑ j, C (c j) * (G j).polynomial := by
  simp [add, SPCircuit.polynomial]

@[simp] theorem polynomial_mul [CommSemiring K] {r : ℕ} (G : Fin r → SPCircuit K n) :
    (mul G).polynomial = ∏ j, (G j).polynomial := by
  simp [mul, SPCircuit.polynomial]

theorem polynomial_sumOn [CommSemiring K] {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) :
    (sumOn s c G).polynomial = ∑ i ∈ s, C (c i) * (G i).polynomial := by
  rw [sumOn, polynomial_add, ← sum_coe_sort s]
  exact s.equivFin.symm.sum_comp fun i : s => C (c i) * (G i).polynomial

theorem polynomial_prodOn [CommSemiring K] {ι : Type*} (s : Finset ι)
    (G : ι → SPCircuit K n) :
    (prodOn s G).polynomial = ∏ i ∈ s, (G i).polynomial := by
  rw [prodOn, polynomial_mul, ← prod_coe_sort s]
  exact s.equivFin.symm.prod_comp fun i : s => (G i).polynomial

private theorem aeval_polynomial [CommSemiring K] {R : Type*} [CommSemiring R]
    [Algebra K R] (C : SPCircuit K n) (x : Fin n → R) :
    aeval x C.polynomial = C.eval (sigmaPiInterpretationWith K (algebraMap K R)) x 0 := by
  let h : Homomorphism (sigmaPiInterpretationWith K (MvPolynomial.C : K → MvPolynomial (Fin n) K))
      (sigmaPiInterpretationWith K (algebraMap K R)) :=
    ⟨aeval x, fun op args => by cases op <;> simp [sigmaPiInterpretationWith]⟩
  exact (congrFun (C.map_eval h X) 0).trans (congrArg (fun y => C.eval _ y 0) (funext (aeval_X x)))

theorem polynomial_substCircuit [CommSemiring K] (G : Fin n → SPCircuit K m)
    (C : SPCircuit K n) :
    (substCircuit G C).polynomial = aeval (fun i => (G i).polynomial) C.polynomial := by
  rw [aeval_polynomial, algebraMap_eq, substCircuit, SPCircuit.polynomial,
    Circuit.eval_comp, Circuit.eval_pi]
  rfl

@[simp] private theorem polynomial_constInput [CommSemiring K] (ρ : Fin n → Fin m ⊕ K)
    (i : Fin n) :
    (constInput ρ i).polynomial = (ρ i).elim X C := by
  rw [constInput]
  cases ρ i <;> rfl

@[simp] theorem polynomial_affineInput [CommSemiring K] (ρ : Fin n → Fin m)
    (a b : Fin n → K) (i : Fin n) :
    (affineInput ρ a b i).polynomial = C (a i) * X (ρ i) + C (b i) := by
  simp [affineInput, Fin.sum_univ_two]

@[simp] theorem productDepth_const (a : K) :
    (const a : SPCircuit K n).productDepth = 0 := by
  simp [const, SPCircuit.productDepth]

@[simp] theorem productDepth_input (i : Fin n) :
    (input i : SPCircuit K n).productDepth = 0 := by
  simp [input, SPCircuit.productDepth]

theorem productDepth_add_le {r Δ : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).productDepth ≤ Δ) :
    (add c G).productDepth ≤ Δ := by
  simp only [SPCircuit.productDepth] at hG
  circuit_bound [add, SPCircuit.productDepth, SigmaPiOp.mulCost_add]

theorem productDepth_mul_le {r Δ : ℕ} (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).productDepth ≤ Δ) :
    (mul G).productDepth ≤ Δ + 1 := by
  simp only [SPCircuit.productDepth] at hG
  circuit_bound [mul, SPCircuit.productDepth, SigmaPiOp.mulCost_mul]

theorem productDepth_sumOn_le {ι : Type*} {s : Finset ι} (c : ι → K)
    {G : ι → SPCircuit K n} {Δ : ℕ} (hG : ∀ i ∈ s, (G i).productDepth ≤ Δ) :
    (sumOn s c G).productDepth ≤ Δ :=
  productDepth_add_le _ _ fun j => hG _ (s.equivFin.symm j).property

theorem productDepth_prodOn_le {ι : Type*} {s : Finset ι}
    {G : ι → SPCircuit K n} {Δ : ℕ} (hG : ∀ i ∈ s, (G i).productDepth ≤ Δ) :
    (prodOn s G).productDepth ≤ Δ + 1 :=
  productDepth_mul_le _ fun j => hG _ (s.equivFin.symm j).property

theorem productDepth_substCircuit_le {G : Fin n → SPCircuit K m} {B : ℕ}
    (hG : ∀ i, (G i).productDepth ≤ B) (C : SPCircuit K n) :
    (substCircuit G C).productDepth ≤ C.productDepth + B := by
  simp only [SPCircuit.productDepth] at hG ⊢
  have hC : Circuit.depthWith SigmaPiOp.mulCost C ≤ Circuit.depthWith SigmaPiOp.mulCost C := le_rfl
  circuit_bound [substCircuit]

@[simp] private theorem productDepth_constInput (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    (constInput ρ i).productDepth = 0 := by
  cases h : ρ i <;> simp [constInput, h]

@[simp] theorem productDepth_affineInput [One K] (ρ : Fin n → Fin m) (a b : Fin n → K)
    (i : Fin n) : (affineInput ρ a b i).productDepth = 0 :=
  Nat.eq_zero_of_le_zero <| productDepth_add_le _ _ fun j => by fin_cases j <;> simp

theorem depth_const (a : K) : (const a : SPCircuit K n).depth = 1 :=
  Circuit.depth_oneGate _ _

theorem depth_input (i : Fin n) : (input i : SPCircuit K n).depth = 0 :=
  Circuit.depth_wiring _

theorem depth_add_le {r D : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).depth ≤ D) : (add c G).depth ≤ D + 1 := by
  circuit_bound [add]

theorem depth_mul_le {r D : ℕ} (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).depth ≤ D) : (mul G).depth ≤ D + 1 := by
  circuit_bound [mul]

theorem depth_sumOn_le {ι : Type*} {s : Finset ι} (c : ι → K)
    {G : ι → SPCircuit K n} {D : ℕ} (hG : ∀ i ∈ s, (G i).depth ≤ D) :
    (sumOn s c G).depth ≤ D + 1 :=
  depth_add_le _ _ fun j => hG _ (s.equivFin.symm j).property

theorem depth_prodOn_le {ι : Type*} {s : Finset ι}
    {G : ι → SPCircuit K n} {D : ℕ} (hG : ∀ i ∈ s, (G i).depth ≤ D) :
    (prodOn s G).depth ≤ D + 1 :=
  depth_mul_le _ fun j => hG _ (s.equivFin.symm j).property

theorem depth_substCircuit_le {G : Fin n → SPCircuit K m} {D : ℕ}
    (hG : ∀ i, (G i).depth ≤ D) (C : SPCircuit K n) :
    (substCircuit G C).depth ≤ C.depth + D := by
  circuit_bound [substCircuit]

private theorem depth_constInput_le (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    (constInput ρ i).depth ≤ 1 := by
  cases h : ρ i <;> simp [constInput, h, depth_input, depth_const]

theorem depth_affineInput_le [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) :
    (affineInput ρ a b i).depth ≤ 2 :=
  depth_add_le _ _ fun j => by fin_cases j <;> simp [depth_input, depth_const]

theorem wireSize_const (a : K) : (const a : SPCircuit K n).wireSize = n + 1 := by
  rw [wireSize, wireCount_eq_cost_arity]
  unfold const
  rw [Circuit.cost_program_oneGate (σ := sigmaPiSignature K) (n := n) (.const a) Fin.elim0
      SigmaPiOp.arity,
    Circuit.size_oneGate]
  dsimp only [SigmaPiOp.arity]
  omega

theorem wireSize_input (i : Fin n) : (input i : SPCircuit K n).wireSize = n := by
  rw [wireSize, wireCount_eq_cost_arity]
  unfold input
  rw [Circuit.cost_program_wiring, Circuit.size_wiring]
  omega

theorem wireSize_add_le {r : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n) :
    (add c G).wireSize ≤ (∑ j, (G j).wireSize) + r + n + 1 := by
  simp only [wireSize, wireCount_eq_cost_arity]
  unfold add
  rw [Circuit.cost_program_comp, Circuit.cost_program_pi,
    Circuit.cost_program_oneGate (σ := sigmaPiSignature K) (n := r) (.add r c) id SigmaPiOp.arity,
    Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]
  dsimp only [sigmaPiSignature, SigmaPiOp.arity]
  have hsum : ∑ j : Fin r, ((G j).size + (G j).program.cost SigmaPiOp.arity) ≤
      ∑ j : Fin r, ((G j).size + (G j).program.cost SigmaPiOp.arity + n) :=
    sum_le_sum fun j _ => Nat.le_add_right _ _
  rw [sum_add_distrib] at hsum
  omega

theorem wireSize_mul_le {r : ℕ} (G : Fin r → SPCircuit K n) :
    (mul G).wireSize ≤ (∑ j, (G j).wireSize) + r + n + 1 := by
  simp only [wireSize, wireCount_eq_cost_arity]
  unfold mul
  rw [Circuit.cost_program_comp, Circuit.cost_program_pi,
    Circuit.cost_program_oneGate (σ := sigmaPiSignature K) (n := r) (.mul r) id SigmaPiOp.arity,
    Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]
  dsimp only [sigmaPiSignature, SigmaPiOp.arity]
  have hsum : ∑ j : Fin r, ((G j).size + (G j).program.cost SigmaPiOp.arity) ≤
      ∑ j : Fin r, ((G j).size + (G j).program.cost SigmaPiOp.arity + n) :=
    sum_le_sum fun j _ => Nat.le_add_right _ _
  rw [sum_add_distrib] at hsum
  omega

theorem wireSize_sumOn_le {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) :
    (sumOn s c G).wireSize ≤ (∑ i ∈ s, (G i).wireSize) + #s + n + 1 := by
  refine (wireSize_add_le _ _).trans ?_
  have hsum : ∑ j : Fin #s, (G (s.equivFin.symm j)).wireSize = ∑ i ∈ s, (G i).wireSize := by
    rw [← sum_coe_sort s]
    exact s.equivFin.symm.sum_comp fun i : s => (G i).wireSize
  omega

theorem wireSize_prodOn_le {ι : Type*} (s : Finset ι) (G : ι → SPCircuit K n) :
    (prodOn s G).wireSize ≤ (∑ i ∈ s, (G i).wireSize) + #s + n + 1 := by
  refine (wireSize_mul_le _).trans ?_
  have hsum : ∑ j : Fin #s, (G (s.equivFin.symm j)).wireSize = ∑ i ∈ s, (G i).wireSize := by
    rw [← sum_coe_sort s]
    exact s.equivFin.symm.sum_comp fun i : s => (G i).wireSize
  omega

theorem wireSize_substCircuit_le (G : Fin n → SPCircuit K m) (C : SPCircuit K n) :
    (substCircuit G C).wireSize ≤ (∑ i, (G i).wireSize) + C.wireSize + m := by
  simp only [wireSize, wireCount_eq_cost_arity]
  unfold substCircuit
  rw [Circuit.cost_program_comp, Circuit.cost_program_pi, Circuit.size_comp, Circuit.size_pi]
  have hsum : ∑ i : Fin n, ((G i).size + (G i).program.cost SigmaPiOp.arity) ≤
      ∑ i : Fin n, ((G i).size + (G i).program.cost SigmaPiOp.arity + m) :=
    sum_le_sum fun i _ => Nat.le_add_right _ _
  rw [sum_add_distrib] at hsum
  omega

private theorem wireSize_constInput_le (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    (constInput ρ i).wireSize ≤ m + 1 := by
  cases h : ρ i <;> simp [constInput, h, wireSize_input, wireSize_const]

theorem wireSize_affineInput_le [One K] (ρ : Fin n → Fin m) (a b : Fin n → K)
    (i : Fin n) : (affineInput ρ a b i).wireSize ≤ 3 * m + 4 := by
  refine (wireSize_add_le _ _).trans ?_
  simp [Fin.sum_univ_two, wireSize_input, wireSize_const]
  omega

theorem wireSize_toCircuit_le (F : SPFormula K n) :
    SPCircuit.wireSize F.toCircuit ≤ 2 * F.nodeCount + n := by
  have hc : F.cost SigmaPiOp.arity + 1 = F.nodeCount := by
    induction F with
    | input _ => simp
    | gate op args ih =>
      rw [Formula.cost_gate, Formula.nodeCount_gate]
      have hsum : ∑ j, (args j).nodeCount =
          (∑ j, (args j).cost SigmaPiOp.arity) + (sigmaPiSignature K).Arity op := by
        simp_rw [← ih, sum_add_distrib, sum_const, card_fin, smul_eq_mul, mul_one]
      have har : (sigmaPiSignature K).Arity op = SigmaPiOp.arity op := rfl
      omega
  have hs : F.size ≤ F.nodeCount := Nat.le_add_right _ _
  rw [wireSize, wireCount_eq_cost_arity, Formula.cost_toCircuit, Formula.size_toCircuit]
  omega

end Combinators

/-! ### General-node interpolation, Hasse derivatives, and subset truncation on `SPCircuit` -/

section Interpolation

variable {K : Type*} [Field K] {n r D : ℕ}

/-- Interpolate the `i`-th coefficient of a univariate polynomial over `MvPolynomial (Fin n) K`
from `D + 1` circuits `evalAt j` computing its values at distinct scalars
`nodes : Fin (D + 1) ↪ K`. -/
noncomputable def interpScalar (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    (evalAt : Fin (D + 1) → SPCircuit K n) : SPCircuit K n :=
  sumOn univ (fun j : Fin (D + 1) => (Lagrange.basis univ nodes j).coeff i) evalAt

/-- **`SPCircuit.interpScalar` computes `Q.coeff i`** when `Q.natDegree ≤ D` and `evalAt j`
computes `Q.eval (C (nodes j))` at the `D + 1` interpolation nodes. -/
theorem polynomial_interpScalar (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPCircuit K n} {Q : Polynomial (MvPolynomial (Fin n) K)}
    (hQdeg : Q.natDegree ≤ D)
    (heval : ∀ j : Fin (D + 1), (evalAt j).polynomial = Q.eval (C (nodes j))) :
    (interpScalar nodes i evalAt).polynomial = Q.coeff i := by
  have hlt : Q.natDegree < #(univ : Finset (Fin (D + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le hQdeg
  rw [interpScalar, polynomial_sumOn,
    Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hlt i]
  refine sum_congr rfl fun j _ => ?_
  rw [heval, smul_eq_C_mul, algebraMap_eq]

theorem productDepth_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPCircuit K n} {Δ : ℕ}
    (hΔ : ∀ j : Fin (D + 1), (evalAt j).productDepth ≤ Δ) :
    (interpScalar nodes i evalAt).productDepth ≤ Δ :=
  productDepth_sumOn_le _ fun j _ => hΔ j

theorem depth_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPCircuit K n} {B : ℕ}
    (hB : ∀ j : Fin (D + 1), (evalAt j).depth ≤ B) :
    (interpScalar nodes i evalAt).depth ≤ B + 1 :=
  depth_sumOn_le _ fun j _ => hB j

theorem wireSize_interpScalar_le (nodes : Fin (D + 1) ↪ K) (i : ℕ)
    {evalAt : Fin (D + 1) → SPCircuit K n} {S : ℕ}
    (hS : ∀ j : Fin (D + 1), (evalAt j).wireSize ≤ S) :
    (interpScalar nodes i evalAt).wireSize ≤ (D + 1) * S + (D + 1) + n + 1 := by
  refine (wireSize_sumOn_le _ _ _).trans ?_
  have hsum : ∑ j ∈ (univ : Finset (Fin (D + 1))), (evalAt j).wireSize ≤ (D + 1) * S := by
    calc _ ≤ ∑ _j ∈ (univ : Finset (Fin (D + 1))), S := sum_le_sum fun j _ => hS j
      _ = (D + 1) * S := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [card_univ, Fintype.card_fin]
  omega

/-- Extract the coefficient of `y ^ i` in the last variable of an `SPCircuit` using pairwise
distinct evaluation nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def coeffLastNodes (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) : SPCircuit K n :=
  interpScalar nodes i fun j => substCircuit (constInput (Fin.lastCases (.inr (nodes j)) .inl)) C

theorem polynomial_coeffLastNodes (nodes : Fin (r + 1) ↪ K) {C : SPCircuit K (n + 1)}
    (hr : C.polynomial.degreeOf (Fin.last n) ≤ r) (i : ℕ) :
    (coeffLastNodes nodes i C).polynomial = (lastVariableEquiv K n C.polynomial).coeff i := by
  refine polynomial_interpScalar nodes i (Q := lastVariableEquiv K n C.polynomial)
    (by rwa [natDegree_lastVariableEquiv]) fun j => ?_
  rw [polynomial_substCircuit, eval_lastVariableEquiv]
  congr 1
  ext k
  exact Fin.lastCases (by simp) (fun _ => by simp) k

theorem productDepth_coeffLastNodes_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    (coeffLastNodes nodes i C).productDepth ≤ C.productDepth :=
  productDepth_interpScalar_le nodes i fun _ =>
    (productDepth_substCircuit_le (B := 0) (fun k => (productDepth_constInput _ k).le) C).trans_eq
      (add_zero _)

theorem depth_coeffLastNodes_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    (coeffLastNodes nodes i C).depth ≤ C.depth + 2 :=
  (depth_interpScalar_le nodes i fun _ =>
    depth_substCircuit_le (fun k => depth_constInput_le _ k) C).trans (by omega)

theorem wireSize_coeffLastNodes_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    (coeffLastNodes nodes i C).wireSize ≤
      (r + 1) * (C.wireSize + (n + 1) ^ 2 + n) + (r + 1) + n + 1 := by
  refine wireSize_interpScalar_le nodes i fun j => (wireSize_substCircuit_le _ C).trans ?_
  have hc : ∑ k : Fin (n + 1),
      (constInput (Fin.lastCases (.inr (nodes j)) .inl) k).wireSize ≤ (n + 1) ^ 2 := by
    calc _ ≤ ∑ _k : Fin (n + 1), (n + 1) := sum_le_sum fun k _ => wireSize_constInput_le _ k
      _ = (n + 1) ^ 2 := by rw [sum_const, card_fin, smul_eq_mul, sq]
  omega

/-- Input substitution `(x, y) ↦ (x, y + z)` for Hasse differentiation on `SPCircuit`. -/
private def addLastVar : Fin (n + 1) → SPCircuit K (n + 2) :=
  Fin.lastCases
    (add ![1, 1] ![input (Fin.last n).castSucc, input (Fin.last (n + 1))])
    fun k => input k.castSucc.castSucc

/-- `j`-th Hasse derivative in the last variable of an `SPCircuit`, valid in arbitrary
characteristic via `[z ^ j] C(x, y + z)`. -/
noncomputable def hasseDerivLastNodes (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) : SPCircuit K (n + 1) :=
  coeffLastNodes nodes j (substCircuit addLastVar C)

/-- **`SPCircuit.hasseDerivLastNodes` computes the `j`-th Hasse derivative in the last variable**
under the sharp degree bound `C.polynomial.degreeOf (Fin.last n) ≤ r`. -/
theorem lastVariableEquiv_hasseDerivLastNodes (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    {C : SPCircuit K (n + 1)} (hr : C.polynomial.degreeOf (Fin.last n) ≤ r) :
    lastVariableEquiv K n (hasseDerivLastNodes nodes j C).polynomial =
      Polynomial.hasseDeriv j (lastVariableEquiv K n C.polynomial) := by
  have hlast : (addLastVar (K := K) (n := n) (Fin.last n)).polynomial =
      X (Fin.last n).castSucc + X (Fin.last (n + 1)) := by
    simp [addLastVar, Fin.sum_univ_two]
  have hcast : ∀ k : Fin n, (addLastVar (K := K) (n := n) k.castSucc).polynomial =
      X k.castSucc.castSucc := fun _ => by simp [addLastVar]
  rw [hasseDerivLastNodes, polynomial_coeffLastNodes nodes (by
      rw [polynomial_substCircuit]
      exact (degreeOf_last_aeval_addLast_le hlast hcast C.polynomial).trans hr) j,
    polynomial_substCircuit]
  exact lastVariableEquiv_coeff_of_addLast hlast hcast j C.polynomial

theorem productDepth_hasseDerivLastNodes_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    (hasseDerivLastNodes nodes j C).productDepth ≤ C.productDepth := by
  refine (productDepth_coeffLastNodes_le nodes j _).trans ?_
  refine (productDepth_substCircuit_le (B := 0) (fun i => ?_) C).trans_eq (add_zero _)
  refine Fin.lastCases ?_ (fun _ => by simp [addLastVar]) i
  rw [addLastVar, Fin.lastCases_last]
  exact productDepth_add_le _ _ fun a => by fin_cases a <;> simp

theorem depth_hasseDerivLastNodes_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    (hasseDerivLastNodes nodes j C).depth ≤ C.depth + 3 := by
  refine (depth_coeffLastNodes_le nodes j _).trans ?_
  have hsub : (substCircuit addLastVar C).depth ≤ C.depth + 1 := by
    refine depth_substCircuit_le (fun i => ?_) C
    refine Fin.lastCases ?_ (fun _ => by simp [addLastVar, depth_input]) i
    rw [addLastVar, Fin.lastCases_last]
    exact depth_add_le _ _ fun a => by fin_cases a <;> simp [depth_input]
  omega

theorem wireSize_hasseDerivLastNodes_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    (hasseDerivLastNodes nodes j C).wireSize ≤
      (r + 1) * (C.wireSize + 6 * (n + 2) ^ 2) + (r + 1) + n + 2 := by
  refine (wireSize_coeffLastNodes_le nodes j _).trans ?_
  have hsub : (substCircuit addLastVar C).wireSize ≤ C.wireSize + 4 * (n + 2) ^ 2 := by
    refine (wireSize_substCircuit_le _ C).trans ?_
    have hadd : ∑ k : Fin (n + 1), (addLastVar (K := K) k).wireSize ≤
        (n + 1) * (3 * n + 9) := by
      calc _ ≤ ∑ _k : Fin (n + 1), (3 * n + 9) := by
            refine sum_le_sum fun k _ => ?_
            refine Fin.lastCases ?_ (fun i => ?_) k
            · rw [addLastVar, Fin.lastCases_last]
              refine (wireSize_add_le _ _).trans ?_
              simp [Fin.sum_univ_two, wireSize_input]
              omega
            · simp [addLastVar, wireSize_input]
              omega
        _ = (n + 1) * (3 * n + 9) := by rw [sum_const, card_fin, smul_eq_mul]
    nlinarith
  have hstep : (substCircuit addLastVar C).wireSize + (n + 1 + 1) ^ 2 + (n + 1) ≤
      C.wireSize + 6 * (n + 2) ^ 2 := by nlinarith
  have hmul := Nat.mul_le_mul_left (r + 1) hstep
  omega

/-- Extract the monomials of `S`-degree at most `d` from an `SPCircuit` of `S`-degree at most `r`,
using distinct scaling nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def subsetLowPartNodes (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) : SPCircuit K n :=
  sumOn univ (fun j : Fin (r + 1) => ∑ i ∈ range (d + 1), (Lagrange.basis univ nodes j).coeff i)
    fun j => substCircuit (affineInput id (fun k => if k ∈ S then nodes j else 1) 0) C

theorem polynomial_subsetLowPartNodes (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    {C : SPCircuit K n} (hr : ∀ s ∈ C.polynomial.support, subsetDegree S s ≤ r) (d : ℕ) :
    (subsetLowPartNodes nodes S d C).polynomial = subsetLowPart S d C.polynomial := by
  rw [subsetLowPartNodes, polynomial_sumOn, subsetLowPart_eq_sum_lagrange_scale nodes S hr d]
  refine sum_congr rfl fun j _ => ?_
  simp [polynomial_substCircuit, polynomial_affineInput]

theorem productDepth_subsetLowPartNodes_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) :
    (subsetLowPartNodes nodes S d C).productDepth ≤ C.productDepth :=
  productDepth_sumOn_le _ fun _ _ =>
    (productDepth_substCircuit_le (B := 0)
      (fun k => (productDepth_affineInput _ _ _ k).le) C).trans_eq (add_zero _)

theorem depth_subsetLowPartNodes_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) :
    (subsetLowPartNodes nodes S d C).depth ≤ C.depth + 3 :=
  (depth_sumOn_le _ fun _ _ =>
    depth_substCircuit_le (fun k => depth_affineInput_le _ _ _ k) C).trans (by omega)

theorem wireSize_subsetLowPartNodes_le (nodes : Fin (r + 1) ↪ K)
    (S : Finset (Fin n)) (d : ℕ) (C : SPCircuit K n) :
    (subsetLowPartNodes nodes S d C).wireSize ≤
      (r + 1) * (C.wireSize + 4 * (n + 1) ^ 2) + (r + 1) + n + 1 := by
  refine (wireSize_sumOn_le _ _ _).trans ?_
  have hsub : ∀ j : Fin (r + 1),
      (substCircuit (affineInput id (fun k => if k ∈ S then nodes j else 1) 0) C).wireSize ≤
        C.wireSize + 4 * (n + 1) ^ 2 := by
    intro j
    refine (wireSize_substCircuit_le _ C).trans ?_
    have haff : ∑ k : Fin n,
        (affineInput id (fun k => if k ∈ S then nodes j else 1) (0 : Fin n → K) k).wireSize ≤
          n * (3 * n + 4) := by
      calc _ ≤ ∑ _k : Fin n, (3 * n + 4) :=
            sum_le_sum fun k _ => wireSize_affineInput_le _ _ _ k
        _ = n * (3 * n + 4) := by rw [sum_const, card_fin, smul_eq_mul]
    nlinarith
  have hsum : ∑ j ∈ (univ : Finset (Fin (r + 1))),
      (substCircuit (affineInput id (fun k => if k ∈ S then nodes j else 1) 0) C).wireSize ≤
      (r + 1) * (C.wireSize + 4 * (n + 1) ^ 2) := by
    calc _ ≤ ∑ _j ∈ (univ : Finset (Fin (r + 1))), (C.wireSize + 4 * (n + 1) ^ 2) :=
          sum_le_sum fun j _ => hsub j
      _ = (r + 1) * (C.wireSize + 4 * (n + 1) ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [card_univ, Fintype.card_fin]
  omega

end Interpolation

end SPCircuit

/-! ### Binary `Formula (arithSignature K)` and `SPFormula K` translations -/

section FormulaTranslation

variable {K : Type*} {n : ℕ}

/-- Formal polynomial computed by a binary-gate arithmetic formula over `arithSignature K`. -/
@[expose] noncomputable def arithFormulaPoly [CommSemiring K] (F : Formula (arithSignature K) n) :
    MvPolynomial (Fin n) K :=
  F.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X

@[simp] theorem arithFormulaPoly_input [CommSemiring K] (i : Fin n) :
    arithFormulaPoly (.input i : Formula (arithSignature K) n) = X i :=
  rfl

@[simp] theorem arithFormulaPoly_add [CommSemiring K]
    (A B : Formula (arithSignature K) n) :
    arithFormulaPoly (.gate .add ![A, B]) = arithFormulaPoly A + arithFormulaPoly B := by
  simp [arithFormulaPoly]

@[simp] theorem arithFormulaPoly_mul [CommSemiring K]
    (A B : Formula (arithSignature K) n) :
    arithFormulaPoly (.gate .mul ![A, B]) = arithFormulaPoly A * arithFormulaPoly B := by
  simp [arithFormulaPoly]

@[simp] theorem arithFormulaPoly_const [CommSemiring K] (a : K) :
    arithFormulaPoly (.gate (.const a) Fin.elim0 : Formula (arithSignature K) n) = C a := by
  simp [arithFormulaPoly]

/-- View a binary-gate arithmetic formula as an unbounded-fan-in `SPFormula` of the same node
count. -/
def arithFormulaToSPFormula [One K] : Formula (arithSignature K) n → SPFormula K n
  | .input i => .input i
  | .gate .add args => SPFormula.add ![1, 1] fun j => arithFormulaToSPFormula (args j)
  | .gate .mul args => SPFormula.mul fun j => arithFormulaToSPFormula (args j)
  | .gate (.const a) _ => SPFormula.const a

theorem polynomial_arithFormulaToSPFormula [CommSemiring K] (F : Formula (arithSignature K) n) :
    (arithFormulaToSPFormula F).polynomial = arithFormulaPoly F := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add =>
      simp [arithFormulaToSPFormula, arithFormulaPoly, Fin.sum_univ_two, ih]
    | mul =>
      simp [arithFormulaToSPFormula, arithFormulaPoly, Fin.prod_univ_two, ih]
    | const a =>
      rfl

theorem nodeCount_arithFormulaToSPFormula [One K] (F : Formula (arithSignature K) n) :
    (arithFormulaToSPFormula F).nodeCount = F.nodeCount := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op <;> simp [arithFormulaToSPFormula, Formula.nodeCount_gate, ih]

/-- Compile an unbounded-fan-in `SPFormula` into a binary-gate `Formula (arithSignature K)` with
at most `5 * F.nodeCount` nodes (independent of depth). -/
def spFormulaToArithFormula [Zero K] [One K] : SPFormula K n → Formula (arithSignature K) n
  | .input i => .input i
  | .gate (.const a) _ => .gate (.const a) Fin.elim0
  | .gate (.add r c) args =>
      Fin.foldl r
        (fun acc j =>
          .gate .add ![acc,
            .gate .mul ![.gate (.const (c j)) Fin.elim0, spFormulaToArithFormula (args j)]])
        (.gate (.const 0) Fin.elim0)
  | .gate (.mul r) args =>
      Fin.foldl r
        (fun acc j => .gate .mul ![acc, spFormulaToArithFormula (args j)])
        (.gate (.const 1) Fin.elim0)

private theorem eval_foldl_add [CommSemiring K] (r : ℕ) (c : Fin r → K)
    (G : Fin r → Formula (arithSignature K) n) (init : Formula (arithSignature K) n) :
    arithFormulaPoly
      (Fin.foldl r
        (fun acc j => .gate .add ![acc, .gate .mul ![.gate (.const (c j)) Fin.elim0, G j]])
        init) =
      arithFormulaPoly init + ∑ j, C (c j) * arithFormulaPoly (G j) := by
  induction r generalizing init with
  | zero => simp
  | succ r ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, arithFormulaPoly_add, arithFormulaPoly_mul,
      arithFormulaPoly_const, ih]
    ring

private theorem eval_foldl_mul [CommSemiring K] (r : ℕ)
    (G : Fin r → Formula (arithSignature K) n) (init : Formula (arithSignature K) n) :
    arithFormulaPoly
      (Fin.foldl r (fun acc j => .gate .mul ![acc, G j]) init) =
      arithFormulaPoly init * ∏ j, arithFormulaPoly (G j) := by
  induction r generalizing init with
  | zero => simp
  | succ r ih =>
    rw [Fin.foldl_succ_last, Fin.prod_univ_castSucc, arithFormulaPoly_mul, ih]
    ring

theorem arithFormulaPoly_spFormulaToArithFormula [CommSemiring K] (F : SPFormula K n) :
    arithFormulaPoly (spFormulaToArithFormula F) = F.polynomial := by
  induction F with
  | input i => simp [spFormulaToArithFormula, arithFormulaPoly, SPFormula.polynomial]
  | gate op args ih =>
    cases op with
    | const a => simp [spFormulaToArithFormula, arithFormulaPoly, SPFormula.polynomial]
    | add r c =>
      rw [spFormulaToArithFormula, eval_foldl_add, arithFormulaPoly_const]
      simp [SPFormula.polynomial, ih]
    | mul r =>
      rw [spFormulaToArithFormula, eval_foldl_mul, arithFormulaPoly_const]
      simp [SPFormula.polynomial, ih]

private theorem nodeCount_foldl_add (r : ℕ) (c : Fin r → K)
    (G : Fin r → Formula (arithSignature K) n) (init : Formula (arithSignature K) n) :
    (Fin.foldl r
      (fun acc j => .gate .add ![acc, .gate .mul ![.gate (.const (c j)) Fin.elim0, G j]])
      init).nodeCount =
      init.nodeCount + ∑ j, ((G j).nodeCount + 3) := by
  induction r generalizing init with
  | zero => simp
  | succ r ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    simp only [Formula.nodeCount_gate, Fin.sum_univ_two, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ih]
    omega

private theorem nodeCount_foldl_mul (r : ℕ)
    (G : Fin r → Formula (arithSignature K) n) (init : Formula (arithSignature K) n) :
    (Fin.foldl r (fun acc j => .gate .mul ![acc, G j]) init).nodeCount =
      init.nodeCount + ∑ j, ((G j).nodeCount + 1) := by
  induction r generalizing init with
  | zero => simp
  | succ r ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    simp only [Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ih]
    omega

private theorem nodeCount_spFormulaToArithFormula_add_four_le [Zero K] [One K]
    (F : SPFormula K n) :
    (spFormulaToArithFormula F).nodeCount + 4 ≤ 5 * F.nodeCount := by
  have hsum_step : ∀ {r : ℕ} (k : ℕ) (hk : k ≤ 4) (f g : Fin r → ℕ),
      (∀ j, f j + 4 ≤ 5 * g j) →
      1 + (∑ j : Fin r, (f j + k)) + 4 ≤ 5 * ((∑ j : Fin r, g j) + 1) := by
    intro r k hk f g hfg
    have hle : ∑ j : Fin r, (f j + k) ≤ ∑ j : Fin r, 5 * g j :=
      sum_le_sum fun j _ => by
        have := hfg j
        omega
    rw [← mul_sum] at hle
    omega
  induction F with
  | input _ => simp [spFormulaToArithFormula]
  | gate op args ih =>
    cases op with
    | const a => simp [spFormulaToArithFormula]
    | add r c =>
      rw [spFormulaToArithFormula, nodeCount_foldl_add, Formula.nodeCount_gate]
      simp only [Formula.nodeCount_gate, Fin.sum_univ_zero, zero_add]
      exact hsum_step 3 (by omega) (fun j => (spFormulaToArithFormula (args j)).nodeCount)
        (fun j => (args j).nodeCount) ih
    | mul r =>
      rw [spFormulaToArithFormula, nodeCount_foldl_mul, Formula.nodeCount_gate]
      simp only [Formula.nodeCount_gate, Fin.sum_univ_zero, zero_add]
      exact hsum_step 1 (by omega) (fun j => (spFormulaToArithFormula (args j)).nodeCount)
        (fun j => (args j).nodeCount) ih

theorem nodeCount_spFormulaToArithFormula_le [Zero K] [One K] (F : SPFormula K n) :
    (spFormulaToArithFormula F).nodeCount ≤ 5 * F.nodeCount :=
  (Nat.le_add_right _ 4).trans (nodeCount_spFormulaToArithFormula_add_four_le F)

end FormulaTranslation

/-- Concrete non-vacuity checks for the `SPCircuit` degree bound on `x_0 * x_1` and the sharp
`degreeOf (Fin.last 1) ≤ 1` bound for `hasseDerivLastNodes` on `x_0 ^ 2 * x_1` (total degree `3`,
`x_1`-degree `1`). -/
private example :
    let C : SPCircuit ℚ 2 := SPCircuit.mul ![SPCircuit.input 0, SPCircuit.input 1]
    C.polynomial = X 0 * X 1 ∧ C.polynomial.totalDegree ≤ C.wireSize ^ C.productDepth :=
  ⟨by simp [Fin.prod_univ_two], SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth _⟩

private example (nodes : Fin 2 ↪ ℚ) :
    let C : SPCircuit ℚ 2 :=
      SPCircuit.mul ![SPCircuit.input 0, SPCircuit.input 0, SPCircuit.input 1]
    lastVariableEquiv ℚ 1 (SPCircuit.hasseDerivLastNodes nodes 1 C).polynomial =
      Polynomial.hasseDeriv 1 (lastVariableEquiv ℚ 1 C.polynomial) := by
  intro C
  refine SPCircuit.lastVariableEquiv_hasseDerivLastNodes nodes 1 ?_
  have hC : C.polynomial = X 0 * X 0 * X 1 := by
    simp [C, Fin.prod_univ_three, mul_assoc]
  rw [hC]
  exact (degreeOf_mul_le _ _ _).trans (by
    rw [degreeOf_X]
    exact Nat.add_le_add
      ((degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X])) le_rfl)

end Cslib.Circuits.Arithmetic
