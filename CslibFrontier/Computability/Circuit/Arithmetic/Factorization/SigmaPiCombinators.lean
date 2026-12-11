/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Unbounded-Fan-In Circuit Combinators, Formula Translations, and General-Node Interpolation

This module develops reusable DAG combinators, degree bounds, formula translations, and general-node
Lagrange interpolation operators for unbounded-fan-in arithmetic circuits (`SPCircuit`) and formulas
(`SPFormula`) inside `namespace Cslib.Circuits.Arithmetic`:

1. **Large-characteristic predicate (`CharZeroOrGt`)**: unifies characteristic zero and positive
   characteristic exceeding `N`, supplying prime-subfield evaluation nodes and invertibility of
   factorials up to `N`.
2. **DAG combinators and unconditional degree bound for `SPCircuit`**: `wireSize`,
   `totalDegree_polynomial_le_wireSize_pow_productDepth`, and direct DAG composition combinators
   avoiding tree unfolding.
3. **Size-preserving translations `Formula (arithSignature K) ↔ SPFormula K`**: linear-size
   conversion (`nodeCount ≤ 5 * F.nodeCount`) independent of formula depth.
4. **General-node and scalar-node Lagrange interpolation**: univariate coefficient extraction,
   arbitrary-characteristic Hasse differentiation, and variable-subset homogenization/truncation.

## Main definitions

* `Cslib.Circuits.Arithmetic.CharZeroOrGt`: `ringChar R = 0 ∨ N < ringChar R`.
* `Cslib.Circuits.Arithmetic.wireSize`: gate count plus total fan-in plus input count.
* `Cslib.Circuits.Arithmetic.arithFormulaToSPFormula`,
  `Cslib.Circuits.Arithmetic.spFormulaToArithFormula`: formula model translations.
* `Cslib.Circuits.Arithmetic.coeffLastNodesFormula`,
  `Cslib.Circuits.Arithmetic.hasseDerivLastNodesFormula`,
  `Cslib.Circuits.Arithmetic.subsetLowPartNodesFormula`,
  `Cslib.Circuits.Arithmetic.interpScalarFormula` (and `SPCircuit` counterparts).

## Main results

* `Cslib.Circuits.Arithmetic.totalDegree_polynomial_le_wireSize_pow_productDepth`: total
  degree of `C.polynomial` is at most `(wireSize C) ^ C.productDepth`.
* `Cslib.Circuits.Arithmetic.nodeCount_spFormulaToArithFormula_le`: translating an `SPFormula`
  to a binary `Formula (arithSignature K)` uses at most `5 * F.nodeCount` nodes.
* `Cslib.Circuits.Arithmetic.lastVariableEquiv_hasseDerivLastNodesFormula`,
  `Cslib.Circuits.Arithmetic.polynomial_subsetLowPartNodesFormula`: correctness of Hasse
  derivatives and variable-subset low-degree truncations over arbitrary evaluation nodes.

## References

* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
* [N. Limaye, S. Srinivasan, and S. Tavenas, *Superpolynomial lower bounds against low-depth
  algebraic circuits*][LimayeSrinivasanTavenas2021].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Circuits

/-! ### Characteristic zero or large characteristic -/

section LargeChar

/-- A semiring `R` has characteristic zero or positive characteristic strictly exceeding `N`. -/
@[expose] def CharZeroOrGt (R : Type*) [Semiring R] (N : ℕ) : Prop :=
  ringChar R = 0 ∨ N < ringChar R

theorem CharZeroOrGt.of_charZero (R : Type*) [Semiring R] [CharZero R] (N : ℕ) :
    CharZeroOrGt R N :=
  Or.inl (ringChar.eq R 0)

theorem CharZeroOrGt.mono {R : Type*} [Semiring R] {M N : ℕ} (h : CharZeroOrGt R N)
    (hMN : M ≤ N) : CharZeroOrGt R M :=
  h.imp id fun hlt => lt_of_le_of_lt hMN hlt

theorem CharZeroOrGt.natCast_ne_zero {R : Type*} [Semiring R] {N k : ℕ}
    (h : CharZeroOrGt R N) (hk1 : 1 ≤ k) (hkN : k ≤ N) : (k : R) ≠ 0 := by
  intro hk0
  have hdvd : ringChar R ∣ k := (ringChar.spec R k).1 hk0
  rcases h with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    omega
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hkN hlt) hdvd

theorem CharZeroOrGt.factorial_ne_zero {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    {N m : ℕ} (h : CharZeroOrGt R N) (hm : m ≤ N) : (m.factorial : R) ≠ 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (h.natCast_ne_zero (Nat.succ_pos k) hm) (ih (Nat.le_of_succ_le hm))

/-- Under `CharZeroOrGt R N`, the natural numbers `0, 1, …, r` (`r ≤ N`) inject into `R`. -/
def CharZeroOrGt.natNodes {R : Type*} [Ring R] {N r : ℕ}
    (h : CharZeroOrGt R N) (hr : r ≤ N) : Fin (r + 1) ↪ R where
  toFun j := (j : R)
  inj' := by
    intro a b hab
    by_contra hne
    wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne hne).symm)
    have hsub : (((b : ℕ) - (a : ℕ) : ℕ) : R) = 0 := by
      rw [Nat.cast_sub hlt.le, sub_eq_zero]
      exact hab.symm
    exact h.natCast_ne_zero (by omega) (by omega) hsub

end LargeChar

/-! ### Unbounded-fan-in `SPCircuit` combinators and wire-size degree bounds -/

section SPCircuitCombinators

variable {K : Type*} {n m : ℕ}

/-- Total wire-and-node size of an unbounded-fan-in arithmetic circuit: the number of gates plus
the sum of gate fan-ins (wires) plus the number of input variables. -/
@[expose] def wireSize (C : SPCircuit K n) : ℕ :=
  C.size + C.program.cost SigmaPiOp.arity + n

theorem wireSize_pos (C : SPCircuit K n) : 0 < wireSize C := by
  rcases C.outputs 0 with i | k
  · have := i.pos
    unfold wireSize
    omega
  · have := k.pos
    unfold wireSize
    omega

private theorem arity_line_le_cost_arity {g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (k : Fin g) : SigmaPiOp.arity (p.lines k).op ≤ p.cost SigmaPiOp.arity := by
  rw [Program.cost_eq_sum]
  exact single_le_sum (f := fun j : Fin g => SigmaPiOp.arity (p.lines j).op)
    (fun _ _ => Nat.zero_le _) (mem_univ k)

/-- **Total-degree bound for `SPCircuit`s.** Every wire of `C` computes a polynomial of total
degree at most `(wireSize C) ^ C.productDepth`, without requiring `SPCircuit.IsSimple`. -/
theorem totalDegree_polynomial_le_wireSize_pow_productDepth [CommSemiring K]
    (C : SPCircuit K n) :
    C.polynomial.totalDegree ≤ wireSize C ^ C.productDepth := by
  set p := C.program
  set I := sigmaPiInterpretationWith K (MvPolynomial.C : K → MvPolynomial (Fin n) K)
  set d := p.wireDepthsWith SigmaPiOp.mulCost
  have hwpos : 1 ≤ wireSize C := wireSize_pos C
  have hwire : ∀ w : Wire n C.size,
      (p.trace I X w).totalDegree ≤ wireSize C ^ d w := by
    refine p.wire_induction (fun i => ?_) (fun k ih => ?_)
    · simpa [d] using totalDegree_X_le i
    · rw [p.trace_gate]
      have hdk : ∀ a, d ((p.lines k).wires a) + SigmaPiOp.mulCost (p.lines k).op ≤ d (.gate k) :=
        fun a => p.wireDepthsWith_lines_add_le SigmaPiOp.mulCost k a
      have harity : SigmaPiOp.arity (p.lines k).op ≤ wireSize C :=
        (arity_line_le_cost_arity C.program k).trans (by
          simp only [wireSize]
          omega)
      generalize hL : p.lines k = line at ih hdk harity
      obtain ⟨op, wires⟩ := line
      dsimp only at ih hdk harity ⊢
      cases op with
      | const a =>
        exact (totalDegree_C a).le.trans (Nat.zero_le _)
      | add r c =>
        refine totalDegree_finsetSum_le fun j _ => ?_
        have hj : (p.trace I X (wires j)).totalDegree ≤ wireSize C ^ d (.gate k) :=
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
              ≤ ∑ j : Fin r, wireSize C ^ (d (.gate k) - 1) := by
                refine sum_le_sum fun j _ => (ih j).trans (Nat.pow_le_pow_right hwpos ?_)
                have := hdk j
                simp only [SigmaPiOp.mulCost_mul] at this
                omega
            _ = r * wireSize C ^ (d (.gate k) - 1) := by
                rw [sum_const, card_fin, smul_eq_mul]
            _ ≤ wireSize C * wireSize C ^ (d (.gate k) - 1) :=
                Nat.mul_le_mul_right _ harity
            _ = wireSize C ^ d (.gate k) := by
                conv_rhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
  exact (hwire (C.outputs 0)).trans
    (Nat.pow_le_pow_right hwpos (C.wireDepthsWith_outputs_le_depthWith SigmaPiOp.mulCost 0))

/-- Single-gate constant `SPCircuit`. -/
def constCircuit (a : K) : SPCircuit K n :=
  Circuit.oneGate (σ := sigmaPiSignature K) (.const a) Fin.elim0

/-- Zero-gate input projection `SPCircuit`. -/
def inputCircuit (i : Fin n) : SPCircuit K n :=
  Circuit.wiring (sigmaPiSignature K) fun _ => i

/-- Linear-combination gate `∑ j, c j * G j` on `SPCircuit`s sharing `n` inputs. -/
def addCircuit {r : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n) : SPCircuit K n :=
  (Circuit.oneGate (σ := sigmaPiSignature K) (.add r c) id).comp (Circuit.pi G)

/-- Product gate `∏ j, G j` on `SPCircuit`s sharing `n` inputs. -/
def mulCircuit {r : ℕ} (G : Fin r → SPCircuit K n) : SPCircuit K n :=
  (Circuit.oneGate (σ := sigmaPiSignature K) (.mul r) id).comp (Circuit.pi G)

/-- Finite-set linear combination `∑ i ∈ s, c i * G i` of `SPCircuit`s. -/
noncomputable def sumOnCircuit {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) : SPCircuit K n :=
  addCircuit (fun j => c (s.equivFin.symm j)) fun j => G (s.equivFin.symm j)

/-- Finite-set product `∏ i ∈ s, G i` of `SPCircuit`s. -/
noncomputable def prodOnCircuit {ι : Type*} (s : Finset ι)
    (G : ι → SPCircuit K n) : SPCircuit K n :=
  mulCircuit fun j => G (s.equivFin.symm j)

/-- DAG composition substituting `G i` for input `i` of `C` without unfolding `C`. -/
def substCircuit (G : Fin n → SPCircuit K m) (C : SPCircuit K n) : SPCircuit K m :=
  C.comp (Circuit.pi G)

/-- Input-or-constant substitution family for `SPCircuit`. -/
private def constInputCircuit (ρ : Fin n → Fin m ⊕ K) (i : Fin n) : SPCircuit K m :=
  (ρ i).elim inputCircuit constCircuit

/-- Affine substitution family `a i * x_{ρ i} + b i` for `SPCircuit`. -/
def affineInputCircuit [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) :
    SPCircuit K m :=
  addCircuit ![a i, b i] ![inputCircuit (ρ i), constCircuit 1]

@[simp] theorem polynomial_constCircuit [CommSemiring K] (a : K) :
    (constCircuit a : SPCircuit K n).polynomial = C a := by
  rfl

@[simp] theorem polynomial_inputCircuit [CommSemiring K] (i : Fin n) :
    (inputCircuit i : SPCircuit K n).polynomial = X i := by
  rfl

@[simp] theorem polynomial_addCircuit [CommSemiring K] {r : ℕ} (c : Fin r → K)
    (G : Fin r → SPCircuit K n) :
    (addCircuit c G).polynomial = ∑ j, C (c j) * (G j).polynomial := by
  simp [addCircuit, SPCircuit.polynomial]

@[simp] theorem polynomial_mulCircuit [CommSemiring K] {r : ℕ} (G : Fin r → SPCircuit K n) :
    (mulCircuit G).polynomial = ∏ j, (G j).polynomial := by
  simp [mulCircuit, SPCircuit.polynomial]

theorem polynomial_sumOnCircuit [CommSemiring K] {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) :
    (sumOnCircuit s c G).polynomial = ∑ i ∈ s, C (c i) * (G i).polynomial := by
  rw [sumOnCircuit, polynomial_addCircuit, ← sum_coe_sort s]
  exact s.equivFin.symm.sum_comp fun i : s => C (c i) * (G i).polynomial

theorem polynomial_prodOnCircuit [CommSemiring K] {ι : Type*} (s : Finset ι)
    (G : ι → SPCircuit K n) :
    (prodOnCircuit s G).polynomial = ∏ i ∈ s, (G i).polynomial := by
  rw [prodOnCircuit, polynomial_mulCircuit, ← prod_coe_sort s]
  exact s.equivFin.symm.prod_comp fun i : s => (G i).polynomial

private theorem aeval_polynomial_spCircuit [CommSemiring K] {R : Type*} [CommSemiring R]
    [Algebra K R] (C : SPCircuit K n) (x : Fin n → R) :
    aeval x C.polynomial = C.eval (sigmaPiInterpretationWith K (algebraMap K R)) x 0 := by
  let h : Homomorphism (sigmaPiInterpretationWith K (MvPolynomial.C : K → MvPolynomial (Fin n) K))
      (sigmaPiInterpretationWith K (algebraMap K R)) :=
    ⟨aeval x, fun op args => by cases op <;> simp [sigmaPiInterpretationWith]⟩
  exact (congrFun (C.map_eval h X) 0).trans (congrArg (fun y => C.eval _ y 0) (funext (aeval_X x)))

theorem polynomial_substCircuit [CommSemiring K] (G : Fin n → SPCircuit K m)
    (C : SPCircuit K n) :
    (substCircuit G C).polynomial = aeval (fun i => (G i).polynomial) C.polynomial := by
  rw [aeval_polynomial_spCircuit, algebraMap_eq, substCircuit, SPCircuit.polynomial,
    Circuit.eval_comp, Circuit.eval_pi]
  rfl

@[simp] private theorem polynomial_constInputCircuit [CommSemiring K] (ρ : Fin n → Fin m ⊕ K)
    (i : Fin n) :
    (constInputCircuit ρ i).polynomial = (ρ i).elim X C := by
  rw [constInputCircuit]
  cases ρ i <;> rfl

@[simp] theorem polynomial_affineInputCircuit [CommSemiring K] (ρ : Fin n → Fin m)
    (a b : Fin n → K) (i : Fin n) :
    (affineInputCircuit ρ a b i).polynomial = C (a i) * X (ρ i) + C (b i) := by
  simp [affineInputCircuit, Fin.sum_univ_two]

@[simp] theorem productDepth_constCircuit (a : K) :
    (constCircuit a : SPCircuit K n).productDepth = 0 := by
  simp [constCircuit, SPCircuit.productDepth]

@[simp] theorem productDepth_inputCircuit (i : Fin n) :
    (inputCircuit i : SPCircuit K n).productDepth = 0 := by
  simp [inputCircuit, SPCircuit.productDepth]

theorem productDepth_addCircuit_le {r Δ : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).productDepth ≤ Δ) :
    (addCircuit c G).productDepth ≤ Δ := by
  simp only [SPCircuit.productDepth] at hG
  circuit_bound [addCircuit, SPCircuit.productDepth, SigmaPiOp.mulCost_add]

theorem productDepth_mulCircuit_le {r Δ : ℕ} (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).productDepth ≤ Δ) :
    (mulCircuit G).productDepth ≤ Δ + 1 := by
  simp only [SPCircuit.productDepth] at hG
  circuit_bound [mulCircuit, SPCircuit.productDepth, SigmaPiOp.mulCost_mul]

theorem productDepth_sumOnCircuit_le {ι : Type*} {s : Finset ι} (c : ι → K)
    {G : ι → SPCircuit K n} {Δ : ℕ} (hG : ∀ i ∈ s, (G i).productDepth ≤ Δ) :
    (sumOnCircuit s c G).productDepth ≤ Δ := by
  exact productDepth_addCircuit_le _ _ fun j => hG _ (s.equivFin.symm j).property

theorem productDepth_prodOnCircuit_le {ι : Type*} {s : Finset ι}
    {G : ι → SPCircuit K n} {Δ : ℕ} (hG : ∀ i ∈ s, (G i).productDepth ≤ Δ) :
    (prodOnCircuit s G).productDepth ≤ Δ + 1 := by
  exact productDepth_mulCircuit_le _ fun j => hG _ (s.equivFin.symm j).property

theorem productDepth_substCircuit_le {G : Fin n → SPCircuit K m} {B : ℕ}
    (hG : ∀ i, (G i).productDepth ≤ B) (C : SPCircuit K n) :
    (substCircuit G C).productDepth ≤ C.productDepth + B := by
  simp only [SPCircuit.productDepth] at hG ⊢
  have hC : Circuit.depthWith SigmaPiOp.mulCost C ≤ Circuit.depthWith SigmaPiOp.mulCost C := le_rfl
  circuit_bound [substCircuit]

@[simp] private theorem productDepth_constInputCircuit (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    (constInputCircuit ρ i).productDepth = 0 := by
  cases h : ρ i <;> simp [constInputCircuit, h]

@[simp] theorem productDepth_affineInputCircuit [One K] (ρ : Fin n → Fin m) (a b : Fin n → K)
    (i : Fin n) : (affineInputCircuit ρ a b i).productDepth = 0 := by
  exact Nat.eq_zero_of_le_zero <| productDepth_addCircuit_le _ _ fun j => by fin_cases j <;> simp

theorem depth_constCircuit (a : K) : (constCircuit a : SPCircuit K n).depth = 1 := by
  exact Circuit.depth_oneGate _ _

theorem depth_inputCircuit (i : Fin n) : (inputCircuit i : SPCircuit K n).depth = 0 := by
  exact Circuit.depth_wiring _

theorem depth_addCircuit_le {r D : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).depth ≤ D) : (addCircuit c G).depth ≤ D + 1 := by
  circuit_bound [addCircuit]

theorem depth_mulCircuit_le {r D : ℕ} (G : Fin r → SPCircuit K n)
    (hG : ∀ j, (G j).depth ≤ D) : (mulCircuit G).depth ≤ D + 1 := by
  circuit_bound [mulCircuit]

theorem depth_sumOnCircuit_le {ι : Type*} {s : Finset ι} (c : ι → K)
    {G : ι → SPCircuit K n} {D : ℕ} (hG : ∀ i ∈ s, (G i).depth ≤ D) :
    (sumOnCircuit s c G).depth ≤ D + 1 := by
  exact depth_addCircuit_le _ _ fun j => hG _ (s.equivFin.symm j).property

theorem depth_prodOnCircuit_le {ι : Type*} {s : Finset ι}
    {G : ι → SPCircuit K n} {D : ℕ} (hG : ∀ i ∈ s, (G i).depth ≤ D) :
    (prodOnCircuit s G).depth ≤ D + 1 := by
  exact depth_mulCircuit_le _ fun j => hG _ (s.equivFin.symm j).property

theorem depth_substCircuit_le {G : Fin n → SPCircuit K m} {D : ℕ}
    (hG : ∀ i, (G i).depth ≤ D) (C : SPCircuit K n) :
    (substCircuit G C).depth ≤ C.depth + D := by
  circuit_bound [substCircuit]

private theorem depth_constInputCircuit_le (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    (constInputCircuit ρ i).depth ≤ 1 := by
  cases h : ρ i <;> simp [constInputCircuit, h, depth_inputCircuit, depth_constCircuit]

theorem depth_affineInputCircuit_le [One K] (ρ : Fin n → Fin m) (a b : Fin n → K) (i : Fin n) :
    (affineInputCircuit ρ a b i).depth ≤ 2 := by
  exact depth_addCircuit_le _ _ fun j => by
    fin_cases j <;> simp [depth_inputCircuit, depth_constCircuit]

theorem wireSize_constCircuit (a : K) : wireSize (constCircuit a : SPCircuit K n) = n + 1 := by
  unfold wireSize constCircuit
  rw [Circuit.cost_program_oneGate (σ := sigmaPiSignature K) (n := n) (.const a) Fin.elim0
      SigmaPiOp.arity,
    Circuit.size_oneGate]
  dsimp only [SigmaPiOp.arity]
  omega

theorem wireSize_inputCircuit (i : Fin n) : wireSize (inputCircuit i : SPCircuit K n) = n := by
  unfold wireSize inputCircuit
  rw [Circuit.cost_program_wiring, Circuit.size_wiring]
  omega

theorem wireSize_addCircuit_le {r : ℕ} (c : Fin r → K) (G : Fin r → SPCircuit K n) :
    wireSize (addCircuit c G) ≤ (∑ j, wireSize (G j)) + r + n + 1 := by
  unfold wireSize addCircuit
  rw [Circuit.cost_program_comp, Circuit.cost_program_pi,
    Circuit.cost_program_oneGate (σ := sigmaPiSignature K) (n := r) (.add r c) id SigmaPiOp.arity,
    Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]
  dsimp only [sigmaPiSignature, SigmaPiOp.arity]
  have hsum : ∑ j : Fin r, ((G j).size + (G j).program.cost SigmaPiOp.arity) ≤
      ∑ j : Fin r, ((G j).size + (G j).program.cost SigmaPiOp.arity + n) :=
    sum_le_sum fun j _ => Nat.le_add_right _ _
  rw [sum_add_distrib] at hsum
  omega

theorem wireSize_mulCircuit_le {r : ℕ} (G : Fin r → SPCircuit K n) :
    wireSize (mulCircuit G) ≤ (∑ j, wireSize (G j)) + r + n + 1 := by
  unfold wireSize mulCircuit
  rw [Circuit.cost_program_comp, Circuit.cost_program_pi,
    Circuit.cost_program_oneGate (σ := sigmaPiSignature K) (n := r) (.mul r) id SigmaPiOp.arity,
    Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]
  dsimp only [sigmaPiSignature, SigmaPiOp.arity]
  have hsum : ∑ j : Fin r, ((G j).size + (G j).program.cost SigmaPiOp.arity) ≤
      ∑ j : Fin r, ((G j).size + (G j).program.cost SigmaPiOp.arity + n) :=
    sum_le_sum fun j _ => Nat.le_add_right _ _
  rw [sum_add_distrib] at hsum
  omega

theorem wireSize_sumOnCircuit_le {ι : Type*} (s : Finset ι) (c : ι → K)
    (G : ι → SPCircuit K n) :
    wireSize (sumOnCircuit s c G) ≤ (∑ i ∈ s, wireSize (G i)) + #s + n + 1 := by
  refine (wireSize_addCircuit_le _ _).trans ?_
  have hsum : ∑ j : Fin #s, wireSize (G (s.equivFin.symm j)) = ∑ i ∈ s, wireSize (G i) := by
    rw [← sum_coe_sort s]
    exact s.equivFin.symm.sum_comp fun i : s => wireSize (G i)
  omega

theorem wireSize_prodOnCircuit_le {ι : Type*} (s : Finset ι) (G : ι → SPCircuit K n) :
    wireSize (prodOnCircuit s G) ≤ (∑ i ∈ s, wireSize (G i)) + #s + n + 1 := by
  refine (wireSize_mulCircuit_le _).trans ?_
  have hsum : ∑ j : Fin #s, wireSize (G (s.equivFin.symm j)) = ∑ i ∈ s, wireSize (G i) := by
    rw [← sum_coe_sort s]
    exact s.equivFin.symm.sum_comp fun i : s => wireSize (G i)
  omega

theorem wireSize_substCircuit_le (G : Fin n → SPCircuit K m) (C : SPCircuit K n) :
    wireSize (substCircuit G C) ≤ (∑ i, wireSize (G i)) + wireSize C + m := by
  unfold wireSize substCircuit
  rw [Circuit.cost_program_comp, Circuit.cost_program_pi, Circuit.size_comp, Circuit.size_pi]
  have hsum : ∑ i : Fin n, ((G i).size + (G i).program.cost SigmaPiOp.arity) ≤
      ∑ i : Fin n, ((G i).size + (G i).program.cost SigmaPiOp.arity + m) :=
    sum_le_sum fun i _ => Nat.le_add_right _ _
  rw [sum_add_distrib] at hsum
  omega

private theorem wireSize_constInputCircuit_le (ρ : Fin n → Fin m ⊕ K) (i : Fin n) :
    wireSize (constInputCircuit ρ i) ≤ m + 1 := by
  cases h : ρ i <;> simp [constInputCircuit, h, wireSize_inputCircuit, wireSize_constCircuit]

theorem wireSize_affineInputCircuit_le [One K] (ρ : Fin n → Fin m) (a b : Fin n → K)
    (i : Fin n) : wireSize (affineInputCircuit ρ a b i) ≤ 3 * m + 4 := by
  refine (wireSize_addCircuit_le _ _).trans ?_
  simp [Fin.sum_univ_two, wireSize_inputCircuit, wireSize_constCircuit]
  omega

theorem wireSize_toCircuit_le (F : SPFormula K n) :
    wireSize F.toCircuit ≤ 2 * F.nodeCount + n := by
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
  unfold wireSize
  rw [Formula.cost_toCircuit, Formula.size_toCircuit]
  omega

end SPCircuitCombinators

/-! ### Binary `Formula (arithSignature K)` and `SPFormula K` translations -/

section FormulaTranslation

variable {K : Type*} {n : ℕ}

/-- Formal polynomial computed by a binary-gate arithmetic formula over `arithSignature K`. -/
noncomputable def arithFormulaPoly [CommSemiring K] (F : Formula (arithSignature K) n) :
    MvPolynomial (Fin n) K :=
  F.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X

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

private theorem arithFormulaPoly_add [CommSemiring K]
    (A B : Formula (arithSignature K) n) :
    arithFormulaPoly (.gate .add ![A, B]) = arithFormulaPoly A + arithFormulaPoly B := by
  simp [arithFormulaPoly]

private theorem arithFormulaPoly_mul [CommSemiring K]
    (A B : Formula (arithSignature K) n) :
    arithFormulaPoly (.gate .mul ![A, B]) = arithFormulaPoly A * arithFormulaPoly B := by
  simp [arithFormulaPoly]

private theorem arithFormulaPoly_const [CommSemiring K] (a : K) :
    arithFormulaPoly (.gate (.const a) Fin.elim0 : Formula (arithSignature K) n) = C a := by
  simp [arithFormulaPoly]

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
    (spFormulaToArithFormula F).nodeCount ≤ 5 * F.nodeCount := by
  exact (Nat.le_add_right _ 4).trans (nodeCount_spFormulaToArithFormula_add_four_le F)

end FormulaTranslation

/-! ### General-node Lagrange interpolation, Hasse derivatives, and subset homogenization -/

section GeneralInterpolation

variable {K : Type*} [Field K] {n r : ℕ}

/-- Extract the coefficient of `y ^ i` in the last variable of an `SPFormula` using arbitrary
pairwise-distinct evaluation nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def coeffLastNodesFormula (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) : SPFormula K n :=
  SPFormula.sumOn univ
    (fun j : Fin (r + 1) => (Lagrange.basis univ nodes j).coeff i) fun j =>
      SPFormula.substFormula (SPFormula.constInput (Fin.lastCases (.inr (nodes j)) .inl)) F

/-- Extract the coefficient of `y ^ i` in the last variable of an `SPCircuit` using arbitrary
pairwise-distinct evaluation nodes `nodes : Fin (r + 1) ↪ K`. -/
noncomputable def coeffLastNodesCircuit (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) : SPCircuit K n :=
  sumOnCircuit univ
    (fun j : Fin (r + 1) => (Lagrange.basis univ nodes j).coeff i) fun j =>
      substCircuit (constInputCircuit (Fin.lastCases (.inr (nodes j)) .inl)) C

private theorem sum_lagrange_aeval_last_eq_coeff (nodes : Fin (r + 1) ↪ K)
    {p : MvPolynomial (Fin (n + 1)) K} (hr : p.degreeOf (Fin.last n) ≤ r) (i : ℕ) :
    ∑ j : Fin (r + 1), C ((Lagrange.basis univ nodes j).coeff i) *
      aeval (Fin.lastCases (C (nodes j)) X) p =
      (lastVariableEquiv K n p).coeff i := by
  have hdeg : (lastVariableEquiv K n p).natDegree < #(univ : Finset (Fin (r + 1))) := by
    rw [card_univ, Fintype.card_fin, natDegree_lastVariableEquiv]
    exact Nat.lt_succ_of_le hr
  rw [Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hdeg i]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_eq_C_mul, algebraMap_eq, eval_lastVariableEquiv]

theorem polynomial_coeffLastNodesFormula (nodes : Fin (r + 1) ↪ K) {F : SPFormula K (n + 1)}
    (hr : F.polynomial.degreeOf (Fin.last n) ≤ r) (i : ℕ) :
    (coeffLastNodesFormula nodes i F).polynomial =
      (lastVariableEquiv K n F.polynomial).coeff i := by
  rw [coeffLastNodesFormula, SPFormula.polynomial_sumOn,
    ← sum_lagrange_aeval_last_eq_coeff nodes hr i]
  refine sum_congr rfl fun j _ => ?_
  rw [SPFormula.polynomial_substFormula]
  congr 2
  ext k
  exact Fin.lastCases (by simp) (fun _ => by simp) k

theorem polynomial_coeffLastNodesCircuit (nodes : Fin (r + 1) ↪ K) {C : SPCircuit K (n + 1)}
    (hr : C.polynomial.degreeOf (Fin.last n) ≤ r) (i : ℕ) :
    (coeffLastNodesCircuit nodes i C).polynomial =
      (lastVariableEquiv K n C.polynomial).coeff i := by
  rw [coeffLastNodesCircuit, polynomial_sumOnCircuit,
    ← sum_lagrange_aeval_last_eq_coeff nodes hr i]
  refine sum_congr rfl fun j _ => ?_
  rw [polynomial_substCircuit]
  congr 2
  ext k
  exact Fin.lastCases (by simp) (fun _ => by simp) k

theorem productDepth_coeffLastNodesFormula_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) :
    (coeffLastNodesFormula nodes i F).productDepth ≤ F.productDepth := by
  exact SPFormula.productDepth_sumOn_le _ fun _ _ =>
    SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (SPFormula.productDepth_constInput _ k).le) F

theorem nodeCount_coeffLastNodesFormula_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (F : SPFormula K (n + 1)) :
    (coeffLastNodesFormula nodes i F).nodeCount ≤ (r + 1) * F.nodeCount + 1 := by
  rw [coeffLastNodesFormula, SPFormula.nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun j _ => SPFormula.nodeCount_substFormula_le (S := 1)
    (fun k => (SPFormula.nodeCount_constInput _ k).le) le_rfl F).trans_eq ?_) 1
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem productDepth_coeffLastNodesCircuit_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    (coeffLastNodesCircuit nodes i C).productDepth ≤ C.productDepth := by
  exact productDepth_sumOnCircuit_le _ fun _ _ =>
    (productDepth_substCircuit_le (B := 0)
      (fun k => (productDepth_constInputCircuit _ k).le) C).trans_eq (add_zero _)

theorem depth_coeffLastNodesCircuit_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    (coeffLastNodesCircuit nodes i C).depth ≤ C.depth + 2 := by
  exact (depth_sumOnCircuit_le _ fun _ _ =>
    depth_substCircuit_le (fun k => depth_constInputCircuit_le _ k) C).trans (by omega)

theorem wireSize_coeffLastNodesCircuit_le (nodes : Fin (r + 1) ↪ K) (i : ℕ)
    (C : SPCircuit K (n + 1)) :
    wireSize (coeffLastNodesCircuit nodes i C) ≤
      (r + 1) * (wireSize C + (n + 1) ^ 2 + n) + (r + 1) + n + 1 := by
  refine (wireSize_sumOnCircuit_le _ _ _).trans ?_
  have hsub : ∀ j : Fin (r + 1),
      wireSize (substCircuit (constInputCircuit (Fin.lastCases (.inr (nodes j)) .inl)) C) ≤
        wireSize C + (n + 1) ^ 2 + n := by
    intro j
    refine (wireSize_substCircuit_le _ C).trans ?_
    have hc : ∑ k : Fin (n + 1),
        wireSize (constInputCircuit (Fin.lastCases (.inr (nodes j)) .inl) k) ≤ (n + 1) ^ 2 := by
      calc ∑ k : Fin (n + 1), wireSize (constInputCircuit (Fin.lastCases (.inr (nodes j)) .inl) k)
          ≤ ∑ _k : Fin (n + 1), (n + 1) := sum_le_sum fun k _ => wireSize_constInputCircuit_le _ k
        _ = (n + 1) ^ 2 := by rw [sum_const, card_fin, smul_eq_mul, sq]
    omega
  have hsum : ∑ j ∈ (univ : Finset (Fin (r + 1))),
      wireSize (substCircuit (constInputCircuit (Fin.lastCases (.inr (nodes j)) .inl)) C) ≤
      (r + 1) * (wireSize C + (n + 1) ^ 2 + n) := by
    calc _ ≤ ∑ _j ∈ (univ : Finset (Fin (r + 1))), (wireSize C + (n + 1) ^ 2 + n) :=
          sum_le_sum fun j _ => hsub j
      _ = (r + 1) * (wireSize C + (n + 1) ^ 2 + n) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [card_univ, Fintype.card_fin]
  omega

/-- Input substitution `(x, y) ↦ (x, y + z)` for Hasse differentiation on `SPFormula`. -/
private def addLastVarFormula : Fin (n + 1) → SPFormula K (n + 2) :=
  Fin.lastCases (SPFormula.add ![1, 1] ![.input (Fin.last n).castSucc, .input (Fin.last (n + 1))])
    fun k => .input k.castSucc.castSucc

/-- Input substitution `(x, y) ↦ (x, y + z)` for Hasse differentiation on `SPCircuit`. -/
private def addLastVarCircuit : Fin (n + 1) → SPCircuit K (n + 2) :=
  Fin.lastCases
    (addCircuit ![1, 1] ![inputCircuit (Fin.last n).castSucc, inputCircuit (Fin.last (n + 1))])
    fun k => inputCircuit k.castSucc.castSucc

/-- `j`-th Hasse derivative in the last variable of an `SPFormula`, valid in arbitrary
characteristic via `[z ^ j] F(x, y + z)`. -/
noncomputable def hasseDerivLastNodesFormula (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (F : SPFormula K (n + 1)) : SPFormula K (n + 1) :=
  coeffLastNodesFormula nodes j (SPFormula.substFormula addLastVarFormula F)

/-- `j`-th Hasse derivative in the last variable of an `SPCircuit`, valid in arbitrary
characteristic via `[z ^ j] C(x, y + z)`. -/
noncomputable def hasseDerivLastNodesCircuit (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) : SPCircuit K (n + 1) :=
  coeffLastNodesCircuit nodes j (substCircuit addLastVarCircuit C)

private theorem lastVariableEquiv_aeval_addLast (p : MvPolynomial (Fin (n + 1)) K) (j : ℕ) :
    lastVariableEquiv K n
      ((lastVariableEquiv K (n + 1)
        (aeval (Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
          (fun k => X k.castSucc.castSucc)) p)).coeff j) =
      Polynomial.hasseDeriv j (lastVariableEquiv K n p) := by
  have h : (Polynomial.mapRingHom (lastVariableEquiv K n).toRingHom).comp
      ((lastVariableEquiv K (n + 1)).toRingHom.comp
        (aeval (Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
          (fun k => X k.castSucc.castSucc)) :
          MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 2)) K).toRingHom) =
      (Polynomial.taylorAlgHom (Polynomial.X : Polynomial (MvPolynomial (Fin n) K))).toRingHom.comp
        ((Polynomial.mapRingHom Polynomial.C).comp (lastVariableEquiv K n).toRingHom) :=
    ringHom_ext (fun a => by simp) fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i <;>
        simp [lastVariableEquiv_X_last, lastVariableEquiv_X_castSucc, add_comm]
  have hj := congrArg (fun q => q.coeff j) (RingHom.congr_fun h p)
  simpa only [AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
    RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, Polynomial.taylorAlgHom_apply, Polynomial.taylor_coeff,
    Polynomial.hasseDeriv_map, Polynomial.eval_map, Polynomial.eval₂_C_X] using hj

private theorem degreeOf_last_aeval_addLast_le (p : MvPolynomial (Fin (n + 1)) K) :
    (aeval (Fin.lastCases
      (X (Fin.last n).castSucc + X (Fin.last (n + 1)) : MvPolynomial (Fin (n + 2)) K)
      (fun k => X k.castSucc.castSucc)) p).degreeOf (Fin.last (n + 1)) ≤ p.totalDegree := by
  refine (degreeOf_le_totalDegree _ _).trans (totalDegree_aeval_le (fun i => ?_) p)
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Fin.lastCases_last]
    total_degree
  · rw [Fin.lastCases_castSucc]
    total_degree

private theorem addLastVar_funext {f : Fin (n + 1) → MvPolynomial (Fin (n + 2)) K}
    (hlast : f (Fin.last n) = X (Fin.last n).castSucc + X (Fin.last (n + 1)))
    (hcast : ∀ k : Fin n, f k.castSucc = X k.castSucc.castSucc) :
    f = Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
      (fun k => X k.castSucc.castSucc) := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp [hlast, hcast]

private theorem lastVariableEquiv_hasseDeriv_of_coeff {p : MvPolynomial (Fin (n + 1)) K}
    {q : MvPolynomial (Fin (n + 2)) K} {out : MvPolynomial (Fin (n + 1)) K}
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 2)) K} (j : ℕ)
    (hr : p.totalDegree ≤ r)
    (hq : q = aeval f p)
    (hlast : f (Fin.last n) = X (Fin.last n).castSucc + X (Fin.last (n + 1)))
    (hcast : ∀ k : Fin n, f k.castSucc = X k.castSucc.castSucc)
    (hout : q.degreeOf (Fin.last (n + 1)) ≤ r → out = (lastVariableEquiv K (n + 1) q).coeff j) :
    lastVariableEquiv K n out = Polynomial.hasseDeriv j (lastVariableEquiv K n p) := by
  have hsub : q = aeval (Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
      (fun k => X k.castSucc.castSucc)) p :=
    hq.trans (congrArg (fun g => aeval g p) (addLastVar_funext hlast hcast))
  rw [hout (hsub ▸ (degreeOf_last_aeval_addLast_le _).trans hr), hsub]
  exact lastVariableEquiv_aeval_addLast p j

theorem lastVariableEquiv_hasseDerivLastNodesFormula (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    {F : SPFormula K (n + 1)} (hr : F.polynomial.totalDegree ≤ r) :
    lastVariableEquiv K n (hasseDerivLastNodesFormula nodes j F).polynomial =
      Polynomial.hasseDeriv j (lastVariableEquiv K n F.polynomial) :=
  lastVariableEquiv_hasseDeriv_of_coeff j hr (SPFormula.polynomial_substFormula _ _)
    (by simp [addLastVarFormula, Fin.sum_univ_two]) (fun _ => by simp [addLastVarFormula])
    (fun hdeg => polynomial_coeffLastNodesFormula nodes hdeg j)

theorem lastVariableEquiv_hasseDerivLastNodesCircuit (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    {C : SPCircuit K (n + 1)} (hr : C.polynomial.totalDegree ≤ r) :
    lastVariableEquiv K n (hasseDerivLastNodesCircuit nodes j C).polynomial =
      Polynomial.hasseDeriv j (lastVariableEquiv K n C.polynomial) :=
  lastVariableEquiv_hasseDeriv_of_coeff j hr (polynomial_substCircuit _ _)
    (by simp [addLastVarCircuit, Fin.sum_univ_two]) (fun _ => by simp [addLastVarCircuit])
    (fun hdeg => polynomial_coeffLastNodesCircuit nodes hdeg j)

theorem productDepth_hasseDerivLastNodesFormula_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (F : SPFormula K (n + 1)) :
    (hasseDerivLastNodesFormula nodes j F).productDepth ≤ F.productDepth := by
  refine (productDepth_coeffLastNodesFormula_le _ _ _).trans ?_
  refine (SPFormula.productDepth_substFormula_le (B := 0) (fun i => ?_) F).trans_eq (add_zero _)
  refine Fin.lastCases ?_ (fun _ => by simp [addLastVarFormula]) i
  simp [addLastVarFormula, Fin.forall_fin_two]

theorem nodeCount_hasseDerivLastNodesFormula_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (F : SPFormula K (n + 1)) :
    (hasseDerivLastNodesFormula nodes j F).nodeCount ≤ 3 * (r + 1) * F.nodeCount + 1 := by
  refine (nodeCount_coeffLastNodesFormula_le _ _ _).trans ?_
  have hsub : (SPFormula.substFormula addLastVarFormula F).nodeCount ≤ F.nodeCount * 3 :=
    SPFormula.nodeCount_substFormula_le
      (Fin.lastCases (by simp [addLastVarFormula,
        Fin.sum_univ_two]) fun _ => by simp [addLastVarFormula])
      (by norm_num) F
  nlinarith

theorem productDepth_hasseDerivLastNodesCircuit_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    (hasseDerivLastNodesCircuit nodes j C).productDepth ≤ C.productDepth := by
  refine (productDepth_coeffLastNodesCircuit_le _ _ _).trans ?_
  refine (productDepth_substCircuit_le (B := 0) (fun i => ?_) C).trans_eq (add_zero _)
  refine Fin.lastCases ?_ (fun _ => by simp [addLastVarCircuit]) i
  rw [addLastVarCircuit, Fin.lastCases_last]
  exact productDepth_addCircuit_le _ _ fun a => by fin_cases a <;> simp

theorem depth_hasseDerivLastNodesCircuit_le (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    (hasseDerivLastNodesCircuit nodes j C).depth ≤ C.depth + 3 := by
  refine (depth_coeffLastNodesCircuit_le _ _ _).trans ?_
  have hsub : (substCircuit addLastVarCircuit C).depth ≤ C.depth + 1 := by
    refine depth_substCircuit_le (fun i => ?_) C
    refine Fin.lastCases ?_ (fun _ => by simp [addLastVarCircuit, depth_inputCircuit]) i
    rw [addLastVarCircuit, Fin.lastCases_last]
    exact depth_addCircuit_le _ _ fun a => by
      fin_cases a <;> simp [depth_inputCircuit]
  omega

/-- Subset degree of a monomial `s : Fin n →₀ ℕ` on a subset of variables `S`. -/
@[expose] def subsetDegree (S : Finset (Fin n)) (s : Fin n →₀ ℕ) : ℕ :=
  ∑ i ∈ S, s i

@[simp] theorem subsetDegree_univ (s : Fin n →₀ ℕ) : subsetDegree univ s = s.degree := by
  rw [subsetDegree, Finsupp.degree_apply]
  exact (sum_subset (subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi).symm

/-- Homogeneous component of `p` of total degree `k` in the variable subset `S`. -/
private noncomputable def subsetHomog (S : Finset (Fin n)) (k : ℕ)
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ s ∈ p.support with subsetDegree S s = k, monomial s (p.coeff s)

/-- Truncation of `p` to monomials of degree at most `d` in the variable subset `S`. -/
noncomputable def subsetLowPart (S : Finset (Fin n)) (d : ℕ)
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ k ∈ range (d + 1), subsetHomog S k p

private theorem coeff_subsetHomog (S : Finset (Fin n)) (k : ℕ) (p : MvPolynomial (Fin n) K)
    (s : Fin n →₀ ℕ) :
    (subsetHomog S k p).coeff s = if subsetDegree S s = k then p.coeff s else 0 := by
  classical
  rw [subsetHomog, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with hk
  · by_cases hs : s ∈ p.support
    · rw [sum_eq_single s]
      · simp
      · intro b _ hbs
        exact ite_eq_right hbs
      · intro hnot
        exact False.elim (hnot (mem_filter.2 ⟨hs, hk⟩))
    · rw [notMem_support_iff.1 hs, sum_eq_zero]
      intro b hb
      rcases eq_or_ne b s with rfl | hbs
      · exact False.elim (hs (mem_filter.1 hb).1)
      · exact ite_eq_right hbs
  · refine sum_eq_zero fun b hb => ite_eq_right ?_
    rintro rfl
    exact hk (mem_filter.1 hb).2

theorem coeff_subsetLowPart (S : Finset (Fin n)) (d : ℕ) (p : MvPolynomial (Fin n) K)
    (s : Fin n →₀ ℕ) :
    (subsetLowPart S d p).coeff s = if subsetDegree S s ≤ d then p.coeff s else 0 := by
  rw [subsetLowPart, coeff_sum]
  simp only [coeff_subsetHomog]
  split_ifs with hd
  · rw [sum_eq_single (subsetDegree S s)]
    · simp
    · intro k _ hne
      exact ite_eq_right hne.symm
    · intro hnot
      exact False.elim (hnot (mem_range_succ_iff.2 hd))
  · refine sum_eq_zero fun k hk => ite_eq_right ?_
    intro heq
    exact hd (heq ▸ mem_range_succ_iff.1 hk)

theorem subsetLowPart_univ (d : ℕ) (p : MvPolynomial (Fin n) K) :
    subsetLowPart univ d p = truncateTotalDegree d p := by
  ext s
  rw [coeff_subsetLowPart, coeff_truncateTotalDegree, subsetDegree_univ]

/-- Extract the sum of `S`-homogeneous components of degree at most `d` from an `SPFormula` of
`S`-degree at most `r`. -/
noncomputable def subsetLowPartNodesFormula (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (F : SPFormula K n) : SPFormula K n :=
  SPFormula.sumOn univ
    (fun j : Fin (r + 1) =>
      ∑ i ∈ range (d + 1), (Lagrange.basis univ nodes j).coeff i) fun j =>
      SPFormula.substFormula
        (SPFormula.affineInput id (fun k => if k ∈ S then nodes j else 1) 0) F

/-- Extract the sum of `S`-homogeneous components of degree at most `d` from an `SPCircuit` of
`S`-degree at most `r`. -/
noncomputable def subsetLowPartNodesCircuit (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) : SPCircuit K n :=
  sumOnCircuit univ
    (fun j : Fin (r + 1) =>
      ∑ i ∈ range (d + 1), (Lagrange.basis univ nodes j).coeff i) fun j =>
      substCircuit (affineInputCircuit id (fun k => if k ∈ S then nodes j else 1) 0) C

private theorem aeval_scaleSubset_eq_sum {S : Finset (Fin n)} {p : MvPolynomial (Fin n) K}
    (hr : ∀ s ∈ p.support, subsetDegree S s ≤ r) (c : K) :
    aeval (fun k => C (if k ∈ S then c else 1) * X k) p =
      ∑ i ∈ range (r + 1), C c ^ i * subsetHomog S i p := by
  have hmon (s : Fin n →₀ ℕ) :
      aeval (fun k => C (if k ∈ S then c else 1) * X k) (monomial s (p.coeff s)) =
        C c ^ subsetDegree S s * monomial s (p.coeff s) := by
    rw [aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod, Finsupp.prod]
    simp only [mul_pow, prod_mul_distrib]
    have hcprod :
        (∏ x ∈ s.support, (C (if x ∈ S then c else 1) : MvPolynomial (Fin n) K) ^ s x) =
          (C c : MvPolynomial (Fin n) K) ^ subsetDegree S s := by
      rw [prod_subset (subset_univ _) fun x _ hx => by
          rw [Finsupp.notMem_support_iff.1 hx, pow_zero],
        ← prod_subset (subset_univ S) (fun x _ hx => by simp [hx]),
        subsetDegree, ← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun x hx => by simp [hx]
    rw [hcprod]
    ring
  calc aeval (fun k => C (if k ∈ S then c else 1) * X k) p
      = ∑ s ∈ p.support, C c ^ subsetDegree S s * monomial s (p.coeff s) := by
          conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
          exact sum_congr rfl fun s _ => hmon s
    _ = ∑ i ∈ range (r + 1), C c ^ i * subsetHomog S i p := by
          rw [← sum_fiberwise_of_maps_to (fun s hs => mem_range_succ_iff.2 (hr s hs))]
          refine sum_congr rfl fun i _ => ?_
          rw [subsetHomog, mul_sum]
          exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]

private theorem interp_scaleSubset (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    {p : MvPolynomial (Fin n) K} (hr : ∀ s ∈ p.support, subsetDegree S s ≤ r) (i : ℕ) :
    ∑ j : Fin (r + 1), C ((Lagrange.basis univ nodes j).coeff i) *
      aeval (fun k => C (if k ∈ S then nodes j else 1) * X k) p = subsetHomog S i p := by
  let Q : Polynomial (MvPolynomial (Fin n) K) :=
    ∑ k ∈ range (r + 1), Polynomial.C (subsetHomog S k p) * Polynomial.X ^ k
  have hQdeg : Q.natDegree < #(univ : Finset (Fin (r + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _
      fun _ hk => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_range_succ_iff.1 hk))
  have hQcoeff : Q.coeff i = subsetHomog S i p := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · symm
      ext s
      change (subsetHomog S i p).coeff s = 0
      rw [coeff_subsetHomog]
      split_ifs with hs
      · by_cases hmem : s ∈ p.support
        · have := hr s hmem
          omega
        · exact notMem_support_iff.1 hmem
      · rfl
  have hQeval (c : K) : Q.eval (C c) =
      aeval (fun k => C (if k ∈ S then c else 1) * X k) p := by
    rw [aeval_scaleSubset_eq_sum hr c, Polynomial.eval_finsetSum]
    exact sum_congr rfl fun k _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rw [← hQcoeff, Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hQdeg i]
  refine sum_congr rfl fun j _ => ?_
  rw [algebraMap_eq, hQeval, smul_eq_C_mul]

theorem polynomial_subsetLowPartNodesFormula (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    {F : SPFormula K n} (hr : ∀ s ∈ F.polynomial.support, subsetDegree S s ≤ r) (d : ℕ) :
    (subsetLowPartNodesFormula nodes S d F).polynomial = subsetLowPart S d F.polynomial := by
  rw [subsetLowPartNodesFormula, SPFormula.polynomial_sumOn, subsetLowPart]
  simp_rw [← interp_scaleSubset nodes S hr]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [map_sum, sum_mul, SPFormula.polynomial_substFormula, SPFormula.polynomial_affineInput]

theorem polynomial_subsetLowPartNodesCircuit (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    {C : SPCircuit K n} (hr : ∀ s ∈ C.polynomial.support, subsetDegree S s ≤ r) (d : ℕ) :
    (subsetLowPartNodesCircuit nodes S d C).polynomial = subsetLowPart S d C.polynomial := by
  rw [subsetLowPartNodesCircuit, polynomial_sumOnCircuit, subsetLowPart]
  simp_rw [← interp_scaleSubset nodes S hr]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [map_sum, sum_mul, polynomial_substCircuit, polynomial_affineInputCircuit]

theorem productDepth_subsetLowPartNodesFormula_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (F : SPFormula K n) :
    (subsetLowPartNodesFormula nodes S d F).productDepth ≤ F.productDepth := by
  exact SPFormula.productDepth_sumOn_le _ fun _ _ =>
    SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (SPFormula.productDepth_affineInput _ _ _ k).le) F

theorem nodeCount_subsetLowPartNodesFormula_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (F : SPFormula K n) :
    (subsetLowPartNodesFormula nodes S d F).nodeCount ≤ 3 * (r + 1) * F.nodeCount + 1 := by
  rw [subsetLowPartNodesFormula, SPFormula.nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun j _ => SPFormula.nodeCount_substFormula_le (S := 3)
    (fun k => (SPFormula.nodeCount_affineInput _ _ _ k).le) (by norm_num) F).trans_eq ?_) 1
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem productDepth_subsetLowPartNodesCircuit_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) :
    (subsetLowPartNodesCircuit nodes S d C).productDepth ≤ C.productDepth := by
  exact productDepth_sumOnCircuit_le _ fun _ _ =>
    (productDepth_substCircuit_le (B := 0)
      (fun k => (productDepth_affineInputCircuit _ _ _ k).le) C).trans_eq (add_zero _)

theorem depth_subsetLowPartNodesCircuit_le (nodes : Fin (r + 1) ↪ K) (S : Finset (Fin n))
    (d : ℕ) (C : SPCircuit K n) :
    (subsetLowPartNodesCircuit nodes S d C).depth ≤ C.depth + 3 := by
  exact (depth_sumOnCircuit_le _ fun _ _ =>
    depth_substCircuit_le (fun k => depth_affineInputCircuit_le _ _ _ k) C).trans (by omega)

end GeneralInterpolation

/-! ### Scalar-node univariate interpolation on fixed variable sets -/

section ScalarInterpolation

variable {F : Type*} [Field F] {N D : ℕ}

/-- Interpolate the `i`-th coefficient of a univariate polynomial over `MvPolynomial (Fin N) F`
from `SPFormula`s computing its values at `D + 1` distinct scalars `nodes : Fin (D + 1) ↪ F`. -/
noncomputable def interpScalarFormula (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    (evalAt : F → SPFormula F N) : SPFormula F N :=
  SPFormula.sumOn univ (fun j : Fin (D + 1) => (Lagrange.basis univ nodes j).coeff i)
    fun j => evalAt (nodes j)

/-- Interpolate the `i`-th coefficient of a univariate polynomial over `MvPolynomial (Fin N) F`
from `SPCircuit`s computing its values at `D + 1` distinct scalars `nodes : Fin (D + 1) ↪ F`. -/
noncomputable def interpScalarCircuit (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    (evalAt : F → SPCircuit F N) : SPCircuit F N :=
  sumOnCircuit univ (fun j : Fin (D + 1) => (Lagrange.basis univ nodes j).coeff i)
    fun j => evalAt (nodes j)

theorem polynomial_interpScalarFormula (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    {evalAt : F → SPFormula F N} {Q : Polynomial (MvPolynomial (Fin N) F)}
    (hQdeg : Q.natDegree ≤ D) (heval : ∀ c : F, (evalAt c).polynomial = Q.eval (C c)) :
    (interpScalarFormula nodes i evalAt).polynomial = Q.coeff i := by
  have hlt : Q.natDegree < #(univ : Finset (Fin (D + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le hQdeg
  rw [interpScalarFormula, SPFormula.polynomial_sumOn,
    Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hlt i]
  refine sum_congr rfl fun j _ => ?_
  rw [heval, smul_eq_C_mul, algebraMap_eq]

theorem polynomial_interpScalarCircuit (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    {evalAt : F → SPCircuit F N} {Q : Polynomial (MvPolynomial (Fin N) F)}
    (hQdeg : Q.natDegree ≤ D) (heval : ∀ c : F, (evalAt c).polynomial = Q.eval (C c)) :
    (interpScalarCircuit nodes i evalAt).polynomial = Q.coeff i := by
  have hlt : Q.natDegree < #(univ : Finset (Fin (D + 1))) := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le hQdeg
  rw [interpScalarCircuit, polynomial_sumOnCircuit,
    Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hlt i]
  refine sum_congr rfl fun j _ => ?_
  rw [heval, smul_eq_C_mul, algebraMap_eq]

theorem productDepth_interpScalarFormula_le (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    {evalAt : F → SPFormula F N} {Δ : ℕ} (hΔ : ∀ c : F, (evalAt c).productDepth ≤ Δ) :
    (interpScalarFormula nodes i evalAt).productDepth ≤ Δ := by
  exact SPFormula.productDepth_sumOn_le _ fun j _ => hΔ (nodes j)

theorem nodeCount_interpScalarFormula_le (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    {evalAt : F → SPFormula F N} {S : ℕ} (hS : ∀ c : F, (evalAt c).nodeCount ≤ S) :
    (interpScalarFormula nodes i evalAt).nodeCount ≤ (D + 1) * S + 1 := by
  rw [interpScalarFormula, SPFormula.nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun j _ => hS (nodes j)).trans_eq ?_) 1
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem productDepth_interpScalarCircuit_le (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    {evalAt : F → SPCircuit F N} {Δ : ℕ} (hΔ : ∀ c : F, (evalAt c).productDepth ≤ Δ) :
    (interpScalarCircuit nodes i evalAt).productDepth ≤ Δ := by
  exact productDepth_sumOnCircuit_le _ fun j _ => hΔ (nodes j)

theorem depth_interpScalarCircuit_le (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    {evalAt : F → SPCircuit F N} {B : ℕ} (hB : ∀ c : F, (evalAt c).depth ≤ B) :
    (interpScalarCircuit nodes i evalAt).depth ≤ B + 1 := by
  exact depth_sumOnCircuit_le _ fun j _ => hB (nodes j)

theorem wireSize_interpScalarCircuit_le (nodes : Fin (D + 1) ↪ F) (i : ℕ)
    {evalAt : F → SPCircuit F N} {S : ℕ} (hS : ∀ c : F, wireSize (evalAt c) ≤ S) :
    wireSize (interpScalarCircuit nodes i evalAt) ≤ (D + 1) * S + (D + 1) + N + 1 := by
  refine (wireSize_sumOnCircuit_le _ _ _).trans ?_
  have hsum : ∑ j ∈ (univ : Finset (Fin (D + 1))), wireSize (evalAt (nodes j)) ≤ (D + 1) * S := by
    calc _ ≤ ∑ _j ∈ (univ : Finset (Fin (D + 1))), S := sum_le_sum fun j _ => hS (nodes j)
      _ = (D + 1) * S := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [card_univ, Fintype.card_fin]
  omega

end ScalarInterpolation

section ExtraBounds

variable {K : Type*} {n r : ℕ}

theorem depth_sumOnFormula_le {ι : Type*} {s : Finset ι} (c : ι → K)
    {G : ι → SPFormula K n} {D : ℕ} (hG : ∀ i ∈ s, (G i).depth ≤ D) :
    (SPFormula.sumOn s c G).depth ≤ D + 1 := by
  rw [SPFormula.sumOn, Formula.depth_gate]
  exact Nat.add_le_add_right (Finset.sup_le fun j _ => hG _ (s.equivFin.symm j).property) 1

theorem depth_prodOnFormula_le {ι : Type*} {s : Finset ι}
    {G : ι → SPFormula K n} {D : ℕ} (hG : ∀ i ∈ s, (G i).depth ≤ D) :
    (SPFormula.prodOn s G).depth ≤ D + 1 := by
  rw [SPFormula.prodOn, Formula.depth_gate]
  exact Nat.add_le_add_right (Finset.sup_le fun j _ => hG _ (s.equivFin.symm j).property) 1

theorem depth_interpScalarFormula_le {F : Type*} [Field F] {N D B : ℕ}
    (nodes : Fin (D + 1) ↪ F) (i : ℕ) {evalAt : F → SPFormula F N}
    (hB : ∀ c : F, (evalAt c).depth ≤ B) :
    (interpScalarFormula nodes i evalAt).depth ≤ B + 1 := by
  exact depth_sumOnFormula_le _ fun j _ => hB (nodes j)

theorem wireSize_hasseDerivLastNodesCircuit_le [Field K] (nodes : Fin (r + 1) ↪ K) (j : ℕ)
    (C : SPCircuit K (n + 1)) :
    wireSize (hasseDerivLastNodesCircuit nodes j C) ≤
      (r + 1) * (wireSize C + 6 * (n + 2) ^ 2) + (r + 1) + n + 2 := by
  refine (wireSize_coeffLastNodesCircuit_le nodes j _).trans ?_
  have hsub : wireSize (substCircuit addLastVarCircuit C) ≤
      wireSize C + 4 * (n + 2) ^ 2 := by
    refine (wireSize_substCircuit_le _ C).trans ?_
    have hadd : ∑ k : Fin (n + 1), wireSize (addLastVarCircuit (K := K) k) ≤
        (n + 1) * (3 * n + 9) := by
      calc ∑ k : Fin (n + 1), wireSize (addLastVarCircuit (K := K) k)
          ≤ ∑ _k : Fin (n + 1), (3 * n + 9) := by
            refine sum_le_sum fun k _ => ?_
            refine Fin.lastCases ?_ (fun i => ?_) k
            · rw [addLastVarCircuit, Fin.lastCases_last]
              refine (wireSize_addCircuit_le _ _).trans ?_
              simp [Fin.sum_univ_two, wireSize_inputCircuit]
              omega
            · simp [addLastVarCircuit, wireSize_inputCircuit]
              omega
        _ = (n + 1) * (3 * n + 9) := by rw [sum_const, card_fin, smul_eq_mul]
    nlinarith
  have hstep : wireSize (substCircuit addLastVarCircuit C) + (n + 1 + 1) ^ 2 + (n + 1) ≤
      wireSize C + 6 * (n + 2) ^ 2 := by nlinarith
  have hmul := Nat.mul_le_mul_left (r + 1) hstep
  omega

theorem wireSize_subsetLowPartNodesCircuit_le [Field K] (nodes : Fin (r + 1) ↪ K)
    (S : Finset (Fin n)) (d : ℕ) (C : SPCircuit K n) :
    wireSize (subsetLowPartNodesCircuit nodes S d C) ≤
      (r + 1) * (wireSize C + 4 * (n + 1) ^ 2) + (r + 1) + n + 1 := by
  refine (wireSize_sumOnCircuit_le _ _ _).trans ?_
  have hsub : ∀ j : Fin (r + 1),
      wireSize (substCircuit
        (affineInputCircuit id (fun k => if k ∈ S then nodes j else 1) 0) C) ≤
        wireSize C + 4 * (n + 1) ^ 2 := by
    intro j
    refine (wireSize_substCircuit_le _ C).trans ?_
    have haff : ∑ k : Fin n,
        wireSize (affineInputCircuit id (fun k => if k ∈ S then nodes j else 1) (0 : Fin n → K) k) ≤
          n * (3 * n + 4) := by
      calc _ ≤ ∑ _k : Fin n, (3 * n + 4) :=
            sum_le_sum fun k _ => wireSize_affineInputCircuit_le _ _ _ k
        _ = n * (3 * n + 4) := by rw [sum_const, card_fin, smul_eq_mul]
    nlinarith
  have hsum : ∑ j ∈ (univ : Finset (Fin (r + 1))),
      wireSize (substCircuit
        (affineInputCircuit id (fun k => if k ∈ S then nodes j else 1) 0) C) ≤
        (r + 1) * (wireSize C + 4 * (n + 1) ^ 2) := by
    calc _ ≤ ∑ _j ∈ (univ : Finset (Fin (r + 1))), (wireSize C + 4 * (n + 1) ^ 2) :=
          sum_le_sum fun j _ => hsub j
      _ = (r + 1) * (wireSize C + 4 * (n + 1) ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [card_univ, Fintype.card_fin]
  omega

end ExtraBounds

/-- Concrete non-vacuity checks for `CharZeroOrGt` in characteristic `0` (`ℚ`) and large prime
characteristic (`101 > 100`), plus the `SPCircuit` degree bound on `x_0 * x_1`. -/
private example (N : ℕ) : CharZeroOrGt ℚ N := CharZeroOrGt.of_charZero ℚ N

private example (F : Type*) [Field F] [CharP F 101] : CharZeroOrGt F 100 :=
  Or.inr (by rw [ringChar.eq F 101]; omega)

private example :
    let C : SPCircuit ℚ 2 := mulCircuit ![inputCircuit 0, inputCircuit 1]
    C.polynomial = X 0 * X 1 ∧ C.polynomial.totalDegree ≤ wireSize C ^ C.productDepth :=
  ⟨by simp [Fin.prod_univ_two], totalDegree_polynomial_le_wireSize_pow_productDepth _⟩

end Cslib.Circuits.Arithmetic
