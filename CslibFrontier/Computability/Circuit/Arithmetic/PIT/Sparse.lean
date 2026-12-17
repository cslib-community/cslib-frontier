/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.SparseGenerator
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPiEncoding
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic sparse polynomial identity testing over `ℚ`

This module combines the Klivans–Spielman sparse hitting-set generator
(`Cslib.Circuits.Arithmetic.genSparsePitHittingSet` from
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/SparseGenerator.lean`) with exact
polynomial-time rational evaluation (`SigmaPiEncoding.lean`)
to establish deterministic `PromiseP` and `P` membership results for sparse PIT over `ℚ`
([KlivansSpielman2001]).

## Main definitions and scope

* `Cslib.Circuits.Arithmetic.SparseFormulaPITPromise`: promise problem for arbitrary-depth
  unbounded-fan-in rational formulas `F : Σ n, SPFormula ℚ n` paired with a **unary** sparsity
  bound `s` (`encProd encRatSPFormula encUnary`), distinguishing `F.2.polynomial = 0` from
  nonzero `s`-sparse polynomials (`F.2.polynomial.support.card ≤ s ∧ F.2.polynomial ≠ 0`).
  No depth cap is needed because `SPFormula.totalDegree_polynomial_le_nodeCount` bounds degree by
  formula size and `computableInPolyTime_evalSPFormula` evaluates formulas of arbitrary depth in
  polynomial time. Unary `s` is required because the hitting set has cardinality `poly(n, d, s)`.
* `Cslib.Circuits.Arithmetic.SparseFixedFormulaPITPromise`: fixed-sparsity `s` formula PIT under
  `encRatSPFormula`.
* `Cslib.Circuits.Arithmetic.SparseBoundedProductDepthCircuitPITPromise`: promise problem for
  single-output unbounded-fan-in rational DAG circuits (`SPCircuit ℚ`) of product-depth at most a
  constant `Δ` (without `SPCircuit.IsSimple`), using `C.2.wireSize ^ Δ` (bounded by
  `(encRatSPCircuit C).length ^ Δ`) and `evalSPCircuitBounded Δ`.
* `Cslib.Circuits.Arithmetic.SPFormula.monomialBound`,
  `Cslib.Circuits.Arithmetic.MonomialBoundedFormulaPIT`: unpromised decision problem in `P` for
  formulas whose syntactic expansion bound `F.monomialBound` is at most `F.nodeCount ^ k` (for any
  fixed `k : ℕ`, covering `ΣΠ` and bounded-product-fanin `ΣΠ^{[k]}Σ` formulas).

## Main results

* `Cslib.Circuits.Arithmetic.sparseFormulaPITPromise_mem_PromiseP`:
  `SparseFormulaPITPromise ∈ PromiseP (encProd encRatSPFormula encUnary)`.
* `Cslib.Circuits.Arithmetic.sparseFixedFormulaPITPromise_mem_PromiseP`:
  `SparseFixedFormulaPITPromise s ∈ PromiseP encRatSPFormula`.
* `Cslib.Circuits.Arithmetic.sparseBoundedProductDepthCircuitPITPromise_mem_PromiseP`:
  `SparseBoundedProductDepthCircuitPITPromise Δ ∈ PromiseP (encProd encRatSPCircuit encUnary)`.
* `Cslib.Circuits.Arithmetic.monomialBoundedFormulaPIT_mem_P`:
  `MonomialBoundedFormulaPIT k ∈ Complexity.P encRatSPFormula`.

## References

* [A. R. Klivans and D. Spielman, *Randomness efficient identity testing of multivariate
  polynomials*][KlivansSpielman2001]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM Cslib.Complexity MvPolynomial

/-! ### Sparse `SPFormula` PIT in `PromiseP` -/

/-- **Sparse formula Polynomial Identity Testing** over `ℚ`: pairs `(F, s)` of an arbitrary-depth
rational formula `F` and a unary sparsity bound `s`, with `yes`-instances `F.2.polynomial = 0`
and `no`-instances `F.2.polynomial.support.card ≤ s ∧ F.2.polynomial ≠ 0`. -/
@[expose] def SparseFormulaPITPromise : PromiseProblem ((Σ n, SPFormula ℚ n) × ℕ) where
  yes := {p | let (F, _) := p; F.2.polynomial = 0}
  no := {p | let (F, s) := p; F.2.polynomial.support.card ≤ s ∧ F.2.polynomial ≠ 0}
  disjoint := Set.disjoint_left.2 fun _ hy hn => hn.2 hy

/-- Fixed-sparsity `s` rational formula PIT as a promise problem under `encRatSPFormula`. -/
@[expose] def SparseFixedFormulaPITPromise (s : ℕ) : PromiseProblem (Σ n, SPFormula ℚ n) where
  yes := {F | F.2.polynomial = 0}
  no := {F | F.2.polynomial.support.card ≤ s ∧ F.2.polynomial ≠ 0}
  disjoint := Set.disjoint_left.2 fun _ hy hn => hn.2 hy

private def decideSparseFormulaPIT (F : Σ n, SPFormula ℚ n) (s : ℕ) : Bool :=
  (genSparsePitHittingSet F.1 F.2.nodeCount s).all fun pt =>
    decide (F.2.eval (sigmaPiInterpretation ℚ) (fun i => (pt.getD i.val 0 : ℚ)) = 0)

@[local fun_prop]
private theorem computableInPolyTime_spFormula_arity {α : Type} {encIn : α ↪ List Bool}
    {F : α → Σ n, SPFormula ℚ n} (hF : ComputableInPolyTime F encIn encRatSPFormula) :
    ComputableInPolyTime (fun a => (F a).1) encIn encUnary := by
  have harity : ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => F.1)
      encRatSPFormula encUnary := by
    unfold encRatSPFormula
    exact (ComputableInPolyTime.sigmaView encUnary (encList encRatSPToken)
      (fun _ (F : SPFormula ℚ _) => F.toRPN) fun _ _ => rfl).fst'
  exact harity.comp hF

@[local fun_prop]
private theorem computableInPolyTime_spFormula_nodeCount' {α : Type} {encIn : α ↪ List Bool}
    {F : α → Σ n, SPFormula ℚ n} (hF : ComputableInPolyTime F encIn encRatSPFormula) :
    ComputableInPolyTime (fun a => (F a).2.nodeCount) encIn encUnary :=
  computableInPolyTime_spFormula_nodeCount.comp hF

@[local fun_prop]
private theorem computableInPolyTime_genSparsePitHittingSet_comp {α : Type}
    {encIn : α ↪ List Bool} {n d s : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun a => genSparsePitHittingSet (n a) (d a) (s a))
      encIn encNatPointList := by
  have hp : ComputableInPolyTime (fun a => (n a, d a, s a)) encIn encSparseParams := by
    polytime
  exact computableInPolyTime_genSparsePitHittingSet.comp hp

@[local fun_prop]
private theorem computableInPolyTime_decideSparseFormulaPIT :
    ComputableInPolyTime
      (fun p : (Σ n, SPFormula ℚ n) × ℕ => decideSparseFormulaPIT p.1 p.2)
      (encProd encRatSPFormula encUnary) encBool := by
  have hpts : ComputableInPolyTime
      (fun p : (Σ n, SPFormula ℚ n) × ℕ => genSparsePitHittingSet p.1.1 p.1.2.nodeCount p.2)
      (encProd encRatSPFormula encUnary) encNatPointList := by
    polytime
  have heval : ComputableInPolyTime
      (fun q : ((Σ n, SPFormula ℚ n) × ℕ) × List ℕ =>
        decide (q.1.1.2.eval (sigmaPiInterpretation ℚ) (fun i => (q.2.getD i.val 0 : ℚ)) = 0))
      (encProd (encProd encRatSPFormula encUnary) (encList encNat)) encBool := by
    have harg : ComputableInPolyTime
        (fun q : ((Σ n, SPFormula ℚ n) × ℕ) × List ℕ => (q.1.1, q.2))
        (encProd (encProd encRatSPFormula encUnary) (encList encNat)) encRatSPFormulaInput := by
      polytime
    exact ComputableInPolyTime.rat_isZero' (computableInPolyTime_evalSPFormula.comp harg)
  exact (ComputableInPolyTime.allWithInput hpts heval).of_enc_eq fun _ => rfl

private theorem decideSparseFormulaPIT_solvedBy_yes {F : Σ n, SPFormula ℚ n} {s : ℕ}
    (h0 : F.2.polynomial = 0) : decideSparseFormulaPIT F s = true := by
  simp only [decideSparseFormulaPIT, List.all_eq_true, decide_eq_true_eq]
  intro pt _
  rw [← SPFormula.eval_polynomial, h0, map_zero]

private theorem decideSparseFormulaPIT_solvedBy_no {F : Σ n, SPFormula ℚ n} {s : ℕ}
    (hsp : F.2.polynomial.support.card ≤ s) (hne : F.2.polynomial ≠ 0) :
    decideSparseFormulaPIT F s = false := by
  obtain ⟨pt, hpt, -, heval⟩ := exists_mem_genSparsePitHittingSet_eval_ne_zero
    (SPFormula.totalDegree_polynomial_le_nodeCount F.2) hsp hne
  simp only [decideSparseFormulaPIT, Bool.eq_false_iff, ne_eq, List.all_eq_true,
    decide_eq_true_eq, not_forall]
  refine ⟨pt, hpt, ?_⟩
  rw [← SPFormula.eval_polynomial]
  exact heval

/-- **Sparse `SPFormula` PIT over `ℚ` lies in `PromiseP`:** arbitrary-depth rational formulas
paired with unary sparsity bounds are identity-tested in deterministic polynomial time. -/
theorem sparseFormulaPITPromise_mem_PromiseP :
    SparseFormulaPITPromise ∈ PromiseP (encProd encRatSPFormula encUnary) :=
  mem_PromiseP_iff.mpr ⟨_, computableInPolyTime_decideSparseFormulaPIT,
    fun _ hp => decideSparseFormulaPIT_solvedBy_yes hp,
    fun _ hp => decideSparseFormulaPIT_solvedBy_no hp.1 hp.2⟩

/-- For every fixed sparsity bound `s : ℕ`, `SparseFixedFormulaPITPromise s ∈ PromiseP
encRatSPFormula`. -/
theorem sparseFixedFormulaPITPromise_mem_PromiseP (s : ℕ) :
    SparseFixedFormulaPITPromise s ∈ PromiseP encRatSPFormula := by
  refine mem_PromiseP_iff.mpr ⟨fun F => decideSparseFormulaPIT F s, ?_,
    fun _ hp => decideSparseFormulaPIT_solvedBy_yes hp,
    fun _ hp => decideSparseFormulaPIT_solvedBy_no hp.1 hp.2⟩
  exact computableInPolyTime_decideSparseFormulaPIT.comp
    (ComputableInPolyTime.id'.prod (.const s))

/-! ### Sparse bounded-product-depth `SPCircuit` PIT in `PromiseP` -/

/-- **Sparse bounded-product-depth circuit PIT** over `ℚ`: pairs `(C, s)` of a single-output
unbounded-fan-in circuit `C` of product-depth at most `Δ` (with arbitrary gate multiplicity) and
a unary sparsity bound `s`. -/
@[expose] def SparseBoundedProductDepthCircuitPITPromise (Δ : ℕ) :
    PromiseProblem ((Σ n, SPCircuit ℚ n) × ℕ) where
  yes := {p | let (C, _) := p; C.2.productDepth ≤ Δ ∧ C.2.polynomial = 0}
  no := {p | let (C, s) := p;
    C.2.productDepth ≤ Δ ∧ C.2.polynomial.support.card ≤ s ∧ C.2.polynomial ≠ 0}
  disjoint := Set.disjoint_left.2 fun _ hy hn => hn.2.2 hy.2

private theorem wireCount_eq_sum_map_code {n : ℕ} (C : SPCircuit ℚ n) :
    C.wireCount = (C.code.1.map fun g => g.2.length).sum := by
  unfold SPCircuit.wireCount Circuit.code
  rw [Program.code_eq_ofFn_lines, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Line.code]

private theorem sum_length_snd_add_length_le_encList {Op : Type} (encOp : Op ↪ List Bool)
    (gates : List (Op × List ℕ)) :
    gates.length + (gates.map fun g => g.2.length).sum ≤
      (encList (Circuit.encGate encOp) gates).length := by
  induction gates with
  | nil => simp
  | cons g rest ih =>
    have hw : g.2.length ≤ (encList encNat g.2).length :=
      SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2
    have hgate : (encList encNat g.2).length ≤ (Circuit.encGate encOp g).length := by
      enc_len [Circuit.encGate]
    have hcons : (Circuit.encGate encOp g).length + 1 +
        (encList (Circuit.encGate encOp) rest).length ≤
        (encList (Circuit.encGate encOp) (g :: rest)).length := by
      enc_len
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem wireSize_le_length_encRatSPCircuit (C : Σ n, SPCircuit ℚ n) :
    C.2.wireSize ≤ (encRatSPCircuit C).length := by
  rcases C with ⟨n, C⟩
  rw [SPCircuit.wireSize, wireCount_eq_sum_map_code, ← Circuit.length_code_fst C]
  have h1 := sum_length_snd_add_length_le_encList (SigmaPiOp.encoding encRat) C.code.1
  have h2 : n ≤ (encUnary n).length := by enc_len
  have h3 : (encUnary n).length + (encList (Circuit.encGate (SigmaPiOp.encoding encRat))
      C.code.1).length ≤ (encRatSPCircuit ⟨n, C⟩).length := by
    rw [encRatSPCircuit, Circuit.encCircuit_apply]
    enc_len [Circuit.encCode]
  dsimp only at *
  omega

@[local fun_prop]
private theorem unary_pow_const {α : Type} {encIn : α ↪ List Bool} (Δ : ℕ)
    {x : α → ℕ} (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => x a ^ Δ) encIn encUnary := by
  induction Δ with
  | zero =>
    simp only [pow_zero]
    polytime
  | succ k ih =>
    simp only [pow_succ]
    polytime

private def decideSparseCircuitPIT (Δ : ℕ) (C : Σ n, SPCircuit ℚ n) (s : ℕ) : Bool :=
  decide (C.2.productDepth ≤ Δ) &&
    (genSparsePitHittingSet C.1 ((encRatSPCircuit C).length ^ Δ) s).all fun pt =>
      decide (evalSPCircuitBounded Δ C pt = 0)

@[local fun_prop]
private theorem computableInPolyTime_spCircuit_arity {α : Type} {encIn : α ↪ List Bool}
    {C : α → Σ n, SPCircuit ℚ n} (hC : ComputableInPolyTime C encIn encRatSPCircuit) :
    ComputableInPolyTime (fun a => (C a).1) encIn encUnary :=
  (Circuit.computableInPolyTime_arity_code (σ := sigmaPiSignature ℚ)
    (SigmaPiOp.encoding encRat) 1).fst'.comp hC

@[local fun_prop]
private theorem computableInPolyTime_encRatSPCircuit_length {α : Type} {encIn : α ↪ List Bool}
    {C : α → Σ n, SPCircuit ℚ n} (hC : ComputableInPolyTime C encIn encRatSPCircuit) :
    ComputableInPolyTime (fun a => (encRatSPCircuit (C a)).length) encIn encUnary :=
  (ComputableInPolyTime.encoding_length encRatSPCircuit).comp hC

@[local fun_prop]
private theorem computableInPolyTime_spCircuit_productDepth' {α : Type} {encIn : α ↪ List Bool}
    {C : α → Σ n, SPCircuit ℚ n} (hC : ComputableInPolyTime C encIn encRatSPCircuit) :
    ComputableInPolyTime (fun a => (C a).2.productDepth) encIn encUnary :=
  computableInPolyTime_spCircuit_productDepth.comp hC

private theorem computableInPolyTime_decideSparseCircuitPIT (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : (Σ n, SPCircuit ℚ n) × ℕ => decideSparseCircuitPIT Δ p.1 p.2)
      (encProd encRatSPCircuit encUnary) encBool := by
  have hpd : ComputableInPolyTime
      (fun p : (Σ n, SPCircuit ℚ n) × ℕ => decide (p.1.2.productDepth ≤ Δ))
      (encProd encRatSPCircuit encUnary) encBool := by
    have hpair : ComputableInPolyTime
        (fun p : (Σ n, SPCircuit ℚ n) × ℕ => (p.1.2.productDepth, Δ))
        (encProd encRatSPCircuit encUnary) (encProd encUnary encUnary) := by
      polytime
    exact ComputableInPolyTime.unary_le.comp hpair
  have hpts : ComputableInPolyTime
      (fun p : (Σ n, SPCircuit ℚ n) × ℕ =>
        genSparsePitHittingSet p.1.1 ((encRatSPCircuit p.1).length ^ Δ) p.2)
      (encProd encRatSPCircuit encUnary) encNatPointList := by
    polytime
  have heval : ComputableInPolyTime
      (fun q : ((Σ n, SPCircuit ℚ n) × ℕ) × List ℕ =>
        decide (evalSPCircuitBounded Δ q.1.1 q.2 = 0))
      (encProd (encProd encRatSPCircuit encUnary) (encList encNat)) encBool := by
    have harg : ComputableInPolyTime
        (fun q : ((Σ n, SPCircuit ℚ n) × ℕ) × List ℕ => (q.1.1, q.2))
        (encProd (encProd encRatSPCircuit encUnary) (encList encNat)) encRatSPCircuitInput := by
      polytime
    exact ComputableInPolyTime.rat_isZero' ((computableInPolyTime_evalSPCircuitBounded Δ).comp harg)
  exact (ComputableInPolyTime.bool_and.comp
    (hpd.prod (ComputableInPolyTime.allWithInput hpts heval))).of_enc_eq fun _ => rfl

/-- **Sparse bounded-product-depth `SPCircuit` PIT over `ℚ` lies in `PromiseP`:** for every
fixed `Δ : ℕ`, unbounded-fan-in rational DAGs of product-depth at most `Δ` paired with unary
sparsity bounds are identity-tested in deterministic polynomial time. -/
theorem sparseBoundedProductDepthCircuitPITPromise_mem_PromiseP (Δ : ℕ) :
    SparseBoundedProductDepthCircuitPITPromise Δ ∈
      PromiseP (encProd encRatSPCircuit encUnary) := by
  refine mem_PromiseP_iff.mpr ⟨_, computableInPolyTime_decideSparseCircuitPIT Δ, ?_, ?_⟩
  · rintro ⟨C, s⟩ ⟨hΔ, h0⟩
    simp only [decideSparseCircuitPIT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hΔ, fun pt _ => ?_⟩
    rw [evalSPCircuitBounded_eq_eval hΔ pt, ← C.2.eval_toFormula 0 (sigmaPiInterpretation ℚ) _,
      ← SPFormula.eval_polynomial, SPCircuit.polynomial_toFormula, h0, map_zero]
  · rintro ⟨C, s⟩ ⟨hΔ, hsp, hne⟩
    have hdeg : C.2.polynomial.totalDegree ≤ (encRatSPCircuit C).length ^ Δ := by
      refine (SPCircuit.totalDegree_polynomial_le_wireSize_pow_productDepth C.2).trans ?_
      exact (Nat.pow_le_pow_right C.2.wireSize_pos hΔ).trans
        (Nat.pow_le_pow_left (wireSize_le_length_encRatSPCircuit C) Δ)
    obtain ⟨pt, hpt, -, heval⟩ := exists_mem_genSparsePitHittingSet_eval_ne_zero hdeg hsp hne
    simp only [decideSparseCircuitPIT, Bool.and_eq_false_iff]
    right
    simp only [Bool.eq_false_iff, ne_eq, List.all_eq_true, decide_eq_true_eq, not_forall]
    refine ⟨pt, hpt, ?_⟩
    rw [evalSPCircuitBounded_eq_eval hΔ pt, ← C.2.eval_toFormula 0 (sigmaPiInterpretation ℚ) _,
      ← SPFormula.eval_polynomial, SPCircuit.polynomial_toFormula]
    exact heval

/-! ### Unpromised `P` membership for syntactically monomial-bounded `SPFormula`s -/

/-- Syntactic upper bound on the number of nonzero monomials of an `SPFormula`: `1` at inputs and
constants, summed across sum gates and multiplied across product gates. -/
@[expose] def SPFormula.monomialBound {K : Type*} {n : ℕ} : SPFormula K n → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 1
  | .gate (.add _ _) args => ∑ j, monomialBound (args j)
  | .gate (.mul _) args => ∏ j, monomialBound (args j)

private theorem card_support_prod_le {K : Type*} [CommSemiring K] {n : ℕ} :
    ∀ {m : ℕ} (g : Fin m → MvPolynomial (Fin n) K),
      (∏ j, g j).support.card ≤ ∏ j, (g j).support.card
  | 0, _ => by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, ← MvPolynomial.C_1,
      MvPolynomial.C_apply] using MvPolynomial.card_support_monomial_le_one (0 : Fin n →₀ ℕ) (1 : K)
  | m + 1, g => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact (MvPolynomial.card_support_mul_le _ _).trans
      (Nat.mul_le_mul_left _ (card_support_prod_le fun j => g j.succ))

/-- Every `SPFormula` computes a polynomial with at most `F.monomialBound` nonzero monomials. -/
theorem SPFormula.card_support_polynomial_le_monomialBound {K : Type*} [CommSemiring K] {n : ℕ}
    (F : SPFormula K n) : F.polynomial.support.card ≤ F.monomialBound := by
  induction F with
  | input i => exact MvPolynomial.card_support_X_le_one i
  | gate op args ih =>
    cases op with
    | const a =>
      change (MvPolynomial.C a : MvPolynomial (Fin n) K).support.card ≤ 1
      rw [MvPolynomial.C_apply]
      exact MvPolynomial.card_support_monomial_le_one _ _
    | add m c =>
      change (∑ j, C (c j) * SPFormula.polynomial (args j)).support.card ≤
        ∑ j, SPFormula.monomialBound (args j)
      refine (Finset.card_le_card MvPolynomial.support_sum).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_))
      rw [MvPolynomial.C_apply]
      exact (MvPolynomial.card_support_monomial_mul_le _ _ _).trans (ih j)
    | mul m =>
      change (∏ j, SPFormula.polynomial (args j)).support.card ≤
        ∏ j, SPFormula.monomialBound (args j)
      exact (card_support_prod_le _).trans (Finset.prod_le_prod fun j _ => ih j)

/-- Unpromised **monomial-bounded sparse formula PIT** over `ℚ`: rational formulas whose syntactic
expansion bound `F.2.monomialBound` is at most `F.2.nodeCount ^ k` (for a fixed `k : ℕ`, covering
`ΣΠ` and bounded-product-fanin `ΣΠ^{[k]}Σ` formulas) and whose formal polynomial is `0`. -/
@[expose] def MonomialBoundedFormulaPIT (k : ℕ) : Set (Σ n, SPFormula ℚ n) :=
  {F | F.2.monomialBound ≤ F.2.nodeCount ^ k ∧ F.2.polynomial = 0}

private def cappedAdd (c : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc x => min c (acc + x)) 0

private def cappedMul (c : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc x => min c (acc * x)) (min c 1)

private theorem min_min_mul (c a x : ℕ) : min c (min c a * x) = min c (a * x) := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases ha : c ≤ a
    · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
      rw [min_eq_left ha, min_eq_left (Nat.le_mul_of_pos_right c hx1),
        min_eq_left (ha.trans (Nat.le_mul_of_pos_right a hx1))]
    · rw [min_eq_right (Nat.lt_of_not_ge ha).le]

private theorem cappedAdd_eq (c : ℕ) (l : List ℕ) : cappedAdd c l = min c l.sum := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a x => min c (a + x)) (min c acc) = min c (acc + l.sum) := by
    intro l
    induction l with
    | nil => simp
    | cons x rest ih =>
      intro acc
      rw [List.foldl_cons, show min c (min c acc + x) = min c (acc + x) by omega, ih,
        List.sum_cons, Nat.add_assoc]
  simpa [cappedAdd] using hgen l 0

private theorem cappedMul_eq (c : ℕ) (l : List ℕ) : cappedMul c l = min c l.prod := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a x => min c (a * x)) (min c acc) = min c (acc * l.prod) := by
    intro l
    induction l with
    | nil => simp
    | cons x rest ih =>
      intro acc
      rw [List.foldl_cons, min_min_mul, ih, List.prod_cons, Nat.mul_assoc]
  simpa [cappedMul] using hgen l 1

private theorem min_map_sum (c : ℕ) (l : List ℕ) : min c (l.map (min c)).sum = min c l.sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : min c (min c a + (rest.map (min c)).sum) = min c (a + (rest.map (min c)).sum) := by
      omega
    rw [h1, Nat.add_comm a, Nat.add_comm a rest.sum]
    omega

private theorem min_map_prod (c : ℕ) (l : List ℕ) : min c (l.map (min c)).prod = min c l.prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [min_min_mul, Nat.mul_comm a, ← min_min_mul c _ a, ih, min_min_mul, Nat.mul_comm _ a]

private def monomialBoundRPNStep (cap : ℕ) (st : List ℕ) (tok : ℕ ⊕ SigmaPiOp ℚ) : List ℕ :=
  match tok with
  | .inl _ => min (cap + 1) 1 :: st
  | .inr (.const _) => min (cap + 1) 1 :: st
  | .inr (.add m _) => cappedAdd (cap + 1) (st.take m) :: st.drop m
  | .inr (.mul m) => cappedMul (cap + 1) (st.take (min st.length m)) :: st.drop (min st.length m)

private theorem foldl_flatMap_push {ι α β : Type*} (step : List β → α → List β)
    (toks : ι → List α) (val : ι → β)
    (ht : ∀ (i : ι) (s : List β), (toks i).foldl step s = val i :: s)
    (xs : List ι) (s : List β) :
    (xs.flatMap toks).foldl step s = (xs.map val).reverse ++ s := by
  induction xs generalizing s with
  | nil => simp
  | cons x rest ih => simp [List.flatMap_cons, List.foldl_append, ht x s, ih]

private theorem foldl_monomialBoundRPNStep {n : ℕ} (cap : ℕ) (F : SPFormula ℚ n) (s : List ℕ) :
    (SPFormula.toRPN F).foldl (monomialBoundRPNStep cap) s =
      min (cap + 1) F.monomialBound :: s := by
  induction F generalizing s with
  | input i => rfl
  | gate op args ih =>
    rw [SPFormula.toRPN, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_flatMap_push (monomialBoundRPNStep cap) (fun j => SPFormula.toRPN (args j))
        (fun j => min (cap + 1) (SPFormula.monomialBound (args j))) ih
        (List.finRange op.arity) s, ← List.ofFn_eq_map]
    have hlen :
        (List.ofFn fun j => min (cap + 1) (SPFormula.monomialBound (args j))).reverse.length =
          op.arity := by simp
    cases op with
    | const a => simp [monomialBoundRPNStep, SPFormula.monomialBound]
    | add m c =>
      simp only [monomialBoundRPNStep, List.take_left' hlen, List.drop_left' hlen,
        cappedAdd_eq, List.sum_reverse]
      rw [← Function.comp_def (min (cap + 1)) (fun j => SPFormula.monomialBound (args j)),
        ← List.map_ofFn, min_map_sum, List.sum_ofFn]
      rfl
    | mul m =>
      have hmin : min ((List.ofFn fun j : Fin m =>
          min (cap + 1) (SPFormula.monomialBound (args j))).reverse ++ s).length m = m :=
        Nat.min_eq_right (by simp)
      simp only [monomialBoundRPNStep, hmin, List.take_left' hlen, List.drop_left' hlen,
        cappedMul_eq, List.prod_reverse]
      rw [← Function.comp_def (min (cap + 1)) (fun j => SPFormula.monomialBound (args j)),
        ← List.map_ofFn, min_map_prod, List.prod_ofFn]
      rfl

private theorem computableInPolyTime_cappedAdd :
    ComputableInPolyTime (fun p : ℕ × List ℕ => cappedAdd p.1 p.2)
      (encProd encUnary (encList encUnary)) encUnary := by
  unfold cappedAdd
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min q.1.1 (q.1.2 + q.2))
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
    polytime
  have hbd : PolyBounded (fun p : ℕ × List ℕ => (encProd encUnary (encList encUnary) p).length)
      (fun p => (encUnary p.1).length) :=
    ComputableInPolyTime.polyBounded_length (.fst encUnary (encList encUnary))
  exact ComputableInPolyTime.foldlWith_inv (encB := encUnary)
    (step := fun c acc x => min c (acc + x))
    (.fst _ _) (.snd _ _) (.const 0) hstep
    (fun p acc => acc ≤ p.1) (fun _ => Nat.zero_le _) (fun _ _ _ _ _ => min_le_left _ _)
    hbd fun _ _ h => by simpa [encUnary_apply] using Nat.succ_le_succ h

private theorem computableInPolyTime_cappedMul :
    ComputableInPolyTime (fun p : ℕ × List ℕ => cappedMul p.1 p.2)
      (encProd encUnary (encList encUnary)) encUnary := by
  unfold cappedMul
  have hinit : ComputableInPolyTime (fun p : ℕ × List ℕ => min p.1 1)
      (encProd encUnary (encList encUnary)) encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.fst encUnary (encList encUnary)).prod (.const 1))
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min q.1.1 (q.1.2 * q.2))
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
    polytime
  have hbd : PolyBounded (fun p : ℕ × List ℕ => (encProd encUnary (encList encUnary) p).length)
      (fun p => (encUnary p.1).length) :=
    ComputableInPolyTime.polyBounded_length (.fst encUnary (encList encUnary))
  exact ComputableInPolyTime.foldlWith_inv (encB := encUnary)
    (step := fun c acc x => min c (acc * x))
    (.fst _ _) (.snd _ _) hinit hstep
    (fun p acc => acc ≤ p.1) (fun _ => min_le_left _ _) (fun _ _ _ _ _ => min_le_left _ _)
    hbd fun _ _ h => by simpa [encUnary_apply] using Nat.succ_le_succ h

private theorem computableInPolyTime_monomialBoundRPNStep :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ ⊕ SigmaPiOp ℚ) => monomialBoundRPNStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encUnary)) encRatSPToken) (encList encUnary) := by
  let encSt := encProd encUnary (encList encUnary)
  let encOp := SigmaPiOp.encoding encRat
  let encInOp := encProd encSt encOp
  have _ := computableInPolyTime_cappedAdd
  have _ := computableInPolyTime_cappedMul
  have hraw : ComputableInPolyTime (fun p : (ℕ × List ℕ) × SigmaPiOp ℚ => SigmaPiOp.equivSum p.2)
      encInOp (encSum (encList encRat) (encSum encNat encRat)) :=
    (ComputableInPolyTime.snd encSt encOp).of_enc_eq fun _ => rfl
  have hmuc : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × SigmaPiOp ℚ) × (ℕ ⊕ ℚ) =>
        q.2.elim
          (fun m => cappedMul (q.1.1.1 + 1) (q.1.1.2.take (min q.1.1.2.length m)) ::
            q.1.1.2.drop (min q.1.1.2.length m))
          (fun _ => min (q.1.1.1 + 1) 1 :: q.1.1.2))
      (encProd encInOp (encSum encNat encRat)) (encList encUnary) :=
    ComputableInPolyTime.sumElimWithInput (.snd encInOp _) (by polytime) (by polytime)
  have hop : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × SigmaPiOp ℚ => monomialBoundRPNStep p.1.1 p.1.2 (.inr p.2))
      encInOp (encList encUnary) := by
    refine (ComputableInPolyTime.sumElimWithInput hraw
      (left := fun q cs =>
        cappedAdd (q.1.1 + 1) (q.1.2.take cs.length) :: q.1.2.drop cs.length)
      (right := fun q nr =>
        nr.elim
          (fun m => cappedMul (q.1.1 + 1) (q.1.2.take (min q.1.2.length m)) ::
            q.1.2.drop (min q.1.2.length m))
          (fun _ => min (q.1.1 + 1) 1 :: q.1.2))
      (by polytime) hmuc).of_enc_eq ?_
    rintro ⟨⟨cap, st⟩, op⟩
    cases op
    · simp only [SigmaPiOp.equivSum, Equiv.coe_fn_mk, Sum.elim_inl, monomialBoundRPNStep,
        List.length_ofFn]
    · rfl
    · rfl
  have hop' : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (ℕ ⊕ SigmaPiOp ℚ)) × SigmaPiOp ℚ =>
        monomialBoundRPNStep q.1.1.1 q.1.1.2 (.inr q.2))
      (encProd (encProd encSt encRatSPToken) encOp) (encList encUnary) :=
    hop.comp
      (((ComputableInPolyTime.fst encSt encRatSPToken).comp (.fst _ _)).prod (.snd _ _))
  refine (ComputableInPolyTime.sumElimWithInput (eg := encProd encSt encRatSPToken)
    (ea := encNat) (eb := encOp) (value := Prod.snd)
    (left := fun p _ => min (p.1.1 + 1) 1 :: p.1.2)
    (right := fun p op => monomialBoundRPNStep p.1.1 p.1.2 (.inr op))
    (by polytime) (by polytime) hop').of_enc_eq ?_
  rintro ⟨⟨cap, st⟩, i | op⟩ <;> rfl

@[local fun_prop]
private theorem computableInPolyTime_cappedMonomialBound :
    ComputableInPolyTime (fun p : (Σ n, SPFormula ℚ n) × ℕ => min (p.2 + 1) p.1.2.monomialBound)
      (encProd encRatSPFormula encUnary) encUnary := by
  have harityRPN : ComputableInPolyTime
      (fun F : Σ n, SPFormula ℚ n => (F.1, SPFormula.toRPN F.2))
      encRatSPFormula (encProd encUnary (encList encRatSPToken)) := by
    unfold encRatSPFormula
    exact ComputableInPolyTime.sigmaView encUnary (encList encRatSPToken)
      (fun _ F => SPFormula.toRPN F) fun _ _ => rfl
  have hrpn : ComputableInPolyTime
      (fun p : (Σ n, SPFormula ℚ n) × ℕ => SPFormula.toRPN p.1.2)
      (encProd encRatSPFormula encUnary) (encList encRatSPToken) :=
    harityRPN.snd'.comp (by polytime)
  have hfold := (ComputableInPolyTime.foldlWith_spec (.snd _ _) hrpn (.const ([] : List ℕ))
    computableInPolyTime_monomialBoundRPNStep
    (invariant := fun p consumed st => st.length ≤ consumed.length ∧ ∀ v ∈ st, v ≤ p.2 + 1)
    (fun _ => ⟨le_rfl, by simp⟩)
    (fun p consumed st tok _ hinv => by
      have hpush : ∀ k a, a ≤ p.2 + 1 →
          (a :: st.drop k).length ≤ (consumed ++ [tok]).length ∧
            ∀ v ∈ a :: st.drop k, v ≤ p.2 + 1 := fun k a ha =>
        ⟨by simp; omega, fun v hv => by
          rcases List.mem_cons.1 hv with rfl | hv
          · exact ha
          · exact hinv.2 v (List.mem_of_mem_drop hv)⟩
      cases tok with
      | inl _ => exact hpush 0 _ (min_le_left _ _)
      | inr op =>
        cases op with
        | const _ => exact hpush 0 _ (min_le_left _ _)
        | add m _ => exact hpush m _ (cappedAdd_eq _ _ ▸ min_le_left _ _)
        | mul m => exact hpush (min st.length m) _ (cappedMul_eq _ _ ▸ min_le_left _ _))
    (size := fun p =>
      (encProd encRatSPFormula encUnary p).length *
        (2 * ((encProd encRatSPFormula encUnary p).length + 1) + 1))
    (by growth_poly)
    (fun p consumed st hpre hinv => by
      have hc : consumed.length ≤ (encProd encRatSPFormula encUnary p).length :=
        hpre.length_le.trans (by
          rw [SPFormula.length_toRPN]
          exact (nodeCount_le_length_encRatSPFormula p.1).trans (by enc_len))
      have hb : p.2 + 1 ≤ (encProd encRatSPFormula encUnary p).length + 1 := by enc_len
      exact length_encList_unary_le (hinv.1.trans hc) fun v hv => (hinv.2 v hv).trans hb)).1
  exact (ComputableInPolyTime.listHeadDWithInput hfold (.const 0)).of_enc_eq fun p => by
    simp [foldl_monomialBoundRPNStep]

private theorem min_succ_le_self_iff (a b : ℕ) : min (a + 1) b ≤ a ↔ b ≤ a := by
  rw [min_le_iff]
  constructor <;> omega

/-- **Unpromised polynomial-time sparse PIT over `ℚ`:** for every fixed `k : ℕ`, deciding
whether `F : Σ n, SPFormula ℚ n` satisfies `F.2.monomialBound ≤ F.2.nodeCount ^ k` and
`F.2.polynomial = 0` lies in `Complexity.P encRatSPFormula`. -/
theorem monomialBoundedFormulaPIT_mem_P (k : ℕ) :
    MonomialBoundedFormulaPIT k ∈ Complexity.P encRatSPFormula := by
  have hcap : ComputableInPolyTime (fun F : Σ n, SPFormula ℚ n => F.2.nodeCount ^ k)
      encRatSPFormula encUnary := by
    polytime
  have hpair : ComputableInPolyTime
      (fun F : Σ n, SPFormula ℚ n => (F, F.2.nodeCount ^ k))
      encRatSPFormula (encProd encRatSPFormula encUnary) := by
    polytime
  have hchk : ComputableInPolyTime
      (fun F : Σ n, SPFormula ℚ n => decide (F.2.monomialBound ≤ F.2.nodeCount ^ k))
      encRatSPFormula encBool := by
    have _ := computableInPolyTime_cappedMonomialBound.comp hpair
    have hcmp : ComputableInPolyTime
        (fun F : Σ n, SPFormula ℚ n =>
          (min (F.2.nodeCount ^ k + 1) F.2.monomialBound, F.2.nodeCount ^ k))
        encRatSPFormula (encProd encUnary encUnary) := by
      polytime
    exact (ComputableInPolyTime.unary_le.comp hcmp).of_enc_eq fun F =>
      congrArg encBool (decide_eq_decide.2 (min_succ_le_self_iff _ _).symm)
  have _ : ComputableInPolyTime
      (fun F : Σ n, SPFormula ℚ n => decideSparseFormulaPIT F (F.2.nodeCount ^ k))
      encRatSPFormula encBool :=
    computableInPolyTime_decideSparseFormulaPIT.comp hpair
  have hcert : ComputableInPolyTime
      (fun F : Σ n, SPFormula ℚ n =>
        decide (F.2.monomialBound ≤ F.2.nodeCount ^ k) &&
          decideSparseFormulaPIT F (F.2.nodeCount ^ k))
      encRatSPFormula encBool := by
    polytime
  refine mem_P.mpr ⟨_, hcert, fun F => ?_⟩
  simp only [MonomialBoundedFormulaPIT, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hmb, h0⟩
    exact ⟨hmb, decideSparseFormulaPIT_solvedBy_yes h0⟩
  · rintro ⟨hmb, hdec⟩
    refine ⟨hmb, ?_⟩
    by_contra hne
    have hfalse := decideSparseFormulaPIT_solvedBy_no
      (F.2.card_support_polynomial_le_monomialBound.trans hmb) hne
    rw [hfalse] at hdec
    contradiction

end Cslib.Circuits.Arithmetic
