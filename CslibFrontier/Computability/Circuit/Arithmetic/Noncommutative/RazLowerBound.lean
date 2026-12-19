/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Determinant
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Cube
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential lower bounds for general non-commutative arithmetic circuits (Raz)

This module formalizes the circuit lower bounds of Ran Raz, *Exponential Lower Bounds for
Non-Commutative Circuits* ([Raz2026NonCommutative], §§5.4–5.5 and Abstract/§1, pp. 1–2 and 16–18),
combining the geometric and tensor-pricing engine of
`CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing` with the
unconditional multiplication-gate interval decomposition and permanent/determinant block projections
of `CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition`:

1. **Circuit-size and input-support helpers**:
   * `cost_mulCost_le_size`: multiplication count is bounded by circuit size.
   * `le_two_mul_size_of_doubled`: every circuit computing `doubled K (Fin n) k` (`k ≥ 1`) uses all
     `n` input variables, hence `n ≤ 2 * c.size`.
   * `two_le_size_of_two_distinct_coeffs`, `two_le_size_of_doubled`,
     `two_le_size_of_noncommPermanent`, `two_le_size_of_cayleyDeterminant`: every circuit computing
     a polynomial with two distinct monomials of degree `≥ 2` has at least `2` gates.
2. **Theorem 3 ([Raz2026NonCommutative], §5.4, pp. 16–17) — `doubled` lower bounds**:
   * From any `S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))` (or equivalently
     `IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)` via
     `SpectralSpace.nonempty_iff_isPrice`, or `Separation.TwoCases.FlatCase K`), every general
     non-commutative circuit `c : Circuit (arithSignature K) n 1` computing `doubled K (Fin n) k`
     (`k ≥ 2`, `n ≥ 1`) satisfies
     `n ^ (k / 3) / (k ^ 2) ^ (3 * π) ≤ c.program.cost ArithOp.mulCost ≤ c.size`
     (and `n ^ (k / 3) / k ^ (3 * π) ≤ c.program.cost ArithOp.mulCost` when `S.delta ≤ π`).
   * `rpow_div_seven_le_mulCost_doubled` / `rpow_div_seven_le_size_doubled`: uniformly over all
     fields `K`, all `n ≥ 2`, and all `k ≥ 2600000`, `n ^ (2 * k / 7) ≤ c.program.cost mulCost`.
   * `exists_const_rpow_le_size_doubled`: there exists a single universal constant `α > 0`
     (independent of `K`, `n`, `k`) such that for all `n ≥ 2` and all `k ≥ 1`,
     `n ^ (α * (2 * k)) ≤ c.size`.
3. **Theorem 4 ([Raz2026NonCommutative], §5.5, pp. 17–18) — permanent and determinant lower
   bounds**:
   * Over every field `K` (of arbitrary characteristic, including `char K = 2`), from
     `IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)`, every circuit
     computing `noncommPermanent K N` or `cayleyDeterminant K N` satisfies explicit closed-form
     bounds for all `N ≥ 4`, `2 ^ (N / 7) ≤ c.size` for all even and odd `N ≥ 6000000`, and a
     uniform all-`N` (`N ≥ 2`) exponential lower bound `2 ^ (α * N) ≤ c.size`
     (`exists_const_two_rpow_le_size_noncommPermanent`,
     `exists_const_two_rpow_le_size_cayleyDeterminant`).
4. **Free non-commutative ring lower bounds ([Raz2026NonCommutative], Abstract and §1, pp. 1–2)**:
   * `exists_scalar_circuit_of_freeAlgebra_eval`: over any `CommSemiring K` and `[Infinite Z]`,
     every circuit `c : Circuit (arithSignature (FreeAlgebra K Z)) n 1` computing
     `x ↦ FreeAlgebra.lift K x f` transforms into a scalar-constant circuit
     `c' : Circuit (arithSignature K) n 1` with `c'.noncommPolynomial 0 = f`, `c'.size = c.size`,
     and `c'.program.cost ArithOp.mulCost = c.program.cost ArithOp.mulCost`.
   * Corollaries lift Theorems 3 and 4 directly to circuits over `FreeAlgebra K Z`
     (`exists_const_rpow_le_size_doubled_freeAlgebra`,
     `exists_const_two_rpow_le_size_noncommPermanent_freeAlgebra`,
     `exists_const_two_rpow_le_size_cayleyDeterminant_freeAlgebra`).
5. **Unconditional `TwoCases` dichotomy (`raz_lower_bounds_or_contractingCase`)**:
   * Combining `isPrice_euclideanTwo_of_flatCase` with
     `Separation.TwoCases.flatCase_or_contractingCase` yields an unconditional dichotomy over every
     field `K`: either `ContractingCase K` holds, or all of Raz's exponential lower bounds
     (`doubled`, `noncommPermanent`, `cayleyDeterminant`, including over any free non-commutative
     ring `FreeAlgebra K Z` with `[Infinite Z]`) hold over `K`.

## Scope and hypotheses

Raz (§4, Theorem 1, p. 10) invokes the 2D Euclidean Pricing Theorem of
[OpenAI2026EuclideanSpectrum, Theorem 1.1], which asserts that the Euclidean metric on `ℝ²` is a
wire price over every field `K` (`IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → ...)`). That theorem
is stated here as an explicit hypothesis (equivalently `Nonempty (SpectralSpace K (EuclideanSpace ℝ
(Fin 2)))`, implied by `Separation.TwoCases.FlatCase K`), rather than assumed as an axiom; once
`FlatCase K` or `¬ ContractingCase K` is established unconditionally in the library, every lower
bound in this module specializes unconditionally with zero changes.

## Main results

* `Cslib.Circuits.Arithmetic.mulCost_lower_bound_doubled_of_spectralSpace`,
  `Cslib.Circuits.Arithmetic.mulCost_lower_bound_doubled`,
  `Cslib.Circuits.Arithmetic.rpow_div_seven_le_mulCost_doubled`,
  `Cslib.Circuits.Arithmetic.exists_const_rpow_le_size_doubled`: Theorem 3 (`doubled`).
* `Cslib.Circuits.Arithmetic.size_lower_bound_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.size_lower_bound_cayleyDeterminant`,
  `Cslib.Circuits.Arithmetic.two_rpow_div_seven_le_size_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.two_rpow_div_seven_le_size_cayleyDeterminant`,
  `Cslib.Circuits.Arithmetic.exists_const_two_rpow_le_size_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.exists_const_two_rpow_le_size_cayleyDeterminant`: Theorem 4
  (`noncommPermanent` and `cayleyDeterminant`).
* `Cslib.Circuits.Arithmetic.exists_scalar_circuit_of_freeAlgebra_eval`,
  `Cslib.Circuits.Arithmetic.exists_const_rpow_le_size_doubled_freeAlgebra`,
  `Cslib.Circuits.Arithmetic.exists_const_two_rpow_le_size_noncommPermanent_freeAlgebra`,
  `Cslib.Circuits.Arithmetic.exists_const_two_rpow_le_size_cayleyDeterminant_freeAlgebra`: free
  non-commutative ring corollaries.
* `Cslib.Circuits.Arithmetic.isPrice_euclideanTwo_of_flatCase`,
  `Cslib.Circuits.Arithmetic.raz_lower_bounds_or_contractingCase`: unconditional `TwoCases` bridge.

## References

* [R. Raz, *Exponential Lower Bounds for Non-Commutative Circuits*][Raz2026NonCommutative],
  arXiv:2612.06725v2 (Dec 2026) / ECCC TR26-359, §§1 and 5.4–5.5, pp. 1–2 and 16–18.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset FreeAlgebra Cslib.PartyTensor

/-! ### Circuit size, input-support, and two-monomial helpers -/

section CircuitHelpers

/-- The multiplication count of an arithmetic circuit never exceeds its total gate count. -/
theorem cost_mulCost_le_size {K : Type*} {n m : ℕ} (c : Circuit (arithSignature K) n m) :
    c.program.cost ArithOp.mulCost ≤ c.size := by
  have hle : ∀ op : ArithOp K, ArithOp.mulCost op ≤ 1 := fun op => by
    cases op <;> simp [ArithOp.mulCost]
  simpa only [one_mul] using c.program.cost_le_mul hle

private def programInputReads {σ : Signature} {n : ℕ} : ∀ {g : ℕ}, Program σ n g → Finset (Fin n)
  | _, .empty => ∅
  | _, .gate p line =>
    programInputReads p ∪
      univ.biUnion fun a =>
        match line.wires a with
        | .input i => {i}
        | .gate _ => ∅

private theorem card_programInputReads_le {σ : Signature} {n g r : ℕ} (p : Program σ n g)
    (hfan : p.FanInAtMost r) : (programInputReads p).card ≤ r * g := by
  induction p with
  | empty => simp [programInputReads]
  | @gate g p line ih =>
    rcases hfan with ⟨hfan_p, hline⟩
    let stepSet : Fin (σ.Arity line.op) → Finset (Fin n) := fun a =>
      match line.wires a with
      | .input i => {i}
      | .gate _ => ∅
    have hbi : (univ.biUnion stepSet).card ≤ σ.Arity line.op := by
      calc (univ.biUnion stepSet).card
          ≤ ∑ a : Fin (σ.Arity line.op), (stepSet a).card := card_biUnion_le
        _ ≤ ∑ _a : Fin (σ.Arity line.op), 1 :=
            sum_le_sum fun a _ => by dsimp only [stepSet]; cases line.wires a <;> simp
        _ = σ.Arity line.op := by simp
    calc (programInputReads (p.gate line)).card
        ≤ (programInputReads p).card + (univ.biUnion stepSet).card := card_union_le _ _
      _ ≤ r * g + r := Nat.add_le_add (ih hfan_p) (hbi.trans hline)
      _ = r * (g + 1) := by ring

private theorem wireSupport_gate_subset_programInputReads {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (k : Fin g) : p.wireSupport (.gate k) ⊆ programInputReads p := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Program.wireSupport_gate_last]
      intro i hi
      obtain ⟨a, ha⟩ := Line.mem_inputSupport.mp hi
      cases hw : line.wires a with
      | input x =>
        rw [hw, Program.wireSupport_input, mem_singleton] at ha
        subst ha
        exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ a, by simp [hw]⟩)
      | gate j =>
        rw [hw] at ha
        exact mem_union_left _ (ih j ha)
    · rw [show Wire.gate j.castSucc = (Wire.gate j).castSucc from rfl,
        Program.wireSupport_gate_castSucc]
      exact (ih j).trans subset_union_left

private theorem card_inputSupport_le_two_mul_size {K : Type*} {n : ℕ}
    (c : Circuit (arithSignature K) n 1) (hsize : 1 ≤ c.size) :
    c.inputSupport.card ≤ 2 * c.size := by
  have hsup : c.inputSupport = c.program.wireSupport (c.outputs 0) := by
    ext i
    simp only [Circuit.mem_inputSupport]
    exact ⟨fun ⟨o, ho⟩ => by rwa [Subsingleton.elim o 0] at ho, fun h => ⟨0, h⟩⟩
  rw [hsup]
  cases ho : c.outputs 0 with
  | input i =>
    rw [Program.wireSupport_input, card_singleton]
    omega
  | gate k =>
    exact (card_le_card (wireSupport_gate_subset_programInputReads c.program k)).trans
      (card_programInputReads_le c.program c.fanInAtMost_two_arith)

private theorem map_lift_ofList_eq_zero_of_exists {K Z A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] (φ : FreeAlgebra K Z →ₐ[K] A) :
    ∀ (l : List Z), (∃ z ∈ l, φ (ι K z) = 0) →
      φ (FreeMonoid.lift (ι K) (FreeMonoid.ofList l)) = 0
  | [], ⟨_, hmem, _⟩ => by simp at hmem
  | a :: t, ⟨z, hmem, hz⟩ => by
    rw [FreeMonoid.ofList_cons, map_mul, map_mul, FreeMonoid.lift_eval_of]
    rcases List.mem_cons.mp hmem with rfl | ht
    · rw [hz, zero_mul]
    · rw [map_lift_ofList_eq_zero_of_exists φ t ⟨z, ht, hz⟩, mul_zero]

private theorem map_lift_ofList_eq_self_of_forall {K Z : Type*} [CommSemiring K]
    (φ : FreeAlgebra K Z →ₐ[K] FreeAlgebra K Z) :
    ∀ (l : List Z), (∀ z ∈ l, φ (ι K z) = ι K z) →
      φ (FreeMonoid.lift (ι K) (FreeMonoid.ofList l)) = FreeMonoid.lift (ι K) (FreeMonoid.ofList l)
  | [], _ => by simp
  | a :: t, hall => by
    rw [FreeMonoid.ofList_cons, map_mul, map_mul, FreeMonoid.lift_eval_of,
      hall a (List.mem_cons_self ..),
      map_lift_ofList_eq_self_of_forall φ t fun z hz => hall z (List.mem_cons_of_mem _ hz)]

private theorem coeff_lift_zero_letter_eq_zero {K : Type*} [CommSemiring K] {n : ℕ}
    (i : Fin n) {w : FreeMonoid (Fin n)} (hi : i ∈ w.toList) (g : FreeAlgebra K (Fin n)) :
    coeff w (FreeAlgebra.lift K (fun j : Fin n =>
      if j = i then (0 : FreeAlgebra K (Fin n)) else ι K j) g) = 0 := by
  classical
  let φ : FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (Fin n) :=
    FreeAlgebra.lift K fun j : Fin n => if j = i then 0 else ι K j
  have hrepr :
      ∑ u ∈ ((basisFreeMonoid K (Fin n)).repr g).support,
          ((basisFreeMonoid K (Fin n)).repr g u) • FreeMonoid.lift (ι K) u = g := by
    have h := (basisFreeMonoid K (Fin n)).linearCombination_repr g
    rw [Finsupp.linearCombination_apply] at h
    simpa only [Finsupp.sum, basisFreeMonoid_apply] using h
  rw [← hrepr, map_sum, map_sum]
  refine sum_eq_zero fun u _ => ?_
  rw [map_smul, map_smul]
  by_cases hmem : i ∈ u.toList
  · rw [← FreeMonoid.ofList_toList u,
      map_lift_ofList_eq_zero_of_exists φ u.toList ⟨i, hmem, by simp [φ]⟩, map_zero, smul_zero]
  · have hne : u ≠ w := fun heq => hmem (heq ▸ hi)
    rw [← FreeMonoid.ofList_toList u,
      map_lift_ofList_eq_self_of_forall φ u.toList fun j hj => by
        have hji : j ≠ i := fun h => hmem (h ▸ hj)
        simp [φ, hji],
      FreeMonoid.ofList_toList, coeff_lift_ι,
      Finsupp.single_eq_of_ne' hne, smul_zero]

/-- Every input variable `i : Fin n` must reach the output of any circuit computing
`doubled K (Fin n) k` (`k ≥ 1`, `[Nontrivial K]`). -/
theorem input_mem_inputSupport_of_doubled {K : Type*} [CommSemiring K] [Nontrivial K]
    {n k : ℕ} (hk : 1 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) (i : Fin n) :
    i ∈ c.inputSupport := by
  by_contra hnot
  let x₁ : Fin n → FreeAlgebra K (Fin n) := fun j => if j = i then 0 else ι K j
  have hdep_all :
      c.eval (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n)))) (ι K) =
        c.eval (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n)))) x₁ :=
    c.dependsOn_eval (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n))))
      fun j hj => by
        have hne : j ≠ i := fun h => hnot (h ▸ hj)
        simp only [x₁, ite_eq_right hne]
  have hdep := congrFun hdep_all 0
  rw [← c.lift_noncommPolynomial (ι K) 0, ← c.lift_noncommPolynomial x₁ 0, hc] at hdep
  let w : FreeMonoid (Fin n) :=
    FreeMonoid.ofFn (fun _ : Fin k => i) * FreeMonoid.ofFn (fun _ : Fin k => i)
  have hlhs : coeff w (FreeAlgebra.lift K (ι K) (doubled K (Fin n) k)) = 1 := by
    have hid : FreeAlgebra.lift K (ι K) = AlgHom.id K (FreeAlgebra K (Fin n)) :=
      FreeAlgebra.hom_ext (by funext j; simp)
    rw [hid, AlgHom.id_apply, coeff_doubled, ite_eq_left rfl]
  have hiw : i ∈ w.toList := by
    simp only [w, FreeMonoid.toList_mul, List.mem_append, FreeMonoid.ofFn, List.mem_ofFn]
    exact Or.inl ⟨⟨0, hk⟩, trivial⟩
  have hrhs : coeff w (FreeAlgebra.lift K x₁ (doubled K (Fin n) k)) = 0 :=
    coeff_lift_zero_letter_eq_zero i hiw (doubled K (Fin n) k)
  have h10 : (1 : K) = 0 := by rw [← hlhs, hdep, hrhs]
  exact one_ne_zero h10

private theorem ofFn_const_two_mul {X : Type*} {k : ℕ} (a : X) :
    FreeMonoid.ofFn (fun _ : Fin (2 * k) => a) =
      FreeMonoid.ofFn (fun _ : Fin k => a) * FreeMonoid.ofFn (fun _ : Fin k => a) := by
  simp only [FreeMonoid.ofFn, ← FreeMonoid.ofList_append]
  congr 1
  refine List.ext_getElem (by simp; omega) fun t ht _ => ?_
  simp only [List.length_ofFn] at ht
  by_cases htk : t < k
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [htk]), List.getElem_ofFn]
  · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]

private theorem one_le_mulCost_of_doubled {K : Type} [CommSemiring K] [Nontrivial K]
    {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    1 ≤ c.program.cost ArithOp.mulCost := by
  have hcoeff : coeff (FreeMonoid.ofFn (fun _ : Fin (2 * k) => (⟨0, hn⟩ : Fin n)))
      (c.noncommPolynomial 0) ≠ 0 := by
    rw [hc, ofFn_const_two_mul, coeff_doubled, ite_eq_left rfl]
    exact one_ne_zero
  exact one_le_cost_mulCost_of_coeff_ne_zero (d := 2 * k) (by omega) c hcoeff

/-- Any circuit computing `doubled K (Fin n) k` (`k ≥ 1`, `n ≥ 1`, `[Nontrivial K]`) satisfies
`n ≤ 2 * c.size`. -/
theorem le_two_mul_size_of_doubled {K : Type} [CommSemiring K] [Nontrivial K]
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    n ≤ 2 * c.size := by
  have h1 : 1 ≤ c.size :=
    (one_le_mulCost_of_doubled hn hk c hc).trans (cost_mulCost_le_size c)
  have hall : (univ : Finset (Fin n)) ⊆ c.inputSupport :=
    fun i _ => input_mem_inputSupport_of_doubled hk c hc i
  calc n = (univ : Finset (Fin n)).card := by simp
    _ ≤ c.inputSupport.card := card_le_card hall
    _ ≤ 2 * c.size := card_inputSupport_le_two_mul_size c h1

/-- Any arithmetic circuit whose non-commutative polynomial has at least two distinct nonzero
monomials of degree `d ≥ 2` has at least `2` gates. -/
theorem two_le_size_of_two_distinct_coeffs {K : Type} [CommSemiring K]
    {q d : ℕ} (hd : 2 ≤ d) (c : Circuit (arithSignature K) q 1)
    {w₁ w₂ : Fin d → Fin q} (hne : w₁ ≠ w₂)
    (h₁ : coeff (FreeMonoid.ofFn w₁) (c.noncommPolynomial 0) ≠ 0)
    (h₂ : coeff (FreeMonoid.ofFn w₂) (c.noncommPolynomial 0) ≠ 0) :
    2 ≤ c.size := by
  have hmul : 1 ≤ c.program.cost ArithOp.mulCost :=
    one_le_cost_mulCost_of_coeff_ne_zero hd c h₁
  have h1 : 1 ≤ c.size := hmul.trans (cost_mulCost_le_size c)
  by_contra hlt
  have hsz : c.size = 1 := by omega
  cases c with
  | @mk sz prog outs =>
    dsimp only at hsz hmul h₁ h₂
    subst hsz
    cases prog with
    | gate p line =>
      cases p with
      | empty =>
        cases ho : outs 0 with
        | input i =>
          have hpoly : ({ program := Program.empty.gate line, outputs := outs } :
              Circuit (arithSignature K) q 1).noncommPolynomial 0 = ι K i := by
            simp [Circuit.noncommPolynomial_eq_eval, Circuit.eval, ho]
          rw [hpoly, coeff_ι] at h₁
          exact h₁ (Finsupp.single_eq_of_ne' fun heq => by
            have hlen := congrArg (fun z => z.toList.length) heq
            simp at hlen
            omega)
        | gate g =>
          have hg0 : g = 0 := Subsingleton.elim g 0
          subst hg0
          cases hop : line.op with
          | add => simp [Program.cost_gate, hop, ArithOp.mulCost] at hmul
          | const a => simp [Program.cost_gate, hop, ArithOp.mulCost] at hmul
          | mul =>
            rcases line with ⟨op, wires⟩
            dsimp only at hop
            subst hop
            cases hw0 : wires 0 with
            | gate j => exact Fin.elim0 j
            | input a =>
              cases hw1 : wires 1 with
              | gate j => exact Fin.elim0 j
              | input b =>
                let c1 : Circuit (arithSignature K) q 1 :=
                  ⟨Program.empty.gate ⟨ArithOp.mul, wires⟩, outs⟩
                have hpoly : c1.noncommPolynomial 0 =
                    FreeMonoid.lift (ι K) (FreeMonoid.of a * FreeMonoid.of b) := by
                  rw [Circuit.noncommPolynomial_eq_eval, Circuit.eval, Function.comp_apply]
                  dsimp only [c1]
                  rw [ho]
                  change (Program.empty.gate ⟨ArithOp.mul, wires⟩).eval
                    (arithInterpretationWith K (algebraMap K _)) (ι K) (Fin.last 0) = _
                  rw [Program.eval_gate_last]
                  simp [Line.eval, hw0, hw1]
                change coeff (FreeMonoid.ofFn w₁) (c1.noncommPolynomial 0) ≠ 0 at h₁
                change coeff (FreeMonoid.ofFn w₂) (c1.noncommPolynomial 0) ≠ 0 at h₂
                rw [hpoly, coeff_lift_ι] at h₁ h₂
                have heq₁ : FreeMonoid.of a * FreeMonoid.of b = FreeMonoid.ofFn w₁ := by
                  by_contra hne'
                  exact h₁ (Finsupp.single_eq_of_ne' hne')
                have heq₂ : FreeMonoid.of a * FreeMonoid.of b = FreeMonoid.ofFn w₂ := by
                  by_contra hne'
                  exact h₂ (Finsupp.single_eq_of_ne' hne')
                exact hne (FreeMonoid.ofFn_inj.mp (heq₁.symm.trans heq₂))

/-- Every circuit computing `doubled K (Fin n) k` (`n ≥ 2`, `k ≥ 1`, `[Nontrivial K]`) has at
least `2` gates. -/
theorem two_le_size_of_doubled {K : Type} [CommSemiring K] [Nontrivial K]
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) : 2 ≤ c.size := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  refine two_le_size_of_two_distinct_coeffs (d := 2 * k) (by omega) c
    (w₁ := fun _ => a₀) (w₂ := fun _ => a₁) ?_ ?_ ?_
  · intro heq
    have := congrArg Fin.val (congrFun heq ⟨0, by omega⟩)
    dsimp [a₀, a₁] at this
    omega
  · rw [hc, ofFn_const_two_mul, coeff_doubled, ite_eq_left rfl]; exact one_ne_zero
  · rw [hc, ofFn_const_two_mul, coeff_doubled, ite_eq_left rfl]; exact one_ne_zero

private theorem permWord_one_ne_swap {N : ℕ} (hN : 2 ≤ N) :
    permWord (1 : Equiv.Perm (Fin N)) ≠ permWord (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  intro h
  have h1 := permWord_injective h
  have := congrArg Fin.val (Equiv.congr_fun h1 ⟨0, by omega⟩)
  simp at this

/-- Every circuit computing `noncommPermanent K N` (`N ≥ 2`, `[Nontrivial K]`) has at least `2`
gates. -/
theorem two_le_size_of_noncommPermanent {K : Type} [CommSemiring K] [Nontrivial K]
    {N : ℕ} (hN : 2 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = noncommPermanent K N) : 2 ≤ c.size := by
  have hperm (τ : Equiv.Perm (Fin N)) :
      coeff (FreeMonoid.ofFn (permWord τ)) (noncommPermanent K N) = 1 := by
    rw [noncommPermanent, map_sum, sum_eq_single τ]
    · rw [coeff_lift_ι, Finsupp.single_eq_same]
    · intro σ _ hne
      rw [coeff_lift_ι]
      exact Finsupp.single_eq_of_ne' fun heq =>
        hne (permWord_injective (FreeMonoid.ofFn_inj.mp heq))
    · exact fun h => absurd (mem_univ τ) h
  exact two_le_size_of_two_distinct_coeffs hN c (permWord_one_ne_swap hN)
    (by rw [hc, hperm]; exact one_ne_zero)
    (by rw [hc, hperm]; exact one_ne_zero)

/-- Every circuit computing `cayleyDeterminant K N` (`N ≥ 2`, `[Nontrivial K]`) has at least `2`
gates. -/
theorem two_le_size_of_cayleyDeterminant {K : Type} [CommRing K] [Nontrivial K]
    {N : ℕ} (hN : 2 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = cayleyDeterminant K N) : 2 ≤ c.size :=
  two_le_size_of_two_distinct_coeffs hN c (permWord_one_ne_swap hN)
    (by rw [hc, coeff_cayleyDeterminant_permWord]; simp)
    (by
      rw [hc, coeff_cayleyDeterminant_permWord]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (⟨0, by omega⟩ : Fin N)
        ⟨1, by omega⟩)) with h | h <;> simp [h])

end CircuitHelpers

/-! ### Raz Theorem 3: Exponential circuit lower bounds for `doubled` -/

section DoubledLowerBounds

/-- **Explicit multiplication-gate lower bound for `doubled` from any 2D spectral space**
([Raz2026NonCommutative], §5.4, pp. 16–17): for every `k ≥ 2`, `n ≥ 1`, and circuit
`c : Circuit (arithSignature K) n 1` computing `doubled K (Fin n) k`,
`n ^ (k / 3) / (k ^ 2) ^ (3 * π) ≤ c.program.cost ArithOp.mulCost`. -/
theorem mulCost_lower_bound_doubled_of_spectralSpace {K : Type} [Field K]
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (c : Circuit (arithSignature K) n 1) (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((k : ℝ) / 3) / ((k : ℝ) ^ 2) ^ (3 * Real.pi) ≤
      (c.program.cost ArithOp.mulCost : ℝ) := by
  obtain ⟨T, hcard, hcov, hrank⟩ := exists_interval_decomposition_of_circuit (d := 2 * k)
    (by omega) c
  rw [hc] at hcov
  exact rank_lower_bound_of_balancedCover S hk hn
    (one_le_mulCost_of_doubled hn (by omega) c hc) T hcard hcov hrank

/-- **Sharp-rate multiplication-gate lower bound for `doubled`** ([Raz2026NonCommutative], §5.4,
p. 17): when the circle diagonal rate satisfies `S.delta (univ.image (circleSite (2 * k))) ≤ π`,
`n ^ (k / 3) / k ^ (3 * π) ≤ c.program.cost ArithOp.mulCost`. -/
theorem mulCost_lower_bound_doubled_of_spectralSpace_delta_le_pi {K : Type} [Field K]
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hdelta : S.delta (univ.image (circleSite (2 * k))) ≤ Real.pi)
    (c : Circuit (arithSignature K) n 1) (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((k : ℝ) / 3) / (k : ℝ) ^ (3 * Real.pi) ≤
      (c.program.cost ArithOp.mulCost : ℝ) := by
  obtain ⟨T, hcard, hcov, hrank⟩ := exists_interval_decomposition_of_circuit (d := 2 * k)
    (by omega) c
  rw [hc] at hcov
  exact rank_lower_bound_of_balancedCover_delta_le_pi S hk hn
    (one_le_mulCost_of_doubled hn (by omega) c hc) hdelta T hcard hcov hrank

/-- **Explicit multiplication-gate lower bound for `doubled` from 2D Euclidean pricing**
([Raz2026NonCommutative], §5.4, pp. 16–17): whenever the Euclidean metric on `ℝ²` is a wire price
over `K`, `n ^ (k / 3) / (k ^ 2) ^ (3 * π) ≤ c.program.cost ArithOp.mulCost` for all `k ≥ 2`,
`n ≥ 1`. -/
theorem mulCost_lower_bound_doubled {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((k : ℝ) / 3) / ((k : ℝ) ^ 2) ^ (3 * Real.pi) ≤
      (c.program.cost ArithOp.mulCost : ℝ) := by
  obtain ⟨S⟩ := (SpectralSpace.nonempty_iff_isPrice (K := K)
    (X := EuclideanSpace ℝ (Fin 2))).mpr hP
  exact mulCost_lower_bound_doubled_of_spectralSpace S hn hk c hc

/-- **Explicit circuit-size lower bound for `doubled` from 2D Euclidean pricing**
([Raz2026NonCommutative], §5.4, pp. 16–17). -/
theorem size_lower_bound_doubled {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((k : ℝ) / 3) / ((k : ℝ) ^ 2) ^ (3 * Real.pi) ≤ (c.size : ℝ) :=
  (mulCost_lower_bound_doubled hP hn hk c hc).trans (by exact_mod_cast cost_mulCost_le_size c)

private theorem poly_le_rpow_of_large {k : ℕ} {c : ℝ} (hk : 2600000 ≤ k)
    (hlin : 38 * √(k : ℝ) ≤ (k : ℝ) / 42 - c) :
    Real.exp c * ((k : ℝ) ^ 2) ^ (3 * Real.pi) ≤ (2 : ℝ) ^ ((k : ℝ) / 21) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlogk : Real.log (k : ℝ) ≤ 2 * √(k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk0)
    rw [Real.log_sqrt hk0.le] at h1
    linarith
  have hlogk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hpi : 6 * Real.pi ≤ 19 := by linarith [Real.pi_lt_d2]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hprod : 6 * Real.pi * Real.log (k : ℝ) ≤ 38 * √(k : ℝ) := by nlinarith
  have hexp_le : c + 6 * Real.pi * Real.log (k : ℝ) ≤ ((k : ℝ) / 21) * Real.log 2 := by
    have hk_div : (k : ℝ) / 42 ≤ ((k : ℝ) / 21) * Real.log 2 := by nlinarith
    linarith
  have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  calc Real.exp c * ((k : ℝ) ^ 2) ^ (3 * Real.pi)
      = Real.exp c * Real.exp (Real.log ((k : ℝ) ^ 2) * (3 * Real.pi)) := by
          rw [Real.rpow_def_of_pos hk2pos]
    _ = Real.exp (c + 6 * Real.pi * Real.log (k : ℝ)) := by
          rw [← Real.exp_add, Real.log_pow]
          congr 1
          push_cast
          ring
    _ ≤ Real.exp (((k : ℝ) / 21) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ ((k : ℝ) / 21) := by
          rw [Real.rpow_def_of_pos two_pos, mul_comm]

private theorem rpow_div_seven_le_ratio {n k : ℕ} (hn : 2 ≤ n) (hk : 2600000 ≤ k) :
    (n : ℝ) ^ ((2 * k : ℝ) / 7) ≤ (n : ℝ) ^ ((k : ℝ) / 3) / ((k : ℝ) ^ 2) ^ (3 * Real.pi) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsqrt : (1596 : ℝ) ≤ √(k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hk0.le]
    have : (2547216 : ℕ) ≤ k := by omega
    cast_linarith
  have hlin : 38 * √(k : ℝ) ≤ (k : ℝ) / 42 - 0 := by
    have hsq : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk0.le
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have hpoly : ((k : ℝ) ^ 2) ^ (3 * Real.pi) ≤ (2 : ℝ) ^ ((k : ℝ) / 21) := by
    simpa only [Real.exp_zero, one_mul] using poly_le_rpow_of_large hk hlin
  have h2n : (2 : ℝ) ^ ((k : ℝ) / 21) ≤ (n : ℝ) ^ ((k : ℝ) / 21) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by positivity)
  have hden : (0 : ℝ) < ((k : ℝ) ^ 2) ^ (3 * Real.pi) := by positivity
  rw [le_div_iff₀ hden]
  calc (n : ℝ) ^ ((2 * k : ℝ) / 7) * ((k : ℝ) ^ 2) ^ (3 * Real.pi)
      ≤ (n : ℝ) ^ ((2 * k : ℝ) / 7) * (n : ℝ) ^ ((k : ℝ) / 21) :=
        mul_le_mul_of_nonneg_left (hpoly.trans h2n) (by positivity)
    _ = (n : ℝ) ^ ((2 * k : ℝ) / 7 + (k : ℝ) / 21) := (Real.rpow_add hn0 _ _).symm
    _ = (n : ℝ) ^ ((k : ℝ) / 3) := by congr 1; ring

/-- **Explicit `n ^ (d / 7)` multiplication-gate lower bound for `doubled`**
([Raz2026NonCommutative], §5.4, p. 17): uniformly over all fields `K`, all `n ≥ 2`, and all
`k ≥ 2600000`, every circuit computing `doubled K (Fin n) k` (degree `d = 2k`) satisfies
`n ^ (2k / 7) ≤ c.program.cost ArithOp.mulCost`. -/
theorem rpow_div_seven_le_mulCost_doubled {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {n k : ℕ} (hn : 2 ≤ n) (hk : 2600000 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((2 * k : ℝ) / 7) ≤ (c.program.cost ArithOp.mulCost : ℝ) :=
  (rpow_div_seven_le_ratio hn hk).trans
    (mulCost_lower_bound_doubled hP (by omega) (by omega) c hc)

/-- **Explicit `n ^ (d / 7)` circuit-size lower bound for `doubled`**
([Raz2026NonCommutative], §5.4, p. 17). -/
theorem rpow_div_seven_le_size_doubled {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {n k : ℕ} (hn : 2 ≤ n) (hk : 2600000 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((2 * k : ℝ) / 7) ≤ (c.size : ℝ) :=
  (rpow_div_seven_le_mulCost_doubled hP hn hk c hc).trans
    (by exact_mod_cast cost_mulCost_le_size c)

/-- **Raz Theorem 3 (`n ^ Ω(d)` circuit-size lower bound for `doubled`)**
([Raz2026NonCommutative], Theorem 3, §5.4, pp. 16–17): there exists a single universal constant
`α > 0` (independent of the field `K`, number of variables `n ≥ 2`, and half-degree `k ≥ 1`) such
that whenever 2D Euclidean distance is a wire price over `K`, every non-commutative circuit
computing `doubled K (Fin n) k` (degree `d = 2k`) has size at least `n ^ (α * (2 * k))`. -/
theorem exists_const_rpow_le_size_doubled :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K : Type} [Field K],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
          ∀ c : Circuit (arithSignature K) n 1,
            c.noncommPolynomial 0 = doubled K (Fin n) k →
            (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ) := by
  refine ⟨1 / 10400000, by norm_num, fun {K} _ hP {n k} hn hk c hc => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases hbig : 2600000 ≤ k
  · have hexp : (1 / 10400000 : ℝ) * (2 * k : ℝ) ≤ (2 * k : ℝ) / 7 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hn1 hexp).trans
      (rpow_div_seven_le_size_doubled hP hn hbig c hc)
  · have h2 : 2 ≤ c.size := two_le_size_of_doubled hn hk c hc
    have h2n : n ≤ 2 * c.size := le_two_mul_size_of_doubled (by omega) hk c hc
    have hn_sq : (n : ℝ) ≤ (c.size : ℝ) ^ 2 := by
      have : n ≤ c.size ^ 2 := by
        rw [sq]
        exact h2n.trans (Nat.mul_le_mul_right c.size h2)
      exact_mod_cast this
    have hsqrt : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (c.size : ℝ) := by
      have hpos : (0 : ℝ) ≤ (c.size : ℝ) := Nat.cast_nonneg _
      have := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast (c.size : ℝ) 2, ← Real.rpow_mul hpos,
        show (2 : ℕ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at this
    have hklt : (k : ℝ) ≤ 2600000 := by exact_mod_cast (by omega : k ≤ 2600000)
    have hexp : (1 / 10400000 : ℝ) * (2 * k : ℝ) ≤ (1 : ℝ) / 2 := by linarith
    exact (Real.rpow_le_rpow_of_exponent_le hn1 hexp).trans hsqrt

end DoubledLowerBounds

/-! ### Raz Theorem 4: Exponential lower bounds for permanent and determinant -/

section PermDetLowerBounds

private theorem perm_det_threshold_ratio {N s : ℕ} (hN : 6000000 ≤ N)
    (hbound : (2 : ℝ) ^ (((N / 2 : ℕ) : ℝ) / 3) /
        (((N / 2 : ℕ) : ℝ) ^ 2) ^ (3 * Real.pi) ≤ (s : ℝ) + 5) :
    (2 : ℝ) ^ ((N : ℝ) / 7) ≤ (s : ℝ) := by
  set m : ℕ := N / 2
  have hm_big : 3000000 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt : (1732 : ℝ) ≤ √(m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hm0.le]
    have : (2999824 : ℕ) ≤ m := by omega
    cast_linarith
  have hlin : 38 * √(m : ℝ) ≤ (m : ℝ) / 42 - Real.log 4 := by
    have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm0.le
    have hlog4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hpoly : 4 * ((m : ℝ) ^ 2) ^ (3 * Real.pi) ≤ (2 : ℝ) ^ ((m : ℝ) / 21) := by
    have h := poly_le_rpow_of_large (k := m) (by omega) hlin
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
  have hN_le : (N : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have : N ≤ 2 * m + 1 := by omega
    cast_linarith
  have hexp_le : (N : ℝ) / 7 + 1 ≤ (2 * m : ℝ) / 7 + 2 := by linarith
  have hstep : (2 : ℝ) ^ ((N : ℝ) / 7 + 1) ≤ (s : ℝ) + 5 := by
    have hden : (0 : ℝ) < ((m : ℝ) ^ 2) ^ (3 * Real.pi) := by positivity
    refine le_trans ?_ hbound
    rw [le_div_iff₀ hden]
    calc (2 : ℝ) ^ ((N : ℝ) / 7 + 1) * ((m : ℝ) ^ 2) ^ (3 * Real.pi)
        ≤ (2 : ℝ) ^ ((2 * m : ℝ) / 7 + 2) * ((m : ℝ) ^ 2) ^ (3 * Real.pi) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) hden.le
      _ = (2 : ℝ) ^ ((2 * m : ℝ) / 7) * (4 * ((m : ℝ) ^ 2) ^ (3 * Real.pi)) := by
          rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
          ring
      _ ≤ (2 : ℝ) ^ ((2 * m : ℝ) / 7) * (2 : ℝ) ^ ((m : ℝ) / 21) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (2 : ℝ) ^ ((2 * m : ℝ) / 7 + (m : ℝ) / 21) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ ((m : ℝ) / 3) := by congr 1; ring
  have h2pow : (2 : ℝ) ^ ((N : ℝ) / 7 + 1) = 2 * (2 : ℝ) ^ ((N : ℝ) / 7) := by
    rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
  have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 7) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) / 7 := by
      have : (21 : ℕ) ≤ N := by omega
      cast_linarith
    calc (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((N : ℝ) / 7) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  linarith

/-- **Explicit circuit-size lower bound for `noncommPermanent`**
([Raz2026NonCommutative], §5.5, pp. 17–18): over every field `K` where 2D Euclidean distance is a
wire price and for every `N ≥ 4`,
`2 ^ ((N / 2) / 3) / ((N / 2) ^ 2) ^ (3 * π) ≤ c.size + 2`. -/
theorem size_lower_bound_noncommPermanent {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {N : ℕ} (hN : 4 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = noncommPermanent K N) :
    (2 : ℝ) ^ (((N / 2 : ℕ) : ℝ) / 3) / (((N / 2 : ℕ) : ℝ) ^ 2) ^ (3 * Real.pi) ≤
      (c.size : ℝ) + 2 := by
  obtain ⟨c', hc', hsz⟩ := exists_doubled_circuit_of_noncommPermanent (m := N / 2) (by omega) c hc
  have h := size_lower_bound_doubled hP (by decide : 0 < 2) (by omega : 2 ≤ N / 2) c' hc'
  simpa [hsz] using h

/-- **Explicit circuit-size lower bound for `cayleyDeterminant`**
([Raz2026NonCommutative], §5.5, pp. 17–18): over every field `K` (including `char K = 2`) where 2D
Euclidean distance is a wire price and for every `N ≥ 4`,
`2 ^ ((N / 2) / 3) / ((N / 2) ^ 2) ^ (3 * π) ≤ c.size + 5`. -/
theorem size_lower_bound_cayleyDeterminant {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {N : ℕ} (hN : 4 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = cayleyDeterminant K N) :
    (2 : ℝ) ^ (((N / 2 : ℕ) : ℝ) / 3) / (((N / 2 : ℕ) : ℝ) ^ 2) ^ (3 * Real.pi) ≤
      (c.size : ℝ) + 5 := by
  obtain ⟨c', hc', hsz⟩ := exists_doubled_circuit_of_cayleyDeterminant (m := N / 2) (by omega) c hc
  have h := size_lower_bound_doubled hP (by decide : 0 < 2) (by omega : 2 ≤ N / 2) c' hc'
  simpa [hsz] using h

/-- **Explicit `2 ^ (N / 7)` circuit-size lower bound for `noncommPermanent`**
([Raz2026NonCommutative], §5.5, pp. 17–18), valid for both even and odd `N ≥ 6000000`. -/
theorem two_rpow_div_seven_le_size_noncommPermanent {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {N : ℕ} (hN : 6000000 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = noncommPermanent K N) :
    (2 : ℝ) ^ ((N : ℝ) / 7) ≤ (c.size : ℝ) :=
  perm_det_threshold_ratio hN
    ((size_lower_bound_noncommPermanent hP (by omega) c hc).trans (by linarith))

/-- **Explicit `2 ^ (N / 7)` circuit-size lower bound for `cayleyDeterminant`**
([Raz2026NonCommutative], §5.5, pp. 17–18), valid over every field (including `char K = 2`) and for
both even and odd `N ≥ 6000000`. -/
theorem two_rpow_div_seven_le_size_cayleyDeterminant {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {N : ℕ} (hN : 6000000 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = cayleyDeterminant K N) :
    (2 : ℝ) ^ ((N : ℝ) / 7) ≤ (c.size : ℝ) :=
  perm_det_threshold_ratio hN (size_lower_bound_cayleyDeterminant hP (by omega) c hc)

private theorem two_rpow_const_of_two_le_and_threshold {N s : ℕ} (h2 : 2 ≤ s)
    (hbig : 6000000 ≤ N → (2 : ℝ) ^ ((N : ℝ) / 7) ≤ (s : ℝ)) :
    (2 : ℝ) ^ ((1 / 6000000 : ℝ) * (N : ℝ)) ≤ (s : ℝ) := by
  by_cases hN : 6000000 ≤ N
  · have hexp : (1 / 6000000 : ℝ) * (N : ℝ) ≤ (N : ℝ) / 7 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (hbig hN)
  · have hNle : (N : ℝ) ≤ 6000000 := by exact_mod_cast (by omega : N ≤ 6000000)
    have hexp : (1 / 6000000 : ℝ) * (N : ℝ) ≤ 1 := by linarith
    calc (2 : ℝ) ^ ((1 / 6000000 : ℝ) * (N : ℝ))
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 := Real.rpow_one 2
      _ ≤ (s : ℝ) := by exact_mod_cast h2

/-- **Raz Theorem 4 (`2 ^ Ω(N)` circuit-size lower bound for `noncommPermanent`)**
([Raz2026NonCommutative], Theorem 4, §5.5, pp. 17–18): there exists a universal constant `α > 0`
(independent of `K` and `N ≥ 2`) such that whenever 2D Euclidean distance is a wire price over `K`,
every circuit computing `noncommPermanent K N` has size at least `2 ^ (α * N)`. -/
theorem exists_const_two_rpow_le_size_noncommPermanent :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K : Type} [Field K],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {N : ℕ}, 2 ≤ N →
          ∀ c : Circuit (arithSignature K) (N * N) 1,
            c.noncommPolynomial 0 = noncommPermanent K N →
            (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ) :=
  ⟨1 / 6000000, by norm_num, fun {K} _ hP {N} hN c hc =>
    two_rpow_const_of_two_le_and_threshold (two_le_size_of_noncommPermanent hN c hc) fun hbig =>
      two_rpow_div_seven_le_size_noncommPermanent hP hbig c hc⟩

/-- **Raz Theorem 4 (`2 ^ Ω(N)` circuit-size lower bound for `cayleyDeterminant`)**
([Raz2026NonCommutative], Theorem 4, §5.5, pp. 17–18): there exists a universal constant `α > 0`
(independent of `K` and `N ≥ 2`, valid over every field including `char K = 2`) such that whenever
2D Euclidean distance is a wire price over `K`, every circuit computing `cayleyDeterminant K N` has
size at least `2 ^ (α * N)`. -/
theorem exists_const_two_rpow_le_size_cayleyDeterminant :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K : Type} [Field K],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {N : ℕ}, 2 ≤ N →
          ∀ c : Circuit (arithSignature K) (N * N) 1,
            c.noncommPolynomial 0 = cayleyDeterminant K N →
            (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ) :=
  ⟨1 / 6000000, by norm_num, fun {K} _ hP {N} hN c hc =>
    two_rpow_const_of_two_le_and_threshold (two_le_size_of_cayleyDeterminant hN c hc) fun hbig =>
      two_rpow_div_seven_le_size_cayleyDeterminant hP hbig c hc⟩

end PermDetLowerBounds

/-! ### Free non-commutative ring reduction and lower bounds -/

section FreeRingLowerBounds

private theorem map_const_of_letters_zero {K Z A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] (φ : FreeAlgebra K Z →ₐ[K] A) (r : FreeAlgebra K Z)
    (hzero : ∀ w ∈ ((basisFreeMonoid K Z).repr r).support, ∀ z ∈ w.toList, φ (ι K z) = 0) :
    φ r = algebraMap K A (coeff 1 r) := by
  classical
  have hrepr :
      ∑ w ∈ ((basisFreeMonoid K Z).repr r).support,
          ((basisFreeMonoid K Z).repr r w) • FreeMonoid.lift (ι K) w = r := by
    have h := (basisFreeMonoid K Z).linearCombination_repr r
    rw [Finsupp.linearCombination_apply] at h
    simpa only [Finsupp.sum, basisFreeMonoid_apply] using h
  have hterm : ∀ w ∈ ((basisFreeMonoid K Z).repr r).support, w ≠ 1 →
      φ (((basisFreeMonoid K Z).repr r w) • FreeMonoid.lift (ι K) w) = 0 := by
    intro w hw hne
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil w.toList
      fun h => hne (by rw [← FreeMonoid.ofList_toList w, h]; rfl)
    rw [map_smul, ← FreeMonoid.ofList_toList w,
      map_lift_ofList_eq_zero_of_exists φ w.toList ⟨z, hz, hzero w hw z hz⟩, smul_zero]
  conv_lhs => rw [← hrepr]
  rw [map_sum, coeff_def]
  by_cases h1 : (1 : FreeMonoid Z) ∈ ((basisFreeMonoid K Z).repr r).support
  · rw [sum_eq_single (1 : FreeMonoid Z) hterm (fun h => absurd h1 h), map_smul,
      show FreeMonoid.lift (ι K) (1 : FreeMonoid Z) = 1 from map_one _,
      show φ 1 = 1 from map_one φ, Algebra.algebraMap_eq_smul_one]
    rfl
  · rw [show (equivMonoidAlgebraFreeMonoid r).coeff (1 : FreeMonoid Z) = 0 from
      Finsupp.notMem_support_iff.mp h1, map_zero]
    exact sum_eq_zero fun w hw => hterm w hw fun heq => h1 (heq ▸ hw)

/-- **Free non-commutative ring reduction** ([Raz2026NonCommutative], Abstract and §1, pp. 1–2):
over any commutative semiring `K` and any infinite alphabet `Z`, any arithmetic circuit
`c : Circuit (arithSignature (FreeAlgebra K Z)) n 1` (allowing arbitrary non-commutative ring
constants from `FreeAlgebra K Z`) computing the function `x ↦ FreeAlgebra.lift K x f` in
`FreeAlgebra K Z` yields a scalar-constant circuit `c' : Circuit (arithSignature K) n 1` with the
**exact same size and multiplication count** such that `c'.noncommPolynomial 0 = f`. -/
theorem exists_scalar_circuit_of_freeAlgebra_eval {K Z : Type*} [CommSemiring K] [Infinite Z]
    {n : ℕ} {f : FreeAlgebra K (Fin n)}
    (c : Circuit (arithSignature (FreeAlgebra K Z)) n 1)
    (hc : ∀ x : Fin n → FreeAlgebra K Z,
      c.eval (arithInterpretation (FreeAlgebra K Z)) x 0 = FreeAlgebra.lift K x f) :
    ∃ c' : Circuit (arithSignature K) n 1,
      c'.noncommPolynomial 0 = f ∧
      c'.size = c.size ∧
      c'.program.cost ArithOp.mulCost = c.program.cost ArithOp.mulCost := by
  classical
  let used : Finset Z := univ.biUnion fun k : Fin c.size =>
    match (c.program.lines k).op with
    | .const r => ((basisFreeMonoid K Z).repr r).support.biUnion fun w => w.toList.toFinset
    | _ => ∅
  have : Infinite {z : Z // z ∉ used} :=
    Set.infinite_coe_iff.mpr (Set.Finite.infinite_compl used.finite_toSet)
  let emb := Infinite.natEmbedding {z : Z // z ∉ used}
  let u : Fin n → Z := fun j => (emb j.val).val
  have hu_inj : Function.Injective u := fun _ _ heq => Fin.ext (emb.injective (Subtype.ext heq))
  let φ : FreeAlgebra K Z →ₐ[K] FreeAlgebra K (Fin n) :=
    FreeAlgebra.lift K (Function.extend u (ι K) 0)
  have hφ_u (j : Fin n) : φ (ι K (u j)) = ι K j := by rw [lift_ι_apply, hu_inj.extend_apply]
  let impl : ∀ op : ArithOp (FreeAlgebra K Z), Circuit (arithSignature K) (ArithOp.arity _ op) 1
    | .add => Circuit.oneGate .add id
    | .mul => Circuit.oneGate .mul id
    | .const r => Circuit.oneGate (.const (coeff 1 r)) Fin.elim0
  let J : Interpretation (arithSignature (FreeAlgebra K Z)) (FreeAlgebra K (Fin n)) :=
    arithInterpretationWith (FreeAlgebra K Z) fun r =>
      algebraMap K (FreeAlgebra K (Fin n)) (coeff 1 r)
  have hsim : ∀ op, (impl op).Computes
      (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n)))) (single (J op)) :=
    fun op x => funext fun o => by fin_cases o; cases op <;> simp [impl, J, Circuit.eval_oneGate]
  have hrel :
      φ (c.eval (arithInterpretation (FreeAlgebra K Z)) (fun j => ι K (u j)) 0) =
        c.eval J (ι K) 0 := by
    refine c.program.trace_rel (fun a b => φ a = b) hφ_u (fun k a b hab => ?_) (c.outputs 0)
    have hstep (op : ArithOp (FreeAlgebra K Z)) (hop : (c.program.lines k).op = op)
        (a' : Fin (ArithOp.arity _ op) → FreeAlgebra K Z)
        (b' : Fin (ArithOp.arity _ op) → FreeAlgebra K (Fin n)) (hab' : ∀ i, φ (a' i) = b' i) :
        φ (arithInterpretation (FreeAlgebra K Z) op a') = J op b' := by
      cases op with
      | add => simp [arithInterpretation, J, hab' 0, hab' 1]
      | mul => simp [arithInterpretation, J, hab' 0, hab' 1]
      | const r =>
        simp only [arithInterpretation, arithInterpretationWith_const, id_eq, J]
        refine map_const_of_letters_zero φ r fun w hw z hz => ?_
        have hmem : z ∈ used := mem_biUnion.mpr ⟨k, mem_univ k, by
          rw [hop]; exact mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hz⟩⟩
        rw [lift_ι_apply, Function.extend_apply' _ _ _ fun ⟨j, hj⟩ =>
          (emb j.val).property (by change u j ∈ used; rwa [hj])]
        rfl
    exact hstep (c.program.lines k).op rfl a b hab
  refine ⟨c.simulate impl, ?_, ?_, ?_⟩
  · rw [Circuit.noncommPolynomial_eq_eval, congrFun (congrFun (c.eval_simulate impl hsim) (ι K)) 0,
      ← hrel, hc (fun j => ι K (u j))]
    have hcomp : φ.comp (FreeAlgebra.lift K fun j : Fin n => ι K (u j)) = AlgHom.id K _ :=
      FreeAlgebra.hom_ext (funext fun j => by simp [hφ_u])
    exact congrArg (fun ψ : FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (Fin n) => ψ f) hcomp
  · change c.program.cost (fun op => (impl op).size) = c.size
    rw [show (fun op => (impl op).size) = fun _ => 1 from funext fun op => by cases op <;> rfl,
      Program.cost_const, one_mul]
  · change (c.program.simulateProgram impl).cost ArithOp.mulCost = _
    rw [Program.cost_simulateProgram]
    exact congrArg c.program.cost (funext fun op => by cases op <;> rfl)

/-- **Free non-commutative ring corollary of Raz Theorem 3** ([Raz2026NonCommutative], Abstract,
§1, and Theorem 3, pp. 1–2 and 16–17): over any free non-commutative ring `R = FreeAlgebra K Z`
(`Infinite Z`) whose base field `K` satisfies 2D Euclidean pricing, every circuit computing
`x ↦ FreeAlgebra.lift K x (doubled K (Fin n) k)` (`n ≥ 2`, `k ≥ 1`) has size `≥ n ^ (α * (2 * k))`.
-/
theorem exists_const_rpow_le_size_doubled_freeAlgebra :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K Z : Type} [Field K] [Infinite Z],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
          ∀ c : Circuit (arithSignature (FreeAlgebra K Z)) n 1,
            (∀ x : Fin n → FreeAlgebra K Z,
              c.eval (arithInterpretation (FreeAlgebra K Z)) x 0 =
                FreeAlgebra.lift K x (doubled K (Fin n) k)) →
            (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_const_rpow_le_size_doubled
  refine ⟨α, hα, fun {K Z} _ _ hP {n k} hn hk c hc => ?_⟩
  obtain ⟨c', hc', hsz, -⟩ := exists_scalar_circuit_of_freeAlgebra_eval c hc
  rw [← hsz]
  exact hbound hP hn hk c' hc'

/-- **Free non-commutative ring corollary of Raz Theorem 4 (`noncommPermanent`)**
([Raz2026NonCommutative], Abstract, §1, and Theorem 4, pp. 1–2 and 17–18). -/
theorem exists_const_two_rpow_le_size_noncommPermanent_freeAlgebra :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K Z : Type} [Field K] [Infinite Z],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {N : ℕ}, 2 ≤ N →
          ∀ c : Circuit (arithSignature (FreeAlgebra K Z)) (N * N) 1,
            (∀ x : Fin (N * N) → FreeAlgebra K Z,
              c.eval (arithInterpretation (FreeAlgebra K Z)) x 0 =
                FreeAlgebra.lift K x (noncommPermanent K N)) →
            (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_const_two_rpow_le_size_noncommPermanent
  refine ⟨α, hα, fun {K Z} _ _ hP {N} hN c hc => ?_⟩
  obtain ⟨c', hc', hsz, -⟩ := exists_scalar_circuit_of_freeAlgebra_eval c hc
  rw [← hsz]
  exact hbound hP hN c' hc'

/-- **Free non-commutative ring corollary of Raz Theorem 4 (`cayleyDeterminant`)**
([Raz2026NonCommutative], Abstract, §1, and Theorem 4, pp. 1–2 and 17–18), valid over every field
including `char K = 2`. -/
theorem exists_const_two_rpow_le_size_cayleyDeterminant_freeAlgebra :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K Z : Type} [Field K] [Infinite Z],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {N : ℕ}, 2 ≤ N →
          ∀ c : Circuit (arithSignature (FreeAlgebra K Z)) (N * N) 1,
            (∀ x : Fin (N * N) → FreeAlgebra K Z,
              c.eval (arithInterpretation (FreeAlgebra K Z)) x 0 =
                FreeAlgebra.lift K x (cayleyDeterminant K N)) →
            (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_const_two_rpow_le_size_cayleyDeterminant
  refine ⟨α, hα, fun {K Z} _ _ hP {N} hN c hc => ?_⟩
  obtain ⟨c', hc', hsz, -⟩ := exists_scalar_circuit_of_freeAlgebra_eval c hc
  rw [← hsz]
  exact hbound hP hN c' hc'

end FreeRingLowerBounds

/-! ### Unconditional `TwoCases` bridge -/

section TwoCasesBridge

/-- The flat hypothesis `Separation.TwoCases.FlatCase K` immediately implies 2D Euclidean pricing
`IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)`. -/
theorem isPrice_euclideanTwo_of_flatCase {K : Type} [Field K]
    (hK : Separation.TwoCases.FlatCase K) :
    IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :=
  isPrice_of_finset fun A => hK 2 A Subtype.val

/-- **Unconditional dichotomy over every field `K`**: combining
`Separation.TwoCases.flatCase_or_contractingCase` with Raz's lower bounds yields that over every
field `K`, either `Separation.TwoCases.ContractingCase K` holds, or there is a universal constant
`α > 0` such that all three exponential lower bounds (`doubled`, `noncommPermanent`,
`cayleyDeterminant`) hold over `K` (and over every free non-commutative ring `FreeAlgebra K Z` with
`[Infinite Z]`). -/
theorem raz_lower_bounds_or_contractingCase (K : Type) [Field K] :
    Separation.TwoCases.ContractingCase K ∨
      ∃ α : ℝ, 0 < α ∧
        (∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → ∀ c : Circuit (arithSignature K) n 1,
          c.noncommPolynomial 0 = doubled K (Fin n) k →
          (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ)) ∧
        (∀ {N : ℕ}, 2 ≤ N → ∀ c : Circuit (arithSignature K) (N * N) 1,
          c.noncommPolynomial 0 = noncommPermanent K N →
          (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ)) ∧
        (∀ {N : ℕ}, 2 ≤ N → ∀ c : Circuit (arithSignature K) (N * N) 1,
          c.noncommPolynomial 0 = cayleyDeterminant K N →
          (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ)) := by
  rcases Separation.TwoCases.flatCase_or_contractingCase K with hFlat | hContract
  · right
    have hP := isPrice_euclideanTwo_of_flatCase hFlat
    obtain ⟨α₁, hα₁, hd⟩ := exists_const_rpow_le_size_doubled
    obtain ⟨α₂, hα₂, hp⟩ := exists_const_two_rpow_le_size_noncommPermanent
    obtain ⟨α₃, hα₃, hdet⟩ := exists_const_two_rpow_le_size_cayleyDeterminant
    let α := min α₁ (min α₂ α₃)
    have hα : 0 < α := lt_min hα₁ (lt_min hα₂ hα₃)
    refine ⟨α, hα, ?_, ?_, ?_⟩
    · intro n k hn hk c hc
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))).trans (hd hP hn hk c hc)
    · intro N hN c hc
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          (by positivity))).trans (hp hP hN c hc)
    · intro N hN c hc
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          (by positivity))).trans (hdet hP hN c hc)
  · exact Or.inl hContract

end TwoCasesBridge

end Cslib.Circuits.Arithmetic
