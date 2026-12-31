/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.VSBR
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplication-balanced arithmetic circuits and degree-cut decomposition

This module formalizes homogeneous multiplication-balanced (`×`-balanced) `{+, ×, ⊙}` arithmetic
circuits and Tavenas's balancing and degree-cut theorems over any commutative semiring `K`
[Tavenas2015, §§4-6, pp. 6-12], strengthening [AgrawalVinay2008] and building directly on
`HomogCircuit`, `frontier`, and `partialPoly` from `VSBR.lean` [ValiantSkyumBerkowitzRackoff1983]:

1. **Multiplication-balanced circuits (`MulBalancedCircuit`)**: a homogeneous circuit over
   `balancedSignature K` (`const`, unbounded-fan-in `add`, scalar `smul`, and `mul` of fan-in at
   most `5`) in which every multiplication gate `k` satisfies `∑ j, deg (w j) = deg k` and
   `2 * deg (w j) ≤ deg k` for every child `j` ([Tavenas2015, §4, Def. 4, p. 6]). Every wire
   computes a homogeneous polynomial of its syntactic degree (`isHomogeneous_wirePoly`).
2. **Balancing without parse trees (`exists_mulBalancedCircuit_of_homogCircuit`)**: every
   syntactically homogeneous fan-in-two circuit `H : HomogCircuit K n` of size `S` compiles into
   an equivalent `MulBalancedCircuit K n` of size `≤ (S + n + 1) ^ 4` (strengthening the
   `s ^ 6 + s ^ 4 + 1` bound of [Tavenas2015, §4 Prop. 3 & §5, pp. 7-9]). The proof uses
   `HomogCircuit.wirePoly_eq_sum_frontier` (fan-in-3 split at `D / 2`) and
   `HomogCircuit.partialPoly_eq_sum_frontier` (fan-in-3 or fan-in-5 split at `deg v + (D - 1) / 2`)
   directly, avoiding parse trees.
3. **Active-variable restriction (`exists_restricted_arithCircuit`)**: any fan-in-two circuit `c`
   of size `s` in `n` variables factors through an injective variable map `ι : Fin m → Fin n` with
   `m ≤ min n (2 * s + 1)` and a circuit `c'` of the same size `s`, eliminating dependence on
   unused ambient variables.
4. **Degree-`t` cut decomposition (`cutPoly`, `cutDeg`)**: replacing wires of positive degree `< t`
   by formal variables `Y_v` expresses `B.wirePoly w` as `aeval B.wirePoly (B.cutPoly t w)`
   (`aeval_cutPoly`), weighted-homogeneous of weight `B.deg w` (`isWeightedHomogeneous_cutPoly`),
   with syntactic degree bound `t * B.cutDeg t w + 3 * t ≤ 8 * B.deg w` for every wire of degree
   `≥ t` (`mul_cutDeg_add_three_mul_le`). At `t = ⌈d / a⌉` (`1 ≤ a`), this yields
   `B.cutDeg t w ≤ 8 * a` (`cutDeg_le_eight_mul`), recovering the `15 * a` bound of
   [Tavenas2015, §6 Lemma 3, pp. 10-12] by direct wire induction without parse trees.

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthReduction.BalancedOp`,
  `Cslib.Circuits.Arithmetic.DepthReduction.balancedSignature`,
  `Cslib.Circuits.Arithmetic.DepthReduction.balancedInterpretationWith`: operations, signature, and
  algebraic interpretation for `{+, ×, ⊙}` circuits.
* `Cslib.Circuits.Arithmetic.DepthReduction.BalancedLineOk`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit`: gate-level homogeneity and
  `×`-balance condition, and homogeneous `×`-balanced circuits.
* `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.wirePoly`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.polynomial`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.outDeg`: formal wire and output
  polynomials and output syntactic degree.
* `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.cutPoly`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.cutDeg`: formal upper-circuit
  polynomial and syntactic degree under a degree-`t` cut.

## Main results

* `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.isHomogeneous_wirePoly`: every wire
  computes a homogeneous polynomial of its syntactic degree.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_mulBalancedCircuit_of_homogCircuit`: Tavenas
  Proposition 3 (parse-tree-free balancing of any `HomogCircuit` with `size ≤ (S + n + 1) ^ 4`).
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_restricted_arithCircuit`: restricting a
  fan-in-two arithmetic circuit to at most `min n (2 * c.size + 1)` active variables.
* `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.aeval_cutPoly`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.isWeightedHomogeneous_cutPoly`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.totalDegree_cutPoly_le`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.cutPoly_support_deg`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.mul_cutDeg_add_three_mul_le`,
  `Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.cutDeg_le_eight_mul`: exact
  degree-cut identities and wire-induction degree bound.

## References

* [S. Tavenas, *Improved bounds for reduction to depth 4 and depth 3*][Tavenas2015],
  arXiv:1304.5777v2, §4 Def. 4 & Prop. 3 (pp. 6-7), §5 (pp. 7-9), and §6 Lemma 3 (pp. 10-12).
* [M. Agrawal, V. Vinay, *Arithmetic Circuits: A Chasm at Depth Four*][AgrawalVinay2008]
* [L. G. Valiant, S. Skyum, S. Berkowitz, C. Rackoff, *Fast Parallel Computation of Polynomials
  Using Few Processors*][ValiantSkyumBerkowitzRackoff1983]
* Reuses `HomogCircuit`, `frontier`, `partialPoly`, `wirePoly_eq_sum_frontier`, and
  `partialPoly_eq_sum_frontier` from
  `CslibFrontier/Computability/Circuit/Arithmetic/DepthReduction/VSBR.lean` (author: Karn Seth),
  and total-degree lemmas from `CslibFrontier/Foundations/Data/MvPolynomial/Degrees.lean`
  (authors: Samuel Schlesinger, lean-canny contributors, Erik Demaine).
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthReduction

open Finset MvPolynomial

universe u

/-! ### 1. Operations, signature, and `MulBalancedCircuit` -/

/-- Operations of a `{+, ×, ⊙}` arithmetic circuit ([Tavenas2015, §2 Def. 1 & §4 Def. 4]):
constants, unbounded-fan-in additions, scalar multiplications `⊙`, and multi-arity
multiplications. -/
inductive BalancedOp (K : Type u) : Type u
  /-- Constant gate `a`. -/
  | const (a : K)
  /-- Unbounded-fan-in sum gate of arity `m`. -/
  | add (m : ℕ)
  /-- Scalar multiplication gate `c ⊙ x` (arity `1`). -/
  | smul (c : K)
  /-- Multi-arity product gate of arity `m`. -/
  | mul (m : ℕ)

/-- Arity of each `BalancedOp` gate. -/
abbrev BalancedOp.arity {K : Type u} : BalancedOp K → ℕ
  | .const _ => 0
  | .add m => m
  | .smul _ => 1
  | .mul m => m

/-- Circuit signature for `{+, ×, ⊙}` circuits over `K`. -/
abbrev balancedSignature (K : Type u) : Signature.{u} :=
  ⟨BalancedOp K, BalancedOp.arity⟩

/-- Interpretation of `balancedSignature K` into a commutative semiring `R` via `constant`. -/
@[expose] def balancedInterpretationWith (K : Type u) {R : Type*} [CommSemiring R]
    (constant : K → R) : Interpretation (balancedSignature K) R
  | .const a, _ => constant a
  | .add _, x => ∑ j, x j
  | .smul c, x => constant c * x 0
  | .mul _, x => ∏ j, x j

/-- Constant gates evaluate to `constant a`. -/
@[simp, scoped grind =]
theorem balancedInterpretationWith_const (K : Type u) {R : Type*} [CommSemiring R]
    (constant : K → R) (a : K) (x : Fin 0 → R) :
    balancedInterpretationWith K constant (.const a) x = constant a := rfl

/-- Addition gates evaluate to the sum of their inputs. -/
@[simp, scoped grind =]
theorem balancedInterpretationWith_add (K : Type u) {R : Type*} [CommSemiring R]
    (constant : K → R) (m : ℕ) (x : Fin m → R) :
    balancedInterpretationWith K constant (.add m) x = ∑ j, x j := rfl

/-- Scalar multiplication gates evaluate to `constant c * x 0`. -/
@[simp, scoped grind =]
theorem balancedInterpretationWith_smul (K : Type u) {R : Type*} [CommSemiring R]
    (constant : K → R) (c : K) (x : Fin 1 → R) :
    balancedInterpretationWith K constant (.smul c) x = constant c * x 0 := rfl

/-- Multiplication gates evaluate to the product of their inputs. -/
@[simp, scoped grind =]
theorem balancedInterpretationWith_mul (K : Type u) {R : Type*} [CommSemiring R]
    (constant : K → R) (m : ℕ) (x : Fin m → R) :
    balancedInterpretationWith K constant (.mul m) x = ∏ j, x j := rfl

/-- Gate-level homogeneity and `×`-balance predicate ([Tavenas2015, §4 Def. 4, p. 6]):
nonzero constants have degree `0`, additions and scalar multiplications preserve degree `d`,
and multiplications have fan-in `≤ 5`, child degree sum `d`, and every child of degree `≤ d / 2`. -/
@[expose] def BalancedLineOk {K : Type u} [Zero K] {n g : ℕ}
    (deg : Wire n g → ℕ) (line : Line (balancedSignature K) n g) (d : ℕ) : Prop :=
  match line with
  | ⟨.const a, _⟩ => a = 0 ∨ d = 0
  | ⟨.add _, w⟩ => ∀ j, deg (w j) = d
  | ⟨.smul _, w⟩ => deg (w 0) = d
  | ⟨.mul m, w⟩ => m ≤ 5 ∧ (∑ j, deg (w j) = d) ∧ ∀ j, 2 * deg (w j) ≤ d

/-- `BalancedLineOk` characterization for constant gates. -/
@[simp, scoped grind =]
theorem balancedLineOk_const_iff {K : Type u} [Zero K] {n g : ℕ}
    {deg : Wire n g → ℕ} {a : K} {w : Fin 0 → Wire n g} {d : ℕ} :
    BalancedLineOk deg (⟨.const a, w⟩ : Line (balancedSignature K) n g) d ↔ a = 0 ∨ d = 0 := Iff.rfl

/-- `BalancedLineOk` characterization for addition gates. -/
@[simp]
theorem balancedLineOk_add_iff {K : Type u} [Zero K] {n g m : ℕ}
    {deg : Wire n g → ℕ} {w : Fin m → Wire n g} {d : ℕ} :
    BalancedLineOk deg (⟨.add m, w⟩ : Line (balancedSignature K) n g) d ↔ ∀ j, deg (w j) = d :=
  Iff.rfl

/-- `BalancedLineOk` characterization for scalar multiplication gates. -/
@[simp, scoped grind =]
theorem balancedLineOk_smul_iff {K : Type u} [Zero K] {n g : ℕ}
    {deg : Wire n g → ℕ} {c : K} {w : Fin 1 → Wire n g} {d : ℕ} :
    BalancedLineOk deg (⟨.smul c, w⟩ : Line (balancedSignature K) n g) d ↔ deg (w 0) = d := Iff.rfl

/-- `BalancedLineOk` characterization for multiplication gates. -/
@[simp]
theorem balancedLineOk_mul_iff {K : Type u} [Zero K] {n g m : ℕ}
    {deg : Wire n g → ℕ} {w : Fin m → Wire n g} {d : ℕ} :
    BalancedLineOk deg (⟨.mul m, w⟩ : Line (balancedSignature K) n g) d ↔
      m ≤ 5 ∧ (∑ j, deg (w j) = d) ∧ ∀ j, 2 * deg (w j) ≤ d :=
  Iff.rfl

/-- A homogeneous `×`-balanced `{+, ×, ⊙}` arithmetic circuit over `K` in `n` variables
([Tavenas2015, §4 Def. 4, p. 6]). -/
structure MulBalancedCircuit (K : Type u) [Zero K] (n : ℕ) where
  /-- Underlying single-output circuit over `balancedSignature K`. -/
  circuit : Circuit (balancedSignature K) n 1
  /-- Syntactic homogeneous degree assigned to each wire. -/
  deg : Wire n circuit.size → ℕ
  /-- Every input variable has syntactic degree `1`. -/
  deg_input : ∀ i : Fin n, deg (.input i) = 1
  /-- Every gate satisfies homogeneity and `×`-balance. -/
  deg_gate : ∀ k : Fin circuit.size,
    BalancedLineOk deg (circuit.program.lines k) (deg (.gate k))

namespace MulBalancedCircuit

/-- The syntactic degree of the output wire of `B`. -/
@[expose] def outDeg {K : Type u} [Zero K] {n : ℕ} (B : MulBalancedCircuit K n) : ℕ :=
  B.deg (B.circuit.outputs 0)

variable {K : Type u} [CommSemiring K] {n : ℕ}

/-- The formal polynomial computed at wire `w` of a `MulBalancedCircuit`. -/
@[expose] noncomputable def wirePoly (B : MulBalancedCircuit K n) (w : Wire n B.circuit.size) :
    MvPolynomial (Fin n) K :=
  B.circuit.program.trace (balancedInterpretationWith K MvPolynomial.C) X w

/-- Input wire `i` computes `X i`. -/
@[simp, scoped grind =]
theorem wirePoly_input (B : MulBalancedCircuit K n) (i : Fin n) :
    B.wirePoly (.input i) = X i := rfl

/-- Gate `k` computes the interpretation of its line applied to its input wire polynomials. -/
theorem wirePoly_gate (B : MulBalancedCircuit K n) (k : Fin B.circuit.size) :
    B.wirePoly (.gate k) =
      balancedInterpretationWith K (MvPolynomial.C : K → MvPolynomial (Fin n) K)
        (B.circuit.program.lines k).op
        (fun j => B.wirePoly ((B.circuit.program.lines k).wires j)) :=
  B.circuit.program.trace_gate (balancedInterpretationWith K MvPolynomial.C) X k

/-- The formal polynomial computed at the output wire of `B`. -/
@[expose] noncomputable def polynomial (B : MulBalancedCircuit K n) : MvPolynomial (Fin n) K :=
  B.wirePoly (B.circuit.outputs 0)

/-- Every wire of a `MulBalancedCircuit` computes a homogeneous polynomial of its syntactic
degree. -/
theorem isHomogeneous_wirePoly (B : MulBalancedCircuit K n) (w : Wire n B.circuit.size) :
    (B.wirePoly w).IsHomogeneous (B.deg w) := by
  refine B.circuit.program.wire_induction
    (P := fun w => (B.wirePoly w).IsHomogeneous (B.deg w))
    (fun i => by
      rw [B.wirePoly_input, B.deg_input]
      exact isHomogeneous_X K i)
    (fun k ih => ?_) w
  rw [B.wirePoly_gate]
  have hdg := B.deg_gate k
  cases hline : B.circuit.program.lines k with
  | mk op ws =>
    rw [hline] at hdg ih
    cases op with
    | const a =>
      rw [balancedInterpretationWith_const]
      rcases hdg with rfl | h0
      · simpa using isHomogeneous_zero (Fin n) K _
      · simpa [h0] using isHomogeneous_C (Fin n) a
    | add m =>
      rw [balancedInterpretationWith_add]
      exact IsHomogeneous.sum _ _ _ fun j _ => hdg j ▸ ih j
    | smul c =>
      rw [balancedInterpretationWith_smul]
      exact (hdg ▸ ih 0).C_mul c
    | mul m =>
      rw [balancedInterpretationWith_mul, ← hdg.2.1]
      exact IsHomogeneous.prod _ _ _ fun j _ => ih j

end MulBalancedCircuit

/-! ### 2. Tavenas Proposition 3: balancing a `HomogCircuit` without parse trees -/

section Balancing

/-- Internal incremental builder for `MulBalancedCircuit`. -/
private structure BalancedProg (K : Type u) [CommSemiring K] (n : ℕ) where
  size : ℕ
  program : Program (balancedSignature K) n size
  deg : Wire n size → ℕ
  deg_input : ∀ i : Fin n, deg (.input i) = 1
  deg_gate : ∀ k : Fin size, BalancedLineOk deg (program.lines k) (deg (.gate k))

private def BalancedProg.empty (K : Type u) [CommSemiring K] (n : ℕ) : BalancedProg K n where
  size := 0
  program := .empty
  deg
    | .input _ => 1
    | .gate k => Fin.elim0 k
  deg_input _ := rfl
  deg_gate k := Fin.elim0 k

private theorem balancedLineOk_mapWires {K : Type u} [Zero K] {n g₁ g₂ : ℕ}
    {deg₁ : Wire n g₁ → ℕ} {deg₂ : Wire n g₂ → ℕ} {f : Wire n g₁ → Wire n g₂}
    (hf : ∀ w, deg₂ (f w) = deg₁ w) {line : Line (balancedSignature K) n g₁} {d : ℕ}
    (hd : BalancedLineOk deg₁ line d) :
    BalancedLineOk deg₂ (line.mapWires f) d := by
  cases line with
  | mk op ws =>
    cases op with
    | const _ => exact hd
    | add _ =>
      intro j
      exact (hf (ws j)).trans (hd j)
    | smul _ => exact (hf (ws 0)).trans hd
    | mul _ =>
      refine ⟨hd.1, ?_, fun j => ?_⟩
      · simpa only [Line.mapWires, Function.comp_apply, hf] using hd.2.1
      · change 2 * deg₂ (f (ws j)) ≤ d
        rw [hf]
        exact hd.2.2 j

private def BalancedProg.addGate {K : Type u} [CommSemiring K] {n : ℕ}
    (P : BalancedProg K n) (line : Line (balancedSignature K) n P.size) (d : ℕ)
    (hd : BalancedLineOk P.deg line d) : BalancedProg K n where
  size := P.size + 1
  program := P.program.gate line
  deg
    | .input _ => 1
    | .gate k => Fin.lastCases d (fun j => P.deg (.gate j)) k
  deg_input _ := rfl
  deg_gate k := by
    have hcast : ∀ w : Wire n P.size,
        (match Wire.Renaming.castSucc w with
          | .input _ => 1
          | .gate j => Fin.lastCases d (fun j => P.deg (.gate j)) j) = P.deg w := fun w => by
      cases w with
      | input i => exact (P.deg_input i).symm
      | gate j => exact Fin.lastCases_castSucc j
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Program.lines_gate_last, Fin.lastCases_last]
      exact balancedLineOk_mapWires hcast hd
    · simp only [Program.lines_gate_castSucc, Fin.lastCases_castSucc]
      exact balancedLineOk_mapWires hcast (P.deg_gate j)

private def BalancedProg.HasComp {K : Type u} [CommSemiring K] {n : ℕ}
    (P : BalancedProg K n) (r : ℕ) (p : MvPolynomial (Fin n) K) : Prop :=
  ∃ w : Wire n P.size,
    P.program.trace (balancedInterpretationWith K C) X w = p ∧ P.deg w = r

private def BalancedProg.Extends {K : Type u} [CommSemiring K] {n : ℕ}
    (P₁ P₂ : BalancedProg K n) : Prop :=
  ∀ r p, P₁.HasComp r p → P₂.HasComp r p

private theorem BalancedProg.Extends.refl {K : Type u} [CommSemiring K] {n : ℕ}
    (P : BalancedProg K n) : P.Extends P :=
  fun _ _ h => h

private theorem BalancedProg.Extends.trans {K : Type u} [CommSemiring K] {n : ℕ}
    {P₁ P₂ P₃ : BalancedProg K n} (h₁ : P₁.Extends P₂) (h₂ : P₂.Extends P₃) : P₁.Extends P₃ :=
  fun r p h => h₂ r p (h₁ r p h)

private theorem BalancedProg.exists_addGate {K : Type u} [CommSemiring K] {n : ℕ}
    (P : BalancedProg K n) (line : Line (balancedSignature K) n P.size) (d : ℕ)
    (hd : BalancedLineOk P.deg line d) :
    ∃ Q : BalancedProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧
      Q.HasComp d (balancedInterpretationWith K C line.op
        fun j => P.program.trace (balancedInterpretationWith K C) X (line.wires j)) := by
  refine ⟨P.addGate line d hd, fun r p ⟨w, hw, hdeg⟩ => ?_, rfl,
    ⟨.gate (Fin.last P.size), by simp only [BalancedProg.addGate, Program.trace_gate_last],
      by simp only [BalancedProg.addGate, Fin.lastCases_last]⟩⟩
  refine ⟨w.castSucc,
    by simpa only [BalancedProg.addGate, Program.trace_gate_castSucc] using hw, ?_⟩
  cases w with
  | input i => exact (P.deg_input i).symm.trans hdeg
  | gate j =>
    simpa only [BalancedProg.addGate, Wire.castSucc_gate, Fin.lastCases_castSucc] using hdeg

private theorem BalancedProg.exists_addSumList {K : Type u} [CommSemiring K] {n : ℕ}
    (P : BalancedProg K n) (r : ℕ) (L : List (MvPolynomial (Fin n) K))
    (hL : ∀ p ∈ L, P.HasComp r p) :
    ∃ Q : BalancedProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧ Q.HasComp r L.sum := by
  choose ws hws hdeg using fun j : Fin L.length => hL L[j] (List.getElem_mem j.isLt)
  let line : Line (balancedSignature K) n P.size := ⟨.add L.length, ws⟩
  obtain ⟨Q, hE, hsz, hcomp⟩ := P.exists_addGate line r hdeg
  have hsum : (∑ j : Fin L.length, L[j]) = L.sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum List.ofFn_getElem
  exact ⟨Q, hE, hsz, by simpa only [line, balancedInterpretationWith_add, hws, hsum] using hcomp⟩

private theorem BalancedProg.exists_addMulTuple {K : Type u} [CommSemiring K] {n : ℕ}
    (P : BalancedProg K n) {m d : ℕ} (hm : m ≤ 5) (degs : Fin m → ℕ)
    (ps : Fin m → MvPolynomial (Fin n) K) (hsum : ∑ j, degs j = d)
    (hbal : ∀ j, 2 * degs j ≤ d) (hps : ∀ j, P.HasComp (degs j) (ps j)) :
    ∃ Q : BalancedProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧ Q.HasComp d (∏ j, ps j) := by
  choose ws hws hdeg using hps
  let line : Line (balancedSignature K) n P.size := ⟨.mul m, ws⟩
  obtain ⟨Q, hE, hsz, hcomp⟩ := P.exists_addGate line d
    ⟨hm, by simpa [hdeg] using hsum, fun j => by simpa [hdeg] using hbal j⟩
  exact ⟨Q, hE, hsz, by simpa only [line, balancedInterpretationWith_mul, hws] using hcomp⟩

private theorem BalancedProg.exists_extend_batch {K : Type u} [CommSemiring K] {n : ℕ}
    (P : BalancedProg K n) {α : Type*} (L : List α) (degOf : α → ℕ)
    (val : α → MvPolynomial (Fin n) K) (G : ℕ)
    (hstep : ∀ a ∈ L, ∀ Q : BalancedProg K n, P.Extends Q →
      ∃ Q' : BalancedProg K n, Q.Extends Q' ∧ Q'.size ≤ Q.size + G ∧
        Q'.HasComp (degOf a) (val a)) :
    ∃ Q : BalancedProg K n, P.Extends Q ∧ Q.size ≤ P.size + L.length * G ∧
      ∀ a ∈ L, Q.HasComp (degOf a) (val a) := by
  induction L with
  | nil => exact ⟨P, .refl P, by simp, fun _ h => by cases h⟩
  | cons a tl ih =>
    obtain ⟨Q₁, hE₁, hsz₁, htl⟩ := ih fun b hb => hstep b (List.mem_cons_of_mem a hb)
    obtain ⟨Q₂, hE₂, hsz₂, ha⟩ := hstep a List.mem_cons_self Q₁ hE₁
    refine ⟨Q₂, hE₁.trans hE₂, ?_, fun b hb => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hE₂ _ _ (htl b hb')

private theorem BalancedProg.exists_addDegLeOne {K : Type u} [CommSemiring K] {n : ℕ}
    (P : BalancedProg K n) {r : ℕ} {p : MvPolynomial (Fin n) K}
    (hp : p.IsHomogeneous r) (hr : r ≤ 1) :
    ∃ Q : BalancedProg K n, P.Extends Q ∧ Q.size ≤ P.size + n + 1 ∧ Q.HasComp r p := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · obtain ⟨Q, hE, hsz, hc⟩ := P.exists_addGate ⟨.const (p.coeff 0), Fin.elim0⟩ 0 (Or.inr rfl)
    have hp0 : p = C (p.coeff 0) := by simpa using (homogeneousComponent_of_mem hp (m := 0)).symm
    exact ⟨Q, hE, by omega, hp0 ▸ hc⟩
  · let term (i : Fin n) : MvPolynomial (Fin n) K := C (p.coeff (Finsupp.single i 1)) * X i
    obtain ⟨Q₁, hE₁, hsz₁, hterms⟩ := P.exists_extend_batch (List.finRange n) (fun _ => 1) term 1
      fun i _ Q _ => by
        obtain ⟨Q', hE', hsz', hc'⟩ :=
          Q.exists_addGate ⟨.smul (p.coeff (Finsupp.single i 1)), fun _ => .input i⟩ 1
            (Q.deg_input i)
        exact ⟨Q', hE', by omega, by simpa [term] using hc'⟩
    obtain ⟨Q₂, hE₂, hsz₂, hsum⟩ := Q₁.exists_addSumList 1 (List.ofFn term) fun q hq => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact hterms i (List.mem_finRange i)
    have hsum_eq : (List.ofFn term).sum = p := by
      rw [List.sum_ofFn, p.as_sum]
      have hsub : p.support ⊆ Finset.univ.image (fun i : Fin n => Finsupp.single i 1) := by
        intro e he
        have hdeg1 : ∑ i ∈ e.support, e i = 1 := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp he)
        obtain ⟨i, hi⟩ : e.support.Nonempty :=
          Finset.nonempty_of_ne_empty fun h => by simp [h] at hdeg1
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Finsupp.ext fun j => ?_⟩
        have hsum_i := Finset.add_sum_erase e.support e hi
        have hei : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hzero : ∀ k ∈ e.support.erase i, e k = 0 := Finset.sum_eq_zero_iff.mp (by omega)
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hji]
          exact if hj : j ∈ e.support then (hzero j (Finset.mem_erase.mpr ⟨hji, hj⟩)).symm
            else (Finsupp.notMem_support_iff.mp hj).symm
      rw [Finset.sum_subset hsub fun e _ hne => by simp [MvPolynomial.notMem_support_iff.mp hne],
        Finset.sum_image fun _ _ _ _ h => by simpa [Finsupp.single_eq_single_iff] using h]
      exact Finset.sum_congr rfl fun i _ => by simp [term, monomial_eq, Finsupp.prod_single_index]
    rw [List.length_finRange, mul_one] at hsz₁
    exact ⟨Q₂, hE₁.trans hE₂, by omega, hsum_eq ▸ hsum⟩

/-- Unified frontier-expansion helper: computes `p₁ * p₂ * H.wirePoly w` (with `p₁ = p₂ = 1` for
`wirePoly`, or the two prefix partial polynomials for the fan-in-5 case of `partialPoly`) using
`H.frontier (H.deg w / 2)` in at most `H.circuit.size + 1` gates. -/
private theorem exists_add_mul_wirePoly_frontier {K : Type u} [CommSemiring K] {n : ℕ}
    (H : HomogCircuit K n) (P : BalancedProg K n) {D : ℕ}
    (hW : ∀ x : Wire n H.circuit.size, H.deg x < D → P.HasComp (H.deg x) (H.wirePoly x))
    (hP : ∀ x y : Wire n H.circuit.size, 1 ≤ H.deg y → H.deg y ≤ H.deg x →
      H.deg x - H.deg y < D → P.HasComp (H.deg x - H.deg y) (H.partialPoly x y))
    {w : Wire n H.circuit.size} (hw2 : 2 ≤ H.deg w) (hwD : H.deg w ≤ D)
    {d₁ d₂ : ℕ} {p₁ p₂ : MvPolynomial (Fin n) K}
    (hd : d₁ + d₂ + H.deg w = D) (hb₁ : 2 * d₁ ≤ D) (hb₂ : 2 * d₂ ≤ D)
    (hp₁ : P.HasComp d₁ p₁) (hp₂ : P.HasComp d₂ p₂) :
    ∃ Q : BalancedProg K n, P.Extends Q ∧ Q.size ≤ P.size + H.circuit.size + 1 ∧
      Q.HasComp D (p₁ * p₂ * H.wirePoly w) := by
  let m := H.deg w / 2
  let F := (H.frontier m).filter fun j => H.deg (.gate j) ≤ H.deg w
  let term (j : Fin H.circuit.size) : MvPolynomial (Fin n) K :=
    p₁ * p₂ *
      (H.partialPoly w (.gate j) * H.wirePoly (H.heavyChild j) * H.wirePoly (H.lightChild j))
  obtain ⟨Q₁, hE₁, hsz₁, hterms⟩ := P.exists_extend_batch F.toList (fun _ => D) term 1
    fun j hj Q hEq => by
      have hj' := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
      have hjw : H.deg (.gate j) ≤ H.deg w := hj'.2
      obtain ⟨hjmul, hjg, hjh⟩ := (H.mem_frontier_iff m j).mp hj'.1
      have hjl := H.deg_lightChild_le_heavyChild hjmul
      have hjsum := H.deg_heavyChild_add_lightChild hjmul
      dsimp only [m] at hjg hjh
      have hdw : 2 * (H.deg w - H.deg (.gate j)) ≤ D := by omega
      have hdh : 2 * H.deg (H.heavyChild j) ≤ D := by omega
      let degs : Fin 5 → ℕ
        | 0 => d₁
        | 1 => d₂
        | 2 => H.deg w - H.deg (.gate j)
        | 3 => H.deg (H.heavyChild j)
        | 4 => H.deg (H.lightChild j)
      let ps : Fin 5 → MvPolynomial (Fin n) K
        | 0 => p₁
        | 1 => p₂
        | 2 => H.partialPoly w (.gate j)
        | 3 => H.wirePoly (H.heavyChild j)
        | 4 => H.wirePoly (H.lightChild j)
      obtain ⟨Q', hE', hsz', hmul⟩ := Q.exists_addMulTuple (d := D) le_rfl degs ps
        (by
          rw [Fin.sum_univ_five]
          change d₁ + d₂ + (H.deg w - H.deg (.gate j)) +
            H.deg (H.heavyChild j) + H.deg (H.lightChild j) = D
          omega)
        (fun r => by fin_cases r <;> dsimp [degs] <;> omega)
        (fun r => by
          fin_cases r
          · exact hEq _ _ hp₁
          · exact hEq _ _ hp₂
          · exact hEq _ _ (hP w (.gate j) (by omega) hjw (by omega))
          · exact hEq _ _ (hW _ (by omega))
          · exact hEq _ _ (hW _ (by omega)))
      refine ⟨Q', hE', by omega, ?_⟩
      rw [Fin.prod_univ_five] at hmul
      simpa [term, ps, mul_assoc] using hmul
  obtain ⟨Q₂, hE₂, hsz₂, hsum⟩ := Q₁.exists_addSumList D (F.toList.map term) fun q hq => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact hterms j hj
  have hFcard : F.card ≤ H.circuit.size := (Finset.card_le_univ F).trans_eq (Fintype.card_fin _)
  have hsum_eq : (F.toList.map term).sum = p₁ * p₂ * H.wirePoly w := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    change ∑ j ∈ F, _ = _
    rw [← Finset.mul_sum, Finset.sum_filter_of_ne fun j _ hj => not_lt.mp fun hlt =>
        hj (by rw [H.partialPoly_eq_zero_of_deg_lt hlt, zero_mul, zero_mul]),
      ← H.wirePoly_eq_sum_frontier (m := m) (by omega) (by omega)]
  rw [Finset.length_toList, mul_one] at hsz₁
  exact ⟨Q₂, hE₁.trans hE₂, by omega, hsum_eq ▸ hsum⟩

private theorem exists_balanced_partial_step {K : Type u} [CommSemiring K] {n : ℕ}
    (H : HomogCircuit K n) (P : BalancedProg K n) {D : ℕ} (hD : 2 ≤ D)
    (hW : ∀ x : Wire n H.circuit.size, H.deg x < D → P.HasComp (H.deg x) (H.wirePoly x))
    (hP : ∀ x y : Wire n H.circuit.size, 1 ≤ H.deg y → H.deg y ≤ H.deg x →
      H.deg x - H.deg y < D → P.HasComp (H.deg x - H.deg y) (H.partialPoly x y))
    {u v : Wire n H.circuit.size} (hv1 : 1 ≤ H.deg v) (hvu : H.deg v ≤ H.deg u)
    (hdiff : H.deg u - H.deg v = D) :
    ∃ Q : BalancedProg K n, P.Extends Q ∧
      Q.size ≤ P.size + H.circuit.size * (H.circuit.size + 1) + 1 ∧
      Q.HasComp D (H.partialPoly u v) := by
  let m := H.deg v + (D - 1) / 2
  let F := (H.frontier m).filter fun k =>
    H.deg (.gate k) ≤ H.deg u ∧ H.deg v ≤ H.deg (H.heavyChild k)
  let term (k : Fin H.circuit.size) : MvPolynomial (Fin n) K :=
    H.partialPoly u (.gate k) * H.partialPoly (H.heavyChild k) v * H.wirePoly (H.lightChild k)
  obtain ⟨Q₁, hE₁, hsz₁, hterms⟩ := P.exists_extend_batch F.toList (fun _ => D) term
    (H.circuit.size + 1) fun k hk Q hEq => by
      have hk' := Finset.mem_filter.mp (Finset.mem_toList.mp hk)
      obtain ⟨hkmul, hkg, hkh⟩ := (H.mem_frontier_iff m k).mp hk'.1
      have hksum := H.deg_heavyChild_add_lightChild hkmul
      have hp1 : Q.HasComp (H.deg u - H.deg (.gate k)) (H.partialPoly u (.gate k)) :=
        hEq _ _ (hP u (.gate k) (by omega) hk'.2.1 (by omega))
      have hp2 : Q.HasComp (H.deg (H.heavyChild k) - H.deg v) (H.partialPoly (H.heavyChild k) v) :=
        hEq _ _ (hP (H.heavyChild k) v hv1 hk'.2.2 (by omega))
      by_cases hlight : 2 * H.deg (H.lightChild k) ≤ D
      · let degs : Fin 3 → ℕ
          | 0 => H.deg u - H.deg (.gate k)
          | 1 => H.deg (H.heavyChild k) - H.deg v
          | 2 => H.deg (H.lightChild k)
        let ps : Fin 3 → MvPolynomial (Fin n) K
          | 0 => H.partialPoly u (.gate k)
          | 1 => H.partialPoly (H.heavyChild k) v
          | 2 => H.wirePoly (H.lightChild k)
        obtain ⟨Q', hE', hsz', hmul⟩ := Q.exists_addMulTuple (d := D) (by omega) degs ps
          (by
            rw [Fin.sum_univ_three]
            change (H.deg u - H.deg (.gate k)) + (H.deg (H.heavyChild k) - H.deg v) +
              H.deg (H.lightChild k) = D
            omega)
          (fun r => by fin_cases r <;> dsimp [degs] <;> omega)
          (fun r => by
            fin_cases r
            · exact hp1
            · exact hp2
            · exact hEq _ _ (hW (H.lightChild k) (by omega)))
        rw [Fin.prod_univ_three] at hmul
        exact ⟨Q', hE', by omega, by simpa [term, ps, mul_assoc] using hmul⟩
      · exact exists_add_mul_wirePoly_frontier H Q (w := H.lightChild k)
          (d₁ := H.deg u - H.deg (.gate k)) (d₂ := H.deg (H.heavyChild k) - H.deg v)
          (fun x hx => hEq _ _ (hW x hx))
          (fun x y hy1 hyx hdx => hEq _ _ (hP x y hy1 hyx hdx))
          (by omega) (by omega) (by omega) (by omega) (by omega) hp1 hp2
  obtain ⟨Q₂, hE₂, hsz₂, hsum⟩ := Q₁.exists_addSumList D (F.toList.map term) fun q hq => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact hterms k hk
  have hFcard : F.card ≤ H.circuit.size := (Finset.card_le_univ F).trans_eq (Fintype.card_fin _)
  have hsum_eq : (F.toList.map term).sum = H.partialPoly u v := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact (Finset.sum_filter_of_ne fun k _ hk =>
      ⟨not_lt.mp fun hlt => hk (by rw [H.partialPoly_eq_zero_of_deg_lt hlt, zero_mul, zero_mul]),
       not_lt.mp fun hlt => hk (by rw [H.partialPoly_eq_zero_of_deg_lt hlt, mul_zero, zero_mul])⟩
      ).trans (H.partialPoly_eq_sum_frontier (m := m) hv1 (by omega) (by omega)).symm
  rw [Finset.length_toList] at hsz₁
  have hmul := Nat.mul_le_mul_right (H.circuit.size + 1) hFcard
  exact ⟨Q₂, hE₁.trans hE₂, by omega, hsum_eq ▸ hsum⟩

/-- Single degree-`D` layer extension: adds all wires of degree `D` and all partial-polynomial
pairs of degree gap `D` to `P` (assuming all `< D` targets are present). -/
private theorem exists_balancedProg_layer {K : Type u} [CommSemiring K] {n : ℕ}
    (H : HomogCircuit K n) (P : BalancedProg K n) (D : ℕ) (h1 : P.HasComp 0 1)
    (hW : ∀ x : Wire n H.circuit.size, H.deg x < D → P.HasComp (H.deg x) (H.wirePoly x))
    (hP : ∀ x y : Wire n H.circuit.size, 1 ≤ H.deg y → H.deg y ≤ H.deg x →
      H.deg x - H.deg y < D → P.HasComp (H.deg x - H.deg y) (H.partialPoly x y)) :
    let S := H.circuit.size
    let gw := n + S + 1
    let gp := S * (S + 1) + n + 1
    let Weq := (Finset.univ : Finset (Wire n S)).filter fun u => H.deg u = D
    let Peq := (Finset.univ : Finset (Wire n S × Wire n S)).filter fun uv =>
      1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧ H.deg uv.1 - H.deg uv.2 = D
    ∃ Q : BalancedProg K n, P.Extends Q ∧ Q.size ≤ P.size + Weq.card * gw + Peq.card * gp ∧
      (∀ u : Wire n S, H.deg u ≤ D → Q.HasComp (H.deg u) (H.wirePoly u)) ∧
      (∀ u v : Wire n S, 1 ≤ H.deg v → H.deg v ≤ H.deg u → H.deg u - H.deg v ≤ D →
        Q.HasComp (H.deg u - H.deg v) (H.partialPoly u v)) := by
  intro S gw gp Weq Peq
  obtain ⟨Q₁, hE₁, hsz₁, hW₁⟩ := P.exists_extend_batch Weq.toList H.deg H.wirePoly gw
    fun u hu Q hEq => by
      have hdu : H.deg u = D := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
      rcases Nat.lt_or_ge D 2 with hD | hD
      · obtain ⟨Q', hE', hsz', hc'⟩ := Q.exists_addDegLeOne (H.isHomogeneous_wirePoly u) (by omega)
        exact ⟨Q', hE', by
          dsimp only [gw]
          omega, hc'⟩
      · obtain ⟨Q', hE', hsz', hc'⟩ := exists_add_mul_wirePoly_frontier H Q (w := u) (d₁ := 0)
          (d₂ := 0) (fun x hx => hEq _ _ (hW x hx))
          (fun x y hy1 hyx hdx => hEq _ _ (hP x y hy1 hyx hdx))
          (by omega) (by omega) (by omega) (by omega) (by omega) (hEq _ _ h1) (hEq _ _ h1)
        exact ⟨Q', hE', by
          dsimp only [gw]
          omega, by simpa [hdu] using hc'⟩
  obtain ⟨Q₂, hE₂, hsz₂, hP₂⟩ := Q₁.exists_extend_batch Peq.toList
    (fun uv => H.deg uv.1 - H.deg uv.2) (fun uv => H.partialPoly uv.1 uv.2) gp
    fun uv huv Q hEq => by
      obtain ⟨hv1, hvu, hdiff⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp huv)).2
      rcases Nat.lt_or_ge D 2 with hD | hD
      · obtain ⟨Q', hE', hsz', hc'⟩ :=
          Q.exists_addDegLeOne (H.isHomogeneous_partialPoly hvu) (by omega)
        exact ⟨Q', hE', by
          dsimp only [gp]
          omega, hc'⟩
      · obtain ⟨Q', hE', hsz', hc'⟩ := exists_balanced_partial_step H Q hD
          (fun x hx => hEq _ _ (hE₁ _ _ (hW x hx)))
          (fun x y hy1 hyx hdx => hEq _ _ (hE₁ _ _ (hP x y hy1 hyx hdx))) hv1 hvu hdiff
        exact ⟨Q', hE', by
          dsimp only [S, gp]
          omega, hdiff ▸ hc'⟩
  rw [Finset.length_toList] at hsz₁ hsz₂
  refine ⟨Q₂, hE₁.trans hE₂, by omega, fun u hu => ?_, fun u v hv1 hvu hdiff => ?_⟩
  · rcases eq_or_lt_of_le hu with heq | hlt
    · exact hE₂ _ _ (hW₁ u (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)))
    · exact hE₂ _ _ (hE₁ _ _ (hW u hlt))
  · rcases eq_or_lt_of_le hdiff with heq | hlt
    · exact hP₂ (u, v) (Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hvu, heq⟩))
    · exact hE₂ _ _ (hE₁ _ _ (hP u v hv1 hvu hlt))

private theorem exists_balancedProg_le_deg {K : Type u} [CommSemiring K] {n : ℕ}
    (H : HomogCircuit K n) (d : ℕ) :
    let Wle := (Finset.univ : Finset (Wire n H.circuit.size)).filter fun u => H.deg u ≤ d
    let Ple := (Finset.univ : Finset (Wire n H.circuit.size × Wire n H.circuit.size)).filter
      fun uv => 1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧ H.deg uv.1 - H.deg uv.2 ≤ d
    ∃ P : BalancedProg K n,
      P.size ≤ 1 + Wle.card * (n + H.circuit.size + 1) +
        Ple.card * (H.circuit.size * (H.circuit.size + 1) + n + 1) ∧ P.HasComp 0 1 ∧
      (∀ u : Wire n H.circuit.size, H.deg u ≤ d → P.HasComp (H.deg u) (H.wirePoly u)) ∧
      (∀ u v : Wire n H.circuit.size, 1 ≤ H.deg v → H.deg v ≤ H.deg u → H.deg u - H.deg v ≤ d →
        P.HasComp (H.deg u - H.deg v) (H.partialPoly u v)) := by
  induction d with
  | zero =>
    obtain ⟨P₀, _, hsz₀, h1⟩ := (BalancedProg.empty K n).exists_addGate ⟨.const 1, Fin.elim0⟩ 0
      (Or.inr rfl)
    obtain ⟨Q, hE, hszQ, hW, hP⟩ := exists_balancedProg_layer H P₀ 0 (by simpa using h1)
      (fun _ h => by omega) (fun _ _ _ _ h => by omega)
    have hW0 : ((Finset.univ : Finset (Wire n H.circuit.size)).filter fun u => H.deg u = 0) =
        (Finset.univ.filter fun u => H.deg u ≤ 0) :=
      Finset.filter_congr fun _ _ => Nat.le_zero.symm
    have hP0 : ((Finset.univ : Finset (Wire n H.circuit.size × Wire n H.circuit.size)).filter
        fun uv => 1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧ H.deg uv.1 - H.deg uv.2 = 0) =
        (Finset.univ.filter fun uv =>
          1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧ H.deg uv.1 - H.deg uv.2 ≤ 0) :=
      Finset.filter_congr fun _ _ => by simp
    rw [hW0, hP0] at hszQ
    have hsz₀' : P₀.size = 1 := hsz₀
    exact ⟨Q, by omega, hE _ _ (by simpa using h1), hW, hP⟩
  | succ d ih =>
    obtain ⟨P₀, hsz₀, h1, hW₀, hP₀⟩ := ih
    obtain ⟨Q, hE, hszQ, hW, hP⟩ := exists_balancedProg_layer H P₀ (d + 1) h1
      (fun x hx => hW₀ x (Nat.lt_succ_iff.mp hx))
      (fun x y hy1 hyx hdx => hP₀ x y hy1 hyx (Nat.lt_succ_iff.mp hdx))
    have hsplit : ∀ {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p]
        (f : α → ℕ),
        (Finset.univ.filter fun x => p x ∧ f x ≤ d + 1).card =
        (Finset.univ.filter fun x => p x ∧ f x ≤ d).card +
        (Finset.univ.filter fun x => p x ∧ f x = d + 1).card := fun p _ f => by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      refine congrArg Finset.card (Finset.ext fun x => ?_)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : p x
      · simp only [hp, true_and]
        omega
      · simp [hp]
    have hcardW := hsplit (fun _ : Wire n H.circuit.size => True) H.deg
    simp only [true_and] at hcardW
    have hcardP := hsplit (fun uv : Wire n H.circuit.size × Wire n H.circuit.size =>
      1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1) (fun uv => H.deg uv.1 - H.deg uv.2)
    simp only [and_assoc] at hcardP
    refine ⟨Q, ?_, hE _ _ h1, hW, hP⟩
    rw [hcardW, hcardP, Nat.add_mul, Nat.add_mul]
    omega

/-- **Tavenas Proposition 3** ([Tavenas2015, §4 Prop. 3 & §5, pp. 7-9], strengthening
[AgrawalVinay2008]): every syntactically homogeneous fan-in-two arithmetic circuit
`H : HomogCircuit K n` of size `S` compiles into a homogeneous `×`-balanced circuit
`B : MulBalancedCircuit K n` computing the same polynomial with the same output degree and
`B.circuit.size ≤ (S + n + 1) ^ 4` (hence `≤ (S + n + 1) ^ 6`). -/
theorem exists_mulBalancedCircuit_of_homogCircuit {K : Type u} [CommSemiring K] {n : ℕ}
    (H : HomogCircuit K n) :
    ∃ B : MulBalancedCircuit K n,
      B.polynomial = H.circuit.polynomial 0 ∧
      B.outDeg = H.deg (H.circuit.outputs 0) ∧
      B.circuit.size ≤ (H.circuit.size + n + 1) ^ 4 := by
  let W := n + H.circuit.size
  obtain ⟨P, hsz, -, hW, -⟩ := exists_balancedProg_le_deg H (H.deg (H.circuit.outputs 0))
  obtain ⟨wOut, hwOut, hdegOut⟩ := hW (H.circuit.outputs 0) le_rfl
  let B : MulBalancedCircuit K n :=
    { circuit := ⟨P.program, fun _ => wOut⟩
      deg := P.deg
      deg_input := P.deg_input
      deg_gate := P.deg_gate }
  have hWle : ((Finset.univ : Finset (Wire n H.circuit.size)).filter
      fun u => H.deg u ≤ H.deg (H.circuit.outputs 0)).card ≤ W :=
    (Finset.card_le_univ _).trans_eq Wire.card
  have hPle : ((Finset.univ : Finset (Wire n H.circuit.size × Wire n H.circuit.size)).filter
        fun uv => 1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧
          H.deg uv.1 - H.deg uv.2 ≤ H.deg (H.circuit.outputs 0)).card ≤ W * W :=
    (Finset.card_le_univ _).trans (by simp only [Fintype.card_prod, Wire.card, W, le_rfl])
  have hgp : H.circuit.size * (H.circuit.size + 1) + n + 1 ≤ W * W + W + 1 := by
    dsimp only [W]
    nlinarith
  have h1 := Nat.mul_le_mul_right (n + H.circuit.size + 1) hWle
  have h2 := Nat.mul_le_mul hPle hgp
  have hexp : (W + 1) ^ 4 =
      (1 + W * (W + 1) + W * W * (W * W + W + 1)) + (3 * W ^ 3 + 4 * W ^ 2 + 3 * W) := by ring
  have hpoly : 1 + W * (W + 1) + W * W * (W * W + W + 1) ≤ (W + 1) ^ 4 := by omega
  refine ⟨B, hwOut.trans H.wirePoly_output, hdegOut, ?_⟩
  change P.size ≤ (H.circuit.size + n + 1) ^ 4
  have hWS : H.circuit.size + n + 1 = W + 1 := by
    dsimp only [W]
    omega
  rw [hWS]
  dsimp only [W] at h1 h2 hpoly ⊢
  omega

end Balancing

/-! ### 3. Active-variable restriction for fan-in-two arithmetic circuits -/

section VariableRestriction

private def arithLineInputs {K : Type u} {n g : ℕ}
    (line : Line (arithSignature K) n g) : Finset (Fin n) :=
  Finset.univ.biUnion fun j =>
    match line.wires j with
    | .input i => {i}
    | .gate _ => ∅

private def arithUsedInputs {K : Type u} {n : ℕ}
    (c : Circuit (arithSignature K) n 1) : Finset (Fin n) :=
  (Finset.univ.biUnion fun k : Fin c.size => arithLineInputs (c.program.lines k)) ∪
    match c.outputs 0 with
    | .input i => {i}
    | .gate _ => ∅

private theorem card_arithUsedInputs_le {K : Type u} {n : ℕ}
    (c : Circuit (arithSignature K) n 1) :
    (arithUsedInputs c).card ≤ min n (2 * c.size + 1) := by
  refine le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) ?_
  have hline : ∀ k : Fin c.size, (arithLineInputs (c.program.lines k)).card ≤ 2 := fun k => by
    refine Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans ?_
    · cases (c.program.lines k).wires j <;> simp
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      cases (c.program.lines k).op <;> simp
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun k _ => hline k).trans_eq (by simp [Nat.mul_comm])
  · cases c.outputs 0 <;> simp

private def mapInputWire {n m g : ℕ} (f : Fin n → Fin m) : Wire n g → Wire m g
  | .input i => .input (f i)
  | .gate k => .gate k

private def restrictProg {K : Type u} {n m : ℕ} (f : Fin n → Fin m) :
    ∀ {g : ℕ}, Program (arithSignature K) n g → Program (arithSignature K) m g
  | _, .empty => .empty
  | _, .gate p line => (restrictProg f p).gate (line.mapWires (mapInputWire f))

private theorem arithLineInputs_mapWires_castSucc {K : Type u} {n g : ℕ}
    (line : Line (arithSignature K) n g) :
    arithLineInputs (line.mapWires Wire.Renaming.castSucc) = arithLineInputs line := by
  ext i
  simp only [arithLineInputs, Finset.mem_biUnion, Line.mapWires, Function.comp_apply]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  cases line.wires j <;> simp [Wire.Renaming.castSucc]

private theorem trace_restrictProg {K : Type u} [CommSemiring K] {n m : ℕ}
    (U : Finset (Fin n)) (ι : Fin m → Fin n) (f : Fin n → Fin m)
    (hιf : ∀ i ∈ U, ι (f i) = i) :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g)
      (_hU : ∀ k : Fin g, arithLineInputs (p.lines k) ⊆ U)
      (w : Wire n g) (_hw : ∀ i, w = .input i → i ∈ U),
      MvPolynomial.rename ι
        ((restrictProg f p).trace (arithInterpretationWith K C) X (mapInputWire f w)) =
        p.trace (arithInterpretationWith K C) X w
  | _, .empty, _, .input i, hw => by
      simp [restrictProg, mapInputWire, hιf i (hw i rfl)]
  | _, .empty, _, .gate k, _ => Fin.elim0 k
  | g + 1, .gate p line, hU, w, hw => by
      have hpU : ∀ k : Fin g, arithLineInputs (p.lines k) ⊆ U := fun k => by
        simpa [Program.lines_gate_castSucc, arithLineInputs_mapWires_castSucc] using hU k.castSucc
      cases w with
      | input i =>
        simp [restrictProg, mapInputWire, hιf i (hw i rfl)]
      | gate k =>
        refine Fin.lastCases ?_ (fun j => ?_) k
        · have hlast : ∀ r, ∀ i, line.wires r = .input i → i ∈ U := fun r i hri => by
            have h := hU (Fin.last g)
            rw [Program.lines_gate_last, arithLineInputs_mapWires_castSucc] at h
            exact h (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, by simp [hri]⟩)
          simp only [restrictProg, mapInputWire, Program.trace_gate_last, Line.mapWires,
            Function.comp_apply]
          cases line with
          | mk op ws =>
            cases op with
            | const a => simp [arithInterpretationWith_const]
            | add =>
              simp only [arithInterpretationWith_add, map_add]
              exact congrArg₂ (· + ·)
                (trace_restrictProg U ι f hιf p hpU (ws 0) (hlast 0))
                (trace_restrictProg U ι f hιf p hpU (ws 1) (hlast 1))
            | mul =>
              simp only [arithInterpretationWith_mul, map_mul]
              exact congrArg₂ (· * ·)
                (trace_restrictProg U ι f hιf p hpU (ws 0) (hlast 0))
                (trace_restrictProg U ι f hιf p hpU (ws 1) (hlast 1))
        · simpa [restrictProg, mapInputWire, ← Wire.castSucc_gate,
            Program.trace_gate_castSucc] using
            trace_restrictProg U ι f hιf p hpU (.gate j) (fun _ h => by cases h)

/-- **Active-variable restriction**: any fan-in-two arithmetic circuit `c` of size `s` in `n`
variables factors through an injective variable map `ι : Fin m → Fin n` with
`m ≤ min n (2 * s + 1)` and a circuit `c'` of size `s` in `m` variables. -/
theorem exists_restricted_arithCircuit {K : Type u} [CommSemiring K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) :
    ∃ (m : ℕ) (ι : Fin m → Fin n) (c' : Circuit (arithSignature K) m 1),
      m ≤ min n (2 * c.size + 1) ∧ Function.Injective ι ∧ c'.size = c.size ∧
      MvPolynomial.rename ι (c'.polynomial 0) = c.polynomial 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, id, c, by simp, Function.injective_id, rfl, by simp⟩
  let U := arithUsedInputs c
  have hUcard : U.card ≤ min n (2 * c.size + 1) := card_arithUsedInputs_le c
  have hbuild : ∀ (m : ℕ) (ι : Fin m → Fin n) (f : Fin n → Fin m),
      (∀ i ∈ U, ι (f i) = i) →
      ∃ c' : Circuit (arithSignature K) m 1,
        c'.size = c.size ∧ MvPolynomial.rename ι (c'.polynomial 0) = c.polynomial 0 :=
    fun _ ι f hιf => ⟨⟨restrictProg f c.program, fun _ => mapInputWire f (c.outputs 0)⟩, rfl,
      trace_restrictProg U ι f hιf c.program
        (fun k i hi => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩))
        (c.outputs 0) (fun i hi => by simp [U, arithUsedInputs, hi])⟩
  rcases Nat.eq_zero_or_pos U.card with h0 | hpos
  · have hUe : U = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨c', hsz, hren⟩ := hbuild 1 (fun _ => ⟨0, hn⟩) (fun _ => 0)
      fun i hi => (Finset.notMem_empty i (hUe ▸ hi)).elim
    exact ⟨1, _, c', by omega, fun a b _ => Subsingleton.elim a b, hsz, hren⟩
  · let e : Fin U.card ≃ {x // x ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let f : Fin n → Fin U.card := fun i => if hi : i ∈ U then e.symm ⟨i, hi⟩ else ⟨0, hpos⟩
    obtain ⟨c', hsz, hren⟩ := hbuild U.card (fun j => (e j).val) f fun i hi => by
      simp only [f, dite_eq_left hi, Equiv.apply_symm_apply]
    exact ⟨U.card, _, c', hUcard, fun a b hab => e.injective (Subtype.ext hab), hsz, hren⟩

end VariableRestriction

/-! ### 4. Degree-`t` subcircuit split and parse-tree-free wire-induction degree bound -/

namespace MulBalancedCircuit

private def wireIdx {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate k => k.val + 1

private theorem wireIdx_lines_lt {σ : Signature.{u}} {n g : ℕ}
    (p : Program σ n g) (k : Fin g) (j : Fin (σ.Arity (p.lines k).op)) :
    wireIdx ((p.lines k).wires j) < wireIdx (.gate k : Wire n g) := by
  cases h : (p.lines k).wires j with
  | input _ => simp [wireIdx]
  | gate j' =>
    have := p.lt_of_lines_wires_eq_gate k j j' h
    simp only [wireIdx]
    omega

private theorem wireIdx_lines_lt_of_eq {σ : Signature.{u}} {n g : ℕ}
    (p : Program σ n g) {w : Wire n g} {k : Fin g} (hw : w = .gate k)
    {op : σ.Op} {ws : Fin (σ.Arity op) → Wire n g} (hline : p.lines k = ⟨op, ws⟩)
    (j : Fin (σ.Arity op)) : wireIdx (ws j) < wireIdx w := by
  have h := wireIdx_lines_lt p k
  rw [hline] at h
  exact hw ▸ h j

section CutDeg

variable {K : Type u} [Zero K] {n : ℕ}

/-- Syntactic upper bound on the `Y`-degree of `B.cutPoly t w`. -/
def cutDeg (B : MulBalancedCircuit K n) (t : ℕ) (w : Wire n B.circuit.size) : ℕ :=
  if B.deg w = 0 then 0
  else if B.deg w < t then 1
  else
    match hw : w with
    | .input _ => 1
    | .gate k =>
      match hline : B.circuit.program.lines k with
      | ⟨.const _, _⟩ => 0
      | ⟨.add m, ws⟩ =>
        (Finset.univ : Finset (Fin m)).sup fun j =>
          have : wireIdx (ws j) < wireIdx w := wireIdx_lines_lt_of_eq B.circuit.program hw hline j
          B.cutDeg t (ws j)
      | ⟨.smul _, ws⟩ =>
        have : wireIdx (ws 0) < wireIdx w := wireIdx_lines_lt_of_eq B.circuit.program hw hline 0
        B.cutDeg t (ws 0)
      | ⟨.mul m, ws⟩ =>
        ∑ j : Fin m,
          have : wireIdx (ws j) < wireIdx w := wireIdx_lines_lt_of_eq B.circuit.program hw hline j
          B.cutDeg t (ws j)
termination_by wireIdx w

/-- Degree-`0` wires have cut degree `0`. -/
@[simp, scoped grind =]
theorem cutDeg_of_deg_eq_zero (B : MulBalancedCircuit K n) (t : ℕ) {w : Wire n B.circuit.size}
    (h0 : B.deg w = 0) : B.cutDeg t w = 0 := by
  rw [cutDeg.eq_def, ite_eq_left h0]

/-- Positive-degree wires strictly below threshold `t` become cut variables of degree `1`. -/
@[simp, scoped grind =]
theorem cutDeg_of_deg_lt (B : MulBalancedCircuit K n) {t : ℕ} {w : Wire n B.circuit.size}
    (h0 : B.deg w ≠ 0) (hlt : B.deg w < t) : B.cutDeg t w = 1 := by
  rw [cutDeg.eq_def, ite_eq_right h0, ite_eq_left hlt]

/-- Input wires always have cut degree `1`. -/
@[simp, scoped grind =]
theorem cutDeg_input (B : MulBalancedCircuit K n) (t : ℕ) (i : Fin n) :
    B.cutDeg t (.input i) = 1 := by
  have h0 : B.deg (.input i) ≠ 0 := fun h => Nat.one_ne_zero ((B.deg_input i).symm.trans h)
  rw [cutDeg.eq_def, ite_eq_right h0]
  split_ifs <;> rfl

private theorem cutDeg_gate_eq (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : ¬ B.deg (.gate k) < t) :
    (∀ a ws, B.circuit.program.lines k = ⟨.const a, ws⟩ → B.cutDeg t (.gate k) = 0) ∧
    (∀ m ws, B.circuit.program.lines k = ⟨.add m, ws⟩ →
      B.cutDeg t (.gate k) = (Finset.univ : Finset (Fin m)).sup fun j => B.cutDeg t (ws j)) ∧
    (∀ c ws, B.circuit.program.lines k = ⟨.smul c, ws⟩ →
      B.cutDeg t (.gate k) = B.cutDeg t (ws 0)) ∧
    (∀ m ws, B.circuit.program.lines k = ⟨.mul m, ws⟩ →
      B.cutDeg t (.gate k) = ∑ j : Fin m, B.cutDeg t (ws j)) := by
  by_cases h0 : B.deg (.gate k) = 0
  · refine ⟨fun _ _ _ => B.cutDeg_of_deg_eq_zero t h0, fun m ws hl => ?_, fun c ws hl => ?_,
      fun m ws hl => ?_⟩
    · have hdg := B.deg_gate k
      rw [hl, balancedLineOk_add_iff, h0] at hdg
      rw [B.cutDeg_of_deg_eq_zero t h0]
      exact (Nat.eq_zero_of_le_zero
        (Finset.sup_le fun j _ => (B.cutDeg_of_deg_eq_zero t (hdg j)).le)).symm
    · have hdg := B.deg_gate k
      rw [hl, balancedLineOk_smul_iff, h0] at hdg
      rw [B.cutDeg_of_deg_eq_zero t h0, B.cutDeg_of_deg_eq_zero t hdg]
    · have hdg := B.deg_gate k
      rw [hl, balancedLineOk_mul_iff, h0, Finset.sum_eq_zero_iff] at hdg
      rw [B.cutDeg_of_deg_eq_zero t h0,
        Finset.sum_eq_zero fun j _ => B.cutDeg_of_deg_eq_zero t (hdg.2.1 j (Finset.mem_univ j))]
  · refine ⟨fun a ws hl => ?_, fun m ws hl => ?_, fun c ws hl => ?_, fun m ws hl => ?_⟩
    · rw [cutDeg.eq_def, ite_eq_right h0, ite_eq_right hlt]
      dsimp only
      split <;> rename_i h <;> rw [hl] at h <;> cases h
    all_goals
      rw [cutDeg.eq_def, ite_eq_right h0, ite_eq_right hlt]
      dsimp only
      split <;> rename_i h <;> rw [hl] at h <;> cases h
      rfl

/-- Cut degree of an above-threshold constant gate is `0`. -/
theorem cutDeg_gate_const (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : t ≤ B.deg (.gate k)) {a : K}
    {ws : Fin 0 → Wire n B.circuit.size} (hl : B.circuit.program.lines k = ⟨.const a, ws⟩) :
    B.cutDeg t (.gate k) = 0 :=
  (B.cutDeg_gate_eq (not_lt.mpr hlt)).1 a ws hl

/-- Cut degree of an above-threshold addition gate is the supremum of its children. -/
theorem cutDeg_gate_add (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : t ≤ B.deg (.gate k)) {m : ℕ}
    {ws : Fin m → Wire n B.circuit.size} (hl : B.circuit.program.lines k = ⟨.add m, ws⟩) :
    B.cutDeg t (.gate k) = (Finset.univ : Finset (Fin m)).sup fun j => B.cutDeg t (ws j) :=
  (B.cutDeg_gate_eq (not_lt.mpr hlt)).2.1 m ws hl

/-- Cut degree of an above-threshold scalar gate equals its child's cut degree. -/
theorem cutDeg_gate_smul (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : t ≤ B.deg (.gate k)) {c : K}
    {ws : Fin 1 → Wire n B.circuit.size} (hl : B.circuit.program.lines k = ⟨.smul c, ws⟩) :
    B.cutDeg t (.gate k) = B.cutDeg t (ws 0) :=
  (B.cutDeg_gate_eq (not_lt.mpr hlt)).2.2.1 c ws hl

/-- Cut degree of an above-threshold multiplication gate is the sum of its children's cut
degrees. -/
theorem cutDeg_gate_mul (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : t ≤ B.deg (.gate k)) {m : ℕ}
    {ws : Fin m → Wire n B.circuit.size} (hl : B.circuit.program.lines k = ⟨.mul m, ws⟩) :
    B.cutDeg t (.gate k) = ∑ j : Fin m, B.cutDeg t (ws j) :=
  (B.cutDeg_gate_eq (not_lt.mpr hlt)).2.2.2 m ws hl

private theorem mul_cutDeg_mul_step {t d m : ℕ} (hm : m ≤ 5) (hd : t ≤ d)
    (degc cutc : Fin m → ℕ) (hsum : ∑ j, degc j = d) (hbal : ∀ j, 2 * degc j ≤ d)
    (h0 : ∀ j, degc j = 0 → cutc j = 0)
    (hlow : ∀ j, 0 < degc j → degc j < t → cutc j = 1)
    (hhigh : ∀ j, t ≤ degc j → t * cutc j + 3 * t ≤ 8 * degc j) :
    t * (∑ j, cutc j) + 3 * t ≤ 8 * d := by
  let H := (Finset.univ : Finset (Fin m)).filter fun j => t ≤ degc j
  let L := (Finset.univ : Finset (Fin m)).filter fun j => 0 < degc j ∧ degc j < t
  have hLH_disj : Disjoint L H := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hLH_le : L.card + H.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hLH_disj]
    exact ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)).trans hm
  have hcut_eq : ∑ j : Fin m, cutc j = L.card + ∑ j ∈ H, cutc j := by
    rw [← Finset.sum_subset (Finset.subset_univ (L ∪ H)) fun j _ hj => h0 j (by
      simp only [L, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega), Finset.sum_union hLH_disj,
      Finset.sum_congr rfl fun j hj => hlow j (Finset.mem_filter.mp hj).2.1
        (Finset.mem_filter.mp hj).2.2, Finset.sum_const, smul_eq_mul, mul_one]
  have hH_bound : t * (∑ j ∈ H, cutc j) + 3 * H.card * t ≤ 8 * ∑ j ∈ H, degc j := by
    calc t * (∑ j ∈ H, cutc j) + 3 * H.card * t
        = ∑ j ∈ H, (t * cutc j + 3 * t) := by
          rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          ring
      _ ≤ ∑ j ∈ H, 8 * degc j :=
          Finset.sum_le_sum fun j hj => hhigh j (Finset.mem_filter.mp hj).2
      _ = 8 * ∑ j ∈ H, degc j := (Finset.mul_sum _ _ _).symm
  have hH_deg : ∑ j ∈ H, degc j ≤ d :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ H)).trans_eq hsum
  rcases Nat.lt_or_ge H.card 2 with hHlt | hHge
  · rcases Nat.eq_zero_or_pos H.card with hH0 | hH1
    · have hHe : H = ∅ := Finset.card_eq_zero.mp hH0
      rw [hcut_eq, hHe, Finset.sum_empty, add_zero]
      nlinarith
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : H.card = 1)
      have hj₀_mem : j₀ ∈ H := hj₀ ▸ Finset.mem_singleton_self j₀
      have hj₀_ge : t ≤ degc j₀ := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_bal : 2 * degc j₀ ≤ d := hbal j₀
      simp only [hj₀, Finset.sum_singleton, Finset.card_singleton, mul_one] at hH_bound
      rw [hj₀, Finset.card_singleton] at hLH_le
      rw [hcut_eq, hj₀, Finset.sum_singleton]
      nlinarith
  · rw [hcut_eq, Nat.mul_add]
    nlinarith

/-- **Parse-tree-free wire-induction degree bound** (strengthening [Tavenas2015, §6 Lemma 3,
pp. 10-12]): for any `t : ℕ` and any wire `w` with `t ≤ B.deg w`,
`t * B.cutDeg t w + 3 * t ≤ 8 * B.deg w`. -/
theorem mul_cutDeg_add_three_mul_le (B : MulBalancedCircuit K n) {t : ℕ}
    {w : Wire n B.circuit.size} (hw : t ≤ B.deg w) :
    t * B.cutDeg t w + 3 * t ≤ 8 * B.deg w := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  induction hidx : wireIdx w using Nat.strong_induction_on generalizing w with
  | ind idx ih =>
    cases w with
    | input i =>
      rw [B.cutDeg_input]
      rw [B.deg_input] at hw ⊢
      omega
    | gate k =>
      have hdg := B.deg_gate k
      have hltw := wireIdx_lines_lt B.circuit.program k
      cases hline : B.circuit.program.lines k with
      | mk op ws =>
        rw [hline] at hdg hltw
        cases op with
        | const a =>
          rw [B.cutDeg_gate_const hw hline]
          omega
        | add m =>
          rw [B.cutDeg_gate_add hw hline]
          rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin m)) with he | hne
          · simp only [he, Finset.sup_empty, Nat.bot_eq_zero, mul_zero, zero_add]
            omega
          · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hne (fun j => B.cutDeg t (ws j))
            rw [hj]
            have := ih _ (hidx ▸ hltw j) (hdg j ▸ hw) rfl
            rwa [hdg j] at this
        | smul c =>
          rw [B.cutDeg_gate_smul hw hline]
          have := ih _ (hidx ▸ hltw 0) (hdg ▸ hw) rfl
          rwa [hdg] at this
        | mul m =>
          rw [B.cutDeg_gate_mul hw hline]
          exact mul_cutDeg_mul_step hdg.1 hw (fun j => B.deg (ws j)) (fun j => B.cutDeg t (ws j))
            hdg.2.1 hdg.2.2
            (fun j hj => B.cutDeg_of_deg_eq_zero t hj)
            (fun j hj1 hj2 => B.cutDeg_of_deg_lt (by omega) hj2)
            (fun j hj => ih _ (hidx ▸ hltw j) hj rfl)

/-- At cut threshold `t = ⌈deg w / a⌉` (`1 ≤ a`), `B.cutDeg t w ≤ 8 * a` for every wire `w`
(recovering Tavenas's `15 * a` bound in [Tavenas2015, §6 Lemma 3, p. 10]). -/
theorem cutDeg_le_eight_mul (B : MulBalancedCircuit K n) {a : ℕ} (ha : 1 ≤ a)
    (w : Wire n B.circuit.size) :
    B.cutDeg ((B.deg w + a - 1) / a) w ≤ 8 * a := by
  set d := B.deg w
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · rw [B.cutDeg_of_deg_eq_zero _ hd0]
    exact Nat.zero_le _
  set t := (d + a - 1) / a
  have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have htd : t ≤ d := Nat.div_le_of_le_mul (by
    have hmul : d + a ≤ a * d + 1 := by nlinarith
    omega)
  have hda : d ≤ a * t := by
    have hlt := Nat.lt_mul_div_succ (d + a - 1) (show 0 < a by omega)
    rw [Nat.mul_add, mul_one] at hlt
    change d ≤ a * ((d + a - 1) / a)
    omega
  have hbound := B.mul_cutDeg_add_three_mul_le htd
  have h8 : t * B.cutDeg t w + 3 * t ≤ 8 * (a * t) := hbound.trans (Nat.mul_le_mul_left 8 hda)
  have hmul : t * B.cutDeg t w ≤ t * (8 * a) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end CutDeg

section CutPoly

variable {K : Type u} [CommSemiring K] {n : ℕ}

/-- The formal upper-circuit polynomial at wire `w` under a degree-`t` cut: degree-`0` wires
evaluate to constants, positive-degree wires with `deg < t` become formal variables `X w`, and
wires with `deg ≥ t` recursively combine their children (inputs become `X (.input i)`). -/
noncomputable def cutPoly (B : MulBalancedCircuit K n) (t : ℕ)
    (w : Wire n B.circuit.size) : MvPolynomial (Wire n B.circuit.size) K :=
  if B.deg w = 0 then C ((B.wirePoly w).coeff 0)
  else if B.deg w < t then X w
  else
    match hw : w with
    | .input _ => X w
    | .gate k =>
      match hline : B.circuit.program.lines k with
      | ⟨.const _, _⟩ => 0
      | ⟨.add m, ws⟩ =>
        ∑ j : Fin m,
          have : wireIdx (ws j) < wireIdx w := wireIdx_lines_lt_of_eq B.circuit.program hw hline j
          B.cutPoly t (ws j)
      | ⟨.smul c, ws⟩ =>
        have : wireIdx (ws 0) < wireIdx w := wireIdx_lines_lt_of_eq B.circuit.program hw hline 0
        C c * B.cutPoly t (ws 0)
      | ⟨.mul m, ws⟩ =>
        ∏ j : Fin m,
          have : wireIdx (ws j) < wireIdx w := wireIdx_lines_lt_of_eq B.circuit.program hw hline j
          B.cutPoly t (ws j)
termination_by wireIdx w

/-- Degree-`0` wires evaluate to their constant term in `cutPoly`. -/
@[simp, scoped grind =]
theorem cutPoly_of_deg_eq_zero (B : MulBalancedCircuit K n) (t : ℕ) {w : Wire n B.circuit.size}
    (h0 : B.deg w = 0) : B.cutPoly t w = C ((B.wirePoly w).coeff 0) := by
  rw [cutPoly.eq_def, ite_eq_left h0]

/-- Positive-degree wires below threshold `t` become formal variables `X w` in `cutPoly`. -/
@[simp, scoped grind =]
theorem cutPoly_of_deg_lt (B : MulBalancedCircuit K n) {t : ℕ} {w : Wire n B.circuit.size}
    (h0 : B.deg w ≠ 0) (hlt : B.deg w < t) : B.cutPoly t w = X w := by
  rw [cutPoly.eq_def, ite_eq_right h0, ite_eq_left hlt]

/-- Input wires always evaluate to `X (.input i)` in `cutPoly`. -/
@[simp, scoped grind =]
theorem cutPoly_input (B : MulBalancedCircuit K n) (t : ℕ) (i : Fin n) :
    B.cutPoly t (.input i) = X (.input i) := by
  have h0 : B.deg (.input i) ≠ 0 := fun h => Nat.one_ne_zero ((B.deg_input i).symm.trans h)
  rw [cutPoly.eq_def, ite_eq_right h0]
  split_ifs <;> rfl

private theorem cutPoly_gate_eq (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : ¬ B.deg (.gate k) < t) :
    (B.deg (.gate k) ≠ 0 → ∀ a ws, B.circuit.program.lines k = ⟨.const a, ws⟩ →
      B.cutPoly t (.gate k) = 0) ∧
    (∀ m ws, B.circuit.program.lines k = ⟨.add m, ws⟩ →
      B.cutPoly t (.gate k) = ∑ j : Fin m, B.cutPoly t (ws j)) ∧
    (∀ c ws, B.circuit.program.lines k = ⟨.smul c, ws⟩ →
      B.cutPoly t (.gate k) = C c * B.cutPoly t (ws 0)) ∧
    (∀ m ws, B.circuit.program.lines k = ⟨.mul m, ws⟩ →
      B.cutPoly t (.gate k) = ∏ j : Fin m, B.cutPoly t (ws j)) := by
  by_cases h0 : B.deg (.gate k) = 0
  · refine ⟨fun hne => absurd h0 hne, fun m ws hl => ?_, fun c ws hl => ?_, fun m ws hl => ?_⟩
    · have hdg := B.deg_gate k
      rw [hl, balancedLineOk_add_iff, h0] at hdg
      rw [B.cutPoly_of_deg_eq_zero t h0, B.wirePoly_gate, hl, balancedInterpretationWith_add,
        MvPolynomial.coeff_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => (B.cutPoly_of_deg_eq_zero t (hdg j)).symm
    · have hdg := B.deg_gate k
      rw [hl, balancedLineOk_smul_iff, h0] at hdg
      rw [B.cutPoly_of_deg_eq_zero t h0, B.wirePoly_gate, hl, balancedInterpretationWith_smul,
        MvPolynomial.coeff_C_mul, map_mul, B.cutPoly_of_deg_eq_zero t hdg]
    · have hdg := B.deg_gate k
      rw [hl, balancedLineOk_mul_iff, h0, Finset.sum_eq_zero_iff] at hdg
      have h0j : ∀ j : Fin m, B.deg (ws j) = 0 := fun j => hdg.2.1 j (Finset.mem_univ j)
      have hprod : ∏ j : Fin m, B.wirePoly (ws j) = C (∏ j : Fin m, (B.wirePoly (ws j)).coeff 0) :=
        (Finset.prod_congr rfl fun j _ => by
          have hhom0 : (B.wirePoly (ws j)).IsHomogeneous 0 :=
            h0j j ▸ B.isHomogeneous_wirePoly (ws j)
          simpa using (homogeneousComponent_of_mem hhom0 (m := 0)).symm).trans (map_prod C _ _).symm
      rw [B.cutPoly_of_deg_eq_zero t h0, B.wirePoly_gate, hl, balancedInterpretationWith_mul,
        hprod, MvPolynomial.coeff_C, ite_eq_left rfl, map_prod]
      exact Finset.prod_congr rfl fun j _ => (B.cutPoly_of_deg_eq_zero t (h0j j)).symm
  · refine ⟨fun _ a ws hl => ?_, fun m ws hl => ?_, fun c ws hl => ?_, fun m ws hl => ?_⟩
    · rw [cutPoly.eq_def, ite_eq_right h0, ite_eq_right hlt]
      dsimp only
      split <;> rename_i h <;> rw [hl] at h <;> cases h
    all_goals
      rw [cutPoly.eq_def, ite_eq_right h0, ite_eq_right hlt]
      dsimp only
      split <;> rename_i h <;> rw [hl] at h <;> cases h
      rfl

/-- Cut polynomial of an above-threshold positive-degree constant gate is `0`. -/
theorem cutPoly_gate_const (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (h0 : B.deg (.gate k) ≠ 0) (hlt : t ≤ B.deg (.gate k)) {a : K}
    {ws : Fin 0 → Wire n B.circuit.size} (hl : B.circuit.program.lines k = ⟨.const a, ws⟩) :
    B.cutPoly t (.gate k) = 0 :=
  (B.cutPoly_gate_eq (not_lt.mpr hlt)).1 h0 a ws hl

/-- Cut polynomial of an above-threshold addition gate is the sum of its children. -/
theorem cutPoly_gate_add (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : t ≤ B.deg (.gate k)) {m : ℕ}
    {ws : Fin m → Wire n B.circuit.size} (hl : B.circuit.program.lines k = ⟨.add m, ws⟩) :
    B.cutPoly t (.gate k) = ∑ j : Fin m, B.cutPoly t (ws j) :=
  (B.cutPoly_gate_eq (not_lt.mpr hlt)).2.1 m ws hl

/-- Cut polynomial of an above-threshold scalar gate scales its child by `C c`. -/
theorem cutPoly_gate_smul (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : t ≤ B.deg (.gate k)) {c : K}
    {ws : Fin 1 → Wire n B.circuit.size} (hl : B.circuit.program.lines k = ⟨.smul c, ws⟩) :
    B.cutPoly t (.gate k) = C c * B.cutPoly t (ws 0) :=
  (B.cutPoly_gate_eq (not_lt.mpr hlt)).2.2.1 c ws hl

/-- Cut polynomial of an above-threshold multiplication gate is the product of its children. -/
theorem cutPoly_gate_mul (B : MulBalancedCircuit K n) {t : ℕ} {k : Fin B.circuit.size}
    (hlt : t ≤ B.deg (.gate k)) {m : ℕ}
    {ws : Fin m → Wire n B.circuit.size} (hl : B.circuit.program.lines k = ⟨.mul m, ws⟩) :
    B.cutPoly t (.gate k) = ∏ j : Fin m, B.cutPoly t (ws j) :=
  (B.cutPoly_gate_eq (not_lt.mpr hlt)).2.2.2 m ws hl

/-- Substituting `Y_v ↦ B.wirePoly v` into `B.cutPoly t w` recovers `B.wirePoly w`. -/
theorem aeval_cutPoly (B : MulBalancedCircuit K n) (t : ℕ) (w : Wire n B.circuit.size) :
    aeval B.wirePoly (B.cutPoly t w) = B.wirePoly w := by
  induction hidx : wireIdx w using Nat.strong_induction_on generalizing w with
  | ind idx ih =>
    by_cases h0 : B.deg w = 0
    · rw [B.cutPoly_of_deg_eq_zero t h0, aeval_C, algebraMap_eq]
      have hhom0 : (B.wirePoly w).IsHomogeneous 0 := h0 ▸ B.isHomogeneous_wirePoly w
      simpa using homogeneousComponent_of_mem hhom0 (m := 0)
    · by_cases hlt : B.deg w < t
      · rw [B.cutPoly_of_deg_lt h0 hlt, aeval_X]
      · have hge : t ≤ B.deg w := not_lt.mp hlt
        cases w with
        | input i => rw [B.cutPoly_input, aeval_X]
        | gate k =>
          have hdg := B.deg_gate k
          have hltw := wireIdx_lines_lt B.circuit.program k
          rw [B.wirePoly_gate]
          cases hline : B.circuit.program.lines k with
          | mk op ws =>
            rw [hline] at hdg hltw
            cases op with
            | const a =>
              rw [B.cutPoly_gate_const h0 hge hline, balancedInterpretationWith_const]
              rcases hdg with rfl | hd0
              · simp
              · exact absurd hd0 h0
            | add m =>
              rw [B.cutPoly_gate_add hge hline, balancedInterpretationWith_add, map_sum]
              exact Finset.sum_congr rfl fun j _ => ih _ (hidx ▸ hltw j) _ rfl
            | smul c =>
              rw [B.cutPoly_gate_smul hge hline, balancedInterpretationWith_smul, map_mul,
                aeval_C, algebraMap_eq, ih _ (hidx ▸ hltw 0) _ rfl]
            | mul m =>
              rw [B.cutPoly_gate_mul hge hline, balancedInterpretationWith_mul, map_prod]
              exact Finset.prod_congr rfl fun j _ => ih _ (hidx ▸ hltw j) _ rfl

/-- `B.cutPoly t w` is weighted-homogeneous of weight `B.deg w` under wire weights `B.deg`. -/
theorem isWeightedHomogeneous_cutPoly (B : MulBalancedCircuit K n) (t : ℕ)
    (w : Wire n B.circuit.size) :
    (B.cutPoly t w).IsWeightedHomogeneous B.deg (B.deg w) := by
  induction hidx : wireIdx w using Nat.strong_induction_on generalizing w with
  | ind idx ih =>
    by_cases h0 : B.deg w = 0
    · rw [B.cutPoly_of_deg_eq_zero t h0]
      simpa [h0] using isWeightedHomogeneous_C (R := K) B.deg ((B.wirePoly w).coeff 0)
    · by_cases hlt : B.deg w < t
      · rw [B.cutPoly_of_deg_lt h0 hlt]
        exact isWeightedHomogeneous_X K B.deg w
      · have hge : t ≤ B.deg w := not_lt.mp hlt
        cases w with
        | input i =>
          rw [B.cutPoly_input]
          exact isWeightedHomogeneous_X K B.deg (.input i)
        | gate k =>
          have hdg := B.deg_gate k
          have hltw := wireIdx_lines_lt B.circuit.program k
          cases hline : B.circuit.program.lines k with
          | mk op ws =>
            rw [hline] at hdg hltw
            cases op with
            | const a =>
              rw [B.cutPoly_gate_const h0 hge hline]
              exact isWeightedHomogeneous_zero K B.deg _
            | add m =>
              rw [B.cutPoly_gate_add hge hline]
              exact IsWeightedHomogeneous.sum _ _ _ fun j _ => hdg j ▸ ih _ (hidx ▸ hltw j) _ rfl
            | smul c =>
              rw [B.cutPoly_gate_smul hge hline]
              simpa only [zero_add] using
                (isWeightedHomogeneous_C (R := K) B.deg c).mul (hdg ▸ ih _ (hidx ▸ hltw 0) _ rfl)
            | mul m =>
              rw [B.cutPoly_gate_mul hge hline, ← hdg.2.1]
              exact IsWeightedHomogeneous.prod _ _ _ fun j _ => ih _ (hidx ▸ hltw j) _ rfl

/-- The total degree of `B.cutPoly t w` is at most `B.cutDeg t w`. -/
theorem totalDegree_cutPoly_le (B : MulBalancedCircuit K n) (t : ℕ)
    (w : Wire n B.circuit.size) :
    (B.cutPoly t w).totalDegree ≤ B.cutDeg t w := by
  induction hidx : wireIdx w using Nat.strong_induction_on generalizing w with
  | ind idx ih =>
    by_cases h0 : B.deg w = 0
    · rw [B.cutPoly_of_deg_eq_zero t h0, B.cutDeg_of_deg_eq_zero t h0]
      exact (MvPolynomial.totalDegree_C _).le
    · by_cases hlt : B.deg w < t
      · rw [B.cutPoly_of_deg_lt h0 hlt, B.cutDeg_of_deg_lt h0 hlt]
        exact MvPolynomial.totalDegree_X_le w
      · have hge : t ≤ B.deg w := not_lt.mp hlt
        cases w with
        | input i =>
          rw [B.cutPoly_input, B.cutDeg_input]
          exact MvPolynomial.totalDegree_X_le (R := K) (Wire.input i : Wire n B.circuit.size)
        | gate k =>
          have hltw := wireIdx_lines_lt B.circuit.program k
          cases hline : B.circuit.program.lines k with
          | mk op ws =>
            rw [hline] at hltw
            cases op with
            | const a =>
              rw [B.cutPoly_gate_const h0 hge hline, B.cutDeg_gate_const hge hline]
              simp
            | add m =>
              rw [B.cutPoly_gate_add hge hline, B.cutDeg_gate_add hge hline]
              exact MvPolynomial.totalDegree_finsetSum_le fun j _ =>
                (ih _ (hidx ▸ hltw j) _ rfl).trans
                  (Finset.le_sup (f := fun j => B.cutDeg t (ws j)) (Finset.mem_univ j))
            | smul c =>
              rw [B.cutPoly_gate_smul hge hline, B.cutDeg_gate_smul hge hline]
              exact (MvPolynomial.totalDegree_C_mul_le c _).trans (ih _ (hidx ▸ hltw 0) _ rfl)
            | mul m =>
              rw [B.cutPoly_gate_mul hge hline, B.cutDeg_gate_mul hge hline]
              exact (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
                (Finset.sum_le_sum fun j _ => ih _ (hidx ▸ hltw j) _ rfl)

private theorem exists_mem_support_of_mem_support_prod {σ R ι : Type*} [CommSemiring R]
    {s : Finset ι} {f : ι → MvPolynomial σ R} {e : σ →₀ ℕ} {v : σ}
    (he : e ∈ (∏ j ∈ s, f j).support) (hv : v ∈ e.support) :
    ∃ j ∈ s, ∃ a ∈ (f j).support, v ∈ a.support := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
    have : e = 0 := by
      by_contra hne
      exact he (ite_eq_right hne)
    simp [this] at hv
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with hva | hvb
    · exact ⟨j, Finset.mem_insert_self j s, a, ha, hva⟩
    · obtain ⟨j', hj', c, hc, hvc⟩ := ih hb hvb
      exact ⟨j', Finset.mem_insert_of_mem hj', c, hc, hvc⟩

/-- Every variable `v` appearing in `B.cutPoly t w` satisfies `1 ≤ B.deg v ≤ max 1 (t - 1)`. -/
theorem cutPoly_support_deg (B : MulBalancedCircuit K n) (t : ℕ)
    (w : Wire n B.circuit.size) {e : Wire n B.circuit.size →₀ ℕ}
    (he : e ∈ (B.cutPoly t w).support) {v : Wire n B.circuit.size} (hv : v ∈ e.support) :
    1 ≤ B.deg v ∧ B.deg v ≤ max 1 (t - 1) := by
  classical
  induction hidx : wireIdx w using Nat.strong_induction_on generalizing w e with
  | ind idx ih =>
    by_cases h0 : B.deg w = 0
    · rw [B.cutPoly_of_deg_eq_zero t h0, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at he
      have he0 : e = 0 := by_contra fun hne => he (ite_eq_right hne)
      simp [he0] at hv
    · by_cases hlt : B.deg w < t
      · rw [B.cutPoly_of_deg_lt h0 hlt, MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at he
        have heq : e = Finsupp.single w 1 := by_contra fun hne => he (ite_eq_right hne)
        have hvw : v = w := Finset.mem_singleton.mp (Finsupp.support_single_subset (heq ▸ hv))
        subst hvw
        omega
      · have hge : t ≤ B.deg w := not_lt.mp hlt
        cases w with
        | input i =>
          rw [B.cutPoly_input, MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at he
          have heq : e = Finsupp.single (.input i) 1 := by_contra fun h => he (ite_eq_right h)
          have hvw : v = .input i :=
            Finset.mem_singleton.mp (Finsupp.support_single_subset (heq ▸ hv))
          subst hvw
          rw [B.deg_input]
          exact ⟨le_rfl, le_max_left _ _⟩
        | gate k =>
          have hltw := wireIdx_lines_lt B.circuit.program k
          cases hline : B.circuit.program.lines k with
          | mk op ws =>
            rw [hline] at hltw
            cases op with
            | const a =>
              rw [B.cutPoly_gate_const h0 hge hline] at he
              simp at he
            | add m =>
              rw [B.cutPoly_gate_add hge hline] at he
              obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
              exact ih _ (hidx ▸ hltw j) (ws j) hj hv rfl
            | smul c =>
              rw [B.cutPoly_gate_smul hge hline] at he
              have he' : e ∈ (B.cutPoly t (ws 0)).support := by
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at he
                exact MvPolynomial.mem_support_iff.mpr fun hc0 => he (by simp [hc0])
              exact ih _ (hidx ▸ hltw 0) (ws 0) he' hv rfl
            | mul m =>
              rw [B.cutPoly_gate_mul hge hline] at he
              obtain ⟨j, -, a, ha', hva⟩ := exists_mem_support_of_mem_support_prod he hv
              exact ih _ (hidx ▸ hltw j) (ws j) ha' hva rfl

end CutPoly

end MulBalancedCircuit

/-! ### 5. Inline non-vacuity and boundary witnesses -/

/-- Non-vacuity witness: a concrete degree-2 `MulBalancedCircuit` over `ℤ` in 2 variables
computing `X 0 * X 1`, verifying `polynomial`, `cutDeg`, and `cutPoly` via the public API. -/
private example : ∃ B : MulBalancedCircuit ℤ 2,
    B.polynomial = X 0 * X 1 ∧ B.outDeg = 2 ∧ B.cutDeg 2 (B.circuit.outputs 0) = 2 ∧
    B.cutPoly 2 (B.circuit.outputs 0) = X (.input 0) * X (.input 1) := by
  let line : Line (balancedSignature ℤ) 2 0 := ⟨.mul 2, ![.input 0, .input 1]⟩
  let B : MulBalancedCircuit ℤ 2 :=
    { circuit := ⟨Program.empty.gate line, fun _ => .gate (Fin.last 0)⟩
      deg := fun | .input _ => 1 | .gate _ => 2
      deg_input := fun _ => rfl
      deg_gate := fun k => by
        fin_cases k
        refine ⟨by decide, by simp [line, Fin.sum_univ_two], fun j => ?_⟩
        fin_cases j <;> simp [line] }
  have hline : B.circuit.program.lines (Fin.last 0) = line.mapWires Wire.Renaming.castSucc :=
    Program.lines_gate_last _ _
  refine ⟨B, ?_, rfl, ?_, ?_⟩
  · change B.wirePoly (.gate (Fin.last 0)) = X 0 * X 1
    rw [B.wirePoly_gate, hline]
    simp [line, Fin.prod_univ_two, Wire.Renaming.castSucc]
  · change B.cutDeg 2 (.gate (Fin.last 0)) = 2
    rw [B.cutDeg_gate_mul (t := 2) (k := Fin.last 0) (by decide) hline]
    simp [line, Fin.sum_univ_two, Wire.Renaming.castSucc]
  · change B.cutPoly 2 (.gate (Fin.last 0)) = X (.input 0) * X (.input 1)
    rw [B.cutPoly_gate_mul (t := 2) (k := Fin.last 0) (by decide) hline]
    simp [line, Fin.prod_univ_two, Wire.Renaming.castSucc]

end Cslib.Circuits.Arithmetic.DepthReduction
