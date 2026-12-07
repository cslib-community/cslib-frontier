/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.OfCircuit
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Parallel
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Circuit.Wiring
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Explicit `B₂` (XOR-linear) circuits for polynomial Taylor shift and Cantor/Gao–Mateer additive FFT

This module constructs explicit, purely XOR-linear Boolean circuits over the canonical full binary
basis `B₂` (`Cslib.Circuits.fullSignature 2 Bool`, `Cslib.Circuits.fullInterpretation`), with every
gate a genuine two-input XOR gate (`SemiCircuit.binaryB2Cost = size`), for:

1. **Divide-and-conquer polynomial Taylor shift `p(X) ↦ p(X + 1)` over `ZMod 2`:**
   - Power-of-two degrees `N = 2 ^ k` (`taylorShiftB2`): exact size `k * 2 ^ (k - 1)`
     (`2 * size = N * log₂ N`), depth `≤ k = log₂ N`, and self-inverse involution.
   - Arbitrary degrees `n : ℕ` (`taylorShiftGeneralB2`): recursive split at the largest power of
     two `< n`, achieving size `≤ n * Nat.log 2 n` and depth `≤ Nat.clog 2 n` with zero padding
     or constant gates.
2. **Gao–Mateer base-`(X² + X)` Taylor expansion and Cantor subspace-vanishing basis conversion:**
   - Single-step base-`(X² + X)` splitting `p(X) = p₀(X² + X) + X * p₁(X² + X)`
     (`gaoMateerSplitB2`): exact size `k * 2 ^ k = (N / 2) * (log₂ N - 1)` and depth `≤ 2 * k`
     for `N = 2 ^ (k + 1)`.
   - Full monomial-to-Cantor-basis transform (`monomialToCantorB2`): exact size
     `4 * size = k * (k - 1) * 2 ^ k` and depth `≤ k * (k - 1)` for `N = 2 ^ k`.
3. **Binary-tree subspace-vanishing multipoint evaluation and interpolation:**
   - Hypercube multilinear subspace-vanishing evaluation over `ZMod 2` (`hypercubeEvalB2`):
     exact size `k * 2 ^ (k - 1)` (`2 * size = N * log₂ N`), depth `≤ k`, and self-inverse.
   - Univariate binary-tree subspace-vanishing additive FFT (`subspaceAdditiveFftB2`) and exact
     inverse interpolation (`subspaceAdditiveIfftB2`) over `Cslib.BinaryField w` (`𝔽_{2^w}`,
     `w ≠ 0`) for any `𝔽₂`-linearly independent subspace basis `β : Fin k → BinaryField w` and
     affine coset shift `ω`, reusing `Cslib.subspacePoly`: size
     `≤ w * (w + 1) * (k * 2 ^ (k - 1))` (`O_w(N log N)`) and depth `≤ k * (Nat.clog 2 w + 2)`.
   - Full-field specialization `fullFieldAdditiveFftB2` on `BinaryField.basis hw` (evaluating at
     all `2 ^ w` field elements in canonical `BinaryField.equivFin` order).
   - Monomial-input Cantor/Gao–Mateer additive FFT (`cantorAdditiveFftMonomialB2`) for any Cantor
     Artin–Schreier basis `IsCantorBasis β`, evaluating `∑ a_i X^i` directly on `V_k + ω` in
     pure XOR `B₂` size `≤ w * (monomialToCantorB2 k).size + w * (w + 1) * (k * 2 ^ (k - 1))`
     and depth `≤ k * (k - 1) + k * (Nat.clog 2 w + 2)`.

## Main definitions

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.polyOfBitsFin`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.polyOfFieldVec`: polynomial encodings over `ZMod 2`
  and `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.encodeFieldVec`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.decodeFieldVec`: flat bit-string encoding of vectors
  over `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.taylorShiftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.taylorShiftGeneralB2`: divide-and-conquer `B₂`
  Taylor-shift circuits.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cantorSubspacePoly`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cantorBasisPoly`: iterated Artin–Schreier subspace
  polynomials and Cantor polynomial basis over `ZMod 2`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.gaoMateerSplitB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.monomialToCantorB2`: Gao–Mateer base-`(X² + X)`
  splitting and full monomial-to-Cantor-basis `B₂` circuits.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.hypercubePolyEval`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.hypercubeEvalB2`: Boolean-cube subspace-vanishing
  evaluation and its `B₂` circuit.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.normSubspacePoly`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceBasisPoly`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspacePoint`: normalized subspace-vanishing basis
  and affine evaluation domain in `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceAdditiveFftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceAdditiveIfftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.fullFieldAdditiveFftB2`: binary-tree
  subspace-vanishing additive FFT and inverse interpolation `B₂` circuits over `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.IsCantorBasis`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cantorAdditiveFftMonomialB2`: Cantor Artin–Schreier
  basis predicate and end-to-end monomial-input additive FFT `B₂` circuit.

## Main results

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_taylorShiftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_taylorShiftB2_involutive`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_taylorShiftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_taylorShiftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_taylorShiftB2`: exact correctness,
  involutivity, `(N/2) log₂ N` size, `log₂ N` depth, and pure-XOR cost for power-of-two Taylor
  shift ([GaoMateer2010], [vonZurGathenGerhard2013]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_taylorShiftGeneralB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_taylorShiftGeneralB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_taylorShiftGeneralB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_taylorShiftGeneralB2`: arbitrary-`n`
  Taylor shift with `size ≤ n * Nat.log 2 n` and `depth ≤ Nat.clog 2 n`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_gaoMateerSplitB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_gaoMateerSplitB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_gaoMateerSplitB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_gaoMateerSplitB2`: Gao–Mateer
  base-`(X² + X)` splitting with `k * 2 ^ k` XOR gates and depth `≤ 2 * k` ([GaoMateer2010]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_monomialToCantorB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_monomialToCantorB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_monomialToCantorB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_monomialToCantorB2`: monomial-to-
  Cantor-basis conversion with `4 * size = k * (k - 1) * 2 ^ k` and depth `≤ k * (k - 1)`
  ([Cantor1989], [GaoMateer2010]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_hypercubeEvalB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_hypercubeEvalB2_involutive`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_hypercubeEvalB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_hypercubeEvalB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_hypercubeEvalB2`: Boolean-cube
  subspace-vanishing multipoint evaluation in `(N/2) log₂ N` XOR gates and depth `≤ log₂ N`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveFftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_subspaceAdditiveFftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_subspaceAdditiveFftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_subspaceAdditiveFftB2`: binary-tree
  subspace-vanishing additive FFT over `BinaryField w` ([GaoMateer2010], [LinChungHan2014]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveIfftB2_fft`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveFftB2_ifft`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_subspaceAdditiveIfftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_subspaceAdditiveIfftB2_le`: exact inverse
  interpolation in the subspace-vanishing basis with matching bounds ([LinChungHan2014]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_fullFieldAdditiveFftB2`: full-field multipoint
  evaluation on all `2 ^ w` points of `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.IsCantorBasis.linearIndependent`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.exists_isCantorBasis_two_pow`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.exists_isCantorBasis_of_le_two_pow`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_cantorAdditiveFftMonomialB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_cantorAdditiveFftMonomialB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_cantorAdditiveFftMonomialB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_cantorAdditiveFftMonomialB2`:
  infinite-family existence of Cantor tower bases on `BinaryField (2 ^ m)` and monomial-input
  Cantor/Gao–Mateer additive FFT over `BinaryField w` ([Cantor1989], [GaoMateer2010]).

## References

* [Cantor1989]
* [GaoMateer2010]
* [LinChungHan2014]
* [vonZurGathenGerhard2013]
-/

public section

namespace Cslib.Circuits.Boolean.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Polynomial Finset

/-! ### 1. Pure XOR-linear `B₂` gate primitives and balanced XOR trees -/

/-- The binary XOR operation in the canonical full binary basis `B₂ = fullSignature 2 Bool`. -/
private def xorOpB2 : (fullSignature 2 Bool).Op :=
  .fn fun v => v 0 ^^ v 1

private theorem binaryB2Cost_xorOpB2 : binaryB2Cost xorOpB2 = 1 := by
  decide

private theorem two_pow_succ_eq (k : ℕ) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  ring

/-- A single two-input XOR gate in `B₂` reading wires `i` and `j`. -/
private def xorGate {n : ℕ} (i j : Fin n) : Circuit (fullSignature 2 Bool) n 1 :=
  Circuit.oneGate (σ := fullSignature 2 Bool) xorOpB2 (fun a => if a.val = 0 then i else j)

private theorem eval_xorGate {n : ℕ} (i j : Fin n) (x : BitString n) (o : Fin 1) :
    (xorGate i j).eval fullInterpretation x o = (x i ^^ x j) :=
  rfl

private theorem size_xorGate {n : ℕ} (i j : Fin n) : (xorGate i j).size = 1 :=
  rfl

private theorem depth_xorGate {n : ℕ} (i j : Fin n) : (xorGate i j).depth = 1 :=
  Circuit.depth_oneGate xorOpB2 _

private theorem cost_binaryB2Cost_xorGate {n : ℕ} (i j : Fin n) :
    (xorGate i j).program.cost binaryB2Cost = 1 := by
  unfold xorGate
  rw [Circuit.cost_program_oneGate, binaryB2Cost_xorOpB2]

private theorem depth_parallel_le {σ : Signature} {n m p q : ℕ}
    (c : Circuit σ n m) (d : Circuit σ p q) :
    (c.parallel d).depth ≤ max c.depth d.depth := by
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · exact (Circuit.depth_comp_le _ _).trans
      (by rw [Circuit.depth_wiring, add_zero]; exact le_max_left _ _)
  · exact (Circuit.depth_comp_le _ _).trans
      (by rw [Circuit.depth_wiring, add_zero]; exact le_max_right _ _)

private theorem depth_wiring_parallel_wiring_comp_le {σ : Signature} {n m p q r s t : ℕ}
    (wOut : Fin s → Fin (m + q)) (c : Circuit σ n m) (d : Circuit σ p q)
    (wIn : Fin (n + p) → Fin r) (pre : Circuit σ t r) {D₁ D₂ : ℕ}
    (hc : c.depth ≤ D₁) (hd : d.depth ≤ D₁) (hpre : pre.depth ≤ D₂) :
    ((Circuit.wiring σ wOut).comp
      (((c.parallel d).comp (Circuit.wiring σ wIn)).comp pre)).depth ≤ D₁ + D₂ := by
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, zero_add]
  refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add ?_ hpre)
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, add_zero]
  exact (depth_parallel_le c d).trans (max_le hc hd)

private theorem take_half_ne_nil {α : Type*} (a b : α) (rest : List α) :
    (a :: b :: rest).take ((a :: b :: rest).length / 2) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_take, List.length_nil, List.length_cons] at hlen
  omega

private theorem drop_half_ne_nil {α : Type*} (a b : α) (rest : List α) :
    (a :: b :: rest).drop ((a :: b :: rest).length / 2) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_nil, List.length_cons] at hlen
  omega

private theorem length_take_half_lt {α : Type*} (a b : α) (rest : List α) :
    ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length < (a :: b :: rest).length := by
  simp only [List.length_take, List.length_cons]
  omega

private theorem length_drop_half_lt {α : Type*} (a b : α) (rest : List α) :
    ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length < (a :: b :: rest).length := by
  simp only [List.length_drop, List.length_cons]
  omega

/-- A balanced binary XOR tree over a non-empty list of input coordinates, using `idxs.length - 1`
pure `B₂` XOR gates and depth at most `Nat.clog 2 idxs.length`. -/
private def xorTreeCircuit {n : ℕ} :
    (idxs : List (Fin n)) → idxs ≠ [] → Circuit (fullSignature 2 Bool) n 1
  | [], h => absurd rfl h
  | [i], _ => Circuit.wiring (fullSignature 2 Bool) fun _ => i
  | a :: b :: rest, _ =>
    let xs := a :: b :: rest
    have _hltL : (xs.take (xs.length / 2)).length < xs.length := length_take_half_lt a b rest
    have _hltR : (xs.drop (xs.length / 2)).length < xs.length := length_drop_half_lt a b rest
    (xorGate (0 : Fin 2) 1).comp
      ((xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest)).append
        (xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)))
termination_by idxs => idxs.length

private theorem foldl_xor_init {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc a => acc ^^ f a) init = (init ^^ l.foldl (fun acc a => acc ^^ f a) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f a), ih (f a), Bool.xor_assoc]

private theorem foldl_xor_append {α : Type*} (f : α → Bool) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldl (fun acc a => acc ^^ f a) false =
      (l₁.foldl (fun acc a => acc ^^ f a) false ^^ l₂.foldl (fun acc a => acc ^^ f a) false) := by
  rw [List.foldl_append, foldl_xor_init]

private theorem eval_xorTreeCircuit {n : ℕ} (idxs : List (Fin n)) (h : idxs ≠ [])
    (x : BitString n) :
    (xorTreeCircuit idxs h).eval fullInterpretation x 0 =
      idxs.foldl (fun acc i => acc ^^ x i) false := by
  match idxs with
  | [] => exact absurd rfl h
  | [i] =>
    simp only [xorTreeCircuit, circuit_simps, List.foldl_cons, List.foldl_nil, Bool.false_xor]
  | a :: b :: rest =>
    let xs := a :: b :: rest
    have _hltL := length_take_half_lt a b rest
    have _hltR := length_drop_half_lt a b rest
    rw [xorTreeCircuit]
    simp only [circuit_simps, eval_xorGate]
    change (Fin.append
        ((xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest)).eval
          fullInterpretation x)
        ((xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)).eval
          fullInterpretation x) (Fin.castAdd 1 0) ^^
      Fin.append
        ((xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest)).eval
          fullInterpretation x)
        ((xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)).eval
          fullInterpretation x) (Fin.natAdd 1 0)) = _
    rw [Fin.append_left, Fin.append_right,
      eval_xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest) x,
      eval_xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest) x,
      ← foldl_xor_append, List.take_append_drop]
termination_by idxs.length

private theorem size_xorTreeCircuit {n : ℕ} (idxs : List (Fin n)) (h : idxs ≠ []) :
    (xorTreeCircuit idxs h).size = idxs.length - 1 := by
  match idxs with
  | [] => exact absurd rfl h
  | [i] => simp [xorTreeCircuit]
  | a :: b :: rest =>
    let xs := a :: b :: rest
    have _hltL := length_take_half_lt a b rest
    have _hltR := length_drop_half_lt a b rest
    rw [xorTreeCircuit]
    simp only [circuit_simps, size_xorGate]
    rw [size_xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest),
      size_xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)]
    have hlen : (xs.take (xs.length / 2)).length + (xs.drop (xs.length / 2)).length =
        xs.length := by
      rw [← List.length_append, List.take_append_drop]
    have hLpos : 1 ≤ (xs.take (xs.length / 2)).length :=
      List.length_pos_of_ne_nil (take_half_ne_nil a b rest)
    have hRpos : 1 ≤ (xs.drop (xs.length / 2)).length :=
      List.length_pos_of_ne_nil (drop_half_ne_nil a b rest)
    change ((xs.take (xs.length / 2)).length - 1) +
      ((xs.drop (xs.length / 2)).length - 1) + 1 = xs.length - 1
    omega
termination_by idxs.length

private theorem depth_xorTreeCircuit_le {n : ℕ} (idxs : List (Fin n)) (h : idxs ≠ []) :
    (xorTreeCircuit idxs h).depth ≤ Nat.clog 2 idxs.length := by
  match idxs with
  | [] => exact absurd rfl h
  | [i] => simp [xorTreeCircuit]
  | a :: b :: rest =>
    let xs := a :: b :: rest
    have _hltL := length_take_half_lt a b rest
    have _hltR := length_drop_half_lt a b rest
    rw [xorTreeCircuit]
    have h1 := Circuit.depth_comp_le (xorGate (0 : Fin 2) 1)
      ((xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest)).append
        (xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)))
    have h2 := Circuit.depth_append_le
      (xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest))
      (xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest))
    have hdL := depth_xorTreeCircuit_le (xs.take (xs.length / 2)) (take_half_ne_nil a b rest)
    have hdR := depth_xorTreeCircuit_le (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)
    have hLle : (xs.take (xs.length / 2)).length ≤ (xs.length + 1) / 2 := by
      simp only [List.length_take, xs]; omega
    have hRle : (xs.drop (xs.length / 2)).length ≤ (xs.length + 1) / 2 := by
      simp only [List.length_drop, xs]; omega
    have hclog : Nat.clog 2 xs.length = Nat.clog 2 ((xs.length + 1) / 2) + 1 :=
      Nat.clog_of_one_lt one_lt_two (by simp [xs])
    have hmax : max (Nat.clog 2 (xs.take (xs.length / 2)).length)
        (Nat.clog 2 (xs.drop (xs.length / 2)).length) ≤ Nat.clog 2 ((xs.length + 1) / 2) :=
      max_le (Nat.clog_mono_right 2 hLle) (Nat.clog_mono_right 2 hRle)
    rw [depth_xorGate] at h1
    change ((xorGate (0 : Fin 2) 1).comp
      ((xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest)).append
        (xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)))).depth ≤
      Nat.clog 2 xs.length
    omega
termination_by idxs.length

private theorem cost_binaryB2Cost_xorTreeCircuit {n : ℕ} (idxs : List (Fin n)) (h : idxs ≠ []) :
    (xorTreeCircuit idxs h).program.cost binaryB2Cost = (xorTreeCircuit idxs h).size := by
  match idxs with
  | [] => exact absurd rfl h
  | [i] =>
    rw [xorTreeCircuit]
    simp only [circuit_simps]
  | a :: b :: rest =>
    let xs := a :: b :: rest
    have _hltL := length_take_half_lt a b rest
    have _hltR := length_drop_half_lt a b rest
    rw [xorTreeCircuit]
    simp only [circuit_simps]
    rw [cost_binaryB2Cost_xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest),
      cost_binaryB2Cost_xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest),
      cost_binaryB2Cost_xorGate, size_xorGate]
termination_by idxs.length

/-- Build a pure-XOR `B₂` circuit for an `m × n` Boolean linear map whose every row has at least
one nonzero entry, using at most `m * (n - 1)` XOR gates and depth at most `Nat.clog 2 n`. -/
private def xorLinearMapCircuit {n m : ℕ} (M : Fin m → Fin n → Bool)
    (hrow : ∀ j : Fin m, ∃ i : Fin n, M j i = true) :
    Circuit (fullSignature 2 Bool) n m :=
  Circuit.pi fun j =>
    let supp := (List.finRange n).filter (fun i => M j i)
    have hsupp : supp ≠ [] := by
      obtain ⟨i, hi⟩ := hrow j
      intro hemp
      have hmem : i ∈ supp := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
    xorTreeCircuit supp hsupp

private theorem bitEquiv_symm_foldl_xor_list {α : Type*} (f : α → Bool) (l : List α) :
    bitEquiv.symm (l.foldl (fun acc a => acc ^^ f a) false) =
      (l.map fun a => bitEquiv.symm (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, Bool.false_xor, foldl_xor_init, List.map_cons, List.sum_cons, ← ih]
    cases f a <;> cases l.foldl (fun acc b => acc ^^ f b) false <;> decide

private theorem eval_xorLinearMapCircuit {n m : ℕ} (M : Fin m → Fin n → Bool)
    (hrow : ∀ j : Fin m, ∃ i : Fin n, M j i = true) (x : BitString n) (j : Fin m) :
    (xorLinearMapCircuit M hrow).eval fullInterpretation x j =
      bitEquiv (∑ i : Fin n, if M j i then bitEquiv.symm (x i) else 0) := by
  simp only [xorLinearMapCircuit, Circuit.eval_pi]
  rw [eval_xorTreeCircuit]
  apply bitEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply, bitEquiv_symm_foldl_xor_list]
  have hsum :
      (∑ i : Fin n, if M j i = true then bitEquiv.symm (x i) else 0) =
        ((List.finRange n).map fun i => if M j i = true then bitEquiv.symm (x i) else 0).sum := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  clear hsum hrow
  induction (List.finRange n) with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases M j a <;> simp [ih]

private theorem size_xorLinearMapCircuit_le {n m : ℕ} (M : Fin m → Fin n → Bool)
    (hrow : ∀ j : Fin m, ∃ i : Fin n, M j i = true) :
    (xorLinearMapCircuit M hrow).size ≤ m * (n - 1) := by
  simp only [xorLinearMapCircuit, Circuit.size_pi]
  calc ∑ j : Fin m, (xorTreeCircuit ((List.finRange n).filter (fun i => M j i)) _).size
      = ∑ j : Fin m, (((List.finRange n).filter (fun i => M j i)).length - 1) := by
        refine Finset.sum_congr rfl fun j _ => size_xorTreeCircuit _ _
    _ ≤ ∑ _j : Fin m, (n - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hlen := List.length_filter_le (fun i => M j i) (List.finRange n)
        rw [List.length_finRange] at hlen
        omega
    _ = m * (n - 1) := by simp

private theorem depth_xorLinearMapCircuit_le {n m : ℕ} (M : Fin m → Fin n → Bool)
    (hrow : ∀ j : Fin m, ∃ i : Fin n, M j i = true) :
    (xorLinearMapCircuit M hrow).depth ≤ Nat.clog 2 n := by
  refine Circuit.depth_pi_le _ fun j => (depth_xorTreeCircuit_le _ _).trans ?_
  have hlen := List.length_filter_le (fun i => M j i) (List.finRange n)
  rw [List.length_finRange] at hlen
  exact Nat.clog_mono_right 2 hlen

private theorem cost_binaryB2Cost_xorLinearMapCircuit {n m : ℕ} (M : Fin m → Fin n → Bool)
    (hrow : ∀ j : Fin m, ∃ i : Fin n, M j i = true) :
    (xorLinearMapCircuit M hrow).program.cost binaryB2Cost = (xorLinearMapCircuit M hrow).size := by
  simp only [xorLinearMapCircuit, circuit_simps]
  exact Finset.sum_congr rfl fun j _ => cost_binaryB2Cost_xorTreeCircuit _ _

/-! ### 2. Polynomial and binary-field vector encodings -/

private theorem coeff_finPoly {R : Type*} [Semiring R] {n : ℕ} (c : Fin n → R) (j : ℕ) :
    (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val).coeff j =
      if h : j < n then c ⟨j, h⟩ else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hj : j < n
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi
      have hne : j ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · simp
  · rw [dite_eq_right hj, Finset.sum_eq_zero]
    intro i _
    have hne : j ≠ i.val := fun h => hj (h ▸ i.isLt)
    simp [hne]

/-- The univariate polynomial `∑_{i < n} a_i X^i ∈ (ZMod 2)[X]` encoded by `a : BitString n`. -/
@[expose] noncomputable def polyOfBitsFin {n : ℕ} (a : BitString n) : (ZMod 2)[X] :=
  ∑ i : Fin n, Polynomial.C (bitEquiv.symm (a i)) * Polynomial.X ^ i.val

/-- Coefficient `j` of `polyOfBitsFin a` is `bitEquiv.symm (a ⟨j, h⟩)` when `j < n`, and `0`
otherwise. -/
theorem coeff_polyOfBitsFin {n : ℕ} (a : BitString n) (j : ℕ) :
    (polyOfBitsFin a).coeff j = if h : j < n then bitEquiv.symm (a ⟨j, h⟩) else 0 :=
  coeff_finPoly (fun i => bitEquiv.symm (a i)) j

/-- Encoding `n`-bit strings as polynomials of degree `< n` over `ZMod 2` via `polyOfBitsFin` is
injective. -/
theorem polyOfBitsFin_injective {n : ℕ} : Function.Injective (@polyOfBitsFin n) := by
  intro a b h
  funext i
  have hc := congrArg (fun p => p.coeff i.val) h
  simp only [coeff_polyOfBitsFin, i.isLt, dite_true] at hc
  exact bitEquiv.symm.injective hc

private theorem polyOfBitsFin_xor {n : ℕ} (a b : BitString n) :
    polyOfBitsFin (fun i => a i ^^ b i) = polyOfBitsFin a + polyOfBitsFin b := by
  simp only [polyOfBitsFin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxor : bitEquiv.symm (a i ^^ b i) = bitEquiv.symm (a i) + bitEquiv.symm (b i) := by
    cases a i <;> cases b i <;> decide
  rw [hxor, map_add, add_mul]

private theorem polyOfBitsFin_split {n m : ℕ} (hm : m ≤ n) (a : BitString n) :
    polyOfBitsFin a =
      polyOfBitsFin (fun i : Fin m => a ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) +
        Polynomial.X ^ m *
          polyOfBitsFin (fun i : Fin (n - m) => a ⟨m + i.val, by have := i.isLt; omega⟩) := by
  have hnm : m + (n - m) = n := by omega
  simp only [polyOfBitsFin, Finset.mul_sum]
  rw [← Fin.sum_congr' _ hnm, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change Polynomial.C (bitEquiv.symm (a ⟨m + i.val, _⟩)) * Polynomial.X ^ (m + i.val) =
    Polynomial.X ^ m * (Polynomial.C (bitEquiv.symm (a ⟨m + i.val, _⟩)) * Polynomial.X ^ i.val)
  rw [pow_add]
  ring

private theorem polyOfBitsFin_two_pow_split {k : ℕ} (b : BitString (2 ^ (k + 1))) :
    polyOfBitsFin b =
      polyOfBitsFin (fun j : Fin (2 ^ k) =>
          b ⟨j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩) +
        Polynomial.X ^ 2 ^ k *
          polyOfBitsFin (fun j : Fin (2 ^ k) =>
            b ⟨2 ^ k + j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩) := by
  have h2 := two_pow_succ_eq k
  have hle : 2 ^ k ≤ 2 ^ (k + 1) := by
    rw [h2]
    exact Nat.le_add_right _ _
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
    rw [h2, Nat.add_sub_cancel]
  rw [polyOfBitsFin_split hle b]
  congr 2
  simp only [polyOfBitsFin]
  rw [← Fin.sum_congr' _ hsub]
  rfl

private theorem X_add_one_pow_two_pow (r : ℕ) :
    (Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 ^ r = Polynomial.X ^ 2 ^ r + 1 := by
  have h := add_pow_char_pow (R := (ZMod 2)[X]) (p := 2) Polynomial.X 1 r
  simpa only [one_pow] using h

private theorem comp_X_add_one_involutive (p : (ZMod 2)[X]) :
    (p.comp (Polynomial.X + 1)).comp (Polynomial.X + 1) = p := by
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
    add_assoc, CharTwo.add_self_eq_zero, add_zero, Polynomial.comp_X]

/-- The univariate polynomial `∑_{i < n} c_i X^i ∈ (BinaryField w)[X]` encoded by
`c : Fin n → BinaryField w`. -/
@[expose] noncomputable def polyOfFieldVec {n w : ℕ} (c : Fin n → BinaryField w) :
    (BinaryField w)[X] :=
  ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val

/-- Coefficient `j` of `polyOfFieldVec c` is `c ⟨j, h⟩` when `j < n`, and `0` otherwise. -/
theorem coeff_polyOfFieldVec {n w : ℕ} (c : Fin n → BinaryField w) (j : ℕ) :
    (polyOfFieldVec c).coeff j = if h : j < n then c ⟨j, h⟩ else 0 :=
  coeff_finPoly c j

/-- Encode a vector `c : Fin n → BinaryField w` as a flat bit string of length `n * w` via
`BinaryField.equivBits hw`. -/
@[expose] noncomputable def encodeFieldVec {n w : ℕ} (hw : w ≠ 0)
    (c : Fin n → BinaryField w) : BitString (n * w) := fun p =>
  let ij := finProdFinEquiv.symm p
  BinaryField.equivBits hw (c ij.1) ij.2

/-- Decode a flat bit string of length `n * w` into `Fin n → BinaryField w`. -/
@[expose] noncomputable def decodeFieldVec {n w : ℕ} (hw : w ≠ 0) (x : BitString (n * w)) :
    Fin n → BinaryField w := fun i =>
  (BinaryField.equivBits hw).symm fun j => x (finProdFinEquiv (i, j))

/-- Decoding `encodeFieldVec hw c` recovers the field vector `c`. -/
@[simp] theorem decodeFieldVec_encodeFieldVec {n w : ℕ} (hw : w ≠ 0)
    (c : Fin n → BinaryField w) :
    decodeFieldVec hw (encodeFieldVec hw c) = c := by
  funext i
  simp only [decodeFieldVec, encodeFieldVec, Equiv.symm_apply_apply]
  exact (BinaryField.equivBits hw).symm_apply_apply (c i)

/-- Re-encoding `decodeFieldVec hw x` recovers the flat bit string `x`. -/
@[simp] theorem encodeFieldVec_decodeFieldVec {n w : ℕ} (hw : w ≠ 0)
    (x : BitString (n * w)) :
    encodeFieldVec hw (decodeFieldVec hw x) = x := by
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [encodeFieldVec, decodeFieldVec, Equiv.symm_apply_apply, AddEquiv.apply_symm_apply]

/-- Parallel bit-plane lift of a `B₂` circuit `c` to `w`-bit blocks (e.g. elements of
`BinaryField w`), multiplying gate count by `w` and preserving depth. -/
private def fieldVecLiftB2 {n m : ℕ} (w : ℕ) (c : Circuit (fullSignature 2 Bool) n m) :
    Circuit (fullSignature 2 Bool) (n * w) (m * w) :=
  let transposeIn := Circuit.wiringOn (fullSignature 2 Bool)
    (finProdFinEquiv (m := n) (n := w)) (finProdFinEquiv (m := w) (n := n)) Prod.swap
  let transposeOut := Circuit.wiringOn (fullSignature 2 Bool)
    (finProdFinEquiv (m := w) (n := m)) (finProdFinEquiv (m := m) (n := w)) Prod.swap
  transposeOut.comp ((c.replicate w).comp transposeIn)

private theorem size_fieldVecLiftB2 {n m : ℕ} (w : ℕ) (c : Circuit (fullSignature 2 Bool) n m) :
    (fieldVecLiftB2 w c).size = w * c.size := by
  simp only [fieldVecLiftB2, circuit_simps, Circuit.size_replicate, Nat.zero_add, Nat.add_zero]

private theorem depth_fieldVecLiftB2_le {n m : ℕ} (w : ℕ) (c : Circuit (fullSignature 2 Bool) n m) :
    (fieldVecLiftB2 w c).depth ≤ c.depth := by
  unfold fieldVecLiftB2
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.wiringOn, Circuit.depth_wiring, zero_add]
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.wiringOn, Circuit.depth_wiring, add_zero]
  exact Circuit.depth_replicate_le c w

private theorem cost_binaryB2Cost_fieldVecLiftB2 {n m : ℕ} (w : ℕ)
    (c : Circuit (fullSignature 2 Bool) n m) :
    (fieldVecLiftB2 w c).program.cost binaryB2Cost = w * c.program.cost binaryB2Cost := by
  simp only [fieldVecLiftB2, circuit_simps, Circuit.cost_program_replicate, Nat.zero_add,
    Nat.add_zero]

private theorem eval_fieldVecLiftB2 {n m : ℕ} (w : ℕ) (c : Circuit (fullSignature 2 Bool) n m)
    (x : BitString (n * w)) (i : Fin m) (b : Fin w) :
    (fieldVecLiftB2 w c).eval fullInterpretation x (finProdFinEquiv (i, b)) =
      c.eval fullInterpretation (fun r => x (finProdFinEquiv (r, b))) i := by
  simp only [fieldVecLiftB2, circuit_simps, Equiv.symm_apply_apply, Prod.swap_prod_mk]
  rw [Circuit.eval_replicate_apply]
  congr 1
  funext r
  simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply, Prod.swap_prod_mk]

/-! ### 3. Divide-and-conquer polynomial Taylor shift `p(X) ↦ p(X + 1)` over `ZMod 2` -/

/-- One butterfly stage of the power-of-two Taylor shift: maps `(a₀, a₁)` to `(a₀ ⊕ a₁, a₁)`
using `2 ^ k` pure XOR gates and depth `≤ 1`. -/
private def taylorShiftStepB2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ (k + 1)) :=
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
  let lo : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ k) :=
    Circuit.pi fun j : Fin (2 ^ k) =>
      xorGate (Fin.cast h2 (Fin.castAdd (2 ^ k) j)) (Fin.cast h2 (Fin.natAdd (2 ^ k) j))
  let hi : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin (2 ^ k) =>
      Fin.cast h2 (Fin.natAdd (2 ^ k) j)
  (Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)).comp (lo.append hi)

/-- Explicit pure-XOR `B₂` circuit computing the polynomial Taylor shift `p(X) ↦ p(X + 1)` over
`ZMod 2` for polynomials of degree `< 2 ^ k`, using `k * 2 ^ (k - 1)` XOR gates and depth `≤ k`. -/
def taylorShiftB2 : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k) (2 ^ k)
  | 0 => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1 =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)
    mergeOut.comp ((((taylorShiftB2 k).parallel (taylorShiftB2 k)).comp splitIn).comp
      (taylorShiftStepB2 k))

/-- One split stage of the arbitrary-degree Taylor shift at `m` (`1 ≤ m < n ≤ 2 * m`): XORs the
upper `n - m` coefficients into the first `n - m` lower coefficients using `n - m` XOR gates and
depth `≤ 1`. -/
private def taylorShiftGeneralStepB2 (n m : ℕ) (hm1 : m < n) :
    Circuit (fullSignature 2 Bool) n (m + (n - m)) :=
  let lo : Circuit (fullSignature 2 Bool) n m :=
    Circuit.pi fun j : Fin m =>
      if hj : j.val < n - m then
        xorGate ⟨j.val, lt_trans j.isLt hm1⟩ ⟨m + j.val, by omega⟩
      else
        Circuit.wiring (fullSignature 2 Bool) fun _ => ⟨j.val, lt_trans j.isLt hm1⟩
  let hi : Circuit (fullSignature 2 Bool) n (n - m) :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin (n - m) => ⟨m + j.val, by omega⟩
  lo.append hi

/-- Explicit pure-XOR `B₂` circuit computing the polynomial Taylor shift `p(X) ↦ p(X + 1)` over
`ZMod 2` for arbitrary degree bound `n : ℕ`, with size `≤ n * Nat.log 2 n` and depth
`≤ Nat.clog 2 n`. -/
def taylorShiftGeneralB2 (n : ℕ) : Circuit (fullSignature 2 Bool) n n :=
  if hn : n ≤ 1 then
    Circuit.wiring (fullSignature 2 Bool) id
  else
    let m := 2 ^ Nat.log 2 (n - 1)
    have hpos : n - 1 ≠ 0 := by omega
    have hm1 : m < n := by
      have hle : m ≤ n - 1 := Nat.pow_log_le_self 2 hpos
      omega
    have hlt2 : n - m < n := by
      have hmp : 0 < m := Nat.two_pow_pos (Nat.log 2 (n - 1))
      omega
    have hnm : m + (n - m) = n := by omega
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hnm.symm)
    mergeOut.comp
      (((taylorShiftGeneralB2 m).parallel (taylorShiftGeneralB2 (n - m))).comp
        (taylorShiftGeneralStepB2 n m hm1))
termination_by n

private theorem eval_taylorShiftStepB2 (k : ℕ) (a : BitString (2 ^ (k + 1))) (j : Fin (2 ^ k)) :
    (taylorShiftStepB2 k).eval fullInterpretation a
        ⟨j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ =
        (a ⟨j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ ^^
          a ⟨2 ^ k + j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩) ∧
      (taylorShiftStepB2 k).eval fullInterpretation a
        ⟨2 ^ k + j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ =
        a ⟨2 ^ k + j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ := by
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
  constructor
  · unfold taylorShiftStepB2
    simp only [circuit_simps]
    rw [show Fin.cast h2.symm ⟨j.val, by have := j.isLt; omega⟩ = Fin.castAdd (2 ^ k) j from
      Fin.ext rfl]
    simp only [Fin.append_left, eval_xorGate]
    rfl
  · unfold taylorShiftStepB2
    simp only [circuit_simps]
    rw [show Fin.cast h2.symm ⟨2 ^ k + j.val, by have := j.isLt; omega⟩ = Fin.natAdd (2 ^ k) j from
      Fin.ext rfl]
    simp only [Fin.append_right]
    rfl

private theorem size_taylorShiftStepB2 (k : ℕ) : (taylorShiftStepB2 k).size = 2 ^ k := by
  simp [taylorShiftStepB2, circuit_simps, size_xorGate]

private theorem depth_taylorShiftStepB2_le (k : ℕ) : (taylorShiftStepB2 k).depth ≤ 1 := by
  unfold taylorShiftStepB2
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, zero_add]
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · exact Circuit.depth_pi_le _ fun _ => by rw [depth_xorGate]
  · rw [Circuit.depth_wiring]; exact Nat.zero_le 1

private theorem cost_binaryB2Cost_taylorShiftStepB2 (k : ℕ) :
    (taylorShiftStepB2 k).program.cost binaryB2Cost = 2 ^ k := by
  simp only [taylorShiftStepB2, circuit_simps, cost_binaryB2Cost_xorGate, Nat.add_zero,
    Nat.mul_one]

/-- **Correctness of `taylorShiftB2`:** `taylorShiftB2 k` computes `p(X) ↦ p(X + 1)` in
`(ZMod 2)[X]` ([GaoMateer2010], [vonZurGathenGerhard2013]). -/
theorem eval_taylorShiftB2 (k : ℕ) (a : BitString (2 ^ k)) :
    polyOfBitsFin ((taylorShiftB2 k).eval fullInterpretation a) =
      (polyOfBitsFin a).comp (Polynomial.X + 1) := by
  induction k with
  | zero =>
    simp only [taylorShiftB2, circuit_simps, Function.comp_id]
    have h1 : (1 : ℕ) = 2 ^ 0 := rfl
    simp only [polyOfBitsFin]
    rw [← Fin.sum_congr' _ h1, Fin.sum_univ_one]
    simp
  | succ k ih =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    let lo : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun j =>
      ⟨j.val, lt_trans j.isLt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k))⟩
    let hi : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun j =>
      ⟨2 ^ k + j.val, by
        have := j.isLt
        omega⟩
    let a0 : BitString (2 ^ k) := fun j => a (lo j)
    let a1 : BitString (2 ^ k) := fun j => a (hi j)
    let out := (taylorShiftB2 (k + 1)).eval fullInterpretation a
    have hout0 : (fun j : Fin (2 ^ k) => out (lo j)) =
        (taylorShiftB2 k).eval fullInterpretation (fun i => a0 i ^^ a1 i) := by
      funext j
      simp only [out, lo, taylorShiftB2, circuit_simps, Circuit.eval_parallel]
      rw [show Fin.cast h2.symm (lo j) = Fin.castAdd (2 ^ k) j from Fin.ext rfl, Fin.append_left]
      congr 1
      funext i
      exact (eval_taylorShiftStepB2 k a i).1
    have hout1 : (fun j : Fin (2 ^ k) => out (hi j)) =
        (taylorShiftB2 k).eval fullInterpretation a1 := by
      funext j
      simp only [out, hi, taylorShiftB2, circuit_simps, Circuit.eval_parallel]
      rw [show Fin.cast h2.symm (hi j) = Fin.natAdd (2 ^ k) j from Fin.ext rfl, Fin.append_right]
      congr 1
      funext i
      exact (eval_taylorShiftStepB2 k a i).2
    change polyOfBitsFin out = _
    rw [polyOfBitsFin_two_pow_split out, polyOfBitsFin_two_pow_split a]
    change polyOfBitsFin (fun j => out (lo j)) +
        Polynomial.X ^ 2 ^ k * polyOfBitsFin (fun j => out (hi j)) =
      (polyOfBitsFin a0 + Polynomial.X ^ 2 ^ k * polyOfBitsFin a1).comp (Polynomial.X + 1)
    rw [hout0, hout1, ih, ih, polyOfBitsFin_xor, Polynomial.add_comp, Polynomial.add_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, X_add_one_pow_two_pow]
    ring

/-- **Involutivity of `taylorShiftB2`:** applying `taylorShiftB2 k` twice recovers the input. -/
theorem eval_taylorShiftB2_involutive (k : ℕ) (a : BitString (2 ^ k)) :
    (taylorShiftB2 k).eval fullInterpretation
      ((taylorShiftB2 k).eval fullInterpretation a) = a := by
  apply polyOfBitsFin_injective
  rw [eval_taylorShiftB2, eval_taylorShiftB2, comp_X_add_one_involutive]

/-- **Exact gate count of `taylorShiftB2`:** `k * 2 ^ (k - 1)` XOR gates. -/
theorem size_taylorShiftB2 (k : ℕ) : (taylorShiftB2 k).size = k * 2 ^ (k - 1) := by
  induction k with
  | zero => simp [taylorShiftB2]
  | succ k ih =>
    simp only [taylorShiftB2, circuit_simps, Circuit.size_parallel, size_taylorShiftStepB2, ih,
      Nat.add_zero, Nat.zero_add]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Depth bound of `taylorShiftB2`:** at most `k = Nat.log 2 (2 ^ k)`. -/
theorem depth_taylorShiftB2_le (k : ℕ) : (taylorShiftB2 k).depth ≤ k := by
  induction k with
  | zero => simp [taylorShiftB2]
  | succ k ih =>
    exact depth_wiring_parallel_wiring_comp_le _ _ _ _ _ ih ih (depth_taylorShiftStepB2_le k)

/-- **Pure binary-XOR cost of `taylorShiftB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_taylorShiftB2 (k : ℕ) :
    (taylorShiftB2 k).program.cost binaryB2Cost = (taylorShiftB2 k).size := by
  induction k with
  | zero => simp [taylorShiftB2, circuit_simps]
  | succ k ih =>
    simp only [taylorShiftB2, circuit_simps, Circuit.cost_program_parallel, Circuit.size_parallel,
      cost_binaryB2Cost_taylorShiftStepB2, size_taylorShiftStepB2, ih, Nat.zero_add, Nat.add_zero]

private theorem eval_taylorShiftGeneralStepB2 (n m : ℕ) (hm1 : m < n) (a : BitString n) :
    (∀ j : Fin m, (taylorShiftGeneralStepB2 n m hm1).eval fullInterpretation a
        (Fin.castAdd (n - m) j) =
      if hj : j.val < n - m then
        (a ⟨j.val, lt_trans j.isLt hm1⟩ ^^ a ⟨m + j.val, by omega⟩)
      else
        a ⟨j.val, lt_trans j.isLt hm1⟩) ∧
    (∀ j : Fin (n - m), (taylorShiftGeneralStepB2 n m hm1).eval fullInterpretation a
        (Fin.natAdd m j) = a ⟨m + j.val, by have := j.isLt; omega⟩) := by
  constructor
  · intro j
    simp only [taylorShiftGeneralStepB2, circuit_simps]
    split_ifs with hj
    · rw [eval_xorGate]
    · simp [circuit_simps]
  · intro j
    simp only [taylorShiftGeneralStepB2, circuit_simps]

private theorem size_taylorShiftGeneralStepB2 (n m : ℕ) (hm1 : m < n) (hm2 : n - m ≤ m) :
    (taylorShiftGeneralStepB2 n m hm1).size = n - m := by
  simp only [taylorShiftGeneralStepB2, circuit_simps, Nat.add_zero]
  have hsum : (∑ j : Fin m,
      (if hj : j.val < n - m then
          xorGate ⟨j.val, lt_trans j.isLt hm1⟩ ⟨m + j.val, by omega⟩
        else
          Circuit.wiring (fullSignature 2 Bool) fun _ => ⟨j.val, lt_trans j.isLt hm1⟩).size) =
      ∑ j : Fin m, if j.val < n - m then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact size_xorGate _ _
    · exact Circuit.size_wiring _
  rw [hsum, Finset.sum_boole, Nat.cast_id, ← Finset.card_range (n - m)]
  refine Finset.card_bij (fun (j : Fin m) _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_range] at hj
    exact Finset.mem_range.mpr hj
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨⟨k, lt_of_lt_of_le hk hm2⟩, by simp [hk], rfl⟩

private theorem depth_taylorShiftGeneralStepB2_le (n m : ℕ) (hm1 : m < n) :
    (taylorShiftGeneralStepB2 n m hm1).depth ≤ 1 := by
  unfold taylorShiftGeneralStepB2
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · refine Circuit.depth_pi_le _ fun j => ?_
    split_ifs
    · rw [depth_xorGate]
    · rw [Circuit.depth_wiring]; exact Nat.zero_le 1
  · rw [Circuit.depth_wiring]; exact Nat.zero_le 1

private theorem cost_binaryB2Cost_taylorShiftGeneralStepB2 (n m : ℕ) (hm1 : m < n) :
    (taylorShiftGeneralStepB2 n m hm1).program.cost binaryB2Cost =
      (taylorShiftGeneralStepB2 n m hm1).size := by
  simp only [taylorShiftGeneralStepB2, circuit_simps, Nat.add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < n - m
  · have hif :
        (if h : j.val < n - m then xorGate ⟨j.val, lt_trans j.isLt hm1⟩ ⟨m + j.val, by omega⟩
          else Circuit.wiring (fullSignature 2 Bool) fun _ => ⟨j.val, lt_trans j.isLt hm1⟩) =
        xorGate ⟨j.val, lt_trans j.isLt hm1⟩ ⟨m + j.val, by omega⟩ := dite_eq_left hj
    rw [hif, cost_binaryB2Cost_xorGate, size_xorGate]
  · have hif :
        (if h : j.val < n - m then xorGate ⟨j.val, lt_trans j.isLt hm1⟩ ⟨m + j.val, by omega⟩
          else Circuit.wiring (fullSignature 2 Bool) fun _ => ⟨j.val, lt_trans j.isLt hm1⟩) =
        Circuit.wiring (fullSignature 2 Bool) fun _ => ⟨j.val, lt_trans j.isLt hm1⟩ :=
      dite_eq_right hj
    rw [hif]
    simp only [circuit_simps]

private theorem pow_log_pred_bounds {n : ℕ} (hn : ¬ n ≤ 1) :
    2 ^ Nat.log 2 (n - 1) < n ∧
      n - 2 ^ Nat.log 2 (n - 1) ≤ 2 ^ Nat.log 2 (n - 1) ∧
      n - 2 ^ Nat.log 2 (n - 1) < n ∧
      2 ^ Nat.log 2 (n - 1) + (n - 2 ^ Nat.log 2 (n - 1)) = n := by
  have hpos : n - 1 ≠ 0 := by omega
  have hle : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 hpos
  have hlt : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two (n - 1)
  have hpow := two_pow_succ_eq (Nat.log 2 (n - 1))
  have hmp : 0 < 2 ^ Nat.log 2 (n - 1) := Nat.two_pow_pos _
  omega

private theorem polyOfBitsFin_padRight {m r : ℕ} (hr : r ≤ m) (b : BitString r) :
    polyOfBitsFin (fun j : Fin m => if hj : j.val < r then b ⟨j.val, hj⟩ else false) =
      polyOfBitsFin b := by
  ext j
  simp only [coeff_polyOfBitsFin]
  by_cases hj1 : j < r
  · have hj2 : j < m := lt_of_lt_of_le hj1 hr
    simp [hj1, hj2]
  · by_cases hj2 : j < m <;> simp [hj1, hj2]

/-- **Correctness of `taylorShiftGeneralB2`:** computes `p(X) ↦ p(X + 1)` for every `n : ℕ`. -/
theorem eval_taylorShiftGeneralB2 (n : ℕ) (a : BitString n) :
    polyOfBitsFin ((taylorShiftGeneralB2 n).eval fullInterpretation a) =
      (polyOfBitsFin a).comp (Polynomial.X + 1) := by
  rw [taylorShiftGeneralB2]
  split_ifs with hn
  · rcases n with _ | _ | n'
    · simp [polyOfBitsFin]
    · simp [polyOfBitsFin]
    · omega
  · set m := 2 ^ Nat.log 2 (n - 1)
    obtain ⟨hm1, hm2, hlt2, hnm⟩ := pow_log_pred_bounds hn
    let a0 : BitString m := fun j => a ⟨j.val, lt_trans j.isLt hm1⟩
    let a1 : BitString (n - m) := fun j => a ⟨m + j.val, by have := j.isLt; omega⟩
    let a1pad : BitString m := fun j => if hj : j.val < n - m then a1 ⟨j.val, hj⟩ else false
    let out := ((Circuit.wiring (fullSignature 2 Bool) (Fin.cast hnm.symm)).comp
      (((taylorShiftGeneralB2 m).parallel (taylorShiftGeneralB2 (n - m))).comp
        (taylorShiftGeneralStepB2 n m hm1))).eval fullInterpretation a
    have hout0 : (fun j : Fin m => out ⟨j.val, lt_trans j.isLt hm1⟩) =
        (taylorShiftGeneralB2 m).eval fullInterpretation (fun j => a0 j ^^ a1pad j) := by
      funext j
      simp only [out, circuit_simps, Circuit.eval_parallel]
      rw [show Fin.cast hnm.symm ⟨j.val, lt_trans j.isLt hm1⟩ = Fin.castAdd (n - m) j from
        Fin.ext rfl, Fin.append_left]
      congr 1; funext i
      simp only [Function.comp_apply, (eval_taylorShiftGeneralStepB2 n m hm1 a).1 i, a0, a1pad, a1]
      split_ifs <;> simp
    have hout1 : (fun j : Fin (n - m) => out ⟨m + j.val, by have := j.isLt; omega⟩) =
        (taylorShiftGeneralB2 (n - m)).eval fullInterpretation a1 := by
      funext j
      simp only [out, circuit_simps, Circuit.eval_parallel]
      rw [show Fin.cast hnm.symm ⟨m + j.val, by have := j.isLt; omega⟩ = Fin.natAdd m j from
        Fin.ext rfl, Fin.append_right]
      congr 1; funext i
      exact (eval_taylorShiftGeneralStepB2 n m hm1 a).2 i
    change polyOfBitsFin out = _
    rw [polyOfBitsFin_split (le_of_lt hm1), hout0, hout1, eval_taylorShiftGeneralB2 m,
      eval_taylorShiftGeneralB2 (n - m), polyOfBitsFin_xor, polyOfBitsFin_padRight hm2 a1,
      Polynomial.add_comp, polyOfBitsFin_split (le_of_lt hm1) a]
    change (polyOfBitsFin a0).comp (Polynomial.X + 1) +
        (polyOfBitsFin a1).comp (Polynomial.X + 1) +
        Polynomial.X ^ m * (polyOfBitsFin a1).comp (Polynomial.X + 1) =
      (polyOfBitsFin a0 + Polynomial.X ^ m * polyOfBitsFin a1).comp (Polynomial.X + 1)
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      X_add_one_pow_two_pow]
    ring
termination_by n

private def bitPopCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bitPopCount ((n + 1) / 2)

private theorem bitPopCount_zero : bitPopCount 0 = 0 := by
  rw [bitPopCount]

private theorem bitPopCount_one : bitPopCount 1 = 1 := by
  rw [bitPopCount]
  simp [bitPopCount_zero]

private theorem bitPopCount_two_pow (r : ℕ) : bitPopCount (2 ^ r) = 1 := by
  induction r with
  | zero => exact bitPopCount_one
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) := Nat.two_pow_pos (r + 1)
    rw [← Nat.sub_add_cancel hpos, bitPopCount, Nat.sub_add_cancel hpos,
      show 2 ^ (r + 1) = 2 * 2 ^ r by ring, Nat.mul_mod_right, zero_add,
      Nat.mul_div_right _ two_pos, ih]

private theorem bitPopCount_two_pow_add {r t : ℕ} (ht : t < 2 ^ r) :
    bitPopCount (2 ^ r + t) = 1 + bitPopCount t := by
  induction r generalizing t with
  | zero =>
    obtain rfl : t = 0 := by omega
    simp [bitPopCount_one, bitPopCount_zero]
  | succ r ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · rw [add_zero, bitPopCount_two_pow, bitPopCount_zero, add_zero]
    · have hsum_pos : 0 < 2 ^ (r + 1) + t := by omega
      have hdiv : (2 ^ (r + 1) + t) / 2 = 2 ^ r + t / 2 := by
        rw [show 2 ^ (r + 1) = 2 * 2 ^ r by ring, Nat.mul_add_div two_pos]
      have hmod : (2 ^ (r + 1) + t) % 2 = t % 2 := by
        rw [show 2 ^ (r + 1) = 2 * 2 ^ r by ring, Nat.mul_add_mod]
      have ht_div : t / 2 < 2 ^ r := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      rw [← Nat.sub_add_cancel hsum_pos, bitPopCount, Nat.sub_add_cancel hsum_pos, hmod, hdiv,
        ih ht_div]
      rw [← Nat.sub_add_cancel htpos, bitPopCount, Nat.sub_add_cancel htpos]
      omega

private theorem bitPopCount_le_of_lt_two_pow {r j : ℕ} (hj : j < 2 ^ r) :
    bitPopCount j ≤ r := by
  induction r generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rw [bitPopCount_zero]
  | succ r ih =>
    rcases j with _ | j'
    · rw [bitPopCount_zero]; exact Nat.zero_le _
    · rw [bitPopCount]
      have hdiv : (j' + 1) / 2 < 2 ^ r := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      have := ih hdiv
      omega

private theorem bitPopCount_le_of_succ_lt_two_pow {r j : ℕ} (hj : j + 1 < 2 ^ (r + 1)) :
    bitPopCount j ≤ r := by
  induction r generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rw [bitPopCount_zero]
  | succ r ih =>
    rcases j with _ | j'
    · rw [bitPopCount_zero]; exact Nat.zero_le _
    · rw [bitPopCount]
      by_cases hpar : (j' + 1) % 2 = 0
      · rw [hpar, zero_add]
        have hdiv : (j' + 1) / 2 < 2 ^ (r + 1) := by
          have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
          omega
        exact bitPopCount_le_of_lt_two_pow hdiv
      · have hmod : (j' + 1) % 2 = 1 := by omega
        rw [hmod]
        have hdiv : (j' + 1) / 2 + 1 < 2 ^ (r + 1) := by
          have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
          omega
        have := ih hdiv
        omega

private theorem size_taylorShiftGeneralB2_eq_sum_bitPopCount (n : ℕ) :
    (taylorShiftGeneralB2 n).size = ∑ j ∈ Finset.range n, bitPopCount j := by
  rw [taylorShiftGeneralB2]
  split_ifs with hn
  · rcases n with _ | _ | n'
    · simp
    · simp [bitPopCount_zero]
    · omega
  · set m := 2 ^ Nat.log 2 (n - 1)
    obtain ⟨hm1, hm2, hlt2, hnm⟩ := pow_log_pred_bounds hn
    simp only [circuit_simps, Circuit.size_parallel, Nat.add_zero]
    rw [size_taylorShiftGeneralStepB2 n m hm1 hm2,
      size_taylorShiftGeneralB2_eq_sum_bitPopCount m,
      size_taylorShiftGeneralB2_eq_sum_bitPopCount (n - m)]
    conv_rhs => rw [← hnm, Finset.sum_range_add]
    have htail : ∑ t ∈ Finset.range (n - m), bitPopCount (m + t) =
        (n - m) + ∑ t ∈ Finset.range (n - m), bitPopCount t := by
      calc ∑ t ∈ Finset.range (n - m), bitPopCount (m + t)
          = ∑ t ∈ Finset.range (n - m), (1 + bitPopCount t) :=
            Finset.sum_congr rfl fun t ht =>
              bitPopCount_two_pow_add (lt_of_lt_of_le (Finset.mem_range.mp ht) hm2)
        _ = (n - m) + ∑ t ∈ Finset.range (n - m), bitPopCount t := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [htail]
    change (n - m) + (∑ j ∈ Finset.range m, bitPopCount j +
        ∑ j ∈ Finset.range (n - m), bitPopCount j) =
      ∑ j ∈ Finset.range m, bitPopCount j + ((n - m) + ∑ j ∈ Finset.range (n - m), bitPopCount j)
    omega
termination_by n

/-- **Gate count of `taylorShiftGeneralB2`:** at most `n * Nat.log 2 n` XOR gates for all `n`. -/
theorem size_taylorShiftGeneralB2_le (n : ℕ) :
    (taylorShiftGeneralB2 n).size ≤ n * Nat.log 2 n := by
  rw [size_taylorShiftGeneralB2_eq_sum_bitPopCount]
  calc ∑ j ∈ Finset.range n, bitPopCount j
      ≤ ∑ _j ∈ Finset.range n, Nat.log 2 n := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
        exact bitPopCount_le_of_succ_lt_two_pow (by omega)
    _ = n * Nat.log 2 n := by simp

/-- **Depth bound of `taylorShiftGeneralB2`:** at most `Nat.clog 2 n` for all `n`. -/
theorem depth_taylorShiftGeneralB2_le (n : ℕ) :
    (taylorShiftGeneralB2 n).depth ≤ Nat.clog 2 n := by
  rw [taylorShiftGeneralB2]
  split_ifs with hn
  · simp
  · dsimp only
    set m := 2 ^ Nat.log 2 (n - 1)
    obtain ⟨hm1, hm2, hlt2, _⟩ := pow_log_pred_bounds hn
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, zero_add]
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hstep := depth_taylorShiftGeneralStepB2_le n m hm1
    have hpar : ((taylorShiftGeneralB2 m).parallel (taylorShiftGeneralB2 (n - m))).depth ≤
        Nat.log 2 (n - 1) := by
      refine (depth_parallel_le _ _).trans (max_le ?_ ?_)
      · exact (depth_taylorShiftGeneralB2_le m).trans
          (by simp [m, Nat.clog_pow _ _ one_lt_two])
      · exact (depth_taylorShiftGeneralB2_le (n - m)).trans
          ((Nat.clog_mono_right 2 hm2).trans (by simp [Nat.clog_pow _ _ one_lt_two]))
    have hclog : Nat.log 2 (n - 1) + 1 ≤ Nat.clog 2 n := by
      by_contra hlt
      have hle : Nat.clog 2 n ≤ Nat.log 2 (n - 1) := by omega
      have hnle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
      have hpowle : 2 ^ Nat.clog 2 n ≤ m := Nat.pow_le_pow_right two_pos hle
      omega
    exact (Nat.add_le_add hpar hstep).trans hclog
termination_by n

/-- **Pure binary-XOR cost of `taylorShiftGeneralB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_taylorShiftGeneralB2 (n : ℕ) :
    (taylorShiftGeneralB2 n).program.cost binaryB2Cost = (taylorShiftGeneralB2 n).size := by
  by_cases hn : n ≤ 1
  · conv_lhs => rw [taylorShiftGeneralB2, dite_eq_left hn]
    conv_rhs => rw [taylorShiftGeneralB2, dite_eq_left hn]
    simp [circuit_simps]
  · set m := 2 ^ Nat.log 2 (n - 1)
    obtain ⟨hm1, _, hlt2, _⟩ := pow_log_pred_bounds hn
    conv_lhs => rw [taylorShiftGeneralB2, dite_eq_right hn]
    conv_rhs => rw [taylorShiftGeneralB2, dite_eq_right hn]
    simp only [circuit_simps, Circuit.cost_program_parallel, Circuit.size_parallel, Nat.add_zero]
    rw [cost_binaryB2Cost_taylorShiftGeneralStepB2 n m hm1,
      cost_binaryB2Cost_taylorShiftGeneralB2 m,
      cost_binaryB2Cost_taylorShiftGeneralB2 (n - m)]
termination_by n

/-! ### 4. Gao–Mateer base-`(X² + X)` Taylor expansion and Cantor subspace-vanishing basis -/

/-- Iterated Artin–Schreier / Cantor subspace-vanishing polynomials over `ZMod 2`:
`s₀(X) = X`, `s_{j+1}(X) = s_j(X)² + s_j(X)`. -/
@[expose] noncomputable def cantorSubspacePoly : ℕ → (ZMod 2)[X]
  | 0 => Polynomial.X
  | j + 1 => cantorSubspacePoly j ^ 2 + cantorSubspacePoly j

/-- The Cantor subspace-vanishing polynomial basis of degree `< 2 ^ k` over `ZMod 2`:
`B_i(X) = ∏_{j < k, bit_j(i) = 1} cantorSubspacePoly j`. -/
@[expose] noncomputable def cantorBasisPoly (k : ℕ) (i : Fin (2 ^ k)) : (ZMod 2)[X] :=
  ∏ j : Fin k, if i.val.testBit j.val then cantorSubspacePoly j.val else 1

private def gaoMateerStage1B2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) :=
  let s := 2 ^ k
  have h4 : 4 * s = 2 ^ (k + 2) := by simp [s]; ring
  let a0Wire : Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) s :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin s => ⟨j.val, by omega⟩
  let a1Wire : Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) s :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin s => ⟨s + j.val, by omega⟩
  let h0Layer : Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) s :=
    Circuit.pi fun j : Fin s =>
      xorGate ⟨2 * s + j.val, by omega⟩ ⟨3 * s + j.val, by omega⟩
  let a3Wire : Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) s :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin s => ⟨3 * s + j.val, by omega⟩
  (a0Wire.append a1Wire).append (h0Layer.append a3Wire)

private def gaoMateerStage2B2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k))
      (2 ^ (k + 1) + 2 ^ (k + 1)) :=
  let s := 2 ^ k
  have h2 : s + s = 2 ^ (k + 1) := by simp [s]; ring
  let outA0 : Circuit (fullSignature 2 Bool) ((s + s) + (s + s)) s :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin s => ⟨j.val, by omega⟩
  let outL1 : Circuit (fullSignature 2 Bool) ((s + s) + (s + s)) s :=
    Circuit.pi fun j : Fin s =>
      xorGate ⟨s + j.val, by omega⟩ ⟨2 * s + j.val, by omega⟩
  let outH0 : Circuit (fullSignature 2 Bool) ((s + s) + (s + s)) s :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin s => ⟨2 * s + j.val, by omega⟩
  let outA3 : Circuit (fullSignature 2 Bool) ((s + s) + (s + s)) s :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin s => ⟨3 * s + j.val, by omega⟩
  (Circuit.wiring (fullSignature 2 Bool) fun j : Fin (2 ^ (k + 1) + 2 ^ (k + 1)) =>
    ⟨j.val, by omega⟩).comp ((outA0.append outL1).append (outH0.append outA3))

/-- One reduction step of Gao–Mateer base-`(X² + X)` Taylor splitting at block size `s = 2 ^ k`:
maps `(A₀, A₁, A₂, A₃)` (length `4 * s = 2 ^ (k + 2)`) to `(A₀, A₁ ⊕ A₂ ⊕ A₃, A₂ ⊕ A₃, A₃)` in
two depth-1 XOR layers (`2 * s = 2 ^ (k + 1)` gates total). -/
private def gaoMateerReduceStepB2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) (2 ^ (k + 1) + 2 ^ (k + 1)) :=
  (gaoMateerStage2B2 k).comp (gaoMateerStage1B2 k)

/-- Explicit pure-XOR `B₂` circuit computing the Gao–Mateer base-`(X² + X)` Taylor split
`p(X) = p₀(X² + X) + X * p₁(X² + X)` over `ZMod 2` for `deg p < 2 ^ (k + 1)`, returning
`(p₀, p₁)` in `k * 2 ^ k` XOR gates and depth `≤ 2 * k`. -/
def gaoMateerSplitB2 : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ (k + 1))
  | 0 => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1 =>
    let s := 2 ^ k
    have h4 : 4 * s = 2 ^ (k + 2) := by simp [s]; ring
    have h2 : 2 ^ (k + 1) + 2 ^ (k + 1) = 4 * s := by simp [s]; ring
    -- Recursive calls produce `(L_even, L_odd, H_even, H_odd)`; rewire to
    -- `(L_even, H_even, L_odd, H_odd)`.
    let recombine : Circuit (fullSignature 2 Bool) (2 ^ (k + 1) + 2 ^ (k + 1)) (2 ^ (k + 2)) :=
      Circuit.wiring (fullSignature 2 Bool) fun j : Fin (2 ^ (k + 2)) =>
        if h1 : j.val < s then ⟨j.val, by omega⟩
        else if h2' : j.val < 2 * s then ⟨2 * s + (j.val - s), by omega⟩
        else if h3 : j.val < 3 * s then ⟨s + (j.val - 2 * s), by omega⟩
        else ⟨3 * s + (j.val - 3 * s), by have := j.isLt; omega⟩
    recombine.comp (((gaoMateerSplitB2 k).parallel (gaoMateerSplitB2 k)).comp
      (gaoMateerReduceStepB2 k))

/-- Explicit pure-XOR `B₂` circuit converting standard monomial coefficients of `p ∈ (ZMod 2)[X]`
(`deg p < 2 ^ k`) into Cantor subspace-vanishing basis coefficients `c` satisfying
`∑ i, C (c i) * cantorBasisPoly k i = p`. -/
def monomialToCantorB2 : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k) (2 ^ k)
  | 0 => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1 =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2)
    -- Interleave even indices `(c₀ j)` at `2 * j` and odd indices `(c₁ j)` at `2 * j + 1`.
    let interleave : Circuit (fullSignature 2 Bool) (2 ^ k + 2 ^ k) (2 ^ (k + 1)) :=
      Circuit.wiring (fullSignature 2 Bool) fun i : Fin (2 ^ (k + 1)) =>
        if i.val % 2 = 0 then ⟨i.val / 2, by omega⟩
        else ⟨2 ^ k + i.val / 2, by omega⟩
    interleave.comp ((((monomialToCantorB2 k).parallel (monomialToCantorB2 k)).comp splitIn).comp
      (gaoMateerSplitB2 k))

private theorem X_sq_add_X_pow_two_pow (k : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]) ^ 2 ^ k =
      Polynomial.X ^ (2 * 2 ^ k) + Polynomial.X ^ 2 ^ k := by
  rw [add_pow_char_pow (R := (ZMod 2)[X]) (p := 2) (Polynomial.X ^ 2) Polynomial.X k, ← pow_mul]

private theorem cantorSubspacePoly_comp_X_sq_add_X (j : ℕ) :
    (cantorSubspacePoly j).comp (Polynomial.X ^ 2 + Polynomial.X) = cantorSubspacePoly (j + 1) := by
  induction j with
  | zero => simp [cantorSubspacePoly]
  | succ j ih =>
    simp only [cantorSubspacePoly, Polynomial.add_comp, Polynomial.pow_comp, ih]

private theorem cantorBasisPoly_comp_X_sq_add_X_even (k : ℕ) (j : Fin (2 ^ k)) :
    (cantorBasisPoly k j).comp (Polynomial.X ^ 2 + Polynomial.X) =
      cantorBasisPoly (k + 1)
        ⟨2 * j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ := by
  simp only [cantorBasisPoly, Polynomial.prod_comp, Fin.prod_univ_succ]
  have hbit0 : (2 * j.val).testBit 0 = false := by
    simp [Nat.testBit_zero]
  simp only [Fin.val_zero, hbit0, Bool.false_eq_true, ↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hbit : (2 * j.val).testBit (r.val + 1) = j.val.testBit r.val := by
    rw [Nat.testBit_succ, Nat.mul_div_right _ two_pos]
  simp only [Fin.val_succ, hbit]
  cases j.val.testBit r.val
  · simp
  · simp [cantorSubspacePoly_comp_X_sq_add_X]

private theorem cantorBasisPoly_comp_X_sq_add_X_odd (k : ℕ) (j : Fin (2 ^ k)) :
    Polynomial.X * (cantorBasisPoly k j).comp (Polynomial.X ^ 2 + Polynomial.X) =
      cantorBasisPoly (k + 1)
        ⟨2 * j.val + 1, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ := by
  simp only [cantorBasisPoly, Polynomial.prod_comp, Fin.prod_univ_succ]
  have hbit0 : (2 * j.val + 1).testBit 0 = true := by
    simp [Nat.testBit_zero]
  simp only [Fin.val_zero, hbit0, ↓reduceIte, cantorSubspacePoly]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  have hbit : (2 * j.val + 1).testBit (r.val + 1) = j.val.testBit r.val := by
    rw [Nat.testBit_succ, show (2 * j.val + 1) / 2 = j.val by omega]
  simp only [Fin.val_succ, hbit]
  cases j.val.testBit r.val
  · simp
  · simp [cantorSubspacePoly_comp_X_sq_add_X]

private theorem eval_gaoMateerStage1B2 (k : ℕ) (a : BitString (2 ^ (k + 2))) (j : Fin (2 ^ k)) :
    let s := 2 ^ k
    have h4 : 4 * s = 2 ^ (k + 2) := by simp [s]; ring
    (gaoMateerStage1B2 k).eval fullInterpretation a ⟨j.val, by have := j.isLt; omega⟩ =
        a ⟨j.val, by have := j.isLt; omega⟩ ∧
      (gaoMateerStage1B2 k).eval fullInterpretation a ⟨s + j.val, by have := j.isLt; omega⟩ =
        a ⟨s + j.val, by have := j.isLt; omega⟩ ∧
      (gaoMateerStage1B2 k).eval fullInterpretation a ⟨2 * s + j.val, by have := j.isLt; omega⟩ =
        (a ⟨2 * s + j.val, by have := j.isLt; omega⟩ ^^
          a ⟨3 * s + j.val, by have := j.isLt; omega⟩) ∧
      (gaoMateerStage1B2 k).eval fullInterpretation a ⟨3 * s + j.val, by have := j.isLt; omega⟩ =
        a ⟨3 * s + j.val, by have := j.isLt; omega⟩ := by
  intro s h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gaoMateerStage1B2
    simp only [circuit_simps]
    rw [show (⟨j.val, by have := j.isLt; omega⟩ : Fin ((s + s) + (s + s))) =
      Fin.castAdd (s + s) (Fin.castAdd s j) from Fin.ext rfl, Fin.append_left, Fin.append_left]
    rfl
  · unfold gaoMateerStage1B2
    simp only [circuit_simps]
    rw [show (⟨s + j.val, by have := j.isLt; omega⟩ : Fin ((s + s) + (s + s))) =
      Fin.castAdd (s + s) (Fin.natAdd s j) from Fin.ext rfl, Fin.append_left, Fin.append_right]
    rfl
  · unfold gaoMateerStage1B2
    simp only [circuit_simps]
    rw [show (⟨2 * s + j.val, by have := j.isLt; omega⟩ : Fin ((s + s) + (s + s))) =
      Fin.natAdd (s + s) (Fin.castAdd s j) from Fin.ext (by simp; omega),
      Fin.append_right, Fin.append_left]
    simp only [eval_xorGate]
    rfl
  · unfold gaoMateerStage1B2
    simp only [circuit_simps]
    rw [show (⟨3 * s + j.val, by have := j.isLt; omega⟩ : Fin ((s + s) + (s + s))) =
      Fin.natAdd (s + s) (Fin.natAdd s j) from Fin.ext (by simp; omega),
      Fin.append_right, Fin.append_right]
    rfl

private theorem eval_gaoMateerReduceStepB2 (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    let s := 2 ^ k
    let out := (gaoMateerReduceStepB2 k).eval fullInterpretation a
    have h4 : 4 * s = 2 ^ (k + 2) := by simp [s]; ring
    have _h2 : s + s = 2 ^ (k + 1) := by simp [s]; ring
    (∀ j : Fin s,
      out (Fin.castAdd (2 ^ (k + 1)) ⟨j.val, by have := j.isLt; omega⟩) =
        a ⟨j.val, by have := j.isLt; omega⟩ ∧
      out (Fin.castAdd (2 ^ (k + 1)) ⟨s + j.val, by have := j.isLt; omega⟩) =
        (a ⟨s + j.val, by have := j.isLt; omega⟩ ^^
          (a ⟨2 * s + j.val, by have := j.isLt; omega⟩ ^^
            a ⟨3 * s + j.val, by have := j.isLt; omega⟩)) ∧
      out (Fin.natAdd (2 ^ (k + 1)) ⟨j.val, by have := j.isLt; omega⟩) =
        (a ⟨2 * s + j.val, by have := j.isLt; omega⟩ ^^
          a ⟨3 * s + j.val, by have := j.isLt; omega⟩) ∧
      out (Fin.natAdd (2 ^ (k + 1)) ⟨s + j.val, by have := j.isLt; omega⟩) =
        a ⟨3 * s + j.val, by have := j.isLt; omega⟩) := by
  intro s out h4 _h2 j
  obtain ⟨hs0, hs1, hs2, hs3⟩ := eval_gaoMateerStage1B2 k a j
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [out, gaoMateerReduceStepB2, Circuit.eval_comp, gaoMateerStage2B2, circuit_simps,
      Fin.val_castAdd]
    have hidx : ∀ h' : j.val < (2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k),
        (⟨j.val, h'⟩ : Fin ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k))) =
          Fin.castAdd (2 ^ k + 2 ^ k) (Fin.castAdd (2 ^ k) j) := fun _ => Fin.ext rfl
    rw [hidx, Fin.append_left, Fin.append_left]
    exact hs0
  · simp only [out, gaoMateerReduceStepB2, Circuit.eval_comp, gaoMateerStage2B2, circuit_simps,
      Fin.val_castAdd]
    have hidx : ∀ h' : s + j.val < (2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k),
        (⟨s + j.val, h'⟩ : Fin ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k))) =
          Fin.castAdd (2 ^ k + 2 ^ k) (Fin.natAdd (2 ^ k) j) := fun _ => Fin.ext rfl
    rw [hidx, Fin.append_left, Fin.append_right]
    simp only [eval_xorGate]
    exact congrArg₂ Bool.xor hs1 hs2
  · simp only [out, gaoMateerReduceStepB2, Circuit.eval_comp, gaoMateerStage2B2, circuit_simps,
      Fin.val_natAdd]
    have hidx : ∀ h' : 2 ^ (k + 1) + j.val < (2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k),
        (⟨2 ^ (k + 1) + j.val, h'⟩ : Fin ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k))) =
          Fin.natAdd (2 ^ k + 2 ^ k) (Fin.castAdd (2 ^ k) j) :=
      fun _ => Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
    rw [hidx, Fin.append_right, Fin.append_left]
    exact hs2
  · simp only [out, gaoMateerReduceStepB2, Circuit.eval_comp, gaoMateerStage2B2, circuit_simps,
      Fin.val_natAdd]
    have hidx : ∀ h' : 2 ^ (k + 1) + (s + j.val) < (2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k),
        (⟨2 ^ (k + 1) + (s + j.val), h'⟩ : Fin ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k))) =
          Fin.natAdd (2 ^ k + 2 ^ k) (Fin.natAdd (2 ^ k) j) :=
      fun _ => Fin.ext (by simp [Fin.val_natAdd]; omega)
    rw [hidx, Fin.append_right, Fin.append_right]
    exact hs3

private theorem size_gaoMateerReduceStepB2 (k : ℕ) :
    (gaoMateerReduceStepB2 k).size = 2 ^ (k + 1) := by
  simp only [gaoMateerReduceStepB2, gaoMateerStage1B2, gaoMateerStage2B2, circuit_simps,
    size_xorGate, Nat.add_zero, Nat.zero_add]
  ring

private theorem depth_gaoMateerReduceStepB2_le (k : ℕ) :
    (gaoMateerReduceStepB2 k).depth ≤ 2 := by
  unfold gaoMateerReduceStepB2
  have hd1 : (gaoMateerStage1B2 k).depth ≤ 1 := by
    unfold gaoMateerStage1B2
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · exact (Circuit.depth_append_le _ _).trans (by simp [Circuit.depth_wiring])
    · refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · exact Circuit.depth_pi_le _ fun _ => by rw [depth_xorGate]
      · rw [Circuit.depth_wiring]; exact Nat.zero_le 1
  have hd2 : (gaoMateerStage2B2 k).depth ≤ 1 := by
    unfold gaoMateerStage2B2
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, zero_add]
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
      · rw [Circuit.depth_wiring]; exact Nat.zero_le 1
      · exact Circuit.depth_pi_le _ fun _ => by rw [depth_xorGate]
    · exact (Circuit.depth_append_le _ _).trans (by simp [Circuit.depth_wiring])
  exact (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd2 hd1)

private theorem cost_binaryB2Cost_gaoMateerReduceStepB2 (k : ℕ) :
    (gaoMateerReduceStepB2 k).program.cost binaryB2Cost = (gaoMateerReduceStepB2 k).size := by
  simp only [gaoMateerReduceStepB2, gaoMateerStage1B2, gaoMateerStage2B2, circuit_simps]
  simp only [cost_binaryB2Cost_xorGate]
  simp only [size_xorGate]

private theorem polyOfBitsFin_quarter_split (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    let s := 2 ^ k
    have h4 : 4 * s = 2 ^ (k + 2) := by
      simp [s]
      ring
    polyOfBitsFin a =
      polyOfBitsFin (fun j : Fin s => a ⟨j.val, by have := j.isLt; omega⟩) +
        Polynomial.X ^ s *
          polyOfBitsFin (fun j : Fin s => a ⟨s + j.val, by have := j.isLt; omega⟩) +
        Polynomial.X ^ (2 * s) *
          polyOfBitsFin (fun j : Fin s => a ⟨2 * s + j.val, by have := j.isLt; omega⟩) +
        Polynomial.X ^ (3 * s) *
          polyOfBitsFin (fun j : Fin s => a ⟨3 * s + j.val, by have := j.isLt; omega⟩) := by
  intro s h4
  have h2 : 2 ^ (k + 1) = 2 * s := by
    simp [s]
    ring
  rw [polyOfBitsFin_two_pow_split (k := k + 1) a, polyOfBitsFin_two_pow_split (k := k),
    polyOfBitsFin_two_pow_split (k := k)]
  have hA2 : (fun j : Fin s => a ⟨2 ^ (k + 1) + j.val, by have := j.isLt; omega⟩) =
      (fun j : Fin s => a ⟨2 * s + j.val, by have := j.isLt; omega⟩) :=
    funext fun j => congrArg a (Fin.ext (by simp [h2]))
  have hA3 : (fun j : Fin s => a ⟨2 ^ (k + 1) + (s + j.val), by have := j.isLt; omega⟩) =
      (fun j : Fin s => a ⟨3 * s + j.val, by have := j.isLt; omega⟩) :=
    funext fun j => congrArg a (Fin.ext (by simp only [h2]; omega))
  have hpow2 : (Polynomial.X : (ZMod 2)[X]) ^ (2 ^ (k + 1)) = Polynomial.X ^ (2 * s) := by
    rw [h2]
  have hpow3 : (Polynomial.X : (ZMod 2)[X]) ^ (2 * s) * Polynomial.X ^ s =
      Polynomial.X ^ (3 * s) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hA2, hA3, hpow2, mul_add, ← mul_assoc, hpow3]
  ring

private theorem gaoMateer_charTwo_alg (s : ℕ) (p0 p1 p2 p3 : (ZMod 2)[X]) :
    p0 + Polynomial.X ^ s * p1 + Polynomial.X ^ (2 * s) * p2 + Polynomial.X ^ (3 * s) * p3 =
      (p0 + Polynomial.X ^ s * (p1 + p2 + p3)) +
        (Polynomial.X ^ (2 * s) + Polynomial.X ^ s) * (p2 + p3 + Polynomial.X ^ s * p3) := by
  have h2zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hpow3 : (Polynomial.X : (ZMod 2)[X]) ^ (2 * s) * Polynomial.X ^ s =
      Polynomial.X ^ (3 * s) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (Polynomial.X : (ZMod 2)[X]) ^ s * Polynomial.X ^ s =
      Polynomial.X ^ (2 * s) := by
    rw [← pow_add]
    congr 1
    omega
  calc p0 + Polynomial.X ^ s * p1 + Polynomial.X ^ (2 * s) * p2 + Polynomial.X ^ (3 * s) * p3
      = p0 + Polynomial.X ^ s * p1 + Polynomial.X ^ (2 * s) * p2 + Polynomial.X ^ (3 * s) * p3 +
        2 * (Polynomial.X ^ s * (p2 + p3) + Polynomial.X ^ (2 * s) * p3) := by
        rw [h2zero, zero_mul, add_zero]
    _ = (p0 + Polynomial.X ^ s * (p1 + p2 + p3)) +
        (Polynomial.X ^ (2 * s) + Polynomial.X ^ s) * (p2 + p3 + Polynomial.X ^ s * p3) := by
        linear_combination p3 * hpow3 + p3 * hpow2

private theorem eval_gaoMateerReduceStepB2_poly (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    let mid := (gaoMateerReduceStepB2 k).eval fullInterpretation a
    let L : BitString (2 ^ (k + 1)) := fun i => mid (Fin.castAdd (2 ^ (k + 1)) i)
    let H : BitString (2 ^ (k + 1)) := fun i => mid (Fin.natAdd (2 ^ (k + 1)) i)
    polyOfBitsFin a =
      polyOfBitsFin L + (Polynomial.X ^ 2 + Polynomial.X) ^ 2 ^ k * polyOfBitsFin H := by
  intro mid L H
  let s := 2 ^ k
  have h4 : 4 * s = 2 ^ (k + 2) := by
    simp [s]
    ring
  have hstep := eval_gaoMateerReduceStepB2 k a
  have hLpoly : polyOfBitsFin L =
      polyOfBitsFin (fun j : Fin s => a ⟨j.val, by omega⟩) + Polynomial.X ^ s *
        (polyOfBitsFin (fun j : Fin s => a ⟨s + j.val, by omega⟩) +
          polyOfBitsFin (fun j : Fin s => a ⟨2 * s + j.val, by omega⟩) +
          polyOfBitsFin (fun j : Fin s => a ⟨3 * s + j.val, by omega⟩)) := by
    rw [polyOfBitsFin_two_pow_split L]
    congr 1
    · exact congrArg polyOfBitsFin (funext fun j => (hstep j).1)
    · congr 1
      have hfun : (fun j : Fin s =>
            L ⟨s + j.val, by
              have := j.isLt
              have := two_pow_succ_eq k
              omega⟩) =
          (fun j : Fin s =>
            a ⟨s + j.val, by omega⟩ ^^
              (a ⟨2 * s + j.val, by omega⟩ ^^ a ⟨3 * s + j.val, by omega⟩)) :=
        funext fun j => (hstep j).2.1
      rw [hfun, polyOfBitsFin_xor, polyOfBitsFin_xor, add_assoc]
  have hHpoly : polyOfBitsFin H =
      (polyOfBitsFin (fun j : Fin s => a ⟨2 * s + j.val, by omega⟩) +
          polyOfBitsFin (fun j : Fin s => a ⟨3 * s + j.val, by omega⟩)) +
        Polynomial.X ^ s * polyOfBitsFin (fun j : Fin s => a ⟨3 * s + j.val, by omega⟩) := by
    rw [polyOfBitsFin_two_pow_split H]
    congr 1
    · rw [← polyOfBitsFin_xor]
      exact congrArg polyOfBitsFin (funext fun j => (hstep j).2.2.1)
    · congr 1
      exact congrArg polyOfBitsFin (funext fun j => (hstep j).2.2.2)
  rw [polyOfBitsFin_quarter_split k a, hLpoly, hHpoly, X_sq_add_X_pow_two_pow k]
  exact gaoMateer_charTwo_alg s _ _ _ _

private theorem eval_gaoMateerSplitB2_recombine_lo (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    let s := 2 ^ k
    let mid := (gaoMateerReduceStepB2 k).eval fullInterpretation a
    let outL :=
      (gaoMateerSplitB2 k).eval fullInterpretation (fun i => mid (Fin.castAdd (2 ^ (k + 1)) i))
    let outH :=
      (gaoMateerSplitB2 k).eval fullInterpretation (fun i => mid (Fin.natAdd (2 ^ (k + 1)) i))
    let out := (gaoMateerSplitB2 (k + 1)).eval fullInterpretation a
    have _h2 : 2 ^ (k + 1) = s + s := two_pow_succ_eq k
    have _h4 : 4 * s = 2 ^ (k + 2) := by
      simp [s]
      ring
    polyOfBitsFin (fun j : Fin (2 ^ (k + 1)) => out ⟨j.val, by omega⟩) =
      polyOfBitsFin (fun j : Fin s => outL ⟨j.val, by omega⟩) +
        Polynomial.X ^ s * polyOfBitsFin (fun j : Fin s => outH ⟨j.val, by omega⟩) := by
  intro s mid outL outH out _h2 _h4
  rw [polyOfBitsFin_two_pow_split]
  congr 1
  · refine congrArg polyOfBitsFin (funext fun j => ?_)
    simp only [out, gaoMateerSplitB2, circuit_simps, Circuit.eval_parallel, s, j.isLt, ↓reduceDIte]
    rw [show (⟨j.val, by omega⟩ : Fin (2 ^ (k + 1) + 2 ^ (k + 1))) =
      Fin.castAdd (2 ^ (k + 1)) ⟨j.val, by omega⟩ from Fin.ext rfl, Fin.append_left]
    rfl
  · congr 1
    refine congrArg polyOfBitsFin (funext fun j => ?_)
    have h1 : ¬ 2 ^ k + j.val < 2 ^ k := by omega
    have h2' : 2 ^ k + j.val < 2 * 2 ^ k := by omega
    simp only [out, gaoMateerSplitB2, circuit_simps, Circuit.eval_parallel, s, h1, h2', ↓reduceDIte]
    rw [show (⟨2 * 2 ^ k + (2 ^ k + j.val - 2 ^ k), by omega⟩ :
          Fin (2 ^ (k + 1) + 2 ^ (k + 1))) =
        Fin.natAdd (2 ^ (k + 1)) ⟨j.val, by omega⟩ from
          Fin.ext (by simp only [Fin.val_natAdd]; omega),
      Fin.append_right]
    rfl

private theorem eval_gaoMateerSplitB2_recombine_hi (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    let s := 2 ^ k
    let mid := (gaoMateerReduceStepB2 k).eval fullInterpretation a
    let outL :=
      (gaoMateerSplitB2 k).eval fullInterpretation (fun i => mid (Fin.castAdd (2 ^ (k + 1)) i))
    let outH :=
      (gaoMateerSplitB2 k).eval fullInterpretation (fun i => mid (Fin.natAdd (2 ^ (k + 1)) i))
    let out := (gaoMateerSplitB2 (k + 1)).eval fullInterpretation a
    have _h2 : 2 ^ (k + 1) = s + s := two_pow_succ_eq k
    have _h4 : 4 * s = 2 ^ (k + 2) := by
      simp [s]
      ring
    polyOfBitsFin (fun j : Fin (2 ^ (k + 1)) => out ⟨2 ^ (k + 1) + j.val, by omega⟩) =
      polyOfBitsFin (fun j : Fin s => outL ⟨s + j.val, by omega⟩) +
        Polynomial.X ^ s * polyOfBitsFin (fun j : Fin s => outH ⟨s + j.val, by omega⟩) := by
  intro s mid outL outH out _h2 _h4
  rw [polyOfBitsFin_two_pow_split]
  congr 1
  · refine congrArg polyOfBitsFin (funext fun j => ?_)
    have h1 : ¬ 2 ^ (k + 1) + j.val < 2 ^ k := by omega
    have h2' : ¬ 2 ^ (k + 1) + j.val < 2 * 2 ^ k := by omega
    have h3 : 2 ^ (k + 1) + j.val < 3 * 2 ^ k := by omega
    simp only [out, gaoMateerSplitB2, circuit_simps, Circuit.eval_parallel, s, h1, h2', h3,
      ↓reduceDIte]
    rw [show (⟨2 ^ k + (2 ^ (k + 1) + j.val - 2 * 2 ^ k), by omega⟩ :
        Fin (2 ^ (k + 1) + 2 ^ (k + 1))) =
      Fin.castAdd (2 ^ (k + 1)) ⟨2 ^ k + j.val, by omega⟩ from
        Fin.ext (by simp only [Fin.val_castAdd]; omega), Fin.append_left]
    rfl
  · congr 1
    refine congrArg polyOfBitsFin (funext fun j => ?_)
    have h1 : ¬ 2 ^ (k + 1) + (2 ^ k + j.val) < 2 ^ k := by omega
    have h2' : ¬ 2 ^ (k + 1) + (2 ^ k + j.val) < 2 * 2 ^ k := by omega
    have h3 : ¬ 2 ^ (k + 1) + (2 ^ k + j.val) < 3 * 2 ^ k := by omega
    simp only [out, gaoMateerSplitB2, circuit_simps, Circuit.eval_parallel, s, h1, h2', h3,
      ↓reduceDIte]
    rw [show (⟨3 * 2 ^ k + (2 ^ (k + 1) + (2 ^ k + j.val) - 3 * 2 ^ k), by omega⟩ :
        Fin (2 ^ (k + 1) + 2 ^ (k + 1))) =
      Fin.natAdd (2 ^ (k + 1)) ⟨2 ^ k + j.val, by omega⟩ from
        Fin.ext (by simp only [Fin.val_natAdd]; omega), Fin.append_right]
    rfl

/-- **Correctness of `gaoMateerSplitB2`:** decomposes `p(X) = p₀(X² + X) + X * p₁(X² + X)` in
`(ZMod 2)[X]` ([GaoMateer2010]). -/
theorem eval_gaoMateerSplitB2 (k : ℕ) (a : BitString (2 ^ (k + 1))) :
    let out := (gaoMateerSplitB2 k).eval fullInterpretation a
    let p₀ := polyOfBitsFin fun j : Fin (2 ^ k) =>
      out ⟨j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩
    let p₁ := polyOfBitsFin fun j : Fin (2 ^ k) =>
      out ⟨2 ^ k + j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩
    polyOfBitsFin a =
      p₀.comp (Polynomial.X ^ 2 + Polynomial.X) +
        Polynomial.X * p₁.comp (Polynomial.X ^ 2 + Polynomial.X) := by
  induction k with
  | zero =>
    simp only [gaoMateerSplitB2, circuit_simps, Function.comp_id, polyOfBitsFin]
    have h2 : (2 : ℕ) = 2 ^ (0 + 1) := rfl
    have h1 : (1 : ℕ) = 2 ^ 0 := rfl
    rw [← Fin.sum_congr' _ h2, ← Fin.sum_congr' _ h1, ← Fin.sum_congr' _ h1,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_cast, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      Polynomial.C_comp, Nat.add_zero]
    change Polynomial.C (bitEquiv.symm (a ⟨0, by decide⟩)) +
        Polynomial.C (bitEquiv.symm (a ⟨1, by decide⟩)) * Polynomial.X =
      Polynomial.C (bitEquiv.symm (a ⟨0, by decide⟩)) +
        Polynomial.X * Polynomial.C (bitEquiv.symm (a ⟨1, by decide⟩))
    ring
  | succ k ih =>
    let mid := (gaoMateerReduceStepB2 k).eval fullInterpretation a
    let L : BitString (2 ^ (k + 1)) := fun i => mid (Fin.castAdd (2 ^ (k + 1)) i)
    let H : BitString (2 ^ (k + 1)) := fun i => mid (Fin.natAdd (2 ^ (k + 1)) i)
    have hkey := eval_gaoMateerReduceStepB2_poly k a
    have hout0 := eval_gaoMateerSplitB2_recombine_lo k a
    have hout1 := eval_gaoMateerSplitB2_recombine_hi k a
    have ihL := ih L
    have ihH := ih H
    dsimp only at hkey hout0 hout1 ihL ihH ⊢
    rw [hout0, hout1, Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, hkey, ihL, ihH]
    ring

/-- **Exact gate count of `gaoMateerSplitB2`:** `k * 2 ^ k` XOR gates. -/
theorem size_gaoMateerSplitB2 (k : ℕ) : (gaoMateerSplitB2 k).size = k * 2 ^ k := by
  induction k with
  | zero => simp [gaoMateerSplitB2]
  | succ k ih =>
    simp only [gaoMateerSplitB2, circuit_simps, Circuit.size_parallel, size_gaoMateerReduceStepB2,
      ih, Nat.add_zero]
    ring

/-- **Depth bound of `gaoMateerSplitB2`:** at most `2 * k`. -/
theorem depth_gaoMateerSplitB2_le (k : ℕ) : (gaoMateerSplitB2 k).depth ≤ 2 * k := by
  induction k with
  | zero => simp [gaoMateerSplitB2]
  | succ k ih =>
    unfold gaoMateerSplitB2
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, zero_add]
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hpar : ((gaoMateerSplitB2 k).parallel (gaoMateerSplitB2 k)).depth ≤ 2 * k :=
      (depth_parallel_le _ _).trans (max_le ih ih)
    have hstep := depth_gaoMateerReduceStepB2_le k
    omega

/-- **Pure binary-XOR cost of `gaoMateerSplitB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_gaoMateerSplitB2 (k : ℕ) :
    (gaoMateerSplitB2 k).program.cost binaryB2Cost = (gaoMateerSplitB2 k).size := by
  induction k with
  | zero => simp [gaoMateerSplitB2, circuit_simps]
  | succ k ih =>
    simp only [gaoMateerSplitB2, circuit_simps, Circuit.cost_program_parallel,
      Circuit.size_parallel, cost_binaryB2Cost_gaoMateerReduceStepB2, ih, Nat.add_zero]

private def evenOddEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun := Sum.elim
    (fun j => ⟨2 * j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩)
    (fun j => ⟨2 * j.val + 1, by have := j.isLt; have := two_pow_succ_eq k; omega⟩)
  invFun i :=
    if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by have := i.isLt; have := two_pow_succ_eq k; omega⟩
    else Sum.inr ⟨i.val / 2, by have := i.isLt; have := two_pow_succ_eq k; omega⟩
  left_inv s := by
    cases s with
    | inl j => simp
    | inr j =>
      have hmod : ¬ (2 * j.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, hmod, ↓reduceIte, Sum.inr.injEq]
      exact Fin.ext (by dsimp only; omega)
  right_inv i := by
    by_cases hm : i.val % 2 = 0
    · simp only [hm, ↓reduceIte, Sum.elim_inl]; exact Fin.ext (by dsimp only; omega)
    · simp only [hm, ↓reduceIte, Sum.elim_inr]; exact Fin.ext (by dsimp only; omega)

/-- **Correctness of `monomialToCantorB2`:** expands `polyOfBitsFin a` in `cantorBasisPoly k`
([Cantor1989], [GaoMateer2010]). -/
theorem eval_monomialToCantorB2 (k : ℕ) (a : BitString (2 ^ k)) :
    ∑ i : Fin (2 ^ k),
        Polynomial.C (bitEquiv.symm ((monomialToCantorB2 k).eval fullInterpretation a i)) *
          cantorBasisPoly k i =
      polyOfBitsFin a := by
  induction k with
  | zero =>
    simp [monomialToCantorB2, cantorBasisPoly, polyOfBitsFin]
  | succ k ih =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    let splitOut := (gaoMateerSplitB2 k).eval fullInterpretation a
    let a0 : BitString (2 ^ k) := fun j => splitOut ⟨j.val, by have := j.isLt; omega⟩
    let a1 : BitString (2 ^ k) := fun j => splitOut ⟨2 ^ k + j.val, by have := j.isLt; omega⟩
    let c0 := (monomialToCantorB2 k).eval fullInterpretation a0
    let c1 := (monomialToCantorB2 k).eval fullInterpretation a1
    have hev : ∀ j : Fin (2 ^ k),
        (monomialToCantorB2 (k + 1)).eval fullInterpretation a
          ⟨2 * j.val, by have := j.isLt; omega⟩ = c0 j := fun j => by
      simp only [monomialToCantorB2, circuit_simps, Circuit.eval_parallel,
        Nat.mul_mod_right, ↓reduceIte]
      rw [show (⟨(2 * j.val) / 2, by have := j.isLt; omega⟩ : Fin (2 ^ k + 2 ^ k)) =
        Fin.castAdd (2 ^ k) j from Fin.ext (by simp), Fin.append_left]
      rfl
    have hodd : ∀ j : Fin (2 ^ k),
        (monomialToCantorB2 (k + 1)).eval fullInterpretation a
          ⟨2 * j.val + 1, by have := j.isLt; omega⟩ = c1 j := fun j => by
      have hmod : ¬ (2 * j.val + 1) % 2 = 0 := by omega
      simp only [monomialToCantorB2, circuit_simps, Circuit.eval_parallel, hmod, ↓reduceIte]
      rw [show (⟨2 ^ k + (2 * j.val + 1) / 2, by have := j.isLt; omega⟩ : Fin (2 ^ k + 2 ^ k)) =
        Fin.natAdd (2 ^ k) j from Fin.ext (by simp; omega), Fin.append_right]
      rfl
    rw [← Equiv.sum_comp (evenOddEquiv k), Fintype.sum_sum_type]
    have hsum0 :
        ∑ j : Fin (2 ^ k),
          Polynomial.C (bitEquiv.symm ((monomialToCantorB2 (k + 1)).eval fullInterpretation a
            (evenOddEquiv k (Sum.inl j)))) * cantorBasisPoly (k + 1) (evenOddEquiv k (Sum.inl j)) =
          (polyOfBitsFin a0).comp (Polynomial.X ^ 2 + Polynomial.X) := by
      rw [← ih a0, Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      change Polynomial.C (bitEquiv.symm ((monomialToCantorB2 (k + 1)).eval fullInterpretation a
          ⟨2 * j.val, _⟩)) * cantorBasisPoly (k + 1) ⟨2 * j.val, _⟩ = _
      rw [hev j, Polynomial.mul_comp, Polynomial.C_comp, cantorBasisPoly_comp_X_sq_add_X_even]
    have hsum1 :
        ∑ j : Fin (2 ^ k),
          Polynomial.C (bitEquiv.symm ((monomialToCantorB2 (k + 1)).eval fullInterpretation a
            (evenOddEquiv k (Sum.inr j)))) * cantorBasisPoly (k + 1) (evenOddEquiv k (Sum.inr j)) =
          Polynomial.X * (polyOfBitsFin a1).comp (Polynomial.X ^ 2 + Polynomial.X) := by
      rw [← ih a1, Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change Polynomial.C (bitEquiv.symm ((monomialToCantorB2 (k + 1)).eval fullInterpretation a
          ⟨2 * j.val + 1, _⟩)) * cantorBasisPoly (k + 1) ⟨2 * j.val + 1, _⟩ = _
      rw [hodd j, Polynomial.mul_comp, Polynomial.C_comp, ← cantorBasisPoly_comp_X_sq_add_X_odd]
      ring
    rw [hsum0, hsum1, ← eval_gaoMateerSplitB2 k a]

/-- **Exact gate count of `monomialToCantorB2`:** `4 * size = k * (k - 1) * 2 ^ k`. -/
theorem size_monomialToCantorB2 (k : ℕ) :
    4 * (monomialToCantorB2 k).size = k * (k - 1) * 2 ^ k := by
  induction k with
  | zero => simp [monomialToCantorB2]
  | succ k ih =>
    simp only [monomialToCantorB2, circuit_simps, Circuit.size_parallel, size_gaoMateerSplitB2,
      Nat.add_zero, Nat.zero_add]
    have hmul : 4 * (k * 2 ^ k + ((monomialToCantorB2 k).size + (monomialToCantorB2 k).size)) =
        4 * (k * 2 ^ k) + 2 * (4 * (monomialToCantorB2 k).size) := by ring
    rw [hmul, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Depth bound of `monomialToCantorB2`:** at most `k * (k - 1)`. -/
theorem depth_monomialToCantorB2_le (k : ℕ) :
    (monomialToCantorB2 k).depth ≤ k * (k - 1) := by
  induction k with
  | zero => simp [monomialToCantorB2]
  | succ k ih =>
    refine (depth_wiring_parallel_wiring_comp_le _ _ _ _ _ ih ih
      (depth_gaoMateerSplitB2_le k)).trans ?_
    simp only [Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel]; nlinarith

/-- **Pure binary-XOR cost of `monomialToCantorB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_monomialToCantorB2 (k : ℕ) :
    (monomialToCantorB2 k).program.cost binaryB2Cost = (monomialToCantorB2 k).size := by
  induction k with
  | zero => simp [monomialToCantorB2, circuit_simps]
  | succ k ih =>
    simp only [monomialToCantorB2, circuit_simps, Circuit.cost_program_parallel,
      Circuit.size_parallel, cost_binaryB2Cost_gaoMateerSplitB2, ih, Nat.add_zero, Nat.zero_add]

/-! ### 5. Binary-tree Boolean-cube subspace-vanishing multipoint evaluation over `ZMod 2` -/

/-- Exact evaluation of the `k`-variate multilinear polynomial
`∑_{i < 2^k} c_i ∏_{j : bit_j(i) = 1} x_j` over `ZMod 2` at point `u ∈ 𝔽₂^k` (coded by
`Fin (2 ^ k)`): the sum over submasks `i ⊆ u`. -/
@[expose] def hypercubePolyEval (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) : Bool :=
  bitEquiv (∑ i : Fin (2 ^ k),
    if ∀ j : Fin k, i.val.testBit j.val = true → u.val.testBit j.val = true then
      bitEquiv.symm (c i)
    else 0)

/-- One butterfly stage of the Boolean-cube evaluator: maps `(c₀, c₁)` to `(c₀, c₀ ⊕ c₁)` using
`2 ^ k` XOR gates and depth `≤ 1`. -/
private def hypercubeStepB2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ (k + 1)) :=
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
  let lo : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin (2 ^ k) =>
      Fin.cast h2 (Fin.castAdd (2 ^ k) j)
  let hi : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ k) :=
    Circuit.pi fun j : Fin (2 ^ k) =>
      xorGate (Fin.cast h2 (Fin.castAdd (2 ^ k) j)) (Fin.cast h2 (Fin.natAdd (2 ^ k) j))
  (Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)).comp (lo.append hi)

/-- Explicit pure-XOR `B₂` circuit for binary-tree Boolean-cube multipoint evaluation over `ZMod 2`
in `k * 2 ^ (k - 1)` XOR gates and depth `≤ k`. -/
def hypercubeEvalB2 : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k) (2 ^ k)
  | 0 => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1 =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)
    mergeOut.comp ((((hypercubeEvalB2 k).parallel (hypercubeEvalB2 k)).comp splitIn).comp
      (hypercubeStepB2 k))

private theorem eval_hypercubeStepB2 (k : ℕ) (c : BitString (2 ^ (k + 1))) (j : Fin (2 ^ k)) :
    (hypercubeStepB2 k).eval fullInterpretation c
        ⟨j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ =
        c ⟨j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ ∧
      (hypercubeStepB2 k).eval fullInterpretation c
        ⟨2 ^ k + j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ =
        (c ⟨j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩ ^^
          c ⟨2 ^ k + j.val, by have := j.isLt; have := two_pow_succ_eq k; omega⟩) := by
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
  constructor
  · unfold hypercubeStepB2
    simp only [circuit_simps]
    rw [show Fin.cast h2.symm ⟨j.val, by have := j.isLt; omega⟩ = Fin.castAdd (2 ^ k) j from
      Fin.ext rfl, Fin.append_left]
    rfl
  · unfold hypercubeStepB2
    simp only [circuit_simps]
    rw [show Fin.cast h2.symm ⟨2 ^ k + j.val, by have := j.isLt; omega⟩ = Fin.natAdd (2 ^ k) j
      from Fin.ext rfl, Fin.append_right]
    simp only [eval_xorGate]
    rfl

private theorem testBit_two_pow_add {k t j : ℕ} (hj : j < k) :
    (2 ^ k + t).testBit j = t.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (2 ^ k + t) / 2 ^ j = 2 ^ (k - j) + t / 2 ^ j := by
    rw [show 2 ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)],
      Nat.mul_add_div (Nat.two_pow_pos j)]
  have hpow : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
  rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hpow, zero_add, Nat.mod_mod]

private theorem testBit_self_of_lt {k t : ℕ} (ht : t < 2 ^ k) : t.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ht]
  decide

private theorem testBit_self_two_pow_add {k t : ℕ} (ht : t < 2 ^ k) :
    (2 ^ k + t).testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_left _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ht]
  decide

private theorem testBit_submask_succ_lo {k : ℕ} (i u' : Fin (2 ^ k)) :
    (∀ j : Fin (k + 1), i.val.testBit j.val = true → u'.val.testBit j.val = true) ↔
      (∀ j : Fin k, i.val.testBit j.val = true → u'.val.testBit j.val = true) := by
  constructor
  · intro h j hj; exact h j.castSucc hj
  · intro h j hj
    refine Fin.lastCases ?_ (fun j' => h j') j hj
    intro hlast
    rw [Fin.val_last, testBit_self_of_lt i.isLt] at hlast
    exact absurd hlast Bool.false_ne_true

private theorem testBit_submask_succ_hi {k : ℕ} (a u' : Fin (2 ^ k)) {aval : ℕ}
    (ha_lo : ∀ j : Fin k, aval.testBit j.val = a.val.testBit j.val) :
    (∀ j : Fin (k + 1), aval.testBit j.val = true → (2 ^ k + u'.val).testBit j.val = true) ↔
      (∀ j : Fin k, a.val.testBit j.val = true → u'.val.testBit j.val = true) := by
  constructor
  · intro h j hj
    have := h j.castSucc (by simpa [Fin.val_castSucc, ha_lo j] using hj)
    rwa [Fin.val_castSucc, testBit_two_pow_add j.isLt] at this
  · intro h j hj
    refine Fin.lastCases ?_ (fun j' hj' => ?_) j hj
    · rw [Fin.val_last, testBit_self_two_pow_add u'.isLt]; exact fun _ => rfl
    · rw [Fin.val_castSucc, ha_lo j'] at hj'
      rw [Fin.val_castSucc, testBit_two_pow_add j'.isLt]
      exact h j' hj'

private theorem eval_hypercubeEvalB2_succ_halves (k : ℕ) (c : BitString (2 ^ (k + 1))) :
    let c0 : BitString (2 ^ k) :=
      fun i => c ⟨i.val, by have := i.isLt; have := two_pow_succ_eq k; omega⟩
    let c1 : BitString (2 ^ k) :=
      fun i => c ⟨2 ^ k + i.val, by have := i.isLt; have := two_pow_succ_eq k; omega⟩
    (∀ u' : Fin (2 ^ k),
      (hypercubeEvalB2 (k + 1)).eval fullInterpretation c
        ⟨u'.val, by have := u'.isLt; have := two_pow_succ_eq k; omega⟩ =
        (hypercubeEvalB2 k).eval fullInterpretation c0 u') ∧
    (∀ u' : Fin (2 ^ k),
      (hypercubeEvalB2 (k + 1)).eval fullInterpretation c
        ⟨2 ^ k + u'.val, by have := u'.isLt; have := two_pow_succ_eq k; omega⟩ =
        (hypercubeEvalB2 k).eval fullInterpretation (fun i => c0 i ^^ c1 i) u') := by
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
  refine ⟨fun u' => ?_, fun u' => ?_⟩
  · simp only [hypercubeEvalB2, circuit_simps, Circuit.eval_parallel]
    rw [show Fin.cast h2.symm ⟨u'.val, by have := u'.isLt; omega⟩ = Fin.castAdd (2 ^ k) u' from
      Fin.ext rfl, Fin.append_left]
    congr 1; funext i; exact (eval_hypercubeStepB2 k c i).1
  · simp only [hypercubeEvalB2, circuit_simps, Circuit.eval_parallel]
    rw [show Fin.cast h2.symm ⟨2 ^ k + u'.val, by have := u'.isLt; omega⟩ = Fin.natAdd (2 ^ k) u'
      from Fin.ext rfl, Fin.append_right]
    congr 1; funext i; exact (eval_hypercubeStepB2 k c i).2

/-- **Correctness of `hypercubeEvalB2`:** computes `hypercubePolyEval k` at every point of
`𝔽₂^k`. -/
theorem eval_hypercubeEvalB2 (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation c u = hypercubePolyEval k c u := by
  induction k with
  | zero =>
    obtain rfl : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    simp [hypercubeEvalB2, hypercubePolyEval]
  | succ k ih =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    let c0 : BitString (2 ^ k) := fun i => c ⟨i.val, by have := i.isLt; omega⟩
    let c1 : BitString (2 ^ k) := fun i => c ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
    have hsplitSum :
        (∑ i : Fin (2 ^ (k + 1)),
          if ∀ j : Fin (k + 1), i.val.testBit j.val = true → u.val.testBit j.val = true then
            bitEquiv.symm (c i) else 0) =
        (∑ i : Fin (2 ^ k),
          if ∀ j : Fin (k + 1), i.val.testBit j.val = true → u.val.testBit j.val = true then
            bitEquiv.symm (c0 i) else 0) +
        (∑ i : Fin (2 ^ k),
          if ∀ j : Fin (k + 1), (2 ^ k + i.val).testBit j.val = true → u.val.testBit j.val = true
          then bitEquiv.symm (c1 i) else 0) := by
      rw [← Fin.sum_congr' _ h2, Fin.sum_univ_add]; rfl
    by_cases hu : u.val < 2 ^ k
    · let u' : Fin (2 ^ k) := ⟨u.val, hu⟩
      have hu_eq : u = ⟨u'.val, by have := u'.isLt; omega⟩ := Fin.ext rfl
      rw [hu_eq, (eval_hypercubeEvalB2_succ_halves k c).1 u', ih, hypercubePolyEval,
        hypercubePolyEval, ← hu_eq, hsplitSum]
      have hhi0 :
          (∑ i : Fin (2 ^ k),
            if ∀ j : Fin (k + 1), (2 ^ k + i.val).testBit j.val = true →
                u.val.testBit j.val = true then bitEquiv.symm (c1 i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hall => ?_
        have hlast := hall (Fin.last k) (testBit_self_two_pow_add i.isLt)
        rw [Fin.val_last, testBit_self_of_lt hu] at hlast
        exact Bool.false_ne_true hlast
      rw [hhi0, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u', testBit_submask_succ_lo i u']
      rfl
    · let u' : Fin (2 ^ k) := ⟨u.val - 2 ^ k, by have := u.isLt; omega⟩
      have hu_eq : u = ⟨2 ^ k + u'.val, by have := u'.isLt; omega⟩ := Fin.ext (by simp [u']; omega)
      rw [hu_eq, (eval_hypercubeEvalB2_succ_halves k c).2 u', ih, hypercubePolyEval,
        hypercubePolyEval, ← hu_eq, hsplitSum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have huval : u.val = 2 ^ k + u'.val := by simp [u']; omega
      simp only [huval, testBit_submask_succ_hi i u' (fun _ => rfl),
        testBit_submask_succ_hi i u' (fun j => testBit_two_pow_add j.isLt)]
      split_ifs
      · change bitEquiv.symm (c0 i ^^ c1 i) = bitEquiv.symm (c0 i) + bitEquiv.symm (c1 i)
        cases c0 i <;> cases c1 i <;> decide
      · simp

private theorem hypercubeEvalB2_xor (k : ℕ) (a b : BitString (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation (fun i => a i ^^ b i) =
      fun u => (hypercubeEvalB2 k).eval fullInterpretation a u ^^
        (hypercubeEvalB2 k).eval fullInterpretation b u := by
  funext u
  rw [eval_hypercubeEvalB2, eval_hypercubeEvalB2, eval_hypercubeEvalB2]
  simp only [hypercubePolyEval, ← Bool.add_eq_xor, ← map_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · cases a i <;> cases b i <;> decide
  · simp

/-- **Involutivity of `hypercubeEvalB2`:** evaluating twice recovers the coefficient vector
(exact Möbius interpolation over `𝔽₂^k`). -/
theorem eval_hypercubeEvalB2_involutive (k : ℕ) (c : BitString (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation
      ((hypercubeEvalB2 k).eval fullInterpretation c) = c := by
  induction k with
  | zero => simp [hypercubeEvalB2]
  | succ k ih =>
    have h2 := two_pow_succ_eq k
    let c0 : BitString (2 ^ k) := fun i => c ⟨i.val, by omega⟩
    let c1 : BitString (2 ^ k) := fun i => c ⟨2 ^ k + i.val, by omega⟩
    let y := (hypercubeEvalB2 (k + 1)).eval fullInterpretation c
    have hy0 := (eval_hypercubeEvalB2_succ_halves k c).1
    have hy1 := (eval_hypercubeEvalB2_succ_halves k c).2
    funext u
    by_cases hu : u.val < 2 ^ k
    · let u' : Fin (2 ^ k) := ⟨u.val, hu⟩
      have hu_eq : u = ⟨u'.val, by omega⟩ := Fin.ext rfl
      rw [hu_eq, (eval_hypercubeEvalB2_succ_halves k y).1 u']
      have harg : (fun i : Fin (2 ^ k) => y ⟨i.val, by omega⟩) =
          (hypercubeEvalB2 k).eval fullInterpretation c0 := funext fun i => hy0 i
      rw [harg, ih c0]
    · let u' : Fin (2 ^ k) := ⟨u.val - 2 ^ k, by omega⟩
      have hu_eq : u = ⟨2 ^ k + u'.val, by omega⟩ :=
        Fin.ext (by
          simp only [u']
          omega)
      rw [hu_eq, (eval_hypercubeEvalB2_succ_halves k y).2 u']
      have harg : (fun i : Fin (2 ^ k) => y ⟨i.val, by omega⟩ ^^ y ⟨2 ^ k + i.val, by omega⟩) =
          (hypercubeEvalB2 k).eval fullInterpretation c1 := by
        funext i
        dsimp only [y]
        rw [hy0 i, hy1 i, hypercubeEvalB2_xor]
        dsimp only
        change ((hypercubeEvalB2 k).eval fullInterpretation c0 i ^^
            ((hypercubeEvalB2 k).eval fullInterpretation c0 i ^^
              (hypercubeEvalB2 k).eval fullInterpretation c1 i)) =
          (hypercubeEvalB2 k).eval fullInterpretation c1 i
        cases (hypercubeEvalB2 k).eval fullInterpretation c0 i <;>
          cases (hypercubeEvalB2 k).eval fullInterpretation c1 i <;> decide
      rw [harg, ih c1]

private theorem size_hypercubeStepB2 (k : ℕ) : (hypercubeStepB2 k).size = 2 ^ k := by
  simp [hypercubeStepB2, circuit_simps, size_xorGate]

private theorem depth_hypercubeStepB2_le (k : ℕ) : (hypercubeStepB2 k).depth ≤ 1 := by
  unfold hypercubeStepB2
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, zero_add]
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · rw [Circuit.depth_wiring]; exact Nat.zero_le 1
  · exact Circuit.depth_pi_le _ fun _ => by rw [depth_xorGate]

private theorem cost_binaryB2Cost_hypercubeStepB2 (k : ℕ) :
    (hypercubeStepB2 k).program.cost binaryB2Cost = 2 ^ k := by
  simp only [hypercubeStepB2, circuit_simps, cost_binaryB2Cost_xorGate, Nat.zero_add, Nat.add_zero,
    Nat.mul_one]

/-- **Exact gate count of `hypercubeEvalB2`:** `k * 2 ^ (k - 1)` XOR gates. -/
theorem size_hypercubeEvalB2 (k : ℕ) : (hypercubeEvalB2 k).size = k * 2 ^ (k - 1) := by
  induction k with
  | zero => simp [hypercubeEvalB2]
  | succ k ih =>
    simp only [hypercubeEvalB2, circuit_simps, Circuit.size_parallel, size_hypercubeStepB2, ih,
      Nat.add_zero, Nat.zero_add]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Depth bound of `hypercubeEvalB2`:** at most `k = Nat.log 2 (2 ^ k)`. -/
theorem depth_hypercubeEvalB2_le (k : ℕ) : (hypercubeEvalB2 k).depth ≤ k := by
  induction k with
  | zero => simp [hypercubeEvalB2]
  | succ k ih =>
    exact depth_wiring_parallel_wiring_comp_le _ _ _ _ _ ih ih (depth_hypercubeStepB2_le k)

/-- **Pure binary-XOR cost of `hypercubeEvalB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_hypercubeEvalB2 (k : ℕ) :
    (hypercubeEvalB2 k).program.cost binaryB2Cost = (hypercubeEvalB2 k).size := by
  induction k with
  | zero => simp [hypercubeEvalB2, circuit_simps]
  | succ k ih =>
    simp only [hypercubeEvalB2, circuit_simps, Circuit.cost_program_parallel, Circuit.size_parallel,
      cost_binaryB2Cost_hypercubeStepB2, size_hypercubeStepB2, ih, Nat.zero_add, Nat.add_zero]

/-! ### 6. Binary-tree subspace-vanishing additive FFT and interpolation over `BinaryField w` -/

/-- Prefix `β₀, …, β_{j-1}` of a basis family `β : Fin k → BinaryField w`. -/
private abbrev basisPrefix {w k : ℕ} (β : Fin k → BinaryField w) (j : Fin k) :
    Fin j.val → BinaryField w :=
  fun r => β ⟨r.val, lt_trans r.isLt j.isLt⟩

/-- Normalized subspace-vanishing polynomial `s̄_j(X) = s_j(X) / s_j(β_j)` over `BinaryField w`,
reusing `Cslib.subspacePoly`. When `β` is `𝔽₂`-linearly independent, `s̄_j` is linearized,
vanishes on `span (β₀, …, β_{j-1})`, and satisfies `s̄_j(β_j) = 1`. -/
@[expose] noncomputable def normSubspacePoly {w k : ℕ} (β : Fin k → BinaryField w) (j : Fin k) :
    (BinaryField w)[X] :=
  let P := subspacePoly fun r : Fin j.val => β ⟨r.val, lt_trans r.isLt j.isLt⟩
  Polynomial.C ((P.eval (β j))⁻¹) * P

/-- The subspace-vanishing polynomial basis
`B_i(X) = ∏_{j < k, bit_j(i) = 1} normSubspacePoly β j` of degree `< 2 ^ k` over
`BinaryField w`. -/
@[expose] noncomputable def subspaceBasisPoly {w k : ℕ} (β : Fin k → BinaryField w)
    (i : Fin (2 ^ k)) : (BinaryField w)[X] :=
  ∏ j : Fin k, if i.val.testBit j.val then normSubspacePoly β j else 1

/-- The `u`-th point of the affine `𝔽₂`-subspace `ω + span (β₀, …, β_{k-1})` in `BinaryField w`. -/
@[expose] noncomputable def subspacePoint {w k : ℕ} (β : Fin k → BinaryField w)
    (ω : BinaryField w) (u : Fin (2 ^ k)) : BinaryField w :=
  ω + ∑ j : Fin k, if u.val.testBit j.val then β j else 0

/-- When `β : Fin k → BinaryField w` is `𝔽₂`-linearly independent, `subspacePoint β ω`
injectively enumerates the `2 ^ k` points of the affine coset `ω + span β`. -/
theorem subspacePoint_injective {w k : ℕ} {β : Fin k → BinaryField w}
    (hβ : LinearIndependent (ZMod 2) β) (ω : BinaryField w) :
    Function.Injective (subspacePoint β ω) := by
  intro u₁ u₂ h
  have hsum :
      (∑ j : Fin k, if u₁.val.testBit j.val then β j else 0) =
        ∑ j : Fin k, if u₂.val.testBit j.val then β j else 0 :=
    add_left_cancel h
  have hsmul : ∀ (u : Fin (2 ^ k)) (j : Fin k),
      (if u.val.testBit j.val then β j else 0) =
        bitEquiv.symm (u.val.testBit j.val) • β j := by
    intro u j
    cases u.val.testBit j.val <;> simp
  simp_rw [hsmul] at hsum
  have hzero :
      ∑ j : Fin k,
        (bitEquiv.symm (u₁.val.testBit j.val) -
          bitEquiv.symm (u₂.val.testBit j.val)) • β j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
  have hcoeff := Fintype.linearIndependent_iff.mp hβ _ hzero
  apply (BitString.equivFin k).symm.injective
  funext j
  rw [BitString.equivFin_symm_apply, BitString.equivFin_symm_apply]
  exact bitEquiv.symm.injective (sub_eq_zero.mp (hcoeff j))

/-- Boolean `w × w` matrix representing left multiplication by `lam : BinaryField w` in the power
basis `BinaryField.basis hw`. -/
private noncomputable def mulMatrixBinaryField {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) :
    Fin w → Fin w → Bool :=
  fun j i => BinaryField.equivBits hw (lam * BinaryField.basis hw i) j

private theorem equivBits_sum_smul {w : ℕ} (hw : w ≠ 0) {ι : Type*} (s : Finset ι)
    (c : ι → ZMod 2) (v : ι → BinaryField w) (j : Fin w) :
    BinaryField.equivBits hw (∑ i ∈ s, c i • v i) j =
      bitEquiv (∑ i ∈ s, if BinaryField.equivBits hw (v i) j then c i else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bool.zero_eq_false]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, Pi.add_apply, ih, map_add,
      Bool.add_eq_xor]
    congr 1
    have hc : c a = 0 ∨ c a = 1 :=
      (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (c a)
    rcases hc with h0 | h1
    · rw [h0, zero_smul, map_zero]
      split_ifs <;> rfl
    · rw [h1, one_smul]
      cases hb : BinaryField.equivBits hw (v a) j
      · simp [Bool.zero_eq_false]
      · simp [Bool.one_eq_true]

private theorem mulMatrixBinaryField_row_nonempty {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (j : Fin w) :
    ∃ i : Fin w, mulMatrixBinaryField hw lam j i = true := by
  by_contra hall
  push Not at hall
  have hfalse : ∀ i : Fin w, mulMatrixBinaryField hw lam j i = false := fun i =>
    Bool.eq_false_iff.mpr (hall i)
  let y : BinaryField w := lam⁻¹ * BinaryField.basis hw j
  have hy : lam * y = BinaryField.basis hw j := by
    simp only [y, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]
  have h1 : BinaryField.equivBits hw (lam * y) j = true := by
    rw [hy, BinaryField.equivBits_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    rfl
  have hexp : lam * y =
      ∑ i : Fin w,
        bitEquiv.symm (BinaryField.equivBits hw y i) • (lam * BinaryField.basis hw i) := by
    conv_lhs =>
      rw [← (BinaryField.equivBits hw).symm_apply_apply y, BinaryField.equivBits_symm_apply,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.mul_smul_comm]
  have h2 : BinaryField.equivBits hw (lam * y) j = false := by
    rw [hexp, equivBits_sum_smul]
    have hsum0 : (∑ i : Fin w,
        if BinaryField.equivBits hw (lam * BinaryField.basis hw i) j = true then
          bitEquiv.symm (BinaryField.equivBits hw y i)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      change (if mulMatrixBinaryField hw lam j i = true then _ else 0) = 0
      rw [hfalse i]
      simp
    rw [hsum0]
    rfl
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Pure-XOR `B₂` circuit for scalar multiplication `x ↦ lam * x` (`lam ≠ 0`) in `BinaryField w`,
using at most `w * (w - 1)` XOR gates and depth at most `Nat.clog 2 w`. -/
private noncomputable def constMulBinaryFieldB2 {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : Circuit (fullSignature 2 Bool) w w :=
  xorLinearMapCircuit (mulMatrixBinaryField hw lam) (mulMatrixBinaryField_row_nonempty hw hlam)

private theorem eval_constMulBinaryFieldB2 {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (v : BinaryField w) :
    (constMulBinaryFieldB2 hw hlam).eval fullInterpretation (BinaryField.equivBits hw v) =
      BinaryField.equivBits hw (lam * v) := by
  funext j
  rw [constMulBinaryFieldB2, eval_xorLinearMapCircuit]
  have hexp : lam * v =
      ∑ i : Fin w,
        bitEquiv.symm (BinaryField.equivBits hw v i) • (lam * BinaryField.basis hw i) := by
    conv_lhs =>
      rw [← (BinaryField.equivBits hw).symm_apply_apply v, BinaryField.equivBits_symm_apply,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.mul_smul_comm]
  rw [hexp, equivBits_sum_smul]
  rfl

private theorem size_constMulBinaryFieldB2_le {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) :
    (constMulBinaryFieldB2 hw hlam).size ≤ w * (w - 1) :=
  size_xorLinearMapCircuit_le _ _

private theorem depth_constMulBinaryFieldB2_le {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) :
    (constMulBinaryFieldB2 hw hlam).depth ≤ Nat.clog 2 w :=
  depth_xorLinearMapCircuit_le _ _

private theorem cost_binaryB2Cost_constMulBinaryFieldB2 {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) :
    (constMulBinaryFieldB2 hw hlam).program.cost binaryB2Cost =
      (constMulBinaryFieldB2 hw hlam).size :=
  cost_binaryB2Cost_xorLinearMapCircuit _ _

/-- Shared butterfly stage `(u, v) ↦ (u, u ⊕ v)`. -/
private def butterflyXorRightB2 (w : ℕ) : Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  (Circuit.wiring (fullSignature 2 Bool) (Fin.castAdd w)).append
    (Circuit.pi fun j : Fin w => xorGate (Fin.castAdd w j) (Fin.natAdd w j))

/-- Shared butterfly stage `(u, v) ↦ ((u, lam * v), v)`. -/
private noncomputable def butterflyMulStageB2 {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : Circuit (fullSignature 2 Bool) (w + w) ((w + w) + w) :=
  let copyLeft := Circuit.wiring (fullSignature 2 Bool) (Fin.castAdd w)
  let copyRight := Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd w)
  (copyLeft.append ((constMulBinaryFieldB2 hw hlam).comp copyRight)).append copyRight

/-- Shared butterfly stage `((u, z), v) ↦ (u ⊕ z, v)`. -/
private def butterflyXorLeftB2 (w : ℕ) : Circuit (fullSignature 2 Bool) ((w + w) + w) (w + w) :=
  (Circuit.pi fun j : Fin w =>
    xorGate (Fin.castAdd w (Fin.castAdd w j)) (Fin.castAdd w (Fin.natAdd w j))).append
    (Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd (w + w)))

/-- Single `BinaryField w` additive-FFT butterfly `(u, v) ↦ (u + lam * v, u + lam * v + v)` in
pure XOR `B₂` gates (`size ≤ w * (w + 1)`, `depth ≤ Nat.clog 2 w + 2`). -/
private noncomputable def singleButterflyB2 {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) :
    Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  if hlam : lam = 0 then
    butterflyXorRightB2 w
  else
    (butterflyXorRightB2 w).comp ((butterflyXorLeftB2 w).comp (butterflyMulStageB2 hw hlam))

/-- Single `BinaryField w` inverse additive-FFT butterfly
`(h₀, h₁) ↦ (h₀ + lam * (h₀ + h₁), h₀ + h₁)` in pure XOR `B₂` gates
(`size ≤ w * (w + 1)`, `depth ≤ Nat.clog 2 w + 2`). -/
private noncomputable def singleInvButterflyB2 {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) :
    Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  if hlam : lam = 0 then
    butterflyXorRightB2 w
  else
    (butterflyXorLeftB2 w).comp ((butterflyMulStageB2 hw hlam).comp (butterflyXorRightB2 w))

private theorem equivBits_add_apply {w : ℕ} (hw : w ≠ 0) (u v : BinaryField w) (j : Fin w) :
    BinaryField.equivBits hw (u + v) j =
      (BinaryField.equivBits hw u j ^^ BinaryField.equivBits hw v j) := by
  rw [map_add, Pi.add_apply, Bool.add_eq_xor]

private theorem eval_butterflyXorRightB2 {w : ℕ} (hw : w ≠ 0) (u v : BinaryField w) :
    (butterflyXorRightB2 w).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw (u + v)) := by
  funext p
  induction p using Fin.addCases with
  | left j => simp only [butterflyXorRightB2, circuit_simps]
  | right j => simp only [butterflyXorRightB2, circuit_simps, eval_xorGate, equivBits_add_apply]

private theorem eval_butterflyXorLeft_mulStageB2 {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (u v : BinaryField w) :
    ((butterflyXorLeftB2 w).comp (butterflyMulStageB2 hw hlam)).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw (u + lam * v)) (BinaryField.equivBits hw v) := by
  have hcomp_v :
      ((constMulBinaryFieldB2 hw hlam).comp
        (Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd w))).eval fullInterpretation
        (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
        BinaryField.equivBits hw (lam * v) := by
    simp only [circuit_simps, Fin.append_comp_natAdd, eval_constMulBinaryFieldB2]
  funext p
  induction p using Fin.addCases with
  | left j =>
    simp only [butterflyXorLeftB2, butterflyMulStageB2, circuit_simps, eval_xorGate, hcomp_v,
      equivBits_add_apply]
  | right j =>
    simp only [butterflyXorLeftB2, butterflyMulStageB2, circuit_simps]

private theorem eval_singleButterflyB2 {w : ℕ} (hw : w ≠ 0) (lam u v : BinaryField w) :
    (singleButterflyB2 hw lam).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw (u + lam * v))
        (BinaryField.equivBits hw (u + lam * v + v)) := by
  unfold singleButterflyB2
  split_ifs with hlam
  · subst hlam
    simpa only [zero_mul, add_zero] using eval_butterflyXorRightB2 hw u v
  · rw [Circuit.eval_comp, eval_butterflyXorLeft_mulStageB2 hw hlam u v,
      eval_butterflyXorRightB2 hw (u + lam * v) v]

private theorem eval_singleInvButterflyB2 {w : ℕ} (hw : w ≠ 0) (lam h0 h1 : BinaryField w) :
    (singleInvButterflyB2 hw lam).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw h0) (BinaryField.equivBits hw h1)) =
      Fin.append (BinaryField.equivBits hw (h0 + lam * (h0 + h1)))
        (BinaryField.equivBits hw (h0 + h1)) := by
  unfold singleInvButterflyB2
  split_ifs with hlam
  · subst hlam
    simpa only [zero_mul, add_zero] using eval_butterflyXorRightB2 hw h0 h1
  · rw [show ((butterflyXorLeftB2 w).comp
        ((butterflyMulStageB2 hw hlam).comp (butterflyXorRightB2 w))).eval fullInterpretation
        (Fin.append (BinaryField.equivBits hw h0) (BinaryField.equivBits hw h1)) =
      ((butterflyXorLeftB2 w).comp (butterflyMulStageB2 hw hlam)).eval fullInterpretation
        ((butterflyXorRightB2 w).eval fullInterpretation
          (Fin.append (BinaryField.equivBits hw h0) (BinaryField.equivBits hw h1))) from by
        simp only [Circuit.eval_comp],
      eval_butterflyXorRightB2 hw h0 h1, eval_butterflyXorLeft_mulStageB2 hw hlam h0 (h0 + h1)]

private theorem size_butterflyXorRightB2 (w : ℕ) : (butterflyXorRightB2 w).size = w := by
  simp [butterflyXorRightB2, circuit_simps, size_xorGate]

private theorem size_butterflyXorLeftB2 (w : ℕ) : (butterflyXorLeftB2 w).size = w := by
  simp [butterflyXorLeftB2, circuit_simps, size_xorGate]

private theorem size_butterflyMulStageB2_le {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : (butterflyMulStageB2 hw hlam).size ≤ w * (w - 1) := by
  simp only [butterflyMulStageB2, circuit_simps, Nat.zero_add, Nat.add_zero]
  exact size_constMulBinaryFieldB2_le hw hlam

private theorem depth_butterflyXorRightB2_le (w : ℕ) : (butterflyXorRightB2 w).depth ≤ 1 := by
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · rw [Circuit.depth_wiring]; exact Nat.zero_le 1
  · exact Circuit.depth_pi_le _ fun _ => by rw [depth_xorGate]

private theorem depth_butterflyXorLeftB2_le (w : ℕ) : (butterflyXorLeftB2 w).depth ≤ 1 := by
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · exact Circuit.depth_pi_le _ fun _ => by rw [depth_xorGate]
  · rw [Circuit.depth_wiring]; exact Nat.zero_le 1

private theorem depth_butterflyMulStageB2_le {w : ℕ} (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : (butterflyMulStageB2 hw hlam).depth ≤ Nat.clog 2 w := by
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · rw [Circuit.depth_wiring]; exact Nat.zero_le _
    · refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_wiring, add_zero]
      exact depth_constMulBinaryFieldB2_le hw hlam
  · rw [Circuit.depth_wiring]; exact Nat.zero_le _

private theorem nat_butterfly_stage_size_le {w : ℕ} (hw : w ≠ 0) {m : ℕ} (hm : m ≤ w * (w - 1)) :
    m + w + w ≤ w * (w + 1) := by
  rcases w with _ | w'
  · exact absurd rfl hw
  · simp only [Nat.add_sub_cancel] at hm; nlinarith

private theorem size_singleButterflyB2_le {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).size ≤ w * (w + 1) := by
  unfold singleButterflyB2
  split_ifs with hlam
  · rw [size_butterflyXorRightB2]; nlinarith
  · simp only [circuit_simps, size_butterflyXorRightB2, size_butterflyXorLeftB2]
    exact nat_butterfly_stage_size_le hw (size_butterflyMulStageB2_le hw hlam)

private theorem size_singleInvButterflyB2_le {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) :
    (singleInvButterflyB2 hw lam).size ≤ w * (w + 1) := by
  unfold singleInvButterflyB2
  split_ifs with hlam
  · rw [size_butterflyXorRightB2]; nlinarith
  · simp only [circuit_simps, size_butterflyXorRightB2, size_butterflyXorLeftB2]
    have h := nat_butterfly_stage_size_le hw (size_butterflyMulStageB2_le hw hlam)
    omega

private theorem depth_singleButterflyB2_le {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).depth ≤ Nat.clog 2 w + 2 := by
  unfold singleButterflyB2
  split_ifs with hlam
  · exact (depth_butterflyXorRightB2_le w).trans (by omega)
  · have h1 := depth_butterflyXorRightB2_le w
    have h2 := depth_butterflyXorLeftB2_le w
    have h3 := depth_butterflyMulStageB2_le hw hlam
    have hc1 := Circuit.depth_comp_le (butterflyXorRightB2 w)
      ((butterflyXorLeftB2 w).comp (butterflyMulStageB2 hw hlam))
    have hc2 := Circuit.depth_comp_le (butterflyXorLeftB2 w) (butterflyMulStageB2 hw hlam)
    omega

private theorem depth_singleInvButterflyB2_le {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) :
    (singleInvButterflyB2 hw lam).depth ≤ Nat.clog 2 w + 2 := by
  unfold singleInvButterflyB2
  split_ifs with hlam
  · exact (depth_butterflyXorRightB2_le w).trans (by omega)
  · have h1 := depth_butterflyXorLeftB2_le w
    have h2 := depth_butterflyMulStageB2_le hw hlam
    have h3 := depth_butterflyXorRightB2_le w
    have hc1 := Circuit.depth_comp_le (butterflyXorLeftB2 w)
      ((butterflyMulStageB2 hw hlam).comp (butterflyXorRightB2 w))
    have hc2 := Circuit.depth_comp_le (butterflyMulStageB2 hw hlam) (butterflyXorRightB2 w)
    omega

private theorem cost_binaryB2Cost_singleButterflyB2 {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).program.cost binaryB2Cost = (singleButterflyB2 hw lam).size := by
  by_cases hlam : lam = 0
  · conv_lhs => rw [singleButterflyB2, dite_eq_left hlam]
    conv_rhs => rw [singleButterflyB2, dite_eq_left hlam]
    simp only [butterflyXorRightB2, circuit_simps]
    simp_rw [cost_binaryB2Cost_xorGate, size_xorGate]
  · conv_lhs => rw [singleButterflyB2, dite_eq_right hlam]
    conv_rhs => rw [singleButterflyB2, dite_eq_right hlam]
    simp only [butterflyXorRightB2, butterflyXorLeftB2, butterflyMulStageB2, circuit_simps,
      cost_binaryB2Cost_constMulBinaryFieldB2]
    simp_rw [cost_binaryB2Cost_xorGate, size_xorGate]

private theorem bitString_eq_append_equivBits {w : ℕ} (hw : w ≠ 0) (x : BitString (w + w)) :
    x = Fin.append (BinaryField.equivBits hw ((BinaryField.equivBits hw).symm (x ∘ Fin.castAdd w)))
      (BinaryField.equivBits hw ((BinaryField.equivBits hw).symm (x ∘ Fin.natAdd w))) := by
  funext p
  induction p using Fin.addCases with
  | left j => simp only [Fin.append_left, AddEquiv.apply_symm_apply, Function.comp_apply]
  | right j => simp only [Fin.append_right, AddEquiv.apply_symm_apply, Function.comp_apply]

private theorem eval_singleInvButterflyB2_butterfly {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w)
    (x : BitString (w + w)) :
    (singleInvButterflyB2 hw lam).eval fullInterpretation
      ((singleButterflyB2 hw lam).eval fullInterpretation x) = x := by
  set u := (BinaryField.equivBits hw).symm (x ∘ Fin.castAdd w)
  set v := (BinaryField.equivBits hw).symm (x ∘ Fin.natAdd w)
  rw [bitString_eq_append_equivBits hw x, eval_singleButterflyB2, eval_singleInvButterflyB2]
  have h1 : u + lam * v + (u + lam * v + v) = v := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have h2 : u + lam * v + lam * v = u := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [h1, h2]

private theorem eval_singleButterflyB2_invButterfly {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w)
    (x : BitString (w + w)) :
    (singleButterflyB2 hw lam).eval fullInterpretation
      ((singleInvButterflyB2 hw lam).eval fullInterpretation x) = x := by
  set h0 := (BinaryField.equivBits hw).symm (x ∘ Fin.castAdd w)
  set h1 := (BinaryField.equivBits hw).symm (x ∘ Fin.natAdd w)
  rw [bitString_eq_append_equivBits hw x, eval_singleInvButterflyB2, eval_singleButterflyB2]
  have ha : h0 + lam * (h0 + h1) + lam * (h0 + h1) = h0 := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hb : h0 + (h0 + h1) = h1 := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [ha, hb]

/-- Apply a two-element `BinaryField w` butterfly across `2 ^ k` pairs of `w`-bit blocks. -/
private def pairLayerB2 {w : ℕ} (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 1) * w) (2 ^ (k + 1) * w) :=
  let packIn : Circuit (fullSignature 2 Bool) (2 ^ (k + 1) * w) (2 ^ k * (w + w)) :=
    Circuit.wiring (fullSignature 2 Bool) fun p : Fin (2 ^ k * (w + w)) =>
      let iq := finProdFinEquiv.symm p
      let i : Fin (2 ^ k) := iq.1
      let q : Fin (w + w) := iq.2
      if hq : q.val < w then
        finProdFinEquiv (⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩, ⟨q.val, hq⟩)
      else
        finProdFinEquiv
          (⟨2 ^ k + i.val, by have := i.isLt; rw [pow_succ]; omega⟩,
            ⟨q.val - w, by have := q.isLt; omega⟩)
  let unpackOut : Circuit (fullSignature 2 Bool) (2 ^ k * (w + w)) (2 ^ (k + 1) * w) :=
    Circuit.wiring (fullSignature 2 Bool) fun p : Fin (2 ^ (k + 1) * w) =>
      let ij := finProdFinEquiv.symm p
      let i : Fin (2 ^ (k + 1)) := ij.1
      let j : Fin w := ij.2
      if hi : i.val < 2 ^ k then
        finProdFinEquiv (⟨i.val, hi⟩, Fin.castAdd w j)
      else
        finProdFinEquiv
          (⟨i.val - 2 ^ k, by
            have := i.isLt
            have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            omega⟩,
            Fin.natAdd w j)
  unpackOut.comp ((bf.replicate (2 ^ k)).comp packIn)

private theorem size_pairLayerB2 {w : ℕ} (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).size = 2 ^ k * bf.size := by
  simp only [pairLayerB2, circuit_simps, Circuit.size_replicate, Nat.zero_add, Nat.add_zero]

private theorem depth_pairLayerB2_le {w : ℕ} (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).depth ≤ bf.depth := by
  unfold pairLayerB2
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, zero_add]
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, add_zero]
  exact Circuit.depth_replicate_le bf (2 ^ k)

private theorem cost_binaryB2Cost_pairLayerB2 {w : ℕ} (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).program.cost binaryB2Cost = 2 ^ k * bf.program.cost binaryB2Cost := by
  simp only [pairLayerB2, circuit_simps, Circuit.cost_program_replicate, Nat.zero_add,
    Nat.add_zero]

private theorem eval_pairLayerB2_apply {w : ℕ} (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) (j : Fin w) :
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    let pairInput : BitString (w + w) :=
      Fin.append
        (fun b : Fin w => x (finProdFinEquiv (⟨i.val, by have := i.isLt; omega⟩, b)))
        (fun b : Fin w => x (finProdFinEquiv (⟨2 ^ k + i.val, by have := i.isLt; omega⟩, b)))
    (pairLayerB2 k bf).eval fullInterpretation x
        (finProdFinEquiv (⟨i.val, by have := i.isLt; omega⟩, j)) =
        bf.eval fullInterpretation pairInput (Fin.castAdd w j) ∧
      (pairLayerB2 k bf).eval fullInterpretation x
        (finProdFinEquiv (⟨2 ^ k + i.val, by have := i.isLt; omega⟩, j)) =
        bf.eval fullInterpretation pairInput (Fin.natAdd w j) := by
  intro h2 pairInput
  have hblk : BitString.block
      (x ∘ fun p : Fin (2 ^ k * (w + w)) =>
        let iq := finProdFinEquiv.symm p
        if hq : iq.2.val < w then
          finProdFinEquiv (⟨iq.1.val, by have := iq.1.isLt; rw [pow_succ]; omega⟩, ⟨iq.2.val, hq⟩)
        else
          finProdFinEquiv (⟨2 ^ k + iq.1.val, by have := iq.1.isLt; rw [pow_succ]; omega⟩,
            ⟨iq.2.val - w, by have := iq.2.isLt; omega⟩)) i = pairInput := by
    funext q
    simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply]
    induction q using Fin.addCases with
    | left b =>
      simp only [Fin.val_castAdd, b.isLt, ↓reduceDIte, pairInput, Fin.append_left]
    | right b =>
      have hge : ¬ (Fin.natAdd w b).val < w := by simp
      simp only [hge, ↓reduceDIte, pairInput, Fin.append_right]
      have hsub : (⟨(Fin.natAdd w b).val - w, by have := (Fin.natAdd w b).isLt; omega⟩ : Fin w) =
          b := by
        apply Fin.ext
        change (Fin.natAdd w b).val - w = b.val
        rw [Fin.val_natAdd, Nat.add_sub_cancel_left]
      rw [hsub]
  constructor
  · simp only [pairLayerB2, circuit_simps, Equiv.symm_apply_apply, i.isLt, ↓reduceDIte]
    rw [Circuit.eval_replicate_apply, hblk]
  · have hge : ¬ 2 ^ k + i.val < 2 ^ k := by omega
    simp only [pairLayerB2, circuit_simps, Equiv.symm_apply_apply, hge, ↓reduceDIte]
    rw [show (⟨2 ^ k + i.val - 2 ^ k, by have := i.isLt; omega⟩ : Fin (2 ^ k)) = i from
      Fin.ext (by dsimp only; omega)]
    rw [Circuit.eval_replicate_apply, hblk]

private theorem eval_pairLayerB2_ext {w : ℕ} (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (x y : BitString (2 ^ (k + 1) * w))
    (hlo : ∀ (i' : Fin (2 ^ k)) (j : Fin w),
      (pairLayerB2 k bf).eval fullInterpretation x
        (finProdFinEquiv (⟨i'.val, by have := i'.isLt; have := two_pow_succ_eq k; omega⟩, j)) =
        y (finProdFinEquiv (⟨i'.val, by have := i'.isLt; have := two_pow_succ_eq k; omega⟩, j)))
    (hhi : ∀ (i' : Fin (2 ^ k)) (j : Fin w),
      (pairLayerB2 k bf).eval fullInterpretation x
        (finProdFinEquiv (⟨2 ^ k + i'.val, by have := i'.isLt; have := two_pow_succ_eq k; omega⟩,
          j)) =
        y (finProdFinEquiv (⟨2 ^ k + i'.val, by have := i'.isLt; have := two_pow_succ_eq k; omega⟩,
          j))) :
    (pairLayerB2 k bf).eval fullInterpretation x = y := by
  have h2 := two_pow_succ_eq k
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  by_cases hi : i.val < 2 ^ k
  · exact hlo ⟨i.val, hi⟩ j
  · have hi_eq : i = ⟨2 ^ k + (i.val - 2 ^ k), by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hi)).symm
    rw [hi_eq]
    exact hhi ⟨i.val - 2 ^ k, by omega⟩ j

private theorem eval_pairLayerB2_inv {w : ℕ} (k : ℕ)
    (bf bfInv : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (hinv : ∀ y, bfInv.eval fullInterpretation (bf.eval fullInterpretation y) = y)
    (x : BitString (2 ^ (k + 1) * w)) :
    (pairLayerB2 k bfInv).eval fullInterpretation
      ((pairLayerB2 k bf).eval fullInterpretation x) = x := by
  have h2 := two_pow_succ_eq k
  have hpair : ∀ i' : Fin (2 ^ k),
      Fin.append
        (fun b => (pairLayerB2 k bf).eval fullInterpretation x
          (finProdFinEquiv (⟨i'.val, by omega⟩, b)))
        (fun b => (pairLayerB2 k bf).eval fullInterpretation x
          (finProdFinEquiv (⟨2 ^ k + i'.val, by omega⟩, b))) =
      bf.eval fullInterpretation
        (Fin.append
          (fun b => x (finProdFinEquiv (⟨i'.val, by omega⟩, b)))
          (fun b => x (finProdFinEquiv (⟨2 ^ k + i'.val, by omega⟩, b)))) := by
    intro i'
    funext q
    induction q using Fin.addCases with
    | left b =>
      rw [Fin.append_left]
      exact (eval_pairLayerB2_apply k bf x i' b).1
    | right b =>
      rw [Fin.append_right]
      exact (eval_pairLayerB2_apply k bf x i' b).2
  refine eval_pairLayerB2_ext k bfInv _ x (fun i' j => ?_) (fun i' j => ?_)
  · rw [(eval_pairLayerB2_apply k bfInv _ i' j).1, hpair i', hinv, Fin.append_left]
  · rw [(eval_pairLayerB2_apply k bfInv _ i' j).2, hpair i', hinv, Fin.append_right]

/-- Binary-tree subspace-vanishing multipoint evaluation (additive FFT) `B₂` circuit over
`BinaryField w`: evaluates `∑_{i < 2^k} c_i * subspaceBasisPoly β i` at all `2 ^ k` points of
`ω + span β`, using purely XOR `B₂` gates. -/
noncomputable def subspaceAdditiveFftB2 {w : ℕ} (hw : w ≠ 0) :
    {k : ℕ} → (β : Fin k → BinaryField w) → BinaryField w →
      Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w)
  | 0, _, _ => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1, β, ω =>
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    let layer := pairLayerB2 k (singleButterflyB2 hw lam)
    let leftRec := subspaceAdditiveFftB2 hw (Fin.init β) ω
    let rightRec := subspaceAdditiveFftB2 hw (Fin.init β) (ω + β (Fin.last k))
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit.symm)
    mergeOut.comp (((leftRec.parallel rightRec).comp splitIn).comp layer)

/-- Binary-tree subspace-vanishing interpolation (inverse additive FFT) `B₂` circuit over
`BinaryField w`: exact two-sided inverse of `subspaceAdditiveFftB2 hw β ω`. -/
noncomputable def subspaceAdditiveIfftB2 {w : ℕ} (hw : w ≠ 0) :
    {k : ℕ} → (β : Fin k → BinaryField w) → BinaryField w →
      Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w)
  | 0, _, _ => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1, β, ω =>
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    let invLayer := pairLayerB2 k (singleInvButterflyB2 hw lam)
    let leftRec := subspaceAdditiveIfftB2 hw (Fin.init β) ω
    let rightRec := subspaceAdditiveIfftB2 hw (Fin.init β) (ω + β (Fin.last k))
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit.symm)
    invLayer.comp (mergeOut.comp ((leftRec.parallel rightRec).comp splitIn))

/-- Canonical full-field additive FFT `B₂` circuit evaluating a polynomial in the
subspace-vanishing basis of `BinaryField.basis hw` at all `2 ^ w` points of `BinaryField w`. -/
@[expose] noncomputable def fullFieldAdditiveFftB2 {w : ℕ} (hw : w ≠ 0) :
    Circuit (fullSignature 2 Bool) (2 ^ w * w) (2 ^ w * w) :=
  subspaceAdditiveFftB2 hw (BinaryField.basis hw) 0

private theorem isLinearized_normSubspacePoly {w k : ℕ} (β : Fin k → BinaryField w) (j : Fin k) :
    IsLinearized (normSubspacePoly β j) :=
  (isLinearized_subspacePoly (basisPrefix β j)).C_mul _

private theorem eval_subspacePoly_basisPrefix_ne_zero {w k : ℕ} (β : Fin k → BinaryField w)
    (hβ : LinearIndependent (ZMod 2) β) (j : Fin k) :
    (subspacePoly (basisPrefix β j)).eval (β j) ≠ 0 := by
  rw [ne_eq, eval_subspacePoly_eq_zero_iff]
  intro hmem
  have hsub : Set.range (basisPrefix β j) ⊆ β '' ({j}ᶜ : Set (Fin k)) := by
    rintro _ ⟨r, rfl⟩
    refine ⟨⟨r.val, lt_trans r.isLt j.isLt⟩, ?_, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff]
    exact ne_of_lt r.isLt
  have hmem' : β j ∈ Submodule.span (ZMod 2) (β '' ({j}ᶜ : Set (Fin k))) :=
    Submodule.span_mono hsub hmem
  exact hβ.notMem_span_image (by simp) hmem'

/-- For any `𝔽₂`-linearly independent family `β`, the normalized subspace-vanishing polynomial
`normSubspacePoly β j` evaluates to `1` at `β j`. -/
theorem eval_normSubspacePoly_self {w k : ℕ} (β : Fin k → BinaryField w)
    (hβ : LinearIndependent (ZMod 2) β) (j : Fin k) :
    (normSubspacePoly β j).eval (β j) = 1 := by
  simp only [normSubspacePoly, Polynomial.eval_mul, Polynomial.eval_C]
  exact inv_mul_cancel₀ (eval_subspacePoly_basisPrefix_ne_zero β hβ j)

private theorem eval_normSubspacePoly_of_lt {w k : ℕ} (β : Fin k → BinaryField w)
    (j r : Fin k) (hr : r.val < j.val) :
    (normSubspacePoly β j).eval (β r) = 0 := by
  simp only [normSubspacePoly, Polynomial.eval_mul, Polynomial.eval_C]
  have hzero : (subspacePoly (basisPrefix β j)).eval (β r) = 0 := by
    rw [eval_subspacePoly_eq_zero_iff]
    exact Submodule.subset_span ⟨⟨r.val, hr⟩, rfl⟩
  rw [hzero, mul_zero]

private theorem normSubspacePoly_init {w k : ℕ} (β : Fin (k + 1) → BinaryField w) (j : Fin k) :
    normSubspacePoly (Fin.init β) j = normSubspacePoly β j.castSucc :=
  rfl

private theorem subspaceBasisPoly_succ_lo {w k : ℕ} (β : Fin (k + 1) → BinaryField w)
    (i : Fin (2 ^ k)) :
    subspaceBasisPoly β
      ⟨i.val, by have := i.isLt; have := two_pow_succ_eq k; omega⟩ =
      subspaceBasisPoly (Fin.init β) i := by
  simp only [subspaceBasisPoly, Fin.prod_univ_castSucc, Fin.val_last, testBit_self_of_lt i.isLt,
    Bool.false_eq_true, ↓reduceIte, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.val_castSucc, normSubspacePoly_init]

private theorem subspaceBasisPoly_succ_hi {w k : ℕ} (β : Fin (k + 1) → BinaryField w)
    (i : Fin (2 ^ k)) :
    subspaceBasisPoly β
      ⟨2 ^ k + i.val, by have := i.isLt; have := two_pow_succ_eq k; omega⟩ =
      subspaceBasisPoly (Fin.init β) i * normSubspacePoly β (Fin.last k) := by
  simp only [subspaceBasisPoly, Fin.prod_univ_castSucc, Fin.val_last,
    testBit_self_two_pow_add i.isLt, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.val_castSucc, testBit_two_pow_add j.isLt, normSubspacePoly_init]

private theorem subspacePoint_succ_lo {w k : ℕ} (β : Fin (k + 1) → BinaryField w)
    (ω : BinaryField w) (u : Fin (2 ^ k)) :
    subspacePoint β ω
      ⟨u.val, by have := u.isLt; have := two_pow_succ_eq k; omega⟩ =
      subspacePoint (Fin.init β) ω u := by
  simp only [subspacePoint, Fin.sum_univ_castSucc, Fin.val_last, testBit_self_of_lt u.isLt,
    Bool.false_eq_true, ↓reduceIte, add_zero]
  rfl

private theorem subspacePoint_succ_hi {w k : ℕ} (β : Fin (k + 1) → BinaryField w)
    (ω : BinaryField w) (u : Fin (2 ^ k)) :
    subspacePoint β ω
      ⟨2 ^ k + u.val, by have := u.isLt; have := two_pow_succ_eq k; omega⟩ =
      subspacePoint (Fin.init β) (ω + β (Fin.last k)) u := by
  simp only [subspacePoint, Fin.sum_univ_castSucc, Fin.val_last, testBit_self_two_pow_add u.isLt,
    ↓reduceIte]
  have hsum :
      (∑ j : Fin k, if (2 ^ k + u.val).testBit j.castSucc.val = true then β j.castSucc else 0) =
        ∑ j : Fin k, if u.val.testBit j.val = true then Fin.init β j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_castSucc, testBit_two_pow_add j.isLt, Fin.init_def]
  rw [hsum]
  ring

private theorem eval_normSubspacePoly_last_subspacePoint {w k : ℕ}
    (β : Fin (k + 1) → BinaryField w) (ω : BinaryField w) (u : Fin (2 ^ k)) :
    (normSubspacePoly β (Fin.last k)).eval (subspacePoint (Fin.init β) ω u) =
      (normSubspacePoly β (Fin.last k)).eval ω := by
  have hlin := isLinearized_normSubspacePoly β (Fin.last k)
  rw [subspacePoint, hlin.eval_add]
  have hsum0 : (normSubspacePoly β (Fin.last k)).eval
      (∑ j : Fin k, if u.val.testBit j.val = true then Fin.init β j else 0) = 0 := by
    have hmap := map_sum hlin.toLinearMap
      (fun j : Fin k => if u.val.testBit j.val = true then Fin.init β j else 0) Finset.univ
    change hlin.toLinearMap _ = 0
    rw [hmap]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · exact eval_normSubspacePoly_of_lt β (Fin.last k) j.castSucc j.isLt
    · exact hlin.eval_zero
  rw [hsum0, add_zero]

private theorem linearIndependent_init {w k : ℕ} {β : Fin (k + 1) → BinaryField w}
    (hβ : LinearIndependent (ZMod 2) β) : LinearIndependent (ZMod 2) (Fin.init β) :=
  hβ.comp Fin.castSucc (Fin.castSucc_injective k)

private theorem encodeFieldVec_split {w k : ℕ} (hw : w ≠ 0)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) :
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    (encodeFieldVec hw c) ∘ Fin.cast hsplit =
      Fin.append
        (encodeFieldVec hw fun i : Fin (2 ^ k) =>
          c ⟨i.val, by have := i.isLt; have := two_pow_succ_eq k; omega⟩)
        (encodeFieldVec hw fun i : Fin (2 ^ k) =>
          c ⟨2 ^ k + i.val, by have := i.isLt; have := two_pow_succ_eq k; omega⟩) := by
  intro hsplit
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := two_pow_succ_eq k
  funext p
  induction p using Fin.addCases with
  | left q =>
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Function.comp_apply, Fin.append_left, encodeFieldVec, Equiv.symm_apply_apply]
    have heq : Fin.cast hsplit (Fin.castAdd (2 ^ k * w) (finProdFinEquiv (i, j))) =
        finProdFinEquiv (⟨i.val, by have := i.isLt; omega⟩, j) := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [heq, Equiv.symm_apply_apply]
  | right q =>
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Function.comp_apply, Fin.append_right, encodeFieldVec, Equiv.symm_apply_apply]
    have heq : Fin.cast hsplit (Fin.natAdd (2 ^ k * w) (finProdFinEquiv (i, j))) =
        finProdFinEquiv (⟨2 ^ k + i.val, by have := i.isLt; omega⟩, j) := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      ring
    rw [heq, Equiv.symm_apply_apply]

private theorem eval_pairLayerB2_singleButterfly {w k : ℕ} (hw : w ≠ 0) (lam : BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) :
    have _h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    let c0 : Fin (2 ^ k) → BinaryField w := fun i => c ⟨i.val, by have := i.isLt; omega⟩
    let c1 : Fin (2 ^ k) → BinaryField w := fun i => c ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
    let hVec : Fin (2 ^ (k + 1)) → BinaryField w := fun i =>
      if hi : i.val < 2 ^ k then c0 ⟨i.val, hi⟩ + lam * c1 ⟨i.val, hi⟩
      else c0 ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩ +
        lam * c1 ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩ +
        c1 ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩
    (pairLayerB2 k (singleButterflyB2 hw lam)).eval fullInterpretation (encodeFieldVec hw c) =
      encodeFieldVec hw hVec := by
  intro h2 c0 c1 hVec
  have harg : ∀ i' : Fin (2 ^ k),
      Fin.append
        (fun b => encodeFieldVec hw c (finProdFinEquiv (⟨i'.val, by omega⟩, b)))
        (fun b => encodeFieldVec hw c (finProdFinEquiv (⟨2 ^ k + i'.val, by omega⟩, b))) =
      Fin.append (BinaryField.equivBits hw (c0 i')) (BinaryField.equivBits hw (c1 i')) := by
    intro i'
    funext q
    induction q using Fin.addCases with
    | left b => simp only [Fin.append_left, encodeFieldVec, Equiv.symm_apply_apply, c0]
    | right b => simp only [Fin.append_right, encodeFieldVec, Equiv.symm_apply_apply, c1]
  refine eval_pairLayerB2_ext k _ _ _ (fun i' j => ?_) (fun i' j => ?_)
  · rw [(eval_pairLayerB2_apply k _ _ i' j).1, harg i', eval_singleButterflyB2, Fin.append_left]
    simp only [encodeFieldVec, Equiv.symm_apply_apply, hVec, i'.isLt, ↓reduceDIte]
  · rw [(eval_pairLayerB2_apply k _ _ i' j).2, harg i', eval_singleButterflyB2, Fin.append_right]
    have hge : ¬ 2 ^ k + i'.val < 2 ^ k := by omega
    have hi'_sub : (⟨2 ^ k + i'.val - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = i' :=
      Fin.ext (Nat.add_sub_cancel_left (2 ^ k) i'.val)
    simp only [encodeFieldVec, Equiv.symm_apply_apply, hVec, hge, ↓reduceDIte, hi'_sub]

private theorem subspaceBasisPoly_sum_split {w k : ℕ} (β : Fin (k + 1) → BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) :
    have _h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    (∑ i : Fin (2 ^ (k + 1)), Polynomial.C (c i) * subspaceBasisPoly β i) =
      (∑ i : Fin (2 ^ k), Polynomial.C (c ⟨i.val, by have := i.isLt; omega⟩) *
        subspaceBasisPoly (Fin.init β) i) +
      (∑ i : Fin (2 ^ k), Polynomial.C (c ⟨2 ^ k + i.val, by have := i.isLt; omega⟩) *
        subspaceBasisPoly (Fin.init β) i) * normSubspacePoly β (Fin.last k) := by
  intro h2
  rw [← Fin.sum_congr' _ h2, Fin.sum_univ_add, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change Polynomial.C (c ⟨i.val, _⟩) * subspaceBasisPoly β ⟨i.val, _⟩ = _
    rw [subspaceBasisPoly_succ_lo]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change Polynomial.C (c ⟨2 ^ k + i.val, _⟩) * subspaceBasisPoly β ⟨2 ^ k + i.val, _⟩ = _
    rw [subspaceBasisPoly_succ_hi, mul_assoc]

private theorem decodeFieldVec_subspaceAdditiveFftB2_succ {w k : ℕ} (hw : w ≠ 0)
    (β : Fin (k + 1) → BinaryField w) (ω : BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) :
    have _h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    let c0 : Fin (2 ^ k) → BinaryField w := fun i => c ⟨i.val, by have := i.isLt; omega⟩
    let c1 : Fin (2 ^ k) → BinaryField w := fun i => c ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
    (∀ u' : Fin (2 ^ k),
      decodeFieldVec hw
        ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation (encodeFieldVec hw c))
        ⟨u'.val, by have := u'.isLt; omega⟩ =
      decodeFieldVec hw
        ((subspaceAdditiveFftB2 hw (Fin.init β) ω).eval fullInterpretation
          (encodeFieldVec hw fun i => c0 i + lam * c1 i)) u') ∧
    (∀ u' : Fin (2 ^ k),
      decodeFieldVec hw
        ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation (encodeFieldVec hw c))
        ⟨2 ^ k + u'.val, by have := u'.isLt; omega⟩ =
      decodeFieldVec hw
        ((subspaceAdditiveFftB2 hw (Fin.init β) (ω + β (Fin.last k))).eval fullInterpretation
          (encodeFieldVec hw fun i => c0 i + lam * c1 i + c1 i)) u') := by
  intro h2 lam c0 c1
  have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
  let hVec : Fin (2 ^ (k + 1)) → BinaryField w := fun i =>
    if hi : i.val < 2 ^ k then c0 ⟨i.val, hi⟩ + lam * c1 ⟨i.val, hi⟩
    else c0 ⟨i.val - 2 ^ k, by omega⟩ + lam * c1 ⟨i.val - 2 ^ k, by omega⟩ +
      c1 ⟨i.val - 2 ^ k, by omega⟩
  have hlayer := eval_pairLayerB2_singleButterfly hw lam c
  have hsplit_hVec := encodeFieldVec_split hw hVec
  have hVec_lo : (fun i : Fin (2 ^ k) => hVec ⟨i.val, by omega⟩) =
      fun i => c0 i + lam * c1 i := funext fun i => by simp [hVec, i.isLt]
  have hVec_hi : (fun i : Fin (2 ^ k) => hVec ⟨2 ^ k + i.val, by omega⟩) =
      fun i => c0 i + lam * c1 i + c1 i := by
    funext i
    have hge : ¬ 2 ^ k + i.val < 2 ^ k := by omega
    have hi_sub : (⟨2 ^ k + i.val - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = i :=
      Fin.ext (Nat.add_sub_cancel_left (2 ^ k) i.val)
    simp only [hVec, hge, ↓reduceDIte, hi_sub]
  refine ⟨fun u' => ?_, fun u' => ?_⟩
  · simp only [decodeFieldVec]
    congr 1
    funext j
    simp only [subspaceAdditiveFftB2, circuit_simps, Circuit.eval_parallel]
    rw [show Fin.cast hsplit.symm (finProdFinEquiv (⟨u'.val, by omega⟩, j)) =
        Fin.castAdd (2 ^ k * w) (finProdFinEquiv (u', j)) from
          Fin.ext (by simp [finProdFinEquiv]), Fin.append_left]
    change (subspaceAdditiveFftB2 hw (Fin.init β) ω).eval fullInterpretation
      (((pairLayerB2 k (singleButterflyB2 hw lam)).eval fullInterpretation
        (encodeFieldVec hw c) ∘ Fin.cast hsplit) ∘ Fin.castAdd (2 ^ k * w))
      (finProdFinEquiv (u', j)) = _
    rw [hlayer, hsplit_hVec, Fin.append_comp_castAdd, hVec_lo]
  · simp only [decodeFieldVec]
    congr 1
    funext j
    simp only [subspaceAdditiveFftB2, circuit_simps, Circuit.eval_parallel]
    have hcast :
        Fin.cast hsplit.symm (finProdFinEquiv (⟨2 ^ k + u'.val, by omega⟩, j)) =
          Fin.natAdd (2 ^ k * w) (finProdFinEquiv (u', j)) := by
      apply Fin.ext
      simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_natAdd]
      ring
    rw [hcast, Fin.append_right]
    change (subspaceAdditiveFftB2 hw (Fin.init β) (ω + β (Fin.last k))).eval fullInterpretation
      (((pairLayerB2 k (singleButterflyB2 hw lam)).eval fullInterpretation
        (encodeFieldVec hw c) ∘ Fin.cast hsplit) ∘ Fin.natAdd (2 ^ k * w))
      (finProdFinEquiv (u', j)) = _
    rw [hlayer, hsplit_hVec, Fin.append_comp_natAdd, hVec_hi]

/-- **Correctness of `subspaceAdditiveFftB2`:** for every `𝔽₂`-linearly independent subspace basis
`β : Fin k → BinaryField w` and coset shift `ω`, `subspaceAdditiveFftB2 hw β ω` evaluates
`∑ i, C (c i) * subspaceBasisPoly β i` at all `2 ^ k` points `subspacePoint β ω u`
([GaoMateer2010], [LinChungHan2014]). -/
theorem eval_subspaceAdditiveFftB2 {w k : ℕ} (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (hβ : LinearIndependent (ZMod 2) β) (ω : BinaryField w)
    (c : Fin (2 ^ k) → BinaryField w) (u : Fin (2 ^ k)) :
    decodeFieldVec hw
      ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation (encodeFieldVec hw c)) u =
      (∑ i : Fin (2 ^ k), Polynomial.C (c i) * subspaceBasisPoly β i).eval
        (subspacePoint β ω u) := by
  induction k generalizing ω with
  | zero =>
    obtain rfl : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    simp [subspaceAdditiveFftB2, subspaceBasisPoly]
  | succ k ih =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    let c0 : Fin (2 ^ k) → BinaryField w := fun i => c ⟨i.val, by have := i.isLt; omega⟩
    let c1 : Fin (2 ^ k) → BinaryField w := fun i => c ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
    have hpoly_split := subspaceBasisPoly_sum_split β c
    have hdec := decodeFieldVec_subspaceAdditiveFftB2_succ hw β ω c
    have hβ' := linearIndependent_init hβ
    have hlin_comb : ∀ (t : BinaryField w),
        (∑ i : Fin (2 ^ k), Polynomial.C (c0 i + t * c1 i) * subspaceBasisPoly (Fin.init β) i) =
          (∑ i : Fin (2 ^ k), Polynomial.C (c0 i) * subspaceBasisPoly (Fin.init β) i) +
            Polynomial.C t *
              (∑ i : Fin (2 ^ k), Polynomial.C (c1 i) * subspaceBasisPoly (Fin.init β) i) := by
      intro t
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [map_add, map_mul]; ring
    by_cases hu : u.val < 2 ^ k
    · let u' : Fin (2 ^ k) := ⟨u.val, hu⟩
      have hu_eq : u = ⟨u'.val, by have := u'.isLt; omega⟩ := Fin.ext rfl
      rw [hu_eq, hdec.1 u', ih (Fin.init β) hβ' ω _ u', hlin_comb lam, subspacePoint_succ_lo,
        hpoly_split, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, eval_normSubspacePoly_last_subspacePoint]
      ring
    · let u' : Fin (2 ^ k) := ⟨u.val - 2 ^ k, by have := u.isLt; omega⟩
      have hu_eq : u = ⟨2 ^ k + u'.val, by have := u'.isLt; omega⟩ := Fin.ext (by simp [u']; omega)
      have hfn : (fun i : Fin (2 ^ k) => c0 i + lam * c1 i + c1 i) =
          fun i => c0 i + (lam + 1) * c1 i := funext fun i => by ring
      have heval_s :
          (normSubspacePoly β (Fin.last k)).eval
            (subspacePoint (Fin.init β) (ω + β (Fin.last k)) u') = lam + 1 := by
        rw [eval_normSubspacePoly_last_subspacePoint,
          (isLinearized_normSubspacePoly β (Fin.last k)).eval_add,
          eval_normSubspacePoly_self β hβ (Fin.last k)]
      rw [hu_eq, hdec.2 u', hfn, ih (Fin.init β) hβ' (ω + β (Fin.last k)) _ u',
        hlin_comb (lam + 1), subspacePoint_succ_hi, hpoly_split, Polynomial.eval_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, heval_s]
      ring

private theorem nat_fft_size_step (w k bfSize lSize rSize : ℕ)
    (hbf : bfSize ≤ w * (w + 1))
    (hL : lSize ≤ w * (w + 1) * (k * 2 ^ (k - 1)))
    (hR : rSize ≤ w * (w + 1) * (k * 2 ^ (k - 1))) :
    2 ^ k * bfSize + (lSize + rSize) ≤ w * (w + 1) * ((k + 1) * 2 ^ k) := by
  have hstep : 2 ^ k * bfSize ≤ 2 ^ k * (w * (w + 1)) := Nat.mul_le_mul_left _ hbf
  cases k with
  | zero =>
    simp only [pow_zero, one_mul, zero_mul, mul_zero] at hL hR hstep ⊢
    omega
  | succ k' =>
    simp only [Nat.add_sub_cancel] at hL hR ⊢
    have hcomb : 2 ^ (k' + 1) * (w * (w + 1)) +
        (w * (w + 1) * ((k' + 1) * 2 ^ k') + w * (w + 1) * ((k' + 1) * 2 ^ k')) =
        w * (w + 1) * ((k' + 1 + 1) * 2 ^ (k' + 1)) := by ring
    omega

/-- **Gate count of `subspaceAdditiveFftB2`:** at most `w * (w + 1) * (k * 2 ^ (k - 1))` XOR
gates. -/
theorem size_subspaceAdditiveFftB2_le {w k : ℕ} (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).size ≤ w * (w + 1) * (k * 2 ^ (k - 1)) := by
  induction k generalizing ω with
  | zero => simp [subspaceAdditiveFftB2]
  | succ k ih =>
    simp only [subspaceAdditiveFftB2, circuit_simps, Circuit.size_parallel, size_pairLayerB2,
      Nat.add_zero, Nat.zero_add]
    exact nat_fft_size_step w k _ _ _ (size_singleButterflyB2_le hw _) (ih _ _) (ih _ _)

/-- **Depth bound of `subspaceAdditiveFftB2`:** at most `k * (Nat.clog 2 w + 2)`. -/
theorem depth_subspaceAdditiveFftB2_le {w k : ℕ} (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).depth ≤ k * (Nat.clog 2 w + 2) := by
  induction k generalizing ω with
  | zero => simp [subspaceAdditiveFftB2]
  | succ k ih =>
    have hlay := (depth_pairLayerB2_le k _).trans
      (depth_singleButterflyB2_le hw ((normSubspacePoly β (Fin.last k)).eval ω))
    refine (depth_wiring_parallel_wiring_comp_le _ _ _ _ _ (ih _ _) (ih _ _) hlay).trans ?_
    exact le_of_eq (by ring)

/-- **Pure binary-XOR cost of `subspaceAdditiveFftB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_subspaceAdditiveFftB2 {w k : ℕ} (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).program.cost binaryB2Cost =
      (subspaceAdditiveFftB2 hw β ω).size := by
  induction k generalizing ω with
  | zero => simp [subspaceAdditiveFftB2, circuit_simps]
  | succ k ih =>
    simp only [subspaceAdditiveFftB2, circuit_simps, Circuit.cost_program_parallel,
      Circuit.size_parallel, cost_binaryB2Cost_pairLayerB2, cost_binaryB2Cost_singleButterflyB2,
      size_pairLayerB2, ih, Nat.zero_add, Nat.add_zero]

private theorem eval_parallel_cast_inv {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {m n : ℕ} (h : m + m = n) (c₁ d₁ c₂ d₂ : Circuit σ m m)
    (h1 : ∀ z, c₁.eval I (d₁.eval I z) = z)
    (h2 : ∀ z, c₂.eval I (d₂.eval I z) = z) (y : Fin n → U) :
    (Circuit.wiring σ (Fin.cast h.symm)).eval I
      ((c₁.parallel c₂).eval I ((Circuit.wiring σ (Fin.cast h)).eval I
        ((Circuit.wiring σ (Fin.cast h.symm)).eval I
          ((d₁.parallel d₂).eval I ((Circuit.wiring σ (Fin.cast h)).eval I y))))) = y := by
  have hcast : ∀ q : Fin (m + m), Fin.cast h.symm (Fin.cast h q) = q := fun _ => Fin.ext rfl
  funext p
  simp only [circuit_simps, Circuit.eval_parallel]
  have hL : (((Fin.append (d₁.eval I ((y ∘ Fin.cast h) ∘ Fin.castAdd m))
        (d₂.eval I ((y ∘ Fin.cast h) ∘ Fin.natAdd m)) ∘ Fin.cast h.symm) ∘ Fin.cast h) ∘
        Fin.castAdd m) =
      d₁.eval I ((y ∘ Fin.cast h) ∘ Fin.castAdd m) :=
    funext fun q => by simp only [Function.comp_apply, hcast, Fin.append_left]
  have hR : (((Fin.append (d₁.eval I ((y ∘ Fin.cast h) ∘ Fin.castAdd m))
        (d₂.eval I ((y ∘ Fin.cast h) ∘ Fin.natAdd m)) ∘ Fin.cast h.symm) ∘ Fin.cast h) ∘
        Fin.natAdd m) =
      d₂.eval I ((y ∘ Fin.cast h) ∘ Fin.natAdd m) :=
    funext fun q => by simp only [Function.comp_apply, hcast, Fin.append_right]
  rw [hL, hR, h1, h2]
  generalize hq : Fin.cast h.symm p = q
  have hp : p = Fin.cast h q := by rw [← hq]; exact Fin.ext rfl
  rw [hp]
  induction q using Fin.addCases with
  | left a => simp only [Fin.append_left, Function.comp_apply]
  | right a => simp only [Fin.append_right, Function.comp_apply]

private theorem eval_subspaceAdditive_both_inv {w k : ℕ} (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    (∀ x, (subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation
        ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation x) = x) ∧
      (∀ x, (subspaceAdditiveFftB2 hw β ω).eval fullInterpretation
        ((subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation x) = x) := by
  induction k generalizing ω with
  | zero => simp [subspaceAdditiveIfftB2, subspaceAdditiveFftB2]
  | succ k ih =>
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    have ihL := ih (Fin.init β) ω
    have ihR := ih (Fin.init β) (ω + β (Fin.last k))
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp only [subspaceAdditiveIfftB2, subspaceAdditiveFftB2, Circuit.eval_comp]
      rw [eval_parallel_cast_inv hsplit _ _ _ _ ihL.1 ihR.1]
      exact eval_pairLayerB2_inv k _ _ (eval_singleInvButterflyB2_butterfly hw lam) x
    · simp only [subspaceAdditiveFftB2, subspaceAdditiveIfftB2, Circuit.eval_comp]
      rw [eval_pairLayerB2_inv k _ _ (eval_singleButterflyB2_invButterfly hw lam)]
      exact eval_parallel_cast_inv hsplit _ _ _ _ ihL.2 ihR.2 x

/-- **Left inverse (interpolation):** `subspaceAdditiveIfftB2` recovers the coefficients from the
evaluation vector of `subspaceAdditiveFftB2` ([LinChungHan2014]). -/
theorem eval_subspaceAdditiveIfftB2_fft {w k : ℕ} (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) (x : BitString (2 ^ k * w)) :
    (subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation
      ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation x) = x :=
  (eval_subspaceAdditive_both_inv hw β ω).1 x

/-- **Right inverse:** `subspaceAdditiveFftB2` evaluates the interpolated coefficients back to the
given values ([LinChungHan2014]). -/
theorem eval_subspaceAdditiveFftB2_ifft {w k : ℕ} (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) (x : BitString (2 ^ k * w)) :
    (subspaceAdditiveFftB2 hw β ω).eval fullInterpretation
      ((subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation x) = x :=
  (eval_subspaceAdditive_both_inv hw β ω).2 x

/-- **Gate count of `subspaceAdditiveIfftB2`:** at most `w * (w + 1) * (k * 2 ^ (k - 1))`. -/
theorem size_subspaceAdditiveIfftB2_le {w k : ℕ} (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveIfftB2 hw β ω).size ≤ w * (w + 1) * (k * 2 ^ (k - 1)) := by
  induction k generalizing ω with
  | zero => simp [subspaceAdditiveIfftB2]
  | succ k ih =>
    simp only [subspaceAdditiveIfftB2, circuit_simps, Circuit.size_parallel, size_pairLayerB2,
      Nat.add_zero, Nat.zero_add, Nat.add_sub_cancel]
    have h := nat_fft_size_step w k _ _ _
      (size_singleInvButterflyB2_le hw ((normSubspacePoly β (Fin.last k)).eval ω))
      (ih (Fin.init β) ω) (ih (Fin.init β) (ω + β (Fin.last k)))
    omega

/-- **Depth bound of `subspaceAdditiveIfftB2`:** at most `k * (Nat.clog 2 w + 2)`. -/
theorem depth_subspaceAdditiveIfftB2_le {w k : ℕ} (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveIfftB2 hw β ω).depth ≤ k * (Nat.clog 2 w + 2) := by
  induction k generalizing ω with
  | zero => simp [subspaceAdditiveIfftB2]
  | succ k ih =>
    unfold subspaceAdditiveIfftB2
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hlay := (depth_pairLayerB2_le k _).trans
      (depth_singleInvButterflyB2_le hw ((normSubspacePoly β (Fin.last k)).eval ω))
    have hmul : (Nat.clog 2 w + 2) + k * (Nat.clog 2 w + 2) = (k + 1) * (Nat.clog 2 w + 2) := by
      ring
    refine (Nat.add_le_add hlay ?_).trans (le_of_eq hmul)
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, zero_add]
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, add_zero]
    exact (depth_parallel_le _ _).trans (max_le (ih _ _) (ih _ _))

/-- **Full-field additive FFT correctness:** `fullFieldAdditiveFftB2 hw` evaluates at every element
`(BinaryField.equivFin hw).symm u` of `BinaryField w`. -/
theorem eval_fullFieldAdditiveFftB2 {w : ℕ} (hw : w ≠ 0)
    (c : Fin (2 ^ w) → BinaryField w) (u : Fin (2 ^ w)) :
    decodeFieldVec hw
      ((fullFieldAdditiveFftB2 hw).eval fullInterpretation (encodeFieldVec hw c)) u =
      (∑ i : Fin (2 ^ w), Polynomial.C (c i) * subspaceBasisPoly (BinaryField.basis hw) i).eval
        ((BinaryField.equivFin hw).symm u) := by
  have hpt : subspacePoint (BinaryField.basis hw) 0 u = (BinaryField.equivFin hw).symm u := by
    change 0 + ∑ j : Fin w, (if u.val.testBit j.val = true then BinaryField.basis hw j else 0) =
      (BinaryField.equivBits hw).symm ((BitString.equivFin w).symm u)
    rw [zero_add, BinaryField.equivBits_symm_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BitString.equivFin_symm_apply]
    cases u.val.testBit j.val <;> simp
  rw [← hpt]
  exact eval_subspaceAdditiveFftB2 hw (BinaryField.basis hw)
    (BinaryField.basis hw).linearIndependent 0 c u

/-! ### 7. End-to-end monomial-input Cantor/Gao–Mateer additive FFT over `BinaryField w` -/

/-- A Cantor Artin–Schreier basis in `BinaryField w`: `β₀ = 1` and `β_{j+1}² + β_{j+1} = β_j` for
every `j + 1 < k`.

By iterated Artin–Schreier theory ([Cantor1989]), a Cantor basis of length `k`
exists in `BinaryField w` (`w ≠ 0`) if and only if `k ≤ 2 ^ v₂(w)` (where `2 ^ v₂(w)` is the
largest power of `2` dividing `w`): in particular, a full-field Cantor basis (`k = w`) exists if
and only if `w = 2 ^ m` (`exists_isCantorBasis_two_pow`), every length `k ≤ 2 ^ m` is witnessed in
`BinaryField (2 ^ m)` (`exists_isCantorBasis_of_le_two_pow`), and for odd `w` (`v₂(w) = 0`) the
predicate is vacuous whenever `k ≥ 2`. -/
@[expose] def IsCantorBasis {w k : ℕ} (β : Fin k → BinaryField w) : Prop :=
  (∀ hk : 0 < k, β ⟨0, hk⟩ = 1) ∧
    ∀ (j : ℕ) (hj : j + 1 < k), β ⟨j + 1, hj⟩ ^ 2 + β ⟨j + 1, hj⟩ = β ⟨j, by omega⟩

private theorem isLinearized_cantorSubspacePoly (r : ℕ) : IsLinearized (cantorSubspacePoly r) := by
  induction r with
  | zero =>
    rw [cantorSubspacePoly, ← pow_one Polynomial.X, ← pow_zero 2]
    exact IsLinearized.X_pow_two_pow 0
  | succ r ih =>
    exact ih.sq.add ih

private theorem monic_cantorSubspacePoly (r : ℕ) : (cantorSubspacePoly r).Monic := by
  induction r with
  | zero => exact Polynomial.monic_X
  | succ r ih =>
    rw [cantorSubspacePoly]
    have hdeg : (cantorSubspacePoly r).natDegree < (cantorSubspacePoly r ^ 2).natDegree := by
      have hpos : 0 < (cantorSubspacePoly r).natDegree := by
        clear ih
        induction r with
        | zero => simp [cantorSubspacePoly]
        | succ r' ih' =>
          have hlt : (cantorSubspacePoly r').natDegree < (cantorSubspacePoly r' ^ 2).natDegree := by
            rw [Polynomial.natDegree_pow]; omega
          rw [cantorSubspacePoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
          omega
      rw [Polynomial.natDegree_pow]
      omega
    exact (ih.pow 2).add_of_left (Polynomial.degree_lt_degree hdeg)

private theorem natDegree_cantorSubspacePoly (r : ℕ) :
    (cantorSubspacePoly r).natDegree = 2 ^ r := by
  induction r with
  | zero => simp [cantorSubspacePoly]
  | succ r ih =>
    have hlt : (cantorSubspacePoly r).natDegree < (cantorSubspacePoly r ^ 2).natDegree := by
      rw [Polynomial.natDegree_pow, ih]
      have : 0 < 2 ^ r := Nat.two_pow_pos r
      omega
    rw [cantorSubspacePoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_pow, ih]
    ring

private theorem isLinearized_map_cantorSubspacePoly (w r : ℕ) :
    IsLinearized ((cantorSubspacePoly r).map (algebraMap (ZMod 2) (BinaryField w))) := by
  intro i hi
  have hi' : i ∈ (cantorSubspacePoly r).support := Polynomial.support_map_subset _ _ hi
  exact isLinearized_cantorSubspacePoly r i hi'

private theorem eval_cantorSubspacePoly_cantorBasis {w k : ℕ} {β : Fin k → BinaryField w}
    (hβ : IsCantorBasis β) (r : ℕ) (i : Fin k) :
    ((cantorSubspacePoly r).map (algebraMap (ZMod 2) (BinaryField w))).eval (β i) =
      if h : r ≤ i.val then β ⟨i.val - r, by have := i.isLt; omega⟩ else 0 := by
  induction r generalizing i with
  | zero =>
    simp [cantorSubspacePoly]
  | succ r ih =>
    simp only [cantorSubspacePoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.eval_add,
      Polynomial.eval_pow, ih i]
    by_cases h1 : r + 1 ≤ i.val
    · have h0 : r ≤ i.val := by omega
      rw [dite_eq_left h0, dite_eq_left h1]
      have hstep := hβ.2 (i.val - (r + 1)) (by have := i.isLt; omega)
      have heq : (⟨i.val - r, by have := i.isLt; omega⟩ : Fin k) =
          ⟨(i.val - (r + 1)) + 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, hstep]
    · rw [dite_eq_right h1]
      by_cases h0 : r ≤ i.val
      · have hir : i.val = r := by omega
        rw [dite_eq_left h0]
        have hzero : (⟨i.val - r, by have := i.isLt; omega⟩ : Fin k) =
            ⟨0, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hzero, hβ.1 (by have := i.isLt; omega), one_pow]
        exact CharTwo.add_self_eq_zero 1
      · rw [dite_eq_right h0]
        simp

private theorem IsCantorBasis.eval_cantorSubspacePoly_self {w k : ℕ} {β : Fin k → BinaryField w}
    (hβ : IsCantorBasis β) (j : Fin k) :
    ((cantorSubspacePoly j.val).map (algebraMap (ZMod 2) (BinaryField w))).eval (β j) = 1 := by
  rw [eval_cantorSubspacePoly_cantorBasis hβ j.val j, dite_eq_left le_rfl]
  have h0 : (⟨j.val - j.val, by have := j.isLt; omega⟩ : Fin k) =
      ⟨0, by have := j.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
  rw [h0, hβ.1 (by have := j.isLt; omega)]

/-- Every Cantor Artin–Schreier basis is `𝔽₂`-linearly independent ([Cantor1989]). -/
theorem IsCantorBasis.linearIndependent {w k : ℕ} {β : Fin k → BinaryField w}
    (hβ : IsCantorBasis β) : LinearIndependent (ZMod 2) β := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m : ℕ, ∀ i : Fin k, k - m ≤ i.val → g i = 0 from
    fun i => h k i (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi
    have := i.isLt
    omega
  | succ m ih =>
    intro i hi
    by_cases hlt : k - m ≤ i.val
    · exact ih i hlt
    · have heq : i.val = k - (m + 1) := by omega
      let S := (cantorSubspacePoly i.val).map (algebraMap (ZMod 2) (BinaryField w))
      have hlin : IsLinearized S := isLinearized_map_cantorSubspacePoly w i.val
      have heval0 : S.eval (∑ j : Fin k, g j • β j) = 0 := by
        rw [hg]
        exact hlin.eval_zero
      have hmap : S.eval (∑ j : Fin k, g j • β j) = ∑ j : Fin k, g j • S.eval (β j) := by
        change hlin.toLinearMap (∑ j : Fin k, g j • β j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul]; rfl
      rw [hmap] at heval0
      have hsingle : (∑ j : Fin k, g j • S.eval (β j)) = g i • (1 : BinaryField w) := by
        rw [Finset.sum_eq_single i]
        · rw [hβ.eval_cantorSubspacePoly_self i]
        · intro j _ hji
          by_cases hgt : i.val < j.val
          · rw [ih j (by omega), zero_smul]
          · have hltj : j.val < i.val := by
              have : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega
            rw [eval_cantorSubspacePoly_cantorBasis hβ i.val j, dite_eq_right (by omega), smul_zero]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hsingle] at heval0
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g i) with hgi | hgi
      · exact hgi
      · rw [hgi, one_smul] at heval0; exact absurd heval0 one_ne_zero

private theorem monic_eq_of_eq_on_fin_span {w d : ℕ} {S P : (BinaryField w)[X]}
    (hSmonic : S.Monic) (hSdeg : S.natDegree = 2 ^ d)
    (hPmonic : P.Monic) (hPdeg : P.natDegree = 2 ^ d)
    {v : Fin d → BinaryField w} (hv : LinearIndependent (ZMod 2) v)
    (heq : ∀ c : Fin d → ZMod 2,
      S.eval (∑ r : Fin d, c r • v r) = P.eval (∑ r : Fin d, c r • v r)) :
    S = P := by
  by_contra hne
  let D := S - P
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  have hDdeg : D.natDegree < 2 ^ d := by
    have hlead : S.coeff (2 ^ d) = P.coeff (2 ^ d) := by
      conv_lhs => rw [← hSdeg]
      conv_rhs => rw [← hPdeg]
      rw [hSmonic.coeff_natDegree, hPmonic.coeff_natDegree]
    have hle : D.natDegree ≤ 2 ^ d :=
      (Polynomial.natDegree_sub_le S P).trans (max_le hSdeg.le hPdeg.le)
    have hne_deg : D.natDegree ≠ 2 ^ d := fun hEq => by
      have hc := Polynomial.leadingCoeff_ne_zero.mpr hDne
      rw [Polynomial.leadingCoeff, hEq, Polynomial.coeff_sub, hlead, sub_self] at hc
      exact hc rfl
    omega
  let f : (Fin d → ZMod 2) → BinaryField w := fun c => ∑ r : Fin d, c r • v r
  have hfinj : Function.Injective f := fun c₁ c₂ h => by
    have hsub : ∑ r : Fin d, (c₁ r - c₂ r) • v r = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h
    exact funext fun r => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hsub r)
  let rootSet : Finset (BinaryField w) := Finset.univ.image f
  have hcard : rootSet.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hroots : ∀ x ∈ rootSet, x ∈ D.roots := fun x hx => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.mem_roots hDne, Polynomial.IsRoot.def, Polynomial.eval_sub, heq c, sub_self]
  have hcard_le : rootSet.card ≤ D.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset rootSet.nodup).mpr hroots)
  have hbound : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
  omega

private theorem IsCantorBasis.normSubspacePoly_eq {w k : ℕ} {β : Fin k → BinaryField w}
    (hβ : IsCantorBasis β) (j : Fin k) :
    normSubspacePoly β j =
      (cantorSubspacePoly j.val).map (algebraMap (ZMod 2) (BinaryField w)) := by
  let ι := algebraMap (ZMod 2) (BinaryField w)
  let S := (cantorSubspacePoly j.val).map ι
  let P := subspacePoly (basisPrefix β j)
  have hSlin : IsLinearized S := isLinearized_map_cantorSubspacePoly w j.val
  have hli : LinearIndependent (ZMod 2) (basisPrefix β j) :=
    hβ.linearIndependent.comp (fun r : Fin j.val => ⟨r.val, lt_trans r.isLt j.isLt⟩)
      (fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
  have hSP : S = P := monic_eq_of_eq_on_fin_span
    ((monic_cantorSubspacePoly j.val).map ι)
    (by rw [Polynomial.natDegree_map_eq_of_injective ι.injective, natDegree_cantorSubspacePoly])
    (monic_subspacePoly (basisPrefix β j)) (natDegree_subspacePoly (basisPrefix β j)) hli
    fun c => by
      have hPx : P.eval (∑ r : Fin j.val, c r • basisPrefix β j r) = 0 := by
        rw [eval_subspacePoly_eq_zero_iff]
        exact Submodule.sum_smul_mem _ _ fun r _ => Submodule.subset_span ⟨r, rfl⟩
      have hSx : S.eval (∑ r : Fin j.val, c r • basisPrefix β j r) = 0 := by
        change hSlin.toLinearMap (∑ r : Fin j.val, c r • basisPrefix β j r) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [LinearMap.map_smul]
        change c r • S.eval (β ⟨r.val, lt_trans r.isLt j.isLt⟩) = 0
        rw [eval_cantorSubspacePoly_cantorBasis hβ j.val ⟨r.val, lt_trans r.isLt j.isLt⟩,
          dite_eq_right (by simp [r.isLt]), smul_zero]
      rw [hSx, hPx]
  simp only [normSubspacePoly]
  change Polynomial.C ((P.eval (β j))⁻¹) * P = S
  rw [← hSP, hβ.eval_cantorSubspacePoly_self j, inv_one, map_one, one_mul]

/-- For any Cantor Artin–Schreier basis `β`, the normalized subspace-vanishing basis polynomial
`subspaceBasisPoly β i` over `BinaryField w` equals the scalar extension of `cantorBasisPoly k i`
from `(ZMod 2)[X]`. -/
theorem IsCantorBasis.subspaceBasisPoly_eq {w k : ℕ} {β : Fin k → BinaryField w}
    (hβ : IsCantorBasis β) (i : Fin (2 ^ k)) :
    subspaceBasisPoly β i =
      (cantorBasisPoly k i).map (algebraMap (ZMod 2) (BinaryField w)) := by
  simp only [subspaceBasisPoly, cantorBasisPoly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact hβ.normSubspacePoly_eq j
  · simp

private theorem cantorSubspacePoly_add (a b : ℕ) :
    cantorSubspacePoly (a + b) = (cantorSubspacePoly a).comp (cantorSubspacePoly b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add, cantorSubspacePoly, Polynomial.X_comp]
  | succ a ih =>
    rw [Nat.succ_add, cantorSubspacePoly, cantorSubspacePoly, ih, Polynomial.add_comp,
      Polynomial.pow_comp]

private theorem cantorSubspacePoly_two_pow (m : ℕ) :
    cantorSubspacePoly (2 ^ m) = Polynomial.X ^ 2 ^ 2 ^ m + Polynomial.X := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := two_pow_succ_eq m
    rw [h2, cantorSubspacePoly_add, ih, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.X_comp, add_pow_char_pow (R := (ZMod 2)[X]) (p := 2) _ _ (2 ^ m),
      ← pow_mul, ← pow_add]
    calc (Polynomial.X ^ 2 ^ (2 ^ m + 2 ^ m) + Polynomial.X ^ 2 ^ 2 ^ m : (ZMod 2)[X]) +
          (Polynomial.X ^ 2 ^ 2 ^ m + Polynomial.X)
        = Polynomial.X ^ 2 ^ (2 ^ m + 2 ^ m) +
            (Polynomial.X ^ 2 ^ 2 ^ m + Polynomial.X ^ 2 ^ 2 ^ m) + Polynomial.X := by ring
      _ = Polynomial.X ^ 2 ^ (2 ^ m + 2 ^ m) + Polynomial.X := by
            rw [CharTwo.add_self_eq_zero (Polynomial.X ^ 2 ^ 2 ^ m : (ZMod 2)[X]), add_zero]

/-- **Infinite-family Cantor tower basis existence ([Cantor1989]):** for every `m : ℕ`,
`BinaryField (2 ^ m)` (`𝔽_{2^{2^m}}`) admits a full-rank Cantor Artin–Schreier basis
`β : Fin (2 ^ m) → BinaryField (2 ^ m)`. -/
theorem exists_isCantorBasis_two_pow :
    ∀ m : ℕ, ∃ β : Fin (2 ^ m) → BinaryField (2 ^ m), IsCantorBasis β := by
  intro m
  let N := 2 ^ m
  have hNpos : 0 < N := Nat.two_pow_pos m
  have hN : N ≠ 0 := hNpos.ne'
  let ι := algebraMap (ZMod 2) (BinaryField N)
  let S : ℕ → (BinaryField N)[X] := fun r => (cantorSubspacePoly r).map ι
  have hS_succ : ∀ (r : ℕ) (x : BinaryField N),
      (S (r + 1)).eval x = (S r).eval x ^ 2 + (S r).eval x := by
    intro r x
    simp [S, cantorSubspacePoly]
  have hSN_zero : ∀ x : BinaryField N, (S N).eval x = 0 := by
    intro x
    simp only [S, N, cantorSubspacePoly_two_pow, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    have hcard : Fintype.card (BinaryField (2 ^ m)) = 2 ^ 2 ^ m := BinaryField.card hN
    rw [← hcard, FiniteField.pow_card, CharTwo.add_self_eq_zero]
  have hex : ∃ γ : BinaryField N, (S (N - 1)).eval γ ≠ 0 := by
    by_contra hall
    push Not at hall
    let P := S (N - 1)
    have hPmonic : P.Monic := (monic_cantorSubspacePoly (N - 1)).map ι
    have hPne : P ≠ 0 := hPmonic.ne_zero
    have hPdeg : P.natDegree = 2 ^ (N - 1) := by
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective, natDegree_cantorSubspacePoly]
    have hroots : ∀ x ∈ (Finset.univ : Finset (BinaryField N)), x ∈ P.roots :=
      fun x _ => (Polynomial.mem_roots hPne).mpr (hall x)
    have hcard_le : (Finset.univ : Finset (BinaryField N)).card ≤ P.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hroots)
    have hbound : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have huniv : (Finset.univ : Finset (BinaryField N)).card = 2 ^ N := by
      rw [Finset.card_univ, BinaryField.card hN]
    have hlt : 2 ^ (N - 1) < 2 ^ N := Nat.pow_lt_pow_right one_lt_two (by omega)
    omega
  obtain ⟨γ, hγ⟩ := hex
  have hγ_one : (S (N - 1)).eval γ = 1 := by
    have hstep : (S (N - 1)).eval γ ^ 2 + (S (N - 1)).eval γ = 0 := by
      have hEq : N - 1 + 1 = N := by omega
      rw [← hS_succ, hEq, hSN_zero]
    have hsq : (S (N - 1)).eval γ * (S (N - 1)).eval γ = (S (N - 1)).eval γ * 1 := by
      calc (S (N - 1)).eval γ * (S (N - 1)).eval γ
          = ((S (N - 1)).eval γ ^ 2 + (S (N - 1)).eval γ) + (S (N - 1)).eval γ := by
              rw [sq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (S (N - 1)).eval γ * 1 := by rw [hstep, zero_add, mul_one]
    exact mul_left_cancel₀ hγ hsq
  refine ⟨fun i => (S (N - 1 - i.val)).eval γ, ?_, ?_⟩
  · intro _
    simpa only [Nat.sub_zero] using hγ_one
  · intro j hj
    have hidx : N - 1 - j = (N - 1 - (j + 1)) + 1 := by omega
    change (S (N - 1 - (j + 1))).eval γ ^ 2 + (S (N - 1 - (j + 1))).eval γ =
      (S (N - 1 - j)).eval γ
    rw [hidx, hS_succ]

/-- **Prefix Cantor basis existence:** for every `m : ℕ` and `k ≤ 2 ^ m`, `BinaryField (2 ^ m)`
admits a Cantor Artin–Schreier basis of length `k`. -/
theorem exists_isCantorBasis_of_le_two_pow {m k : ℕ} (hk : k ≤ 2 ^ m) :
    ∃ β : Fin k → BinaryField (2 ^ m), IsCantorBasis β := by
  obtain ⟨β, hβ⟩ := exists_isCantorBasis_two_pow m
  exact ⟨fun i => β ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
    fun hk0 => hβ.1 (lt_of_lt_of_le hk0 hk),
    fun j hj => hβ.2 j (lt_of_lt_of_le hj hk)⟩

private theorem sum_fieldVec_poly_bitplanes {n w : ℕ} (hw : w ≠ 0)
    (c : Fin n → BinaryField w) (P : Fin n → (ZMod 2)[X]) :
    ∑ i : Fin n, Polynomial.C (c i) * (P i).map (algebraMap (ZMod 2) (BinaryField w)) =
      ∑ b : Fin w, Polynomial.C (BinaryField.basis hw b) *
        (∑ i : Fin n, Polynomial.C (bitEquiv.symm (BinaryField.equivBits hw (c i) b)) * P i).map
          (algebraMap (ZMod 2) (BinaryField w)) := by
  let ι := algebraMap (ZMod 2) (BinaryField w)
  have hci : ∀ i : Fin n,
      Polynomial.C (c i) =
        ∑ b : Fin w, Polynomial.C (BinaryField.basis hw b) *
          Polynomial.C (ι (bitEquiv.symm (BinaryField.equivBits hw (c i) b))) := by
    intro i
    conv_lhs =>
      rw [← (BinaryField.equivBits hw).symm_apply_apply (c i), BinaryField.equivBits_symm_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def, map_mul, mul_comm]
  simp_rw [hci, Finset.sum_mul, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring

/-- End-to-end monomial-input Cantor/Gao–Mateer additive FFT `B₂` circuit: converts monomial
coefficients via `fieldVecLiftB2 w (monomialToCantorB2 k)` and evaluates on `ω + span β` via
`subspaceAdditiveFftB2 hw β ω`. -/
noncomputable def cantorAdditiveFftMonomialB2 {w k : ℕ} (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w) :=
  (subspaceAdditiveFftB2 hw β ω).comp (fieldVecLiftB2 w (monomialToCantorB2 k))

/-- **Correctness of `cantorAdditiveFftMonomialB2`:** directly evaluates the standard monomial
polynomial `polyOfFieldVec a = ∑ a_i X^i` at all `2 ^ k` points `subspacePoint β ω u` whenever `β`
is a Cantor basis. -/
theorem eval_cantorAdditiveFftMonomialB2 {w k : ℕ} (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (hβ : IsCantorBasis β) (ω : BinaryField w)
    (a : Fin (2 ^ k) → BinaryField w) (u : Fin (2 ^ k)) :
    decodeFieldVec hw
      ((cantorAdditiveFftMonomialB2 hw β ω).eval fullInterpretation (encodeFieldVec hw a)) u =
      (polyOfFieldVec a).eval (subspacePoint β ω u) := by
  let cBits := (fieldVecLiftB2 w (monomialToCantorB2 k)).eval fullInterpretation
    (encodeFieldVec hw a)
  let c : Fin (2 ^ k) → BinaryField w := decodeFieldVec hw cBits
  have hcBits : encodeFieldVec hw c = cBits := encodeFieldVec_decodeFieldVec hw cBits
  have hpoly :
      ∑ i : Fin (2 ^ k), Polynomial.C (c i) * subspaceBasisPoly β i = polyOfFieldVec a := by
    have h1 : ∑ i : Fin (2 ^ k), Polynomial.C (c i) * subspaceBasisPoly β i =
        ∑ i : Fin (2 ^ k), Polynomial.C (c i) *
          (cantorBasisPoly k i).map (algebraMap (ZMod 2) (BinaryField w)) := by
      refine Finset.sum_congr rfl fun i _ => by rw [hβ.subspaceBasisPoly_eq i]
    have h2 : polyOfFieldVec a =
        ∑ i : Fin (2 ^ k), Polynomial.C (a i) *
          (Polynomial.X ^ i.val : (ZMod 2)[X]).map (algebraMap (ZMod 2) (BinaryField w)) := by
      simp [polyOfFieldVec]
    rw [h1, h2, sum_fieldVec_poly_bitplanes hw c (cantorBasisPoly k),
      sum_fieldVec_poly_bitplanes hw a (fun i => Polynomial.X ^ i.val)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    have hplane : ∀ i : Fin (2 ^ k),
        BinaryField.equivBits hw (c i) b =
          (monomialToCantorB2 k).eval fullInterpretation
            (fun r => BinaryField.equivBits hw (a r) b) i := by
      intro i
      simp only [c, decodeFieldVec, AddEquiv.apply_symm_apply, cBits, eval_fieldVecLiftB2,
        encodeFieldVec, Equiv.symm_apply_apply]
    simp_rw [hplane]
    exact eval_monomialToCantorB2 k (fun r => BinaryField.equivBits hw (a r) b)
  simp only [cantorAdditiveFftMonomialB2, circuit_simps]
  change decodeFieldVec hw
    ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation cBits) u = _
  rw [← hcBits, eval_subspaceAdditiveFftB2 hw β hβ.linearIndependent ω c u, hpoly]

/-- **Gate count of `cantorAdditiveFftMonomialB2`:**
`4 * size ≤ w * (k - 1 + 2 * (w + 1)) * (k * 2 ^ k)`. -/
theorem size_cantorAdditiveFftMonomialB2_le {w k : ℕ} (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    4 * (cantorAdditiveFftMonomialB2 hw β ω).size ≤
      w * (k - 1 + 2 * (w + 1)) * (k * 2 ^ k) := by
  simp only [cantorAdditiveFftMonomialB2, circuit_simps, size_fieldVecLiftB2]
  have h1 := size_monomialToCantorB2 k
  have h2 : 2 * (subspaceAdditiveFftB2 hw β ω).size ≤ w * (w + 1) * (k * 2 ^ k) := by
    have hs := size_subspaceAdditiveFftB2_le hw β ω
    have hpow : 2 * (w * (w + 1) * (k * 2 ^ (k - 1))) = w * (w + 1) * (k * 2 ^ k) := by
      cases k with
      | zero => simp
      | succ k' => simp only [Nat.add_sub_cancel]; ring
    omega
  have hcalc : 4 * (w * (monomialToCantorB2 k).size + (subspaceAdditiveFftB2 hw β ω).size) =
      w * (4 * (monomialToCantorB2 k).size) + 2 * (2 * (subspaceAdditiveFftB2 hw β ω).size) := by
    ring
  rw [hcalc, h1]
  have hrhs : w * (k * (k - 1) * 2 ^ k) + 2 * (w * (w + 1) * (k * 2 ^ k)) =
      w * (k - 1 + 2 * (w + 1)) * (k * 2 ^ k) := by ring
  omega

/-- **Depth bound of `cantorAdditiveFftMonomialB2`:**
`depth ≤ k * (k - 1) + k * (Nat.clog 2 w + 2)`. -/
theorem depth_cantorAdditiveFftMonomialB2_le {w k : ℕ} (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    (cantorAdditiveFftMonomialB2 hw β ω).depth ≤ k * (k - 1) + k * (Nat.clog 2 w + 2) := by
  unfold cantorAdditiveFftMonomialB2
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 := depth_subspaceAdditiveFftB2_le hw β ω
  have h2 := (depth_fieldVecLiftB2_le w (monomialToCantorB2 k)).trans
    (depth_monomialToCantorB2_le k)
  omega

/-- **Pure binary-XOR cost of `cantorAdditiveFftMonomialB2`:** every gate has
`binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_cantorAdditiveFftMonomialB2 {w k : ℕ} (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    (cantorAdditiveFftMonomialB2 hw β ω).program.cost binaryB2Cost =
      (cantorAdditiveFftMonomialB2 hw β ω).size := by
  simp only [cantorAdditiveFftMonomialB2, circuit_simps, cost_binaryB2Cost_fieldVecLiftB2,
    cost_binaryB2Cost_monomialToCantorB2, cost_binaryB2Cost_subspaceAdditiveFftB2,
    size_fieldVecLiftB2]

end Cslib.Circuits.Boolean.SparsePolyShiftFFT
