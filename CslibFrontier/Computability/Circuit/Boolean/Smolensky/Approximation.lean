/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Gates
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Pointwise

/-!
# Smolensky's approximation of circuits

A circuit of the AC⁰[p] basis of depth `d` agrees with a function of degree at most
`((p - 1) ℓ) ^ d` over any commutative ring `R` of characteristic `p`, such as `ZMod p` or a
finite field of order `p ^ k`, on all but `size · 2 ^ n / 2 ^ ℓ` inputs
(`exists_lowDegree_approx`) [Razborov1987], [Smolensky1987].

The circuit is evaluated on pairs: the true function computed by a wire, and its approximant. This
evaluation works over any signature, with an approximator of each operation chosen according to the
true functions of its arguments (`approxPairInterpretation`). The approximants are exact at every
input where no gate approximator errs on its true arguments, so if each errs on at most
`2 ^ n / M` inputs, they err on at most `g · 2 ^ n / M` inputs in a program with `g` gates
(`card_snd_trace_approxPair_ne_mul_le`). For the AC⁰[p] basis the approximators are those of
`exists_gate_approx` (`pairInterpretation`), which multiply degrees by `(p - 1) ℓ` per level of
depth and err on at most `2 ^ n / 2 ^ ℓ` inputs each.

## Main definitions

* `Cslib.Circuits.Boolean.Smolensky.inputPair`: the inputs as pairs of a bit and its value in `R`.
* `Cslib.Circuits.Boolean.Smolensky.approxPairInterpretation`: the interpretation on pairs of a
  true function and an approximant, for given gate approximators.
* `Cslib.Circuits.Boolean.Smolensky.gateApprox`: the gate approximator chosen for an operation.
* `Cslib.Circuits.Boolean.Smolensky.pairInterpretation`: the interpretation on pairs for the
  AC⁰[p] basis and these approximators.

## Main results

* `Cslib.Circuits.Boolean.Smolensky.card_snd_trace_approxPair_ne_mul_le`: the union bound over the
  errors of the gate approximators.
* `Cslib.Circuits.Boolean.Smolensky.exists_lowDegree_approx`: Smolensky's approximation theorem.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset BitString

variable {R : Type*} [CommRing R] {p : ℕ} {n ℓ : ℕ}

/-- The inputs as pairs: the input bit and its value in `R`. -/
def inputPair (i : Fin n) : (BitString n → Bool) × (BitString n → R) :=
  (fun x => x i, fun x => bitVal R (x i))

section Pair

variable {σ : Signature} {g : ℕ}

omit [CommRing R] in
/-- The interpretation on pairs of a true function and an approximant: an operation applies `I` to
the true functions of its arguments, and the approximator `A op`, chosen according to these true
functions, to their approximants. -/
def approxPairInterpretation (I : Interpretation σ Bool)
    (A : ∀ op : σ.Op, (BitString n → Fin (σ.Arity op) → Bool) → (Fin (σ.Arity op) → R) → R) :
    Interpretation σ ((BitString n → Bool) × (BitString n → R)) :=
  fun op args => (fun x => I op fun a => (args a).1 x,
    fun x => A op (fun x a => (args a).1 x) fun a => (args a).2 x)

/-- **Errors of the approximants**: if the approximator of each operation errs on its true arguments
on at most `2 ^ n / M` inputs, then the approximant of a wire of a program with `g` gates differs
from the function computed by the wire on at most `g · 2 ^ n / M` inputs. -/
theorem card_snd_trace_approxPair_ne_mul_le [DecidableEq R] (I : Interpretation σ Bool)
    (A : ∀ op : σ.Op, (BitString n → Fin (σ.Arity op) → Bool) → (Fin (σ.Arity op) → R) → R)
    {M : ℕ} (hA : ∀ op u, #{x | A op u (fun a => bitVal R (u x a)) ≠ bitVal R (I op (u x))} * M ≤
      2 ^ n)
    (P : Program σ n g) (w : Wire n g) :
    #{x | (P.trace (approxPairInterpretation I A) inputPair w).2 x ≠ bitVal R (P.trace I x w)} *
      M ≤ g * 2 ^ n := by
  classical
  let tr := P.trace (approxPairInterpretation I A) inputPair
  -- the first components form a homomorphism to the pointwise lift of `I`
  have hfst (w : Wire n g) (x : BitString n) : (tr w).1 x = P.trace I x w := by
    let h : Homomorphism (approxPairInterpretation I A) (I.pointwise (BitString n)) :=
      ⟨Prod.fst, fun _ _ => rfl⟩
    exact (congrFun (congrFun (P.map_trace h inputPair) w) x).trans
      (P.trace_pointwise_apply _ _ w x)
  -- the true arguments of gate `k`, and the inputs on which its approximator errs on them
  let u (k : Fin g) : BitString n → Fin (σ.Arity (P.lines k).op) → Bool :=
    fun x a => (tr ((P.lines k).wires a)).1 x
  let E (k : Fin g) : Finset (BitString n) :=
    {x | A (P.lines k).op (u k) (fun a => bitVal R (u k x a)) ≠
      bitVal R (I (P.lines k).op (u k x))}
  have hexact (x : BitString n) (hx : ∀ k, x ∉ E k) (w : Wire n g) :
      (tr w).2 x = bitVal R ((tr w).1 x) := by
    refine P.wire_induction (P := fun w => (tr w).2 x = bitVal R ((tr w).1 x)) (fun _ => rfl)
      (fun k ih => ?_) w
    have h := hx k
    simp only [E, mem_filter, mem_univ, true_and, not_not] at h
    simp only [tr, P.trace_gate]
    exact (congrArg (A (P.lines k).op (u k)) (funext ih)).trans h
  have hsub : ({x | (tr w).2 x ≠ bitVal R (P.trace I x w)} : Finset _) ⊆ univ.biUnion E :=
    fun x hx => by
      by_contra hno
      exact (mem_filter.1 hx).2
        ((hexact x (by simpa using hno) w).trans (congrArg (bitVal R) (hfst w x)))
  calc _ ≤ #(univ.biUnion E) * M := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ k, #(E k)) * M := Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ _k : Fin g, 2 ^ n := by
        rw [sum_mul]
        exact sum_le_sum fun _ _ => hA _ _
    _ = g * 2 ^ n := by simp

end Pair

variable [DecidableEq R] [Fact p.Prime] [CharP R p]

variable (R p) in
/-- The gate approximator chosen by `exists_gate_approx` for an operation whose arguments depend on
the input as `u`. -/
noncomputable def gateApprox (hℓ : 1 ≤ ℓ) (op : Unbounded.extSignature.Op)
    (u : BitString n → Fin (Unbounded.extSignature.Arity op) → Bool) :
    (Fin (Unbounded.extSignature.Arity op) → R) → R :=
  Classical.choose (exists_gate_approx (R := R) (p := p) hℓ op u)

variable (R p) in
private theorem gateApprox_spec (hℓ : 1 ≤ ℓ) (op : Unbounded.extSignature.Op)
    (u : BitString n → Fin (Unbounded.extSignature.Arity op) → Bool) :
    (∀ (D : ℕ) (v : Fin (Unbounded.extSignature.Arity op) → BitString n → R),
      (∀ k, v k ∈ lowDegree R (Fin n) D) →
        (fun x => gateApprox R p hℓ op u fun k => v k x) ∈
          lowDegree R (Fin n) ((p - 1) * ℓ * D)) ∧
      #(univ.filter fun x => gateApprox R p hℓ op u (fun k => bitVal R (u x k)) ≠
          bitVal R (Unbounded.extInterpretation (modGate p) op (u x))) * 2 ^ ℓ ≤ 2 ^ n :=
  Classical.choose_spec (exists_gate_approx (R := R) (p := p) hℓ op u)

variable (R p) in
/-- The interpretation on pairs of a true function and its approximant. -/
noncomputable def pairInterpretation (hℓ : 1 ≤ ℓ) :
    Interpretation Unbounded.extSignature ((BitString n → Bool) × (BitString n → R)) :=
  approxPairInterpretation (Unbounded.extInterpretation (modGate p)) (gateApprox R p hℓ)

variable {g : ℕ} (hℓ : 1 ≤ ℓ) (P : Program Unbounded.extSignature n g)

/-- **Degrees of the approximants**: at most `((p - 1) ℓ) ^ depth`. -/
theorem snd_trace_pair_mem (w : Wire n g) :
    (P.trace (pairInterpretation R p hℓ) inputPair w).2 ∈
      lowDegree R (Fin n) (((p - 1) * ℓ) ^ P.wireDepths w) := by
  have hp := (Fact.out : p.Prime).two_le
  have hbase : 1 ≤ (p - 1) * ℓ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  refine P.wire_induction (P := fun w => (P.trace (pairInterpretation R p hℓ) inputPair w).2 ∈
    lowDegree R (Fin n) (((p - 1) * ℓ) ^ P.wireDepths w)) (fun i => ?_) (fun k ih => ?_) w
  · simp only [Program.wireDepths_input, pow_zero]
    exact bitVal_mem_lowDegree i
  · rw [Program.trace_gate, Program.wireDepths_gateWire]
    have hpos := P.depths_pos k
    have hdeg := (gateApprox_spec R p hℓ (P.lines k).op (fun x a =>
      (P.trace (pairInterpretation R p hℓ) inputPair ((P.lines k).wires a)).1 x)).1
      (((p - 1) * ℓ) ^ (P.depths k - 1)) _ fun a => lowDegree_mono
        (Nat.pow_le_pow_right hbase (by have := P.wireDepths_lines_lt k a; omega)) (ih a)
    rw [show P.depths k = (P.depths k - 1) + 1 by omega, pow_succ']
    exact hdeg

/-- **Smolensky's approximation theorem.** A circuit of the AC⁰[p] basis of depth `d` agrees with a
function of degree at most `((p - 1) ℓ) ^ d` over a commutative ring `R` of characteristic `p` on
all but `size · 2 ^ n / 2 ^ ℓ` inputs, for every `ℓ ≥ 1`. -/
theorem exists_lowDegree_approx (hℓ : 1 ≤ ℓ) (C : Circuit Unbounded.extSignature n 1) :
    ∃ Q ∈ lowDegree R (Fin n) (((p - 1) * ℓ) ^ C.depth),
      #(univ.filter fun x =>
        Q x ≠ bitVal R (C.eval (Unbounded.extInterpretation (modGate p)) x 0)) *
        2 ^ ℓ ≤ C.size * 2 ^ n := by
  have hp := (Fact.out : p.Prime).two_le
  have hbase : 1 ≤ (p - 1) * ℓ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  exact ⟨(C.program.trace (pairInterpretation R p hℓ) inputPair (C.outputs 0)).2,
    lowDegree_mono (Nat.pow_le_pow_right hbase (C.outputDepths_le_depth 0))
      (snd_trace_pair_mem hℓ C.program _),
    card_snd_trace_approxPair_ne_mul_le _ _ (fun op u => (gateApprox_spec R p hℓ op u).2)
      C.program _⟩

end Cslib.Circuits.Boolean.Smolensky
