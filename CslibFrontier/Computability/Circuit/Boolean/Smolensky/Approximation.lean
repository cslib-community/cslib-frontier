/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PolyApprox
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Gates

/-!
# Smolensky's approximation of circuits

A circuit of the AC⁰[p] basis of depth `d` agrees with a function of degree at most
`((p - 1) ℓ) ^ d` over any commutative ring `R` of characteristic `p`, such as `ZMod p` or a
finite field of order `p ^ k`, on all but `size · 2 ^ n / 2 ^ ℓ` inputs
(`exists_lowDegree_approx`) [Razborov1987], [Smolensky1987].

Using the shared pair-evaluation framework of
`CslibFrontier.Computability.Circuit.Boolean.PolyApprox` (`approxPairInterpretation`,
`card_snd_trace_approxPair_ne_mul_le`, `snd_trace_approxPair_mem_lowDegree`), we instantiate the
AC⁰[p] basis with the approximators of `exists_gate_approx` (`pairInterpretation`), which multiply
degrees by `(p - 1) ℓ` per level of depth and err on at most `2 ^ n / 2 ^ ℓ` inputs each.

## Main definitions

* `Cslib.Circuits.Boolean.Smolensky.gateApprox`: the gate approximator chosen for an operation.
* `Cslib.Circuits.Boolean.Smolensky.pairInterpretation`: the interpretation on pairs for the
  AC⁰[p] basis and these approximators.

## Main results

* `Cslib.Circuits.Boolean.Smolensky.snd_trace_pair_mem`: degree bound `((p - 1) ℓ) ^ depth` for
  each wire approximant.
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

variable {R : Type*} [CommRing R] {p : ℕ} {n ℓ : ℕ} [DecidableEq R] [Fact p.Prime] [CharP R p]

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
      lowDegree R (Fin n) (((p - 1) * ℓ) ^ P.wireDepths w) :=
  snd_trace_approxPair_mem_lowDegree _ _ (fun op u => (gateApprox_spec R p hℓ op u).1) P w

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
