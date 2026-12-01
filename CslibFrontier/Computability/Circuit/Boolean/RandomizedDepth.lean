/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace

/-!
# Randomized polylogarithmic-depth circuits

This module provides definitions only (together with the forgetful inclusion
`logspaceUniformRNCLevel_subset_nonuniformRNCLevel`).

The `RNC` circuits at input length `n` receive the input bits followed by independent fair
random bits. Members are accepted on at least half of the random strings and nonmembers
are rejected on every random string. Uniformity means that a deterministic logspace
transducer takes unary `n` and outputs the complete encoded circuit, which already forces both
the random-bit count and the circuit size to be polynomially bounded. These are the
one-sided error convention of the [Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:R#rnc)
and the logspace circuit generator convention in [Cook, §2]
(https://www.cs.utoronto.ca/~sacook/homepage/taxonomy.pdf).

The `i = 1` logarithmic-depth level uses logspace uniformity; Cook's extended-connection
uniformity at level one requires a separate definition. The `NonuniformRNC` levels drop the
generator constraint altogether.

## Main definitions

* `LogspaceUniformRNCLevel`: logspace-uniform one-sided randomized depth levels.
* `RNC`: logspace-uniform one-sided randomized polynomial-size polylogarithmic-depth circuits.
* `NonuniformRNCLevel`: one-sided error at fixed polylogarithmic depth.
* `NonuniformRNC`: the union of the nonuniform levels.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- At length `n`, the circuit rejects all nonmembers and accepts each member on
at least half of the strings on its `r` random inputs. -/
@[expose] def HasOneSidedError {n r : ℕ} (C : Circuit signature (n + r) 1)
    (L : Language Bool) : Prop :=
  ∀ x : Fin n → Bool,
    let accepts (coins : Fin r → Bool) := C.eval interpretation (Fin.append x coins) 0
    (L.slice n x = true → 2 ^ r ≤ 2 * (Finset.univ.filter fun coins => accepts coins = true).card) ∧
    (L.slice n x = false → ∀ coins, accepts coins = false)

/-- Languages decided by logspace-uniform one-sided randomized circuits of depth
`O((log n) ^ i)`. The generator outputs the total input count and the circuit; its logarithmic
workspace already bounds both the number of random inputs and the circuit size polynomially. -/
@[expose] def LogspaceUniformRNCLevel (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (c : ℕ) (r : ℕ → ℕ) (C : ∀ n, Circuit signature (n + r n) 1),
    ComputableInLogSpace (fun n => (⟨n + r n, C n⟩ : Σ k, Circuit signature k 1))
      encUnary (encCircuit 1) ∧
    ∀ n, (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i ∧ HasOneSidedError (C n) L}

/-- The union of the logspace-uniform one-sided randomized depth levels. -/
@[expose] def RNC : Set (Language Bool) := ⋃ i, LogspaceUniformRNCLevel i

/-- Languages decided by a nonuniform family of polynomial-size, bounded-fan-in circuits
of depth `O((log n) ^ i)`. Members are accepted on at least half of the random strings.
Nonmembers are rejected on every random string. -/
@[expose] def NonuniformRNCLevel (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (c : ℕ) (s r : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded r ∧
    ∀ n, ∃ C : Circuit signature (n + r n) 1,
      C.depth ≤ c * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n ∧ HasOneSidedError C L}

/-- Forgetting the circuit generator preserves the depth and error bounds and yields polynomial
bounds on the circuit size and random-bit count from the logspace generator's output length. -/
theorem logspaceUniformRNCLevel_subset_nonuniformRNCLevel (i : ℕ) :
    LogspaceUniformRNCLevel i ⊆ NonuniformRNCLevel i := by
  rintro L ⟨c, r, C, hgen, hC⟩
  obtain ⟨k, d, hlen⟩ := hgen.polyBounded_length.exists_le
  have hlen' : PolynomiallyBounded fun n =>
      (encCircuit 1 (⟨n + r n, C n⟩ : Σ m, Circuit signature m 1)).length :=
    PolynomiallyBounded.of_forall_le k d fun n => by
      simpa only [encUnary_apply, List.length_replicate] using hlen n
  have hs : PolynomiallyBounded fun n => (C n).size :=
    hlen'.mono_of_le fun n =>
      Circuit.size_le_length_encCircuit (σ := signature) Boolean.encOp ⟨n + r n, C n⟩
  have hr : PolynomiallyBounded r :=
    hlen'.mono_of_le fun n =>
      (Nat.le_add_left (r n) n).trans (le_length_encCircuit ⟨n + r n, C n⟩)
  exact ⟨c, fun n => (C n).size, r, hs, hr, fun n => ⟨C n, (hC n).1, le_rfl, (hC n).2⟩⟩

/-- The languages in some randomized polylogarithmic-depth level. -/
@[expose] def NonuniformRNC : Set (Language Bool) := ⋃ i, NonuniformRNCLevel i

end Cslib.Circuits.Boolean
