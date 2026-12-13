/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Basic
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.RingArithmetic
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Convolution
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.GarnerCRT
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Multiplication

/-!
# Non-Uniform `B₂` Fermat-Ring Negacyclic FFT and `O(w log w log log w)` Multiplication Bounds

This umbrella module re-exports `Synthesis`-based existence and gate-complexity bounds for
fan-in-2 Boolean circuits over `B₂ = Cslib.Circuits.fullSignature 2 Bool`
(`Cslib.Circuits.fullInterpretation (k := 2)`) for arithmetic in Fermat quotient rings
`ℤ / (2 ^ m + 1) ℤ` (`m = 2 ^ μ`), zero-multiplier power-of-2 twiddle shifts, radix-2 negacyclic
Cooley–Tukey transforms, multiplier-free Garner CRT reconstruction, and recursive
Schönhage–Strassen unsigned `w × w → 2w`-bit integer multiplication
(`Cslib.Circuits.Boolean.mulBits w`), strictly improving
`CslibFrontier.Computability.Circuit.Boolean.Karatsuba`'s `O(w ^ (log₂ 3))` bound to
`O(w log₂ w log₂ log₂ w)` unconditionally [SchonhageStrassen1971], [vonZurGathenGerhard2013],
[CooleyTukey1965], [CLRS2009], [KaratsubaOfman1962].

The development is organized into five cohesive submodules:

* `CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Basic`: dyadic stage parameters
  (`FermatStageParams`), sharp Garner coprimality `(2 ^ m + 1) % 2 ^ (k + 2) = 1`, the `m`-bit
  pigeonhole obstruction, canonical `(m + 1)`-bit Fermat residue encodings, and core `B₂`
  word-level synthesis primitives.
* `CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.RingArithmetic`: linear-size
  `B₂` Fermat addition, negation, subtraction, zero-multiplier power-of-2 twiddles, and canonical
  reduction.
* `CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Convolution`: radix-2
  Cooley–Tukey Fermat-ring negacyclic FFT and Kronecker-packed `mod 2 ^ (k + 2)` negacyclic
  convolution via Karatsuba.
* `CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.GarnerCRT`: multiplier-free
  Garner CRT signed-magnitude reconstruction, radix-`2 ^ b` Fermat recombination, and top-bit `-1`
  multiplexing.
* `CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Multiplication`: recursive
  Schönhage–Strassen Fermat multiplier (`exists_b2Circuit_fermatMul`), closed-form
  `O(2 ^ N * N * log₂ N)` and `O(w log₂ w log₂ log₂ w)` gate bounds, and the asymptotic separation
  strictly beating Karatsuba.

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.B2Interp`: canonical full binary basis interpretation.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams.ofExp`: dyadic stage parameters.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatWordMod`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.canonicalFermatBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.canonicalFermatWord`: canonical `(m + 1)`-bit Fermat
  residue encoding.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatAddBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatSubBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatMulPow2Bits`: canonical Fermat-ring operations.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatButterflyGateBudget`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.ssFermatGates`: recursive `B₂` gate-budget
  definitions for Schönhage–Strassen Fermat multiplication.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams.garner_fermat_mod_pow_two_eq_one`:
  `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all `N ≥ 2`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.not_injective_mBitFermat`: `m`-bit pigeonhole
  obstruction for `ZMod (2 ^ m + 1)`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatAdd_on_canonical`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatSub_on_canonical`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatMulPow2_on_canonical`:
  non-uniform existential linear-size `B₂` circuit bounds (via `Synthesis`) for Fermat addition,
  subtraction, and power-of-2 twiddles.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatMul`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.ssFermatGates_le_mul_log`: existential recursive `B₂`
  Fermat multiplier size bound (via `Synthesis`) and `O(2 ^ N * N * log₂ N)` gate-count bound.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_mulBits_nlogn_loglogn`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.complexity_mulBits_b2_le_nlogn_loglogn`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.b2_mulBits_strictly_beats_karatsuba_asymptotically`:
  non-uniform existential `O(w log₂ w log₂ log₂ w)` `B₂` circuit-size upper bounds for `mulBits w`
  strictly beating Karatsuba.

## Implementation notes

Downstream callers importing `CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2`
receive the full public API unchanged, while individual submodules expose minimal public imports so
asymptotic `Real` dependencies (`Log.Base`, `Pow.Real`) are confined to `Multiplication`.

## References

* [A. Schönhage and V. Strassen, *Schnelle Multiplikation großer Zahlen*][SchonhageStrassen1971]
* [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013]
* [J. W. Cooley and J. W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
* [A. A. Karatsuba and Y. Ofman, *Multiplication of Many-Digital Numbers by Automatic
  Computers*][KaratsubaOfman1962]
-/
