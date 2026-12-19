/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.Algebra
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.CoreCircuit
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.NLHardness
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.UniformNC

/-!
# Division-Free Berkowitz Determinant in `L`-Uniform `NC²` and `NL`-Hardness

Re-export hub for the four submodules implementing Berkowitz's (1984) division-free determinant
algorithm and `NL`-hardness of integer matrix singularity:

* `BerkowitzDeterminant.Algebra`: algebraic Berkowitz–Samuelson Toeplitz theorem, Leibniz entry
  bounds, two's-complement `ZMod (2 ^ W)` arithmetic, matrix decoders, and determinant languages.
* `BerkowitzDeterminant.CoreCircuit`: typed De Morgan circuit compiler, `berkowitzDetCircuit`,
  `O((log n)²)` depth, exact evaluation, and `Circuit.LinearSpaceCodeOn` certificates.
* `BerkowitzDeterminant.UniformNC`: `L`-uniform `NC²` membership for the six canonical Boolean and
  signed integer determinant languages and `DSPACE((log₂ n)²)` via Borodin's simulation.
* `BerkowitzDeterminant.NLHardness`: layered DAG adjugate cofactor reduction `STCONᶜ ≤_L
  intMatDetZero` and `NL`-hardness of integer matrix singularity.

## References

* [S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*][Berkowitz1984]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/
