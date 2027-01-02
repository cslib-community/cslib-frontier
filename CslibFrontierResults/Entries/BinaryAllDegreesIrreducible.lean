/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinaryIrreducible.AllDegrees

/-! # Deterministic binary irreducibles of any positive degree -/

register_result "binary-all-degrees-irreducible" where
  title := "An exact-degree binary irreducible constructor"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [Cslib.allDegreeModulus_spec]
  corollaries := [Cslib.computableInPolyTime_allDegreeModulus]
  scope := "Binary assembly following Shoup1990, §2 (author manuscript dated 1989-01-31), \
    with the Meyn degree-doubling iteration described in Ugolini2012 (arXiv:1204.6692v2, \
    §1, pp. 1–2) for the factor that is a power of two. For every positive unary degree, \
    one deterministic multitape machine prints the constant-first binary coefficients of \
    an irreducible polynomial of that exact degree in polynomial time. This includes \
    computing the component degrees, constructing and combining their moduli, and printing \
    the answer. At degree zero the output is the unit one, not an irreducible polynomial. \
    This does not claim Shoup's general field scope or operation count."
