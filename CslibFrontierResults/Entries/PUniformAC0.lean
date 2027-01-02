/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.PUniformAC0

/-!
# Collected results: polynomial-time uniform AC⁰

The printer gets only the number of variables, not their values.
-/

register_result "p-uniform-ac0" where
  title := "Polynomial-time uniform AC⁰ with negations at the inputs"
  topic := "circuit complexity"
  sources := [
    { paper := Vadhan2012,
      theorem := "Definition 7.26",
      locator := "Published PDF, §7.4.3, printed p. 236 / PDF p. 239" }
  ]
  theorems := [Cslib.Circuits.Boolean.mem_PUniformAC0_iff_literals]
  scope := "Deterministic AC⁰ on bit languages. One polynomial-time multitape machine prints \
    each circuit from the length in unary. Variables, negated variables and both constants are \
    free inputs. AND and OR have positive, unbounded fan-in; size counts computation gates and \
    depth counts edges to the output. The bound n^c holds at every length. Equivalence with \
    internal NOT and nullary gates is a direct argument, with up to twice the gates going to \
    literals. No unchanged-size claim from footnote 3 and no randomized class."
