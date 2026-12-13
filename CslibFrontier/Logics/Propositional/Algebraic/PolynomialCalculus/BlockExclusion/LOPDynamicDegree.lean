/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.LowerBounds
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.Primitives
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.UpperBound

/-!
# Exact dynamic `PC`/`PCR` degree on `LOP_n`

Umbrella module re-exporting the condensed linear-ordering principle `CNF.lopCondensed n`,
universal `PC`/`PCR` degree lower bounds, shared degree-3 primitives, and exact-degree
polynomial-size refutations over every nontrivial commutative ring `R`:

* `LOPDynamicDegree.LowerBounds`: degree-bounded `PC` soundness
  (`PC.not_refutableInDegree_of_eval_zero`), `OrderedPair`, `CNF.lopCondensed`, and universal
  `PC`/`PCR` lower bounds (`n - 1 ≤ d` for `n ≥ 4`, `3 ≤ d` at `n = 3`).
* `LOPDynamicDegree.Primitives`: shared embedded edge polynomials (`embEx`, `embT`, `embCyc`,
  `embQ`, `embS3`), prefix sets (`lopPrefixSet`, `lopPrefixA`), and degree-3 proof-extension steps
  reused by `LOP_n` and `E-LOP_n`.
* `LOPDynamicDegree.UpperBound`: simultaneous exact `PCR` degree `n - 1` and polynomial size
  `≤ 3 * n ^ 4` without Boolean axioms (`CNF.lopCondensed_pcr_exact_deg_and_poly_size`),
  single-variable `PC` exact degree (`CNF.lopCondensed_pc_exact_deg`), and unsatisfiability
  (`CNF.not_satisfiable_lopCondensed`).
-/
