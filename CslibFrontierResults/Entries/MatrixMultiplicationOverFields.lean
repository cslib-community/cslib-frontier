/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Characteristic

/-! # The exponent of matrix multiplication under field extensions -/

register_result "matrix-multiplication-field-extension" where
  title := "Field extensions preserve the square matrix multiplication exponent"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026MatrixExponentNineFourths, theorem := "omega_extension",
      locator := "OpenAI/math 3344da5999, lean/OAI/LinearAlgebra/MatrixExponent/\
        FieldExtension.lean, lines 126–129" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_eq_of_algebra]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review), corroborating prior independent agent review at f931f201 (PR #10620, \
    https://github.com/cslib-community/cslib-frontier/pull/10620#issuecomment-7366584618), \
    against pinned source https://raw.githubusercontent.com/openai/math/\
    3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/\
    FieldExtension.lean (SHA-256 f05b7214, lines 126–129, theorem omega_extension). Checked \
    omega_eq_of_algebra, omega (nonempty via admissibleExponent_three, bounded below via \
    two_le_of_admissibleExponent), and model comparison in scope."
  scope := "Every field extension, including transcendental extensions and finite base fields. \
    Frontier charges for constant, addition and multiplication gates with formal polynomial \
    outputs. The source permits division by nonzero rational functions and free field constants. \
    A strict square rank saving characterizes the exponent in both models."

register_result "matrix-multiplication-prime-field-specialization" where
  title := "A strict saving in the square matrix multiplication exponent occurs over a prime field"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026MatrixExponentNineFourths, theorem := "prime_specialization",
      locator := "OpenAI/math 3344da5999, lean/OAI/LinearAlgebra/MatrixExponent/\
        PrimeFields.lean, lines 14–20" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.exists_prime_field_of_omega_lt]
  review := .agentReviewed
  reviewNote := "Independent agent codex-prime-fields-review checked prime specialization, the \
    circuit models and the strict rank criterion at 84178bf7. \
    https://github.com/cslib-community/cslib-frontier/pull/10636#issuecomment-7367099301"
  scope := "For every real threshold, a strict saving over any nontrivial commutative ring in \
    Frontier's division-free formal circuit model survives over a finite prime field. The release \
    starts with a field and permits division by nonzero rational functions. Both exponent \
    criteria allow the side length and the prime to depend on the saving."
