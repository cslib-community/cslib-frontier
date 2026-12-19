/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Simplification attribute for the Kelley–Meka / Bloom–Sisask Roth proof

Registers the domain simplification attribute `km_simps` used across the submodules of
`CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth`.
-/

public meta section

/-- Domain simplification set for averages, Bohr dilations, indicators, and Fourier normal forms
in the Kelley–Meka / Bloom–Sisask Roth proof. -/
register_simp_attr km_simps

end
