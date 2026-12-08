/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Conditional concrete reduction transfer steps for Multi-DDH (I)

This module wraps the unconditional quantitative single-secret (`n = 1`) and two-parameter
`(n, m)` Multi-DDH (I) reductions in
`CslibFrontier/Crypto/Computational/DiffieHellman/MultiDDH.lean`
(`PrimeOrderGroupFamily.advantage_singleSecretMultiDDHGame_le` and
`PrimeOrderGroupFamily.advantage_multiDDHGame_le`) as `Game.IndistinguishableWithin` transfer
steps for arbitrary caller-supplied resource predicates.

All theorems in this file are **conditional reduction step helpers** (`…_of_reduction`) carrying a
caller hypothesis `hMap` that maps the Multi-DDH adversary class into the DDH distinguisher class
on the constructed reduction (`singleSecretMultiDDHToDDHDistinguisher` or
`multiDDHToDDHDistinguisher`); they are **not** standalone concrete computational security
endpoints (`#5293`). Because `Game.IndistinguishableWithin` quantifies over a fresh distinguisher
at each security parameter `n` and budget `r`, any computational instantiation of `WithinDDH`,
`WithinSingle`, or `WithinMulti` must bound encoded machine description size (not merely halting
step counts, `#5285`). Uniform strict-PPT asymptotic security (`DDH.singleSecretMultiDDH` and
`DDH.multiDDH`) is already proved directly in `MultiDDH.lean`.

## Main results

* `PrimeOrderGroupFamily.DDH.singleSecretMultiDDH_indistinguishableWithin_of_reduction`:
  conditional `Game.IndistinguishableWithin` transfer step from DDH to single-secret Multi-DDH (I)
  with additive inverse-order and `(4 * count n) / 2 ^ n` exponent-sampling error.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.multiDDH_indistinguishableWithin_of_reduction`:
  conditional `Game.IndistinguishableWithin` transfer step from DDH to two-parameter `(n, m)`
  Multi-DDH (I) with additive inverse-order and
  `(2 * secretCount n * (1 + 2 * pairCount n)) / 2 ^ n` exponent-sampling error.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11, Exercises 10.8, 10.9, and 10.11 (pp. 425–426), for
  the underlying Multi-DDH (I) experiments and random self-reduction.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Game
open scoped ENNReal NNReal

/-- Conditional reduction step helper for single-secret (`n = 1`) Multi-DDH (I) (a step after
[BonehShoup2023], Section 10.11, Exercise 10.11, p. 426), **not** a standalone concrete
computational security endpoint (`#5293`): transfers a caller-supplied `(WithinDDH, ε_ddh)` bound
on `ddhRealGame` vs. `ddhRandomGame` across `singleSecretMultiDDHToDDHDistinguisher`, assuming
`hMap` maps `WithinSingle` into `WithinDDH`. Any computational instantiation of `WithinSingle` and
`WithinDDH` must bound encoded machine description size (`#5285`). -/
theorem DDH.singleSecretMultiDDH_indistinguishableWithin_of_reduction
    {SingleRes DDHRes : Type*} {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {count : ℕ → ℕ}
    {WithinSingle : ℕ → SingleRes → F.SingleSecretMultiDDHDistinguisher → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {mapRes : ℕ → SingleRes → DDHRes} {ε_ddh : ℕ → DDHRes → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH ε_ddh)
    (hMap : ∀ n r D, WithinSingle n r D →
      WithinDDH n (mapRes n r) (F.singleSecretMultiDDHToDDHDistinguisher count D)) :
    IndistinguishableWithin
      (F.singleSecretMultiDDHRealGame setup count)
      (F.singleSecretMultiDDHRandomGame setup count)
      WithinSingle
      (fun n r =>
        ε_ddh n (mapRes n r) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (4 * count n : ℝ≥0) / 2 ^ n) := by
  intro n r D hD
  refine (F.advantage_singleSecretMultiDDHGame_le setup count D n).trans ?_
  have h := hDDH n (mapRes n r) (F.singleSecretMultiDDHToDDHDistinguisher count D) (hMap n r D hD)
  exact add_le_add (add_le_add h le_rfl) le_rfl

/-- Conditional reduction step helper for two-parameter `(n, m)` Multi-DDH (I) (a step after
[BonehShoup2023], Section 10.11, Exercise 10.11, p. 426), **not** a standalone concrete
computational security endpoint (`#5293`): transfers a caller-supplied `(WithinDDH, ε_ddh)` bound
on `ddhRealGame` vs. `ddhRandomGame` across `multiDDHToDDHDistinguisher`, assuming `hMap` maps
`WithinMulti` into `WithinDDH`. Any computational instantiation of `WithinMulti` and `WithinDDH`
must bound encoded machine description size (`#5285`). -/
theorem DDH.multiDDH_indistinguishableWithin_of_reduction
    {MultiRes DDHRes : Type*} {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {secretCount pairCount : ℕ → ℕ}
    {WithinMulti : ℕ → MultiRes → F.MultiDDHDistinguisher → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {mapRes : ℕ → MultiRes → DDHRes} {ε_ddh : ℕ → DDHRes → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH ε_ddh)
    (hMap : ∀ n r D, WithinMulti n r D →
      WithinDDH n (mapRes n r) (F.multiDDHToDDHDistinguisher secretCount pairCount D)) :
    IndistinguishableWithin
      (F.multiDDHRealGame setup secretCount pairCount)
      (F.multiDDHRandomGame setup secretCount pairCount)
      WithinMulti
      (fun n r =>
        ε_ddh n (mapRes n r) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (2 * secretCount n * (1 + 2 * pairCount n) : ℝ≥0) / 2 ^ n) := by
  intro n r D hD
  refine (F.advantage_multiDDHGame_le setup secretCount pairCount D n).trans ?_
  have h := hDDH n (mapRes n r)
    (F.multiDDHToDDHDistinguisher secretCount pairCount D) (hMap n r D hD)
  exact add_le_add (add_le_add h le_rfl) le_rfl

end Cslib.Crypto.PrimeOrderGroupFamily
