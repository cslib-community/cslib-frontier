/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder

/-!
# Uniform multiples of a generator in a group of prime order

Let `q` be prime and let `G` be a `ZMod q`-module with `q` elements, that is, a group of prime
order `q` written additively. For `g ≠ 0` the map `c ↦ c • g` is a bijection `ZMod q → G`
(`ZMod.smul_left_bijective_of_card_eq`), so `c • g` for uniform `c : ZMod q` is uniform on `G`,
and so is its translate `a + c • g` by any fixed `a : G`.

These are the facts behind "a random power of a generator is a random group element" and behind
one-time masking by `c • g` in discrete-logarithm-based schemes.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_smul_of_card_eq`: `c • g` for uniform `c` is
  uniform on `G`.
* `Cslib.Probability.PMF.uniformOfFintype_map_add_smul_of_card_eq`: `a + c • g` for uniform `c`
  is uniform on `G`.
-/

public section

namespace Cslib.Probability.PMF

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [Fintype G]

/-- In a `ZMod q`-module `G` with `q` elements, `q` prime, and for `g ≠ 0`, the element `c • g`
for uniform `c : ZMod q` is uniform on `G`. -/
theorem uniformOfFintype_map_smul_of_card_eq (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun c => c • g) = PMF.uniformOfFintype G :=
  uniformOfFintype_map_equiv (Equiv.ofBijective _ (ZMod.smul_left_bijective_of_card_eq hcard hg))

/-- In a `ZMod q`-module `G` with `q` elements, `q` prime, and for `g ≠ 0`, the element
`a + c • g` for uniform `c : ZMod q` is uniform on `G`, for every fixed `a : G`. -/
theorem uniformOfFintype_map_add_smul_of_card_eq (hcard : Fintype.card G = q) {g : G}
    (hg : g ≠ 0) (a : G) :
    (PMF.uniformOfFintype (ZMod q)).map (fun c => a + c • g) = PMF.uniformOfFintype G :=
  uniformOfFintype_map_equiv
    ((Equiv.ofBijective _ (ZMod.smul_left_bijective_of_card_eq hcard hg)).trans (Equiv.addLeft a))

end Cslib.Probability.PMF
