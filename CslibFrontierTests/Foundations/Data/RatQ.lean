/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.Data.RatQ)

import CslibFrontier.Foundations.Data.RatQ
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Strict-module client tests for `Cslib.RatQ`

Exercises the public API of `Cslib.RatQ` under ordinary `import` (without `import all`):
1. Computable evaluation of unreduced arithmetic, `mkRed`/`reduce` `gcd` reduction
   (`mkRed (-6) 4 = ⟨-3, 2, _⟩`, `mkRed 0 5 = ⟨0, 1, _⟩`), `invPos`, `divNat`, `finSum`, and
   `listSum`.
2. Exact round-trips with Mathlib's `ℚ` (`toRat_ofRat`, `toRat_mkRed`, `toRat_reduce`),
   reflection equivalences (`eqv_iff_toRat_eq`, `le_iff_toRat_le`, `lt_iff_toRat_lt`), and
   `abs_add_le` / `finSum_cauchy_schwarz`.
3. Standard-axiom guards (`#print axioms`).
-/

namespace CslibFrontierTests.Foundations.Data.RatQTests

open Cslib

-- Unreduced arithmetic preserves exact denominators while `mkRed` and `reduce` divide out `gcd`.
example :
    (RatQ.add ⟨1, 2, by decide⟩ ⟨1, 4, by decide⟩) = ⟨6, 8, by decide⟩ ∧
    (RatQ.mkRed (-6) 4 (by decide)) = ⟨-3, 2, by decide⟩ ∧
    (RatQ.mkRed 0 5 (by decide)) = ⟨0, 1, by decide⟩ ∧
    (RatQ.reduce ⟨6, 8, by decide⟩) = ⟨3, 4, by decide⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Decidable cross-multiplied relations and `invPos` / `divNat` evaluation.
example :
    RatQ.eqv (RatQ.add ⟨1, 2, by decide⟩ ⟨1, 3, by decide⟩) ⟨5, 6, by decide⟩ ∧
    RatQ.eqv (RatQ.mul ⟨3, 5, by decide⟩ (RatQ.invPos ⟨3, 5, by decide⟩ (by decide))) RatQ.one ∧
    RatQ.eqv (RatQ.divNat ⟨6, 5, by decide⟩ 3 (by decide)) ⟨2, 5, by decide⟩ ∧
    RatQ.le (RatQ.abs (RatQ.add ⟨-1, 2, by decide⟩ ⟨1, 3, by decide⟩))
      (RatQ.add (RatQ.abs ⟨-1, 2, by decide⟩) (RatQ.abs ⟨1, 3, by decide⟩)) ∧
    RatQ.lt (RatQ.ofNatDiv 2 3 (by decide)) (RatQ.ofNatDiv 3 4 (by decide)) := by
  decide

-- Exact `toRat` / `ofRat` round-trip and semantic reflection with `ℚ`.
example (q : ℚ) : (RatQ.ofRat q).toRat = q :=
  RatQ.toRat_ofRat q

example :
    (RatQ.mkRed (-6) 4 (by decide)).toRat = (-3 : ℚ) / 2 ∧
    (RatQ.reduce ⟨6, 8, by decide⟩).toRat = (3 : ℚ) / 4 ∧
    (RatQ.mkRed (-6) 4 (by decide)).num.natAbs.Coprime (RatQ.mkRed (-6) 4 (by decide)).den :=
  ⟨by simp; norm_num, by rw [RatQ.toRat_reduce]; simp [RatQ.toRat]; norm_num,
    RatQ.mkRed_coprime (-6) 4 (by decide)⟩

example (x y : RatQ) :
    (RatQ.eqv x y ↔ x.toRat = y.toRat) ∧
    (RatQ.le x y ↔ x.toRat ≤ y.toRat) ∧
    (RatQ.lt x y ↔ x.toRat < y.toRat) :=
  ⟨RatQ.eqv_iff_toRat_eq x y, RatQ.le_iff_toRat_le x y, RatQ.lt_iff_toRat_lt x y⟩

example (x y : RatQ) :
    RatQ.le (RatQ.abs (RatQ.add x y)) (RatQ.add (RatQ.abs x) (RatQ.abs y)) :=
  RatQ.abs_add_le x y

example (a b : RatQ) (h : RatQ.le (RatQ.mul a a) (RatQ.mul b b)) (hb : RatQ.le RatQ.zero b) :
    RatQ.le (RatQ.abs a) b :=
  RatQ.abs_le_of_sq_le_sq h hb

example :
    RatQ.eqv (RatQ.finSum 3 (fun i => RatQ.ofNatDiv (i.val + 1) 6 (by decide))) RatQ.one ∧
    RatQ.eqv (RatQ.listSum (fun n : ℕ => RatQ.ofNatDiv n 6 (by decide)) [1, 2, 3]) RatQ.one := by
  decide

/--
info: 'Cslib.RatQ.eqv_iff_toRat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RatQ.eqv_iff_toRat_eq

/--
info: 'Cslib.RatQ.mkRed_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RatQ.mkRed_coprime

/--
info: 'Cslib.RatQ.finSum_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RatQ.finSum_cauchy_schwarz

end CslibFrontierTests.Foundations.Data.RatQTests
