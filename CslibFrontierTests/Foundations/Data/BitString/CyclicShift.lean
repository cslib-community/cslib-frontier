/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.BitString.CyclicShift
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Tests for `Cslib.BitString.cyclicShift`
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.BitString.CyclicShift

open Cslib Cslib.BitString

example :
    cyclicShift 0 5 Fin.elim0 = Fin.elim0 ∧
    cyclicShift 4 0 ![true, false, true, false] = ![true, false, true, false] ∧
    cyclicShift 4 1 ![true, false, false, false] = ![false, true, false, false] ∧
    cyclicShift 4 6 ![true, true, false, false] = ![false, false, true, true] :=
  ⟨funext fun i => i.elim0,
    cyclicShift_zero 4 ![true, false, true, false], by decide, by decide⟩

example (x : BitString 5) :
    cyclicShift 5 3 (cyclicShift 5 4 x) = cyclicShift 5 7 x ∧
    cyclicShift 5 2 x ⟨1, by decide⟩ = x ⟨4, by decide⟩ ∧
    cyclicShift 5 2 x ⟨3, by decide⟩ = x ⟨1, by decide⟩ :=
  ⟨cyclicShift_add 5 4 3 x,
    cyclicShift_apply_of_lt (by decide : 2 < 5) x ⟨1, by decide⟩,
    cyclicShift_apply_of_lt (by decide : 2 < 5) x ⟨3, by decide⟩⟩

/-- info: 'Cslib.BitString.cyclicShift_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.cyclicShift_zero

/-- info: 'Cslib.BitString.cyclicShift_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.cyclicShift_add

/-- info: 'Cslib.BitString.cyclicShift_apply_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.cyclicShift_apply_of_lt

end CslibFrontierTests.Foundations.Data.BitString.CyclicShift
