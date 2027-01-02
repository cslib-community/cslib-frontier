/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import AsmCanary

/-!
# Zero-Axiom Guard for `AsmCanary`

Asserts via `#guard_msgs` that all three theorems in `AsmCanary` depend on no axioms, while keeping
`lake build --wfail --iofail` silent on success.
-/

/-- info: 'AsmCanary.addU64Leaf_correct' does not depend on any axioms -/
#guard_msgs in
#print axioms AsmCanary.addU64Leaf_correct

/-- info: 'AsmCanary.addU64Leaf_toNat' does not depend on any axioms -/
#guard_msgs in
#print axioms AsmCanary.addU64Leaf_toNat

/-- info: 'AsmCanary.addU64Leaf_preserves_args' does not depend on any axioms -/
#guard_msgs in
#print axioms AsmCanary.addU64Leaf_preserves_args
