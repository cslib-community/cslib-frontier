/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Smoke tests for `PolyTime.FoldBounds`

Checks `foldlWith_nat_le` and the compound encoding-length helpers on concrete instances.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PolyTimeFoldBounds

open Turing.MultiTapeTM

example : ComputableInPolyTime
    (fun q : List ℕ × ℕ => q.1.foldl (fun acc M => acc % M) q.2)
    (encProd (encList encNat) encNat) encNat :=
  ComputableInPolyTime.foldlWith_nat_le
    (encP := encNat) (encA := encNat) (encL := encList encNat)
    (step := fun _ acc M => acc % M)
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.binary_mod.comp
      (((ComputableInPolyTime.fst _ _).snd').prod (ComputableInPolyTime.snd _ _)))
    (fun _ => le_rfl)
    (fun _ acc M _ hacc => (Nat.mod_le acc M).trans hacc)

example (l : List ℕ) (n b : ℕ) (hlen : l.length ≤ n) (hb : ∀ x ∈ l, x ≤ b) :
    (encList encUnary l).length ≤ n * (2 * b + 1) :=
  length_encList_unary_le hlen hb

example (o : Option ℕ) (b : ℕ) (ho : ∀ a, o = some a → (encNat a).length ≤ b) :
    (encOption encNat o).length ≤ b + 1 :=
  length_encOption_le encNat ho

end CslibFrontierTests.PolyTimeFoldBounds
