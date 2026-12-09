/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `DagParam`, `encDagParam`, `DagRT`, `encDagRT`, `DagY`, `encDagY`,
-- `HpvArgs`, `encHpvArgs`, `HpvWalk`, `encHpvWalk`, `HpvMem`, `encHpvMem`, `HpvState`, and
-- `encHpv` from `Classes.Space.HopcroftPaulValiant` to check their `enc_structure` layouts by
-- `rfl`.
import all CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant

/-!
# Encoding layout tests for `Classes.Space.HopcroftPaulValiant`

Checks by `rfl` that the private `enc_structure` encodings `encDagParam` (for `DagParam`),
`encHpvArgs` (for `HpvArgs`), `encHpvWalk` (for `HpvWalk`), `encHpvMem` (for `HpvMem`), and
`encHpv` (for `HpvState`) agree bit-for-bit with their former right-nested `encProd` tuple
layouts (preserving `hpvEvaluator.encState` bit-for-bit), and that `encDagRT` (for `DagRT`) and
`encDagY` (for `DagY`) expand to their documented right-nested `encProd` private helper layouts
(no public encoded words change).
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Space.HopcroftPaulValiantEnc

open Cslib.Complexity
open Cslib.Pebbling
open Cslib.Reachability
open Turing.MultiTapeTM

example {α : Type} (encP : α ↪ List Bool) (a : α) (pebbles : ℕ) :
    encDagParam α encP ⟨a, pebbles⟩ = encProd encP encNat (a, pebbles) := rfl

example {α : Type} (encP : α ↪ List Bool) (param : DagParam α) (width : ℕ)
    (walk : Walk.State) (tbl : List (ℕ × List Bool)) :
    encDagRT α encP ⟨param, width, walk, tbl⟩ =
      encProd (encDagParam α encP)
        (encProd encUnary (encProd Walk.encState Descending.encTable))
        (param, width, walk, tbl) := rfl

example {α : Type} (encP : α ↪ List Bool) (prev : DagRT α) (nextWalk : Walk.State) :
    encDagY α encP ⟨prev, nextWalk⟩ =
      encProd (encDagRT α encP) Walk.encState (prev, nextWalk) := rfl

example (N b σ q : ℕ) :
    encHpvArgs ⟨N, b, σ, q⟩ =
      encProd encNat (encProd encNat (encProd encNat encNat)) (N, b, σ, q) := rfl

example (cur next : Walk.State) (stepsLeft : ℕ) :
    encHpvWalk ⟨cur, next, stepsLeft⟩ =
      encProd Walk.encState (encProd Walk.encState encNat) (cur, next, stepsLeft) := rfl

example (src : List Bool) (tbl : List (ℕ × List Bool)) (pad : List Bool) :
    encHpvMem ⟨src, tbl, pad⟩ =
      encProd encBits (encProd Descending.encTable encBits) (src, tbl, pad) := rfl

example (args : HpvArgs) (phase : ℕ) (walk : HpvWalk) (mem : HpvMem) :
    encHpv ⟨args, phase, walk, mem⟩ =
      encProd encHpvArgs (encProd encNat (encProd encHpvWalk encHpvMem))
        (args, phase, walk, mem) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.Space.HopcroftPaulValiantEnc
