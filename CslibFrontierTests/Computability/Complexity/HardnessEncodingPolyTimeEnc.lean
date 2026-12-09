/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layouts of the purely private
-- `encLagrangePar`, `encLagrangeIn`, and `encTermIn` encodings in `HardnessEncoding.PolyTime`.
import all CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime

/-!
# Encodings of `HardnessEncoding.PolyTime` internal records

Checked equalities confirming the right-nested `encProd` layouts of `encLagrangePar`,
`encLagrangeIn`, and `encTermIn` in
`CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime`.
-/

open Cslib.BinaryField Cslib.HardnessEncoding Turing.MultiTapeTM

example (tab : List (List (List Bool))) (w : ℕ) (a t : List Bool) :
    encLagrangePar ⟨tab, w, a, t⟩ =
      encProd encTable (encProd encUnary (encProd encBits encBits)) (tab, w, a, t) :=
  rfl

example (tab : List (List (List Bool))) (w : ℕ) (E : List (List Bool)) (a t : List Bool) :
    encLagrangeIn ⟨tab, w, E, a, t⟩ =
      encProd encTable (encProd encUnary (encProd (encList encBits) (encProd encBits encBits)))
        (tab, w, E, a, t) :=
  rfl

example (tab : List (List (List Bool))) (w b M : ℕ) (E xs : List (List Bool)) (z : List Bool) :
    encTermIn ⟨tab, w, b, M, E, xs, z⟩ =
      encProd encTable
        (encProd encUnary
          (encProd encUnary
            (encProd encUnary
              (encProd (encList encBits) (encProd (encList encBits) encBits)))))
        (tab, w, b, M, E, xs, z) :=
  rfl
