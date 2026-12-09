/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings `encFieldCtx`,
-- `encNodePt`, `encLagrangePar`, `encLagrangeDom`, `encLagrangeIn`, `encTermBlockCtx`,
-- `encTermHeader`, `encTermEvalData`, `encTermPoints`, and `encTermIn` in
-- `HardnessEncoding.PolyTime` produce the exact same words as the former nested `encProd` layouts.
import all CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime

/-!
# Encodings of `HardnessEncoding.PolyTime` internal records

Checked equalities confirming that `encFieldCtx`, `encNodePt`, `encLagrangePar`, `encLagrangeDom`,
`encLagrangeIn`, `encTermBlockCtx`, `encTermHeader`, `encTermEvalData`, `encTermPoints`, and
`encTermIn` in `CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime` produce the exact
same encoded words as the former tuple encodings.
-/

open Cslib.BinaryField Cslib.HardnessEncoding Turing.MultiTapeTM

example (tab : List (List (List Bool))) (w : ℕ) :
    encFieldCtx ⟨tab, w⟩ = encProd encTable encUnary (tab, w) := rfl

example (a t : List Bool) :
    encNodePt ⟨a, t⟩ = encProd encBits encBits (a, t) := rfl

example (tab : List (List (List Bool))) (w : ℕ) (a t : List Bool) :
    encLagrangePar ⟨⟨tab, w⟩, ⟨a, t⟩⟩ =
      encProd (encProd encTable encUnary) (encProd encBits encBits) ((tab, w), (a, t)) := rfl

example (tab : List (List (List Bool))) (w : ℕ) (E : List (List Bool)) :
    encLagrangeDom ⟨⟨tab, w⟩, E⟩ =
      encProd (encProd encTable encUnary) (encList encBits) ((tab, w), E) := rfl

example (tab : List (List (List Bool))) (w : ℕ) (E : List (List Bool)) (a t : List Bool) :
    encLagrangeIn ⟨⟨⟨tab, w⟩, E⟩, ⟨a, t⟩⟩ =
      encProd (encProd (encProd encTable encUnary) (encList encBits))
        (encProd encBits encBits) (((tab, w), E), (a, t)) := rfl

example (tab : List (List (List Bool))) (w b : ℕ) :
    encTermBlockCtx ⟨⟨tab, w⟩, b⟩ =
      encProd (encProd encTable encUnary) encUnary ((tab, w), b) := rfl

example (tab : List (List (List Bool))) (w b M : ℕ) :
    encTermHeader ⟨⟨⟨tab, w⟩, b⟩, M⟩ =
      encProd (encProd (encProd encTable encUnary) encUnary) encUnary (((tab, w), b), M) := rfl

example (E xs : List (List Bool)) :
    encTermEvalData ⟨E, xs⟩ = encProd (encList encBits) (encList encBits) (E, xs) := rfl

example (E xs : List (List Bool)) (z : List Bool) :
    encTermPoints ⟨⟨E, xs⟩, z⟩ =
      encProd (encProd (encList encBits) (encList encBits)) encBits ((E, xs), z) := rfl

example (tab : List (List (List Bool))) (w b M : ℕ) (E xs : List (List Bool)) (z : List Bool) :
    encTermIn ⟨⟨⟨⟨tab, w⟩, b⟩, M⟩, ⟨⟨E, xs⟩, z⟩⟩ =
      encProd (encProd (encProd (encProd encTable encUnary) encUnary) encUnary)
        (encProd (encProd (encList encBits) (encList encBits)) encBits)
        ((((tab, w), b), M), ((E, xs), z)) := rfl
