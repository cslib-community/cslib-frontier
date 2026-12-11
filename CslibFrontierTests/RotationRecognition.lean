/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests of the finite recognition compiler)

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.CSPCorrectness

/-! Small kernel-checked examples of frozen queries, ordered incidence recovery and malformed
inputs, alongside a client of the recovery completeness theorem. -/

set_option linter.privateModule false

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationRecognition
open Cslib.Logic.PL

private def body (scopes : List (List ℕ)) : CSP Bool ℕ := scopes.map fun scope => ⟨true, scope⟩

example : query (ofCSP (body [])) = true := by decide +kernel
example : query (ofCSP (body [[]])) = true := by decide +kernel
example : recoverCSP (body []) = some ⟨[]⟩ := rfl
example : recoverCSP (body [[]]) = some ⟨[]⟩ := rfl
-- Nonempty success witnesses rule out an always-failing candidate search.
example : (recoverCSP (body [[0]])).isSome = true := by decide +kernel
example : (recoverCSP (body [[], []])).isSome = true := by decide +kernel

-- The recovered rotation follows both copies of a repeated variable and admits an empty scope.
example : ∃ r : RotationSystem (CSP.incidenceGraph (body [[0, 0], []])),
    r.NumericalGenusZero ∧ CSP.RespectsArgumentOrder r :=
  (recoverCSP_exists_iff _).mp (Option.isSome_iff_exists.mp (by decide +kernel))

private def allFree : FixedRotationInput := ⟨⟨[0, 1], [(0, 1)]⟩, [none, none]⟩

example : validate allFree = true := by decide +kernel
example : (subdivide allFree).length = 3 := by decide +kernel
example : (recover allFree).isSome = true := by decide +kernel
example : !(validate ⟨⟨[1], []⟩, [none]⟩) = true := by decide +kernel
example : !(validate ⟨⟨[0], [(0, 1)]⟩, [none]⟩) = true := by decide +kernel
example : !(validate ⟨⟨[0], []⟩, []⟩) = true := by decide +kernel
example : !(validate ⟨⟨[0], []⟩, [some [0]]⟩) = true := by decide +kernel
example : !(validate ⟨⟨[0], [(0, 0)]⟩, [some [0]]⟩) = true := by decide +kernel
example : !(validate ⟨⟨[0], [(0, 0)]⟩, [some [0, 0]]⟩) = true := by decide +kernel
example : !(validate ⟨⟨[0], [(0, 0)]⟩, [some [0, 2 ^ 250]]⟩) = true := by decide +kernel
example : validate ⟨⟨[0], []⟩, [some []]⟩ = true := by decide +kernel
example : validate ⟨⟨[0], [(0, 0)]⟩, [some [0, 1]]⟩ = true := by decide +kernel
example : query ⟨⟨[0], [(0, 0)]⟩, [some [0, 1]]⟩ = true := by decide +kernel
example : !query ⟨⟨[0], [(0, 0), (0, 0)]⟩, [some [0, 2, 1, 3]]⟩ = true := by decide +kernel
example : query ⟨⟨[0], [(0, 0), (0, 0)]⟩, [some [0, 1, 2, 3]]⟩ = true := by decide +kernel
example : validate (split allFree 0 [0]) = true := by decide +kernel
example : (split allFree 0 [0]).graph.edges = [(2, 1), (2, 0)] := by decide +kernel

example : ofCSP ([⟨true, [0]⟩, ⟨true, []⟩, ⟨true, [0]⟩] : CSP Bool ℕ) =
  ofCSP ([⟨false, [0]⟩, ⟨false, []⟩, ⟨false, [0]⟩] : CSP Bool ℕ) := rfl

-- Huge unused relation metadata changes neither dense scopes nor fixed/free words.
example : ofCSP ([⟨2 ^ 250, [0, 0]⟩, ⟨0, []⟩] : CSP ℕ ℕ) =
    ofCSP ([⟨0, [0, 0]⟩, ⟨0, []⟩] : CSP ℕ ℕ) := rfl

-- Encoded words for `Segment` match the former left-grouped `((ℕ × ℕ) × Bool)` tuple encoding.
open Turing.MultiTapeTM in
example (s : Segment) :
    encSegment s = encProd (encProd encNat encNat) encBool ((s.source, s.target), s.frozen) := rfl
