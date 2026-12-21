/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Parameterized.LongPathKernel
meta import CslibFrontier.Computability.Complexity.Parameterized.LongPathKernel
import CslibFrontier.Computability.Complexity.Problems.LongPath.Hardness
meta import CslibFrontier.Computability.Complexity.Problems.LongPath.Hardness

/-!
# Tests: k-Path verifier, `encLongPath` `fun_prop`, and cross-composition boundaries
-/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace CslibFrontierTests.LongPathKernel

open Cslib Cslib.Complexity Turing.MultiTapeTM

private def edge : Graph := ⟨[1, 2], [(1, 2)]⟩
private def noEdge : Graph := ⟨[1, 2], []⟩
private def cert : List Bool := [false, false, true, false]

-- Concrete verifier decisions for `LongPath`.
#guard LongPath.verifier (⟨edge, 2⟩, cert) == true
#guard LongPath.verifier (⟨edge, 1⟩, cert) == true
#guard LongPath.verifier (⟨edge, 3⟩, cert) == false
#guard LongPath.verifier (⟨noEdge, 2⟩, cert) == false
#guard LongPath.verifier (⟨edge, 1⟩, [false, false, false, false]) == false

-- `encLongPath` exposes polynomial-time projections and constructor to `fun_prop`.
example :
    ComputableInPolyTime
      (fun x : LongPathInstance => (⟨x.graph, x.target⟩ : LongPathInstance))
      encLongPath encLongPath := by
  fun_prop

private theorem edge_mem_HamPath : (⟨edge, 1, 2⟩ : PathInstance) ∈ HamPath := by
  rw [mem_HamPath_iff]
  refine ⟨[1, 2], by decide, fun _ => Iff.rfl, rfl, rfl, ?_⟩
  rw [List.isChain_cons_cons, Graph.toSimpleGraph_adj]
  exact ⟨⟨by decide, Or.inl (List.mem_singleton_self _)⟩, List.isChain_singleton _⟩

private theorem noEdge_not_mem_HamPath : (⟨noEdge, 1, 2⟩ : PathInstance) ∉ HamPath := by
  rw [mem_HamPath_iff]
  rintro ⟨p, -, hcov, -, -, hch⟩
  match p, hcov, hch with
  | [], hcov, _ => exact List.not_mem_nil ((hcov 1).2 (by simp [noEdge]))
  | [a], hcov, _ =>
    have h1 := (hcov 1).2 (by simp [noEdge])
    have h2 := (hcov 2).2 (by simp [noEdge])
    simp only [List.mem_singleton] at h1 h2
    omega
  | a :: b :: _, _, hch =>
    have h := (List.isChain_cons_cons.1 hch).1
    rw [Graph.toSimpleGraph_adj] at h
    simp [noEdge] at h

private theorem undeclared_not_mem_HamPath : (⟨edge, 5, 2⟩ : PathInstance) ∉ HamPath := by
  rw [mem_HamPath_iff]
  rintro ⟨p, -, hcov, hs, -, -⟩
  have h5 := (hcov 5).1 (List.mem_of_head? hs)
  simp [edge] at h5

example : HamPath.toLongPath [⟨noEdge, 1, 2⟩, ⟨edge, 1, 2⟩] ∈ LongPath :=
  (HamPath.toLongPath_mem_iff (List.cons_ne_nil _ _)
    (by simp [edge, noEdge, Graph.length_distinctVertices])).2
    ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), edge_mem_HamPath⟩

example : HamPath.toLongPath [⟨noEdge, 1, 2⟩, ⟨edge, 5, 2⟩] ∉ LongPath := by
  rw [HamPath.toLongPath_mem_iff (List.cons_ne_nil _ _)
    (by simp [edge, noEdge, Graph.length_distinctVertices])]
  rintro ⟨x, hx, hxH⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact noEdge_not_mem_HamPath hxH
  · exact undeclared_not_mem_HamPath hxH

#guard (HamPath.toLongPath []).graph.distinctVertices.length < (HamPath.toLongPath []).target

end CslibFrontierTests.LongPathKernel
