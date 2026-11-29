/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing

/-! # Continuous disk cuts for a nonempty drawing -/

open Cslib.Complexity Set

private abbrev oneEdge : Graph := ⟨[0, 1, 2], [(0, 1)]⟩

private theorem edgeEndpoint_oneEdge (e : Fin oneEdge.edges.length) (side : Bool) :
    oneEdge.edgeEndpoint e side = if side then 1 else 0 := by
  have he : e = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp e.isLt)
  subst e
  cases side <;> decide

private noncomputable def drawing : oneEdge.ContinuousDrawing where
  vertex := fun v => (v : ℂ)
  route e :=
    { toFun := fun t : unitInterval => ((t : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp continuous_subtypeVal
      source' := by
        change (0 : ℂ) = (oneEdge.edgeEndpoint e false : ℂ)
        rw [edgeEndpoint_oneEdge]
        norm_num
      target' := by
        change (1 : ℂ) = (oneEdge.edgeEndpoint e true : ℂ)
        rw [edgeEndpoint_oneEdge]
        norm_num }

private theorem extend_drawing (e : Fin oneEdge.edges.length) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (drawing.route e).extend t = (t : ℂ) :=
  (Path.extend_apply _ ht).trans rfl

private theorem drawing_embedding : drawing.IsEmbedding where
  vertices_injective := by
    intro u _ v _ h
    change (u : ℂ) = (v : ℂ) at h
    exact_mod_cast h
  simple := by
    intro e a ha b hb h
    rw [extend_drawing e ⟨ha.1.le, ha.2.le⟩, extend_drawing e ⟨hb.1.le, hb.2.le⟩] at h
    exact Complex.ofReal_injective h
  vertex_contacts := by
    intro e t ht v hv h
    rw [extend_drawing e ⟨ht.1.le, ht.2.le⟩] at h
    change (t : ℂ) = (v : ℂ) at h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.natCast_re] at hre
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by
      simpa [oneEdge] using hv
    rcases hv' with rfl | rfl | rfl <;> norm_num at hre <;> linarith [ht.1, ht.2]
  edge_contacts := by
    intro e f h
    exact (h (Fin.ext ((Nat.lt_one_iff.mp e.isLt).trans (Nat.lt_one_iff.mp f.isLt).symm))).elim

-- The segment has two distinct cuts. The third declared vertex is isolated.
example : ∃ cuts : drawing.DiskCuts, Function.Injective cuts.contact := by
  have hdecl : ∀ v ∈ oneEdge.incidenceVertices, v ∈ oneEdge.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  exact ⟨cuts, cuts.contact_injective drawing_embedding⟩
