/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerFaces
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import Mathlib.Data.Fin.Embedding

/-!
# Copying one oriented edge occurrence on a face boundary

Insert an edge at a dart and its face successor. On the old face walks, exactly the chosen
dart moves onto the new edge. Its reverse stays on the original edge, even if both darts
occur on the same face. This original construction includes a face consisting of one loop
dart, where the other end of the new edge is the correct representative.

Copying a finite list of distinct darts assigns a separate appended edge to each dart,
in the given order. The construction preserves numerical genus zero.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

open Equiv Equiv.Perm.CycleSurgery

private def replaceFaceDart {α : Type*} [DecidableEq α] (f : Perm α) (d a : α) :
    Option (Option α) :=
  if a = d then (if f d = d then none else some none) else some (some a)

private theorem splice_replaceFaceDart {α : Type} [DecidableEq α] (f : Perm α) (d a : α) :
    splice f d (f d) (replaceFaceDart f d a) = replaceFaceDart f d (f a) := by
  by_cases hd : f d = d
  · by_cases ha : a = d
    · subst a
      simp [replaceFaceDart, hd, splice]
    · have hf : f a ≠ d := fun he => ha (f.injective (he.trans hd.symm))
      simp [replaceFaceDart, ha, hd, hf, splice, swap_apply_def]
  · by_cases ha : a = d
    · subst a
      simp [replaceFaceDart, hd, splice, swap_apply_def]
    · have hf : f a ≠ f d := f.injective.ne ha
      by_cases hb : f a = d
      · simp [replaceFaceDart, ha, hb, hd, splice, swap_apply_def]
      · simp [replaceFaceDart, ha, hb, hf, splice, swap_apply_def]

/-- Copy the selected dart onto a parallel edge, retaining all other old edge positions.
The image preserves endpoints and every face successor. The insertion corners are cofacial,
so the existing cofacial-insertion theorem also applies to the resulting rotation. -/
theorem exists_faceDartEmbedding_insertParallel {G : Graph} (r : RotationSystem G)
    (d : Dart G) :
    let k := r.faceNext d
    ∃ lift : Dart G ↪ Dart (cornerGraph d k),
      (∃ b, lift d = newCornerDart d k b) ∧
      (∀ a, a ≠ d → lift a = oldCornerDart d k a) ∧
      (∀ a, (lift a).vertex = a.vertex) ∧
      ∀ a, (r.insertEdge d k).faceNext (lift a) = lift (r.faceNext a) := by
  classical
  let k := r.faceNext d
  let e := cornerDartEquiv d k
  let image (a : Dart G) := e.symm (replaceFaceDart r.faceNext d a)
  have hne (a : Dart G) (ha : a ≠ d) : image a = oldCornerDart d k a := by
    simp only [image, replaceFaceDart, ite_eq_right ha, oldCornerDart, e]
  have hcopy : image d = newCornerDart d k (decide (k = d)) := by
    change e.symm _ = e.symm _
    simp only [replaceFaceDart, ite_true, k, decide_eq_true_eq]
  have hinj : Function.Injective image := by
    intro a b hab
    have h := e.symm.injective hab
    by_cases ha : a = d <;> by_cases hb : b = d
    · exact ha.trans hb.symm
    · by_cases hk : r.faceNext d = d <;> simp [replaceFaceDart, ha, hb, hk] at h
    · by_cases hk : r.faceNext d = d <;> simp [replaceFaceDart, ha, hb, hk] at h
    · simpa only [replaceFaceDart, ite_eq_right ha, ite_eq_right hb, Option.some.injEq] using h
  refine ⟨⟨image, hinj⟩, ⟨_, hcopy⟩, hne, ?_, ?_⟩
  · intro a
    change (image a).vertex = a.vertex
    by_cases ha : a = d
    · subst a
      rw [hcopy, vertex_newCornerDart]
      by_cases hk : k = d <;> simp [hk]
    · rw [hne a ha, vertex_oldCornerDart]
  · intro a
    change (r.insertEdge d k).faceNext (image a) = image (r.faceNext a)
    apply e.injective
    have h := congrArg (fun f : Perm (Option (Option (Dart G))) =>
      f (replaceFaceDart r.faceNext d a)) (r.faceNext_insertEdge d k)
    have hnext := h.trans (splice_replaceFaceDart r.faceNext d a)
    simpa only [permCongr_apply, e, image, Equiv.apply_symm_apply] using hnext

private theorem index_oldCornerDart {G : Graph} (h k a : Dart G) :
    (oldCornerDart h k a).1.val = a.1.val := rfl

private theorem index_newCornerDart {G : Graph} (h k : Dart G) (b : Bool) :
    (newCornerDart h k b).1.val = G.edges.length := by
  cases b <;> rfl

/-- Give each selected oriented dart its own appended edge, in the order of `selected`.
The image of every old dart retains its vertex and face successor. The selected darts
may include both sides of the same original edge. -/
theorem exists_copy_faceDarts {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    {n : ℕ} (selected : Fin n ↪ Dart G) :
    ∃ (H : Graph) (s : RotationSystem H) (lift : Dart G ↪ Dart H),
      H.vertices = G.vertices ∧ H.edges.length = G.edges.length + n ∧
      (∀ v ∈ H.incidenceVertices, v ∈ H.vertices) ∧ s.NumericalGenusZero ∧
      (∀ a, (lift a).vertex = a.vertex) ∧
      (∀ a, s.faceNext (lift a) = lift (r.faceNext a)) ∧
      ∀ i, (lift (selected i)).1.val = G.edges.length + i.val := by
  induction n with
  | zero =>
    exact ⟨G, r, Function.Embedding.refl _, rfl, rfl, hG, hr, fun _ => rfl, fun _ => rfl,
      fun i => i.elim0⟩
  | succ n ih =>
    let earlier := (Fin.castSuccEmb (n := n)).trans selected
    obtain ⟨H, s, lift, hV, hlen, hH, hs, hver, hface, hindex⟩ := ih earlier
    let d := lift (selected (Fin.last n))
    let k := s.faceNext d
    obtain ⟨copy, ⟨tag, htag⟩, hkeep, hvertex, hnext⟩ :=
      s.exists_faceDartEmbedding_insertParallel d
    have hlen' : (cornerGraph d k).edges.length = G.edges.length + (n + 1) := by
      change (H.edges ++ [(d.vertex, k.vertex)]).length = _
      rw [List.length_append, List.length_singleton, hlen, Nat.add_assoc]
    have hcofacial : s.faceNext.SameCycle d k := Equiv.Perm.SameCycle.rfl.apply_right
    refine ⟨cornerGraph d k, s.insertEdge d k, lift.trans copy, hV, hlen',
      cornerGraph_endpoints_declared d k hH, s.numericalGenusZero_insertEdge hH hs d k hcofacial,
      fun a => (hvertex _).trans (hver a), fun a => (hnext _).trans (congrArg copy (hface a)), ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (copy d).1.val = G.edges.length + n
      rw [htag, index_newCornerDart, hlen]
    · have hne : lift (selected j.castSucc) ≠ d :=
        lift.injective.ne (selected.injective.ne (Fin.castSucc_ne_last j))
      change (copy (lift (selected j.castSucc))).1.val = G.edges.length + j.val
      rw [hkeep _ hne, index_oldCornerDart]
      exact hindex j

end Cslib.Complexity.Graph.RotationSystem
