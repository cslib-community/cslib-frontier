/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.BoundaryIdentify
public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.BoundaryDeletion

/-!
# Exact boundary-word and quotient-label transport

Positive cyclic movement swaps consecutive boundary blocks. Adjacent identification can
then be used on ordinary lists with the exact selected-pair kernel on actual labels.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Cslib.Logic.PL

variable {Rel V W : Type} [DecidableEq V] [DecidableEq W]

/-- Move a whole initial block to the end by positive cyclic shifts of the same body. -/
noncomputable def Witness.rotateAppend {F : CSP Rel V} {left right : List V}
    (w : Witness F (left ++ right)) (hn : (left ++ right).Nodup) :
    Witness F (right ++ left) :=
  match left, right, w, hn with
  | [], right, w, _ => ⟨w.certificate, (List.append_nil right).symm ▸ w.accepted⟩
  | a :: left, right, w, hn =>
    let wr := w.rotateCons hn
    have hn' : (left ++ (right ++ [a])).Nodup := by
      simpa only [List.singleton_append, List.append_assoc] using
        hn.perm (List.perm_append_comm (l₁ := [a]) (l₂ := left ++ right))
    let w' : Witness F (left ++ (right ++ [a])) :=
      ⟨wr.certificate, List.append_assoc left right [a] ▸ wr.accepted⟩
    let h := w'.rotateAppend hn'
    ⟨h.certificate, List.append_assoc right [a] left ▸ h.accepted⟩

/-- Adjacent identification on a literal list boundary, retaining its mapped tail order. -/
noncomputable def Witness.identifyHead {F : CSP Rel V} {x y : V} {ports : List V}
    (w : Witness F (x :: y :: ports)) (f : V → W) (hxy : x ≠ y)
    (hk : ∀ a ∈ F.vars ++ (x :: y :: ports), ∀ b ∈ F.vars ++ (x :: y :: ports),
      f a = f b ↔ Function.update id y x a = Function.update id y x b)
    (hn : ((y :: ports).map f).Nodup) : Witness (F.relabel f) ((y :: ports).map f) :=
  let v : Fin (ports.length + 2) → V := Fin.cons x (Fin.cons y ports.get)
  have hword : List.ofFn v = x :: y :: ports := by
    rw [List.ofFn_cons, List.ofFn_cons, List.ofFn_get]
  have htail : List.ofFn (fun i : Fin (ports.length + 1) => f (v i.succ)) =
      (y :: ports).map f := by
    change List.ofFn (f ∘ Fin.cons y ports.get) = _
    rw [← List.map_ofFn, List.ofFn_cons, List.ofFn_get]
  let w' : Witness F (List.ofFn v) := ⟨w.certificate, hword.symm ▸ w.accepted⟩
  let h := w'.identifyFirstTwoOfFn f hxy (by rw [hword]; exact hk) (htail.symm ▸ hn)
  ⟨h.certificate, htail ▸ h.accepted⟩

end Cslib.Complexity.CSP.OrderedBoundary
