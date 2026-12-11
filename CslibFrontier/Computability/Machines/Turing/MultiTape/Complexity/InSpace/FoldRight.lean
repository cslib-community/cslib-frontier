/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Foundations.Data.List.Fold

/-!
# Right folds over stored lists

A right fold whose step works in linear space and lengthens its state by at most a constant times
the length of the element works in linear space. For instance, a fold of the waiting frames of a
recursion, the first caller first.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.budget_listReverse`: the reverse of a list.
* `Turing.MultiTapeTM.ComputableInSpace.budget_foldr`: a right fold.
* `Turing.MultiTapeTM.ComputableInSpace.budget_foldr_invariant`: a right fold bounded by a
  state invariant.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

variable {α β δ : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {encD : δ ↪ List Bool}
  {S : α → ℕ}

private theorem length_encList_cons (d : δ) (l : List δ) :
    (encList encD (d :: l)).length = 2 * (encD d).length + 1 + (encList encD l).length := by
  rw [encList_cons, List.length_append, length_frame]

private theorem length_encList_append (l l' : List δ) :
    (encList encD (l ++ l')).length = (encList encD l).length + (encList encD l').length := by
  induction l with
  | nil => simp
  | cons d l ih => rw [List.cons_append, length_encList_cons, length_encList_cons, ih]; omega

private theorem length_encList_reverse (l : List δ) :
    (encList encD l.reverse).length = (encList encD l).length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.reverse_cons, length_encList_append, ih, length_encList_cons, length_encList_cons]
    simp
    omega

private theorem length_encList_take (l : List δ) (i : ℕ) :
    (encList encD (l.take i)).length ≤ (encList encD l).length :=
  length_encList_sublist encD (List.take_sublist i l)

/-- The reverse of a list, within a budget. -/
theorem budget_listReverse {l : α → List δ} (hl : ComputableInSpace l enc (encList encD) S) :
    ComputableInSpace (fun x => (l x).reverse) enc (encList encD) S := by
  have hstep : ComputableInSpace (fun p : List δ × δ => p.2 :: p.1) (encPair (encList encD) encD)
      (encList encD) fun p => (encPair (encList encD) encD p).length :=
    budget_cons (snd (encList encD) encD) (fst (encList encD) encD)
  have hfold (w : List δ) (acc : List δ) :
      w.foldl (fun acc d => d :: acc) acc = w.reverse ++ acc := by
    induction w generalizing acc with
    | nil => rfl
    | cons d w ih => simp [ih]
  have hstate (w : List δ) (i : ℕ) :
      (encList encD ((w.take i).foldl (fun acc d => d :: acc) [])).length ≤
        (encList encD w).length := by
    rw [hfold, List.append_nil, length_encList_reverse]
    exact length_encList_take w i
  have h := foldl (encL := encList encD) (step := fun (acc : List δ) d => d :: acc) hl
    (budget_const (Bs := S) []) hstep (Q := fun x => 4 * (encList encD (l x)).length + 1)
    (B := fun x => (encList encD (l x)).length)
    (fun x i hi => by
      have h₁ := hstate (l x) i
      have h₂ := length_le_encList_of_mem encD (List.getElem_mem hi)
      rw [length_encPair]
      dsimp only
      omega)
    (fun x i _ => hstate (l x) i)
  refine (h.weaken ?_).of_enc_eq fun x => by rw [hfold, List.append_nil]
  have hlen := hl.length_le
  exact (((((BigOLe.refl _).add (.refl _)).add ((hlen.const_mul 4).add (.const 1 _))).add hlen).add
    hlen)

private theorem budget_foldr_prefix {step : δ → β → β} {l : α → List δ} {init : α → β}
    {B : α → ℕ}
    (hstep : ComputableInSpace (fun p : β × δ => step p.2 p.1) (encPair encB encD) encB
      fun p => (encPair encB encD p).length)
    (hl : ComputableInSpace l enc (encList encD) S) (hi : ComputableInSpace init enc encB S)
    (hstate : ∀ x i, i ≤ (l x).length →
      (encB (((l x).reverse.take i).foldl (fun b d => step d b) (init x))).length ≤ B x)
    (hB : B ≼ S) :
    ComputableInSpace (fun x => (l x).foldr step (init x)) enc encB S := by
  have hr := budget_listReverse hl
  have h := foldl (encL := encList encD) (step := fun b d => step d b) hr hi hstep
    (Q := fun x => 2 * B x + 1 + (encList encD (l x).reverse).length) (B := B)
    (fun x i hi => by
      have h₁ := hstate x i (by simpa only [List.length_reverse] using hi.le)
      have h₂ := length_le_encList_of_mem encD (List.getElem_mem hi)
      rw [length_encPair]
      dsimp only
      omega)
    (fun x i hi => hstate x i (by simpa only [List.length_reverse] using hi))
  refine (h.weaken ?_).of_enc_eq fun x => by rw [List.foldl_reverse]
  exact (((((BigOLe.refl _).add (.refl _)).add (((hB.const_mul 2).add (.const 1 _)).add
    hr.length_le)).add hB).add hr.length_le)

/-- A right fold stays within the common budget if an invariant bounds every accumulator,
even when the size of one accumulator can grow independently of the current list element. -/
theorem budget_foldr_invariant {step : δ → β → β} {l : α → List δ} {init : α → β}
    {B : α → ℕ} {Inv : α → β → Prop}
    (hstep : ComputableInSpace (fun p : β × δ => step p.2 p.1) (encPair encB encD) encB
      fun p => (encPair encB encD p).length)
    (hl : ComputableInSpace l enc (encList encD) S) (hi : ComputableInSpace init enc encB S)
    (hinit : ∀ x, Inv x (init x))
    (hpreserve : ∀ x d b, d ∈ l x → Inv x b → Inv x (step d b))
    (hsize : ∀ x b, Inv x b → (encB b).length ≤ B x) (hB : B ≼ S) :
    ComputableInSpace (fun x => (l x).foldr step (init x)) enc encB S := by
  refine budget_foldr_prefix hstep hl hi (fun x i hi => hsize x _ ?_) hB
  apply List.foldl_take_invariant (l x).reverse (fun b d => step d b) (init x)
    (fun _ b => Inv x b) (hinit x)
  · intro j hj b hb
    exact hpreserve x _ b (List.mem_reverse.mp (List.getElem_mem hj)) hb
  · simpa only [List.length_reverse] using hi

/-- A right fold with a size bound that may include credit for future growth.
The measure bounds the encoded accumulator and grows by a fixed multiple of each input. -/
theorem budget_foldr_of_measure {step : δ → β → β} {l : α → List δ} {init : α → β} {C : ℕ}
    (hstep : ComputableInSpace (fun p : β × δ => step p.2 p.1) (encPair encB encD) encB
      fun p => (encPair encB encD p).length)
    (measure : β → ℕ) (hsize : ∀ b, (encB b).length ≤ measure b)
    (hgrow : ∀ d b, measure (step d b) ≤ measure b + C * ((encD d).length + 1))
    (hl : ComputableInSpace l enc (encList encD) S) (hi : ComputableInSpace init enc encB S)
    (hinit : (fun x => measure (init x)) ≼ S) :
    ComputableInSpace (fun x => (l x).foldr step (init x)) enc encB S := by
  have hfold (w : List δ) (b : β) : measure (w.foldl (fun b d => step d b) b) ≤
      measure b + C * (encList encD w).length := by
    induction w generalizing b with
    | nil => simp
    | cons d w ih =>
      refine (ih (step d b)).trans ?_
      have h₁ := hgrow d b
      rw [length_encList_cons, Nat.mul_add]
      have h₂ : C * ((encD d).length + 1) ≤ C * (2 * (encD d).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  have hstate (w : List δ) (b : β) (i : ℕ) :
      (encB ((w.take i).foldl (fun b d => step d b) b)).length ≤
        measure b + C * (encList encD w).length :=
    (hsize _).trans ((hfold _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (length_encList_take w i)) _))
  exact budget_foldr_prefix hstep hl hi (fun x i _ => hstate (l x).reverse (init x) i)
    (hinit.add ((budget_listReverse hl).length_le.const_mul C))

/-- A right fold whose accumulator growth is charged to the current element. -/
theorem budget_foldr {step : δ → β → β} {l : α → List δ} {init : α → β} {C : ℕ}
    (hstep : ComputableInSpace (fun p : β × δ => step p.2 p.1) (encPair encB encD) encB
      fun p => (encPair encB encD p).length)
    (hgrow : ∀ d b, (encB (step d b)).length ≤ (encB b).length + C * ((encD d).length + 1))
    (hl : ComputableInSpace l enc (encList encD) S) (hi : ComputableInSpace init enc encB S) :
    ComputableInSpace (fun x => (l x).foldr step (init x)) enc encB S :=
  budget_foldr_of_measure hstep (fun b => (encB b).length) (fun _ => le_rfl)
    hgrow hl hi hi.length_le

/-- Applying a linear-space transformation to each encoded element fits in the
budget for the original list. -/
theorem budget_listMap {f : δ → β} {l : α → List δ}
    (hf : ComputableInSpace f encD encB fun d => (encD d).length)
    (hl : ComputableInSpace l enc (encList encD) S) :
    ComputableInSpace (fun x => (l x).map f) enc (encList encB) S := by
  let out := encList encB
  have step : ComputableInSpace (fun x : List β × δ => f x.2 :: x.1)
      (encPair out encD) out fun x => (encPair out encD x).length :=
    budget_cons (budget_comp_linear hf (snd out encD)) (fst out encD)
  obtain ⟨C, hC⟩ := hf.length_le
  have grow (d : δ) (tail : List β) :
      (out (f d :: tail)).length ≤ (out tail).length + (2 * C + 1) * ((encD d).length + 1) := by
    have hc := Nat.mul_le_mul_left 2 (hC d)
    change 2 * (encB (f d)).length ≤ 2 * (C * ((encD d).length + 1)) at hc
    rw [← Nat.mul_assoc] at hc
    simp only [out, length_encList_cons, Nat.add_mul, Nat.one_mul]
    omega
  refine (budget_foldr step grow hl (budget_const [])).of_enc_eq ?_
  intro x
  induction l x with
  | nil => rfl
  | cons d tail ih =>
    simp only [List.foldr_cons, List.map_cons]
    exact congrArg (fun rs => out (f d :: rs)) (out.injective ih)

end Turing.MultiTapeTM.ComputableInSpace
