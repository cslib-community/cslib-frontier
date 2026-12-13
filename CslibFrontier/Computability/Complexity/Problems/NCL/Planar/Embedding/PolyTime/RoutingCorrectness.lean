/-
Copyright (c) 2026 Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.Embedding.PolyTime.Routing
public import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.Embedding.PolyTime.Serialization
import Mathlib.Data.List.Zip
import Mathlib.Tactic.FinCases

/-!
# Exact adjacent-swap routing order

Prefix filtering emits the same leftward crossings as the canonical incidence permutation.
The comparison retains the primitive word's offsets and order of wire creation.

## References

* [R. A. Hearn and E. D. Demaine, *PSPACE-completeness of sliding-block puzzles and other
  problems through the nondeterministic constraint logic model of computation*][HearnDemaine2005]
-/

public section

namespace Cslib.Complexity.NCL.Planar.Embedding.PolyTime

open Diagram

private theorem filter_take_succ (ys xs : List Wire) (hx : xs.Nodup) (y : Wire) (i : ℕ) :
    xs.filter (fun w => !((y :: ys).take (i + 1)).contains w) =
      (xs.erase y).filter (fun w => !(ys.take i).contains w) := by
  simp only [List.take_succ_cons, hx.erase_eq_filter, List.filter_filter]
  exact List.filter_congr fun w _ => by by_cases he : w = y <;> simp [he]

private theorem program_cons (ys xs : List Wire) (hx : xs.Nodup) (y : Wire) (k : ℕ) :
    RoutingData.program ⟨y :: ys, xs, k⟩ = pullProgram k y (xs.take (xs.idxOf y)) ++
      RoutingData.program ⟨ys, xs.erase y, k + 1⟩ := by
  simp only [RoutingData.program, List.zipIdx_cons', List.flatMap_cons, List.flatMap_map,
    Nat.add_zero, List.take_zero, List.contains_nil, Bool.not_false, List.filter_true]
  refine congrArg (_ ++ ·) (List.flatMap_congr fun ⟨w, i⟩ _ => ?_)
  dsimp only [Prod.map_apply, id_eq]
  rw [filter_take_succ ys xs hx y i, ← Nat.add_assoc k i 1, Nat.add_right_comm k i 1]

private theorem pullProgram_cons (k : ℕ) (y x : Wire) (xs : List Wire) :
    pullProgram k y (x :: xs) = pullProgram (k + 1) y xs ++
      [(k, Opcode.cross x.color y.color x.bit y.bit)] := by
  simp only [pullProgram, List.zipIdx_cons', List.reverse_cons, ← List.map_reverse,
    List.map_append, List.map_cons, List.map_nil, List.map_map, Nat.add_zero]
  exact congrArg (· ++ _) (List.map_congr_left fun ⟨w, i⟩ _ => Prod.ext (by dsimp; omega) rfl)

private theorem expand_pullProgram {Label : Type} (wire : Label → Wire) (xs : List Label)
    (y : Label) (post : List Color) (k : ℕ) :
    expand (pullProgram k (wire y) (xs.map wire)) =
      (planarizeAlong Cell.expand
        (Diagram.moveLeft (Γ := Cell) (xs.map (fun x => (wire x).color))
          (wire y).color post)).toWord Prim.interp k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, pullProgram_cons]
    rw [expand_append, expand_cross]
    rw [ih]
    change _ =
      (((Diagram.id [(wire x).color]).tensor
        (planarizeAlong Cell.expand
          (Diagram.moveLeft (Γ := Cell) (xs.map (fun z => (wire z).color))
            (wire y).color post))).comp
        ((Crossover.diagram (wire x).color (wire y).color).tensor
          (Diagram.id (xs.map (fun z => (wire z).color) ++ post)))).toWord Prim.interp k
    simp only [toWord, List.nil_append, List.append_nil, List.length_cons, List.length_nil]

private theorem take_idxOf_append {Label : Type} (wire : Label → Wire)
    (hi : Function.Injective wire) (pre post : List Label) (y : Label) (hy : y ∉ pre) :
    ((pre ++ y :: post).map wire).take (((pre ++ y :: post).map wire).idxOf (wire y)) =
      pre.map wire := by
  have hm : wire y ∉ pre.map wire := by simpa only [List.mem_map, hi.eq_iff, exists_eq_right]
  simp only [List.map_append, List.map_cons]
  rw [List.idxOf_append_of_notMem hm]
  simp only [List.idxOf_cons_self, Nat.add_zero, List.take_left]

private theorem split_nodup {Label : Type} {pre post : List Label} {y : Label}
    (hn : (pre ++ y :: post).Nodup) : y ∉ pre ∧ (pre ++ post).Nodup := by
  have hnd := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hn)
  exact ⟨fun h => hnd.1 (List.mem_append_left post h), hnd.2⟩

private theorem program_split {Label : Type} (wire : Label → Wire)
    (hi : Function.Injective wire) (ys pre post : List Label) (y : Label)
    (hn : (pre ++ y :: post).Nodup) (k : ℕ) :
    RoutingData.program ⟨(y :: ys).map wire, (pre ++ y :: post).map wire, k⟩ =
      pullProgram k (wire y) (pre.map wire) ++
        RoutingData.program ⟨ys.map wire, (pre ++ post).map wire, k + 1⟩ := by
  classical
  have hy := (split_nodup hn).1
  rw [List.map_cons, program_cons _ _ (hn.map hi)]
  rw [take_idxOf_append wire hi pre post y hy, ← List.map_erase hi,
    List.erase_append_right (y :: post) hy, List.erase_cons_head]

private theorem labelledBits_swap {Label : Type} (c d : Color) (x y : Label)
    (u : Label → Bool) :
    labelledBits (Labeling.swap (Γ := Cell) c d x y) u =
      (Opcode.cross c d (u x) (u y)).configuration := by
  have h : u ∘ (Labeling.swap (Γ := Cell) c d x y).label =
      Sum.elim (fun i : Fin 2 => ![u x, u y] i) Empty.elim := by
    funext i
    rcases i with i | i
    · fin_cases i <;> rfl
    · exact i.elim
  exact (congrArg (extendedBits (swap c d)) h).trans
    (extendedBits_swap c d ![u x, u y])

private theorem bits_pullProgram {Label : Type} (wire : Label → Wire) (pre post : List Label)
    (y : Label) (k : ℕ) :
    configurationBits (pullProgram k (wire y) (pre.map wire)) =
      labelledBits (Labeling.moveLeft (Γ := Cell) (wire y).color y
        (post.map (fun a => (wire a).color)) post (List.length_map ..).symm
        (pre.map (fun a => (wire a).color)) pre (List.length_map ..).symm)
        (fun a => (wire a).bit) := by
  induction pre generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, pullProgram_cons, configurationBits_append, configurationBits_singleton, ih]
    change _ = labelledBits
      (((Labeling.id [(wire x).color] [x] rfl).tensor
        (Labeling.moveLeft (Γ := Cell) (wire y).color y
          (post.map (fun a => (wire a).color)) post (List.length_map ..).symm
          (xs.map (fun a => (wire a).color)) xs (List.length_map ..).symm)).comp
        ((Labeling.swap (wire x).color (wire y).color x y).tensor
          (Labeling.id (xs.map (fun a => (wire a).color) ++ post.map (fun a => (wire a).color))
            (xs ++ post) (by simp)))) (fun a => (wire a).bit)
    simp only [labelledBits_comp, labelledBits_tensor, labelledBits_id, labelledBits_swap,
      List.nil_append]
    exact (congrArg (_ ++ ·) (List.append_nil _)).symm

private theorem wiring_cast {Label α : Type}
    (f : ∀ {a b : List Color} {xs ys : List Label}, Wiring Cell a b xs ys → α)
    {a b a' b' : List Color} {xs ys : List Label}
    (ha : a = a') (hb : b = b') (W : Wiring Cell a b xs ys) :
    f (W.cast ha hb) = f W := by
  subst ha hb; rfl

private theorem program_hom {Label β : Type} [DecidableEq Label] (wire : Label → Wire)
    (hi : Function.Injective wire) (F : List (ℕ × Opcode) → List β)
    (G : ∀ {a b : List Color} {xs ys : List Label}, Wiring Cell a b xs ys → ℕ → List β)
    (happend : ∀ p q, F (p ++ q) = F p ++ F q) (hnil : ∀ k, F [] = G (Wiring.id [] [] rfl) k)
    (hstep : ∀ (y : Label) (pre post ys : List Label)
      (W : Wiring Cell
        (pre.map (fun a => (wire a).color) ++ post.map (fun a => (wire a).color))
        (ys.map (fun a => (wire a).color)) (pre ++ post) ys) (k : ℕ),
      G ((Wiring.moveLeft (Γ := Cell) (wire y).color y
          (post.map (fun a => (wire a).color)) post (List.length_map ..).symm
          (pre.map (fun a => (wire a).color)) pre (List.length_map ..).symm).comp
          ((Wiring.id [(wire y).color] [y] rfl).tensor W)) k =
        F (pullProgram k (wire y) (pre.map wire)) ++ G W (k + 1))
    (ys xs : List Label) (hp : xs.Perm ys) (hn : xs.Nodup) (k : ℕ) :
    F (RoutingData.program ⟨ys.map wire, xs.map wire, k⟩) =
      G (reorder (Γ := Cell) (fun a => (wire a).color) ys xs hp) k := by
  induction ys generalizing xs k with
  | nil =>
    obtain rfl := List.perm_nil.1 hp
    rw [reorder_nil]
    exact hnil k
  | cons y ys ih =>
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hp.mem_iff.mpr (List.mem_cons_self ..))
    obtain ⟨hy, hnd⟩ := split_nodup hn
    have ht : (pre ++ post).Perm ys := (List.perm_middle.symm.trans hp).cons_inv
    rw [program_split wire hi ys pre post y hn k, happend, ih _ ht hnd (k + 1),
      reorder_cons _ hy hp, wiring_cast (fun W => G W k), hstep,
      wiring_cast (fun W => G W (k + 1))]

/-- Prefix-filter routing expands to the exact canonical colored reordering word. -/
theorem expand_program {Label : Type} [DecidableEq Label] (wire : Label → Wire)
    (hi : Function.Injective wire) (ys xs : List Label) (hp : xs.Perm ys)
    (hn : xs.Nodup) (k : ℕ) :
    expand (RoutingData.program ⟨ys.map wire, xs.map wire, k⟩) =
      (planarizeAlong Cell.expand
        (reorder (Γ := Cell) (fun a => (wire a).color) ys xs hp).diagram).toWord Prim.interp k :=
  program_hom wire hi expand
    (fun W k => (planarizeAlong Cell.expand W.diagram).toWord Prim.interp k)
    expand_append (fun _ => rfl)
    (fun y pre post _ W k => by
      rw [expand_pullProgram wire pre y (post.map (fun a => (wire a).color))]
      rfl)
    ys xs hp hn k

/-- Routing serializes the actual canonical crossover configurations in creation order. -/
theorem configurationBits_program {Label : Type} [DecidableEq Label] (wire : Label → Wire)
    (hi : Function.Injective wire) (ys xs : List Label) (hp : xs.Perm ys)
    (hn : xs.Nodup) (k : ℕ) :
    configurationBits (RoutingData.program ⟨ys.map wire, xs.map wire, k⟩) =
      extendedBits (reorder (Γ := Cell) (fun a => (wire a).color) ys xs hp).diagram
        ((fun a => (wire a).bit) ∘ (reorder (Γ := Cell)
          (fun a => (wire a).color) ys xs hp).labeling.label) :=
  program_hom wire hi configurationBits
    (fun W _ => labelledBits W.labeling (fun a => (wire a).bit))
    configurationBits_append (fun _ => rfl)
    (fun y pre post _ W k => by
      dsimp only [Wiring.comp, Wiring.tensor, Wiring.moveLeft, Wiring.id]
      rw [labelledBits_comp, labelledBits_tensor, labelledBits_id, List.nil_append,
        bits_pullProgram])
    ys xs hp hn k

end Cslib.Complexity.NCL.Planar.Embedding.PolyTime
