/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Algebraic
public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Basic
import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Paths
import CslibFrontier.Foundations.Data.List.FilterMap

/-!
# Exact conversion from `LayeredVarABP` to `Cslib.BranchingPrograms.ABP`

Constructs `Cslib.BranchingPrograms.LayeredVarABP.toABP` by walking `A.reverse` in forward layer
order (matching `LabelledBP`'s target-to-source topological indexing), proving exact preservation
of node count, edge count (`edgeCount_toABP`), and evaluation (`eval_toABP`, `eval_toABP_X`).
-/

public section

namespace Cslib.BranchingPrograms.LayeredVarABP

private def addNodes {L : Type*} {n : ℕ} (P : LabelledBP L n) :
    {m : ℕ} → (Fin m → List (L × Fin n)) → LabelledBP L (n + m)
  | 0, _ => P
  | m + 1, edges =>
      (addNodes P (edges ∘ Fin.castSucc)).node
        ((edges (Fin.last m)).map (Prod.map id (Fin.castAdd m)))

private theorem edgeCount_addNodes {L : Type*} {n : ℕ} (P : LabelledBP L n) :
    ∀ {m : ℕ} (edges : Fin m → List (L × Fin n)),
      (addNodes P edges).edgeCount = P.edgeCount + ∑ i : Fin m, (edges i).length
  | 0, _ => by simp only [addNodes, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  | m + 1, edges => by
      simp only [addNodes, LabelledBP.edgeCount, List.length_map,
        edgeCount_addNodes P (edges ∘ Fin.castSucc), Fin.sum_univ_castSucc, Function.comp_apply,
        Nat.add_assoc]

private theorem sums_addNodes_castAdd {L A : Type*} [Semiring A] (w : L → A) {n : ℕ}
    (P : LabelledBP L n) :
    ∀ {m : ℕ} (edges : Fin m → List (L × Fin n)) (v : Fin n),
      (addNodes P edges).sums w (Fin.castAdd m v) = P.sums w v
  | 0, _, _ => rfl
  | m + 1, edges, v =>
      (LabelledBP.sums_node_castSucc w _ _ (Fin.castAdd m v)).trans
        (sums_addNodes_castAdd w P (edges ∘ Fin.castSucc) v)

private theorem sums_addNodes_natAdd {L A : Type*} [Semiring A] (w : L → A) {n : ℕ}
    (P : LabelledBP L n) :
    ∀ {m : ℕ} (edges : Fin m → List (L × Fin n)) (i : Fin m),
      (addNodes P edges).sums w (Fin.natAdd n i) =
        ((edges i).map fun e => w e.1 * P.sums w e.2).sum
  | 0, _, i => i.elim0
  | m + 1, edges, i =>
      Fin.lastCases
        (by
          refine (LabelledBP.sums_node_last w _ _).trans ?_
          rw [List.map_map]
          exact congrArg List.sum <| List.map_congr_left fun _ _ => by
            simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq,
              sums_addNodes_castAdd])
        (fun i =>
          (LabelledBP.sums_node_castSucc w _ _ (Fin.natAdd n i)).trans
            (sums_addNodes_natAdd w P (edges ∘ Fin.castSucc) i))
        i

private theorem source_addNodes_of_eq_one {L : Type*} {n m : ℕ} (P : LabelledBP L n)
    (hm : m = 1) (edges : Fin m → List (L × Fin n)) :
    (addNodes P edges).source = Fin.natAdd n ⟨0, hm.symm ▸ Nat.zero_lt_one⟩ := by
  subst hm
  exact Fin.ext (by simp only [addNodes, LabelledBP.source, Fin.val_last, Fin.val_natAdd,
    Nat.add_zero])

private theorem edgeCount_cast_bp {L : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (P : LabelledBP L n₁) :
    (h ▸ P).edgeCount = P.edgeCount := by
  subst h
  rfl

private theorem value_cast_bp {L : Type*} {A : Type*} [Semiring A] (w : L → A) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) (P : LabelledBP L n₁) :
    (h ▸ P).value w = P.value w := by
  subst h
  rfl

private theorem length_filterMap_eq_sum {α β : Type*} (l : List α) (g : α → Option β) :
    (l.filterMap g).length = (l.map fun a => if (g a).isSome then 1 else 0).sum := by
  have h := List.sum_map_filterMap l g (fun _ => (1 : ℕ))
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h
  rw [h]
  exact congrArg List.sum <| List.map_congr_left fun a _ => by cases g a <;> rfl

/-- Number of nodes in layers `0, …, d` of `B`. -/
private def prefixNodes {N : ℕ} (B : LayeredVarABP (Fin N)) :
    (d : ℕ) → d ≤ B.length → ℕ
  | 0, _ => 1
  | d + 1, hd =>
      prefixNodes B d (Nat.le_of_succ_le hd) +
        B.layerSize ⟨d + 1, Nat.lt_succ_of_le hd⟩

private theorem prefixNodes_eq_sum {N : ℕ} (B : LayeredVarABP (Fin N)) :
    ∀ (d : ℕ) (hd : d ≤ B.length),
      prefixNodes B d hd =
        ∑ i : Fin (d + 1), B.layerSize ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans
          (Nat.le_of_lt_succ i.isLt) hd)⟩
  | 0, _ => by
      simp only [prefixNodes]
      exact B.sourceUnit.symm
  | d + 1, hd => by
      simp only [prefixNodes, prefixNodes_eq_sum B d (Nat.le_of_succ_le hd), Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last]

private theorem prefixNodes_length {N : ℕ} (B : LayeredVarABP (Fin N)) :
    prefixNodes B B.length le_rfl = B.vertexCount := by
  rw [prefixNodes_eq_sum, vertexCount_eq]

/-- Index of vertex `v` in layer `d` of `B` inside `toABPPrefix F B d hd`. -/
private def layerNode {N : ℕ} (B : LayeredVarABP (Fin N)) :
    (d : ℕ) → (hd : d ≤ B.length) →
    Fin (B.layerSize ⟨d, Nat.lt_succ_of_le hd⟩) → Fin (prefixNodes B d hd)
  | 0, _, v => v.cast B.sourceUnit
  | d + 1, hd, v => Fin.natAdd (prefixNodes B d (Nat.le_of_succ_le hd)) v

/-- Build the `ABP` for layers `0, …, d` of `B` (edges oriented from layer `d` back to `0`). -/
private noncomputable def toABPPrefix (F : Type*) [Semiring F] {N : ℕ}
    (B : LayeredVarABP (Fin N)) :
    (d : ℕ) → (hd : d ≤ B.length) → ABP F N (prefixNodes B d hd)
  | 0, _ => LabelledBP.target
  | d + 1, hd =>
      addNodes (toABPPrefix F B d (Nat.le_of_succ_le hd)) fun u =>
        (List.finRange (B.layerSize ⟨d, Nat.lt_succ_of_le (Nat.le_of_succ_le hd)⟩)).filterMap
          fun v =>
            (B.edgeLabel ⟨d, hd⟩ v u).map fun i =>
              (ABP.Label.test i Polynomial.X, layerNode B d (Nat.le_of_succ_le hd) v)

/-- Convert a `LayeredVarABP (Fin N)` into an exact `Cslib.BranchingPrograms.ABP F N A.vertexCount`
over any semiring `F`, preserving node count, edge count, and evaluation. -/
noncomputable def toABP (F : Type*) [Semiring F] {N : ℕ} (A : LayeredVarABP (Fin N)) :
    ABP F N A.vertexCount :=
  ((prefixNodes_length A.reverse).trans A.vertexCount_reverse) ▸
    toABPPrefix F A.reverse A.reverse.length le_rfl

private theorem edgeCount_toABPPrefix (F : Type*) [Semiring F] {N : ℕ}
    (B : LayeredVarABP (Fin N)) :
    ∀ (d : ℕ) (hd : d ≤ B.length),
      (toABPPrefix F B d hd).edgeCount =
        ∑ i : Fin d,
          ∑ v : Fin (B.layerSize ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hd)⟩),
            ∑ u : Fin (B.layerSize ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt hd)⟩),
              if (B.edgeLabel ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ v u).isSome then 1 else 0
  | 0, _ => by simp only [toABPPrefix, LabelledBP.edgeCount, Finset.univ_eq_empty, Finset.sum_empty]
  | d + 1, hd => by
      dsimp only [toABPPrefix, prefixNodes]
      rw [edgeCount_addNodes, edgeCount_toABPPrefix F B d (Nat.le_of_succ_le hd),
        Fin.sum_univ_castSucc]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [length_filterMap_eq_sum, Fin.sum_univ_def]
      exact congrArg List.sum <| List.map_congr_left fun _ _ => by
        simp only [Option.isSome_map, Fin.val_last]

/-- `toABP` preserves the exact edge count. -/
@[simp]
theorem edgeCount_toABP (F : Type*) [Semiring F] {N : ℕ} (A : LayeredVarABP (Fin N)) :
    (A.toABP F).edgeCount = A.edgeCount := by
  rw [toABP, edgeCount_cast_bp, edgeCount_toABPPrefix, ← A.edgeCount_reverse, edgeCount_eq]

private theorem sums_toABPPrefix {F : Type*} [CommSemiring F] {S : Type*} [CommSemiring S]
    [Algebra F S] {N : ℕ} (B : LayeredVarABP (Fin N)) (x : Fin N → S) :
    ∀ (d : ℕ) (hd : d ≤ B.length) (u : Fin (B.layerSize ⟨d, Nat.lt_succ_of_le hd⟩)),
      (toABPPrefix F B d hd).sums (fun l => l.value x) (layerNode B d hd u) =
        B.prefixVecAt x d hd u
  | 0, _, _ => by
      rw [prefixVecAt_zero]
      rfl
  | d + 1, hd, u => by
      change (addNodes (toABPPrefix F B d (Nat.le_of_succ_le hd)) _).sums
        (fun l => l.value x) (Fin.natAdd (prefixNodes B d (Nat.le_of_succ_le hd)) u) = _
      rw [sums_addNodes_natAdd, prefixVecAt_succ, List.sum_map_filterMap, Fin.sum_univ_def]
      refine congrArg List.sum <| List.map_congr_left fun v _ => ?_
      cases h : B.edgeLabel ⟨d, hd⟩ v u with
      | none => simp only [Option.map_none, Option.elim, mul_zero]
      | some i =>
          simp only [Option.map_some, Option.elim]
          rw [sums_toABPPrefix B x d (Nat.le_of_succ_le hd) v, mul_comm]
          simp only [ABP.Label.value, Polynomial.aeval_X]

private theorem value_toABPPrefix_full {F : Type*} [CommSemiring F] {S : Type*} [CommSemiring S]
    [Algebra F S] {N : ℕ} (B : LayeredVarABP (Fin N)) (x : Fin N → S) :
    (toABPPrefix F B B.length le_rfl).value (fun l => l.value x) = B.evalAt x := by
  rw [LabelledBP.value, evalAt_eq_prefixVecAt]
  rcases B with ⟨_ | L, ls, su, tu, el⟩
  · rw [prefixVecAt_zero]
    rfl
  · dsimp only [toABPPrefix, prefixNodes]
    rw [source_addNodes_of_eq_one _ tu]
    exact sums_toABPPrefix ⟨L + 1, ls, su, tu, el⟩ x (L + 1) le_rfl _

/-- `toABP` preserves evaluation at every point `x : Fin N → S` in every `F`-algebra `S`. -/
@[simp]
theorem eval_toABP {F : Type*} [CommSemiring F] {S : Type*} [CommSemiring S] [Algebra F S]
    {N : ℕ} (A : LayeredVarABP (Fin N)) (x : Fin N → S) :
    (A.toABP F).eval x = A.evalAt x := by
  rw [ABP.eval, toABP, value_cast_bp, value_toABPPrefix_full, evalAt_reverse]

/-- Over `MvPolynomial (Fin N) R`, evaluating `A.toABP R` at the variables `MvPolynomial.X`
recovers `A.eval (R := R)` identically. -/
theorem eval_toABP_X {R : Type*} [CommSemiring R] {N : ℕ} (A : LayeredVarABP (Fin N)) :
    (A.toABP R).eval (MvPolynomial.X (R := R)) = A.eval (R := R) := by
  rw [eval_eq_evalAt]
  exact eval_toABP A (MvPolynomial.X (R := R))

end Cslib.BranchingPrograms.LayeredVarABP
