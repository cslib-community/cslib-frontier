/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import CslibFrontier.Computability.Complexity.Problems.VectorPartition.PiecewiseQuasipoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector Partition Functions as Binary Polynomial-Time Piecewise Quasipolynomials

This module proves that for every fixed nonnegative integer matrix `A : Matrix (Fin d) (Fin m) ℕ`
with no zero columns, the vector partition function `b ↦ #{x : Fin m → ℕ | A x = b}` is represented
by a `PiecewiseQuasipoly d` (a finite sum of possibly overlapping `QuasiPiece`s) and is computable
in polynomial time in binary encoding as a function of the right-hand side `b`.

## Main definitions

- `Cslib.Complexity.VectorPartition.vectorPartitionCount`: the exact vector partition count
  `#{x : Fin m → ℕ | A x = b}` for a nonnegative integer matrix `A` with no zero columns.

## Main results

- `Cslib.Complexity.VectorPartition.vectorPartitionCount_eq_ncard`: equates
  `vectorPartitionCount A b` with the `Set.ncard` of the unrestricted solution set
  `{x : Fin m → ℕ | ∀ i, ∑ j, (A i j : ℤ) * (x j : ℤ) = b i}` when `A` has no zero columns.
- `Cslib.Complexity.VectorPartition.exists_piecewiseQuasipoly_vectorPartition`: represents
  `vectorPartitionCount A` as a `PiecewiseQuasipoly d` supported on the nonnegative orthant.
- `Cslib.Complexity.VectorPartition.PiecewiseQuasipoly.computableInPolyTime_evalList`: evaluates
  any fixed integer-valued `PiecewiseQuasipoly d` in binary polynomial time.
- `Cslib.Complexity.VectorPartition.computableInPolyTime_vectorPartitionCount`: fixed-matrix
  binary polynomial-time computability of `vectorPartitionCount A` as a function of `b` (an
  original corollary of `exists_piecewiseQuasipoly_vectorPartition` and
  `PiecewiseQuasipoly.computableInPolyTime_evalList`).

## References

Piecewise quasipolynomiality of vector partition functions is classical (e.g., Sturmfels,
*On vector partition functions*, J. Combin. Theory Ser. A 72 (1995), 302–309, for general integer
matrices with `ker A ∩ ℝ_{≥0}^m = {0}` and explicit chamber complexes). The formalization here is
self-contained for nonnegative matrices with no zero columns and proves fixed-`A` binary
polynomial-time evaluation directly from the piece-list representation.
-/

public section

namespace Cslib.Complexity.VectorPartition

open Finset MvPolynomial Turing.MultiTapeTM

/-! ### Vector Partition Functions are Piecewise Quasipolynomials -/

/-- Exact vector partition count `#{x : Fin m → ℕ | A x = b}` for a matrix `A` whose every column
has a strictly positive entry (guaranteeing finiteness of the solution set). -/
@[expose] noncomputable def vectorPartitionCount {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℕ)
    (b : Fin d → ℤ) : ℕ :=
  open Classical in
  let B : ℕ := (Finset.univ.image fun i : Fin d => (b i).toNat).sup id
  ((Fintype.piFinset fun _ : Fin m => Finset.range (B + 1)).filter fun x =>
    ∀ i : Fin d, ∑ j : Fin m, (A i j : ℤ) * (x j : ℤ) = b i).card

/-- When every column of `A` has a strictly positive entry, `vectorPartitionCount A b` equals the
cardinality (`Set.ncard`) of the unrestricted solution set
`{x : Fin m → ℕ | ∀ i, ∑ j, (A i j : ℤ) * (x j : ℤ) = b i}`. -/
theorem vectorPartitionCount_eq_ncard {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℕ)
    (hcol : ∀ j : Fin m, ∃ i : Fin d, 0 < A i j) (b : Fin d → ℤ) :
    vectorPartitionCount A b =
      {x : Fin m → ℕ | ∀ i : Fin d, ∑ j : Fin m, (A i j : ℤ) * (x j : ℤ) = b i}.ncard := by
  classical
  let B : ℕ := (Finset.univ.image fun i : Fin d => (b i).toNat).sup id
  have hset :
      ({x : Fin m → ℕ | ∀ i : Fin d, ∑ j : Fin m, (A i j : ℤ) * (x j : ℤ) = b i} : Set _) =
        ↑((Fintype.piFinset fun _ : Fin m => Finset.range (B + 1)).filter fun x =>
          ∀ i : Fin d, ∑ j : Fin m, (A i j : ℤ) * (x j : ℤ) = b i) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range, iff_and_self]
    intro heq j
    obtain ⟨i₁, hi₁⟩ := hcol j
    have hterm : (A i₁ j : ℤ) * (x j : ℤ) ≤
        ∑ j' : Fin m, (A i₁ j' : ℤ) * (x j' : ℤ) :=
      Finset.single_le_sum
        (f := fun j' : Fin m => (A i₁ j' : ℤ) * (x j' : ℤ))
        (fun j' _ => by positivity) (Finset.mem_univ j)
    have h1 := heq i₁
    have hle1 : x j ≤ (b i₁).toNat := by
      have : (x j : ℤ) ≤ (A i₁ j : ℤ) * (x j : ℤ) := by nlinarith
      omega
    have hleB : (b i₁).toNat ≤ B :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, rfl⟩)
    exact Nat.lt_succ_of_le (le_trans hle1 hleB)
  rw [hset, Set.ncard_coe_finset]
  rfl

/-- Every fixed nonnegative integer matrix `A : Matrix (Fin d) (Fin m) ℕ` with no zero columns
has a `PiecewiseQuasipoly d` computing `vectorPartitionCount A b` on all `b : Fin d → ℤ`, with
every piece supported on the nonnegative orthant `∀ i, 0 ≤ b i`. -/
theorem exists_piecewiseQuasipoly_vectorPartition {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℕ)
    (hcol : ∀ j : Fin m, ∃ i : Fin d, 0 < A i j) :
    ∃ Q : PiecewiseQuasipoly d,
      (∀ pc ∈ Q, ∀ b, pc.matches b → ∀ i, 0 ≤ b i) ∧
      ∀ b : Fin d → ℤ, PiecewiseQuasipoly.eval Q b = (vectorPartitionCount A b : ℚ) := by
  induction m with
  | zero =>
    let ineqs : List (AffineIneq d) :=
      (Finset.univ : Finset (Fin d)).toList.flatMap fun i =>
        [{ coeffs := fun k => if k = i then 1 else 0, const := 0 },
         { coeffs := fun k => if k = i then -1 else 0, const := 0 }]
    let pc : QuasiPiece d :=
      { ineqs := ineqs, modulus := 1, modulus_pos := Nat.zero_lt_one,
        res := fun _ => 0, poly := 1 }
    have hmatch : ∀ b : Fin d → ℤ, pc.matches b ↔ ∀ i : Fin d, b i = 0 := by
      intro b
      simp only [QuasiPiece.matches, pc, ineqs, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false, Nat.cast_one,
        Int.emod_one, Nat.cast_zero, implies_true, and_true, AffineIneq.holds,
        AffineIneq.eval]
      constructor
      · intro h i
        have h1 := h _ ⟨i, Or.inl rfl⟩
        have h2 := h _ ⟨i, Or.inr rfl⟩
        simp only [ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, add_zero] at h1 h2
        omega
      · intro h q ⟨i, hq⟩
        rcases hq with rfl | rfl <;>
          simp [h i]
    refine ⟨[pc], fun q hq b hm i => by
      simp only [List.mem_singleton] at hq; subst hq; rw [(hmatch b).mp hm i], fun b => ?_⟩
    simp only [PiecewiseQuasipoly.eval, List.map_singleton, List.sum_singleton,
      QuasiPiece.eval, hmatch, vectorPartitionCount]
    classical
    by_cases h0 : ∀ i : Fin d, b i = 0
    · simp only [h0, implies_true, ↓reduceIte, pc, map_one]
      have huniq : (Fintype.piFinset fun _ : Fin 0 => Finset.range
          ((Finset.univ.image fun _ : Fin d => (0 : ℤ).toNat).sup id + 1)).filter
          (fun x => ∀ i : Fin d, ∑ j : Fin 0, (A i j : ℤ) * (x j : ℤ) = 0) = {Fin.elim0} := by
        ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => i.elim0,
          fun _ => ⟨fun i => i.elim0, fun _ => by simp⟩⟩
      rw [huniq, Finset.card_singleton, Nat.cast_one]
    · simp only [h0, ↓reduceIte]
      have hemp : (Fintype.piFinset fun _ : Fin 0 => Finset.range
          ((Finset.univ.image fun i : Fin d => (b i).toNat).sup id + 1)).filter
          (fun x => ∀ i : Fin d, ∑ j : Fin 0, (A i j : ℤ) * (x j : ℤ) = b i) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h; exact h0 fun i => (by simpa using h i : (0 : ℤ) = b i).symm
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  | succ m ih =>
    let A' : Matrix (Fin d) (Fin m) ℕ := fun i j => A i j.castSucc
    let v : Fin d → ℕ := fun i => A i (Fin.last m)
    obtain ⟨Q', hQ'_nn, hQ'_eval⟩ := ih A' (fun j => hcol j.castSucc)
    obtain ⟨i₀, hv₀⟩ := hcol (Fin.last m)
    -- Apply `QuasiPiece.exists_raySum` to each piece `pc ∈ Q'` and restrict the resulting pieces
    -- to `∀ i, 0 ≤ b i`!
    let nnIneqs : List (AffineIneq d) :=
      (Finset.univ : Finset (Fin d)).toList.map fun i =>
        { coeffs := fun k => if k = i then 1 else 0, const := 0 }
    have hnn_iff : ∀ b : Fin d → ℤ, (∀ q ∈ nnIneqs, q.holds b) ↔ ∀ i : Fin d, 0 ≤ b i := by
      intro b
      simp only [nnIneqs, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, AffineIneq.holds, AffineIneq.eval,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]
    have hstep_each : ∀ pc ∈ Q', ∃ Qp : PiecewiseQuasipoly d,
        (∀ q ∈ Qp, ∀ b, q.matches b → ∀ i, 0 ≤ b i) ∧
        ∀ b : Fin d → ℤ, PiecewiseQuasipoly.eval Qp b =
          if ∀ i, 0 ≤ b i then
            ∑ k ∈ Finset.range ((b i₀).toNat + 1),
              pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ))
          else 0 := by
      intro pc hpc
      obtain ⟨Qp0, hQp0⟩ := pc.exists_raySum v hv₀ (fun b hm => hQ'_nn pc hpc b hm i₀)
      let Qp : PiecewiseQuasipoly d := Qp0.map fun q => { q with ineqs := nnIneqs ++ q.ineqs }
      refine ⟨Qp, fun q hq b hm => ?_, fun b => ?_⟩
      · rcases List.mem_map.mp hq with ⟨q₀, _, rfl⟩
        exact (hnn_iff b).mp fun r hr => hm.1 r (List.mem_append_left _ hr)
      · have hres : PiecewiseQuasipoly.eval Qp b =
            if ∀ i, 0 ≤ b i then PiecewiseQuasipoly.eval Qp0 b else 0 := by
          clear hQp0
          induction Qp0 with
          | nil => simp [Qp]
          | cons q₀ tl ih_q =>
            simp only [Qp, List.map_cons, PiecewiseQuasipoly.eval_cons] at ih_q ⊢
            rw [ih_q]
            by_cases hnn : ∀ i, 0 ≤ b i
            · simp only [hnn, implies_true, ↓reduceIte]
              congr 1
              have hiff : ({ q₀ with ineqs := nnIneqs ++ q₀.ineqs } : QuasiPiece d).matches b ↔
                  q₀.matches b := by
                simp only [QuasiPiece.matches, List.mem_append]
                exact ⟨fun ⟨h1, h2⟩ => ⟨fun r hr => h1 r (Or.inr hr), h2⟩,
                       fun ⟨h1, h2⟩ => ⟨fun r hr => hr.elim ((hnn_iff b).mpr hnn r) (h1 r), h2⟩⟩
              simp only [QuasiPiece.eval]
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd (hiff.mp h1) h2
              · exact absurd (hiff.mpr h2) h1
              · rfl
            · simp only [hnn, ↓reduceIte, add_zero]
              have hnm : ¬ ({ q₀ with ineqs := nnIneqs ++ q₀.ineqs } : QuasiPiece d).matches b :=
                fun hm => hnn ((hnn_iff b).mp fun r hr => hm.1 r (List.mem_append_left _ hr))
              simp only [QuasiPiece.eval, hnm, ↓reduceIte]
        rw [hres, hQp0 b]
        by_cases hnn : ∀ i, 0 ≤ b i
        · simp [hnn]
        · simp [hnn]
    choose fQ hfQ_nn hfQ_eval using hstep_each
    let Q : PiecewiseQuasipoly d := Q'.attach.flatMap fun p => fQ p.val p.property
    refine ⟨Q, ?_, ?_⟩
    · intro q hq b hm
      simp only [Q, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hq
      rcases hq with ⟨pc, hpc, hq'⟩
      exact hfQ_nn pc hpc q hq' b hm
    · intro b
      rw [PiecewiseQuasipoly.eval_flatMap]
      have hQ_eq : (Q'.attach.map fun p => PiecewiseQuasipoly.eval (fQ p.val p.property) b).sum =
          if ∀ i, 0 ≤ b i then
            ∑ k ∈ Finset.range ((b i₀).toNat + 1),
              PiecewiseQuasipoly.eval Q' (fun i => b i - (k : ℤ) * (v i : ℤ))
          else 0 := by
        simp_rw [hfQ_eval]
        by_cases hnn : ∀ i, 0 ≤ b i
        · simp only [hnn, implies_true, ↓reduceIte]
          have hswap : ∀ (l : List (QuasiPiece d)),
              (l.map fun pc => ∑ k ∈ Finset.range ((b i₀).toNat + 1),
                pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ))).sum =
              ∑ k ∈ Finset.range ((b i₀).toNat + 1),
                (l.map fun pc => pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ))).sum := by
            intro l; induction l with
            | nil => simp
            | cons pc tl ih_l =>
              rw [List.map_cons, List.sum_cons, ih_l, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by simp
          have hatt : ∀ (l : List (QuasiPiece d)),
              (l.attach.map fun p => ∑ k ∈ Finset.range ((b i₀).toNat + 1),
                p.val.eval (fun i => b i - (k : ℤ) * (v i : ℤ))) =
              l.map fun pc => ∑ k ∈ Finset.range ((b i₀).toNat + 1),
                pc.eval (fun i => b i - (k : ℤ) * (v i : ℤ)) := by
            intro l; induction l with
            | nil => rfl
            | cons a tl _ => simp
          rw [hatt Q', hswap Q']
          rfl
        · simp only [hnn, ↓reduceIte]
          exact List.sum_eq_zero fun x hx => by
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
      rw [hQ_eq]
      simp_rw [hQ'_eval]
      -- Match the combinatorial vector partition count by conditioning on `x (Fin.last m) = k`!
      classical
      by_cases hnn : ∀ i, 0 ≤ b i
      · simp only [hnn, implies_true, ↓reduceIte, ← Nat.cast_sum]
        congr 1
        simp only [vectorPartitionCount]
        set B := (Finset.univ.image fun i : Fin d => (b i).toNat).sup id
        have hfib : ((Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (B + 1)).filter fun x =>
              ∀ i : Fin d, ∑ j : Fin (m + 1), (A i j : ℤ) * (x j : ℤ) = b i).card =
            ∑ k ∈ Finset.range ((b i₀).toNat + 1),
              (((Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (B + 1)).filter fun x =>
                ∀ i : Fin d, ∑ j : Fin (m + 1), (A i j : ℤ) * (x j : ℤ) = b i).filter
                fun x => x (Fin.last m) = k).card := by
          rw [Finset.card_eq_sum_card_fiberwise
            (f := fun x : Fin (m + 1) → ℕ => x (Fin.last m))
            (t := Finset.range ((b i₀).toNat + 1))]
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, heq⟩
          have h1 := heq i₀
          rw [Fin.sum_univ_castSucc] at h1
          have hnn1 : (0 : ℤ) ≤ ∑ j : Fin m, (A i₀ j.castSucc : ℤ) * (x j.castSucc : ℤ) :=
            Finset.sum_nonneg fun j _ => by positivity
          have hle : x (Fin.last m) ≤ (b i₀).toNat := by
            have h2 : (A i₀ (Fin.last m) : ℤ) * (x (Fin.last m) : ℤ) ≤ b i₀ := by linarith
            have h3 : (x (Fin.last m) : ℤ) ≤ (A i₀ (Fin.last m) : ℤ) * (x (Fin.last m) : ℤ) := by
              nlinarith
            omega
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        rw [hfib]
        refine Finset.sum_congr rfl fun k hk => ?_
        -- Biject `x : Fin (m + 1) → ℕ` with `x (Fin.last m) = k` with `x' : Fin m → ℕ`.
        symm
        refine Finset.card_bij (fun x _ => Fin.init x) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hx', hlast⟩
          rcases Finset.mem_filter.mp hx' with ⟨_, heq⟩
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, fun i => ?_⟩
          · -- Bound `x j.castSucc ≤ max_i (b i - k * v i).toNat`.
            obtain ⟨i₁, hi₁⟩ := hcol j.castSucc
            have h1 := heq i₁
            rw [Fin.sum_univ_castSucc, hlast] at h1
            have hterm : (A i₁ j.castSucc : ℤ) * (x j.castSucc : ℤ) ≤
                ∑ j' : Fin m, (A i₁ j'.castSucc : ℤ) * (x j'.castSucc : ℤ) :=
              Finset.single_le_sum
                (f := fun j' : Fin m => (A i₁ j'.castSucc : ℤ) * (x j'.castSucc : ℤ))
                (fun j' _ => by positivity) (Finset.mem_univ j)
            have hle1 : x j.castSucc ≤ (b i₁ - (k : ℤ) * (v i₁ : ℤ)).toNat := by
              have hcomm : (A i₁ (Fin.last m) : ℤ) * (k : ℤ) = (k : ℤ) * (v i₁ : ℤ) := mul_comm _ _
              have : (x j.castSucc : ℤ) ≤ (A i₁ j.castSucc : ℤ) * (x j.castSucc : ℤ) := by nlinarith
              omega
            have hleB : (b i₁ - (k : ℤ) * (v i₁ : ℤ)).toNat ≤
                (Finset.univ.image fun i : Fin d => (b i - (k : ℤ) * (v i : ℤ)).toNat).sup id :=
              Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, rfl⟩)
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hle1 hleB))
          · have h1 := heq i
            rw [Fin.sum_univ_castSucc, hlast] at h1
            simp only [A', v, Fin.init]; linarith
        · intro x₁ hx₁ x₂ hx₂ heq
          have hl1 := (Finset.mem_filter.mp hx₁).2
          have hl2 := (Finset.mem_filter.mp hx₂).2
          funext j
          refine Fin.lastCases (hl1.trans hl2.symm) (fun j' => congrFun heq j') j
        · intro x' hx'
          rcases Finset.mem_filter.mp hx' with ⟨_, heq'⟩
          let x : Fin (m + 1) → ℕ := Fin.snoc x' k
          have hx_eq : ∀ i : Fin d, ∑ j : Fin (m + 1), (A i j : ℤ) * (x j : ℤ) = b i := fun i => by
            rw [Fin.sum_univ_castSucc]
            simp only [x, Fin.snoc_castSucc, Fin.snoc_last]
            have := heq' i; simp only [A', v] at this; linarith
          have hx_mem : x ∈ Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (B + 1) := by
            rw [Fintype.mem_piFinset]
            intro j
            obtain ⟨i₁, hi₁⟩ := hcol j
            have h1 := hx_eq i₁
            have hterm : (A i₁ j : ℤ) * (x j : ℤ) ≤
              ∑ j' : Fin (m + 1), (A i₁ j' : ℤ) * (x j' : ℤ) :=
              Finset.single_le_sum
                (f := fun j' : Fin (m + 1) => (A i₁ j' : ℤ) * (x j' : ℤ))
                (fun j' _ => by positivity) (Finset.mem_univ j)
            have hle1 : x j ≤ (b i₁).toNat := by
              have : (x j : ℤ) ≤ (A i₁ j : ℤ) * (x j : ℤ) := by nlinarith
              omega
            have hleB : (b i₁).toNat ≤ B :=
              Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, rfl⟩)
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hle1 hleB))
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx_mem, hx_eq⟩,
            Fin.snoc_last _ _⟩,
            Fin.init_snoc _ _⟩
      · simp only [hnn, ↓reduceIte]
        have hemp : vectorPartitionCount A b = 0 := by
          simp only [vectorPartitionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ heq
          apply hnn; intro i
          rw [← heq i]
          exact Finset.sum_nonneg fun j _ => by positivity
        rw [hemp, Nat.cast_zero]

/-! ### Binary polynomial-time evaluation of any fixed `PiecewiseQuasipoly d` -/

/-- Exact binary integer division by a fixed positive natural constant `D > 0`
(for `z : ℤ` divisible by `D`, computes `z / D` in binary polynomial time). -/
private theorem computableInPolyTime_intBin_tdivNat (D : ℕ) :
    ComputableInPolyTime
      (fun z : ℤ => if z < 0 then -((z.natAbs / D : ℕ) : ℤ) else ((z.natAbs / D : ℕ) : ℤ))
      encIntBin encIntBin := by
  have hq : ComputableInPolyTime (fun z : ℤ => z.natAbs / D) encIntBin encNat :=
    ComputableInPolyTime.binary_div' ComputableInPolyTime.intBin_natAbs (.const D)
  exact (ComputableInPolyTime.intBin_signMagnitude' ComputableInPolyTime.intBin_isNeg hq).of_enc_eq
    fun z => congrArg encIntBin (by simp)

private theorem int_tdiv_nat_eq_of_dvd {z : ℤ} {D : ℕ} (hD : 0 < D) (hdvd : (D : ℤ) ∣ z) :
    (if z < 0 then -((z.natAbs / D : ℕ) : ℤ) else ((z.natAbs / D : ℕ) : ℤ)) = z / (D : ℤ) := by
  rcases hdvd with ⟨k, rfl⟩
  have hDpos : (0 : ℤ) < D := Nat.cast_pos.mpr hD
  rw [Int.mul_ediv_cancel_left k (ne_of_gt hDpos)]
  have habs : ((D : ℤ) * k).natAbs = D * k.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [habs, Nat.mul_div_right _ hD]
  by_cases hk : k < 0
  · have hneg : (D : ℤ) * k < 0 := mul_neg_of_pos_of_neg hDpos hk
    simp only [hneg, ↓reduceIte, Int.ofNat_natAbs_of_nonpos hk.le, neg_neg]
  · have hnn : 0 ≤ (D : ℤ) * k := mul_nonneg hDpos.le (not_lt.mp hk)
    have hnot : ¬ (D : ℤ) * k < 0 := not_lt.mpr hnn
    simp only [hnot, ↓reduceIte, Int.natAbs_of_nonneg (not_lt.mp hk)]

/-- Clear denominators of a rational multivariate polynomial `P : MvPolynomial (Fin d) ℚ` to a
single fixed positive integer `D` and integer polynomial `P_int : MvPolynomial (Fin d) ℤ`. -/
private theorem exists_clear_denom_mvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℚ) :
    ∃ (D : ℕ) (P_int : MvPolynomial (Fin d) ℤ), 0 < D ∧
      ∀ b : Fin d → ℤ,
        MvPolynomial.eval (fun i => (b i : ℚ)) P =
          (MvPolynomial.eval b P_int : ℚ) / (D : ℚ) := by
  let D : ℕ := ∏ s ∈ P.support, (P.coeff s).den
  have hD : 0 < D := Finset.prod_pos fun s _ => (P.coeff s).pos
  let P_int : MvPolynomial (Fin d) ℤ :=
    ∑ s ∈ P.support, MvPolynomial.monomial s ((P.coeff s).num * ((D / (P.coeff s).den : ℕ) : ℤ))
  refine ⟨D, P_int, hD, fun b => ?_⟩
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD)
  rw [eq_div_iff hDne]
  conv_lhs => rw [MvPolynomial.eval_eq']
  simp only [P_int, map_sum, MvPolynomial.eval_monomial]
  rw [Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdvd : (P.coeff s).den ∣ D := Finset.dvd_prod_of_mem (fun t => (P.coeff t).den) hs
  have hq : (P.coeff s) * (D : ℚ) = ((P.coeff s).num : ℚ) * ((D / (P.coeff s).den : ℕ) : ℚ) := by
    have hmul : (P.coeff s).den * (D / (P.coeff s).den) = D := Nat.mul_div_cancel' hdvd
    have hden_ne : ((P.coeff s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (P.coeff s).pos)
    conv_lhs => rw [← Rat.num_div_den (P.coeff s)]
    rw [div_mul_eq_mul_div, eq_comm, eq_div_iff hden_ne]
    have hcast : ((P.coeff s).den : ℚ) * ((D / (P.coeff s).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul
    linear_combination ((P.coeff s).num : ℚ) * hcast
  calc P.coeff s * (∏ i : Fin d, (b i : ℚ) ^ s i) * (D : ℚ)
    _ = (P.coeff s * (D : ℚ)) * ∏ i : Fin d, (b i : ℚ) ^ s i := by ring
    _ = ((P.coeff s).num : ℚ) * ((D / (P.coeff s).den : ℕ) : ℚ) *
          ∏ i : Fin d, (b i : ℚ) ^ s i := by rw [hq]
    _ = ((P.coeff s).num : ℚ) * ((D / (P.coeff s).den : ℕ) : ℚ) *
          ∏ i ∈ s.support, (b i : ℚ) ^ s i := by
        congr 1
        exact (Finsupp.prod_fintype s (fun i k => (b i : ℚ) ^ k) (fun _ => pow_zero _)).symm

/-- Evaluate a fixed integer multivariate polynomial `P : MvPolynomial (Fin d) ℤ` on `List ℤ`
in binary polynomial time (`encList encIntBin → encIntBin`). -/
private theorem computableInPolyTime_eval_mvPolyInt {d : ℕ} (P : MvPolynomial (Fin d) ℤ) :
    ComputableInPolyTime
      (fun l : List ℤ => MvPolynomial.eval (fun i : Fin d => l.getD i.val 0) P)
      (encList encIntBin) encIntBin := by
  have hcoord : ∀ i : Fin d,
      ComputableInPolyTime (fun l : List ℤ => l.getD i.val 0) (encList encIntBin) encIntBin :=
    fun i => ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id') (.const i.val) 0
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using (ComputableInPolyTime.const a (encIn := encList encIntBin) (encOut := encIntBin))
  | add p₁ p₂ ih₁ ih₂ =>
    simpa only [map_add] using ComputableInPolyTime.intBin_add' ih₁ ih₂
  | mul_X p i ih =>
    simpa only [map_mul, MvPolynomial.eval_X] using
      ComputableInPolyTime.intBin_mul' ih (hcoord i)

/-- Every fixed `PiecewiseQuasipoly d` whose value on every `b : Fin d → ℤ` is an integer
`f b : ℤ` is computable in binary polynomial time (`encList encIntBin → encIntBin`). -/
theorem PiecewiseQuasipoly.computableInPolyTime_evalList {d : ℕ} (Q : PiecewiseQuasipoly d)
    (f : (Fin d → ℤ) → ℤ)
    (hf : ∀ b : Fin d → ℤ, PiecewiseQuasipoly.eval Q b = (f b : ℚ)) :
    ComputableInPolyTime (fun l : List ℤ => f (fun i : Fin d => l.getD i.val 0))
      (encList encIntBin) encIntBin := by
  -- Clear denominators across all pieces of `Q` to a single common positive integer `D_all`.
  choose Ds Ps hDs hPs using fun pc : QuasiPiece d => exists_clear_denom_mvPoly pc.poly
  let D_all : ℕ := (Q.map Ds).prod
  have hD_all : 0 < D_all := by
    refine List.prod_pos fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨pc, _, rfl⟩; exact hDs pc
  -- For each piece `pc`, compute `(if pc.matches b then (D_all / Ds pc) * Ps pc b else 0) : ℤ`
  -- in binary polynomial time.
  have hcoord : ∀ i : Fin d,
      ComputableInPolyTime (fun l : List ℤ => l.getD i.val 0) (encList encIntBin) encIntBin :=
    fun i => ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id') (.const i.val) 0
  have hineq_poly : ∀ q : AffineIneq d,
      ComputableInPolyTime (fun l : List ℤ => decide (q.holds (fun i => l.getD i.val 0)))
        (encList encIntBin) encBool := by
    intro q
    have hsum : ComputableInPolyTime
        (fun l : List ℤ => ∑ i : Fin d, q.coeffs i * l.getD i.val 0)
        (encList encIntBin) encIntBin := by
      -- Prove for any finite `s : Finset (Fin d)` by `Finset.induction`.
      have hfin : ∀ s : Finset (Fin d),
          ComputableInPolyTime (fun l : List ℤ => ∑ i ∈ s, q.coeffs i * l.getD i.val 0)
            (encList encIntBin) encIntBin := by
        intro s; induction s using Finset.cons_induction with
        | empty => simpa using ComputableInPolyTime.const (0 : ℤ)
        | cons a s' ha ih =>
          simpa only [Finset.sum_cons] using ComputableInPolyTime.intBin_add'
            (ComputableInPolyTime.intBin_mul' (.const (q.coeffs a)) (hcoord a)) ih
      exact hfin Finset.univ
    have hev : ComputableInPolyTime (fun l : List ℤ => q.eval (fun i => l.getD i.val 0))
        (encList encIntBin) encIntBin :=
      ComputableInPolyTime.intBin_add' hsum (.const q.const)
    exact ComputableInPolyTime.intBin_le' (.const 0) hev
  have hmatch_poly : ∀ pc : QuasiPiece d,
      ComputableInPolyTime (fun l : List ℤ => decide (pc.matches (fun i => l.getD i.val 0)))
        (encList encIntBin) encBool := by
    intro pc
    have h1 : ComputableInPolyTime
        (fun l : List ℤ => pc.ineqs.all fun q => decide (q.holds (fun i => l.getD i.val 0)))
        (encList encIntBin) encBool := by
      induction pc.ineqs with
      | nil => simpa using ComputableInPolyTime.const true
      | cons q tl ih =>
        simpa only [List.all_cons] using
          ComputableInPolyTime.bool_and' (hineq_poly q) ih
    have h2 : ComputableInPolyTime
        (fun l : List ℤ => (Finset.univ : Finset (Fin d)).toList.all fun i =>
          decide (((l.getD i.val 0) % (pc.modulus : ℤ)).toNat = pc.res i))
        (encList encIntBin) encBool := by
      have hmod : ∀ i : Fin d, ComputableInPolyTime
          (fun l : List ℤ => decide (((l.getD i.val 0) % (pc.modulus : ℤ)).toNat = pc.res i))
          (encList encIntBin) encBool := fun i => by
        have hm := ComputableInPolyTime.intBin_emodNat' (hcoord i) (.const pc.modulus)
        exact (ComputableInPolyTime.beq hm (.const (pc.res i))).of_enc_eq fun _ =>
          congrArg encBool (by rw [Bool.eq_iff_iff]; simp)
      have hall : ∀ (ls : List (Fin d)), ComputableInPolyTime
          (fun l : List ℤ => ls.all fun i =>
            decide (((l.getD i.val 0) % (pc.modulus : ℤ)).toNat = pc.res i))
          (encList encIntBin) encBool := by
        intro ls; induction ls with
        | nil => simpa using ComputableInPolyTime.const true
        | cons a tl ih =>
          simpa only [List.all_cons] using ComputableInPolyTime.bool_and' (hmod a) ih
      exact hall _
    have hboth := ComputableInPolyTime.bool_and' h1 h2
    refine hboth.of_enc_eq fun l => congrArg encBool ?_
    rw [Bool.eq_iff_iff, Bool.and_eq_true, List.all_eq_true, List.all_eq_true, decide_eq_true_eq]
    simp only [QuasiPiece.matches, decide_eq_true_eq, Finset.mem_toList, Finset.mem_univ,
      true_imp_iff]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    have hnn := Int.emod_nonneg (l.getD i.val 0) (ne_of_gt (Nat.cast_pos.mpr pc.modulus_pos))
    constructor
    · intro h; rw [h, Int.toNat_natCast]
    · intro h; rw [← Int.toNat_of_nonneg hnn, h]
  let scaledSum (l : List ℤ) : ℤ :=
    (Q.map fun pc =>
      if pc.matches (fun i => l.getD i.val 0) then
        ((D_all / Ds pc : ℕ) : ℤ) * MvPolynomial.eval (fun i => l.getD i.val 0) (Ps pc)
      else 0).sum
  have hscaled_poly : ComputableInPolyTime scaledSum (encList encIntBin) encIntBin := by
    have hgen : ∀ (L : List (QuasiPiece d)),
        ComputableInPolyTime (fun l : List ℤ =>
          (L.map fun pc =>
            if pc.matches (fun i => l.getD i.val 0) then
              ((D_all / Ds pc : ℕ) : ℤ) * MvPolynomial.eval (fun i => l.getD i.val 0) (Ps pc)
            else 0).sum) (encList encIntBin) encIntBin := by
      intro L; induction L with
      | nil => simpa using ComputableInPolyTime.const (0 : ℤ)
      | cons pc tl ih =>
        have hpc_val : ComputableInPolyTime
            (fun l : List ℤ =>
              if decide (pc.matches (fun i => l.getD i.val 0)) then
                ((D_all / Ds pc : ℕ) : ℤ) * MvPolynomial.eval (fun i => l.getD i.val 0) (Ps pc)
              else 0) (encList encIntBin) encIntBin :=
          ComputableInPolyTime.ite' (hmatch_poly pc)
            (ComputableInPolyTime.intBin_mul' (.const ((D_all / Ds pc : ℕ) : ℤ))
              (computableInPolyTime_eval_mvPolyInt (Ps pc)))
            (.const 0)
        simpa only [List.map_cons, List.sum_cons, decide_eq_true_eq] using
          ComputableInPolyTime.intBin_add' hpc_val ih
    exact hgen Q
  -- Show `scaledSum l = (D_all : ℤ) * f (fun i => l.getD i.1 0)` for every `l`.
  have hscaled_eq : ∀ l : List ℤ, scaledSum l = (D_all : ℤ) * f (fun i => l.getD i.val 0) := by
    intro l
    set b : Fin d → ℤ := fun i => l.getD i.val 0
    have hQ := hf b
    have hD_ne : (D_all : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_all)
    have hcast : (scaledSum l : ℚ) = (D_all : ℚ) * PiecewiseQuasipoly.eval Q b := by
      simp only [scaledSum, PiecewiseQuasipoly.eval]
      have hgen : ∀ (L : List (QuasiPiece d)), (∀ pc ∈ L, Ds pc ∣ D_all) →
          (((L.map fun pc =>
              if pc.matches b then ((D_all / Ds pc : ℕ) : ℤ) * MvPolynomial.eval b (Ps pc)
              else 0).sum : ℤ) : ℚ) =
            (D_all : ℚ) * (L.map fun pc => pc.eval b).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons pc tl ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.cast_add, mul_add,
            ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          congr 1
          simp only [QuasiPiece.eval]
          split_ifs
          · rw [hPs pc b]
            have hdvd := hL pc List.mem_cons_self
            have hmul : Ds pc * (D_all / Ds pc) = D_all := Nat.mul_div_cancel' hdvd
            have hds_ne : (Ds pc : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hDs pc))
            have hcast_m : (Ds pc : ℚ) * ((D_all / Ds pc : ℕ) : ℚ) = (D_all : ℚ) := by
              exact_mod_cast hmul
            rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc', eq_div_iff hds_ne]
            linear_combination (MvPolynomial.eval b (Ps pc) : ℚ) * hcast_m
          · simp
      exact hgen Q fun pc hpc => List.dvd_prod (List.mem_map.mpr ⟨pc, hpc, rfl⟩)
    rw [hQ] at hcast
    exact_mod_cast hcast
  have hcomp := (computableInPolyTime_intBin_tdivNat D_all).comp hscaled_poly
  refine hcomp.of_enc_eq fun l => congrArg encIntBin ?_
  dsimp only [Function.comp_apply]
  rw [int_tdiv_nat_eq_of_dvd hD_all ⟨f (fun i => l.getD i.val 0), hscaled_eq l⟩,
    hscaled_eq l, Int.mul_ediv_cancel_left _ (ne_of_gt (Nat.cast_pos.mpr hD_all))]

/-- **Binary polynomial-time computability of fixed-matrix vector partition functions**: for every
fixed nonnegative matrix `A : Matrix (Fin d) (Fin m) ℕ` with no zero columns,
`vectorPartitionCount A` is computable in polynomial time on binary natural-number input lists
(`encList encNat → encNat`). -/
theorem computableInPolyTime_vectorPartitionCount {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℕ)
    (hcol : ∀ j : Fin m, ∃ i : Fin d, 0 < A i j) :
    ComputableInPolyTime
      (fun l : List ℕ => vectorPartitionCount A (fun i : Fin d => (l.getD i.val 0 : ℤ)))
      (encList encNat) encNat := by
  obtain ⟨Q, _, hQ⟩ := exists_piecewiseQuasipoly_vectorPartition A hcol
  have hint := Q.computableInPolyTime_evalList (fun b => (vectorPartitionCount A b : ℤ))
    (fun b => by rw [hQ b]; push_cast; rfl)
  have hmap : ComputableInPolyTime (List.map (fun n : ℕ => (n : ℤ)))
      (encList encNat) (encList encIntBin) := by
    have := ComputableInPolyTime.mapWith (f := fun p : Unit × ℕ => (p.snd : ℤ))
      (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encUnit encNat))
      (.const ()) (ComputableInPolyTime.id')
    exact this
  have hcomp := ComputableInPolyTime.intBin_toNat.comp (hint.comp hmap)
  refine hcomp.of_enc_eq fun l => congrArg encNat ?_
  dsimp only [Function.comp_apply]
  have hget : (fun i : Fin d => (l.map fun n : ℕ => (n : ℤ)).getD i.val 0) =
      (fun i : Fin d => (l.getD i.val 0 : ℤ)) := by
    funext i
    by_cases h : i.val < l.length
    · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map, List.getD_eq_getElem _ _ h]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (not_lt.mp h)]
      rfl
  rw [hget, Int.toNat_natCast]

end Cslib.Complexity.VectorPartition
