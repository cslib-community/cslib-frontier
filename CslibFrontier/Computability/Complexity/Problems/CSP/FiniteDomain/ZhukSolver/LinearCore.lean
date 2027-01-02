/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.PolyTime.FieldOps.AffineCosetFinrank
import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
import CslibFrontier.Foundations.Data.ZMod.ValEq
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Core Multi-Coordinate Linear Solving and Affine Hull

Internal linear-algebra core for the finite-domain CSP Zhuk solver providing semantic predicates
and semantic specifications plus uniform multi-tape
`ComputableInPolyTime` certificates for:
1. Multi-coordinate linear solving (`compileMultiLinear`, `solveMultiLinear`).
2. Blockwise affine hull of `MultiPrimeCoset` lists (`multiPrimeAffineHull`).

Projection, origin shifting, and pivot hyperplane cutting live in `ZhukSolver.LinearOps`.

## Main definitions

* `Cslib.Complexity.FinCSP.ZhukSolver.quotientSolutionSet`: local quotient solution set for a
  `MultiLinearQuot` on `I`.
* `Cslib.Complexity.FinCSP.ZhukSolver.cosetEntriesLt`: uniform entry bound `< bound`
  on all prime blocks of a `MultiPrimeCoset`.
* `Cslib.Complexity.FinCSP.ZhukSolver.cosetSumFinrank`: total direction-subspace
  dimension across all prime blocks of a `MultiPrimeCoset`.

## Main results

* `Cslib.Complexity.FinCSP.ZhukSolver.solveMultiLinear_spec`,
  `Cslib.Complexity.FinCSP.ZhukSolver.solveMultiLinear_empty_constraints_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.multiPrimeAffineHull_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_solveMultiLinear`,
  `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_multiPrimeAffineHull`

## References

* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP]
-/

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Cslib.FieldOps Cslib.Logic Turing.MultiTapeTM
open Cslib.ForMathlib.ZMod (natCast_val_of_eq val_inj_of_eq)


/-- Exact local quotient solution set in `MultiPrimeAssignment (coordModuli q)`: assignments `y`
locally witnessed by a domain value at every variable `x < I.numVars` and a constraint tuple at
every `c ∈ I.constraints`. -/
@[expose] public def quotientSolutionSet (d : ℕ) (I : MultiSortedCSP) (q : MultiLinearQuot) :
    Set (MultiPrimeAssignment (coordModuli q)) :=
  {y | (∀ x : Fin I.numVars, ∃ a ∈ I.domSet d x.val,
         ∀ k : Fin (coordModuli q).length,
           let c := q[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)
           c.var = x.val → ((c.table.getD a.val 0 : ℕ) : ZMod (coordModuli q)[k]) = y k) ∧
       (∀ c ∈ I.constraints, ∃ t ∈ c.relSet d,
         ∀ i : Fin c.scope.length, ∀ k : Fin (coordModuli q).length,
           let qc := q[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)
           qc.var = c.scope[i.val] →
             ((qc.table.getD (t i).val 0 : ℕ) : ZMod (coordModuli q)[k]) = y k)}

/-- Uniform numeric entry bound on a `MultiPrimeCoset`: every block prime is `≤ bound`, and every
entry in each block's `origin` and `basis` is `< bound`. -/
@[expose] public def cosetEntriesLt (bound : ℕ) (C : MultiPrimeCoset) : Prop :=
  ∀ b ∈ C.blocks, b.prime ≤ bound ∧ b.coset.EntriesSatisfy (· < bound)

/-- Sum of `ZMod b.prime`-vector-space dimensions of the direction subspaces across all blocks of
`C` (monotonically decreasing termination measure for the Step 4 linear loop). -/
@[expose] public noncomputable def cosetSumFinrank (C : MultiPrimeCoset) : ℕ :=
  (C.blocks.map fun (b : PrimeCosetBlock) =>
    let cols := b.coords.length
    let rows : Set (Fin cols → ZMod b.prime) :=
      Set.range fun i : Fin cols =>
        decodeVec (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) cols
          (b.coset.basis.getD i.val [])
    Module.finrank (ZMod b.prime) (Submodule.span (ZMod b.prime) rows)).sum

/-- Total direction-subspace dimension of a well-formed `MultiPrimeCoset` is bounded by
`moduli.length`. -/
theorem cosetSumFinrank_le_length {moduli : List ℕ} {C : MultiPrimeCoset}
    (hprime : ∀ p ∈ moduli, p.Prime) (hwf : C.WellFormed moduli) :
    cosetSumFinrank C ≤ moduli.length := by
  have hle : cosetSumFinrank C ≤ (C.blocks.map fun b => b.coords.length).sum := by
    unfold cosetSumFinrank
    refine List.sum_le_sum fun b hb => ?_
    have hb_prime : b.prime.Prime := by
      apply hprime
      rw [← List.mem_dedup, ← hwf.2.1]
      exact List.mem_map_of_mem hb
    have : Fact b.prime.Prime := ⟨hb_prime⟩
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (ZMod b.prime))
  have hsum_coords :
      (C.blocks.map fun b => b.coords.length).sum =
        (moduli.dedup.map fun p => (coordsOf moduli p).length).sum := by
    rw [← hwf.2.1, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    dsimp only [Function.comp_apply]
    rw [(hwf.2.2 b hb).1]
  have hsum_dedup : (moduli.dedup.map fun p => (coordsOf moduli p).length).sum = moduli.length := by
    have hcount (p : ℕ) : (coordsOf moduli p).length = moduli.count p := by
      unfold coordsOf
      rw [List.length_filter_range_getD moduli 0 (fun k => decide (k = p)),
        List.count_eq_length_filter]
      refine congrArg (fun f => (moduli.filter f).length) (funext fun k => ?_)
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq])
    simp_rw [hcount]
    rw [← List.sum_toFinset _ (List.nodup_dedup moduli), List.toFinset_dedup]
    exact List.sum_toFinset_count_eq_length moduli
  exact hle.trans_eq (hsum_coords.trans hsum_dedup)

/-- Transport a `LinearCoord.eval` sum identity across a modulus equality `c.prime = p`. -/
theorem linearCoord_eval_sum_eq {m p : ℕ} (c : LinearCoord) (hcp : c.prime = p)
    (a : ℕ) (f : Fin m → ℕ) (h : c.eval a = ∑ r : Fin m, c.eval (f r)) :
    ((c.table.getD a 0 : ℕ) : ZMod p) = ∑ r : Fin m, ((c.table.getD (f r) 0 : ℕ) : ZMod p) := by
  subst hcp
  exact h

/-- Exactness of compiling a single constraint's `p`-block equations under `q`. -/
theorem compileMultiConstraintPrimeBlock_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : MultiLinearQuot} {w : (Fin m → Fin d) → Fin d} {c : MultiConstraint} {p : ℕ}
    (hm : 2 ≤ m) (hc : c.WellFormed d I.numVars) (hnd : c.scope.Nodup)
    (hdom : ∀ t ∈ c.relSet d, ∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val])
    (hpoly : IsPolymorphism w (c.relSet d)) (hq : IsValidLinearQuot d I w q) (hp : p.Prime) :
    (∀ e ∈ compileMultiConstraintPrimeBlock q c p, e.WellFormed ((coordModuli q).getD · 0)) ∧
    ∀ y : MultiPrimeAssignment (coordModuli q),
      (∀ e ∈ compileMultiConstraintPrimeBlock q c p, e.Holds (MultiPrimeAssignment.extend y)) ↔
        ∃ t ∈ c.relSet d, ∀ i : Fin c.scope.length, ∀ k : Fin (coordModuli q).length,
          let qc := q[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)
          qc.prime = p → qc.var = c.scope[i.val] →
            ((qc.table.getD (t i).val 0 : ℕ) : ZMod (coordModuli q)[k]) = y k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set ops := zmodBinOps p
  set act := (List.range q.length).filter fun k =>
    decide ((q.getD k default).prime = p) && decide ((q.getD k default).var ∈ c.scope)
  have hact_mem (k : ℕ) : k ∈ act ↔
      ∃ hk : k < q.length, (q[k]'hk).prime = p ∧ (q[k]'hk).var ∈ c.scope := by
    simp only [act, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨hk, h1, h2⟩ => ?_, fun ⟨hk, h1, h2⟩ => ?_⟩ <;>
      rw [List.getD_eq_getElem q default hk] at * <;> exact ⟨hk, h1, h2⟩
  have hmod_at {k : ℕ} (hk : k < (coordModuli q).length) : (coordModuli q)[k]'hk =
      (q[k]'(by simpa only [coordModuli, List.length_map] using hk)).prime := by
    simp only [coordModuli, List.getElem_map]
  have hcast_iff {m₁ : ℕ} (hm₁ : m₁ = p) (a : ZMod m₁) (n : ℕ) :
      (n : ZMod p) = (a.val : ZMod p) ↔ (n : ZMod m₁) = a :=
    ⟨fun h => @val_inj_of_eq _ _ ⟨hm₁ ▸ hp.ne_zero⟩ hm₁ _ _ ((natCast_val_of_eq hm₁ n).trans h),
      fun h => h ▸ (natCast_val_of_eq hm₁ n).symm⟩
  unfold compileMultiConstraintPrimeBlock
  dsimp only
  by_cases hne : c.tuples = []
  · rw [ite_eq_left (List.isEmpty_iff.mpr hne)]
    simp only [List.mem_singleton, forall_eq, MultiConstraint.relSet, Set.mem_ofPred_eq,
      hne, List.not_mem_nil, false_and, exists_false, iff_false]
    exact ⟨⟨Nat.prime_two, fun _ ht => (List.not_mem_nil ht).elim⟩,
      fun _ h => by simp [PrimeEquation.Holds] at h⟩
  rw [ite_eq_right (fun h => hne (List.isEmpty_iff.mp h))]
  by_cases hact : act = []
  · rw [ite_eq_left (List.isEmpty_iff.mpr hact)]
    simp only [List.not_mem_nil, false_implies, implies_true, true_and, true_iff]
    let ⟨t, ht, _⟩ := MultiConstraint.exists_relSet_of_mem_tuples hc
      (List.exists_mem_of_ne_nil _ hne).choose_spec
    exact fun _ => ⟨t, ht, fun i k hkp hkv => absurd ((hact_mem k.val).mpr
      ⟨by simpa only [coordModuli, List.length_map] using k.isLt,
       hkp, hkv ▸ List.getElem_mem i.isLt⟩) (by simp [hact])⟩
  rw [ite_eq_right (fun h => hact (List.isEmpty_iff.mp h))]
  have hact_spec (j : Fin act.length) := (hact_mem _).mp (List.getElem_mem j.isLt)
  let qcj (j : Fin act.length) := q[act[j.val]]'(hact_spec j).1
  let pos (j : Fin act.length) : Fin c.scope.length :=
    ⟨c.scope.idxOf (qcj j).var, List.idxOf_lt_length_of_mem (hact_spec j).2.2⟩
  let evalTuple (t : List ℕ) := act.map fun k =>
    ops.norm ((q.getD k default).table.getD (t.getD (c.scope.idxOf (q.getD k default).var) 0) 0)
  let evalRel (t : Fin c.scope.length → Fin d) (j : Fin act.length) : ZMod p :=
    (((qcj j).table.getD (t (pos j)).val 0 : ℕ) : ZMod p)
  have heval_ofFn (t : Fin c.scope.length → Fin d) (j : Fin act.length) :
      ((evalTuple (List.ofFn fun i => (t i).val)).getD j.val ops.zero : ZMod p) = evalRel t j := by
    rw [List.getD_eq_getElem _ _ (by simp [evalTuple, j.isLt])]
    simp only [evalTuple, evalRel, ops, List.getElem_map, zmodBinOps_ringLawful.toRing_norm]
    rw [List.getD_eq_getElem q default (hact_spec j).1, List.getD_eq_getElem (List.ofFn _) 0
      (by simpa only [List.length_ofFn] using (pos j).isLt), List.getElem_ofFn]
  have hrows_iff (v : Fin act.length → ZMod p) :
      (∃ r ∈ c.tuples.map evalTuple, v = fun j => (r.getD j.val ops.zero : ZMod p)) ↔
      ∃ t ∈ c.relSet d, v = evalRel t :=
    ⟨fun ⟨_, hr, hv⟩ => let ⟨_, ht, hr'⟩ := List.mem_map.mp hr
      let ⟨tf, htf, hof⟩ := MultiConstraint.exists_relSet_of_mem_tuples hc ht
      ⟨tf, htf, hv.trans (hr' ▸ hof ▸ funext (heval_ofFn tf))⟩,
     fun ⟨tf, htf, hv⟩ => ⟨_, List.mem_map_of_mem htf, hv.trans (funext (heval_ofFn tf · |>.symm))⟩⟩
  have hM := Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum hm
    (R := {v : Fin act.length → ZMod p |
      ∃ r ∈ c.tuples.map evalTuple, v = fun j => (r.getD j.val ops.zero : ZMod p)}) fun a ha => by
      choose ts hts hproj using fun r => (hrows_iff (a r)).mp (ha r)
      refine (hrows_iff _).mpr ⟨fun i => w (fun r => ts r i), hpoly ts hts, funext fun j => ?_⟩
      have hhom := linearCoord_eval_sum_eq (qcj j) (hact_spec j).2.1 _ _
        ((hq (qcj j) (List.getElem_mem (hact_spec j).1)).2.2.2.2.2 (fun r => ts r (pos j))
          fun r => List.getElem_idxOf (pos j).isLt ▸ hdom (ts r) (hts r) (pos j))
      rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl fun r _ => congrFun (hproj r) j).trans hhom.symm
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun _ _ => ⟨hp, fun _ htm => ?_⟩, fun y => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp htm
    have hj' : j < act.length := List.mem_range.mp hj
    have hklt : act[j] < (coordModuli q).length := by simp [coordModuli, (hact_spec ⟨j, hj'⟩).1]
    rw [List.getD_eq_getElem act 0 hj']
    simpa only [List.getD_eq_getElem (coordModuli q) 0 hklt] using
      (hmod_at hklt).trans (hact_spec ⟨j, hj'⟩).2.1
  · have hK := kernelBasisWord_primeEquations_holds_iff hp (List.map_eq_nil_iff.not.mpr hne)
      (fun j => act.getD j 0) (MultiPrimeAssignment.extend y) hM
    dsimp only at hK
    rw [List.getD_eq_getElem _ _ (by simp [List.length_pos_of_ne_nil hne]), List.getElem_map,
      ← List.getD_eq_getElem c.tuples [] (List.length_pos_of_ne_nil hne), List.map_map] at hK
    refine (hK.trans (hrows_iff _)).trans (exists_congr fun t => and_congr_right fun _ =>
      ⟨fun h i k hkp hkv => ?_, fun h => funext fun j => ?_⟩)
    · have hklt : k.val < q.length := by simpa only [coordModuli, List.length_map] using k.isLt
      obtain ⟨j, hj, hkj⟩ := List.mem_iff_getElem.mp
        ((hact_mem k.val).mpr ⟨hklt, hkp, hkv ▸ List.getElem_mem i.isLt⟩)
      have hpos_eq : pos ⟨j, hj⟩ = i := Fin.ext (hnd.getElem_inj_iff.mp <|
        (List.getElem_idxOf (pos ⟨j, hj⟩).isLt).trans (by simpa only [qcj, hkj] using hkv))
      have hhj := congrFun h ⟨j, hj⟩
      rw [List.getD_eq_getElem act 0 hj, hkj, MultiPrimeAssignment.val_extend y k.isLt] at hhj
      exact (hcast_iff (by simpa only [Fin.getElem_fin] using (hmod_at k.isLt).trans hkp)
        (y k) _).mp (by simpa only [evalRel, hpos_eq, qcj, hkj] using hhj.symm)
    · let k : Fin (coordModuli q).length := ⟨act[j.val], by simp [coordModuli, (hact_spec j).1]⟩
      have hhj := h (pos j) k (hact_spec j).2.1 (List.getElem_idxOf (pos j).isLt).symm
      rw [List.getD_eq_getElem act 0 j.isLt, MultiPrimeAssignment.val_extend y k.isLt]
      exact ((hcast_iff (by simpa only [Fin.getElem_fin, hmod_at k.isLt] using (hact_spec j).2.1)
        (y k) _).mpr hhj).symm

/-- Exactness of compiling a single constraint's equations across all distinct primes of `q`. -/
theorem compileMultiConstraintEquations_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : MultiLinearQuot} {w : (Fin m → Fin d) → Fin d} {c : MultiConstraint}
    (hm : 2 ≤ m) (hc : c.WellFormed d I.numVars) (hnd : c.scope.Nodup)
    (hdom : ∀ t ∈ c.relSet d, ∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val])
    (hpoly : IsPolymorphism w (c.relSet d)) (hq : IsValidLinearQuot d I w q) :
    (∀ e ∈ compileMultiConstraintEquations q c, e.WellFormed ((coordModuli q).getD · 0)) ∧
    ∀ y : MultiPrimeAssignment (coordModuli q),
      (∀ e ∈ compileMultiConstraintEquations q c, e.Holds (MultiPrimeAssignment.extend y)) ↔
        ∃ t ∈ c.relSet d, ∀ i : Fin c.scope.length, ∀ k : Fin (coordModuli q).length,
          let qc := q[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)
          qc.var = c.scope[i.val] →
            ((qc.table.getD (t i).val 0 : ℕ) : ZMod (coordModuli q)[k]) = y k := by
  by_cases hct : c.tuples = []
  · simp only [compileMultiConstraintEquations, hct, List.isEmpty_nil, ↓reduceIte,
      List.mem_singleton, forall_eq, MultiConstraint.relSet, Set.mem_ofPred_eq,
      List.not_mem_nil, false_and, exists_false, iff_false]
    exact ⟨⟨Nat.prime_two, fun _ ht => (List.not_mem_nil ht).elim⟩, fun _ h =>
      (by decide : (0 : ZMod 2) ≠ 1) (by simpa only [PrimeEquation.Holds, List.map_nil,
        List.sum_nil, Nat.cast_one] using h)⟩
  have hmod_prime : ∀ p ∈ coordModuli q, p.Prime := fun p hp =>
    let ⟨c', hc', hcp⟩ := List.mem_map.mp hp
    hcp ▸ (hq c' hc').2.1
  let qcOf (k : Fin (coordModuli q).length) :=
    q[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)
  have hmod_at (k : Fin (coordModuli q).length) : (coordModuli q)[k.val] = (qcOf k).prime := by
    simp only [coordModuli, List.getElem_map, qcOf]
  let κ := {k : Fin (coordModuli q).length // (qcOf k).var ∈ c.scope}
  let mod (k : κ) : ℕ := (coordModuli q)[k.val]
  have (k : κ) : Fact (mod k).Prime := ⟨hmod_prime _ (List.getElem_mem k.val.isLt)⟩
  let pos (k : κ) : Fin c.scope.length :=
    ⟨c.scope.idxOf (qcOf k.val).var, List.idxOf_lt_length_of_mem k.property⟩
  let proj (t : Fin c.scope.length → Fin d) (k : κ) : ZMod (mod k) :=
    (((qcOf k.val).table.getD (t (pos k)).val 0 : ℕ) : ZMod (mod k))
  have hM := Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum hm
    (R := proj '' c.relSet d) fun a ha => by
      choose ts hts hproj using ha
      refine ⟨fun i => w (fun r => ts r i), hpoly ts hts, funext fun k => ?_⟩
      rw [Finset.sum_apply]
      exact (linearCoord_eval_sum_eq (qcOf k.val) (hmod_at k.val).symm _ _
        ((hq (qcOf k.val) (List.getElem_mem _)).2.2.2.2.2 (fun r => ts r (pos k))
          fun r => List.getElem_idxOf (pos k).isLt ▸ hdom (ts r) (hts r) (pos k))).trans
        (Finset.sum_congr rfl fun r _ => congrFun (hproj r) k)
  let hblk (p : ℕ) (hp : p ∈ coordModuli q) :=
    compileMultiConstraintPrimeBlock_spec hm hc hnd hdom hpoly hq (hmod_prime p hp)
  simp only [compileMultiConstraintEquations, List.isEmpty_eq_false_iff.mpr hct,
    Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_dedup, forall_exists_index,
    and_imp]
  refine ⟨fun e p hp hep => (hblk p hp).1 e hep, fun y => ⟨fun hy => ?_, fun ⟨t, ht, h⟩ e p hp
    hep => ((hblk p hp).2 y).2 ⟨t, ht, fun i k _ hkv => h i k hkv⟩ e hep⟩⟩
  obtain ⟨tf, htf, _⟩ := MultiConstraint.exists_relSet_of_mem_tuples hc
    (List.exists_mem_of_ne_nil _ hct).choose_spec
  obtain ⟨t, ht, hty⟩ := (Cslib.ForMathlib.ZMod.primeSplit_of_affineMaltsev
    mod (Set.finite_range mod) hM ⟨proj tf, tf, htf, rfl⟩ (fun k => y k.val)).2
    fun p ⟨k₀, hk₀⟩ =>
      let hp : p ∈ coordModuli q := hk₀ ▸ List.getElem_mem k₀.val.isLt
      let ⟨t, ht, hteq⟩ := ((hblk p hp).2 y).1 fun e he => hy e p hp he
      ⟨proj t, ⟨t, ht, rfl⟩, fun k hk => hteq (pos k) k.val
        ((hmod_at k.val).symm.trans hk) (List.getElem_idxOf (pos k).isLt).symm⟩
  refine ⟨t, ht, fun i k hkv => ?_⟩
  let k' : κ := ⟨k, hkv ▸ List.getElem_mem i.isLt⟩
  have hpos_eq : pos k' = i := Fin.ext
    (hnd.getElem_inj_iff.mp <| (List.getElem_idxOf (pos k').isLt).trans hkv)
  simpa only [proj, hpos_eq, k'] using congrFun hty k'

/-- Exactness of `compileMultiLinear I q` against `quotientSolutionSet d I q`. -/
theorem compileMultiLinear_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : MultiLinearQuot} {w : (Fin m → Fin d) → Fin d}
    (hm : 2 ≤ m) (hwf : I.WellFormed d) (hnd : ∀ c ∈ I.constraints, c.scope.Nodup)
    (hdom : ∀ c ∈ I.constraints, ∀ t ∈ c.relSet d,
      ∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val])
    (hpoly : I.HasPolymorphism d w) (hq : IsValidLinearQuot d I w q) :
    (compileMultiLinear I q).WellFormed ∧
    (compileMultiLinear I q).solutionSet = quotientSolutionSet d I q := by
  have hbeq : (I.domains.length != I.numVars) = false := bne_eq_false_iff_eq.mpr hwf.1
  have hcos : (compileMultiLinear I q).cosets = [] := rfl
  have hmod_prime : ∀ p ∈ coordModuli q, p.Prime := fun p hp =>
    let ⟨c, hc, hcp⟩ := List.mem_map.mp hp
    hcp ▸ (hq c hc).2.1
  cases hne : I.isLocallyNonempty
  · have heqs : (compileMultiLinear I q).equations = [⟨2, [], 1⟩] := by
      simp only [compileMultiLinear, hbeq, hne, Bool.not_false, Bool.false_or, ↓reduceIte]
    refine ⟨⟨hmod_prime, fun e he => List.mem_singleton.1 (heqs ▸ he) ▸
      ⟨Nat.prime_two, fun _ ht => (List.not_mem_nil ht).elim⟩,
      fun _ ht => (List.not_mem_nil ht).elim⟩, Set.ext fun y => ?_⟩
    simp only [MultiPrimeInstance.solutionSet, quotientSolutionSet, Set.mem_ofPred_eq, heqs, hcos,
      List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      PrimeEquation.Holds, List.map_nil, List.sum_nil]
    exact ⟨fun h => False.elim ((by decide : (0 : ZMod 2) ≠ 1) h), fun hy =>
      (Bool.false_ne_true (hne.symm.trans ((I.isLocallyNonempty_iff hwf).2
        ⟨fun x => (hy.1 x).imp fun _ h => h.1, fun c hc => (hy.2 c hc).imp fun _ h => h.1⟩))).elim⟩
  let domCon (x : ℕ) : MultiConstraint := ⟨[x], (I.domains.getD x []).map ([·])⟩
  let allCons := (List.range I.numVars).map domCon ++ I.constraints
  have hrel_dom (x : ℕ) (t : Fin 1 → Fin d) : t ∈ (domCon x).relSet d ↔ t 0 ∈ I.domSet d x := by
    simp only [MultiConstraint.relSet, Set.mem_ofPred_eq, domCon, List.ofFn_succ, List.ofFn_zero,
      List.mem_map, List.cons.injEq, and_true, exists_eq_right, MultiSortedCSP.domSet]
    rfl
  have hall_spec (c : MultiConstraint) (hc_all : c ∈ allCons) :=
    (List.mem_append.1 hc_all).elim
      (fun h =>
        let ⟨x, hx, hxc⟩ := List.mem_map.1 h
        have hx' := List.mem_range.1 hx
        have hdx := hwf.1.symm ▸ hx'
        hxc ▸ compileMultiConstraintEquations_spec hm
          ⟨fun z hz => List.mem_singleton.1 hz ▸ hx', fun _ ht =>
            let ⟨a, ha, hat⟩ := List.mem_map.1 ht
            hat ▸ ⟨rfl, fun _ hv => List.mem_singleton.1 hv ▸
              hwf.2.1 _ (List.getElem_mem hdx) a (List.getD_eq_getElem I.domains [] hdx ▸ ha)⟩⟩
          (List.nodup_singleton x) (fun t ht i => Fin.eq_zero i ▸ (hrel_dom x t).1 ht)
          (fun ts hts => (hrel_dom x _).2 (hpoly.1 x hx' _ fun r => (hrel_dom x _).1 (hts r))) hq)
      fun hc => compileMultiConstraintEquations_spec hm
        (hwf.2.2 c hc) (hnd c hc) (hdom c hc) (hpoly.2 c hc) hq
  have heqs : (compileMultiLinear I q).equations =
      allCons.flatMap (compileMultiConstraintEquations q) := by
    simp only [compileMultiLinear, hbeq, hne, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, allCons, List.flatMap_append, domCon]
  refine ⟨⟨hmod_prime, fun e he => let ⟨c, hc, he'⟩ := List.mem_flatMap.1 (heqs ▸ he)
      (hall_spec c hc).1 e he', fun _ ht => (List.not_mem_nil ht).elim⟩, Set.ext fun y => ?_⟩
  simp only [MultiPrimeInstance.solutionSet, quotientSolutionSet, Set.mem_ofPred_eq, heqs, hcos,
    List.mem_flatMap, forall_exists_index, and_imp, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine (⟨fun h c hc => ((hall_spec c hc).2 y).1 fun e he => h e c hc he,
      fun h e c hc he => ((hall_spec c hc).2 y).2 (h c hc) e he⟩ : _ ↔ _).trans ?_
  simp only [allCons, List.mem_append, List.mem_map, List.mem_range, or_imp, forall_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact and_congr
    ⟨fun h x =>
      let ⟨t, ht, hmt⟩ := h x.val x.isLt
      ⟨t 0, (hrel_dom x.val t).1 ht, hmt 0⟩,
     fun h x hx =>
      let ⟨a, ha, hma⟩ := h ⟨x, hx⟩
      ⟨fun _ => a, (hrel_dom x _).2 ha, fun i => Fin.eq_zero i ▸ hma⟩⟩ Iff.rfl

/-- Single-prime block affine-hull correctness via `kernelBasisWord` and `addEquationsWith`. -/
public theorem affineHull_block_spec {p cols : ℕ} (hp : p.Prime)
    (o₀ : List ℕ) (rows : List (List ℕ)) :
    let ops := zmodBinOps p
    let ann := ops.kernelBasisWord cols rows
    ∃ cos : AffineCoset ℕ,
      ops.addEquationsWith id (fun a => ops.dot a o₀) ann (some (ops.affineCosetUniv cols)) =
        some cos ∧
      cos.WellFormed cols ∧
      cos.EntriesSatisfy (· < p) ∧
      cos.toSet ops (Nat.cast : ℕ → ZMod p) cols =
        {v | v - decodeVec ops (Nat.cast : ℕ → ZMod p) cols o₀ ∈
          Submodule.span (ZMod p) (Set.range fun i : Fin rows.length =>
            decodeVec ops (Nat.cast : ℕ → ZMod p) cols rows[i])} := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  let ops := zmodBinOps p
  let ann := ops.kernelBasisWord cols rows
  let eqs : List (LinearEquation ℕ) := ann.map fun a => ⟨a, ops.dot a o₀⟩
  have hLaw : ops.Lawful (Nat.cast : ℕ → ZMod p) p := zmodBinOps_lawful
  have heq_opt :
      ops.addEquationsWith id (fun a => ops.dot a o₀) ann (some (ops.affineCosetUniv cols)) =
        ops.affineCosetOfEquations cols eqs := by
    simp only [affineCosetOfEquations, addEquationsWith, eqs, List.foldl_map]
    rfl
  let o₀F : Fin cols → ZMod p := decodeVec ops (Nat.cast : ℕ → ZMod p) cols o₀
  let A : Matrix (Fin rows.length) (Fin cols) (ZMod p) :=
    Matrix.of fun r c => ((rows[r].getD c.val ops.zero : ℕ) : ZMod p)
  have hblen : ann.length = cols := (length_kernelBasisWord ops cols rows).1
  have hsol :
      AffineCoset.optToSet ops (Nat.cast : ℕ → ZMod p) cols (ops.affineCosetOfEquations cols eqs) =
        {v | v - o₀F ∈ Submodule.span (ZMod p) (Set.range fun i : Fin rows.length =>
          decodeVec ops (Nat.cast : ℕ → ZMod p) cols rows[i])} := by
    rw [Lawful.affineCosetOfEquations_spec hLaw cols eqs]
    ext v
    simp only [Set.mem_ofPred_eq, eqs, List.mem_map]
    have hrow_iff (i : Fin cols) :
        dotProduct (decodeVec ops (Nat.cast : ℕ → ZMod p) cols (ann.getD i.val [])) v =
            (ops.dot (ann.getD i.val []) o₀ : ZMod p) ↔
          dotProduct (Cslib.LinearAlgebra.kernelBasis A i) (v - o₀F) = 0 := by
      have hKb : decodeVec ops (Nat.cast : ℕ → ZMod p) cols (ann.getD i.val []) =
          Cslib.LinearAlgebra.kernelBasis A i :=
        funext fun j => hLaw.toField_getD_kernelBasisWord cols rows i j
      have hdot : (ops.dot (ann.getD i.val []) o₀ : ZMod p) =
          dotProduct (Cslib.LinearAlgebra.kernelBasis A i) o₀F :=
        (hLaw.toRingLawful.toRing_dot (ann.getD i.val []) o₀ ((Nat.min_le_left _ _).trans <| by
          rw [List.getD_eq_getElem ann [] (hblen.symm ▸ i.isLt)]
          exact ((length_kernelBasisWord ops cols rows).2 _ (List.getElem_mem _)).le)).trans
          (congrArg (fun u => dotProduct u o₀F) hKb)
      rw [hKb, hdot, dotProduct_sub, sub_eq_zero]
    have hall :
        (∀ e : LinearEquation ℕ, (∃ a ∈ ann, (⟨a, ops.dot a o₀⟩ : LinearEquation ℕ) = e) →
          dotProduct (decodeVec ops (Nat.cast : ℕ → ZMod p) cols e.coeffs) v = (e.rhs : ZMod p)) ↔
        ∀ i : Fin cols, dotProduct (Cslib.LinearAlgebra.kernelBasis A i) (v - o₀F) = 0 :=
      ⟨fun h i => (hrow_iff i).1 <| by
          have hi : i.val < ann.length := hblen.symm ▸ i.isLt
          have hmem := h ⟨ann[i.val], ops.dot ann[i.val] o₀⟩ ⟨ann[i.val], List.getElem_mem hi, rfl⟩
          rwa [← List.getD_eq_getElem ann [] hi] at hmem,
       fun h _ ⟨a, ha, he⟩ => by
          subst he
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
          have hi' := (hrow_iff ⟨i, hblen ▸ hi⟩).2 (h ⟨i, hblen ▸ hi⟩)
          rwa [List.getD_eq_getElem ann [] hi] at hi'⟩
    have hrow_eq (i : Fin rows.length) :
        decodeVec ops (Nat.cast : ℕ → ZMod p) cols rows[i] = A i := rfl
    rw [hall, ← Cslib.LinearAlgebra.exists_eq_sum_iff_forall_kernelBasis_dotProduct A (v - o₀F),
      Submodule.mem_span_range_iff_exists_fun]
    simp_rw [hrow_eq]
    exact exists_congr fun _ => eq_comm
  cases hopt : ops.affineCosetOfEquations cols eqs with
  | none =>
    rw [hopt, AffineCoset.optToSet] at hsol
    have hmem : o₀F ∈ ({v | v - o₀F ∈ Submodule.span (ZMod p) (Set.range fun i : Fin rows.length =>
        decodeVec ops (Nat.cast : ℕ → ZMod p) cols rows[i])} : Set (Fin cols → ZMod p)) := by
      simp only [Set.mem_ofPred_eq, sub_self, Submodule.zero_mem]
    rw [← hsol] at hmem
    exact hmem.elim
  | some cos =>
    refine ⟨cos, heq_opt.trans hopt,
      wellFormed_affineCosetOfEquations ops cols eqs hopt,
      entriesSatisfy_affineCosetOfEquations ops
        (zmodBinOps_zero_lt (q := p) hp.pos) (zmodBinOps_one_lt (q := p) hp.pos)
        (zmodBinOps_add_lt (q := p) hp.pos) (zmodBinOps_sub_lt (q := p) hp.pos) cols eqs hopt, ?_⟩
    simpa only [hopt, AffineCoset.optToSet] using hsol

/-- Polynomial-time certificate for `compileMultiLinear`. -/
theorem computableInPolyTime_compileMultiLinear :
    ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => compileMultiLinear p.1 p.2)
      encSolverInput encMultiPrimeInstance := by
  open ComputableInPolyTime in
  let Q := (MultiLinearQuot × MultiConstraint) × ℕ
  let encQ := encProd (encProd encMultiLinearQuot encMultiConstraint) encNat
  let active (p : Q) : List ℕ :=
    (List.range p.1.1.length).filter fun k =>
      let ck := p.1.1.getD k default
      decide (ck.prime = p.2) && decide (ck.var ∈ p.1.2.scope)
  have hactive : ComputableInPolyTime active encQ (encList encUnary) := by
    polytime [active]
  let evalTuple (p : Q) (t : List ℕ) : List ℕ :=
    (active p).map fun k =>
      let ck := p.1.1.getD k default
      (zmodBinOps p.2).norm (ck.table.getD (t.getD (p.1.2.scope.idxOf ck.var) 0) 0)
  have heval : ComputableInPolyTime (fun pt : Q × List ℕ => evalTuple pt.1 pt.2)
      (encProd encQ (encList encUnary)) (encList encNat) :=
    mapWithInput (hactive.comp (fst _ _)) (zmodBinOps_isPolyTime.norm (by polytime) (by polytime))
  have hvar : ComputableInPolyTime (fun pj : Q × ℕ => (active pj.1).getD pj.2 0)
      (encProd encQ encUnary) encUnary :=
    listGetDWithInput (hactive.comp (fst _ _)) (snd _ _) 0
  have hbody := computableInPolyTime_affineBlockEquations
    (encA := encQ) (prime := fun p : Q => p.2) (tuples := fun p : Q => p.1.2.tuples)
    (cols := fun p : Q => (active p).length) (evalTuple := evalTuple)
    (varIdx := fun p j => (active p).getD j 0)
    (by polytime) (by polytime) hactive.length_list' heval hvar
  have hblock : ComputableInPolyTime
      (fun p : (MultiLinearQuot × MultiConstraint) × ℕ =>
        compileMultiConstraintPrimeBlock p.1.1 p.1.2 p.2)
      encQ (encList encPrimeEquation) := by
    unfold compileMultiConstraintPrimeBlock
    refine (by polytime : ComputableInPolyTime (fun p : Q => p.1.2.tuples.isEmpty)
      encQ encBool).ite (const ([⟨2, [], 1⟩] : List (PrimeEquation ℕ)))
      ((by polytime : ComputableInPolyTime (fun p : Q => (active p).isEmpty)
        encQ encBool).ite (const ([] : List (PrimeEquation ℕ))) ?_)
    exact hbody
  have heqs : ComputableInPolyTime
      (fun p : MultiLinearQuot × MultiConstraint => compileMultiConstraintEquations p.1 p.2)
      (encProd encMultiLinearQuot encMultiConstraint) (encList encPrimeEquation) := by
    unfold compileMultiConstraintEquations
    exact (by polytime : ComputableInPolyTime
        (fun p : MultiLinearQuot × MultiConstraint => p.2.tuples.isEmpty) _ encBool).ite
      (const ([⟨2, [], 1⟩] : List (PrimeEquation ℕ)))
      (flatMapWithInput (dedup (by polytime [coordModuli])) hblock)
  polytime [compileMultiLinear, coordModuli]

/-- Helper: single prime block builder for `multiPrimeAffineHull` on `C₀ :: rest`. -/
def hullRowsOf (moduli : List ℕ) (C₀ : MultiPrimeCoset) (cs : List MultiPrimeCoset) (p : ℕ) :
    List ℕ × List (List ℕ) × List (AffineCoset ℕ) :=
  let ops := zmodBinOps p
  let cols := (coordsOf moduli p).length
  let o₀ := match C₀.blocks.find? fun b => decide (b.prime = p) with
    | some b => b.coset.origin
    | none => List.replicate cols ops.zero
  let blocks := cs.flatMap fun C =>
    match C.blocks.find? fun b => decide (b.prime = p) with
    | some b => [b.coset]
    | none => []
  let diffRows := blocks.map fun cos =>
    (List.range cols).map fun j => ops.sub (cos.origin.getD j ops.zero) (o₀.getD j ops.zero)
  (o₀, diffRows ++ blocks.flatMap (·.basis), blocks)

/-- Helper: `multiPrimeAffineHull` succeeds on `C₀ :: rest` and produces well-formed blocks with
exact `Submodule.span` sets and entries `< d`. -/
theorem multiPrimeAffineHull_cons_blocks {d : ℕ} {moduli : List ℕ} {C₀ : MultiPrimeCoset}
    {rest : List MultiPrimeCoset} (hmod : ∀ p ∈ moduli, p.Prime ∧ p ≤ d) :
    ∃ A : MultiPrimeCoset,
      multiPrimeAffineHull moduli (C₀ :: rest) = some A ∧
      A.WellFormed moduli ∧ cosetEntriesLt d A ∧
      ∀ p ∈ moduli, ∃ cos : AffineCoset ℕ,
        (⟨p, coordsOf moduli p, cos⟩ : PrimeCosetBlock) ∈ A.blocks ∧
        cos.toSet (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length =
          {v | v - decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length
              (hullRowsOf moduli C₀ (C₀ :: rest) p).1 ∈
            Submodule.span (ZMod p)
        (Set.range fun i : Fin (hullRowsOf moduli C₀ (C₀ :: rest) p).2.1.length =>
              decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length
                (hullRowsOf moduli C₀ (C₀ :: rest) p).2.1[i])} := by
  let cs' := C₀ :: rest
  let buildBlock (p : ℕ) : Option PrimeCosetBlock :=
    let ops := zmodBinOps p
    let coords := coordsOf moduli p
    let hr := hullRowsOf moduli C₀ cs' p
    (ops.addEquationsWith id (fun a => ops.dot a hr.1) (ops.kernelBasisWord coords.length hr.2.1)
      (some (ops.affineCosetUniv coords.length))).map fun cos => ⟨p, coords, cos⟩
  have hblock (p : ℕ) (hp : p ∈ moduli) : ∃ cos : AffineCoset ℕ,
      buildBlock p = some ⟨p, coordsOf moduli p, cos⟩ ∧
      cos.WellFormed (coordsOf moduli p).length ∧ cos.EntriesSatisfy (· < p) ∧
      cos.toSet (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length =
        {v | v - decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length
            (hullRowsOf moduli C₀ cs' p).1 ∈
          Submodule.span (ZMod p)
            (Set.range fun i : Fin (hullRowsOf moduli C₀ cs' p).2.1.length =>
            decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length
              (hullRowsOf moduli C₀ cs' p).2.1[i])} := by
    obtain ⟨cos, hadd, hwf, hent, hset⟩ := affineHull_block_spec (hmod p hp).1
      (hullRowsOf moduli C₀ cs' p).1 (hullRowsOf moduli C₀ cs' p).2.1
    exact ⟨cos, by simp only [buildBlock, hadd, Option.map_some], hwf, hent, hset⟩
  have haux : ∀ l : List ℕ, (∀ p ∈ l, p ∈ moduli) →
      (l.map buildBlock).all Option.isSome = true ∧
      ((l.map buildBlock).flatMap fun o => o.elim [] ([·])).map (·.prime) = l ∧
      ∀ b ∈ (l.map buildBlock).flatMap fun o => o.elim [] ([·]),
        b.coords = coordsOf moduli b.prime ∧ b.coset.WellFormed b.coords.length ∧
        b.prime ≤ d ∧ b.coset.EntriesSatisfy (· < d) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.all_nil, List.flatMap_nil, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_self]
    | cons p l ih =>
      intro hl
      have hp := hl p (List.mem_cons_self ..)
      obtain ⟨cos, hbeq, hwf, hent, _⟩ := hblock p hp
      obtain ⟨h1, h2, h3⟩ := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
      have hpd := (hmod p hp).2
      refine ⟨by simp only [List.map_cons, List.all_cons, hbeq, Option.isSome_some, h1,
          Bool.and_self],
        by simp only [List.map_cons, List.flatMap_cons, hbeq, Option.elim_some, List.cons_append,
          List.nil_append, h2], fun b hb => ?_⟩
      simp only [List.map_cons, List.flatMap_cons, hbeq, Option.elim_some, List.cons_append,
        List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨rfl, hwf, hpd, fun v hv => (hent.1 v hv).trans_le hpd,
          fun r hr v hv => (hent.2 r hr v hv).trans_le hpd⟩
      · exact h3 b hb
  obtain ⟨hall, hprimes, hmem⟩ := haux moduli.dedup fun _ h => List.mem_dedup.mp h
  let A : MultiPrimeCoset :=
    ⟨moduli, (moduli.dedup.map buildBlock).flatMap fun o => o.elim [] ([·])⟩
  refine ⟨A, ?_, ⟨rfl, hprimes, fun b hb => ⟨(hmem b hb).1, (hmem b hb).2.1⟩⟩,
    fun b hb => ⟨(hmem b hb).2.2.1, (hmem b hb).2.2.2⟩, fun p hp => ?_⟩
  · change (if (moduli.dedup.map buildBlock).all Option.isSome then some A else none) = some A
    simp only [hall, ↓reduceIte]
  · obtain ⟨cos, hbeq, _, _, hset⟩ := hblock p hp
    exact ⟨cos, List.mem_flatMap.mpr ⟨some ⟨p, coordsOf moduli p, cos⟩,
      List.mem_map.mpr ⟨p, List.mem_dedup.mpr hp, hbeq⟩, by simp only [Option.elim_some,
        List.mem_singleton]⟩, hset⟩

/-- Adding an embedded basis row of prime block `bC` to `C.witnessAssignment moduli` stays inside
`C.toSet moduli`. -/
theorem witnessAssignment_add_basisRow_mem {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {p i : ℕ} {bC : PrimeCosetBlock}
    (hbCm : bC ∈ C.blocks) (hbp : bC.prime = p) (hbc : bC.coords = coordsOf moduli p)
    (hi : i < bC.coset.basis.length)
    (e : Fin (coordsOf moduli p).length ≃ {k : Fin moduli.length // moduli[k] = p})
    (hrest_eq : ∀ y : MultiPrimeAssignment moduli,
      restrictToCoords moduli p (coordsOf moduli p) y =
        fun j => Cslib.ForMathlib.ZMod.primeBlockProj (fun k : Fin moduli.length => moduli[k])
          p y (e j)) :
    let mFn : Fin moduli.length → ℕ := fun k => moduli[k]
    let embed : (Fin (coordsOf moduli p).length → ZMod p) →+ MultiPrimeAssignment moduli :=
      (Cslib.ForMathlib.ZMod.primeBlockEmbed mFn p).comp
        ⟨⟨fun v k => v (e.symm k), rfl⟩, fun _ _ => rfl⟩
    C.witnessAssignment moduli + embed (decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p)
      (coordsOf moduli p).length bC.coset.basis[i]) ∈ C.toSet moduli := by
  open Cslib.ForMathlib.ZMod in
  intro mFn embed b' hb'm
  let u := C.witnessAssignment moduli + embed (decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p)
    (coordsOf moduli p).length bC.coset.basis[i])
  rw [PrimeCosetBlock.Holds]
  by_cases hbp' : b'.prime = p
  · have hbeq' := hC.block_prime_inj hb'm hbCm (hbp'.trans hbp.symm)
    subst hbeq'
    have hbw := (hC.2.2 b' hb'm).2
    have hi_c : i < (coordsOf moduli p).length := (hbc ▸ hbw.2.2.1).symm ▸ hi
    have hrest_w : restrictToCoords moduli p (coordsOf moduli p) (C.witnessAssignment moduli) =
        decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length
          b'.coset.origin := by
      have h := restrictToCoords_witnessAssignment hC hb'm
      rcases b' with ⟨_, _, _⟩
      dsimp only at hbp hbc h ⊢
      subst hbp hbc
      exact h
    have hg : restrictToCoords moduli p (coordsOf moduli p) u ∈
        b'.coset.toSet (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length := by
      refine ⟨Pi.single ⟨i, hi_c⟩ 1, ?_⟩
      rw [Fintype.sum_eq_single ⟨i, hi_c⟩ (fun j hj => by simp only [Pi.single_eq_of_ne hj,
          zero_smul]), Pi.single_eq_same, one_smul, List.getD_eq_getElem _ _ hi, hrest_eq,
        map_add, ← hrest_w, hrest_eq]
      refine funext fun j => ?_
      simp only [Pi.add_apply, embed, mFn, AddMonoidHom.comp_apply, primeBlockProj_apply,
        primeBlockEmbed_apply, (e j).property, ↓reduceDIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hrt : ∀ {m₁ : ℕ} (h : m₁ = p) (a : ZMod p), h ▸ (h.symm ▸ a) = a | _, rfl, _ => rfl
      rw [hrt, e.symm_apply_apply]
    rcases b' with ⟨_, _, _⟩
    dsimp only at hbp hbc hg ⊢
    subst hbp hbc
    exact hg
  · refine ⟨0, ?_⟩
    have hru : restrictToCoords moduli b'.prime b'.coords u =
        restrictToCoords moduli b'.prime b'.coords (C.witnessAssignment moduli) := by
      funext j
      have hmem' : b'.coords[j.val] ∈ coordsOf moduli b'.prime := by
        rw [← (hC.2.2 b' hb'm).1]
        exact List.getElem_mem j.isLt
      obtain ⟨hlt, hme⟩ := ((coordsOf_spec moduli b'.prime).2 _).mp hmem'
      have hne : mFn ⟨b'.coords[j.val], hlt⟩ ≠ p := fun h => hbp' (hme.symm.trans h)
      simp only [u, restrictToCoords, Pi.add_apply, dite_eq_left hlt, embed,
        AddMonoidHom.comp_apply, primeBlockEmbed_apply, hne, ↓reduceDIte, add_zero]
    rw [hru, restrictToCoords_witnessAssignment hC hb'm]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]

/-- Every prime-block generator vector of `hullRowsOf` embeds into the shifted additive subgroup
`H` of a union of well-formed `MultiPrimeCoset`s. -/
theorem hullSpan_mem_primeBlockSubgroup {moduli : List ℕ} {C₀ : MultiPrimeCoset}
    {rest : List MultiPrimeCoset}
    (hprime : ∀ p ∈ moduli, p.Prime)
    (hcs : ∀ C ∈ C₀ :: rest, C.WellFormed moduli)
    (H : AddSubgroup (MultiPrimeAssignment moduli))
    (hH_mem : ∀ y ∈ ⋃ C ∈ C₀ :: rest, C.toSet moduli, y - C₀.witnessAssignment moduli ∈ H)
    {p : ℕ} (hp : p ∈ moduli) {x : MultiPrimeAssignment moduli}
    (hv : restrictToCoords moduli p (coordsOf moduli p) x -
        decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length
          (hullRowsOf moduli C₀ (C₀ :: rest) p).1 ∈
      Submodule.span (ZMod p)
        (Set.range fun i : Fin (hullRowsOf moduli C₀ (C₀ :: rest) p).2.1.length =>
        decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length
          (hullRowsOf moduli C₀ (C₀ :: rest) p).2.1[i])) :
    let mFn : Fin moduli.length → ℕ := fun k => moduli[k]
    Cslib.ForMathlib.ZMod.primeBlockProj mFn p (x - C₀.witnessAssignment moduli) ∈
      Cslib.ForMathlib.ZMod.primeBlockSubgroup mFn p H := by
  open Cslib.ForMathlib.ZMod in
  let mFn : Fin moduli.length → ℕ := fun k => moduli[k]
  let coords := coordsOf moduli p
  let ops := zmodBinOps p
  have hp_prime := hprime p hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have : ∀ k : Fin moduli.length, Fact (mFn k).Prime :=
    fun k => ⟨hprime _ (List.getElem_mem k.isLt)⟩
  have hcs_p := coordsOf_spec moduli p
  let e : Fin coords.length ≃ {k : Fin moduli.length // mFn k = p} :=
    { toFun := fun j => ⟨⟨coords[j.val], ((hcs_p.2 _).mp (List.getElem_mem j.isLt)).1⟩,
        ((hcs_p.2 _).mp (List.getElem_mem j.isLt)).2⟩
      invFun := fun k => ⟨coords.idxOf k.val.val,
        List.idxOf_lt_length_of_mem ((hcs_p.2 _).mpr ⟨k.val.isLt, k.property⟩)⟩
      left_inv := fun j => Fin.ext (List.Nodup.idxOf_getElem hcs_p.1 j.val j.isLt)
      right_inv := fun k => Subtype.ext (Fin.ext (List.getElem_idxOf _)) }
  let embed : (Fin coords.length → ZMod p) →+ MultiPrimeAssignment moduli :=
    (primeBlockEmbed mFn p).comp ⟨⟨fun v k => v (e.symm k), rfl⟩, fun _ _ => rfl⟩
  have hrest_eq (y : MultiPrimeAssignment moduli) :
      restrictToCoords moduli p coords y = fun j => primeBlockProj mFn p y (e j) := by
    funext j
    obtain ⟨hlt, hk⟩ := (hcs_p.2 coords[j.val]).mp (List.getElem_mem j.isLt)
    simp only [restrictToCoords, primeBlockProj_apply, dite_eq_left hlt]
    have hcz : ∀ {m₁ : ℕ} (h : m₁ = p) (a : ZMod m₁), ((a.val : ℕ) : ZMod p) = h ▸ a
      | _, rfl, a => ZMod.natCast_zmod_val a
    exact hcz hk (y ⟨coords[j.val], hlt⟩)
  have hproj_eq (y : MultiPrimeAssignment moduli) :
      primeBlockEmbed mFn p (primeBlockProj mFn p y) =
        embed (restrictToCoords moduli p coords y) := by
    rw [hrest_eq]
    exact congrArg (primeBlockEmbed mFn p) (funext fun k =>
      congrArg (primeBlockProj mFn p y) (e.apply_symm_apply k).symm)
  have hrest_sub (y₁ y₂ : MultiPrimeAssignment moduli) :
      restrictToCoords moduli p coords (y₁ - y₂) =
        restrictToCoords moduli p coords y₁ - restrictToCoords moduli p coords y₂ := by
    rw [hrest_eq, hrest_eq, hrest_eq, map_sub]
    rfl
  obtain ⟨b₀, hb₀m, hb₀f, hb₀p, hb₀c, _⟩ :=
    (hcs C₀ (List.mem_cons_self ..)).find?_block_prime hp
  have hrest_wit {C : MultiPrimeCoset} (hC : C ∈ C₀ :: rest) {bC : PrimeCosetBlock}
      (hbCm : bC ∈ C.blocks) (hbp : bC.prime = p) (hbc : bC.coords = coords) :
      restrictToCoords moduli p coords (C.witnessAssignment moduli) =
        decodeVec ops (Nat.cast : ℕ → ZMod p) coords.length bC.coset.origin := by
    have h := restrictToCoords_witnessAssignment (hcs C hC) hbCm
    rcases bC with ⟨_, _, _⟩
    dsimp only at hbp hbc h ⊢
    subst hbp hbc
    exact h
  have hrest_r₀ : restrictToCoords moduli p coords (C₀.witnessAssignment moduli) =
      decodeVec ops (Nat.cast : ℕ → ZMod p) coords.length
        (hullRowsOf moduli C₀ (C₀ :: rest) p).1 := by
    simpa only [hullRowsOf, hb₀f] using hrest_wit (List.mem_cons_self ..) hb₀m hb₀p hb₀c
  rw [mem_primeBlockSubgroup, hproj_eq, hrest_sub, hrest_r₀]
  refine Submodule.span_induction (zero := map_zero embed ▸ H.zero_mem)
    (add := fun _ _ _ _ h₁ h₂ => map_add embed _ _ ▸ H.add_mem h₁ h₂)
    (smul := fun c v _ h => by
      rw [show c • v = c.val • v by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val],
        map_nsmul]
      exact H.nsmul_mem h c.val) (mem := ?_) hv
  rintro _ ⟨idx, rfl⟩
  have hwit {C : MultiPrimeCoset} (hC : C ∈ C₀ :: rest) :
      C.witnessAssignment moduli ∈ ⋃ D ∈ C₀ :: rest, D.toSet moduli :=
    Set.mem_iUnion₂.mpr ⟨C, hC, MultiPrimeCoset.witnessAssignment_mem (hcs C hC)⟩
  rcases List.mem_append.mp (List.getElem_mem idx.isLt) with hd | hb
  · obtain ⟨c, hc, heq_r⟩ := List.mem_map.mp hd
    obtain ⟨C, hCm, hcf⟩ := List.mem_flatMap.mp hc
    obtain ⟨bC, hbCm, hbf, hbp, hbc, _⟩ := (hcs C hCm).find?_block_prime hp
    rw [hbf] at hcf
    cases List.mem_singleton.mp hcf
    dsimp only
    rw [Fin.getElem_fin, ← heq_r, decodeVec_diff_range zmodBinOps_ringLawful,
      ← hrest_wit hCm hbCm hbp hbc,
      hb₀f, ← hrest_wit (List.mem_cons_self ..) hb₀m hb₀p hb₀c, ← hrest_sub, ← hproj_eq,
      primeBlockEmbed_restrict]
    exact primeProj_mem_of_addSubgroup mFn (Set.finite_range _) H p (hH_mem _ (hwit hCm))
  · obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp hb
    obtain ⟨C, hCm, hcf⟩ := List.mem_flatMap.mp hc
    obtain ⟨bC, hbCm, hbf, hbp, hbc, _⟩ := (hcs C hCm).find?_block_prime hp
    rw [hbf] at hcf
    cases List.mem_singleton.mp hcf
    obtain ⟨i, hi, heq_r⟩ := List.mem_iff_getElem.mp hrc
    have hu := witnessAssignment_add_basisRow_mem (hcs C hCm) hbCm hbp hbc hi e hrest_eq
    have hsub := H.sub_mem (hH_mem _ (Set.mem_iUnion₂.mpr ⟨C, hCm, hu⟩)) (hH_mem _ (hwit hCm))
    dsimp only
    rw [Fin.getElem_fin, ← heq_r]
    rwa [sub_sub_sub_cancel_right, add_sub_cancel_left] at hsub

/-- The `evalMultiLinear` image of `I.solutionSet d` is closed under coordinatewise `m`-ary sum
whenever `w` is an `m`-ary (`m ≥ 1`) polymorphism of `I` and every in-range coordinate of `q` is a
`w`-to-sum homomorphism on its domain. -/
public theorem evalMultiLinear_closed_sum {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {q : MultiLinearQuot}
    (hpoly : I.HasPolymorphism d w)
    (hq : ∀ c ∈ q, c.var < I.numVars → ∀ a : Fin m → Fin d,
      (∀ i : Fin m, a i ∈ I.domSet d c.var) →
      c.eval (w a).val = ∑ i : Fin m, c.eval (a i).val)
    (u : Fin m → MultiPrimeAssignment (coordModuli q))
    (hu : ∀ i, u i ∈ evalMultiLinear d I q '' I.solutionSet d) :
    (∑ i : Fin m, u i) ∈ evalMultiLinear d I q '' I.solutionSet d := by
  choose σ hσ heq using hu
  refine ⟨fun x => w fun i => σ i x,
    ⟨fun x => hpoly.1 x.val x.isLt _ fun i => (hσ i).1 x, fun c hc => ?_⟩, funext fun k => ?_⟩
  · obtain ⟨hs, _⟩ := (hσ ⟨0, NeZero.pos m⟩).2 c hc
    exact ⟨hs, hpoly.2 c hc (fun i j => σ i ⟨c.scope[j.val], hs j⟩) fun i => ((hσ i).2 c hc).2⟩
  · have hk : k.val < q.length := by simpa only [coordModuli, List.length_map] using k.isLt
    rw [Finset.sum_apply]
    by_cases hx : q[k.val].var < I.numVars
    · have hme : q[k.val].prime = (coordModuli q)[k] := (List.getElem_map _).symm
      simpa only [← heq, evalMultiLinear, dite_eq_left hx] using
        linearCoord_eval_sum_eq q[k.val] hme _ _
          (hq _ (List.getElem_mem hk) hx _ fun i => (hσ i).1 ⟨q[k.val].var, hx⟩)
    · simp only [← heq, evalMultiLinear, dite_eq_right hx, Finset.sum_const_zero]

/-- Every coset returned by `MultiPrimeCoset.solveLinear inst` has block primes `≤ P` and all
origin and basis entries `< P` whenever every modulus `p ∈ inst.moduli` satisfies `p - 1 + 1 ≤ P`
(including `p = 0`, since `zmodBinOps 0` reduces modulo `1`). -/
public theorem cosetEntriesLt_solveLinear {P : ℕ} {inst : MultiPrimeInstance}
    {C : MultiPrimeCoset} (hmod : ∀ p ∈ inst.moduli, p - 1 + 1 ≤ P)
    (hsolve : MultiPrimeCoset.solveLinear inst = some C) :
    cosetEntriesLt P C := by
  dsimp only [MultiPrimeCoset.solveLinear] at hsolve
  split_ifs at hsolve
  cases hsolve
  intro b hb
  obtain ⟨_, ⟨q, hq, rfl⟩, hbm⟩ := by
    simpa only [List.mem_flatMap, List.mem_map, List.mem_dedup] using hb
  cases hsp : solvePrimeBlock inst q with
  | none => simp only [hsp, Option.elim_none, List.not_mem_nil] at hbm
  | some b₀ =>
    obtain rfl : b = b₀ := by simpa only [hsp, Option.elim_some, List.mem_singleton] using hbm
    obtain ⟨cos, hcos, rfl⟩ := Option.map_eq_some_iff.mp hsp
    have hqP := hmod q hq
    have hlt {a : ℕ} : a % (q - 1 + 1) < P := (Nat.mod_lt a (by omega)).trans_le hqP
    refine ⟨Nat.le_trans (by dsimp only; omega) hqP, ?_⟩
    exact List.foldlRecOn
      (motive := fun acc : Option (AffineCoset ℕ) =>
        ∀ A, acc = some A → A.EntriesSatisfy (· < P)) _ _
      (fun _ hA => entriesSatisfy_affineCosetOfEquations (P := (· < P))
        (zmodBinOps q) (Nat.zero_lt_of_lt (hlt (a := 0))) hlt
        (fun _ _ => hlt) (fun _ _ => hlt) _ _ hA)
      (fun acc hi _ _ _ hA => match acc, hi, hA with
        | some _, hi, hA => entriesSatisfy_affineCosetIntersect
            (zmodBinOps q) (fun _ _ => hlt) (fun _ _ => hlt) (hi _ rfl) hA)
      _ hcos

/-- Strict inclusion of well-formed `MultiPrimeCoset`s over prime `moduli` implies strict decrease
of `cosetSumFinrank`. -/
public theorem cosetSumFinrank_lt_of_ssubset {moduli : List ℕ} {B' B : MultiPrimeCoset}
    (hprime : ∀ p ∈ moduli, p.Prime)
    (hB'wf : B'.WellFormed moduli) (hBwf : B.WellFormed moduli)
    (hss : B'.toSet moduli ⊂ B.toSet moduli) :
    cosetSumFinrank B' < cosetSumFinrank B := by
  let fr (b : PrimeCosetBlock) : ℕ :=
    Module.finrank (ZMod b.prime) (Submodule.span (ZMod b.prime)
      (Set.range fun i : Fin b.coords.length =>
        decodeVec (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) b.coords.length
          (b.coset.basis.getD i.val [])))
  have hlen' : B'.blocks.length = moduli.dedup.length := by
    simpa only [List.length_map] using congrArg List.length hB'wf.2.1
  have hlen : B.blocks.length = moduli.dedup.length := by
    simpa only [List.length_map] using congrArg List.length hBwf.2.1
  have hblk (i : Fin moduli.dedup.length) :
      let b' := B'.blocks[i.val]'(by omega)
      let b := B.blocks[i.val]'(by omega)
      fr b' ≤ fr b ∧ (fr b' = fr b → ∀ y, b.Holds moduli y → b'.Holds moduli y) := by
    have hi' : i.val < B'.blocks.length := by omega
    have hi : i.val < B.blocks.length := by omega
    have hp' : B'.blocks[i.val].prime = moduli.dedup[i.val] :=
      Option.some.inj (by
        simpa only [List.getElem?_eq_getElem, List.length_map, hlen', i.isLt, hi',
          List.getElem_map] using congrArg (·[i.val]?) hB'wf.2.1)
    have hp : B.blocks[i.val].prime = moduli.dedup[i.val] :=
      Option.some.inj (by
        simpa only [List.getElem?_eq_getElem, List.length_map, hlen, i.isLt, hi,
          List.getElem_map] using congrArg (·[i.val]?) hBwf.2.1)
    have hpr : moduli.dedup[i.val].Prime :=
      hprime _ (List.mem_dedup.mp (List.getElem_mem i.isLt))
    generalize hb'e : B'.blocks[i.val] = b' at hp' ⊢
    generalize hbe : B.blocks[i.val] = b at hp ⊢
    have hb'm : b' ∈ B'.blocks := hb'e ▸ List.getElem_mem hi'
    have hbm : b ∈ B.blocks := hbe ▸ List.getElem_mem hi
    have hc' := (hB'wf.2.2 b' hb'm).1
    have hc := (hBwf.2.2 b hbm).1
    rcases b' with ⟨_, _, cos'⟩
    rcases b with ⟨_, _, cos⟩
    dsimp only at hp' hp hc' hc
    subst hp' hp hc' hc
    have hsub := hB'wf.block_toSet_subset hss.1 hb'm hbm
    have : Fact moduli.dedup[i.val].Prime := ⟨hpr⟩
    obtain ⟨hle, heq⟩ := affineCoset_finrank_le_of_subset (F := ZMod moduli.dedup[i.val]) hsub
    exact ⟨hle, fun h y hy => (heq h).ge hy⟩
  have hsum (C : MultiPrimeCoset) (hC : C.blocks.length = moduli.dedup.length) :
      cosetSumFinrank C = ∑ i : Fin moduli.dedup.length, fr (C.blocks[i.val]'(by omega)) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp only [List.length_map, List.length_ofFn, hC])
      fun _ _ _ => by
        simp only [List.getElem_map, List.getElem_ofFn]
        rfl)
  rw [hsum B' hlen', hsum B hlen]
  refine Finset.sum_lt_sum (fun i _ => (hblk i).1) ?_
  by_contra hno
  push Not at hno
  refine hss.2 fun y hy b' hb' => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb'
  have heq := Nat.le_antisymm (hblk ⟨j, hlen' ▸ hj⟩).1 (hno ⟨j, hlen' ▸ hj⟩ (Finset.mem_univ _))
  exact (hblk ⟨j, hlen' ▸ hj⟩).2 heq y (hy _ (List.getElem_mem _))

/-- Exact specification of `solveMultiLinear I q`: `optToSet`, well-formedness, uniform entry
bound `< d`, and `sumFinrank ≤ q.length`. -/
public theorem solveMultiLinear_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : MultiLinearQuot} {w : (Fin m → Fin d) → Fin d}
    (hm : 2 ≤ m) (hwf : I.WellFormed d) (hnd : ∀ c ∈ I.constraints, c.scope.Nodup)
    (hdom : ∀ c ∈ I.constraints, ∀ t ∈ c.relSet d,
      ∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val])
    (hpoly : I.HasPolymorphism d w) (hq : IsValidLinearQuot d I w q) :
    MultiPrimeCoset.optToSet (coordModuli q) (solveMultiLinear I q) =
      quotientSolutionSet d I q ∧
    ∀ C, solveMultiLinear I q = some C →
      C.WellFormed (coordModuli q) ∧ cosetEntriesLt d C ∧ cosetSumFinrank C ≤ q.length := by
  obtain ⟨hinst_wf, hinst_set⟩ := compileMultiLinear_spec hm hwf hnd hdom hpoly hq
  refine ⟨(MultiPrimeCoset.solveLinear_spec (compileMultiLinear I q) hinst_wf).trans hinst_set,
    fun C hC => ?_⟩
  have hCwf : C.WellFormed (coordModuli q) :=
    MultiPrimeCoset.wellFormed_solveLinear (compileMultiLinear I q) hC
  refine ⟨hCwf, cosetEntriesLt_solveLinear (fun p hp => ?_) hC,
    (cosetSumFinrank_le_length hinst_wf.1 hCwf).trans_eq (List.length_map _)⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact Nat.sub_add_cancel (hq c hc).2.1.pos ▸ (hq c hc).2.2.1

/-- Base-case specialization of `solveMultiLinear` on constraint-free instances: returns the exact
Cartesian product of per-variable domain images `evalMultiLinear d I q '' {σ | ∀ x, σ x ∈ D_x}`. -/
public theorem solveMultiLinear_empty_constraints_spec {d m : ℕ} {I : MultiSortedCSP}
    {q : MultiLinearQuot} {w : (Fin m → Fin d) → Fin d}
    (hm : 2 ≤ m) (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (hq : IsValidLinearQuot d I w q) :
    let I₀ : MultiSortedCSP := ⟨I.numVars, I.domains, []⟩
    MultiPrimeCoset.optToSet (coordModuli q) (solveMultiLinear I₀ q) =
      evalMultiLinear d I q '' {σ | ∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val} ∧
    ∀ C, solveMultiLinear I₀ q = some C → C.WellFormed (coordModuli q) ∧ cosetEntriesLt d C := by
  let I₀ : MultiSortedCSP := ⟨I.numVars, I.domains, []⟩
  obtain ⟨hset, hprops⟩ := solveMultiLinear_spec (I := I₀) hm
    ⟨hwf.1, hwf.2.1, fun _ h => by cases h⟩
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    ⟨hpoly.1, fun _ h => by cases h⟩
    hq
  refine ⟨hset.trans (Set.ext fun y => ?_), fun C hC => ⟨(hprops C hC).1, (hprops C hC).2.1⟩⟩
  constructor
  · intro hy
    choose σ hσ_dom hσ_eq using hy.1
    refine ⟨σ, hσ_dom, funext fun k => ?_⟩
    have hck := hq _ (List.getElem_mem (by simpa only [coordModuli, List.length_map] using k.isLt))
    dsimp only [evalMultiLinear]
    rw [dite_eq_left hck.1]
    exact hσ_eq ⟨_, hck.1⟩ k rfl
  · rintro ⟨σ, hσ_dom, rfl⟩
    refine ⟨fun x => ⟨σ x, hσ_dom x, fun k hvar => ?_⟩, fun _ h => by cases h⟩
    have hlt : (q[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)).var <
        I.numVars := hvar ▸ x.isLt
    have hx_eq : x = ⟨(q[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)).var,
        hlt⟩ := Fin.ext hvar.symm
    dsimp only [evalMultiLinear]
    rw [dite_eq_left hlt, hx_eq]

/-- Exactness of `multiPrimeAffineHull` for a list of well-formed `MultiPrimeCoset`s whose union
is closed under coordinatewise `m`-ary sum (`m ≥ 2`). -/
public theorem multiPrimeAffineHull_spec {d m : ℕ} {moduli : List ℕ} {cs : List MultiPrimeCoset}
    (hm : 2 ≤ m)
    (hmod : ∀ p ∈ moduli, p.Prime ∧ p ≤ d)
    (hcs : ∀ C ∈ cs, C.WellFormed moduli)
    (hclosed : ∀ (u : Fin m → MultiPrimeAssignment moduli),
      (∀ i, u i ∈ ⋃ C ∈ cs, C.toSet moduli) →
      (fun k => ∑ i : Fin m, u i k) ∈ ⋃ C ∈ cs, C.toSet moduli) :
    MultiPrimeCoset.optToSet moduli (multiPrimeAffineHull moduli cs) =
      (⋃ C ∈ cs, C.toSet moduli) ∧
    ∀ A, multiPrimeAffineHull moduli cs = some A → A.WellFormed moduli ∧ cosetEntriesLt d A := by
  cases cs with
  | nil =>
    simp only [multiPrimeAffineHull, MultiPrimeCoset.optToSet, List.not_mem_nil,
      Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨trivial, fun _ hA => by cases hA⟩
  | cons C₀ rest =>
    open Cslib.ForMathlib.ZMod Cslib.ForMathlib.AddSubgroup in
    let cs' := C₀ :: rest
    have hprime : ∀ p ∈ moduli, p.Prime := fun p hp => (hmod p hp).1
    obtain ⟨A, hhull, hAwf, hAent, hAblk⟩ := multiPrimeAffineHull_cons_blocks hmod
    rw [hhull]
    refine ⟨Set.ext fun x => ⟨fun hx => ?_, fun hx b hb => ?_⟩,
      fun _ hA' => Option.some.inj hA' ▸ ⟨hAwf, hAent⟩⟩
    · let mFn : Fin moduli.length → ℕ := fun k => moduli[k]
      have : ∀ k : Fin moduli.length, Fact (mFn k).Prime :=
        fun k => ⟨hprime _ (List.getElem_mem k.isLt)⟩
      let r₀ := C₀.witnessAssignment moduli
      have hM := affineMaltsev_of_closed_sum (G := MultiPrimeAssignment moduli) hm fun u hu => by
        rw [show (∑ i : Fin m, u i) = fun k => ∑ i : Fin m, u i k from
          funext fun k => Finset.sum_apply k Finset.univ u]
        exact hclosed u hu
      let H := shiftAddSubgroup (fun t u v ht hu hv => hM t ht u hu v hv)
        (Set.mem_iUnion₂.mpr ⟨C₀, List.mem_cons_self ..,
          MultiPrimeCoset.witnessAssignment_mem (hcs C₀ (List.mem_cons_self ..))⟩)
      have hH_mem {y} (hy : y ∈ ⋃ C ∈ cs', C.toSet moduli) : y - r₀ ∈ H :=
        mem_shiftAddSubgroup.mpr (by simpa only [r₀, add_sub_cancel] using hy)
      suffices hxr : x - r₀ ∈ H by
        simpa only [r₀, add_sub_cancel, MultiPrimeCoset.optToSet] using mem_shiftAddSubgroup.mp hxr
      refine (mem_addSubgroup_iff_forall_primeBlock mFn (Set.finite_range _) H (x - r₀)).mpr
        fun p ⟨k₀, hk₀⟩ => ?_
      have hp : p ∈ moduli := hk₀ ▸ List.getElem_mem k₀.isLt
      obtain ⟨cos, hbm, hset⟩ := hAblk p hp
      have hx' := hx ⟨p, coordsOf moduli p, cos⟩ hbm
      rw [PrimeCosetBlock.Holds, hset] at hx'
      exact hullSpan_mem_primeBlockSubgroup hprime hcs H (fun _ => hH_mem) hp hx'
    · obtain ⟨C, hCm, hxC⟩ := Set.mem_iUnion₂.mp hx
      have hp : b.prime ∈ moduli := List.mem_dedup.mp (hAwf.2.1 ▸ List.mem_map_of_mem hb)
      obtain ⟨cos, hbm, hset⟩ := hAblk b.prime hp
      have hb_eq : b = ⟨b.prime, coordsOf moduli b.prime, cos⟩ :=
        hAwf.block_prime_inj hb hbm rfl
      obtain ⟨bC, hbCm, hbf, hbp, hbc, hbw⟩ := (hcs C hCm).find?_block_prime hp
      have hCx := hxC bC hbCm
      rcases bC with ⟨_, _, cos'⟩
      dsimp only at hbp hbc hbw hbf hCx ⊢
      subst hbp hbc
      obtain ⟨coeff, hcoeff⟩ := hCx
      have hbC_in : cos' ∈ (hullRowsOf moduli C₀ cs' b.prime).2.2 :=
        List.mem_flatMap.mpr ⟨C, hCm, by simp only [hbf, List.mem_singleton]⟩
      rw [hb_eq, PrimeCosetBlock.Holds, hset, Set.mem_ofPred_eq, hcoeff, add_sub_right_comm]
      have hgen {r : List ℕ} (hr : r ∈ (hullRowsOf moduli C₀ cs' b.prime).2.1) :
          decodeVec (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime)
            (coordsOf moduli b.prime).length r ∈
          Submodule.span (ZMod b.prime)
            (Set.range fun i : Fin (hullRowsOf moduli C₀ cs' b.prime).2.1.length =>
              decodeVec (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime)
                (coordsOf moduli b.prime).length (hullRowsOf moduli C₀ cs' b.prime).2.1[i]) := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      · have : NeZero b.prime := ⟨(hprime b.prime hp).ne_zero⟩
        rw [← decodeVec_diff_range zmodBinOps_ringLawful]
        exact hgen (List.mem_append_left _ (List.mem_map.mpr ⟨cos', hbC_in, rfl⟩))
      · rw [List.getD_eq_getElem _ _ (hbw.2.2.1.symm ▸ i.isLt)]
        exact hgen (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨cos', hbC_in, List.getElem_mem _⟩))

/-- Uniform multi-tape polynomial-time certificate for `solveMultiLinear`. -/
public theorem computableInPolyTime_solveMultiLinear :
    ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => solveMultiLinear p.1 p.2)
      encSolverInput encOptMultiPrimeCoset :=
  MultiPrimeCoset.computableInPolyTime_solveLinear.comp computableInPolyTime_compileMultiLinear

/-- Uniform multi-tape polynomial-time certificate for `multiPrimeAffineHull`. -/
public theorem computableInPolyTime_multiPrimeAffineHull :
    ComputableInPolyTime
      (fun p : List ℕ × List MultiPrimeCoset => multiPrimeAffineHull p.1 p.2)
      (encProd (encList encNat) (encList encMultiPrimeCoset)) encOptMultiPrimeCoset := by
  open ComputableInPolyTime in
  have houter (p : List ℕ × List MultiPrimeCoset) : multiPrimeAffineHull p.1 p.2 =
      p.2.head?.elim none fun C₀ => multiPrimeAffineHull p.1 (C₀ :: p.2.tail) := by
    cases p.2 <;> rfl
  have hadd_eq (p cols : ℕ) (o₀ : List ℕ) (ann : List (List ℕ)) :
      (zmodBinOps p).addEquationsWith id ((zmodBinOps p).dot · o₀) ann
        (some ((zmodBinOps p).affineCosetUniv cols)) =
      (zmodBinOps p).affineCosetOfEquations cols
        (ann.map fun a => ⟨a, (zmodBinOps p).dot a o₀⟩) := by
    simp only [affineCosetOfEquations, addEquationsWith, List.foldl_map, id_eq]
  simp_rw [houter, multiPrimeAffineHull]
  option_match_to_elim
  simp_rw [hadd_eq]
  let Q := ((List ℕ × List MultiPrimeCoset) × MultiPrimeCoset) × ℕ
  let encI := encProd (encList encNat) (encList encMultiPrimeCoset)
  let encH := encProd encI encMultiPrimeCoset
  let encQ := encProd encH encNat
  have hfind : ComputableInPolyTime
      (fun r : MultiPrimeCoset × ℕ => r.1.blocks.find? fun b => decide (b.prime = r.2))
      (encProd encMultiPrimeCoset encNat) (encSilentOption encPrimeCosetBlock) :=
    findWithInput (by polytime) (decide_eq' (by polytime) (by polytime))
  refine optionElimWithInput ((head? encMultiPrimeCoset).comp (snd _ _)) (const none) ?_
  refine (fun {f} (hf : ComputableInPolyTime f encH (encList (encSilentOption _))) =>
    (allWithInput (test := fun _ o => o.isSome) hf (optionIsSome (snd _ _))).ite
      ((optionSome encMultiPrimeCoset).comp (encMultiPrimeCoset_mk_polyTime
        ((fst _ _).comp (fst _ _)) (flatMapWithInput (f := fun _ o => o.elim [] ([·])) hf
          (optionElimWithInput (snd _ _) (const []) (cons' (snd _ _) (const []))))))
      (const none)) (mapWithInput (dedup ((fst _ _).comp (fst _ _))) ?_)
  have hp : ComputableInPolyTime (fun q : Q => q.2) encQ encNat := by polytime
  have hcoords : ComputableInPolyTime (fun q : Q => coordsOf q.1.1.1 q.2)
      encQ (encList encUnary) := by polytime [coordsOf]
  have hcols := hcoords.length_list'
  have hz := zmodBinOps_isPolyTime.zero hp
  have ho₀ := optionElimWithInput (body := fun _ b => b.coset.origin)
    (hfind.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))) (replicate hcols hz)
    (encAffineCoset_origin_polyTime encNat (encPrimeCosetBlock_coset_polyTime (snd _ _)))
  have hblocks := flatMapWithInput (f := fun (q : Q) C =>
      (C.blocks.find? fun b => decide (b.prime = q.2)).elim [] fun b => [b.coset])
    (cons' ((snd encI encMultiPrimeCoset).comp (fst encH encNat))
      ((listTail encMultiPrimeCoset).comp
        ((snd _ _).comp ((fst encI encMultiPrimeCoset).comp (fst encH encNat)))))
    (optionElimWithInput (body := fun _ b => [b.coset])
      (hfind.comp ((snd _ _).prod ((snd _ _).comp (fst _ _))))
      (const []) (cons' (encPrimeCosetBlock_coset_polyTime (snd _ _)) (const [])))
  let encD := encProd (encProd (encProd encNat encUnary) (encList encNat))
    (encList (encAffineCoset encNat))
  have hdiff : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List ℕ) × List (AffineCoset ℕ) =>
      x.2.map fun cos => (List.range x.1.1.2).map fun j => (zmodBinOps x.1.1.1).sub
        (cos.origin.getD j (zmodBinOps x.1.1.1).zero) (x.1.2.getD j (zmodBinOps x.1.1.1).zero))
      encD (encList (encList encNat)) := by
    refine mapWithInput (snd _ _) (listTabulate (by polytime) ?_)
    have hz' := zmodBinOps_isPolyTime.zero (by polytime : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × List ℕ) × List (AffineCoset ℕ)) × AffineCoset ℕ) × ℕ => s.1.1.1.1.1)
      (encProd (encProd encD (encAffineCoset encNat)) encUnary) encNat)
    exact zmodBinOps_isPolyTime.sub (by polytime)
      (listGetD_dyn (by polytime) (snd _ _) hz') (listGetD_dyn (by polytime) (snd _ _) hz')
  have hann := zmodBinOps_isPolyTime.kernelBasisWord hp hcols ((listAppend (encList encNat)).comp
    ((hdiff.comp (((hp.prod hcols).prod ho₀).prod hblocks)).prod
      (flatMapWithInput (f := fun _ cos => cos.basis) hblocks
        (encAffineCoset_basis_polyTime encNat (snd _ _)))))
  have heqs := (mapWithInput (f := fun (t : (ℕ × List ℕ) × List (List ℕ)) a =>
      (⟨a, (zmodBinOps t.1.1).dot a t.1.2⟩ : LinearEquation ℕ)) (snd _ _)
    (encLinearEquation_mk_polyTime encNat (snd _ _) (zmodBinOps_isPolyTime.dot
      ((fst _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _)
      ((snd _ _).comp ((fst _ _).comp (fst _ _)))))).comp ((hp.prod ho₀).prod hann)
  exact optionMapWithInput
    (FieldOps.IsPolyTime.affineCosetOfEquations zmodBinOps_isPolyTime hp hcols heqs)
    (encPrimeCosetBlock_mk_polyTime (hp.comp (fst _ _)) (hcoords.comp (fst _ _)) (snd _ _))


end Cslib.Complexity.FinCSP.ZhukSolver
