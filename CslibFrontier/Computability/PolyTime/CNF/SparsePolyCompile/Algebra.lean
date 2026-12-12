/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Canonical sparse `𝔽₂` monomial-list algebra and polynomial-time primitives

This module defines the canonical monomial-list representation of sparse `𝔽₂` polynomial equations
and systems from §5.5 and §6 of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH],
together with executable mod-2 symmetric difference, sorted variable deduplication, `ZMod 2`
evaluation bridges, and plain `ComputableInPolyTime` certificates.

## Main definitions

* `Cslib.Complexity.IsCanonicalMonomial`, `Cslib.Complexity.IsCanonicalEquation`: strictly
  increasing monomials and duplicate-free sparse `𝔽₂` equations.
* `Cslib.Complexity.evalMonomialList`, `Cslib.Complexity.evalSystem`: Boolean evaluation of a
  sparse `𝔽₂` equation and common-zero test for a sparse system.
* `Cslib.Complexity.toggleMonomial`, `Cslib.Complexity.reduceEquation`,
  `Cslib.Complexity.xorEquation`: executable mod-2 duplicate cancellation and symmetric difference.
* `Cslib.Complexity.insertSorted`, `Cslib.Complexity.sortDedup`: strictly increasing variable
  insertion and deduplication.
* `Cslib.Complexity.encSparseEquation`, `Cslib.Complexity.encSparseSystem`: binary-indexed
  encodings of sparse `𝔽₂` equations and systems.

## Main results

* `Cslib.Complexity.bitVal_evalMonomialList_eq_sum_monomial`,
  `Cslib.Complexity.bitVal_evalMonomialList_mem_lowDegree`: bridges to `BitString.monomial (ZMod 2)`
  and `BitString.lowDegree (ZMod 2) ℕ k`.
* `Cslib.Complexity.nodup_toggleMonomial`, `Cslib.Complexity.mem_of_mem_toggleMonomial`,
  `Cslib.Complexity.length_toggleMonomial_le`, `Cslib.Complexity.evalMonomialList_toggleMonomial`,
  `Cslib.Complexity.evalMonomialList_xorEquation`, `Cslib.Complexity.length_xorEquation_le`,
  `Cslib.Complexity.isCanonicalEquation_xorEquation`: mod-2 equation reduction and addition specs.
* `Cslib.Complexity.isCanonicalMonomial_sortDedup`, `Cslib.Complexity.length_sortDedup_le`:
  canonical variable deduplication properties.
* `Cslib.Complexity.length_enc_reduceEquation_le`, `Cslib.Complexity.length_enc_xorEquation_le`,
  `Cslib.Complexity.computableInPolyTime_reduceEquation`,
  `Cslib.Complexity.computableInPolyTime_xorEquation`,
  `Cslib.Complexity.computableInPolyTime_sortDedup`: encoded length and polynomial-time bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39) and
  §6 (pp. 39–40).
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Turing.MultiTapeTM
open scoped List

/-! ### 1. Canonical Sparse `𝔽₂` Monomial-List Representation & Evaluation -/

/-- A canonical multilinear monomial is a strictly increasing list of variable indices. -/
@[expose] def IsCanonicalMonomial (m : List ℕ) : Prop := m.Pairwise (· < ·)

/-- Every canonical monomial is duplicate-free. -/
theorem IsCanonicalMonomial.nodup {m : List ℕ} (hm : IsCanonicalMonomial m) : m.Nodup :=
  hm.imp ne_of_lt

/-- Two canonical monomials with the same variable set are equal. -/
theorem IsCanonicalMonomial.eq_of_toFinset_eq {m₁ m₂ : List ℕ}
    (hm₁ : IsCanonicalMonomial m₁) (hm₂ : IsCanonicalMonomial m₂)
    (h : m₁.toFinset = m₂.toFinset) : m₁ = m₂ :=
  List.Pairwise.eq_of_mem_iff hm₁ hm₂ fun v => by rw [← List.mem_toFinset, h, List.mem_toFinset]

/-- A sparse `𝔽₂` polynomial equation is canonical when its monomial list is duplicate-free and
every monomial is strictly increasing. -/
@[expose] def IsCanonicalEquation (eq : List (List ℕ)) : Prop :=
  eq.Nodup ∧ ∀ m ∈ eq, IsCanonicalMonomial m

/-- The variable sets of the monomials of a canonical equation are distinct. -/
theorem IsCanonicalEquation.nodup_map_toFinset {eq : List (List ℕ)} (heq : IsCanonicalEquation eq) :
    (eq.map List.toFinset).Nodup :=
  heq.1.map_on fun m₁ hm₁ m₂ hm₂ h => (heq.2 m₁ hm₁).eq_of_toFinset_eq (heq.2 m₂ hm₂) h

/-- The empty equation (`0` over `𝔽₂`) is canonical. -/
theorem isCanonicalEquation_nil : IsCanonicalEquation [] :=
  ⟨List.nodup_nil, fun _ hm => False.elim (List.not_mem_nil hm)⟩

/-- Evaluate a sparse `𝔽₂` monomial list on a Boolean assignment `σ : ℕ → Bool`. -/
@[expose] def evalMonomialList (eq : List (List ℕ)) (σ : ℕ → Bool) : Bool :=
  eq.foldl (fun acc m => xor acc (m.all σ)) false

/-- Evaluate a sparse `𝔽₂` polynomial system (`true` iff every equation evaluates to `false`). -/
@[expose] def evalSystem (sys : List (List (List ℕ))) (σ : ℕ → Bool) : Bool :=
  sys.all fun eq => !evalMonomialList eq σ

private theorem foldl_xor_all (eq : List (List ℕ)) (σ : ℕ → Bool) (init : Bool) :
    eq.foldl (fun acc m => xor acc (m.all σ)) init = xor init (evalMonomialList eq σ) := by
  induction eq generalizing init with
  | nil => simp only [evalMonomialList, List.foldl_nil, Bool.xor_false]
  | cons m _ ih =>
    simp only [evalMonomialList, List.foldl_cons, Bool.false_xor]
    rw [ih, ih (m.all σ), Bool.xor_assoc]

/-- The empty equation evaluates to `false`. -/
@[simp] theorem evalMonomialList_nil (σ : ℕ → Bool) : evalMonomialList [] σ = false := rfl

/-- Evaluating a cons monomial list XORs the head monomial with the tail. -/
@[simp] theorem evalMonomialList_cons (m : List ℕ) (eq : List (List ℕ)) (σ : ℕ → Bool) :
    evalMonomialList (m :: eq) σ = xor (m.all σ) (evalMonomialList eq σ) := by
  simpa only [evalMonomialList, List.foldl_cons, Bool.false_xor] using foldl_xor_all eq σ (m.all σ)

/-- Evaluating a singleton monomial list `[m]` checks whether all variables in `m` are `true`. -/
theorem evalMonomialList_singleton (m : List ℕ) (σ : ℕ → Bool) :
    evalMonomialList [m] σ = m.all σ := by
  simp only [evalMonomialList_cons, evalMonomialList_nil, Bool.xor_false]

/-- Evaluating a concatenated monomial list XORs the evaluations of its parts. -/
theorem evalMonomialList_append (eq1 eq2 : List (List ℕ)) (σ : ℕ → Bool) :
    evalMonomialList (eq1 ++ eq2) σ = xor (evalMonomialList eq1 σ) (evalMonomialList eq2 σ) := by
  induction eq1 with
  | nil => simp only [List.nil_append, evalMonomialList_nil, Bool.false_xor]
  | cons _ _ ih => simp only [List.cons_append, evalMonomialList_cons, ih, Bool.xor_assoc]

/-- `evalSystem sys σ = true` iff every equation in `sys` evaluates to `false` on `σ`. -/
theorem evalSystem_eq_true_iff (sys : List (List (List ℕ))) (σ : ℕ → Bool) :
    evalSystem sys σ = true ↔ ∀ eq ∈ sys, evalMonomialList eq σ = false := by
  simp only [evalSystem, List.all_eq_true, Bool.not_eq_true']

private theorem bitVal_all_eq_monomial (m : List ℕ) (σ : ℕ → Bool) :
    bitVal (ZMod 2) (m.all σ) = monomial (ZMod 2) m.toFinset σ := by
  rw [monomial_apply]
  split_ifs with h'
  · rw [List.all_eq_true.mpr fun i hi => h' i (List.mem_toFinset.mpr hi), bitVal_true]
  · rw [Bool.eq_false_iff.mpr fun h => h' fun i hi =>
      List.all_eq_true.mp h i (List.mem_toFinset.mp hi), bitVal_false]

private theorem bitVal_evalMonomialList_eq_list_sum (eq : List (List ℕ)) (σ : ℕ → Bool) :
    bitVal (ZMod 2) (evalMonomialList eq σ) =
      (eq.map fun m => monomial (ZMod 2) m.toFinset σ).sum := by
  rw [← bitEquiv_symm_apply, evalMonomialList,
    ← List.foldl_map (f := fun m : List ℕ => m.all σ) (g := xor),
    bitEquiv_symm_foldl_xor, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  simp only [Function.comp_apply, bitEquiv_symm_apply, bitVal_all_eq_monomial]

/-- On a canonical equation `eq`, reading `evalMonomialList eq σ` in `ZMod 2` equals the `Finset`
sum of `BitString.monomial (ZMod 2)` over `(eq.map List.toFinset).toFinset`. -/
theorem bitVal_evalMonomialList_eq_sum_monomial {eq : List (List ℕ)}
    (heq : IsCanonicalEquation eq) (σ : ℕ → Bool) :
    bitVal (ZMod 2) (evalMonomialList eq σ) =
      ∑ S ∈ (eq.map List.toFinset).toFinset, monomial (ZMod 2) S σ := by
  have hnd : (eq.map List.toFinset).Nodup := heq.nodup_map_toFinset
  have hmap : (eq.map fun m => monomial (ZMod 2) m.toFinset σ) =
      (eq.map List.toFinset).map fun S => monomial (ZMod 2) S σ := by
    simp only [List.map_map, Function.comp_def]
  rw [bitVal_evalMonomialList_eq_list_sum, hmap, ← List.sum_toFinset _ hnd]

/-- Every sparse `𝔽₂` equation whose monomials have length at most `k` defines a Boolean-cube
function of `ZMod 2`-degree at most `k`. -/
theorem bitVal_evalMonomialList_mem_lowDegree {k : ℕ} {eq : List (List ℕ)}
    (hdeg : ∀ m ∈ eq, m.length ≤ k) :
    (fun σ : ℕ → Bool => bitVal (ZMod 2) (evalMonomialList eq σ)) ∈ lowDegree (ZMod 2) ℕ k := by
  induction eq with
  | nil =>
    rw [show (fun σ : ℕ → Bool => bitVal (ZMod 2) (evalMonomialList [] σ)) = fun _ => 0 from
      funext fun _ => by simp only [evalMonomialList_nil, bitVal_false]]
    exact const_mem_lowDegree k 0
  | cons m ms ih =>
    rw [show (fun σ : ℕ → Bool => bitVal (ZMod 2) (evalMonomialList (m :: ms) σ)) =
        monomial (ZMod 2) m.toFinset + fun σ => bitVal (ZMod 2) (evalMonomialList ms σ) from
      funext fun σ => by
        rw [evalMonomialList_cons, Pi.add_apply, ← bitVal_all_eq_monomial]
        cases m.all σ <;> cases evalMonomialList ms σ <;> rfl]
    exact Submodule.add_mem _
      (monomial_mem_lowDegree ((List.toFinset_card_le m).trans (hdeg m List.mem_cons_self)))
      (ih fun m' hm' => hdeg m' (List.mem_cons_of_mem _ hm'))

/-! ### 2. Mod-2 Cancellation (`toggleMonomial`, `reduceEquation`, `xorEquation`) -/

/-- Toggle the presence of monomial `m` in a duplicate-free list `eq` modulo 2. -/
@[expose] def toggleMonomial (eq : List (List ℕ)) (m : List ℕ) : List (List ℕ) :=
  if decide (m ∈ eq) then eq.filter (fun m' => decide (m' ≠ m)) else eq ++ [m]

/-- Cancel duplicate monomials in `eq` modulo 2 by folding `toggleMonomial` from `[]`. -/
@[expose] def reduceEquation (eq : List (List ℕ)) : List (List ℕ) := eq.foldl toggleMonomial []

/-- Executable mod-2 symmetric difference of two sparse `𝔽₂` equations. -/
@[expose] def xorEquation (eq1 eq2 : List (List ℕ)) : List (List ℕ) := reduceEquation (eq1 ++ eq2)

/-- `toggleMonomial` preserves `Nodup`. -/
theorem nodup_toggleMonomial {eq : List (List ℕ)} (heq : eq.Nodup) (m : List ℕ) :
    (toggleMonomial eq m).Nodup := by
  unfold toggleMonomial; split_ifs with h
  · exact heq.filter _
  · rw [decide_eq_true_iff] at h
    exact List.nodup_middle.mpr (by simpa only [List.append_nil, List.nodup_cons] using ⟨h, heq⟩)

/-- Every monomial in `toggleMonomial eq m` was already in `eq` or equals `m`. -/
theorem mem_of_mem_toggleMonomial {eq : List (List ℕ)} {m m' : List ℕ}
    (hm' : m' ∈ toggleMonomial eq m) : m' ∈ eq ∨ m' = m := by
  unfold toggleMonomial at hm'; split_ifs at hm'
  · exact Or.inl (List.mem_filter.mp hm').1
  · exact (List.mem_append.mp hm').imp id List.mem_singleton.mp

/-- `toggleMonomial` increases the length of `eq` by at most `1`. -/
theorem length_toggleMonomial_le (eq : List (List ℕ)) (m : List ℕ) :
    (toggleMonomial eq m).length ≤ eq.length + 1 := by
  unfold toggleMonomial; split_ifs
  · exact (List.length_filter_le _ _).trans (Nat.le_succ _)
  · simp only [List.length_append, List.length_singleton, le_rfl]

/-- On a duplicate-free equation `eq`, `toggleMonomial eq m` XORs the evaluation of `eq` with
`m.all σ`. -/
theorem evalMonomialList_toggleMonomial {eq : List (List ℕ)} (heq : eq.Nodup)
    (m : List ℕ) (σ : ℕ → Bool) :
    evalMonomialList (toggleMonomial eq m) σ = xor (evalMonomialList eq σ) (m.all σ) := by
  unfold toggleMonomial; split_ifs with hm
  · rw [decide_eq_true_iff] at hm
    induction eq with
    | nil => exact False.elim (List.not_mem_nil hm)
    | cons x xs ih =>
      rw [List.nodup_cons] at heq
      by_cases hxm : x = m
      · subst hxm
        have hfilter : ((x :: xs).filter fun m' => decide (m' ≠ x)) = xs := by
          rw [List.filter_cons_of_neg (by simp only [ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true, not_false_eq_true])]
          exact List.filter_eq_self.mpr fun m' hm' => decide_eq_true (fun h => heq.1 (h ▸ hm'))
        rw [hfilter, evalMonomialList_cons, Bool.xor_comm (x.all σ), Bool.xor_assoc,
          Bool.xor_self, Bool.xor_false]
      · have hmxs : m ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hxm)
        simp only [List.filter_cons, decide_eq_true hxm, ↓reduceIte, evalMonomialList_cons]
        rw [ih heq.2 hmxs, Bool.xor_assoc]
  · exact (evalMonomialList_append eq [m] σ).trans (by rw [evalMonomialList_singleton])

private theorem foldl_toggleMonomial_props (eq acc : List (List ℕ)) (hacc : acc.Nodup) :
    (eq.foldl toggleMonomial acc).Nodup ∧
      (∀ m, m ∈ eq.foldl toggleMonomial acc → m ∈ acc ∨ m ∈ eq) ∧
      (eq.foldl toggleMonomial acc).length ≤ acc.length + eq.length ∧
      ∀ σ, evalMonomialList (eq.foldl toggleMonomial acc) σ =
        xor (evalMonomialList acc σ) (evalMonomialList eq σ) := by
  induction eq generalizing acc with
  | nil =>
    exact ⟨hacc, fun _ hm => Or.inl hm,
      by simp only [List.foldl_nil, List.length_nil, Nat.add_zero, le_rfl],
      fun _ => by simp only [List.foldl_nil, evalMonomialList_nil, Bool.xor_false]⟩
  | cons x xs ih =>
    obtain ⟨hnd, hsub, hlen, heval⟩ := ih (toggleMonomial acc x) (nodup_toggleMonomial hacc x)
    refine ⟨hnd, fun m hm => ?_, ?_, fun σ => ?_⟩
    · rcases hsub m hm with hmx | hmxs
      · rcases mem_of_mem_toggleMonomial hmx with hma | rfl
        · exact Or.inl hma
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem x hmxs)
    · have ht := length_toggleMonomial_le acc x
      simp only [List.foldl_cons, List.length_cons]; omega
    · simp only [List.foldl_cons]
      rw [heval σ, evalMonomialList_toggleMonomial hacc x σ, evalMonomialList_cons, Bool.xor_assoc]

/-- `reduceEquation eq` is always duplicate-free. -/
theorem nodup_reduceEquation (eq : List (List ℕ)) : (reduceEquation eq).Nodup :=
  (foldl_toggleMonomial_props eq [] List.nodup_nil).1

/-- Every monomial surviving `reduceEquation eq` belonged to `eq`. -/
theorem mem_of_mem_reduceEquation {eq : List (List ℕ)} {m : List ℕ}
    (hm : m ∈ reduceEquation eq) : m ∈ eq :=
  ((foldl_toggleMonomial_props eq [] List.nodup_nil).2.1 m hm).resolve_left List.not_mem_nil

/-- `reduceEquation` never increases the number of monomials. -/
theorem length_reduceEquation_le (eq : List (List ℕ)) :
    (reduceEquation eq).length ≤ eq.length := by
  simpa only [reduceEquation, List.length_nil, Nat.zero_add] using
    (foldl_toggleMonomial_props eq [] List.nodup_nil).2.2.1

/-- `reduceEquation` preserves Boolean evaluation. -/
theorem evalMonomialList_reduceEquation (eq : List (List ℕ)) (σ : ℕ → Bool) :
    evalMonomialList (reduceEquation eq) σ = evalMonomialList eq σ := by
  simpa only [reduceEquation, evalMonomialList_nil, Bool.false_xor] using
    (foldl_toggleMonomial_props eq [] List.nodup_nil).2.2.2 σ

/-- `xorEquation eq1 eq2` is duplicate-free. -/
theorem nodup_xorEquation (eq1 eq2 : List (List ℕ)) : (xorEquation eq1 eq2).Nodup :=
  nodup_reduceEquation (eq1 ++ eq2)

/-- Every monomial in `xorEquation eq1 eq2` comes from `eq1` or `eq2`. -/
theorem mem_of_mem_xorEquation {eq1 eq2 : List (List ℕ)} {m : List ℕ}
    (hm : m ∈ xorEquation eq1 eq2) : m ∈ eq1 ∨ m ∈ eq2 :=
  List.mem_append.mp (mem_of_mem_reduceEquation hm)

/-- `xorEquation` preserves canonical sorted monomials and `Nodup`. -/
theorem isCanonicalEquation_xorEquation {eq1 eq2 : List (List ℕ)}
    (h1 : IsCanonicalEquation eq1) (h2 : IsCanonicalEquation eq2) :
    IsCanonicalEquation (xorEquation eq1 eq2) :=
  ⟨nodup_xorEquation eq1 eq2, fun m hm => (mem_of_mem_xorEquation hm).elim (h1.2 m) (h2.2 m)⟩

/-- `xorEquation` evaluates to the Boolean XOR of the two equations' evaluations. -/
theorem evalMonomialList_xorEquation (eq1 eq2 : List (List ℕ)) (σ : ℕ → Bool) :
    evalMonomialList (xorEquation eq1 eq2) σ =
      xor (evalMonomialList eq1 σ) (evalMonomialList eq2 σ) := by
  rw [xorEquation, evalMonomialList_reduceEquation, evalMonomialList_append]

/-- `xorEquation` outputs at most `eq1.length + eq2.length` monomials. -/
theorem length_xorEquation_le (eq1 eq2 : List (List ℕ)) :
    (xorEquation eq1 eq2).length ≤ eq1.length + eq2.length := by
  simpa only [xorEquation, List.length_append] using length_reduceEquation_le (eq1 ++ eq2)

/-! ### 3. Canonical Variable Sorting and Deduplication (`insertSorted`, `sortDedup`) -/

/-- Insert `v` into a strictly increasing monomial `m`, omitting duplicates. -/
@[expose] def insertSorted (m : List ℕ) (v : ℕ) : List ℕ :=
  m.filter (fun u => decide (u < v)) ++ [v] ++ m.filter (fun u => decide (v < u))

/-- Canonical strictly increasing deduplication of variable indices. -/
@[expose] def sortDedup (vs : List ℕ) : List ℕ := vs.foldl insertSorted []

/-- Membership in `insertSorted m v` is membership in `m` or equality with `v`. -/
theorem mem_insertSorted {m : List ℕ} {v u : ℕ} :
    u ∈ insertSorted m v ↔ u ∈ m ∨ u = v := by
  simp only [insertSorted, List.append_assoc, List.mem_append, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact ⟨fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => h2.imp_right And.left |>.symm),
      fun h => h.elim (fun hu => Or.inl ⟨hu, hlt⟩) fun h => absurd (h ▸ hlt) (lt_irrefl _)⟩
  · simp only [lt_irrefl, and_false, or_true, true_or]
  · exact ⟨fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => h2.elim Or.inr (Or.inl ∘ And.left)),
      fun h => h.elim (fun hu => Or.inr (Or.inr ⟨hu, hgt⟩))
        fun h => absurd (h ▸ hgt) (lt_irrefl _)⟩

/-- The finite variable set of `insertSorted m v` inserts `v` into `m.toFinset`. -/
@[simp] theorem toFinset_insertSorted (m : List ℕ) (v : ℕ) :
    (insertSorted m v).toFinset = insert v m.toFinset := by
  ext u; simp only [List.mem_toFinset, Finset.mem_insert, mem_insertSorted, or_comm]

/-- `insertSorted` preserves `IsCanonicalMonomial`. -/
theorem isCanonicalMonomial_insertSorted {m : List ℕ} (hm : IsCanonicalMonomial m) (v : ℕ) :
    IsCanonicalMonomial (insertSorted m v) := by
  unfold IsCanonicalMonomial insertSorted
  rw [List.pairwise_append]
  refine ⟨List.pairwise_append.mpr ⟨hm.filter _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
    hm.filter _, fun a ha b hb => ?_⟩
  · exact List.mem_singleton.mp hb ▸ of_decide_eq_true (List.mem_filter.mp ha).2
  · have hb' : v < b := of_decide_eq_true (List.mem_filter.mp hb).2
    exact (List.mem_append.mp ha).elim
      (fun ha1 => lt_trans (of_decide_eq_true (List.mem_filter.mp ha1).2) hb')
      fun ha2 => List.mem_singleton.mp ha2 ▸ hb'

/-- `insertSorted m v` has length at most `m.length + 1`. -/
theorem length_insertSorted_le (m : List ℕ) (v : ℕ) :
    (insertSorted m v).length ≤ m.length + 1 := by
  have hlt : m.countP (fun u => decide (v < u)) ≤
      m.countP (fun u => decide (¬decide (u < v) = true)) :=
    List.countP_mono_left fun _ _ h =>
      decide_eq_true fun h' => Nat.lt_asymm (of_decide_eq_true h) (of_decide_eq_true h')
  have hsum := List.length_eq_countP_add_countP (l := m) (p := fun u => decide (u < v))
  simp only [insertSorted, List.length_append, List.length_singleton,
    ← List.countP_eq_length_filter]
  omega

/-- Evaluating `insertSorted m v` under `σ` conjoins `m.all σ` with `σ v`. -/
theorem all_insertSorted (m : List ℕ) (v : ℕ) (σ : ℕ → Bool) :
    (insertSorted m v).all σ = (m.all σ && σ v) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun h => ⟨fun u hu => h u (mem_insertSorted.mpr (Or.inl hu)),
      h v (mem_insertSorted.mpr (Or.inr rfl))⟩,
    fun ⟨hm, hv⟩ u hu => (mem_insertSorted.mp hu).elim (hm u) fun h => h ▸ hv⟩

private theorem foldl_insertSorted_props (vs acc : List ℕ) (hacc : IsCanonicalMonomial acc) :
    IsCanonicalMonomial (vs.foldl insertSorted acc) ∧
      ∀ u, u ∈ vs.foldl insertSorted acc ↔ u ∈ acc ∨ u ∈ vs := by
  induction vs generalizing acc with
  | nil => exact ⟨hacc, fun _ => by simp only [List.foldl_nil, List.not_mem_nil, or_false]⟩
  | cons v vs ih =>
    obtain ⟨hcan, hmem⟩ := ih (insertSorted acc v) (isCanonicalMonomial_insertSorted hacc v)
    exact ⟨hcan, fun u => by
      simp only [List.foldl_cons, hmem, mem_insertSorted, List.mem_cons, or_assoc]⟩

/-- `sortDedup vs` is always a canonical strictly increasing monomial. -/
theorem isCanonicalMonomial_sortDedup (vs : List ℕ) : IsCanonicalMonomial (sortDedup vs) :=
  (foldl_insertSorted_props vs [] List.Pairwise.nil).1

/-- `sortDedup vs` is duplicate-free. -/
theorem nodup_sortDedup (vs : List ℕ) : (sortDedup vs).Nodup :=
  (isCanonicalMonomial_sortDedup vs).nodup

/-- Membership in `sortDedup vs` coincides with membership in `vs`. -/
@[simp] theorem mem_sortDedup {vs : List ℕ} {u : ℕ} : u ∈ sortDedup vs ↔ u ∈ vs := by
  simpa only [sortDedup, List.not_mem_nil, false_or] using
    (foldl_insertSorted_props vs [] List.Pairwise.nil).2 u

/-- `sortDedup vs` has the same finite set of elements as `vs`. -/
@[simp] theorem toFinset_sortDedup (vs : List ℕ) : (sortDedup vs).toFinset = vs.toFinset := by
  ext u; simp only [List.mem_toFinset, mem_sortDedup]

/-- Sorting and deduplicating never lengthens a list. -/
theorem length_sortDedup_le (vs : List ℕ) : (sortDedup vs).length ≤ vs.length := by
  rw [← List.toFinset_card_of_nodup (nodup_sortDedup vs), toFinset_sortDedup]
  exact List.toFinset_card_le vs

/-! ### 4. Encodings, Length Bounds, and Polynomial-Time Certificates -/

section PolyTime

open ComputableInPolyTime

/-- Sparse `𝔽₂` equations with variable indices in binary: the concatenation of the framed
monomials, each monomial the concatenation of its framed variable indices, each encoded by
`encNat`. This is the layout `encList (encList encNat)` of `Cslib.LinearAlgebra.encVarSets` and
`Cslib.LinearAlgebra.encSchedules`; the name records the role. -/
abbrev encSparseEquation : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Sparse `𝔽₂` polynomial systems with variable indices in binary: the concatenation of the framed
equations, each encoded by `encSparseEquation`. -/
abbrev encSparseSystem : List (List (List ℕ)) ↪ List Bool :=
  encList encSparseEquation

private theorem computableInPolyTime_toggleMonomial :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => toggleMonomial p.1 p.2)
      (encProd (encList (encList encNat)) (encList encNat)) (encList (encList encNat)) := by
  unfold toggleMonomial; fun_prop

/-- Mod-2 duplicate monomial cancellation `reduceEquation` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_reduceEquation :
    ComputableInPolyTime reduceEquation encSparseEquation encSparseEquation := by
  unfold reduceEquation
  let eM := encList encNat; let eEq := encList eM
  exact foldlWithInput_of_bounded_growth (encA := eM) (encL := eEq) (encB := eEq)
    (step := fun _ state m => toggleMonomial state m)
    (const []) ⟨id', by have := computableInPolyTime_toggleMonomial; realize_ppt,
      inferInstance, inferInstance⟩
    (growth := fun eq => 2 * (eEq eq).length + 1)
    ⟨by growth_poly, fun eq state m hm => by
      have hmem : (eM m).length ≤ (eEq eq).length := by
        simp only [enc_component, hm]
      unfold toggleMonomial; split_ifs
      · exact (length_encList_sublist eM List.filter_sublist).trans (Nat.le_add_right _ _)
      · enc_len [eEq, eM, encList_append, List.append_nil] at hmem ⊢⟩

/-- Mod-2 equation symmetric difference `xorEquation` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_xorEquation :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => xorEquation p.1 p.2)
      (encProd encSparseEquation encSparseEquation) encSparseEquation :=
  computableInPolyTime_reduceEquation.comp (listAppend' (fst _ _) (snd _ _))

/-- Inserting a variable into a sorted monomial is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_insertSorted :
    ComputableInPolyTime (fun p : List ℕ × ℕ => insertSorted p.1 p.2)
      (encProd (encList encNat) encNat) (encList encNat) := by
  unfold insertSorted; fun_prop

private theorem length_encM_sortDedup_le (vs : List ℕ) :
    (encList encNat (sortDedup vs)).length ≤ vs.length * (2 * (encList encNat vs).length + 1) :=
  (length_encList_le encNat (sortDedup vs) fun u hu =>
    by simp only [enc_component, mem_sortDedup.mp hu]).trans
      (Nat.mul_le_mul_right _ (length_sortDedup_le vs))

/-- Sorting and deduplicating the variables of a monomial runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sortDedup :
    ComputableInPolyTime sortDedup (encList encNat) (encList encNat) := by
  let eM := encList encNat
  exact foldl' (encA := encNat) (encL := eM) (encB := eM)
    (list := fun x => x) (init := fun _ => []) (step := insertSorted)
    id' (const []) computableInPolyTime_insertSorted
    (B := fun vs => (eM vs).length * (2 * (eM vs).length + 1)) (by growth_poly)
    (fun vs i _ => by
      change (eM (sortDedup (vs.take i))).length ≤ _
      have htake := length_encList_sublist encNat (List.take_sublist i vs)
      have hlen := (List.length_take_le' i vs).trans
        (SizedListEncoding.length_le (encA := encNat) (encL := eM) vs)
      exact (length_encM_sortDedup_le (vs.take i)).trans
        (Nat.mul_le_mul hlen (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htake) 1)))

/-- Reducing an equation modulo `2` (`reduceEquation`) does not increase its encoded length. -/
theorem length_enc_reduceEquation_le (l : List (List ℕ)) :
    (encSparseEquation (reduceEquation l)).length ≤ (encSparseEquation l).length := by
  let eM := encList encNat; let eEq := encList eM
  have hred : ∀ (L acc : List (List ℕ)),
      (eEq (L.foldl toggleMonomial acc)).length ≤ (eEq acc).length + (eEq L).length := by
    intro L
    induction L with
    | nil =>
      intro acc; simp only [List.foldl_nil, eEq, encList_nil, List.length_nil, Nat.add_zero, le_rfl]
    | cons m ms ih =>
      intro acc
      have hstep : (eEq (toggleMonomial acc m)).length ≤
          (eEq acc).length + (delimit (eM m)).length := by
        unfold toggleMonomial; split_ifs
        · exact (length_encList_sublist eM List.filter_sublist).trans (Nat.le_add_right _ _)
        · simp only [eEq, encList_append, encList_cons, encList_nil, List.append_nil,
            List.length_append, le_rfl]
      calc (eEq ((m :: ms).foldl toggleMonomial acc)).length
          ≤ (eEq (toggleMonomial acc m)).length + (eEq ms).length := ih _
        _ ≤ (eEq acc).length + (delimit (eM m)).length + (eEq ms).length := by gcongr
        _ = (eEq acc).length + (eEq (m :: ms)).length := by enc_len [eEq]
  simpa only [reduceEquation, eEq, encList_nil, List.length_nil, Nat.zero_add] using hred l []

/-- XORing two sparse equations does not exceed the sum of their encoded lengths. -/
theorem length_enc_xorEquation_le (eq1 eq2 : List (List ℕ)) :
    (encSparseEquation (xorEquation eq1 eq2)).length ≤
      (encSparseEquation eq1).length + (encSparseEquation eq2).length :=
  (length_enc_reduceEquation_le (eq1 ++ eq2)).trans_eq (by
    simp only [encSparseEquation, encList_append, List.length_append])

end PolyTime

end Cslib.Complexity
